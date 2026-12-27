import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 117661166649416) (lf 548883) (lf 548883)) (lf 62126769446953) (lf 16040714443) (lf 132507191877809)) (node (lf 10256632915856673923090) (lf 31339638497305) (lf 48934106603593) (lf 3482023)) (node (lf 12819112095) (lf 12953575583) (lf 6241820749) (lf 3522881)) (node (lf 100617059360931) (lf 127007083520195) (lf 62129454243913) (lf 3449251))) (node (node (node (lf 1679517) (lf 136353804124246) (lf 1679517) (lf 1679517)) (lf 3557187619) (lf 132505178595529) (lf 206716307046456)) (node (lf 18143619768341) (lf 136901614297241) (lf 53332287234073) (lf 3178773)) (node (lf 88521357631641) (lf 141300197744825) (lf 15101321423) (lf 3342673)) (node (lf 101716705222823) (lf 99135754527527676485877768) (lf 136905372803241) (lf 100065759117336))) (node (node (lf 82814444134824463330082835) (lf 101167217803412) (lf 680003) (lf 208914457788476)) (node (lf 7969822190145161560200) (lf 1414164371881738266) (lf 136903762026697) (lf 3178789)) (node (lf 2617548835) (lf 6644342851) (lf 141302345474209) (lf 3318163)) (node (lf 1417261) (lf 630859) (lf 925805) (lf 123156577386536))) (node (node (lf 117108257235091) (lf 855785096552431766) (lf 103366625961301253300994070) (lf 17248952545)) (node (lf 10805813397) (lf 4094074909) (lf 1558297154291318810) (lf 3424565)) (node (lf 98967590576290) (lf 117111747322053) (lf 13208364209916567371846) (lf 3285391)) (node (lf 4228243495) (lf 15906513101) (lf 16175194343) (lf 116560447045686)))) (node (node (node (node (lf 1597603) (lf 131954818023496) (lf 1597603) (lf 1597603)) (lf 106114751783081) (lf 8781650092566125297862) (lf 9445818464107210014896)) (node (lf 100615582834835) (lf 66524816023593) (lf 66526963769431) (lf 3178765)) (node (lf 14966841503) (lf 1581121) (lf 123160135041180) (lf 3342661)) (node (lf 819750800968704162) (lf 118211393151171) (lf 57731273269289) (lf 3187075))) (node (node (node (lf 148439304618014) (lf 136354475212896) (lf 148439304618014) (lf 148439304618014)) (lf 3691405331) (lf 132506252353741) (lf 141303956185273)) (node (lf 84628054252200188107194376) (lf 101716973658265) (lf 119311441764553) (lf 3162391)) (node (lf 123705863954585) (lf 141300197728433) (lf 1008928926440472734) (lf 3473749)) (node (lf 128104984289445) (lf 119311039013063) (lf 1080992019110232232) (lf 117657945423896))) (node (node (lf 1220629) (lf 30239992635415) (lf 12544200349672429731860) (lf 2105567)) (node (lf 1286173) (lf 4362575917) (lf 123709622395033) (lf 3309863)) (node (lf 3422904355) (lf 13624713411) (lf 9445746397716005191840) (lf 3473761)) (node (lf 7315365933) (lf 13826097355) (lf 7584194637) (lf 136350717116456))) (node (node (lf 117108525703317) (lf 31339772813353) (lf 12617996332616565440534) (lf 141303956250817)) (node (lf 14832345237) (lf 103915929829532) (lf 6510321741) (lf 3424567)) (node (lf 30239724216359) (lf 116561924391109) (lf 13208364209366475784230) (lf 3482023)) (node (lf 12819243183) (lf 1695823) (lf 16175194287) (lf 126456051843126)))) (node (node (node (node (lf 110512261243017) (lf 1736788) (lf 110512261243017) (lf 110512261243017)) (lf 132503030833321) (lf 53331750395977) (lf 9445818463007429755056)) (node (lf 118209782161559) (lf 101717107974313) (lf 66526426882073) (lf 3326221)) (node (lf 53330676293663) (lf 11806208975238779568160) (lf 6510338127) (lf 3375433)) (node (lf 26940786663461) (lf 963883583378350274) (lf 66527500509225) (lf 3416479))) (node (node (node (lf 13825851550) (lf 131956831289446) (lf 13825851550) (lf 13825851550)) (lf 33538661834773) (lf 1080987069898670284) (lf 140754200232120)) (node (lf 119307280507029) (lf 136902151184553) (lf 136904298930391) (lf 3375385)) (node (lf 123708011454621) (lf 9445602264933595545776) (lf 12986944728738600452128) (lf 3408215)) (node (lf 8560118009301034123428) (lf 128106595131529) (lf 7315480619) (lf 131951596797976))) (node (node (lf 29139004497941) (lf 11437233557518980268054) (lf 120960776315076) (lf 17248805055)) (node (lf 2214830101) (lf 499765) (lf 9150562459341049888920) (lf 3457321)) (node (lf 29139809902627) (lf 46734143692867) (lf 843875) (lf 3359079)) (node (lf 12684992677) (lf 7315497029) (lf 15906472108) (lf 116560312827956))) (node (node (lf 954848893111279762) (lf 35737953558553) (lf 122609976533143) (lf 3187075)) (node (lf 2214846487) (lf 4362592287) (lf 761941) (lf 3359035)) (node (lf 56628540203047) (lf 47834058006599) (lf 131407143297191) (lf 3424627)) (node (lf 16040452263) (lf 7449731143) (lf 1974385) (lf 116561118134336)))) (node (node (node (node (lf 368669) (lf 123159664394326) (lf 368669) (lf 368669)) (lf 1080961229026328744) (lf 12396716473473078771788) (lf 203416228479026)) (node (lf 819742003801809042) (lf 106115288719513) (lf 66526426865737) (lf 3260687)) (node (lf 53330676293657) (lf 106115691421857) (lf 6376054815) (lf 3490121)) (node (lf 89464347826477860678565896) (lf 44535120453701) (lf 136904835915977) (lf 3539325))) (node (node (lf 5570207763) (lf 11363464594523139899412) (lf 5704933395) (lf 7315628093)) (node (lf 7969714099905612644488) (lf 4228358195) (lf 136903762043033) (lf 3522841)) (node (lf 1008911880453079196) (lf 9445602263833815416992) (lf 123710025179345) (lf 3539287)) (node (lf 8560118009301034107016) (lf 8560262138234951729288) (lf 1630363545496207402) (lf 105564391079976))) (node (node (lf 10182836931263069331474) (lf 105015642742935) (lf 990910679573102740) (lf 140753462083774)) (node (lf 6241361941) (lf 35738221977629) (lf 6241804363) (lf 3211569)) (node (lf 99517145063587) (lf 1459212463857246274) (lf 811043) (lf 3539303)) (node (lf 1433647) (lf 13758980293) (lf 7584210991) (lf 126455917625396))) (node (node (lf 47830836387863) (lf 66524279136281) (lf 999917878962077846) (lf 3326211)) (node (lf 6375596059) (lf 106115691372719) (lf 6510321749) (lf 3375425)) (node (lf 127004935774371) (lf 12027736546106405347394) (lf 127558852591782) (lf 3252619)) (node (lf 35737416622121) (lf 14027448519) (lf 13577312604388730732592) (lf 126456722931776))))) (node (node (node (node (node (lf 141841429446674) (lf 123158724870216) (lf 141841429446674) (lf 141841429446674)) (lf 11215908654132681343016) (lf 14966972615) (lf 132507057856721)) (node (lf 10256777031044749778962) (lf 66524279119913) (lf 66526426882133) (lf 3514795)) (node (lf 14966595743) (lf 12819292335) (lf 6241820701) (lf 3547567)) (node (lf 127005338427555) (lf 118211393167559) (lf 62129454243881) (lf 3473785))) (node (node (node (lf 1679533) (lf 1835104) (lf 1679533) (lf 1679533)) (lf 3557187603) (lf 132506252353743) (lf 206716306915384)) (node (lf 84628054252200188107210772) (lf 106115288703145) (lf 66526963769369) (lf 3195157)) (node (lf 106113677910173) (lf 106115691323553) (lf 15101321375) (lf 3375445)) (node (lf 97318121824393) (lf 99135754527527676485861384) (lf 132506789159081) (lf 105563317338136))) (node (node (lf 10134659219) (lf 103366241058964) (lf 679955) (lf 208914457788476)) (node (lf 237595) (lf 1414164371210584090) (lf 119311307448473) (lf 3195173)) (node (lf 2885984291) (lf 5033746499) (lf 123709622460577) (lf 3375457)) (node (lf 3020251173) (lf 647243) (lf 7584194637) (lf 1376296))) (node (node (lf 99516339626131) (lf 104465886920854) (lf 12617996333166656897046) (lf 17248952513)) (node (lf 12684894365) (lf 106115557138605) (lf 1558296054108602394) (lf 3506485)) (node (lf 1368103) (lf 112163609419970) (lf 13208364209916567371814) (lf 3408241)) (node (lf 7449468967) (lf 14832738501) (lf 132507192058063) (lf 117659958689846)))) (node (node (node (node (lf 13020446866) (lf 136352864600136) (lf 13020446866) (lf 13020446866)) (lf 132503030849705) (lf 1712209) (lf 8892402629997261095088)) (node (lf 118207768879251) (lf 66524816023577) (lf 53332287348761) (lf 3195149)) (node (lf 8191210140627843104918) (lf 35738356162593) (lf 121510263619740) (lf 3162439)) (node (lf 1035923583082487970) (lf 127007486173379) (lf 66528037642313) (lf 3219847))) (node (node (node (lf 1433759) (lf 1884262) (lf 1433759) (lf 1433759)) (lf 417827) (lf 132506252353737) (lf 136904835801273)) (node (lf 88520954929301) (lf 136901614280873) (lf 136903762043093) (lf 3211543)) (node (lf 123708011454623) (lf 141300197728417) (lf 1843297) (lf 3490133)) (node (lf 128104447385737) (lf 128107668906183) (lf 1117020816129196200) (lf 123155503644696))) (node (node (lf 29138736029715) (lf 93694038668630720082395158) (lf 12544182333624451366932) (lf 2105535)) (node (lf 2214830107) (lf 532541) (lf 136904298930329) (lf 3375401)) (node (lf 11208532131) (lf 111063963566275) (lf 9445746397716005126304) (lf 3490145)) (node (lf 11879686309) (lf 1679437) (lf 7584194605) (lf 100067638165556))) (node (node (lf 117110136316053) (lf 31339772813337) (lf 122610110881991) (lf 141303956119745)) (node (lf 14832607389) (lf 1564735) (lf 794717) (lf 3473719)) (node (lf 56628003282983) (lf 1630279) (lf 131407277777095) (lf 3506545)) (node (lf 16040468655) (lf 5436465223) (lf 16040911055) (lf 131953610063926)))) (node (node (node (node (lf 11275534473) (lf 126458065109076) (lf 11275534473) (lf 11275534473)) (lf 132504104607917) (lf 62128917192781) (lf 811091)) (node (lf 100615985488019) (lf 101717107974297) (lf 53332287332425) (lf 3162383)) (node (lf 35736342732825) (lf 11806208975238511067168) (lf 6510338079) (lf 3408201)) (node (lf 89464347826477860678582308) (lf 1035941177416278210) (lf 136905372803303) (lf 3441021))) (node (node (lf 1543675923) (lf 11363464596172608782372) (lf 5839167571) (lf 136904768684216)) (node (lf 119307817394327) (lf 136902151184537) (lf 123709622509721) (lf 3408153)) (node (lf 123708011454617) (lf 9445602264933595545760) (lf 12986944728738332016672) (lf 3424599)) (node (lf 8560081976655523119240) (lf 8560262142083443769540) (lf 7449894987) (lf 136349643374616))) (node (node (lf 46731190542357) (lf 11437260579666835849238) (lf 120960776315028) (lf 1958111)) (node (lf 4093911069) (lf 499757) (lf 9150593986187843141784) (lf 3506473)) (node (lf 29140078370853) (lf 46734412128323) (lf 6913024067) (lf 3408231)) (node (lf 15906218149) (lf 7315628109) (lf 1957999) (lf 117659824472116))) (node (node (lf 954862087519248530) (lf 66524816023607) (lf 122060287959238) (lf 3195139)) (node (lf 4228128799) (lf 35738356211743) (lf 6241820701) (lf 3391803)) (node (lf 10847144907794660253730) (lf 56630151028807) (lf 130857454854342) (lf 3473779)) (node (lf 16040583343) (lf 7449862223) (lf 13577312605488510992464) (lf 117660629778496)))) (node (node (node (node (lf 630813) (lf 1753174) (lf 630813) (lf 630813)) (lf 1080969475564880044) (lf 114912858317001) (lf 2039929)) (node (lf 963857191877664914) (lf 136902151184567) (lf 48933972287513) (lf 3293455)) (node (lf 10625612834976808796184) (lf 141300197744829) (lf 123710025162959) (lf 3457357)) (node (lf 97318121824421) (lf 57729796874311) (lf 136904835915945) (lf 3383707))) (node (node (lf 1812127763) (lf 103915996881045) (lf 712787) (lf 25502253148)) (node (lf 7969822190145161576596) (lf 4228358187) (lf 123709622493385) (lf 3178785)) (node (lf 1008911880453079192) (lf 4765294659) (lf 123710025179297) (lf 3359067)) (node (lf 368683) (lf 8560262142083443769480) (lf 1630363545496010794) (lf 109962437656616))) (node (node (lf 10182981046451145187346) (lf 104465954168998) (lf 1761367) (lf 17249018097)) (node (lf 6241624093) (lf 4362575925) (lf 6241804315) (lf 3244337)) (node (lf 99517413499043) (lf 112713432342723) (lf 1892455) (lf 3359083)) (node (lf 3288719399) (lf 15906480331) (lf 62129856897103) (lf 131953475846196))) (node (node (lf 47832447000599) (lf 35737953542185) (lf 122060220711062) (lf 3350935)) (node (lf 6375596055) (lf 106115691372703) (lf 53332555767837) (lf 3408193)) (node (lf 100617059377319) (lf 12027736550504854511682) (lf 130857387475110) (lf 3375481)) (node (lf 62125695688745) (lf 14966989007) (lf 132507192107217) (lf 131954281152576))))) (node (node (node (node (node (lf 1335443) (lf 1638472) (lf 1335443) (lf 1335443)) (lf 11216124826914795126824) (lf 16040714439) (lf 141303419314353)) (node (lf 10256777044239291965458) (lf 66524279119897) (lf 48934106603545) (lf 3547567)) (node (lf 12819095703) (lf 12819292319) (lf 123709890928845) (lf 3178821)) (node (lf 127005875298467) (lf 127007486189767) (lf 66527500755017) (lf 3506553))) (node (node (node (lf 13691617436) (lf 126458870415456) (lf 13691617436) (lf 13691617436)) (lf 450611) (lf 123709085556937) (lf 1693419987324829752)) (node (lf 84628054252196339615170568) (lf 106115288703129) (lf 66526426767385) (lf 3227925)) (node (lf 123705863954589) (lf 141300197728441) (lf 14967038159) (lf 3391829)) (node (lf 128104984289447) (lf 128106595147973) (lf 136904835670185) (lf 109961363914776))) (node (node (lf 10403094675) (lf 846777897163456660) (lf 1744981) (lf 208914457788476)) (node (lf 253979) (lf 1548349) (lf 136903762026649) (lf 3227941)) (node (lf 6644080675) (lf 6644359235) (lf 9445746397716005191888) (lf 3408225)) (node (lf 7315267629) (lf 614467) (lf 893005) (lf 126455112319016))) (node (node (lf 117110136283283) (lf 1515577) (lf 12617969311018801217558) (lf 17248821441)) (node (lf 14832378013) (lf 106115557138589) (lf 1810525) (lf 3359031)) (node (lf 30239321546787) (lf 116561655931074) (lf 13208337187768711561254) (lf 3441009)) (node (lf 91277957943850287122169894) (lf 15906480325) (lf 132507192058031) (lf 123157516910646)))) (node (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 132504104607919) (lf 53331750412361) (lf 9445818464107209818288)) (node (lf 100615985504407) (lf 66524279021593) (lf 66526426882121) (lf 3244301)) (node (lf 1318945) (lf 35738221944865) (lf 1826911) (lf 3227975)) (node (lf 1035927981531652258) (lf 127008023044291) (lf 66528037642281) (lf 3375485))) (node (node (node (lf 1695903) (lf 1966192) (lf 1695903) (lf 1695903)) (lf 417811) (lf 1008921229322191048) (lf 140754200363224)) (node (lf 84122774184073) (lf 136901614280857) (lf 119311441764505) (lf 3227927)) (node (lf 106113677893785) (lf 141300197630113) (lf 12986944728738600517712) (lf 3539285)) (node (lf 101716705222793) (lf 128106595147913) (lf 7449976907) (lf 1245208))) (node (node (lf 46730922074131) (lf 11437260579666835947558) (lf 12544200348022960848916) (lf 17248936159)) (node (lf 1946378261) (lf 4094074925) (lf 136903761928345) (lf 3408169)) (node (lf 11476967587) (lf 1613893) (lf 9445746397715736690848) (lf 3514795)) (node (lf 12685025453) (lf 5436448837) (lf 16108069068) (lf 105565196386356))) (node (node (lf 117110136348821) (lf 66524279136309) (lf 122610110881943) (lf 141303419248833)) (node (lf 1302559) (lf 4362592311) (lf 6510321693) (lf 3506487)) (node (lf 56628540153895) (lf 47833655337027) (lf 131407277777063) (lf 3359091)) (node (lf 12819226795) (lf 6376005711) (lf 16040911023) (lf 136351656640566)))) (node (node (node (node (lf 13423018121) (lf 131955623329876) (lf 13423018121) (lf 13423018121)) (lf 132504104607913) (lf 62128917192777) (lf 811059)) (node (lf 118209782145171) (lf 136901614297269) (lf 66526963769429) (lf 3211535)) (node (lf 53328528777241) (lf 11806208974138999439392) (lf 53332690001951) (lf 3424585)) (node (lf 89464347826474012186542088) (lf 1035945575865442498) (lf 132506789404873) (lf 3473789))) (node (node (lf 1812111379) (lf 11363464596172608782356) (lf 696403) (lf 1153058409375531192)) (node (lf 119307280507017) (lf 136901614182553) (lf 136903762043081) (lf 3424537)) (node (lf 864779649745649816) (lf 9445602264933595480224) (lf 12986944727638820388896) (lf 3473751)) (node (lf 8560118005452542083208) (lf 7969930299079227113608) (lf 7449698347) (lf 98967321215016))) (node (node (lf 46732801155093) (lf 105015777091751) (lf 118761551593620) (lf 1958079)) (node (lf 6241394717) (lf 499741) (lf 6376104019) (lf 3522857)) (node (lf 1315075283132653602) (lf 46734412161093) (lf 6913024035) (lf 3457383)) (node (lf 15906349229) (lf 100344827939109294114947140) (lf 7584211047) (lf 123157382692916))) (node (node (lf 1237015) (lf 31339772715033) (lf 122060287959190) (lf 3219847)) (node (lf 6375612447) (lf 4228309039) (lf 761933) (lf 3522875)) (node (lf 96218610196643) (lf 56630687899719) (lf 130857454854310) (lf 3506547)) (node (lf 8781505959783715651750) (lf 100949364644900102929465414) (lf 13577312605488510992432) (lf 123158187999296)))) (node (node (node (node (lf 147339658756124) (lf 126458199326806) (lf 147339658756124) (lf 147339658756124)) (lf 3691421747) (lf 123709085573325) (lf 66527500640313)) (node (lf 963870386419851410) (lf 101717107875993) (lf 66526426865689) (lf 3326223)) (node (lf 10625756950164884652056) (lf 106115691389105) (lf 15101321431) (lf 3359055)) (node (lf 92919941079177) (lf 44535120453641) (lf 128108608430249) (lf 92369177608216))) (node (node (lf 3422740499) (lf 103366442524836) (lf 5839151171) (lf 25502253116)) (node (lf 7969822186296669536392) (lf 4094058523) (lf 136904298930389) (lf 3211553)) (node (lf 1008911880453062808) (lf 5033730115) (lf 141302345490641) (lf 3391835)) (node (lf 385067) (lf 8560262142083443753096) (lf 1630362445313294378) (lf 116559507521576))) (node (node (lf 10182981059645553156114) (lf 104465954168982) (lf 52232641372183) (lf 17249018081)) (node (lf 10537361557) (lf 4362575917) (lf 1558297154291384394) (lf 3375413)) (node (lf 99517413531813) (lf 117111478853827) (lf 56631493189671) (lf 3391851)) (node (lf 4228259887) (lf 14027432133) (lf 62129856897071) (lf 105565330604086))) (node (node (lf 47832446984211) (lf 35737953542169) (lf 1777753) (lf 3416479)) (node (lf 6375858207) (lf 12953575607) (lf 6510321741) (lf 3440961)) (node (lf 127005338443943) (lf 113812943986883) (lf 1908841) (lf 3408249)) (node (lf 62126769446959) (lf 16040730831) (lf 132507192074449) (lf 136352327729216))))) (node (node (node (node (node (lf 1597587) (lf 126457259802696) (lf 1597587) (lf 1597587)) (lf 106114751783085) (lf 16040845519) (lf 9445818464107210014928)) (node (lf 87421443301523) (lf 35737953443865) (lf 53332287348809) (lf 3383707)) (node (lf 14966579351) (lf 864796144030826654) (lf 123709890928797) (lf 3227973)) (node (lf 127005875364007) (lf 127008023060679) (lf 66527500754985) (lf 3539321))) (node (node (node (lf 647199) (lf 131956428636256) (lf 647199) (lf 647199)) (lf 3691405347) (lf 132505178579145) (lf 1693419987324829752)) (node (lf 84628054252200188107210760) (lf 136902151184565) (lf 123709622509781) (lf 3277077)) (node (lf 106113677910169) (lf 106115557105825) (lf 14967038111) (lf 3424597)) (node (lf 128105521160359) (lf 110514274869385) (lf 1117024664621465768) (lf 116558433779736))) (node (node (lf 84672462880915) (lf 1499191) (lf 12544200349672429731908) (lf 2105583)) (node (lf 221203) (lf 4362575925) (lf 136904298930377) (lf 3162407)) (node (lf 3422871587) (lf 13356277955) (lf 8302034753247350751392) (lf 3440993)) (node (lf 7315234853) (lf 113813212455107) (lf 892973) (lf 131952670539816))) (node (node (lf 99516339658901) (lf 35737953558581) (lf 12617996333166656798742) (lf 141303956250849)) (node (lf 12684861589) (lf 105565801250972) (lf 6510321749) (lf 3408183)) (node (lf 56627600613411) (lf 116561924366530) (lf 13208364209916567142438) (lf 3457393)) (node (lf 11879702695) (lf 15906611405) (lf 16175194319) (lf 1490998)))) (node (node (node (node (lf 40134926082057) (lf 123159530176596) (lf 40134926082057) (lf 40134926082057)) (lf 106114751766697) (lf 62128917192783) (lf 9445818464106941382832)) (node (lf 118208171548823) (lf 106115288719541) (lf 48934106505241) (lf 3260685)) (node (lf 53328528793625) (lf 11806208975238779568176) (lf 6510338135) (lf 3342663)) (node (lf 1384489) (lf 127008023109831) (lf 62129453998121) (lf 3391869))) (node (node (node (lf 1695919) (lf 2031736) (lf 1695919) (lf 1695919)) (lf 1482805) (lf 1080978823360118984) (lf 140754200363192)) (node (lf 101715094462613) (lf 106115288604825) (lf 123709622509769) (lf 3277079)) (node (lf 123705863938201) (lf 7121298999747529801888) (lf 12986944728738600517664) (lf 3359063)) (node (lf 6789194545579406164104) (lf 128107132035269) (lf 7315677259) (lf 126454038577176))) (node (node (lf 46732801122323) (lf 11437260579666835947542) (lf 12544200349672429617172) (lf 17248936127)) (node (lf 4093878299) (lf 4094074909) (lf 8265118743802991411352) (lf 3424553)) (node (lf 1351717) (lf 42336097181763) (lf 9445746396616225063072) (lf 3539297)) (node (lf 15906250925) (lf 6241755205) (lf 16108069036) (lf 109963242962996))) (node (node (lf 810733705035423890) (lf 35737953558569) (lf 119311441649815) (lf 3162371)) (node (lf 2214846491) (lf 4362592303) (lf 6241820749) (lf 3522871)) (node (lf 56628540137507) (lf 56629748359235) (lf 128108608413863) (lf 3391859)) (node (lf 12819226791) (lf 5302214727) (lf 1080995317645164718) (lf 109964048269376)))) (node (node (node (node (lf 13423149193) (lf 136353669906516) (lf 13423149193) (lf 13423149193)) (lf 864788446912544936) (lf 12396716465226540220488) (lf 679987)) (node (lf 118209782210711) (lf 106115288719529) (lf 53332287332377) (lf 3244303)) (node (lf 53330676293661) (lf 106115691421873) (lf 6376054863) (lf 3457353)) (node (lf 89464347826477860678582280) (lf 1646665) (lf 132506789404841) (lf 3506557))) (node (node (lf 3422724115) (lf 11363446580124630417428) (lf 5704933443) (lf 1153058409375531192)) (node (lf 6789122479188201341064) (lf 7084382990303170461848) (lf 119311441666201) (lf 3490073)) (node (lf 1008894837821505688) (lf 9445602264933327044768) (lf 123710025212065) (lf 3490135)) (node (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 1630363545496207434) (lf 100066832859176))) (node (node (lf 46732801187861) (lf 101717107859607) (lf 120960574849172) (lf 1827007)) (node (lf 4093878293) (lf 35738221977645) (lf 6376104011) (lf 3457327)) (node (lf 1315079681447600162) (lf 1459208065542299714) (lf 811075) (lf 3506535)) (node (lf 8707709976289488486564) (lf 14027432139) (lf 7584211023) (lf 1474612))) (node (node (lf 47830433718291) (lf 66524279136297) (lf 118761685827734) (lf 3227907)) (node (lf 4228112411) (lf 4228309023) (lf 761885) (lf 3350935)) (node (lf 100616656707747) (lf 56630687948871) (lf 1071984270166769830) (lf 3539315)) (node (lf 1450033) (lf 14027448523) (lf 13577312605488242360368) (lf 1572928)))) (node (node (node (node (lf 1417373) (lf 131955757547606) (lf 1417373) (lf 1417373)) (lf 434227) (lf 123709085573321) (lf 206716307046488)) (node (lf 1253401) (lf 136901614297257) (lf 66526963769417) (lf 3490067)) (node (lf 10625756967207516225564) (lf 106115691389089) (lf 123710025162911) (lf 3178833)) (node (lf 128104447402149) (lf 99135754527523827993837576) (lf 136905372803273) (lf 98966247473176))) (node (node (lf 3422773267) (lf 103366442524820) (lf 5839151123) (lf 25502122044)) (node (lf 7969822190145161576584) (lf 1414164371881738282) (lf 123709622493337) (lf 3277089)) (node (lf 1335331) (lf 5570601027) (lf 123710025113761) (lf 3440987)) (node (lf 352291) (lf 1663051) (lf 1941613) (lf 117659019165736))) (node (node (lf 99516071190675) (lf 101167352037526) (lf 12617996333166656897094) (lf 17249018049)) (node (lf 12684861595) (lf 4362575901) (lf 1558297154291384346) (lf 3391797)) (node (lf 94569275629730) (lf 117111747289283) (lf 61029808136231) (lf 3457387)) (node (lf 3154468903) (lf 14832771277) (lf 7449927727) (lf 109963377180726))) (node (node (lf 47832447049751) (lf 66524816023605) (lf 53332287348821) (lf 3449251)) (node (lf 10805829783) (lf 12953575599) (lf 6510321693) (lf 3473729)) (node (lf 127005875314855) (lf 118210990497987) (lf 66528037642343) (lf 3424633)) (node (lf 62126769446957) (lf 14966972619) (lf 132507192074417) (lf 116561655005256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x205c410847f1051 0x125424188189067 0x2034244880e906b 0x208a419c833106a) (w 0x20b241ac81b0912 0x20de417882b0afe 0x20e613682730f99 0x20ee244848d1005)) (q (w 0x20ec40c849f1001 0x1f7414487b69077 0x20fe13f87dc907b 0x902420c06b08a9) (w 0x15fc310484382b2 0x211e0488476908b 0x1dea424c29d017d 0x1e4a425c76d0f36))) (q (q (w 0x213e31d884d8cfe 0x1a52428c6950051 0xc01486730f16 0x21560b7817110a7) (w 0x18f242bc38708e5 0x1e6c372485985b6 0x19bc3c4868890b7 0xa42ec003003a)) (q (w 0x19c4027866f8cde 0x21862ea856290bf 0x19d600e86750d15 0x1a1c391468b8d2a) (w 0x19f439284488d2b 0x11f4239883290c7 0x19c4382835690cb 0x1cba433c0290d26)))) (q (q (q (w 0x5b412646958d2a 0x21ae03d824e90d3 0x1d52436c0490891 0x21be37587558ed2) (w 0x215603f807d10a9 0x21c63a8879b0d95 0x1d6a439c1f30061 0xc23adc78d0f36)) (q (w 0x101401848758bc6 0x101443948778bda 0x21e6255847490e7 0x114a43dc2e30049) (w 0x132c318487d80ca 0xb44119487f8cba 0xa5412f4881843e 0x12bc28e854c9107))) (q (q (w 0x12a423b48858cca 0x145c1bb845e910f 0x1de438648898876 0x18ba445c6970e1b) (w 0x1582446c2a70cd2 0xdde1bb845f07e6 0x223e34087830c4d 0x1b4c38cc6830e31)) (q (w 0x223e44786d09123 0x18c2449c387110d 0x1a1c37848958536 0x225e14d862e8de3) (w 0x1d9244cc4eb0c7d 0x18ca3b2c77f0f02 0x1e44392489b8556 0x227e3a686e2913b))))) (q (q (q (q (w 0x1a0c39548a18e56 0x22962f480309147 0x1c9433e877d0c45 0x22a610a8338914f) (w 0x11d2447c88f0329 0x972455c4a70a3a 0x19f43a948ad851e 0x22c6153862e915f)) (q (w 0x18ca459c4ab0c61 0x19ac31648b58956 0x19f43c7863e916f 0x22e63c8878e8cfb) (w 0x22f631f88bb8efa 0x166c45fc2b10c5d 0x230e1af84509183 0x186436e879b0ed9))) (q (q (w 0x1a0634086d0918b 0x972368c2cb0c7d 0x85419b48c7852a 0x232e1e3834a9193) (w 0x1bf2466c5a51135 0x1dfa467c77f0f02 0x1e6c37c48d18cfe 0xd8422846f98dca)) (q (w 0x23562cf862c91a7 0x1e1435bc74d0d6d 0x1b2e42d86ca91af 0x18c236fc7910dbd) (w 0xa5431848d9854e 0x23762c9862c91b7 0xc233fc67f0e8d 0xe1c2b948df83de)))) (q (q (q (w 0x238e0bf857491c3 0x1b82472c84d0e4d 0xbf4456484d909a 0x23a6426863e91cf) (w 0x1b52367c7810d9d 0xa5431946d58d0a 0x23b61a3839291d7 0x1c9639287910e89)) (q (w 0x1c463a8879b0e21 0x19ee014867b0d39 0x1a761518215065d 0x23223a8c2a31151) (w 0xdd42b048a98546 0x23c63cd872e91df 0x652479c69508bd 0x1cca438c56510e2))) (q (q (w 0x58c12f47338f02 0x23de156862e91eb 0x15d247cc2ad0c61 0x22743be48fb82c6) (w 0x23fe2f1857291fb 0x1c5a480c38308f1 0x5d40da47178ed2 0x24163be861e9207)) (q (w 0x181a483c2730c45 0x15d2484c61103d6 0x179443a490b8b2a 0x243628d854490eb) (w 0x15ca487c4ad08ed 0xe142b949118bc2 0x2456264854c9227 0x245e1578133017d)))))) (q (q (q (q (q (w 0x24662f384210c1d 0x246e07f81050669 0x247623a83a908f5 0x183a48fc00f0151) (w 0x163c3e149218bca 0xd9a491c82d100a 0x12c440d492587c6 0x24a61f385d0924f)) (q (w 0x96a47fc38f11fd 0x60c2ba492b852e 0x5fc0db492d8bca 0x902498c297125f) (w 0xd9a499c14b04ae 0x8d21a4c34907b2 0xb6c31f43d980aa 0x24de17e8336926b))) (q (q (w 0x24e63c288a30891 0x19ba49dc37508bd 0x154224466f8ce2 0x1dfa49ec4330ce3) (w 0xa14311484f909e 0x1a26344801c927f 0xc4a4a0c59d0ae5 0x93a4a1c11105e6)) (q (w 0x1ec1284945843a 0x252603d8464928f 0x19ca345c68b0051 0x89430c46738f16) (w 0x1b943cd86b09297 0x13941a684568d63 0x2536176824e8dcb 0xa3c19c494f80f6)))) (q (q (q (w 0x254e20a85f892a3 0x93a4aac4150be5 0x1a143804957844a 0x1c060c285788d0b) (w 0x18924acc1850af5 0x1122425c6191096 0xaac317495b8866 0x257e287852c92bb)) (q (w 0x17d24b0c433088d 0x1ec23149638402 0x259e2c8862492cb 0x14ba4b4c8f10ef5) (w 0x1d0c297496b8232 0x118c343c72f0d0e 0x65a397c07b0232 0x23cc4ad496d8402))) (q (q (w 0x25be162863e91e7 0x14bc33fc67f0efd 0x1dfe14581190c46 0x25c639887910edd) (w 0x25ce39b874d0dd9 0x1a0e4a986830ed5 0x25d624e828b0c45 0x18924bbc091017d)) (q (w 0x24e624e80551272 0x1ba2453c8a70891 0x22bc3b746e98f02 0x22be0b686190ac6) (w 0x124c4bcc4150a59 0x25f60b6856292f7 0x25aa11bc055046d 0x19fc30f497f892e))))) (q (q (q (q (w 0x222e44580289303 0x23e24c1c4950c3d 0x128c3bf49858972 0x243e048890e8eff) (w 0x8ca341c6830e95 0x127c2964987843a 0x127c2c58981082a 0x17542a885609303)) (q (w 0x262e1c385a69313 0x1d124c6c2a1017d 0x14bc31f898f9172 0x264e42786209323) (w 0x1d0a4cac06b0181 0xb4431f499791e2 0x266e14d83369333 0x16e24cec43b12c9))) (q (q (w 0x170431d499f8eb6 0x1d2e3a6874a9343 0x464297867f0c4d 0x268e1ba84648cff) (w 0x93234bc6970051 0x8d24d2c24f10aa 0x111a395c72b113e 0x1d9a44fc61f11fa)) (q (w 0x10ec49d49a78ed2 0x26ae25286269353 0x25e24d6c1790ae9 0x269c37f4979890e) (w 0x26be3aa87348dff 0xdd44d8c45f0ac2 0x26d6157832e9367 0x215a377c7030ddd)))) (q (q (q (w 0x1e0438a49b78952 0x26e633488d88e2b 0x18c24ddc66911b9 0x1e0435a49bd8cbe) (w 0x1c9e3c087268d6b 0x26fe31d88e5088d 0x256a2fcc2010bf1 0x10c04e49c18142)) (q (w 0x1aba4e1c0bf0182 0xa404086990ec2 0x1a4e3c486928d33 0x1abe4a5897112c9) (w 0xc24a5c10508f5 0x12ac229497185fe 0x271e1818030938b 0xc206fc0df0049))) (q (q (w 0x12d446a49c98a4e 0x82c2f4860e9397 0x1dbe3b78618939b 0x25724e7c791086a) (w 0xbb412649d18b42 0x275613789d3844a 0x9721f0c3e10859 0x1c24ebc2fb011a)) (q (w 0x39e120823d01ce 0x17ca4b0c47f12c1 0x10542ea85810b82 0x276e32d862c93b3) (w 0x2776192831b04b5 0x11924efc3eb08bd 0x14ba4f0c07b091e 0x1d1c27f863f01a6))))))) (q (q (q (q (q (q (w 0x42443c49e38f26 0x61413149e5820a 0x27a60bf825a93cf 0x173a385c7890e15) (w 0x9422e6c5cd0046 0x22e43b145cf88ba 0x27b62fa863d13d7 0x27be336842b0c1d)) (q (w 0xc24f8c0ff0061 0x38c09b49f3820e 0x27de19b833113eb 0x151a4fcc14b02c1) (w 0x1e3c31e49fb884a 0x13ac31d478f8f22 0x27fe00880b693fb 0xa383c7790e0d))) (q (q (w 0x22e439846738ce6 0x9444b984669403 0x119e10e807b04d6 0x1d9e3b387690e91) (w 0x18f22a1c5430c21 0xb8411a4a038b82 0xcec1ac42e180a2 0xa21acc3a10746)) (q (w 0x1e3c3be46938d26 0x1d763c8875c8f1f 0x1b82502c12b0061 0x4406046e18f02) (w 0x28263c78622940f 0x21aa3afc7690ebd 0x441dd4a0b84d6 0x18241fe8610941b)))) (q (q (q (w 0x6dc0e989f8941f 0xe3c2bd49f98372 0x284e0a5818c9423 0xc4250ac011017d) (w 0x275a50bc11904fa 0xa1449c49d78532 0x19de33b80029273 0x72001c6790005)) (q (w 0x1a3400e46798d1e 0x76348801c8d1b 0x102014c69b0051 0x1b5c0f240418d3e) (w 0xf5638d83d483cb 0x18621fac71d07e9 0x1db430c468f8ee6 0x1a6e3b886188d23))) (q (q (w 0x186234fc7750c31 0x1da40f246198eee 0xf563b483d483cb 0x10236bc74d0e6d) (w 0x1c0c35c40418e9a 0x1bd638186f48d73 0xfd2381c79b0e75 0x1e6c34843f58f36)) (q (w 0x1bce3c886f28d23 0x1dba38dc7910e79 0x1e0434d471d8f22 0x1aa63c486a88d37) (w 0x1a8a363c7890d8d 0x1e2c36146a38f16 0x1a963bc86a48d87 0x1b12356c7790d59))))) (q (q (q (q (w 0x1de433b46c58ef2 0x19e63b086788cef 0xa014c7410051 0x1bdc00e40038dee) (w 0x93437c830e803b 0x894176826f02da 0x46414383148def 0xbb4137830e8e6f)) (q (w 0x1cf62cc86328e77 0x7440af47418982 0x1943a6c241047e 0x1f9c15087ac8ec3) (w 0x1db62c686208ed3 0x1d823b7c9990fad 0x25412e4761800a 0x115407484508ee3))) (q (q (w 0x208c25187ac81d3 0xa1c13787a08ee7 0x1edc138879c8eeb 0x163441747758eea) (w 0x1ecc250880a8eef 0x128c3d247799052 0x12943d547819006 0x1de63bc8781093e)) (q (w 0x20b23c0c1070135 0x17542db47898b82 0x1ebc4ec87a48f17 0xffc1a547918f62) (w 0x16542b943ff8806 0x27660c1857a8f37 0x666146800f0331 0x286603682e5047d)))) (q (q (q (w 0x286e17682cb061d 0x28761fd84030775 0x93250fc5251391 0xa0c3e64a21844a) (w 0x9fc3da4a238f72 0x118a511ca230512 0xa0c3eb4a258876 0x1aec08d4a278f86)) (q (w 0x28ae287881a9453 0x143c4064a2d9046 0x143c3e94a2f901e 0xde4001870e9463) (w 0x19e435f400387de 0x1a5a519c11b0e1f 0x15541bc46ad8d5a 0xd5c382870b0cde))) (q (q (w 0x28d6150862e8e0b 0x1c1251bc2b30c61 0x111c0278399079a 0xe661a283eb0892) (w 0x206a1f5c2010ded 0x204441186f788fe 0x28e62cc862c8e0b 0x28da51dc6a50d19)) (q (w 0x31c42e4a37898a 0x28fe1508630947b 0x164c3174a41898a 0x18de15986369487) (w 0x2916100827b061d 0x291e23f84870ffd 0x291c40784811005 0x29264cb8978948f)))))) (q (q (q (q (q (w 0x292e3c2874b0a59 0x8ca526c2010e6d 0xb361668a4f82a6 0xc3a528c09104b9) (w 0x10442964a538402 0x59c429441189d2 0x110438e44e982d6 0x11d252bc55714ab)) (q (w 0x296e2568a598122 0x29760078119014d 0x18b252fc5911009 0x110c33b4a618956) (w 0x19c624b867094c7 0x299620a84a10a59 0x18c2166c21f0599 0x15544294a678972))) (q (q (w 0xe8e00783a290a7 0x87c16780570469 0xb1c0888310859f 0x29ae219846294d3) (w 0x299a536c4cd1471 0xa6c3d04a678566 0x12d451c4a6f8566 0x29ce24a862294e3)) (q (w 0xd4e21b8353088d 0x2a1a0c3410e39 0xe3c018443786fe 0x12dc1c3847694eb) (w 0x28fa53cc09114ef 0xbe40184a7b8972 0x1a241a9867294fb 0x29fe2ca88e086a7)))) (q (q (q (w 0x2a2540c1190f3d 0xd4c4284a8380a6 0xfc422f43538d26 0x2a163aa868e87e3) (w 0x2a1e21c804f0891 0xc2544c3f90c0d 0xec2314a8b93ae 0x54442e403b887e)) (q (w 0x2a3e14d87f6951b 0x2a4625584c50f51 0x2a4e3cb874b0a5d 0x24fa51dca3b00b5) (w 0x1314318493f8946 0x46c34986ba952b 0x2a5e07280c08d77 0x34634980d11451))) (q (q (w 0x28a616581190621 0x96a54cc21f05c1 0x61c2bd41818302 0x2a760c2800a9537) (w 0x285a54fc0c309bd 0x104c3874aa1858e 0x14bc29680f10236 0x1c3e2768a9e8237)) (q (w 0x266254fc38d0015 0x2a8e27c8a731176 0xd8a552c2830f85 0x2912553c347074a) (w 0xb3433a4a45858e 0x215a554c2811532 0xd141bc4aab896a 0x24425c898c868b))))) (q (q (q (q (w 0x1cf6266873c931b 0x117a556c59911c1 0x25e44024aaf8866 0x2ace27589989563) (w 0x2ad64cc898f0a59 0x8d255bc43d08bd 0x21344cc4ab9909a 0x2aee45c86e6909b)) (q (w 0x2ada55ec4a908a1 0x1a143a74abf86da 0x4343a585309583 0x2b0e54989988a63) (w 0x29f2562c16d1441 0x4641894a7d85f6 0x2540054ac7850e 0x1c9c4e08a6a9593))) (q (q (w 0x172c31e49c18e66 0x10443444a6b85a6 0x18fa565c74713c6 0x2b3e27f8acd85aa) (w 0x1ff242bc4af10ad 0x2962568c28304f6 0xb141994ad38966 0x2b5e00e872095ab)) (q (w 0x10256cc5510e39 0x10d410f804f018e 0x147c28d803095b7 0xf6613e83d895bb) (w 0x1a7a56fc1330a91 0x1bd43cc4ae19146 0x1e3438184dc95c7 0x2b9e1c1803095cb)))) (q (q (q (w 0xcca574c48d0c3d 0x1df43104aeb8266 0x2bbe214854e95db 0x2082578c4bd1129) (w 0x23b2579c4a5091e 0x2bde23b8af58806 0x1882486c4231219 0x15444304af98b22)) (q (w 0x2bee00883b890c3 0x8d257eca1910f5 0x1192111c04b0446 0x9421b6c43d06da) (w 0x21420f0c24f03c2 0x197c53340fd81fa 0x8d4450844895ff 0x96a450c2d109e2))) (q (q (w 0x40c09a4b01852a 0x2c1630a82329607 0x2c1e16f81130629 0x1d962f987650c41) (w 0x24f2584c2cb07d5 0xd1c1ca4b0b890a 0x2c3e3778618961b 0x94a588c59f0779)) (q (w 0x1bbc0cb80a70616 0x1cd439c86810d72 0xdd42c4800f13c2 0xe82129c16d00f6) (w 0x162400785650e22 0x26bc2b2430b86ea 0x8fa388c4650d73 0x2c561568b1380d6)))))))) (q (q (q (q (q (q (q (w 0xc4258bc1030271 0x1a543384b199582 0x1a5623f843312ca 0x18ca58dc6910f19) (w 0x263c3224b1d8b4a 0x2c7e08c82db0a6a 0x4e2392c7250a5d 0x2c8606080bd01fe)) (q (w 0x1cea591c3751311 0xad4318473b8402 0x19ac46c4b258972 0x6e2593c4b111b3) (w 0x41405b4b29842a 0x188c45d89349657 0x5ec17c8260965b 0x2cc61688a08965f))) (q (q (w 0x11d2599c50f12f1 0x34c1874b35896e 0xbc453443138626 0x17542a888ae94d3) (w 0x2cde348877a915f 0x2782450c0551141 0x1fc2314b3986ea 0x2cf6159887e9677)) (q (w 0x228259fc31f0a91 0x1bbc12848a1886a 0x2d0e45d8a729683 0x11925a2c4830c45) (w 0x2d263118b4792d2 0xb145a5c4e50c7d 0x2d3e55c863c969b 0x2d46334859f0c69)))) (q (q (q (w 0x1ac605286b104a1 0x154242872b1279 0x24f62d082b68e57 0x8d437087931269) (w 0x2d4e16d805509f2 0x2725aac59b0c65 0x233c1884b5781fe 0x54c54648cf8c46)) (q (w 0xbcc03f824e951b 0x15d25acc21d04ce 0xb5c5274b5b8b2e 0x17de20a85f685af) (w 0x199c46e4a4f8402 0x10d4278844896bb 0x2d86278863e96bf 0x105a5b1c35110b9))) (q (q (w 0x1c725b2c53507da 0x1bea21cc2290872 0xb6c4f64b679172 0x7bc0c54b698402) (w 0x26be4d7846496d7 0x86a5b6c1350a99 0xbf44f44b6f83d2 0x10ec287846296e3)) (q (w 0x12f432e863096e7 0xdbe1b7839e96eb 0x23d25bbc4230c0d 0x3fc19b48f580ea) (w 0x2dee0f3833696f3 0xdba5bec09704c5 0x143c22f436f801e 0xdd45c0c43b16ff))))) (q (q (q (q (w 0x2e162cb88e29707 0x2bc2426c84d1101 0x168431a4af18cd6 0x2e262638b50970f) (w 0x28e2225c8fd0895 0x131c31648fd898e 0x1ec0514b8b8b3e 0x191616d86448147)) (q (w 0x2e207ec3ed01f9 0x2cdc30f4b8d8986 0x2ade19d8ab6966f 0x20725c7c1ff0d15) (w 0x13ec2974ac5958a 0x99c1264b91822e 0x89c33b4b93843a 0xe0454e44398872))) (q (q (w 0x153a54ec5750ae6 0x18425cac42b0cda 0x197c4604b97842a 0x2e661c085789183) (w 0x14bc20680d30d15 0xcc25cdc4110a5a 0x925cec6690426 0x19a45ce83330246)) (q (w 0x2e760be85748247 0x12ec2a24b9f8b2e 0x179456e4ba18856 0xe1c257857308e6) (w 0x11045314ba38b2a 0xf9c075802494c7 0x2e9e2558450974b 0x226a4d9c48f1365)))) (q (q (q (w 0x2dac12e4ba98b36 0xa7c3174bab84be 0x18225d7c5a1175b 0xa3c11f4bb1842a) (w 0xeec58683bc9767 0x2ed60358452961b 0x21aa5dbc73112c9 0x26825dcc71d0dce)) (q (w 0x13e44d04bbb9172 0x2efe5b38310977b 0x105a4dfc5c1137d 0x69c12e441795ae) (w 0x71418741a784c6 0x90402180e695af 0x16042a889b29783 0xfb41f985f29367))) (q (q (w 0x2f16165863c9787 0xfc25e3c14f0329 0xa5c4f443f187e6 0x172c0ff85f487e7) (w 0x7f60fe8b8e9793 0xd562808355088d 0x57a06ac0d50621 0x72418a45018296)) (q (w 0x87450541c5838a 0x94436581949417 0x242e2f0890a8d97 0x9425c7c2fd1255) (w 0x241b34bcb843a 0x140a580e6979b 0xc540ee8204979f 0x1ac50341dd8622)))))) (q (q (q (q (q (w 0x255a102c2a90986 0x25a45b9495785da 0x1403949698c3e 0x2f4e0bb825a97a3) (w 0x18da5eac65f146d 0x197c3164bd78cd2 0x2f6e5a0875897b3 0x9025eec2d10c79)) (q (w 0x1cea5efc06b0552 0x9ac11a4be18596 0xb445a74be380aa 0x2f040028baa97cb) (w 0xa4c12f4be781ce 0x99c4c34be98122 0x13e44b0498785b6 0xb14024823e97d7))) (q (q (w 0x2fbe1128ad897db 0xa3c5f8c2fd04b5 0x244e489803097e7 0x2fd61dc83f90779) (w 0x2e7a597c297165d 0x16045914b9f8bca 0x6662c881989647 0xb5a001c3430005)) (q (w 0x9f45a942d784f6 0x19fe145867e96a7 0x2282185c48f0615 0x17544d948a1843e) (w 0x270624289c09367 0x10e2129c26f04a5 0x128c33f44398c2a 0x94e24782528cff)))) (q (q (q (w 0xe62457c583115d 0x25c23a43998c26 0x2fe60f8803097ef 0x6e25fdc011036d) (w 0xc144e34bfd8022 0x2ffe0828872938f 0xd9a600c1e9036d 0x300e1dc83bb07ba)) (q (w 0x4405e4c05872a 0x4ee09c813b01c2 0x19c2603c17b04b5 0x302624b81190e4a) (w 0x11d2605ca851311 0xf5c2184c0d811e 0x13c44074c0f87ee 0x28a2609c4eb1823))) (q (q (w 0x1e7c60ac27105da 0x18ea60bc7cd0f96 0x306e2198c199636 0x257a4a6c2671299) (w 0x8943e5495f88fe 0x307e0c38574983b 0x6d2610c4b108e5 0x5ec4954c2382f2)) (q (w 0x309e2178544984b 0x25c2614c0870015 0x168c30849718602 0x10e621c871c9857) (w 0x22e4616c5c11789 0x4cc2a64c2f8efa 0xb740ff830e9863 0x273e11289ce83ff))))) (q (q (q (q (w 0xc4a360c6c70d81 0x4ec05f46c783ee 0x2fee2d18bfa9867 0x182a61ac38308e5) (w 0x38409a4c3783d2 0x30ee003809a9873 0x2e1a61ec09504c5 0x15925c3c2b10cd2)) (q (w 0x1aaa61fc16d0b12 0x121c49d46a38d46 0x141428380248d57 0xdcc20683a09883) (w 0x310e0218098881b 0x27ac2f94c4588ea 0x312641b861e988f 0x97c2bc8bff0ae9))) (q (q (w 0x11ec25b809897ff 0x13340094c4b88e6 0x31362cc83b70766 0xb9a627cb671789) (w 0x2bf4628c1d101d6 0x188257ecb130482 0xf7c2174c2f985e 0x30ba217c5490a9a)) (q (w 0x5b44124c2f84e6 0xa745284c538fca 0x315e0e8816098ab 0x268a57ec06b15f9) (w 0x120c30f49a3891a 0x316e13f884498b3 0x115262ec0e31625 0xa744bb4c5f895a)))) (q (q (q (w 0x15cc1c288de92ef 0x15da485c5e11216 0x16542f18c61870a 0x3196273882898c7) (w 0x161e3e185871055 0x1fca56bc1c915ad 0x1a2a633c7bf0512 0x56411e4c698782)) (q (w 0x31b645c889898d7 0x96a5bac2a716e9 0x31c61818c6f830e 0x276a5c7c17f171d) (w 0x1512639c4c10b3e 0x1f72581c54f1606 0x1e8263ac28b04f2 0x31d663a87a304e6))) (q (q (w 0x1694260829f0c65 0x31e6255847298ef 0x1b060b986c102a9 0x138a43dc2e510f5) (w 0x5fc12f4c7b89e2 0x10cc5a38c5898fb 0x79c10c4b478906 0x77c0e186c098b3)) (q (w 0x17b401841df8282 0x310422946c18bd6 0xfe41c84c7f897e 0x320e0e582189903) (w 0x32162ba81871225 0x321e146800f111d 0x3c31388d70149 0x22e44fe40a5851a))))))) (q (q (q (q (q (q (w 0x1c400f815e8c4f 0xa4460340e781ce 0x6d40e5821a91af 0x31b437d421b836e) (w 0x4da514c2cb1452 0x13ac4c842e585ca 0x31b62f38bf8980f 0x11ea042c0330109)) (q (w 0x4d2644c18714ea 0x17ac5084c8b81c6 0x27b2508c1850062 0xa444f44c8d8402) (w 0x17843318658991f 0x25c2b8847a9923 0x73c10b4c938a4e 0x2a0a64ac60f0c0e))) (q (q (w 0xefc1a54a838226 0x325e0f4860c877f 0xa5c2cb8bff07e5 0xe342bd4c9982fe) (w 0x25c17d82629937 0x327e1828b7c993b 0x328624e84990f49 0x30f43608c9b0015)) (q (w 0x25c3604c3d993e 0x2d6e2f08b5a9937 0x3182651c08d04c1 0x24c1314c618bd6) (w 0x8240d74ca5860a 0x32a62ce8c60994f 0x287c655c17b04c1 0x1154074806e995b)))) (q (q (q (w 0x3a6182803080df 0xb0261ac4a91869 0xb445ee8caf95c6 0x30f423889d89963) (w 0x24d24ecc18704c6 0x16344134c3d89e2 0x297c3e14cb38f82 0x194c4ec803094bf)) (q (w 0x276629385250cae 0x310a522cb671489 0x287c4db4cb58156 0xd261a483b6996f) (w 0x317a51ec0c31479 0x23c0184c5f80d6 0x11cc23a838f1973 0x32f60ae82449977))) (q (q (w 0x117a65fc4ad1769 0x330621d850f0912 0x21ea48ac42b1229 0x5646114cc387c6) (w 0x33161eb834a9847 0x111a663c35b076e 0xbe419b4cc9886a 0x302e2a88c0a9997)) (q (w 0x158a577c66d15dd 0x29a666c16b0bbe 0x333e087852f01f6 0xbd617a82f710a1) (w 0xba217bc66d1861 0x2442618c0210046 0x125c3d44cd18b26 0x1eaa669c819101a))))) (q (q (q (q (w 0x203a66ac47f090a 0x334c66a87a70916 0x90c154807099a7 0x20d44174cd5847a) (w 0x33662a8882a99af 0x20ba635c2ab18d5 0xa945894cdb8c3e 0x337e147823c99bb)) (q (w 0x314c3e04ce190f6 0x338e2a8881298a7 0x1ca672c5510ac5 0x1ce05e80bf01c2) (w 0x1f3a225c44b0c3d 0x339e3ec87d31646 0x202c41084871051 0x19b4306483b9076))) (q (q (w 0x1fdc616882c99d3 0x8043fb4c2d9172 0x33b6235839099d7 0x33be3fb82db0fad) (w 0xd961d2834706c9 0x33c6010802305cd 0xebe1d783dd06d1 0x1d32679c7890c79)) (q (w 0x20e441f4cf5851e 0x1fb413387fc9073 0x5b443047ed9072 0x20fe24988189073) (w 0x8fa4d8c4331361 0xd1c1c84cf78552 0x33ee5f287da99f3 0x2a67ec3a519f1)))) (q (q (q (w 0x34062298cff80ca 0xc404a83890015 0x341623a8d0388e6 0x1f9a683c6691129) (w 0x2a684c7d704da 0x108c0184d0b8086 0x34162538d049a1b 0xb02687c02f060d)) (q (w 0x1fea688c21f058e 0x1fcc3f787f91646 0x1f8c56287be9a27 0x2cfe1908b3e958b) (w 0x345624684830ffd 0x1eb2658c21f1961 0x188268bc7e704f2 0x11c0054d1984e6))) (q (q (w 0x7ce0f98c96808f 0x1fda64bc87b047d 0x34763c98d1b8da2 0x90268fcae3057d) (w 0x120c3d44d218526 0xc842a64d23893a 0xa44120431f863e 0x349618c854c8643)) (q (w 0x349e4cc89a10fb5 0x347e6778d1f1331 0x75a694c5c10fd5 0xd8a0ebc1ed03d2) (w 0xbb43fb41ed8b3e 0x1832696c7e71a57 0x2d5c05e4d2f841a 0x205a3b0c0c10ec2)))))) (q (q (q (q (q (w 0x1dcc41487b3092e 0x1ea424687a496af 0x307610f8c1c9a63 0x1f52691cd231021) (w 0x1fb43eb4d3397ba 0x34d60ae823c8fdb 0x1f9c4168c2f0fed 0x1f5c13682349a6f)) (q (w 0x8943f34d398fce 0x34f617687f09a77 0x17d4675cceb0f85 0x34f669e87e09a7f) (w 0x35063fd82ed0fd5 0x203440786ab0ffd 0x24ec3f446ab9026 0x12143d94d438fbe))) (q (q (w 0x348e6918821102e 0x1e9c3de8a4d0fe1 0x20744b287ae9a8b 0x352629f83349a8f) (w 0x2ed26a5c4030725 0x12444004d4d897e 0x1fea579cd3115e6 0x34c631d85c10da2)) (q (w 0x18fa6a7c08d0061 0x5b44ea4d5199de 0x200441f880c93ab 0xb6c501483f948e) (w 0x17044cf8a02948f 0x17a43318d2e933f 0x288e51186209a5f 0x354e3f3897d0f85)))) (q (q (q (w 0x35561fd84070c19 0x20f413982770f71 0x355e219893a907b 0x260c6acc4991005) (w 0x12044d84d5b8c3e 0x251c3d349b186ea 0x127c40749478fc2 0x187c6ad8d5d8ffe)) (q (w 0x357e13b87e09ab7 0x2014408849b0f59 0x358e10683349ac3 0x1f826b2c8b91a35) (w 0x1ffa6b3c7bd02da 0x1d326b4c80f082a 0x12546ac4d6b854e 0x1ac2694d599aba))) (q (q (w 0xbda6aec45108ae 0x179c32c4d6d8966 0x35c62f3860c9adf 0x7d62f4820d03e9) (w 0x24d26b9c34b0015 0xf3420c4d759402 0x29a1cfc39f0742 0xa343cf40f581ea)) (q (w 0x87c15f44198506 0x3ec07a4d7785a2 0x19ec390839e81eb 0x19ee044800a873f) (w 0x1ffa390c2cb1919 0x323665087a7094a 0x1c72650c075014d 0x4cc48a4d79843a))))) (q (q (q (q (w 0x18fa6bdc66d122b 0x1df445c82df01aa 0x152a06ac7870d0a 0x1840054b4d969a) (w 0x19b4095875080c3 0xabc09983389afb 0x1fbc24c87f09aff 0x19b443d83309b03)) (q (w 0x1f526c1c2150546 0x127c30f4d85843e 0xa8c0ae81ae9b0f 0x362e373824c9b13) (w 0x1a426c6c7231615 0x130c5da4d8f843e 0x384071823e9b23 0x9b613689449b27))) (q (q (w 0x3372653c175194d 0x330e62f8d911986 0x2a08ec0f10239 0x22c0054d9580be) (w 0x36666098d1a9b2f 0x7d26cdcd650ef9 0x25c432c41f585fe 0x367e15783369b3b)) (q (w 0x1f0c3fb89d50fcd 0x368e5e287f69b43 0xbc2f383070cb1 0x23bc40d4da5805a) (w 0x20446ab881a9b4f 0x9243484da99056 0x36a44024dab8aca 0x204c6b389469b53)))) (q (q (q (w 0x27544378c3e928f 0x36b617f86589acf 0x2f143fd4daf8bd2 0x36ce107832e9b63) (w 0x2fa64bc2a3192d 0x69a6dac101020a 0x1fda6dbc031011a 0x15443c54db98596)) (q (w 0xb401585ee8f17 0x10142008d728bdf 0x1f5c13f87f68803 0x37e0e880de9ae7) (w 0x32ba687c02d1a1d 0x8941658bc505da 0x306e27c8c1a995f 0x2a6ddc0070131))) (q (q (w 0x132c51f4dbd8296 0xab426287609b7f 0x1c843f8476180d6 0x311c31d4dc18f7a) (w 0x370e685874c988f 0x23ba6e2c2a71379 0x17046e04a85950a 0x9a414087a09b83)) (q (w 0x2b8657084469b8f 0x2eaa6e4c4cd147d 0x16243e14095812a 0x185c436823e9b97) (w 0x373615a863290db 0x3740384dcf8972 0x33c406f4045808a 0x116022823f0482))))))))) (q (q (q (q (q (q (q (q (w 0x18ca038c4cd0c65 0x74c2a140dd8972 0x52c62b81610672 0x37e10a81b70372) (w 0xeca0b0c4b10c59 0x253a2a1c36b0816 0x18ba4a7c22504e2 0x132c31b4dd1852a)) (q (w 0x1be44a746378cd6 0x1e8c17687a08df3 0x375615a86349ba7 0x23945854dd78996) (w 0x197c3174dd99332 0x20242c187ba9bb7 0x16242c087c69bbb 0x2c45d54ddd9bba))) (q (q (w 0x1e9c4a787e09bbf 0x1fa26f0c80d0fe2 0x336438e4d479a8e 0x379658d8d509bc7) (w 0x177e2ef817119c9 0x14ba2edc5db10a1 0xabc5fe41118222 0x13e458d899897fb)) (q (w 0x7545d24de7843e 0x33b62018cec974b 0x3092579c61b15e5 0x198c6d74c2585f2) (w 0x37a60c38a749b5f 0x2b4a5c1c4871705 0x83c6c44deb8a3a 0x355e2408d569b13)))) (q (q (q (w 0x2f924a6c21d1299 0x16544854be5843e 0x257e273895e9217 0xdba666c5511999) (w 0x1294643436f8b12 0x2962c880a4990f 0x37a68fc21f1a3d 0x13346ea40df8cda)) (q (w 0x10d463d4ded8b4a 0x37be2f68c1e98f7 0x321a41cc5831071 0x12940524c878b22) (w 0x2560028094814b 0x36da68fc22f1a3d 0x13ec22448d791ae 0x9ec0aa44fb80ae))) (q (q (w 0x1b1402782350472 0x8e6344868d0cde 0x2836264842b1419 0x36de26481290a91) (w 0x1f0a5d6c5a51759 0x13345a84df187d6 0xa6c12e4df38566 0xf861f086089beb)) (q (w 0x280431f4df78c1e 0x1fdc1ec87ac9403 0x167c215890887b3 0x37c5c349098cce) (w 0x16846ea40df8562 0xac42d286349bf3 0x32ae14e8caa9bf7 0x162549c1191525))))) (q (q (q (q (w 0x14bc33781190d42 0x2adc116822b1722 0x1a6c3a58beb12b6 0x1e4c3cb87270e66) (w 0x11fc27c84330da2 0x1c744b7886c956f 0x1cc4436c89d1172 0x37f64b9894e92df)) (q (w 0x37fe3d687e712ca 0x632700c4cd0c69 0x380e0dc81b503ce 0x381619c81e90665) (w 0x3732038c59f00e1 0x381e2668dcd8b4a 0x191208ac1150a5d 0x104c27e85f313d6))) (q (q (w 0xb6c52644138b92 0x17de2c085f689fb 0x23ca322c4270c21 0x17544f648f38866) (w 0x1fdc3e185830402 0x196c4e845839056 0x18b415984ce9c13 0x2ae655c863e9c17)) (q (w 0xda2706c8df04bd 0x99c4a24e0f87ca 0x3286650847a928b 0x20c43e2858f100d) (w 0xa7c58e4ddd9bba 0x1fc44a287d09c23 0x1e9c13887e0928b 0xab406e4e138fe2)))) (q (q (q (w 0xee41ee84309c2b 0x8745a94e178776 0x124c25087a696a7 0x1ffc24b87a49c33) (w 0x2d4c3eb4e199c32 0x2d4e3fb87e70f5a 0x373a70dc2c50cf9 0x27543e04dcf8b42)) (q (w 0x6da70ec7f50fca 0x38861058e1f82f6 0x2441508e0d14a1 0x388e25a8b1c9c1b) (w 0x18ba712c18d036d 0x389e15886690b42 0x27da11bc26b046d 0xc44fbc20d05f2))) (q (q (w 0x38a6334829b1c1a 0x38ae3c485831059 0x38b610e82671571 0x20aa5f1c21d17c5) (w 0x375c00a4dcb9b96 0x37e33385a101be 0x16e26e5cdcb1009 0x16846eb45b98aa2)) (q (w 0xfe42a64e2f8cce 0x21fe156887e9c63 0x38ce2ba84050af1 0x38d62bc8bf90ae5) (w 0x38d446f88730ae9 0x1f9c50587ac90e7 0x38de3eb8a0b9036 0x14f629c853d0c59)))))) (q (q (q (q (q (w 0x7ae0f581e70ae9 0x38e620184070ae5 0x225a496c92d0061 0xe2c2b94e3b8cd2) (w 0x351440a4e3d8bd6 0x364c09c4e3f901e 0x390e156873c9c83 0x27a2073c0e70e99)) (q (w 0x39160bf829f17fe 0x9d403d8bdb187d 0x37d25edc37502da 0x184c4f04df585fa) (w 0x1f72723cbdb06ea 0x1fcc3f787b917b6 0x94a724c7f90f46 0x30525edcbdb0c2e))) (q (q (w 0x209c40f86f98df2 0x233260ac7b10fd6 0x237c6004e4b8982 0x114a600cd0f060e) (w 0x393609c80e101ca 0x38b2727ccef1c55 0x9ec3ce4e2d85b6 0x86e0bf821a9ca3)) (q (w 0x290a60acc150ff5 0x45c1884e538cb6 0x395e0be85769cab 0x26d269cccef1a71) (w 0x254c3e749b5824e 0x1f9a72cc7d50fb6 0x39763e18e5b84ee 0x188a72fc58b1009)))) (q (q (q (w 0x2c8c4024c7598ea 0x33ca730c82b105a 0x32aa731c77d1172 0x17544154cab8606) (w 0x399e2c288049ccb 0x31263c988d11891 0x39a6108815d0371 0x31263c48c490c75)) (q (w 0x32861b5839d1941 0x39ae2bf85851011 0x97256fc4bf15bd 0x2d9c0ff4e6d8526) (w 0xcac4e141ff94d6 0x34ac5054e6f864a 0xe041a54a0b8fce 0xf3c1e6852c9a57))) (q (q (w 0x6ce1d381b2879b 0xe9e2db875b19e5 0x1fda1e7c2af1429 0x1eb43e18ceb0e6e) (w 0x34e23adc82d1046 0x447104a15983a 0x130c57d4e21853a 0x39c60bf8c6095f7)) (q (w 0x2f2a5c6c0111719 0x161c3104e738dce 0x201c2c588309ceb 0x167472b4e6b9cd6) (w 0x39de14a8c709caf 0x20aa73cc8e517d5 0x9fc5964e7b9cce 0x75407182e8965b))))) (q (q (q (q (w 0x38e198833710f6 0x7f433a82c9061d 0xba660783488593 0x1fda1a4c5151675) (w 0x1f7228ac7e704e6 0x2cee45c86d117de 0x303e003837f1895 0x20b472fce5f105d)) (q (w 0x1dde3bb87c29cfb 0x4643d24e7f905a 0x32a60bf8ca89d03 0xb22736c08d1cd9) (w 0x307438e42c98626 0x284e5098bfc8627 0x2092741c34d113d 0x23c59a4e1d9c3a))) (q (q (w 0xb261648850966b 0x1f625adc17916b5 0xd342274e859332 0x25164a287e0889f) (w 0x2572743c6d708c9 0x2d9c3204e898b36 0x1ef4745c2cb17c2 0x20fa746c7e1102a)) (q (w 0x367a747c47d1472 0x120c40d4d9f824e 0x932749c8111d23 0xb3c11c424d91f6) (w 0x277c2f94239858e 0x7ec34945f39786 0x323c65489c683f7 0x17142e3868c91f7)))) (q (q (q (w 0x269c20585f893bf 0x362e56c8d8a9787 0x7560e781d50669 0x1f0a6e0cdc11029) (w 0x1fc274ac7f70e42 0x15ca74bc7f30906 0x3c41274e9986d6 0x2f743e540f381e6)) (q (w 0x3a761b589e09d37 0x9f416d84f10e55 0x32e665c84749d3f 0xab42628c5d0181) (w 0xa9c50c4c5d80da 0x7e41778ac69d43 0x27a40bf8bfe9d47 0x331e1c08cc697ff))) (q (q (w 0x3a96043812713fd 0xe561ca80070139 0x3a9e0ac81770369 0xe52754c00b013a) (w 0xe560c6802f0056 0x32f643d8cbd0049 0xeec1dc812d07ba 0x3aae1578011140e)) (q (w 0x8240db88df065d 0x632756c02f0056 0x3ab40db832f04b2 0x3ac6609863e9d5f) (w 0x336c759c77d1172 0x336a75ac57d19b7 0xc0446f4cdb906e 0x198c48c8bfb1152))))))) (q (q (q (q (q (q (w 0xb1475a8cdb042a 0x130c26484cd08fa 0x20ba48cc2af0166 0x8fa66dcc131892) (w 0x246615780b11232 0xc40438b990015 0xc044894b9998c2 0x66c19c832f0c9e)) (q (w 0x308c0598ead1732 0x24642ce82af0022 0x208c5b9881a9233 0x3ac43c987331733) (w 0x246416280751d6b 0x12dc26184c908fa 0x3ad61628eb49233 0x1d41578919048a))) (q (q (w 0x130c05884c908fa 0x106c1db4919896e 0x5f410481b69d6f 0x21ec6d980249d73) (w 0xeec1dc83dd1d77 0x2c503838100ce 0x24640438105024e 0x167415780111846)) (q (w 0x238c470809c9d7b 0x3aac1dd805f07fa 0x3ae475e8031070a 0x246415780110b3a) (w 0x941078eae87fb 0x3abe685835b10f6 0xc475483831805 0x240e00481591206)))) (q (q (q (w 0xc404e82091c3d 0x3abc1dc837d06fe 0x19c05589031a16 0xabc008806b00be) (w 0x10da04ec3fd1232 0x5640bd83950116 0x441048bfd036e 0x246475583fd055e)) (q (w 0xcb41918658872b 0x14044818d036e 0x28741be84051d52 0x3aac1ca80310706) (w 0xabc008809d140e 0x336a04ec3fd1232 0x1a7410288cd1066 0x94082823b084a))) (q (q (w 0x2c340468e0302ba 0xff4033802d011e 0xabc0938a070022 0x3012191c09d1232) (w 0x49c10283230012 0x4404e802d011e 0x151a04ec3fd1232 0x81621283b5124a)) (q (w 0x1d475a815919a9 0x265c4af43239066 0xe5640b882116e6 0x151e21a8c130891) (w 0x23c42a38b731019 0x187c3be877b113a 0xc8a1cac823072a 0x41c2d28009040a))))) (q (q (q (q (w 0xe52102c1051d76 0x33141da43239066 0x3aec1028d0b06b6 0x2d1c40d4205820a) (w 0xe561b58811105e 0x49c5038067040a 0x1d41578011010e 0x2742d2857d1232)) (q (w 0x1dec4788b98810f 0x1a1c5b942058c3e 0x8144108c650a1e 0x205a102c8331046) (w 0x208c102880d12d2 0x43409982059066 0x4404389c31207 0x15f448c8075055e))) (q (q (w 0x325a043c09d0b4a 0x1ac22a8d9107c6 0x21e48c808712d3 0x281a4b4c91912d1) (w 0x246403a82af1206 0x25a404e85a50afa 0xd6c1be83b49207 0x2f4c00588d71d76)) (q (w 0x4419182fd0816 0x15f448c8075055e 0x25a4044809d0b4a 0x2ac0338049010e) (w 0xe541da40899206 0x25a42d2857d00ea 0xc8e0088919013a 0x109401882f91d75)))) (q (q (q (w 0x10d422542f9883e 0x20bc40d8483072b 0xbe4191834d1022 0x12403380ab0112) (w 0x21c04689691206 0x2742d2857d055e 0x22669d8c18810f 0x329c01885251895)) (q (w 0x3aec1ad8d0b02b2 0xabc0088a0700ce 0x244047808b1232 0x21c661809d06ca) (w 0xc8e421800a85f3 0x63420fcd890049 0xbc191800906b6 0x2c0ac8ca68647))) (q (q (w 0xc8c0188cbd06b6 0x4417c80ab025a 0x24404583fd055e 0x8f217cc087011e) (w 0xe0c1da841b10f6 0x2c0ac8ca70062 0x19c0558eba8647 0x4b465e444b855e)) (q (w 0x2464157844b140e 0xc8c1bf83b5198a 0x2464157801105f2 0xbe6043808f0116) (w 0xd2c1eb83f70791 0x4b450343af875e 0xfde157806707af 0x5746c481d70319)))))) (q (q (q (q (q (w 0xed41ad887b004a 0x44004837f075e 0x24466183fd013a 0x63648c83f7010e) (w 0x329c018852508e5 0x2c191815906ca 0xabc00885cd031a 0x330c047808b0b46)) (q (w 0xbe448c809d010e 0x27623b8528810f 0x6360ac8ca70061 0xf3c09389170139) (w 0x63421b8011010e 0x2f402f89170a52 0xf3c0938011055e 0x12541ca409d810e))) (q (q (w 0xbe641788111046 0x1e143a58c130a5d 0xed41a682f88647 0x100c1fd857d0b4a) (w 0x12448b809d143a 0x4415780bd00d6 0x143c392409d810e 0x205c4108c650a8e)) (q (w 0x117466042f99066 0x22744788547101a 0x187c3be877b0646 0x81441182f90647) (w 0x8121b2c8330afa 0x208c41b82f90646 0x2a17cc833040b 0x2ff41dd814b06fa)))) (q (q (q (w 0x4410a8421036e 0x245c1b282f9055e 0x2f402f806b0092 0xf3c0868011055e) (w 0x31ac7124323810e 0x38446f68e6f065a 0xabc00883230b4a 0xbc04383cf024e)) (q (w 0x5741078bfc8647 0xeec20d8025065b 0xfdc008859d070a 0x27404389010646) (w 0xe5621b84788647 0x942138ddb05f1 0x1245868e0302ba 0xe040188b2f021a))) (q (q (w 0x49c0c683950016 0xfdc035809d0646 0xabc05e805f122e 0xebe04383cf0022) (w 0x245c1d785a506c9 0xe54086806b0092 0xf3c0938323031a 0xabc05e805f013a)) (q (w 0xbe21b2c0870022 0x9217cc5a30b4a 0xee470b83dd1cd2 0xc217cc2f9161a) (w 0x44157859d1d72 0xc8c04383cf024e 0x6341ca836505f2 0x434093809d0646))))) (q (q (q (q (w 0xf3c024806b00be 0x4405e891707ee 0x2a04ec087055e 0x4421383b706b6) (w 0xabc0088e69004a 0x133423e820505f3 0x27425b84c30992 0x63600882af031a)) (q (w 0x634191c5a30409 0x130c26484cd08fa 0x2ff20c6c09d096e 0x2dc1048ead0476) (w 0xd960438011055e 0x109c30583e5076d 0xc8c0db8bf9040a 0x17c0188cbd0412))) (q (q (w 0x11f41578011031a 0x12dc26184c9099a 0x284c0db418d813a 0x812104c2af0022) (w 0xbec4da4395842a 0xe545fe82090476 0x1324266847d0646 0xac04e84b70986)) (q (w 0x441578127016e 0x4b44ff43af810e 0xed604382af00ce 0xc8c1ca88e70411) (w 0x1324266847d010e 0x63401784b70986 0x63604e83b5075e 0xc8e44e84f90891)))) (q (q (q (w 0x239c33189cd0411 0xeac1d48205042a 0x133423e8087031a 0x27425b84c30992) (w 0x8161b28208831b 0x23c42a38cc11019 0x187c3be877b113a 0x319428788f286cb)) (q (w 0x208c1b288171042 0xd921cac57d06cb 0xe541028215106e 0x132423e808711ce) (w 0x27426184cd096e 0x36f2102c18d021a 0x2fec17c8bfd0012 0xed415782150b46))) (q (q (w 0x187c191877c85f3 0x20bc40d88230866 0xdac17c88371022 0x12dc264847d040a) (w 0x17c04e84c3099a 0xabc0c6810d016e 0x2ff20c6c0870022 0xabc4ff8245064e)) (q (w 0x14a432c4205810e 0x22b4104802f03e2 0x12dc26483190656 0xabc4ff8127013a) (w 0x124102819b010e 0x3ada102c23f031a 0xbe61ad803106fa 0x1d2c6098a2b0a5d)))))))) (q (q (q (q (q (q (q (w 0x208c417861f0f0a 0xc8a1adc57d0647 0x130c25b89ff021a 0x20dc264808708fa) (w 0x634024809d099a 0x8145fd4323855e 0x4341ad8323042a 0xabc0c6804913fe)) (q (w 0x130c264847d010e 0x21e04e84cd096e 0x276043859d0659 0x44043859d198d) (w 0x2c1da809d004a 0xabc008859d1846 0x17ac018409d810e 0x3ae404e805f1d4a))) (q (q (w 0x44043859d055e 0x27402f8ea51226 0x44157859d1d72 0x41c294405f810e) (w 0x2766da8e40810f 0x3020c6c59b1c89 0x6ac12d89dd013a 0x13145ef8633033e)) (q (w 0xa8458a8a4100d6 0x6ae2cd862e813b 0x884102c5590e39 0xc8e3288cac8443) (w 0x3864401849b0f55 0x4562768114865b 0x2dca1adc66911a9 0x11da1b2c07b0916)))) (q (q (q (w 0x10c00388791a96 0x31e21cac45500de 0xeae016810711da 0xebe2558af710f1) (w 0x310a1dacd350049 0xeac62143b9820e 0x23b40168c428757 0x14742a243f7875e)) (q (w 0x109e2d0889a87fb 0x2340908067016d 0x58633381608243 0x248221bc2cb0c81) (w 0x13c43f8444b83d6 0x20644b587f288bb 0x178c64a44ed8f52 0x1c9627888108c17))) (q (q (w 0x210e21d84351019 0xe44640802f0c15 0x5844468cd10723 0x199c31684c712ba) (w 0xb2c3ee460b8b26 0x112c29e86589137 0x17842ba818903de 0x182c00486670b26)) (q (w 0x164c3338dd112ba 0x3342305cc1303df 0x10ec6fe89e106d6 0x1f943d588031032) (w 0xab453084eb0fea 0x182c729865b18e6 0x182e0f78593111a 0x23563a6804301cd))))) (q (q (q (q (w 0x394a46bc4eb1031 0x182e3058901852a 0x1fd43f2894f0f55 0x245e0a588d49207) (w 0x346a48ccb01118e 0x24863fb87ad1526 0x1eb215fc1bd057d 0xab43d6496986ca)) (q (w 0x4643fb496b9ca6 0x11f43cb874b0a5e 0x298440d49b593b6 0x25ac4da8d1a93bb) (w 0x182e2c9888d0c16 0x85e2168023042d 0xac64a83a91bee 0x19646688d0f10e6))) (q (q (w 0x223432d89db0bc2 0xaac14a81ef0b26 0x208c305850d1ca6 0xf8c28443a983de) (w 0x317462f8bb5085b 0x157c2fb460b898a 0x1c544d3896d0742 0x14d43a387490d9e)) (q (w 0x160420a800f0232 0x884337455f8402 0x31ea2fbc89d150e 0xdc01a871d0b5e) (w 0x1c6c1a885f700b2 0x25ae44e8435088e 0x1c72000c00106ad 0x8c42fb89b58aae)))) (q (q (q (w 0x1c244b5800100b2 0x1a2433c801d0d4e 0x111c0e480d707a2 0x227421a8b610c76) (w 0x22f431040019172 0x1a9e07281348bef 0x21d24b5c5450a9a 0x27fe53b8a7f011e)) (q (w 0x3902503cc4f1435 0xab44c68a510202 0x11c40838e349427 0x7ac2f283e09457) (w 0x85c64a43e18896 0x7c456e42179bee 0xe1c2b9857910ae 0x27ee28289fa8af3))) (q (q (w 0x29de1ee83e30a95 0x159c2b285dd10a5 0x26a2b3c07d10aa 0x2712429c10710fa) (w 0x26d242ac45507c6 0x4bc05c443d887a 0x13041ad412f80d2 0x391c4b98bca86b7)) (q (w 0x5b4134821d00f6 0xd4433b89de84d3 0x2f6c309825290fb 0x184e287872e84a7) (w 0x118c086850d085d 0x1cbe35b86d7014e 0x12c11180410dc5 0x87c21d80c700ee)))))) (q (q (q (q (q (w 0x8542d189ee8083 0x268c28c856680ef 0x15fc21d893b06ea 0x43c5cd42239112) (w 0x159e007839e821f 0x25ce08c84a10a69 0x8fa4daca1d1c2d 0xf9422849ef852a)) (q (w 0x206c6ff87f6943b 0x2c362ea881495ef 0x2042597c6e91b41 0x188a1ecc2c707b2) (w 0x19743164b478922 0x2f6e21d8a849733 0x2ff620a84eb188d 0x2322601c4890a5d))) (q (q (w 0x23c44948c9855e 0x25dc081813a980b 0x4ee0088a590122 0xc0c1828e710061) (w 0x317c1f18afc92ef 0x10d460c4afd976a 0x6260a58188988f 0x369423a89f10a99)) (q (w 0x27c621584af0a3a 0xff42a6802b0d4d 0x1a9e215851d13e2 0xe4c476800700dd) (w 0x198428e8658800f 0x27c62f08a7e80df 0x22c047892d153d 0x22e47f847308ea)))) (q (q (q (w 0x14742a480ff1969 0x312e25386611156 0x114c1b0806d0049 0x25c5b64c4f88a2) (w 0xff4455851d0a0e 0x31961498a5096db 0xc24cec4911339 0x149429383871cae)) (q (w 0x31ee2be8dee98d7 0x5fc6548ca50061 0x32064168e5f0eee 0x208c490ca2d1241) (w 0x1e4c399845e994b 0x122c21d850f1aa2 0x206c653c7ad09d6 0x1f4a654c65d1046))) (q (q (w 0x304c4088ca71812 0x130441187ad1086 0x196447e850d0c5a 0xa6c15087f71952) (w 0xc14049825d118e 0x2a7447089131902 0xdac4718c7b1246 0x13f254ec57d0ae6)) (q (w 0x1f4c3df893516ce 0x225a27ec8d70f52 0x253c3d74b678cbe 0x1e6a63dc7f90fd2) (w 0x13ac699479b870a 0x1342640c7891a4e 0x13462a585490856 0xf3a653c4cb16b9))))) (q (q (q (q (w 0x115a1e7c1330992 0x8fc64b8ba507ca 0x21ec1da4c978546 0x134a1dac2a31432) (w 0x17341518e531afa 0xe2c54f8eb90062 0x34ac1a58451002a 0xed41f283e707b6)) (q (w 0x56411f80651626 0x1732269c2a3047a 0x56400584d30b2e 0xa8c11f823d00ca) (w 0x17342cb8b2889a7 0x325c035823b002a 0xf6c151800b1a56 0xf6e26983b507ca))) (q (q (w 0x6c2032c06508ad 0x5642e68597042a 0x19415183db02f2 0x1961da83e507ce) (w 0x252a1edcd170c45 0x1dcc1ed43e58212 0x115e73e861e87b7 0x1ecc40b849b1015)) (q (w 0x134e6918387191a 0x57a2e6ce391c69 0x147423941d383a6 0x348c269847d102f) (w 0x141c22944d396ae 0x123c405406d80da 0x202e57988210f66 0x252e23b8a2b08e5)))) (q (q (q (w 0x295218cc3191915 0x2b944fe4a558aa6 0x1345b14af389d6 0x2d7c223835500a6) (w 0x4da594c4350936 0x23945af4b639b26 0x20fc2a386aa9917 0x1aae39987271086)) (q (w 0x25ca11bc21d046d 0x1f343e78c8d882a 0x325e3ed879f0faa 0x24ea654c7670a59) (w 0x210c41f8b33132e 0x265e3ff880f101a 0x22e45af8bed16c1 0x32b63a387450e4e))) (q (q (w 0xdd4591807b135d 0x201441587ad0fce 0x29245c149af905a 0x1a407584529493) (w 0xcb44e58cd281d7 0x8945878a209647 0x32d6437897c961f 0x172572cae50c75)) (q (w 0x17605380a90066 0x328a65ec98f1665 0x3a1c34f4ca3853a 0x27ce20189f2998b) (w 0x3232663c5230061 0x7a410c4b199632 0x14ca66ac3330672 0x135e646811909ae))))))) (q (q (q (q (q (q (w 0x331a299c58f149d 0x18c0054a4f8a42 0x5060a0815680c7 0x18c20abce810fdd) (w 0x26d42394cc78962 0x2a5e0338a9699b7 0xeda699c4b11731 0x6fc51e444f889e)) (q (w 0x250c2e182c89a6b 0x1ba44d386fd12a6 0x14ca164c2ed0dd6 0x2c622e1cb330ece) (w 0x3232375c11904e2 0x13242a746838d06 0x83466549438266 0x332e62c825a9633))) (q (q (w 0x352e10682ff066d 0x34bc42981d31781 0x147429f853b0a6e 0x239c6d78b190302) (w 0x14142a541d385fa 0xcdc6708be70c02 0x2fe40c5812b0296 0x293c32c8c910bce)) (q (w 0x74e17e825b03a6 0xce229bc02b13ed 0x309a429c1330cda 0x27de217802101ca) (w 0x17c43e7858f1cb1 0x23c15b4c278402 0x18cc23c8c9b0d82 0x29c42cc83870c9a)))) (q (q (q (w 0x101c4a546c1896a 0x12d42cc83871556 0x1f8467186ae880f 0x2cbc415494b901a) (w 0x2e049800a965f 0x1ed2049c3010669 0x10d44084c9b843e 0x206c21d8af699c7)) (q (w 0x2c3e1768b0e95ef 0x7c46bec0050315 0x35f43c04d898136 0x24ea3c0c25d04b6) (w 0x31a235cc3750d72 0x261c3cf4c698786 0x228c3694d7d8f42 0x228e45087ac8da7))) (q (q (w 0x1fc43d188a10f99 0x33bc4c78b609b27 0x263e60987d1192e 0x24f6316893d0c61) (w 0xe4c1fc802d12d5 0x1fbc24d8d92992f 0x4d26dec7f10f46 0x1ed209ac42f13ee)) (q (w 0x1ee24fbc7cd050e 0x27de4fb828104fa 0x27dc3d18e510f3d 0x13cc43186b293ef) (w 0x40421744f39506 0x126c4504135826a 0x218e40487b10fb6 0xb4095851f085d))))) (q (q (q (q (w 0x19c633887ac9507 0x304c645cc8b1269 0x37f615a81aa9bdb 0x1d6a6ffc38d0ae5) (w 0xa7c5aa4e038d0a 0x11d458b80b89c2f 0x387e37f8532962f 0x2d52203c40711c1)) (q (w 0x1f8a712c4c5056a 0x2c8271ac7e50a1e 0x19746634e4180d6 0x2a7c23889e6998f) (w 0x15be2b78b0093cf 0x2c043b8818501cd 0x3832073c295031a 0x211c1c78a590212))) (q (q (w 0x1dc44f341098972 0x12e452c88470212 0x1b0447041098542 0x23a411946c18b32) (w 0x182c2a089948ee3 0x150615684b9176a 0x151a203c599080d 0x209c275889d0002)) (q (w 0x166431a4547902a 0xcf442e48e1899a 0x33626f84dd019a 0x348242ec2b31379) (w 0x15044c248e980d6 0x1ca2a0c0170ec2 0xa8400b80951426 0xb4c51940738122)))) (q (q (q (w 0x18fc1a484111806 0x22e4478874b13c6 0x1df43bd878511a2 0x13ac287843b0912) (w 0x7260e48a32812b 0xc20f4c1e91905 0x1c2c1bc47619c66 0x8f40cd8c8286f3)) (q (w 0x1c2e12d833103ce 0x2fe420080430481 0x66c32c8a770bde 0x31645278c8f17a6) (w 0x96c473832703ce 0x10e385887b05c6 0x7a619c81e90665 0x203a193c4f11025))) (q (q (w 0x10063d387f11452 0x20743df8b090fe5 0x3504514470b8fc6 0x279e41387b10ff6) (w 0x1e8c3dc82750fb9 0xbb451447758eea 0x2a7e74687f094ef 0x118c49d807b0f49)) (q (w 0x184a584cd471a86 0x1fbc27586138916 0x323e40187a50fbe 0x2da63e08b690fe9) (w 0x258e4aa89630fdd 0x254a6a0c65f1129 0x43418a4d4393d6 0x38ce50f84729a8f)))))) (q (q (q (q (q (w 0x39163f98e7913f9 0xcb670c832d101d 0x2122723c4eb1665 0x139c08848498022) (w 0xe0c25b84788223 0x396627887bc9ca3 0x1c822afc2870abd 0x21b43be4e6f8b82)) (q (w 0x204c5868dc09ce3 0x26e002809a961b 0x20ca002c0050131 0x111459140999d1e) (w 0x115e30d84569647 0xf62584c45b1611 0x14c27943d98612 0x1ce084807280a7))) (q (q (w 0x8e2111c48d0445 0x13a45e34239843e 0x12402683510482 0x1d2c5af8447199e) (w 0x1e5c39386b50d9e 0x10d400784a10f26 0x13a63c68642809b 0xafa279c29717fd)) (q (w 0x19dc339869705ea 0x19944a142bf844a 0x2f745718d7685eb 0xa7425b813a8d2f) (w 0x22740008b5e8d9f 0x2b8e25385488003 0x2f1e17e82970661 0x2f1c45480ff05c9)))) (q (q (q (w 0x85433182fd11ce 0xe1c2bc8cda85cb 0x12d446680130b32 0x2b4c0bd8adc9b83) (w 0xa6419b4ad397d2 0x15741284e798266 0x1314319455d8c2a 0x222403c839e9d03)) (q (w 0x10ec389873108ca 0x2e0a1cfc48f06ea 0x2eba232c50f0d0e 0x13ac23246878cb6) (w 0x2f5e2628bd688cb 0xe7a039c4b900e5 0x132c47c4e87999a 0x28e62608a389d1b))) (q (q (w 0x26a2fcc58f0bf1 0x3a3e12d8883020a 0x3a3a752c28712d9 0x33c2747c295030a) (w 0x31744ca80250656 0x23a458a801703a2 0x1d0471284c51482 0x10ec309432b852a)) (q (w 0x22de25e88b6932b 0x2d5258ac4bd16b9 0x19ac66d80130562 0x2d5625a8a71070e) (w 0x1cf2754c0551bd9 0x19b4464473d8542 0x12cc4234eab8266 0x3abe1f183629d5b))))) (q (q (q (q (w 0x293a108c2111855 0x3ade17b8eb59a5e 0x11ca049c12b0125 0x24da75dc4a7071e) (w 0xfe42b949378cca 0x3af633185e10c0e 0x9275fca4f0cb1 0xccc19881310426)) (q (w 0x1eb2760c66d10f6 0x1c42761c7c304ea 0x2352762c3750876 0x56c5b18bab15e2) (w 0xb8c1098ce112a2 0x25463348e530046 0x2f9c2558ec51035 0x341c23e857d0a02))) (q (q (w 0x1d4580816319b2 0x20ac3eb82fd118e 0x167c40282651486 0x3b0c3f38669112e) (w 0xa3441787890502 0x254244bc7c30f5a 0x225c01182e30246 0x20bc132878905fa)) (q (w 0x1f0c14087d7051a 0x1fdc76187e70f5a 0x48e3e187ad050e 0x290462e86671641) (w 0x1e2244bc06b098a 0x25bc49d49518cb6 0x3a3423e881b145a 0x13c44a88631130a)))) (q (q (q (w 0x201444b881119c6 0x1c466c882b002e 0x20bc3f387d71ca6 0x1fdc144826f04f6) (w 0x48c13287890f86 0x9ee280824484df 0x1ae24b7ca7d18c9 0x19dc2ac882b02ce)) (q (w 0x206c51685c70d1a 0x2a1c1aa805706a2 0x36a202bcb5f088e 0x1c8c4788a7d945a) (w 0x206c2408b3d00ae 0x299c6e5884309e2 0x2a544088df3100a 0xa0c417866904ca))) (q (q (w 0x9bc3c487c30fae 0x20bc3348a430246 0x9943c487d70506 0x35aa02bc7c304de) (w 0xbf45804ce19bbe 0x239c05889331ad7 0x2c67298d0719c2 0x210c34f86d714f9)) (q (w 0x394c1128ce1907e 0x2c43f385411d1a 0x19a47298a6719b2 0x48c13287891be6) (w 0x187a058c05704de 0x13245ca4ddf9ce2 0xb8c2808bf09ce3 0x120c40888e91626)))))))))) (q (q (q (q (q (q (w 0x20bc3e182770fce 0x48c13780570162 0x84c13d4bf184ca 0x9ee19983310156) (w 0x348647380ab1a41 0x23a46098ddf1021 0x2c6401885e71d7e 0x9ec17185011a42)) (q (w 0xbf4473825b0876 0x1e2440d8bf10cc6 0x9942c389d719b2 0x9dc3f3826f00ae) (w 0x48c3e180b1105e 0x355472885aa97e3 0xc5c11e4d21941e 0x52c4b780911a42))) (q (q (w 0xc5e5f48c6516d6 0x52c18b831b0479 0x2fc46328be916d6 0x48c13287890b7e) (w 0x20bc13b87e704de 0xc5e02b87c30162 0x9dc3f382fd04dd 0xc6e3e180b1105e)) (q (w 0x10ec4088e830695 0xf1c75f88e91826 0x9ec171887b0a02 0x12341c585730afa) (w 0x61433d879b100a 0xc443a88ad04b6 0xc5c4eb826518de 0x319440d878904de)))) (q (q (q (w 0x1f9c09180570636 0x1f0c058882f04ee 0x15e3c4826f0cc6 0x1a2a058c4eb1045) (w 0x23c2e641238b8e 0x188a137c47708e6 0x89c102427b917a 0x1e240828c90840b)) (q (w 0xc41068608862f 0x16fc18b831b90ea 0x178c5bb43178f12 0x1e242df866d062e) (w 0x41c28d831a862f 0x1e242df83170cda 0x146c28f831a862f 0x37fc564434b8cda))) (q (q (w 0xc5c23d43c790ea 0xc5e2df87890696 0x1e24345c3011921 0xc5c1c7831b0696) (w 0xc5e3c485bf0cda 0x15c40d84851141 0x1f5c1cb80df0697 0x37e408878903de)) (q (w 0x1eb406f88fd1009 0x1e243368637116e 0x2ddc18d40df862e 0x50231bc66d10ea) (w 0x3c0cc81970696 0x1f0c2c880570b8e 0x19c59583328283 0x8d20ccc2a510f6))))) (q (q (q (q (w 0xb4410f843d10be 0x6643eb82210dbe 0x19b421981410f5a 0x1df400b84290256) (w 0x18943c186810d12 0x123402b87c30b22 0x206c3c4842b100a 0x171406489df0d8a)) (q (w 0x41c56f41418b8e 0x3c3d684bf025e 0x50440883590a0e 0x1e0c4ef87170e0e) (w 0x164401286250192 0x1f0c00b81f70426 0x17145d8860900ae 0x1234214840b0cda))) (q (q (w 0x37c417842b100a 0x206c2df87890c6e 0xb2c04a412f862e 0x137c354803b0102) (w 0x22e438d8acb0c7e 0xe6c574877d11a2 0x10ec601852d01e2 0x13ac2438b731982)) (q (w 0x1a4411387e68103 0x16bc63e89df0cee 0x99402b80cf0076 0x188c31f84df09ba) (w 0x1d0c46888b90e36 0x1d404087470e8a 0x2e0c5b984eb1056 0x121c55f85c70876)))) (q (q (q (w 0x1e2432d8a948103 0x20146e586b8812b 0x12e42668a2d1036 0x196c318847d0996) (w 0x1f0c3c487e702da 0x254671882b19b2 0x1ae440240cf905e 0x12e42668a2d1036)) (q (w 0x3364318847d0996 0x196c04a8ce31056 0x12041b641418f12 0x1b7440d87310472) (w 0x201403a809115b2 0x167c12f821f1b1e 0x23e431a87f70fae 0x20442e285c710ba))) (q (q (w 0x254671882b19b2 0x13720ccc7890cb6 0x1cc44d8871b0b5a 0x28b453e881b100a) (w 0x11f426584b9099a 0x5040b181670332 0x20ac66c87c300ae 0x25440884f119c6)) (q (w 0x15f47008dca8283 0x5063c4865b0282 0x3342d681470ad1 0x1c6c3aa8beb09ba) (w 0x1cc439a8037113a 0xdd453e8ce111e6 0x20444028a2d0866 0x13344118c131036)))))) (q (q (q (q (q (w 0x11f426584b9098a 0x20ac66c85c50b8e 0x88627880008333 0xc5e402809f0902) (w 0x25415082ad0625 0xc4e66c83171022 0x15f46e5865b1ba9 0xdd418987530aca)) (q (w 0x6644158cd90f12 0xa846d04313900a 0x1b9c41582b3056a 0x20bc0a080ce862f) (w 0xdb632d8df886b3 0x20bc0cc878906b2 0x261218bc82f062e 0x2f40708bd112a2))) (q (q (w 0x373c00b8bab131a 0x2540cc87890122 0x33c2138c1c81c3 0x2b64189881b01c2) (w 0x20ac3c4809519c6 0x25618b882f0332 0xf8c55388170a11 0x18b422a84530192)) (q (w 0x10ec531881b13be 0x544024865b19c6 0x30744c3823515b2 0x1fdc67787c30fae) (w 0xad41508769055a 0x1b7c04a82650566 0x20ac04f8789062e 0x30f204ac82f0332)))) (q (q (q (w 0x204467186910f1a 0x1fdc3eb8c1d18e6 0x5b415982ad012a 0x33643c487e7019e) (w 0x2563e1882f1056 0x1e2432d8df90281 0x252067c2a10332 0x1e240cc80cf06da)) (q (w 0x19a452140958c36 0x1e241d48094819f 0x1a6c1138b2881c3 0x67c30841418e4e) (w 0x2f040e984290336 0x239c1478ec104b6 0x2e5c2c3419985fa 0xd2c3eb43138afa))) (q (q (w 0x16fc0cc8e27198e 0x20443d687890cd2 0x271218bc0950536 0xe541fb8aa70a0a) (w 0x9a440d851d1842 0x31cc5cc87d7100a 0x2543d6882b16ea 0x2e1c3e18af10fce)) (q (w 0x2ca21a5c789097a 0x1cc41138359913a 0x13c403d89e1198a 0xc5c3f3436d890a) (w 0x2e24402837506da 0x171c59382a71036 0x1eb44158cd90f12 0xd2c6718811012a))))) (q (q (q (w 0xc5e1a5831686db 0x2e1c21580131621 0x113423e8d61069a 0x3074348872316be) (w 0xdb43eb8055062e 0xd2c4088ce309e2 0x1e2466c80950f5a 0xc5c2c980de862f)) (q (w 0x1a2c10b40df8f12 0xc5e2f089f1143e 0x31cc1a5ce3b042d 0x143c23388110fce) (w 0xc5c40d872b0916 0xdac1fc81630062 0x18242b9857503ce 0x16fc2c985e10c0e))) (q (q (w 0x1f5c168821f00ae 0x1e2432d882309d6 0xc5e66c8de483cf 0x20ac5c18ad90e61) (w 0x20421b6c21f0876 0x37cc1ad87ad0e56 0x10ec18b836d100a 0x1f5c168821f0f12)) (w 0x18bc82309d6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1878051628054650904),(1,3763473600595984924690),(2,819744752983539863),(3,569517707924774943317057503384),(5,873798943896756375),(14,224855228514332),(20,222656339492894),(29,12617996333166656446483),(32,3210003715592986763283),(33,5192891137762883263382887425548465),(34,7822284279548522750104),(35,873787398487720084),(38,34804059653882106261087295171142104717005095772185),(41,217903139613452532104625856520),(43,11275182137),(46,46528578015425499835378633176240037896),(47,905329640121639065),(48,959373384130699413),(49,873797844385112213),(50,8744797139563191902377),(54,1013428677709832349),(55,1085498367181250750),(56,1121528811856789657),(57,5050874653434450910525082240876697),(59,8892402623947866644649),(64,846787560899070559478958596120),(66,10256777044239291965461),(67,1008928926440472727),(68,819714512386752594),(69,72846340961485183218540697),(73,9445746381770938777759),(74,136904633950317),(76,9445773420412878356569),(77,963859941059395735),(78,75263897371723026096529561),(81,693273021577830176428665282580),(82,4464440851152175808532),(88,1835101),(102,57491017592006107772137448647944216594),(103,1121528813870129336),(104,23576414872910430543740949),(106,1697892797807788061),(110,1121523864993988761),(111,136904298733677),(112,136901345615981),(113,77379997130867645116514480),(115,616563962963256941016599928984),(116,113262516953262),(117,972894630185246873),(121,11437233557518980227103),(122,84628312650745602659000328),(126,1765463286167887918),(132,1121523315238166681),(135,479133691420904558970937466647631028822041),(136,106389051217824416216391711),(138,12986944728738331598873),(141,479136349937748310583274662501231697788951),(142,10625756950164750401559),(144,55617340025842873998188680),(145,4021741530624146259996),(151,71939646596775860135010413),(154,42540164200562305365154600222895628440),(157,4543794606302124719439185897136281),(160,8539137107193483349979979971919897),(171,7379562404181669642273),(176,1121528813937500375),(192,855785096552505507),(196,819750800968704165),(198,136904701305001),(204,5192893616968688528788524470018200),(211,1049443179064270998),(213,1153058409308160169),(217,574464934093543529900582158500),(226,11806407135271382786080),(228,269893900516243557038376058904),(233,5192893613642961807121289569435800),(234,9445800424966601416864),(235,8707723493685574607012),(238,6491123774564741343056225133461536),(239,459390804176461861),(240,11437233557518980341782),(242,128452426897000134244384806),(243,75264155675678003790979097),(244,633897842784581568847011946656),(245,127558852419759),(246,9187564044324349452482),(247,1121528813870391477),(249,9445818463005819003055),(250,1085473624813813926),(253,14352075838988166176798),(254,34155032438498081972142108),(255,508942496181977133),(258,229253677768739),(260,4706088541220902511881684694409369),(264,77380144848943669944098985),(267,42540184515161372647941853069813596328),(269,4868352778877179779426981237825672),(272,229254080667672),(273,7261949425668344683302933129347127),(283,11363577185613537116185),(284,6247192630703418840882935889231906),(294,767594764003532456677125578802),(297,31133049917344037327937561),(308,31133049917338539635580953),(310,11437526295343385714710),(311,8560329700476840362137),(317,544986138352779320),(351,777449921159941761851711537170),(356,423330041904698693209284865668486976110638),(358,1387139475112828969),(359,1387155418232823837),(363,11363487112521276825641),(368,11363446580124630360089),(370,72846045642421775199707288),(372,594281344819616400200514977928),(378,8302025739450019487897),(379,72846082666532455566549145),(380,70125261608049452212535432),(389,255045269985462691974577700889),(393,633898146602645627223493517417),(395,75264118782189852412272696),(396,860291443482411160),(397,633898146602654647068004982942),(399,68010268680583499793031353),(400,824258248953856148),(401,77681712126471886171611286),(403,126458065109085),(405,9187518997331550052505),(406,1008922878186553433),(416,1878046129221296178),(418,12027736557651680100423),(420,103366736641765695558180895),(421,348490520837059836157754749032022112845992),(425,462799306919490355346504152959616456818706),(426,12544182333624451440713),(428,126033911278580757474590745),(429,1121528812662235329),(434,1540284404713578521),(438,1035881246448230453),(439,812119798858020294168645279769),(443,7261949420530040992541837504430159),(444,14352026299393808851010),(456,42540184500305789576100482492153725096),(458,5050889509017264529007674656194712),(460,841829151022691322067925131317),(463,69122127668213895931466338562065244168),(465,812120101089506725772176728089),(467,8854932610719800705084),(468,136905372786869),(469,41376886855392946000521438505370574997),(471,75264118741675603815604374),(474,959378883769442473),(476,1004402782663532693),(479,108864806084683),(483,596757225156455077583395209367),(486,12986944728738331992133),(487,8301940162808614428822),(490,128452353245149422426865732),(491,534850852614991881575043637396),(492,11364149196093332561970),(493,1693476617408675961),(496,633898146455076187030410559663),(498,118210789105823),(501,4169428067158132711465),(504,12618072894360322195535),(505,1040437629546848425),(506,124825649582289029129912390),(507,41376886855392946000530453952975798421),(510,9445746396616225120464),(511,122609439637699),(512,67707668182681183609929784),(515,136904701567177),(518,812120101642985617424204242952),(520,12986944728738331992137),(521,34156213156237183015198773),(523,33852911673072115048087580),(524,810731503931039785),(527,61662338058802992224895112),(531,1121528812863398057),(534,123160134983836),(535,633897843965326329546490314912),(539,208914457788481),(540,126045163851019115077058615),(549,9445818460808339390639),(551,56496895854930783956627178620023644180),(555,1693485414709403736),(558,116561118208064),(562,3800466176732373262368),(616,42540326499454122751438858546780045464),(617,1117019715409215577),(619,7139687984253964598112496797622297),(628,226506643832892),(630,7139962842307603423298379156488278),(633,1044962120096473257),(637,102762273731957281459183645),(638,4543789643962648990998192661905473),(640,94569275646117),(650,105565331071033),(664,15828031548115424870480),(665,111225344864155832655814697),(667,633898146159757123073441390744),(670,1121523865665396945),(672,75263491484806059574755481),(673,8560262138234816569415),(675,126039372140903344328343576),(686,93695551495308344738373654),(687,2292167330180577269163892404461593),(691,3657474676341314050070369957897977117089710105),(695,75264229494189942858244277),(700,1044962122244219081),(705,8486367057401409798204),(707,126455112474729),(732,1630363545496248362),(737,279807697917618073728532881449),(742,1044962122109862046),(743,767551539555204873069378551846),(749,14462756321575989264414),(751,1612345848115945519),(759,131957436235935),(761,61151424669998277348360601829202608207),(763,544992735690981432),(764,111225344855139287552237609),(773,75263897380746718025556104),(777,29319845718422571964620825),(780,237501088940082),(787,27985281121),(802,77380144848956864352297136),(823,213859441066002),(824,102764302914341634648457269),(825,216058464321554),(826,216059135492124),(827,218257487577106),(828,220457182003228),(829,873798943896707223),(830,27985150012),(831,36573843403010711197589529),(832,3481897),(833,2292179711696774792747378056495129),(834,3547457),(835,136905372393641),(836,213310356422684),(837,1085494518689046687),(838,217708402933788),(839,233103042428978),(840,227055728476210),(841,213860246470686),(842,240188780772717486579110027289),(843,59377789083690),(844,23576045938027306682605586),(845,231453774987314),(846,72844901930781155104465056),(847,235302065684530),(849,2285845),(850,3252501),(851,5192893613643810496970165000257688),(853,1042415034578023264546399698964),(854,153387106943006),(855,29622150964808873643794457),(856,1784990711030321825157200134438920),(858,3449113),(859,3514649),(860,2109625644050017477236016997277734),(861,23576414872910430543773720),(864,75264155635157153627930792),(865,3219749),(867,11806713380046446723101),(869,2109509264688748565458302802247688),(871,67707778903700019390783641),(872,25502122049),(873,2793769),(874,3547433),(875,3514711),(879,3416373),(880,3449141),(882,117107921231941),(884,3449143),(885,2292152473388247490218667104722969),(887,3547447),(888,3383611),(889,3416379),(890,3547451),(891,117654254461013),(892,436896996973273113),(895,3023169),(896,1044962120432017571),(897,3383643),(898,123159665344601),(901,69521130699095920522174550),(902,3252551),(903,1558298803693043741),(904,2109625644049796111800783270625302),(906,3449161),(907,3481929),(908,3514697),(909,3416411),(910,229254751731762),(912,4169459615997977174057),(914,1736797),(915,3449173),(917,227807264501303328064137478169),(919,321039298339051172471532404468888927890743083965530120),(921,3449175),(923,96717644530287597978984473),(925,11806425149670160785449),(926,1121523314298642585),(928,1121523315104096440),(933,3514721),(934,828761848514101396),(936,77380144655277889508679840),(938,3481959),(941,96722921015237595484061756),(942,3416427),(943,3481963),(944,1044962118821265566),(946,36574175502958530512158776),(947,3023201),(948,136901613240344),(950,1693419987928547369),(951,25502842972),(952,3394471156330082484260),(953,123155503849561),(954,864791195288797241),(955,136350717059177),(956,1117015866313211993),(959,4464548966684787482649),(960,4665506394781947418004091710013592),(964,1966189),(965,1630365194763690058),(967,25300926524),(968,111230030877639140317077528),(973,1085498367583838409),(1014,1116998272919437369),(1029,1117010368755073113),(1035,123709555400902),(1049,1117015867253227609),(1050,123159664599129),(1051,136355549855849),(1052,1612350795918270505),(1053,1117015867253129305),(1054,864791195288543289),(1055,1008923978503880793),(1056,972894630655205529),(1057,14363033683),(1058,1693419987928932408),(1059,972895730301067417),(1060,65289410674559257953902742),(1061,36573843407511011618914354),(1062,50581293408292),(1063,25300926556),(1064,215509513912350),(1065,72846082535912671599263897),(1066,9187451444438664585364),(1067,1040455223880638665),(1068,208914457567285),(1069,3383607),(1070,136903694753945),(1072,1612350795985772582),(1073,72542928685238737630306360),(1074,9150593988936487977049),(1075,23576857711881583510011934),(1076,93695551328666912121307177),(1077,93694961032856553415655449),(1078,1032497610029872180237687234642),(1079,2941239),(1080,2109625644049131889379999142412296),(1081,1044962120968954014),(1082,132507192058014),(1083,131407143297182),(1084,1121518367436087446),(1085,112163139592373),(1086,32946364859791883865653266),(1087,136904298635417),(1088,169328549208100),(1089,1121496924677259414),(1090,8302003221451882635424),(1091,968391031363518614),(1092,1540287703315832911),(1093,179775386009630),(1094,1121528813937238197),(1095,299612924825251187978683056136),(1096,2695465),(1097,1040449725718405270),(1098,1153058408301600951),(1099,5050916742790585761821623867089032),(1100,25502163004),(1101,105565330579510),(1102,3416405),(1103,36573843380489414056230980),(1104,396363500211314713),(1105,684595527576649781),(1106,132507191853214),(1107,36573400640615597048528916),(1108,77380144655278989020307616),(1109,123709488275606),(1110,869299193969549462),(1111,4169428076503645962281),(1112,1153058409375342773),(1113,1153058408234655928),(1114,1121523864994226360),(1116,3416445),(1117,3121529),(1119,1153058409375342761),(1120,136904701386921),(1121,990910679573176515),(1122,169881123831858),(1123,1121500773102297238),(1124,77380144655278988214927513),(1125,932357836096700611),(1126,1121515067961417897),(1127,36573252963067570082480160),(1128,3449209),(1129,990910679573176521),(1130,64079857656638373778096279),(1131,123159664369750),(1132,1121520016770474165),(1133,1153058408301519029),(1134,1153058409979633880),(1135,113262516822174),(1136,9445854489053589078169),(1137,1071984270166646953),(1138,3121493),(1139,106115154485398),(1140,959367338091905177),(1141,1121523865061089461),(1142,1035941177416278213),(1143,108202919607636519910301769),(1144,3383639),(1146,101167350997015),(1147,1153058409375244441),(1149,1040442027123581097),(1150,1153058409308496073),(1151,1085495069049020623),(1152,1121528813870047413),(1153,93700016026269977133449303),(1154,228706539602008),(1155,1693419986250899511),(1156,9187564045975026213039),(1157,1085494517279744158),(1158,77380144799410672119767247),(1159,968391031162069145),(1160,132506722296006),(1161,8781695141206379839646),(1162,77380144799411770624581785),(1163,524942193923181560739816210583),(1164,5050844935316688594571682599182488),(1165,9445602263833278406807),(1166,999917328803635350),(1167,693273021061321334668216442900),(1168,67707741969657479320797272),(1169,131954818482281),(1170,121510263562434),(1171,136904298930262),(1172,15906611372),(1173,869299193969451174),(1174,8892375605648972603550),(1175,70126220762173494508462216),(1176,70126220802705891154796680),(1177,6752323574330410852500),(1178,208913383825461),(1179,8301904129064732852384),(1180,36573843380487764587225113),(1181,103366958029716727928602697),(1182,633900564638689238027324522648),(1183,1693419986854780953),(1184,1071983718397690025),(1185,77379554481075717200683161),(1186,767586904509744824182049849366),(1187,51512250315815918939804337382500007986),(1188,103366404595866019574505497),(1189,4665484111256481818070450279432217),(1190,1396151622304178198),(1191,1396163717603188761),(1193,111225344855152483302449200),(1194,111225344864161882050404425),(1195,1396151622371303446),(1196,1071983718196240547),(1197,12544200349672563974164),(1198,1153058409375244457),(1199,1585320400987529296),(1200,12544222869869724082244),(1201,7464421968192137669240746486276137),(1202,103366625961301253300871193),(1203,13872496527367905673257),(1204,1540314641954693175),(1205,633893310382795284248077254808),(1206,732894659248564768110910160904),(1208,13826007231),(1209,106389051208812818109833241),(1210,1693419986049572889),(1211,8560329692228892418217),(1212,106389641527148872808980553),(1213,106389641527148872808964169),(1214,108202919607636519910039593),(1215,106389051217826615239647257),(1216,4464621025928227291209),(1217,1693419987324903509),(1219,1387144423049437220),(1220,1612350795985772614),(1221,74962256302719313584382120),(1222,9187446923243293974664),(1223,594278926525201263928884265012),(1224,3579091739248066789408),(1225,544994935519805496),(1226,3579082729298489434137),(1227,4543789653635235963890060243992660),(1228,25502122037),(1229,77380439803184168507408544),(1230,12618117933655130562585),(1231,508967237609553962),(1232,25502294108),(1233,103367622153035228027363350),(1234,6287802019077125185725624383627314),(1235,3481969),(1236,12618036868861905264713),(1237,13872496536163998695449),(1238,1071984270166532259),(1239,594280739471127741313917313106),(1241,34155954856778657585242137),(1242,594281344819665946943241633928),(1243,1040453574143418569),(1244,1121528812863496373),(1245,1121528813870317761),(1246,136903694753976),(1247,4169378540208293298244),(1248,127242910916704578211946521),(1249,534854781291855223646099546248),(1250,1121517267924459668),(1251,13825990839),(1252,122609976590510),(1253,1153058409979502793),(1254,9445818460806795616425),(1255,229254751756343),(1256,1153058409979224233),(1257,1396151622371303462),(1258,1396172513696210985),(1259,106115154305177),(1260,127008560046263),(1261,136905372795096),(1262,1153058409375506518),(1263,26576003100),(1264,103366367679854926216224793),(1265,1891565176118509597),(1266,1121514519010992287),(1267,72543814183013966576222264),(1268,1040435979876753577),(1269,3121521),(1270,4169459615997977133104),(1271,1121499673590669460),(1272,132506655056073),(1273,122608902586519),(1274,1008910231185637528),(1275,864790095777169465),(1276,71637414930178279128506504),(1277,68010268680586249377489056),(1278,25502253153),(1279,1085494518219350169),(1280,23019094076),(1281,25502294076),(1282,1013423178809458849),(1283,486424497642463280),(1284,544994934445801528),(1285,11437945201585510613045),(1286,72846340934452039373889689),(1287,9445818463007429746864),(1288,8523364136590689722526),(1289,616561847342982539574571638920),(1290,11364059140601177645076),(1291,96717644530288698296016921),(1292,959372835851509917),(1293,1441187618645008432),(1294,1067474072463122637),(1295,14967038126),(1296,1396149973103861798),(1297,13872816333525359730792),(1298,1540282755513507862),(1299,98967321780281),(1300,436884902144049177),(1301,8560329704325131124887),(1302,15034138719),(1303,1008923978503020628),(1304,963869282814124084),(1305,22971951954095916701679640),(1306,1153058409375260825),(1307,1153058408100274329),(1308,1153058409308397769),(1309,25390246315180194898550802),(1310,342309858516942875),(1311,1153058408301519001),(1312,1153058408100192409),(1313,1153058409979633848),(1314,14056927926662860283945),(1315,208914793111605),(1316,34155954870293305429254217),(1317,13909281932424078098512),(1318,96718234970215894344867865),(1319,15101321390),(1320,968378385838825625),(1321,96718234826099057001693225),(1322,229255087153202),(1323,27984945202),(1324,999917878961954969),(1325,999917329071923353),(1326,5679314875989150631399929084583958),(1327,109962438058089),(1328,1153058409375523029),(1329,26642898978),(1330,106389641527148872808865817),(1331,1153058408234492057),(1332,11806353092075854405663),(1333,25502294061),(1334,1153058409308299417),(1335,1121502422502916120),(1336,1153058409308414153),(1337,1693419986855043128),(1338,1040449724778659998),(1339,436884901741387801),(1340,1040449724912951449),(1341,1153058408234410137),(1343,1085498367583903945),(1344,6641512467009475346465),(1345,633897843965299307398567567519),(1346,272378244514564320618258964530),(1347,12544200349672429494291),(1348,77380144857966264442282183),(1349,927847638392750233),(1350,22972025781609006702493714),(1351,136901614297152),(1352,1121515618521759768),(1353,115153763410032676957593625),(1355,66801121355909952204644488),(1356,1387139475112697881),(1357,1071983718196240559),(1358,1080994767956271209),(1359,594275299009791579100713549908),(1360,11806353092076257058841),(1361,544988886930489397),(1362,92367097372725),(1363,128106796474565),(1364,14500527992405936644121),(1365,1121523315708190921),(1366,1121527164602867913),(1367,12617996333166656921670),(1368,106392851332676941710590039),(1369,25502162997),(1370,3579091739248066953269),(1371,29622261672294913866735668),(1372,3394471156330082484244),(1373,3121463),(1374,990910129817329860),(1375,12617996333166656823363),(1376,2892097),(1377,3579091739248066732064),(1378,767592345487589822659620749368),(1379,96717644530288697490612249),(1380,968380584794800279),(1382,25502122013),(1383,25502162973),(1384,1116998264529788969),(1385,8302003207706644914329),(1386,9445602264933326913597),(1387,11806407135271785529389),(1388,229255087276082),(1389,1932090972943073299),(1390,123710025162926),(1391,77379554490089514330497177),(1392,29622077177831479294066738),(1393,77379554490089514464878752),(1394,486440442977206346),(1395,968384434159337630),(1396,1693419987324821577),(1397,77379554359468630784540825),(1398,228706539601976),(1399,72846082657525256110481568),(1400,1121520016569147575),(1401,486442092378865738),(1402,1035950523265114309),(1403,7896071254741902671960),(1404,1693419985244192809),(1405,70125556755956282309288089),(1406,7969961830872748826777),(1407,136903627645081),(1408,1121500773102297254),(1409,633893310309008307953239031960),(1410,11363640238757300838436),(1411,11806208971939439157273),(1412,6937153597319948840089528862171218),(1413,12544200349122673680409),(1414,72544035634020342270066772),(1415,3615931169354402947110),(1416,75264524574546076341141640),(1417,959370087072440473),(1418,1121528813870391509),(1419,4543794606301792515899227894874248),(1420,77380144655275690619691168),(1421,209463542431794),(1422,1121515067961442473),(1423,267424368331365064450291179545),(1424,554662426678488025538321612936),(1425,77380440019375640237776981),(1426,1153058408234295449),(1428,102762089250999145861496857),(1430,544986138352820277),(1431,1896141899846566056),(1432,544994934445768757),(1433,12987016787981905879113),(1434,999917328266420377),(1435,4464580494080934035506),(1436,103366957998188231062380569),(1437,15385449348664692277330),(1438,136904298733721),(1439,68010268698602296349024441),(1440,15975132599651529965590),(1441,1715937984991895608),(1442,1693419986183954488),(1443,1693419986183716889),(1444,36573253062157757671997462),(1445,25503178812),(1446,114857398609787486796751008),(1447,3984766966688788135956),(1448,9187564034978299257016),(1449,7084369478402897092693),(1450,616566683673625954576391217304),(1451,1117015867118518361),(1452,11437373174605322559519),(1453,132506654679203),(1454,1121528813870391512),(1455,186922882998292),(1456,25502064700),(1457,8264970106869923430552),(1458,58492846981491014125376546817803092000),(1459,136904768495799),(1460,4543735170972113644420168866857013),(1462,5192853996842433368176954202054808),(1463,1080969476504428716),(1464,1040437629144195241),(1465,1540284404780949526),(1466,1121520016569147573),(1468,77378373754333815150731415),(1469,77378373754333815083688096),(1470,968378385771577503),(1471,12618009843965539008582),(1472,1540284404780949574),(1473,1540287703919812681),(1474,1085498367583641769),(1475,1121528812863496361),(1477,1153058409979584713),(1478,64382716246792943017574548),(1479,127006546518185),(1480,106389051217824416216391709),(1481,11437274093764252966950),(1482,72846082657525255842046112),(1484,136904768757976),(1485,58487999441028388546257014971634647070),(1486,1071984270166581417),(1487,132506654728361),(1488,77380144799411771899814089),(1489,1085494518890553545),(1490,15906611389),(1491,1121517267924459716),(1492,1121523315305259177),(1494,1153058407294886057),(1495,1153058409979240617),(1496,77380144857966264442167465),(1497,869298094457921684),(1498,990910679572979865),(1499,125731753624171893032935449),(1500,242662544862056434120058617881),(1501,27985322076),(1502,208914793373781),(1503,14056711752231344865312),(1504,7822248249101095469207),(1505,128456079582043298905727017),(1506,25502253121),(1507,9445602263833748308137),(1508,13577312605488242237485),(1509,11437233557519181594646),(1510,116561924366499),(1511,7822248249101296885912),(1513,855785096552456355),(1514,136903493427353),(1515,9187564043775197585561),(1516,136904768684225),(1517,33249297426094277419147314),(1518,25502253109),(1519,959366237774971033),(1520,1441214007528054825),(1521,11363577188362450542617),(1522,59377386430484),(1523,569516497928940579173858312344),(1524,968374537346662553),(1526,101167216959509),(1527,229255087276087),(1529,106115154485414),(1530,8560262141533687939208),(1531,999917878961954975),(1532,131405465313438),(1533,72845197051658138817970329),(1534,4169459615997977436233),(1535,1044962119492493481),(1536,574462213715242948308965245064),(1537,106389936675054052161806368),(1538,8523364153085176045721),(1539,436900846807515168),(1540,240188780772708477731258933273),(1541,4169432591649957527602),(1542,999917878961758361),(1543,8191322753160931885214),(1544,123159530176605),(1545,15034122333),(1546,72543814282098657950105712),(1547,96721149938648736873586740),(1548,486442642000461874),(1549,3984938126016898572338),(1550,12215287859),(1551,1071984270166646959),(1552,1121520017173307590),(1553,70126220762172394527023240),(1554,106115154436265),(1555,7464481391734346883939873338064937),(1556,873787398823288983),(1557,77380144848943669944123561),(1558,27986362560),(1559,544997684298653751),(1560,13758865588),(1561,37222765380161964223345557337789350024),(1562,999917329072120009),(1563,72846562344937562891083951),(1564,864779649745617045),(1565,963877533245440151),(1566,208912914063413),(1567,108202661326181395658629161),(1568,123709890928812),(1569,819742003801809045),(1570,67103352950425747769720981),(1571,486442642000486450),(1572,9150666050922464641112),(1573,72846082657524706891448469),(1574,75264155603631956639121576),(1575,8117540287063193460908),(1576,121508921319589),(1577,8486511180289757937703),(1578,968378385771602073),(1579,103915929772194),(1580,1080961228892078247),(1581,13872496541113814360117),(1582,9187437914944326279304),(1583,968391031027835033),(1584,1044962121036144806),(1585,1085494517682479270),(1586,968378385771700377),(1587,7896071247043240837177),(1588,337795263773261852),(1589,8781690633209645703337),(1590,132507191533726),(1591,1040435979876753583),(1592,127005942538415),(1593,136905372639433),(1594,13872816334623797616728),(1595,1121513418693992617),(1596,1121518367436087494),(1597,93700237387198861648117847),(1599,1013427025690697876),(1600,208923317239988),(1601,1080961229026295973),(1602,8781695141206379913374),(1603,4464440851153048338457),(1604,69823657405488098287272086),(1605,3394597273063372791828),(1606,106389641527147772022104089),(1607,554657590975200557618915065928),(1608,1085494518689046718),(1609,8818584116956870533279),(1610,633898146676441610717519790248),(1611,42539961376466268848423338602996957336),(1612,1085494516742807721),(1613,98967321206824),(1614,968380035039019167),(1615,118209782268063),(1616,46527483079744882471913745198231060505),(1617,7010586999661312336025),(1618,8265105220905453977688),(1619,1121528813870391449),(1620,13614134027244725272656),(1621,824254950418882710),(1622,1589871835678965845),(1623,59377990426650),(1624,59377789083674),(1625,8855446054064213532768),(1626,93998041227164627107242025),(1627,1040449725718405294),(1628,8191327264457878782105),(1629,8523395679932774727833),(1630,14056927944257059872841),(1631,990910129817165977),(1632,1540297599524462662),(1633,7933059328929609195673),(1634,29621929599373639917387798),(1636,1531274456747122756),(1637,72542559768388708741775528),(1638,1612345848115879977),(1639,7140101456227233525095251621126152),(1640,136905372786886),(1641,1008923978503487577),(1642,633897842784581568847280406688),(1643,136354475982937),(1644,1884259),(1645,594281344819634421196094226568),(1646,959372836119945369),(1647,869298094457921700),(1649,1736787),(1650,1612349146718330918),(1651,108207347321663501030531124),(1652,72846562344933714600403120),(1653,105564391481393),(1654,1004422027338637506),(1655,12886376509),(1656,13758890173),(1657,25503334460),(1658,7121267470700773654676),(1659,846776247090618516),(1660,963883583378350277),(1661,72542190509206821572853780),(1662,1049456374747553989),(1663,959373385405841557),(1664,8117540287062723698850),(1665,549710667369892238125945831575),(1666,557140120994469054656531415198),(1667,1121528812863496375),(1668,100067638714425),(1669,106663500767381),(1670,1085491219281592478),(1671,113812339941558),(1672,1414166021283422234),(1673,108207716328610267183710272),(1674,954873080286224471),(1675,100065759666233),(1676,1693419987324641335),(1677,25502941276),(1678,28187295836),(1679,864741710151196714),(1681,1117010369560379481),(1682,633893310382795284248144634045),(1683,208923316879452),(1684,131953610039350),(1685,1040442578087477443),(1686,12886392895),(1687,1085497266528592047),(1688,208923316977756),(1689,136904768757975),(1690,342309858517016603),(1691,1080969475899990120),(1692,93094372479804847268708372),(1693,1490995),(1694,954868686333313087),(1695,111228259710937055728861288),(1696,136903694753975),(1697,115154353768900028120244272),(1698,6490896017779829669019916712968252),(1699,11806641322452274577456),(1700,633893310419657238951633584304),(1701,9445818439364708262048),(1702,1013430876733087897),(1703,927842140230459543),(1704,208920095653980),(1705,108205576227017358930927714),(1706,9445818463006825767088),(1707,12618036868861838139465),(1708,1008922878186299481),(1709,13872960466307769114728),(1710,614085967448978315447620894901),(1711,7822239208911122407465),(1712,116561655562329),(1713,77380144655278989490118816),(1714,27985969244),(1715,31133455745716408388345897),(1716,8265096218101628436561),(1717,1121502422369738918),(1718,72846082666531905810735257),(1719,1153054010657857726),(1720,9445818463005819134128),(1721,105565196853305),(1722,188572418711605),(1723,172627486744618),(1724,1878054926186635317),(1725,8892344075503443386521),(1726,93094003535900776901935128),(1727,77379554359467530467483801),(1728,7822320312739561152576),(1729,72846082585455016682102953),(1730,123157382692915),(1731,1693419987324903497),(1732,591804859909002772684238684311),(1733,31132865400358756529094694),(1734,15200531495736849113113),(1735,227055728476213),(1736,990909029500231833),(1737,64080152800031152443752504),(1738,873797844385079445),(1739,968380583385440407),(1740,208922243399872),(1741,25301614684),(1742,1153052361390407873),(1743,77378373754329416634458265),(1744,1396221449816309863),(1745,25502941292),(1746,9445818455309170507958),(1747,108206756557425999352709193),(1748,103371644043211582743494744),(1749,8377521562812139998024433421180951),(1750,1153052361390301359),(1751,132506050896047),(1752,1711499812681941100),(1753,58337681405931763935813792),(1754,7969853728537095381128),(1755,77379554490089513524912281),(1756,1572925),(1757,878301993499820183),(1758,64080448001994924782780472),(1759,1153058408905498777),(1760,75264487748615771623170200),(1761,7158165462447820128407),(1762,136903694753973),(1763,819738698890780713),(1764,1153058407294886041),(1765,126457260343401),(1766,1121515067961319577),(1767,1121528812796190873),(1768,1153058409375260853),(1769,864791194214326296),(1771,9445854489604955381913),(1772,414379000178581529),(1773,136904768495800),(1774,1080990367829262441),(1776,93699647181465995061690452),(1777,229263610101810),(1779,441406095501180981),(1780,8523364145387386757278),(1781,123709488029849),(1782,67707667714269987448725524),(1783,127558852468911),(1784,6198614972153513607223),(1785,1121528811856863385),(1786,136902151168150),(1787,633898146676441619514552549552),(1789,9445854480807251943593),(1790,1153058409308037273),(1791,1071984270166909123),(1793,130875075419350869669511228),(1794,9445602263833815408800),(1795,136902687924377),(1796,136905372377257),(1797,5192913422800354390787792018350265),(1798,9187446935889221238937),(1799,130306356609221),(1800,1121515067961434281),(1801,7822284278447064383545),(1802,1121523864993964185),(1803,1121523315305275561),(1804,954873082366664793),(1805,27985944668),(1806,93700237531319549295919200),(1807,97020466483683939853017129),(1808,72846340826355751168843929),(1809,1121514518205628585),(1810,1121523315103834265),(1811,136905372475561),(1812,616566985609860890511954862238),(1813,1080990367292391484),(1814,414366903537410068),(1815,1121528813467279513),(1816,77379554490087314904637600),(1817,118761685827758),(1818,1008923976489754678),(1819,11437945196087818256446),(1820,127558852796623),(1821,1121528813937238199),(1822,127558852665539),(1823,6490965352095059700885056257687612),(1824,4543794605697329732208096439378056),(1825,1121523314298626201),(1826,64684615385549057089372224),(1827,1585329197751656521),(1828,38219645809705563672320320992006635570),(1829,1121513418693976233),(1830,8265114239652265730206),(1831,1080990367292489896),(1832,8191322756459869184150),(1833,136905372786872),(1834,96717644530288698296041501),(1835,8781690621113876734121),(1836,116559507595304),(1837,100063678767145),(1838,100066833408057),(1839,136352864542825),(1840,1612420623430647895),(1841,25302007868),(1842,15435964527),(1843,109959283810407),(1844,72846340749793457857699976),(1845,1080990367828877417),(1846,855784546662342809),(1847,508967238012248105),(1848,72846082657517008967696537),(1849,15347943301145606537238),(1850,1693479915003781176),(1851,1121523313090666671),(1852,77379554359468630448930969),(1853,126457259958377),(1854,136355549610089),(1855,136355549347945),(1856,1121523864859771033),(1858,1711494314318413916),(1859,566289343781140376458908260503837001064456),(1860,1153058409308135593),(1861,4169450600000012083241),(1862,1153058408905482393),(1863,75264155630643657657573528),(1864,117655865073749),(1865,117661972242521),(1866,7084306391171655893096),(1867,7896161332229927804992),(1868,130857454854215),(1869,1711467926039396406),(1870,103370499773050383296290841),(1871,3210116310531473555481),(1872,1121513418157105309),(1873,11806353092075250327577),(1874,732894659248564759864371519496),(1875,70124486763725866201800840),(1876,67707667714269987448725529),(1877,8892344059559786389657),(1878,1013428126947401881),(1879,121509458256066),(1880,208922243399740),(1881,207272975958076),(1882,8892393616750088421569),(1883,72846488508412876058796185),(1884,70126220802706440843501704),(1885,8523409194030192042191),(1886,8892393620598915981505),(1887,1153052361591603374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c1cdc5870bed 0x204424b88a08867 0x1e246f9835b0f5a 0x11366398788887b) (w 0x204402a8dcd0f59 0x87c25a8ab9089a 0x1e22233c4eb05a2 0x12ac4ed44819b9e)) (q (w 0x1eb425088a11022 0x168423388050902 0x16bc26e44678f12 0x13ac21d850f0d36) (w 0x22643c687030f26 0x119c13e87ac8a0f 0x141c40d44678902 0x119e168821f08ce))) (q (q (w 0x1e242338e270fed 0x2aa407e8ac288cf 0x2a844b984a11d46 0x201404a87ad0232) (w 0x1bec3c4859f0b26 0x1b841848d650e8a 0x13ac2e288990f26 0x3f623387c305a2)) (q (w 0xf6432d831713b9 0x87c1178789012a 0x79c3d6448180ae 0x1b8407e8481045e) (w 0x119c16888990f26 0x13144ed44818a56 0x141e24080fd0f12 0x137451684b913b5)))) (q (q (q (w 0x20446718239078a 0x171407e84810a0e 0x71c0a886e10e06 0x22643b887930f1a) (w 0x87c295878909d6 0x119c02b87c305a2 0x8e61598dda81fb 0x298425088a11021)) (q (w 0xc5c21e881b100a 0x14ac11c87ad03ce 0x19a42338057045e 0x79e3c480fd0fee) (w 0x228418bc0950f59 0x201423380570926 0x1e240f385930b3e 0x12c52b8a8c887b))) (q (q (w 0x2f2c35886e700a2 0x20ac2e2816d0d96 0x341c1d787e700ea 0xdb440d84ab072a) (w 0x15f407e87f7045e 0x12843e1800f0b26 0x1e240f3859f100a 0x27c2338057043e)) (q (w 0x12c5ea87ac8097 0x2042025c0fd0fee 0x232a025c04b087a 0x2b24018838906be) (w 0xa5c4568bd3012e 0x35c2028c3b5184a 0x179c3c440fd8cc6 0x9945ff805683cf))))) (q (q (q (q (w 0xd7e57486230afa 0x1e242f08b850f11 0x237c2928c8886db 0xf9443a857704b2) (w 0x113a1f2c595070e 0x14b43eb840b00aa 0x1fdc44e874b115a 0x29cc3bf877d0f0a)) (q (w 0x12d4411882f09f2 0x2044286847d095e 0x15c449847b08ee 0xe1c53c80130f5a) (w 0x1e241f2836d0b2a 0xf9404b83c687cb 0x1e242ca83870e02 0x1e242ca8910878f))) (q (q (w 0x234496867a87cb 0x124421d8b48887b 0x12c411444f80ea 0x2c44492854488cf) (w 0x10ac3338b1513e6 0x1f5c2338909098e 0x4c227882f1202 0xe141c0843d0f5a)) (q (w 0x16542df83e506d6 0x206c1b680570f12 0x17843c4443d878e 0x12063308606889f) (w 0x10ac2ca85bf089e 0x35d422f45078f12 0x1f5a284c43b09d6 0x1e2448085af8096)))) (q (q (q (w 0x23c466046119046 0x20bc5a386358ef6 0x1eb428388230c22 0xf1c40d836d00ae) (w 0x188a283c36b100a 0x208c41784890c6a 0x206c1b680570e7a 0x30dc018436d878e)) (q (w 0x16542df830510ea 0x12021e3c7890856 0x10ac1e382630ae2 0x16fc1b5850706da) (w 0x201421e87890b2a 0xc3c0fc812286db 0x20141b683e4878f 0xf962f1879a86db))) (q (q (w 0xdb63c4880506da 0x2a6c4e4852508f5 0x1206227843d88f6 0x7dc0868663066d) (w 0x1a0435b8197014e 0x129431287830f0a 0x95c12c882f001e 0x164c3e1805702c6)) (q (w 0x37fc5c2857b0afa 0x1d40488ac90f5a 0x25641b687890902 0x29743d64481889e) (w 0x15da283c0750122 0x10f22b8c59702fe 0x18843c286b70a0e 0x1f0c1b6849f0b22)))))) (q (q (q (q (q (w 0x1e24227857100ae 0x15ca21ec4810fee 0x113c21e882f0b26 0x164c0b0443d8f12) (w 0xc345b0881082c3 0x58c56e81971a0a 0x25c053857b1536 0x12043fb800f00ea)) (q (w 0x3ab43d684a50b22 0x1a043be88b912b2 0x2be43c286b70f06 0x208c02b8161105e) (w 0x15c43e1836d087a 0x2b720b0c789089e 0x208c0b0847b1536 0x15ea0b0c44f087a))) (q (q (w 0xe3c4e3425984b2 0xf4c1e3416182c2 0x1fdc68d80d50c72 0x1e1c342877d1172) (w 0x196c4ec8658861b 0x15c4688966878f 0x346c5c287930f86 0x20bc24f89d91922)) (q (w 0x1bc41184eb078e 0x113c1b6878902c2 0x13ac6cd835e82c3 0x196c411883b105e) (w 0x1e2432c8c910cc2 0x206c227836d072e 0x2a3444743c782c2 0x22b401d839d0fae)))) (q (q (q (w 0x104468d84df0a5a 0x293c41184eb13c6 0x1d42bd8a9b02c6 0x2afc22f846306d6) (w 0x22e438d88f10e96 0x1df43bd878511a2 0x1f0c02b85910c4a 0x10ec2278789170a)) (q (w 0x20bc24683c70a1a 0xee1b681611036 0x14f40f58b850695 0x334430386090806) (w 0xf1c01d85930cb6 0xdb41cb87890b7e 0x2a24668403b889e 0x233a0f5c5930cb6))) (q (q (w 0x146431c846301e2 0x22e4478830d1a36 0x1df43bd87c300ae 0xbac21d835f170a) (w 0x58440d848d07d2 0xc40f5882f06da 0x1e242278303060a 0xec17e87f70b7e)) (q (w 0x3c624385088077 0x127c2758a4b0c41 0x1fc15f41619046 0x117c231803306e2) (w 0x2c140a28235157e 0x1c7436f86f311e2 0x1f5c60e877d0ef6 0x10ec162887b0c4a))))) (q (q (q (q (w 0x10a440d8335091a 0x102c0b0806f0a7e 0x198c6488d2f0a1a 0x15f401d87e70b7e) (w 0x1654402859700ae 0x5163c4820d0bca 0x5120b0cacf0245 0xb54160414585fe)) (q (w 0x5a40b28123147a 0x1bcc52b885b1442 0x171c112877d0ef6 0x18e42d884e082cb) (w 0x93c16082c301f6 0x1bcc38d885b018a 0x18843be877b02ca 0x1714180803107d2))) (q (q (w 0xec3f3822505d6 0x165c3e18057028a 0x3afa07dc57d0f12 0x178c07d81450cda) (w 0x267404041658f12 0x324429280819036 0x1dec478803b0fce 0x1654402862101f6)) (q (w 0x15f43c4859700ae 0x32420b2c1651046 0x1e240b281eb8a1a 0x7ac3c4416581f6) (w 0x20441141eb81f6 0x198c6488ebf0a4e 0x59401881eb0bc2 0x1dec478803b0fce)))) (q (q (q (w 0x165440281450c42 0x15f43c4859700ae 0x3af418d408181f6 0x29fc40240fb8cc6) (w 0x1e24244849f1036 0x1e242df80fa828b 0x292c31140fb8102 0x143427580570816)) (q (w 0x198c3458bb10c0e 0x2043c485bf028a 0x148c34540fb81f6 0x19b4097860682cb) (w 0x1e242df80fb1046 0x2063c485e10102 0x20444028c0510e9 0x127c0a287ad1036))) (q (q (w 0x1e242518489092a 0x22e42758d1a81f7 0x3ec483812f8efa 0xec3f380810fee) (w 0x182434286c681f7 0x346431f857d0f32 0x9cc06a82df09ee 0x18240fb8a1a81ab)) (q (w 0x5163c486610b7e 0x47403d88ab1035 0x255c188881100ea 0x216c68d863909e2) (w 0x18843be877b1172 0x19d435e81450afa 0x35413985c515ae 0x1e243fb88230cc2))))))) (q (q (q (q (q (q (w 0x15f412640d58b7e 0x1bf437488d11a32 0x1f9c112827301aa 0x1e2407d85e10076) (w 0x1fdc17680810fee 0x20601d87e70102 0x290c3d682650e55 0x206c27882d1194e)) (q (w 0x34cc40887d7183a 0x196c01d8b1503de 0x1e24040882f0b26 0x223453b87f681ab) (w 0xec3f3804b0fae 0x1e24040882f0b26 0x394c47b87ad04ca 0x354411804b0fae))) (q (q (w 0x20441785930cb6 0x131446e403b8f12 0x8744628be28103 0x96c0958c6c81ab) (w 0xbf461289371d7e 0x3f207dc2a3042a 0x16ac304411d8846 0x51669785e90856)) (q (w 0x7ae21d848d1095 0x277a126cc4115bd 0xdc11880590d4a 0x10d45af8b3701ae) (w 0x22e444e8cd916c2 0xec73d861f0efa 0x3ada06bc8050932 0x16fc06b842b0992)))) (q (q (q (w 0x512118c09f0f12 0x293c10682ff1192 0x19b430d803b0b7e 0x17da0a2c1330f12) (w 0x24c46482c500ae 0x4cc6d780310602 0x108c272824d0426 0xec73d84bf05ee)) (q (w 0x19b40a28adf122a 0x51611888110f12 0x30aa118c03b1055 0x31045d0430d8856) (w 0x19b410a830c8637 0x4ac5a680928697 0x36bc336811d0062 0x1f5c0cc8d3a86bf))) (q (q (w 0x13c421a89390e3a 0xd7c109831b1022 0x15c310877d1172 0x16fc21583130696) (w 0x1e24336803b19b2 0x369a0ccc1450f5a 0x98c2e98031012e 0x1f9c17e865903ce)) (q (w 0x3c0cb816302da 0x7dc10a87c300ae 0x36bc336803b19b2 0x1e0c3aa86810f12) (w 0x1eb440284a50c3e 0x8c40cc8e67028a 0x2044571881a83cf 0x18fc5b088ef09ca))))) (q (q (q (q (w 0x24c32c82c50ba6 0x47401889710256 0x1e0c45c875503ce 0x399c252861f0efa) (w 0x16fc6d78199100a 0x19b4118803b19b2 0x6660a287ad0f12 0x8c428e89a91035)) (q (w 0x1dec47881e78a1a 0x201473384a50c3e 0x6640a287ad0462 0x5142158eb4828b) (w 0x5163c485bf0332 0x10ec38e82bd09bd 0x1df445c863f0e36 0x206c244861f0333))) (q (q (w 0x16fc1898d2f143e 0x1e24331803b19b2 0x14340a2882309d6 0x18fc1328ad4857b) (w 0x1d1446888b90c46 0x14a429681030e8e 0xd7e286845b0912 0xb143c285310669)) (q (w 0x168c02b84330c42 0x8342f486090afa 0x25c41af881b143e 0x143415e840b07f6) (w 0x1e24331803b0b7e 0xaf60a2882309d6 0x1f9c162827904f5 0x1eb404b891b0946)))) (q (q (q (w 0x19643008b35123a 0x198c21089710062 0x36bc0a2882309d6 0x1f0a13cc789057a) (w 0x1f9c07f897d0d3a 0x58c1b58c9d08f6 0x19642e985630ac2 0xec66c89710062)) (q (w 0x1e246d786630462 0xc7421a886c84f7 0xe0c32c881110ca 0x9ec2f380fd186a) (w 0x18fc4cc82c50fae 0x1df43c188b90eaa 0x208c275861b19b2 0x9e418982bd028a))) (q (q (w 0x16fc3c4803b0cc6 0x168c52d820884f7 0x204402b87ad042a 0x187c4c186210946) (w 0x16fc13c831304f6 0x198c0a288230076 0x9e63c482bd1b5e 0x66628784eb0331)) (q (w 0x25c43a28e1b0661 0x85420584210a5a 0x188c2c3831304ca 0x122428781990c3e) (w 0x198c27582791036 0xec66c87890b7e 0x2bea0ccc1451046 0x2f213cc37f06ba)))))) (q (q (q (q (q (w 0x144c0b0427b80c2 0x127c30f877d1172 0x20141188e670b8a 0x5860a288230332) (w 0x1d2c0b0810f0a5d 0x13ac31f85c70f0a 0x127c30f877d1172 0x399c0a28823100a)) (q (w 0x2f1a087c2310332 0x177c3e187e7042a 0x198c3c18755199a 0x13ac31f82c50f12) (w 0x127c30f877d1172 0x399c0a28823100a 0x2e6a0b0c2310332 0x58408780270a22))) (q (q (w 0x22e42e384eb0c7e 0x187c3c2874b0efa 0x5144118805093e 0x43e11881991cce) (w 0xb141688cdd0fad 0x35c27588110c7e 0x1df445c810f0f5a 0x2014733849f0c3e)) (q (w 0x8c40a288230332 0x25601d809481af 0x2d7a087c0d7105e 0x53c02481950da6) (w 0x48c11e823f02d6 0x13444c8acf058a 0x1f0c02b8dcb001e 0x272c1538e09100a)))) (q (q (q (w 0x12c24b881b0fae 0x171428885130a1e 0x43c3d682310076 0x1e2406b882f0cd2) (w 0x208a087c81109e2 0x35c417810f01be 0x35c06f882e821f 0x5862558dc4828b)) (q (w 0x143c025881b0fae 0x20bc08781451046 0x26e41ca410f81ae 0x266410f8b1a8333) (w 0x10d42788cd90fae 0xc4e408803b057b 0x206c3f3886d176d 0x272c6e887ad1646))) (q (q (w 0x19a466c859f1be6 0x10d4278810f0f12 0xc4c15388110076 0xc760a280d7105e) (w 0x10d42788cd910d9 0x204424982a70076 0xc7440281451046 0xcd606b882f0626)) (q (w 0x6543f3814f17cd 0x454091816b0bbe 0x1d143a98ccf081a 0xcd435986cd0e26) (w 0x15f43e18057001e 0x3843d6888d13a2 0x208c18e88050926 0x13c418982a7028a))))) (q (q (q (q (w 0x8c401d85c51022 0x1e2406b882f0cd2 0x12ac4dc40e1821e 0x43c4d48230822b) (w 0x20bc07081151036 0x1502087c78901ae 0x19a45208bd70b42 0x5b46b587e6828b)) (q (w 0x16842b287c302c6 0xdd401d8cd90afa 0x38411881151036 0x376c3c480d7105e) (w 0xa9c08787350eaa 0x1eb424780d7105e 0x45440d8397028a 0x1e2406b882f01c2))) (q (q (w 0x20142608b50821f 0x20bc3c482a7021e 0x382087c0e101ae 0x65606b882f089a) (w 0x8c401d8269062d 0x654402810f0fae 0x22543f38b870f86 0x35c41787890cd2)) (q (w 0xb842218a8c84d3 0x1b9c36f871d14aa 0xebc03a8bcb0d96 0x299c3d68395001e) (w 0x5b410e82691036 0x1f0c02b8dcb0fce 0x33642e28b87112a 0x1e2433482310076)))) (q (q (q (w 0x1f5c06b882f01c2 0x6560ca8805021e 0x1f5c0ca84bd08cd 0x35c41780e1021e) (w 0x2a3406c893481af 0x185c21f8233046a 0xb6c2e286b9157e 0x1b7c45c80d70fee)) (q (w 0x15943ab86d70ea6 0x1f0c118837519b2 0xec1cb8dcb00ae 0x1eb43338dbe81b3) (w 0x386243848f1046 0x1e2206cc78901b2 0x13fc49a40e181c2 0xfb40fc81230ace))) (q (q (w 0x3c18580f5032e 0x1fdc2e287890be2 0x1adc3a988b901ae 0x1d6436a87570e32) (w 0x8c41ba8cd90aca 0xe5c6e580570f86 0x38406c83170076 0x46423240d98076)) (q (w 0x3d606b87f70462 0x10ec1cf821f0e39 0x2543d6800f01ea 0x1f0c6e580d902d6) (w 0xec66c87890be2 0x3660708231072e 0x12c4118667175d 0xd62025c78901b2)))))))) (q (q (q (q (q (q (q (w 0x1ae439881670b8e 0xec66c82311aae 0x5ac43840d989e2 0x36428b85190246) (w 0x210c5f3814f00a6 0x372c25e800f1022 0x236c3d687c300ae 0x1e243338e8d175e)) (q (w 0x1fdc01d8cd90b8a 0xdd422d839701ae 0x1f5c14a80e10462 0x27400b40d98096) (w 0x21b43d68811112e 0x13ac23287310232 0x364411843b1702 0x38402587d7052a))) (q (q (w 0x1fdc01d8cd90f12 0x8c41ba839701ae 0x30fc70487c28097 0x3c439a87d70eaa) (w 0x1e24243850f1702 0x35c3fb803b19b2 0x12c3f3823106ea 0x38246bc87d6813b)) (q (w 0x38bc3d689e10e62 0xdd401d8cd90f12 0x10ec02587e70462 0x1f5a06cc09d1046) (w 0x1eb438e821d1d1a 0x1f0c61f82530ea6 0x274411866701b2 0xec66c87890876)))) (q (q (q (w 0x8c41ba80d70fee 0xe52025c04b0fce 0x27625582a1052a 0x3663c4865b11b5) (w 0x154278849b1915 0xec3d683951022 0x206c1cb80d70fee 0x38606c87d70096)) (q (w 0x2fc20181031c19 0xa840488847002e 0x1e240708dcf14b2 0x386025881b072e) (w 0x15c6e5804d1b31 0x14bc2888e090f86 0x3aa43eb8295195a 0x1eb44118c130232))) (q (q (w 0x12ac25c84b11022 0x8c401d878908fa 0x206c1cb80d70fee 0x3642d7404d8096) (w 0xd1c64b40d9809a 0xf8c58140f198f2 0x3c2010c0210852 0x199c01083690a3a)) (q (w 0xec3c480d91046 0x12c40d839701c2 0x211a06cc0d7009a 0x36452c80f195ea) (w 0xe5c01d804d01c2 0xdba026c04b1036 0x8a4394866f0e2e 0x126c5708447044e))))) (q (q (q (q (w 0x137407c84e281b3 0x33341b985ad0246 0xe5c6e58c3f12fa 0x33642e381410e7e) (w 0x9c424d80530076 0x1f0c00780d70fee 0x10d404a87ad0b8a 0x13c4118804d0fce)) (q (w 0x10e43a940e19022 0x1a2406c835101c2 0x126c02985c713be 0x1714408843509e2) (w 0x9c4118803b19b2 0x1343f380d70fee 0x2543d687c3001e 0xdac40b882281b3))) (q (q (w 0x33641768d671452 0x9c4025881b0462 0x1343f380d70fee 0x2543d687c30076) (w 0xebc1dc8c2081c3 0x27145d3882307ee 0x3d601d84e509d6 0x38207ccbbf0c7d)) (q (w 0x362070c789084e 0x1e2407084ab1c12 0x24d206cc04b1036 0x1a6c408879301ea) (w 0x1eb401d8cd901aa 0x87406b87f705b6 0x24f206ac7e70fae 0x10d440884ab0cb6)))) (q (q (q (w 0x13404a80d901aa 0x35c3c4804b1036 0x366c68c404b872e 0xe5c73d80d70fee) (w 0x13601d804b105e 0x1f5c52c80f118bd 0xec145827f0f5a 0x20bc1cb80d70fee)) (q (w 0xa4c58940d58096 0x35416585f681b3 0x1343f384351022 0x20bc73d80d70fee) (w 0x1361cb803b0096 0xdac20585d307e9 0x11cc2a2806f0246 0x198417582ef05e2))) (q (q (w 0x136c41182c10a3a 0x13dc26a84eb09b2 0x18843be877b0de6 0x1fdc2e2878901aa) (w 0x12c4178e7b01ae 0x139430b83970076 0x356671804d0c72 0x20444118c4b08a5)) (q (w 0x139406a843509d6 0x206a026c789009a 0x78c2b040d58876 0x328409180e18aca) (w 0x18fc286851305be 0x19fc288828b0232 0x208c3d684eb12e6 0x10d440884a7095a)))))) (q (q (q (q (q (w 0x22e43aa86b70e96 0x187c3be87830f0a 0x171406a804d08fa 0x35c3fb823119b2) (w 0xec025882f1cf6 0x366c30f404d872e 0x39ec06b849f09d6 0xe5c01d804b105e)) (q (w 0x1df41128de281ab 0x1eb46f587e71a32 0x20bc73d80d70fee 0x1341cb803b0096) (w 0x30e2078c0d51046 0x22ac2298549012e 0x13c43f38811094e 0x35c68d822509ca))) (q (q (w 0x22e428e87890cc2 0x12944d58b370efa 0x3364078809f0516 0x20bc73d80d70fee) (w 0x1341cb803b0096 0x233a078c0d51046 0xbac16f81130516 0x146432c81230d32)) (q (w 0x79c2e98dab007a 0xddc07089a31276 0x2cdc3aa88f111de 0x12341ba87830ef6) (w 0x1984078881b15d2 0x17143c480d51046 0x35c3fb823119b2 0xec025882f1cf6)))) (q (q (q (w 0x2fda01ec04d072e 0x19ec05e404b8a3e 0x28341de83471b2a 0x44753842b0992) (w 0x9fc3f387d7009b 0x1fdc3c4826504e6 0x35601e880501ae 0x2042070c0571ce9)) (q (w 0x2c84411806b1306 0x1eb43eb801101aa 0x11f4132828b04fe 0x168c064861f0c42) (w 0x18fc3c988d101c2 0x35c3fb82df09ee 0x1e2401e88050076 0x24472880e881e3))) (q (q (w 0x14bc2868a2d18aa 0x388406a8823022e 0xa2c30e87e70f5a 0x168c3cb874b04e6) (w 0x18fc3c988d101c2 0x35c3fb82df09ee 0x1e2401e88050076 0xaa472040d581e2)) (q (w 0x4ec0248a1481e3 0x2c5a07ac0111642 0x554024813f1b2e 0xa743f389871c5a) (w 0x1b0c07887d701ea 0x20440ee82790db2 0x335c53981170022 0x186c2f888230ee6))))) (q (q (q (q (w 0x1a1437080c90032 0x3842d1818f0f32 0x1e2401e88050076 0x234406a862308fa) (w 0xb7c27b863f0f26 0x153200cc0d70fee 0xc3452781f71a8e 0x642158661139a)) (q (w 0x168c06a862308fa 0x1e64468868501c2 0xb7c27b863f0f26 0x201401d87890b7e) (w 0x6606b87f7007a 0x12742a681290f59 0xf4402842b08fa 0x1f9a064c7890cc2))) (q (q (w 0x29c13085690492 0xdac38e87550d6e 0x1e1400681a3035a 0xef41d9877d0f06) (w 0x1eb4010828b12ea 0x4a408080ff004a 0x33642a6810d024a 0x35c3fb82310076)) (q (w 0x32421a85d3061a 0xc4108831b1022 0x293c2df86070bce 0x168c330842b139a) (w 0x363c4803d100a 0x13243d68d9b12e9 0xc6c40884f1001a 0x19844e68211149e)))) (q (q (q (w 0x35c3fb85bf0856 0x1e2401e88050b46 0x14d40e28416801b 0x1e143c3874b0d0a) (w 0x4643bf86230a22 0x17143c485f10516 0x6406b87f7007a 0x143c55b402189d6)) (q (w 0x130c25b88111036 0xf4402803b19b2 0x3441184eb165a 0x843d680d70fee) (w 0xeea064c00d1046 0x974210867b06fa 0x38847538e6d0062 0x35615480110b46))) (q (q (w 0x3543f38d9b120d 0x1eb401e88050f12 0x13ac59687d70042 0x35c3fb800d1046) (w 0x168c60040d58192 0x20140088db50f12 0x1eb415480c9007a 0x13ac59687d70042)) (q (w 0x35c3fb800d1046 0x43e660881a81eb 0xeec399836b0706 0x3a468d84210f26) (w 0x1e242d180f51c42 0x1eb401e88050022 0x3441184eb0042 0x32606a80c901ae))))))) (q (q (q (q (q (q (w 0x287c61a8b350061 0x5d46cb8c3281ab 0x82c015801117f6 0xe40e38a3a81d3) (w 0x874716869b0ee2 0x24d43c982db04e6 0xe471087e68073 0x35407482a90fae)) (q (w 0x1eb4408881b04f2 0x11f425184950912 0x3441184eb0192 0x33642e287890b46) (w 0x201406b87f70076 0x382006c019007a 0xec06b800d025e 0x3260fb860c8073))) (q (q (w 0x25f40b685d30326 0x90c06c814f0fce 0x33642df85f7058a 0x161c02b87c30462) (w 0x3843c187550d02 0x2014215803b001a 0xe44118661007a 0x2ed206ac06b0f12)) (q (w 0xc5206ac0d509ca 0x293c08685e90192 0x24d427285450a9e 0x198406a87d705b6) (w 0x16fc01c88230856 0x15c01e88050f12 0x1e1c342877d1172 0x35c3fb800d01c2)))) (q (q (q (w 0x13c468d40398076 0x11f401c80c99022 0x34070877d1172 0xe206ac03b01ae) (w 0x35411088110986 0x1df401e88050f5a 0xe601d800d01c2 0x10ec28c807908c5)) (q (w 0x346cd80e080f3 0x48a06ac03b01ae 0x206c0ec888900f2 0x13942a283fd149e) (w 0x10ac33084bb01aa 0x17143c480211046 0x6401e88050462 0x34070877b11e2))) (q (q (w 0x1a9a00cc0390076 0x206c215866116da 0x11f425184911046 0x201406b87890032) (w 0x6601c809f007a 0x2044010c4f10da1 0x3843be88b90032 0x35c3fb803b001a)) (q (w 0x206c3098822801b 0x37444e58b8b0fce 0x167c06b87f70fae 0x10d4278803d100a) (w 0x3441787890cb6 0x6402a8c8a8033 0x6627880d70fee 0x20bc00c8c731021))))) (q (q (q (q (w 0xf44028789001a 0x208c699881a8033 0x31cc4088497090a 0x34417859f0032) (w 0x6601e88050f12 0x20bc00c80950f59 0x1d4c743400d801a 0x1bc2fe854c8033)) (q (w 0xe4c6dd89e501fe 0x22ac28e8da518f2 0x276c6398b150cce 0x3c00c4039897a) (w 0x26c2ff8b788033 0x96c3c0818b0cb2 0xa6c29b82fd1bea 0x306201ec5930cd2))) (q (q (w 0x13ac21d8af30b66 0x3562cd88e2812b 0x21f206bc16d161d 0x3324321822d0456) (w 0x14c44e88b915b2 0x1624007801909e2 0x35c3ef87a10fc2 0x3922029c5510596)) (q (w 0x156c02987dd044a 0x15a2029c18f0aa2 0x2d7a06bc16d0b9e 0x35c3e58a6f00aa) (w 0x251c28686590ba6 0x1b5c3aa86ef1612 0x1a7c34786190e46 0x14c1538c1d0d22)))) (q (q (q (w 0x15442ad884304ca 0x15f46724053831e 0x143432c85d30c5e 0x1a3c36b87551612) (w 0x1f9c0b682250d3e 0x15442ad884300a6 0x168454287ba80a7 0x19642e9862f0afa)) (q (w 0x1a7c36b8b090a1a 0x38243db40558ab6 0x1f2a06bcc1d044a 0x1f843db88a112ba) (w 0x70c1a940e18f42 0x35dc16784f11112 0x5bc3cf8d7d00fa 0xbb44a7895702e2))) (q (q (w 0x25746f08d93161e 0x2ce43dd40e99c4e 0x3b407080e90f3a 0x19642f485e70062) (w 0x9943158b090a1a 0x1b7436b86ef0dea 0x1a7c30c80550e46 0x11f402980d70d22)) (q (w 0x14e2a8855b1086 0x326c3de8e9f0f39 0xa6c14f8d930f6a 0x2f9a02ac265052a) (w 0x3863da80d79232 0x39640708d8f1b19 0x15434387bd0f3a 0x12c425e884308fa)))))) (q (q (q (q (q (w 0x18ba070c9270996 0x6440240e98cba 0x87c38e87ad01db 0x35c3eb40f58aa2) (w 0x210c074857d01ea 0x131c02980e1031e 0x197425884bd0996 0x156c49385510a56)) (q (w 0x8ac2e38b2881af 0x227445c8ad90c86 0x13c467785890032 0x3a63e8879f0f9e) (w 0x331428c80330d31 0x1c741ba893b0032 0x333434f86d706ee 0x3d62a8868f0eaa))) (q (q (w 0x44e3ff8e9f0f49 0x162408940f581ea 0xb1c36e823501ea 0x364c074821f1b1e) (w 0x35c13282950536 0x1544029824701c2 0x11f432e852b0ab6 0x12f442184c70996)) (q (w 0x112a029c9270962 0x3afc32c85930a72 0x14c415865d0bc2 0xb4c2e3864280a7) (w 0x2b6411580d79652 0x386278889d1172 0x2182029c0531059 0x143423187350eaa)))) (q (q (q (w 0x52c0c581f10cb2 0x15f403a8bc1033e 0x374414a88c702c6 0x132c23e865d1602) (w 0x14c25884bd1086 0x2ca2074c9270ab6 0x3a44d740f589e2 0x131c265847d0ab6)) (q (w 0x249c25884bd1086 0x3afa074c0530be2 0x67c48b41138ada 0x374414a88c71782) (w 0xb8c10c41179602 0x3a540958333066e 0x174c2f685eb0062 0x3a2402985c10be2))) (q (q (w 0x48e315857d0cba 0x196428689650fcd 0x210c49381170246 0x11f425e84cb0962) (w 0x253c3fb41238cba 0x20ac09188b10fce 0x132c493811701d2 0x1eb4373865d097a)) (q (w 0x48c3d641258996 0x48e32e88b10996 0xc9c07a82d30c85 0x1fda07ac8130f5e) (w 0x22e42e08bc50246 0x201a097c053024a 0x1c742ac812f01ea 0x3a426384cb044a))))) (q (q (q (q (w 0x227425884bd1086 0x14c2e081251172 0x1fa409187dc81eb 0x14c2e08bc501ea) (w 0x12f4265811701d2 0x3a609288b90cba 0x2d7c1538bed0c85 0x17045e287f709e2)) (q (w 0x11f445c889d1022 0x12f402980e90e62 0x96c638811281d3 0x3afa07ac65d0c5e) (w 0x22843d24113983e 0x39ba08bc7cf0ffe 0x44c2e981170b1e 0x18ac14d8dbd00aa))) (q (q (w 0x11f432e80f504ca 0x249c25e84c70996 0x1f5a02ac0e900a6 0x1e7207ac8111146) (w 0x44e3da87bd1142 0x48e23e826501e9 0x371c3cf82750f95 0x6ac07a87c3024b)) (q (w 0x11f432e80550246 0x15607484bd0996 0x1d4a097c5811055 0xdd4605413b81c2) (w 0x1a44274412f825e 0x1ffc2a885c109e2 0x4be10f82d1025e 0x1f443cf813b0f9d)))) (q (q (q (w 0x20ac097c12f19ce 0x132c02980e900aa 0x12c425e8843098e 0xc9c4d04053924e) (w 0x27846f1873080ab 0x1f9c3d68375044a 0x131c26588051056 0x3a625884bd1086)) (q (w 0x20c209dc7531cc1 0x22e46d1405580aa 0x1a1c616813a8283 0x202400c87c68277) (w 0x5566ee88310f62 0x4be09785a91ba1 0x1ebc3e2828714a5 0x344c1658155025e))) (q (q (w 0x1e8a097c6fb0ea6 0x15401087ef01c2 0x3774586812f1172 0x38400c40559086) (w 0x1eb4402882b0f86 0x179c64a857d1022 0x4ec02a85f10846 0x210c26384cb0a56)) (q (w 0xbf417584b1097a 0xc0c18280310cba 0x156493805301d2 0x48a070c4cb0f59) (w 0x2a32074c4bd0996 0x2a6411b8adb09de 0x1b7c40887c31616 0x1bb43eb8557113a))))))))) (q (q (q (q (q (q (q (q (w 0x1ec4358bb90dce 0x9ac3da41239036 0x3843f3812304ea 0x210c32e80e90356) (w 0x14c17584b1097a 0x3d2074cc1d00aa 0xc42f580d513ee 0x3a417e8303060a)) (q (w 0x14c26584bd08fa 0x1bec52940e980aa 0xb2c41681410f86 0x3a243ba87f70f12) (w 0xbac02a80e903de 0x3d632e84cb00a6 0x2d7c39387930041 0x5043668ea48043))) (q (q (w 0x1e9c40a87bd001e 0x1e2449180210ffe 0x220c02481630fee 0xa5474788d50e9a) (w 0x12f4265847d01ea 0x131c32e8e890962 0x8602a80e903de 0x15ec4028e9d0fcd)) (q (w 0x190c162823d0312 0x1e2449384f101c2 0x17ac15382fd03de 0x8417f83010062) (w 0x1e4c39188f100a6 0x3a47448b5f0e4e 0x11f402a84c70cba 0x3d625e84b11086)))) (q (q (q (w 0x1ccc40289e10fcd 0x1394321879301c2 0x10742bd854b06d6 0xb1418c887b0312) (w 0x3d4024823f0482 0x12c425e88430996 0x1e2449384c71d12 0x3a415382fd03de)) (q (w 0x293c18080310bd6 0x154029802105fe 0x8625e88110cba 0x1bf42cf8be11059) (w 0x253c24786e9100a 0x143428e881b15ee 0x1eb446c87f71732 0x1f0c46d87e710fe))) (q (q (w 0x197401086310556 0x2f8437f85f480a7 0x1563e187f719d6 0x20ac66c8cb51b41) (w 0x174c02a882d16ba 0x236400680530cb2 0x2e642be88db0fce 0x8431882ab0f86)) (q (w 0x8946c540538cba 0x94c40d803919c6 0x2e2c415880502da 0x1eb446c87f716ba) (w 0x99446d87e710fe 0x8431882ab0f86 0xe602982eb0cba 0x253c09a851d1035))))) (q (q (q (q (w 0x1bf441586e911fa 0x343c1658be107d6 0x236c3f3887f0f5a 0x197431882ab0f86) (w 0x1fdc01c882d00a6 0x34d201cc02111b2 0x1a5c65783c50782 0x3466c85d5074e)) (q (w 0x20ac133882d03fe 0x14e01c87d70fce 0x166c6998dd71415 0x281c3c98ceb0dd2) (w 0x34b4029803b19e6 0x1f9c133865d19de 0x20b401c87d70fee 0x13d42e286428077))) (q (q (w 0x35dc6888143147a 0x1bcc52a898705ae 0x368437388b90dbe 0x2d742d0882b0f86) (w 0x1f9c60e80211732 0xec67787d70fee 0x393a01dcd2d0072 0x2f6c40d40538072)) (q (w 0x20ac66c88050096 0x17a42f08b8b0062 0x343e18721105a 0x2e64318857d053e) (w 0x87c32e87f70042 0x174c01c87d70076 0x7b42bd805280ab 0x114c22a850519fa)))) (q (q (q (w 0x98c61d809b1a16 0x36fc5cc8ebf0056 0x1da474f8811053e 0x87c12380210c62) (w 0x1fdc01c87d70076 0x15432c851d1036 0x1c7407640538cba 0x33642c18e2b1716)) (q (w 0x1f0c02981871056 0x10ec2be829f0ed2 0x206c0068b990c62 0x15475f86590a3a) (w 0x197412380210a56 0x1f5c01d82c7043e 0x160a029c7f70072 0x20b43c48631053e))) (q (q (w 0xbc75f85e70bd6 0xb1c32e802100a6 0x1fdc01c87d70076 0x1565228a4680a7) (w 0x154416842312d5 0x18c46df829f0f86 0xc0c1828a4f0062 0x1fdc01d805305d6)) (q (w 0xe43eb80210cba 0x108c18f89bc8077 0xc040188a4f0042 0x2aec71b405385fe) (w 0xfe427284730c86 0x18c459e831f167e 0x8432e878905a2 0xbf417580390fae)))))) (q (q (q (q (q (w 0xbfc52783010062 0x1f0a029c03b00a6 0xac43f3843b115e 0x18c46a0821f1036) (w 0x17ac4168c211056 0x148475f85e7080a 0x1f5c010865d005e 0x26e029803b0072)) (q (w 0x2b6432184d90b6d 0x25f43a988b90eba 0x10ba070c82b19b2 0x2d7447e85ed140a) (w 0x194c06f82d101c2 0x15f42e9809b0fae 0x1f9c01c8c1d1732 0x18c415887c31a82))) (q (q (w 0x38601d865d0042 0x20ac6f1816d1ce5 0x2a6427a868c81d3 0x1b8c33b8643059a) (w 0x1cbc2ab85590f2e 0x2014007848f0d5e 0x1040748b5d11fa 0x1eb43f387c300f6)) (q (w 0x350421d82650562 0x206c06f8631167a 0x143428e821f05a2 0x14c04d80e10cb2) (w 0x197401c87d70076 0xf7422840218042 0xe60128c410a8a 0x10ba01dc5dd0bb5)))) (q (q (q (w 0x10628e84731c62 0x310c6dd836308a9 0x26e437886880a7 0x321a06fc3e1042d) (w 0x115a052c0a511ea 0x332a070c3970932 0x4cc73c8333039a 0x24ba074c2fd0532)) (q (w 0x10d422440ed8b3a 0x48e2cc8e6481eb 0x1e0412e802f010d 0xbf432f84b50cb2) (w 0x21e0108d410536 0x20b2091c1231059 0x12842af412f9cca 0x131462e8e40826b))) (q (q (w 0x254c402413b855a 0x8044fe8795134e 0x10544f585f88283 0x556289888a8287) (w 0x1e240a0c1410fed 0x350c4d041678f86 0x5be0a087c282d7 0x48c2be882d1046)) (q (w 0x8409787890b36 0xcec0aa837a830f 0xe841d18b3314ca 0x1e4c3cb87150e96) (w 0x3c20a84eb1342 0x156c2be81559046 0x128441141898042 0x175c2ec81890042))))) (q (q (q (q (w 0x144c0684189905a 0x1d2c296853516be 0x1e4c3cb84930e4e 0x1eb45ea89fd1022) (w 0x208c184841509d6 0x62441685d70bb2 0x61c010812f0f12 0x166c3e18123100a)) (q (w 0x269c2fc40d1825e 0x61e1538dda8247 0x1f7a0c4cbbb0e89 0xbb43db8e9b0286) (w 0xc3c37f8c268287 0x1562e0820100aa 0x1bc415f834f07a9 0x3bc06380c303fa))) (q (q (w 0x1e543c685b5037e 0x347c65880f9140e 0x1ed42758415148e 0x50c02a87bb0f6e) (w 0x4242eb826519de 0xad42e9812f155a 0x20b42e08021055a 0x50202ac0211046)) (q (w 0x1fbc3dc85c10b1e 0x8402a81418fea 0x4bc55682b5105a 0x22444b640558ba6) (w 0x170474541438742 0x65675784548327 0x174c6ff8aad138a 0x65e255812f01a2)))) (q (q (q (w 0x8042c782c90495 0x1e843ce8dd3044a 0x68e3d587a30f4a 0x92c37486fd1435) (w 0x6b610082ed044a 0x1f7c275858f0d05 0x8040d68d290fca 0x13ac17686ea835b)) (q (w 0x1eec3e087b70596 0x5e40d18141035a 0x1d412b81971a16 0x20b42eb85d904ca) (w 0x58c556802100aa 0x3442e98dff0aea 0x192443c4141825e 0x5060688a610282))) (q (q (w 0x3704411892302cd 0x8402a882d025e 0x26d455541978556 0x208c0b78387096a) (w 0x174c00982b7153a 0x1e24097882d01a2 0x5be02a8021032e 0x2c7a0d1cc6b1555)) (q (w 0xcb43d387f11ad2 0x1c9c3c9863a835b 0x6b421a86708387 0x1f5c0d6c1c31046) (w 0x174c3c4816f0346 0x304c02a812f105a 0x1560cb80210282 0x29d40be80f5153d))))))) (q (q (q (q (q (q (w 0x1e2412e810b0386 0x18c09e864b1826 0x2f3c02280470092 0x12c423e8575116a) (w 0x2ab46ff8ced0972 0x18bc2e9857308de 0x18e097805501a2 0x1e2460981ad131d)) (q (w 0x15445a8063105a 0x174c25c84b1155a 0x344319812f01a2 0x3446ed805580aa) (w 0x175c0aa87ac80c7 0xcb408981170bb2 0xa9c132855b105a 0x3445aa82b11246))) (q (q (w 0x4bc02a80630566 0x197c53040638042 0x156068805500c6 0x12842ec85d702a9) (w 0x4bc2ad882d1046 0x1eb440287c31246 0x18c1598e8080c7 0x18e09788c101a2)) (q (w 0x3d632f8e0b1bb5 0x18e068805500c6 0x50a085c2a11d01 0x15cc2ba836b02c6) (w 0x124372413d8b1e 0x1d2c05483a3191a 0x128420a86b70e32 0xa1c007858f0232)))) (q (q (q (w 0x3c143813c8283 0x105409780d10ba6 0x3543e1882d0942 0x59a09ec5d3025e) (w 0x20b403187b90b1e 0x170409187488287 0x4f43ce87a91c8e 0x15441684150286)) (q (w 0x344097810b01aa 0x31a2091c8230ba6 0x2b1c58382dd01ee 0x1a1432084df09ba) (w 0x1d143a788b90e36 0x10ec2e084eb0a5e 0x46410082870a1e 0x20043dd85d90916))) (q (q (w 0x48c40187ef0f4a 0x3442e9810b01aa 0x18c02a812f105a 0x1d2c088886681ef) (w 0x2b943cb83c50782 0x26fc28785c1177a 0x1ffc40085d90bae 0x163c2e0816a8247)) (q (w 0x32f45de413d8402 0x304c09e87bd0f7e 0x48e609883f0246 0x1fbc287818912f1) (w 0x208c60981230fe6 0x3dc06a8843105a 0x174c097805500c6 0x1efc71287a881ef))))) (q (q (q (q (w 0x269c3a585f9191a 0x17044d087950f2e 0x206446b87f3082a 0x154421843b1002) (w 0x48e031882d025e 0x1ba43a58e471205 0x268209ec7930f2e 0x323c09e882309d6)) (q (w 0x20b403180f70246 0x1ccc74c845e80c7 0x143c2758b330e8e 0x4bc0688123090e) (w 0x117a09ec5d3105a 0x8a411387330006 0x27f404a8af30f26 0x15043e740038a1e))) (q (q (w 0xc10e883f1c4a 0x1f7c2e0850f012a 0x15407b855b027a 0x18c091882d025e) (w 0x18e02a881b1046 0x1a144118a4d0f59 0xb2c4638c810f32 0x244c1c081850016)) (q (w 0x20b42b98575183e 0x18c2e980d10e7a 0x2f0c204400b825e 0x366417486510f2a) (w 0x1e2412a87410c5e 0xc41c28c61153a 0x4c0058303060a 0x4bc06885d30e7a)))) (q (q (q (w 0x2e416830900c6 0x240c5268a1b0f41 0x1e4c3cc86e90d0a 0x8041848d310596) (w 0x1e8454989a081ef 0x170400141239c6a 0x50e2458122827b 0x208c27580f71059)) (q (w 0x3de00583090eea 0x5565168c1d0129 0x5520b3c47f0005 0x3dc09780631c86) (w 0x208c3c480550016 0x3de10e80948017 0xa005c00b0f85 0x59c3f840038876))) (q (q (w 0x89404a41558876 0x376453740958a1e 0x28e431787cb0fc2 0x2543ee865f030e) (w 0x18c09780d109d6 0x2a3c3a040958016 0x31341b5846082cf 0x257c297840b0142)) (q (w 0x1ccc3a5834d12b6 0x1e8c6698e450e4e 0x143c3f887930f2e 0x2d9c27589fd0e7a) (w 0x2c04a81671086 0x344097805500c6 0x203c45087aa812b 0x26453687d5024a)))))) (q (q (q (q (q (w 0x197c0c38b671472 0x1e2404a87f50f82 0x15409780d10016 0xa7c4f4400b80c6) (w 0x4f4091409592ee 0xe5c2ad8e0719a6 0x1d046098843012a 0x1e240aa87dc8143)) (q (w 0x230441183970ab6 0x4bc031800b012a 0x20b43a080a101a2 0x18c005882300aa) (w 0x3da050c0d1025e 0x3de3cf85c10a1e 0x3dc24587890005 0x20b441183970ab6))) (q (q (w 0x2c05082ab056a 0x50a001c12f00c6 0xc3ee87a109d6 0x230404a80a1056a) (w 0x154097882d01a2 0x206c411800b00c6 0x1502001c02100aa 0x5043b5400b9c86)) (q (w 0x11dc083805280ab 0x662029c4ab18f2 0x29a031c4ab1376 0x22d2050c119050e) (w 0x2bc1d740a78b52 0x14b42a18aae815f 0x3464b0847f069a 0x3de6378d4f04b9)))) (q (q (q (w 0x12088c5130221 0x48e4db8893020e 0x4f620785110a59 0x7e011801f0a15) (w 0x214c19b8ba503e5 0x506106866d0266 0x2ec20a1c33f0681 0x9ac3ce41558b2e)) (q (w 0x49611781250f6e 0x840b3cab31045 0x22e40b3416b9172 0x19642f38a8a82cf) (w 0x30320b7c2fd1b5e 0x21cc47641898966 0x114408284230c06 0x22ac5d083fd08e6))) (q (q (w 0x198428e806f094e 0x129c2fd83fc832f 0x2f720cbc661032e 0x293a0ccc8b9001a) (w 0xb4450141a39a96 0x3ac21641ad9172 0x1ac5898bb508aa 0x310446940eb856a)) (q (w 0x2d9429741c5804a 0x6641418aec838f 0x17d42f981fa839b 0x7761ae845083b3) (w 0x296c4c681031c99 0x4cc58c4103898a 0xa3c0e9816f149e 0x2f7c0ae8c7e83a7))))) (q (q (q (q (w 0x309475f41e380d6 0x3f20f3c66505fa 0x293c018854b07ce 0x10a43368d4b0602) (w 0x7b61578aea81fb 0x367a0f7c2af17f5 0x41c082824d041e 0xabc09983cf1386)) (q (w 0x8540f741f18022 0x24c5d2854a83df 0x8542f380310256 0x273452780770696) (w 0x10203bc5a30856 0x141457740418cca 0x15fc2ea876483e7 0x7ee243846483f3))) (q (q (w 0x7fe3fa8e27104d 0x208a105ca1f1975 0x1d1c558420f8042 0x84622f87331046) (w 0x6dc0dc817918ad 0x84440d41798652 0x37dc1fc860e8373 0x86651887d48423)) (q (w 0x206c3d689490fcd 0x200424c880c844f 0x49443142299a2a 0x165422541258fb6) (w 0x75617f81d48457 0x35ba116c51f1b6d 0xbf452842318a4a 0xacc06742378532)))) (q (q (q (w 0x90e15988e0819f 0x3a633281d301d1 0x16741c384b704dd 0x92e28e88568493) (w 0x12cc10585ed1739 0x94e43a8c84849b 0x1f0a12acdaf0061 0x4cc738425780be)) (q (w 0xbdc0a08adc84c7 0x14742a441418856 0x21ec70242698cca 0x250c28d84250062) (w 0x4cc1528549045a 0x9be00f8cd4845b 0x9c619c81cf19a9 0x245212bce5b04ad))) (q (q (w 0x68e33281330346 0x18843de858d1029 0x1db440f427f968a 0x115213fc27f0f7e) (w 0x1ac66e887b06c2 0xf441ab42b78986 0x50e44e84470286 0x7c0eb8a4f0a91)) (q (w 0x33540f482710666 0x10945a582f4803f 0x1df4162887b1172 0x19940d1827f003e) (w 0x17c15281330992 0x50c407401f856e 0x172400e811b0e12 0x1c240a1411b88c6)))))))) (q (w 0x50e406801d803a 0x29ac16a85c90236 0x186c41988430c76 0x23c43be88b91826) (w 0x8943c2874b0ef6 0x11b9d66 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1878051628054650904),(1,16712073327),(2,819744752983539863),(3,569517707924774943317057503384),(5,75264155626139508274430105),(6,109),(12,8437759725123766593196574531461145),(14,567609100621767513211244340651030844112924),(15,557137702626230918240845897784),(16,2040033),(20,222656339492894),(28,77379554490087315307069596),(29,1765473183786131486),(30,5050916748836395586628973665517720),(32,72543851184606650215964832),(33,5192891137762883263382887425548465),(34,7822284279548522750104),(35,873787398487720084),(37,1013428677844066463),(38,4888635186667774761822311968743577),(40,64987621986560912378994857),(41,616559127186155482906608713880),(42,913664128461906171837857210393),(43,11275182137),(46,46528578015425499835378633176240037896),(47,905329640121639065),(48,959373384130699413),(49,616566985277810486687594717336),(50,8744797139563191902377),(54,1013428677709832349),(55,1085498367181250750),(56,1121528811856789657),(57,5050874653434450910525082240876697),(59,9445818456958035304617),(60,1540279456911056921),(64,9445854494553160720537),(66,10256777044239291965461),(67,616566079136794050882308472984),(68,819714512386752594),(69,72846340961485183218540697),(73,9445746381770938777759),(74,9187523510827990048937),(76,9445773420412878356569),(77,108504892618946119511457833),(78,616563660731806546457364209847),(80,693275741697858322191322628104),(81,693273021577830176428665282580),(82,455617247277708161600534552596),(83,616566683599766919587936272552),(87,5050889508714959228579277362634901),(88,1835101),(100,25503105216),(102,57491017592006107772137448647944216594),(103,1121528813870129305),(104,479174404018094896419204732813829007401045),(106,1121527164602605737),(107,114860497063737793953677337),(108,959370087005331609),(110,1121523864993988761),(111,42540184515161372906277338194111889576),(112,1693485409407508553),(113,77379997130867645116514480),(115,616563962963256941016599928984),(116,8301904128514842755225),(117,75263897385250317653057689),(118,69822882502625414641688712),(120,4543794605697329718690700487499912),(121,11437233557518980227103),(122,75264192569184845861290177),(123,8523323608043005337753),(124,3394493677627224031264),(125,77380144799395826497921193),(126,596755108576940985357163692192),(129,616561847343077120114682962056),(132,1121523315238166681),(133,1121523864859762841),(135,1540348728425848902),(136,12986944725439595683871),(137,64079710024130187886002216),(138,9187564034429348749493),(139,64080447947936331796643896),(141,513183032041617758879500117447205896773656),(142,8892393616749014556848),(144,55617340025842873998188680),(145,69823399142073763710132376),(146,594271671863388846542696611925),(151,16108011631),(154,279805582297433740430358683673),(157,75263897371727973898723464),(158,12987016787981905887311),(160,4888617854298852488827530351411353),(161,38092772891250459828957653748031917035102086201372),(162,75264524561030878875525273),(170,77380144857966264375058601),(171,7379562404181669642273),(176,1121514519011008693),(178,1085494518890373279),(179,27986231349),(181,27986436149),(183,9445818455308230910105),(188,5213153742139295092640780224110728),(192,855785096552505507),(195,136904768495797),(196,1013431976378753177),(198,136904701305001),(201,508957339790270505),(202,8154433775210545561748),(203,8892398120349514522837),(204,3416117),(211,1049443179064270998),(213,1153058409308160169),(214,27985322037),(217,574464934093543529900582158500),(220,4543789650005248686002906621165638),(225,22885007452),(226,8302007727800288903324),(227,7140240110045289796713630539513888),(228,269893900516243557038376058904),(230,66527433236521),(233,77380144799395826497921192),(234,9445800424965594783904),(236,4337995893585102826916734974080291140679311390),(238,990910679573143747),(239,459390804176461861),(240,11437233557518980341782),(241,1013427026294808729),(242,128452426897000134244384806),(243,1071980419325812905),(245,36573843407510461259120690),(246,77379554359468630784417945),(247,8892235973167320187033),(248,42539859942132911920619180518236561561),(249,72846082639509208333557920),(250,1085473624813813926),(252,4464621031976145125432),(253,463924093772177440),(254,34155032438498081972142108),(255,9187487447940137222208),(258,229253677768739),(260,4706088541220902511881684694409369),(261,1040450275608215705),(263,2039904),(264,633898146676441619514149888176),(267,42540184515161372647941853069813596328),(268,1008923976355536948),(269,4868352778877179779426981237825672),(272,229254080667672),(273,7261949425668344683302933129347127),(275,103371053603253043096862790),(276,963886881912594521),(277,9445818460257040015535),(278,5192853998051396090283081827000473),(280,1153054010188095678),(283,118210453495961),(284,136904768495769),(289,9445854489053589151897),(292,1040449724912836761),(293,127008694264009),(294,8560329705424642449561),(297,8892375605648637223070),(298,1085489569812979870),(299,60755643698602216168300601),(300,8781690619464139595927),(305,8892344074403931758745),(308,8302025743849005523104),(310,11437526295343385714710),(311,5192891136554658433556057186173088),(316,70125630596977421876273305),(317,534854479429344209761427701896),(347,959377234502000793),(350,15436513365),(351,777449921159941761851711537170),(370,72846045642421775199707288),(380,70125261608049452212535432),(397,77380144799411771429953708),(399,68010268680583499793031353),(400,824258248953856148),(401,77681712126471886171611286),(405,9187518997331550052505),(406,1008922878186553433),(418,12027736557651680100423),(420,103366736641765695558180895),(426,12544182333624451440713),(429,1121528812662235329),(434,1540284404713578521),(444,14352026299393808851010),(456,42540184500305789576100482492153725096),(458,5050889509017264529007674656194712),(460,841829151022691322067925131317),(461,8486258945170419974200),(467,8854932610719800705084),(468,136905372786869),(469,41376886855392946000521438505370574997),(471,75264118741675603815604374),(474,959378883769442473),(479,108864806084683),(486,12986944728738331992133),(487,8301940162808614428822),(491,534850852614991881575043637396),(492,11364149196093332561970),(493,1693476617408675961),(496,633898146455076187030410559663),(498,132506654990537),(504,12618072894360322195535),(505,1040437629546848425),(510,9445746396616225120464),(511,122609439637699),(512,67707668182681183609929784),(515,136904701567177),(520,12986944728738331992137),(521,34156213156237183015198773),(524,810731503931039785),(527,61662338058802992224895112),(539,208914457788481),(555,1693485414709403736),(558,116561118208064),(616,42540326499454122751438858546780045464),(617,1117019715409215577),(619,7139687984253964598112496797622297),(630,7139962842307603423298379156488278),(633,1044962120096473257),(637,102762273731957281459183645),(638,4543789643962648990998192661905473),(640,94569275646117),(644,29319919509905215544893493),(650,105565331071033),(665,111225344864155832655814697),(667,633898146159757123073441390744),(672,75263491484806059574755481),(675,126039372140903344328343576),(686,93695551495308344738373654),(687,2292167330180577269163892404461593),(695,75264229494189942858244277),(696,8892402627246200119465),(700,1044962122244219081),(707,126455112474729),(732,1630363545496248362),(737,279807697917618073728532881449),(742,1044962122109862046),(759,131957436235935),(763,544992735690981432),(773,75263897380746718025556104),(787,27985281121),(802,77380144848956864352297136),(823,213859441066002),(824,102764302914341634648457269),(825,216058464321554),(826,216059135492124),(827,218257487577106),(828,220457182003228),(829,873798943896707223),(830,27985150012),(834,3547457),(835,136905372393641),(836,213310356422684),(838,217708402933788),(840,227055728476210),(841,213860246470686),(842,240188780772717486579110027289),(845,231453774987314),(849,2285845),(850,3252501),(853,1042415034578023264546399698964),(854,153387106943006),(858,3449113),(859,3514649),(861,23576414872910430543773720),(864,75264155635157153627930792),(871,67707778903700019390783641),(872,25502122049),(880,3449141),(884,3449143),(887,3547447),(888,3383611),(889,3416379),(891,117654254461013),(892,436896996973273113),(897,3383643),(898,123159665344601),(901,69521130699095920522174550),(902,3252551),(903,1558298803693043741),(904,2109625644049796111800783270625302),(910,229254751731762),(912,4169459615997977174057),(914,1736797),(915,3449173),(921,3449175),(923,96717644530287597978984473),(925,11806425149670160785449),(926,1121523314298642585),(928,1121523315104096440),(933,3514721),(934,828761848514101396),(936,77380144655277889508679840),(938,3481959),(941,96722921015237595484061756),(942,3416427),(943,3481963),(944,1044962118821265566),(947,3023201),(951,25502842972),(952,3394471156330082484260),(953,123155503849561),(954,864791195288797241),(955,136350717059177),(956,1117015866313211993),(964,1966189),(965,1630365194763690058),(967,25300926524),(968,111230030877639140317077528),(1014,1116998272919437369),(1029,1117010368755073113),(1049,1117015867253227609),(1050,123159664599129),(1051,136355549855849),(1052,1612350795918270505),(1054,864791195288543289),(1055,1008923978503880793),(1056,972894630655205529),(1057,14363033683),(1058,1693419987928932408),(1060,65289410674559257953902742),(1062,50581293408292),(1063,25300926556),(1064,215509513912350),(1065,72846082535912671599263897),(1066,9187451444438664585364),(1067,1040455223880638665),(1068,208914457567285),(1069,3383607),(1070,136903694753945),(1072,1612350795985772582),(1076,93695551328666912121307177),(1082,132507192058014),(1083,131407143297182),(1084,1121518367436087446),(1085,112163139592373),(1088,169328549208100),(1089,1121496924677259414),(1090,8302003221451882635424),(1091,968391031363518614),(1094,1121528813937238197),(1097,1040449725718405270),(1100,25502163004),(1101,105565330579510),(1102,3416405),(1103,36573843380489414056230980),(1105,684595527576649781),(1106,132507191853214),(1107,36573400640615597048528916),(1108,77380144655278989020307616),(1109,123709488275606),(1112,1153058409375342773),(1113,1153058408234655928),(1114,1121523864994226360),(1116,3416445),(1117,3121529),(1119,1153058409375342761),(1120,136904701386921),(1121,990910679573176515),(1123,1121500773102297238),(1126,1121515067961417897),(1128,3449209),(1130,64079857656638373778096279),(1131,123159664369750),(1133,1153058408301519029),(1134,1153058409979633880),(1135,113262516822174),(1136,9445854489053589078169),(1138,3121493),(1139,106115154485398),(1140,959367338091905177),(1141,1121523865061089461),(1144,3383639),(1149,1040442027123581097),(1151,1085495069049020623),(1152,1121528813870047413),(1154,228706539602008),(1157,1085494517279744158),(1158,77380144799410672119767247),(1159,968391031162069145),(1167,693273021061321334668216442900),(1168,67707741969657479320797272),(1169,131954818482281),(1172,15906611372),(1173,869299193969451174),(1176,70126220802705891154796680),(1177,6752323574330410852500),(1179,8301904129064732852384),(1183,1693419986854780953),(1184,1071983718397690025),(1186,767586904509744824182049849366),(1189,4665484111256481818070450279432217),(1190,1396151622304178198),(1194,111225344864161882050404425),(1195,1396151622371303446),(1199,1585320400987529296),(1201,7464421968192137669240746486276137),(1204,1540314641954693175),(1205,633893310382795284248077254808),(1208,13826007231),(1213,106389641527148872808964169),(1214,108202919607636519910039593),(1215,106389051217826615239647257),(1216,4464621025928227291209),(1217,1693419987324903509),(1220,1612350795985772614),(1221,74962256302719313584382120),(1223,594278926525201263928884265012),(1224,3579091739248066789408),(1225,544994935519805496),(1226,3579082729298489434137),(1227,4543789653635235963890060243992660),(1229,77380439803184168507408544),(1231,508967237609553962),(1234,6287802019077125185725624383627314),(1235,3481969),(1238,1071984270166532259),(1241,34155954856778657585242137),(1243,1040453574143418569),(1245,1121528813870317761),(1246,136903694753976),(1248,127242910916704578211946521),(1249,534854781291855223646099546248),(1250,1121517267924459668),(1251,13825990839),(1254,9445818460806795616425),(1255,229254751756343),(1256,1153058409979224233),(1257,1396151622371303462),(1258,1396172513696210985),(1259,106115154305177),(1260,127008560046263),(1261,136905372795096),(1264,103366367679854926216224793),(1267,72543814183013966576222264),(1268,1040435979876753577),(1269,3121521),(1270,4169459615997977133104),(1271,1121499673590669460),(1272,132506655056073),(1273,122608902586519),(1274,1008910231185637528),(1275,864790095777169465),(1276,71637414930178279128506504),(1277,68010268680586249377489056),(1278,25502253153),(1279,1085494518219350169),(1280,23019094076),(1281,25502294076),(1282,1013423178809458849),(1284,544994934445801528),(1287,9445818463007429746864),(1288,8523364136590689722526),(1289,616561847342982539574571638920),(1291,96717644530288698296016921),(1292,959372835851509917),(1293,1441187618645008432),(1294,1067474072463122637),(1295,14967038126),(1296,1396149973103861798),(1297,13872816333525359730792),(1298,1540282755513507862),(1299,98967321780281),(1300,436884902144049177),(1301,8560329704325131124887),(1302,15034138719),(1303,1008923978503020628),(1305,22971951954095916701679640),(1306,1153058409375260825),(1307,1153058408100274329),(1308,1153058409308397769),(1311,1153058408301519001),(1312,1153058408100192409),(1316,34155954870293305429254217),(1318,96718234970215894344867865),(1319,15101321390),(1322,229255087153202),(1323,27984945202),(1324,999917878961954969),(1325,999917329071923353),(1327,109962438058089),(1328,1153058409375523029),(1329,26642898978),(1331,1153058408234492057),(1332,11806353092075854405663),(1333,25502294061),(1334,1153058409308299417),(1336,1153058409308414153),(1337,1693419986855043128),(1338,1040449724778659998),(1339,436884901741387801),(1341,1153058408234410137),(1343,1085498367583903945),(1344,6641512467009475346465),(1345,633897843965299307398567567519),(1347,12544200349672429494291),(1350,22972025781609006702493714),(1352,1121515618521759768),(1355,66801121355909952204644488),(1361,544988886930489397),(1362,92367097372725),(1363,128106796474565),(1366,1121527164602867913),(1367,12617996333166656921670),(1370,3579091739248066953269),(1374,990910129817329860),(1376,2892097),(1377,3579091739248066732064),(1378,767592345487589822659620749368),(1380,968380584794800279),(1382,25502122013),(1383,25502162973),(1384,1116998264529788969),(1385,8302003207706644914329),(1390,123710025162926),(1395,968384434159337630),(1400,1121520016569147575),(1401,486442092378865738),(1403,7896071254741902671960),(1406,7969961830872748826777),(1407,136903627645081),(1408,1121500773102297254),(1412,6937153597319948840089528862171218),(1414,72544035634020342270066772),(1417,959370087072440473),(1418,1121528813870391509),(1422,1121515067961442473),(1425,77380440019375640237776981),(1426,1153058408234295449),(1430,544986138352820277),(1431,1896141899846566056),(1432,544994934445768757),(1433,12987016787981905879113),(1434,999917328266420377),(1436,103366957998188231062380569),(1437,15385449348664692277330),(1440,15975132599651529965590),(1441,1715937984991895608),(1442,1693419986183954488),(1447,3984766966688788135956),(1449,7084369478402897092693),(1451,1117015867118518361),(1452,11437373174605322559519),(1453,132506654679203),(1455,186922882998292),(1456,25502064700),(1457,8264970106869923430552),(1459,136904768495799),(1460,4543735170972113644420168866857013),(1462,5192853996842433368176954202054808),(1463,1080969476504428716),(1464,1040437629144195241),(1465,1540284404780949526),(1466,1121520016569147573),(1469,77378373754333815083688096),(1470,968378385771577503),(1471,12618009843965539008582),(1473,1540287703919812681),(1474,1085498367583641769),(1478,64382716246792943017574548),(1479,127006546518185),(1480,106389051217824416216391709),(1481,11437274093764252966950),(1482,72846082657525255842046112),(1487,132506654728361),(1489,1085494518890553545),(1490,15906611389),(1491,1121517267924459716),(1492,1121523315305259177),(1494,1153058407294886057),(1496,77380144857966264442167465),(1497,869298094457921684),(1498,990910679572979865),(1504,7822248249101095469207),(1506,25502253121),(1507,9445602263833748308137),(1508,13577312605488242237485),(1510,116561924366499),(1513,855785096552456355),(1514,136903493427353),(1516,136904768684225),(1519,959366237774971033),(1522,59377386430484),(1524,968374537346662553),(1527,229255087276087),(1529,106115154485414),(1530,8560262141533687939208),(1532,131405465313438),(1534,4169459615997977436233),(1537,106389936675054052161806368),(1539,436900846807515168),(1540,240188780772708477731258933273),(1541,4169432591649957527602),(1543,8191322753160931885214),(1544,123159530176605),(1545,15034122333),(1546,72543814282098657950105712),(1547,96721149938648736873586740),(1549,3984938126016898572338),(1550,12215287859),(1551,1071984270166646959),(1553,70126220762172394527023240),(1554,106115154436265),(1556,873787398823288983),(1558,27986362560),(1559,544997684298653751),(1560,13758865588),(1565,963877533245440151),(1566,208912914063413),(1568,123709890928812),(1570,67103352950425747769720981),(1571,486442642000486450),(1572,9150666050922464641112),(1574,75264155603631956639121576),(1575,8117540287063193460908),(1576,121508921319589),(1577,8486511180289757937703),(1580,1080961228892078247),(1581,13872496541113814360117),(1583,968391031027835033),(1585,1085494517682479270),(1586,968378385771700377),(1587,7896071247043240837177),(1588,337795263773261852),(1589,8781690633209645703337),(1592,127005942538415),(1593,136905372639433),(1594,13872816334623797616728),(1595,1121513418693992617),(1596,1121518367436087494),(1597,93700237387198861648117847),(1599,1013427025690697876),(1601,1080961229026295973),(1608,1085494518689046718),(1609,8818584116956870533279),(1610,633898146676441610717519790248),(1612,1085494516742807721),(1615,118209782268063),(1617,7010586999661312336025),(1618,8265105220905453977688),(1620,13614134027244725272656),(1621,824254950418882710),(1622,1589871835678965845),(1625,8855446054064213532768),(1627,1040449725718405294),(1628,8191327264457878782105),(1631,990910129817165977),(1633,7933059328929609195673),(1640,136905372786886),(1641,1008923978503487577),(1644,1884259),(1645,594281344819634421196094226568),(1646,959372836119945369),(1647,869298094457921700),(1650,1612349146718330918),(1652,72846562344933714600403120),(1654,1004422027338637506),(1655,12886376509),(1656,13758890173),(1657,25503334460),(1658,7121267470700773654676),(1659,846776247090618516),(1660,963883583378350277),(1661,72542190509206821572853780),(1663,959373385405841557),(1664,8117540287062723698850),(1665,549710667369892238125945831575),(1667,1121528812863496375),(1668,100067638714425),(1670,1085491219281592478),(1671,113812339941558),(1675,100065759666233),(1677,25502941276),(1678,28187295836),(1681,1117010369560379481),(1682,633893310382795284248144634045),(1683,208923316879452),(1685,1040442578087477443),(1686,12886392895),(1687,1085497266528592047),(1688,208923316977756),(1691,1080969475899990120),(1692,93094372479804847268708372),(1694,954868686333313087),(1695,111228259710937055728861288),(1696,136903694753975),(1698,6490896017779829669019916712968252),(1700,633893310419657238951633584304),(1701,9445818439364708262048),(1702,1013430876733087897),(1704,208920095653980),(1705,108205576227017358930927714),(1706,9445818463006825767088),(1708,1008922878186299481),(1709,13872960466307769114728),(1710,614085967448978315447620894901),(1711,7822239208911122407465),(1712,116561655562329),(1713,77380144655278989490118816),(1718,72846082666531905810735257),(1721,105565196853305),(1725,8892344075503443386521),(1727,77379554359467530467483801),(1728,7822320312739561152576),(1729,72846082585455016682102953),(1730,123157382692915),(1731,1693419987324903497),(1732,591804859909002772684238684311),(1736,990909029500231833),(1739,968380583385440407),(1740,208922243399872),(1741,25301614684),(1742,1153052361390407873),(1743,77378373754329416634458265),(1745,25502941292),(1748,103371644043211582743494744),(1750,1153052361390301359),(1751,132506050896047),(1752,1711499812681941100),(1753,58337681405931763935813792),(1756,1572925),(1757,878301993499820183),(1758,64080448001994924782780472),(1760,75264487748615771623170200),(1761,7158165462447820128407),(1762,136903694753973),(1764,1153058407294886041),(1767,1121528812796190873),(1768,1153058409375260853),(1773,136904768495800),(1774,1080990367829262441),(1776,93699647181465995061690452),(1779,441406095501180981),(1780,8523364145387386757278),(1781,123709488029849),(1782,67707667714269987448725524),(1783,127558852468911),(1784,6198614972153513607223),(1787,633898146676441619514552549552),(1789,9445854480807251943593),(1790,1153058409308037273),(1791,1071984270166909123),(1793,130875075419350869669511228),(1795,136902687924377),(1796,136905372377257),(1799,130306356609221),(1800,1121515067961434281),(1801,7822284278447064383545),(1802,1121523864993964185),(1803,1121523315305275561),(1804,954873082366664793),(1806,93700237531319549295919200),(1807,97020466483683939853017129),(1808,72846340826355751168843929),(1809,1121514518205628585),(1810,1121523315103834265),(1811,136905372475561),(1812,616566985609860890511954862238),(1813,1080990367292391484),(1814,414366903537410068),(1817,118761685827758),(1818,1008923976489754678),(1820,127558852796623),(1821,1121528813937238199),(1822,127558852665539),(1823,6490965352095059700885056257687612),(1825,1121523314298626201),(1829,1121513418693976233),(1832,8191322756459869184150),(1833,136905372786872),(1834,96717644530288698296041501),(1835,8781690621113876734121),(1838,100066833408057),(1839,136352864542825),(1841,25302007868),(1843,109959283810407),(1844,72846340749793457857699976),(1845,1080990367828877417),(1850,1693479915003781176),(1851,1121523313090666671),(1853,126457259958377),(1854,136355549610089),(1855,136355549347945),(1856,1121523864859771033),(1858,1711494314318413916),(1860,1153058409308135593),(1864,117655865073749),(1865,117661972242521),(1866,7084306391171655893096),(1867,7896161332229927804992),(1872,1121513418157105309),(1873,11806353092075250327577),(1875,70124486763725866201800840),(1877,8892344059559786389657),(1880,208922243399740),(1881,207272975958076),(1883,72846488508412876058796185),(1884,70126220802706440843501704),(1885,8523409194030192042191),(1887,1153052361591603374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x740d1c50f101d 0x29ac16a85c90286 0x894759811b0c76 0x304c30d88331086) (w 0xc242a3877d1172 0x186c41986230efa 0x14bc000880e803b 0xc42f386590a1a)) (q (w 0xcc40868127041a 0x304c30d88330666 0x198c3c2874b0efa 0x604f8eb3058a) (w 0x46e0b481710f89 0x16429788a70345 0x188c3c2874b0d76 0x71a0a1c6930d42))) (q (q (w 0x1c7c0a1801b01a6 0xd2403e811b0d26 0x58c6318c53158a 0xe5c1128a21049e) (w 0x1dec478885b1086 0x20cc31187850e96 0xc41f485f10c36 0x417582ff0602)) (q (w 0x304c311801d1d66 0xe5c30d801f1066 0xa9404f822f0612 0x95c3f382b700be) (w 0x6e2bd85a68003 0x11e400ec0ab047d 0x1814197401f896e 0x316400d40ab8666)))) (q (q (q (w 0xcbc055864d040e 0x186c50f82ff0666 0x12dc02f8473054a 0xbfc197401b8002) (w 0x19c0188025040e 0xeb405f80c1011e 0x12dc152801b0706 0x262c00f401b8002)) (q (w 0x23e3248330803f 0xa9450f820705fe 0x952055c12d004a 0x2ac239801f0706) (w 0xa9430d801b024e 0x6e00084b700be 0x10c41de80ad047d 0xe0c0188daf06ce))) (q (q (w 0x11cc59a8c0f08ea 0x7e25b8cc3054a 0x11c41d98bcd02bd 0x9403380bb048a) (w 0xcbc33182070862 0x330c02f82a50666 0x287c17f8525096e 0x94103808e80cf)) (q (w 0x287c17f8067025a 0x400d82a5003e 0x7e3c489928037 0xe0c2c380311b5e) (w 0x17c2398b35070e 0x330c60984b704ae 0x194c2bd40678002 0x7d400f408f870e))))) (q (q (q (q (w 0x19c0478587143e 0x95c02f814d0296 0x57c0008cc31826 0x8f400d802300be) (w 0x198c6a5401b854a 0x27fc609839a803f 0xb1460985f680cf 0x20445a18898811f)) (q (w 0xb14033808f1966 0x330c12b805f0036 0x1094442401b8002 0x19e000801b0266) (w 0x17c152826f0459 0x199409984b71986 0x400d806710f6 0x12dc0a08b9480cf))) (q (q (w 0x400d80670266 0x271c12d4001854a 0x310425d8c4e8037 0x1fd428787f280cf) (w 0x1ce430a8b40811f 0x123c13a89e10e22 0x16241ba816d00f6 0x1f4c3e7879f0157)) (q (w 0x2ee16c8e54815b 0x342069cc7b1039 0x365c23a40d18e96 0x20a428788208237) (w 0x171c2e28688825b 0x198c17e86588283 0x2446558a1e8287 0x536006863a8297)))) (q (q (q (w 0x206a0afc5871325 0x2db20b4c7ad0922 0x16244124171894e 0x1fbc2c787fa8347) (w 0x68e0d18802838f 0x75e3d786f90fd1 0x7a641189950fed 0x1f9a0e3c1c70f71)) (q (w 0x32a44aa41f592d2 0x143c40f4207882a 0x9560ac8320845b 0x20143fb8e1f0e75) (w 0x9be20a84d684af 0x2c2204dc09b1071 0x2a9c02942718916 0xeac1d7427f87c6))) (q (q (w 0x2c2424387a4856f 0x235c0c9427184e2 0xb263f187f30f7e 0x200440186f90fdd) (w 0x81a166c7df0f4a 0x6ec63442cf8b82 0x30e06180c5037a 0xa1c05080850151)) (q (w 0x178c51540858232 0x29fc4db88930b2a 0x6f613a88688153 0x2e60948c290171) (w 0x51e0a3814903c9 0xae017802b0a51 0x2712017c2b51d01 0x3420a4cba7056e)))))) (q (q (q (q (q (w 0x1e4c3cb87270e66 0x17841158c9481a3 0x168c02641e58b2a 0xd8420d83bc809b) (w 0x6d40e581b6856f 0x5dc33d827a836b 0x945fa835d036a 0x5de008829d056e)) (q (w 0x11420dbc08d1091 0x941b083bd07be 0x5dc018817b036a 0x3c20bdc011053a) (w 0x3c600882a9152e 0x1a603482af07ad 0x1860308d970179 0x2f64b189550f75))) (q (q (w 0x1dec52a885b1349 0xc046cf41cb8efa 0x165c108857284f7 0x17bc6c44211842a) (w 0x2eb401e825b04ba 0xaa66e4829b16ce 0x3c75186ad0109 0x3543278260810b)) (q (w 0x25410d8015016a 0xa7c6f7817f1c2e 0x209a05ac59b0cb6 0x59c39840d5845a) (w 0x207c3f587db06ca 0x2da20b3c7b1104e 0x6b60d68763017a 0x6b43da87210f99)))) (q (q (q (w 0x298415885a8835b 0x9fc0a4421b9166 0x19642358cd0845b 0x98632d85e111ba) (w 0xf846fb81a1042d 0x178472988ff0aea 0x68632d80210b26 0xac60028dbb1b85)) (q (w 0x231c459818111a9 0x2820c0ca7b052a 0xe2c1c840a1801e 0x17846688c1f042e) (w 0xade5b3865b0042 0xbf432f80210551 0x130458e4087810e 0x18c13f862c8553))) (q (q (w 0x26a031c4ab0cd2 0x1f743fc87b9044a 0xd402c409b8ff6 0x112426f897f1722) (w 0x1e5c39387030e96 0xd621a87930f1a 0x5441aa80cd088d 0x13c393870302a6)) (q (w 0x1e343b8879d0f4a 0xb6c6048ded0f26 0x10d427c8445187a 0x2a044c8404f843e) (w 0x2a32027c4f9009e 0x1e7c4268a8709f6 0x4442888351010a 0x1a14027844706aa))))) (q (q (q (q (w 0x1e6439386b50e96 0x13e46a887930f2e 0x45c6de8cef086a 0x2ff202cc4450226) (w 0x269c69f40cd8b82 0xc0a6800d0f2a 0x196c2be882309f2 0x37425c885d1c0e)) (q (w 0x29ec32d882d0542 0x1cc1918a5881bb 0xa842228a7b01ba 0x37625c885d0122) (w 0x19c4393879313f9 0x44e21a882309f2 0x62c23d80090725 0x271c0188b7d012e))) (q (q (w 0x1664fb80588013 0x1eb440280850f85 0x1ad434287f70222 0x53465687930f32) (w 0x179c0a18059052a 0x208c27c800907d2 0x11f406e845b048e 0x162004c4b50d0e)) (q (w 0x246d783030302 0x37422d82471046 0x2634384b508fa 0x195c71488c700b1) (w 0x24292852708da 0x116c12388230d0e 0x2625a847d01ba 0x15f4042cbfd1009)))) (q (q (q (w 0x11144c7882d1ba2 0x2408980031046 0x44606e84b5001a 0x6945e389f51335) (w 0x16a40d3892b012e 0x240888b6705fa 0x2012004c4b501ba 0xb2c1d3879104de)) (q (w 0x1fdc41689a70e96 0x53400187950f2e 0x208c27c8cd9001a 0x196c25a847d01ba) (w 0x1d6a004c0090cbe 0x19c4396868519de 0x1f5c21a882309f2 0x1fdc1658e2a8223))) (q (q (w 0x16a447581108227 0x4460048d4101ba 0x271c18183891c65 0x67c4418b011592) (w 0x1124024832104aa 0xb2c5b087930e4e 0x18cc21a882309f2 0x239461e4151853e)) (q (w 0x4440a887d70ce2 0x13e42228e190fee 0x350406e84351046 0x384408941118012) (w 0x4460048d410222 0x167c59188db00b1 0x444343865b13b6 0x116c06e80091a82))))))) (q (q (q (q (q (q (w 0x36f2004c2471046 0x27dc2cf8cd3009e 0x111434389db147e 0x236c6778a2d1046) (w 0x13e68380090cb6 0x11fc557839912bd 0x1c9c6f3881b01bb 0x1e5c3a587930e66)) (q (w 0x10d441184f916c2 0x51a088c009145a 0x1a4c33785d905de 0x1fdc01a81fd0d42) (w 0xf3406580ef067a 0x1e544c88447027a 0x1e5c3a587930e4e 0x1c0c26f803f09ba))) (q (q (w 0x10d427c8b610f1a 0x1e3434881110dee 0x10d44118d4116c2 0x20b466c8009145a) (w 0x35046dc403f809e 0x2eb4043403f807e 0x74199404f8cbe 0x1fdc3eb82fd11ce)) (q (w 0xb1415082d10596 0x1244f78cee803b 0x20b44bd87470d56 0xb1400e865b0cbe) (w 0x28b441184f9088a 0x7601f84cd0012 0x111400e8a011b51 0x24516882309f2)))) (q (q (q (w 0x201401f84cd08fa 0x329200ec03f099a 0x13c23e882309f2 0x2400e8445099e) (w 0x2546264009807e 0x2abc3d2836b0b32 0x111c1a687331382 0x2420a84350e4e)) (q (w 0x14b4205852f0f26 0x11146698a2d09da 0x208c27c87970e96 0x1a1c0f284ce803b) (w 0x20b432d859313b6 0x14b42058009003a 0x334c51687970e96 0x7641184f9088a))) (q (q (w 0x350426785991bb5 0x2400e803f8536 0xea46a8401d888a 0x111401f801d1a62) (w 0x76004882309f2 0x271c1c7825908f5 0x39c4e385eb007f 0x327a027ce77143e)) (q (w 0x17ac2f680311926 0x2ab470c8058810f 0x116c1238823010e 0x2400e804f031a) (w 0x197c32c4059888a 0x27640438059007e 0xefa00ec009003a 0x19ec26e834d0716))))) (q (q (q (q (w 0x6143938703088e 0x96c3c9878d107e 0x346c39e80f704ba 0x13e422286590cbe) (w 0x28b415084351046 0x166004801d0212 0x16204ac00d0179 0x3a5441640cb8c96)) (q (w 0x394c001800d0afa 0xbf4065818d146a 0x74150800900b2 0x17ac4e380f680b3) (w 0x2400e82a100b2 0x32e042882c80b3 0x394c0018923001a 0xa8441188e10356))) (q (q (w 0x162004c009003a 0x37a004c0090c92 0x17842c980cf1a1e 0xdac5bf82c8803b) (w 0x18b42b9847d0972 0x15f404a40599bfa 0x29b432a8059019f 0x1e5439989a71bfa)) (q (w 0x10d427c8d1b0f26 0x37f400e882d0006 0x166411800914da 0x15f400682071009) (w 0x2bfc6ed8a2d0132 0x20b400180590566 0x11145368dfd003a 0x76004882309f2)))) (q (q (q (w 0xc0a689eb019d 0x14cc3e140598b36 0x340424099900a 0x111441f81b8810b) (w 0x76325801c819f 0x1c9c399874b01b9 0x53460d87930f2e 0x206c3f3821d001a)) (q (w 0x25ec1bc40dd89f2 0xfbc1a1874b0d42 0x3745798797006a 0x340a680cf0fee) (w 0x20fc2ad843509f2 0x15f40424035888a 0x2162f880031046 0x37fc32481830235))) (q (q (w 0x1642f6862d0aea 0x17c425c8aff0416 0x21411c803480b3 0x208c27c8059145a) (w 0xac10b40358012 0x37f407a86591c72 0x196c2f0859304c2 0x742228035105a)) (q (w 0x206c068814c803b 0x742cc84cd09f2 0x90a015ca2d1046 0x92436040358cbe) (w 0x7472180350056 0xe1c32d8cda803b 0xae2cc8a71096a 0x1e5441689a70179)))))) (q (q (q (q (q (w 0x13e40068923029a 0xac0d088230006 0x33201ac01d0026 0x45a02cc7ef038e) (w 0x2ff43d287cf04d6 0xc09289230fce 0x208c2228e190012 0x29d46684085801a)) (q (w 0x2f6130830105fe 0xe3c1c68ced1b39 0x11ec18082b0819b 0x33e153865f0cb2) (w 0xbfc2bd8b6316f5 0x3340678a1f0a4e 0x371432f80130056 0x320c19b40cd854e))) (q (q (w 0xc0423d8bc101fe 0x17b42b58a1f0062 0x22c415380cd0bd6 0x4c0158445010a) (w 0x7401a80bd0cbe 0x193463540138012 0x29c425a838708e6 0x4c2cd85728057)) (q (w 0x4c3238e88806b 0x197c45f4035806a 0x24411803516a6 0xd6009859b003a) (w 0x1242378045008d 0x11241558ba91846 0xe3446081c316a6 0xac70c8015006a)))) (q (q (q (w 0x13e4009859b001a 0x2421a84451046 0x7a43d64013803a 0x208c27c87e71036) (w 0xae00e80130012 0x61c6e28599099d 0x4c00e84450056 0x1eb434a87d68057)) (q (w 0x208c27c881b0fce 0x740098a2d0012 0x7d440d40138056 0x1e7453b87b8803b) (w 0x336400680888057 0x2421a882309f2 0x380c3cc40098026 0x2601080088027))) (q (q (w 0xc4211851b1ad9 0x4a404680be806b 0xce019824e808b 0x2042023c0ab1055) (w 0x388401840858012 0x474018408982ee 0xc6c2a682130256 0x10ac25d8d2f149e)) (q (w 0x2f607d81d28157 0x9a205fc50f1805 0x107a066c4b30266 0x1d44080813111be) (w 0x10a43368d8310f6 0x156415f40cf8846 0x31c1e283c30d36 0x1c0c26f84dd018a))))) (q (q (q (q (w 0x3463c9878d0de2 0x2602031c0630291 0x176442840dd89d6 0x3442c40df87e2) (w 0x3be10a885281cf 0x22207ac127036d 0x5ea044c4c30b46 0x3d6261806901ea)) (q (w 0x3c626180f11b21 0x3f443d40fb80be 0x7cc43d8cdc81fb 0x114a088c133097e) (w 0x230c68041138476 0x46e079811e822f 0x49610a82a30661 0x36bc17f820d1a91))) (q (q (w 0x108c214803110f6 0x345e241278cda 0x4f60ee8d008263 0x51e215866103c9) (w 0x247a007c00f00b9 0x12bc4b5405d894a 0x14dc50f41518856 0x5ee0358cf682a7)) (q (w 0x271c04885251ca1 0xdc019418198ca 0xde27388108067 0x203c3ff855f0f4d) (w 0x60e3f887bd102a 0x18f43ea82db0fe9 0x1284050418b93fa 0x1ed43cf87cf0143)))) (q (q (q (w 0x3fc09b419f8f9a 0x4de255885481ff 0x20120d3c3e71439 0x208a0dbc81b1666) (w 0xbcc07c401d803a 0x1a8c04140f381e6 0x2ec0198a1700b6 0x1fc43e88267128a)) (q (w 0x14bc20a81568067 0xd1c029405b8a5a 0x12ac09b845506c6 0x1e741b287be80a7) (w 0x1e8c25082ce8107 0x2ee0e387ef0ff6 0x204a09bc00d0c4d 0xcb460980090306))) (q (q (w 0x60e533806282af 0x2e0a0dcc1d71039 0x10ec4d941c38e62 0x1fe43fd87a30fde) (w 0x1fda0e3c7f3011e 0x1d41d783951b8a 0x33943ac86ef04a2 0x74e255816d044a)) (q (w 0x75e4ea81370dcd 0x7762d48bd90fed 0x77432d81830fed 0x12ac0c7824703ae) (w 0x18c00141839036 0x68c12387f503a6 0x18e0108275013e 0x2754165867d0dcd)))))))) (q (q (q (q (q (q (q (w 0x27c0a484e500c6 0x6643734063848e 0x2f542a08e1d0faa 0x60c40c80630f56) (w 0x18e0c78021048e 0x12ac4ed85a10f85 0x269c4aa882c8307 0x20b20e9c4370f2a)) (q (w 0xc3c481d30b02 0x843fb882309d6 0x2bc0a441d38306 0x2be2558453174e) (w 0x60c0e9865f0435 0x2bc13f83948293 0x298459282ab015f 0xb020e9c4ab1166))) (q (q (w 0x1bc43c585b90186 0x10dc3ca878d0ebe 0x197c3f782ed0596 0x202427585c103a6) (w 0xc0a487bb1006 0x894123881b0306 0x2012031c0630042 0x208c3e187ad0142)) (q (w 0xa8404e83af00ea 0x66435987f70042 0x1f9c031882a8143 0x22ca050c45b0142) (w 0x28605080c38cb6 0x1ad41d78075033d 0x22cc3c982a1013a 0x18c32d88990fce)))) (q (q (q (w 0x33bc05087d50fb2 0x1f9a04ec45b0042 0x27422d829500c6 0x236c3f340a18186) (w 0x1ebc143865b14ee 0x2843fc88250f8a 0x84255809d0c16 0x2760048811002e)) (q (w 0x28610082cb0e6d 0xa5404e80a702ad 0x29e00b80211426 0x1d8c00180991045) (w 0x26604e802102d6 0x274010807302ad 0x1e7c275813480e7 0x2643da87d50f9e))) (q (q (w 0x5c01080730206 0x46460340739056 0x1f3c3d282c70916 0x4640fd40998a1e) (w 0x30c284879e8187 0x143c04c848706ea 0x235c5168ac28133 0x1ea425081190042)) (q (w 0x20ac04c87d31002 0xa7c05a81aa8133 0x30e2c982b6816b 0x52663981a10139) (w 0x170427580d10c81 0x2bda068c2250596 0x55e107850f08b6 0x20b440280550a65))))) (q (q (q (q (w 0xc10787f70f86 0x1e9427585c280ab 0x1543d1882d0f3a 0xa5448087410006) (w 0x1561078157031a 0x83c02a848b0f59 0xcac712800a80ab 0x378202ac0550017)) (q (w 0x1ffc7218e3f016a 0x1ba43a586851666 0x1b443c987970f32 0xea43f888150596) (w 0x116c02a8c130012 0x1f9a02ac20f0042 0x1d04132829514ee 0x83c40687f30f52))) (q (q (w 0x2d6721800900aa 0x390c05a83a91b81 0x8469e8400816b 0x64c01541578012) (w 0x1dd43f3802113ce 0x162015c20f09d6 0xac3fd820f0006 0x3854015c3a9016a)) (q (w 0xa5445a804e80b3 0x384c514416b9c2a 0x22d43f887a71a7a 0x38540b580590556) (w 0xaa02cc009041e 0x2042015c0590b36 0x24010802b0276 0x2d402c859b002e)))) (q (q (q (w 0x11cc325856e8057 0x13c4ec84ab1166 0x5c01582951426 0x2d401080590b36) (w 0x252015c0551036 0x1d9c02d404f9246 0x28bc4cb404f809e 0x314422c40559026)) (q (w 0x4ec1d88b130482 0x13141568e810042 0x2924416405980d6 0x2d610784eb012b) (w 0x1eec02d8ac10141 0x2d440487a50fde 0x83c2758021145a 0xd944ea87a280b7))) (q (q (w 0x1ba439980d30106 0x1c2c68e87e7041e 0x8463984eb182a 0x28b42974083841e) (w 0x83c3d3811919a6 0x1fc436887970e96 0x384a050c0210012 0x26a069c1570012)) (q (w 0x20c27581490da2 0x21a437388b902ae 0x1f9c112802b041e 0x20e3e18d2d0eea) (w 0x11f44218a2f1295 0x392c4668e230f4e 0xac01080830556 0x26e72588108107)))))) (q (q (q (q (q (w 0x13ac6dc80130c81 0x1304475859f0f12 0x84041809b1022 0xac4158009041e) (w 0xb345248c148107 0x1f9c031845b0a1e 0x26e10784eb0042 0x29240a4c48b0f49)) (q (w 0x20c22d850f00b6 0x1ea202dc20f09d6 0x71c40087bf026a 0xac010805b014e) (w 0x20b410784eb0106 0x20c6ee8b0d0136 0xac415802b0012 0x236c23e892080b7))) (q (q (w 0x13ac010809d0cb6 0x16c0158083041e 0x9c459d87308137 0x28451680630876) (w 0x27404d87e709d6 0x83c015808300b6 0x6e43fc40a78042 0x16c04e809b014e)) (q (w 0x16e041802b041e 0x122c04dc4a11001 0x1d8c3c881190a5e 0x13ac3c486270e8a) (w 0x8470481c7145a 0x16c041802b041e 0x466704805a814f 0x32a09ac2071059)))) (q (q (q (w 0x21445a87890afa 0xaac05381190006 0x16e107808300b6 0x4ec26280eb002d) (w 0x1ffa041c05b0042 0xc3c4800917fa 0x15f4416820f0106 0x38540048054814f)) (q (w 0x16c4168021014e 0x20c01b802b0106 0x1640424037841e 0x27201bc05b006e) (w 0x1ccc5c1880d1b9e 0x1ffc3f886d10f26 0x20c0048c131026 0x16c156803700e2))) (q (q (w 0xae10780210056 0x83c3fb8a410131 0x2cbc3c940378056 0x27401b800d0c86) (w 0xac67789db0b42 0x13ac32d808518e6 0x2643fb4037841e 0x12ac262802b041e)) (q (w 0xde0428c73006e 0x2044ed847d15ed 0x164c32d8a61145a 0x30a02ac021006e) (w 0x31cc53080550d0e 0x15601b865b0b26 0xa8405084070341 0xdc729820f09d6))))) (q (q (q (q (w 0xad40c887bc80b3 0x1f9c06989d31436 0x213437386fb00b2 0x1543e887f10332) (w 0x83c27580090056 0xde01b8e5304ca 0x20b451684eb009d 0xdc001820f0042)) (q (w 0x1562438148809f 0xc02780bb09fa 0x42c4168a2d09d6 0xdc015820f0042) (w 0x20b43c481ac809f 0xdc001802b0042 0x15404d87a880b3 0x13c2be805880ab))) (q (q (w 0x13ac009876e809f 0x84027873d19de 0x4e01b802b041e 0xb1c52681990df5) (w 0xdc3d6882d041e 0x1fdc01587d70f86 0x16601587d6809f 0xec2098bc90d19)) (q (w 0x154c2aa86770ce6 0x31c02c821f0d36 0x10ec38784df018a 0x1e544d387930afa) (w 0x13ac368878d0e06 0xdc416881b041e 0x1fdc4158021145a 0x4e009804f0216)))) (q (q (q (w 0x20aa01dce251055 0x28b2027c013031a 0x1d140db405b8042 0x31dc10784eb0332) (w 0x1c601b882d0026 0x1f4c01082190169 0x1c43e7802b006e 0xac0098c77009e)) (q (w 0x13e37083d88027 0x20b2009c0130109 0x1cc4044071806e 0x4c01b802b0fde) (w 0x40c1d6890e80e7 0x1d6c00980210216 0x22643cc868500e6 0x33bc01b820f0042))) (q (q (w 0x2012039c02b0ab6 0x1ce408807318ee 0x83c3c4800317f9 0x1cc2c080370107) (w 0x20ac039c037105a 0x6c3148dee8133 0x25c5648a111bd2 0xfc32c838f071a)) (q (w 0x27640438c7910f2 0x1bf201fc0130132 0x4240c68d45009e 0x1fc4409821f058e) (w 0x1cc038803f0fa2 0x24009802b041e 0x11540d988868027 0x1240b1807503ee))))))) (q (q (q (q (q (q (w 0xbb45c9894d1436 0x22043fb8235029e 0xaa40178265182e 0x12d40098c1d0fce) (w 0x1e4c37486e10b4a 0x33bc44c87990d0a 0xca017c20f0056 0x1fc4133823501e6)) (q (w 0x1a140178d3d0fa2 0x1e4c3cc86e10dd2 0x2467784eb1132 0x4c60e87e7041e) (w 0x37c2017c45b0056 0x4c3f3802b19de 0xdc017882d0fee 0x95a017c4071056))) (q (q (w 0xbc01b820f0006 0x20b400987e7058e 0xec029403f806e 0xbc2758e2d0092) (w 0x1f0c10780130fce 0x18a01dc059007e 0x4c3f3803b0ab6 0xbe3fb802f08b6)) (q (w 0x1ba43428a690065 0x1e4c3cc82671c5a 0x3ac469e87d10fe2 0x84609800919de) (w 0x1f9c22d802b041e 0xae40d802f0026 0x143c01b80d11059 0x4c3f3843b041e)))) (q (q (q (w 0xbe031881c8027 0x4e3fb80130055 0x1dbc3c9873303e9 0x13040098dc509d6) (w 0xae0098bd5100a 0xac40284c11a81 0x1dba015c20f0026 0x221c1d28abd09ca)) (q (w 0x22e4377825100ea 0x25f40b687530eb2 0x3364001862d0afa 0x28e44de82651056) (w 0xd6c6e28c1d0cbe 0x13040098d410fce 0x4c32f8dfb0f86 0xac402881b0982))) (q (q (w 0x97407f899a8057 0x212019c0130536 0x197c009402b8056 0x16040ff87c0806f) (w 0xe5c00983090346 0x6201dc8250056 0xc240ff87c10332 0xec605802b0026)) (q (w 0x28dc21d83750f56 0x1f544128d851032 0x240158013101e 0x2ba00cc021006e) (w 0x22cc51b8a6115e2 0x4c335802b072e 0x6441180850962 0x298411683948033))))) (q (q (q (q (w 0x4c32f8bd51a82 0xee255802b072e 0x20c40cc87451665 0x13ac01587d9103a) (w 0x6640e1403f8032 0x13e01587db103e 0x1ed202ccab50fa5 0x2ccc05681671c4e)) (q (w 0x22e40cc87471d0a 0x10ec13887310e66 0x4c5ea802b072e 0x64275852b145a) (w 0x1f9c017803b0fce 0x1c601d802b072e 0x4c5b386870079 0x1054524805880e7))) (q (q (w 0x1c4039803f009e 0xe5c0098bd500aa 0xec2958a2d0056 0x24408801909d6) (w 0x33ec5fe87d48013 0x994024802b17ca 0x340018923183a 0x23046a089bd00a6)) (q (w 0x12ac4dd802117aa 0xac1cb80130012 0xe5c49180828033 0x72010c82d0056) (w 0x2c5400c81990e62 0x164c71d86690102 0x1f5c01080090026 0x21400480131182)))) (q (q (q (w 0xa9c729802e8013 0x19a44e8803d0fce 0x51408a8b75111a 0x21401583970012) (w 0x11c3e140198026 0x1f9c00c843b0f5a 0x223408a8b75007a 0xe5c0a2866913a2)) (q (w 0xa9c72980850056 0xaa00cc0130012 0x116c5168019012a 0x4c004808516ea) (w 0xca010c20f09d6 0x2fcc17e81a51d42 0x18c45987e70f7e 0xe5c010865f030e))) (q (q (w 0x2145ba82a70056 0x27c2ad80130012 0x28b42758a488043 0x371445987ab1522) (w 0x2dd4153865f17aa 0x20b40098009010a 0x86010802b0032 0x16a400981870011)) (q (w 0xe5c2ad8021031e 0x16a010c0190056 0x214009800902c2 0x240b08084805f) (w 0x8441540138026 0x1e2427581348043 0x64001802f1246 0xac1cb820f00aa)))))) (q (q (q (q (q (w 0x214010800b0026 0x2401b8e890012 0x31445ef40038042 0x17845c2400982f6) (w 0xf8c044850a8017 0x15342a283bd01ca 0x10ac2648a4f008a 0x4e00885a3053a)) (q (w 0x6603782311149 0x20ba010c5e10ae1 0x27f4411402b8006 0xce006818a805f) (w 0x6f201bc6770db5 0x1eb43f387c3044a 0xf60e5881a8077 0x288a004c009197d))) (q (q (w 0x1b3c6ac403f8b0e 0x2e32022c00316ae 0x3e40248075021a 0x1f9c1ed8d3912ae) (w 0x17dc60e8e671a5a 0xc18487ed19de 0x33fc0ca8d00808f 0x14e0018836809f)) (q (w 0x208202ac0030f65 0xc3fe40598006 0x18e00187c880b7 0x2b42037c0030ef1) (w 0xc69140718006 0x2060018d5c80e7 0x3122041c0030eed 0xc72f40858006)))) (q (q (q (w 0x2260018b56810f 0x202a04ac00309a5 0xc73e40998006 0x27600184d08137) (w 0x39fa050c0030259 0x356422b40038006 0x38843308012814f 0x16146c340138b46)) (q (w 0x6d45b789e8815b 0x442ce817f01da 0x2d643a8b84815f 0xaa05dc7730055) (w 0x3a5c02d40c39a12 0x31e28f8188818b 0x3882065c1690055 0x12ec4fd40d18b46))) (q (q (w 0x3961488ea681a7 0x2f2049c6650125 0x198c03b40bd8cc2 0x3ae331816e80ef) (w 0x1a2076c59d09e5 0x2f417240698986 0x136149804c81e7 0x71202ec28d00b9)) (q (w 0x11438240f98976 0x3fe69b802a808b 0x2bf2081c3db0055 0x130c0bb4109895a) (w 0x45619281788217 0x7c208cc0cb044d 0x146c75d412d8986 0x4861498120826b))))) (q (q (q (q (w 0x5c209dc1e301f5 0xa3c02141459bd6 0x110c01b82028087 0x1a6c0dd81bf0882) (w 0x27b43c9899f03b6 0x280c2a885d510c2 0x316c3a982d10b82 0x87c3be86210506)) (q (w 0x287c04b8d02806f 0x37e06f81d88293 0xcda0abc1d5149d 0xa5c10a8c25140a) (w 0x187c278884e82c3 0x198475f41638906 0x198c05e815282cf 0x54e11b8143051e))) (q (q (w 0x296a0b5c28100a9 0x10ec59c414b8296 0x5be330865882db 0x8545d88a0f1149) (w 0x168c4fc41718cc6 0x2b7465c41778022 0x4b408a8db282f3 0x41c08280d3004a)) (q (w 0x12cc0bc40d39386 0x4cc06983ce820b 0x1a4124859d0022 0x13c462340d38986) (w 0x19dc0df82c2822b 0x13d422184db0d1a 0x52096c6f314ae 0x5e60d781b10b46)))) (q (q (q (w 0x31aa0bdc35d1a55 0x60e4db8cb70bda 0x61e09984bf03e5 0x28404782731c69) (w 0x1fdc14587ac811f 0x45e08b80248143 0x201440d8b831055 0xdac08741899046)) (q (w 0xc47d8052821f 0x4e40ce80b68317 0x97412f83050a02 0x4e60658c74816f) (w 0x2ba0c6c1690c45 0x23c40c440af853a 0x2b7442b41898ef6 0x20420c8c3871cae))) (q (q (w 0x1f020c9c81b168a 0x1fd4144808f170a 0x115c0c5861e811f 0x1f945f78824832b) (w 0x15f42bc809a833b 0x1eb41248804833f 0x68e20c87c28343 0x69640a84991011)) (q (w 0x6ae09582fb066d 0x6b610a85971261 0x85414b81ab0169 0x39c3fb41ab8cda) (w 0x68e0d188a281cf 0x68c00580c31145 0x2e8c6b041a38fae 0x68c40841af80e6))))))))) (q (q (q (q (q (q (q (q (w 0x2a920d1c02b035e 0x6ae6b980c30356 0x2cc20d8c2210ef9 0x6ae3eb81ab001a) (w 0x126474889ff1009 0x68e40881a30356 0x293c0e789290a89 0x10ac115860f0c0e)) (q (w 0x19842f085950992 0x68e0d1802a8357 0x1f5a0d8c1b10c3d 0x68c15e41b3843e) (w 0xabc0bb41a39022 0x2a8c4114177842a 0x6de0d187d7036b 0x9ec0b841b99022))) (q (q (w 0x8543d681770cc6 0x1f5c55282850b46 0x8420b8c1b91ae6 0x328a0bbc5e10cc6) (w 0x540bf80b505f6 0x39ec0d840b5835a 0x1f5c5528285016a 0x35640db8d730186)) (q (w 0xac40881a302e2 0x5c60d0881a816b 0x9940618b711549 0x2d140cf881a82ff) (w 0x1e4c468817f1326 0x13c43eb87891a4e 0x33643c4811482ff 0x45605a817f0366)))) (q (q (q (w 0x162c24e848302e1 0x13c42fb8b2d0006 0x17da0b8c7f7105a 0x35cc0b8805309e2) (w 0x2d408a87d719de 0x3b405341159022 0x30c55281990efa 0x125459687f7036a)) (q (w 0x45460988230fae 0x1df2076c811016a 0x1f5c4c181718332 0x3b402981151046) (w 0x2d60158811016a 0x3b621585950c0d 0x3ae4046810b0061 0x1a41e7801101a6))) (q (q (w 0x15f404d80b5055e 0x552034c621031a 0x59a069c5e10cc6 0x42e11581651216) (w 0x32c08ac51d136d 0x147404541558356 0x1234252881b0f5a 0x18842be8155100a)) (q (w 0x664598877d08fa 0x20c0e687c28117 0x1b241e180288107 0x7840ef81730b76) (w 0x4a45c6807504a2 0x174c2f585ed0062 0xc2014c18f0ab6 0xe041c2817d0172))))) (q (q (q (q (w 0xa44d689410aea 0x1a6c3af82330ab2 0x1e4c3ca80490dc2 0x39c3f38b59169e) (w 0x4405787f719de 0x206c0c680690876 0x15f4043847d022a 0x1b9c3be86210c46)) (q (w 0x22c41680830332 0x1f5c05a81b3001a 0x20144ff80028053 0x20d405d849f0342) (w 0x1e4c4688623127e 0x1f5c006814d1326 0xa6014882309d6 0x8543078b9f1a19))) (q (q (w 0x1a62cb85e102ca 0x9e4104817500c1 0x4415781ef01ea 0x1eb42d184a9042a) (w 0x2b449f8e75100a 0x1f9a030c82b1046 0x5bc0a182eb04da 0x1c03b85868107)) (q (w 0x174c2f38561020a 0x11cc03a836b0106 0x147425388ab1b5e 0x1b9c3a9877d00c2) (w 0x20ac3eb80b50332 0x1742003c02919b2 0x4cc0c38d7b02ae 0x189440280cb0156)))) (q (q (q (w 0x1c743be866303d6 0x10ec34d8793005e 0x399a030c00d1036 0xbc030858700ee) (w 0x206c21d869b0f26 0x6cc41580b5000e 0x1e006802919b2 0x2ec27586cf008d)) (q (w 0x1ba4370882b1046 0x206c05a88d1007e 0x21643c9869b0876 0x33643eb800d0fee) (w 0x255c3f3403f8366 0x22ac215814500ea 0x399c40d803f0cc2 0x234434d86210876))) (q (q (w 0x216450487930dd2 0x3400387f719de 0x1f5c05a81b319b2 0x2112003c0291056) (w 0xa43eb882b02e2 0xac003c007105a 0x5842f381e6807f 0x18ea023c66105fa)) (q (w 0x1860a0868909ea 0x10ac28f84af0a99 0x293a041c12b0cda 0x3ac14c8133003e) (w 0xd60638034803f 0x3584239808315cd 0x14746d7803508fa 0x293c4b88d62806b)))))) (q (q (q (q (q (w 0x35ec75b8ba50a42 0x198c21584c904c6 0x355429440838266 0x198c11b80eb04f6) (w 0x38c3d68087842a 0x2a9410a8bc71862 0x198c3eb8265050a 0xac01f80c305fa)) (q (w 0x16421d869a8117 0x9f43c980550296 0x16c019821f00c6 0x33640458d7300e2) (w 0x1f5c01f80c3016a 0x1f0c552816a8067 0xfc0618047003e 0xaa00fc0330fae))) (q (q (w 0xfc00f80339ae6 0x30c64c8a26803f 0xcc015803f003e 0xd1200fc82d007e) (w 0x1fc5128469091a 0x9e21d80270a32 0x7c2bf8199006d 0xa200fc82b0fae)) (q (w 0xfcc55240298186 0x7c3eb82fd000e 0x18ea00fc01f0052 0x36b2014c9fd1822) (w 0x11cc541803110ee 0x199428e84a7026a 0x7e00f802a8067 0xac00f8d73000d)))) (q (q (q (w 0x5e200fc22f000f 0x4ac4868ce917f2 0x10a428281a70226 0x129c6c181251152) (w 0x1c10a81110546 0x5646208116806f 0x2b3201fc00702ba 0xb1466f40558a06)) (q (w 0x1c25d813c80b3 0xed405981a680b7 0x198c07988a9010e 0x1c47382fd017a) (w 0x18c058815e80c7 0x1c6003800d017a 0x65c3f382250079 0x25c41f48823023a))) (q (q (w 0x18f4162833105d6 0x1df427284eb1172 0x198c00686211326 0x1c10a82a300e2) (w 0xbc45d8102807b 0xf473d80770002 0xf60038071001a 0xaec38e84d90b79)) (q (w 0xea03fc75d0572 0x18f403f88230222 0x1dec27588b910b6 0xf473a815f0efa) (w 0x1c66c800d00e2 0x69c2d186448077 0x20d408483b500de 0x11f410a82a30cc6))))) (q (q (q (q (w 0x349411e403d800e 0xfc01b851d019e 0x1dc0368099002a 0x198c23e803d0222) (w 0x2fe200ac0070546 0x239c0a980970462 0x1c33182fd17e6 0x1418f874c806f)) (q (w 0x24c0938019188a 0x22ac01c82e30426 0x2f408886630a3a 0x16253800700da) (w 0xa200cc03b1055 0xee00680399172 0x201cc0390ef9 0x20d46ac8089006e))) (q (q (w 0x6400680390c4a 0x3f40774037800e 0x85415181331d56 0x273c408403d800e) (w 0x33643be803f8fce 0x6401b80bd00df 0x20c1144071800e 0x1c4312803500e6)) (q (w 0x29ca01bc019006e 0xec41188110efa 0x161c73d80770032 0x4c43fa4019806e) (w 0x264c3be84eb1172 0x204201bc00d0c42 0x282424a80bb01e2 0x1c41187f70596)))) (q (q (q (w 0x3401b85871cf6 0x22e40068da280e3 0x6403fc77d00ef 0x74463f40838c42) (w 0x1c03588e901b2 0x544257804a8113 0xc44696804d0196 0x1a1423e854d021a)) (q (w 0x2f1416587991412 0x10ac330800d0fee 0x10ac4e68a4f000e 0x20c2be85871cf6) (w 0x6600c80710cc2 0x12e40c843b0339 0x13c421a820501ad 0x1a026c8b9113a))) (q (q (w 0x3401440718302 0x20e0588d1a8053 0x1c035893319e9 0x2fcc47380290117) (w 0x239a014c0070002 0x2052049cbf30116 0x144c51940978362 0x4dc41140ab8a6a)) (q (w 0x2be31080ad8efa 0x20b2059c01900a6 0x398c31040b58032 0x10c19882c50173) (w 0x2ee332828f05fa 0x354a061c00700a6 0x8c66c812f076a 0x1d54029806d01f2))))))) (q (q (q (q (q (q (w 0x1c25d80c30f06 0x11cc1b5898880db 0x31e3c187550a3a 0x2cc029806d0c41) (w 0x5a036c82b0032 0xa9409980c103c6 0x5e00384bf00d6 0x2012060c4a7018d)) (q (w 0x3043f3881b02da 0x18843bd88f10f5a 0x64061882d00a6 0x20ac059806d002e) (w 0x3066a6800680db 0x14c03fc07f0c41 0x3a2036c01900da 0x30e003800100be))) (q (q (w 0x7e205dc0bb000d 0x13c41fe88130816 0x12bc3c4814d09ca 0x18843be88b90cca) (w 0x1ec2ae40c780a6 0x1f9c01f881b0232 0x31c421882b0f5a 0x1df43bd885b11e2)) (q (w 0x30c05d80b50c42 0x64029806d0166 0xbf40218936807f 0x1c09982a50cca) (w 0x2d6272814c80f7 0x88c41540c7819a 0x206c3f3880506a2 0x210c40884f1113e)))) (q (q (q (w 0x1d5447880c70452 0x1df43c1877b1172 0x2cc03d882d0c42 0xfc00c805300da) (w 0x35840378624818f 0x1b402980bb007e 0xfe06380190166 0x1df4037c8b90191)) (q (w 0x14c01f86210167 0x10200cc06d0032 0x25a01fc1330966 0x27cc2e64041834a) (w 0x239c0a18c71020e 0x1b600385e1051e 0x25e5e289fd0fe9 0x188c3be88b9005d))) (q (q (w 0x3405480c7906a 0xe431140a98032 0x20d4054800d0193 0x42a054c01913e2) (w 0x10ac00c866d0bc2 0x24a404e40cb8152 0x73c18d83070202 0x23ec0d58a4f02ce)) (q (w 0x8ac0c880ed0c1e 0x32c2f08661028e 0x642ca80a90856 0x20d4064409d800e) (w 0x2fcc06180710116 0x2e2045c00711ce 0xf24011850100b2 0x370c0bd8c3b005a))))) (q (q (q (q (w 0x31c4473818b196e 0x22c5f98185051e 0xb600388fb001a 0xb405d80950191) (w 0x340c588fb0116 0x60c063402d800e 0xed202cc019001a 0x1c02c80670046)) (q (w 0x48c05a813c80b3 0x72045c0070952 0x76310877b11e2 0x47c051c0a30f59) (w 0x1c740b4881b004e 0x1243868a630d7e 0x1a3433c813f044a 0x13d402d87e708a6))) (q (q (w 0x5340e084e509ee 0x7429584bb00ce 0x22e447886b70116 0x18843be877b0f0a) (w 0xc242ad80590006 0x6404e802d0002 0x92c064401d800e 0x1c940a64027801a)) (q (w 0x254311877d1172 0x2740168001003a 0x264a00ec0070032 0xc07f402d8e4a) (w 0x16e617881480b3 0x124403c843b01bd 0x1ee43f980610cea 0x23ec5e282d30f5a)))) (q (q (q (w 0xdc12580b901b6 0x269c4c984f50032 0x36c43bd88f10f06 0x62c310877d1172) (w 0x1c04e801d001a 0x18406c806e80c3 0x188405c877d058a 0x1c04e801d0316)) (q (w 0x60c001803680c3 0x7404e8019022a 0x4e4616877c806f 0x18404e801d0276) (w 0x7402c8007006e 0x9a01bc061013a 0x1172013c249012a 0x264c44d84f100b6))) (q (q (w 0x3404e801d0172 0x64a02cc03700c2 0x204401384f11b36 0x6401b80590006) (w 0x1eb200ec09d003a 0x12440287c3014a 0xa3c66f8bb3029e 0x1c06c8027800e)) (q (w 0x1666ac80c8806f 0x16e003806501a5 0x160068005005d 0x20143e1805d0f59) (w 0x358a02ec4530092 0x17846488ebf0a76 0x1f440d40618cc6 0x93c09682050cde)))))) (q (q (q (q (q (w 0x295c02e806105d6 0x4443f382250236 0xdc35f8005005e 0xb4c16286890cf2) (w 0x22e442d86b70c7a 0x139427b84eb09ea 0x264c3be877b0f0a 0x297c184800d0c42)) (q (w 0x1c00e801900b6 0xcc0588992800b 0x1404d800d0032 0x26c057402f803a) (w 0x46c051881a806f 0x8fc33c80490d7e 0xb1406d82d3044a 0x1dec42d80b91326))) (q (q (w 0x26431287850d6e 0x1c00e809b001a 0x2e3c1da83cb0fce 0xbc01b852b002e) (w 0x1418480190546 0xda017c007003a 0x1eb201bc01d000a 0x46c3e18805001e)) (q (w 0x19e411286a50d7e 0xb4c01387e70d1a 0x264c16280db09ea 0xbc22283090172) (w 0x1adc3bd885b0a56 0x5c04c86250f0a 0x3400c80370066 0x7c00e80050136)))) (q (q (q (w 0x198c0348176800b 0x7e0068058801f 0x8a2013c00d0059 0x1343f3402d806a) (w 0x8fc15288050f5a 0x2d7c3218049058a 0x227445c881109e2 0x2f401686250efa)) (q (w 0x640078a5f003e 0x1c002800d003a 0x7c04d8026803f 0x2102002c01d000a) (w 0x38f42b9809919f2 0x282423e804f1bfe 0x14006801d1b72 0x645ad85970bc2))) (q (q (w 0x1403f401f800e 0x6bc1268228804f 0x7c6dc8a0900b2 0x3400e80190b2e) (w 0x297c0134005800a 0x9a002c005003a 0x16002801d0136 0x666b0803f0451)) (q (w 0x2ed462f83e30769 0x1f9200ec007095a 0x1f0a00fc7c104ee 0x187a013c7ad051a) (w 0x24003402d8312 0xbe03b89048013 0x314019c2890f79 0x187a01acc670906))))) (q (q (q (q (w 0x78c00340378f1e 0x1366af87bc807f 0x13e3dd82770fbd 0xffa019c0330fe1) (w 0x18c04380eb1c1e 0x275c018805f008e 0x187a023c007184a 0x17c7358059815a)) (q (w 0x24403d8835171e 0x19ec023800711ce 0x99417e8bd311ce 0x142023c007000a) (w 0x162028c00705fa 0x1760298059906a 0x2f1c030c2c5006d 0x10c04c878900c7))) (q (q (w 0xbf402e866501f2 0x3cc02983b50046 0x99450c8007171e 0x1c0288047000a) (w 0x14660980848047 0x144332804300c5 0x11c07980530046 0x52423e800d171e)) (q (w 0x1413282fd17a6 0x1760038c2511ce 0x10c67982c5178d 0x1df445c803b0cca) (w 0x3cc02982fd0c3e 0x8c02e8073171e 0x12a011c007008e 0x1df445c801d13fa)))) (q (q (q (w 0xfc00a80230c3e 0x1c006805f1cf6 0x5601180051a2e 0x7441a80530059) (w 0x1c00a805f007e 0x5601180051a2e 0x2fc1a484110391 0x2b3c4fe88990876)) (q (w 0x209c40f80d509d6 0x372016c8350fd6 0xb440d88230a1e 0x23c43be88b9100a) (w 0x187c3c2874b0ef6 0xfc00e809b106a 0x8c184809f00be 0x345c003801500b6))) (q (q (w 0x187a00ac023000a 0x39ec006801d8072 0x54007803d1ab2 0x142007c00700be) (w 0x13c4042402d9ab2 0x5401680191022 0xb6003805f001e 0x105406e80550155)) (q (w 0x208c40288b90e96 0x1df43c285c90b96 0x29c020801d1022 0xe604d8d591826) (w 0xbfc0cd81a90ec1 0x7b46bf823d0602 0x1e2403080070cca 0x99401680390032)))))))) (q (q (q (q (q (w 0x27c00a8309000a 0x1c02f800f0136 0x3e00280231a2e 0x53200ac093000d) (w 0x127c30f877d1172 0x14027801f09d6 0x3c00a800114be 0x540008017000e)) (q (w 0x7200ac007001e 0x5e41a800f0b0e 0x5c036857d0039 0x54007800500ae) (w 0x1c4738091106a 0x1df445c8028802f 0x20d400b8039032a 0x3c18488e70122))) (q (q (w 0x5e0038015013e 0x13452f8d590361 0x3c00280170002 0x60038015013e) (w 0x1400080e91cb9 0x3c0138007001e 0x43c1db4001800a 0x34409080310842)) (q (w 0xd3439980110b46 0x1e4c3938811088e 0x210c60980011b32 0x1c038883501f6) (w 0x23417c867a801f 0xb9c0128245016e 0x3c4114015800e 0x20445af8049002a)))) (q (q (q (w 0x46cc87930e4e 0x1c4068883501f6 0x9942d18e6901ca 0x3e0038011000a) (w 0x463be88b90105 0x3c0c580158c3e 0x1c0008071106a 0x39ec0068036801f)) (q (w 0x2041b183470042 0xb146788c51106a 0x447480d90012 0xba006c007001e) (w 0x34022800b1cf6 0x52006c00f0002 0x26c0008009106a 0x29a004c00f001a))) (q (q (w 0x3c00680090022 0x78c74940098002 0x36003800915a6 0x78c00680b30c3d) (w 0x2400988fb00a6 0xba006c0070002 0x39ec114800f8002 0x2b4c0f1800d0016)) (q (w 0x115a005c0070012 0x8a400580010166 0x240f18ad3001a 0x140008515000e) (w 0x118c04785868013 0x1ccc21d803716e6 0x319c41a80750bce 0x2fa412f801b0f26))))) (q (q (q (w 0x56c28082c5012e 0x23a406c80890e9a 0x441e826500d6 0x1c002800900ae) (w 0xf9418280f68017 0x58c2be858704a6 0x20f4132807118ce 0x24005803300ae)) (q (w 0x356a006c0050002 0x1bc3be800d14be 0x4600580010012 0xd40068a5f001d) (w 0x20f400580111bd6 0x2e00280010012 0x31445f480c100b1 0x3643a6815b0a02))) (q (q (w 0x20f4132806b11d2 0x2c00180050002 0x1eea001c0070012 0xd40388d810512) (w 0x1e4c468819501c2 0xc01984f11a36 0x14004883d0016 0x405080070002)) (w 0x2b000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  intro h50 h58 h59 h63 h64 h114 h125
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u127 := (R (R (R Z4152 u50 50) u63 63) u114 114)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u29 := (R (R (R Z4083 u50 50) u93 93) u114 114)
  have u45 := (R (R (R Z4133 u50 50) u109 109) u114 114)
  have u53 := (R (R (R Z4148 u50 50) u114 114) u117 117)
  have u62 := (R (R (R Z4151 u50 50) u114 114) u126 126)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4103,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1181,(R u71 Z2000 71),Z2895⟩,⟨(R Z495 u3 3),Z1389,Z2225,Z3335⟩,⟨(R u71 Z720 71),(R u127 Z1570 127),(R u62 Z2346 62),Z3619⟩,⟨Z935,Z1775,Z2653,Z3861⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4129,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1225 57),Z2043,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨Z528,Z1411,Z2241,Z3412⟩,⟨Z766,Z1620,(R u127 Z2416 127),Z3696⟩,⟨Z982,Z1824,Z2691,Z4017⟩⟩,⟨⟨Z391,(R (R Z1319 u89 89) u122 122),(R u57 (R u45 Z2081 45) 57),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨Z579,(R (R u29 Z1451 29) u61 61),Z2263,Z3488⟩,⟨(R u1 Z795 1),(R u1 Z1650 1),Z2477,Z3756⟩,⟨Z1057,(R u53 (R u45 Z1860 45) 53),(R u62 (R u53 Z2755 53) 62),Z4040⟩⟩,⟨⟨Z451,(R Z1373 u123 123),Z2192,(R u127 Z3298 127)⟩,⟨(R u70 Z670 70),(R u62 Z1500 62),(R (R u45 Z2300 45) u61 61),Z3566⟩,⟨(R (R Z896 u66 66) u114 114),Z1730,(R Z2615 u59 59),Z3823⟩,⟨(R u7 Z1127 7),(R u70 Z1947 70),(R u127 Z2837 127),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4109,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1194,Z2005,Z2907⟩,⟨Z503,Z1393,Z2229,Z3372⟩,⟨(R u71 Z732 71),Z1587,(R (R Z2379 u109 109) u126 126),Z3641⟩,⟨(R Z945 u67 67),Z1783,Z2657,Z3866⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4144,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 Z1232 57),Z2051,Z3096⟩,⟨Z553,Z1415,Z2251,Z3422⟩,⟨Z772,Z1628,(R Z2430 u109 109),Z3712⟩,⟨Z990,Z1830,(R Z2696 u114 114),Z4022⟩⟩,⟨⟨Z421,Z1336,(R Z2140 u58 58),(R u127 (R u125 Z3240 125) 127)⟩,⟨Z633,(R u29 Z1483 29),Z2267,Z3505⟩,⟨(R u1 Z809 1),(R u65 Z1673 65),Z2484,Z3761⟩,⟨(R u6 Z1077 6),(R (R (R Z1902 u69 69) u109 109) u117 117),(R u62 Z2767 62),Z4045⟩⟩,⟨⟨Z460,Z1377,(R Z2196 u59 59),Z3308⟩,⟨(R u70 Z677 70),(R (R Z1532 u93 93) u126 126),(R u45 Z2331 45),Z3575⟩,⟨Z903,(R (R Z1745 u66 66) u114 114),(R Z2620 u59 59),Z3830⟩,⟨(R u71 Z1144 71),Z1958,(R u127 Z2841 127),Z4071⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z4116 u50 50) u114 114),Z187,Z187⟩,Z1202,Z2022,Z2911⟩,⟨Z510,Z1403,Z2233,Z3380⟩,⟨Z749,(R Z1610 u64 64),(R u45 Z2384 45),Z3652⟩,⟨Z952,(R Z1794 u67 67),Z2667,Z3875⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4154,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1275,(R Z2061 u72 72),(R (R Z3101 u122 122) u123 123)⟩,⟨Z557,Z1419,Z2255,Z3432⟩,⟨Z781,Z1635,(R Z2459 u64 64),Z3718⟩,⟨Z999,Z1841,(R u53 Z2710 53),Z4028⟩⟩,⟨⟨Z433,(R Z1346 u59 59),(R (R Z2164 u105 105) u122 122),(R u127 Z3247 127)⟩,⟨(R u6 Z644 6),(R u62 (R u29 Z1488 29) 62),Z2273,Z3512⟩,⟨Z847,Z1695,(R u57 (R u53 Z2499 53) 57),Z3784⟩,⟨(R u70 Z1100 70),(R u6 Z1924 6),(R (R (R Z2804 u114 114) u117 117) u126 126),Z4052⟩⟩,⟨⟨(R Z469 u66 66),Z1381,Z2214,Z3318⟩,⟨(R u7 Z691 7),(R u29 Z1537 29),(R u62 (R u45 Z2335 45) 62),Z3589⟩,⟨Z916,Z1751,Z2639,Z3837⟩,⟨(R u71 Z1155 71),(R u7 Z1977 7),Z2859,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4124,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1212 u72 72),(R Z2035 u8 8),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R Z521 u67 67),Z1407,Z2237,Z3386⟩,⟨Z758,Z1616,(R u45 Z2395 45),Z3658⟩,⟨Z977,Z1800,Z2681,Z3879⟩⟩,⟨⟨(R u1 Z377 1),(R Z1294 u58 58),(R u57 Z2074 57),(R u62 Z3178 62)⟩,⟨Z575,(R u29 Z1429 29),Z2259,Z3439⟩,⟨(R Z789 u72 72),Z1639,Z2466,Z3724⟩,⟨Z1003,Z1849,(R (R u53 Z2722 53) u61 61),Z4035⟩⟩,⟨⟨(R Z442 u2 2),Z1365,(R Z2169 u122 122),(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u6 Z651 6),Z1493,(R u45 Z2281 45),Z3546⟩,⟨Z873,(R (R Z1718 u2 2) u50 50),(R u57 (R u53 Z2506 53) 57),Z3792⟩,⟨Z1110,(R u70 Z1938 70),(R u53 Z2810 53),Z4057⟩⟩,⟨⟨Z481,Z1385,(R Z2221 u123 123),Z3327⟩,⟨(R u7 Z701 7),Z1565,(R u62 Z2341 62),Z3614⟩,⟨Z928,(R Z1769 u3 3),(R (R Z2644 u113 113) u123 123),Z3854⟩,⟨Z1168,(R u71 Z1991 71),(R Z2885 u64 64),Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4105,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1184 u8 8),(R u71 Z2002 71),Z2897⟩,⟨(R Z496 u3 3),Z1390,Z2226,Z3337⟩,⟨(R u71 Z721 71),(R u127 Z1578 127),(R u62 Z2348 62),Z3620⟩,⟨Z937,Z1777,Z2654,Z3862⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4140 u50 50) u114 114),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1226 57),Z2045,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨Z550,Z1412,Z2242,Z3413⟩,⟨Z768,Z1621,(R u127 Z2418 127),Z3707⟩,⟨Z983,Z1825,Z2692,Z4019⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z1320 u89 89) u122 122),(R u57 (R u45 Z2083 45) 57),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨(R u45 (R u29 Z590 29) 45),(R (R u29 Z1454 29) u61 61),Z2264,Z3489⟩,⟨(R u1 Z798 1),(R u1 Z1653 1),Z2479,Z3758⟩,⟨(R u6 Z1063 6),(R u53 (R u45 Z1866 45) 53),(R u53 Z2756 53),(R (R Z4041 u50 50) u114 114)⟩⟩,⟨⟨Z453,(R (R Z1374 u89 89) u123 123),(R Z2193 u59 59),(R u127 Z3299 127)⟩,⟨(R u70 Z673 70),Z1518,(R (R u45 Z2301 45) u61 61),Z3569⟩,⟨Z898,(R (R Z1742 u66 66) u114 114),(R Z2616 u59 59),Z3827⟩,⟨(R u7 Z1129 7),(R u70 Z1949 70),Z2838,Z4067⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4110,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1196,Z2011,Z2908⟩,⟨Z504,Z1394,Z2230,Z3373⟩,⟨Z735,Z1595,(R (R Z2380 u109 109) u126 126),Z3642⟩,⟨(R Z947 u67 67),Z1784,Z2664,Z3868⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4147 u50 50) u114 114),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 (R u29 Z1234 29) 57),Z2054,Z3098⟩,⟨Z554,Z1416,Z2252,Z3424⟩,⟨Z775,Z1629,Z2435,Z3713⟩,⟨Z993,Z1833,(R Z2697 u114 114),Z4024⟩⟩,⟨⟨Z424,Z1343,(R Z2141 u58 58),(R u127 (R u125 Z3241 125) 127)⟩,⟨(R u6 Z635 6),(R u62 (R u29 Z1485 29) 62),Z2268,Z3508⟩,⟨(R u65 Z821 65),(R (R Z1687 u105 105) u113 113),Z2485,Z3762⟩,⟨(R u70 Z1095 70),Z1905,(R u62 Z2768 62),Z4048⟩⟩,⟨⟨Z463,Z1378,Z2201,Z3309⟩,⟨(R u70 Z679 70),Z1534,(R u62 (R u45 Z2332 45) 62),Z3577⟩,⟨Z905,Z1746,Z2626,Z3831⟩,⟨(R u71 Z1146 71),(R u7 Z1965 7),(R u127 Z2849 127),Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4117,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1204,Z2025,(R u57 Z2926 57)⟩,⟨Z512,Z1404,Z2234,Z3382⟩,⟨Z751,(R Z1612 u64 64),(R u45 Z2386 45),Z3653⟩,⟨Z973,(R Z1795 u67 67),Z2678,Z3876⟩⟩,⟨⟨(R u1 Z370 1),(R Z1291 u58 58),(R u57 Z2067 57),(R (R Z3102 u122 122) u123 123)⟩,⟨Z560,Z1420,Z2256,Z3433⟩,⟨Z784,Z1636,(R Z2460 u64 64),Z3719⟩,⟨Z1000,Z1846,(R u53 Z2712 53),Z4029⟩⟩,⟨⟨Z434,(R Z1347 u59 59),(R (R Z2166 u105 105) u122 122),(R u127 (R u125 Z3251 125) 127)⟩,⟨(R u6 Z647 6),(R u62 (R u29 Z1490 29) 62),Z2274,Z3514⟩,⟨Z856,Z1698,(R u57 Z2502 57),Z3786⟩,⟨(R u70 Z1102 70),(R u6 Z1925 6),Z2806,Z4053⟩⟩,⟨⟨(R Z472 u66 66),Z1382,(R (R Z2217 u105 105) u123 123),Z3319⟩,⟨(R u7 Z694 7),Z1540,(R u45 Z2336 45),Z3591⟩,⟨(R Z921 u3 3),Z1752,(R (R Z2641 u113 113) u123 123),Z3839⟩,⟨(R u71 Z1156 71),(R u7 Z1978 7),(R Z2880 u64 64),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R (R Z4125 u50 50) u114 114),(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1213 u72 72),Z2038,Z3052⟩,⟨(R Z522 u67 67),Z1408,Z2238,Z3388⟩,⟨(R Z760 u8 8),Z1617,Z2413,Z3675⟩,⟨Z978,Z1805,Z2682,Z3881⟩⟩,⟨⟨(R u1 Z379 1),Z1312,(R u57 (R u45 Z2076 45) 57),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨Z576,(R u29 Z1430 29),Z2260,Z3469⟩,⟨(R Z790 u72 72),(R u1 Z1644 1),Z2468,Z3733⟩,⟨(R u53 (R u29 Z1013 29) 53),Z1850,(R (R u53 Z2724 53) u61 61),Z4036⟩⟩,⟨⟨(R Z443 u2 2),(R (R Z1370 u89 89) u123 123),Z2170,(R u127 Z3295 127)⟩,⟨(R u6 Z653 6),(R u62 Z1494 62),(R u45 Z2283 45),Z3547⟩,⟨Z876,Z1720,Z2594,Z3801⟩,⟨(R u7 Z1116 7),(R u70 Z1941 70),Z2812,Z4059⟩⟩,⟨⟨Z484,Z1386,(R (R Z2222 u105 105) u123 123),Z3328⟩,⟨(R u7 Z704 7),Z1566,Z2342,Z3615⟩,⟨Z929,(R Z1772 u3 3),(R (R Z2646 u113 113) u123 123),Z3858⟩,⟨Z1170,(R u71 Z1993 71),Z2888,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4106 u50 50) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1186 u8 8),(R u71 Z2003 71),Z2903⟩,⟨(R Z500 u3 3),Z1391,Z2227,Z3339⟩,⟨(R u71 Z729 71),(R u127 Z1579 127),Z2366,Z3632⟩,⟨Z939,Z1778,Z2655,Z3863⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4141,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 (R u29 Z1229 29) 57),Z2048,(R (R Z3076 u58 58) u59 59)⟩,⟨Z551,Z1413,Z2243,Z3415⟩,⟨Z769,Z1626,(R u127 Z2425 127),Z3708⟩,⟨Z984,Z1828,Z2693,Z4020⟩⟩,⟨⟨(R u65 Z399 65),(R Z1321 u122 122),Z2117,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨(R u45 (R u29 Z596 29) 45),Z1481,Z2265,Z3491⟩,⟨(R u1 Z802 1),(R u1 Z1656 1),Z2482,Z3759⟩,⟨(R u6 Z1073 6),(R u53 (R u45 Z1869 45) 53),(R u62 (R u53 Z2761 53) 62),Z4042⟩⟩,⟨⟨Z457,Z1375,(R Z2194 u59 59),(R u127 Z3300 127)⟩,⟨(R u70 Z674 70),Z1519,Z2329,Z3572⟩,⟨Z900,(R (R Z1743 u66 66) u114 114),(R Z2618 u59 59),Z3828⟩,⟨Z1132,(R u70 Z1950 70),Z2839,Z4069⟩⟩⟩,⟨⟨⟨⟨Z141,Z4113,Z141,Z141⟩,Z1198,Z2016,Z2909⟩,⟨Z506,Z1395,Z2231,Z3375⟩,⟨Z739,Z1601,Z2382,Z3645⟩,⟨(R Z950 u67 67),Z1786,Z2665,Z3873⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4149 u50 50) u114 114),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 (R u29 Z1235 29) 57),(R Z2059 u72 72),(R (R Z3099 u122 122) u123 123)⟩,⟨Z555,Z1417,Z2253,Z3425⟩,⟨Z777,Z1633,(R Z2456 u64 64),Z3715⟩,⟨Z994,Z1835,(R u53 Z2703 53),(R (R Z4025 u50 50) u114 114)⟩⟩,⟨⟨Z425,(R Z1344 u59 59),(R Z2142 u58 58),(R u127 Z3245 127)⟩,⟨(R u6 Z638 6),(R u29 Z1486 29),Z2269,Z3509⟩,⟨(R u65 Z824 65),Z1693,Z2486,Z3763⟩,⟨(R u70 Z1097 70),(R u6 Z1918 6),(R (R (R Z2800 u114 114) u117 117) u126 126),Z4050⟩⟩,⟨⟨Z466,Z1379,Z2203,Z3310⟩,⟨Z686,(R u29 Z1535 29),(R u45 Z2333 45),Z3578⟩,⟨Z907,Z1748,Z2627,Z3833⟩,⟨(R u71 Z1150 71),(R u7 Z1967 7),(R u127 Z2850 127),Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4119,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1207,Z2028,(R u57 Z2927 57)⟩,⟨Z516,Z1405,Z2235,Z3384⟩,⟨Z752,(R Z1613 u64 64),Z2389,Z3654⟩,⟨Z975,(R Z1798 u67 67),Z2679,Z3877⟩⟩,⟨⟨(R u1 Z373 1),(R Z1292 u58 58),(R u57 (R u45 Z2070 45) 57),(R Z3103 u123 123)⟩,⟨Z562,Z1421,Z2257,Z3434⟩,⟨(R Z786 u72 72),Z1637,(R Z2461 u64 64),Z3721⟩,⟨Z1001,Z1847,(R u53 Z2716 53),Z4032⟩⟩,⟨⟨Z437,Z1353,(R (R Z2167 u105 105) u122 122),(R u127 (R u125 Z3252 125) 127)⟩,⟨(R u6 Z648 6),(R u62 (R u29 Z1491 29) 62),(R u45 Z2277 45),Z3515⟩,⟨(R (R Z868 u2 2) u50 50),Z1704,(R u57 Z2503 57),Z3789⟩,⟨(R u70 Z1103 70),Z1926,(R u53 Z2807 53),Z4055⟩⟩,⟨⟨Z474,Z1383,(R (R Z2219 u105 105) u123 123),Z3320⟩,⟨(R u7 Z695 7),(R u29 Z1545 29),(R u62 (R u45 Z2337 45) 62),Z3596⟩,⟨Z925,Z1754,(R (R Z2642 u113 113) u123 123),Z3840⟩,⟨Z1158,Z1979,(R Z2881 u64 64),Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4126,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1220 57),Z2039,Z3072⟩,⟨(R Z526 u67 67),Z1409,Z2239,Z3390⟩,⟨(R Z761 u8 8),Z1618,(R u127 Z2414 127),Z3680⟩,⟨Z980,Z1806,Z2683,Z4015⟩⟩,⟨⟨(R u1 Z382 1),(R (R Z1317 u89 89) u122 122),(R u57 Z2078 57),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨Z577,(R u29 Z1434 29),Z2261,Z3470⟩,⟨(R Z791 u72 72),(R u1 Z1647 1),Z2469,Z3735⟩,⟨(R u53 (R u29 Z1019 29) 53),Z1851,(R (R u53 Z2725 53) u61 61),Z4037⟩⟩,⟨⟨(R Z446 u2 2),(R (R Z1371 u89 89) u123 123),Z2188,(R u127 Z3296 127)⟩,⟨(R u70 Z664 70),(R u62 Z1496 62),(R (R u45 Z2297 45) u61 61),Z3563⟩,⟨Z882,Z1721,Z2610,Z3803⟩,⟨(R u7 Z1118 7),(R u70 Z1944 70),Z2813,Z4064⟩⟩,⟨⟨Z490,Z1387,Z2223,Z3331⟩,⟨(R u7 Z706 7),(R u127 Z1567 127),(R u62 Z2343 62),Z3616⟩,⟨Z931,Z1773,Z2647,Z3859⟩,⟨Z1172,(R u71 Z1994 71),Z2891,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4107,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1191,(R u71 Z2004 71),Z2906⟩,⟨Z501,Z1392,Z2228,Z3341⟩,⟨(R u71 Z730 71),(R Z1581 u93 93),Z2368,Z3635⟩,⟨Z942,Z1780,Z2656,Z3864⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4143,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1231 57),Z2049,(R (R Z3078 u58 58) u64 64)⟩,⟨Z552,Z1414,Z2250,Z3417⟩,⟨Z771,Z1627,(R u127 Z2427 127),Z3710⟩,⟨Z986,Z1829,(R Z2695 u114 114),Z4021⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1322,(R Z2138 u58 58),(R u127 (R u125 Z3239 125) 127)⟩,⟨(R u45 (R u29 Z599 29) 45),(R u29 Z1482 29),Z2266,Z3498⟩,⟨(R u1 Z806 1),(R u65 Z1670 65),Z2483,Z3760⟩,⟨(R u6 Z1076 6),Z1879,(R u62 (R u53 Z2762 53) 62),Z4044⟩⟩,⟨⟨Z459,Z1376,(R Z2195 u59 59),Z3307⟩,⟨(R u70 Z676 70),(R (R Z1531 u93 93) u126 126),(R u45 Z2330 45),Z3574⟩,⟨Z902,(R (R Z1744 u66 66) u114 114),(R Z2619 u59 59),Z3829⟩,⟨(R u71 Z1142 71),(R u70 Z1951 70),(R u127 Z2840 127),(R (R Z4070 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨Z161,Z4115,Z161,Z161⟩,Z1200,Z2019,Z2910⟩,⟨Z507,Z1402,Z2232,Z3376⟩,⟨Z746,(R Z1609 u64 64),(R u45 Z2383 45),Z3651⟩,⟨Z951,Z1789,Z2666,Z3874⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4150 u50 50) u114 114),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1269,(R Z2060 u72 72),(R (R Z3100 u122 122) u123 123)⟩,⟨Z556,Z1418,Z2254,Z3427⟩,⟨Z778,Z1634,(R Z2458 u64 64),Z3716⟩,⟨Z998,Z1837,(R u53 Z2706 53),Z4026⟩⟩,⟨⟨Z431,(R Z1345 u59 59),(R Z2143 u58 58),(R u127 Z3246 127)⟩,⟨(R u6 Z641 6),(R u29 Z1487 29),Z2271,Z3510⟩,⟨Z845,Z1694,Z2487,Z3764⟩,⟨(R u70 Z1099 70),(R u6 Z1923 6),(R (R (R Z2801 u114 114) u117 117) u126 126),Z4051⟩⟩,⟨⟨(R Z468 u66 66),Z1380,Z2205,Z3317⟩,⟨(R u7 Z688 7),(R u29 Z1536 29),(R u45 Z2334 45),Z3579⟩,⟨Z913,Z1749,Z2630,Z3835⟩,⟨(R u71 Z1153 71),(R u7 Z1971 7),(R Z2855 u117 117),Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4120,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1210 u72 72),(R Z2034 u8 8),(R u57 Z2928 57)⟩,⟨Z519,Z1406,Z2236,Z3385⟩,⟨Z755,Z1615,(R u45 Z2393 45),Z3656⟩,⟨Z976,Z1799,Z2680,Z3878⟩⟩,⟨⟨(R u1 Z376 1),(R Z1293 u58 58),(R u57 Z2072 57),(R Z3104 u122 122)⟩,⟨Z574,Z1422,Z2258,Z3437⟩,⟨(R Z787 u72 72),Z1638,Z2465,Z3722⟩,⟨Z1002,Z1848,(R (R u53 Z2721 53) u61 61),Z4033⟩⟩,⟨⟨Z440,Z1356,(R (R Z2168 u105 105) u122 122),(R u127 (R u125 Z3253 125) 127)⟩,⟨(R u6 Z650 6),Z1492,(R u45 Z2278 45),Z3540⟩,⟨(R (R Z870 u2 2) u50 50),(R (R Z1716 u2 2) u50 50),(R u57 (R u53 Z2505 53) 57),Z3791⟩,⟨Z1105,(R u70 Z1935 70),(R u53 Z2809 53),(R (R Z4056 u50 50) u114 114)⟩⟩,⟨⟨Z478,Z1384,(R (R Z2220 u105 105) u123 123),Z3321⟩,⟨(R u7 Z700 7),(R u29 Z1546 29),(R u62 (R u45 Z2339 45) 62),Z3613⟩,⟨Z926,Z1763,(R Z2643 u113 113),Z3841⟩,⟨Z1163,(R u71 Z1988 71),(R Z2884 u64 64),(R (R Z4095 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4128,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 (R u29 Z1223 29) 57),Z2042,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨Z527,Z1410,Z2240,Z3408⟩,⟨(R Z763 u8 8),Z1619,Z2415,Z3689⟩,⟨Z981,Z1823,Z2690,Z4016⟩⟩,⟨⟨(R u1 Z385 1),(R (R Z1318 u89 89) u122 122),(R u57 Z2080 57),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨Z578,(R (R u29 Z1450 29) u61 61),Z2262,Z3472⟩,⟨Z792,(R u1 Z1649 1),Z2470,Z3737⟩,⟨(R u53 (R u29 Z1022 29) 53),Z1852,Z2753,Z4038⟩⟩,⟨⟨Z450,(R (R Z1372 u89 89) u123 123),(R Z2191 u59 59),(R u127 Z3297 127)⟩,⟨(R u70 Z667 70),(R u62 Z1497 62),(R (R u45 Z2299 45) u61 61),Z3564⟩,⟨(R (R Z894 u66 66) u114 114),Z1724,Z2613,Z3806⟩,⟨(R u7 Z1122 7),(R u70 Z1946 70),(R u53 Z2819 53),Z4065⟩⟩,⟨⟨Z493,Z1388,Z2224,Z3333⟩,⟨(R u71 Z717 71),(R u127 Z1569 127),(R u62 Z2345 62),Z3617⟩,⟨Z933,Z1774,Z2652,Z3860⟩,⟨Z1178,(R u71 Z1999 71),Z2892,Z4102⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
