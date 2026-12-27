import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s1866953 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 12215001142) (lf 17314136068) (lf 17314136068)) (lf 93089501971846011145191444) (lf 122060220711062) (lf 1153060609606779068)) (node (node (lf 12147925139) (lf 125356540198966) (lf 12147925139) (lf 12147925139)) (lf 136902151184537) (lf 15504007331) (lf 3244303)) (node (lf 53330676293657) (lf 9445602264933595545776) (lf 8855486620552901755048) (lf 3457353)) (node (lf 101716705222823) (lf 5436448837) (lf 141303419363565) (lf 3506559))) (node (node (node (lf 1613957) (lf 2031633) (lf 1613957) (lf 1613957)) (lf 846777897163456660) (lf 68725987057741) (lf 1153061708313116862)) (node (node (lf 118209782161559) (lf 139650862661696) (lf 118209782161559) (lf 118209782161559)) (lf 68723839311925) (lf 130307497435301) (lf 3522841)) (node (lf 12013887651) (lf 13490495683) (lf 59930565189677) (lf 3318163)) (node (lf 7315234859) (lf 14966989007) (lf 958515) (lf 12214902838))) (node (node (node (lf 368645) (lf 16644243480) (lf 368645) (lf 368645)) (lf 100617327796375) (lf 123710025162911) (lf 141304358772929)) (node (node (lf 48930482233365) (lf 138552827412566) (lf 48930482233365) (lf 48930482233365)) (lf 69823350956087) (lf 131407277777095) (lf 3211569)) (node (lf 6641602578041397330052) (lf 127008023060679) (lf 132507057823949) (lf 3506535)) (node (lf 11879702699) (lf 8265082710607389065360) (lf 8389566517) (lf 2031749))) (node (node (node (lf 401425) (lf 100067638165556) (lf 401425) (lf 401425)) (lf 31339638497305) (lf 141302345474209) (lf 3326211)) (node (node (lf 828750302635262088) (lf 16108011622) (lf 828750302635262088) (lf 828750302635262088)) (lf 96716463925156082222497824) (lf 128108608659657) (lf 3359035)) (node (lf 8486285992611741450374) (lf 99135754527527676485861384) (lf 140203907735783) (lf 3252619)) (node (lf 132504104607913) (lf 120960373522580) (lf 16980599019) (lf 15033491552)))) (node (node (node (node (lf 1335443) (lf 14362001425) (lf 1335443) (lf 1335443)) (lf 93091568025196665124454420) (lf 48934106505241) (lf 14093889002893308969022)) (node (node (lf 12147990677) (lf 16644489270) (lf 12147990677) (lf 12147990677)) (lf 499755) (lf 107598678076773038304280644) (lf 3178773)) (node (lf 123705863938201) (lf 13356277955) (lf 13355938164705535475786) (lf 3178833)) (node (lf 8560118005452542083208) (lf 14027432139) (lf 141303419363537) (lf 1089543))) (node (node (node (lf 319495) (lf 17046839422) (lf 319495) (lf 319495)) (lf 65424767508503) (lf 139103322218701) (lf 70927023841345)) (node (node (lf 118209782210711) (lf 126457259802696) (lf 118209782210711) (lf 118209782210711)) (lf 106115557138589) (lf 1062975421309026468) (lf 3227943)) (node (lf 55528357437477) (lf 125907840344261) (lf 68726792429613) (lf 3490145)) (node (lf 90673421238059478307651620) (lf 16040714443) (lf 811091) (lf 14362001413))) (node (node (node (lf 1679517) (lf 100066832859176) (lf 1679517) (lf 1679517)) (lf 828762948696850582) (lf 140202699579551) (lf 141304224686273)) (node (node (lf 84628054252196339615170568) (lf 128657893703776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 140200686117047) (lf 1071984270166999238) (lf 3391797)) (node (lf 8412526040113757855876) (lf 7896134315035445444742) (lf 139104127590605) (lf 3457387)) (node (lf 11745452199) (lf 712787) (lf 8523800631) (lf 139271))) (node (node (node (lf 1450129) (lf 123157382692916) (lf 1450129) (lf 1450129)) (lf 101717107974313) (lf 1153045214564843680) (lf 3482023)) (node (node (lf 12684861589) (lf 16108044394) (lf 12684861589) (lf 12684861589)) (lf 96718788228421268019740704) (lf 132506789404841) (lf 3350935)) (node (lf 1384489) (lf 128106595131529) (lf 140203907735727) (lf 3375485)) (node (lf 1466419) (lf 65426915254295) (lf 70926889492573) (lf 1966087)))) (node (node (node (node (lf 1089541) (lf 15301640209) (lf 1089541) (lf 1089541)) (lf 99517816152213) (lf 761939) (lf 141304358985919)) (node (node (lf 1252030384833748998) (lf 117660629778496) (lf 1252030384833748998) (lf 1252030384833748998)) (lf 1548349) (lf 107598678076771388835266596) (lf 3211543)) (node (lf 8265006124671490523280) (lf 14161600707) (lf 9224444023324234498218) (lf 3424599)) (node (lf 7181017131) (lf 14027432133) (lf 9445818464107210014896) (lf 1089553))) (node (node (node (lf 1368199) (lf 105563317338136) (lf 1368199) (lf 1368199)) (lf 65424633159703) (lf 1135030266232406172) (lf 141304359002353)) (node (node (lf 7896026205551489900678) (lf 138551887888456) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 139100905971869) (lf 61029942616103) (lf 3457321)) (node (lf 99517145063587) (lf 1630279) (lf 132507057873101) (lf 3424613)) (node (lf 15906218155) (lf 1712209) (lf 2056419) (lf 15301640197))) (node (node (node (lf 1302663) (lf 123156577386536) (lf 1302663) (lf 1302663)) (lf 35737953558581) (lf 53332690051161) (lf 9482770506746634698944)) (node (node (lf 101715631349911) (lf 139653010145376) (lf 101715631349911) (lf 101715631349911)) (lf 140200551833759) (lf 1071983720075411622) (lf 3522869)) (node (lf 1324114369164140550) (lf 8486466157489704943750) (lf 8855504637150434525356) (lf 3285391)) (node (lf 16040452263) (lf 14430134467) (lf 141303956185273) (lf 11274616839))) (node (node (node (lf 12013723795) (lf 16107601972) (lf 12013723795) (lf 12013723795)) (lf 136902151184567) (lf 7181475939) (lf 3178765)) (node (node (lf 10805829783) (lf 2031856) (lf 10805829783) (lf 10805829783)) (lf 106115691389105) (lf 132506789388489) (lf 3522881)) (node (lf 57727649128487) (lf 1663051) (lf 140203773485263) (lf 3473789)) (node (lf 12282405043) (lf 103367511432038939215151126) (lf 14020102025498824769596) (lf 17046757502)))) (node (node (node (node (lf 565253) (lf 15704342545) (lf 565253) (lf 565253)) (lf 846777897163571364) (lf 1810525) (lf 140203773386943)) (node (node (lf 100615582834835) (lf 128655746220096) (lf 100615582834835) (lf 100615582834835)) (lf 4094074925) (lf 125909316706469) (lf 3408153)) (node (lf 15235063971) (lf 8338874188302428700867) (lf 9224444022773874507946) (lf 3359067)) (node (lf 95669055742114) (lf 15906480325) (lf 9445818463007429755056) (lf 11275378728))) (node (node (node (lf 7379382255801213173892) (lf 125354526933016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 93696104730989123407757334) (lf 69825498701911) (lf 141304358969569)) (node (node (lf 48929945346069) (lf 126458199326806) (lf 48929945346069) (lf 48929945346069)) (lf 1135012671898615964) (lf 108203214782563847118798886) (lf 3244331)) (node (lf 125906229436579) (lf 118210990497987) (lf 130307900350637) (lf 3359079)) (node (lf 12684992677) (lf 132505178595529) (lf 1859763) (lf 15704342533))) (node (node (node (lf 927837191354318982) (lf 16107503656) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737953558553) (lf 106390194929471083827036192) (lf 3219847)) (node (node (lf 720660063086346376) (lf 16644866148) (lf 720660063086346376) (lf 720660063086346376)) (lf 1144019871287591070) (lf 57731273269289) (lf 3473719)) (node (lf 127005338427555) (lf 99135164195684672269221896) (lf 69826438324327) (lf 3424627)) (node (lf 1369121227708629008) (lf 14832672917) (lf 16712007864) (lf 12885426183))) (node (node (node (lf 151734215417860) (lf 105565330604086) (lf 151734215417860) (lf 151734215417860)) (lf 101716973658265) (lf 15369789635) (lf 3293453)) (node (node (lf 14966579351) (lf 17047683198) (lf 14966579351) (lf 14966579351)) (lf 106115557171361) (lf 128108474212521) (lf 3342663)) (node (lf 89464347826477860678582280) (lf 1679437) (lf 8855513644349823500462) (lf 3383707)) (node (lf 12282388627) (lf 122609976533143) (lf 141304224522429) (lf 11275477032))))) (node (node (node (node (node (lf 1204359) (lf 12885426193) (lf 1204359) (lf 1204359)) (lf 93091568025198314593337380) (lf 999917328870719638) (lf 1153060608667254972)) (node (node (lf 99516339658901) (lf 126456051843126) (lf 99516339658901) (lf 99516339658901)) (lf 136901614182553) (lf 15772442819) (lf 3260687)) (node (lf 1297071879269580816) (lf 9445602264933595480224) (lf 1925227) (lf 3490121)) (node (lf 128105521160357) (lf 7315529805) (lf 132507192107217) (lf 3539327))) (node (node (node (lf 1105927) (lf 2031761) (lf 1105927) (lf 1105927)) (lf 1499191) (lf 15101305037) (lf 1148555359906676926)) (node (node (lf 100615985488019) (lf 117661166649416) (lf 100615985488019) (lf 100615985488019)) (lf 68723839311917) (lf 1062977070778040516) (lf 3277089)) (node (lf 8338730055520019054755) (lf 13758931139) (lf 68726792478797) (lf 3375457)) (node (lf 3288703013) (lf 16040730831) (lf 974947) (lf 12885426181))) (node (node (node (lf 630789) (lf 138548666662936) (lf 630789) (lf 630789)) (lf 105015642742935) (lf 140202833862863) (lf 141304224751857)) (node (node (lf 84626873552489231146975240) (lf 139652339056726) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 8523341879) (lf 131407277777063) (lf 3244337)) (node (lf 8412490009117514285188) (lf 127007486173379) (lf 132507057823917) (lf 3539303)) (node (lf 11879702695) (lf 8855378520966094717072) (lf 7852564533) (lf 16912449541))) (node (node (node (lf 663569) (lf 105565196386356) (lf 663569) (lf 663569)) (lf 35737953443865) (lf 1153045214564942032) (lf 3350935)) (node (node (lf 10805813397) (lf 16644882534) (lf 10805813397) (lf 10805813397)) (lf 96718788228421268288241712) (lf 128108608659625) (lf 3391803)) (node (lf 8486322021408760414342) (lf 128106595147973) (lf 132507192058063) (lf 3449251)) (node (lf 7084346957107568115856) (lf 14765555860) (lf 17114816747) (lf 15301640199)))) (node (node (node (node (lf 1597587) (lf 14362484822) (lf 1597587) (lf 1597587)) (lf 93091568025198314593222676) (lf 53332287234073) (lf 14093889002893308837950)) (node (node (lf 6641530511650192507012) (lf 138550679928886) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 516139) (lf 107598678076773038304280612) (lf 3227925)) (node (lf 7084274890716363292816) (lf 13624713411) (lf 13355938164705535475754) (lf 3342673)) (node (lf 8560118009301034123400) (lf 13758980293) (lf 141303419363505) (lf 1106053))) (node (node (node (lf 581639) (lf 92369177608216) (lf 581639) (lf 581639)) (lf 34638307680279) (lf 139103322218653) (lf 70927023611969)) (node (node (lf 6715326495144419672198) (lf 128656283091016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 139101174472877) (lf 1062977070777794724) (lf 3375401)) (node (lf 55528894308389) (lf 15369576645) (lf 13429720636300764741676) (lf 3514795)) (node (lf 11879686315) (lf 14966972615) (lf 811059) (lf 14362386518))) (node (node (node (lf 1679533) (lf 105564391079976) (lf 1679533) (lf 1679533)) (lf 855785096552431766) (lf 1008928926440472734) (lf 141303956250849)) (node (node (lf 84628054252200188107210760) (lf 16107962464) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 140200686117039) (lf 1071984270166999206) (lf 3424565)) (node (lf 1368103) (lf 8486430125394151096454) (lf 139104127590573) (lf 3309933)) (node (lf 12819226795) (lf 1761491) (lf 7986798679) (lf 1187847))) (node (node (node (lf 1712273) (lf 125356405981236) (lf 1712273) (lf 1712273)) (lf 101717107974297) (lf 1153045214430625952) (lf 3514795)) (node (node (lf 14832345237) (lf 16644915306) (lf 14832345237) (lf 14832345237)) (lf 96718788228420168508112928) (lf 136904835915977) (lf 3375425)) (node (lf 26940786663461) (lf 1044945627757707400) (lf 140203773485287) (lf 3391869)) (node (lf 3691421747) (lf 52232641372183) (lf 68727329235005) (lf 2031623)))) (node (node (node (node (lf 73733) (lf 15302008932) (lf 73733) (lf 73733)) (lf 103916265447589) (lf 6376022091) (lf 141304358887647)) (node (node (lf 1252047977019793414) (lf 123158187999296) (lf 1252047977019793414) (lf 1252047977019793414)) (lf 4362575925) (lf 107598678076773038304034852) (lf 3227927)) (node (lf 11208532131) (lf 15235342531) (lf 8781713157805590528170) (lf 3473751)) (node (lf 163834346438699) (lf 14832771277) (lf 8892402629997261095088) (lf 10200743941))) (node (node (node (lf 1630343) (lf 109961363914776) (lf 1630343) (lf 1630343)) (lf 93696104730989123407855654) (lf 1826911) (lf 141304359002337)) (node (node (lf 7896026205551422750854) (lf 139651399532616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 864795044384964764) (lf 65427989127207) (lf 3506473)) (node (lf 125905424130211) (lf 56630687899719) (lf 132507057873069) (lf 3457381)) (node (lf 11879686309) (lf 53331750395977) (lf 2056403) (lf 15301910628))) (node (node (node (lf 1433759) (lf 125355600674856) (lf 1433759) (lf 1433759)) (lf 31339772813353) (lf 106390194929471084095537232) (lf 3162371)) (node (node (lf 101715094462601) (lf 126459138850916) (lf 101715094462601) (lf 101715094462601)) (lf 864796144030826654) (lf 1908841) (lf 3359031)) (node (lf 127004935774371) (lf 1646665) (lf 9298240007368015970476) (lf 3482023)) (node (lf 16040583343) (lf 14430134419) (lf 17181909224) (lf 12080021511))) (node (node (node (lf 14161207443) (lf 16644472884) (lf 14161207443) (lf 14161207443)) (lf 136901614297257) (lf 7181492323) (lf 3195149)) (node (node (lf 12819112095) (lf 16913399932) (lf 12819112095) (lf 12819112095)) (lf 106115691389089) (lf 132506789388457) (lf 3547567)) (node (lf 89462576903014139050622984) (lf 7181279307) (lf 140203773485231) (lf 3506557)) (node (lf 12148170915) (lf 103367511405016791359471638) (lf 14020102025498287898684) (lf 10200743953)))) (node (node (node (node (lf 1122437) (lf 15704662122) (lf 1122437) (lf 1122437)) (lf 846777897163571348) (lf 6510321741) (lf 1153061709118554334)) (node (node (lf 118207768879251) (lf 16107700288) (lf 118207768879251) (lf 118207768879251)) (lf 8389107765) (lf 130307766132933) (lf 3424537)) (node (lf 11476983971) (lf 1613893) (lf 1941613) (lf 3391835)) (node (lf 1417261) (lf 15906611405) (lf 974965) (lf 12080021509))) (node (node (node (lf 7379454313395251101828) (lf 126454038577176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 101717107957911) (lf 8523604055) (lf 141304358969537)) (node (node (lf 31338296188951) (lf 128657222615126) (lf 31338296188951) (lf 31338296188951)) (lf 1564735) (lf 108203214755541699262988326) (lf 3260715)) (node (lf 99517413531813) (lf 127007083520195) (lf 139104127639757) (lf 3408231)) (node (lf 15906218149) (lf 132506252353743) (lf 1728691) (lf 1966085))) (node (node (node (lf 1187857) (lf 16644374568) (lf 1187857) (lf 1187857)) (lf 31339772715033) (lf 106390194929469984315408416) (lf 3227907)) (node (node (lf 828750302635278484) (lf 138553766936676) (lf 828750302635278484) (lf 828750302635278484)) (lf 1581121) (lf 57731139051561) (lf 3506487)) (node (lf 127005875298467) (lf 99135754491495030974873608) (lf 201218077835366) (lf 3473779)) (node (lf 1369129474381414416) (lf 14765670596) (lf 140754200363192) (lf 13422362631))) (node (node (node (lf 10268876947) (lf 109963377180726) (lf 10268876947) (lf 10268876947)) (lf 136901614280873) (lf 15369789603) (lf 3326221)) (node (node (lf 14966841503) (lf 139654889193596) (lf 14966841503) (lf 14966841503)) (lf 141300197728441) (lf 136905372803273) (lf 3375433)) (node (lf 89464347826477860678565896) (lf 5436448843) (lf 9372026984762365821102) (lf 3408255)) (node (lf 819754100241744018) (lf 122060220809414) (lf 139104127525053) (lf 12080021521))))) (node (node (node (node (node (lf 1335431) (lf 13422362641) (lf 1335431) (lf 1335431)) (lf 93091568025198314593337364) (lf 53332287348809) (lf 2089087)) (node (node (lf 10537345173) (lf 128655075131446) (lf 10537345173) (lf 10537345173)) (lf 7084382990303170461848) (lf 15772442787) (lf 3293455)) (node (lf 123705863954585) (lf 9445602264933327044768) (lf 59930565173291) (lf 3244363)) (node (lf 128104447385737) (lf 6241755205) (lf 132507192074449) (lf 57349))) (node (node (node (lf 73735) (lf 16912449553) (lf 73735) (lf 73735)) (lf 34638441930775) (lf 16980386013) (lf 2105473)) (node (node (lf 118208171532435) (lf 123158724870216) (lf 118208171532435) (lf 118208171532435)) (lf 68723570810925) (lf 1062977070778040484) (lf 3178789)) (node (lf 1351717) (lf 15369543875) (lf 68726792478765) (lf 3408225)) (node (lf 7315267629) (lf 13893198023) (lf 974931) (lf 13422362629))) (node (node (node (lf 1207006484530069508) (lf 139648178307096) (lf 1207006484530069508) (lf 1207006484530069508)) (lf 855785096552530086) (lf 140202833862815) (lf 141304224751841)) (node (node (lf 84628054144109948558278664) (lf 125359358771296) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 106115691372719) (lf 128108608413863) (lf 3309873)) (node (lf 8412526037914533249156) (lf 127008023044291) (lf 139104396091597) (lf 3359083)) (node (lf 12819243183) (lf 8855446076609906966672) (lf 8523800679) (lf 17046683653))) (node (node (node (lf 1187977) (lf 109963242962996) (lf 1187977) (lf 1187977)) (lf 11511025036863824265240) (lf 1013431976714698912) (lf 3416479)) (node (node (lf 12684894365) (lf 138553901154406) (lf 12684894365) (lf 12684894365)) (lf 96718788228421268288241696) (lf 136905372803303) (lf 3440955)) (node (lf 8486322024707362447494) (lf 128107132035271) (lf 132507192058031) (lf 3187075)) (node (lf 8855234388183685070992) (lf 1761367) (lf 139654890217706) (lf 15435874311)))) (node (node (node (node (lf 1597603) (lf 15033171985) (lf 1597603) (lf 1597603)) (lf 101716973740181) (lf 778333) (lf 14093884494345342271550)) (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (lf 417835) (lf 107598382910851810972958756) (lf 3277077)) (node (lf 8264866511433774596240) (lf 15235326147) (lf 131407546245291) (lf 3359063)) (node (lf 8560118009301034107016) (lf 14832738507) (lf 132507057856721) (lf 139269))) (node (node (node (lf 1122439) (lf 98966247473176) (lf 1122439) (lf 1122439)) (lf 30239992635415) (lf 16980353229) (lf 70926889394241)) (node (node (lf 7895918115861830975622) (lf 16107765832) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 139101174472861) (lf 1892455) (lf 3408169)) (node (lf 55528894341157) (lf 15369609413) (lf 132507057873125) (lf 3375461)) (node (lf 11611234469) (lf 16040714439) (lf 679987) (lf 15033171973))) (node (node (node (lf 918828892453732484) (lf 109962437656616) (lf 918828892453732484) (lf 918828892453732484)) (lf 855784546461073558) (lf 1144037465621381278) (lf 141303956250817)) (node (node (lf 84628054252200188107194376) (lf 16644833376) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 140200686117023) (lf 1044962122311188646) (lf 3473717)) (node (lf 56628540153895) (lf 8486466154191170060422) (lf 9298240007368016167116) (lf 3342701)) (node (lf 16040452267) (lf 1728707) (lf 7986798647) (lf 1105937))) (node (node (node (lf 10134659219) (lf 126455917625396) (lf 10134659219) (lf 10134659219)) (lf 136901614297269) (lf 1859683) (lf 3547567)) (node (node (lf 14832607389) (lf 138554169589866) (lf 14832607389) (lf 14832607389)) (lf 106115691421873) (lf 136904835915945) (lf 3408193)) (node (lf 57727112241189) (lf 1044949476249747592) (lf 131407411994831) (lf 3416479)) (node (lf 434227) (lf 103367511432038939215151174) (lf 14020102025498824900700) (lf 16912449543)))) (node (node (node (node (lf 172037) (lf 15435874321) (lf 172037) (lf 172037)) (lf 103916265447573) (lf 778323) (lf 141304358887615)) (node (node (lf 10256777044238889312262) (lf 125357211287616) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 4362575917) (lf 128108474425541) (lf 3277079)) (node (lf 11476967587) (lf 14161633475) (lf 9224444023324234301610) (lf 3490135)) (node (lf 129204227498147) (lf 15906513101) (lf 9445818464107209818288) (lf 10201636888))) (node (node (node (lf 40134926082057) (lf 117657945423896) (lf 40134926082057) (lf 40134926082057)) (lf 93696104730989123407855638) (lf 6510338135) (lf 141304359002305)) (node (node (lf 1253401) (lf 123159664394326) (lf 1253401) (lf 1253401)) (lf 1135012671898681516) (lf 61029808365607) (lf 3522857)) (node (lf 99517413499043) (lf 1468229558448218118) (lf 139104127639781) (lf 3506533)) (node (lf 12685025453) (lf 1513262256791060496) (lf 2056371) (lf 15435874309))) (node (node (node (lf 1695903) (lf 126455112319016) (lf 1695903) (lf 1695903)) (lf 31339772813337) (lf 106390194929471084095537184) (lf 3187075)) (node (node (lf 101715631349909) (lf 128658162139236) (lf 101715631349909) (lf 101715631349909)) (lf 1144019871287656622) (lf 57731273498697) (lf 3408183)) (node (lf 127005875314855) (lf 40136939708425) (lf 9298240007367613317292) (lf 3359091)) (node (lf 1450033) (lf 14832787653) (lf 140754200363192) (lf 12080701492))) (node (node (node (lf 945853788350218387) (lf 138550545711156) (lf 945853788350218387) (lf 945853788350218387)) (lf 136901614297241) (lf 15504023779) (lf 3244301)) (node (node (lf 14966595743) (lf 17047617662) (lf 14966595743) (lf 14966595743)) (lf 141300197744825) (lf 136904835899593) (lf 3178821)) (node (lf 89464347790445215167578120) (lf 181426532745291) (lf 140203773452495) (lf 3539325)) (node (lf 12148170899) (lf 103367511432038939215052822) (lf 14020088509751603462204) (lf 10201735192)))) (node (node (node (node (lf 1220741) (lf 1966097) (lf 1220741) (lf 1220741)) (lf 828761849185206420) (lf 8389402717) (lf 1153061709118554302)) (node (node (lf 100615985504407) (lf 16644571200) (lf 100615985504407) (lf 100615985504407)) (lf 8389107757) (lf 130307766132901) (lf 3473689)) (node (lf 12013854883) (lf 55530505183301) (lf 68726792478821) (lf 3440987)) (node (lf 3288703019) (lf 14027448523) (lf 958563) (lf 12080685108))) (node (node (node (lf 368657) (lf 128653061865496) (lf 368657) (lf 368657)) (lf 105015777091735) (lf 123710025162959) (lf 141304358904033)) (node (node (lf 48930482233367) (lf 16107880534) (lf 48930482233367) (lf 48930482233367)) (lf 4362592311) (lf 108203214782563847118569510) (lf 3457325)) (node (lf 125906229469349) (lf 118211393167559) (lf 139104127639725) (lf 3424615)) (node (lf 15906349229) (lf 132506252353741) (lf 137454121795762) (lf 1966213))) (node (node (node (lf 139273) (lf 138549740404776) (lf 139273) (lf 139273)) (lf 35737953542185) (lf 141302345490641) (lf 3252619)) (node (node (lf 828746454143238280) (lf 139653278580836) (lf 828746454143238280) (lf 828746454143238280)) (lf 35738356162593) (lf 132506789404901) (lf 3522871)) (node (lf 127005875364007) (lf 99135754527523827993837576) (lf 132507192090855) (lf 3506547)) (node (lf 132504104607919) (lf 14765670548) (lf 140754200363192) (lf 14362001415))) (node (node (node (lf 99516339626131) (lf 117659958689846) (lf 99516339626131) (lf 99516339626131)) (lf 136901614280857) (lf 15772475619) (lf 3162383)) (node (lf 999903581619609750) (lf 141300197728417) (lf 136905372803241) (lf 3408201)) (node (lf 101716168335525) (lf 5167996997) (lf 9372026984762097385646) (lf 3441023)) (node (lf 1482805) (lf 122060220809366) (lf 1153060609606910172) (lf 12080783412))))) (node (node (node (node (node (lf 1597575) (lf 13422960712) (lf 1597575) (lf 1597575)) (lf 93091568007182266614972436) (lf 53332287348761) (lf 14093889002893308969054)) (node (node (lf 12147957909) (lf 16107618358) (lf 12147957909) (lf 12147957909)) (lf 516157) (lf 1876069) (lf 3326223)) (node (lf 123708011454623) (lf 9445602263833815416992) (lf 59930564976683) (lf 3342667)) (node (lf 101716705222793) (lf 7315628109) (lf 132507192074417) (lf 1105925))) (node (node (node (lf 188423) (lf 17046683665) (lf 188423) (lf 188423)) (lf 31339772698647) (lf 15101304989) (lf 70927023841377)) (node (node (lf 118209782145171) (lf 125357748158536) (lf 118209782145171) (lf 118209782145171)) (lf 106115557138605) (lf 1044961022799544484) (lf 3211559)) (node (lf 29140078370853) (lf 13758963909) (lf 68726792429645) (lf 3440993)) (node (lf 7315365933) (lf 14966972619) (lf 974899) (lf 13422862408))) (node (node (node (lf 1417373) (lf 98967321215016) (lf 1417373) (lf 1417373)) (lf 855785096552530070) (lf 140202699579599) (lf 141304224751809)) (node (node (lf 84628054252200188107210772) (lf 126458870415456) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115691372703) (lf 131407143297191) (lf 3375413)) (node (lf 8412526040113556504708) (lf 127008023109831) (lf 139104396091565) (lf 3391851)) (node (lf 16040468655) (lf 1728595) (lf 8523800663) (lf 17046741118))) (node (node (node (lf 1319057) (lf 117659824472116) (lf 1319057) (lf 1319057)) (lf 106115288719541) (lf 1153045214564941984) (lf 3449251)) (node (node (lf 14832378013) (lf 139653412798566) (lf 14832378013) (lf 14832378013)) (lf 96718788228421268288176160) (lf 132506789404873) (lf 3522875)) (node (lf 8486322024707295297670) (lf 128107132035269) (lf 140203907735759) (lf 3219847)) (node (lf 8855301943827497287824) (lf 52232775720983) (lf 2072701) (lf 15704342535)))) (node (node (node (node (lf 873787397950718084) (lf 15033573472) (lf 873787397950718084) (lf 873787397950718084)) (lf 103915996995733) (lf 6241804363) (lf 141304358985951)) (node (node (lf 47832447000599) (lf 109964048269376) (lf 47832447000599) (lf 47832447000599)) (lf 1414164371881738282) (lf 107598678058756990325784612) (lf 3162391)) (node (lf 8265006124671624773776) (lf 13624729795) (lf 9224444023324234498250) (lf 3408215)) (node (lf 1400875) (lf 15906480331) (lf 9445818464107210014928) (lf 1187845))) (node (node (node (lf 1237127) (lf 100065759117336) (lf 1237127) (lf 1237127)) (lf 34638307581975) (lf 16980353181) (lf 141304359002361)) (node (node (lf 7896026202252887867526) (lf 16644636744) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 139100905971885) (lf 61029942616163) (lf 3424553)) (node (lf 10773348923201055662084) (lf 8412634141899923931268) (lf 139104396091627) (lf 3391845)) (node (lf 12684992683) (lf 16040845519) (lf 13651122103079349665842) (lf 15033475168))) (node (node (node (lf 18119524358) (lf 117659019165736) (lf 18119524358) (lf 18119524358)) (lf 1515577) (lf 1843297) (lf 141303956119745)) (node (node (lf 101715094462613) (lf 138553498501216) (lf 101715094462613) (lf 101715094462613)) (lf 140200551833775) (lf 1071984270166769830) (lf 3506485)) (node (lf 1324087979945549830) (lf 8486466157489772093574) (lf 9298240007368016167084) (lf 3211631)) (node (lf 12819226791) (lf 1728659) (lf 7986667575) (lf 10200743943))) (node (node (node (lf 12013707411) (lf 128654940913716) (lf 12013707411) (lf 12013707411)) (lf 106115288719513) (lf 6913040483) (lf 3383707)) (node (node (lf 990895282853224596) (lf 139653681234026) (lf 990895282853224596) (lf 990895282853224596)) (lf 141300197744829) (lf 136905372803301) (lf 3440961)) (node (lf 26940786663433) (lf 1044949476249731208) (lf 131407411994799) (lf 3441021)) (node (lf 450611) (lf 103366625961301253300994070) (lf 14020102025498824900668) (lf 17046683655)))) (node (node (node (node (lf 303109) (lf 15436226662) (lf 303109) (lf 303109)) (lf 101716973625493) (lf 1558297154291384394) (lf 140204578824415)) (node (node (lf 1252047979033059334) (lf 126456722931776) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 8389140541) (lf 130307497681093) (lf 3375385)) (node (lf 12013838499) (lf 15235375299) (lf 9224435015574619766954) (lf 3539287)) (node (lf 129204361715875) (lf 14832738501) (lf 9445818464106941382832) (lf 11274616837))) (node (node (node (lf 6198790635083801870468) (lf 123155503644696) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 93696104703966975552176150) (lf 8523620447) (lf 141304358969585)) (node (node (lf 18143619768341) (lf 125358687682646) (lf 18143619768341) (lf 18143619768341)) (lf 1135012671898681500) (lf 108203214782563847118798918) (lf 3195179)) (node (lf 125905692565667) (lf 1468229559387742214) (lf 130307900350669) (lf 3539301)) (node (lf 15906250925) (lf 123709085573321) (lf 1859795) (lf 15436128358))) (node (node (node (lf 1695919) (lf 128654135607336) (lf 1695919) (lf 1695919)) (lf 35737953558569) (lf 106390194929471084095471648) (lf 3195139)) (node (node (lf 101715094446217) (lf 16107995236) (lf 101715094446217) (lf 101715094446217)) (lf 1144019871287656606) (lf 57731273498665) (lf 3424567)) (node (lf 100617059360931) (lf 99135754527527676485877828) (lf 1957999) (lf 3391859)) (node (lf 35737416605737) (lf 14161584277) (lf 17181909176) (lf 12214255623))) (node (node (node (lf 1220629) (lf 139650057355316) (lf 1220629) (lf 1220629)) (lf 136902151184565) (lf 15772459235) (lf 3260685)) (node (node (lf 12819095703) (lf 16913465468) (lf 12819095703) (lf 12819095703)) (lf 141300197744801) (lf 136904835899561) (lf 3227975)) (node (lf 89464347826474012186542088) (lf 113263389532354) (lf 140203773452463) (lf 3359103)) (node (lf 12282388643) (lf 103367511432038389123694614) (lf 141304224768221) (lf 11274616849)))) (node (node (node (node (lf 1351813) (lf 1966225) (lf 1351813) (lf 1351813)) (lf 846776247694688404) (lf 8389369933) (lf 1153061709118423230)) (node (node (lf 118208171548823) (lf 138551351017536) (lf 118208171548823) (lf 118208171548823)) (lf 35738221977645) (lf 128108474179749) (lf 3490073)) (node (lf 15235080355) (lf 1459208065542299652) (lf 59930565189709) (lf 3490139)) (node (lf 3020251173) (lf 14027448519) (lf 958547) (lf 12214255621))) (node (node (node (lf 630801) (lf 16107372568) (lf 630801) (lf 630801)) (lf 101717107859607) (lf 140202833862871) (lf 141304358904001)) (node (node (lf 48932092846103) (lf 16644751446) (lf 48932092846103) (lf 48932092846103)) (lf 8523358271) (lf 108203214782563297027211302) (lf 3178801)) (node (lf 125906229502117) (lf 127007486189767) (lf 139104396091621) (lf 3457383)) (node (lf 8707709976289488486564) (lf 132506252353737) (lf 8389566565) (lf 2031621))) (node (node (node (lf 270353) (lf 139649252048936) (lf 270353) (lf 270353)) (lf 35737953542169) (lf 141302345474257) (lf 3260675)) (node (node (lf 828750302635278472) (lf 128658296356966) (lf 828750302635278472) (lf 828750302635278472)) (lf 35738221944865) (lf 136904835916005) (lf 3178809)) (node (lf 6715398561535624495238) (lf 99135754527527676485877768) (lf 140203907735787) (lf 3539315)) (node (lf 132504104607917) (lf 14094467220) (lf 17114833147) (lf 15033171975))) (node (node (node (lf 10537312403) (lf 123157516910646) (lf 10537312403) (lf 10537312403)) (lf 136902151184553) (lf 15504007363) (lf 3211535)) (node (lf 1318945) (lf 7121298999747529801888) (lf 136904835670185) (lf 3424585)) (node (lf 128104447402149) (lf 7315497035) (lf 132507192107241) (lf 3473791)) (node (lf 64324987297813) (lf 118211594469526) (lf 1153060609606910140) (lf 12214255633))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c47ec1310439 0x16ec1e683cf010e 0x240619283de91ff 0xffa481c1550999) (w 0x199c3b749058142 0x242633f804e920f 0x13c32b87670cfd 0x242e1a083fa8ecf)) (q (w 0x1822486c2a10bdd 0x132487c5c90586 0x1b4a29dc53d0a76 0x1d9433849118ef2) (w 0x4489c0450ca6 0x19543298000922b 0x19ce32c86728ca7 0xe3c0264917808a))) (q (q (w 0x24662888519037a 0x244e000812d1225 0x195e32c86570001 0x8ca48dc47d0b79) (w 0x23c11a491d829a 0x1cce3348732923f 0x1cfa3b3c7670001 0x248636c873f8ea6)) (q (w 0x248e2b386310c35 0x17f2492c47b0b79 0x1de43554927871e 0x17ba495c7391253) (w 0x24b62e082a10c52 0x162497c6370c35 0x13b4266493183a6 0xeb4498415382a6)))) (q (q (q (w 0xe642a1804c9263 0xff2499c4a7094a 0xe3449349358796 0x24de31c85d6924f) (w 0x37407080f1021d 0xf7c00783210076 0x16ec0fa81f30276 0x10b410d8221009a)) (q (w 0x191c32285f9085e 0x122a49cc08704fa 0x1de439c493b88de 0x7b414d8202927b) (w 0x1aee3a886ba927f 0x13ac26685b707fd 0x192c2e949418682 0x1eec4a2c4e51287))) (q (q (w 0x9224a3c1010f5a 0x24d24a4c1f104da 0x251c0ed494b8866 0x13c33e86550d7e) (w 0x1ed4020878d0f0a 0x253e1e583fe929b 0x25360a6894d0f7d 0x19744a8c681009d)) (q (w 0x255604b869312a7 0x255e3c6878507ca 0x1aa60a889530d51 0x1efa4a9c78d0f0a) (w 0x2566100879b1292 0x256e00b80150d8e 0x19141f684350f59 0x13d41b585d30662))))) (q (q (q (q (w 0xd724aec3c90656 0x25744afc7a50666 0x1ec43e186650dfa 0x8042e185c10d92) (w 0x16bc3df89490f36 0x196435b819308e6 0x1c343aa804f0cfe 0x254c2e5895b0cde)) (q (w 0x1e7c4ab87a90792 0x4c3c28171129a 0x1e3400c8017002a 0x2f405d808d0082) (w 0x440b480370296 0xa3405a87870f1e 0x25043df41718512 0x19fe3b086f68cb3))) (q (q (w 0xd7402783370d02 0x19ac38186590f4a 0x4c3c2817b0d66 0x1ed43c68019002e) (w 0x18942e946598f52 0x175235bc6090d67 0x1e8c4a6c2770c9a 0x195438483b50202)) (q (w 0xd643cd804f0cfa 0x19bc36386fb0402 0xcc43e286b70eee 0x132c26685570ac2) (w 0x136c3d887bb08ea 0x134c3df89410f4a 0x23c11887a90cb2 0x5c00a80130f0a)))) (q (q (q (w 0x234021878d0032 0x1ed40a580bd0176 0x255e3b1877c92a7 0x4043d6495d8e22) (w 0x254c35449618f46 0xa34145878d0f0a 0x2562354c1710512 0x5ec35686650d92)) (q (w 0x23400b80150026 0x1e7c144828d0176 0x174c31b87c492a7 0x190c2e949598d6e) (w 0x19bc3bb895892c7 0x25243cd82010d8e 0x12c425987bb0f7e 0x5343cf895309a6))) (q (q (w 0xa3414481710d52 0x23400b80150516 0x1c0a0b8c14b0176 0x174a144c35d0cd6) (w 0xb7c0ed428b89be 0x1bec33786e1051e 0x1afc37b833706ba 0x19f434086550cba)) (q (w 0x640098785009e 0x25043d280410f1a 0x5343da86590f7e 0x2ec046822d045e) (w 0x1ea40b8814b017a 0xa36195836e8083 0x1e94258c341129d 0x9c432383068967)))))) (q (q (q (q (q (w 0xb7c14d87a30f86 0xb7e0ea80ff0522 0xb7412582710f45 0x1e1402746598576) (w 0x9c42eb466b8f1a 0x19aa37bc6470d53 0x25c349865d0d02 0x1063c280410cbb)) (q (w 0x92c16382c500b1 0x19ae3c7878704e2 0xa3c340c66f0dc1 0x1e6c0f682df12b6) (w 0x52c3cf86591292 0x17fc2a581e485bf 0x15c18385b509de 0x19ac32382490baa))) (q (q (w 0x1e8c3e187b104e2 0xa44149829b0b86 0x540f68201040e 0x25243cd878f002e) (w 0x8042d0820a860f 0x199436483068403 0x1efc16f817b0d5a 0x4c020808f0f3e)) (q (w 0x2ec07f808d002e 0x1060b881690296 0x1e8c16fc64d0ba5 0x195438483b50202) (w 0x1bec1ac804f0cfa 0x1f1435b87770cde 0x132c19885570ac2 0x1ec43dd8475099a)))) (q (q (q (w 0x1ed44a087a509b6 0x1e14118822f029a 0x10c3c680190026 0x1efc26980bd011a) (w 0x9c42ea40438296 0x1ea402189548cb3 0x10e020878d0f0a 0x440fc81f7001d)) (q (w 0x18e42e9466b8f0e 0xa3c15f87c50d6f 0x191c14d87c28e07 0x92c15d85d5051e) (w 0x25243cd81ed04e2 0xa4c38187ac8e13 0x1b8438487a30202 0xc1c0f686c70cde))) (q (q (w 0x52c4a4879b01fe 0x10c047879f0f7e 0x5a40b8804109a6 0x123a020c0bb011a) (w 0x10742f8404388de 0xc1e3bc877682e3 0x174c370c64b0f75 0x1b32381c1010f5a)) (q (w 0x9ec2ec47098e66 0x254e13f85d88f1b 0xffa4aac7030f46 0xd741e389598662) (w 0x19943aa86fd0b5e 0x123c396872f0cde 0x256e00c80170026 0x1f0c13d86450bad))))) (q (q (q (q (w 0x256c2e185bf0f36 0x259e32385d692cb 0x13f43dd49698f86 0x1e5c3df895512d7) (w 0xaac02640418082 0x2556269895492db 0x1e92368c66d0da1 0x10fc1fe496f86ba)) (q (w 0x91a4b9c3cb12e3 0xff24bac1f104ce 0x10dc30549778866 0x1ec4237895a92f3) (w 0x255427f84f70f4a 0x1b1c103879b0f1a 0x5411986d30cde 0x1e8a4adc1ef002e))) (q (q (w 0x2444363497b8202 0x7ac103823312fb 0x1e324bfc017002a 0x256c3da898189da) (w 0x174a4adc97f0f36 0x134c3dd89838c6e 0x12ec198894e930b 0x1b4c39c82330b56)) (q (w 0x4c0bb86ab0cde 0x19344b04987802e 0x134c3dd85d30c96 0x17524c3c98712c3) (w 0x262e31d898984ee 0x1b4c4c6c1ef0465 0x19343dd498f8cde 0x1e8c13b85d51323)))) (q (q (q (w 0x1aac0bb894709a6 0x5c00986d30cde 0x265626f85d89327 0x1994397848f0f62) (w 0x5c00981770d5a 0x134c2ec49978032 0x1e8c13b89971333 0x264c11985ab128e)) (q (w 0x256c3cb89870f6a 0x25ea4a3c97f0f36 0x25cc2ec87ad04fe 0x13941e1495b89da) (w 0xe7c1a083930ba6 0x10fc234840108ce 0x134c2ea497b8c72 0x174a4bfc277132e))) (q (q (w 0x264e0bb898789a6 0x81c36486650d5a 0x1e8c31d897f0f36 0x1e5c4bd87ad0202) (w 0x17343e287b512b6 0x251c2d185a70b92 0x1e3c00b80150026 0x11041fe494781fe)) (q (w 0x25fe0f6820692b7 0xe7c2e983650695 0x11a41fe840107a2 0x175a4cbc639087e) (w 0x19724cdc26d0dc2 0x2ec0468785128e 0x1ea43df8041017a 0x1e944b287b0928f))))))) (q (q (q (q (q (q (w 0x1c0c3d684ff09ee 0x1762381c9550202 0x1c0c3d1827f12d6 0x1e5c4b081768e07) (w 0x1b4c33786ab0e06 0x1c0e00b80130466 0x19724aac3070d8d 0x2ec04687850e06)) (q (w 0x1efc3d48041017a 0x251c2d0859d0b36 0x251e32785d28e07 0x13224b0c63b0ba5) (w 0x1daa4b2c47509be 0x10b42fe499d8eda 0x1f144bd8996933f 0x1e1c08087ad057e))) (q (q (w 0x1ea407f808d0f1e 0xc140f087ba92f7 0x175a0f0c0ff04fe 0x268631d899784ee) (w 0x1994356898502ed 0x26843cd82070d92 0x4c31d81e10f2e 0x1f120f0c017002a)) (q (w 0xaec0f089858586 0x9fc2ea41e18f46 0x269631d89a389da 0x10405d822b03c1) (w 0xcc419c896e83c3 0x1bf42ec83ff09a6 0x19ac10386c90cca 0x91c3cd81e90b76)))) (q (q (q (w 0x7843cf827112ea 0x4c3df897b0f46 0x23400c8017002a 0xaec3d480bd0176) (w 0x152c02640bd8e06 0x18042ff842d085e 0x1e3c00885df0c6a 0x10b419183da83c3)) (q (w 0x13427a84df0696 0xaac22385d307fe 0x78449a83cb055a 0x170c2e087b10f86) (w 0x4431d89970f36 0x25a20f0c78f0f0e 0x9c44ba879b0b82 0x7843e282c30f3e))) (q (q (w 0x2f43df897b0f46 0x1ea404687030576 0x1b1c3bc8754817b 0x19a435841e18b5e) (w 0x18d614b85f08457 0x19ae0f8826d048d 0x191400b80131325 0x1c0e36486650d5a)) (q (w 0x1e5c4b4c2730bad 0x182a381c6450e06 0xcb4026497b8876 0x269e13685d69327) (w 0x25fc3cd49a98c8a 0x5c00a87031352 0x25fe39f84ba8e07 0x1e5a4d4c6e10f59))))) (q (q (q (q (w 0x9cc26989ab82ee 0x199435685d70ba6 0x26b600b80130d92 0x1e6c4d682a10401) (w 0x1c0c3e189a9134e 0x2ec00b80150f7e 0x2f4047879f0082 0x1e6a020c1010f5a)) (q (w 0x19143e185c11336 0x152415986028177 0xe841e180490096 0x119c23584f509de) (w 0x170c3d884250ba6 0x15263c789a70f36 0x1f0c2e089a70f35 0x1043df80bb0a92))) (q (q (w 0x2f4047879f01fe 0x10608087ad05b6 0x2ee33787770c15 0x5c22a4c64f0d51) (w 0x26442eb47038c4a 0x1e7c3df82711337 0x2f404780410f46 0x2f631787be8083)) (q (w 0x10dc3d686450f7d 0x1f124d6c6250c16 0x1eea4d7c9ad017a 0x112422380590ad2) (w 0x1e1c2ef861d0c3e 0x13943dd49b18f1e 0x81a4d9c14d0f6a 0x13dc3cd87b10b86)))) (q (q (q (w 0x174c4d9879704f6 0x1b2400b80150bae 0x26d63df86990cca 0x1a5c3378777135e) (w 0x26de14b82e4935f 0x26e634d86670dde 0x187c4ddc5b307f9 0x1f144dec7ad087e)) (q (w 0x26e431286290c5a 0x8c411789af0f86 0x26b24dcc08d045a 0x2f43e285c90582) (w 0x1724160898c935b 0x26c64d689b10f8a 0xa5c4dfc2bd05c9 0x252c30549c18c4a))) (q (q (w 0x26fc31689bc9297 0x1a6c33386ef052e 0xb04314894a937b 0x27044de87c50b92) (w 0x2344dc89b10f86 0x1a5c33787770da6 0x26c634d86670dde 0x26d24dcc2bb136d)) (q (w 0x26bc3e189b90c4a 0x199c377822d0462 0x2632116c2bb0d36 0x134c4b749af8576) (w 0xffc2e983310682 0x17343da87bf0796 0x25be00c8013135e 0x26da4d6c79f135a)))))) (q (q (q (q (q (w 0x1f0c4b782bb0c4a 0x1c044d8822d135a 0x19a436987770dde 0x1a6c34e866f0cce) (w 0x5400980cd0d2e 0x1e7c12c8041011a 0x25be27f878c845b 0x25043da814d0f2e)) (q (w 0x18e43d6840b0f4a 0x1b24100879b0f7e 0xa5c17286ed0cca 0x5c00a80bd0f86) (w 0x2f6312814b04b2 0xb924d6c14d0f69 0x1bac3cd89af8526 0x1ddc27f866f0f1a))) (q (q (w 0x10cc0a6860b0f2e 0x1e944a089350f6a 0x96432287ad0816 0x2f43e286250296) (w 0x19bc3bb894a9363 0x1f0c4db86eb1297 0x2f43e287bf1362 0x1e5a05ec2590c4a)) (q (w 0x1ed427f89b1829a 0x13f44d887b4936b 0x26de3dd89b189ca 0x2f44dcc7bf0ba6) (w 0x52c4a089b4817b 0x26d620587a49283 0x234118822f0179 0x1ea4116879f0082)))) (q (q (q (w 0x1b4c3bc86ea817b 0xa5c11982e50463 0x190c3dd49bd83de 0x270e2ac84be9383) (w 0x1efc4e089bd0f85 0x12ca4dec62504b2 0x1f1431c87ad0816 0x17342e487b50f7e)) (q (w 0x12ce3cf87a9137a 0x1e5c0f5827b0f35 0x1aac36b81770466 0x1ddc3be866f0cce) (w 0xf6a4dec0170026 0x1394212834b0612 0x1f0c3dd87ad09f6 0x26f430586290c56))) (q (q (w 0x10cc1ff84d30756 0x24d41e585d70ba6 0x1b5c4c649bd8f0e 0x174a4e2c77d0cce) (w 0x9644de49c789f6 0x13ec3dd49bd8f7e 0x1eb420587a51393 0x1f143df89730ba6)) (q (w 0x272a4dec9bd1397 0x1ea425989bd0b92 0x8b405e82bd0f3e 0x1e7c3d48041011a) (w 0x8b632787be817b 0x182a259c40b0f5a 0x18941fe8433138a 0x18ec3df49bd8796))))) (q (q (q (q (w 0x2fc4de89cb8f8a 0x252c34b49bd811a 0x252e00a8013019a 0x182c3d282890f01) (w 0x10cc26984ff0662 0xf2c49a878d07fe 0x1e6c3df80190026 0x252c12d82550f2e)) (q (w 0x1cac34f494b8c4a 0x26f44a589ca8d3f 0x272a4a5c041011a 0x25044a949bd8b92) (w 0xd043da814d0f2e 0x12cc3d287bf129e 0x1eb44bc89ca8967 0x1a5c3378777045a))) (q (q (w 0x252c11384b3019a 0x540098625137a 0x1aaa116c041011a 0x5dc11984b39222) (w 0x134c3cd879703d6 0x175c2e9827704fe 0x1324a0c0170026 0x25043df494b8a8e)) (q (w 0x1a5a05fc22d017e 0x5400980cd131e 0x254e3b6872e9283 0x250412785d70f7d) (w 0x2fe1168041017e 0xffc3d683411369 0x1e6a4a0c3cb12e6 0x19943648207132e)))) (q (q (q (w 0x1f144a080cd0d32 0x8a42e487b50f7e 0x4c2cd85a70b9a 0x25060468017002a) (w 0x8b44a089b9017d 0x18ec4c240bf8082 0x25063b686c8845b 0x26aa116c22d0f7d)) (q (w 0x5c00984d309fe 0x26aa4c7c5d3130b 0x26ae2eb84d304fe 0x1e9420587ad128e) (w 0x263e00b8013131e 0x199436482870401 0x265c3cd898f0d5a 0x263e3d18017002a))) (q (q (w 0x174a4dac27f0bad 0x1a7433486b11356 0x54009898f019a 0x8b43df87a3002e) (w 0x1e8c05f8225045e 0x1ea4020879f017a 0x2fe4a086ec817b 0x174a112c4e50ba5)) (q (w 0x88c32e422d89de 0x115205ec785017a 0x73c02c422f883a 0x8044a086988cbb) (w 0x5c00a8013019a 0x1ac618387228cd3 0x186a4c7c3410991 0x26e622389ab8aea)))))))) (q (q (q (q (q (q (q (w 0x1ab24dec3ad0b2d 0x27242e949cb92a6 0x1efc3d687a50dc2 0x25ea4e4c4070812) (w 0xa5c3e149cd8b8e 0xb944e687c50c5e 0x171c30549cf8c4a 0x1eb43e289d18872)) (q (w 0x273c3d1864f0c76 0xa4c33449cf8c4a 0x1bbc4e789a70f36 0x19bc3bb869b0cce) (w 0x4c00a80cd0d2e 0x27560aa84ca93a7 0x273c4e986a90f45 0x1ddc34d86670dde))) (q (q (w 0x5406686970cde 0x27043e149cf8026 0x1eb421c822e93a7 0x1ddc33787230c4a) (w 0x1eb24ebc9d30dc2 0x275c30586e10872 0x1e8a4ebc6250b8e 0x25ac2ea49919322)) (q (w 0x257c3da49d98f2e 0x6400989a309fe 0x1674249495f89a6 0x257c2ea448d891a) (w 0x269c3cd82610f2e 0x12ea249c24f0df6 0x1ec4199895f88de 0x13fc27b87b50f4a)))) (q (q (q (w 0x268e269814b02aa 0x269c3cd826113b1 0x27244e7824f13ae 0x10405e808f0f3e) (w 0x1c8c21a822e93af 0x1ce44d1878c845f 0x1ed42e5822f0cde 0x1e6c3cb894902aa)) (q (w 0x1f0c3d6825f04c6 0x18ec31786390f46 0x1d02117c9cf0c4a 0xa264d183330512) (w 0x134c27f85cb0f4a 0x25240aa85d50f6a 0x97c131879b0f2e 0x276612780190026))) (q (q (w 0x268e4d185cb0f69 0x9842ea879709da 0x92c337879b0e72 0x1e8c16484930cd6) (w 0x275c3e2822f13b2 0x272404689cf049e 0x2f4047879f0082 0x97c1438668845f)) (q (w 0x275e48386ca939f 0x170414d82090e06 0x193c32387ad0f86 0x268a381c017002a) (w 0x1e5c33781550e72 0x175433482610926 0x92c0f48703050e 0x273c3d18271048e))))) (q (q (q (q (w 0x8bc15d866b0f36 0x2724047879f011a 0x252a020c041017a 0xcac25140bd8a8a) (w 0x6400b8042845f 0x10602087be8087 0x82c249c9d70be1 0x19a63b186ae8417)) (q (w 0x132357c66d0d69 0x272c02146b58a82 0x252e13685d88e07 0x1e5a4d1c3090695) (w 0x26dc0bb896b92d6 0x1ab400b801309a6 0x1e5c3558176936f 0x8643bb817f0cde))) (q (q (w 0xaec177814b0c16 0x4c4ba894903e2 0x1f141388625002e 0x1bea0bfc4d30c76) (w 0xa224bac7390ef2 0x13b43d287b50b96 0x134c00c801312de 0x13c33186868513)) (q (w 0x1a1e19984b68cc7 0x19424e4c0430f61 0x273e30284fd0dc2 0x1c0e3da87030f61) (w 0x26c427284ef02ee 0x1eec26980170026 0x270416d89cf0f2e 0x13d401d80dc9363)))) (q (q (q (w 0x16fc3d8808709ee 0x2343c787870022 0x1043c9827d0bb2 0xf2c49c83dc93b3) (w 0x1e3c3c38011010e 0x1f0c4edc27d0bae 0x2766020879313b2 0xf7422480e7021d)) (q (w 0x21c1e5893501b6 0x36e3e2827d126e 0x175c046878f1362 0x1043c9827d0bb2) (w 0x1ed24d8c2db13b2 0x134c27284ef1392 0x1cbc4eec7bb1393 0x1e5c0bb86ad0cca))) (q (q (w 0x134c00b8013139e 0x1c0c4c2472f85b6 0x1c0e26984f509d6 0x52c4ed872f01b5) (w 0xb6c4d8879f1292 0x17642eb808d0f1e 0x2764020879304fa 0x24f439640db8f52)) (q (w 0x1e4c13e899a8e5f 0x36e06d87a30082 0x2616337877712f1 0xaec160866b0f3d) (w 0x26c613e85d89337 0x5da4e7c0410f26 0x27744e749b39366 0x182c3bb866f0e5a)))))) (q (q (q (q (q (w 0x36c1f383e90582 0x10143d243e78c4a 0x17640a587ad0e06 0xf9c3cf89490dc2) (w 0x1043c9827d011a 0x9f42eb43e781b6 0x5344a4879e87d3 0x1c0c3cb87b50296)) (q (w 0x10143d2896f09d6 0x1f1449b87ad0bb2 0x9f404683e907ce 0xf9e06d80410f26) (w 0x1ddc337872d13b9 0x1b8431287ad13a2 0x36c4e7808d1336 0x10c4a989b68dc3))) (q (q (w 0x13dc27687b10f6a 0x26b4381499b89a6 0x21c06e803b09d6 0x444cdc99b0f2e) (w 0x9f4046878f0f0e 0x43a4d6c0410f26 0xec06f80dd01c6 0xb440a582890e06)) (q (w 0x26b43cf866b1292 0x273c37087c5126e 0x2343c787870022 0x36c020879304fa) (w 0x9f42eb83e705b6 0x372144c0410f26 0x266c3cf43e7810e 0x10e42e385d902fe)))) (q (q (q (w 0x193c31d87ad0f8a 0x2343c787870022 0x36c020879304fa 0x1c3206dc2890f46) (w 0x36c4cb417f8ef2 0x1f0a06dc2890f46 0xf8c144c5bf1272 0x4427a83690f62)) (q (w 0x1764043878f0f0e 0xa241ee46e184fa 0xec27b88ff0f62 0x4404380dd0dc2) (w 0x9f4046878f0f0e 0x26c4144c0410f26 0x36e06d80410f26 0x1c42370c92b02ed))) (q (q (w 0x25741f647038ec6 0xfa2386c43913a2 0x36e020879301b6 0x1c462e482c10c15) (w 0x82e00b80150415 0x1c4247fc7790e59 0x1074105492b8872 0x270431287c30542)) (q (w 0x26a44c880db0f36 0x17044e9420b8f7e 0x1efc06d879b0416 0x4c26989b28417) (w 0x157c4974013802e 0x1ab400985d29273 0x7ac10386c90cca 0x9d4141879f0f2e))))) (q (q (q (q (w 0x1e6c2eb8017002a 0x1996020879301b6 0x53433787390975 0xcc43da86ab0d93) (w 0xffc26984df0026 0x1b2239cc3cb0ba6 0x1e943da86ab0666 0x134c27a84df0026)) (q (w 0x1e5c39c87a90ba6 0x23413a82830f3e 0x1ec42eb80410f26 0x19942cd859d0b86) (w 0x1efc06d879b0416 0x36e12b896a8027 0x37407180f3021d 0x192c27d803b01be))) (q (q (w 0x2343c787870022 0x1eec105c0410f26 0x195436f826502d2 0x1e7c04a866b0d1e) (w 0x2343c282db01b6 0x93c3cd85d90082 0x1efc4c887bf0026 0x10c39784ba8083)) (q (w 0x1ed43d2846f0666 0x13dc276896f0f62 0x8a411382570f2e 0x13f4105409589a6) (w 0x2543cf866b0f76 0x93c2ec808d05b6 0x4c3df80411322 0xc1c3b440418f36)))) (q (q (q (w 0x36e12785d8812b 0x25aa105c0950bd9 0x1dbc0b8422784ba 0xa6c10486cb0cce) (w 0x191c3d687c303da 0x36c11387a30c9e 0x1043128017002a 0x1e8a020c0130f7e)) (q (w 0x13dc323879704ba 0x170c2e087b10f86 0x10406d82890f36 0x1752020c0130f7e) (w 0x93c2eb4227849e 0x1efc00980410453 0x10613e85d48027 0x2742132c1b90099))) (q (q (w 0x158426542898586 0x19960ad82488cab 0x1c02333c5630991 0x139c265468f8ea6) (w 0x1b7e2b084c88d93 0x1322380c5b707bd 0x104c2d7472f867e 0x19bc3a287550a12)) (q (w 0x2132209c5f50ed2 0x215239cc4d509ae 0x1ce639c88a909b6 0x1d1645684db10b1) (w 0x1e4e13080350199 0x235a4b5c475094d 0x15940af47458e8a 0x341a284c9099a))))))) (q (q (q (q (q (q (w 0x199e1a386669323 0x132a493c92706ed 0x128a4cdc56502b2 0x25b24d4c3950722) (w 0x5540c5496d855a 0x26b603880aa8317 0x18042ff842f0179 0x25b42a2899e9367)) (q (w 0xad2324c6491366 0x122a15ac2b7008e 0xdcc48a42b78e12 0x267e0c8841706e7) (w 0x1124dbc33307d9 0x16c3b346718ce2 0x8d202dc7cb0f1e 0xcc41f9478f83d6))) (q (q (w 0x27060f785ae8f97 0x1a5a4e7c43507e1 0x12ea4e9c6d30ef2 0x14742f749d9829a) (w 0x277618e848893b7 0x8624efc5590971 0x1cc24f0c26d03e2 0x7bc11a4907920e)) (q (w 0x279615e823293c7 0x279e2e384390c0d 0x1bc24f4c559096d 0x1e0c172866d8cda) (w 0x27ae2ef85fc8de3 0x27b62ef86310bf9 0x13324f7c2bf12f1 0x56c26849f182b6)))) (q (q (q (w 0x27d620e85ec93e7 0x24aa4fbc27b0ba9 0x9cc0c5492b8c56 0x27ee148820293f3) (w 0x27f62e7808f07e1 0x27fe387876d0ead 0x280638a872b0db5 0x1df439ec7630e79)) (q (w 0x1b5e3b186d69407 0x281e1198a058efa 0x1152504c14d0971 0x13ac1b64a0b8202) (w 0x13942cb4a0d8682 0x283e03580690c86 0x24ea369c8ff0da5 0xf7a47fc5c30256))) (q (q (w 0x1872508c0770636 0x7b41014a138576 0x285e0f58202942b 0x194206fc27501bd) (w 0x1c9250cc5d904e2 0x11542f88a1b933a 0x287e15f860a943b 0x19be3b4866f0eee)) (q (w 0x80a3bbc08701c1 0x17c409587750da2 0x5dc49487549443 0x5fc39149298b5e) (w 0x289614d85f09447 0x27f4513ca2308a9 0x124c1014a298202 0x128c26083188927))))) (q (q (q (q (w 0x28b61e5890a9457 0x1152394c72b0e51 0x13742514a2f8d62 0x28ce238848a9463) (w 0xb0451aca010469 0x28de047825913fa 0x166251cc3cb07f5 0x1ac034864309de)) (q (w 0x191423445998a7e 0x28f62ef861a9477 0xa3603580650519 0x28fe15085c10be1) (w 0x132a146c4f50519 0x280c3034a4189be 0x181c4ab87589487 0x156440d49578b5e))) (q (q (w 0x1654507852f102e 0x206e03580690aae 0x12dc507c73f0e25 0x7c42de4a4587da) (w 0x1b7637986dc948f 0x1dbc524c6d70469 0x1bfe3b186fe9497 0x292a526c4ef0bb1)) (q (w 0x292e0f58a3f04a2 0x892527c64d132d 0xb045254a518c9a 0x294e31d85d69497) (w 0x1df434dc7630d35 0x1cc63b1873094ab 0x129a52bc56b0c35 0x14742f64a59842e)))) (q (q (q (w 0x29760f5891e94b7 0x8ca52fc62f1479 0x172c5224a619242 0x16bc4ff83ec948b) (w 0x7407480bc94c7 0x299e384820294cb 0x5da33ec7650cf9 0x27fc4fe47659396)) (q (w 0x237a4e0c5cf1382 0x100a4e5c46f08e2 0x299c47f49ff81ee 0x20243b34a678256) (w 0x187a534c7a90fba 0x1652535c2d10892 0x2f402685fd0726 0xab417680590f16))) (q (q (w 0xaae2ef82cb0556 0x16341e083930bf9 0x1e2e1e583dc85db 0x7142ca85fb14ca) (w 0xcc4a745fb85a6 0xb3c02c8a65805e 0x10fc27d82ed0bf6 0x186c22384490556)) (q (w 0x18dc02d85df0c3a 0x12aa155c6370ba6 0x3dc49a42ed89de 0x299402c84490c3e) (w 0x16c15585670ad2 0xf7a155c6370bbe 0x26cc2fdc01d0042 0xaac2ef805b0796)))))) (q (q (q (q (q (w 0xc432e42ab8c6e 0x53453084b68cbb 0x1d5c2d74a618b9a 0x299627e89f68eaf) (w 0x95c4f2c1ef13c9 0x29be3168a3e94db 0x2262538c3950781 0x2741234a73852e)) (q (w 0x12c1594a75858e 0xbbc1224a778092 0x10ac02642ef85f6 0x10b402642fb8852) (w 0xeb42c9442b885e 0x229253cc349073e 0x31c0808851006a 0x10241f94a7b8192))) (q (q (w 0x12044f84a7d811e 0xb5c02982d493e3 0x3dc07d893485ab 0x23c51a8a7c85af) (w 0x28d62d0859f0b36 0x29fe02480470aa1 0x22e2540c15b0499 0x2232541c8e70b8e)) (q (w 0x230a542c87d0b8e 0x2a1654285c90b9e 0x1824543c2bf10f1 0x5541224a89921e) (w 0x1534025854e9517 0x153e2a186b48a9b 0x17521f5c3eb046d 0xce41fd46b589ee)))) (q (q (q (w 0x2a3e2ac8606951b 0x17ba548c14b046d 0x27f23b5c76d0ed6 0xcc41b64a9392ba) (w 0x13fc2ed4a958762 0x2a662d689fc952f 0x1b0254dc0770409 0x1c3a339c0450ce6)) (q (w 0x28041fa46c1933a 0x173c0478255046e 0xf241f64a9d83d6 0x1c8433c4a9f8876) (w 0x10fc30f4679808a 0x19f633e804e9543 0x2a8e29885330099 0x1b2a3a3c76d0e8d))) (q (q (w 0x2a9610186cb8ec6 0x1d22228c4510c0d 0x97c17247498ea6 0x1f2c2674aa78202) (w 0x8e411a814b0b5a 0x2aa627b85d88f97 0x5120a0c01f0281 0x7c0a14145803e)) (q (w 0x51e00f81468287 0x582197c021065d 0xc40b341618062 0x58e018816282cf) (w 0x522087c067021d 0xbc059401f803e 0x526018815e8167 0x2ba0afc03102c9))))) (q (q (q (q (w 0xbc05840af805e 0x2b601780ac8163 0x24c2055c02f0155 0x19c08641658066) (w 0xe60168038821b 0xda088c0670221 0x19c0854037805a 0x42e03481e680cf)) (q (w 0x7920f1c06903c5 0x74045406980d2 0x22e03583c2803b 0xf020f2c06b0789) (w 0xb401d41e780d6 0xee019834a805b 0xd321a5c033069d 0xcc1a4434d8066))) (q (q (w 0xd3e01983508693 0x268a1a8c02f1359 0x178c49c43c18066 0x1ae0358a708787) (w 0x246a1e2c4f50bb1 0x18c1da491b8bc6 0x54e2408152876b 0xc7a491c5df1245)) (q (w 0xac19a431f8032 0xcde0158336866b 0x53a0a8c02902a1 0x9c048414f8052) (w 0x25e01380968123 0x1e2097c017025d 0x17c0814079802a 0x76603081d88207)))) (q (q (q (w 0x24a0edc06103b5 0x170449f4093804e 0x24e6240899a9263 0x289247fc4d711fd) (w 0x9bc53a493f8b82 0x268e0fb8a809337 0x276a4d6c4731385 0x173c53e49c38b7e)) (q (w 0x28960198a7893b7 0x1d9a538c0290ecd 0x1c4c84a75804e 0x28ae23f8a2a9323) (w 0x28da533c5c314cd 0x196c0004a378b9e 0x197e32f80008cb7 0x112000c6610001))) (q (q (w 0x19d402246618cee 0x11633d80448ceb 0x13a33bc683009d 0x1af40d4404f8d0a) (w 0x19ee3ad85ae8353 0x16ba341c7550b5d 0x1d742d746858eb2 0x16be3af85ae8d7b)) (q (w 0x1c520d4c7530351 0x1cac38f47158e56 0x1a8637986a08e3f 0x1c62373c6f30dcd) (w 0x1de434146f38ef2 0x1b8e3b686e28d07 0x1d5a38cc76d0e35 0x1d8c342471b8eda))))))))) (q (q (q (q (q (q (q (q (w 0x1a2e3b0868a8d0b 0x196a349c7610d25 0x1d4432f465b8ec2 0x19863a886608cbf) (w 0x13a33bc7510ced 0x1ba4000404f8e42 0x11637480448003 0x3a017c02f001d)) (q (w 0x8c00746e98f0e 0xc6018800e8047 0x3a019c033001d 0x1f34007405180a2) (w 0x1cae3ea800e8e43 0x3a3a8c7f1001d 0xc02c400f8fc2 0x1600280588007))) (q (q (w 0xe2003c00700b1 0x6c01b40398036 0x6e00d802c806f 0x8a016c0110dd1) (w 0x1e4439040238f12 0x1ba63ce872a80b3 0x3a390c7c70ea1 0x17144d6400f8f5e)) (q (w 0x1d4631389e68e57 0x27ba3a9c47f1321 0x135c53347558c56 0x1d66094893a8eaf) (w 0x14623adc1ad0281 0x80a0d8c50f0362 0x7b43aec25d0256 0x1d8627585d88ebf)))) (q (q (q (w 0x87410d81b90285 0x20e23b6c0810ec7 0x24c23bcc88104ea 0x9d443047878256) (w 0x4044df479d905a 0x9f4136883f110e 0x4543ad47cd849e 0x143c0d885548eb7)) (q (w 0xcc01884d08fab 0x22fc20388408fc3 0x7d43b647f1919a 0xc8c3ea476d8012) (w 0x29c12347d58616 0x7d41e785bc9277 0xf7c07583da9323 0x26b421883da935b))) (q (q (w 0x4841bb8518937f 0x1e1c4304121801a 0x107446249e79102 0x29e6203845494cf) (w 0x29f61318257105d 0x29f442482591055 0x6e032801a9503 0x8da032c47f0991)) (q (w 0x3e40564aab9402 0xf3424185bc955b 0x2ac60f985bc955f 0x17344ec4ab3890a) (w 0x217c473888d08de 0xb0c30549d991ba 0x147446b4ab58b92 0x11c42444ab791d2))))) (q (q (q (q (w 0x272c28e84889573 0x2af655a88869577 0x2a1e3058ab5150d 0x2afe15f82c310f1) (w 0x2a1c55a85c51105 0x2b0e20e88c89583 0x277e23985c513bd 0x20ba562c10108ad)) (q (w 0xbc1ff4ac7956a 0x139c2644ac98066 0x14640d881989597 0x23e2566c057074e) (w 0x1342567c889156a 0x744091415982b2 0xcb42544ad1839a 0x2342569c54f009a))) (q (q (w 0x2b1c4224ad5883a 0x2b5e04783f4958f 0x2b6604482a90435 0x2b6e1d083ab06d9) (w 0x2b761ef830907fd 0x2b7e46884351185 0x2b7c21b843b1169 0x1d7e149875e95bf)) (q (w 0xafc3af89550c15 0x2b8614c891492ab 0x2b8e3f587bf0ecd 0x10d44334ae59042) (w 0x1c6a574c86915cf 0x196c3824aeb88de 0xcd400086f88e0b 0x146c2fe43358056)))) (q (q (q (w 0x2bb638d877a8df3 0x175a577c46f156a 0x7dc0b04af18502 0x1804156853a95e7) (w 0x1232156c5e10bfa 0xdd426d831d06fe 0x1fec3b34335866a 0x1752246c79b0fa6)) (q (w 0x14840d44af584ea 0x2bde0f6871a8353 0x1f443cb87f70ecd 0x2bee329868895f3) (w 0x2bf64628435116d 0x2bfe4668435117d 0x10b429d896d0bfd 0xab62f082ad085e))) (q (q (w 0x21fa4b6c4e5118d 0x1c6c3bd86a9156a 0x224c15688c908e2 0x21a44aa81ed1603) (w 0x233c3d7880f10a2 0x17c22c4b0391a2 0x13ac2e94b0580c6 0x1e8440082ac960f)) (q (w 0x4c58287668f43 0x1c941f683f10056 0x2852400c3c90e1e 0x40e143810304c2) (w 0x2afc3d0c7a11109 0xab44504b098586 0x2c2e3e3882911de 0x250414382291429)))))) (q (q (q (q (q (w 0x1e2143c12b1002 0xa641048a1504c2 0x8260f6841b0ce2 0x1a8c104810308a9) (w 0xac33b867d0d1a 0x1be42454103960a 0x175412384d30b6a 0x1a2c33a420984e2)) (q (w 0x285410380790532 0x824446825313fa 0x7b41e484190836 0x2284009808d0256) (w 0xab2104c8fb0ebe 0x19de41e87f50f2a 0x2bc433b89fd0f41 0x242345c4710d52))) (q (q (w 0x94c13086570d22 0x17843008291142a 0xac009868b1132 0x1b2c38183ed07e2) (w 0xf244e889550efa 0x23d2345c4710256 0x23bc2f085fd0a5e 0x2852345c4710d16)) (q (w 0x210c348c26115c2 0x1df444f8af10d96 0x1f0c47d89d112aa 0x4ac34587ed104a) (w 0x822351c41b0832 0x1dec58283f10c16 0x1cb439186c70e2a 0x1a8c34186bd0e36)))) (q (q (q (w 0xcd2104c1ed0792 0x105c01580130e0a 0x1c0c38c83ed07e2 0xf243be877b0e62) (w 0x145a19ac47108de 0x1bcc0d7841706e2 0x178429d86c70bfe 0x2c2c477842b0ebe)) (q (w 0x16c19a860b0f8e 0x11b4238868b085e 0xa3a345c12b0792 0x4c585899f15c2) (w 0xfc420b860b06f6 0xac58284530ebe 0x1c5438f877b0dca 0x1a1453187230d8e))) (q (q (w 0x1a2c34186bd0e36 0x1a12345c1ed0792 0x23ec4e8877d066a 0x4ac14382090d16) (w 0x812104c1ed0792 0x1a242eb8079049e 0x1b2c3368aa70ca6 0xa4c4e8877d0f06)) (q (w 0x215c156884b057e 0x1e5c3fc81ed08e2 0x2162143c7d10f32 0x9c412385b50c92) (w 0x23415f88491096 0x1dec1f8860b156a 0xa1c35e871b0e2a 0x217c42e87f90f32))))) (q (q (q (q (w 0x12341e481ed0412 0x11c457886768413 0x1a8e13a85d68d17 0x1a4434582d51062) (w 0xfc4582802b0026 0x1c0c394841b07da 0x1df43c083350d96 0xaec1e4895513a2)) (q (w 0x1ae40c946f98256 0xa3c17181d70cb6 0x1b1c4a086810dda 0x2c2c3af825d0526) (w 0xaec37c87c50fde 0x217a37cc47103da 0x122a37cc6f9050e 0x180c2ea851b09a6))) (q (q (w 0x2854446829104e2 0x2bc4422826113fa 0x1c163af88a10256 0x10ac20b819b06e5) (w 0x1d7c58587050832 0x4c3e3882910be 0xac58283f10c16 0x1b1c38a871f0ef6)) (q (w 0x1c6c531872d0e46 0x7b437c86830d7a 0x6a21b9c2bb0792 0x4a414a81d70322) (w 0x6a61b9848c8323 0x106c3488af11085 0x1df43658685066a 0x4ac4aa89d1113e)))) (q (q (q (w 0x1f0c42e88fb03da 0x6a443a87ed104a 0xf2458182090576 0x21444aa8b008353) (w 0x7b446887af101e 0x9c413a88308413 0x2bc456343358bae 0x2c1c4474373950e)) (q (w 0x1a14237868b112e 0x255419a83730efa 0x2bc4422468b83da 0x11bc58388e68d23) (w 0x22843af86c70d06 0x7b434588b30d22 0xdcc15f83348d17 0xa1c38d877b0c16))) (q (q (w 0x1014203868b10be 0x8261e481ed0412 0x21841b981ef15d9 0x21b423786a310ee) (w 0x101c432882d160e 0xf241048869080a 0x222c57788e48413 0x25544588335160e)) (q (w 0x23ec202840703da 0x824467887510ba 0x17520d4c3c90352 0x19cc0ed420989ca) (w 0x19ce57d8078850f 0x22f413882091171 0x2ad4303887d0ab2 0x1a4635488908d17))))))) (q (q (q (q (q (q (w 0x1e405b80b908a9 0x194c33a86890836 0x285410382990cb6 0x21f41618253046a) (w 0x1b2c36b87290d22 0x22ec345877d0f02 0x4ac0f68891055a 0x1f7443388b512aa)) (q (w 0x213c3d4880b1012 0x6a43d588c31182 0xab447540b795be 0x11c405cc7c11046) (w 0x23e442d8955113a 0x40c53141a995be 0xafc34186c70e46 0xf2438d877b0c16))) (q (q (w 0xcec019468b83da 0x914565809902b6 0x16c42da826f048e 0x156447888e30c92) (w 0x208c3e085570172 0x1fc420288af113a 0x4ac3df8acf0d16 0x182c15f82bb0c0e)) (q (w 0x7b41e4871b0ef6 0x23340d488f910b6 0x23dc45f887315be 0x13944694099816e) (w 0x175446a855911ae 0x220444a8271055a 0x182c55a8607057e 0x1d9a05bc7b31026)))) (q (q (q (w 0x6a640887e30f62 0xe7c0f340998132 0x1a2e1e4871a84df 0x1a461e683250631) (w 0x225a37cc6730409 0x842d884750c92 0x166427782ed094a 0x156447080218a7e)) (q (w 0xcac23b88aa8b33 0x8417684a50666 0x237a010c53f09de 0x1edc40b8897055a) (w 0x207c3de82ac8e0b 0x8438fc8e91136 0x155c09289650b32 0x182c30380130206))) (q (q (w 0x1c943bd86c707e2 0x1c6c34183310e1e 0x861e481ed14c6 0x22ac3d388070559) (w 0xdac14080368207 0xa3419584f50bba 0x14d4251428d8206 0x223c44c832b09ea)) (q (w 0x155c2c7428d851a 0x1e041ab86070762 0xfb438987150d1e 0xd34146833309b2) (w 0xcac192831b0e0a 0x894277853f0946 0x2382146c3c90e3e 0xd360108473045a))))) (q (q (q (q (w 0xd5e55e82711135 0xd322ccc3ad0691 0x84236828d0516 0x5c01586728043) (w 0x285410283ed154e 0x1e0c36587030cda 0x97414989d10efa 0xf240f68021057e)) (q (w 0x11cc2ac89568043 0x21245498ab4851b 0x175457882711056 0x215c146885509be) (w 0xd363cc87f9055a 0x1e404882510409 0x194c32f86890d2a 0x1c0c33683f1154e))) (q (q (w 0x27443be87830d96 0xd3442582bf0526 0xf2401087970fa2 0xb0c11a402183da) (w 0xd3611688bc8123 0x8656f802114d1 0x13d4344c2810bb9 0x22a233bc1030cee)) (q (w 0x1e562e984df09ea 0x225a33bc677051a 0x94c11987a1829a 0x223c55f8879160e) (w 0xdcc3be86d71096 0x22b21b9c1ed066a 0x64a3d3c4ef09ea 0x1e434686bb08e6)))) (q (q (q (w 0x93c1718205033a 0xa3c3ca87a70bba 0x1b2c34286e30cda 0x27443be877b0f06) (w 0x19dc1b982bf0526 0x101420381ed0792 0x8656f8021069a 0x2324146828b118d)) (q (w 0x67640787af055a 0x14fc146c4ef0949 0x285423688cb024a 0x182c3be86cb0d0a) (w 0x224c15f829304ba 0x214445a83c9033a 0x8656f81ed0042 0x21c20cec3331489))) (q (q (w 0x2bc4416434d89de 0x2ad43be870313fa 0xd361a6865910c2 0x13d4436833310c9) (w 0x1c0c1f685d309be 0x218c15f89d10efa 0x27121a6c3c9069a 0x1e740a68ac1157e)) (q (w 0x21b4127828104ea 0x20b427a8b070bba 0xd34202840710ca 0x84423886910ce) (w 0x1f143b3402195be 0x841a6c8270fde 0xdce27788f28043 0xb0c129814d1389)))))) (q (q (q (q (q (w 0x19b43c145dd956a 0xdce1b985d28cef 0x174a3cac5dd1115 0x841b947a789ea) (w 0x2382010c09915ca 0x181c15f871f0ab2 0xa4430140998c16 0xf6c03b849b040a)) (q (w 0x93c2e983cb0f16 0x13bc47043738bae 0x5c10347ab89be 0xea449347b7802a) (w 0x12a42888517064a 0x17842ff81b9035e 0x21ea3dec54b08ee 0x277a3dfc88f04e2))) (q (q (w 0x2c143d588e914e2 0x1edc39e84ef09a6 0x232c12781ed0d96 0xdcc02d842b0f7a) (w 0x1df43c086cb0e52 0x175c1e585fb0132 0x7b42e984df09de 0x1f162e984ef11ea)) (q (w 0x102c44282751079 0x1f1e42b88ab0bba 0x2134578840b1055 0xa0443c47f19096) (w 0x1efc2058335105e 0x1efe2eb87f10bba 0xa4c17180610ecd 0x277c01487bf057e)))) (q (q (q (w 0x10ac3de87ab0f8e 0x19b41b987b700b6 0x1df43c186cb0e7a 0x134c1e585fb0132) (w 0x174c27a84df09de 0x1f140f685d7049e 0x232c2e984ef11ea 0x277a1b9c5d309de)) (q (w 0xdcc43847ab829a 0x232a1b9c5d309de 0x13bc1b988f5086e 0x174c27788f30ba6) (w 0x28412343738042 0x2e605c889c8f7b 0x79a081c103111d 0x6ec0a047bf9352))) (q (q (w 0x11323e2c4a70946 0x263c1d787c781f2 0x114a3f8ca2d0962 0x106e20d87f58766) (w 0x8121b9c37315c9 0x2841fe48018526 0x81a405c3cb100f 0x254c4a0848f1422)) (q (w 0xd408080ca902f 0x16c43f8481f8816 0x205a3f8c64909ce 0x4ac23881ed0796) (w 0xeac4cd844c9053 0x28440585b507fe 0x23c444488410c92 0xf2c3e08823113a))))) (q (q (q (q (w 0x94c13085d70f83 0x25544148841849e 0x76c0bd48298352 0x1f0402780350d8a) (w 0x1f063f58821115e 0x2f42ca81df112d 0x11341d08357044a 0xc2456e8a3901f2)) (q (w 0x10b402d842b065e 0x17ec1ef85d7085e 0xa6403b87c10f16 0x7b41e58a15040e) (w 0x21043038557156a 0x20543f2891483bf 0x175c1ab822511d7 0x147c29080190f82))) (q (q (w 0x1b34399848b091e 0x2ad4095847103be 0x255430385591082 0x23c43f888e28033) (w 0xf2c2fd8823113a 0x2c1c4e388e083bf 0x181c2ac801903be 0x255441486ad0ef6)) (q (w 0x77c45740198352 0x23644aa84d709b6 0x10dc00c84d30ba6 0x239413887948033) (w 0x23cc47b82250bae 0x23da0d4c955113e 0x10dc0d443578ba6 0xdcc010801911b6)))) (q (q (q (w 0x2440a74019869a 0x195c1ff86a7011a 0x1cf44ef84b70662 0x1564303877d0dae) (w 0x1f443cb81ed0796 0x21620a7c24f08e2 0x175c0a78855044a 0x216a0a7c43710b6)) (q (w 0x214c0a784d30ba6 0xd341b980210032 0x64c35d868c8033 0x285410281a300f2) (w 0x7b42eb824f05c6 0xa3c553885b0526 0x1e0c36586e30cda 0xa4c305877d0ef6))) (q (q (w 0x10dc156884b057e 0x21743fc879910ae 0x53e00c81ed069a 0x1afc215819b03b5) (w 0x14bc33e817b0bfa 0x200c3ec80350bc2 0x9c419a81031132 0x264584881b09f6)) (q (w 0x1ab43bd860b0c0e 0x17ec2eb824f102e 0x4ac0f683cb0ba6 0x2e423784ad12aa) (w 0x1aa4445409992aa 0x177404c88f7113e 0x89438f409992aa 0x255405c89550e0a)))))))) (q (q (q (q (q (q (q (w 0x239411288f28173 0x26604c80b911ee 0xd5c08185d303bd 0x26426984d709b6) (w 0x263204cc43712aa 0xb8c50a877902d6 0x19b415f8293154e 0x93c44a86cb0dae)) (q (w 0x175c156877d0f06 0x236446a8437016e 0x26446d88130f66 0xdcc0108019029e) (w 0x25b200cc48d069a 0xafc30488cb0ab2 0x23449a409991a2 0xb0c11a80b78866))) (q (q (w 0x224c138887f156a 0x205c36a877b0132 0x4ac46883cb08e2 0x134c12781ed10a2) (w 0x1a0c23685108133 0x10540c785570a5e 0xc1c14786091196 0xa4c4aa86c70d02)) (q (w 0xab444982bf0ebe 0x174c04c88c90bc2 0x203c3d788d10bae 0x21a446681ed10a2) (w 0xdcc00c88cf118a 0x137c44b40198042 0x177443c4021912a 0x177441d40218042)))) (q (q (q (w 0xa0441c882f09be 0x174c2eb83350042 0x1fac41087668043 0x2e609389148133) (w 0x40e2e984ef11e9 0x13220a7c6e70f05 0x14ec2ff41a98aba 0x11d426e84a483bf)) (q (w 0x1c001803086af 0x12de047882a86e7 0x285205fc0bf0409 0x226a14cc299024e) (w 0x17ee44a85dd89de 0x1aee02e806102f5 0x1b9e341872d0915 0x1c1645082bd1119))) (q (q (w 0x8d4305808d12ed 0x66238fc6d50ef6 0x11dc25247958236 0x1ebe2ac88c88f33) (w 0x20343d687df0ecd 0x1f0639f867a8f67 0xf6a3f8c32507b5 0xcac25547f98656)) (q (w 0x1f6457887ce901f 0x175c13885fa9027 0x9c41e245fb8ba6 0x1f643eb87db0fc6) (w 0x208e27786589037 0x11523fac4210fe9 0x123a414c7730e52 0x2112420c46f09ae))))) (q (q (q (q (w 0x98444688f90d46 0x1f24000485b84a6 0x61ba8707008a 0x107449f89850ed1) (w 0x1c1e1e583de86eb 0x1dbc36587b70131 0x2660f6841d127e 0x1f5a010c7870041)) (q (w 0x10dc58287670bf6 0x115c03187668bf7 0x17ec20580c11036 0x24fc3b987290042) (w 0x8143c3841d086e 0xb0c0f6829b0f6e 0x24fa010c099057e 0x1b443ba8099883a))) (q (q (w 0x8600c83750042 0x1292060c475045d 0x24522fdc3dd0b6e 0x843d947c9870e) (w 0x175c572402195f2 0x23e2010c021049e 0x1b2c3c388dd0206 0x217c56a893f0ede)) (q (w 0x64010885f10b6 0x1c00286e88033 0xb92010c7fd0006 0x1ba614b81038202) (w 0x24523fec38903cd 0x17b4229829d0706 0xafc37443838be2 0x2460f780909037)))) (q (q (q (w 0xa3a3acc5290eb1 0x216e14e85ef0342 0x263a00cc0190919 0xd41ae48af89c2) (w 0x249e1498aa691c7 0x14b42514957857e 0x191c15f889a92db 0x7924bbc9790c86)) (q (w 0x106c48a4985873e 0x19b44ab889a9337 0x190c32389770f06 0x2b924cfc01915ca) (w 0x1be24bbc01912ee 0x1eec44d829304ba 0x1df436581ed0fd2 0x191c321899f12ee))) (q (q (w 0x23ca4bbcae50032 0x25dc57280190c9a 0x8144ab8672933f 0x1df43c186cb0cda) (w 0xafc149825d0c16 0x1f0c21b899f113e 0x19ce0f689770fda 0x1d9a06fc0a101bd)) (q (w 0x25de3d188030fb2 0x216237cc2510df1 0x64572885d0c86 0x20743b346738ce6) (w 0x17ea4cfc7e90f76 0x1dc09284190a36 0x2716326899e8bf7 0xdd200cc01915ca)))))) (q (q (q (q (q (w 0xafc4bb4a118586 0xf1c1ef437586ea 0x13bc44a4a9380ee 0x2af61e58ade954f) (w 0x66339801906e9 0x1b521bac9d70409 0x643d94673933a 0x2b1e36582048033)) (q (w 0xf82565c3cb07b5 0x641a64acf8b6e 0xcac38084a695ab 0xecc48a470189ea) (w 0x20a6414893e95bb 0x40a060c4e10181 0xe2c1974103857e 0x5344c6493f8616))) (q (q (w 0x98c08082e895c3 0x2be626f84a495df 0x245257dc29d0bdd 0x2b542464b01863a) (w 0x2c0e131881a95ab 0x22ba584c4e50bb1 0xe1448a48af88ea 0x2c2e239871a870b)) (q (w 0x1e2a0efc5e103bd 0x4ac4084b0d884a 0x4ac0bb4b0f8d76 0x2c4601280290fc6) (w 0x8d2589c7330cf5 0x1f943b34a7594ea 0x1ffc3b34b15902a 0x22a58bc7d70f3e)))) (q (q (q (w 0x2c66233846b0742 0x2c6e1b18309065d 0x1f0c41287ed0ecd 0xace0de82b2963b) (w 0xe442e983670115 0xf8c23584670742 0x24521b3c645084a 0x105a58fc7e31022)) (q (w 0x1c5a590c7690de6 0x2bc2591c0cb0d42 0x67c0c94b258c9e 0x2ca621d88b6964f) (w 0x11aa518c32d1461 0x1c244204b2b8b1a 0xf02597c207165b 0x132a598c3ff0756))) (q (q (w 0x1c0174b338aba 0x3b44c94b35800a 0x208a4c9c3dd07be 0x9cc0c448238c9a) (w 0x19045504b3782aa 0x2cee31d8af09673 0x17b418d84191595 0x91259ec99d0912)) (q (w 0x14a42f74b3f84da 0x6a25a0c5bf054a 0x2c4c24441a988fa 0xc7e1be831e9627) (w 0xd9e07280e906cd 0xbe41bec0f500cd 0x1341ca846308d6 0x17f430081bd06ce))))) (q (q (q (q (w 0x16ac10142f9884a 0x4ac39886cb0916 0xd9e2df82a104ba 0x1b525a1c13d0949) (w 0xc241a74b458e36 0x2d26084846a968f 0xfcc5a5c71b0e1d 0x12940768264969b)) (q (w 0x132132c5ff0bfa 0xd3a157c2af0562 0x8e25a7c311073e 0x1b740bc80cb05ba) (w 0x1c4c38b822b0d42 0xccc26c803513b6 0xb760a6808f0b96 0xfcc350ca0f0975))) (q (q (w 0x170448643f38b96 0x283e043821a921b 0x14dc0264b5184fa 0x4b45194b538a72) (w 0x26de2e589b69467 0x17625aac0f5021d 0x3c40874b5789fe 0x247a5acc0e101ba)) (q (w 0x443b34b5b8b9e 0x175a008c7910f12 0x27c08747898506 0x2d764ce86348f23) (w 0x248a5afc64f132d 0xb041194b618886 0x2d963198a3c96c7 0x24da5b3c5b30c35)))) (q (q (q (w 0xbcc2334b698502 0x2db636e823696d7 0x176a5b7c46f14c5 0x8da5b8c64d09f6) (w 0xa124e9c0c913a6 0x13b42ec4b7389fa 0x2dde07880b296eb 0x26be12882bd135d)) (q (w 0x2de6150862905c5 0x2345244b7b82d6 0x2df627484ca9493 0xa7c10181a305c5) (w 0xa7c093820296ff 0xa7e3218224824f 0x1f2a5c0c41908c5 0x1f2e2e786d70e06))) (q (q (w 0x2e0e31f82c90c39 0x17bc5c2c99d0dd9 0x2e260e78160970f 0x2cda5c5c5c515a9) (w 0xf244e74b3789da 0x177c318861e939f 0x115450d8a3e971b 0x2e3e21d83f09437)) (q (w 0x2e3a5c8c0f10609 0x2a41264b8f8792 0xa4c0f687569727 0x2e5e32285d2972b) (w 0x1872318c6310c39 0x13f42ed4b998ad6 0x2e761d081e69737 0x27aa094c1291229))))))) (q (q (q (q (q (q (w 0x10e422949eb8c66 0x1640168766973f 0x9ec0a140238046 0x662016c21b043e) (w 0xe2c1bb4059835a 0x2e8e21d86069743 0x14ea5d2c399065d 0x4448c453b8022)) (q (w 0x136008804c9233 0x1922499c0111265 0x4405e46498022 0x26ce00889b2817b) (w 0xbea551c0111545 0x442a742fb8022 0x10ae008842a8a9f 0xca3f0c0110fc1))) (q (q (w 0x4456440338022 0xc600880309593 0x142017c011005d 0x4456940518022) (w 0xdce008837295a7 0x264a17cc01105f1 0x4413249938022 0xab600882ac84cb)) (q (w 0x2d4a0efc01103bd 0x4459a4b538022 0x4600882ae966b 0xabe45c85cd15c1) (w 0x8d40a6808f1075 0x2e9e15785cf0466 0x725d4c05b0855 0x2d3c1b54bab81d2)))) (q (q (q (w 0x9441194b4f86de 0x170c5b74bad83d6 0x2ab25b7c1eb0b9e 0x1d342954baf80e6) (w 0x3e40554045808a 0x187a3a6ca2d0962 0x2ece2248bb1859a 0x27723acc5bf0eb1)) (q (w 0x87a4eec5bf0a4e 0x16cc2da83e10942 0x18025dac6010c06 0xac62f0853b0562) (w 0x14ee1cd80ed0099 0xda0cec4090339 0x1325dbc27b04fa 0x3a41cc8bb9837a))) (q (q (w 0x87410c84a5094e 0x2ee25ddc1f308f6 0x2ee610e821901d2 0x91a5dec5c50c11) (w 0x2e625c4c2491712 0x9cc2ea4b998bc6 0xadc3af4bbf89fa 0xdba15bc4db0256)) (q (w 0xf725a3c36d168e 0x1c42de4bc1810e 0x2bb44bd4bc380e6 0x7b4531497b8792) (w 0x1c6c36a891e95db 0x2f1e1868ba4978b 0xcba3abc2530ead 0x10dc3034bc9861a))))) (q (q (q (q (w 0x122a5e5c5c50ab2 0xc4c1a74bcd8a3a 0xc4e189803a869f 0x247a481c4e31205) (w 0xa8c171491f8582 0x2f3e092817685c7 0x187a5e8c4df0ba9 0x2bcc1254bd38592)) (q (w 0x9d42ec424b848e 0x1f5619287d495e7 0x2f561e4843b136d 0x1c425ebc52f0bf9) (w 0x1df45ecc62b086e 0x2cfe0f88b3e97b7 0x54632b86a702a1 0x195e3548af10155))) (q (q (w 0x5da353c1ed0d79 0xcba259c2370966 0x2f761f183dd079a 0x273a364c5610d91) (w 0xa8c2f74bdf880e 0x2f8e0f5823697c3 0x50a4f1c2bd13c5 0x19343444143822a)) (q (w 0x1a5c1838bd897cb 0x2fa65b6874297cf 0x2eb208ec11d0291 0xa6c2f74beb8582) (w 0x189c5084bed8b82 0x21c13c821c9423 0x2fc6277894c97df 0xdda5f9c1ef046d)))) (q (q (q (w 0x98c0bd4bf5862a 0xf2c2de4bf7806a 0x285e1288a1697f3 0xf125fdc1ef1615) (w 0x141b94bfd84ea 0x197602d865c86e7 0xc00380050fc1 0x1cbe39787e180b6)) (q (w 0x2f1a02cc11500b1 0x7243ca4115892e 0x125e23c86908393 0x562348c5c30ebd) (w 0x18a451f41598902 0x1e562e38b8e8ebf 0x296a5c7c5591779 0x135c3ac4a5b8b7e))) (q (q (w 0x27a623989e88eb3 0x2b3256bc5cf15ad 0x18ac4ab4acd875e 0x28ce2e18a3292af) (w 0x49a2a0c5411461 0x9745ca412784ba 0x29762e78a5c9463 0x23aa5b1c5c916c5)) (q (w 0x16fc55d48eb8f6a 0x4862dc81209577 0x1ba2186c30d0fa9 0x18b440d46e98c5a) (w 0x40e31581028fab 0x247a40dc62b1605 0x181400c491f8b8e 0xb7612b82dc8033)))))) (q (q (q (q (w 0x2ea00bc0170251 0x170c40b40bb8b9e 0x205e0fc893a8253 0x28ca49dc5c513d1) (w 0x95452e45218a42 0x28ce2818aba93d3 0x247a090c5b50241 0x7f400c491f84b2)) (q (w 0xb7620482dc8033 0xdca4aac5c312a9 0x2a41fe437380b6 0xdce0e8837294bb) (w 0x1d9a55dc0f702c9 0x74c2bc4b038f86 0x2ef62b9861c972b 0x111c5e3c5710c35))) (q (q (w 0x30061678bbc97ff 0x2cd602d80031669 0x300e12c82bd0dd1 0x30164318861105a) (w 0x16c30f8abb0c35 0x302607b82d2980f 0x302e128825d1091 0x21824f3c9e71091)) (q (w 0x9c41224c0d83de 0x30461d5865c981f 0x304e38d877b0c19 0x118a60ac15d0995) (w 0xe743fe4c178116 0x16c0c38036873b 0x30661878376830f 0x8260dc0a500a1)))) (q (q (q (w 0x21ba010c2d1059e 0x13842654c1d8ab2 0x308626e84ca983f 0x2b2611c0e300cd) (w 0x4cc5684c258016 0x30a6053824c984f 0x2e6a60cc3a51831 0x12ea5cdc27f0c9a)) (q (w 0x21c2615c14d09b2 0x6ec0264c2d9736 0x128c25389ad0736 0x30be02d832b0ff2) (w 0xac602d82b10bf9 0x145c28781cd0331 0xc00380229863 0x10144db400780b6))) (q (q (w 0x9b403687629867 0x30d60fc80091292 0x16c21184270099 0x1d963b28840986f) (w 0x132a61cc06d0155 0x16c12484cd1576 0x30ee07682b89577 0x192c4e34c3d8372)) (w 0x31061e980aa987f 0x3cc200836508d1 0x186c0e982d31812 0x604c43f1542))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,477423346976653316),(1,927837191354343568),(2,927837191689978000),(3,113261375930526),(7,1008912980031717472),(8,1139522868595826832),(9,188421),(11,3726584599003481112582),(12,67706044580958579404472373),(13,13423149193),(14,810733705035423890),(15,1026919682631073957),(16,9408767324130752495668),(17,13020446866),(22,616563055272628431878146506900),(23,106663500767378),(24,106663836401810),(25,109414427410578),(27,92369178460297),(28,109961364504713),(29,1035941177416278210),(32,1153058409375244441),(33,13134604255219493412869),(34,32947139744644018567512068),(38,112161730035856),(39,27179220998),(40,106663500832914),(44,11678343333),(45,145),(50,1071984270166769859),(51,864779649745649816),(52,1080961229026328744),(53,1067476271016558792),(60,18522243093),(69,1080978823360118984),(72,11437553347727542640662),(73,152837887819799),(74,3137917),(75,152837888065559),(76,1711438235534368821),(85,819742003801809042),(86,963857191877664914),(87,963870386017198226),(88,963870386419859607),(89,963870386419851410),(91,14429184023),(92,22971546112217694292983812),(93,124826313813702167495163959),(94,1139543212781961360),(95,97020576938945859411132436),(96,129757876101321),(109,16712007737),(111,9187446923243293974664),(129,96718751479049958212435993),(133,1080969475564880040),(134,1008894837821505688),(135,1008911880453079196),(136,1008911880453062808),(138,130307363242181),(142,819753550150434983),(144,8781708638261567971491),(147,93091568047714663261380649),(148,8458284770975044420168262655295524),(151,1315106069726691365),(160,810742502202319010),(161,1026915284517453989),(162,1026919682362613922),(163,1026919682631049378),(164,819750800968704162),(167,3137851),(168,459396851423035396),(169,1121523314097201315),(172,1071983718196175011),(175,1035927981531660455),(176,1035923583082487970),(177,1035927981128999074),(178,1076469725167599760),(179,1035927981531652258),(184,14020102025498824810556),(191,3383639),(195,101716705083529),(197,70126220762173494508462216),(200,15680214403342947164201),(206,2231322579063310946032724212260889),(212,1085496718383702214),(216,9224444022773874507949),(228,11544125607),(236,167129056116776),(237,167130062790700),(239,9445872505650249171088),(240,11400619326086784368690),(241,864788446912544936),(242,1080987069898670284),(243,1008921229322191048),(256,11363464596172608667668),(260,1153058409979633848),(261,14130782489941082210396),(274,140754200436967),(275,140754200363065),(276,17181909049),(277,3481897),(278,140754200436965),(279,1062977070778040521),(280,2629943),(293,69520245219352135603650710),(306,5192923331761277665027732413186192),(311,1008921229187940551),(323,2804193356520991358980),(324,14093889002891899494455),(325,140754200355045),(326,9187564045975294853284),(332,11363716797751741489193),(335,139104932995303),(341,1148557009912471767),(342,1153060608599924880),(343,767592345487157418819263586345),(344,9445872513899741020341),(345,1067458677488124060),(346,138551351550132),(347,287234733838021514553662545961),(362,139650863194294),(363,14429970591),(366,255041945254959781412753186841),(367,136905372795073),(369,792320315380849830560816037933),(374,9187564045975294607524),(375,9482495752530923241638),(380,5192923331761757316400244105347216),(381,1139534415615328400),(387,3383679),(390,76171551088753261007118531),(393,1035952722691031239),(399,178125917454405),(407,1026932878649893058),(410,1153058406085951512),(411,179227241136199),(420,963883583378350274),(421,1035945575865450695),(422,2080894),(423,1035952723227951303),(424,819753549076562071),(427,1085497268072390820),(435,1042383295995118298438981558313),(441,131405465313438),(442,115154464233165297031725076),(446,1004408280825692312),(449,4237620726563626599238862362250502923456921604),(450,3431405170274594766852),(462,123159329726664),(474,184724396580940),(480,1035941177416278213),(481,1148554810352296158),(482,136904567234744),(499,828761847507370120),(500,140754199945369),(501,6287839159696487450271156013514790),(505,2109625644049796111800783270625302),(521,170160791926438952717994361940140217565234),(525,106390194929471083827011657),(533,139103053381776),(552,945824880326262678114427183193),(582,1474612),(585,2596457949339478399314549094629412),(587,125907638993091),(600,127008023060630),(601,19608222447092197873896612441937330184),(603,6198790603742216781847),(656,13134563722822712467501),(669,1067474620406661264),(672,1085494519159079117),(676,136904298733751),(678,1135039063399416036),(679,1085497817693388944),(716,1076477972109123778),(727,15938518368219334066226),(750,1121524415689392192),(765,8560320634445524934677),(792,9408979025752724717758),(794,14020102025498824769601),(804,1139548160853024912),(809,26105397252),(810,9408924972660920434854),(811,9445854468159982198930),(812,1153058409375342775),(813,26642268164),(814,113262516822174),(815,26910703620),(816,1805985234970345476),(817,27447656454),(818,8523224525002509672598),(819,8892375605650315206863),(820,3449129),(821,1121500773102297238),(822,3547457),(823,14056995514745889734721),(824,1747438439814529028),(825,3121463),(826,1783467236833492996),(827,3137857),(828,1823999633479827460),(829,15643370463039981240370),(830,26105479174),(831,3252551),(832,3383611),(833,15237542093418371104818),(834,15532689998597723930674),(835,886400735498763035597200875593),(836,1153058409375342745),(837,15385116046008047558706),(839,3481929),(840,1387164214929825833),(841,3252503),(845,3449113),(847,3514649),(848,103669742931986839857840166),(849,140754199961753),(851,15790944415629657653301),(852,140754200043703),(855,3547433),(856,3137889),(857,16712007809),(858,1153058409173942441),(859,140204444549345),(861,10920940896786378424337),(862,15790944415629657653298),(864,3121495),(868,9408924972110828871846),(869,3449141),(872,3547445),(873,2924855),(875,3449143),(878,3547447),(879,9408924972660920434886),(880,108504929485404421688164360),(881,3416379),(883,2393611567964845825529315489890340),(884,96718677692073663508447257),(888,115759369887351677789863968),(889,3383643),(891,139104932602039),(892,51177630758183625724339971254151856132),(895,3449161),(896,1121522214786859156),(897,3449175),(898,1144019870683217983),(899,14430011540),(900,2924853),(902,2596462901704283044201534316920894),(904,14093889002891697987639),(906,3514711),(908,3416411),(909,15385116046008047517746),(911,69124217018853917312230952951702020146),(912,1144020968852832382),(916,3514721),(917,13208440772759499882534),(919,71939646596776409353797790),(920,3449189),(921,3481957),(924,1035937876733141093),(926,3449191),(927,3481959),(930,1080989268317634665),(931,3416427),(932,3481963),(934,8523364146486831153298),(936,14093884498193632993367),(937,72846340961481333518287016),(938,1720444884563533889),(939,267426182052009765186558115881),(940,13134644787066249257001),(941,98967523492005),(942,762606126775098143437941522473),(943,14020097521897586565173),(944,136904701452472),(945,68915560935102388437794964),(946,19275915564526235909572317050250231816),(947,1073790980),(949,15385161086953331720252),(950,1026921882258309267),(955,828761847977156744),(956,9187505471133934075928),(963,11363757354887600840745),(964,140754199847065),(965,14765711508),(966,136904768397481),(967,93696104730989123407880214),(968,67707778863150578502148247),(969,693273021061307823869334331412),(970,1540300897455366166),(972,1062978720246833316),(974,9187311813598091051032),(976,8486367000222912290855),(979,140754200338633),(981,108203546810446375008264233),(983,8634085102639039438944),(985,1835104),(987,11363716797751741530117),(990,7932955736791659724953),(991,70126147164370926223081672),(992,13245293733457739530290),(994,70126147164355531113824418),(995,1144037465621381271),(996,4021809067024357310468),(997,69955451066140863850641742610173452310),(998,6490987639850473942446951000186940),(1002,96718751605168340300398617),(1008,8781690634858308944030),(1016,125908847050947),(1018,871548477895258300936769609801),(1020,125908847050953),(1022,1008921229322182856),(1024,93091568047716312730189844),(1027,999917328870596761),(1029,122060220588185),(1031,1062977070777835684),(1033,1153058398099668999),(1035,968378385838825619),(1037,96718751605168340300275737),(1039,693275741144456008227447054358),(1041,1121528813735911607),(1044,316950432568012046783952101408),(1056,107598678054253388684927012),(1069,940929335256658253912450940973),(1111,1071983720276877513),(1137,812120101089475198925517692953),(1141,126450682921004),(1150,6789217068525546659988),(1151,13134568225872584024105),(1152,125908175839380),(1153,8523427210626583683241),(1154,968389381894627481),(1155,3121509),(1156,26306805766),(1157,1040453574143393993),(1158,14020102025498287677493),(1159,1720445434923434039),(1160,3383607),(1161,30528181089079712802717700),(1162,342297762009759748),(1163,1769956437951381508),(1164,619041959399944839959990730896),(1165,1148547113099608242),(1166,767558491468922935149192429609),(1167,93696436884977388666372121),(1168,2941239),(1169,1148557009375445199),(1170,1126025815018324131),(1171,96718788372538105765732377),(1172,160632553102235095847389141173240481480712),(1173,14093884482798926438455),(1174,14020097521898660306997),(1175,9408965514404086792414),(1176,1387177408465379364),(1177,72846340952480179496910992),(1178,14899929238),(1179,140204444491960),(1180,1085495069048692899),(1181,13208440772759567261766),(1182,3383655),(1183,125357950304453),(1184,3416373),(1185,136905372795105),(1186,136905372786913),(1187,136904768757953),(1188,1121496924677259414),(1189,136904768413877),(1190,1121528813937238197),(1191,14430027926),(1192,26575241222),(1193,3416421),(1194,316951037805716631489700339753),(1195,11806488217657465544729),(1196,118211594076231),(1197,1013428127752511638),(1198,3137879),(1199,108203214755541699464314918),(1200,140204444549313),(1201,139104932995304),(1202,1121527164602982598),(1203,139104932602040),(1204,140754199961769),(1205,1044962122512498852),(1206,8892389116999154548932),(1207,136902688022697),(1208,1148541614467727510),(1209,140202833797270),(1210,2941257),(1211,1572928),(1212,14093889002893308862526),(1213,316951037805784187684610621490),(1214,2548021),(1215,128452722234086737939316774),(1216,136904701288617),(1217,140204444623080),(1218,1080987069898653895),(1219,17181909097),(1220,1153058409375342773),(1221,1148554809747972277),(1222,11437512784544570728486),(1223,8781695141208057897161),(1224,137454121558163),(1225,8449554645596115206288),(1226,136904701681848),(1227,140754200043701),(1228,16711614569),(1229,58488628203154346446662236952544198660),(1230,3416445),(1231,240),(1232,140204444229813),(1233,1040435979809480854),(1234,1148554809680863401),(1235,140754199961781),(1236,1044961022799651021),(1237,9445881521098727342287),(1238,14094467229),(1239,11806492703664235782176),(1240,136904768397465),(1241,9445872513900143411344),(1242,140754200043689),(1243,103366958029716727928602697),(1244,9445881521098727284943),(1245,138003609215126),(1246,77380144830929271837483184),(1247,1135030265494208708),(1248,287231711265173032650240614425),(1249,14020102025498220863548),(1250,17249018049),(1251,140754200436937),(1252,13135203309295204466693),(1253,128658296316003),(1254,1720445434923245630),(1255,12618104424505583263766),(1256,14093889002891899494462),(1257,19607897928538539447156311339269521416),(1258,8781695141208057634985),(1259,3121461),(1260,7261731581168902147839053431373894),(1261,103366367679854926216224793),(1262,107599010100150317097787465),(1263,13208440772759567261734),(1264,1121499673590669476),(1265,11437512786193838170134),(1266,11437512786193838170150),(1267,762639979686937866331388051510),(1268,11437373172956055117849),(1269,1148557009039925468),(1270,1148557009375559900),(1271,14093889002893308862529),(1272,1044962120432017571),(1273,8781690634857772146851),(1274,14020102025498824900705),(1275,1153058409375244457),(1276,75264192600692998406480008),(1277,93094261502034655320621092),(1278,103366625961301253300871193),(1279,8191322758108935610527),(1280,2810167),(1281,3137895),(1282,3137847),(1283,115759000938956105846243366),(1284,886400735498763035597200613417),(1285,871548476862227120910640881689),(1286,9187518998432739565704),(1287,846777897163571353),(1288,4686036009553343471669),(1289,1153061709118554175),(1290,11363716799950966136868),(1291,93091568047718511887687716),(1292,636377956280511531664539386039),(1293,2596457943597154687254136420212768),(1294,2596457949339663019897467078934560),(1295,14093889002893308837953),(1296,21270183520991728310888555864236900393),(1297,2892119),(1298,596758434119163686108693807280),(1299,103670111835338168452448288),(1300,21269615559050744105013479224715436057),(1301,591806673925196236353848246467),(1302,127008492937417),(1303,115759370031484460199510048),(1304,3984960646212582023209),(1305,107602884010984687216140356),(1306,289704266022895523335074406425),(1307,2576098778990725929654556517875737),(1308,14899929286),(1309,9335174021314206367904),(1310,1153061709319880926),(1311,14020102025497213935669),(1312,9187550532427633672358),(1313,13245338775502669594718),(1314,2231322579063310946033274303692870),(1315,1126024165750923445),(1316,127245013962608825571139634),(1317,2596462903820678009780533243322390),(1318,136905372770488),(1319,136905372475573),(1320,136905372786881),(1321,140204444229816),(1322,3137817),(1323,9445881521098995851486),(1324,70126147164355531449475221),(1325,14020102025498220863580),(1326,999917328870596767),(1327,1148557009912447198),(1328,18278994567686642384343756923239546921),(1329,2393611564942162283058425892487218),(1330,1153058409979224233),(1331,1026943868732211293),(1332,1753174),(1333,9445881521097653280927),(1334,11437512786193770946598),(1335,14020088499305169035317),(1336,2617376772),(1337,1053947874310438973),(1338,767558489956262898957153337348),(1339,112712828297396),(1340,871548476862227120910573502489),(1341,46527523607450067371303857415751122964),(1342,819738699427684393),(1343,1080994218402152605),(1344,819747501359243321),(1345,1144040763551572070),(1346,139652339515511),(1347,115459500142646900101660766),(1348,115459500142646900101660782),(1349,8523251547150365376681),(1350,999917328870744259),(1351,115457138711701986873237598),(1352,93697912764109926076661782),(1353,13154017301),(1354,1044945623596015687),(1355,1153058407294894249),(1356,103366625961301251488899097),(1357,93092785762510957781098546),(1358,232759326963731764562383650841),(1359,12618144968447101689926),(1360,9445881521098324631742),(1361,1085497818096042128),(1362,127243722429311588778786852),(1363,9187564044323543351360),(1364,136904567095465),(1365,103669742715787666243502102),(1366,1004420374849577106),(1367,137454725652658),(1368,1126024165750907043),(1369,1126029113553232035),(1370,1720445434923302967),(1371,1080992568731213933),(1372,107598678076774687773073476),(1373,574474002033287802400930152614),(1374,139653010841695),(1375,105565331120191),(1376,115460902140262185182421086),(1377,1053965466496483421),(1378,871548476862227120910104010777),(1379,127243722429311588778786836),(1380,968389381626019986),(1381,14765711556),(1382,9224430507026988785826),(1383,124809335308436),(1384,8818561578617231671459),(1385,72846230258475251543539856),(1386,76775054497614274967289972),(1387,103366625961301252495564825),(1388,869295895300423837),(1389,1044957722989633672),(1390,29319439826981661561634820),(1391,139653010866271),(1392,93696104915640006732079145),(1393,2031632),(1394,248),(1395,963869282814124084),(1396,1008923976355536948),(1397,126034870648900675319775282),(1398,2393611564942162283058425892487221),(1399,792320314347832162432544219161),(1400,140754200043673),(1401,136904768413849),(1402,1153058409375260825),(1403,15385116046008047517749),(1404,9187541525228378931364),(1405,14020102025498824900653),(1406,1026943874704900191),(1407,136354475982943),(1408,30528070480676712874033156),(1409,138546786729990),(1410,12987084341976450662417),(1411,140754200355017),(1412,136905372786872),(1413,126034870648902874477248562),(1414,139103322169492),(1415,89468922835185321613008913),(1416,89468922835185321613008903),(1417,2393611567964845825529315490037810),(1418,15435874308),(1419,1490998),(1420,77380107905922523895234720),(1421,1049464071194730693),(1422,2064508),(1423,1026875695722496004),(1424,1715923141249351754),(1425,103668635911130597608833032),(1426,136904298733721),(1427,163834346430501),(1428,1026938371308290143),(1429,77380144853461015077814432),(1430,93393799673781495882129444),(1431,19275895277154898020013187692803424276),(1432,69521462844087434034585750),(1433,8892389116999288766630),(1434,113261375897751),(1435,9187518980837935972488),(1436,9408965501208202059966),(1437,140204444229785),(1438,69293230350460547000931549943555727458),(1439,1121500773102297254),(1440,14020102025497817817133),(1441,8707908163813707784361),(1442,11474406302381622575154),(1443,70126184003807081819349128),(1444,9445746396615687774361),(1445,12654997923099033878578),(1446,2393611564941940917623192165957654),(1447,70126184003808730751205512),(1448,1121499673456427161),(1449,1067482319672279184),(1450,1008928924963709084),(1451,136902688047273),(1452,67706930276891641863372936),(1453,93694961032856553415655449),(1454,15385161086953331589185),(1455,136904298733749),(1456,1148557009375469775),(1457,93696436785893249061896230),(1458,1148557009174143198),(1459,1153061708313116883),(1460,1148554809278210201),(1461,77379554490089512988303545),(1462,130870573657116822674391062),(1463,2089338281477061480241107248275509),(1464,1121528811856863416),(1465,616566985941798689501686956184),(1466,136904701313193),(1467,963870386621178002),(1468,792320013149394926903522402352),(1469,53171696006920955831858426019924205605),(1470,8892402627248079052966),(1471,53175367130502270934825016333873594413),(1472,1153045214564843613),(1473,9408965510005838586039),(1474,3121473),(1475,11843386224801097809980),(1476,69520023853916902279889046),(1477,628941246444456140532643430503),(1478,1148557009375445182),(1479,14093889002892570714174),(1480,77378373754333815150731415),(1481,7932955736241568268447),(1482,8855513644349823500479),(1483,139104932921569),(1484,1153061708111863998),(1485,136905372475561),(1486,1008928926104912072),(1487,871548477969045276132096270416),(1488,113263322374338),(1489,14093889002893308969047),(1490,1067478469435760834),(1491,6288116494233228545185136960225321),(1492,16980353196),(1493,851279295821291666),(1494,93696104744503220824875046),(1495,1004420378809008279),(1496,9445881521098123124895),(1497,9445881521097653362847),(1498,77380587539282837779161236),(1499,1121498024188706953),(1500,71636381912510701283606672),(1501,70126146975196099353272464),(1502,9445881521098995515567),(1503,1153058409979240617),(1504,120960373399705),(1505,137454121312403),(1506,19608465940004077581156766140342878233),(1507,9445881521098995777743),(1508,1026945523302072517),(1509,14093889002892570714209),(1510,881451091183180280332014075940),(1511,89466598545432033404174344),(1512,1153058409308528824),(1513,9445881521098123124919),(1514,12618144960200764481609),(1515,9445872513900143796444),(1516,1720444883153985591),(1517,1891581668994064439),(1518,1026941675011375252),(1519,12618104424505515646998),(1520,114852675792886373586313261),(1521,93696104703966975753502742),(1522,1121528813937238169),(1523,1265581320789565495),(1524,108505445994246182942326806),(1525,93696437024588977114882086),(1526,1711438235534458933),(1527,815249400431673497),(1528,1121528813735911605),(1529,11437512781245968597014),(1530,116012302827723),(1531,732891938021772498227228344345),(1532,137454121836722),(1533,126034870648902874477248567),(1534,1121522214787014809),(1535,9445881521098995720399),(1536,9445881521098995458223),(1537,11806479210458210820121),(1538,792339660297410452470301990964),(1539,9445881521098123174039),(1540,5192928283521324094551494101565622),(1541,819747495520706613),(1542,100067638149171),(1543,9187347847901326229670),(1544,1004412131129745566),(1545,2576158208575940987511085306724402),(1546,8781695141208057634991),(1547,633897843965326331745513603272),(1548,13691871431),(1549,968380583385489559),(1550,8633886944255435137076),(1551,8781690636508918784166),(1552,8892402627248280846502),(1553,864779649745617045),(1554,963877533245440151),(1555,72241767348671236229374115),(1556,7932955736241568268435),(1557,886400735240481580472949202985),(1558,1121502422168313908),(1559,1044961022799659209),(1560,75566571647587285130903714),(1561,103366958043230825345597513),(1562,75264044810566526567760019),(1563,15101305004),(1564,819742003801809045),(1565,1135028615018684588),(1566,1135028615018684581),(1567,136905372737737),(1568,7933050311282644942999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1866953,get4 s1866953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1866953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119c23483930115 0x166c16082349887 0x11d40b14c458b42 0x5344634c4788f6) (w 0x16ac11b4c4990fe 0x173449e89111856 0x23d4160889a9897 0x129c1cc8bb8989b)) (q (w 0x313e02d813d1686 0x10ae02d842b0aa5 0x1d762d3859b0eb9 0xf725e6c4711799) (w 0x3940738a0f0b76 0x10d44db4c51810e 0xcfc32e4c538792 0x31562b086c90992))) (q (q (w 0x246262bc9cd11f5 0x16c026491980b6 0x59602d8164809b 0xda01cc05b0071) (w 0x16c499403780b6 0x192602d86489267 0x26ca05ec05b0179 0x16c55149b380b6)) (q (w 0xbee02d82fa9547 0xa2a7c05b0a9d 0x16c002400380b6 0x2b4e02d8ad2800b) (w 0x264a17cc05b05f1 0x16c132499380b6 0xab602d82ac84cb 0x2d4a0efc05b03bd)))) (q (q (q (w 0x16c0084b5380b6 0x2eee02d8bba8023 0x2eda5dcc05b1771 0x16c29d4bb780b6) (w 0x16fc2e0886a80b7 0x16ec044821e8a77 0x316e2bb861c98b3 0x3ec22182cb0009)) (q (w 0x31762d98b670c3a 0x12a20cbc1970009 0x16642664c5f8272 0x11bc0f045998996) (w 0x420f0c6910b86 0x18042fe8c618a8a 0x31961e58a6898c7 0x277a633c6470559))) (q (q (w 0x129a4efc5591486 0x1c243c341338266 0x24345bf87c89487 0x1b2c4ce866d147e) (w 0x18243be877b0f06 0x2dfe2e0825103d6 0x17fc2fe842d0021 0x266316809898d3)) (q (w 0x31a2635c4fb1305 0x118a630c9b318c2 0x17621bec46b06fa 0x31be27f8c6d84e6) (w 0x31c613a8273006d 0x722639c64d138d 0x16cc2db85190362 0x28fc0d287c88363))))) (q (q (q (q (w 0x1bbc3b78b79125a 0x12d45bf41a58c52 0x12d631482c10b92 0xa9e15482a70099) (w 0x1c82154c2cd0c39 0x10023e4c1f503e6 0x2ee42544b79867a 0x15dc59a4b7f827e)) (q (w 0x4e410e4c758aea 0x31e661b83dc98ef 0x1a263dc39f0691 0x11fc01740698366) (w 0x22c2324c7d8902 0xf6a63fc04901c6 0x5c2640c04d065a 0xa5c37486ed133a))) (q (q (w 0xd1c00180329907 0x18fc3104c85868a 0x153c2c9463f8ac2 0x163c0db81e2990f) (w 0x159459a41b78b2e 0x15b459a4c898ac6 0x14642456d8ade 0x3ec0e980048adf)) (q (w 0xdc420b4c8b875e 0x323e1a284d0991b 0x15ba33fc67f0ce9 0xb1e1a382c7058a) (w 0xb922b7c4751205 0xb445c949038542 0x31f4647802e9923 0x32441268c2918ea)))) (q (q (q (w 0x31f61a2803298eb 0x725bec56116f9 0x31fe61b83dd18fe 0xf6a647c44316c9) (w 0x26b400e4c918832 0x15a43184c9387be 0x7dc02846318bbe 0xc0ae8c2880a3)) (q (w 0xfe40ac4c9583f2 0x5660ae824d18ea 0x16e40fb8c7d09a1 0x111c64a815d02b2) (w 0x138461741598892 0x4ac2454c7588ea 0x7e40fb8022992f 0x168c2cd8c969933))) (q (q (w 0x11d427184ca992f 0x327604387069937 0x263a64fc13b0441 0x100a650c47d0ad6) (w 0x3242201c3d3014a 0x13cc0f14c918636 0x16542c781c10356 0xe441cb846a8357)) (q (w 0xff41d583129947 0xc4e2db847507fe 0x5da278c4f1045d 0x6a652c12b04ba) (w 0x144a653c0e11552 0x1b7a289c5150b62 0x119228ac5b109ca 0x173c45f44659846)))))) (q (q (q (q (q (w 0x172c44146df9112 0x173445c488990fa 0x2312444c8890b9e 0x172c5414ca98872) (w 0x23d4314889a9957 0x23d431388ca995b 0x235423988d2995f 0x171454149cb9396)) (q (w 0x238419988ac9507 0x23844ef88e89963 0x12042de4cb391ea 0x22f421c88ca996b) (w 0x32a445b4cb791ea 0x230421c88ce9953 0x9ec10c4cb991f6 0x32f631388cc9977))) (q (q (w 0x32fe46a855911a5 0x230a65eccbd11ed 0x24ea655ccab1506 0x22dc46988a70666) (w 0xd8c1fd4cc191aa 0xa9c133821886c7 0x330e624885084cf 0x225c43689271075)) (q (w 0x11cc25c4cc5918e 0x21a43138876998f 0x32f665e88f89993 0x332e16882cf0009) (w 0x220a666c5b50245 0x1442667c5c50b92 0x182a668c1d30396 0x280c3d54cb7996e)))) (q (q (q (w 0x234c46a8881171e 0x16fc5e64cd390a6 0x2ade55b88f2979b 0x123a66ac6771035) (w 0x16c46664cd78b86 0x336632885d6999b 0x21ce47b85c110e5 0x333c44685cd11cd)) (q (w 0x2254150886a99b7 0x337e398848899bb 0x3386024804b0571 0x22fa657ccaf11e5) (w 0x232a45fc8f90b8e 0x2392671c89b0c5a 0xd22672c8ed0ab2 0x335450f4ce78612))) (q (q (w 0x33a632686a899ab 0x33ae46d85c310e9 0x33aa60ecc1d10d9 0x33b656a8ceb8a76) (w 0x1832677c1f10439 0x15c1694cf18ab2 0x33d603e807499e7 0xabe43e82af109d)) (q (w 0x2e3a5b5c2f516d5 0x2f246184cf79406 0x23642df88f699f3 0x18a4313889291b3) (w 0x233c315889e99f7 0x19444d34cfb99f6 0x33fe31a889499fb 0x340614d829710c5))))) (q (q (q (q (w 0x99a681c26b19dd 0xbd4234426783e2 0x74c30d42f585e6 0x341e1348cee9a0b) (w 0x342607580ed043d 0x2b22656ccad11e5 0x226a685c1f303ea 0x343647a88cb0c56)) (q (w 0x23dc44e862d1199 0x13bc27d832e9a1f 0x344e60288689a23 0x227c43a89271085) (w 0x296c5394927919e 0x2252539ccff0be2 0xafc44c4d15857a 0x346615f889e9a2f))) (q (q (w 0x37268dc2bf1129 0x1db6070876d16ee 0x934122826b175d 0x7b4606426b8b76) (w 0x12140ca851696ef 0x53e0a7828e832b 0x1425d7ccbd15a9 0x14c2be405183f2)) (q (w 0x143c0e68516981b 0x3476036802e997b 0x347e44d82bd110d 0x348643d89b71105) (w 0x21f444882bd055d 0x34961998c2a9a47 0x20fc4438cb113b5 0x27f441d4cb1915a)))) (q (q (q (w 0x1a1c4524d279172 0xafc44b4d29918e 0x34b61d5803a9a57 0x182c68b85591a55) (w 0x215c40d883c9a2f 0x34be47688c91132 0x17c2698cc990b79 0x5345364d339a02)) (q (w 0x34d62dd8d0a94db 0x18d269bc3311275 0x338c479466f8cde 0x225c15e88829a73) (w 0x16f408c87629a77 0x34f60f8826d19de 0x2cb60958b2d0d21 0x215444b869110d9))) (q (q (w 0x10244e94d3f91a6 0x53401a8253011e 0x22cc43b888d108a 0x350666d88e710be) (w 0x350e4238a0910c1 0x243a6a0cd411185 0x4a43bd490f940e 0x5741224a078c1a)) (q (w 0x28cc48389c29a8b 0x22541608cd29a8f 0xb044414cd39102 0x31344434d49912e) (w 0x228416e8844989b 0x217c45988c3111a 0xebc2684d4b91ce 0x78c2ca4d4d8756))))))) (q (q (q (q (q (q (w 0x354624a85bc9a9f 0x354e44c87111109 0x2332626cc4d0c15 0x233647c889d0c56) (w 0x228247ccd170c0d 0x33ec47d88d10c5a 0x345e1d7857a99f7 0x223a1b3c3670edd)) (q (w 0x2134454887b14da 0xc0c2e882fe9aab 0xc0e2df88d685ff 0x6bc28b4d5791e6) (w 0x356e23786869ab3 0x22ec43e814d198d 0x1c12663c84f1172 0x3c46214abf957e))) (q (q (w 0x11e423d802e9abb 0x23243d5887e9abf 0x15645224d6190a2 0x19f435f81da9ac7) (w 0x1afe0eb88ea83b7 0x2d8a105c20b0c11 0x5343d581eb1242 0x359e2b386209acb)) (q (w 0x7ac4328d25108d 0x1b063608a6e9a4b 0xd741af83810769 0x24e05a80928703) (w 0xed614d81ed051d 0xe06331870b0701 0x127624e85371771 0x50a331c04b16fd)))) (q (q (q (w 0x75c1714143835a 0xac01484ba835b 0x31e04680c685c7 0x241c385c52917c1) (w 0x98c0814b7f8eb2 0x35a631a888e97c3 0x2bea6b5c635112d 0x241c5a04afb8a52)) (q (w 0xccc1af45218a42 0x241e031805d1012 0x21a26b6ca1f10c5 0x2844ac4d6f83da) (w 0x35c636a823292b3 0x1a0a6b9c6dd0471 0x1ff42894d7583da 0x18d442147fd8b2a))) (q (q (w 0x2a346854d779062 0x38c072821a951b 0x1bc63788b8e9a17 0x22426bcc6351125) (w 0x1ba645a88c10dd2 0x2aba6b4cd691161 0xb3c30e4d7b841a 0x159c16986209afb)) (q (w 0x20126bfc05500ae 0x1d5a483c815120e 0x30aa3abc1ef0536 0xccc6c0ca6d1242) (w 0x17c414b889a9b07 0x24640d782b89b0b 0x2ec63208bb09b0f 0x362602a80530af1))))) (q (q (q (q (w 0x362e44d829310e1 0x3636435846f10d9 0x33ca6c7c2bd16b5 0x4f46834cf380aa) (w 0x2324080883c9a0f 0x22ec5ad883c9b23 0x221c53688589b27 0x365e4708d959136)) (q (w 0x152e2a581370951 0x217444f8d831115 0x32fc46e4d839162 0x22ac2ac88b2997f) (w 0x366e60e88769b33 0x367646185591175 0x3dc6cfc00b0155 0x120c68e4da18076))) (q (q (w 0x7c469e85bd1712 0x1c326d1c26d1566 0x1c5a386c5c50666 0x276c047825b1ae6) (w 0x369650282389ae7 0x1db6043827d0ed9 0x1d8a5e9c63b17a5 0x2c403a4da79a3a)) (q (w 0x20c0848ca69b53 0x11ec558408384fa 0x329e1cd85549563 0x1a1a606c0551819) (w 0x2e2c43b47c18f82 0x94c130882e9b57 0x255631589549b5b 0x2b726d7c4d910a5)))) (q (q (q (w 0x1c9c081845b052a 0x2122081c1010dde 0x2f3214ac85f0122 0xa0c2ec4add89ae) (w 0x36ce0dc804c9b63 0x692563cac70349 0x9544184db58d0a 0x9646c74db784a2)) (q (w 0x9b42ea4d8f83de 0x36ee1188d8e9b73 0x145a6dec27d0789 0x20b26dfccbd00b2) (w 0x176a6e0cdb704b2 0x18ec2ea4dc38506 0x371e4ae82889b8b 0x21625ddc1391775))) (q (q (w 0x8d26e4c8ad09b2 0x4043784dcb8b9a 0x18d45c287d49b9b 0x374649087aa9b9f) (w 0x21a4431862b10ed 0x224431588b49ba7 0x349e69388829bab 0xbaa3ccc5350f31)) (q (w 0x16a6ebc05f00c2 0xc2c5d0405b837a 0x2a0e3028a829743 0x31da2a0c4750a81) (w 0x11ec2a54c7783e6 0x370616d8dc08a97 0x2ffa048c5c90121 0x10146294bff8bc6)))))) (q (q (q (q (q (w 0x309e23d8c2698a7 0x307a215c39b0855 0x12044f94c1f88ea 0x2f5e2f08bd693e7) (w 0x29b2320c64118b9 0x11145d84a6d8b9a 0x2a3e2e28a8e9763 0x3152546c5bb1519)) (q (w 0x1400344e789ce 0x30ae2e68c2a800f 0x2822343c5cb0d0d 0x172c6ad4a098b9a) (w 0x1c2e2df870a98ab 0xada57dc5bf15f5 0x53462542b78b86 0x277e2e289de9897))) (q (q (w 0x19ba0acc57702b1 0x21cc5d7466f8c52 0x2dfe3148b7e90e7 0x76a5d7c25d1ac9) (w 0x17346c041db80c2 0x25ee2e3897a98bb 0x331a3b2c4d70ec9 0x189c66a4cc79112)) (q (w 0x34962d58d2499ab 0x35ca386c4050e19 0x18b46414d5b8b9e 0x12d601484b49907) (w 0x360a65bccab196d 0x172c3e04d658b96 0x1c7e2e4871e8f83 0x29d21c1cb050705)))) (q (q (q (w 0xe3c60c4a758b96 0x1f840e5851919a2 0x3ec3f0c65d09a2 0x186c23e84430c3a) (w 0x2c162b585e30c72 0x26e430d84490fc1 0x15ac23e85e31732 0x26e60fc8c288fc3)) (q (w 0x3002158c5e10561 0x135462a4c018bc6 0x1c2e314870a9853 0x2dfa0acc2cf02b1) (w 0x191417c4b7f8b7e 0x31562e78d2485f3 0xe0a65bc605196d 0x41423343838c4e))) (q (q (w 0x20dc316883099a3 0x35ce1ca81e49a4b 0x360641b862b1089 0x29b26c1cdd51185) (w 0x18726eac69112fa 0x2dc26ecc6370ad2 0xb2c5de4b718502 0x376e3bd8a1e977b)) (q (w 0x1ae2cb806b0b21 0x2d8a6e1c4fd1b85 0x9fc54b44b5896a 0x37760a58b3e952f) (w 0x37626b2cd651181 0x28046c74dd9859e 0x20e44408ddf93fa 0x7a46078b769bc3))))) (q (q (q (q (w 0x378e39d8c2a981f 0x59a4b6c47712d9 0x2eec0c681890386 0x13dc5a14167827a) (w 0x63627d85d88313 0x7ac16082511b69 0x36d627f8db09687 0x7ac160825114e9)) (q (w 0x37960f5868494eb 0x7ac12884b51685 0x2d0e277896c896b 0x379e4458bfd1161) (w 0x37a627b827b189d 0x24ca6f5c3331855 0x29926f6c047027e 0x4f465d4def8c6e))) (q (q (w 0x32ee14083c4827b 0x4321bac3750be1 0x396182830101ca 0x1e3a182c65d0491) (w 0x95c423478f84a2 0x33dc49d4df184a2 0x1ad613986b499ef 0x19aa6e4cdc911c1)) (q (w 0x59a6f9c9490cba 0x214a0b3c4f704f6 0x37d644a888114da 0xdb41b5839103c9) (w 0x354e5478d529bef 0x354e6a98d490c15 0x35826fcc0a91669 0x37ee463885109b2)))) (q (q (q (w 0x36c26fec62b15a9 0x29b44454dff89fa 0x2142700c89f10ba 0x380e449887f14da) (w 0x23ec7008a05150d 0x381e0a6884a9c0b 0x28413a83050f79 0x2c7e3d88b1e860b)) (q (w 0x1ee43f388191229 0x38260e885188f73 0x3960ee82c501c9 0x222a0eec2831551) (w 0x22c4421885d05ba 0x128a162c8c111ca 0x356a705c4a70376 0x285a706c333029a))) (q (q (w 0x14042e94a178d8e 0x343e24e0f8f12 0x292e3148a4a9c23 0x334e44a862919a5) (w 0x214a6d7cdaf11a5 0x229c46988811bd6 0x36bc4534deb916e 0x3cc23447398e72)) (q (w 0x384e3258dc29b5f 0x2dba6cccd991151 0x9f449b4b6f8666 0x132c1d684cc926f) (w 0xea41d284c89c2b 0x13341b984c8874b 0x21ac0f588809c2f 0xc401984cc9c33)))))))) (q (q (q (q (q (q (q (w 0x19740b284ca8063 0x27a441c40339c2e 0x386e43588b71102 0x132a70ec45d0ba5) (w 0x132270fc1c70386 0x222a710c3ab075e 0x12711c89f0582 0x1b5c3c740059272)) (q (w 0x34e06980369c4b 0x1322713c64d0cb1 0x1d821a1c5750686 0x2aec5454e2984fa) (w 0x16f2715c15504e6 0x2fa46154e2d83ea 0x172c0a6825b011e 0x9c41254e2f8666))) (q (q (w 0x16a44ed424b8592 0xdd2718ce2f0666 0x13fc2e943758b82 0x35966b288e49c67) (w 0x38d6463862d112d 0x223c4258e2f10f1 0x38de44b88311122 0x231442882b710d1)) (q (w 0x7bc7174e398c5a 0x38bc2d682dc9c77 0x8d411889029c7b 0x24fc08a85189c7f) (w 0x390649f8513022b 0x232c45e8dbb1805 0x59a6ddc83f110e 0x16fc45b4e438072)))) (q (q (q (w 0x16fc3b586d49c8b 0x231441b8d8f052e 0xf7a3b5c8b510fe 0x7ec5574e4780f6) (w 0x30ba0fdc00b001a 0x39c1ee4e4988ee 0x2492725c10f01c6 0x974415492583ee)) (q (w 0x188e16786229c9b 0x24ba727c1f71969 0x36ec44d4e518ac2 0x18dc1044dbb91e6) (w 0xd0e23f83429ca7 0x279643f89e51125 0x1292159ca7f0565 0x164a53fc47b026e))) (q (q (w 0x70402c4e558f7e 0x23cc14d887080b3 0x138423a8e0a8383 0x1be03780229caf) (w 0x1fda099c4f90265 0x2f8a27cc7fb161e 0xacc2fe4b0f8daa 0x93444142b38c02)) (q (w 0x298a0f4c1e903d6 0x11c44e04e598b9e 0x396e2e788869383 0x39623b5c76b119d) (w 0x35d44314e5983de 0x137c23a8e169aeb 0x22645fd88789cbb 0x30825fdc99d0c6a))))) (q (q (q (q (w 0x34544404c2188ea 0x397e15e88849a2b 0x35d264dc1551935 0x231a6bac89908e6) (w 0x13742644e619c06 0x150c2c944c988ea 0x398e27689f68a87 0x35f272dce5b1179)) (q (w 0x34145504e658ad2 0x148c29286749a0b 0x35c65858d709ccf 0x16f2311c5730c45) (w 0xe340264e6988ea 0x12a409f81391862 0x482735c47716a6 0x1c40178b350ae6))) (q (q (w 0xfec1ff84470892 0x184c30a80fc80e3 0x80c5bd8b6281fb 0x1dd436586d70cda) (w 0x1704160875f034a 0x16ec3f841218542 0x2a1c04a8d328c27 0x2cd61418b748fe3)) (q (w 0x17fc2fe84290021 0x31440704b7b8c8a 0x6c628c08904fa 0x9dc56c4e6d83ba) (w 0x1f2419289ac9cdf 0x9dc56c87c98b76 0x445d48bb495b3 0x11c024862519f6)))) (q (q (q (w 0x3b41f14bb58112 0x252c677821b093e 0x17ca738c08904da 0x12944ce851b081a) (w 0x4e436a8ddf0c4a 0x2d6c20484df0516 0x230c6f48d4b0e42 0xf1c1e683cf03de)) (q (w 0x23ec382878b0b6e 0xa4400880ed1326 0x22cc04480470092 0x1f24738888d04b2) (w 0x39b44228ad91142 0x1c161e78720881b 0x352e1f183dd064a 0x164a382c3cd0e09))) (q (q (w 0x239c6448c851c3e 0xfec05283311896 0x116c2198adf0762 0x1a5c34d872708aa) (w 0x1d4328808d0196 0x127c25087210ba6 0x1c144d683250932 0x23445da840b0202)) (q (w 0x352c20c8ba9186e 0x4f409c885f006a 0x223412c840d043e 0x2b6445087c91ce2) (w 0x11c4598e6d108a 0x4e4382413d8112 0x4f41958701135a 0xebc234413d8112)))))) (q (q (q (q (q (w 0x55455d440d8746 0x116e2da85b11516 0x1c162dc85bb0631 0x3822390c0f90895) (w 0x13b471547c98392 0xf8a55dc47d1517 0x21c2fc8011064e 0x16c634401196a2)) (q (w 0x2b1e1508ac6864f 0x245a56cc43d16f1 0x4941004b7983ae 0xf8c2db8077094e) (w 0x217a5dac32b0ff2 0x190c2e984fd002e 0x123c244851f11ea 0x167c4a988270fde))) (q (q (w 0x147e2f088ef0b52 0x23be2a78a7f0099 0xbde06f82f70f79 0x2f7a3dec3cf1c8d) (w 0xffa5efc08f0b9e 0x1b400589351a5a 0x312e1e583df1926 0xcba634c4fd12c5)) (q (w 0x2ac1ee800b085a 0xf0451c4c899872 0x3224696c05501f2 0x2cc449a4d4b8796) (w 0x170c1024b318796 0x21fc160878e9c13 0x2cc2723c8691126 0x21e26a5cc4b1a96)))) (q (q (q (w 0x39ce430882f12ae 0x21fa723ce470122 0x2fc4d74e739ce6 0x26be6968c38817f) (w 0xffc1fd80f91911 0x17247394c898796 0x1b5c3368e479c8e 0x39de16182329ceb)) (q (w 0x2a1c73cc0b70121 0xc1c37786d70b92 0x31a44cf4e7b8dd6 0x344c14d820498d3) (w 0x34644934d1396ee 0x2a1c3be86cb1a26 0x21e2493ce730b92 0x39ec36588611002))) (q (q (w 0x20065bb89270dde 0x255a493c0f907f5 0x222c43a889f1cf6 0x346647d88cf1086) (w 0x1dd42e4866d1ce5 0xf7420c8d330fe2 0x20061e5880100ee 0x39ce3b78e750ee9)) (q (w 0x25f6723897d1a25 0x39ec689c43710fd 0x10643c5807712fa 0x24d40468e731a66) (w 0x1df2400c8010866 0x25f638882c11c4a 0x2fe0f58293017d 0x1d2712c4fd0f19))))) (q (q (q (q (w 0x3952723c3d3014a 0xc1a085651c3e 0x85c0188e471c2e 0x11d41ab86670272) (w 0x14743b54d359a6a 0x2314467847d1192 0x12440b682388ed7 0x11c439886d71572)) (q (w 0x1824464877d0a3a 0x5b62df85570aba 0x1b5c3be8adf0e21 0x2a14265814b0472) (w 0x22d404788d10582 0x1dac55cc87f106e 0x23c462831b02da 0x23441608837116a))) (q (q (w 0x2a1443f8851119e 0x1204007808107be 0x93c3128ab90b6e 0x1e344a5898304fa) (w 0xa7c2ec82771126 0xe12007c5d30c96 0x14744ce820b0e16 0x5b430488c90ef6)) (q (w 0x16fc00785570aba 0x2a141278625118a 0x214440687df0f5a 0x9dc44982c10f1a) (w 0x22d4047898311a2 0x21fc2ec827d106e 0x192c14f88cf1296 0xcac512400f8ba6)))) (q (q (q (w 0x11d425184cd0612 0x5b41c28a5a8417 0x6b40a5820b118a 0x1b5c4ce866d0472) (w 0x23243be877b0f06 0x16042c5855d0c12 0x2a1412786250aae 0x214440687df0f5a)) (q (w 0x9dc44982c10f1a 0x22d4047898311a2 0x21fc2ec827d106e 0x192c14f88cf1296) (w 0x16b44e9416d8ba6 0xd46ad840900ee 0xc440a588a507be 0x132c19883090676))) (q (q (w 0x93c007847f00ca 0xb043c68851150a 0x260c46882771126 0x9f441b88b5011e) (w 0x192c4a5887f0bb2 0x19aa007c16d0ba6 0x131c0a4840301f6 0x34d45844065814a)) (q (w 0x7d467a416d89ca 0x6b42a7816c835b 0x159464280a512b6 0xc41e984cb099a) (w 0x321a0b6c4e508ea 0x256c0d688af0f7e 0x14c05281e300ca 0x7d46f48ded129a))))))) (q (q (q (q (q (q (w 0xf4c27284750cce 0x164432587be80cb 0x18dc2f240a58b26 0x14fc296894300d6) (w 0xdcc1a08e1f014a 0x5b40328e170006 0xc433383d31c5a 0x2892032c4e508ea)) (q (w 0x15c0f185e50a5a 0x73c6a240a58692 0x2946de872f0162 0x13946f6894d00ea) (w 0x190c23a81f51bd2 0x131c03e85b30c6e 0x9b413e8da8814b 0x16cc03281f5014a))) (q (q (w 0x139423a803100fa 0x13242b18e5c80fb 0x38542b28002814b 0x15c0f140038996) (w 0x128c1948ce7144a 0xc03e854f009a 0x37a46f6894d014a 0x11d4272803103ea)) (q (w 0x6a42f2400380ca 0x13425183290692 0x11d42728ded0a9e 0x15431b864300ca) (w 0x15742f240658006 0x6b405181490996 0x16cc001805300ca 0x139401881f51bd2)))) (q (q (q (w 0xe31b864308ea 0x210c42e8be1113d 0xc4001899080cb 0x13942e984e508ea) (w 0x1f655f898c8007 0x282c44840a38dae 0x132052c835116a 0x150419283cd135a)) (q (w 0xc23a84e51bda 0x19420e85f28007 0x1b5c4ce866d13ca 0x2a1c3be877b0f06) (w 0xf7410f8abd0522 0x37a45428089027a 0x1e2a032cd0908ea 0x30840a580650112))) (q (q (w 0x253431286370b02 0x11d449981f31a12 0x2eec13e826d049e 0xd5c29f851b09ca) (w 0x89432580030272 0x1962f28cb48007 0x5b643c82971115 0x2f620d6cb451319)) (q (w 0x10dc33741cf945e 0xcba105c82f0b92 0x2241f0802d001a 0x180c2a380bd0a8a) (w 0x190c63185b50b66 0xcee54c891e8653 0x1df4238851d19bd 0x155c2ae86091192))))) (q (q (q (q (w 0x12c1c881e30b26 0x22945d2832f09b6 0xc6c564874d1272 0x1e2c1e58acb0102) (w 0xb042df85c90ea6 0x231446888cf001e 0xc449885110fe 0x25344a2829f19f6)) (q (w 0xe16584827d09ca 0x1df436b87030675 0x106420e83848677 0x1b5c0b782388807) (w 0x1a5c3be82e90196 0x101c04789d10dd6 0xb0465c88c10176 0x2ee47d85c90202))) (q (q (w 0x102c01a8be70199 0x1dc040874d1162 0x23ec08080bb0f16 0x210c42e889f1116) (w 0x93c13e83850806 0x13944a68cfb1612 0x2ee20c829f128a 0x2f7c01a808f1645)) (q (w 0x222c45888c10202 0x210c42e88cf113e 0x13944c180ba82df 0x24ac5028d8e8177) (w 0xa7e20e88c08473 0x23ec65c833b0e21 0xcee19d892a870b 0x2ee272878d0175)))) (q (q (q (w 0x2c22201c0f7167d 0x182605d854784da 0x222a14fc29f1169 0x20da1c2c89f070a) (w 0x1c2e449887f1b1e 0x2a1a358c6b10e21 0x210a391c723060e 0x1b5c6c74385870a)) (q (w 0x1cbe08084550e4e 0x22623b5cb5d0e49 0x1dac22a47bf9b22 0x10dc47d48af8202) (w 0x102404787ca9273 0x35a4374816d0aba 0x19b42f88a731aee 0x1df43bd8783133a))) (q (q (w 0x179c56f8a85150e 0x1df2374c605157e 0x132c543814b0146 0x5b423e855d0b92) (w 0x18142f385f114e6 0x172408088788147 0xc1c3948a8708aa 0x28e05187690ee6)) (q (w 0x28a0b6cdcf111d 0x28e0b6840b086e 0x28e051820b1061 0x21fc4ce81ef0e3d) (w 0x1ba41e580a31af2 0x93c30489450006 0x13944a68abf04fa 0x28e3028b0904da)))))) (q (q (q (q (q (w 0x1da421983070e21 0x21fc0078d79145a 0xc272894d1126 0x9b40518609128a) (w 0xee43e3400f9612 0x25145068a2d0962 0x2c2430280a3176e 0x2e7c54a8ad682db)) (q (w 0x1c444188891080e 0x1dcc38183070e52 0x10c2105c76f0ed2 0x29e441e43b9808e) (w 0x1f2374c7bf1176 0x11f42ae84cb0296 0x1e0436b87290dd2 0x82c52d8a870efa))) (q (q (w 0x18244a284e5129a 0x28c5db827d049e 0x9b40b68a85001e 0x1152051c6051612) (w 0x21f408084070e46 0x2a140518879105e 0x1824272894d02da 0x2c24136860504fa)) (q (w 0x101c19d40a3801e 0x22dc44a88391102 0x3c21b816d0146 0x9b400184e5129a) (w 0x2f7a007cb0904fa 0x22ba051c7270e06 0x27d20b6c4070c12 0xec44ce858f0a36)))) (q (q (q (w 0x28c4e784530e1e 0x18dc2b085cf011e 0x101c0b688a110f2 0x9b430484e5129a) (w 0x2112051c00f1612 0x1394051816d9306 0x28e0078b0904fa 0x2c2413e84e502d9)) (q (w 0x13944c1416d801e 0xec450688b28417 0x1dac22a84570816 0x82c45088c30202) (w 0x13944a680a302da 0x3c5848bb70c12 0x32c5ae86988147 0x22cc046840b006a))) (q (q (w 0x230c0808a2d126a 0x13944a688a110be 0x2c2413d824f0c12 0x5b40518433001e) (w 0x79c02581e282db 0x5b41f28ade83cf 0x28e4a280a30416 0x3c051898311a1)) (q (w 0x10c2007c94509ca 0x32745e080a3872e 0x184a0b6c3cb18a2 0x16f456483251cd6) (w 0xcee1e589911562 0xc941f0805b0951 0x35640264453879a 0x3b424183970616))))) (q (q (q (q (w 0x9cc554430b80b6 0x2c345d5860288af 0x39c0334603884a 0x1ba623184690c27) (w 0x1c8e5a3805515b6 0x7dc4d18c271bf1 0x385464d89b90062 0xd140aa84e308ea)) (q (w 0xdc1b740318ade 0x384323879089c7 0x3144043816d01ba 0x31f449340e184fa) (w 0x1dae0f881f306a2 0x385a3c8c2bb1bb9 0xba3dfc3f901f2 0xbe04f809b000a))) (q (q (w 0x1ae03581e7036d 0xe120f3c1f1189d 0x2304421840719f6 0x11bc4bd4385889e) (w 0x1b5c3be8c568f8f 0xb7e16f82848f97 0xd4066869b0205 0x4043a688b10816)) (q (w 0x233c67d889f070a 0xb7c05d8945129a 0x1dc41287ed0f86 0x23ec42e824f1086) (w 0x20416f40bb9306 0x192c46740bb8176 0x40e4c18225070a 0x260c16fccfb1a31)))) (q (q (q (w 0x2e6c127874d9286 0x22be27280bb04f6 0x1d345cd84e50205 0x13941278b9b04f6) (w 0xec43588ac48207 0xcbc5168a0d0866 0x1d4c1ef8003072e 0x40c4578037050a)) (q (w 0x33ec47d889f1116 0x17641e588430832 0x1e2a081c8cf070a 0x3812358c3df072e) (w 0x222c47d85c91272 0x1d364728cfb119e 0x94446782df0709 0xb7e4458875113e))) (q (q (w 0x1d4e2ec84fd0ca1 0x22be13d8e2519b1 0x2ec1ee42df85be 0x23cc2728b090206) (w 0xe141e582df0e9a 0x9ec58440bb919e 0xb7e3a985d68207 0x3623a6c42507b9)) (q (w 0x2b1a084c0850212 0x1704160825103d6 0x38c45008be28ea7 0x53412981eb011e) (w 0x256e32d8e66924f 0xb7671e85a905b9 0x4a24c6c22b179d 0x10cc62149cf8256))))))))) (q (q (q (q (q (q (q (q (w 0x1c5406583f101fe 0x7b40f049d38d3e 0x27962ef864883c3 0x3412505c04b0281) (w 0x2ecc0034a2f887e 0x296e31d8bbd17fe 0xc462cc83110999 0x28b4539cadb1bed)) (q (w 0x1cba53cc34109d6 0x101c514472f880e 0x2a16136821a9453 0x33cc30e83af0c3d) (w 0x22dc6f08894952b 0x10a424183769533 0x17844f585110a26 0x1a142378df493d7))) (q (q (w 0x2d844f54ab98dae 0x14bc2ff81af0abe 0x19145eb82fb0bc2 0xc5c1dd837693d7) (w 0xc5e28989190b2a 0x1656322842517ad 0x2212563c2d1000d 0x992564c85704e6)) (q (w 0x17842fe84a3072e 0x2962132c4770a6a 0x117c3fc83e30b6e 0xcac3d38bb706de) (w 0x358a52cc4f5078a 0x8541944b238876 0x1dc18d8b2e8653 0x170c212874d07b6)))) (q (q (q (w 0x110c5e34b2f8256 0xf243e04b47800e 0x2e7e27b8dc496bb 0x9c0148be30fad) (w 0x112422380069757 0x9241a280509767 0x5542b7816501ee 0x1e52018cc9b0062)) (q (w 0x522028c9cd12ba 0x184c23141498226 0x16d468580668c27 0x2e0058c92978f) (w 0x2f3e2d9803b0782 0x18f631e843f0c41 0x26c04f800518f9 0x199c2d98a3907fa))) (q (q (w 0x177c46640058b62 0x28144e6409b9a1e 0x2f860f7887c919b 0x286a5f3c27316e9) (w 0x101c21a8101083a 0x21c441f88cb11e6 0x18ec32c4a1b917a 0x220c6c7883a8cb3)) (q (w 0x68448a4c21912e 0xa3c20b85f506fe 0x686372871d0ede 0x1a599c47d1665) (w 0x2cca2b1c5650ac6 0x2cca0aac15509d2 0x164c1c485130392 0x7262ae804b0a62))))) (q (q (q (q (w 0x8a1c4c0fb13fd 0x31f41ff43d187a2 0x1972274c5bb03e6 0xe2663e84d10712) (w 0x23124ffc43b1181 0x1552613c8dd086e 0x1dac27445558376 0x17f41ca855089d3)) (q (w 0xe5617d84630562 0x11d4734899109d1 0x15ec1d683fa89d3 0xf722a8cad11a2e) (w 0x1322bdc089084e 0x1294251813f065a 0x313e61b8c808ed7 0x318e1ff87bf07f5))) (q (q (w 0x4ca077c0f101dd 0xf3401185b70656 0xb2c0034133879e 0x30642894c81859a) (w 0x436685810c990b 0x2ee252dc5e314b5 0x11d44b584a50732 0x357c19284a68733)) (q (w 0xe645c4806d1a3a 0xe665dd81f119de 0x14c07b8161167d 0x321e0f8826d1712) (w 0x22844468a6d10bd 0x1b46494c9b91ce 0x24d41b183df00db 0x1fe03f802299b3)))) (q (q (q (w 0x23d266fcb570071 0x33d627f85d30c86 0x28e2682c2810bb1 0xf9a685c3471c42) (w 0x3b41ee43e784fa 0xf4c1e84d17810a 0x6b60f781ac87a3 0x2472490c9211411)) (q (w 0x23fe0f588ff0da6 0x17b268cc3d107f9 0x3c41264b219642 0x339c7084d3581e6) (w 0x356670a84cd0b32 0xeec5d080590a25 0x194202cc58f0b22 0x16462ec85d709f6))) (q (q (w 0x26f61a48c7b1379 0x166c3438a031745 0x11140034a038b3a 0x11dc296828c98f7) (w 0x36e202cc059051b 0x5942004d5b89de 0x1d0c36e8a6c9abf 0x35a6198856e9ac7)) (q (w 0x2f6a63dc44318f5 0x7d40114bdb8dae 0x2f6c5b14d7983e6 0x36a623d81409b23) (w 0x2f7a6e2c70d1181 0x112a555c08f1556 0xe945d04ddd81f6 0x14d43cc84a31b7e)))))) (q (q (q (q (q (w 0x15462047998bc2 0x29cc6fb83fb0802 0x1c5c36e809094e7 0x2e8604789fd04b6) (w 0x2ffc6008a6b000d 0x188c1e8826a94d7 0x19dc577426b948e 0x287a311c2bf13de)) (q (w 0x19de47a88bd0876 0x1a072c05301c9 0x39c60b49ef859a 0x1002577cc430092) (w 0x18e421f8b670982 0xebc631440192e2 0x242e27583411216 0x80a60bc6430459))) (q (q (w 0x2204424812b0b86 0x38244294c4190c2 0x34fc620891d108e 0x2ae469f4de196ee) (w 0x22e255ccb770d96 0xb0c6784ded8876 0x37de07d861c99e3 0x21b2052cd830149)) (q (w 0x28c44484d839b56 0x24ba6fcc867109e 0x3816003844b0ad2 0x382630e80fb1479) (w 0x18c63188c7b1719 0x274203ac0750045 0x231445b88950c56 0x7bc2ac87c09c23)))) (q (q (q (w 0x20d441e88331076 0x2d6e1618b5a907b 0x242270acb0119ad 0x1ca44cd490996f2) (w 0x35b4311878103ae 0x218c6e9882d10ca 0x1fec3e9879b10d2 0x266e56f85c3108e)) (q (w 0x2a625bcc70f17bd 0x223254cc8b70792 0x2184424887f12aa 0x190c2eb495590f2) (w 0x385e4b184fd050a 0x213444781e11151 0x22e270fc8a710ca 0x219c448884f03c2))) (q (q (w 0x7844734e2d916e 0x21dc46e88a110be 0x2c563da8b149c63 0x38c42e18c1d0c19) (w 0x2f44f6867b157e 0x234212810917ae 0x2ddc61983f71cc2 0x1d0438a833308de)) (q (w 0x1cfc3bf87430dba 0xde433040bd8792 0x1dc096868d17ba 0x3784101842500f2) (w 0x101436386dd10a2 0x170c5b786830b5e 0xf2415e8df10526 0x1e5c3fb884b108e))))) (q (q (q (q (w 0x11bc5bb80b51856 0x222470b80bd0666 0x13f427284fb0036 0x1e63218c1712c6) (w 0x218442483c903c1 0x222427e807910f2 0x323203cc96309ca 0x14bc2f085170832)) (q (w 0x11b44e5818f17ae 0x1a043798683051e 0x170c1e482930d8e 0x21b444b8d3f1a76) (w 0x13f460b864300f2 0x2ddc4b184e51112 0x213c6ea88b880f3 0x1e4433889110fa))) (q (q (w 0x1e64b184e509fa 0x314c5eb84251189 0x1b6c62e87151396 0x22544698df50666) (w 0x1e442988b71102 0x139427e8c170c86 0x11bc5a2407992c6 0x22a46aa85c30792)) (q (w 0x1e445388651146 0x13f460b888916ee 0x1e64b184fb09ca 0x25042f089fb0bfd) (w 0x23fc36a88ab0a36 0x5341608b63175e 0x170c0f5812b04a6 0x223c43d88a91166)))) (q (q (q (w 0x336c4538865109a 0x4261aa8840817b 0x534615812b194a 0x8ac36a895308de) (w 0x4b62e186d90e7e 0x1564428859510ad 0x217c1608bd90c1a 0x258c27e84d3025a)) (q (w 0xd5636b877d0556 0x336c1aa86911091 0x13ec03c82ab017a 0x258c26984fd09ca) (w 0x1b544a08643182e 0x94c084817686ab 0x21e40a68c2b0256 0x1b544a9846f1096))) (q (q (w 0x170c36c873f0456 0x1e415580bd06aa 0x134c27e84e509f6 0x2f63218c1712c6) (w 0x2f6460e859510d1 0x21dc43088631a86 0x1b5c39f877d017a 0x336c27e84d30db2)) (q (w 0x258c27280790556 0x29b443140bd88de 0x258c27e884710c2 0x13f46fe88508213) (w 0x34dc1ff435592c6 0x304c3be83c70e7a 0x165442b855919e2 0x1e3c48e808d06aa))))))) (q (q (q (q (q (q (w 0x258c27e84d30582 0x336c64d81eb0556 0x302c27280790556 0x2cba1aac96309fa) (w 0x2ddc4aa81e1078e 0x336c60583551092 0x11bc4b184fd09ca 0xaac05e81090b86)) (q (w 0x94c03e435580f2 0xd544258879029a 0xaac66d80bd0212 0x258c27e84e500f2) (w 0xa1434a809280fb 0xf943c785d70cbe 0x34fc36389110582 0x1f94441889711ce))) (q (q (w 0x336c03e87b510da 0x13f427280790556 0x1f63218c1712c6 0x10a40d781b5062d) (w 0x3b4462855705f6 0x1df42ff8bd90c1a 0x1b5c5eb852f0bc2 0x2ebc1608bad11aa)) (q (w 0x225446988dd029a 0x1f443588531102 0x190c03c82ab19b6 0x139427e84d3182e) (w 0xab446a407992c6 0x190c36c873f0f56 0x139446984fd10a6 0x39dc60b896309a6)))) (q (q (q (w 0x13f44298253029a 0x258c27288d30b9a 0x279446e407d982e 0x21ac70c888100fa) (w 0x2152049c079182e 0x2f6426884f136e 0x1e2084c9cb0e35 0x23c15741b593ca)) (q (w 0x3504048883d0586 0xf744b38077049e 0x16cc4e584fb084a 0x4243248af10daa) (w 0xab42728c1719b6 0x258c27e84d30c86 0x9545ad82ae85f7 0xc5e0f5883d0586))) (q (q (w 0x230c4738c3311a1 0x2bc417d83171166 0x272c08486d50e1e 0x134c60b8643055a) (w 0x170c03c84fb09fa 0x6d466d81eb0126 0x230a049c96309ca 0x1b843d541b58792)) (q (w 0x4ac1298035029a 0x213c45c88bb106a 0x134c03e83c91146 0x258c27d84e509fa) (w 0xf2443e407d8b5a 0x7f46a581b500fa 0x258c27d84e5182e 0x190c57889e5055a))))) (q (q (q (q (w 0x305c5278d4a80fb 0x2bc44b184fb09ca 0x265c43341b58c86 0x190c03e83c9036a) (w 0x177c2f08d9c80fb 0x1cfc4338a0918c2 0x22e453686d9025a 0x22dc451887d109e)) (q (w 0x30e41ef42ad9122 0xfec1ff8c8901f2 0x35845ec884a85f7 0x1cfc3be8c2b13b2) (w 0x33da18bc6d90dae 0x212c42b83558c56 0x326c48e8e610853 0x16b42d285a9062e))) (q (q (w 0xca4586452f957e 0x258c27d8c17084a 0x21346cc8a608653 0x2afc2d685a90a5e) (w 0x1ca420d88ea8a5f 0x102c3bf87810322 0x64621b8bd90c56 0x239c463883b11be)) (q (w 0x234c454889710aa 0xd54442452f8a5e 0x21fc43c8883111a 0xbec19883290a5e) (w 0x2afc1e385d7049e 0x352c63085e10556 0x16a403e83c9055a 0x139460b84d309fa)))) (q (q (q (w 0xd56321896309f6 0xf741ef842d1635 0x10cc49a8a39019e 0x190c1f485d700f2) (w 0xab2216c963182e 0x1f41aa842d0792 0x13942698c170c86 0xf1c4b184fb09fa)) (q (w 0xc74484407d8b52 0x1ccc1158cd717ee 0x219c09586910d9a 0x1f74451884f106a) (w 0x22443d488b71012 0x13f42698c170792 0x1a8c2d4896309f6 0x1f44d3864300fa))) (q (q (w 0x167c56a43558c86 0xd43b2452f8b4a 0x231446385958256 0x225a2d7c851114a) (w 0x2254425888f0b2a 0x20c22cac5af0c56 0x14bc6e985951b02 0x1a6406545958b3e)) (q (w 0x23442058101006a 0x228442f88450a3e 0x165428fc8b311ba 0xaac27e84d3182e) (w 0x23418d85d7049e 0x1a8c4d38c4b1662 0x139427d864300fa 0x2f222cac35512c6)))))) (q (q (q (q (q (w 0x16be4d985bd14ee 0xe7c02585451a9d 0x2f3c58d8057075a 0x13f4269851e8a8b) (w 0x23418d824f0556 0x175c598823b0b5e 0x269c35184e51896 0x13ec1e3807d06aa)) (q (w 0x147e3218c1712c6 0x23240958559140d 0xafc42888c5118e 0x16942d483c70c56) (w 0x200c53845a58b5a 0x14bc6e985a50f46 0xaac26985950a3e 0xfec21985e1049e))) (q (q (w 0x2cc411d85af0a8a 0x1a8c4d38c4b0bae 0x258c27e84e509f6 0xd541e38643182e) (w 0x308c595451f80fa 0x14be2128b0d0c06 0x2cc405380a90a3e 0x13941aa89a71896)) (q (w 0x1f4351896309f6 0x190c03e86a90c86 0x1e943ed876680fb 0xaf40d64355900a) (w 0x1b1c3e08d3e8a3f 0x155c4e586831c5a 0x2224219892f0786 0x134c60b807916ee)))) (q (q (q (w 0x1f44b184e509fa 0x5822cac5df0556 0x91c1228aad0012 0x173449388b6848f) (w 0x234c44088391a96 0x305c4358853114e 0x258c27d84e509fa 0x53401a89288b4b)) (q (w 0x21144f28e368b53 0x16a441a843b03c2 0x170c095809304a6 0x2ddc03e84fd09a6) (w 0x352c44485a508de 0x258c27284fb182e 0x17fe71788668b53 0x11bc5bb85a9105a))) (q (q (w 0x139460b8d4b0b4a 0x8da2d4c96309f6 0x23c2e18253168a 0x16a445188651066) (w 0x11bc5bb807d029a 0x305c6a588890b4a 0x16a64b184e509f6 0x102404785c31699)) (q (w 0x213c423882b0666 0x1f427e85a9109a 0x22242d2846f16ee 0x139427d8c171a96) (w 0x10ec4ec45a992c6 0x38dc531873f13ca 0xccc20485c30cf6 0x21f4430882f03c2))))) (q (q (q (q (w 0x22242d4884910f6 0x13f42698c171a96 0x1f44b184fb09ca 0x16a62d2846f16ee) (w 0x37b447389e50b29 0x220c2e18d4b0126 0x305c2d4886d1152 0x1f44b184fb09ca)) (q (w 0x2b8421440938b4a 0xcc418b8c9b1c06 0xbec55f824f0652 0x13f426981b50bae) (w 0x177c66d85b309f6 0x24c63085e11396 0x258c2728c170c86 0x102421d8e58836b))) (q (q (w 0x213c415885f0666 0x96c16181ac85f7 0xc5e0a689cb107a 0xc5c4618e3b1089) (w 0xbee4e58cdb05f6 0x20aa18bc643132d 0x2a041998a3518ba 0xbec2d08e37055a)) (q (w 0x13ec27e84d3036a 0x305c2f089cb00fa 0xc5c55f896309ca 0x190c0498c610bbe) (w 0x22cc6e888aa836b 0x134c0da8d55109a 0x336c2f084fb09fa 0x13943218c610bbe)))) (q (q (q (w 0x2c5c049831712c6 0xca40c888c6836b 0x22a460b88d30bae 0x13f442a883b09f6) (w 0x239c18b88971106 0x31842f088df0bbe 0x258c27286430126 0x102451b4191836a)) (q (w 0x239c0c888b91bda 0xc5c0f785df112e 0x22a4441883b18c2 0x13943218093036a) (w 0x24e03e896309f6 0x305c3b68ded00f1 0x24c27d84fd0036 0x10b20c8c96309ca))) (q (q (w 0x16520dac0930796 0x64443688e70b86 0x13f400d81b50eda 0x22a460b88d30126) (w 0x2bc44b184e509f6 0x2bc20c8c0930c86 0x17f217dc0930c86 0x177c49784250afe)) (q (w 0x10ec21a8e311cc2 0x1394444807d0c86 0x6d43b680790866 0x305c27d801b0126) (w 0x1b7417d896309fa 0x10ec42f43178e86 0x297c21d8e308653 0xab418b8c290aae)))))))) (q (q (q (q (q (q (q (w 0x1f4269864308de 0x10cc27288890322 0x24c0da876d00f2 0x13f460b84fb0036) (w 0x3172156c2fb12c6 0x237419989eb1396 0x225459488b715fa 0x139415688531102)) (q (w 0x6d43b680790322 0x305c27d801b0126 0x387c17d896309fa 0xbec0da88890eda) (w 0x6c2728c170126 0x1f44b184fb09fa 0x172c4d38e1e80f3 0x305c32188a91146))) (q (q (w 0x258c27d84e509fa 0x26da049c07900fa 0x1e20c8c3330d42 0x38420dac643134e) (w 0x374c56a42ad9a36 0xab4237899b15ee 0x2f5438787030efa 0x10142048836855b)) (q (w 0x78441642ad855a 0xbee41c882b066a 0x366c56481e11131 0x10240ce8b23197e) (w 0x2f5c2eb89cb05f6 0x38c421d82ad084a 0x1a8c11184fb09a6 0x38b4199864300f2)))) (q (q (q (w 0x139403e8093036a 0xab660b896309fa 0xc5e5b08ac70c61 0x29140ce8405106d) (w 0x157c5c689cb0866 0xccc70482d10aae 0x10a62ef8e65062e 0x20b2216c40905f5)) (q (w 0x20e441588310d22 0x16962e186a68b2b 0x257c2d2879b14e1 0x2c7a2d4c33308de) (w 0xd7c17083b303ae 0x231401a82610202 0x16a44358853112a 0x1cfc33689070b2a))) (q (q (w 0x1c5c38a89410d1e 0x10b44db870f0e26 0x248c30e84330576 0xc5c2148e050ace) (w 0x177c73289b30522 0x13ec2698333055a 0x38b432180790d46 0x139403e8093036a)) (q (w 0xab660b896309fa 0x1b3411581511949 0x225c69f886d006a 0x234c3f288551076) (w 0x134c60b82ad0f6a 0x88c4b184e509fa 0x6d432180790d46 0xc7435f41518126))))) (q (q (q (q (w 0x1ccc1158cd717ee 0x225c69f812b0d9a 0x2c02156c8551076 0x1ccc5d48cd70336) (w 0x4ac28d86cd13da 0x1f744278df90d22 0x172c44887a91012 0xab665585a3055a)) (q (w 0xb8643685cb10cd 0xab446985cb116d 0x134c60b815105c2 0x1a8c4b184e509fa) (w 0x24c0da864300f2 0x54621983c28127 0x2b54396862b1ae9 0x32a0dac5c5091e))) (q (q (w 0x35b4080877d0d36 0x6d42e188631ba6 0x78444941b58b8a 0x17140da82ad90d2) (w 0x175c12782fb006a 0x1c2466b41b58b8a 0x6d445088770d22 0x17140b58622836b)) (q (w 0x21dc437886913be 0x4ac41688631ba6 0x18ac5c5416b836a 0x212c42f88510b86) (w 0x102c15641b5908e 0x102c46842ad85f6 0x5ac15685c5108a 0x18ac6e6416b836a)))) (q (q (q (w 0x231446e8293057e 0x23544358839112a 0x10cc4e5816a855b 0x151451c852f055a) (w 0x2a411d85af0bc2 0xc6c598808d014e 0xf2c2eb8c4b049e 0x139427e84d3182e)) (q (w 0xaac03e896309f6 0x190c03c80930d46 0x2a429788c682d7 0x1bb45988957014e) (w 0x21b447389411896 0x5ac41d88971a7e 0x13ec27284fd182e 0x24c35182ab12c6))) (q (q (w 0x387a0b5c64300f2 0x5ac45488b30b8a 0x13ec27284fd182e 0x24c155807d12c6) (w 0x1f603c8643134e 0x20b44338d9b0339 0x1e4354807c8127 0xbe42eb40798c86)) (q (w 0xeac4f9407d80f2 0x3ec2258a95159a 0x11f45cc856b14ae 0x22842e3889082d7) (w 0x38cc3178cf48557 0x59c13d8cde855b 0x218a17cc4f71b62 0x357a18bcdc11b6e)))))) (q (q (q (q (q (w 0x2ce421f86410cae 0xf4c1e885b31762 0x15cc003431d8c76 0x2dcc2eb435f8ae2) (w 0x2bbc03343b38ba6 0x98c42343d39886 0x97c425442990c6 0x20b2214c42904c2)) (q (w 0x10a621488311c9a 0x10b62dd85b71515 0xf4c297c0f31885 0x10341d1861287a7) (w 0x48612e81208a8b 0x13bc4c1459583d6 0x16be6da8e0e8b53 0x116622c8a2313f9))) (q (q (w 0x23f22fec5c912f9 0x1204011460384f6 0x2d5406c448188fe 0x6042cb460d87fa) (w 0x6cc0a346138996 0x393c01c8b370316 0x13b4139845b16ae 0x62e485898e828f)) (q (w 0x116e43f843510f9 0x188e43182c110ed 0x20bc430825f10f1 0xe14467425f862e) (w 0x20dc12a887e862f 0x10cc1988a38870b 0x2302318ca8f1276 0x16fc65f46419c8a)))) (q (q (q (w 0x1ebc468464399ca 0x2d6232bc8c70c93 0x196c361465f810e 0xbac10181a303b2) (w 0x221c08082a103d6 0x9fc139883f1136 0x1eec0b4824f0506 0x1dd433686cb0fd2)) (q (w 0x17642e089f50ede 0x29aa175c8ad09fe 0x9d450d46618bc6 0x17644a586250c5e) (w 0x196444d8b070d6e 0x1a0647884eb1cb6 0x1a0453c80d30961 0x23c427587610d6e))) (q (q (w 0xbac63a8ab681a7 0x232c479887107a2 0xab44c081530c4a 0xd046508b070d6e) (w 0x23c427580d30d02 0x235a069c60506a6 0x1b2c1ef875d0656 0x29bc1ba876f00ee)) (q (w 0x1764438824f0542 0x31bc42c85a71296 0x22f41e585cd110e 0x189406988e10b96) (w 0x23cc20e863b1136 0x54e46588f10c5e 0xa8453789d70eb9 0xbae20e8d84855b))))) (q (q (q (q (w 0x10c21bac5e31b45 0x278456589ad19c2 0x2b7451981250636 0x1dbc398837511d2) (w 0x235c156887105d6 0x10740a984d309ea 0x18bc31d88f31136 0x31bc42c859b0c4a)) (q (w 0xf2c47885cd110e 0x34c47085cb117a 0x107415641539196 0x1ccc18d8840855b) (w 0x1a444dc86cd1926 0x23cc2ef8d7d06e6 0x4ac00382cf055a 0x21c444d84470892))) (q (q (w 0x269c3548cd911ae 0x54c2e986a30f4e 0x31bc42c859b1196 0xf2c47885cd110e) (w 0x34c47085cb117a 0x1a8c4d38cd882a7 0x54c31c843f0d6e 0x22f42e688870796)) (q (w 0x23c406988e10b96 0x29c240818a81a7 0x13ac1a0894f0796 0x172447088bd110e) (w 0x34c47a85c50b8e 0x12c00f40d391e2 0x1bbc4ab4153865e 0x40406582eb8d36)))) (q (q (q (w 0x4dc63f88cb0816 0xfe42b6855102a6 0x93c438808d0152 0x20fc01a82711136) (w 0x9cc42c80d3115a 0x176413a894b1926 0x56c26581f7068a 0x23c46858c6318fa)) (q (w 0x221c2e388bd0796 0x171447084810b92 0x322c4d1437391ea 0x56c2658373126a) (w 0x12046858c6318fa 0x172444385c511c2 0x23d42e388bd0796 0x112607d803286e7))) (q (q (w 0x102c08082eb0199 0x110472388cb00ee 0x252c4388449192a 0xd4138889b049e) (w 0x34c4568275107e 0x7e42ec827310b2 0x29c1ff89350756 0x23c42e4888706e6)) (q (w 0x22f41e585c511c2 0x2ada175c8f50b8e 0x255c15b88cb172e 0x1d1409581290dda) (w 0xbac23a847d11ae 0x9d442c889b107e 0x21c4127827304e2 0x169c2d1894b0bb2))))))) (q (q (q (q (q (w 0x171447080d3115a 0xf2c47885c9110e 0xbae47a85c7117a 0x1a4436687331c29) (w 0x1ab401a817b03ae 0x4ac094889b107e 0x21c4163824f04ea 0x131461a89b90492)) (q (w 0x1eec05381f907fe 0x169c2d1881d0fd2 0x172444380d3115a 0x134c2e388bd0796) (w 0x137c46b84ed10b2 0x75e47885c511c2 0x333418281531925 0xfe472781f71be6))) (q (q (w 0x72c2688389068a 0x3ec32e800703a6 0x268a1b9c4810796 0x23ca1d5cc7d07f2) (w 0x113444d8b0d0542 0x1dc1018d4504e2 0x123c39b86d1040e 0x168c2698c930636)) (q (w 0xeac482883f04c2 0x21c4095859b0796 0xdcc003815d167e 0x172444380d303ae) (w 0x137c46b84ed10b2 0x169c2e288e105d6 0x23c447a85c7117a 0x175c3238d8a840f)))) (q (q (q (w 0x80c103823b0382 0xc6c24787370da2 0x21c40958c9304c2 0x166c003815d167e) (w 0x216426985a70b46 0x241441f83ff11ae 0x13b426f83730756 0xbac0eb88f101a6)) (q (w 0x22f41e585c511c2 0x23d42e488870b8e 0xdcc1d583ff0152 0xf2c2e4888701a6) (w 0x137c27685c7117a 0x75c47885c511c2 0x5da0e0c8f505d6 0x4ac13081290d5a))) (q (q (w 0xcda103c5a70b46 0x1c9c1ae841b0cfe 0x102c34e869b0d1e 0x99c03482fe8477) (w 0x324131889b054e 0x224026819b0476 0x21c43b1810d00ee 0xd418d8625040e)) (q (w 0x102c18c83230bae 0x90c11f8241107e 0x24144658023011a 0xe9c4f9814b07fe) (w 0xebc6a68347087a 0x10cc0e0805500ae 0x34c456881d0f76 0x22f41e585c9110e))))) (w 0x13b442c84d30b8e 0x120447884df11ae 0x171447082eb03ae 0x6991ea)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,477423346976653316),(1,1121528813870424245),(2,75868987556423630759583897),(3,13825851550),(5,945863686975029400),(7,75264524642085222445195380),(8,77682819084248041789997209),(9,188421),(11,3726584599003481112582),(12,67706044580958579404472373),(13,13423149193),(14,810733705035423890),(15,1026919682631073957),(16,9408767324130752495668),(17,13020446866),(22,616563055272628431878146506900),(23,596757225156455090229926371479),(24,8523427204578330206377),(25,8560329705973794463902),(27,11275534473),(28,13423018121),(29,1035941177416278210),(32,1153058409375244441),(33,13134604255219493412869),(34,32947139744644018567512068),(38,13691617436),(39,27179220998),(40,4722938488406671867926),(44,42540346781867655928599427993873162437),(45,15906611389),(50,76776087758511422699880611),(51,864779649745649816),(52,139654084681847),(53,42540184515161372647941853069813596328),(54,7748515315451224580245),(55,106664641708181),(56,631420452360492119442897518771),(58,7748506307153129291924),(60,16980582641),(62,9445872513900680585368),(63,106663500816533),(65,75264081893216304569229465),(69,1080978823360118984),(72,1396185707231764502),(73,23203947992911649976751783149428921049486690164788),(74,3137917),(75,152837888065559),(76,1711436584387616821),(77,1130539860945797249),(81,1135030266232348828),(82,58491184101237448147489262200865620054),(85,819742003801809042),(86,963857191877664914),(87,963870386017198226),(88,963870386419859607),(89,963870386419851410),(91,14429184023),(92,22971546112217694292983812),(93,628949711471096361875980615804),(94,6937153601551853363584978555387944),(95,316947711304155136021743534100),(96,129757876101321),(99,84630378686081858195890196),(105,16107774071),(109,16712007737),(111,9187446923243293974664),(112,77682671397713158010511496),(114,633898146159757123073441390744),(119,8117414156583860101268),(126,9482775003194067247254),(129,1121528813870031017),(132,1032512723410983764572995469362),(133,1080969475564880040),(135,1008911880453079196),(136,1008911880453062808),(138,619041959473772370093965615274),(142,819753550150434983),(144,172884213449413511115654800775025931632644),(147,93091568047714663261380649),(148,8458284770975044420168262655295524),(150,6308086909397407287122875363270697),(151,1315106069726691365),(153,125908242997417),(158,9372067511657896845438),(160,810742502202319010),(161,125355802558629),(162,1026919682362613922),(163,616563963442863275885301407896),(164,819750800968704165),(167,1724912746170302506),(168,1148554810352296031),(169,68916151302979138079752357),(170,1085496718316200105),(172,9408879931715770310831),(175,1035927981531660455),(176,1035923583082487970),(177,1035927981128999074),(178,131404995747998),(179,75264118804708954893262984),(181,633902378359545643134074142912),(182,76171514123194871542128776),(183,343041848581118838047849246756920898551864),(184,14020102025498824810556),(191,3383639),(195,101716705083529),(196,9187541524128665608361),(197,75264192600716640524058825),(198,136905372541112),(200,19608222563471559142808390156132360230),(202,9224435015573008916643),(203,1058459173606678686),(206,2231322579063310946032724212260889),(208,4683326652150604042144008434163504302058946564),(210,69787045954232404243156014271750520836),(212,1085496718383702214),(213,633898146676459636661975253163),(214,292188911736049736827395301414),(216,1071985918092066983),(218,628941246887232063485822935080),(219,633898146676441610717519790248),(228,8892389116999288594608),(231,2596462895357311828775236016726048),(235,1080992013539598455),(236,167129056116776),(237,35187660783622),(238,136904566972569),(239,1153060608599883932),(240,35667112162819391525134377),(241,864788446912544936),(242,1080987069898670284),(243,70126147164348934245490857),(244,69520245138269195536343091),(253,1126029112546607284),(256,11363464596172608667668),(259,4259600677931998500530919422763016),(260,1153058409979633848),(261,140204444623079),(274,140754200436967),(275,140754200363065),(276,17181909049),(277,3481897),(278,140754200436965),(279,1062977070778040521),(280,2629943),(284,4685909891719199383577),(291,38219828386053713248289521487857385624),(293,631424684154186520116147323030),(303,864791196094103609),(306,1153060608600244453),(309,42374213549945236149938798869202911394),(311,1008921229187940551),(323,2804193356520991358980),(324,14093889002891899494455),(325,140754200355045),(326,1121528814138859684),(330,767599597861852811832670355478),(332,11363716797751741489193),(335,1135030265761734742),(339,112163139592373),(340,9445881521099196866719),(341,1144031965982154816),(342,37783322642963597623730217),(343,767592345487589822659620749368),(344,1153060608600146101),(345,5192923331761425247986971185774772),(346,138551351550132),(347,32644723813290777065725993),(354,41875347351332479701162450521068027969),(355,8523364145388058042551),(362,139650863194294),(363,14429970591),(366,31133049917344037327937561),(367,76776087826061567611830441),(368,1035945574119956532),(369,13208400238713586335751),(373,139654084755575),(374,9187564045975294607524),(375,9482495752530923241638),(378,8302034746648737341625),(379,5213195827264927494593062068494472),(380,9187514502527948595369),(381,348490520573252322187859708124568977293336),(385,131956697178229),(386,75263565298804501731590297),(387,3383679),(389,9224430504276464787645),(390,76171551088753261007118531),(392,70126220951341723637317798),(393,1031449123667640470),(395,628949710548714122194229330044),(398,9408960997608574836929),(399,178125917454405),(403,9445872513898801242293),(404,1144006670704893992),(407,1026932878649893058),(410,1153058406085951512),(413,75566534727077540820066460),(417,1148545463832142019),(420,963883583378350274),(421,1035945575865450695),(422,2080894),(423,1035952723227951303),(424,819753549076562071),(426,1638472),(427,1085497268072390820),(431,140203773485214),(433,8597182655677521797317),(435,943348092852287876447051620393),(442,5172631014103618509052995293323432),(446,77379554481075716596400280),(448,6652887870543385884661207292510214),(449,517287686327816540498748520280459843780612),(450,8264961083723387183157),(452,4827785482279489260633876944142482),(458,5192923331761425220963724288237740),(460,70126146975197200005791908),(462,123159329726664),(466,1044962122311262411),(469,69823694298985043343106194),(473,77380440019358050065744024),(474,1414199006632255530),(476,1135030266232406189),(480,1035941177416278213),(481,1148554810352296158),(482,136904567234744),(488,14430134434),(489,5192891137763953246605553314554008),(499,1121495823286452360),(500,140754199945369),(501,6287839159696487450271156013514790),(505,2109625644049796111800783270625302),(512,77078208528447039115813014),(513,9187302806956109193367),(518,1153052911347556512),(521,170160791926438952717994361940140217565234),(532,864790095777169465),(533,1080994218402095276),(534,1121523314969731241),(548,8560329705974935437503),(552,945824880326262678114427183193),(553,8449626706489828999316),(555,136904567087273),(556,21269615559049535142277857349801869337),(557,1008923976489754678),(562,557140121178913982342218580117),(582,1474612),(585,2596457949339478399314549094629412),(587,125907638993091),(590,71637525831346041698820274),(600,127008023060630),(601,19608222447092197873896612441937330184),(602,28318010490767142661187494849865115617920892846084),(603,6198790603742216781847),(612,1085498367584018630),(625,8560226109437798318232),(627,77077913371531910118367390),(628,75566387153118903494156440),(632,1085497267938148553),(636,89468923177520469366997009),(649,1071986469458493610),(650,9408970018003714105542),(655,292188911736049738476662743078),(656,38690238395628902490218541),(663,633897843965326324048529449119),(669,125356406186101),(672,132506655170765),(673,72846562326921515114037421),(674,633897541733871420940454445208),(675,1121528813870047413),(676,136904298733751),(677,1139536612960870563),(678,1135039063399416036),(679,132507057823900),(682,9298240007367613317285),(689,132507192058014),(695,1040457421293019305),(701,123709152469149),(712,76776087826061568215875768),(714,21104029962086610243610200223252529156),(716,70126220951341722899071142),(722,15790944407383320444981),(724,140204444623077),(727,77380440014875344246218905),(750,1121524415689392192),(765,8560320634445524934677),(766,38690312124036958608859158),(767,35560499976020426369694405743488606233),(769,9187293798107788370068),(772,1121528813870030941),(774,4543792128910556670620391628243080),(777,5192893617573409778599407530746025),(785,9371810779533182165044),(792,945894396807562521607647592551),(794,14020102025498824769601),(798,9408924975959052574910),(799,9408924972110560370878),(800,1135032464785186902),(801,628949710917721081049976316015),(804,9371999954910009155680),(809,26105397252),(810,9408924972660920434854),(811,9371999958216127406176),(812,1148554809747972279),(813,26642268164),(815,67706930276905385960087688),(816,1153061708111732919),(817,69219341984065531151794349),(818,8523224525002509672598),(819,8892375605650315206863),(820,3449129),(821,1121500773102297238),(822,3547457),(823,38388006990271437697941569),(824,1747438439814529028),(825,3121463),(826,1783467236833492996),(827,115461787800168097540653121),(828,1823999633479827460),(829,15643370463039981240370),(830,26105479174),(833,15237542093418371104818),(834,15532689998597723930674),(835,108202919607636519910301769),(836,1153058409375342745),(837,15385116046008047558706),(839,3481929),(840,1387164214929825833),(841,3252503),(845,3449113),(847,3514649),(849,140754199961753),(852,140754200043703),(855,3547433),(856,118211594526868),(857,16712007809),(858,1153058409173934249),(859,140204444549345),(861,10920940896786378424337),(862,15790944415629657653298),(864,12655029437850662215733),(868,9408924972110828871846),(869,3449141),(873,2924855),(875,3449143),(878,3547447),(879,136353804632183),(881,3416379),(883,2393611567964845825529315489890340),(884,77379554490082915851157656),(888,2596462898379958297593651799719968),(891,139104932602039),(892,51177630758183625724339971254151856132),(895,3449161),(896,1121522214786859156),(897,3449175),(898,909835989534924979),(899,14430011540),(901,93700016026269977133449303),(902,316951037252296291032754626622),(904,14093889002891697987639),(906,3514711),(908,3416411),(909,15385116046008047517746),(911,8438014772809316078122405770747954),(912,1008928926440472727),(913,42540001953665783165231753819929641096),(916,3514721),(917,13208440772759499882534),(919,316941969976585269987894550553),(920,3449189),(921,3481957),(924,1035953272043929705),(926,3449191),(927,3481959),(931,3416427),(932,3481963),(934,139103322128532),(936,14093884498193632993367),(937,2576175524320657438197634274738180),(938,1720444884563533889),(939,37782916823603373620502569),(940,13134644787066249257001),(941,98967523492005),(943,14020097521897586565173),(944,136904701452472),(945,68915560935102388437794964),(947,1073790980),(949,8707908163813707784348),(950,616563056231863628959669493896),(955,828761847977156744),(956,9187505471133934075928),(963,11363757354887600840745),(964,140754199847065),(965,14765711508),(966,136904768397481),(967,93696104744503220824875030),(968,1121496924676415527),(969,693273021061307823869334331412),(970,1540300897455366166),(972,9335110974768318030050),(974,9187311813598091051032),(976,8486367000222912290855),(979,140754200338633),(981,108203546810446375008264233),(985,1835104),(987,11363716797751741530117),(988,128649974612012),(990,13154590867),(991,70126220951346671708127383),(994,70126147164355531113824418),(995,316951037731938666243884040242),(996,75566534713553545113993383),(997,94003354556004345949380670),(998,6490987639850473942446951000186940),(1002,96718751605168340300398617),(1008,1153061708111864023),(1016,31905163743082950008709104498356502620),(1018,871548477895258300936769609801),(1020,125908847050953),(1022,42540184515162581979670905412962877610),(1024,2810198823742516736724860461160972394880204856),(1027,999917328870596761),(1029,122060220588185),(1031,1062977070777835684),(1033,1153058398099668999),(1035,968378385838825619),(1037,96718751605168340300275737),(1039,693275741144456008227447054358),(1041,1121528813735911607),(1044,316950432568012046783952101408),(1069,940929335256658253912450940973),(1081,76776087821557967179022454),(1092,126458199982199),(1111,76776087826061567611805865),(1119,139654621479031),(1126,1400689861379940414),(1132,138555109965941),(1137,812120101089475198925517692953),(1141,126450682921004),(1143,8892375604549326758044),(1148,945856920660845021241768067166),(1152,125908175839380),(1153,792320315380849830560816078880),(1154,968389381894627481),(1158,14020102025498287677493),(1159,2596462901704762542436816211296294),(1160,3383607),(1161,30528181089079712802717700),(1162,342297762009759748),(1163,1769956437951381508),(1164,75566645434563579096678556),(1165,1148547113099608242),(1166,767558491468922935149192429609),(1167,93696436884977388666372121),(1168,93998041227164627107242025),(1170,1126025815018365091),(1171,292184982321267083415828897817),(1173,14093884482798926438455),(1174,14020097521898660306997),(1175,9408965514404086792414),(1176,1387177408465379364),(1177,8892375604550803161244),(1178,14899929238),(1179,1148554809278111897),(1180,1144052852139499615),(1181,13208440772759567261766),(1182,3383655),(1183,125357950304453),(1184,3416373),(1185,136905372795105),(1186,136905372786913),(1187,136904768757953),(1188,1121496924677259414),(1189,136904768413877),(1190,1121528813937238197),(1191,14430027926),(1192,26575241222),(1193,3416421),(1195,11806488217657465544729),(1196,968389380887748679),(1197,4612176969611717165060),(1198,3137879),(1199,108203214755541699464314918),(1200,140204444549313),(1202,1121527164602982598),(1204,140754199961769),(1205,1044962122512498852),(1206,1085496718383685828),(1207,136902688022697),(1208,1148541614467727510),(1209,140202833797270),(1210,2941257),(1211,1572928),(1212,14093889002893308862526),(1213,38690312223134294500425778),(1215,128452722234086737939316774),(1216,136904701288617),(1217,140204444623080),(1218,1080987069898653895),(1219,17181909097),(1220,1153058409375342773),(1221,1148554809747972277),(1222,128454456228003824288448520),(1224,137454121558163),(1225,1031439776073744532),(1226,136904701681848),(1227,140754200043701),(1228,16711614569),(1230,3416445),(1231,240),(1232,140204444229813),(1233,1040435979809480854),(1234,1148554809680863401),(1235,140754199961781),(1236,1044961022799651021),(1237,9445881521098727342287),(1238,14094467229),(1239,569517405213664151447910146197),(1240,136904768397465),(1242,140754200043689),(1243,103366958029716727928602697),(1245,138003609215126),(1246,633898146454999612642135916720),(1247,1135030265494208708),(1248,2353024463720846170076555086585881),(1249,14020102025498220863548),(1250,17249018049),(1251,140754200436937),(1252,13135203309295204466693),(1253,128658297356387),(1254,1720445434923245630),(1255,8458284770975044420168262655295529),(1256,14093889002891899494462),(1257,321039298339051170809875512257955733936075491651010568),(1258,8781695141208057634985),(1261,103366367679854926216224793),(1262,107599010100150317097787465),(1264,1121499673590669476),(1265,11437512786193838170134),(1267,762639979686937866331388051510),(1268,11437373172956055117849),(1271,1148531167630713006),(1272,1044962120432017571),(1274,14020102025498824900705),(1275,1153058409375244457),(1276,75264192600692998406480008),(1278,103366625961301253300871193),(1279,1135024762365378655),(1280,2810167),(1281,316951037768863681239036125257),(1282,3137847),(1284,108202919607636519910039593),(1285,923336890933092514),(1286,9187518998432739565704),(1287,846777897163571353),(1288,4686036009553343471669),(1289,1153061709118554175),(1290,11363716799950966136868),(1291,124523639357698870430048292),(1292,636377956280511531664539386039),(1294,2596457949339663019897467078934560),(1295,14093889002893308837953),(1296,21270183520991728310888555864236900393),(1298,596758434119163686108693807280),(1299,103670111835338168452448288),(1300,2596388618048186531750178678300697),(1301,591806673925196236353848246467),(1302,127008492937417),(1303,9445881521098324631727),(1304,3984960646212582023209),(1305,107602884010984687216140356),(1308,14899929286),(1309,9335174021314206367904),(1310,1153061709319880926),(1311,14020102025497213935669),(1312,9187550532427633672358),(1313,13171538274111136899113),(1315,1126024165750923445),(1316,127245013962608825571139634),(1317,314474553264195515285078712342),(1318,136905372770488),(1319,136905372475573),(1320,136905372786881),(1321,140204444229816),(1322,3137817),(1323,9445881521098995851486),(1324,1121522216397775029),(1325,1148554809949479105),(1326,999917328870596767),(1327,1148557009912447198),(1330,1153058409979224233),(1331,1026943868732211293),(1332,1753174),(1333,9445881521098995720375),(1334,1396172513696210985),(1335,14020088499305169035317),(1336,2617376772),(1337,4868352776762408221898211360702600),(1338,6287861445035046199323214892630020),(1341,46527523607450067371303857415751122964),(1342,819738699427684393),(1343,1062977070777606307),(1344,819747501359243321),(1345,126458199531639),(1346,9187325326054764462228),(1347,115459500142646900101660766),(1348,115459500142646900101660782),(1350,999917328266600627),(1352,93697912764109926076661782),(1353,13154017301),(1354,9445881521097116483766),(1355,1153058407294967977),(1356,564565342529852251021092044888),(1357,93092785762510957781098546),(1358,232759326963731764562383650841),(1359,12618144968447101689926),(1360,9445881521098324631742),(1361,132507057873052),(1362,127243722429311588778786852),(1363,9187564044323543351360),(1364,136904567095465),(1365,292183168932461100278200188953),(1367,137454725652658),(1368,1126025815018348707),(1369,1126029113553232035),(1370,1720445434923302967),(1371,1135039063198040173),(1372,69955288796948730764660845099535466578),(1373,9187537021625664159913),(1374,139653010841695),(1375,139650863120447),(1376,115460902140262185182421086),(1377,1053965466496483421),(1378,871548476862227120910104010777),(1379,1148531167496429742),(1380,9187532492732100952104),(1381,14765711556),(1383,124809335308436),(1384,8818561578617231671459),(1385,8892362092099029729436),(1386,76775054497614274967289972),(1387,103366625961301252495564825),(1388,1013428127551529110),(1389,1044957722989633672),(1390,107599010113662215692558372),(1391,139653010866271),(1393,2031632),(1394,248),(1395,963869282814124084),(1396,1008923976355536948),(1397,126034870648900675319775282),(1398,2393611564942162283058425892487221),(1399,77380107905923623541080221),(1400,140754200043673),(1401,136904768413849),(1402,1153058409375260825),(1404,9187541525228378931364),(1405,1711438235534401581),(1406,1026943874704900191),(1407,136354475982943),(1409,138546786729990),(1410,1148554809949610209),(1411,140754200355017),(1412,136905372786872),(1413,126034870648902874477248562),(1415,125732638923754648883216406),(1416,89468922835185321613008903),(1417,2393611567964845825529315490037810),(1418,1884262),(1419,1490998),(1420,77380107905922523895234720),(1421,1049464071194730693),(1422,2064508),(1423,125351037075500),(1424,316950433269051373079478550602),(1425,2576130970268040995880819868975174),(1426,136904298733721),(1427,163834346430501),(1428,1026938371308290143),(1430,35062649253004380356386857),(1432,1035946125218586774),(1433,1085496718383702182),(1434,136904701190297),(1437,140204444229785),(1438,69293230350460547000931549943555727458),(1439,1121500773102297254),(1440,14020102025497817817133),(1441,1121528814138859716),(1442,11474406302381622575154),(1443,77380661420842973612327070),(1444,9445746396615687774361),(1445,12654997923099033878578),(1447,70126184003808730751205512),(1448,1121499673456427161),(1449,130307900350620),(1452,67706930276891641863372936),(1454,287235338411634318054015967282),(1455,136904298733749),(1457,93696436785893249061896230),(1458,1148557009174143198),(1459,1153061708313116883),(1460,1148554809278210201),(1461,8302034753245807108281),(1462,130870573657116822674391062),(1464,1121528811856863385),(1466,136904701313193),(1467,12215287859),(1468,1873550777138995225),(1469,9335178538108912935093),(1470,9408924972110828609702),(1471,38388006922709195003633705),(1472,1153045214564843613),(1473,9408965510005838586039),(1474,3121473),(1475,11843386224801097809980),(1476,69520023853916902279889046),(1479,14093889002892570714174),(1480,77378373754333815150731415),(1481,7932955736241568268447),(1482,8855513644349823500479),(1484,1153061708111863998),(1485,136905372475561),(1486,1008928926104912072),(1487,9408960999806121476265),(1488,314465182982266348834113527833),(1489,14093889002893308969047),(1490,1067478469435760834),(1491,6288116494233228545185136960225321),(1492,16980353196),(1493,11437801045707048001543),(1495,314469112581547954985826164777),(1497,140202699579566),(1498,762641190346931586011935211573),(1499,136901614280841),(1500,8744675526429528965284),(1501,1044961019980849315),(1502,9445881521098995540143),(1503,1153058409979240617),(1504,120960373399705),(1505,137454121312403),(1506,19608465940004077581156766140342878233),(1507,75867179559304133224939672),(1508,1026945523302072517),(1509,14093889002892570714209),(1510,13134644789265474297892),(1512,1153058409308528824),(1513,9408965514402811355319),(1516,1720444883153985591),(1517,1400689309610680375),(1519,1540284404713578521),(1520,117659958689843),(1521,93696104703966975753502742),(1522,1121528813937238169),(1523,136904701305001),(1524,108505445994246182942326806),(1525,93696437024588977114882086),(1526,1711438235534458933),(1527,815249400431673497),(1528,1121528813735911605),(1529,11437512781245968597014),(1530,116012302827723),(1532,137454121836722),(1533,567629871837675358611850326545733700517970),(1534,1121522214787014809),(1535,1153061708111732943),(1536,1153061708111470767),(1537,11806479210458210820121),(1538,792339660297410452470301990964),(1539,9445881521098123174039),(1540,5192928283521324094551494101565622),(1542,1144046262788341919),(1543,9187347847901124804659),(1544,1004412131129745566),(1546,8781695141208057634991),(1548,13691871431),(1549,968380583385489559),(1550,8634112153374935605300),(1551,1071983720276762790),(1552,93700237387198861648117847),(1553,864779649745617045),(1554,963877533245440151),(1555,1144039664710877279),(1556,13208364209366677250121),(1557,108202661326181395658629161),(1558,1121502422168313908),(1559,1044961022799659209),(1560,75566571647587285130903714),(1561,103366958043230825345597513),(1563,15101305004),(1564,819742003801809045),(1565,1135028615018684588),(1566,1135028615018684581),(1567,136905372737737),(1568,6247546713595395000950996790067250),(1569,77380107905923623541080224),(1570,93696437020085377554636822),(1571,1031449121452785831),(1572,8486511180284925648935),(1573,8486470657790595989656),(1574,7748509414677528621455063145955422),(1575,1031448023820239004),(1576,1121495823554912392),(1577,1540287703919812681),(1578,886425521060897536190032830515),(1579,115461787854164013800415294),(1580,950362887616233629),(1581,9445881521098727080111),(1582,31133455745716408388345897),(1583,8707894651363544965283),(1584,1153060609606951093),(1585,70126220951342273326072006),(1586,1728598),(1587,139104932946113),(1588,16980582569),(1589,140204444623049),(1590,136904768413865),(1591,136902688039081),(1592,136901614297225),(1593,136905372541121),(1594,127008962658505),(1595,1031425481885638804),(1596,123709152395412),(1597,140202833862830),(1598,1040449724778561682),(1600,140201558548671),(1601,37783211944467164469592089),(1602,8781713157804114108586),(1603,75264118597542821405933727),(1606,1558357077809397842),(1607,1148557009174143183),(1608,14093623365),(1609,945863685968167058),(1611,107598788757237480561221673),(1612,13020618931),(1614,118210654806169),(1615,6936804533563641110676),(1617,1153045213423902880),(1618,732891939054790169103742320648),(1619,9298240007367613456556),(1620,8412724221584354345055),(1621,139653413519479),(1622,1144052859924906113),(1623,1144052859925168257),(1624,846823530906780079679110570066),(1625,5152326321277027796469896989884454),(1626,1126026914529951907),(1627,945858734049718605652673159230),(1628,9372081019710214209631),(1629,1121522214787096729),(1630,9224435015574619766959),(1632,7261682063567330876760837795414116),(1633,8486511180289757937703),(1634,6490940593293536069464616661205054),(1635,7261682063566814223793992525217878),(1636,9371954894725687779380),(1637,1148531167496429731),(1638,1130496976099770531),(1639,126456052047991),(1640,9445746397716004724889),(1641,38884584395476322235480289330435260516),(1642,314474553264218049226805157913),(1645,139653413257335),(1646,8412580087704446599229),(1648,138552223989949),(1649,1080987068757188733),(1650,9298212981914779746415),(1651,963883583378350277),(1652,136905372475575),(1653,138553767395445),(1654,628949710696333104182169960566),(1655,828762948898160788),(1657,113812339941558),(1660,41543162098845817585492204413221437602),(1661,1144052858851164289),(1662,628949711471168437062875930805),(1663,940903345712733296570326089820),(1664,105565196886077),(1665,824258248618221716),(1666,136904768495769),(1667,1031424932129874068),(1668,995395035397914781),(1669,1044962122311327951),(1670,1144046261781397633),(1671,1135043460573167745),(1672,9187564044324349452482),(1673,1008906380612722742),(1674,1026926280371372095),(1675,115461405778073),(1676,122060220416150),(1678,106663500767381),(1679,131954281726015),(1680,6937153597319948578877451872649270),(1681,767592345487634866357978972216),(1682,8265006119721876037656),(1683,6937153601551189208745129422815314),(1684,59487618320241413441401022964531200087),(1685,1035933475935141951),(1686,8486470657790662926487),(1687,6490995065678759820905995803025514),(1688,1126024165751013559),(1689,114855037223832386125332572),(1690,824256599485063327),(1692,1135039062526656641),(1693,1035933479626129471),(1694,619045283687622302266452934804),(1695,93095774639526633083830374),(1699,569491108309670555356087484476),(1700,8486367065098930667583),(1704,9224421501476128989362),(1705,7748459894053642657207494244221022),(1706,767592344971126032294111789128),(1707,138554573095029),(1708,4706091025564679449181886164041894),(1709,9445854494553026257077),(1710,633897843965326324048529186967),(1713,1616848895437365289),(1714,5111736737223203133564500877213794),(1715,9445881516150320914622),(1716,1040457420286271559),(1717,940903950175643103884913459292),(1718,945844225094776429337966788660),(1719,123157382692915),(1720,19608465962291833991572069605225938982),(1721,1080994217730908366),(1723,940910599267759072385698594840),(1724,13020602547),(1725,9224430489982008205461),(1726,9445881521099196784815),(1727,77380661380303428932599990),(1729,628943061456553106148674142260),(1730,114856808165306657770733660),(1731,623997346445266222128456769692),(1732,1080995317913796767),(1734,1035953270701187124),(1735,1396163717603188761),(1736,38386973733879541745991718),(1737,6288126397753543026389018359554098),(1738,93700606322080336913023079),(1739,93700606493222621251174518),(1741,9371999958213174616116),(1742,9371999949412451016790),(1743,878301993499820183),(1744,569514685130579030681337397399),(1745,5071218966085360156933259036893352),(1746,115759000938956105846145046),(1747,564559297605601783394453438615),(1748,8449631201841978343589),(1749,628941246444456140531905126452),(1750,819738698890780713),(1751,9445746397715199680671),(1753,112162870960284),(1754,136902687924377),(1755,864774695164502069),(1756,1153058409375260853),(1757,76171182081800995752820888),(1758,1121522214786998425),(1759,9224435015574619766949),(1761,1153058409979125913),(1762,41875022619831069481027216334484217918),(1763,12655042965142554468407),(1764,1080990367829262441),(1765,93695551328666912121307158),(1767,2596462903820604245337080620056601),(1771,11806492703664571351057),(1772,9408965514404086341807),(1773,15348267599905558347841),(1774,1008928926440472767),(1775,28413003779759010407178265),(1777,125732085710593518691868713),(1778,127243796468512554440122421),(1779,76171514145678780992651318),(1780,9187509997278986649769),(1781,7261672159442037112016972511215714),(1782,1035945570563047519),(1783,1148554810351853737),(1786,93700163600222567883661412),(1787,9445881521099197112479),(1788,529896371895068790510588829782),(1789,7261682063567183158675467857035337),(1791,136905372278937),(1792,93701049043938105942311015),(1794,631424987086833893899190780062),(1795,7084306385671010312231),(1796,9445881522749269983391),(1797,1044961022799544493),(1798,255041945254959779763485745177),(1799,77380440014875344246472857),(1801,1121528813467279513),(1804,1026920782679015475),(1805,767591741024680021946532659262),(1806,1121523865665396945),(1807,4665518769951173672109284822499400),(1808,1044962122311393487),(1809,9298023804342151118911),(1810,136905372377257),(1811,1121528813937238199),(1812,1121523314298626201),(1813,75264192600716638376313001),(1815,255045269985431156882185461785),(1818,8486511185784699068518),(1819,38219645809705563672320320992006635570),(1820,37887541585330514138917159141991063617),(1823,174245343444439916780182617542022339493910),(1824,75566645434564679346725034),(1825,616563661248256823829464424600),(1828,1058473471150538953),(1829,1008921778138128542),(1831,1126026914529992867),(1832,9408965514404086735070),(1833,1148554810352263352),(1835,1040457421494452397),(1839,1053942375476895807),(1840,93700237531319549295919200),(1841,1153058409308135593),(1844,1126026915805282482),(1846,9187509982985335316633),(1847,1121502422235496605),(1848,9187509973639486652573),(1852,11437949669445170823223),(1853,794822492068387872617294921783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1866953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98c12282c71135 0x102c53d410d849e 0x28ec34f80771196 0x2f1c39a83dd0bca) (w 0x123c1cb83910a26 0x2c6c49f8ba502a6 0x22b42d1859b0636 0x137c46b84d301a6)) (q (w 0x43404683450982 0x2164405883f03ee 0xb1c44d823d09da 0x1c0e58ccd024a) (w 0x393c1a389350152 0x172444381d718fa 0x1a451c84c50796 0x238447885c7117a))) (q (q (w 0x43617588f50b8a 0x17dc09a8c370ca1 0x33340868acb1926 0x8f416381cb0bae) (w 0x31f472784c51016 0x1c1e582eb03ae 0x172444389350152 0x23c40348a39068e)) (q (w 0x171c45e85c511c2 0x741ee410d91ea 0x324c58d8049072e 0x28e4262810d167e) (w 0x137c0eb80691016 0x238447883cb05d6 0x221c2e388bd0b8a 0x2cfa00ec8f50b92)))) (q (q (q (w 0x7e41c44069898a 0x3ec182816503ee 0x4364828347100e 0xc120a9c8170755) (w 0x54c07d810d0b72 0x9d44038905068e 0x16ec33283d0821b 0x28613a80a1021a)) (q (w 0x4360d282a11549 0x2f0407084610eed 0x18bc2e940e184fa 0xa840f58a2082a7) (w 0x7ac09586e682cb 0x4ac3418a168337 0x4ac08641c183d6 0x180421781de83af))) (q (q (w 0x95c0f581d683bf 0x59612b816483af 0x18e40fcc41d1195 0x58e08981628477) (w 0x11bc12984d7139d 0x2e94287424183d6 0x340a121c93f061a 0x32740594267810e)) (q (w 0x9f43bb80f10f7a 0x3841f442c787ce 0x36cc10e40e18796 0x1db40fa832d141e) (w 0x3c416380e10166 0x6c628877707ce 0x22a059c08704fa 0xb1e233846b0886))))) (q (q (q (q (w 0x17342398b0b1bc5 0xbfe19983c905d7 0x16e4124811f1711 0x21745d08842860b) (w 0xc6647d888b1182 0x2aa219bc43710a1 0x2734691437384f6 0x1dbc3b486d7060e)) (q (w 0x1b5c6cb43898bde 0xeac3be86768757 0x10246ef43ab99b6 0x16841d58e3687cf) (w 0x93c14883890b3a 0x126c25085d918b2 0xf8c3c5857b11e6 0x109c52c83730106))) (q (q (w 0x32b409e80890a36 0x126c4d64083957e 0x39b46dd83cb0ba6 0x20e04186510f4e) (w 0x14b404181f11ce1 0x26b2041cb530a6a 0xa9c2dd82210942 0x2240418e6f04ee)) (q (w 0x1462041cb530a6e 0x178c0cc80070ae2 0xb3c3e4826a827b 0x1cc0118315027a) (w 0x12745dd8c871712 0x16f46f4853904da 0x1ce23b80830bc6 0x4f65a98dbd1cd9)))) (q (q (q (w 0x6664c88aaf0045 0x11dc04185e31776 0x21e4706888e84d7 0x225c44888311096) (w 0x18742b98c7a854f 0xc5631c85e30c3e 0x48a1b9c6b70105 0x57c0cc83898272)) (q (w 0x11dc2f185730a1a 0xdcc1e58dba82bf 0x14d4296826b04ee 0x11dc04185e30b7a) (w 0x65a09ec13d00e6 0x187430d851901f6 0x2a545fa815f0332 0x14dc23b85e30b7a))) (q (q (w 0x4f424e85d104ee 0x1cc23b8de90106 0x226c68f8c8280e7 0x20e47988cb107e) (w 0x20c4425825b10f1 0xaf4641413d9502 0x2d4c044890082bf 0x7cc0fa80230b76)) (q (w 0xb445a3407380e6 0x20ca0cbc5e31802 0x34841f889b7011e 0x3620fac8891a4e) (w 0xb1444f426b810a 0x2be5e180ae86e7 0x1aa21d5c52d133d 0x40442143f98c76)))))) (q (q (q (q (q (w 0x27ba20dc8cf113e 0x2ef430d861f0ae2 0x2182213c5e30c76 0x388c47d442f8c46) (w 0x110e2e08870887b 0x219a230ca031181 0x10d446044678792 0x15145b2446b919e)) (q (w 0x2405644818c66 0x2600480aa815b 0x8a055c3cf0045 0x29c011407b80f6) (w 0x8e0408022814f 0x2e8a040c3cd0155 0x7cc30140ab8b8e 0xe260f98388879b))) (q (q (w 0x24721e7c5cd124d 0x1724508448f8b9a 0x12766bc8da68937 0x4b205fc251017d) (w 0x189c6e7412d89b6 0x13162e4890e8983 0x2c8a268cccf1aa5 0x172c0c8450d88e6)) (q (w 0x116620384588323 0x592249c5c10925 0xf940fa41658b86 0x7600e8cb283eb) (w 0x35c229cc1eb1c7d 0x170c0cd45518b9a 0x7062e181c08337 0x12d20b7c13d02dd)))) (q (q (q (w 0x88c73d44b58b9a 0x24e049886c8adb 0x1be2086c5c10219 0x177c30e45d18b86) (w 0x2d4c3b545ef8c5e 0x180e63d861e8bef 0x252c539845d1471 0x2c1c50684eb0682)) (q (w 0x30e222ec96f006e 0xd941ef846901e2 0x10fc31c83fb06c6 0xd8e1e586b712e2) (w 0x2432311c43f07f5 0x534262436786ce 0x197631c8e0e8c67 0x13f412f89431001))) (q (q (w 0x1e46ff8e251736 0x19de13982de8ccb 0x102419986fd0701 0x77c19382b08703) (w 0x10d45138c5283bf 0x1dc59883de8563 0xc9e06580cd011a 0x1f631c85df00f9)) (q (w 0xac233fc637177d 0x11e40114681883a 0x79c6838bbb0d1b 0x12ac0258da883cf) (w 0xcac6b981e5045e 0xc4e053831283cb 0x250a255c0a71661 0x65c18a469589de))))) (q (q (q (q (w 0x1a8627a822e832f 0x502353cd790b79 0x2acc01146bf8226 0x1b3607b80ac8d87) (w 0x8a368c2451292 0x7c472785bd08fe 0x7c40ad86d088ff 0x3dc61246d184da)) (q (w 0x9b40f882451292 0x43c3228ce08dc3 0x1ddc04e804d05fa 0x6c06e81b918a2) (w 0x1a8c043826716a2 0x9b43b081f1166a 0x37671480b2813b 0xdac1b7833f03c9))) (q (q (w 0x2dd2087c4df0656 0xb240b541b984fe 0xc217ec7e11732 0x2864583403184e6) (w 0x1914583433f89d6 0x1bce63d86208dcf 0x1a8c628864b16b1 0x193410446f9810e)) (q (w 0x22ec28e88b68dfb 0x149428e8b1e8e13 0x235429487b88a4b 0xd1c01747358a4a) (w 0x256c46a402f868a 0xd1e40887b10fc6 0x2e4a39bcc6d0cc9 0x1b041f647458b6a)))) (q (q (q (w 0x2a7a360c3c9083a 0x148c46a475d8b8e 0x1b6239ac7350a4e 0x404340476592fe) (w 0x9d41368c4a8edb 0xef41cb837c8eeb 0x5c0bb40498092 0xef61cb8bc886fb)) (q (w 0x1c8a3bbc44114b9 0x6d442a4187830e 0x9d42ec84d306ce 0x2562391c6a30c4a) (w 0x2374660893b0796 0x1cf439188d511a6 0x189439a890d0ede 0x9d42ec84d30d46))) (q (q (w 0x1a8c3128d828e47 0x22842e280188f4b 0x1e9439187af912e 0x13f400d86f90a76) (w 0x63431286370c96 0x1a8c6748b090bb2 0x1934578472384ea 0x21241b388608f4b)) (q (w 0x175c3128dff0166 0x220c26a87a510f2 0x21ec44087351612 0xadc3ce47a58e46) (w 0xa0c13e88791092 0x1cd443d87a50502 0x22044428471016a 0xd9c3ce47a58e46))))))) (q (q (q (q (q (q (w 0x9f444184d70f77 0x370c2ed82251092 0x1eec42447bd816a 0x63405a828304fa) (w 0x21e4635888d0c52 0x135c42447bb96e2 0x1f0658488831b6a 0x2c8433e86f5063d)) (q (w 0x1c1c1f1845b0832 0x80418d85ad00ee 0x1cc436584910406 0xa84496812b0ede) (w 0xa0c13e88490f3a 0x192c3dd87c1049e 0x223443c86290f7a 0xd4c27d8c6b16e2))) (q (q (w 0x1f5c2df84710f4a 0x1c8c44088850ffe 0x21e2100c735016a 0x176a18fc8830eda) (w 0x254c59e44918c96 0x161423446f58b7e 0x367c16b80f10c7a 0x10fc6bf8a390076)) (q (w 0x31ac4a2864b12e6 0xd41c047079306 0x2e0c1d787208703 0x161c5c843af97a6) (w 0x91c0b08621015a 0x92c1d785b5048a 0x193413880e50592 0x33a458b40e589ca)))) (q (q (q (w 0x1c8e27689d4875f 0x19a3b6c4ff0d6d 0x383c5778c4304fe 0x18e42eb86b70a02) (w 0x180e62d860280cf 0x12fa28fc14d0a3d 0xfae2e5814d07d6 0x180a3d2c381114d)) (q (w 0x96c43046038c72 0x22f23ddcdad105a 0x7bc5a547bd9962 0x238444387bd08de) (w 0x339c4b547bd9112 0x15845be896502fa 0x2f120bec47509be 0x14f42bc47c18b9e))) (q (q (w 0x28f41e983950dce 0x2dec03c893718f6 0x2d7c4d385df152a 0x1c1c45b43958c72) (w 0x271c46988a705ba 0x20e45af8895128a 0x214c4d38881126e 0x235c31c85d704f6)) (q (w 0xace21282b28a7b 0x17d435c85230325 0xed448a841f0cb6 0x26744a086e3024e) (w 0x234c4298df50daa 0x204435b894509fa 0x225470c87b10fc6 0x236c66e8ceb10d6))))) (q (q (q (q (w 0x345429e88d700f2 0x31ec6ec88d6824f 0x64e31c81270c3e 0x229c3bb8b5d116d) (w 0x271c00388d31396 0x134c46b85690ac2 0x16cc2ef86b719d6 0x49c0f68639032e)) (q (w 0x64c2ab853d10d6 0x108c68888d68327 0x2b468e83dd07be 0x1bcc029824d184a) (w 0x1a8c35b85b50b66 0x188421f81270c3a 0x1e922bcc6390326 0x235c2e589c70e36))) (q (q (w 0x15e40ae88d31396 0x134c139877910a6 0x22dc35b85d70792 0x18842f7843f19d6) (w 0x204422781930de6 0x18e40cb82230fc6 0x14f4435812703da 0x1bcc2b388d682bb)) (q (w 0x18e40ae819380ae 0x15e61dd86e882bb 0x31ec00386a311ae 0x49c0ae82cf05a2) (w 0xbd452941278c72 0xb340038c7b0776 0x19cc70d415d8596 0xe7c20c83fb0bea)))) (q (q (q (w 0x175c5b482f516d6 0x33ac46d8ab70536 0x21ac31c8a5f16ce 0x1c16482bb0a7a) (w 0xb2c63d8427059a 0x294a339c12702ba 0x1c339840d05e6 0x49c31c82cb059a)) (q (w 0xbcc31c819285e7 0x17d420785088327 0x1cec4ce87471616 0x234c4e585cd1412) (w 0x41c003440f91aa 0x251458385771886 0x236c1a3829b081e 0x21ac2ef861719d6))) (q (q (w 0x155c0c982f3062a 0x14f470c86b709a6 0x9fc42983f91102 0x103e09386390bae) (w 0x23c0a68be91411 0x22dc44488d31396 0x214c2078aa10c06 0x9fc41c8e191102)) (q (w 0x2da41fc84d3049e 0x14f431c86b70bae 0x155c1798315024e 0x4240a68b0e881f) (w 0x107c33a450991a6 0x1b3c32d85f50532 0xd420489d30ee6 0x14244a28b07114e)))))) (q (q (q (q (q (w 0x2204429808f0b9e 0xf24127827f1072 0xd1c2eb8b6907f2 0x236c0f6829b116e) (w 0x18842f7843f19d6 0xbcc18a8193081e 0x1ec429e886b024e 0x49e31c88110fc6)) (q (w 0x23a20c9c945133d 0x35f4003429988e2 0xbce2ef8c8f1c12 0xd1e30d8d7d18f5) (w 0x1bcc16885790041 0x32442fa402198f6 0xe044a9899d1466 0x84167863d1bf2))) (q (q (w 0x271c70f83470b66 0x9cc3ce884710e2 0x1a8c28e8d0109a6 0x21d435b85d70d52) (w 0x21b443787d30ff6 0x113c111819703da 0x16840c981270c72 0x2ddc17985a70b5a)) (q (w 0xedc28040218c72 0xb4400386e90776 0xe021a3cc7b0de6 0x219c43283c90e36) (w 0x1fec170879d108e 0x26da170c86d0fa6 0x1af470f84090e2a 0xbee35485cb05f6)))) (q (q (q (w 0x21544548735056d 0x272c17d88e5112e 0xbee1e486a919d6 0x22ec460851d1bf1) (w 0xbec17043bb9172 0x134c67589cb0446 0xb8635482730776 0x216406981e111c1)) (q (w 0x34e43883c91136 0x10fc1dd82e109f6 0xd1c16786210866 0x175c35486a304e6) (w 0x113c0cb82f30d6e 0x840c98639024e 0x122c095885883c3 0x33ac1e486830e5a))) (q (q (w 0xf944448ab71396 0x13ec269812710e2 0x267a170c76d0d6e 0xbee35b82f389f6) (w 0x13e417189131261 0x1cfc36389c913ba 0x1a0c70f87330456 0x22242e184d30cf6)) (q (w 0x11bc28080791aca 0x21f4096884e868f 0x4b64518d231122 0x35fc06783c107bd) (w 0x4b421f897107f6 0x175c12783c70792 0x1734620412d8c72 0x21221e0c9410212))))) (q (q (q (q (w 0x380439a8a311b96 0x170c14983c10daa 0x226417588788783 0xcc41e0884b111e) (w 0xfec1e182bb011a 0x10fc1e5863d12e2 0xa1403c812d068e 0x78401081930a02)) (q (w 0x18e42eb824f0d6e 0x4b609385c305f6 0xd1e3108cf307a5 0x22f21e0c5c30f79) (w 0xd1c21f83c10792 0x64c09684fd0b5e 0xbec31c86b703c2 0xf241f3412d824e))) (q (q (w 0xd1c219843f10ce 0x64c31c8e0f105a 0xbec43281e110c2 0x188c43343c190c6) (w 0x147c1988333078e 0x13f4675884718ba 0x218c2e683c100f2 0x784096886110ca)) (q (w 0x18e42eb824f0d6e 0x4b6093846f05f6 0x219441685ff108d 0x30ac41543c190c2) (w 0x22c2207c33313b6 0x1b1c207884d0f0e 0x19ec34187150e7e 0x103e23783c90b4a)))) (q (q (q (w 0x213c46087350ead 0xebc207c889081e 0x33ac18a863d0782 0x9fc280807902ba) (w 0x49c237812d16d2 0x1adc0f080210326 0xbec31c85d7049e 0x22e41e4819a825b)) (q (w 0x18f439a89cb1112 0x1e40ae88e5062a 0x49c13f850110aa 0x1adc26986390bae) (w 0xbec0f0888310da 0x2d220aec193025a 0x6842c68aa30832 0xf0c0c784330a22))) (q (q (w 0x11b44e583b50bc6 0x1e40e086e511ca 0x140414288551572 0xbec2eb86b70042) (w 0x170c40a87b50fca 0x225c1498d3b024e 0x173c31c886d02ba 0x4b41e481e11106)) (q (w 0x10cc1f340218326 0x13f42d783471076 0x1adc31c83c90042 0xbec45481e11106) (w 0x64c096815d112e 0x13f415b88548043 0x178c03387351396 0x186c07b8cf311ca)))))))) (q (q (q (q (q (q (q (w 0xf2c4b8862114be 0x225c01088b9087e 0x4b443688a902ba 0x18e409386b705f6) (w 0x147a010c1e10326 0x216447083c908de 0x22242df88bd110e 0xf2423781ac825b)) (q (w 0x225c43c8891029a 0x22242df812d1096 0x48c040412d9a3e 0x277401a837c8247) (w 0x228c40487dd106a 0x1b641e489530456 0x5345d3851f0daa 0x173423784ad03de))) (q (q (w 0x1f020aec5bf057a 0x574415884f0792 0x1e415e8d650b7e 0x12b423785011c6e) (w 0x4220aec1ef09a6 0x1b546ef85bf02a2 0xf246c7840911ca 0x22e444b883b00f2)) (q (w 0x7bc28088891152 0x93c0ae819302a3 0x49c35b85d704f6 0x269c17d8b5f126e) (w 0x23020cdc6390042 0x2c5a0d0c07d0792 0x8431c89a70336 0x26ec4a28da08337)))) (q (q (q (w 0x2d9c1fd83471afe 0x66c21f86210c36 0x2d7c49b89a705f6 0x2a82010c6390042) (w 0x11a407980f11376 0x15a42b38585000e 0x178c6c440f1887e 0xfec1d68c0700ce)) (q (w 0x3c421f83cb12e2 0x3ce31c80210d6e 0x15d42008d5d000d 0x3c421f80f30aee) (w 0x3ce31c80210d6e 0x3de6c480f70629 0x34437483f906c5 0x16cc1fd836508d2))) (q (q (w 0x10fc07b8007145e 0x18e401080f10bae 0x3c607986b709d6 0x187c18e8ccb1811) (w 0x3c44dd89711a32 0x3cc21f86b70c72 0x34418e86e881e3 0xedc56c840d07f6)) (q (w 0x3cc0788055067a 0x8431c843f0bae 0x34e06983ba81a3 0x2174078c92114d9) (w 0x4b444f888b11ca 0x93c4e580d3134e 0x271c583876d09a6 0x187c2ef86b70bae))))) (q (q (q (q (w 0x155c0938639062a 0x33ca079c0d10042 0x3de5ca80d3134e 0x239442e846f01e1) (w 0x4b4078c89f1116 0x155c09380f7032e 0x271c01080f301a2 0x1adc269876d160e)) (q (w 0x3de31c85d7049e 0x362467986a30901 0x33420cdc639172a 0x65c1698285084a) (w 0x1db407b83950336 0x18e42eb89c7160e 0x3ce01080f303a6 0x3de17a83b71729))) (q (q (w 0x177c0cbc2e11179 0xfe45bb80f70c3e 0x109c2eb89c7160e 0x8431c80f316be) (w 0x303c0cb40f381a2 0x15cc0e885690c32 0x31ec2bb83f916be 0x1f4068802101e6)) (q (w 0xacc06940f796d2 0x4b403e80f081a7 0x155c0938937134e 0x31ec2bb856901a2) (w 0x1db407b802101e6 0x175c12786b709a6 0x3dc3b680d30c72 0x185c2b985690aee)))) (q (q (q (w 0x49c31c80f318f6 0x21f2069c0d10042 0x7ac0f4887b1852 0x1a14549820481e3) (w 0x1224438831b01e2 0x1dbc39886cb0e7a 0x30dc0df82910bea 0x2adc2a68ceb11e6)) (q (w 0x155c093841900fa 0x74430c824f09a6 0x15cc4e581cd038e 0x9cc05888890306) (w 0x18e42eb86b70a02 0x15a432e80d1088a 0x3ce069802118f6 0xf6c6118ca3058d))) (q (q (w 0x3c207bc3c707ba 0x1224589872d127a 0x48a078c5c31112 0xc6c1ed85b70b76) (w 0x49c03e8ab701e2 0x134c06880210aae 0x60c139865d1396 0x175c35b80d30a02)) (q (w 0x3cc07b88710c72 0x1404139827f0162 0x15a40e881cd0cba 0x111463d86190ae6) (w 0x1adc06980d10042 0x151203ec6390bae 0x140413f83d300aa 0x1adc06980210cba)))))) (q (q (q (q (q (w 0x1a058c6390bae 0x2c42b385851b5e 0x1adc03e861f03a6 0x14ba03ec0210c72) (w 0x180c63d800700aa 0x1f42b085770aea 0x15606980210c72 0x34d408281070509)) (q (w 0x130c2768c43000e 0x34c2b085770aea 0x1adc01086170b6a 0x1f631c80550bae) (w 0x362413f854500cd 0x178c069865d0a02 0x175c35b80210c2e 0x19e03e863900aa))) (q (q (w 0x46c08981bf186d 0xecc15a8d3502c2 0x118c2348105020e 0x15fc2c28587000e) (w 0x19c2b4856709fa 0x177c30b86b700fa 0x8431c80550b6a 0x2c5c0ae815080ab)) (q (w 0x2d7c06980d1024e 0x93c35b89a7126e 0x15431c85d704f6 0x226472f8d9280cf) (w 0x8540df818f0a16 0x1224092831b07be 0x1cc436b87490916 0x1f6127876f0ee2)))) (q (q (q (w 0x102401a89d30d79 0xf2404785cf111e 0xa5c44888311096 0x93c0f7807d0bea) (w 0xe441ed407d8b7e 0x2c60268c3708c6 0x1b6a03ec07d110d 0x10240478d8f13a6)) (q (w 0x222c42180350b9e 0x68442e889f1182 0x93c4d380d11162 0x187c2ef85d704f6) (w 0x2d7c2ba894507a6 0x31ec02a893701a6 0x18e401080670aee 0x1f40458b8081e3))) (q (q (w 0xa6457780b10096 0x177c55b854d01e2 0x31ec1e9861f0b66 0x25142bb85750216) (w 0x134c13d8067160a 0x24dc4d386b70bae 0x344069805516be 0x18e409380210aae)) (q (w 0x15634a899e8043 0x381c6a440218042 0x1b5c11b82350582 0x32b466d8c4d0efa) (w 0x367c19783de80cf 0xffc220807d9872 0x2f62045c3cb07f6 0x23bc03d40b19b4a))))) (q (q (q (q (w 0x36426f854104d6 0x1a32068c44d01ea 0x114c6bc40d388f6 0x177444e40f18b72) (w 0x3b6076805b0ed6 0x1eac39f877f1511 0x9ec42584d90ab2 0x9b443c85cd111e)) (q (w 0x260c44d40f3912e 0x174c31280f31142 0x87438083df092a 0x11dc44c85b701e2) (w 0x3b6076889d08ea 0x2902079c1f11509 0x129c25181130b02 0x102456b40f78f8a))) (q (q (w 0x10b40a341058666 0x42e0508457020f 0xdb411f8589099d 0x76a091c4b10682) (w 0xa1a093c493054a 0x226409385210842 0x1ab40a5817b1666 0x136c01a8129040e)) (q (w 0x224c5848123111e 0x227c2e986250c96 0x1e8c401807909ca 0x20c42d385a30fb2) (w 0x4ac05080370852 0x172443c810b1096 0x42e0fe86050556 0xdbc1b5839f03c9)))) (q (q (q (w 0x338a091c32b09ea 0x49e2f38cad0042 0x3c610e80f10441 0xf7c10d83251af1) (w 0x4b6078813f1326 0x51e26f84f51895 0x75a0a8c12711e1 0x20543da88831a92)) (q (w 0x5762df88970fca 0xf7a0c1c47f1a79 0x66e0698197892a 0x68613e8c510cbd) (w 0x107444f41ad8036 0x1462048050837f 0x2e820e0c4090f29 0x126410f41c78812))) (q (q (w 0x1cba0e6c0d307be 0xef41ef41d1886a 0x1f120e9c3cb0f16 0x25aa0ebc4a70226) (w 0x31d419580810226 0x18ec58341e1983e 0x9fc01b812283cb 0x1e9c1e2865104ee)) (q (w 0x7a465d865083d3 0x281424741e98f4e 0x211c31489cd040f 0x218c4368867085e) (w 0x15f210ac6050446 0xea41bb421b95a2 0x2902143c5110a2e 0x3e403e42998aae))))))) (q (q (q (q (q (q (w 0x1f61e58a3907fe 0xa965288a4f1895 0xace07c8c390d61 0x26540018a510509) (w 0x40413180ca856f 0x33e0678b30858f 0x3432169cacb0f16 0x21c09642e180f2)) (q (w 0xb861708cfa85eb 0xbee27583cb0315 0x13d40f48535045d 0x306c03a41e988ee) (w 0x221c6c788bc862b 0xf4218ec83f1136 0x62e0c5834113e2 0x2566c28095150d))) (q (q (w 0xcf643885c111e5 0x360068485050d 0xf741ef830b065d 0x77e2f081de850f) (w 0x8a185c3d90259 0x104438d4341955e 0x1fcc13087f6868f 0x1fca1b1cb3b1736)) (q (w 0x15243ff8af104aa 0x2e6c00c43658c9a 0x17141b2880d0c4e 0x8244758363104e) (w 0xfc01e85c10c9a 0x844064019849e 0x8b44084363904e 0x19345cd87f70256)))) (q (q (q (w 0x250440e80191262 0x1bc447540199042 0x49414683570f72 0x1a4412e88111262) (w 0xfc02f803d0536 0x20221b2c2bf0c52 0x19da1bbc78b139a 0x2fc12787ff0922)) (q (w 0x13f41bb8077040a 0x1bac18383650fee 0x1d7c28d82e70832 0x1814314892d057e) (w 0xa6c2e085e703da 0x18402f8941133a 0x2fe00c88031042 0x209c01080991019))) (q (q (w 0xb9c05f881c85cf 0x267441080191006 0x93c27e85d88033 0x293442940bf933e) (w 0x267c127825d017e 0x17040f68346817f 0x32aa173c99d0ebe 0x106430282e70f16)) (q (w 0x141414d820500ee 0x24c40928357076a 0x14ac28187350a36 0x2fc3db86790e96) (w 0x1d7c1c380191282 0x1b8c15f862910b6 0x24b44cf85c103da 0x1d841a440bf933a))))) (q (q (q (q (w 0x78c0aa81810cca 0xe9402581c90386 0x6a4289830f190a 0x139423e855d1666) (w 0x24520aac62905b6 0x176412787b71756 0x7b442d80191282 0xafc49683870b82)) (q (w 0x1b5c4ce875f0dc6 0x19dc3148a1f0efa 0x18142f38a8315be 0x121c39a815505b6) (w 0xafc1da818f017e 0x2674496851b0dc6 0x6064cf84fd0b82 0x6020e1c4fd0e6d))) (q (q (w 0x170427e81c31286 0x2baa0c0c99f0c52 0x7f469f84110b8a 0x121c4a085c103da) (w 0x1cd40aa82db0302 0x63c4cf80bf090e 0x146c37182bf076a 0x17044ce875f125a)) (q (w 0x5561278a9a817f 0x232a0c0c5d907ba 0x179c3028caf02e2 0x70e4ce85c10536) (w 0x170414d862702e1 0x193411641c9933a 0x70c05f81c91126 0x8b65cd885083c7)))) (q (q (q (w 0x1a8c43f42e78256 0xd1e1308253106e 0x13f45df8be50709 0xb9c50a834710a2) (w 0x224c32681e3118a 0xa6c2e081c30392 0x20aa0e1c0bf1282 0x7f43dd884904aa)) (q (w 0x17d4293812e8393 0x2454329841f0d4a 0x1f4416183b5033e 0x64371899d1092) (w 0x7b40e489310f6e 0x4be4a0829b0b82 0x1ae42fa8523164d 0x267405c865b083e))) (q (q (w 0x192c57881c90f6e 0x25042e085491736 0x1f8c4f382c3076a 0x24c409787870d2a) (w 0x15245cd8af10392 0x250414d81ed03fa 0x70c32580190dc6 0x192c27e85d28173)) (q (w 0x94c19a8878825f 0x4bc425878704c2 0x2fc05c864b1282 0x1a5444a419f8386) (w 0x70c05f80b9033e 0x9fc55440b9933e 0x70e277899e833f 0x8120cbc5b7032d)))))) (q (q (q (q (q (w 0x2fb42f889310bf6 0x174c2ec8625049e 0xa6c2e081ed0386 0x232a0f1c941133a) (w 0x225a19ac89b0132 0x172c38d43478b96 0xd9671084488693 0x144a1bbc0b90699)) (q (w 0xed4225818f074e 0xdf630e82bb01f6 0x39041d38acb1c09 0x3ec1da818f0a26) (w 0xf0c2af861d0576 0x178c010863718d6 0x178c1be861a870b 0xe465a088d686fb))) (q (q (w 0x10641c289b50669 0x146c2e0829b0be2 0x2fb439a80210dc6 0xe561bb81e3133a) (w 0x26740b887df0ca5 0x92c0e487b70ce2 0x15ac2b88721072a 0x25040f68bbd06fa)) (q (w 0xe442f183870032 0xcd452d8b3b084e 0xa6c2f88419070a 0x84371851b0b82) (w 0x78c4ce8bed0e6a 0xe1419a863b06ee 0x17c428d87350832 0x267414d85c117da)))) (q (q (q (w 0xddc01081e30dc6 0x11bc2e5868a8497 0xcd61be856b11c2 0x235c0938a5b053e) (w 0x17042f381ed070a 0xddc01081e30dc6 0xe1620c824b0c4a 0xbf442881c90f0d)) (q (w 0xbf62f18021134a 0xbf4470846f0691 0x7b446b841d0792 0x18940f189410b82) (w 0x296c14f8b3b0496 0xbf62f383770042 0x63c03b8acf0a31 0xed45d28205074e))) (q (q (w 0xaec0fd81c90896 0x2e6c30e8b830552 0x296c17e8c6b0abe 0x7b40fe84271676) (w 0x1b8c4a0829b0b82 0x92c312802103c6 0xe141bb85e30832 0x121403f83e08553)) (q (w 0xe9c28c85b70906 0x63c08a8acb0896 0x187415d80fb076a 0x31ac1e1855f1546) (w 0x178c1c282a9024e 0xddc01081e30dc6 0x45620c824b0c4a 0x23144288c970211))))) (q (q (q (q (w 0x10741e484d309ca 0xe8454a867f036e 0x187407d844b00ae 0x254c2e081ed125e) (w 0x92c2f4862503c6 0xddc010829f022a 0x172c58541098bce 0x7b40fe8d3f0792)) (q (w 0xaa60f189410b82 0x5563c581550bad 0xaa433f88890d15 0x78c2b082fd9396) (w 0x55414f81151586 0x250412586250832 0x840f685c10536 0xbf21a4c5e706ee))) (q (q (w 0xa7c08a8ac303c6 0x92c312841902aa 0x7b42e0829b1282 0xbf62f383770042) (w 0xe7c02b8613036d 0x1394104851519ce 0x16c463583e105fa 0x5541a481090b66)) (q (w 0xddc12586250832 0x7b42e0829b1282 0x175427e82a880af 0x1dc102824f1ca6) (w 0xa7c08a8ac300ae 0x92c312841902aa 0x7b42e0829b1282 0x15e2f383770042)))) (q (q (q (w 0x724498841d05cd 0xebc59d8b9b0446 0x84533894100ae 0x840fc81e306ee) (w 0x904428405786ee 0xf2c46384fd10fe 0xdf43f085d314d6 0x1b8c46288cb0abe)) (q (w 0x146c12586250042 0x15c2fa87350bc6 0x78c4ce829b0b82 0x904425410986ee) (w 0xf2c43c889709fa 0x296c3f085d314d6 0x84371855f06fa 0x178c28d824b0c4a))) (q (q (w 0xa6c2e085f50e6a 0x424537837703c6 0x22f208ac057133a 0x4540938a5b066a) (w 0xddc01086e303da 0x1cd428d824b0c4a 0xa6c2e080570bea 0xdf208ac1e3133a)) (q (w 0x235c44a855f14b6 0x42453781150042 0x15c2fa851b0e6a 0x78c1bb824b0c4a) (w 0x1b8c4ce829b0b82 0x63c509828e80af 0x2b8a084c5e30a26 0x11208ac0570032))))))))) (q (q (q (q (q (q (q (q (w 0xc24515404586fe 0x79a093c30f0b02 0x45436a415589ee 0xf7c68b80a2836f) (w 0xa0c0438a0f1782 0x78e3ae88c08147 0xf7a055c0ab0fb9 0x21c3f941f98642)) (q (w 0xaa6272881c8413 0x1e441042e79042 0x11f43cc42fd903a 0xe2c60c81a8861f) (w 0x20740d4c55d0a26 0x207219ac2e70942 0x1d6c173833512da 0x6a44b6433582d2))) (q (q (w 0x321426741a98a5a 0x12c0dd881d0aba 0xcd40a2801f0226 0x7e17381690eb6) (w 0x20120a2c2e71665 0x200c41087f316e2 0x5d412e826109b6 0x4ac030805d02e6)) (q (w 0x5d400c86ac82eb 0xbf441281450296 0x14b41ab40198ff6 0x207400f80191022) (w 0x18944c488208033 0x20844a2880c803f 0x7c40181510c5a 0xa5c6eb401f904a)))) (q (q (q (w 0xc2df8b1e828b 0x5d601f803d001e 0x6ee0f0856b03d1 0x7c41281751039) (w 0x208417382fd0032 0x1e40ba88248033 0x200a00fc821103a 0x2534412880d0c5a)) (q (w 0x207403c84e5128a 0xb9e03c881c83d3 0x7e41081e9003d 0x146c292847515f1) (w 0x2e1c6eb41e9807e 0x18b43148362866b 0xa8412e83350693 0x139435943358b82))) (q (q (w 0x20721bbc81d06c7 0x7a419a880314a2 0x1fec01e803f0f72 0x209200fc019003e) (w 0x208400f81e985ce 0x7842c080c0803f 0x2084060c4e1160e 0x137c4c141e1903a)) (q (w 0x209405c86ac85cf 0x11421bec82700f2 0x80c1ac875f0b4e 0x1b2c37f899d060e) (w 0x375c37786ed0dd6 0x200c25182a10636 0x18c2e98a510b02 0x170426f847500ba))))) (q (q (q (q (w 0xc3fd8079104a 0x290426683310aae 0x18402e81730296 0xddc26f880508ea) (w 0x80e40682e7104e 0x9745e8864d1005 0xd6600187fb049e 0x1fec0f0837d0405)) (q (w 0x7c09282e70006 0x20844a2882106b2 0x80e312828a83c3 0x36a0f0c1e11039) (w 0x2f340f440db8552 0x1ee435d86ad12a6 0x1fea154c03d007e 0x19340ba8803066a))) (q (q (w 0x2c1c03c88250c4a 0x201403c88250a4a 0x36c15484db103a 0x2c7c00f81250f72) (w 0x6401e803f03c2 0xc841ed40199042 0x10642778bb4803f 0xccc189880881b7)) (q (w 0x11e423d831b06b6 0x53425282ed0ffe 0x136435d8179024a 0x13bc51f80db100a) (w 0x18c19a851b0a4a 0x64475806100ba 0x1b2c334803d007e 0x1bb44ce86ef0dfe)))) (q (q (q (w 0xa8412e83491bae 0x201406d8a3e82eb 0xa3409286bb09b2 0xf401f801911d6) (w 0x267437786cb0cd2 0x9741a48dd70dda 0x36e0ba88190542 0x36c58f84d709f1)) (q (w 0xa846eb86ef0cd2 0x23ac0b481fd04ba 0xd2401e803f0032 0x1dc061820881b7) (w 0x9b44a4821d011a 0x52c0a687ff03e2 0x17c35d8179024a 0x64475806100ba))) (q (q (w 0x1a6c3fd803d007e 0x9b41cc40c38cd2 0x1ffc1608b8e82eb 0x5a414687b902ea) (w 0xf401f801911d6 0x1ffc0a6817282eb 0x209c0ba894b024a 0x134c26b88111306)) (q (w 0x1bac33483070186 0x23ac030805d0dde 0xd2401e803f0032 0xd240a280db0ff6) (w 0x63400d86f88187 0x98c12b87f30ffe 0x36c3fd80c3049e 0x1d72061c16905b6)))))) (q (q (q (q (q (w 0x200a06dc6fb02fe 0x1fca0a2c0c3149e 0x6447583cf15e2 0x1ffc326803d007e) (w 0x13bc4af8b1e82e7 0xf2c1ff85d30662 0x8dc04681731012 0x5e4355893d1222)) (q (w 0x18402e880509b2 0x1fec0f582530c9a 0x33a43ff814d0b9a 0xf401f801911d6) (w 0x30c401814518e6 0x1761508dd68033 0x392a00cc0191039 0xf2c40580df01ea))) (q (q (w 0x2cc32389a680c3 0x7a2061c01b0342 0x31e200cc8210032 0x37e0438bef0276) (w 0x5165f781310101 0x34c25340df81be 0x5d62db831082e7 0x786410862d03d1)) (q (w 0x1fdc0f089a51005 0x2084010880d0032 0x644d287f683c3 0x1fda104c8271042) (w 0x94e410801916ea 0x1fec02e8b8514dd 0x643fb824f04f6 0x203420e82531042)))) (q (q (q (w 0x209c0f088210042 0x20920f0c2091006 0x13b441381e102a6 0x78600c87f71042) (w 0x1bb2104c2510a71 0xb041288903017e 0xbf4412882100be 0x6e440140bf83c2)) (q (w 0x643fb8821017e 0x2fc5f387fe817f 0x2fe00c87f71042 0x13b405f878d0ff5) (w 0x2fe00c87f71042 0x200c0dccb9b1039 0xbf441281e18692 0x208400c87f7017e))) (q (q (w 0x640f087f6817f 0x78641081e91042 0x643fb81b91041 0x7a627e881c8373) (w 0x643fb82538bb2 0x10642f842579042 0x267410280770f16 0x17437786ed0d96)) (q (w 0x200c0f085c10542 0x1ffc0f5824f0372 0x95c13d87fb04e6 0x17600c87f71042) (w 0x1fdc02e8c691049 0x94a02ec8210032 0x208400c87f70506 0x7a43fb41b98fe6))))) (q (q (q (q (w 0x20720f4c8210032 0x7a641081e91286 0x1ffc1588c6f1009 0x10d422c841d080e) (w 0x18c1e481e9101a 0x208400c87f700be 0xf401f80bf11d6 0x209402e880903c2)) (q (w 0x232a00cc1b905fa 0x2a7201ec8931736 0x1934409403f880e 0x329458882610fb2) (w 0xa401284fd0fa2 0x1763f487e309a6 0x1fbc1e4843b07ed 0x1fa202fc7df0042))) (q (q (w 0x2fe3f5806389de 0x9c1e4843507ed 0x1f8c4af87410e2a 0xa426985cb017e) (w 0x1fac013805f0056 0x1f8c4af87410e2a 0xa426985cb017e 0x9943f6405f8056)) (q (w 0x1fac02f85d2817f 0x78603c87e88373 0x843ef41e98fd6 0x81621d8435069a) (w 0x1f7c287841d1919 0x112129c0210bc6 0x27d42f88417034e 0x11600c8627083a)))) (q (q (q (w 0xec41df835b0fb5 0x1143ef864b0b1e 0xc6c12987ef0fd2 0x155c3f383ab0946) (w 0x1f8c236859d08e6 0x1cfc4af84bb097a 0x1c4c4ce87190d1e 0x1fb410283f70e1e)) (q (w 0x1e1401587eb03d2 0x172c0148025004e 0x8da0d3c3c900be 0x1f6441187d7044e) (w 0x2ac31286290fd2 0x16ac23784af0fc6 0x1b740d3805f07ca 0xfdc381877d0e2e))) (q (q (w 0xf242e580270876 0x2d0a0f4c02b0052 0x16632583ab00b2 0x2a5c2ed81870b2d) (w 0x1f6c3e883bf1c26 0x1643f184d509ae 0x12b42ab87e90c96 0x1f9c0d3805f07ca)) (q (w 0xfdc389873f0e56 0xf242e580270876 0x1f8a02cc02b0052 0x11bc0f48625017e) (w 0xf9402c84bf0156 0x1f9c381877d00be 0xfdc389873f0e56 0xf242e580270876))))))) (q (q (q (q (q (q (w 0x1f4202cc02b0052 0x1f4c3ed818909b2 0x11dc1d585c10d42 0x69c3c287e3008a) (w 0x1f9c3878719133a 0x1e43f680290e56 0x1cfc02c87df0fd2 0xac21d83f70e26)) (q (w 0x1162e583c9004e 0x27d429485270001 0x107420b80450b7e 0x1fa403c87ed0c4e) (w 0x26743c280590fbe 0x1cfc395870f0e32 0x9c21d83f70e26 0xac01483c90b96))) (q (q (w 0x18dc3f440018fd6 0x1fbc3f581b9008b 0x9ec0aa40018002 0x25040c0405985f2) (w 0x292c36a82a10832 0x1f5c5d587d903d6 0xf2c22b819f049e 0x170427b80270bb2)) (q (w 0x1fbc2e28c690fda 0x17e00087dd008a 0x12b402f80590fa5 0x1f6416080b080b3) (w 0x252c12782770fae 0xa401380630bb2 0x2ae32587e880bf 0x17e02f80b18fbe)))) (q (q (q (w 0x17c05fc0450fdd 0x17c2e280be80bf 0x13bc4a18ad480bf 0x17042e286050fd2) (w 0x18940f087ed0fa6 0x16605f805f00b2 0x171439f877f0ea9 0x25bc3e8405f8fde)) (q (w 0x257c26a84d70fb6 0x192c3ec87df00be 0xac3e987e90c9a 0x171402c87e30052) (w 0x82202fc0450fde 0x1f3c3eb81010582 0x1f442ec8db504e6 0x134c26a84d70fb6))) (q (q (w 0x1f5a05fc5c5004e 0x32945f587d10cee 0x257c3a186af0dba 0xa4012802b017e) (w 0x1f643f687ef0b8a 0x1e4326864b0fbe 0x11402c87e30c4a 0x12ea022c7e900be)) (q (w 0x1143f5405997d2 0x17e2238d66808b 0x114031c0630ba5 0x96c5f940bf8fd6) (w 0x1f3c36e8029004e 0x60602287eb07d2 0x1f440c089a70fad 0x1f4c1718743008a))))) (q (q (q (q (w 0x9ec2eb41818fd6 0x1143e98181030f 0x1142eb41818fd6 0x9cc5d541898fd6) (w 0x1b743f58189049e 0x69e0c082e30e86 0x9843ec86890f9d 0x1f4402e8b11194a)) (q (w 0x2fc3f18181034e 0x9417187430d5e 0x1763f580450052 0x1f8a05fc75b0a25) (w 0x11402e846f00c6 0x1fac02289870fd6 0x17344b487d680bb 0x6063f5805d008a))) (q (q (w 0x2c4435683cb0251 0x93c13687d30256 0x6043e884d70312 0x1f5c2d385a30fc6) (w 0x43ee805d0b9a 0x51c2e941298fd6 0x1a74347835d0636 0x9b413887d9058e)) (q (w 0x102c01280270056 0x843ef86a30f9e 0x1f4426c85c50fde 0x1742e687d70d6a) (w 0x1f7409487a70fb6 0x175c3f580450002 0x1f92000c0450fd6 0x1fa2022c001132a)))) (q (q (q (w 0x17600087e50006 0x1f9426f89830fd1 0x2f643ef41298002 0x1fa4326864b0fb2) (w 0x2eac36b877d0ba6 0x1f4c09487ef0b92 0x43f284df00ba 0x1763eb8045049e)) (q (w 0x1fa403c80570fd9 0x9c20582c70d32 0x11d40c587db004a 0x1f3c01887d109be) (w 0x1f4c00087e50142 0x17413887d904da 0x11603180b1008a 0xec426d8a0d0fb5))) (q (q (w 0xdc3e88ac5194a 0x1ca40508be70f9e 0x1dbc3b987d70cd2 0x107421b875f0bfa) (w 0x1f940148025004e 0x189402287e30002 0x1f643e980ab0fbe 0x18dc326800f0fde)) (q (w 0x189400087e50fd2 0x1143f187ed0b7e 0x8943f4404583c2 0x11600087e5008a) (w 0x1f9400180570fa5 0x17603c87ed0002 0xa6c3a789c30ab5 0x3c3e98b41122e)))))) (q (q (q (q (q (w 0x1d4402e87e30b7e 0x2674393877d0fea 0x189c1fa870f0e06 0x1e1401585c70872) (w 0x101403c87ed004e 0x1f943f489450fbe 0x6402287dd0002 0x17410587ee80bb)) (q (w 0x17600087e50fd2 0x1743ed8c3f0fd1 0x1f7c20382c680c7 0x2bcc3e887cf00c6) (w 0x1f74012802718de 0x1743ed84eb008a 0x28634b80010fca 0x40412c84070195))) (q (q (w 0x1fb2012c025004e 0x1fba04cc62f0132 0x1df458380991256 0x7ac12882370dae) (w 0x943e78e290fa6 0x1f5c2e780630fbe 0x1f9401480270142 0x1f6c02287dd0002)) (q (w 0x9634b876900ba 0xcfc3e7803f0fad 0x2c1c6398d050c8e 0x1f6c27580290056) (w 0x10e400087e500ba 0x1143ee87df0fde 0x1d82014c0250fb2 0x1f6c01487d304ee)))) (q (q (q (w 0x1f6400087e500ba 0x1743ed81e5004a 0x943ec80010fca 0x13ac01287d9128e) (w 0x43f2805d0fb6 0x1f3c57987d6804b 0xfbc1fb84070b9e 0x9c01583c9040a)) (q (w 0x1f6c27580450fba 0x5fc00087e500ba 0x1fac03187df004a 0x16ec04381f88003) (w 0x43b340259af2 0x2b7444c40278032 0xa644b88951096 0x23144648add118d))) (q (q (w 0xae014862d10a2 0x2ea430082130bad 0x343c04d8c60807f 0x222a022c62511e2) (w 0x21e4316888700f2 0xb44056405d90fe 0x3982031c949167e 0xf0c316802b0da6)) (q (w 0xb8415d80fb054e 0x18b44888e608133 0x272c0158e370e5a 0x7bc04c861d0abe) (w 0x2a5402e83731c0a 0x31ac00d81a100c6 0x4945fc803f1a72 0x4d408981390262))))) (q (q (q (q (w 0x16f41e384ad0c4a 0x7cc02282e10232 0x11431289a6807f 0xcc41bc807c8133) (w 0x22446358b510cea 0x196c148829d0976 0x17d426b814d0792 0x1e8c0df884b0d06)) (q (w 0x39846fa862d0b7e 0x1ccc49e89110ee2 0x7cc39a802b0e5a 0x178c4e58131024a) (w 0x177c69c84ad0272 0x26402e81ef0b9a 0x6402282e1007e 0xfc2ef8b030002))) (q (q (w 0x400c804505c2 0x2662728654807f 0x26e1708d3911ca 0x114050c079133d) (w 0x26c04c8e348157 0xb8401f80ab1a72 0xfe08c8113008a 0x11612486cd0489)) (q (w 0x21b442a815d11c9 0x214c09088da8133 0x220470c87b1112a 0x26e00c800110d6) (w 0x2244460859510f9 0x43d48867109e 0x136434340ab8032 0x32e2a7876a8163)))) (q (q (q (w 0x10d4448412989de 0x8e441641359126 0x57600c8a70828f 0x13a0c0c0190ce1) (w 0x19f2027c0010032 0x25420c4c0190002 0x196a0c5c0010032 0x41c141a78002)) (q (w 0x6400089148373 0x400c8016837f 0x6400081a4802f 0x76e00081da834b) (w 0x78600080190969 0x17420f2c01914e9 0x6409041e98002 0x643a941218002))) (q (q (w 0x408641f38002 0x641c0410d8032 0xf3c43a40018002 0x6646088b11086) (w 0x21d423783c91bc9 0x7e667588e511b6 0x25ec7098c3f18a9 0x7cc4368d8d105a)) (q (w 0x182c3be873d03f2 0x4c160807919d6 0x30fc6b24013811e 0x236c421846f1c26) (w 0x23c009862911ca 0x1e3a009c2db00f2 0x11bc1e481eb168a 0x33ac47288db10ea)))))))) (q (q (q (q (q (w 0xccc61f886483f3 0x21b438183c907ee 0x18a430585fd0efa 0xb0403c801303f2) (w 0x23040f988668027 0x10ec00941f98f52 0x1242009c07903f2 0x2db20fcc4fd04f6)) (q (w 0x276c1f987170b56 0x534047840904b6 0x280408242058666 0x211c415884d13d2) (w 0x234a082c84f0652 0x136410240998132 0x69436b81e0840b 0x68c0ed41e184a2))) (q (q (w 0x20b20bcc17702f2 0x68e4338865040a 0x1c3a0edcc211171 0x90436a4209822a) (w 0x225411c88c48427 0x22941608050844b 0xc52028c08f1126 0x17b2113c5b50b66)) (q (w 0x3e41a842418e6a 0x9266b68876848b 0x199c2b18c15000d 0x94e3aa885e84a3) (w 0x95e2db8c5f0101 0x16dc0408139094d 0xf7c0698c2e84bb 0x238a132c32b04ba)))) (q (q (q (w 0x2b1a058c0b112ea 0x9a40f3429d859e 0xc47941e789e6 0x30dc0dd842a84d3) (w 0x3da0ddc475045e 0x56c15b40f788ea 0x1604042807f0996 0xa8614584750a9e)) (q (w 0x150c5128b9d1375 0x347403781b30b7a 0x132426581130282 0x181a153c35708ea) (w 0x32e4205879314aa 0x1ec1ff88430836 0x166c08984c71a3a 0x155c03b88fb119e))) (q (q (w 0x1bc12682b68553 0xa12158cd1d00f6 0x32d40268745010a 0xb5c158811714fe) (w 0xa9c2b182a91ab2 0x11d41eb82a106ae 0x18944ca885d10ea 0x15044c18a510d2a)) (q (w 0x3dc19280c11162 0x45c03242a98516 0x1941dc814080cb 0x1d2032c3cb0f16) (w 0x20411fcc99047e 0x1942cc81130292 0x16042b2855d06ae 0x260c34a899508ea))))) (q (q (q (w 0x3dc19280c10a82 0x6cc49940658516 0x9aa023c0470a86 0x222c14285fd011a) (w 0x2b4c0738939047e 0x21d404083dd0282 0x23ec44f8695119e 0x222c5ed8bea8283)) (q (w 0x9bc023814102b6 0x19426484cb0296 0x6c07b83250552 0x304467889f11f6) (w 0x1a5452889830a82 0xa2c4ca862511e6 0x21d423a84d30b36 0xe7c309404784d2))) (q (q (w 0x18dc2b0817d0992 0x2efa0a0c4751ca6 0xc5c4fc87230b16 0xe423a8b9b0282) (w 0x181c0a582988293 0x1c0c36e877d17c6 0x23ec65c89fd0e2e 0x95423a859f0b36)) (w 0x2ea0bec8c1011e 0x23cc34a80bb9306 0x7745f381b3833e 0x11e47b84d3008e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1029997548557208041656664006681),(1,1121528813870424245),(2,75868987556423630759583897),(3,13825851550),(4,819744752983539863),(5,945863686975029400),(6,9224435015573143109795),(7,75264524642085222445195380),(8,77682819084248041789997209),(9,22747306783856264733848710923087586459381142052884),(11,55530437812261),(12,5111697118909967582805678317035561),(13,13423149193),(14,628946084140262182185327116326),(15,120960373563587),(16,17114800353),(17,106664775925909),(18,110513066762393),(19,4),(20,7221117244360027436816159170101284),(21,59155392465797345943097706673800716324),(22,616563055272628431878146506900),(23,72846340961481333786484887),(24,9187519006129790574761),(25,8560329705973794463902),(27,11275534473),(28,13423018121),(29,1035941177416278210),(30,1121519463859748928),(31,8265006135667210870913),(32,1153058409375244441),(33,13134604255219493412869),(34,64684320575458385446854808),(35,9298199470565940437097),(36,77380144799402424507302040),(38,13691617436),(39,405),(40,4543754985266850607069149041975321),(42,16711983329),(43,229264885522485),(44,19608222563471558257220541835664211990),(45,15906611389),(46,9187487460589218832438),(47,9445881516149851152574),(48,75263897380735173287682184),(49,631424683563845672661119426712),(50,41875732783975500076010459480284528788),(51,23204148713232390128652376331049874214306307260438),(52,75264229494189942858244277),(53,42540184515161372647941853069813596328),(54,7748515315451224580245),(55,106664641708181),(56,631420452360492119442897518771),(57,9187546031027096690869),(58,7748506307153129291924),(60,16980582641),(61,106663500783765),(62,68916704736829846500851864),(63,106663500816533),(64,1728674),(65,623994323614014672515734863928),(69,564568667924505524228620468376),(72,1396185707231764502),(73,2832513182728472897552707903960502391083180084),(74,39880734546840241919977707432147927132),(75,152837888065559),(76,5111736741454148309273427850551398),(77,5111731778813289847325392414474332),(78,1121523313090666649),(80,2072825),(81,623997043697189869676660072601),(82,58491184101237448147489262200865620054),(83,968380584794800279),(85,5111697116492189856677695238930518),(86,963859941059395735),(87,9224389968030520770711),(88,149741523498488979853632658754136342601753),(89,9187379368700537012377),(91,14429184023),(92,1878137942335004725),(93,5111783787106125996155097958252668),(94,6937153601551853363584978555387944),(95,71939794188730201990824101),(96,1121528813870424265),(97,76473745578090282498719897),(99,84630378686081858195890196),(101,8892375604550803300508),(103,69521167628621112438628501),(104,2832533601498521570367926015608753656568135816),(105,125909316575381),(109,1481754102299549766),(110,9187518980288985497753),(111,1013409433907437721),(112,1121514516863197320),(114,42374193282393029844395479020101501080),(118,567043338228638878316551635008),(119,8117414156583860101268),(120,1031425481885646996),(121,1121499673590669460),(123,5213195835124384379820373511143592),(126,9482775003194067247254),(129,1121528813870031017),(130,42207329797056683996991979686967304232),(131,75264155693694052373700760),(132,6369310517924541341410599121682482),(133,41377110001511760436200367958717366325),(134,2576175524320915706143609314377732),(135,5050914272352038618542240494321800),(136,1008911880453062808),(138,27985420341),(142,819753550150434983),(144,2576175532481275664503198873624580),(145,616566683562913957238751428744),(147,636374026791901367361190027459),(148,9187564042126802460828),(150,1031439775738273940),(151,136905372737705),(153,125908242997417),(154,1008923977160843328),(158,864791195288797241),(160,5172631015917081038972480216694953),(161,125355802558629),(162,950359039124250777),(163,445704358009792146591522938932),(164,2810232856300011234589265300352088872425029756),(167,1724912746170302506),(168,131954281291901),(169,140204713124072),(170,9187509974189376708777),(172,9408879931715770310831),(174,319492),(175,37783211944467164066930713),(176,1035923583082487970),(177,1035927981128999077),(178,316950432715576977328752205865),(179,75264118804708954893262984),(181,633902378359545643134074142912),(182,76171514123194871542128776),(183,41875225656874858160137847504506945624),(184,14020102025498824810556),(185,8560320682280187363477),(186,8560329699377060315302),(188,89464347862511055744057352),(190,190088386359154460605307210394101390416129151411331097),(191,3383639),(192,213310356422660),(193,619045283798383846345544212648),(195,140754199945385),(196,389),(197,396),(198,136905372541112),(200,2109625644050017477236016997277734),(201,16711999713),(202,9224435015573008916643),(203,128108474425492),(204,9224430507024169975970),(205,1049464622494138549),(206,2231322579063310946032724212260889),(207,136904567169193),(208,9187487460589151920264),(209,35560905814871587612039400425821470761),(210,1039908021006470981883347247108),(211,3252228),(212,8892389116999288791210),(213,633898146676459636661975253163),(214,75263897313181178743029913),(216,1071985918092066983),(217,623997043992423343798084632700),(218,628941246887232063485822935080),(219,20871880757),(220,63145469522438542541351137729548320772),(221,616566683673625962274314854572),(223,5100634116),(224,12618144951403664318486),(225,16712016101),(227,314465182945350337740755247129),(228,819747501359177781),(230,8449631218335726608562),(231,2596462895357311828775236016726048),(232,38689205310397432080031769),(233,1026945524040269972),(235,70126147164355531113824423),(236,167129056116776),(237,93700237486283553022083174),(238,136904566972569),(239,140754468823221),(240,21104030021519217920773027118904156164),(241,103372455699904091619262534),(242,767561211552129663003322130436),(243,1085493416560074921),(244,6247232241459908563144972173508612),(249,38388006751547119590604804),(250,6937153597319948840089528862171218),(252,1121528813467377833),(253,1126029112546607284),(256,75264524655621861528281142),(257,136904701681793),(258,292184982321307625708214099993),(259,115758447536633894559694889),(260,23019364405),(261,140204444623079),(265,94001730571474666992869417),(266,313095338310818985980738733762816187465778),(269,5152326322788185512389330418827427),(274,564568364844153561026348376089),(275,9261233905585580400788),(276,17181909049),(277,3481897),(278,9187564039375808102440),(279,1062977070778040521),(280,2629943),(284,4685909891719199383577),(285,9482775008696993816669),(287,63475763699735178564092052),(288,114856586966507359841452124),(289,5111786262684194522500265041002693),(290,1004402784475480215),(291,38219828386053713248289521487857385624),(292,945862963887936501589583052852),(293,1878137942402113589),(296,72846340961487382174425246),(297,115461787475856145731035176),(299,1062975420302393525),(302,1044961021792911541),(303,864791196094103609),(306,127558718398645),(307,100617461989529),(309,720662262310944904),(323,619041052447253662610488795284),(324,14093889002891899494455),(325,140754200355045),(326,1121528814138859684),(330,767599597861852811832670355478),(334,140201558532279),(335,1135030265761734742),(336,5050916750045616630729767805845653),(338,75264524570038078331691160),(339,180359352502193823913117125035018812056558185244590229),(340,343046002966309965159822226175710054023285),(341,1144031965982154816),(342,37783322642963597623730217),(343,767592345487589822659620749368),(344,41377110001517502907914267461057527957),(345,67405547489335905501773975),(346,138551351550132),(347,75264524642111614348492952),(354,41875347351332479701162450521068027969),(355,693275741697858322191322628104),(361,8486493184035338526873),(362,139650863194294),(363,14429970591),(366,31133049917344037327937561),(367,76776087826061567611830441),(368,1144051209583722625),(373,2353024464324866290462758573326377),(375,9482495752530923241638),(377,16712016073),(378,1031439775738273945),(379,5213195827264927494593062068494472),(380,9187514502527948595369),(381,1121523315976626377),(383,287234431680304047594634887209),(385,131956697178229),(386,8486524692189158899862),(387,3383679),(389,8449604196738566389941),(390,76171551088753261007118531),(391,1139539913912148197),(395,628949710548714122194229330044),(396,42208100563284548323368556241298849874),(398,11438062307271121485976),(399,313091682730877722664426332387509619048473),(403,46527645339058588313168018255405850632),(407,1026932878649893058),(411,1008898684031328296),(413,75566534727077540820066460),(414,138554572701813),(416,9224430482284956893333),(417,1148545463832142019),(419,1035933475398148160),(421,1035945575865450695),(422,2080894),(423,1035952723227951303),(424,819753549076562071),(426,1638472),(427,1085497268072390820),(431,140203773485214),(433,136905372786817),(434,1044962122311393471),(435,316950432973885457348094763049),(441,41875347351332480070160391188014661714),(442,5172631014103618509052995293323432),(452,8449626698791972552867),(460,70126146975197200005791908),(462,123159329726664),(469,15906726117),(471,136905372475446),(473,77380440019358050065744024),(476,1135030266232406189),(477,5111746645579737203898181124661334),(480,35560905819831812094813319230094999602),(481,1148554810352296158),(482,136904567234744),(486,1121495824360300692),(500,140754199945369),(501,487335859246940646841591849113081996525609),(508,140204444229815),(513,9187302806956109193367),(519,12656071686493060488735460283912548797970647204325777981481010),(521,170160791926438952717994361940140217565234),(525,9298167925029462835233),(531,1148554809949536449),(532,864790095777169465),(533,1080994218402095276),(534,1121523314969731241),(535,9371810780640545595444),(542,9372081002115880681535),(545,131953475952757),(555,136904567087273),(557,1008923976489754678),(558,75264487748615771623170200),(560,41875022619831069481090273877569626185),(562,557140121178913982342218580117),(563,117659824447540),(565,1135030265761988703),(582,1474612),(583,93695551328666912121307177),(587,125907638993091),(589,572025878662799413),(590,68915929883496310778380439),(597,69521167628621113042854050),(601,19608222447092197873896612441937330184),(603,6198790603742216781847),(608,314474553190431071832455446553),(610,316951037510393065033488023590),(616,945856920660845050928649199710),(625,8560226109437798318232),(627,77077913371531910118367390),(628,75566387153118903494156440),(632,1085497267938148553),(646,314469112581547967632357605446),(649,1071986469458493610),(650,9408970018003714105542),(655,2393611566453467104495607900201001),(669,125356406186101),(675,1121528813870047413),(676,136904298733751),(677,1139536612960870563),(679,132507057823900),(680,2353024464324866240915466090856486),(682,9298240007367613317285),(689,132507192058014),(694,97024229988787192099962935),(695,1040457421293019305),(701,123709152469149),(712,76776087826061568215875768),(724,140204444623077),(763,8671014675666288681116),(772,1121528813870030941),(774,4543792128910556670620391628243080),(792,945894396807562521607647592551),(793,2596462899286652648790525928161321),(794,14020102025498824769601),(799,9408924972110560370878),(800,1135032464785186902),(801,628949710917721081049976316015),(804,9371999954910009155680),(811,9371999958216127406176),(812,1148554809747972279),(816,1153061708111732919),(817,69219341984065531151794349),(818,5050916743394679669163229658980468),(819,8892375605650315206863),(820,3449129),(821,1121500773102297238),(822,3547457),(823,38388006990271437697941569),(827,76776087826061567611822249),(831,1148554810351870121),(832,316950432789386484268258631712),(839,3481929),(841,3252503),(842,136905372770529),(845,3449113),(847,3514649),(849,140754199961753),(851,1126024165751013557),(856,118211594526868),(863,810742502202335397),(864,2535593383625649662643498148962357),(865,9224430498228949393557),(868,9408924972110828871846),(869,3449141),(872,75264155630643657657573528),(875,3449143),(878,3547447),(879,136353804632183),(880,75263528355776758612803736),(881,3416379),(888,2596462898379958297593651799719968),(890,1032506977249740927787684634722),(891,139104932602039),(894,1121528813870129336),(897,3449175),(898,909835989534924979),(900,8634103164867244302422),(901,93700016026269977133449303),(902,316951037252296291032754626622),(904,14093889002891697987639),(908,3416411),(911,8438014772809316078122405770747954),(916,3514721),(920,3449189),(922,128658162294893),(924,1035953272043929705),(927,3481959),(930,9261233903387966488735),(934,139103322128532),(936,14093884498193632993367),(938,1720444884563533889),(939,37782916823603373620502569),(940,13134644787066249257001),(941,98967523492005),(942,1540300897455366214),(943,14020097521897586565173),(944,136904701452472),(945,68915560935102388437794964),(946,93998336375069806460190758),(954,75264118741668456721490103),(964,140754199847065),(965,14765711508),(966,136904768397481),(968,1121496924676415527),(969,693273021061307823869334331412),(974,9187311813598091051032),(976,8486367000222912290855),(979,140754200338633),(983,5152301559452525767427707602731061),(985,1835104),(989,819754098428944425),(991,70126220951346671708127383),(995,316951037731938666243884040242),(997,94003354556004345949380670),(998,6490987639850473942446951000186940),(1002,96718751605168340300398617),(1008,1153061708111864023),(1016,31905163743082950008709104498356502620),(1018,871548477895258300936769609801),(1020,125908847050953),(1022,42540184515162581979670905412962877610),(1031,1062977070777835684),(1037,96718751605168340300275737),(1039,693275741144456008227447054358),(1041,1121528813735911607),(1044,316950432568012046783952101408),(1081,76776087821557967179022454),(1092,126458199982199),(1111,76776087826061567611805865),(1119,139654621479031),(1126,1400689861379940414),(1132,138555109965941),(1137,812120101089475198925517692953),(1148,945856920660845021241768067166),(1152,125908175839380),(1160,3383607),(1164,75566645434563579096678556),(1165,1148547113099608242),(1167,93696436884977388666372121),(1168,93998041227164627107242025),(1170,1126025815018365091),(1175,9408965514404086792414),(1177,8892375604550803161244),(1178,14899929238),(1183,125357950304453),(1185,136905372795105),(1186,136905372786913),(1187,136904768757953),(1188,1121496924677259414),(1189,136904768413877),(1190,1121528813937238197),(1191,14430027926),(1193,3416421),(1195,11806488217657465544729),(1198,3137879),(1200,140204444549313),(1202,1121527164602982598),(1205,1044962122512498852),(1206,1085496718383685828),(1207,136902688022697),(1211,1572928),(1212,14093889002893308862526),(1216,136904701288617),(1217,140204444623080),(1218,1080987069898653895),(1221,1148554809747972277),(1222,128454456228003824288448520),(1227,140754200043701),(1228,16711614569),(1230,3416445),(1231,240),(1232,140204444229813),(1233,1040435979809480854),(1235,140754199961781),(1236,1044961022799651021),(1237,9445881521098727342287),(1238,14094467229),(1239,569517405213664151447910146197),(1240,136904768397465),(1243,103366958029716727928602697),(1245,138003609215126),(1246,633898146454999612642135916720),(1247,1135030265494208708),(1248,2353024463720846170076555086585881),(1249,14020102025498220863548),(1250,17249018049),(1251,140754200436937),(1252,13135203309295204466693),(1253,128658297356387),(1254,1720445434923245630),(1256,14093889002891899494462),(1258,8781695141208057634985),(1262,107599010100150317097787465),(1264,1121499673590669476),(1265,11437512786193838170134),(1274,14020102025498824900705),(1275,1153058409375244457),(1278,103366625961301253300871193),(1279,1135024762365378655),(1281,316951037768863681239036125257),(1282,3137847),(1284,108202919607636519910039593),(1285,923336890933092514),(1287,846777897163571353),(1294,2596457949339663019897467078934560),(1295,14093889002893308837953),(1300,2596388618048186531750178678300697),(1302,127008492937417),(1308,14899929286),(1313,13171538274111136899113),(1315,1126024165750923445),(1316,127245013962608825571139634),(1317,314474553264195515285078712342),(1318,136905372770488),(1319,136905372475573),(1320,136905372786881),(1323,9445881521098995851486),(1325,1148554809949479105),(1330,1153058409979224233),(1332,1753174),(1333,9445881521098995720375),(1334,1396172513696210985),(1342,819738699427684393),(1344,819747501359243321),(1345,126458199531639),(1347,115459500142646900101660766),(1350,999917328266600627),(1352,93697912764109926076661782),(1354,9445881521097116483766),(1356,564565342529852251021092044888),(1361,132507057873052),(1363,9187564044323543351360),(1365,292183168932461100278200188953),(1367,137454725652658),(1368,1126025815018348707),(1369,1126029113553232035),(1370,1720445434923302967),(1372,69955288796948730764660845099535466578),(1373,9187537021625664159913),(1374,139653010841695),(1375,139650863120447),(1376,115460902140262185182421086),(1378,871548476862227120910104010777),(1380,9187532492732100952104),(1381,14765711556),(1384,8818561578617231671459),(1386,76775054497614274967289972),(1389,1044957722989633672),(1391,139653010866271),(1394,248),(1395,963869282814124084),(1396,1008923976355536948),(1398,2393611564942162283058425892487221),(1400,140754200043673),(1401,136904768413849),(1402,1153058409375260825),(1405,1711438235534401581),(1406,1026943874704900191),(1407,136354475982943),(1411,140754200355017),(1412,136905372786872),(1418,1884262),(1419,1490998),(1420,77380107905922523895234720),(1421,1049464071194730693),(1422,2064508),(1426,136904298733721),(1428,1026938371308290143),(1430,35062649253004380356386857),(1432,1035946125218586774),(1434,136904701190297),(1437,140204444229785),(1439,1121500773102297254),(1447,70126184003808730751205512),(1455,136904298733749),(1457,93696436785893249061896230),(1467,12215287859),(1468,1873550777138995225),(1471,38388006922709195003633705),(1476,69520023853916902279889046),(1484,1153061708111863998),(1485,136905372475561),(1487,9408960999806121476265),(1488,314465182982266348834113527833),(1491,6288116494233228545185136960225321),(1492,16980353196),(1495,314469112581547954985826164777),(1497,140202699579566),(1499,136901614280841),(1500,8744675526429528965284),(1503,1153058409979240617),(1504,120960373399705),(1509,14093889002892570714209),(1512,1153058409308528824),(1519,1540284404713578521),(1520,117659958689843),(1528,1121528813735911605),(1530,116012302827723),(1532,137454121836722),(1533,567629871837675358611850326545733700517970),(1534,1121522214787014809),(1535,1153061708111732943),(1536,1153061708111470767),(1537,11806479210458210820121),(1538,792339660297410452470301990964),(1542,1144046262788341919),(1544,1004412131129745566),(1548,13691871431),(1550,8634112153374935605300),(1551,1071983720276762790),(1552,93700237387198861648117847),(1554,963877533245440151),(1555,1144039664710877279),(1557,108202661326181395658629161),(1558,1121502422168313908),(1559,1044961022799659209),(1560,75566571647587285130903714),(1561,103366958043230825345597513),(1563,15101305004),(1564,819742003801809045),(1565,1135028615018684588),(1566,1135028615018684581),(1567,136905372737737),(1570,93696437020085377554636822),(1571,1031449121452785831),(1572,8486511180284925648935),(1573,8486470657790595989656),(1575,1031448023820239004),(1577,1540287703919812681),(1579,115461787854164013800415294),(1582,31133455745716408388345897),(1585,70126220951342273326072006),(1586,1728598),(1587,139104932946113),(1588,16980582569),(1589,140204444623049),(1591,136902688039081),(1592,136901614297225),(1593,136905372541121),(1595,1031425481885638804),(1600,140201558548671),(1601,37783211944467164469592089),(1603,75264118597542821405933727),(1612,13020618931),(1615,6936804533563641110676),(1617,1153045213423902880),(1619,9298240007367613456556),(1620,8412724221584354345055),(1621,139653413519479),(1622,1144052859924906113),(1623,1144052859925168257),(1626,1126026914529951907),(1627,945858734049718605652673159230),(1628,9372081019710214209631),(1630,9224435015574619766959),(1633,8486511180289757937703),(1634,6490940593293536069464616661205054),(1635,7261682063566814223793992525217878),(1636,9371954894725687779380),(1639,126456052047991),(1641,38884584395476322235480289330435260516),(1642,314474553264218049226805157913),(1645,139653413257335),(1648,138552223989949),(1650,9298212981914779746415),(1652,136905372475575),(1653,138553767395445),(1654,628949710696333104182169960566),(1655,828762948898160788),(1660,41543162098845817585492204413221437602),(1661,1144052858851164289),(1662,628949711471168437062875930805),(1663,940903345712733296570326089820),(1664,105565196886077),(1666,136904768495769),(1668,995395035397914781),(1669,1044962122311327951),(1672,9187564044324349452482),(1673,1008906380612722742),(1674,1026926280371372095),(1675,115461405778073),(1678,106663500767381),(1679,131954281726015),(1681,767592345487634866357978972216),(1682,8265006119721876037656),(1684,59487618320241413441401022964531200087),(1685,1035933475935141951),(1686,8486470657790662926487),(1687,6490995065678759820905995803025514),(1688,1126024165751013559),(1689,114855037223832386125332572),(1692,1135039062526656641),(1694,619045283687622302266452934804),(1695,93095774639526633083830374),(1699,569491108309670555356087484476),(1700,8486367065098930667583),(1704,9224421501476128989362),(1706,767592344971126032294111789128),(1707,138554573095029),(1708,4706091025564679449181886164041894),(1709,9445854494553026257077),(1713,1616848895437365289),(1716,1040457420286271559),(1717,940903950175643103884913459292),(1719,123157382692915),(1723,940910599267759072385698594840),(1724,13020602547),(1725,9224430489982008205461),(1731,623997346445266222128456769692),(1734,1035953270701187124),(1736,38386973733879541745991718),(1738,93700606322080336913023079),(1741,9371999958213174616116),(1742,9371999949412451016790),(1743,878301993499820183),(1745,5071218966085360156933259036893352),(1749,628941246444456140531905126452),(1755,864774695164502069),(1756,1153058409375260853),(1757,76171182081800995752820888),(1759,9224435015574619766949),(1762,41875022619831069481027216334484217918),(1763,12655042965142554468407),(1764,1080990367829262441),(1773,15348267599905558347841),(1774,1008928926440472767),(1779,76171514145678780992651318),(1780,9187509997278986649769),(1781,7261672159442037112016972511215714),(1782,1035945570563047519),(1783,1148554810351853737),(1787,9445881521099197112479),(1789,7261682063567183158675467857035337),(1791,136905372278937),(1792,93701049043938105942311015),(1794,631424987086833893899190780062),(1795,7084306385671010312231),(1797,1044961022799544493),(1806,1121523865665396945),(1810,136905372377257),(1811,1121528813937238199),(1812,1121523314298626201),(1813,75264192600716638376313001),(1815,255045269985431156882185461785),(1818,8486511185784699068518),(1819,38219645809705563672320320992006635570),(1820,37887541585330514138917159141991063617),(1824,75566645434564679346725034),(1825,616563661248256823829464424600),(1828,1058473471150538953),(1832,9408965514404086735070),(1835,1040457421494452397),(1840,93700237531319549295919200),(1841,1153058409308135593),(1844,1126026915805282482),(1852,11437949669445170823223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1866953 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9dc6ab89450175 0x134c4a585d904fa 0x11e47b804719d6 0x135c6ab8e2510b9) (w 0x59a134cceb11b6 0x192c05d41e783ce 0x115c0d940bb8ba6 0x134c472826903ba)) (q (w 0x10c4505880e8367 0x30bc4d6847b0a9e 0x9be132832b0ff2 0x230401b81e51bcd) (w 0x1b5c13783cb169e 0x23943e18bcb0efa 0x23ec13288750c4a 0x174c32588cf18d6))) (q (q (w 0x23b447b8c73113e 0x23cc458832b12da 0x9a40d9885d09b2 0x134c47b804711ca) (w 0x8546388860808f 0x21dc13783cb169e 0x12b44388c731306 0xcac2ec824f0b42)) (q (w 0x6ce2e084d304ca 0xdc0dd80d707c5 0x21b4060810f1cae 0x170419582650366) (w 0xf7a06bc4d30bb2 0x25ac438825d042e 0x32a087c4d31b92 0x9741ef89ad01a6)))) (q (q (q (w 0x3dc26c886c8197 0x43c065884710ca 0x43e26985d90ba6 0x181c21983fd15cd) (w 0xd40668697060e 0x347441681010816 0x33603b859b00f6 0xb5c0428745056d)) (q (w 0x45c6ac804d196a 0x158c0668113026e 0xf5c1ab82a70aae 0x176412786250542) (w 0x260c1a68325065a 0x218c4328869108e 0x33623a85d30c9a 0x3644430815b047d))) (q (q (w 0x4de0a5824f0b42 0x2040ad8d9110c1 0x194265814b026e 0x13644368475019a) (w 0x211c434886510c6 0xc942ec824f0b42 0xd342e9864d021e 0x308209bc4d31306)) (q (w 0x1c0c6aa8e611866 0x3194543877d0dae 0x22468483dd157a 0x166c62381630252) (w 0x58e001834d0b3e 0x134455f8291029d 0xe24146821f031e 0x16840408abd0272))))) (q (q (q (q (w 0x4a40448003069a 0xa5426c8882829f 0x6ce2cd8d550122 0x166c6a482351105) (w 0x311470341e58b42 0x8562d0859b046e 0x21ec43c881f1091 0x79410a8237905e)) (q (w 0x6ca11fc69b0dae 0x134c4a585d9049e 0x5346c8888e8367 0x1c44425426989b2) (w 0x1a7c11b8269066e 0x18942d081b30db6 0x9f411f877d0ba6 0x134c2ec824f1296))) (q (q (w 0x6cc6a489788367 0x1d4046823f0efa 0x53c1ee8d090272 0x93c2cd81290112) (w 0x35e40b18003069a 0x260c4a585d904fa 0x134c2e986250c9a 0x34bc28385f2829f)) (q (w 0x1b94377876f051e 0x1c340ed41638b42 0x35540468b311a46 0xa440b186d7047e) (w 0xf7410f8419157e 0x16dc23b80d30932 0x18942cf859b029e 0xd342e9864d049e)))) (q (q (q (w 0x9f44a580031306 0x4dc6bc84d30bb2 0x170406b810f064a 0x1364463410f808e) (w 0x43c4528851029f 0x35c2e081370006 0x2924377410f808e 0x183c15e8c0307fa)) (q (w 0x74445e83cb09d2 0x20fc44d88870476 0x232c31285a10b36 0x252c13e82770ca2) (w 0x35c0878dc910e2 0x93c2e980470b82 0x35e02a84d30bb2 0x43e45184d91171))) (q (q (w 0x74209bc14f1149 0x53e41d8883083a 0x11d46ac86dd1521 0x23c4fe886d0e2e) (w 0x21843dd83c115ce 0x211c4348867105a 0x16742cd894d1c4e 0x21b20d9c5a10b3e)) (q (w 0x219462983ed1ad2 0x21843938c6f0e06 0x219c57381d108aa 0x20b4080859f0b36) (w 0x233448f423b83ba 0x110c02342698b42 0x13c36281d8852b 0x1bbc17482e50546)))))) (q (q (q (q (q (w 0xdec0df404f8c5a 0xb9415185eb158a 0x1e043c187290cda 0x23449a84330e22) (w 0x219c02786d7188a 0x2184217834d0472 0x176422b8983049e 0x404316879b02d2)) (q (w 0x20b4431869510d2 0x28a2027c1dd0b82 0xa520ecc62d083a 0x35c0cf84d3009e) (w 0x5547214295808e 0xa544c0827b12de 0x35e57280d703ba 0x5d20aac345092d))) (q (q (w 0x56e04083cb02b6 0x236467584d31295 0x23140e88894852b 0x102c61381ce83a3) (w 0x18dc46e8101114e 0x2254462862d0ba6 0x9f441c8609128a 0x33520e7c5bf04ee)) (q (w 0x23740e78a2d0866 0x74445b85d30c6e 0x18244a288c50c5a 0x225442988810b36) (w 0x16fc13e883904ee 0x1b5c377881a839f 0x31ac46288dd16c6 0x234c39c814d187e)))) (q (q (q (w 0x220426985a1039e 0x22541278853052a 0x266413e883904ee 0x235c2df8ceb11b2) (w 0x2364675878d0b7e 0x11e269804701ae 0xf7c5d4854b0101 0x28402340d787c6)) (q (w 0x74603c889a808f 0x51e430814710cd 0x1a9a023c04715c9 0x128c09c83250102) (w 0x13144434295894a 0x2845724299957e 0x51e0a388628547 0xb3e3be86d70639))) (q (q (w 0x166c4188aab1121 0x22f2168c3cb0b42 0x89441c42e3886a 0x21742e0884685cb) (w 0x1d544c1834c85cf 0x29442cd889f05d3 0xa8c572877d067a 0x2944174886285db)) (q (w 0x166c17685c1067a 0xba61518ae50efa 0x101c11d819f10c5 0x13c05d42ed90ce) (w 0xc6675803105fb 0x170420e82ed1059 0xc40a0814919f6 0x77419e80c11736))))) (q (q (q (q (w 0x113c1518ceb15ca 0x20b406680d88063 0x1ca422a80ff0202 0x15841a686070f02) (w 0xcc404689650aae 0x101431683ed07e2 0x21944318ae710ce 0x166c2e0841d14a2)) (q (w 0x30400d844f0b3e 0x33ac1548064819b 0x10141f6833112ca 0x33445888c108d6) (w 0x167c2cd8d5903ae 0x33ac060844f08ea 0xac408b893280cb 0x3d408e80d904d6))) (q (q (w 0xbc49a844d00a6 0x318c698828505aa 0x55468586370c9a 0x174c1e585d91cd2) (w 0x11d4060801b00ca 0xc419e844f19d6 0x2b941b882e90e06 0x1704434402f8546)) (q (w 0xbc0c98031919e 0x13a2017cae50546 0x2402032c0e10796 0x3862de8d79041a) (w 0x155c2b582990699 0x87c0de85530362 0x44c0a5832d07ae 0x16ec040817504ba)))) (q (q (q (w 0x1894127827701c2 0x16842e985d91296 0xa5400182a306e2 0x99400d806508ea) (w 0x196572802f1302 0x26044a581cf0175 0x355c07ac27d04ee 0xa8c01780650bb2)) (q (w 0x8469c402f95ca 0x13944cf4065995a 0x32a40e3402f805e 0x20e44298881114e) (w 0x32e4204831881ff 0x3fc2df88431162 0x3fe1a686410b3e 0x21c17a8c770101))) (q (q (w 0xbe0178ae4823b 0x327a0a0c02307b9 0x12c1dc414984f2 0x64e0a68d9082eb) (w 0x21c5d485f90291 0x1dd449284aa8293 0x10d445c41b18796 0x6c41928774837b)) (q (w 0x166c69488b48363 0x9400841c78b3a 0x30e061801187d2 0x221c42c89211b29) (w 0x8362ce859b11c2 0xb6212ec4351149 0x101c0fa426b981a 0x293c0c681ac84f3))))))) (q (q (q (q (q (q (w 0x9f41f48d570c96 0x13f44cf41ad99d6 0x33ac0d6827d0bb2 0x47613e811c835b) (w 0xa8c0d681c30bb1 0x1184472429995ca 0xb5634a833c8563 0x218c43681930f39)) (q (w 0xb661a6824f0b42 0x11dc14683ab1b7d 0x23944458baf11da 0xcf416c85c1113e) (w 0xb9c05a8371069a 0x9d414082d50062 0x6b40ee811d0532 0xbc57282a3008e))) (q (q (w 0xa662d4899e8503 0x2b9415181ad0502 0x5a4111820c835b 0xeac287855705b6) (w 0xbc023837108ee 0x234c2df88e4841b 0xa8c1068d568503 0x168431b8108841b)) (q (w 0xb0414741098522 0x87c1488109069a 0x12140c781430046 0x143c28985b90906) (w 0x50c28c41098b42 0x466016821f0232 0x63c28c85b707b9 0x464148805b051e)))) (q (q (q (w 0xdca02dcceb0b42 0xc84147807d052e 0x35e428c8705031e 0xd34160805b0b72) (w 0xb6c11185a10b3e 0x1f46ee405b99d6 0xf0c635861d152a 0x22402d80210c6e)) (q (w 0x42429985311546 0x282425d85570662 0x1b5436c86e30e7e 0x33ac140814d14da) (w 0x11c1b8859d0b36 0x5a41518ae5005e 0x8340d6822305b6 0x145c14a875a80b7))) (q (q (w 0x11dc1d584ef051a 0x2b941b8820d00b6 0xa14526405b82d2 0x38d40a7410999d6) (w 0x155c50481c7198e 0x14c36c806b0e7e 0x2a5415e8e05174e 0xb6c0b485a10b3a)) (q (w 0x14e31b822314fa 0x312441d82391171 0x22e2035c223029a 0x195c3be89d11b3a) (w 0x1ac5b184c50dae 0x14c1a682e10582 0x11c2d0859f06e6 0x99434a805b14fa))))) (q (q (q (q (w 0x5a416d810909de 0xbc15181ad0446 0x1b5c0b1405395ca 0x1e2c14882350832) (w 0x34c0e682c1011a 0x18941a68b310b72 0x2ec4c180cb01c2 0x14c1e585d30bb2)) (q (w 0x166c34a84ef04ca 0x42402d8a7d0b42 0x6b4111816905b6 0x14e0178ae50546) (w 0xd34321892116c5 0xa040a685a10b3a 0x30e41a8802c8233 0xffc0258ce10012))) (q (q (w 0x37aa004c3cb00fa 0x3ec00483730b7e 0x155c198892f0c3a 0x16742cd8a090976) (w 0x88c0b481090b3e 0x2631b8281029a 0x220b1c5bf1071 0x31ac14082db1ac6)) (q (w 0xbc02380530232 0x88c53e82a315ca 0x48a004c05b035a 0x267a029c4f504ca) (w 0xc9468840098012 0xa942e98ceb065a 0x38bc460805b949e 0x2394639864d1162)))) (q (q (q (w 0x16842ce8843113e 0x1934639805a8233 0x166c0d1886c80b7 0x81445341238b3e) (w 0x2fc414088390c82 0x166c639805b0246 0x3b43c5418f8b3e 0x12642dc80d3039a)) (q (w 0x38dc2ec80cb01c2 0x534449826505a2 0x218c44b869509de 0x17040c78895027a) (w 0x244cf81190b7e 0xbc2d0859d02d2 0x88c0d682a315ca 0x215c14886f08013))) (q (q (w 0x11dc0e682c10202 0x215442588510b72 0x88c17c80e11056 0xb9a069c24f0796) (w 0xd3417080d3009e 0x13bc2d480bb0bb2 0x6b4151802f0d2a 0x13e57280090446)) (q (w 0x34e42e85bf10a5 0x2b940278ceb1c4a 0xb92027c0090546 0x37bc1a683170b7e) (w 0x33ac32080d303f2 0x101c34040ed8446 0x2144426862d0202 0x217442a884b109e)))))) (q (q (q (q (q (w 0x99401c81e71056 0x71e07684ef0d2a 0x20b44338ae703b1 0x7662cf85c110c6) (w 0x13bc0e380310176 0xbc02780ed0d2a 0x88c0d682a315ca 0x2fc4069404f8012)) (q (w 0x2b940278b9b05ce 0x2162027c0090546 0x355a076c03902ce 0x2cc20f3c04f0546) (w 0x1e2c5658077018e 0xe5c58d807c818f 0x6b401780ec83f3 0x2b9402780090446))) (q (q (w 0x13d4132400983ce 0x2b940f3800901db 0x79e6968b308013 0xa8c02780090679) (w 0xd3c5a78c2e8013 0xcac1b5836f073e 0x117c1c98430809f 0x13c1e58acb135a)) (q (w 0x13d44308c7106de 0x1e9c1e280ed0656 0x47c20142058b82 0x321c612411f815a) (w 0xc1408f820d8046 0x7c413685bd1a7a 0x87e27d8d56823f 0x33ac44082399296)))) (q (q (q (w 0xa8c01785bf040a 0x33aa102cae50012 0x24102888b0472 0x14a11cc2a315ca) (w 0xf2c565845f04de 0xcac27a836f009e 0x31bc01b82390f4e 0x2b9401782051116)) (q (w 0x14e00481ad0546 0x29e64c80a71711 0x11e41928a471895 0x2040d88457014e) (w 0xc94523800a814f 0x1b40cb400b88f2 0x34c46a88b890336 0x2042ec800b1932))) (q (q (w 0x2e0178ae5035a 0x22c4460846b0321 0x1b62cf859d11ca 0x170420e823b10c5) (w 0x21945738092832f 0x2b9422b800a8337 0x125c1d6834a8017 0x11dc1d58d310a1e)) (q (w 0x167c2ce819a8363 0x339465c819c8337 0x210c47288b11182 0x16741a6819b0b82) (w 0xcf20cdc0310b3e 0x6c416a819b0b52 0x204053800b04da 0x2b94017804706e2))))) (q (q (q (q (w 0x2e02981ad0546 0xe62053c5a915c9 0x29c0cd826d0272 0x6b4151802f008e) (w 0x2c49283cb00a6 0x29e57284ef0d2a 0x2241518b5f0571 0x52c00e419b95ca)) (q (w 0xae41fc82ef157a 0x175c33186250336 0x31dc10c808907ae 0x29c19e826d0272) (w 0xa8c017804708ae 0x2c49281f708f6 0x9b463b401d95ca 0x1160fb8044814f))) (q (q (w 0x66e13585710539 0x66c12680ef0159 0x29c0228271056a 0xcb41eb83d5009a) (w 0x36fc08d828d0952 0x6542878cbd0a2e 0x7dc1e5801d0756 0xdc4005847b124a)) (q (w 0x6b41518ae5005e 0x155c18d80b08017 0x16741d5850f04ae 0x59c424804706e2) (w 0x220c199847b0072 0xf2c43e8409005e 0x17044308ae51562 0x6b441782a31116)))) (q (q (q (w 0x14c004800b10f6 0xd342d48886803b 0x102400e88850a1a 0x2ac41e5887d0666) (w 0x220c41780470b3e 0x222c2e0886110f6 0x6b40298ae50546 0x76004800b005e)) (q (w 0x221a026c3070c61 0x1bc2053c0090016 0x7344428291157e 0x176407085b908ee) (w 0x17443c84ef069a 0x1a542e0886117e2 0x4f443c81010b52 0x29c34a8bf110fe))) (q (q (w 0x21840b3801d0102 0x20bc44588830b82 0xa8c572802f0016 0x6b402980390012) (w 0x22042df888a8017 0x9b431b85d6803b 0x642053cceb0073 0x189c21c870d0f22)) (q (w 0x269a058c59f0b3a 0x1cfc02640e18c96 0x314026c69d0d2e 0x1dc0808035011a) (w 0x225406988d5060a 0x38946d185bd1a7a 0x2c432083cb149e 0x384462840b0c4e)))))))) (q (q (q (q (q (q (q (w 0x9b414080a7069a 0x16fc41c8ceb03e2 0x11c2df88a711ae 0x2b940178053035a) (w 0xa8c0058009003a 0x2b94070899e814f 0xa8c004801d19d6 0x2c6ab40c58016)) (q (w 0x18c04040ef8546 0x19fc036811f0296 0x210c467840b19d6 0x1894532406d9162) (w 0x11415d849d0e1a 0x52c59f89490dc2 0x1b41a68cb90322 0xa042cf859d0c82))) (q (q (w 0x233c2058ceb04da 0x322036c8b11086 0x23b403b808d009a 0xc141a6803504c6) (w 0x227c0698da31a7a 0x38942de86250c6e 0x1b41e585d7149e 0x314467840b01de)) (q (w 0x7c405388431162 0x33ac140801d04da 0x6b400480530016 0x11c0178ae50546) (w 0x1a5c18387548013 0x102c13183270b36 0x233c44f841b006a 0x242d988431162)))) (q (q (q (w 0xffc07d8c108017 0x16cc4dd89490cd6 0x1a6c37787d4805f 0xd42058263058e) (w 0x20e445388c5112a 0xd34030800b0b7e 0x389431b80d30036 0x252c27280e1149e)) (q (w 0x33ac017808d134e 0x2e0508d570012 0x1704432402f80aa 0x1704416404d9162) (w 0x170443140539086 0x9d417b406d913e 0x1dd2053c06115e2 0x174c4a5845701ee))) (q (q (w 0xa8415340c589de 0x318c4d184c700ea 0x199c05482d70e8a 0x16d42d985b104a2) (w 0xc94196894b08ae 0x1d627785d9018a 0x12940ea812502f5 0x170460e40c98b26)) (q (w 0x155c06483ab19ca 0xec451c84330c0e 0xc1c47183610662 0x1a7434b822b0d1e) (w 0x242d880470b36 0xd42d4834d09de 0x324163806c8193 0xc6c03a8b31011a))))) (q (q (q (q (w 0x14c01a840b018a 0xb9c2148031009a 0x16a4170894b0bb2 0x29c4cf882309de) (w 0x115c00d80a1005e 0x2e00485b50016 0x8dc16387a10965 0xbe09e85a10b36)) (q (w 0x7940ae82150f3d 0x1a5c115891102ee 0x11c205802f0d3a 0x12ca017c035027a) (w 0xd4017887f1986 0x4f402385a10b36 0x20bc0c9883a805f 0x22a2036c831106e))) (q (q (w 0x21ec452888f0326 0x4f42d0806d005e 0x8fc3be8710805f 0x2124428884b066e) (w 0x2346848125005e 0x32c0448b310f16 0xb841a681090252 0x1a5427785a9056e)) (q (w 0x4f400485b50b62 0xbe005807900b6 0xffc03e82b31471 0x16fc68a40758b66) (w 0x1d0c36e82331c02 0x166c140814d0976 0x7402385a10b3a 0x139407a40a781a6)))) (q (q (q (w 0x1d419880a71612 0x2409e802f19d6 0xbe03c805b0016 0x389427e82fd19d5) (w 0x1e4005805b005e 0x16840c9886c805f 0x199c3df80d080eb 0x218c03a8155000a)) (q (w 0x16c41b885c110c2 0x1a5401882e70036 0x16a41a680091a0a 0x33ac27785d9049e) (w 0x1e40058dff0166 0x39c30640c5805e 0xaa43df878b01b2 0x16cc2d880050cce))) (q (q (w 0x13bc68286951bfe 0x2392002c07919d6 0x222c44f80050326 0x34141a6824f018a) (w 0x13bc2d480310bb2 0x2cc67582e70d2a 0x1e40178dff0036 0x267c00580090b42)) (q (w 0x233c2df88c4800b 0xbe73c8ab48017 0x229a062c1631085 0x2cc2064c8b10b7e) (w 0x170443040cb935e 0x6447240d19116 0x65a00cc1230b82 0xb9c5cd831705c2)))))) (q (q (q (q (q (w 0x1402980190816 0x33ac34a8031009a 0x1d603a88628033 0x170421e8dc511c9) (w 0xb9c170824f00ea 0x640ee8d050bb2 0xcf434a84ef0062 0x33ac30280050b3e)) (q (w 0x1f2c1194019809a 0x16842cd843d1182 0x18942ec824f0c0a 0x35640a58d050516) (w 0x242d881dd000a 0x1d6675801909be 0x219c21788cd0465 0x18940a580750b82))) (q (q (w 0x17641458d59049e 0x16842cd81dd1a0a 0x181400280090b62 0x1d6675801909be) (w 0x251c217826910c5 0x2e6c0d940d98c0a 0x364018887103b2 0x142e088670812)) (q (w 0x33ac00c84df009a 0x23ca06cc07500a6 0x10240be80e78d2a 0x1406c88751182) (w 0x33ac00c804d0c0a 0x64101807500a6 0x139408c401999d6 0x2994315894d10ba)))) (q (q (q (w 0x181465788cf05c2 0x13f416240758c4a 0x174c44f806509ca 0x18942cf807516be) (w 0x174c553806480eb 0x231206cc62516be 0x36465782e117e2 0x1d42df86270c52)) (q (w 0x63c06940758c0a 0x7f45cd8bf11612 0x101441940d984ee 0x267a077c27903ea) (w 0x3662df801901b2 0x14641b80511169 0x2d8a07ac2250189 0x71c03587170dba))) (q (q (w 0x4f400180ef1c6e 0x10e407a8de9133e 0x16c42d0859f0b3a 0x1d42df80510b6a) (w 0x1406c80090032 0x22442d0819280a3 0x22e400188bc80d7 0x37a4540884f00d6)) (q (w 0x179c06c86411122 0x21f400485b50b62 0x1e445e406b800a 0x1ac07dc8c101b3) (w 0x36400c406b800a 0x1ae002887d00d6 0x1444218dc713f9 0x1014050801900ea))))) (q (q (q (q (w 0x10e422780050b3e 0x144458410980d6 0x466084806b089e 0x42408c80791159) (w 0x46603c88868213 0x221c5f88003063d 0x222c00e80d10c4e 0x20bc43d84070232)) (q (w 0x221a035c06b0212 0x21fc08c801d0d2a 0x154062410980d6 0x31603588370142) (w 0x4240358051119d 0x137c21d806680a3 0x37a434a85f7027a 0x18142da85b10b42))) (q (q (w 0x19e5af85b30af6 0x2ca454c8409114d 0x23c30285e500ce 0x704447406796be) (w 0x23c36b8703123e 0x19c2df8c56811f 0x2d7c047877d157e 0x168400c807500a2)) (q (w 0x42430280050012 0x22f2028c0a1018a 0x1ac45a86410d2a 0x14406c800500a2) (w 0x328c58c4051800a 0x1d341ed85d701aa 0x16cc03c84250c8a 0x1ae06f80b280cf)))) (q (q (q (w 0x1ac00cc01901a1 0x14400485b500ce 0x16cc05180b280cf 0x2400c806b8b6a) (w 0x66050806700a2 0x33aa028ca0310d9 0x6457980a10386 0xc40cb875a80cf)) (q (w 0x14b414688230a26 0x21c46cd84090d2a 0x33ac30285c110ce 0x115c05f40758aae) (w 0x23cc672852d051a 0x1d2047c55719d6 0x170443886951992 0x18140028371011e))) (q (q (w 0x13403380530032 0x144433407599d6 0x13400280470b82 0x1402382b100ea) (w 0x672028c075009a 0x167446088e513fe 0x1524431408f8b3e 0x23c2e086291992)) (q (w 0x14023807500a2 0x19c02980190c0a 0x1a544384051809a 0x33419e407599d6) (w 0xc43a8877d0e06 0x38ac2e0886700ea 0x16d42d88ceb09be 0x7fc0bb40758012))))))) (q (q (q (q (q (q (w 0x1df434d86690f26 0x166c20d82e10c0e 0x23e13080350c0a 0x32e4047882311e5) (w 0x39c46084090c0a 0x14c023807510ea 0x33ac26f8e2b05ce 0x1d600485b50b62)) (q (w 0x238c37d817f03c5 0x23e02388c10812 0x219c20480db11c5 0x2594198808f0b82) (w 0x75c18d80750aae 0x38ac1738d590296 0x134675805109be 0x16d42d8804700a6))) (q (q (w 0x19c00c80050012 0x91c23240518142 0x303410d83a304d6 0x6bc011851315a2) (w 0x27845dc83250616 0x12c09f86630bca 0xdc4280812d189e 0x181400285b50b62)) (q (w 0x3842a480a104da 0x16cc028857b0032 0x16c408e8de90012 0x355c02880090b6a) (w 0x28400c805101c2 0x182c31285d680cf 0x1df40a58b3f0576 0x30cc20287030322)))) (q (q (q (w 0x2c14084390192 0x19c4cf84ef0c82 0x167c2ce859b0142 0x1441368005008e) (w 0x335444b40478032 0x2394463883b10aa 0x144023894a80cf 0x151c4cf40478032)) (q (w 0x64028804700eb 0x11e31b899e8033 0x14600c834d134e 0x23e0358e251b75) (w 0x5bc2df8afd1531 0x2c32080c9080a 0x2fc2d48dba817f 0x2684028806b011e))) (q (q (w 0xd342ef8021000a 0x20da002c0090032 0x18dc6ad4051886a 0x23e13f8b9e80d7) (w 0x177c00285a919d5 0xcf40048019069a 0x641a685df000a 0x13d461740058012)) (q (w 0xd3200cc5b30b62 0xc0c61f8c6b01ea 0x76320801d0b7e 0x252c00e80bb1aad) (w 0x33ac2ec827704fa 0x7600480050032 0x183c07c8e1d0899 0xffc51c836d15b6))))) (q (q (q (q (w 0x7417d80a70662 0x17641278bb704ee 0x16cc2d885d31296 0x1400c8ceb12de) (w 0x1400c821f0012 0xb1a002c0a10012 0x145724009812e 0x6612d848e800b)) (q (w 0x238200ec4dd0351 0xd945cc409780f2 0x742f240a794ae 0x34c400183570eb6) (w 0x11d427780c102b6 0x115c00d8060803b 0x14dc4c240bb97fa 0x316251836f06d6))) (q (q (w 0xdbc06289a90aa5 0x10c2062ce0b0946 0x3361e58acb135a 0x32e56580cb0f15) (w 0x346601823114d9 0x143a06ac6930315 0xee60c803b075a 0x1bf41a182f11379)) (q (w 0x1c272851509ce 0x3662d882cb059a 0x36406dc4351195 0xb3400386251356) (w 0x37e57f84330596 0x232417f822d133d 0x31ac46540e7884e 0x37c46380e704ba)))) (q (q (q (w 0xb2422d81ef086a 0xc206fcaff0866 0x18942f380df132e 0xc206fcaff086a) (w 0xbac028800b023a 0x7bc01e88511c5e 0x11cc1e484350bce 0xfe422d40e78666)) (q (w 0x10d446482db01ce 0x232a073c433084e 0x39c12e85d309f6 0x2bfc3128435118e) (w 0x39c31f80da81cf 0x394206fc0df0866 0x320206cc63f01b2 0x39e30f861b0ace))) (q (q (w 0x20d412d84150aa1 0x179c27786411676 0x2f8415d84271176 0x213c164887d029a) (w 0x22f406c88b91736 0x37c219862515fe 0x45436a82ae81eb 0x262c2ea8867049e)) (q (w 0x2e6c15d82c901ea 0x22f4219862501b2 0x43a07acaff01be 0x282428d8735045e) (w 0x45414d873b0826 0x2ddc43e88890b82 0x11cc4c5865910ce 0x10cc21388bb1172)))))) (q (q (q (q (q (w 0xa4413b830081f3 0x17343ab841315ce 0x190438483af03de 0x3e4277858715fa) (w 0x213c07a86210aae 0x11cc07385b11736 0x22f414f80d91172 0x109c06f88bb116a)) (q (w 0x2bfc31285e70866 0xd8c0a840df95be 0x974076800a81cf 0x349402e82dd0a3e) (w 0x27dc0208db910a2 0x11cc2e583c90c4a 0x10cc0a883c31192 0x10631685e719f6))) (q (q (w 0x17673082830e15 0x31ac45281370001 0x2efc57a88511a4a 0x21a408a86d500ba) (w 0x18942ea824f0082 0x33ec0a880e71c6a 0x5a020c62d0bce 0x44a9802b13ba)) (q (w 0x1cd471c81a11a4a 0x229400d885115fa 0x134c27d84fd09de 0x39c71a84730082) (w 0x18b41e188b51192 0x37c09a815119f6 0x5e2f3843315fe 0x2674000820100a1)))) (q (q (q (w 0x2bf44e1833318ba 0x13bc46488a510a2 0x10cc1e184fb09fa 0xa5c45a84d3002e) (w 0x232a015c1351196 0xf0c465404189ca 0x231c21984731192 0x2b7c02088c70056)) (q (w 0x22020c2e30057 0x20d4205803501aa 0x1a6c36b81a114da 0x22dc12083bb0ede) (w 0x228c427801b0c82 0x13f427783c31172 0x107402084e509f6 0x5c2f38433086a))) (q (q (w 0x2656f802b026a 0xae46484351175 0x1064288435109d 0x174a028c1bd118d) (w 0x73c00740098012 0x40c007cb090006 0x11c56f405d89ca 0x107c0c040478012)) (q (w 0x36c45e40d58312 0x37e1b483e281b7 0x11c219842715bd 0xfac08784b881cf) (w 0x123c15d86210aae 0x116c0e48473029a 0x36441180511112 0x23c3d3804101b6))))) (q (q (q (q (w 0x7b459d80e70056 0x18ec125873b0daa 0x5c023843315be 0x724207401795d2) (w 0x3645cd822300a2 0x39c2f38c73075e 0x18ec0f68b3b0b82 0x2ba4023843315be)) (q (w 0x5e00b899f15fa 0x2b7c00b89a1008d 0x1c04f8934802f 0x143c65e85711766) (w 0x2b2c025838d194e 0xae2f18021019a 0xac12181e706bd 0x121403d402b8bc6))) (q (q (w 0xae01581d30906 0x145a020c035058d 0x2ee42b881af17ea 0x3a46708d870572) (w 0x7c42f189e1043a 0x44c0b040478b6e 0x14441c785548097 0x12c59f86150a32)) (q (w 0xdd42db85e30286 0x3262025c375008e 0x27542b7842d024e 0x123a028c4751c56) (w 0x127203dc1eb0426 0x7e42e9408f8dc2 0x2c7204fc64d054a 0x38c08840d98142)))) (q (q (q (w 0x224c67d8a1e81c7 0x3a61a3889081cf 0x212a07ac1591765 0x18d207cc82b02be) (w 0x37dc70241098c5a 0xeca088c637152a 0x149c0df41198c96 0x1cc44e48026823f)) (q (w 0x1dc1e383dc804f 0xb042e081f303c2 0x48e097899e80ef 0x4a092c95d0eb9) (w 0x17140fe8077002a 0xd9a009c021069a 0x21243cf8b7f023e 0x2aa00ac6291102))) (q (q (w 0x4c20c809b0f8e 0x179c00a81eb0582 0x841a686290b82 0x48c02a8c3f0e72) (w 0x1dba009c99f03fa 0x562e0875f004e 0x4c00a841905a5 0x841a681fd0232)) (q (w 0x30fc32585d70ba6 0x15c6ed4013933e 0x12458d8a390866 0x15431481fd1896) (w 0x30fc010834d0b8a 0x192c00986a30ba6 0x4ac0864013933e 0x2734594884f0f52))))))))) (q (q (q (q (q (q (q (q (w 0x15c0f6877b143e 0x93c0098629057e 0x48c4cf864b0bae 0x154010834d0b8a) (w 0x93c36581a48027 0x192c5df85d71a7e 0xd340fe8d2b133e 0x4c3da80550042)) (q (w 0x26409788e0802b 0x179c02a8013002a 0x25dc010834d03fa 0x16f401d80708027) (w 0xf2c1d585e308ee 0x5619683250656 0x7f420e84370fe1 0x171467d88930b82))) (q (q (w 0x260c33b8897069a 0x4c2f3889b09fa 0x33ec2e087ae804f 0x9c01dc0130bce) (w 0xccc2028aec80ab 0x11bc44880e90792 0x1ec43c4071912e 0xaec03883cb14d6)) (q (w 0xf0c2af84330c3a 0x16a444a88970bc6 0x1c631b85d7049e 0x4ac0388a430051) (w 0x16a42eb8895049e 0x9c42580550c6e 0x226c00988930b82 0x1dec5434027911e)))) (q (q (q (w 0x7f456a80570cee 0xd342f38cfb0b82 0x171444984350053 0x226c6358897069a) (w 0x2b5202ac013004e 0x33ec2e081fd0cee 0x31ac1a685c50bce 0x226c635803a80af)) (q (w 0x224402b8665004e 0x31ac1a68cfb00aa 0x179c44b889b004e 0x199201dc0130b82) (w 0x19dc67d834d0b82 0x4c27f85d30ca2 0x5c01440558bce 0x4c33b8cdb00aa))) (q (q (w 0x336c01440558bce 0x292c68940578026 0xff4065808d0832 0x15402b8433002e) (w 0x179c01d867719b6 0xa202ac34d0026 0x19dc02a8cdb157a 0x21b2014c0130bce)) (q (w 0x80413e885502ca 0x15646985d70f12 0x15e393876f0371 0x312c1ef821702e5) (w 0x6fa038c5d90796 0x27c065407793ba 0x11f42f180a680f7 0x26e04081408133))))) (q (q (q (q (w 0xcac040813912d5 0x160c04284e2814f 0x307c4cf832b0a9e 0x395c4b580a70d7e) (w 0x11d411781330656 0x2bcc478408589c2 0x30dc06240ab89c2 0x138423a80d707c6)) (q (w 0x2ac01b832b1cae 0x21ca055c0850266 0x22fc1f180c5986e 0x2ac29f80c10d92) (w 0x1afc1e58475045e 0x395c270896b014e 0x2ae04281330656 0x3161e586df0189))) (q (q (w 0x14fc06086c907c6 0x29c35f8475045e 0xcac72b84e112d6 0x30605580850266) (w 0x6ec215856b0189 0x2ac06080d707c6 0x29c35f8c1f010a 0x25ac23a822f0266)) (q (w 0x30bc1958e5709c2 0x26a042c4e108ea 0x6aa00fc081003e 0x1444278850f073a) (w 0x212a04dc52d08ee 0x4944e640a784a6 0x10620580408157 0x218c423882d10ca)))) (q (q (q (w 0x167c00284168183 0x267438c841d13ea 0x35e1c689be818b 0x143a074cb35020d) (w 0xf6c4df839b071a 0xf7c1918430820f 0xc2403e410d87ba 0xf2c35883df065e)) (q (w 0x1fe03f822680fb 0x4664158bdf109d 0xce68582d70065 0x22e208fcaf100f5) (w 0x13d40274123829e 0x28e0a280a2809f 0x8406c86290699 0x27c3d181a6824b))) (q (q (w 0x32c4cf85a90316 0x27e05a80d10446 0x3144cf85a90e69 0x316536862d0daa) (w 0x49e28089611135 0xec41880b310c5 0xa640938637023e 0x27c0b48223018a)) (q (w 0x16a403d409f94d2 0x2d41118893133e 0x2c2fa407b8042 0x1b542d4899d0e6a) (w 0x1ec53682971196 0x88c05a80cb0832 0x21a203dc0210bce 0x2cec0598e61036e)))))) (q (q (q (q (q (w 0x27c45a807b106e 0x3640b480210446 0x1b64115817880f7 0x187415d82af013f) (w 0x96c01a88bd0abe 0x296c41a88a3021e 0x88c16d863b1676 0x1ec2f1814d02d2)) (q (w 0x1ff44d68aa2816b 0x2ecc0e581c51c82 0x2ffc04d861d0796 0xf0c31b855f0222) (w 0x1b0a04dc5e30042 0xac03e82851af6 0x178c28081530bb2 0x1ba062c3cb0136))) (q (q (w 0x12a408b833b03f6 0x545fc89ad07be 0xf2c06284770756 0x26c45e806f8bc6) (w 0x5a4111807b016a 0xf0c03780da80f7 0x5a40108223084e 0x3ea05ac07b0866)) (q (w 0x1ce402c40c5802e 0x18dc2d482291396 0x5340b485cd03de 0x28e40468331133e) (w 0x10cc01080c5126a 0x20d202cc0b500f6 0x219c0ec8db702be 0x37bc6ff8b1d1122)))) (q (q (q (w 0x213c45e80791736 0x1ee02c8021116a 0x1dbc42386cb03d1 0x3e420e81090166) (w 0x1e5c429829702be 0x93c425885101a6 0x2c742eb811f09fa 0x1e431b85a91306)) (q (w 0x267c01081ef0446 0x2b2c06780ca816b 0x1ea062c3cb07ba 0xaa02cc059016a) (w 0x1c2015cc6903ba 0x30c200ac4f7002a 0xe3455986c30906 0x3ac1ec84311896))) (q (q (w 0x5d400a807d194e 0x1bc634802b0196 0x8452d83cb0136 0x263414640158bc6) (w 0x398400580350db2 0x214409b88a51892 0x2c741118c030c6a 0xd404f400b80f2)) (q (w 0x212c26c814d0032 0xb0c0f7800b111e 0x2c036882a8017 0x15b411180cb0832) (w 0xf2c161871f133a 0x64c434400b83de 0x2c059884710c6 0x7bc111871f0172))))) (q (q (q (q (w 0x1e458e834d0586 0x33b2005c2e10796 0x4f42ec80b309de 0x88c170800b049e) (w 0x34ca005c0790b9a 0x62015c5e719d6 0x212c237814d0eca 0x179c31a8cff1aee)) (q (w 0x317444a401983de 0x16742df80d30192 0x35aa00cc5e70032 0x22c19880190502) (w 0x1064211802b0166 0xb0c38f80c5133a 0x841a6822303de 0x25141e580d90bce))) (q (q (w 0x134c0978695187e 0x6632585d71286 0x2dfc21980d50cdd 0x211c3cd88631472) (w 0x2c6c4368ceb10d6 0x1dd435189a70092 0x4c2eb8019162e 0x30fc34a864b025e)) (q (w 0x841a689451286 0xae4cf80d90bce 0x147c05584090f39 0xac43384670666) (w 0x4bc42385d7049e 0x1a542f38ceb1b1a 0x171432589c710ca 0x4c43182bf10da)))) (q (q (q (w 0xd3406c899f128a 0x12dc691402b8042 0x2c5c0f78ba70122 0x1ea403b88a2806b) (w 0x37b421d8afb08de 0x26743be8a871652 0xd436a86d712a6 0x2c5c55f8cdb0032)) (q (w 0x93c01580e104fa 0x174c2eb89c709a6 0x251434a864b025e 0x364010834d133e) (w 0x30ac198808a8033 0x1b64065873f0846 0x2afc0f7848f1c6e 0x93c13e826d162e))) (q (q (w 0x223c2eb886308de 0x4c44b88951096 0x251434a812f187e 0x64312812500ca) (w 0x4e01080d90bce 0x66431862d10d1 0x9c3168e391149 0x300439a89cb0032)) (q (w 0x79c11e805f000e 0x2c5c13687751662 0xb8471a85d700b2 0x2c741f280130c4a) (w 0x2cb4462400780f2 0x198200cc8c710a2 0x2cb40da8ac90c6e 0x2c7468080131a8e))))))) (q (q (q (q (q (q (w 0x229a015c22300f2 0x12642988390082 0x215441d80411151 0x23400c80490056) (w 0x9d43ba831b1662 0x33ac00387390026 0x2c7408a8699004e 0x5402a401980f2)) (q (w 0x10641a680590c6e 0x2c5c14280c5005e 0x1c1f2824f0032 0x4543bd86d5004e) (w 0x331200cc079163a 0xafc2e28ccf00c2 0x175c31b834d19da 0x9c08a86ed0032))) (q (q (w 0x1e458e801b0026 0x2340604019800e 0x9d43ba869b1662 0x5c458b85d70ede) (w 0x21b46d580590c6e 0x3404675801910d2 0x1e458e83e50026 0x272c37a4019800e)) (q (w 0x2c38f873519a6 0x7bc02c834d157e 0x4c127826d162e 0x1ce403c8b1d07ca) (w 0xae00c80070796 0x214c41c8c2719a9 0x6fa017c895118a 0x2bec2df89530086)))) (q (q (q (w 0x11bc37a8527133a 0x5b439c8b1d005e 0xd342e2801b0026 0x6fc39887588083) (w 0x20c420587f500ae 0x10dc05387a3111e 0xd342e28755083a 0x2c6c06640438b7e)) (q (w 0x10cc0df8a3906f2 0x214444980e716fe 0x1dec01780430f5a 0xd342e280410e4a) (w 0xac2ec85d70c6e 0x640b68007163a 0x1e03c801b0026 0x1bbc20c869b018d))) (q (q (w 0x404131881b0982 0x57c4d38b168057 0x102c015834d0c6e 0x20ec14088a904c6) (w 0x1c44b88c710aa 0x6c009801902da 0x302003c079163a 0x1bb44a5869b0172)) (q (w 0x34440d8b170dde 0xae0298ad48033 0x34bc020c5590989 0x7bc005814d0ada) (w 0x64015826d162e 0x18942ec824f0026 0xd3415f85c50ba6 0x1c4598808d0b52))))) (q (q (q (q (w 0x1e458e800709de 0x8dc4a588468033 0x215c34d80b90016 0x1f5437886ef0dda) (w 0x23400c882b0202 0x93c00980711662 0x13bc2e986250bb2 0x16a41a682bf052e)) (q (w 0x660038079163a 0x17041738d9b0c65 0x2c5c5bb8ad50016 0xafc00c8af304fa) (w 0x18942ec824f0026 0xd342e284ef0ba6 0x1c03c8b1d0b52 0x53402088988033))) (q (q (w 0x2c5c55f81ef0016 0x212c01d886304da 0x18942ec824f0026 0x16a41a684ef0ba6) (w 0xae0038079163a 0x7bc00586490989 0x17641278b171892 0xafc27785d30c4a)) (q (w 0x214400385a9069a 0x2e009802b0032 0x2c4a5803115a9 0xd342e2802b0032) (w 0x4c2e985a90c4a 0x2e00384ef00f2 0x6666281150dd9 0x38d405d894b10da)))) (q (q (q (w 0x5b441d402b8026 0x15b40908c0310da 0x2c5c06281ef0832 0x93c1a68d2b0056) (w 0x21543da85d90b52 0x2c44b8e35118e 0x1e458e800709de 0x2c72003c01b0026)) (q (w 0x2e431802703a2 0x13420e862d1439 0xa4c2038101163a 0x22b4432883300f2) (w 0x18b43404027886a 0xae08080d9080a 0x20b403c86c11639 0x1014199802b133e))) (q (q (w 0x9e21a85cb004e 0xa7c004862d1051 0x4c03c8637163a 0x20d42058101117a) (w 0x2c5401388671146 0x3cc61e80de8013 0x68404382670036 0x5aa013caf30026)) (q (w 0x4c3d9402b8fc2 0xee08a877a8063 0x1060098c6905bd 0x10e4a48063011d) (w 0x7c43b1820d1711 0x31ac10580068093 0x2c74136805c809b 0x18b458e405380f2)))))) (q (q (q (q (q (w 0x15603c8b0900a6 0x20c2001c003133d 0x15405f88991382 0xf24009899f00f2) (w 0x10d41f28a99162e 0x14c4cf405d8062 0x1743b08b070c4a 0xe03a89810006)) (q (w 0x101c4188055133d 0x372001c0310006 0xc02ec09d166a 0x16fc337889a8007) (w 0x171c20e8bd1005e 0x17841a68b1d0ca2 0x2aec04081991236 0x9b40f885470da2))) (q (q (w 0xc421a83e50026 0x17e001847d00ba 0x398c58380ff0129 0xb8458e8651083a) (w 0x4c2f185e1069a 0x174018843507ca 0x17c58b85cf0006 0xf940098dba80c3)) (q (w 0xa22031c05f00ba 0x77c317834d059e 0x17401883e500c6 0x18e02f8b170006) (w 0x18c312802b05c1 0xae001801300c2 0x14c312809905c1 0x18600984e51612)))) (q (q (q (w 0xac26f830f1b75 0x4c001805f00c2 0x2c5a001c05d07ca 0x93c136830302be) (w 0x20d43b0808500aa 0x2c7400180311122 0x1894029402b9c52 0xac583845d0bb2)) (q (w 0x3a015ce2909d6 0x1394105854705c2 0x3e58e80130206 0x14e09e80130105) (w 0x1c644f180b7082d 0x1f3437786ed0dae 0x14c2cd859f000a 0x107458b8065052e))) (q (q (w 0x226c09e8b1d0062 0x26c400785d900bb 0x14a02fc94b0f1a 0x13b426f800f1aae) (w 0x6c00981a100be 0xae015805f09da 0x107421b85bf0129 0x17240188013005e)) (q (w 0xaa029cb17069a 0x3e007801319fa 0x60c1fd861100d1 0x3c07a83cb0bae) (w 0x13b426f802b04da 0x15445e400f80be 0xc018800f1122 0x4c06140038142))))) (q (q (q (q (w 0x4c32883e8801f 0xac0c680b28057 0x9a007c27d001e 0x3e009800f0186) (w 0x9e13e801305bd 0xf340a480811781 0x9c015c0870f12 0x30f41f1400f801e)) (q (w 0x941b48a0f043a 0x9f42ec80130342 0x33841434025810e 0xf341108081004f) (w 0x18bc012801b030a 0x1764043811d0bae 0x9f400785e30342 0x16ec013400f8026))) (q (q (w 0x9e078821d0442 0x2ee40d7800d0045 0x338410782b9155e 0xd7a006c0890bc6) (w 0xc34083402381fa 0x16ec6bc80af0046 0x278410c80150b72 0x4c01380e3001a)) (q (w 0x18dc2f1800f0006 0x20406b83da801b 0x11dc09c849f1b7e 0xd02011c5e300e6) (w 0x329c67c40278422 0xf7c1ee893f072e 0x4ec0988081004e 0x178c2ec80230a02)))) (q (q (q (w 0x18dc0018013001a 0x9b400a8dba801b 0xc0098637001a 0x2814560400d801e) (w 0x2afc00b8015806a 0x93c13d826d000e 0x8e1a680030026 0x52013ca050069)) (q (w 0x561a68abf027a 0x2f4419881b111d 0x107405283c918a6 0x1e04394877d0e06) (w 0x224201ac7830cda 0x16fc31a8d77080e 0xd42ec84ef005e 0x19c011877b133a))) (q (q (w 0x32ac1a68013002e 0x2c74018841d0006 0x2c43818056806b 0x223c26c840718a6) (w 0x29c3d188911062 0x5420e80350eaa 0xd34007803100ce 0x4c00b80031956)) (q (w 0x8c16f4055963a 0x4c328800f00aa 0x15658e8625001a 0x8c02a8041000d) (w 0x4c312800d0ca2 0x3658e800f0006 0x269c13d800700b9 0x3400780030bae)))))))) (q (q (q (q (w 0x3c4d380148047 0xc58e8013002e 0x4c011800d115e 0x4c4d38dba80ab) (w 0x10c089804680af 0x9b403583750092 0x1540c380570136 0x8c006800f0006)) (q (w 0x12401f8046801b 0x26c136806b06ea 0x3417080651bde 0x3c00180130046) (w 0x64c42c400d8142 0x18bc1a688e11136 0x4f4001803103be 0x7bc007800d12de))) (q (q (w 0x30ec0164023962e 0x2abc361802302ea 0xf2c559801f0026 0x9144a7401f801a) (w 0x8e6bc8a8d0672 0x178417080531639 0x25bc009801f0bc6 0x7e007800d0046)) (q (w 0x1642011c4f51c91 0x9b46d183750bc2 0x8c4b780030026 0x81c07c402d801a) (w 0x10dc2df80671582 0x7bc09e8031005e 0xb841a68b1d162e 0xbe66d8abf0026)))) (w 0xb400f8079009a 0x3c00183cb0046 0xfc00d12de 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1029997548557208041656664006681),(1,136904701378741),(2,958539),(3,75264524637600319347884200),(4,42374193255152605696931141604973748289),(5,9187514486585701072960),(6,1121525513254863029),(7,1121525512717901977),(8,1139547608412758169),(9,16711950528),(10,5152301556430211281463522098151518),(11,1121519466879885407),(12,38219848613990931676014828927802916917),(13,13423149193),(14,42208100649958185238297527390697873576),(15,1121525514261495989),(16,17114800353),(18,9298280519970634244249),(19,63641455782308059268323061875010420792),(20,628948804075611248268663562293),(21,1139547607070482585),(22,9187537010081396089013),(23,5152356036371442919552003876389016),(24,16711680096),(25,1044962122311327935),(26,4270938474279138789050911946683892460877447296),(27,11275534473),(28,1148554810351870133),(29,25703718965),(30,1121519463859748928),(32,1144051207436173481),(34,7896035226495579611288),(36,41376886887579688663037368007870660760),(37,192333526939127346988091116123939081117014567436009640),(38,9408961006404667703464),(39,9187514502530096242824),(40,636376444717332077614791581865),(44,77078208514919189615132727),(45,76171514199756066012725365),(60,16980582641),(62,8412683681494818029716),(63,9261233905585580400797),(64,1728674),(73,2832513182728472897552707903960502391083180084),(75,139104932905062),(77,77078208564478033480122550),(80,2072825),(81,76171514123176179643261081),(86,963859941059395735),(98,8486493184035338526902),(101,8486493184035338502296),(108,2039932),(114,42374193282393029844395479020101501080),(116,9187519005577887252649),(118,136904567234741),(119,6937153597319948840091178532266066),(123,5213195835124384379820373511143592),(130,42207329797056683996991979686967304232),(132,14020088509750865264705),(133,41377110001511760436200367958717366325),(134,9298167934927953428628),(138,27985420341),(140,103371053540202648917434408),(145,4665484102188431519459038399832129),(155,8486511190181134729257),(158,864791195288797241),(163,529896371968909834191821873204),(175,37783211944467164066930713),(205,594283460845710154168488353966),(207,136904567169193),(208,9187487460589151920264),(209,35560905814871587612039400425821470761),(237,93700237486283553022083174),(239,140754468823221),(243,1035946125218586783),(250,6937153597319948840089528862171218),(252,576948975233134506429841326232),(260,23019364405),(292,945862963887936501589583052852),(296,72846340961487382174425246),(303,864791196094103609),(320,1135033565236338790),(341,1144031965982154816),(342,37783322642963597623730217),(343,767592345487589822659620749368),(368,1144051209583722625),(371,1135006073419112488),(377,16712016073),(407,1026932878649893058),(422,2080894),(426,1638472),(486,1121495824360300692),(508,140204444229815),(532,864790095777169465),(563,117659824447540),(582,1474612),(583,93695551328666912121307177),(589,572025878662799413),(669,125356406186101),(676,136904298733751),(694,97024229988787192099962935),(712,76776087826061568215875768),(724,140204444623077),(812,1148554809747972279),(818,5050916743394679669163229658980468),(821,1121500773102297238),(827,76776087826061567611822249),(831,1148554810351870121),(849,140754199961753),(875,3449143),(891,139104932602039),(897,3449175),(902,316951037252296291032754626622),(922,128658162294893),(927,3481959),(974,9187311813598091051032),(1037,96718751605168340300275737),(1092,126458199982199),(1148,945856920660845021241768067166),(1164,75566645434563579096678556),(1187,136904768757953),(1189,136904768413877),(1195,11806488217657465544729),(1207,136902688022697),(1217,140204444623080),(1230,3416445),(1231,240),(1233,1040435979809480854),(1235,140754199961781),(1243,103366958029716727928602697),(1250,17249018049),(1264,1121499673590669476),(1319,136905372475573),(1320,136905372786881),(1334,1396172513696210985),(1345,126458199531639),(1347,115459500142646900101660766),(1361,132507057873052),(1372,69955288796948730764660845099535466578),(1375,139650863120447),(1386,76775054497614274967289972),(1394,248),(1400,140754200043673),(1401,136904768413849),(1419,1490998),(1422,2064508),(1426,136904298733721),(1432,1035946125218586774),(1434,136904701190297),(1437,140204444229785),(1468,1873550777138995225),(1485,136905372475561),(1488,314465182982266348834113527833),(1491,6288116494233228545185136960225321),(1503,1153058409979240617),(1519,1540284404713578521),(1533,567629871837675358611850326545733700517970),(1538,792339660297410452470301990964),(1542,1144046262788341919),(1558,1121502422168313908),(1573,8486470657790595989656),(1577,1540287703919812681),(1587,139104932946113),(1589,140204444623049),(1593,136905372541121),(1601,37783211944467164469592089),(1621,139653413519479),(1627,945858734049718605652673159230),(1642,314474553264218049226805157913),(1645,139653413257335),(1652,136905372475575),(1654,628949710696333104182169960566),(1655,828762948898160788),(1664,105565196886077),(1672,9187564044324349452482),(1675,115461405778073),(1679,131954281726015),(1681,767592345487634866357978972216),(1685,1035933475935141951),(1688,1126024165751013559),(1707,138554573095029),(1719,123157382692915),(1724,13020602547),(1743,878301993499820183),(1749,628941246444456140531905126452),(1757,76171182081800995752820888),(1789,7261682063567183158675467857035337),(1791,136905372278937),(1810,136905372377257),(1818,8486511185784699068518),(1819,38219645809705563672320320992006635570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1866953 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x4c00b82e10029 0x2f7c5368830802b 0x1b5c38181db0232 0x36ea011cb170062) (w 0x4c58e801518d6 0x2afc0138cb6802b 0x77c312862f069a 0x7c001801300f2)) (q (w 0x3c006896f027a 0x3c4b7801f002a 0x12a013c003001a 0x19ac0568c0d0c5e) (w 0x278404489190336 0x44c08d815719de 0x13ec2db85b3008a 0x269c4a5802d0092))) (q (q (w 0x7c027802704da 0xc006896f006e 0x42444d400d801e 0x54017841d009a) (w 0x1b544ce80a1163a 0x7bc0018031091e 0x347a007c13d162e 0x3e0078abf18d6)) (q (w 0xba00ac0a11aad 0x5400fc07918d6 0x2162007c003001e 0x25bc001800f003e) (w 0x3c179894a801f 0x560018096801f 0x542c88c6b11c1 0x3c13680030026)))) (q (q (q (w 0x2c74140815e802b 0x2c5c12c88e100f2 0x3c44b883b002a 0x3e07680030062) (w 0x32ac00b803511f1 0x1c1a6801305c2 0x3c0508b1d133e 0xe400ac003001a)) (q (w 0x11cc71b401f933e 0x9e3168e351132 0x1c3c20b800517f5 0xf2401180ef0e3a) (w 0x5420e801700b2 0x2c5c0f780271112 0x2c744cf8007003e 0xc006800f0142))) (q (q (w 0x225a002c0130062 0x7bc01380050246 0x267c003801f162e 0xc400980a1163a) (w 0x3894007800d0006 0x345c0864003933e 0x28c11080811af2 0x6c0c283cd0056)) (q (w 0x4c0d085d9010e 0x92002c00304fa 0xe00180050022 0xc400586a30011) (w 0xf2469140058006 0x17d43b786d71572 0x14444809b0e6a 0x14ec27e824f000e))))) (q (q (q (q (w 0x34042d489830bae 0x107431b8c6b0006 0x1603c8b1d0062 0x13ec67680071505) (w 0xd3403c800309de 0x1e009800505c2 0x1b5c2ec8a6d0f39 0xc41248cd50efa)) (q (w 0x218c00982e1069a 0xb9c43684370006 0xc0188ad50b82 0xb841a68079163a) (w 0x260038013000a 0x34ac4368af30031 0x1c00485c519b6 0xd3403c8b1d0006))) (q (q (w 0x1e009800505c2 0x2666d82730081 0x2a1a005c0130ced 0x4c00b81470076) (w 0x3012006c0030062 0x97c006856d0052 0x37fc004800b162e 0x141a682e1000e)) (q (w 0x2c7400180310026 0x1704602400580f2 0x97c00686650ada 0x2c740018031162e) (w 0x4c170834d00f2 0x2efa003c005166a 0x1c004c0e900a2 0x1e00284e50006)))) (q (q (q (w 0x1c2e48009162d 0xd3400284e50006 0x454376881a800f 0xaac433884f106a) (w 0xab441c40098b8e 0x7455185e48017 0x2a469889a300fe 0x3dc1288033064a)) (q (w 0x174c1e5807908ea 0x2c415400d89ca 0x2e08a86ed12ae 0xf2c005810b1129) (w 0x13945798009001a 0x2c5c0188079163a 0x14003834d0b92 0xafc64140098006))) (q (q (w 0x10a40048863105a 0x2c74001803115e6 0x1c00284e500f2 0xd342e48b170b36) (w 0x2b542e0848c8013 0x4c17080070012 0x260c03c8b1d0006 0xe4cf800509ca)) (q (w 0xc1aa8c73133d 0x102438789b6800b 0x2c7441b8017022a 0x22d46338af10792) (w 0x140018869118e 0x95413f82ae800f 0x20d458b85d70586 0xd340018af10a92)))))) (q (q (q (q (q (w 0x36408a86d50042 0xb0c5d381048013 0x175c58b824f04fe 0xd4c0018af10a92) (w 0x36408a86d503da 0x2e0028021069a 0x152441d840903e9 0xf2421d800b15e2)) (q (w 0xc08a870f0012 0xd3406c800506a6 0x2e8408240098042 0x2c5c61684090586) (w 0x2c9421d8549105a 0x24433886d08ce 0xc0038021069a 0x232a003c00506a6))) (q (q (w 0xc327800b8c9a 0x4dc01e8850801b 0x141a9800305b6 0x2c7408a8000801f) (w 0x232c01e807910a2 0x3c002800305b6 0x231c45a8af1106e 0x6006800310d2)) (q (w 0x251c23984d30125 0x21bc2338b250876 0xd34004886710da 0x3400380010042) (w 0x267a000c0050006 0x108c0fc83251a22 0x174c2a480c51896 0x141a985d715e2)))) (q (q (q (w 0x37ea003c0030c9e 0x45439f8b1d18ce 0x8d40cf86d50db2 0x2cc41ec808d00fa) (w 0x20dc62580cb04aa 0x21a400283530006 0xb0c46385c51ade 0x2c5784009962e)) (q (w 0x33a4465400b8006 0x26001800b0012 0xd3402c83f9162d 0xf9400388c70012) (w 0x141a980030002 0x1642d488e08003 0x312c58b80cb03f2 0x18ec59d83f90ba6))) (q (q (w 0xf9400283530006 0x126c04b8b1c800f 0x4003834d10da 0x16c4cf4009962e) (w 0x2c7424d86271b56 0x367c197819f0142 0x32c59881e7072e 0x141a980031896)) (q (w 0x113c003834d162e 0x2bc2003c0090002 0x1e0018007138a 0xc0038ce9133d) (w 0x314c1048870800f 0x2c744708009917a 0x1400186f719d2 0x12005c001000e))))) (q (q (q (w 0x119c38640098012 0x126c313886710da 0x2c5c16180a1163a 0x1c00080050016) (w 0x196433f80e48017 0x24470400d8006 0x68c42340098002 0xf24629870f022a)) (q (w 0x2e6c002835300b2 0x240068889162e 0xd340018b3b163a 0x1c000844f0016) (w 0x20ec08a8b78800b 0x2c5c002886d1172 0x113c58e8009001a 0xd3459d80070002))) (q (w 0x605080030016 0xc0008a51133d 0x2b944cf8003149e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h13 h17 h23 h29 h33 h39 h45 h56 h60 h106 h108 h122 h123
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u17 := negOk (f:=f) (i:=17) (fun eq => h17 ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u77 := (R u13 Z580 13)
  have u14 := (R u45 (R u29 (R u13 Z590 13) 29) 45)
  have u15 := (R u45 (R u29 (R u13 Z596 13) 29) 45)
  have u9 := (R u45 (R u29 (R u13 Z599 13) 29) 45)
  have u93 := (R u29 Z1428 29)
  have u42 := (R u106 Z2117 106)
  have u109 := (R u45 Z2276 45)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u45 (R u29 Z3124 29) 45) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866953 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3986,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,Z1290,(R (R Z2221 u108 108) u123 123),(R Z3207 u122 122)⟩,⟨⟨(R u106 Z457 106),Z4070,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1420,(R u121 Z2529 121),Z3385⟩,⟨Z758,Z1635,Z2696,Z3656⟩,⟨Z982,(R u6 Z1918 6),Z2887,Z3885⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4009 u60 60),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1321 u122 122),Z2343,(R Z3262 u123 123)⟩,⟨⟨Z510,Z4101,Z510,Z510⟩,Z1494,Z2586,Z3439⟩,⟨(R u65 Z835 65),(R u106 Z1721 106),Z2760,Z3756⟩,⟨(R u6 Z1067 6),(R u71 Z1993 71),(R u57 Z2918 57),Z3910⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z4029 u60 60),(R u6 Z259 6),(R u6 Z259 6)⟩,Z1362,Z2415,Z3300⟩,⟨⟨Z540,Z4130,Z540,Z540⟩,Z1541,Z2626,Z3546⟩,⟨Z892,Z1780,Z2791,Z3791⟩,⟨(R u71 Z1139 71),Z2059,(R u57 Z2953 57),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4048,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1389,Z2477,Z3327⟩,⟨⟨(R Z579 u108 108),(R Z4154 u56 56),(R Z579 u108 108),(R Z579 u108 108)⟩,Z1608,Z2676,Z3589⟩,⟨Z947,Z1825,Z2837,Z3854⟩,⟨Z1207,(R (R u106 Z2168 106) u122 122),(R u121 Z3136 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3995,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1294,Z2232,(R Z3233 u61 61)⟩,⟨⟨(R u106 Z466 106),(R Z4074 u60 60),(R u106 Z466 106),(R u106 Z466 106)⟩,(R u29 (R u13 Z1436 13) 29),Z2562,Z3412⟩,⟨Z778,(R u65 Z1670 65),(R Z2721 u61 61),Z3689⟩,⟨Z1001,(R u70 Z1935 70),Z2893,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4014,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1332,Z2369,Z3268⟩,⟨⟨Z519,Z4107,Z519,Z519⟩,Z1519,(R Z2592 u122 122),Z3501⟩,⟨Z858,Z1731,Z2771,Z3762⟩,⟨Z1079,(R u71 Z2000 71),(R u57 Z2926 57),Z3919⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4033,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1372 u123 123),Z2427,Z3305⟩,⟨⟨Z551,Z4142,Z551,Z551⟩,Z1567,(R Z2641 u123 123),Z3564⟩,⟨Z897,Z1794,Z2796,Z3806⟩,⟨(R u71 Z1148 71),(R u57 (R u45 Z2076 45) 57),(R u57 Z3012 57),Z3939⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4055,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1403,(R Z2486 u108 108),Z3335⟩,⟨⟨(R u70 Z676 70),(R Z4158 u56 56),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1612,Z2680,Z3613⟩,⟨Z951,Z1841,Z2841,Z3873⟩,⟨Z1216,Z2180,Z3172,(R Z3971 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4001,Z35,Z35⟩,Z1303,(R u45 (R u13 Z2283 13) 45),Z3241⟩,⟨⟨(R (R Z495 u9 9) u15 15),Z4092,(R (R Z495 u9 9) u15 15),(R (R Z495 u9 9) u15 15)⟩,Z1481,Z2566,Z3424⟩,⟨Z791,(R u65 Z1681 65),Z2748,Z3719⟩,⟨(R u29 Z1013 29),(R u70 Z1944 70),Z2907,Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4019,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1342,(R Z2379 u109 109),Z3292⟩,⟨⟨Z525,Z4111,Z525,Z525⟩,Z1526,Z2601,Z3512⟩,⟨Z873,Z1746,Z2782,Z3778⟩,⟨(R u70 Z1093 70),Z2011,(R u121 Z2939 121),Z3925⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4040,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1376,Z2436,Z3314⟩,⟨⟨Z559,Z4146,Z559,Z559⟩,Z1579,(R Z2646 u123 123),Z3570⟩,⟨(R (R Z924 u17 17) u23 23),Z1798,Z2802,Z3823⟩,⟨(R u71 Z1155 71),(R u121 Z2104 121),Z3096,Z3945⟩⟩,⟨⟨⟨(R u65 Z408 65),(R Z4059 u56 56),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1408,(R u57 Z2493 57),Z3372⟩,⟨⟨(R u71 Z717 71),(R (R Z4162 u56 56) u60 60),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1618,Z2685,Z3619⟩,⟨Z958,Z1852,Z2846,Z3877⟩,⟨(R u121 Z1246 121),Z2193,(R Z3181 u61 61),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4005,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1317 u122 122),Z2329,Z3257⟩,⟨⟨Z503,Z4097,Z503,Z503⟩,(R u29 Z1486 29),Z2577,Z3433⟩,⟨(R u65 Z828 65),Z1687,Z2752,Z3733⟩,⟨(R (R Z1051 u69 69) u93 93),(R u70 Z1950 70),Z2911,Z3906⟩⟩,⟨⟨⟨Z189,Z4025,Z189,Z189⟩,Z1347,Z2388,Z3296⟩,⟨⟨Z531,Z4126,Z531,Z531⟩,(R Z1531 u93 93),Z2616,Z3521⟩,⟨Z880,Z1774,Z2786,Z3784⟩,⟨(R u70 Z1100 70),Z2043,(R u121 Z2943 121),Z3929⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4044 u56 56),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1381,Z2460,Z3320⟩,⟨⟨(R Z575 u108 108),(R Z4150 u60 60),(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1584 u93 93),Z2657,Z3577⟩,⟨Z937,Z1821,Z2817,Z3837⟩,⟨(R (R Z1186 u23 23) u56 56),(R u106 Z2161 106),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3953⟩⟩,⟨⟨⟨(R (R (R Z443 u9 9) u14 14) u42 42),Z4064,(R (R (R Z443 u9 9) u14 14) u42 42),(R (R (R Z443 u9 9) u14 14) u42 42)⟩,Z1415,(R u121 Z2522 121),Z3378⟩,⟨⟨(R u71 Z730 71),(R Z4166 u60 60),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1625,Z2689,Z3651⟩,⟨Z976,Z1905,Z2855,Z3881⟩,⟨(R u121 Z1258 121),Z2214,Z3200,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1291,(R Z2222 u123 123),(R Z3210 u122 122)⟩,⟨⟨Z459,Z4071,Z459,Z459⟩,Z1421,(R u121 Z2531 121),Z3386⟩,⟨(R (R Z760 u14 14) u15 15),Z1637,Z2700,Z3658⟩,⟨Z992,(R u6 Z1921 6),Z2888,Z3886⟩⟩,⟨⟨⟨Z88,(R Z4010 u60 60),Z88,Z88⟩,Z1322,(R u106 Z2366 106),(R Z3263 u123 123)⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,Z1496,(R Z2588 u122 122),Z3472⟩,⟨Z840,(R u106 Z1724 106),Z2761,Z3758⟩,⟨(R u6 Z1069 6),(R u71 Z1994 71),(R u57 Z2920 57),Z3913⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4030,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1365,Z2416,Z3301⟩,⟨⟨Z548,Z4131,Z548,Z548⟩,(R u29 Z1547 29),Z2627,Z3547⟩,⟨Z894,Z1784,Z2792,Z3792⟩,⟨(R u71 Z1142 71),Z2060,(R u57 Z2955 57),Z3935⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4050,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1392,(R Z2482 u108 108),Z3328⟩,⟨⟨(R u70 Z670 70),(R Z4155 u60 60),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1609,Z2677,Z3591⟩,⟨Z948,Z1828,Z2838,Z3861⟩,⟨Z1210,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z3142 121),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3996,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1295,Z2241,(R Z3234 u61 61)⟩,⟨⟨Z468,Z4075,Z468,Z468⟩,(R u29 (R u13 Z1442 13) 29),Z2563,Z3415⟩,⟨Z786,(R u65 Z1673 65),(R Z2722 u61 61),Z3696⟩,⟨Z1002,(R u70 Z1938 70),Z2894,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4015,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1334,Z2371,Z3274⟩,⟨⟨Z521,Z4108,Z521,Z521⟩,Z1522,(R Z2593 u122 122),Z3508⟩,⟨Z860,(R u106 Z1733 106),(R Z2776 u56 56),Z3763⟩,⟨(R u70 Z1086 70),(R u71 Z2002 71),(R u57 Z2927 57),Z3920⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4035,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1373 u123 123),(R Z2430 u109 109),Z3307⟩,⟨⟨Z552,(R Z4143 u56 56),Z552,Z552⟩,Z1569,(R Z2642 u123 123),Z3566⟩,⟨Z898,Z1795,Z2797,Z3816⟩,⟨(R u71 Z1150 71),(R u121 (R u106 Z2093 106) 121),(R u57 Z3013 57),Z3940⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4056,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1404,(R Z2487 u108 108),Z3337⟩,⟨⟨(R u70 Z677 70),(R Z4159 u60 60),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1613,Z2681,Z3614⟩,⟨Z952,(R Z1849 u108 108),Z2843,Z3874⟩,⟨(R u57 Z1220 57),Z2188,Z3177,(R Z3973 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4002,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1306,(R u45 Z2287 45),Z3245⟩,⟨⟨(R (R Z496 u9 9) u15 15),Z4094,(R (R Z496 u9 9) u15 15),(R (R Z496 u9 9) u15 15)⟩,(R u29 Z1482 29),Z2567,Z3425⟩,⟨(R u65 Z821 65),(R u65 Z1682 65),Z2749,Z3721⟩,⟨(R (R (R Z1027 u5 5) u17 17) u23 23),(R u70 Z1946 70),Z2908,Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4020,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1344,Z2382,Z3293⟩,⟨⟨Z526,Z4112,Z526,Z526⟩,(R Z1528 u93 93),Z2603,Z3514⟩,⟨Z875,Z1754,Z2783,Z3780⟩,⟨(R u70 Z1095 70),Z2022,(R u121 Z2940 121),Z3926⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4041,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1377,Z2456,Z3317⟩,⟨⟨Z561,Z4147,Z561,Z561⟩,(R Z1581 u93 93),Z2647,Z3572⟩,⟨Z928,Z1799,Z2803,Z3830⟩,⟨(R u71 Z1156 71),(R u121 Z2106 121),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3947⟩⟩,⟨⟨⟨(R u65 Z409 65),(R Z4060 u60 60),(R u65 Z409 65),(R u65 Z409 65)⟩,Z1410,(R u57 Z2499 57),Z3373⟩,⟨⟨(R u71 Z720 71),(R Z4163 u56 56),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1619,Z2686,Z3620⟩,⟨Z972,(R u45 Z1860 45),Z2847,Z3878⟩,⟨(R u121 Z1251 121),Z2194,(R Z3182 u61 61),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4006,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1318 u122 122),(R u45 Z2331 45),(R Z3258 u123 123)⟩,⟨⟨Z504,(R Z4098 u56 56),Z504,Z504⟩,(R u29 Z1488 29),Z2579,Z3434⟩,⟨(R u65 Z830 65),Z1693,Z2753,Z3735⟩,⟨Z1057,(R u70 Z1951 70),(R u57 Z2914 57),Z3907⟩⟩,⟨⟨⟨Z190,Z4026,Z190,Z190⟩,Z1351,(R u45 Z2394 45),Z3297⟩,⟨⟨Z533,Z4127,Z533,Z533⟩,Z1534,Z2618,Z3522⟩,⟨Z882,Z1775,Z2787,Z3786⟩,⟨(R u70 Z1102 70),Z2045,(R u121 Z2944 121),(R Z3931 u56 56)⟩⟩,⟨⟨⟨Z315,(R Z4045 u60 60),Z315,Z315⟩,Z1383,Z2461,Z3321⟩,⟨⟨(R Z576 u108 108),Z4151,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1587,Z2663,Z3578⟩,⟨Z939,Z1822,(R (R (R Z2829 u23 23) u39 39) u56 56),Z3839⟩,⟨(R (R Z1187 u23 23) u56 56),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R Z3103 u108 108) u123 123),Z3955⟩⟩,⟨⟨⟨(R u106 Z451 106),Z4065,(R u106 Z451 106),(R u106 Z451 106)⟩,Z1416,(R u121 Z2523 121),Z3380⟩,⟨⟨(R u71 Z732 71),Z4167,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1626,Z2690,Z3652⟩,⟨Z977,(R u6 Z1909 6),Z2856,Z3882⟩,⟨(R Z1263 u93 93),(R (R Z2217 u108 108) u123 123),Z3204,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1292,Z2228,Z3211⟩,⟨⟨(R u106 Z460 106),Z4072,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1422,(R u121 Z2532 121),Z3388⟩,⟨Z772,Z1638,Z2707,Z3665⟩,⟨Z993,(R u6 Z1923 6),Z2891,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4011,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1328,(R u106 Z2367 106),Z3264⟩,⟨⟨Z513,Z4105,Z513,Z513⟩,Z1499,(R Z2589 u122 122),Z3488⟩,⟨Z845,(R u106 Z1727 106),Z2762,Z3759⟩,⟨(R u6 Z1073 6),(R u71 Z1997 71),(R u57 Z2921 57),Z3915⟩⟩,⟨⟨⟨(R (R u6 (R Z264 u5 5) 6) u14 14),Z4031,(R (R u6 (R Z264 u5 5) 6) u14 14),(R (R u6 (R Z264 u5 5) 6) u14 14)⟩,(R Z1370 u123 123),Z2418,Z3302⟩,⟨⟨Z549,Z4140,Z549,Z549⟩,Z1565,Z2630,Z3550⟩,⟨Z895,Z1786,Z2793,Z3801⟩,⟨(R u71 Z1144 71),Z2061,(R u57 Z3010 57),Z3937⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4051,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1399 u60 60),(R Z2483 u108 108),Z3331⟩,⟨⟨(R u70 Z673 70),Z4156,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1610,Z2678,Z3593⟩,⟨Z949,Z1831,Z2839,Z3866⟩,⟨Z1212,Z2170,(R (R Z3155 u93 93) u109 109),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3999,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1298,(R u45 (R u13 Z2280 13) 45),(R Z3237 u61 61)⟩,⟨⟨Z474,Z4076,Z474,Z474⟩,(R u29 (R u13 Z1445 13) 29),Z2564,Z3417⟩,⟨Z787,(R u65 Z1676 65),Z2730,Z3716⟩,⟨Z1003,(R u70 Z1940 70),Z2897,Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4016,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1336,(R u106 Z2372 106),Z3280⟩,⟨⟨Z522,(R Z4109 u56 56),Z522,Z522⟩,Z1523,Z2594,Z3509⟩,⟨Z863,(R u106 Z1736 106),Z2780,Z3775⟩,⟨(R u70 Z1089 70),(R u71 Z2003 71),(R u57 Z2928 57),Z3923⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4036,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1374 u123 123),(R Z2432 u109 109),Z3308⟩,⟨⟨Z553,(R Z4144 u60 60),Z553,Z553⟩,Z1570,(R Z2644 u123 123),Z3568⟩,⟨Z907,Z1796,Z2800,Z3817⟩,⟨(R u71 Z1152 71),(R u121 (R u106 Z2098 106) 121),(R u57 Z3014 57),Z3941⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4057,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1405,Z2488,Z3339⟩,⟨⟨(R u70 Z679 70),Z4160,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1615,Z2682,Z3615⟩,⟨Z955,(R Z1850 u108 108),Z2844,Z3875⟩,⟨(R u57 (R u29 Z1223 29) 57),Z2191,(R Z3179 u61 61),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4003,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1307,(R u45 (R u13 Z2289 13) 45),Z3246⟩,⟨⟨(R Z498 u9 9),Z4095,(R Z498 u9 9),(R Z498 u9 9)⟩,(R u29 Z1483 29),Z2570,Z3427⟩,⟨(R u65 Z824 65),(R u65 Z1684 65),Z2750,Z3722⟩,⟨Z1037,(R u70 Z1947 70),Z2909,Z3904⟩⟩,⟨⟨⟨Z161,Z4022,Z161,Z161⟩,Z1345,(R u45 Z2383 45),Z3294⟩,⟨⟨Z527,Z4124,Z527,Z527⟩,(R Z1529 u93 93),Z2607,Z3515⟩,⟨Z876,(R (R Z1769 u33 33) u39 39),Z2784,Z3782⟩,⟨(R u70 Z1097 70),(R (R Z2035 u39 39) u56 56),(R u121 Z2941 121),Z3927⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4042,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1378,Z2458,Z3318⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,(R Z1582 u93 93),Z2650,Z3574⟩,⟨Z933,Z1803,Z2805,Z3833⟩,⟨Z1163,(R u106 Z2148 106),(R (R Z3100 u122 122) u123 123),Z3948⟩⟩,⟨⟨⟨(R Z417 u77 77),Z4061,(R Z417 u77 77),(R Z417 u77 77)⟩,Z1411,(R u121 Z2516 121),Z3375⟩,⟨⟨(R u71 Z721 71),(R Z4164 u56 56),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1620,Z2687,Z3632⟩,⟨Z974,(R (R (R Z1875 u5 5) u33 33) u39 39),Z2849,Z3879⟩,⟨(R u121 Z1252 121),Z2195,(R Z3183 u61 61),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4007 u56 56),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1319 u122 122),(R u45 Z2332 45),(R Z3259 u123 123)⟩,⟨⟨Z506,(R Z4099 u60 60),Z506,Z506⟩,(R u29 Z1490 29),Z2580,Z3436⟩,⟨(R u65 Z832 65),Z1705,Z2758,Z3737⟩,⟨(R u6 Z1060 6),(R u71 Z1988 71),(R u57 Z2916 57),Z3908⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4027,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1354,Z2413,Z3298⟩,⟨⟨Z534,(R Z4128 u56 56),Z534,Z534⟩,(R u29 Z1535 29),Z2619,Z3531⟩,⟨Z886,Z1777,Z2788,Z3787⟩,⟨(R u70 Z1103 70),Z2051,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3932 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4046,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1386,Z2469,Z3322⟩,⟨⟨(R Z577 u108 108),Z4152,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1595,Z2674,Z3579⟩,⟨Z942,Z1823,Z2833,Z3840⟩,⟨Z1198,(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R Z3104 u108 108) u122 122),Z3959⟩⟩,⟨⟨⟨Z453,Z4067,Z453,Z453⟩,Z1417,(R u121 Z2525 121),Z3382⟩,⟨(R Z735 u77 77),Z1629,Z2691,Z3653⟩,⟨Z979,(R u6 Z1912 6),Z2857,Z3883⟩,⟨Z1269,(R (R Z2219 u108 108) u123 123),(R Z3205 u122 122),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3992,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1293,Z2230,(R Z3232 u61 61)⟩,⟨⟨(R u106 Z463 106),(R Z4073 u56 56),(R u106 Z463 106),(R u106 Z463 106)⟩,(R u29 (R u13 Z1431 13) 29),Z2541,Z3390⟩,⟨Z775,Z1639,Z2710,Z3670⟩,⟨Z994,(R u6 Z1925 6),Z2892,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4013,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1330,(R u106 Z2368 106),Z3267⟩,⟨⟨Z516,Z4106,Z516,Z516⟩,Z1518,(R Z2591 u122 122),Z3500⟩,⟨Z856,(R u106 Z1730 106),Z2770,Z3760⟩,⟨(R u6 Z1077 6),(R u71 Z1999 71),(R u57 Z2922 57),Z3916⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4032,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1371 u123 123),Z2425,Z3303⟩,⟨⟨Z550,Z4141,Z550,Z550⟩,Z1566,Z2639,Z3563⟩,⟨Z896,Z1789,Z2794,Z3803⟩,⟨(R u71 Z1146 71),Z2064,(R u57 Z3011 57),Z3938⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4053,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1402,(R Z2484 u108 108),Z3333⟩,⟨⟨(R u70 Z674 70),Z4157,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1611,Z2679,Z3596⟩,⟨Z950,Z1837,Z2840,Z3868⟩,⟨Z1214,Z2177,Z3158,Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4000,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1301,(R u45 Z2281 45),Z3240⟩,⟨⟨Z484,Z4090,Z484,Z484⟩,(R (R u29 Z1450 29) u61 61),Z2565,Z3422⟩,⟨Z789,(R u65 Z1679 65),Z2747,Z3718⟩,⟨Z1004,(R u70 Z1941 70),Z2906,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4017,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1339,(R u106 Z2374 106),Z3291⟩,⟨⟨Z524,(R Z4110 u60 60),Z524,Z524⟩,Z1525,Z2595,Z3510⟩,⟨(R Z868 u17 17),Z1742,Z2781,Z3776⟩,⟨(R u70 Z1091 70),(R u71 Z2004 71),(R (R u57 Z2929 57) u61 61),Z3924⟩⟩,⟨⟨⟨(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),Z4038,(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39)⟩,Z1375,Z2435,Z3309⟩,⟨⟨Z556,Z4145,Z556,Z556⟩,Z1578,(R Z2645 u123 123),Z3569⟩,⟨(R (R Z919 u17 17) u23 23),Z1797,Z2801,Z3820⟩,⟨(R u71 Z1153 71),(R u121 (R u106 Z2100 106) 121),(R u57 Z3015 57),Z3943⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4058,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1407,(R u57 Z2490 57),Z3341⟩,⟨⟨(R Z682 u77 77),Z4161,(R Z682 u77 77),(R Z682 u77 77)⟩,Z1617,Z2684,Z3616⟩,⟨Z957,(R Z1851 u108 108),Z2845,Z3876⟩,⟨(R u57 (R u29 Z1229 29) 57),Z2192,(R Z3180 u61 61),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4004,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1309,(R (R u45 Z2297 45) u61 61),Z3251⟩,⟨⟨(R (R Z500 u9 9) u15 15),Z4096,(R (R Z500 u9 9) u15 15),(R (R Z500 u9 9) u15 15)⟩,(R u29 Z1485 29),Z2573,Z3432⟩,⟨(R u65 Z826 65),(R u65 Z1685 65),Z2751,Z3724⟩,⟨Z1043,(R u70 Z1949 70),Z2910,Z3905⟩⟩,⟨⟨⟨Z188,Z4024,Z188,Z188⟩,Z1346,(R u45 Z2385 45),Z3295⟩,⟨⟨Z528,Z4125,Z528,Z528⟩,(R Z1530 u93 93),Z2615,Z3519⟩,⟨Z878,(R (R Z1772 u33 33) u39 39),Z2785,Z3783⟩,⟨(R u70 Z1099 70),Z2042,(R u121 Z2942 121),Z3928⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4043,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1380,Z2459,Z3319⟩,⟨⟨Z567,(R Z4149 u56 56),Z567,Z567⟩,(R Z1583 u93 93),Z2651,Z3575⟩,⟨Z935,Z1820,Z2806,Z3835⟩,⟨Z1174,(R u106 Z2152 106),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3949⟩⟩,⟨⟨⟨Z421,Z4062,Z421,Z421⟩,Z1414,(R u121 Z2519 121),Z3376⟩,⟨⟨(R u71 Z729 71),(R Z4165 u60 60),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1623,Z2688,Z3645⟩,⟨Z975,(R (R Z1900 u69 69) u109 109),Z2850,Z3880⟩,⟨(R u121 Z1257 121),Z2196,Z3187,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4008 u56 56),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1320 u122 122),(R u45 Z2337 45),(R Z3260 u123 123)⟩,⟨⟨Z507,Z4100,Z507,Z507⟩,Z1492,Z2583,Z3437⟩,⟨(R u65 Z834 65),(R (R Z1715 u33 33) u42 42),Z2759,Z3739⟩,⟨(R u6 Z1063 6),(R u71 Z1991 71),(R u57 Z2917 57),Z3909⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4028 u56 56),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1356,Z2414,Z3299⟩,⟨⟨Z537,(R Z4129 u60 60),Z537,Z537⟩,(R u29 Z1538 29),Z2620,Z3545⟩,⟨Z889,Z1778,Z2790,Z3789⟩,⟨Z1105,Z2054,(R u57 Z2951 57),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4047,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1387,Z2475,Z3323⟩,⟨⟨(R Z578 u108 108),Z4153,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1601,Z2675,Z3581⟩,⟨Z945,Z1824,Z2834,Z3841⟩,⟨Z1204,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3132 121),Z3963⟩⟩,⟨⟨⟨(R u106 Z454 106),Z4069,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1419,(R u121 Z2528 121),Z3384⟩,⟨Z739,Z1634,Z2693,Z3654⟩,⟨Z981,(R u6 Z1915 6),Z2886,Z3884⟩,⟨Z1289,(R (R Z2220 u108 108) u123 123),(R Z3206 u122 122),Z3985⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
