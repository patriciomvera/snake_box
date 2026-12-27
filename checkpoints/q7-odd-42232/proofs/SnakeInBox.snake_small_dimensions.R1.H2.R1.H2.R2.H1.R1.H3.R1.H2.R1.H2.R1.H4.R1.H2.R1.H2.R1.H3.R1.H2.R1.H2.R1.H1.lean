import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2477572 : Store4 := (node (node (node (node (node (lf 1204357) (lf 6912811079) (lf 9445881521099733975230) (lf 1204357)) (node (lf 10403111059) (lf 118761350267028) (lf 3457387) (lf 10403111059)) (node (lf 725166411895472272) (lf 1144037465621381278) (lf 10201735192) (lf 725166411895472272)) (node (lf 1499191) (lf 15906472108) (lf 1499191) (lf 1499191))) (node (node (lf 1613957) (lf 8560262142083443769540) (lf 3473689) (lf 1613957)) (node (lf 100615582834835) (lf 16711950553) (lf 3506557) (lf 100615582834835)) (node (lf 1026915284114751620) (lf 15369789603) (lf 2031761) (lf 1026915284114751620)) (node (lf 1515577) (lf 24696963152) (lf 1515577) (lf 1515577))) (node (node (lf 1286289) (lf 15906480325) (lf 3506491) (lf 1286289)) (node (lf 119309428007061) (lf 122610379350171) (lf 15033171973) (lf 119309428007061)) (node (lf 11678351531) (lf 1062977070777794724) (lf 1867956) (lf 11678351531)) (node (lf 1564735) (lf 16712130743) (lf 1564735) (lf 1564735))) (node (node (lf 1433735) (lf 6510223433) (lf 3539287) (lf 1433735)) (node (lf 12684894365) (lf 14832853197) (lf 12214919222) (lf 12684894365)) (node (lf 11879694480) (lf 9076843046387410583718) (lf 139651399532616) (lf 11879694480)) (node (lf 13356277955) (lf 1121531562716496056) (lf 13356277955) (lf 13356277955)))) (node (node (node (lf 1335431) (lf 1035937878814244998) (lf 17249059040) (lf 1335431)) (node (lf 7748434236364146507923) (lf 188022797303878) (lf 3441009) (lf 7748434236364146507923)) (node (lf 15235063971) (lf 12986944728738600517664) (lf 12215001142) (lf 15235063971)) (node (lf 105015777091763) (lf 909391) (lf 105015777091763) (lf 105015777091763))) (node (node (lf 581639) (lf 8560262142083443753096) (lf 3375401) (lf 581639)) (node (lf 819742003801809030) (lf 16711884953) (lf 3408255) (lf 819742003801809030)) (node (lf 88859811120685952352403462) (lf 130307766132963) (lf 100065759117336) (lf 88859811120685952352403462)) (node (lf 466969) (lf 2023651) (lf 466969) (lf 466969))) (node (node (lf 1417349) (lf 14966989007) (lf 3473729) (lf 1417349)) (node (lf 1269787) (lf 138003407790235) (lf 15435874309) (lf 1269787)) (node (lf 12684992683) (lf 196819494158374) (lf 109963377180726) (lf 12684992683)) (node (lf 8523341879) (lf 141303956300009) (lf 8523341879) (lf 8523341879))) (node (node (lf 1695919) (lf 1794259) (lf 3375457) (lf 1695919)) (node (lf 14832607389) (lf 1008927827197264028) (lf 14630838362) (lf 14832607389)) (node (lf 12282388643) (lf 128108608659657) (lf 16644784218) (lf 12282388643)) (node (lf 15235342531) (lf 2089087) (lf 15235342531) (lf 15235342531)))) (node (node (node (lf 1597603) (lf 12101460469257547055112) (lf 3514795) (lf 1597603)) (node (lf 10537312403) (lf 1540282755513368598) (lf 3539313) (lf 10537312403)) (node (lf 15235113123) (lf 141302345474257) (lf 14630920282) (lf 15235113123)) (node (lf 135802505339063) (lf 140203773452495) (lf 135802505339063) (lf 135802505339063))) (node (node (lf 1630343) (lf 113263389532354) (lf 3522857) (lf 1630343)) (node (lf 84628054252200188107210772) (lf 1117015867454455960) (lf 10200743941) (lf 84628054252200188107210772)) (node (lf 127005875364007) (lf 125909316706469) (lf 15302066200) (lf 127005875364007)) (node (lf 136901614280857) (lf 2056403) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 918828892453732484) (lf 14966972615) (lf 3424585) (lf 918828892453732484)) (node (lf 120407060603027) (lf 9224371956933029609626) (lf 17046683653) (lf 120407060603027)) (node (lf 8707709976289488486564) (lf 128108608643271) (lf 126456051843126) (lf 8707709976289488486564)) (node (lf 105015575691422) (lf 136905775325369) (lf 105015575691422) (lf 105015575691422))) (node (node (lf 663569) (lf 14698569875) (lf 3490145) (lf 663569)) (node (lf 10671579287) (lf 8523604059) (lf 1867911) (lf 10671579287)) (node (lf 101716973740181) (lf 136355080093924) (lf 16644833376) (lf 101716973740181)) (node (lf 13490495683) (lf 141304358985919) (lf 13490495683) (lf 13490495683)))) (node (node (node (lf 303109) (lf 110514274869385) (lf 3211535) (lf 303109)) (node (lf 12147990677) (lf 6510288921) (lf 3391869) (lf 12147990677)) (node (lf 99517413499043) (lf 9445746397715736690848) (lf 1867921) (lf 99517413499043)) (node (lf 9076653869361651925142) (lf 131407076245678) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 237585) (lf 14027432133) (lf 3473719) (lf 237585)) (node (lf 88520954929301) (lf 190221820583962) (lf 12214255621) (lf 88520954929301)) (node (lf 1333096278577676296) (lf 1062977070778040516) (lf 12215287862) (lf 1333096278577676296)) (node (lf 21072691226) (lf 1728691) (lf 21072691226) (lf 21072691226))) (node (node (lf 9961593105864873607174) (lf 1712209) (lf 3359063) (lf 9961593105864873607174)) (node (lf 10537361557) (lf 6510321755) (lf 10201653272) (lf 10537361557)) (node (lf 16040452267) (lf 127008828350631) (lf 123158724870216) (lf 16040452267)) (node (lf 1144019320927797406) (lf 136904835801273) (lf 1144019320927797406) (lf 1144019320927797406))) (node (node (lf 1712273) (lf 14564237461) (lf 3457383) (lf 1712273)) (node (lf 14966841503) (lf 123710025195679) (lf 2031751) (lf 14966841503)) (node (lf 846777897163571348) (lf 2965614) (lf 17047519358) (lf 846777897163571348)) (node (lf 15369576645) (lf 140204310257855) (lf 15369576645) (lf 15369576645))))) (node (node (node (node (lf 1335429) (lf 127007083520195) (lf 9408965512754617893054) (lf 1335429)) (node (lf 12013723795) (lf 120960373522580) (lf 3539307) (lf 12013723795)) (node (lf 1008894837821505680) (lf 1144036915530023070) (lf 1474577) (lf 1008894837821505680)) (node (lf 1396149973103861798) (lf 1957999) (lf 1396149973103861798) (lf 1396149973103861798))) (node (node (lf 73735) (lf 7969930299079227113608) (lf 3490073) (lf 73735)) (node (lf 100615985504407) (lf 15101272217) (lf 3539325) (lf 100615985504407)) (node (lf 1026919682161262724) (lf 15504007363) (lf 17046683665) (lf 1026919682161262724)) (node (lf 466999) (lf 24696963152) (lf 466999) (lf 466999))) (node (node (lf 1417361) (lf 15906611405) (lf 3375425) (lf 1417361)) (node (lf 7969714099905612644488) (lf 138003542139035) (lf 15033475168) (lf 7969714099905612644488)) (node (lf 11678343330) (lf 1892455) (lf 15436513382) (lf 11678343330)) (node (lf 516151) (lf 17114783975) (lf 516151) (lf 516151))) (node (node (lf 1695879) (lf 941365585509941392) (lf 3359067) (lf 1695879)) (node (lf 14832378013) (lf 14832853149) (lf 13422362631) (lf 14832378013)) (node (lf 12282405043) (lf 9076870068535266164902) (lf 123159932829786) (lf 12282405043)) (node (lf 13624713411) (lf 1153058409375531192) (lf 13624713411) (lf 13624713411)))) (node (node (node (lf 1597575) (lf 1035941177349128326) (lf 17249009888) (lf 1597575)) (node (lf 1220629) (lf 1540282755513368598) (lf 3457393) (lf 1220629)) (node (lf 11476983971) (lf 12986944728738600452128) (lf 13422362641) (lf 11476983971)) (node (lf 101717107957927) (lf 909359) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 1122439) (lf 120410416455883) (lf 3424553) (lf 1122439)) (node (lf 819742003734659206) (lf 136904298930377) (lf 3441023) (lf 819742003734659206)) (node (lf 100617059360931) (lf 128108474425541) (lf 109961363914776) (lf 100617059360931)) (node (lf 101717107974297) (lf 2023635) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 1417373) (lf 13893198023) (lf 3522881) (lf 1417373)) (node (lf 6107144219) (lf 9224371956933029675210) (lf 15436128358) (lf 6107144219)) (node (lf 12684992677) (lf 1612349146650951718) (lf 119858981978166) (lf 12684992677)) (node (lf 8523341879) (lf 141303956299961) (lf 8523341879) (lf 8523341879))) (node (node (lf 927837191354318982) (lf 1728707) (lf 3408225) (lf 927837191354318982)) (node (lf 10805829787) (lf 1826911) (lf 15033171975) (lf 10805829787)) (node (lf 12282388627) (lf 136904835915977) (lf 139652607492186) (lf 12282388627)) (node (lf 15235375299) (lf 210015244632158) (lf 15235375299) (lf 15235375299)))) (node (node (node (lf 873787397950718084) (lf 12101460473106039095304) (lf 3547567) (lf 873787397950718084)) (node (lf 12147925139) (lf 188022797156374) (lf 3252619) (lf 12147925139)) (node (lf 8338730055520019054755) (lf 9445746397716005191888) (lf 15033171985) (lf 8338730055520019054755)) (node (lf 101717107859607) (lf 140203773452463) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 4899151881) (lf 13758980293) (lf 3522861) (lf 4899151881)) (node (lf 84628054252196339615170568) (lf 190221820592219) (lf 10201636888) (lf 84628054252196339615170568)) (node (lf 819750800901554310) (lf 130307766132933) (lf 126454038577176) (lf 819750800901554310)) (node (lf 101717040857240) (lf 2056371) (lf 101717040857240) (lf 101717040857240))) (node (node (lf 253969) (lf 16040714439) (lf 3457353) (lf 253969)) (node (lf 120407194820755) (lf 9224362949183415074970) (lf 17046741118) (lf 120407194820755)) (node (lf 1433647) (lf 128108608643239) (lf 16644489270) (lf 1433647)) (node (lf 139650796011694) (lf 141303956185305) (lf 139650796011694) (lf 139650796011694))) (node (node (lf 1187977) (lf 14564352149) (lf 3514795) (lf 1187977)) (node (lf 12819095707) (lf 6376087583) (lf 15435874311) (lf 12819095707)) (node (lf 103916265447573) (lf 128108541542600) (lf 139653010145376) (lf 103916265447573)) (node (lf 13758931139) (lf 141304358887647) (lf 13758931139) (lf 13758931139)))) (node (node (node (lf 1122437) (lf 128107132035269) (lf 3244303) (lf 1122437)) (node (lf 6641530511650192507012) (lf 5973286937) (lf 3416479) (lf 6641530511650192507012)) (node (lf 125906229436579) (lf 9445746396616225063072) (lf 15435874321) (lf 125906229436579)) (node (lf 9076626847213796245654) (lf 139654017433774) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 368657) (lf 14832771277) (lf 3506487) (lf 368657)) (node (lf 101715094462613) (lf 122610379350227) (lf 12214902838) (lf 101715094462613)) (node (lf 162731479318536) (lf 1062977070778040484) (lf 13423247432) (lf 162731479318536)) (node (lf 12685050028) (lf 1126035161941164210) (lf 12685050028) (lf 12685050028))) (node (node (lf 1302673) (lf 6510223439) (lf 3424599) (lf 1302673)) (node (lf 12684861595) (lf 6241869901) (lf 1474567) (lf 12684861595)) (node (lf 12819226791) (lf 9076870068535266394310) (lf 15302459464) (lf 12819226791)) (node (lf 21475344440) (lf 1153058410315186392) (lf 21475344440) (lf 21475344440))) (node (node (lf 10134659219) (lf 14832672917) (lf 3506535) (lf 10134659219)) (node (lf 6509830175) (lf 140202699612367) (lf 17046683655) (lf 6509830175)) (node (lf 828761849185206420) (lf 2965546) (lf 16644882534) (lf 828761849185206420)) (node (lf 15369609413) (lf 140203773386943) (lf 15369609413) (lf 15369609413))))) (node (node (node (node (lf 1597573) (lf 127007486189767) (lf 141304358969569) (lf 1597573)) (node (lf 12013756563) (lf 120960776175764) (lf 3375473) (lf 12013756563)) (node (lf 11208532131) (lf 1843297) (lf 1474705) (lf 11208532131)) (node (lf 1396149973103861782) (lf 909415) (lf 1396149973103861782) (lf 1396149973103861782))) (node (node (lf 188423) (lf 8560262138234951729288) (lf 3522841) (lf 188423)) (node (lf 100615985488019) (lf 16711885001) (lf 3359103) (lf 100615985488019)) (node (lf 1368103) (lf 15504007331) (lf 17046839422) (lf 1368103)) (node (lf 3825655833) (lf 3014736) (lf 3825655833) (lf 3825655833))) (node (node (lf 1679505) (lf 14027448523) (lf 3408193) (lf 1679505)) (node (lf 7969822186296669536392) (lf 138003676356811) (lf 1867781) (lf 7969822186296669536392)) (node (lf 1417261) (lf 196819964190790) (lf 2031796) (lf 1417261)) (node (lf 516127) (lf 17114783927) (lf 516127) (lf 516127))) (node (node (lf 1433759) (lf 1008921229322190992) (lf 3391835) (lf 1433759)) (node (lf 12684861589) (lf 15101305037) (lf 13422878792) (lf 12684861589)) (node (lf 12148170915) (lf 9076870067985174806694) (lf 15302606938) (lf 12148170915)) (node (lf 15235326147) (lf 17114816731) (lf 15235326147) (lf 15235326147)))) (node (node (node (lf 1335443) (lf 1646665) (lf 3219847) (lf 1335443)) (node (lf 99516071190675) (lf 188022797303830) (lf 3482023) (lf 99516071190675)) (node (lf 12013854883) (lf 12986944727638820388896) (lf 13422960712) (lf 12013854883)) (node (lf 105015777091751) (lf 8523735143) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 1237127) (lf 120410282221763) (lf 3457321) (lf 1237127)) (node (lf 31338296188951) (lf 136904298930329) (lf 3473791) (lf 31338296188951)) (node (lf 127005338427555) (lf 128108474425509) (lf 119856968712216) (lf 127005338427555)) (node (lf 136901614297269) (lf 2023603) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 1679517) (lf 14966972619) (lf 3547567) (lf 1679517)) (node (lf 6107160603) (lf 8191345281055680184474) (lf 2031621) (lf 6107160603)) (node (lf 15906218149) (lf 1612349146650951718) (lf 123157516910646) (lf 15906218149)) (node (lf 140200551833775) (lf 136905775456473) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 139273) (lf 1728659) (lf 3440993) (lf 139273)) (node (lf 10805829783) (lf 6510338139) (lf 15033491552) (lf 10805829783)) (node (lf 819754100241744018) (lf 136904835899593) (lf 15302656096) (lf 819754100241744018)) (node (lf 8338874188302428700867) (lf 210015244632126) (lf 8338874188302428700867) (lf 8338874188302428700867)))) (node (node (node (lf 73733) (lf 12101460473106039078920) (lf 3383707) (lf 73733)) (node (lf 10537345173) (lf 1777753) (lf 3449251) (lf 10537345173)) (node (lf 1351717) (lf 8302034753247350751392) (lf 15033573472) (lf 1351717)) (node (lf 7010591510958326464662) (lf 139654017630414) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 684626317392527492) (lf 14832738507) (lf 3359031) (lf 684626317392527492)) (node (lf 84628054252200188107210760) (lf 1558297154291458074) (lf 1474565) (lf 84628054252200188107210760)) (node (lf 1035923583015338118) (lf 128108474179749) (lf 16644243480) (lf 1035923583015338118)) (node (lf 4228210715) (lf 1859795) (lf 4228210715) (lf 4228210715))) (node (node (lf 385041) (lf 16040845519) (lf 3490121) (lf 385041)) (node (lf 86871888846994) (lf 9224371956382669815962) (lf 1187975) (lf 86871888846994)) (node (lf 12819243183) (lf 131407277777063) (lf 139650191573046) (lf 12819243183)) (node (lf 139650796011678) (lf 141303956185273) (lf 139650796011678) (lf 139650796011678))) (node (node (lf 1319057) (lf 14832836805) (lf 3359079) (lf 1319057)) (node (lf 14966579355) (lf 123710025195727) (lf 15436144742) (lf 14966579355)) (node (lf 101716973625493) (lf 136355080093896) (lf 15436906598) (lf 101716973625493)) (node (lf 15369543875) (lf 141304358887615) (lf 15369543875) (lf 15369543875)))) (node (node (node (lf 1220741) (lf 128107668906181) (lf 3375385) (lf 1220741)) (node (lf 1237015) (lf 53332287234073) (lf 3441021) (lf 1237015)) (node (lf 125906229502117) (lf 15504023779) (lf 15436226662) (lf 125906229502117)) (node (lf 9076653869361651826838) (lf 24696963152) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 630801) (lf 15906513101) (lf 3359035) (lf 630801)) (node (lf 101715631349909) (lf 122610379350219) (lf 13422862408) (lf 101715631349909)) (node (lf 162731479302152) (lf 1044961022799544484) (lf 14631207002) (lf 162731479302152)) (node (lf 12685050012) (lf 17114800375) (lf 12685050012) (lf 12685050012))) (node (node (lf 1695889) (lf 5436448841) (lf 3473751) (lf 1695889)) (node (lf 14832345243) (lf 6241869853) (lf 1474695) (lf 14832345243)) (node (lf 16040452263) (lf 9076870068535266394278) (lf 126457259802696) (lf 16040452263)) (node (lf 175926021652512) (lf 1153058410315186360) (lf 175926021652512) (lf 175926021652512))) (node (node (lf 10403094675) (lf 120960776290500) (lf 3391851) (lf 10403094675)) (node (lf 6509830173) (lf 140202699612319) (lf 17046757502) (lf 6509830173)) (node (lf 846776247694688404) (lf 15906668748) (lf 139653412798566) (lf 846776247694688404)) (node (lf 8412634141899923931268) (lf 9445881521099734106334) (lf 8412634141899923931268) (lf 8412634141899923931268))))) (node (node (node (node (lf 1204359) (lf 927851487757353094) (lf 17249059064) (lf 1204359)) (node (lf 14161240211) (lf 6376071191) (lf 3408241) (lf 14161240211)) (node (lf 12013838499) (lf 12986944728738600517712) (lf 12214255633) (lf 12013838499)) (node (lf 1396146674501730326) (lf 1040495) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 319495) (lf 8560262142083443769480) (lf 3227943) (lf 319495)) (node (lf 711652314142883974) (lf 14564270233) (lf 3383707) (lf 711652314142883974)) (node (lf 6912663591) (lf 1035953273856082082) (lf 12080840728) (lf 6912663591)) (node (lf 3825655833) (lf 2056439) (lf 3825655833) (lf 3825655833))) (node (node (lf 1286277) (lf 14027448519) (lf 3440961) (lf 1286277)) (node (lf 7969822190145161560200) (lf 138003676356763) (lf 1867909) (lf 7969822190145161560200)) (node (lf 164929764409380) (lf 196819964190758) (lf 17047126142) (lf 164929764409380)) (node (lf 1040447) (lf 16577781943) (lf 1040447) (lf 1040447))) (node (node (lf 1695903) (lf 1008921229187940496) (lf 3490139) (lf 1695903)) (node (lf 14832345237) (lf 15101304989) (lf 14630469639) (lf 14832345237)) (node (lf 12148170899) (lf 136904835916005) (lf 126458467762266) (lf 12148170899)) (node (lf 13624729795) (lf 3113052) (lf 13624729795) (lf 13624729795)))) (node (node (node (lf 1597587) (lf 12101424440460528091144) (lf 3482023) (lf 1597587)) (node (lf 10268876947) (lf 188022394503190) (lf 3506545) (lf 10268876947)) (node (lf 15235080355) (lf 141302345490653) (lf 14630469649) (lf 15235080355)) (node (lf 105015777091735) (lf 8523735143) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 1368199) (lf 120410416439491) (lf 3506473) (lf 1368199)) (node (lf 48932092846103) (lf 136903761928345) (lf 3539327) (lf 48932092846103)) (node (lf 127005875298467) (lf 130307497681093) (lf 123155503644696) (lf 127005875298467)) (node (lf 136901614297241) (lf 2056419) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 1679533) (lf 16040714443) (lf 3375433) (lf 1679533)) (node (lf 120407194837147) (lf 9224371956933029675162) (lf 2031749) (lf 120407194837147)) (node (lf 15906349229) (lf 131407277777123) (lf 15302311990) (lf 15906349229)) (node (lf 140200551833759) (lf 136905775456441) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 270353) (lf 14698569923) (lf 3473761) (lf 270353)) (node (lf 14966595743) (lf 8523620447) (lf 1867783) (lf 14966595743)) (node (lf 101716973740197) (lf 1117020816129425608) (lf 126458870415456) (lf 101716973740197)) (node (lf 1613893) (lf 210015244501054) (lf 1613893) (lf 1613893)))) (node (node (node (lf 172037) (lf 128106595147973) (lf 3195149) (lf 172037)) (node (lf 12147957909) (lf 6510288969) (lf 3375485) (lf 12147957909)) (node (lf 3020202019) (lf 9445746397716005126304) (lf 1867793) (lf 3020202019)) (node (lf 9076653869361651925158) (lf 139654017630382) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 900799099506311300) (lf 15906480331) (lf 3424567) (lf 900799099506311300)) (node (lf 84628054252200188107194376) (lf 190221686366234) (lf 1474693) (lf 84628054252200188107194376)) (node (lf 162730271342600) (lf 130307497435301) (lf 139648178307096) (lf 162730271342600)) (node (lf 21072691242) (lf 1859763) (lf 21072691242) (lf 21072691242))) (node (node (lf 647185) (lf 8781650092566125297862) (lf 3539273) (lf 647185)) (node (lf 10805813403) (lf 1810525) (lf 10200743943) (lf 10805813403)) (node (lf 12819226795) (lf 128108608413863) (lf 119860189937736) (lf 12819226795)) (node (lf 139650795946142) (lf 141303956054201) (lf 139650795946142) (lf 139650795946142))) (node (node (lf 1450129) (lf 14832836757) (lf 3424615) (lf 1450129)) (node (lf 14966579351) (lf 140202833862875) (lf 2031623) (lf 14966579351)) (node (lf 846777897163571364) (lf 136355080077512) (lf 2031844) (lf 846777897163571364)) (node (lf 13758963909) (lf 141304358756543) (lf 13758963909) (lf 13758963909)))) (node (node (node (lf 1351813) (lf 128106595131529) (lf 3424537) (lf 1351813)) (node (lf 3691192343) (lf 15101272265) (lf 3473789) (lf 3691192343)) (node (lf 810742502000967812) (lf 15369789635) (lf 2031633) (lf 810742502000967812)) (node (lf 9076653868811560468630) (lf 3014766) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 9887797121271134814212) (lf 14832738501) (lf 3391803) (lf 9887797121271134814212)) (node (lf 101715094446217) (lf 138003676373211) (lf 14630821978) (lf 101715094446217)) (node (lf 368683) (lf 1062975421309026468) (lf 15033860192) (lf 368683)) (node (lf 12684984476) (lf 16712130791) (lf 12684984476) (lf 12684984476))) (node (node (lf 1302663) (lf 6510223437) (lf 3490135) (lf 1302663)) (node (lf 10805813397) (lf 15101305051) (lf 12214255623) (lf 10805813397)) (node (lf 16040583343) (lf 8781695141208057757862) (lf 16644636744) (lf 16040583343)) (node (lf 21475295264) (lf 1153058410315055288) (lf 21475295264) (lf 21475295264))) (node (node (lf 12013707411) (lf 120960776290452) (lf 3441003) (lf 12013707411)) (node (lf 6509830169) (lf 1008928926708908190) (lf 10200743953) (lf 6509830169)) (node (lf 846777897163456660) (lf 15906668716) (lf 17047683198) (lf 846777897163456660)) (node (lf 1630279) (lf 9445881521099734106302) (lf 1630279) (lf 1630279))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1622c0c0970501 0x72c1f645838832 0x161e1c283468b0b 0xfe01f840d082d) (w 0x27c0c2440d8832 0x10662468478882f 0x10a223cc3210775 0xe142b74589894e)) (q (w 0x16360af806a8b17 0x16322c7c3bf0775 0xab41ef458d84a6 0x66a2c8c3bd080a) (w 0x164e0b183c1035a 0x12aa2cac4b5099a 0x12e22cbc45b092a 0x49404e809f0b2a))) (q (q (w 0x166615283da8b2b 0xf6a22ac41108a9 0x1154217459b86ce 0x16760fc8228885f) (w 0x109a21ec4150879 0x129c25244278926 0x167e1c683ec8927 0x167c09c85890949)) (q (w 0x12622c4c019002a 0x103c21644998936 0x58c0d681988b43 0x7ec02845a38782) (w 0x13342d184b48b4b 0xd9c2c484c88b4f 0x12d415081ad07c2 0xf0420284d1098a)))) (q (q (q (w 0x16a60d683de8b13 0xf042c484b50542 0x12e42ca80ad099a 0x2b607f84c1013e) (w 0x27405681c10b4d 0x110a056c09f0972 0xd322c4c435094e 0x11cc211434d871e)) (q (w 0x16560ad806a8847 0xff22d3c49308d1 0x110c0ee45ab8722 0x13441f784a5082a) (w 0x16a425a4443880a 0x71c26845ad8782 0x13042d684050886 0xa6414380af099a))) (q (q (w 0x2be04f84b9052a 0x4e2143c2ef07dd 0x6400a8593024a 0x1084207842d096a) (w 0x6a400b8015016e 0x2b404f84b9015e 0x7e419c4019813a 0x6600c84cc815b)) (q (w 0x10c2057c4950855 0x6b41f041398826 0x11d4253844e881f 0x10b610083448857) (w 0x1162218c14b02f5 0x125422d4443894e 0x116e2cb8288889f 0x12d617781c907dd))))) (q (q (q (q (w 0xf7a25cc2a907c1 0x123422944c18362 0x1346102835a88a7 0xce22d6c31d0679) (w 0xb3a2d7c23d0472 0x12c0dd45b184d2 0x80414441bb837a 0x10362068058837b)) (q (w 0x107621a84a70839 0x10d616b81ef0505 0xe921a3c38f068d 0x9841ce45b384c2) (w 0x16de17783ea8b6b 0x112a2dcc38f0689 0x8c416a44138826 0x16ee09783648897))) (q (q (w 0xfaa2dec3af074e 0x27c14645bf870e 0x16a61e085a88b83 0xd9c28e81270275) (w 0x3400783268b87 0x117c239843a8b8b 0x16cc208848e8877 0x171e24a84768823)) (q (w 0x125421b45c98956 0x172e0c184ab086f 0xeea2e6c261060d 0x24c0be45cf8b8a) (w 0x104620884708ba3 0x12122e9c097018d 0x12962528485894e 0xb7c18145d5873a)))) (q (q (q (w 0x17602e805b0602 0xc0e184844308d1 0x14542ebc0ff0b82 0x176615482a10a02) (w 0xcc23081390b85 0x684280850d0b82 0xf6c1ef84c106da 0xa6c28641398bb2)) (q (w 0xf6c260836d0a02 0x14642828139052a 0x14841de82eb05ae 0x6c42e9413980ba) (w 0x3fc2868501054a 0x1cc183830904c2 0xaa42e9446180ea 0x170e03a80730362))) (q (q (w 0x11642e185c10a01 0x14142308469082a 0x11662e18504882b 0x145420a82990a02) (w 0xbac16b8139061e 0x6fc0bc41398a42 0x1042d48277061f 0x58c29081ad0086)) (q (w 0x105609c85090a0a 0x168c0538093061d 0x58c2e1841507ee 0x4e42848505035a) (w 0x10c020805d0a42 0x11c2021c05b09aa 0x114174405b88e6 0x106c02c405d8082)))))) (q (q (q (q (q (w 0x72421d818480b3 0x4e604f81a50b82 0xe34100845b07d5 0x10561508520861f) (w 0x71c1f6405d80ba 0x10ee246848a8837 0x116e03c80730b39 0xf841b3830f0a39)) (q (w 0x4e428483c1035a 0xdb422d41398536 0x140409c850d08b7 0xbc429085050b86) (w 0x148209cc51100ba 0xc6409c8525080a 0x1d4020804505d2 0x106021807900ba))) (q (q (w 0x1732022c5c907d5 0x10ec224405d852e 0x118620c845c8273 0xeea020c0410a31) (w 0x11c618e846982c6 0x114226ac08501a9 0x125420f4451892a 0x10616f8040883f)) (q (w 0xd1222dc2a508b5 0xcf228ec201070a 0x84141459d82ea 0xa942ab45c1803a) (w 0x78c11845cd8ad2 0x176e27c806a8bb3 0x177600e80210501 0x60a2cac02f0b29)))) (q (q (q (w 0xe722efc1a30386 0x76a2f0c261070a 0x12ac1f645e3838e 0x11de1a58477092a) (w 0x125604f829b051d 0x6560ce83ad0329 0x6760ea806503a5 0x173a0e9c12f033d)) (q (w 0x13c1bf4087810e 0x126424341d586fa 0xdfe242847486fb 0x12941cf4475873a) (w 0x11ba2e7c5b7090b 0x16da245c48b091a 0x11f22eac2610baa 0x7fc1b0447d8936))) (q (q (w 0x123424045e5824a 0x123611985d88903 0x48a08fc01f023d 0x7c0904123803e) (w 0x7f601081fc8243 0x40a09ac02f0269 0xb4055410380ea 0x4ce01781328157)) (q (w 0x29a054c02d0151 0xc42c640a7805a 0xd601580348b1b 0x582080c0750201) (w 0x7404d407780ee 0x58603c82628137 0x99a131c07904c9 0xac01b426580f2))))) (q (q (q (q (w 0x8260188208806f 0x82a103c031040d 0x9c094420b8062 0x99e1e384708253) (w 0x21a0e9c16903a5 0x10cc0a34087810a 0x10ce239845e828f 0x109222fc47308cd)) (q (w 0x11340a34425889a 0x11362538462828f 0x119221fc49b087d 0xb400944638936) (w 0x18e0318012805b 0x4a015c02b0025 0xc4009402f805e 0x17e02f80128063))) (q (q (w 0x4a030c0610025 0x13c4009446589d2 0x11c627a801288cf 0x4a239c4d90025) (w 0x1394009449b89ba 0x136627e8012894f 0x4a26ec4f90025 0x138400944e589da)) (q (w 0x1e003806a8027 0x1aa004c00900d5 0x6c01a400b8016 0xde00d8036806b) (w 0x74a00dc01b0055 0x12fc232402b878e 0x74e263846680d7 0x11ca232c4cb08e1)))) (q (q (q (w 0x12dc24d44678966 0x11ce25e84a688e3 0x137224dc4d309b1 0x130c27244a7899e) (w 0x4e25d80128967 0xc2c245c48b0749 0x12fe2c481da8617 0x70c0d181270306)) (q (w 0x132e1b683e08307 0x68c0ed44d9854a 0xdac1f044dd8386 0x482272c2a509c3) (w 0x13a60bd81790296 0x6bc29c44ed8126 0xbc1b244f18a4e 0x740bf44f58062))) (q (q (w 0xa6429a44f9803e 0x59c27644fd8ae2 0x9b41dd44ed801a 0x39c13e45d982ce) (w 0x27c2a540e78502 0x68c29445e78a5a 0x1cc01b45e98352 0x5fc0b28120806f)) (q (w 0xc8c1ad407382f2 0x17ae07b80aa8243 0xeea2f6c0f7014d 0x19418045ef82ca) (w 0x17ce07a80d48be3 0x2a22fac38506f1 0x178429540a981ee 0x9340f645f78a66))))))) (q (q (q (q (q (q (w 0x4b41b245f984a2 0x5640ae8112825b 0x97c12d840c82b3 0x97e0e181da84b7) (w 0x17ee1248251044d 0x17f62b982ed0ad5 0x17f417782f10ac5 0x1c004806a8bfb)) (q (w 0xf6a035c5110016 0x984109451186d6 0xaa40d783de8bff 0xefc28846018782) (w 0x180e1db81988a23 0x7b2302c31d0671 0xd6a303c26b03ea 0x182618e8367077e))) (q (q (w 0x182e1b3836d0ab9 0xfaa306c413095d 0x4542d6460f8b2e 0x984305461183de) (w 0x185609383468c27 0xcf419c814d023d 0x146c279840c8c2f 0x98414e83068a37)) (q (w 0x186e01982148c33 0x18760058007005d 0x4f230fc36d07b5 0x70c2aa462180da) (w 0x187e157861e8c47 0xd92312c38d0a85 0x7e413e4627877e 0x18ae1db835c8c53)))) (q (q (q (w 0x5c00a80190165 0x128402d8308802b 0x6600484a6802f 0x11c2316c31d0159) (w 0x1414003800b0012 0x77607f81dc8c5f 0x17fc2714631838e 0x11122ffc0290046)) (q (w 0x1f404d443f887e 0x4ac0cb444581b2 0x18d609883648c67 0xeea31bc0f505a5) (w 0xb2a31cc27102d6 0xa9431446378c6e 0x13961df84e48c77 0x1542270c2af09c1))) (q (q (w 0x96a31ec3bf0782 0xabc265425b80e2 0x18b61b4862c855f 0x7f231fc4450505) (w 0x18ca320c1e30466 0x6a4318463382d2 0xb7c13486288c87 0x1e418c429f853e)) (q (w 0x10c18d431980ea 0x10e18c807500f2 0x166a18cc0710745 0xb7c13f459b877e) (w 0x7840fe464584d2 0x19c0534647842e 0x24005802c8c93 0xa0407485a48c97))))) (q (q (q (q (w 0xdfc1cf45a584fe 0x193e0d681968c9b 0x12ca328c1cf014d 0x12ce28a8009000e) (w 0x82a329c0ef0201 0x168409d465583c2 0x804019849508ba 0x10ac1094657824e)) (q (w 0xd2623083488857 0x6c432cc09702f1 0x3be07781028cb7 0x170232ec24d05a5) (w 0xff426945c18772 0xe7417582ef0706 0x114423784890c32 0xcc130821308a6))) (q (q (w 0xd9c1e984650402 0xc000801f067a 0xeb41db8021000a 0x119c26382950766) (w 0x177415282a9097a 0xee400280030002 0x862e082d70986 0x31c06280ed0205)) (q (w 0x12dc0df84f8873b 0x11e02480470342 0x841dc82a10bb9 0x126176805c8043) (w 0x129a237c2f70801 0x1400180010042 0x12f613482828043 0x2aa261c13306c9)))) (q (q (q (w 0xe3423b44c781da 0x119a23bc201024e 0x7c0bd81b1013e 0x7400280030002) (w 0x12ec0c284b70042 0x140018001094e 0x12ec0e18047097e 0x6161c2839e808f)) (q (w 0x7400f81ad02f5 0x133c23880470042 0x60018001000a 0xfba001c15b0269) (w 0x10141ef400585e2 0xbc4146401d8542 0x8607880a6803f 0xc1a023c09f0161))) (q (q (w 0x36c06a40b185de 0x12ee15380c2896f 0x7f225fc2f107d5 0x402844cf8482) (w 0x134e00084f480a3 0xba018c0010061 0x4031402f8002 0xb6000802c80c7)) (q (w 0x18202fc00100bd 0x430e40618002 0x13e600085a489eb 0x14e2000c0010c95) (w 0x67a2d2c5430306 0x119a2e0c4010bda 0x1404004800b000e 0x9a432e85b088cf)))))) (q (q (q (q (q (w 0xc7c19080128bbb 0x1c00580128c33 0x352284c5090012 0x35e16680eb01ae) (w 0x187612180e900a1 0x142325c1b10069 0x394120865d829e 0x5ec0bb833b067a)) (q (w 0x197232fc1650642 0x3960bd817701ca 0x70c26e843f036d 0x66c0018198836f) (w 0x89c32a8228887f 0x197604b827e8cab 0x133a1b1c3a906c5 0x7940fe44cf83ca))) (q (q (w 0x106425685b68cc3 0x12242e3851c8b6f 0x23c15846638bc2 0x7a60f4820a8ccb) (w 0x4f2105c1c9082d 0xf7209ec0330352 0x1054021466786ce 0x6a42e185008087)) (q (w 0x12bc20981db0a0a 0xa8418a82eb07de 0x71c03a804100f2 0x148402184050a4a) (w 0x10e1e6827c8083 0x7f203ac1630c9d 0x1e6142827f04d6 0x76e248841303bd)))) (q (q (q (w 0x145413080ff074a 0xefc1f040418082 0x12241d2441586ce 0x6a4020450588a2) (w 0x116c28684590a02 0x43409940418a32 0x106020852088b3 0x147222dc00d0135)) (q (w 0x13d2280c45d0832 0x1042ca44f58012 0x2c00484d28a1b 0x8228ac041000e) (w 0x134428a40218102 0x1c005846489a3 0x8a228cc0410012 0x133a290c225048e))) (q (q (w 0xc7c303432f865e 0x761de801c899f 0x1382096c3250259 0x132428d44e1877e) (w 0xe5403483968993 0xd7e1b1835e872b 0xd8e02080d900a1 0x13d2105c1a50415)) (q (w 0x13d60ae83978082 0x150a28dc15f0731 0x1c0004525870a 0x70c0ee40018082) (w 0x14e42938595834a 0x181e04080d48b87 0xb5416580dd01a9 0x8d611a82308cd3))))) (q (q (q (q (w 0x18ba335c13106b9 0xa1a336c1cf039a 0xda41ae42878b4e 0x19be06f81008b4f) (w 0x100a303c0f10c0d 0x118414846718726 0x1186100829b0a3a 0x10cc14b82ef0379)) (q (w 0x534028443388f6 0xce419e80e70486 0x19ce02081f90c52 0x14233ac2e105a5) (w 0xb9602082e505ce 0x484099c15d0265 0x19de1d683b706c2 0x5fa33cc0dd0c0d))) (q (q (w 0x6fa33dc14f029a 0x19640bd814b01d2 0xea41d586728cfb 0x111e22384dc8cff) (w 0x67a340c13b015e 0x176a341c3ff09ea 0x176e02082fb05fa 0x1a1612882550b79)) (q (w 0x66020800b0031 0x1a1e18f8321094d 0x9fa33ec0970cf9 0x38407186590772) (w 0xbb40de40e1812e 0xb8c1708050837b 0xc41af46898082 0xe5c003800b0012)))) (q (q (q (w 0x8141af468b8082 0x1460208050840b 0xd22c6c0410b19 0x10400540358082) (w 0x1e02080068017 0x13e2004c0410011 0x10432f44f98082 0x39602080e48cbf)) (q (w 0x1872325c0410c95 0xbc42ab40418082 0x4bc1ba461d8402 0x1a3e1c983fe8d1b) (w 0xd941ae8369040d 0xd1a0acc06902b2 0xecc0cb4045808a 0xf1c0e681310ce2))) (q (q (w 0xc6c3298312868f 0x194e0d780348627 0xb4c16580f50601 0xcfa348c3b30772) (w 0xff2349c11d01ca 0x46c0bd46958816 0x1a66158827e8d2f 0x1a6e02881fb04f9)) (q (w 0x126e003800b0935 0x28e0e780a30329 0x26a102c3910409 0x2a34ec28101ce) (w 0x17a34fc1cd039e 0xda433946a182d2 0xc741bb46a3863a 0xb4a352c36506be)))))))) (q (q (q (q (q (q (q (w 0x1a9e13485dd091a 0xc5224dc0090935 0xf0c2d546a98cde 0x15442f0854c8b57) (w 0xbbc2b846ab8a92 0x163e192858e8d5b 0x16e21c7c38f0ae9 0x1abe2ba855b0402)) (q (w 0xf1434a46b18b8e 0xd9408683ba8d67 0x147429d46b58786 0xf4c1fe46b78a86) (w 0x9fc35a8375077a 0x9a400881fd0642 0x87413f46b587ca 0x35406c86b50d73))) (q (q (w 0x1774115824b049e 0x341f282fb0596 0x16ea115c26900ce 0x354166824b049e) (w 0x44c34281410096 0x341e3812f0776 0x17760b4806900ce 0x1a162af82970ae1)) (q (w 0x151c29d84330d6d 0x75a35ac5430a7e 0x8ae03380690456 0x2206cc0d901a9) (w 0x44a35bc1cf039a 0xec416846bb8766 0x172430a42cd859a 0xb462ba854f0b3e)))) (q (q (q (w 0x1341d8c6b903f9 0x3435380d501b2 0xf9403282690022 0xe9c103812c8c2b) (w 0x7f402680d50d4e 0x57c0328011001a 0x36435346bd8456 0x85c09683a704fe)) (q (w 0x9a400686bd043a 0x190a35ec15f00ca 0x1ac425546438c1a 0xbac0e0857907de) (w 0x7f402680d5059a 0x18540328011001a 0x1ac635e822b091a 0x9a416680d904fd))) (q (q (w 0x1aee1d786ba8d7f 0x12b421d838f073d 0x15e417581c107de 0x1af4358821d0d7e) (w 0x194115800d091a 0x1234166400d8c2a 0x11821c7c0f901e6 0x4b42d24461813e)) (q (w 0xeb40b28169040e 0xc8419a81f90226 0x57c2868011001a 0x8ac1c7800902ae) (w 0x13402781be801b 0x35e06b83148457 0x1856137827100c1 0x1ac62a784170a61))))) (q (q (q (q (w 0x18a06cc07d01b1 0xbec165826f04e2 0x1afe09385868d7b 0x542261c3bf0985) (w 0x78c1d846c18246 0x36413482cb0466 0x8ce1f286a701e6 0x21c1a8821d0d49)) (q (w 0xd462a285d904fe 0xf641d8c4e90a81 0x184042835104fe 0x15d4230853086a3) (w 0xaa4230c55b0a9e 0x7941b2836f00f2 0xd440f081f103e6 0x1e607980d9039a))) (q (q (w 0x1e4005800703a5 0xbec1fd83f90a1a 0x1a9c079823305d6 0x1e6134800d07ca) (w 0x66c119c081014d 0x81a1a8c2a907b2 0xd441bb46c383c2 0x36413f821d033a)) (q (w 0xb2c16683b3074e 0x1a4032815b091a 0xe3a362c07904d2 0x190c2df438f80ce) (w 0x190e2bc856d0a62 0x1b0a363c0690601 0x8741bb46c9842e 0xebc35380d90c8a)))) (q (q (q (w 0x182365c3c706ca 0x8740f8827f0126 0x9a4365836f0a82 0x29a1b7c0690d92) (w 0x9fc2c9865d0126 0x1b1c1b782a10a82 0x6740af815b0d8a 0xe3c134800d03ae)) (q (w 0x36413f407980f2 0x5ea1b7c269059a 0x78c03146c582c6 0xb3c1658085091a) (w 0x1a40e846c78776 0x3cc366c48d0d97 0x31a367c2cf0596 0x1b1a368c0c3031e))) (q (q (w 0x1b3e1f286cf078a 0x1840e884690cd9 0xbec1fc83bb010a 0x7d413486a70d9e) (w 0x1e4195800d07ca 0x5425846cf871e 0x8042e485b8802b 0x15fc2af857b0b3e)) (q (w 0xd4436483650963 0xe9c06c827f03f2 0x70416582cd0766 0x57c0ce80790656) (w 0x1234006861502b6 0xe3c36781d700d2 0x6ec0a8805086a3 0x24604980910b3f)))))) (q (q (q (q (q (w 0xd9418082a106e9 0x1b14068859e8b73 0x16e41d3819105a6 0x184048827f040e) (w 0xcac0fa81f903f6 0x57c0ce8079066a 0x18540aa815702b6 0x75c034848d001a)) (q (w 0x361a8838f0d9e 0x1e62b786bf0a99 0x14520c8c3870a8d 0x59c2e841d78736) (w 0xe3e15086b486a3 0xb3c32080d90d71 0x3522cfc2690596 0xdc22dcc0dd01e6))) (q (q (w 0x102a2e4c3c3077a 0x17241fe808706d6 0x57c24682d501aa 0xb7c134806900ca) (w 0x21e00683e505c6 0xeec0b4816b094d 0x123416a45c9878a 0xb522e8c06701e6)) (q (w 0x123400385b98b72 0x17142dc46158ba2 0x17243598391049e 0x18a2e4c3e503a2) (w 0x6ea35cc16902d6 0x42405381510b26 0xc9c2e2810f0222 0x1dc36886b90776)))) (q (q (q (w 0xef41b581d10206 0x87c04386150b92 0xb8c16f823f03fa 0x34344827504f6) (w 0x21e13483e50ba2 0x21c00781e30b71 0x21e1f28269001a 0x594088c0c30365)) (q (w 0x4422dcc0610156 0xeec2dc85d90106 0x127421b86b08223 0x171405580c307ce) (w 0x7f410f836b0222 0xd941b9421f8342 0x40c10f81f103ca 0x87e1ef81c1039a))) (q (q (w 0x2c003800903a5 0x14342bb821f0b73 0xfec1fc82fb0d92 0xf9404380f907ee) (w 0xb7c134823f05ae 0x3413a827b05c6 0x76603481d8810f 0x67420485a90a81)) (q (w 0xb7c13a80870aee 0x10242d44087801a 0xeea2e4c19d043f 0x1b1230ac6150d72) (w 0xf1430a46b18356 0xff230ac3e5039a 0xd9c20581d102be 0x3416f80870786))))) (q (q (q (q (w 0x1b3e13483e50ba2 0x21c368c1f906e9 0x1b3416a46cf8d9e 0x1b3c1de83bb09aa) (w 0xcac1f285d10c2a 0x34171808704d2 0x52435d84a68ba3 0x5f40c6818f0112)) (q (w 0x99c0b186c50586 0xcd42a2868904d2 0x7620c7c19d04f6 0x63c1ba419d80ce) (w 0x172435a418f83f2 0x17440c7836703f2 0x21c00682df04ea 0x7420c7c08703ea))) (q (q (w 0x62407c80ef0222 0xdd41ef80370776 0xbec364850d06ca 0xcac1fb83fb07f2) (w 0x63c07c82bf0576 0xb8c04381f905be 0x446006827504f6 0xc042a282670339)) (q (w 0x63c07c82bf0576 0x444006808705be 0x21c0fc81c10962 0x6b436241898222) (w 0xd9c18086b5033a 0x7e413d81110312 0x34043833505be 0x21c0fa818f01f2)))) (q (q (q (w 0x21e1e28468801b 0x3e60ab815502a1 0x14fa088c2f504ad 0x19c24641558b86) (w 0x3520abc2cb0b3e 0x8fc1654189800e 0xdba0c7c64103fa 0x676166831501d6)) (q (w 0x31c27684c70189 0xb0e098819e83b3 0x207ac0f501b1 0x6640cb802d0256) (w 0xb2c07a82d287f3 0x9fc17e80d887f7 0x129e1f281570d4e 0x35c17c82f50011))) (q (q (w 0xe9c1d784d3025a 0xebc2de84d28963 0x93c24644c7874e 0x1a9c07a827e8b3f) (w 0x167c16540f582ae 0x5ac35041578806 0x170e03d802c8b7b 0x134e28a812d09a5)) (q (w 0x14562bd81830aa5 0xee41d5812b033d 0x17261c985da8257 0xe6403081650a89) (w 0xf9420583ff0b92 0xeec0ab808505f6 0xdd22e4c3e50656 0x3435385c90786))))))) (q (q (q (q (q (q (w 0x15dc0fc826907ca 0x154c32b85348b93 0x5ec0d0855f0af6 0xeb41e183c50a8a) (w 0xf9417b80d902ae 0x16c406c86450546 0x9a40fc85c905ee 0xf942bb8335001a)) (q (w 0x123413482ca82af 0x55c17e806707ca 0xb4c17d848c82af 0x11c22e4c3e5059e) (w 0x1352238c16902d6 0x1a3401740db81b6 0x2f404780b9032a 0x2e613f831b0cde))) (q (q (w 0xbe416680eb062d 0x3ae07882cc817b 0x34c05280910111 0x1942dd84c70286) (w 0x81c1d383b304d2 0x13742a940f180ce 0x15fc2df84af0826 0x131e356857e862f)) (q (w 0x1dc05e80f1062e 0xe6c19a832b080e 0x18dc0fd816100ca 0xdd4033848d04d2) (w 0x2f62bb815703f2 0x15da075c0f701d5 0x5ac0cf40f183f2 0xac1e3813100c2)))) (q (q (q (w 0x16ee22a848e862f 0x157c29a85050c35 0xa8c164825704b2 0xd5413f8089052a) (w 0x1b1c0cf809106ae 0x50c17a86b900c6 0xac18b807703ae 0x9a41ba83c703de)) (q (w 0x55c05e80f103f6 0x15dc006832b066a 0x12bc20985e284b3 0x65c0d0857f07d6) (w 0x29c166816b05d6 0x1a9415183830466 0x75c0b081310172 0xdd41e3848d0d92))) (q (q (w 0x151205cc40704d2 0x92c1b281930d8a 0x170c04082cd0b3e 0x2e417a85dd00c6) (w 0x9a41ba83c704b2 0xcd405e80f103f6 0x55c2bb800d0656 0xb2416382568173)) (q (w 0x2441ab83550112 0x1ae4031819f0776 0xc5c03b81d70286 0xae13483c70056) (w 0x4c40ac80810059 0xc040eb8691059a 0x1a62040c3c7091a 0x177403185c30142))))) (q (q (q (q (w 0x2e4132802b0102 0x3c40fd826906ea 0xcac19a8157017a 0x1372015c577001a) (w 0x154c1c3841b0c1a 0x59436340818afe 0x202050c3ad0766 0x652015c1570056)) (q (w 0x1972040c3970002 0x2ec0cf40b98546 0x17c00c40bb832e 0x55e09385de817b) (w 0x2f20acc6d10aed 0xbec1c980070012 0x102c20083ff05fa 0xb7c00683c307ca))) (q (q (w 0x2c205ec1590056 0x71c2b88685050e 0x15c4130857f05ae 0xda416f80bd0abe) (w 0xae015857702b2 0xef41f2840508dd 0xb4c31b84d48163 0x60c2a640bd8772)) (q (w 0x64e0c1846482b3 0x21c2ec81650026 0x54603b815083af 0xeec0eb84710b49) (w 0xf941de82690656 0x9a425341d78056 0x4242744233843a 0x58c0d686c50776)))) (q (q (q (w 0x9660c1854e84af 0x8cc13d82570aea 0xdcc13483bd07ca 0x75e0eb802b0a82) (w 0x9fc1a783d307fd 0x9a405e83fb0776 0x19040fe804d047e 0xef40eb836706d6)) (q (w 0x75e015800d07ca 0x8ce1ea81af0625 0x29a132c6490919 0x24c132828781d6) (w 0x168c0d686c5012e 0x3641e6827e84cb 0x9a419586a70776 0x15f40c18554858f))) (q (q (w 0x71c20b85f68593 0x171c21d80790d56 0x106c25584ad086e 0xf7c0d082c9070e) (w 0xc5418bc40900f3 0x9fc32e80990202 0x9e41ec817a8203 0xb1c1d38101062b)) (q (w 0x19c12682450142 0xdb41328269091a 0x75c195833506ce 0x5fa050c00d0056) (w 0xb1c06d827f07b2 0xcd4353863707f6 0xe1c24240db84d2 0x35c17582c90b7e)))))) (q (q (q (q (q (w 0x9a413f809306ce 0x19c124836e81af 0x35c18b410182c2 0x197406d83a706ce) (w 0xdb40fd810104d2 0x28406d83b3062a 0xcd40eb800d04ca 0x11c41dd40a18056)) (q (w 0x91435440d78782 0x36e24682c500ce 0xf540cc807b07f1 0x44417c866f0636) (w 0x111406d8101059a 0xecc1e081fb06da 0x542080c26904fe 0x14401786330216))) (q (q (w 0x25404781af0176 0x82408040958782 0x35c1ca836d0d6a 0x254195836704d2) (w 0x7ec0dd800d04fe 0x28406b83b3066a 0xac0eb832b04d2 0xdb41b3838e812b)) (q (w 0x123403380d88177 0x35e13483fb0d4e 0x75c05d80950b49 0x256050802b06ce) (w 0x2861d683cf02f5 0x10242d484c100f1 0x1ad203cc0a105be 0x28616f836d06ce)))) (q (q (q (w 0x14fc2f0837f0689 0x161205dc53b0a86 0x69c0e581018b96 0x14e4085c127071a) (w 0x2820a8c5430a4e 0x25413a827b00f2 0xdb41b3833503ae 0x72c16840798056)) (q (w 0xbe41fc80958a9e 0x36c08883b3033a 0xf542bc839501ae 0x75c00683130792) (w 0xb7c32e821b042e 0x24c04c826900f2 0x28601582a10c8a 0x150206dc5c3087d))) (q (q (w 0x1e41b980790142 0x15e424285be8143 0xbac04984b10706 0xa8432283fb033a) (w 0x4c40cb411184d2 0x85e1df82330413 0xbd436481110a81 0x19040fe8239033a)) (q (w 0xb7c15080a106d6 0x286015807903ae 0x16a416480790129 0x284015821d0812) (w 0x25603c854103ae 0x9fc1ef83a707f5 0xecc05e411184d2 0x5e413c8110817b))))) (q (q (q (q (w 0x8fc05e822b0812 0x2541b940bd809a 0x1a42f8409580f2 0x15b417786428223) (w 0x9a432e8579033b 0x86c1ec80bc8437 0xdac32081fd047e 0xac05080950a82)) (q (w 0x1542015c07903ae 0x10cc2b640798392 0x2562ad85790d5e 0x18d2050c3bd0801) (w 0x7d42bb40bd878e 0xf0c347421b8056 0xbd417c800a843b 0x12c03985408457))) (q (q (w 0x9541cd407387b2 0x9162d185408467 0xdcc26186010bda 0x7d40f884090466) (w 0x7940f08011001e 0xf0403a422b8456 0x104c26e854e80eb 0x2642df8217095e)) (q (w 0xa8417583730a82 0x9fc07a85790766 0x5840fa826f0542 0x8ac03481f103e6) (w 0x8ac03280690602 0x586015821b001a 0x129c1e9821d06e5 0x2c0fa81f107ca)))) (q (q (q (w 0x340b082fb05fa 0x586015821b04de 0xdba0f9c2a90cb9 0x35406c84b700e6) (w 0x9142614073859a 0x194075839b042f 0x7c41b9807300ce 0x3c0f281e103ea)) (q (w 0x9bc16583e50022 0x85c1b9407383c6 0x86c0b0807281d7 0x1522039c00d0056) (w 0x1ca0abc55d02ae 0x7d4015416185be 0x25604a857483c7 0x58401581f103c6))) (q (q (w 0x130c12b8540842f 0x79410b83bf0466 0xaec13d802b0022 0x78c323821b057e) (w 0x5840888073047e 0x75c0f883728057 0x586015811183c6 0x14c42f480330d01)) (q (w 0x17ac061855b0a9e 0x189c31a80ef024a 0xdc007800b0726 0x5841b581fd0cc2) (w 0x9d4171827b03c6 0x2c41de8073047e 0x1b2417e800d0436 0x85a015c02b05f6))))))))) (q (q (q (q (q (q (q (q (w 0x71c31140b18222 0xd9c1cd80ea8187 0x44323800d06d6 0x35403280670cc2) (w 0xb5430381fd001e 0x9a41b386410056 0xdac039823f05c6 0xe92075c0b10436)) (q (w 0x984077c4dd0272 0x6542ad856d0a9e 0x28420183d506aa 0x3416a860701d6) (w 0xb8c1348641077e 0xd9c1b5802b05be 0x3603980b10436 0x150420484c10339))) (q (q (w 0xb7c00683e50af2 0x86c1b383bf04ea 0xac2006c0730162 0xae13e8283012e) (w 0xa0a00cc0070031 0x1a242d840738d12 0xfac1c6807881d7 0xccc058407987de)) (q (w 0x9a404c80728163 0x3ac344863e80e7 0x446134858081d7 0xea418f832101b5) (w 0x36e0b1833f02f6 0x58614a811109f9 0x15c20cec2a70221 0xe341ba829f0b9e)))) (q (q (q (w 0x12b20e3c57f0af6 0x24c25e41d78902 0x796027869283c7 0x12ca10bc4850835) (w 0xa9c32e421b8016 0x8ce33d86888457 0xdc211fc2630445 0x12c03941c7838e)) (q (w 0x624005844a80e7 0x5ec08c8688848b 0x12f208cc4bd09d2 0x362124c5b101b2) (w 0x9362d884bd01e6 0x95608e86890055 0x95e03380650731 0xb520e1c1c3082d))) (q (q (w 0x19c007822f01aa 0x8be03386ca81ab 0x6e2118c24f0461 0xa7c3594265887a) (w 0x61a137c3e50a2a 0x71a0d3c09f034e 0x9be1ba837104de 0xaee1cf837d07cd)) (q (w 0xe141f2824905ae 0x19e416a42bf8af6 0x95c15f42c58596 0xdc405881c704de) (w 0x171c2168156838f 0x18942a34157886e 0x6c415481d884df 0x10ac1a241d9812e))))) (q (q (q (q (w 0xb7c150827c857f 0xa9410f42c784d2 0x75400682c706e6 0x1a7c16285a2843f) (w 0xf941dd80d503d6 0x29a0f5c1630782 0x193c36281cf012e 0xc9c08781090b26)) (q (w 0x1714006807303d6 0x87c1f283bb03aa 0x71c0d683c104d2 0xca406d40a782c6) (w 0x8b414340db865a 0x5dc08d843f005a 0x78c13e82a9037e 0x36c0f2868900a2))) (q (q (w 0x58c05380b100e6 0x9a40e383c1035a 0xc4031823e814f 0xff4117851a8213) (w 0x29c12c421f8142 0x87e1de821e845b 0x17c03180610489 0xa1e19085ee847f)) (q (w 0x11fa162c47d0be9 0x29c2fa838502ae 0x29e11681c706da 0x16ec109422d8a82) (w 0x149410080ba8593 0xdb405380bb8a76 0x71c11680b1058e 0x1752116c575014f)))) (q (q (q (w 0x15bc305857d070e 0x71c05380b1058e 0x36c23442cd845a 0x4e426e40db835a) (w 0x36c07785508273 0xb341f283bd04d2 0x2c4163856f0c26 0x150c11681c7014e)) (q (w 0x8c416a40a7814e 0xafa06dc00f04e2 0x13c410082610066 0x3be2a1853b0a7e) (w 0x70a0a5c14b00a1 0x6b41ee41c3834a 0x16240e141c78782 0x100a0eec1dd045b))) (q (q (w 0x6c41574271845e 0xb360d28526857f 0xb4615681b107c5 0x91217ac11b0cbd) (w 0x1bc0ef42f9839e 0x1060a7804083bf 0x81a189c1650d2d 0xf0c338425184a2)) (q (w 0xc5e1348674862b 0xe020dec2970379 0xc742d342438486 0xc9e1f286bc8637) (w 0x19da104c3c70411 0x9ec06b43298022 0x9ee1e2868281af 0x2ea084c01b0211)))))) (q (q (q (q (q (w 0xf142e040bb8686 0x95613482548657 0x85a07ac0f504f9 0x9a407a4217870e) (w 0x1adc09583ba81eb 0x98a095c00902d2 0x24239423d847a 0x1522196c0070016)) (q (w 0x107402341838306 0x11e07f81a50386 0x14720d2c5c50c71 0xe7a19ac26108ea) (w 0x3419d41db83b6 0x12c1c04345867e 0x64c30c434f809a 0x66a0c9c321063e))) (q (q (w 0xb3a1abc02d005e 0x168a11ac2d5046a 0x149a1b2c5930a1a 0x8e4131436f8c62) (w 0x1032113c227044a 0x8e626284ef0a2e 0xdc619e814d0671 0xdc419c823700a1)) (q (w 0x49c1c6810086e7 0xc7c190806286eb 0xc7c190806086fb 0xdfe0d885908643) (w 0x94e1ae825306c1 0x92e127824b06b5 0xe3e1b084f506b5 0xd821cac3870ae5)))) (q (q (q (w 0x189a017c02f0062 0x75c1f6439b82b6 0x16341ae41d786f2 0x15e21d9c38f0a1a) (w 0x8ec13143b9870e 0xf1e0d884e0878b 0x2410383930259 0x37406a412d8022)) (q (w 0xe3a06ac2d50596 0xe3a06ec24b03ce 0x1cc02843c9840e 0xfae0ea800c87c7) (w 0x16aa1f6c36d0b31 0x60a1f7c3e505f6 0x5640ab84890bc2 0x15bc07f81da82af))) (q (q (w 0x55e2f481570a66 0x9a41ed80b10501 0x2c414a80ee8163 0x9ec03a819700f6) (w 0xedc1f281570302 0x1d61de85c507da 0x12f205dc0bb0a85 0x1692077c2690b92)) (q (w 0xf9403a85d90c72 0xf1413e4075877a 0xa94113800d0446 0xd40c981d502ae) (w 0xedc19581e904d2 0xe0c0af84f500ea 0x1a720acc3e500ca 0x60e0fa861707b2))))) (q (q (q (q (w 0x168c0ca80610a82 0x10042f681570256 0xe0c0af84f500ea 0xef4134815900ca) (w 0x5c4140412b87ca 0xf7c0ea800d0d3a 0x4ac15283ed07b6 0xf9403a81590776)) (q (w 0x57c1c183bd04d2 0xfaa03ac06509ea 0xf6c13482810162 0x4ae26085a48163) (w 0xef403a82a90c02 0x15442f481dc80eb 0x55c2c583850a66 0x57e2e283ed02b3))) (q (q (w 0x2c40c9c2a50175 0x57c1dd85d900fe 0x57e1de826907ca 0x65619082eb08c1) (w 0x5cc0ba80f90d11 0xf7c05880f50366 0x7540ca82a507b6 0x57c1de83e50642)) (q (w 0x6ca07cc1c1039a 0xa941ef80b102e2 0xf9407c83bb02b2 0x7340e083bd04d2) (w 0x2c4154812a8163 0x1d41fe83ff039a 0xb2a03ac3bd07ca 0xb7c16382f7091a)))) (q (q (q (w 0x32058c26907ca 0x11c2a740f9865e 0x1d2095c56d0a62 0x164c33640758162) (w 0xbf4000850d03a2 0x1d41cc83fd07fe 0xf6a03ac3bd07ca 0x87c05381c70326)) (q (w 0xff412782cb05be 0xbec1de83e504d2 0x8b426e407580ea 0x56629985510163) (w 0x8b42ca415f84b2 0x1954170826282e3 0x9a4152836d0c76 0x55c1c2815882e7))) (q (q (w 0x57c01a817302af 0x7a4131822082b3 0x18ec0fc867305c2 0x5620b9c269054a) (w 0x56617d8075080a 0xf820c9c3fb04fd 0xaa40d88111001a 0x197404b81b10466)) (q (w 0x2ec088c2a904d2 0x23e0478280832b 0x64a0edc1110b49 0x76c0ac419384d2) (w 0x10140ab4159877a 0x36c201415780ea 0x19c117837d01b2 0x5cc33982e10502))))))) (q (q (q (q (q (q (w 0x9a41f2863b03f2 0x29c03a8405077a 0x55c0af82a502b2 0x9fa06cc3bd03b6) (w 0x36e08180df01c6 0x65a06fc1e1031d 0x58c1de85930ca2 0x17b420140e3835a)) (q (w 0x4d40ae8003087e 0xbec17e800a8007 0x38c08780028207 0x58c0d683bb0b8a) (w 0x3641de826907ca 0x1d420280bb0007 0x1d420283bd032a 0x4d60b4847881c7))) (q (q (w 0x2ea075c26901d5 0x6fa05dc075080a 0x5e408e833100e6 0xc7c1ab80930d8a) (w 0x2ec0b181ad010e 0x9a41f280e3026a 0x150205dc0d9077a 0xc34e40e38222)) (q (w 0x69405d82a504d2 0x38c1f283bd01b2 0xa941de83e1001a 0x1502001c1d50176) (w 0xe06c8003035a 0x7e4329852102e5 0xc15284cb06da 0x1d420283bd0176)))) (q (q (q (w 0xef4071400381b2 0x1ec1a9819a80eb 0xd5a05dc16b0c72 0x1a740b181eb0b1e) (w 0xf8407382810176 0xc1de826907ca 0x38e0a186c081b3 0x1d209ac1690b1d)) (q (w 0x55e00182a9082a 0xbf42f683650d39 0xa0406c80bb05f6 0xef413483e507c2) (w 0x38c07540bb8006 0x7ac1ab40d98376 0x3640b1807309da 0xef41a381d500ee))) (q (q (w 0xf941348003026a 0x5660e6821c81c7 0xbec1f283d30b72 0x18ac104415d85fa) (w 0xfdc1f980810262 0xbec17e815d07ba 0x55c1de80bb01c6 0xfac1f040818006)) (q (w 0xe3c1fb86028177 0x840ae86c307ba 0x1a9c1658637064e 0x20432080bb04ea) (w 0xc0ab8135077a 0x185a010c3e504d2 0x99c31c802f03ea 0xef4010831d06ce))))) (q (q (q (q (w 0xf941348003026a 0x1dc0ea80908043 0xf9411a80690286 0xb0a040c00f04d2) (w 0xbec17e8007039a 0x11140b5807b0102 0x9f4140869d05c2 0xc09a8123077a)) (q (w 0xbe203dc3e504d2 0x3ac200804f0096 0x5641f783bd04d2 0x16e2025c3e50006) (w 0xfbc0ac804b05fa 0xf94001807b07ae 0xd82025c1ad035e 0xeec200818b07aa))) (q (q (w 0x63c19180d50d3e 0x19041de83e501be 0x40c1c980bc809f 0x56203dc1fd0cc2) (w 0xc5c0c9818907ae 0x1b0c03d804d05c2 0x190402782fb05fa 0xc13483e50096)) (q (w 0x60c017404b8042 0x12c18e83670c72 0xef401081af035a 0xf941348003026a) (w 0xd7c19182508043 0xbf417d85b88097 0x3ec07e825a809f 0x542ff8309060e)))) (q (q (q (w 0x128420f845100b6 0x17a41f3856d093a 0xb4c16b8689028a 0xc8c13480dd002b) (w 0x189c0f3801480f7 0x1ec1e9821d02b6 0x841de826907ca 0xc8c1c98153052a)) (q (w 0x17cc02780610006 0x742a0807309da 0xbf41de812d05d6 0x56001807505f6) (w 0x104c2d984dd0a91 0x15b424f84a30876 0x9f416b804f87ce 0x740108269002a))) (q (q (w 0xecc1918206802b 0xff40ad83d306be 0xf941228393062a 0xe44138407b877a) (w 0xb8c170807a8103 0x8404082690492 0x1ee1f283bd0006 0xc941c1820706b5)) (q (w 0x1dc06c839f0022 0x1de24f843b03aa 0xd74048c383073d 0x1dc08c83b708b2) (w 0x1de1f3849f0876 0x3561fe83830575 0xb5c13b807707a6 0xef4010808100ea)))))) (q (q (q (q (q (w 0x5403d806507ca 0x22c09540778006 0x9a414a80770506 0x1de03a801d0042) (w 0xc5419181e70735 0x914334823f0726 0x1ee1de83e5025a 0x4419181e70985)) (q (w 0x100c079823505aa 0x24403283bd07ca 0x9a40aa84ed00f6 0xef40108081003a) (w 0x10ec209800307ca 0xb841f3849f0946 0x1dc13e80e705ae 0x5600a807504d2))) (q (q (w 0x16d42a485950a55 0x128c21d84130ada 0xfea00ec3e7093e 0x1a241418381046e) (w 0xc741b383710672 0xc13483e5002a 0x1d61de80ba802b 0xf4c1c783b70761)) (q (w 0xf7203bc3bd025a 0xbec361807707d6 0x9d413c86370596 0x9a41f2864100ea) (w 0x1d600a8003077a 0x43412986c306c1 0x9d43538085005e 0xd9c20a81f50776)))) (q (q (q (w 0xf9400a8075063a 0x5600183bd04d2 0x7440ad804b0765 0xf941fe83ff05fa) (w 0x11c233404b87de 0x282023c5090436 0x22c02382fd049a 0xe4c00e82d70506)) (q (w 0xf641f7804b0706 0xf9414a82a907ae 0x8400183bd04d2 0x13a00ec2c7002a) (w 0x9f416b82c70042 0xe3a00ec269003a 0xb8433081d5001a 0x6241c9804a808f))) (q (q (w 0x1a9c0c9804d07ae 0x1b0c1c780470cc2 0xef41f282fb05fa 0xfac32080210006) (w 0xeea023c015003a 0x37c0c783230652 0x9a41f283eb008e 0x740108003077a)) (q (w 0xa0c03f816c803b 0xcf4344816f020e 0xf22023c26906e2 0x1162025c2fb05fa) (w 0x1b0c1e4836100ca 0x11c0fa804b0102 0x7418e83670776 0xef413483e5002a))))) (q (q (q (q (w 0x88200ac0210006 0xb8408482630406 0x89a00ec26904fa 0x740f8801b0062) (w 0x8a43258540803b 0x9a413e82e104c6 0x12ec0d94021854a 0xe3c2ec80830432)) (q (w 0xf1c2a040478776 0xedc04480a9009b 0x1a8c1b584e5008e 0x103c2a04047854a) (w 0x9fc16080db008e 0x1394351802101ae 0x11e152826906d6 0xc942c7810d06b9))) (q (q (w 0x840f8804700c2 0xbec17e83f30d16 0xf6c20284e507ca 0xa9435183bd06d6) (w 0x11e00a800304d2 0x742c781650a81 0xa94134836b0d46 0xf9c1328496803b)) (q (w 0x34c00383150382 0x9fc06482d7003a 0x840f880d7046a 0xf6c20284e507ca) (w 0xa9435183bd06d6 0x11c00a800304d2 0x8140c68402803b 0x11c00e83910102)))) (q (q (q (w 0x13941b583bd07ca 0x47a001c003002a 0xc741b8833d04aa 0x5b200ac2f70006) (w 0x3e00781f50056 0x7603f808501dd 0xfea010c00306ed 0x3c25e80bd03ce)) (q (w 0x134a015c26903ea 0xeec0158207003a 0xc13483e50042 0xbec17e812d05ee) (w 0x12f200ec3930786 0x3e407a80610cca 0xf9400e8323063a 0xbf409682f70006))) (q (q (w 0xc2ed83c305f6 0x11b42278288803b 0x7fc2af857100ba 0xae2bb8685099e) (w 0xac03081670a89 0x4b41f282690776 0xaf41e182fb05fa 0x7416b8577063a)) (q (w 0x176c00182eb05ee 0xc2bb401d8006 0x540fa804a8057 0xbec17e812d063a) (w 0x5600e802b0786 0x761e183930d29 0xcfa023c3330019 0x440838231046e)))))))) (q (q (q (q (q (q (q (w 0x3c06080a28023 0x4e41cf400f8562 0xa8c04d82670aa6 0xd54008805f001e) (w 0x9f420180cf0706 0x2141268249097a 0x5400182cb059e 0xf0c134831d0776)) (q (w 0x3e010804707ca 0xb5c1e1840b01a9 0x3c16f83e5002a 0xd3c1b9400f8006) (w 0xc74125848d0672 0x16f422c83608023 0xdc403381f50d86 0xb54171868909aa))) (q (q (w 0xc00e80110596 0x9a41dd800f002a 0xf941e1802b063a 0xb7c00882ca803b) (w 0x54007802b003a 0x3e1e1826907ca 0x147200ac351047d 0x15ec00ec3850c9a)) (q (w 0x3e00780030abe 0x9a416784450979 0x12e10181ec8043 0x13e1e183690021) (w 0x1afa02ec0030a89 0x21c28a40658b8e 0x78c1fd8687009e 0xc13483e5097a)))) (q (q (q (w 0xf9a033c00f03f2 0xb5c07f8017802e 0x5840ce853500ce 0xac0fc857100ba) (w 0xae007800305d6 0x19e12b80f30805 0x1d61b4831d06e1 0xa1c02585d9005d)) (q (w 0xf0c0278369063a 0xb3c0338248805f 0x52027c26907ca 0xdc41a0831f0082) (w 0x13c34482e1023a 0x1cc13483e5050e 0x1a241654015814e 0x541d4837306e2))) (q (q (w 0x9a41f2802f014e 0xac2bb8073001e 0xc078805d0006 0xa7c2bb4015801e) (w 0xe00a8003001e 0xe3a007c3c30241 0x175a00ac367063a 0xc142b585fd05b2)) (q (w 0xaa407080c68057 0xdc017c0990362 0xdb4152867e809f 0xbfc001830080bb) (w 0x18ea03bc0f700cf 0x182203dc23b076a 0x9b4047407f83fe 0x7242a540818552))))) (q (q (q (q (w 0x12ac21b820a8107 0x27c2a74085896a 0x1912043c28d0a62 0x16dc216408f8542) (w 0xc2914091871a 0x10419f409b8a1e 0x10613581f50506 0xd82050c3c1081d)) (q (w 0xefc18e86090266 0x29e02e84d88147 0xefc00ac01503a5 0x24003800b0062) (w 0x1ac28081bc8153 0x1ae05485190006 0x146403580910935 0x164c317406b8152))) (q (q (w 0xdb40e940138026 0xcb40058009000e 0xa9411340a980d6 0x1c018801b0152) (w 0xcb418280090016 0xbc4187401b80d6 0x7c178860e80d7 0xef401880148153)) (q (w 0x5600480070016 0x61c21c84190b0d 0x5428c81270346 0x119c260862e802b) (w 0x10141de8015013e 0xe5c009801b0436 0x24003800b0002 0x4e00d821b0542)))) (q (q (q (w 0xdb428c84770659 0x4c24d81c906ce 0x431783650a12 0x49c08040158b72) (w 0x28c1ba85188037 0xc40d185b9002a 0x72400480070016 0x431783650a12)) (q (w 0x600c80130936 0x1e07f829d0619 0xd8a004c5fb044d 0x2e13e827f0482) (w 0x18ec14283b50b39 0xfb432582290622 0xdb405381f900ba 0x4ec2f282108027))) (q (q (w 0x8aa00ac5a108a6 0x165c00f40198d12 0x194c2fd4005800a 0x70c299401f87c2) (w 0x18400040318aa2 0x9fa02fc05f00c6 0x142030c09905ce 0xcec19c811d03f6)) (q (w 0x266172869a80c7 0x312003c261000d 0x28e15481b1012e 0xa2414782ed0bcd) (w 0xae14c802a814f 0x6e415c845f0881 0xef420283da8177 0x6c41568414817b)))))) (q (q (q (q (q (w 0x5940b3805e8183 0x31e17685d6818b 0x1592067c411000d 0x29401640d385e2) (w 0x226044805e805b 0x6a052c36f0a7d 0xd0c2a386250392 0x1584331857c8037)) (q (w 0x366166853881ab 0x199a06dc0970739 0xaa42cd40dd877e 0x38604b86b081bf) (w 0x174c07680810155 0x20605181b10552 0x7ec32c814b02f5 0x20405581d902ce))) (q (q (w 0xbc2e980a301da 0x25c0d882a9006e 0x28e068805e8103 0x31a055c11b0225) (w 0x152416c80c78532 0x3462ac85570a56 0x122035c29b00d5 0x5ac02f40e385b2)) (q (w 0x1f603e805e81cf 0x17a075c26d00bd 0x24c02f408d811a 0x24e0b480e680bf) (w 0x62073c26b01d5 0x594055401984d2 0xae042802a8157 0xa0a075c0e70775)))) (q (q (q (w 0xc0c0de40ed80be 0xfb2077c2d905da 0x1ec05640f180ba 0x894123823d04c6) (w 0xab4260407b8452 0x54308813c81e7 0x6a4019831d0b42 0x3d61528510802b)) (q (w 0x180a07bc1af09c1 0x3416340f98752 0x3ee25284be801b 0x153c1bf80b10a61) (w 0x2c620282a10b52 0x150207ec4370385 0x1942a440b18162 0x14ec1cf85a90912))) (q (q (w 0xdb4202801d070a 0x19605882a1017a 0xef41ef81ad0a85 0x2c415084050b36) (w 0xc42c4825e8207 0x166c03281030aa2 0xa8405883df0342 0x14ea018c405077a)) (q (w 0xdb42cd8543003a 0xa841de80f3017a 0xc605884050062 0x150c29c81a30035) (w 0x312032c3e90037 0x5ec0bf83b70082 0x5e40fa80c48083 0x10408e84f90502))))) (q (q (q (q (w 0x2c61b386048083 0x36150800d07c1 0x15d205ec0030771 0x3161b6836b070a) (w 0x15f2079c3850ab9 0x13c06d4103870a 0x150c29982a90362 0xe142b382d9019e)) (q (w 0x40c00180310b16 0x3141c380f3006e 0xaa401780da809f 0x36e01b802f8362) (w 0x36c29880cf0ab5 0x36e16c8564819f 0xd9c062856d019e 0x13c1b38541009e))) (q (q (w 0x31401883b8818b 0x12062c04f06ce 0x2f406240058536 0x159a027c04f06ce) (w 0x2f62c582d9070a 0x13c29281b10971 0x3161c38103077a 0x5a067c49907cd)) (q (w 0x14cc07f829905da 0xc05e8567018a 0xe1c08180310b16 0x10bc09d40bd870a) (w 0x69c2aa40c58426 0x108421d85b281e7 0x3fc019809f016a 0x40e0d18395052e)))) (q (q (q (w 0x40c29b802f0321 0xe1c2b080370aaa 0xde0d784b8805f 0x3160ff81250189) (w 0xbc0c88409038d 0x3141ae402f809e 0x22c21a40c586b6 0x16c05b861b000e)) (q (w 0xa74130842308aa 0x1e0d4803301fe 0xed4003848f0749 0xe0c01981a9018a) (w 0x98405e83bf009e 0x122c0714007853a 0xc13080070a5a 0x2f401783bf006e))) (q (q (w 0x274147405b809e 0x58c13383f10332 0x39c29f81ad038e 0xd740ff845d025e) (w 0x15b418e8609002a 0xdc02d852f0536 0x13c05e802f077e 0xb6400b405b8706)) (q (w 0x155c14c80ff05da 0xdc02d85590a56 0xc05e83bf009e 0x20429e4017805e) (w 0x7fc304856c806f 0xefc00a405b892a 0xa6c02d845d0ada 0x2f4068854d0a5e))))))) (q (q (q (q (q (w 0xbc0018383009e 0x1fc043405b802e 0x38c236844f014e 0x34402d829705da) (w 0x2f401780170006 0x1c296405b8706 0xc068805b0ac6 0x222003c02f002e)) (q (w 0x15041da83b7011a 0x18241ad800f021e 0x2740ff80c906be 0x118c1468289056a) (w 0x124236846b089e 0xa5c1df82ed05b2 0x5c0278007006e 0xe0c05e802f0006))) (q (q (w 0x3c040853a801f 0x14fa007c007002e 0x3c00b80070102 0x39c08285ac800f) (w 0x3e15286a303f2 0x80c097809301d5 0xefc1c1835b06ba 0xd641eb8008802f)) (q (w 0xedc1df819f01f2 0x1dc152801e8013 0xffc20180170012 0x13c07b8035077e) (w 0x2605e80070706 0xb42d1800f0a81 0x19ac2688203025e 0x241d7835b06ba)))) (q (q (q (w 0x1c1c1804f077e 0x6342724009817a 0x7340e78001040a 0x1c05e804f0012) (w 0x2620480f48003 0x600380bd0002 0x2600380090179 0x3e1df800f0635)) (q (w 0x13c05e80070ada 0x31c2a740178706 0x5c06d85650a62 0x2f40278383001e) (w 0x40048003000e 0xe0c007804c8003 0x400380bd009e 0x151c15080a08003))) (q (q (w 0xc41c38555009e 0xc742bc40078002 0x10dc079812506ba 0xa841f081b10a6e) (w 0x6042238031077e 0x13c05e80070a8e 0xe1c00080310706 0x1e1e380808003)) (q (w 0x15e4004c40901e1 0x15cc20a80d4802f 0x151a00bc0170552 0x5e2bc80170362) (w 0x46c12180e701d9 0x16b40588371099e 0x4606a831d0022 0x7bc008836701a9))))) (q (q (q (q (w 0x114410981ff042a 0xa7400085b50912 0x462b082610066 0x151c00883bf01a9) (w 0x5c29b85790012 0x742be40118ae6 0x4415080130ac2 0x104c26e8554802f)) (q (w 0xe7c1b384910142 0x441508001002e 0x6a008c5790a8e 0x3ec1d140178782) (w 0xb1c06b808e8037 0x3fc0d480b4803f 0xbe04b8040805b 0x6404b84310cb1))) (q (q (w 0xc35a40198362 0x18dc03382ca8093 0x16e25f84e6809b 0xc62033c2970a25) (w 0x6a40ef40778002 0x13fc03b84910826 0x1da03fc51f012e 0x6840ef84490876)) (q (w 0x140c28f807f02f6 0xa140ba850280ef 0x90c28f84e5054a 0xc740fc862d06e2) (w 0xe8a03fc36900ee 0x21e03880af0912 0xa540ff82c90631 0x68409283e106c2)))) (q (q (q (w 0x40438621026e 0x142c28f83bf06ce 0x1b4038831d00fe 0x14c11c8077022a) (w 0x15c01e80550072 0x3f424440778076 0x1dc0b1850709fe 0x147c03880010742)) (q (w 0x1fc003851e80ff 0x1e281807702c6 0x83a033c0670a15 0x143c22882c703de) (w 0xe3418c801b0912 0x1b403880310a46 0xe401e84c90402 0x14c02a803b00ae))) (q (w 0x244077809a8037 0x142c00d851300ce 0xf400384c900de 0x15401d80570072) (w 0x780a6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2039919),(1,2089179),(2,4685882862424652193814),(3,16711745553),(4,1144051209919529161),(5,8744747601617699045531),(6,9187586563973163212984),(7,9187550532977523728585),(8,17047691390),(9,9187509996731579834549),(10,1052323390890809240973642113049),(11,1144051211127537844),(12,9187464947538817597593),(14,843849),(15,137455665422555),(16,75566055071195378159616152),(21,1144034158629543961),(22,10330613578821393367048),(23,8449581678739557097625),(24,17114800353),(26,1245321),(27,9187460443389501317210),(31,14499483139698522718212),(32,8449581678739557097620),(33,9187591065923187523780),(34,572017632728563750),(35,128108474360005),(36,1035951074296004788),(37,69823804956933137469309123),(38,75566128858171673937559754),(39,16712015983),(40,13691617436),(44,14610172612439680614406),(45,1720494912946683911),(46,136905775423689),(47,106664775925909),(48,1013428677508505757),(49,8707908163813707784348),(50,126456052482175),(53,572013783632388121),(57,120409678061725),(58,1040457421494452397),(60,1720501513707577438),(61,616564265711274736228148740232),(62,106663500800149),(64,1121506270593327257),(65,981884782848458815),(66,69825498374169),(71,136904298946708),(72,69825901371465),(74,1144040764491956424),(76,8449622214436483072156),(80,1121523865061089461),(81,986394981894955163),(82,11806925112456892112952),(84,572017631923208214),(85,8449626698791972552867),(86,1062977070778040521),(87,3449129),(92,1013430876531761305),(93,51683153920026),(96,9187519006130461647001),(97,17047142463),(98,40878588658345834222176841006750040072),(103,3416156),(105,125358956339295),(107,137453651927189),(108,100067638968377),(110,1153058409308528824),(111,1153058409308528793),(112,100617461989529),(114,8744675526429528965284),(115,1728674),(120,140754200338633),(128,4685968424769855873062),(133,69825901027353),(136,1121531561843794073),(148,10847144912193109418018),(163,238047287656484),(168,1035927981934182527),(184,6510010393),(194,3014759),(219,450602),(225,20804198425),(227,1153058409375260853),(234,1941732),(235,8523726910),(242,69219341984065531151794349),(249,1121517267588653209),(261,170432825581593),(267,127),(289,15906611372),(311,139653413240943),(335,125909182669001),(343,9187586560123261616281),(351,9187586560123261591705),(354,3416167),(355,136904298946756),(360,9445854489604955480217),(378,1044961019980849315),(389,436900847076114464),(393,1031425481885638804),(410,60480052535369),(418,1062975421309214884),(420,188573156950054),(422,1612358492499787814),(423,1941661),(433,112161730027669),(440,1044961022799544493),(441,8560320698774338437276),(483,1121523314298626201),(497,986400481734992044),(521,3547457),(522,1121523316177961144),(524,3481959),(525,25636626542),(530,3547417),(531,3252519),(539,3449143),(542,3383611),(545,3383639),(550,3383643),(553,3481929),(554,3514697),(557,810737553594581141),(561,3416411),(574,3416427),(576,3481963),(578,3137646),(582,13826089157),(585,3383679),(586,1540271209433194521),(602,210015244525623),(606,120960977502356),(611,139654621560927),(705,14462598659850004201478),(717,1153058409308528856),(720,3481897),(721,1121500773102297238),(726,1044962122512498852),(727,1044961022799651021),(735,25636626526),(742,119861330788424),(755,981884784526180375),(756,12215058489),(764,8338932739496235008195),(766,139653010899039),(767,1477290635450580999),(779,8560320698773868544162),(782,8043681205888739958855),(783,9445854497301805473945),(788,1031445275444134089),(798,136905774383158),(813,1121499673456427161),(814,990910679371653273),(825,8560320698775210967241),(830,995396684866797721),(834,136354475868249),(836,14832853164),(851,1126020867820134554),(858,1144040764223324340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2477572,get4 s2477572 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2477572 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x1c416c82ed0615 0x2428b401b80de 0x144c00d850f0006 0xaac00985168013) (w 0x147c28180070012 0x940148292800f 0x13ec275800985de 0x10641a640138006)) (q (w 0xa4009801b88ba 0x4e00184fb004e 0x84201cc0b909b5 0x13bc31484e30536) (w 0x135c1a5847b08aa 0xb7c0f7838d0072 0x9a400982a1058e 0x13ec01380230052))) (q (q (w 0x13aa009c4f70006 0xbc417680110062 0xe41a482928073 0x9c012802909ee) (w 0xc1a009c01309ce 0x114c2ff403b88d6 0xa5c01ec28b08ba 0xc427384eb0072)) (q (w 0x83401280290006 0x8c0d4813a80a7 0xa4422e85a1004e 0x75202ac0250052) (w 0x2cc0d0800d082a 0x22c1088457084a 0xb1c04782a103de 0xbc417784e709d6)))) (q (q (q (w 0x8c012802900aa 0x13ec00984f3077e 0x30426d400d80a6 0x13cc00684d709de) (w 0xbbc01e400d8026 0x94014800d09d6 0x3602984fb041a 0x124c02985bf09f5)) (q (w 0x139c08884da807b 0x14c27d803d05e2 0x135c00984f3077e 0x137a01ec00d0536) (w 0x68c08a84db01c2 0xf4214813b026e 0x8c006829b09ae 0x28426d400d804e))) (q (q (w 0x34271836b054a 0x4ea01ec01309e6 0x8c26d83c70bd2 0x13cc00684e3004e) (w 0x8e01e84290026 0xa7c007838300b5 0x13ec011849306d6 0x13cc00684e30062)) (q (w 0x22006c4ef0026 0x3427580230886 0x139c01c82928013 0xa400484fb0006) (w 0x13dc0118443004a 0x1ac00f854a8013 0x153429c80810a52 0x153c02e85490122))))) (q (q (q (q (w 0x18f41de8011074e 0xefc04a400d8782 0x10c19c400f877a 0x18a009c3ab0752) (w 0x11c35381f50146 0xea41a2811b0026 0xcdc0724023874e 0xb2a012c3ad03f6)) (q (w 0xdcc03e804d0bf2 0xbd40128073097a 0xea400583cd07a2 0x9e34483a70756) (w 0xb4c353823707c5 0xe9c1d58023004e 0x104c05240238d12 0xbac2df80d9095e))) (q (q (w 0xeac13e82a90042 0xef400883c1074e 0x8600780230d12 0x364092826f0201) (w 0xea403481410226 0x72c1e083bf075a 0x9e00683bd0022 0x28c013848d0099)) (q (w 0xcdc00580510552 0x8435381fb03ea 0x8c34483a70756 0xaa40a8400b801e) (w 0x1a9c0fd836304fe 0x1a24011800b0026 0x441e083a70756 0x2e00783bf077a)))) (q (q (q (w 0xea41a2811d0091 0x4e1df800f0016 0x861df83bd0d69 0x5f41e780d706e1) (w 0x53c0a6802102ee 0xea4007800b0026 0x14c2005c3a7075a 0x341d68019010a)) (q (w 0x15041de801100ba 0x7c005805d0ada 0x1c01f400b874e 0x240038058801f) (w 0x2400385828027 0x260938044800f 0x155c296801b0929 0x2a200cc2f10c3a))) (q (q (w 0x159c299809f0536 0xef400b401b8aba 0x49c00c4017877e 0xb44000801b0012) (w 0x441e583cf002e 0xefc1de800b001a 0x13c080400980ba 0x30c0a480ab024a)) (q (w 0x940bb805f00c6 0x17a40f2811d03ea 0x18404080410132 0xf041d683ab0752) (w 0x174150800d0022 0xf040048065077a 0x261df83bd0022 0x19f200cc1c30a61)))))) (q (q (q (q (q (w 0x14c200dc3ad0362 0x10dc006801b0416 0x2406980790956 0xefc00883c10016) (w 0x7cc00c401b877a 0x10dc00683ab0036 0x2406980790956 0xefc00883c10016)) (q (w 0x260048541077a 0x15b200cc02b0ac5 0x24008805d010a 0x1200dc3bd001a) (w 0xac04f85590392 0x3400880190036 0x1600483bd0016 0xb6425484630565))) (q (q (w 0x44296852f096a 0xef400585fd001a 0xba2002c0050012 0x3a4140808103ee) (w 0xeac32e865b012e 0x2400583c1075a 0x1600b80050552 0x131c17680030ad1)) (q (w 0x442bf40098ae2 0xbc18980e68017 0xaa40d8800d812e 0x6622d8282802f) (w 0x419a80f10aad 0x6e2b380310ac6 0x6c1b381c70a79 0x14b40b8854a803f)))) (q (q (q (w 0x6c018856301be 0x742b3401b803e 0x14f40d680dd003b 0x7e2a580f10aae) (w 0x187c00f8181006d 0xa842b14021800a 0x6c008859b010a 0x8e010852d003e)) (q (w 0x7c010810b0a59 0x6c00880230ace 0x7e1f484090037 0xa8420a81ad0a79) (w 0x40eb401f803e 0x121200fc01f0106 0x106c00f8567071a 0x7e00f8567071a))) (q (q (w 0xb404e85a30bcd 0x54062842107ea 0xc741b380330352 0xa7400d8261000a) (w 0x158c29e80170a5a 0x7400f80110062 0x8a42d78380802b 0x1ea00bc3710672)) (q (w 0xafc01a85cd03f2 0x14f400a855706da 0x1400f80110062 0xb7400740058aca) (w 0x121c1cf401185b6 0x400ac37908fa 0x39c08d85ac8003 0xabc2a2401b83f2))))) (q (q (q (q (w 0xc7400b8035017e 0xda40fc801b0756 0xa942a2401784e6 0xa1200dc3690036) (w 0x2b400b801b0486 0x7e403a8369063a 0x90c1a78018802f 0x7e403a80ad0c2e)) (q (w 0xc7400b8673054e 0x12c02f401986d2 0x90c1a7828306e6 0x5c03a831d015a) (w 0xda40fc85ad0236 0x6ac00640178032 0x142b4400d8546 0x118c16c82b2800b))) (q (q (w 0xe00180048033 0x14d2002c0010af5 0x42af401b8002 0x7e0008552803b) (w 0x15c2010c0010999 0x434240238002 0x9e0008544804b 0x22014c0010aed)) (q (w 0xb1424340018002 0xb6400c803a8013 0x8c000802504c2 0x340134001803a) (w 0xadc0da837a801b 0x2600481848033 0x85c0054005800a 0x640dc40038006)))) (q (q (q (w 0x1c00782dd0196 0x8400183890716 0x1400b80288017 0xbcc0e280ba800b) (w 0x4ea007c003019a 0x45c0d480330252 0x3405781470036 0xdec00f847f0906)) (q (w 0x400e813f036e 0xc00480050052 0xc01080108003 0x113412e800a8007) (w 0x125c1d28481087a 0x33c1f38487093e 0x1c21380010006 0x741c4838b0026))) (w 0x78015000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h25 h29 h32 h37 h43 h49 h52 h53 h54 h56 h58 h62 h64 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u49 := negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u84 := (R u20 Z951 20)
  have u24 := (R u56 (R u32 (R u20 Z1181 20) 32) 56)
  have u93 := (R u29 Z1428 29)
  have u30 := (R u62 (R u32 (R u29 Z1485 29) 32) 62)
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u117 := (R u53 Z2700 53)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u122 := (R u58 Z2946 58)
  have u60 := (R u62 (R u58 (R u57 Z2947 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2951 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2953 57) 58) 62)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477572 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u43 Z1754 43),Z3260,(R u65 Z21 65)⟩,⟨(R u65 Z405 65),(R (R u106 Z2167 106) u122 122),Z3806,(R u65 Z405 65)⟩,⟨(R Z786 u96 96),(R Z2433 u107 107),Z3980,(R Z786 u96 96)⟩,⟨Z1322,(R (R (R Z2803 u117 117) u120 120) u126 126),Z1322,Z1322⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1846,Z3436,(R u70 (R u65 Z68 65) 70)⟩,⟨Z503,(R u106 Z2261 106),Z3878,Z503⟩,⟨(R Z894 u84 84),(R u121 Z2523 121),(R Z4010 u60 60),(R Z894 u84 84)⟩,⟨Z1375,(R u56 (R (R (R Z2882 u24 24) u52 52) u54 54) 56),Z1375,Z1375⟩⟩,⟨⟨(R u70 Z271 70),(R u70 Z1950 70),Z3595,(R u70 Z271 70)⟩,⟨Z569,Z2306,Z3923,Z569⟩,⟨(R (R (R Z1054 u69 69) u93 93) u117 117),(R Z2593 u122 122),(R (R Z4056 u26 26) u50 50),(R (R (R Z1054 u69 69) u93 93) u117 117)⟩,⟨Z1534,(R u121 Z3029 121),Z1534,Z1534⟩⟩,⟨⟨(R u71 Z309 71),(R u56 Z2028 56),Z3724,(R u71 Z309 71)⟩,⟨(R u70 Z673 70),(R u106 Z2360 106),Z3950,(R u70 Z673 70)⟩,⟨(R (R (R Z1214 u84 84) u96 96) u120 120),Z2644,Z4112,(R (R (R Z1214 u84 84) u96 96) u120 120)⟩,⟨(R u65 Z1670 65),(R Z3102 u122 122),(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1796 u107 107),(R (R (R Z3314 u96 96) u120 120) u126 126),(R u65 Z26 65)⟩,⟨Z417,(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3828,Z417⟩,⟨(R u65 Z828 65),(R Z2458 u64 64),Z3986,(R u65 Z828 65)⟩,⟨Z1349,(R u56 (R u53 Z2809 53) 56),Z1349,Z1349⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1851,Z3508,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z525 u107 107),(R u106 Z2265 106),Z3882,(R Z525 u107 107)⟩,⟨Z924,Z2568,Z4017,Z924⟩,⟨(R u32 (R u20 Z1392 20) 32),(R u121 Z2936 121),(R u32 (R u20 Z1392 20) 32),(R u32 (R u20 Z1392 20) 32)⟩⟩,⟨⟨(R u70 Z275 70),(R u71 Z1993 71),Z3617,(R u70 Z275 70)⟩,⟨Z580,Z2322,Z3927,Z580⟩,⟨(R u70 Z1091 70),(R (R (R Z2618 u49 49) u52 52) u59 59),Z4065,(R u70 Z1091 70)⟩,⟨(R u32 Z1541 32),Z3083,(R u32 Z1541 32),(R u32 Z1541 32)⟩⟩,⟨⟨(R u71 Z313 71),(R u121 (R u106 Z2096 106) 121),Z3758,(R u71 Z313 71)⟩,⟨(R u70 Z679 70),(R Z2379 u126 126),Z3962,(R u70 Z679 70)⟩,⟨(R u121 Z1257 121),Z2676,(R Z4137 u60 60),(R u121 Z1257 121)⟩,⟨(R u65 Z1682 65),Z3211,(R u65 Z1682 65),(R u65 Z1682 65)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1823 u52 52),Z3337,(R u65 Z33 65)⟩,⟨(R u106 Z454 106),(R (R u43 Z2195 43) u59 59),Z3832,(R u106 Z454 106)⟩,⟨(R u65 Z837 65),Z2475,Z3998,(R u65 Z837 65)⟩,⟨Z1355,Z2849,Z1355,Z1355⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1901 u69 69) u117 117),Z3515,(R u71 (R u65 Z127 65) 71)⟩,⟨Z550,(R Z2274 u107 107),Z3903,Z550⟩,⟨Z942,Z2577,(R Z4025 u50 50),Z942⟩,⟨Z1417,(R u121 Z2940 121),Z1417,Z1417⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u71 Z2002 71),Z3654,(R u70 (R Z280 u69 69) 70)⟩,⟨Z613,Z2326,Z3937,Z613⟩,⟨Z1105,Z2623,Z4071,Z1105⟩,⟨(R (R Z1581 u93 93) u96 96),Z3088,(R (R Z1581 u93 93) u96 96),(R (R Z1581 u93 93) u96 96)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z2109 121),Z3762,(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z723 71),(R u43 Z2394 43),(R Z3966 u50 50),(R u71 Z723 71)⟩,⟨Z1298,(R (R Z2695 u84 84) u120 120),(R Z4144 u60 60),Z1298⟩,⟨(R u106 Z1721 106),Z3241,(R u106 Z1721 106),(R u106 Z1721 106)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1829,Z3384,(R u6 (R u1 Z41 1) 6)⟩,⟨(R u106 Z466 106),(R u43 Z2230 43),Z3874,(R u106 Z466 106)⟩,⟨Z876,Z2486,(R Z4002 u50 50),Z876⟩,⟨Z1371,(R (R Z2855 u117 117) u120 120),Z1371,Z1371⟩⟩,⟨⟨(R u6 Z255 6),(R u70 Z1944 70),Z3577,(R u6 Z255 6)⟩,⟨Z554,(R (R (R Z2302 u37 37) u41 41) u61 61),Z3909,Z554⟩,⟨(R (R u20 Z975 20) u52 52),(R Z2588 u122 122),(R Z4048 u26 26),(R (R u20 Z975 20) u52 52)⟩,⟨(R (R (R u29 (R Z1451 u25 25) 29) u30 30) u61 61),(R u121 Z2944 121),(R (R (R u29 (R Z1451 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1451 u25 25) 29) u30 30) u61 61)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2011,Z3716,(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z664 70),(R u62 Z2332 62),Z3944,(R u70 Z664 70)⟩,⟨(R u71 Z1152 71),Z2636,Z4105,(R u71 Z1152 71)⟩,⟨(R Z1586 u93 93),Z3098,(R Z1586 u93 93),(R Z1586 u93 93)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u106 Z2158 106),Z3789,(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z732 71),Z2412,(R Z3974 u60 60),(R u71 Z732 71)⟩,⟨(R Z1318 u122 122),(R (R (R u53 (R (R Z2721 u37 37) u49 49) 53) u54 54) u61 61),(R Z4152 u50 50),(R Z1318 u122 122)⟩,⟨(R u106 Z1733 106),Z3256,(R u106 Z1733 106),(R u106 Z1733 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1775,Z3263,(R u65 Z22 65)⟩,⟨(R u65 Z408 65),(R (R u106 Z2168 106) u122 122),Z3809,(R u65 Z408 65)⟩,⟨(R Z789 u96 96),(R Z2434 u107 107),(R Z3983 u26 26),(R Z789 u96 96)⟩,⟨(R (R Z1344 u25 25) u59 59),Z2806,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1847,Z3437,(R u7 (R u1 Z89 1) 7)⟩,⟨Z506,(R u106 Z2262 106),Z3879,Z506⟩,⟨(R Z895 u84 84),(R u121 Z2528 121),Z4013,(R Z895 u84 84)⟩,⟨(R u32 (R u20 Z1380 20) 32),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),(R u32 (R u20 Z1380 20) 32),(R u32 (R u20 Z1380 20) 32)⟩⟩,⟨⟨(R u70 Z272 70),(R u70 Z1951 70),Z3614,(R u70 Z272 70)⟩,⟨Z575,Z2312,Z3924,Z575⟩,⟨(R (R (R Z1056 u69 69) u93 93) u117 117),Z2594,(R Z4057 u26 26),(R (R (R Z1056 u69 69) u93 93) u117 117)⟩,⟨(R u32 (R u29 Z1535 29) 32),(R u121 Z3036 121),(R u32 (R u29 Z1535 29) 32),(R u32 (R u29 Z1535 29) 32)⟩⟩,⟨⟨(R u71 Z310 71),(R Z2060 u120 120),Z3733,(R u71 Z310 71)⟩,⟨(R u70 Z674 70),(R u106 Z2362 106),Z3955,(R u70 Z674 70)⟩,⟨(R u121 Z1246 121),Z2645,Z4132,(R u121 Z1246 121)⟩,⟨(R u65 Z1673 65),(R Z3104 u122 122),(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1798 u107 107),(R (R (R Z3316 u96 96) u120 120) u126 126),(R u65 Z27 65)⟩,⟨Z421,(R u43 (R Z2192 u41 41) 43),Z3829,Z421⟩,⟨(R u65 Z830 65),(R Z2459 u64 64),Z3991,(R u65 Z830 65)⟩,⟨Z1350,(R u56 (R u53 Z2810 53) 56),Z1350,Z1350⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1880,Z3510,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z526 u107 107),Z2266,Z3883,(R Z526 u107 107)⟩,⟨Z935,Z2570,Z4020,Z935⟩,⟨Z1404,(R u121 Z2937 121),Z1404,Z1404⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z1997 71),Z3619,(R u70 Z277 70)⟩,⟨(R u29 Z590 29),Z2323,Z3928,(R u29 Z590 29)⟩,⟨(R u70 Z1100 70),(R (R Z2619 u52 52) u59 59),Z4068,(R u70 Z1100 70)⟩,⟨(R u29 Z1547 29),Z3085,(R u29 Z1547 29),(R u29 Z1547 29)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 (R u106 Z2098 106) 121),Z3759,(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z714 71),Z2382,Z3963,(R u71 Z714 71)⟩,⟨(R u121 Z1258 121),Z2681,Z4139,(R u121 Z1258 121)⟩,⟨(R u65 Z1685 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z1685 65),(R u65 Z1685 65)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1824 u52 52),Z3339,(R (R u65 Z34 65) u69 69)⟩,⟨(R u106 Z457 106),(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3854,(R u106 Z457 106)⟩,⟨Z840,Z2482,Z3999,Z840⟩,⟨Z1356,Z2850,Z1356,Z1356⟩⟩,⟨⟨(R u20 Z161 20),(R u70 Z1938 70),Z3534,(R u20 Z161 20)⟩,⟨Z551,(R (R (R Z2297 u37 37) u41 41) u61 61),Z3904,Z551⟩,⟨(R Z945 u84 84),Z2579,Z4026,(R Z945 u84 84)⟩,⟨(R (R Z1422 u84 84) u96 96),(R u121 Z2941 121),(R (R Z1422 u84 84) u96 96),(R (R Z1422 u84 84) u96 96)⟩⟩,⟨⟨(R u7 Z285 7),(R u71 Z2003 71),Z3656,(R u7 Z285 7)⟩,⟨Z619,Z2327,Z3938,Z619⟩,⟨Z1110,Z2624,(R Z4074 u60 60),Z1110⟩,⟨(R (R Z1582 u93 93) u96 96),Z3095,(R (R Z1582 u93 93) u96 96),(R (R Z1582 u93 93) u96 96)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u106 Z2147 106),Z3763,(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z726 71),(R u43 Z2395 43),Z3967,(R u71 Z726 71)⟩,⟨Z1307,(R (R Z2696 u84 84) u120 120),Z4146,Z1307⟩,⟨(R u106 Z1724 106),Z3245,(R u106 Z1724 106),(R u106 Z1724 106)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1837,Z3385,(R u70 (R u65 Z62 65) 70)⟩,⟨Z468,(R u43 Z2232 43),Z3875,Z468⟩,⟨Z880,Z2487,Z4003,Z880⟩,⟨Z1372,(R (R Z2856 u117 117) u120 120),Z1372,Z1372⟩⟩,⟨⟨(R u6 Z256 6),(R u70 Z1946 70),Z3578,(R u6 Z256 6)⟩,⟨Z556,Z2303,Z3910,Z556⟩,⟨(R (R (R u20 Z976 20) u24 24) u52 52),(R Z2589 u122 122),(R Z4051 u26 26),(R (R (R u20 Z976 20) u24 24) u52 52)⟩,⟨(R (R (R Z1529 u93 93) u96 96) u126 126),(R (R u121 Z2945 121) u122 122),(R (R (R Z1529 u93 93) u96 96) u126 126),(R (R (R Z1529 u93 93) u96 96) u126 126)⟩⟩,⟨⟨(R u71 Z301 71),(R u56 Z2019 56),Z3719,(R u71 Z301 71)⟩,⟨(R u70 Z667 70),(R u62 Z2337 62),(R Z3947 u26 26),(R u70 Z667 70)⟩,⟨(R u71 Z1153 71),Z2641,(R Z4106 u50 50),(R u71 Z1153 71)⟩,⟨(R (R u32 (R (R Z1609 u24 24) u30 30) 32) u64 64),(R Z3099 u122 122),(R (R u32 (R (R Z1609 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1609 u24 24) u30 30) 32) u64 64)⟩⟩,⟨⟨(R u65 Z396 65),(R u106 Z2161 106),Z3791,(R u65 Z396 65)⟩,⟨(R u32 Z749 32),Z2422,Z3977,(R u32 Z749 32)⟩,⟨(R Z1319 u122 122),(R (R (R u53 (R (R Z2725 u37 37) u49 49) 53) u54 54) u61 61),(R Z4155 u60 60),(R Z1319 u122 122)⟩,⟨(R u106 Z1736 106),Z3257,(R u106 Z1736 106),(R u106 Z1736 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1778,Z3296,(R u65 Z23 65)⟩,⟨(R u65 Z411 65),(R (R u106 Z2169 106) u122 122),Z3826,(R u65 Z411 65)⟩,⟨(R u65 Z821 65),Z2435,(R Z3984 u26 26),(R u65 Z821 65)⟩,⟨(R (R Z1345 u25 25) u59 59),(R u56 (R u53 Z2807 53) 56),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1849,Z3439,(R u7 (R u1 Z99 1) 7)⟩,⟨Z512,(R u106 Z2263 106),Z3880,Z512⟩,⟨Z898,(R u121 Z2529 121),Z4014,Z898⟩,⟨(R u32 Z1381 32),(R (R u56 (R (R (R Z2885 u24 24) u52 52) u54 54) 56) u64 64),(R u32 Z1381 32),(R u32 Z1381 32)⟩⟩,⟨⟨(R u70 Z273 70),(R u71 Z1988 71),Z3615,(R u70 Z273 70)⟩,⟨Z577,Z2316,(R Z3925 u50 50),Z577⟩,⟨Z1057,(R (R (R Z2615 u49 49) u52 52) u59 59),(R (R Z4060 u26 26) u60 60),Z1057⟩,⟨(R u32 (R u29 Z1537 29) 32),(R u121 Z3038 121),(R u32 (R u29 Z1537 29) 32),(R u32 (R u29 Z1537 29) 32)⟩⟩,⟨⟨(R u71 Z311 71),(R Z2061 u120 120),Z3735,(R u71 Z311 71)⟩,⟨(R u70 Z676 70),(R u106 Z2366 106),Z3956,(R u70 Z676 70)⟩,⟨(R u121 Z1251 121),Z2646,(R Z4133 u50 50),(R u121 Z1251 121)⟩,⟨(R u65 Z1676 65),(R u121 Z3143 121),(R u65 Z1676 65),(R u65 Z1676 65)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1799,Z3320,(R u65 Z31 65)⟩,⟨Z450,(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3830,Z450⟩,⟨(R u65 Z832 65),(R Z2461 u64 64),Z3992,(R u65 Z832 65)⟩,⟨Z1353,(R u56 Z2811 56),Z1353,Z1353⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1883,Z3512,(R u71 (R u65 Z125 65) 71)⟩,⟨Z533,Z2268,Z3884,Z533⟩,⟨Z937,Z2571,Z4023,Z937⟩,⟨Z1405,(R u121 Z2938 121),Z1405,Z1405⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1999 71),Z3620,(R u70 Z278 70)⟩,⟨(R u29 Z596 29),Z2324,(R Z3933 u60 60),(R u29 Z596 29)⟩,⟨(R u70 Z1102 70),(R (R Z2620 u49 49) u59 59),Z4069,(R u70 Z1102 70)⟩,⟨Z1578,Z3086,Z1578,Z1578⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 (R u106 Z2100 106) 121),Z3760,(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z717 71),(R u43 Z2383 43),Z3964,(R u71 Z717 71)⟩,⟨(R Z1263 u93 93),Z2687,(R Z4140 u50 50),(R Z1263 u93 93)⟩,⟨Z1687,(R (R (R Z3233 u59 59) u61 61) u64 64),Z1687,Z1687⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1825 u52 52),Z3341,(R u6 (R u1 Z36 1) 6)⟩,⟨(R u106 Z460 106),Z2223,Z3861,(R u106 Z460 106)⟩,⟨Z845,Z2483,Z4000,Z845⟩,⟨Z1369,(R (R Z2853 u117 117) u120 120),Z1369,Z1369⟩⟩,⟨⟨(R Z188 u84 84),(R u70 Z1940 70),Z3572,(R Z188 u84 84)⟩,⟨Z552,(R (R Z2299 u41 41) u61 61),(R Z3907 u26 26),Z552⟩,⟨(R Z947 u84 84),Z2583,(R Z4029 u60 60),(R Z947 u84 84)⟩,⟨(R u29 Z1442 29),(R u121 Z2942 121),(R u29 Z1442 29),(R u29 Z1442 29)⟩⟩,⟨⟨(R u7 Z286 7),(R u71 Z2004 71),Z3658,(R u7 Z286 7)⟩,⟨(R (R Z627 u69 69) u93 93),Z2328,Z3942,(R (R Z627 u69 69) u93 93)⟩,⟨(R u71 Z1144 71),Z2627,Z4076,(R u71 Z1144 71)⟩,⟨(R (R Z1583 u93 93) u96 96),Z3096,(R (R Z1583 u93 93) u96 96),(R (R Z1583 u93 93) u96 96)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u106 Z2154 106),Z3784,(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z727 71),Z2410,Z3968,(R u71 Z727 71)⟩,⟨Z1309,(R (R Z2698 u84 84) u120 120),(R Z4147 u50 50),Z1309⟩,⟨(R u106 Z1727 106),Z3246,(R u106 Z1727 106),(R u106 Z1727 106)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1839,Z3432,(R u70 (R u65 Z66 65) 70)⟩,⟨Z474,Z2241,Z3876,Z474⟩,⟨Z889,(R u121 Z2516 121),Z4004,Z889⟩,⟨Z1373,(R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64),Z1373,Z1373⟩⟩,⟨⟨(R u6 Z257 6),(R u70 Z1947 70),Z3589,(R u6 Z257 6)⟩,⟨Z565,Z2304,Z3916,Z565⟩,⟨(R (R (R u20 Z977 20) u24 24) u52 52),(R Z2591 u122 122),(R Z4054 u26 26),(R (R (R u20 Z977 20) u24 24) u52 52)⟩,⟨(R (R (R Z1530 u93 93) u96 96) u126 126),(R u121 Z3026 121),(R (R (R Z1530 u93 93) u96 96) u126 126),(R (R (R Z1530 u93 93) u96 96) u126 126)⟩⟩,⟨⟨(R u71 Z303 71),(R u56 Z2023 56),Z3721,(R u71 Z303 71)⟩,⟨(R u70 Z668 70),(R u62 Z2339 62),(R Z3948 u26 26),(R u70 Z668 70)⟩,⟨(R u71 Z1155 71),Z2642,Z4107,(R u71 Z1155 71)⟩,⟨(R (R u32 (R Z1610 u30 30) 32) u64 64),(R Z3100 u122 122),(R (R u32 (R Z1610 u30 30) 32) u64 64),(R (R u32 (R Z1610 u30 30) 32) u64 64)⟩⟩,⟨⟨(R u65 Z399 65),(R (R u106 Z2164 106) u122 122),Z3803,(R u65 Z399 65)⟩,⟨(R u32 Z755 32),Z2424,Z3978,(R u32 Z755 32)⟩,⟨(R Z1320 u122 122),(R (R (R Z2800 u117 117) u120 120) u126 126),Z4157,(R Z1320 u122 122)⟩,⟨Z1742,Z3258,Z1742,Z1742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1794 u107 107),(R (R (R Z3312 u96 96) u120 120) u126 126),(R u65 Z25 65)⟩,⟨(R u65 Z412 65),(R u43 Z2177 43),Z3827,(R u65 Z412 65)⟩,⟨(R u65 Z826 65),(R Z2456 u64 64),Z3985,(R u65 Z826 65)⟩,⟨(R (R Z1346 u25 25) u59 59),(R u56 (R u53 Z2808 53) 56),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1850,Z3501,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z522 u107 107),(R u106 Z2264 106),Z3881,(R Z522 u107 107)⟩,⟨(R u20 Z907 20),(R Z2537 u117 117),(R Z4016 u26 26),(R u20 Z907 20)⟩,⟨(R u20 Z1383 20),(R u121 Z2935 121),(R u20 Z1383 20),(R u20 Z1383 20)⟩⟩,⟨⟨(R u70 Z274 70),(R u71 Z1991 71),Z3616,(R u70 Z274 70)⟩,⟨Z579,Z2318,(R Z3926 u50 50),Z579⟩,⟨(R (R (R Z1079 u24 24) u30 30) u54 54),(R (R (R Z2616 u49 49) u52 52) u59 59),(R Z4062 u26 26),(R (R (R Z1079 u24 24) u30 30) u54 54)⟩,⟨(R u32 (R u29 Z1538 29) 32),(R u121 Z3040 121),(R u32 (R u29 Z1538 29) 32),(R u32 (R u29 Z1538 29) 32)⟩⟩,⟨⟨(R u71 Z312 71),(R Z2063 u120 120),Z3739,(R u71 Z312 71)⟩,⟨(R u70 Z677 70),(R u106 Z2368 106),Z3961,(R u70 Z677 70)⟩,⟨(R u121 Z1252 121),Z2675,Z4134,(R u121 Z1252 121)⟩,⟨(R u65 Z1679 65),(R (R u62 (R (R (R Z3182 u30 30) u54 54) u61 61) 62) u64 64),(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1822 u52 52),Z3335,(R u65 Z32 65)⟩,⟨(R u106 Z451 106),(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3831,(R u106 Z451 106)⟩,⟨(R u65 Z834 65),Z2464,Z3997,(R u65 Z834 65)⟩,⟨Z1354,(R u53 Z2817 53),Z1354,Z1354⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1889,Z3514,(R u71 (R u65 Z126 65) 71)⟩,⟨Z537,Z2269,Z3886,Z537⟩,⟨Z939,Z2573,Z4024,Z939⟩,⟨Z1411,(R u121 Z2939 121),Z1411,Z1411⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z2000 71),Z3652,(R u70 Z279 70)⟩,⟨Z610,Z2325,(R Z3934 u60 60),Z610⟩,⟨(R u70 Z1103 70),Z2621,(R Z4070 u50 50),(R u70 Z1103 70)⟩,⟨Z1579,Z3087,Z1579,Z1579⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z2107 121),Z3761,(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z721 71),(R u43 Z2388 43),(R Z3965 u50 50),(R u71 Z721 71)⟩,⟨Z1297,(R Z2694 u120 120),Z4141,Z1297⟩,⟨Z1693,(R (R (R Z3234 u59 59) u61 61) u64 64),Z1693,Z1693⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1828,Z3373,(R u6 (R u1 Z40 1) 6)⟩,⟨(R u106 Z463 106),(R u43 Z2228 43),Z3873,(R u106 Z463 106)⟩,⟨(R u20 Z846 20),Z2485,(R Z4001 u50 50),(R u20 Z846 20)⟩,⟨Z1370,(R (R Z2854 u117 117) u120 120),Z1370,Z1370⟩⟩,⟨⟨(R Z190 u84 84),(R u70 Z1941 70),Z3575,(R Z190 u84 84)⟩,⟨Z553,(R (R (R Z2301 u37 37) u41 41) u61 61),(R Z3908 u26 26),Z553⟩,⟨(R (R (R u20 Z974 20) u24 24) u52 52),Z2586,Z4031,(R (R (R u20 Z974 20) u24 24) u52 52)⟩,⟨(R (R (R u29 (R Z1450 u25 25) 29) u30 30) u61 61),(R u121 Z2943 121),(R (R (R u29 (R Z1450 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1450 u25 25) 29) u30 30) u61 61)⟩⟩,⟨⟨(R u7 Z287 7),Z2005,Z3660,(R u7 Z287 7)⟩,⟨(R u70 Z661 70),Z2329,Z3943,(R u70 Z661 70)⟩,⟨(R u71 Z1150 71),Z2630,Z4104,(R u71 Z1150 71)⟩,⟨(R (R Z1584 u93 93) u96 96),Z3097,(R (R Z1584 u93 93) u96 96),(R (R Z1584 u93 93) u96 96)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u106 Z2156 106),Z3787,(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z730 71),Z2411,(R Z3973 u60 60),(R u71 Z730 71)⟩,⟨(R Z1317 u122 122),(R (R Z2699 u84 84) u120 120),(R (R Z4150 u50 50) u60 60),(R Z1317 u122 122)⟩,⟨(R u106 Z1730 106),Z3247,(R u106 Z1730 106),(R u106 Z1730 106)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1841,Z3434,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u43 Z484 43),(R u106 Z2260 106),Z3877,(R u43 Z484 43)⟩,⟨(R Z892 u84 84),(R u121 Z2522 121),(R Z4009 u60 60),(R Z892 u84 84)⟩,⟨Z1374,(R (R u56 (R (R (R Z2881 u24 24) u52 52) u54 54) 56) u64 64),Z1374,Z1374⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u70 Z1949 70),Z3591,(R u6 (R Z264 u5 5) 6)⟩,⟨Z567,Z2305,Z3922,Z567⟩,⟨(R u53 (R u29 Z1013 29) 53),(R Z2592 u122 122),(R Z4055 u26 26),(R u53 (R u29 Z1013 29) 53)⟩,⟨(R (R (R Z1531 u93 93) u96 96) u126 126),(R u121 Z3027 121),(R (R (R Z1531 u93 93) u96 96) u126 126),(R (R (R Z1531 u93 93) u96 96) u126 126)⟩⟩,⟨⟨(R u71 Z308 71),(R u56 Z2025 56),Z3722,(R u71 Z308 71)⟩,⟨(R u70 Z670 70),(R u106 Z2356 106),Z3949,(R u70 Z670 70)⟩,⟨(R u71 Z1156 71),Z2643,(R Z4110 u60 60),(R u71 Z1156 71)⟩,⟨(R (R u32 (R (R Z1613 u24 24) u30 30) 32) u64 64),(R Z3101 u122 122),(R (R u32 (R (R Z1613 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1613 u24 24) u30 30) 32) u64 64)⟩⟩,⟨⟨(R u65 Z402 65),(R (R u106 Z2166 106) u122 122),Z3805,(R u65 Z402 65)⟩,⟨(R u32 Z758 32),(R Z2430 u107 107),Z3979,(R u32 Z758 32)⟩,⟨(R Z1321 u122 122),(R (R (R Z2801 u117 117) u120 120) u126 126),(R Z4166 u60 60),(R Z1321 u122 122)⟩,⟨Z1746,Z3259,Z1746,Z1746⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
