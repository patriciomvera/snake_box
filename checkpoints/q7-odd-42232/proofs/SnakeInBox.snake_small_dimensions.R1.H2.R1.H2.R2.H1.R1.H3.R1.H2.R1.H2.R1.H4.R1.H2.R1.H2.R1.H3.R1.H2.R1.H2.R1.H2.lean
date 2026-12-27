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
private def s2478963 : Store4 := (node (node (node (node (node (lf 155653) (lf 12685058221) (lf 9224444023324234498250) (lf 3441023)) (node (lf 270353) (lf 48933703852103) (lf 2023603) (lf 109961363914776)) (node (lf 2080595991) (lf 22817570836) (lf 3350935) (lf 2080595991)) (node (lf 11611234469) (lf 106993846205060452603936802) (lf 3490121) (lf 11611234469))) (node (node (lf 303109) (lf 12819308705) (lf 892973) (lf 15301910628)) (node (lf 1946329107) (lf 12175328513094859710530) (lf 16577781975) (lf 126457259802696)) (node (lf 1319069) (lf 5973401673) (lf 3260687) (lf 1319069)) (node (lf 12819226795) (lf 8707908163813707907236) (lf 3359067) (lf 12819226795))) (node (node (lf 4899151881) (lf 1613893) (lf 69826438291535) (lf 13422878792)) (node (lf 5838675991) (lf 15906480325) (lf 17114816747) (lf 16644915306)) (node (lf 55528894341157) (lf 23220273178) (lf 3408169) (lf 55528894341157)) (node (lf 9002857885867424759972) (lf 9076870068535266394278) (lf 3424615) (lf 9002857885867424759972))) (node (node (lf 918828892453732484) (lf 47834058006599) (lf 8657707057) (lf 12080783412)) (node (lf 7969822190145161560200) (lf 16040845519) (lf 9445881521099197104318) (lf 7969822190145161560200)) (node (lf 10920940892388130586632) (lf 1153043565163249872) (lf 3424567) (lf 10920940892388130586632)) (node (lf 136901614280857) (lf 136904835916005) (lf 3473779) (lf 136901614280857)))) (node (node (node (lf 1335429) (lf 516143) (lf 9224435015574619766954) (lf 1106053)) (node (lf 1319057) (lf 99135754527527676485877768) (lf 1859795) (lf 128653061865496)) (node (lf 6375858207) (lf 1540282755513507862) (lf 3514795) (lf 6375858207)) (node (lf 15906250925) (lf 15772475619) (lf 3375445) (lf 15906250925))) (node (node (lf 1351813) (lf 17248526497) (lf 130307430383788) (lf 15704563818)) (node (lf 3557007381) (lf 1679437) (lf 136905775325369) (lf 125358687682646)) (node (lf 11208532131) (lf 14564384969) (lf 3391763) (lf 11208532131)) (node (lf 16040583343) (lf 1892455) (lf 3539291) (lf 16040583343))) (node (node (lf 237585) (lf 5167980613) (lf 140203773485263) (lf 15301927012)) (node (lf 118208171548823) (lf 5302214727) (lf 25502253116) (lf 118208171548823)) (node (lf 1026919682161262724) (lf 8523604055) (lf 3522857) (lf 1026919682161262724)) (node (lf 9002857885867424645268) (lf 9076870067985174806694) (lf 3441003) (lf 9002857885867424645268))) (node (node (lf 9961593105864873607174) (lf 56630687948871) (lf 13577380159482921353264) (lf 14362484822)) (node (lf 10470252690) (lf 12396576851988690042896) (lf 1056895) (lf 10470252690)) (node (lf 7181017131) (lf 1153043564894748832) (lf 3359035) (lf 7181017131)) (node (lf 172627486801962) (lf 128108541542600) (lf 3449251) (lf 172627486801962)))) (node (node (node (lf 1597575) (lf 8523341855) (lf 893035) (lf 10201636888)) (node (lf 1543675923) (lf 7969930299079227113608) (lf 16712114405) (lf 117659824472116)) (node (lf 14966579351) (lf 122609976533143) (lf 3178765) (lf 14966579351)) (node (lf 4228259887) (lf 13134568226422340206660) (lf 3490133) (lf 4228259887))) (node (node (lf 188423) (lf 1153025970829394080) (lf 7449960527) (lf 17046741118)) (node (lf 99516339658901) (lf 12249124497688531386436) (lf 141303956054201) (lf 139652339056726)) (node (lf 8338730055520019054755) (lf 119311441666201) (lf 3408153) (lf 8338730055520019054755)) (node (lf 97318457409680) (lf 13208364209916567371814) (lf 3375461) (lf 97318457409680))) (node (node (lf 1286289) (lf 125907571876035) (lf 1144045712696983758) (lf 15704580202)) (node (lf 13745439023113) (lf 14027448519) (lf 1720445434923434046) (lf 13745439023113)) (node (lf 843815) (lf 14967038159) (lf 3375413) (lf 843815)) (node (lf 170428463366166) (lf 7047274597) (lf 3408241) (lf 170428463366166))) (node (node (lf 1433735) (lf 127007486189767) (lf 2023669) (lf 15436226662)) (node (lf 10805813397) (lf 941365585509941392) (lf 2105593) (lf 10805813397)) (node (lf 129204361715875) (lf 7181475939) (lf 3547567) (lf 129204361715875)) (node (lf 1548349) (lf 61030076801067) (lf 3391869) (lf 1548349)))) (node (node (node (lf 873787397950718084) (lf 17114325151) (lf 7315742765) (lf 13422862408)) (node (lf 10134659219) (lf 1663051) (lf 16712130791) (lf 16644472884)) (node (lf 1297054836638056464) (lf 9076770979996205891734) (lf 3326221) (lf 1297054836638056464)) (node (lf 91277957943850287122169894) (lf 130307766132901) (lf 3424599) (lf 91277957943850287122169894))) (node (node (lf 1237127) (lf 13356277955) (lf 7449927727) (lf 10201653272)) (node (lf 1677910035) (lf 14027432133) (lf 9445854497302812229816) (lf 139653278580836)) (node (lf 55528894275619) (lf 16711884953) (lf 3522847) (lf 55528894275619)) (node (lf 1387141674337476644) (lf 128108608643271) (lf 3506533) (lf 1387141674337476644))) (node (node (lf 1679493) (lf 1026932878448541828) (lf 7449976937) (lf 17046757502)) (node (lf 6789122479188201341064) (lf 14966972619) (lf 140204578824415) (lf 6789122479188201341064)) (node (lf 95668720124038) (lf 17114587295) (lf 3506485) (lf 95668720124038)) (node (lf 466969) (lf 7047258185) (lf 3506545) (lf 466969))) (node (node (lf 1695919) (lf 7896134315035445444742) (lf 2007219) (lf 2031761)) (node (lf 14832607389) (lf 22817734724) (lf 3219847) (lf 14832607389)) (node (lf 3288703013) (lf 6913024067) (lf 3342663) (lf 3288703013)) (node (lf 499757) (lf 13355938164705535279146) (lf 3506557) (lf 499757))))) (node (node (node (node (lf 548883) (lf 12685058205) (lf 9224444023324234498218) (lf 3473791)) (node (lf 401425) (lf 99135754527527676485877828) (lf 2056419) (lf 117657945423896)) (node (lf 4228112411) (lf 1761367) (lf 3416479) (lf 4228112411)) (node (lf 15906218155) (lf 15504023779) (lf 3195211) (lf 15906218155))) (node (node (lf 565253) (lf 17248542905) (lf 130307900350669) (lf 15435874309)) (node (lf 3556941843) (lf 129206375243971) (lf 141303956300009) (lf 128656283091016)) (node (lf 1319065) (lf 5973401625) (lf 3293455) (lf 1319065)) (node (lf 16040452267) (lf 9003056068993060733092) (lf 3391835) (lf 16040452267))) (node (node (lf 79791760533807327459983364) (lf 4899512387) (lf 140203773485287) (lf 14362001415)) (node (lf 5838659603) (lf 15906611405) (lf 25502417004) (lf 139653681234026)) (node (lf 125906229436579) (lf 14832730268) (lf 3424553) (lf 125906229436579)) (node (lf 9002857885867424759956) (lf 8781695141208057757862) (lf 3457383) (lf 9002857885867424759956))) (node (node (lf 253969) (lf 56630151028807) (lf 13577380159482921549904) (lf 13422362641)) (node (lf 237595) (lf 1712209) (lf 9445881518900173848766) (lf 237595)) (node (lf 10920940896786177097736) (lf 999920078052524192) (lf 3473719) (lf 10920940896786177097736)) (node (lf 16711622809) (lf 128108608659657) (lf 3506547) (lf 16711622809)))) (node (node (node (lf 1597573) (lf 516127) (lf 9224444022773874507946) (lf 1187845)) (node (lf 1450129) (lf 99135754527527676485861384) (lf 1859763) (lf 16644243480)) (node (lf 86441664369572614550798358) (lf 1540279456911376406) (lf 3547567) (lf 86441664369572614550798358)) (node (lf 15906218149) (lf 15504007363) (lf 3391829) (lf 15906218149))) (node (node (lf 1613957) (lf 855787295642878112) (lf 1957999) (lf 2031621)) (node (lf 83417800140907063963435012) (lf 5167996997) (lf 136905641238713) (lf 126458199326806)) (node (lf 11476967587) (lf 16711885015) (lf 3490067) (lf 11476967587)) (node (lf 401455) (lf 61029942616163) (lf 3318163) (lf 401455))) (node (node (lf 368657) (lf 6778593349) (lf 140203773485231) (lf 15435874311)) (node (lf 711652314142883974) (lf 6375989319) (lf 2089087) (lf 711652314142883974)) (node (lf 1368103) (lf 6376054815) (lf 3195179) (lf 1368103)) (node (lf 170428463513638) (lf 1908841) (lf 3457387) (lf 170428463513638))) (node (node (lf 1302673) (lf 98530627489893313900199942) (lf 13577380159482652917808) (lf 15301640209)) (node (lf 1946378261) (lf 114912858317001) (lf 17249067257) (lf 1946378261)) (node (lf 7181033515) (lf 1153042465383121056) (lf 3391803) (lf 7181033515)) (node (lf 172627486801946) (lf 136355080093896) (lf 3187075) (lf 172627486801946)))) (node (node (node (lf 1335443) (lf 8523341871) (lf 7315742797) (lf 12080021509)) (node (lf 1812111379) (lf 8560226109437932765320) (lf 16712114357) (lf 125356405981236)) (node (lf 14966841503) (lf 9076798002144061571270) (lf 3195149) (lf 14966841503)) (node (lf 4228243499) (lf 13134568226422340206628) (lf 3539285) (lf 4228243499))) (node (node (lf 319495) (lf 1153025970560958624) (lf 7449960495) (lf 1187847)) (node (lf 702645114753925252) (lf 13758980293) (lf 136904835801273) (lf 126459138850916)) (node (lf 1351717) (lf 136903762043033) (lf 3424537) (lf 1351717)) (node (lf 12148170915) (lf 13208337187768711561254) (lf 3391845) (lf 12148170915))) (node (node (lf 1679505) (lf 125907840311491) (lf 1144045712696983726) (lf 2031623)) (node (lf 84628054252196339615170568) (lf 14966989007) (lf 1720445434923302974) (lf 84628054252196339615170568)) (node (lf 6912532515) (lf 17114587351) (lf 3391797) (lf 6912532515)) (node (lf 1515577) (lf 7047274569) (lf 3441009) (lf 1515577))) (node (node (lf 1695879) (lf 127008023060679) (lf 2056437) (lf 15704342545)) (node (lf 12684894365) (lf 14430134467) (lf 3162371) (lf 12684894365)) (node (lf 95669055742114) (lf 6778806339) (lf 3342661) (lf 95669055742114)) (node (lf 4094074925) (lf 58830516477995) (lf 3416479) (lf 4094074925)))) (node (node (node (lf 1089541) (lf 139650795946142) (lf 893029) (lf 14362001413)) (node (lf 12013723795) (lf 7181279307) (lf 16712130775) (lf 139650057355316)) (node (lf 10805829785) (lf 9076798002144061472918) (lf 3162383) (lf 10805829785)) (node (lf 12819243183) (lf 130307497435301) (lf 3473751) (lf 12819243183))) (node (node (lf 1368199) (lf 13624713411) (lf 8523735119) (lf 12080021511)) (node (lf 47830433718291) (lf 14832771277) (lf 9187586568371679461560) (lf 128658296356966)) (node (lf 3557138469) (lf 136903761928345) (lf 3211553) (lf 3557138469)) (node (lf 1387141674337476628) (lf 131407277777095) (lf 3539301) (lf 1387141674337476628))) (node (node (lf 1417373) (lf 1630279) (lf 8657952873) (lf 10200743953)) (node (lf 7969822190145161576596) (lf 16040714443) (lf 9445881521099734106334) (lf 7969822190145161576596)) (node (lf 1035923583015338118) (lf 140202699579599) (lf 3522869) (lf 1035923583015338118)) (node (lf 3825639449) (lf 860261) (lf 3359091) (lf 3825639449))) (node (node (lf 927837191354318982) (lf 8486430125394151096454) (lf 2056439) (lf 17046683665)) (node (lf 1302559) (lf 186922882859028) (lf 3227907) (lf 1302559)) (node (lf 4094009381) (lf 6913024035) (lf 3375433) (lf 4094009381)) (node (lf 499741) (lf 13355929156955920744490) (lf 3359103) (lf 499741))))) (node (node (node (node (lf 9518817198302440767492) (lf 103915929829532) (lf 8781713157805590528170) (lf 1105925)) (node (lf 663569) (lf 99135754491495030974873608) (lf 2056403) (lf 125354526933016)) (node (lf 6375596059) (lf 48934106488855) (lf 3449251) (lf 6375596059)) (node (lf 11879686309) (lf 15772459235) (lf 3375437) (lf 11879686309))) (node (node (lf 1122437) (lf 12685090977) (lf 130307900350637) (lf 15436128358)) (node (lf 1946361877) (lf 113263389532354) (lf 136905775456473) (lf 16644636744)) (node (lf 2885984291) (lf 48934106505241) (lf 3326223) (lf 2885984291)) (node (lf 12819226791) (lf 9003074083391570215076) (lf 3440987) (lf 12819226791))) (node (node (lf 684626317392527492) (lf 55530505150531) (lf 131407411994831) (lf 14362402902)) (node (lf 5838725143) (lf 6376005711) (lf 208915800096828) (lf 17047683198)) (node (lf 125906229502117) (lf 1826911) (lf 3457321) (lf 125906229502117)) (node (lf 9002839869819446395028) (lf 9076843046387410583718) (lf 3539303) (lf 9002839869819446395028))) (node (node (lf 385041) (lf 56630687899719) (lf 13577380159482921549872) (lf 13422960712)) (node (lf 253979) (lf 5436465225) (lf 9408965512754617893054) (lf 253979)) (node (lf 10920940896786848202760) (lf 1153043565163249824) (lf 3506487) (lf 10920940896786848202760)) (node (lf 4228358171) (lf 136904835915977) (lf 3539315) (lf 4228358171)))) (node (node (node (lf 1204359) (lf 1040447) (lf 1941613) (lf 1089553)) (node (lf 1712273) (lf 119310502125765) (lf 1728691) (lf 139648178307096)) (node (lf 12819112095) (lf 1540282755446259734) (lf 3383707) (lf 12819112095)) (node (lf 15906349229) (lf 15504007331) (lf 3424597) (lf 15906349229))) (node (node (lf 1105927) (lf 1153025970829459632) (lf 7449960551) (lf 2031749)) (node (lf 99516071190675) (lf 5436448837) (lf 141303956185305) (lf 128657222615126)) (node (lf 11476983971) (lf 14564384921) (lf 3277077) (lf 11476983971)) (node (lf 401453) (lf 56631493189671) (lf 3514795) (lf 401453))) (node (node (lf 630801) (lf 6778626117) (lf 140203773452495) (lf 15436144742)) (node (lf 963853893275631750) (lf 7449862223) (lf 69826438225983) (lf 963853893275631750)) (node (lf 319523) (lf 8523604047) (lf 3309867) (lf 319523)) (node (lf 170428463513622) (lf 7047274597) (lf 3285391) (lf 170428463513622))) (node (node (lf 1433745) (lf 98531217785703672605851654) (lf 13577380158383141290032) (lf 15302008932)) (node (lf 2214830101) (lf 14027448521) (lf 17249067257) (lf 2214830101)) (node (lf 7181000739) (lf 1859683) (lf 3522875) (lf 7181000739)) (node (lf 172627352436762) (lf 1925227) (lf 3219847) (lf 172627352436762)))) (node (node (node (lf 1597587) (lf 8523341855) (lf 7315742765) (lf 12080685108)) (node (lf 1812127763) (lf 8560262138234951729288) (lf 16443547829) (lf 126455917625396)) (node (lf 8191210140627843104918) (lf 8191327264458147414166) (lf 3244301) (lf 8191210140627843104918)) (node (lf 4228243495) (lf 13134550210374361710628) (lf 3359063) (lf 4228243495))) (node (node (lf 581639) (lf 1153024871049330848) (lf 8523735143) (lf 1105937)) (node (lf 810733704834072708) (lf 14832738507) (lf 9445854497302812360920) (lf 128658162139236)) (node (lf 3557072931) (lf 16711885001) (lf 3490073) (lf 3557072931)) (node (lf 12148170899) (lf 13208364209916567142438) (lf 3424613) (lf 12148170899))) (node (node (lf 1286277) (lf 125907840344261) (lf 1076488969238724782) (lf 2031751)) (node (lf 84628054252200188107210760) (lf 16040730831) (lf 1720444884026638398) (lf 84628054252200188107210760)) (node (lf 6912598055) (lf 14967038111) (lf 3424565) (lf 6912598055)) (node (lf 466997) (lf 860263) (lf 3457393) (lf 466997))) (node (node (lf 1433759) (lf 127008023044291) (lf 2007267) (lf 15704662122)) (node (lf 14832378013) (lf 14430134419) (lf 3187075) (lf 14832378013)) (node (lf 1417261) (lf 6778806307) (lf 3211591) (lf 1417261)) (node (lf 4094074909) (lf 13355938164705535475786) (lf 3441021) (lf 4094074909)))) (node (node (node (lf 73733) (lf 12819341497) (lf 7315693613) (lf 14362386518)) (node (lf 1220629) (lf 7181295691) (lf 17114783975) (lf 117661166649416)) (node (lf 1319071) (lf 9076798001593970114710) (lf 3211535) (lf 1319071)) (node (lf 16040468655) (lf 9003074085041039229124) (lf 3490135) (lf 16040468655))) (node (node (lf 1630343) (lf 13624729795) (lf 8523735087) (lf 12080701492)) (node (lf 2080579607) (lf 15906513101) (lf 9445854497302006923448) (lf 16644882534)) (node (lf 6778363941) (lf 23220437066) (lf 3277089) (lf 6778363941)) (node (lf 1387139475112755220) (lf 131407277777063) (lf 3359079) (lf 1387139475112755220))) (node (node (lf 1679517) (lf 47833655337027) (lf 8657952849) (lf 10201735192)) (node (lf 7969822186296669536392) (lf 14966972615) (lf 9445881521099734106302) (lf 7969822186296669536392)) (node (lf 3288653861) (lf 140202699579551) (lf 3359031) (lf 3288653861)) (node (lf 12416622745) (lf 7047258185) (lf 3391859) (lf 12416622745))) (node (node (lf 1187857) (lf 1646665) (lf 2023651) (lf 17046839422)) (node (lf 2214846487) (lf 22817734676) (lf 3293443) (lf 2214846487)) (node (lf 7315234853) (lf 7181459523) (lf 3408201) (lf 7315234853)) (node (lf 4094074925) (lf 131407546245323) (lf 3383707) (lf 4094074925))))) (node (node (node (node (lf 1204357) (lf 1564735) (lf 9224444023324234301610) (lf 1089543)) (node (lf 1187977) (lf 99135754527523827993837576) (lf 2056371) (lf 126454038577176)) (node (lf 6375596055) (lf 1540282755513507910) (lf 3482023) (lf 6375596055)) (node (lf 12685025453) (lf 15369789603) (lf 3178833) (lf 12685025453))) (node (node (lf 1220741) (lf 17248526521) (lf 130307833036972) (lf 15704342533)) (node (lf 3556974613) (lf 1053955576194228418) (lf 136905775456441) (lf 139651399532616)) (node (lf 6644080675) (lf 5973286937) (lf 3358995) (lf 6644080675)) (node (lf 16040452263) (lf 9003074085041038983332) (lf 3490139) (lf 16040452263))) (node (node (lf 900799099506311300) (lf 6778560579) (lf 131407411994799) (lf 15301640199)) (node (lf 118207768879251) (lf 7449747535) (lf 25502416956) (lf 118207768879251)) (node (lf 810742502000967812) (lf 6376054863) (lf 3506473) (lf 810742502000967812)) (node (lf 9002857884217955877012) (lf 9076870068535266164902) (lf 3359083) (lf 9002857884217955877012))) (node (node (lf 647185) (lf 56630687883331) (lf 13577299093589848621104) (lf 14362001425)) (node (lf 221203) (lf 5436448841) (lf 2105473) (lf 221203)) (node (lf 10920940896786848186376) (lf 1153043565163184288) (lf 3522871) (lf 10920940896786848186376)) (node (lf 4093992987) (lf 136904835899593) (lf 3252619) (lf 4093992987)))) (node (node (node (lf 1335431) (lf 8523341871) (lf 7315742821) (lf 1187973)) (node (lf 1204243) (lf 128107132035209) (lf 9224480056518695862450) (lf 109963242962996)) (node (lf 12819095703) (lf 122609976631495) (lf 3178761) (lf 12819095703)) (node (lf 8707709976289488486564) (lf 1876069) (lf 3473749) (lf 8707709976289488486564))) (node (node (lf 73735) (lf 1153025970829459616) (lf 8523735147) (lf 17046683653)) (node (lf 99516339626131) (lf 7315497029) (lf 141303956185273) (lf 16644751446)) (node (lf 12013854883) (lf 136903762043081) (lf 3375385) (lf 12013854883)) (node (lf 11879702701) (lf 13208364209916567371846) (lf 3309923) (lf 11879702701))) (node (node (lf 9887797121271134814212) (lf 97926681079912863791333380) (lf 140203773452463) (lf 15704342535)) (node (lf 963857191810515078) (lf 14027448523) (lf 1720445434923434078) (lf 963857191810515078)) (node (lf 385063) (lf 8523603999) (lf 3440943) (lf 385063)) (node (lf 170428060712982) (lf 57731273498697) (lf 3375473) (lf 170428060712982))) (node (node (lf 1302663) (lf 127007083520195) (lf 3031138) (lf 15435874321)) (node (lf 4093878293) (lf 14027432137) (lf 2105599) (lf 4093878293)) (node (lf 10994736874783114616866) (lf 6913040483) (lf 3350935) (lf 10994736874783114616866)) (node (lf 172627486654490) (lf 61030076801099) (lf 3375485) (lf 172627486654490)))) (node (node (node (lf 1597603) (lf 17114325167) (lf 7315742821) (lf 13422362629)) (node (lf 1234000593027235859) (lf 8560262142083443769480) (lf 17114800375) (lf 128654940913716)) (node (lf 1318945) (lf 9076798002144061571222) (lf 3260685) (lf 1318945)) (node (lf 7449600047) (lf 13134568226422339960868) (lf 3408215) (lf 7449600047))) (node (node (lf 1122439) (lf 5033746499) (lf 7449927759) (lf 10200743943)) (node (lf 1237015) (lf 15906480331) (lf 9445854497302812360888) (lf 16644866148)) (node (lf 6778298403) (lf 14564270233) (lf 3522841) (lf 6778298403)) (node (lf 1482805) (lf 13208364209366475784230) (lf 3457381) (lf 1482805))) (node (node (lf 1417349) (lf 918844288368394372) (lf 1144045712696787118) (lf 17046683655)) (node (lf 84628054252200188107194376) (lf 13893198023) (lf 141304358985967) (lf 84628054252200188107194376)) (node (lf 127005338427555) (lf 17114587343) (lf 3473717) (lf 127005338427555)) (node (lf 3825639449) (lf 7047274569) (lf 3482023) (lf 3825639449))) (node (node (lf 1695903) (lf 127008023109831) (lf 2007251) (lf 2031633)) (node (lf 12684861589) (lf 117661905731730) (lf 3195139) (lf 12684861589)) (node (lf 3020251173) (lf 7181492323) (lf 3227975) (lf 3020251173)) (node (lf 499765) (lf 13355938164705535475754) (lf 3473789) (lf 499765)))) (node (node (node (lf 172037) (lf 17248542909) (lf 893005) (lf 15301640197)) (node (lf 1677893651) (lf 7181262915) (lf 17114783959) (lf 125357748158536)) (node (lf 10805813401) (lf 1777753) (lf 3244303) (lf 10805813401)) (node (lf 11745452199) (lf 9003074085041039229092) (lf 3539287) (lf 11745452199))) (node (node (lf 1122313) (lf 8338874188302428700867) (lf 69826438324327) (lf 13422362631)) (node (lf 47830836387863) (lf 14832738501) (lf 9445854496202495295672) (lf 139653412798566)) (node (lf 6778429477) (lf 23220437018) (lf 3375401) (lf 6778429477)) (node (lf 6936804533563976614036) (lf 9076870068535266394310) (lf 3408231) (lf 6936804533563976614036))) (node (node (lf 1679533) (lf 56629748359235) (lf 8657952817) (lf 12080021521)) (node (lf 7969822190145161576584) (lf 16040714439) (lf 9445881521099733975230) (lf 7969822190145161576584)) (node (lf 3825524773) (lf 1144036915261587614) (lf 3408183) (lf 3825524773)) (node (lf 16711622837) (lf 860233) (lf 3424627) (lf 16711622837))) (node (node (lf 139273) (lf 44535120453701) (lf 2023635) (lf 98966247473176)) (node (lf 4228128799) (lf 186922882859028) (lf 3326211) (lf 4228128799)) (node (lf 7315365933) (lf 7181459491) (lf 3424585) (lf 7315365933)) (node (lf 4094074909) (lf 131407546245291) (lf 3408255) (lf 4094074909))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1e35b83cd0d79 0x1a2282c5050be9 0x17b428e46c98a3a 0xc4a365c06909ee) (w 0x83426846cd84e6 0x1b462fe855c8d9f 0x13c27985eb0a21 0x13cc00246d3800a)) (q (w 0x1b5621683b089e7 0x13e602784f90a25 0x14342c445138a3a 0x1b5e0a881ca8a3b) (w 0x16da36cc0c10399 0x1b2c00246db8a0e 0x5560a981550d97 0x158c2e1c5d70b85))) (q (q (w 0x1b7e0d4807a8dbb 0x123a2e3c5fd0b8d 0xb7c03d46e18932 0xb7c36f46e3889e) (w 0xe7c16082568dbf 0xce425c46e58746 0xe4a373c49709d6 0x17f42de46e986de)) (q (w 0x6f41d985510dd7 0x6e2376c1d502a2 0x122418c46ef83ee 0x9cc1f2832f078a) (w 0x9a418346f18942 0x179c2bb46f3868e 0x16642f486008aef 0xc1c16683ae8deb)))) (q (q (q (w 0x14242c042cd84d2 0x1bde21d84d08b03 0x15a237cc3e10969 0xdbc1ca45698a1a) (w 0x1bee2fe85fa872b 0x162a37ec6db0aad 0x1bfe2be858b8be6 0x1644380c5ad0ab1)) (q (w 0x16dc2eb858e8e07 0x142628485908e0b 0x6f42adc50b0ab5 0x1c261a983168e0f) (w 0x12d2385c5030b7d 0x77c25b470d865e 0x1c4627884b48e1f 0x1c5624d87138656))) (q (q (w 0x15122f8c5f30be1 0x16b429a45458a0e 0x1c5e368853e8a6b 0x154a2d9c5f30b65) (w 0x77c25c45538be6 0xb1c26747198926 0x147628e85fa858f 0xefa0d2c1a500f5)) (q (w 0x113426d471b84e6 0x1c7e2d985408e3b 0x1c8621a836f075d 0x1552391c5050b19) (w 0x841ca47258a0a 0x17a42a143958046 0x142e28585488a87 0x1492220c441099d))))) (q (q (q (q (w 0xb1a280c0690a02 0x9941d742c5858a 0x188c1ca861e858f 0x149627884b8872b) (w 0x16622a4c5fd0b29 0x1bd418345998bd2 0xf9c1f283948e4f 0x1bec2f743958796)) (q (w 0x12e2395c4c30e53 0xf22396c49303c2 0x10341ce472f8296 0x1cce09180de8e63) (w 0x188439ac3830745 0x18641eb83dd0c4a 0x1cde1e580290056 0x1ce61ef83db0d3d))) (q (q (w 0x95a39dc32b0d51 0x86436f473d857e 0xf1239fc4db09be 0x26c065474182ae) (w 0x14342fd86ce8137 0x1b4a3a1c4c70bde 0x38c073829f0536 0x5a40b6833f067a)) (q (w 0x1d1e38282f88e8b 0xf643a4c24b0722 0xcd420b83710cca 0xc7c33a84910cda) (w 0x1d3605381ba8e97 0xc1a3a5c74b0cf1 0x13d4279474f84ca 0x13d6125839089e7)))) (q (q (q (w 0x13a3a8c0a705f9 0x144c03445118a22 0x13de2f684f68a27 0x1f404f80a50da5) (w 0x199203ec6330c16 0xdc4237460b866a 0x15742fe852e8c67 0x177431986748abb)) (q (w 0x1d4e21f83b08c67 0x1972282c5050b69 0xcac19c86690db2 0x19720afc20702be) (w 0x57c0e581d90672 0x2242568233040e 0x140c33c855f0116 0x125c10d415f8c66))) (q (q (w 0x1b403584b70466 0x57c278808b0112 0x1982035c74b0cf2 0x19e403581df027e) (w 0x1b61af836680d7 0x15420afc42f099d 0x92c17c421b8a92 0x141c2c7831f0a07)) (q (w 0x1ac20b83930b6e 0x1ae305867506e2 0x141e28685db08dd 0x86c0dd45b78b62) (w 0x14342ca83088437 0xc22286c5890182 0x1441a145958182 0x17cc2ee405180a6)))))) (q (q (q (q (q (w 0x16b42b240538b2e 0x17a42e045db8b3a 0x1582319c6010b83 0x72c30085618bd2) (w 0xec438585dc8e97 0xec2385c15108de 0x29c0de475582a2 0x5760ae84648eaf)) (q (w 0x1ba23acc3330e59 0xddc1d7475b827e 0x1ca4267475d885a 0x1ca639484c68ebf) (w 0x17ec3b0c5fd0b9d 0x1d8e37585ee8bf7 0x131a3b2c6330769 0x1044261476783ee))) (q (q (w 0x138423d84e28ed3 0x138e28f806889c3 0xbda28fc3710725 0x133a17bc013002e) (w 0x1c9e21a82650e4e 0x136a28fc40f0a3d 0x1c040dd476b893e 0x127c18945918b22)) (q (w 0x17562eb85d48e03 0xebc3b6c5c30b35 0x110c3b543af860e 0x159e2b885668edf) (w 0x130a2bfc5e90afd 0x1c8620d87210ec6 0x14ca3b8c4ed0971 0x17a42da45338bd2)))) (q (q (q (w 0x1dce22184da8b6b 0x16323bac49909d6 0x1c8c17c458d8bd2 0x106c12587778986) (w 0x1dee20b84c28ef3 0xc1a3bec5f50991 0xa9a029c46f00a6 0x1bf40dc42a78476)) (q (w 0x146e2f5851a8eff 0x17ae1b783710d75 0x1d6e09f877f0eb5 0x11bc1c886db0bc1) (w 0x6923c0c24b0eff 0x177423741a58076 0x1d261b787488bbb 0x1b943c1c02b0745))) (q (q (w 0x304192830a8dcb 0x1d8e3b183b08f0b 0x1e1e1b784350761 0x13143c4c5f10ba1) (w 0x16f63b085bc8f17 0xc5a18ac47f0629 0xe9a3b0c48508f6 0xec21d0c3a108ea)) (q (w 0x11920a9c15306f6 0x13dc00243a78bf6 0x1e2e3c5846289ef 0x137a3c6c349060d) (w 0x1a23c7c49f06a6 0x1284247451b8a36 0x15562f485548f23 0x172a38dc4a10e35))))) (q (q (q (q (w 0x17ec26845cb8bae 0xa9e15982a68baf 0x5220a3c029028d 0xac12c41498052) (w 0x56e01d815a84b3 0x33a12bc02b04ad 0xec0ac40cf8072 0x33601c80cc82b3)) (q (w 0x1b7a065c0390195 0xdc02246df807a 0x22e04581b0808b 0x2ca05ac0270169) (w 0x23417840b3804e 0x11e01b80468363 0x9e213dc03d04f5 0xe404d4279807a))) (q (q (w 0xbc6015873c8137 0x10a055c01f0155 0x214174401d803a 0x93e011824e8087) (w 0x9aa136c03504d9 0x20408c426b806a 0xba601e86e28233 0x1dd2371c38d0e81)) (q (w 0x13043b7473d8982 0x1dbe1e687868e83 0x55239fc03d0e7d 0xf3c3a441558066) (w 0x1dd61b887808e93 0x12390c3cd0e41 0x13f400244fb89f6 0x1627f800489fb)))) (q (q (q (w 0x13a27fc517009d 0x146402745158a2a 0x145e2908068809f 0x25a034c52300d1) (w 0x14ac04b45198a4e 0x25e29480968a43 0x662085c5390215 0x161415841998a9e)) (q (w 0xe062d783808563 0x11ba291c5e108dd 0x178c23745278bbe 0x11be2f2846e8a53) (w 0x169a295c5ad0b39 0x16b429045398b5a 0x14de2b885368a43 0x42a2a7c5710ad9))) (q (q (w 0x17f42d0410b8ae2 0x14662fe85188adb 0x168a2b5c5f30ad5 0x17cc04b45718be6) (w 0x16162f985dc812f 0x152a293c5e90a4d 0x17b42c1454b8bda 0x13ee2f384fa8b07)) (q (w 0x145a27fc5cd09fd 0x16ac27e45178b9a 0x1a62d5806889fb 0x13a002c56f0009) (w 0xe400c404f8ade 0x1ce03980188073 0x622b7c6050031 0xdc00c402d805a))))))) (q (q (q (q (q (q (w 0xee01d8018806f 0x6201ec03d0031 0x1c400c406f80de 0x167631a801880e3) (w 0x622d0c6490031 0x18e400c45a38c9a 0x16ae31e80188b4f 0x622d6c6410031)) (q (w 0x196400c45af8ca2 0x177632a80188b9b 0x1ea00cc6450031 0x3c03d400d801a) (w 0x46008807a801f 0x7203dc60900f5 0x11200ec07f005e 0x940234045804a))) (q (q (w 0x6e00d856e808f 0xda016c6070059 0x18342ce4037804a 0x1ee307807a8adf) (w 0x168a2cec6210b41 0x18442d345a18c4a 0x169e30a85aa8b47 0x16ba2d5c6190b59)) (q (w 0x18c42e645ad8c52 0x173631685dc8b5f 0x1d6a00cc61d0031 0x13a439045dd87a2) (w 0x17860c081468bbf 0x60e20081830815 0x12ea2f1c3e70975 0x4fc37745e587ca)))) (q (q (q (w 0x178609585e08bcf 0x10a620081830851 0x17a601e803b0791 0x17b601480270391) (w 0x106c2f387250989 0x106c35a45f383ee 0x21c02345fd8822 0x21e1ed86b6808f)) (q (w 0x134a302c38b077d 0xa43c14607841a 0x18361b883908c13 0x1ae2307c6c30d72) (w 0x183e30786c3082e 0x1dc16e80cb0631 0x18d61bb87528c4b 0x18e601e80390631))) (q (q (w 0x4c231ec1570791 0x15e2320c1a3034e 0xd4164826d000a 0x19262c285fe8c8b) (w 0x15b42e3874507ed 0x19360f184b88b8f 0x1612780050ae5 0x1b4a328c3e50969)) (q (w 0x1264328465581ce 0x84410785128ca3 0x1c861c1839c8cb3 0xe0c1f08499077d) (w 0x1d6e16f82788ea7 0x10fc2c285ff099d 0x8340e6443f86ee 0xf841f386a08f07))))) (q (q (q (q (w 0x1e4e13283ae8f0f 0x1b9237ac6f5099d 0x1e560ac80170252 0x51a31ac1510c69) (w 0x51e1d1839d0316 0x1e5e337864b0a25 0x12e23ccc4350d9d 0xdec365479b8666)) (q (w 0x4fc1cb479d86f2 0x44006803a8f3f 0x7d405481ba8f43 0x1e8e1be852683eb) (w 0x1e960f9813b0371 0x1e6e0f1849b0f35 0x29c3d3c61d0c22 0x1c3624d870c8f53))) (q (q (w 0x19423d5c42f0d69 0x92c1cb47ad865e 0x1fc04181668f5f 0xcc413983188f63) (w 0x141c2d883928f67 0x1ede09681728f6b 0x1ee61ba837309ed 0x1a5a3ddc383073d)) (q (w 0x10d434a47bd885e 0x1f061b886968f7f 0x148a3e1c4990791 0x28c17e47c58b86) (w 0x1f26248839e8f8f 0x1e943e5c1350da5 0x3c2e647cd8372 0x4400785a68f9f)))) (q (q (q (w 0xed23e8c661001a 0x152c0b747d38b86 0x1f5e1f1871a8fab 0x1ada3ecc041050d) (w 0x149a3edc6c106e2 0xcec2f247dd86de 0x1c6e1f2871a8bcb 0x15ea2f1c4910bc5)) (q (w 0x108423247df8a92 0x1c940dd47e1835a 0x1d360ed874c8e4b 0xe7c1d283e704ad) (w 0x17c42af47e38922 0x1b2421787d48fcb 0xcee19d85e28fab 0xa0a2f1c37d09f5))) (q (q (w 0x57437442838fbe 0x13120aec76f0836 0x1b323f3c1f90842 0x29c17f46cd8652) (w 0x1f5e1c187d68fd3 0xc2a3f5c3770b09 0xc4a3f6c0350062 0xdaa3f7c47108ee)) (q (w 0x1fc6044808d00a2 0x1fce3d8813f0cd5 0x83e107843d09a1 0x1fd6042808308d5) (w 0x1be23fbc13f0a3d 0xf6c3fb46f98932 0x1fee2f887668ff3 0x1ff62f7856d0679)))))) (q (q (q (q (q (w 0x83426987fb0bfd 0x1ffe20d84628ff7 0x83c26881350fa9 0x1bec37787a503d2) (w 0x17d42f785550ad2 0x7dc1a6834f0ece 0x75410686770ca6 0x14dc2cf47d58ff6)) (q (w 0xc40e6480181aa 0x10bc0b7854d00d2 0x83c2688135020a 0x1bbc3d281e903d6) (w 0x15542b085690df6 0x1fd23d2c5f50bde 0x175e1ea84350bae 0x175c33784f10df1))) (q (q (w 0x1d9a2ebc5f30cd6 0x1e960fb834d0f4a 0x1e9433584910bad 0x1a0a2ebc1d50be6) (w 0x17d42aa874d0692 0xce419581f70ece 0x1f543fd820d0bae 0x4940bb816e8baf)) (q (w 0x5de1a486a8824b 0x21403f828b0cc5 0x11061a684408517 0xe23d2c12301c1) (w 0x12fa3eac00f0022 0x1b5225ec4bd08e2 0x97418544bf86ee 0x7340ca81ce84bb)))) (q (q (q (w 0xb2c08486c88dab 0xe2c1c685ac8ff7 0x2016277878e9007 0x6ec381c70305f9) (w 0x2f40aa480783ee 0x7340e583790172 0x1192404c6d10a0e 0x6540c8876f0b7a)) (q (w 0x10d41e684e90836 0x1b6c2fb84c28323 0x118c13f81958722 0xf341b784e90836) (w 0x13e43fd45bd886a 0x17442f884c28edf 0x16f4274841b1017 0x17042ea815c8b7b))) (q (q (w 0x13a430086030b6a 0x10a0aec435079a 0x161c0ca82cb055a 0x106c3fa84630a36) (w 0x64408483cd06de 0xb2c2de803509a2 0x13a421a815d099e 0x42601a876e8087)) (q (w 0x13a420d880b0085 0x15540dc40438bbe 0xdc42db87f682bb 0xfc14a86a68323) (w 0xc2c069825b04ca 0x15442ac85490a6a 0x4fc35c403f8646 0x74c0de81330746))))) (q (q (q (q (w 0xfc253847108fa 0x126435f84a703a6 0x29c24d86b10182 0xfe0f184a90d1a) (w 0x1a340dcc3230fd1 0x1ac42c581e3094f 0xfe01f82410936 0x1a340608151039d)) (q (w 0x1afc24d86b103a6 0x78c01f855f0932 0x29c2c582fe807f 0x159c23744a98646) (w 0x99c13486ca8b0f 0x1e143ef828884d3 0x16de13283250082 0x16f6212842300c1))) (q (q (w 0x16522efc5070bdd 0x86e19180a70436 0x1e923b7c2650eb9 0x75c30887df8672) (w 0x1fa60e98027004a 0x1c6419c81d90b45 0x12043f4861509e2 0x1fa600380090016)) (q (w 0x994294852b0f09 0xd1426f86308fef 0x7342ca8207041a 0x121c24086d10a92) (w 0x11840b2480d8182 0x131402081510b6e 0x1f8c1f0840d0b42 0x17bc29f85030c42)))) (q (q (q (w 0xcd430c880d0b12 0x12e40f883cb063e 0x16401485ed096e 0x187424084790916) (w 0x1c004800b0fd2 0x1e92230c4f103be 0x1184308833903c2 0x33a230c027004a)) (q (w 0x9407080dd0236 0x78c19c8007004e 0xd9c25683628237 0x29c1918702895b) (w 0x140c0fb874c8a07 0x169c08d85a30c3a 0x24003800b08c2 0x118609f81bc8237))) (q (q (w 0x11e424586090c42 0xccc0f184ba8a07 0x120428180a70c22 0x1e7a281c4790236) (w 0x92c39b853f8836 0x122c30486210c32 0x140c2ab86db08f2 0x4fc1e886ec8a07)) (q (w 0x78c308455786de 0x9cc2d08557014e 0xcbc14a84bb04b6 0x2c00480070a06) (w 0x46c240802b004a 0x11e424586090c42 0x74c19584ba804b 0x46c2408479004a)))))))) (q (q (q (q (q (q (q (w 0x140e195811a804b 0xbec2c9855b08c1 0x26c18c42fb8496 0x1c312835504f6) (w 0x1186240848d0016 0xc4c04d807704f5 0x2c3cd8461062e 0x46c240848d08f2)) (q (w 0x140c01283e109e2 0xc9c17d409b84fa 0xc0c23c87a7014e 0x46c04d862103aa) (w 0x13b43d4409b89e2 0x18c42dd855b037a 0x4fc021841b0dd2 0xf9c1f286210b42))) (q (q (w 0xf2c0ea809b0b56 0x2c0048007004a 0x9608d830308f2 0xcac04dc4f10e31) (w 0x185408d848108c3 0x3bc17e4025804a 0x46e0ce808a81df 0x140e21683770e15)) (q (w 0x2400380250b99 0xf3428140258016 0x155e00385a10c42 0x18a4004844d0016) (w 0x7122f6c07b0892 0xf2c281460983be 0x109c01580290742 0x1684314805700b2)))) (q (q (q (w 0xae0058009000e 0x1ec22684490bda 0x2c004855680af 0x15c227844b0c52) (w 0x155e24b85cc8743 0x112c227802b0741 0xcac2e6402b80ae 0x15402c834306ca)) (q (w 0x2c00484d909ae 0xcdc0d84057800e 0x3341a1836706ca 0x16408e811500ae) (w 0x135c015821900ee 0x15400380e909b2 0x9c014860880af 0x29c40340cd804a))) (q (q (w 0x4561ed819081d3 0x125c276835909bd 0x9943c241918432 0x71411381c68743) (w 0x89e01280270052 0xac02b81910b99 0xae0058009000e 0x71c113821d09c1)) (q (w 0x940138029038a 0x87c11181be80af 0x11c423984e509b6 0x94013802900ae) (w 0x11cc27784da804b 0x314184402788e2 0x11fc24284da8053 0x6460f186e680af))))) (q (q (q (q (w 0x12e41a1822106c9 0x3a202ac05500b2 0x6442d18055063e 0x1734003800b0012) (w 0x1c00580250b4e 0x13bc27080270012 0x24003800b0aae 0x18b40c8861080ab)) (q (w 0x169c02a805983ae 0x24003800b004a 0x168a012c02b004e 0xd4c0c8861d0436) (w 0x3342d381f700b2 0x1c004800b068a 0x1562b381ce804f 0x2c01280270b99))) (q (q (w 0x1372003c0070012 0x1c238847309de 0x149c3be40078056 0x8641ab807a8013) (w 0x1e0128007042e 0x18c4005c4e90bad 0x18b424980cc804b 0x1e00380250c2a)) (q (w 0x9610a80bd0399 0x8540e6810709a5 0xae39284c4804f 0x166069855d039d) (w 0xc8c3a883490a19 0xc8c2c8875080f7 0x4ec3e540bd814e 0x41e1918594819b)))) (q (q (q (w 0x157c09dc58b05f1 0x87612186d2842b 0x134a0adc1a702b5 0xd24184421f8692) (w 0x2fc1a58308844f 0x135e22184dc817f 0x194217dc0a705f5 0x4dc369450d866a)) (q (w 0xb2c1844557827a 0x12841e4455d8616 0x16822d3c3890b23 0x173621584350bd2) (w 0x17b61c4849d0791 0x1732308c4870385 0x6040b945cd800e 0x185620d86e88303))) (q (q (w 0x133a30cc2b30549 0x1c030461d8692 0x17a600385e880c3 0x18e201ec0070079) (w 0x1c01d4621800e 0x1ce00380728077 0x1ba01cc0070071 0x1c038406f800e)) (q (w 0x189600387a080e3 0x1f522dec0070b79 0x1b5c3554007800e 0x54406086868c53) (w 0x18b631481cb039a 0x3c008800d0b45 0x10ac39745a38cba 0x8c01083968c63)))))) (q (q (q (q (q (w 0x72423c81be872f 0x72624d8460837f 0x182230c21909bd 0xe9231cc2c301f2) (w 0x103c27a46d3870e 0x1b9e191875089eb 0x131c20f81fb0a21 0x63403046e98986)) (q (w 0xe8c07b82c10ddb 0xe1c0e281c1073e 0x1bb2381c4950366 0x1bb60e281c101ee) (w 0x135a059c0150165 0xf1a26bc49d0982 0x26406743c788fa 0x1b6204cc0e101be))) (q (q (w 0x1772067c5850abe 0x13c43f8447d83aa 0x13d61ec84f48bbb 0x1772397c24b05fd) (w 0xe2403547378656 0xcd42ee406b8bba 0x177418f87488e9b 0x106c338874d0cca)) (q (w 0x1e4a035c3db00d6 0xcac1b38669068a 0xc7c028808d0112 0x13ac1a4867c8e93) (w 0x19a43a48265075e 0x177418f836d0656 0xe1433a842d07a6 0x1ac33683830ce2)))) (q (q (q (w 0xebe208877680d7 0x1ae2ee806b0c15 0x19e20cac41b0329 0x904398406b80d6) (w 0x16342f882f90986 0x19e22eec6010bfe 0x19e2305c6690e6e 0xdec029466989e2)) (q (w 0xe741f0867104ca 0x5fc336849300fa 0x9241218661081a 0x131c26182410496) (w 0x17c417e82f90ea2 0x1ae191806b0b16 0x165203ec3e1096d 0x19941a2806b0b2e))) (q (q (w 0x224028833506ce 0x182c32e8323011a 0x1ae33c86690fe2 0xed233ac4930e1d) (w 0xf2c0a885b708ba 0x1cc627382650cea 0x1cc433883e10e1d 0x92c330866d0926)) (q (w 0x162c2e182f90ea2 0x125c2ca85970b36 0x19861a284e70646 0x199433084e90cf9) (w 0x224028833506ce 0x1fc4305865d011a 0x14633c806b09ce 0xbe2035c3390cf1))))) (q (q (q (q (w 0x19a43f840898492 0x9ea028c05100d6 0x4cc0e0406b847a 0x182e1b783b0811b) (w 0x58a32ec79b0195 0x12ea330c1cf0e2e 0x1712332c3e10932 0x7dc015405580aa)) (q (w 0x19a609483c48057 0x164a336c20d0395 0x3c31245378a6e 0x69602881a48c4b) (w 0x34008800f0bd1 0x442d0467180a2 0x19e6028800f001a 0x60233ec3891005))) (q (q (w 0xb5c035412b8256 0x6060cf87b680d7 0x1be201fc497007d 0x110c2f646f98922) (w 0x18f61c6863c8bdb 0x1eca2f2c4990bc9 0xd43fd470f8942 0x13d61b884f48e2f)) (q (w 0x1912398c3d30edd 0xc8c05f4237846e 0x1cde31187968c8b 0x9a210dc1d70435) (w 0x842ab4269806a 0x114403c84528043 0xf0e1e383c288a3 0x1b621e3c3cd0c29)))) (q (q (q (w 0xf54281445383ae 0x155e02886248a07 0x13ac26d4615834e 0x1fbc08786de8c4b) (w 0xcac1a9831709b6 0x14423b8473092e 0x1d2627584730f1e 0xa5414b82b904b1)) (q (w 0xa5e0d4845484b3 0x136a22ac44b09b9 0x1d461ad874d8892 0x1a3aec7c50eb9) (w 0x130a3b7c051001a 0x9cc3f747778bbe 0x1a5428186968efb 0x1f4422684490f27))) (q (q (w 0x137c26d81a90432 0x139c249847308e2 0xce40f187328f2f 0x1e96274869a8f43) (w 0x1e923cbc4930f2e 0xd643d247a7889e 0x137410b87d08f4b 0x13a434d83570f53)) (q (w 0x139c249847308e2 0x124c3cb87a50f67 0x16543b683b08f6f 0x78c33f81510646) (w 0x5443b184c88edb 0x17f43b6822d03e2 0xdbc274869b0896 0x6740d487a70d2a))))))) (q (q (q (q (q (q (w 0x1edc21582e10fa2 0x1e941a284e70d26 0x1d8e24984910f2e 0x1f443d383cd0d29) (w 0x1e943b187b305c2 0x124c24886930f2e 0x1db602186928ec7 0x1e9624986950922)) (q (w 0x1a5c3b485c70bdd 0xd643e8844b0836 0x1a541b787a50d36 0x184c24886930c76) (w 0xd143b184930cbe 0x1f422e3c2e10856 0x184e1708359089e 0x17c43d2c41b0985))) (q (q (w 0x184c34d84cf0bfe 0x1244349842b0b8e 0x171e1a287630926 0xd141b8864902bd) (w 0x184e24984910d26 0x11e423a81570261 0x3ac19180aa8263 0xc123830105f2)) (q (w 0xaa429685830542 0x40c21485170d92 0xcfc0cb843b0532 0x15b426984cf067a) (w 0x17d42f7858d0df6 0x106c30986970986 0x1a4c31d847308ea 0xd143b1865f0922)))) (q (q (q (w 0x1ea2055c4930b8e 0x13ac075c35706b2 0x11c42e380ab0d36 0x1dda055c49308e6) (w 0x1a4c20b83710ec6 0x1c6c34884930922 0x17dc36d84f50d1e 0x1a4c23a84e90ef6)) (q (w 0x1a6a214c4930922 0x11c421485178c4a 0x692296c49308e6 0x11d41e083bf05ba) (w 0x6522e3c11308e2 0xf2c1f2868f0496 0x13ac26e85c70c27 0x1a4c1b8847308e2))) (q (q (w 0x192629684910926 0x124c34983710c25 0xf640ca46138922 0x124c34983710496) (w 0x2ac348477b8922 0x192427380ea8157 0x11c429684290d36 0x2aa075c49308e6)) (q (w 0x1a6c214c4930e92 0x124434986950086 0x1a6c31280eb0926 0x11c407586950086) (w 0x1244249869308e6 0x14b61ed819481d7 0x105c1b887970eed 0x192624984910d26))))) (q (q (q (q (w 0x9cc05547978852 0x69c3bd83c50d1e 0x114422b84e90c26 0x192417087970d36) (w 0x124c238847501d6 0x17fc26a40ab87da 0xcac18940eb8b0a 0x17bc37d860688a3)) (q (w 0xd14309c4c309ab 0x13a424984290d36 0x106c24984290d36 0x10a624984910d26) (w 0x112c34a80430d35 0x1d7c2614649888e 0x13b423087d08ebf 0x10a423984710892))) (q (q (w 0x1a4c05586970c92 0x1d7a324c4930922 0x106c324869b09d2 0x124c24886930856) (w 0x1a5402185168c93 0x1a4c214847308e2 0x145e32484930922 0x10a4055873d0d2d)) (q (w 0x134a28bc5170926 0x106c26185ef0df6 0x13a410384910d26 0x145e24985170d36) (w 0x184a39ec1b106c1 0x13a424886930836 0x10a428b84e50d36 0x124c324847108e6)))) (q (q (q (w 0x192619087788a2f 0x110c34a836f0eed 0x1a4c20d80ab0d2e 0x11c431284930922) (w 0x1a6a312c42908e6 0x124c28b86250692 0x5c409845178ec6 0x9dc13a80070c42)) (q (w 0x1fbc33f80c70192 0xc7c1938133062e 0x17d42da87790f5e 0x1a5c23b84710986) (w 0x1a4420d84290156 0x124c34983d90a2e 0x1e34780510922 0x145c34884750e36))) (q (q (w 0x1d2434d41318926 0x1a4c18bc6950086 0x124c28b86910922 0x13a43a0869a8c4b) (w 0x1a5c312813109ce 0x145c34884290156 0xcac34841318926 0x1a312c4930a2e)) (q (w 0x1a6c27486250efa 0x10a405586970886 0x4c424985170d22 0x1a4c28b8691062e) (w 0xda2003c4930922 0xf8c1e040ab8246 0xc5e20886968263 0x8f616b823d0549)))))) (q (q (q (q (q (w 0x5ca214c4970ee1 0x145e20484010346 0xc2a312c32b0e11 0x69c0ac42838506) (w 0x122c1e286050e13 0x1e2423146058902 0x1c6e17a80ca88c7 0xd941b482bb0361)) (q (w 0x14400887ce8577 0x18602880608e83 0x11236fc0510dbd 0x144174404580a2) (w 0x1cfe028873e85d3 0x32008c0510021 0x144007400d80a2 0x16f602885bc801f))) (q (q (w 0x1bb2381c0510e05 0x14431c46ed80a2 0x18e614d851280a3 0x3a3b1c44f09b9) (w 0x13740898357042e 0x11fe242847f00ae 0xf123b8c171001d 0x179a3adc3c10eb6)) (q (w 0x60237ec7f90dfa 0x1214244840b0306 0x80c10080608ef7 0xc5618a831a8efb) (w 0x1dba18dc0b10385 0x22a3cbc44d089e 0xe2c01c4185830a 0x9dc338438b871a)))) (q (q (q (w 0x1dac02b8483063a 0x340078018863b 0x442d740198022 0x6c41b545af801a) (w 0x9d613a803c8f4f 0x9d232ac0e30ca9 0xf223d4c1b50366 0xc6a3d9c38302b2)) (q (w 0x16ba18dc0610efa 0xd541a885af801e 0x82410586c88f6f 0x17402f82048f8b) (w 0x101c2418404840b 0x103c1b8877e880b 0x1f2e021859c880f 0x202428382130f39))) (q (q (w 0x1f3e25083188f3b 0x10d4217867d0b41 0x127438e45a18b9a 0x1ad41bb86b28b9b) (w 0xe3437045eb8bd6 0x19f61bb83b0871b 0x37406f80f10169 0x3762eb8698816b)) (q (w 0x1b860d481a10805 0x12fa38ec4e90d89 0x8e413c44bf82a2 0x1a9c19086b08fab) (w 0x1fa63be81c68fc7 0x1fc6159823b04ad 0x1b123dec7bd0d35 0x10c35e40dd81ba))))) (q (q (q (q (w 0x2aa3fdc6b70d8a 0x88c1b440ab89de 0x6941e442238442 0x1d9c3b486968793) (w 0x201e25083129007 0x1aea404c1df0385 0x16ba406c435085e 0x3433c800f0f96)) (q (w 0x10040d184088f97 0x19c431e85e88803 0x7ac0c9816e8bd3 0xc8c345416f83da) (w 0x165434341938d5e 0x16042ec463d8d56 0x203e2eb86968bb3 0x26a232c41108c9))) (q (q (w 0xc9402c48118672 0x54402081d50182 0x1afc353869b0d1a 0x1d2c36748138d62) (w 0x76440ac20d0e97 0x1a5433f8151086a 0x1bc3e548178bae 0x138a40cc07100e6)) (q (w 0x13a435f45e38bc6 0x16ec0ea87069037 0x207624b84de8e0f 0x1a023b1c49d0ec5) (w 0x1a0a40fc3210646 0x208640f869d064e 0x1a5c344881f05f5 0x1642411c6a30d5a)))) (q (q (q (w 0x8aa412c1a3033e 0xc52257c231095e 0xb1a413c03d0072 0x126c22842c786de) (w 0x19f60a8867c88a3 0xaea414c6ab0d5a 0x1d02251c4a50946 0x77418d4741801a)) (q (w 0xd8411483628637 0x20ae39584d08453 0xece01a80330765 0x1fc33382650511) (w 0x92c145482d810a 0x3c407981c2905f 0xe606380389063 0x20ce23884810385))) (q (q (w 0x20d600780110b39 0x20b6337882d0cc5 0x167223ec1f708f9 0x20de006800f0836) (w 0x20e6086810f01bd 0x1aaa230c4ef08c1 0x1b64344483b885a 0x8643a0483d8d5a)) (q (w 0x162c373483f842e 0x210e0ec81ce9083 0x75434c48458182 0x5600a80ca908f) (w 0x20d2424c52b0a51 0x118c2614835801a 0x212e12586a688c7 0x2136406842d0d85))))))))) (q (q (q (q (q (q (q (q (w 0x10a2427c6cf0d71 0x1a32214c49303be 0x11f2428c6b1017a 0x176414448538836) (w 0x1dbc00680b48513 0x20a436e8628816b 0x1a4c20786968bb3 0xbee0ed82fa8dbb)) (q (w 0x13c419c81e30979 0x100409584089053 0x21560a186e48803 0x176635583d50bb1) (w 0x1c8e3b387230dcd 0x1a6a381c1430e05 0x10dc364485190a2 0x1460c6805090af))) (q (q (w 0x19920c6c23b0c31 0xd4c3db46198922 0x189624d86248ccb 0x4c23a8c4c10ea1) (w 0x128436641318706 0x11fe277847e8d9b 0x11823dbc3a91099 0xc843a7446186b2)) (q (w 0x181600b8604909b 0x20da17dc32705f5 0xf5c2db48378022 0x1f2e00887ca8b6f) (w 0x1d7218ec4a10639 0xc8c10a475d86ee 0x1b8415b823c842b 0x1f0c33881a10816)))) (q (q (q (w 0xd5c26e8113034a 0x125c27584db0712 0x1d42089c4430982 0xf5425f41a1893e) (w 0xb1e1e782c6834b 0x148a1e7c7e70dd1 0xb5402b44bf8b96 0x4400785aa8a47)) (q (w 0x1b9c34645ab801a 0x115610b84548ce3 0x12f2374c6ad0032 0xf9c3a8c4b5007e) (w 0x2623f3c491066a 0x10c35448598672 0xcd41f384bc90b7 0x17402d842690bb))) (q (q (w 0xcee0f1833a90bf 0x1a82392c725098d 0x1d5a430c3d507be 0xb0c213486383ae) (w 0x191c335851290cb 0x19cc289461f8c3e 0x1a6a289c6270c9e 0xe723b6c6950eda)) (q (w 0x1a120c5c3a30316 0x1aaa021c6870086 0x13a4415485b90b6 0x21a628186c290cf) (w 0x78c091833901b5 0xe7415b806090d7 0x77c419486d8316 0x78c09188589067))))) (q (q (q (q (w 0x1a6c10d868c90b3 0x5c0a3421b8d62 0xfe01f869a90df 0x20d42d582fb0fa1) (w 0x208c35a48358b46 0x1040a880589047 0x30419180a703ae 0x16ac33c87d110e3)) (q (w 0xda2439c5a30032 0xb7c1e2487585a2 0xb5c1df48778782 0x18541df42d785b6) (w 0x9bc3024615878a 0xefc0d384568c0b 0xbec35c41a7878a 0x21e6353869b0d1a))) (q (q (w 0xf1243dc7af0d45 0x115a43ec03b007a 0x78c2f2487f8352 0x220e24881469103) (w 0x1a8a3d5c7ab0d71 0x147c43d4885885e 0x19c633886b090f7 0x1142443c81f05f1)) (q (w 0x114c342488984ee 0xf02229c6930d52 0x1a9a0d1c19f0346 0xefa445c6b907b2) (w 0x133a446c2dd05c2 0x4fc34747298e52 0x115a447c4f510f6 0x1c443e83c30712)))) (q (q (q (w 0x102a01dc03d0076 0x192435143c3888e 0x185222bc42f0d5a 0x85c3b1427984f2) (w 0xe7442f886c8c93 0xa9e1c182d7054e 0x138216bc1f70d29 0x8fa436c2170896)) (q (w 0x50c369423f84de 0x21f63f9865e8da7 0x1aba448c55f039d 0xe0c30a405380a6) (w 0x92c35b489387c2 0x5440b248958d4a 0x4b60968158912f 0x16b244cc52b0615))) (q (q (w 0x16b6008800d001e 0x1ae23b9c49d0ee5 0x3f40e6484b9096 0xe0c3c840fd81fe) (w 0x1e4612d878481ff 0x164244dc549078a 0x31e063838b04ea 0xb8616a82e106d1)) (q (w 0xe2e1c183e30739 0xa4a42dc85b0d61 0x1842175c27105d6 0x1eac427461188e6) (w 0x58c06881bc909f 0x1b44285855b039e 0x1b2a068c5b10b76 0x1ae212fc25f04c6)))))) (q (q (q (q (q (w 0x222c13e884b0a7e 0x7a2131c27d0b6a 0x14143cf453f82d6 0x44406f45058986) (w 0x216403b84a2913b 0x128e24d88290246 0x1d4c384c7090789 0x1d6244fc4990706)) (q (w 0x4443e747598936 0x11d423b888d0c2a 0x9cc1f287ad0fde 0x1852197c4a1065e) (w 0xc4625083110222 0x161223ac0f90685 0x145427d87ad86f6 0x130c263842101de))) (q (q (w 0xc52077c5f10b16 0x161228ac32904e6 0x11dc29247ef86fa 0x3c3a0849b0c42) (w 0x2286008831f001a 0x180433c87dd0b39 0x16ac26786f107ce 0x78c38a85a3064e)) (q (w 0x1dbc2ab86650b42 0x188423b8827068a 0x3400787410936 0x19964508011063e) (w 0xc9c3eec1e30b45 0x11dc33284e70972 0x443a0849b0c42 0x2286006800f063e)))) (q (q (q (w 0x1bc4451c3e70f95 0x155c1a988a10b56 0x139c25a88270ede 0x3c31084770cca) (w 0x126c008831f001a 0xc8c3ee46218e82 0x1ccc3a086210032 0x188400c83230b46)) (q (w 0x4400680370ede 0x73a310c31f001e 0x2c3e845db8bb6 0xc541a985af0392) (w 0x44006803d0ede 0x16b2332c32b001e 0x16742ab85ed022a 0x3401e84991126))) (q (q (w 0x1e02378c011001e 0x16741b6840f07b2 0x17b444983c50b5a 0x34008803d0aae) (w 0x19d44398497001e 0x1cce33285ab092e 0x19e4393c3490e4d 0x6419a85ab0c42)) (q (w 0x126401d476f8cca 0x3c00685af0ede 0xce427887330022 0x103c3ba4733866a) (w 0x17b444985ad0b3a 0x44006803d0aae 0x155e1e585ab001e 0x221c04f824301dd))))) (q (q (q (q (w 0x165c2c582fd0112 0x155c33c82650f0a 0x18842b7801b005a 0xcd42d583390b46) (w 0x640078011001a 0x6e39984a50cca 0x3040ec82150f05 0x1dbc449859d0496)) (q (w 0x1ccc252801b0b5e 0xce419a85a30b56 0x3c008800d007a 0x20d200dc6650032) (w 0x12443e580b507ca 0x3401b809b0972 0xb62788011001e 0x199400c86210e4d))) (q (q (w 0x16aa05ac5af0cf2 0x2d624c80b51146 0x16740a880550c15 0x3432883e70cf2) (w 0x3be1e58011001e 0x129611383490de9 0x21c433c88931069 0x168c06080ef0b56)) (q (w 0x1f440e984ab03c6 0x2d404d85a1005a 0x3c0068011007a 0x642d7801b09e2) (w 0x124440c402d8cca 0x12a201dc4b50076 0x73c14a855f0482 0x19e443881510b56)))) (q (q (q (w 0x1f44060803b0932 0x12f42d181d303be 0xf401b802d1052 0x64007800d0022) (w 0xb600d84f10cca 0x12d424882591069 0x3401e80371052 0xee278800f0022)) (q (w 0x5442d180d1078d 0x167409f885903aa 0x3c0068011006e 0x10a401d83cb0fa2) (w 0xf63328679092e 0x6442d588710b45 0x19e401e849107ce 0xec3e886650032))) (q (q (w 0x1f4437884970852 0x6e00d802d0852 0xc2408b83450575 0xb629a852b01aa) (w 0x6a01dc4c109b5 0x1bc43e8403d89d2 0x126400d84e70cea 0x155a05ac03d0b5e)) (q (w 0xf42d780b507ca 0x11743e9403d8932 0xc2c0a885b70b36 0x168c2d580c104ca) (w 0x18842148191066a 0x6401e86790036 0x165a05ac4930cca 0x21642d187851082))))))) (q (q (q (q (q (q (w 0x34008803704ca 0x6401e8679001e 0xf2c05a87d10cca 0x19e441b847c806f) (w 0x3c006859d007a 0x16ac1f3800d8022 0xf2c05a87d1006e 0x21c419a85aa801f)) (q (w 0x12d425b81e30b46 0x6c273800d0922 0x199400c803d0cf2 0x2d2006c00f092e) (w 0x3e01e867907aa 0x36007800d0fa1 0x6c00684e90b5d 0xa2007c741001b))) (q (q (w 0x1e0434240118696 0x77c27884bc8033 0x3c1ab874c8037 0x125c23084eb08aa) (w 0xeec11084e08053 0x11443a884b90576 0x1284275832b1112 0xde1a9848508e6)) (q (w 0x152c27b80e702dd 0x133c0cb84d2807b 0xc401981ce816b 0x3be0c0840a81a3) (w 0x1f120acc12902b1 0xc4186416f868e 0x13bc3244197806a 0x1a7417d86a8852b)))) (q (q (q (w 0x44c34344518d06 0x11761b8836f0d12 0x13521fec3fd077d 0x3a23ec4c30692) (w 0x1be037807300e2 0x1c62228447001d 0x1ce23884810381 0xe2415b823d07f9)) (q (w 0x1a2c19386a4847b 0x11c60c9827307fb 0xe2422180ef0bd9 0xf8c446861481df) (w 0x11412c44a98706 0x17d42b0878284b3 0x1c74255c41b0986 0x1adc34581d90d8a))) (q (q (w 0xc6408884a9016e 0x11c40c984a1100e 0x201c1a983fd063e 0x4460c98471063e) (w 0x4cc20783710f69 0x1adc22386410d82 0x185425485e90796 0x12841a88355001e)) (q (w 0xbcc037848d0912 0x764255431985ea 0x145405b868b0e3a 0x12ae35b86c50632) (w 0x10ac206820d10cd 0xf8c0a187d7073e 0x11dc24486c50956 0x12ae17a82f300de))))) (q (q (q (q (w 0x1f5c26ac4610f2d 0x43c272454b8942 0x1642272c3bd0196 0x152c12c84e509aa) (w 0x128418c85150956 0xbd417984850912 0x1a34217868884b3 0xff412c81108633)) (q (w 0x96618f819308e2 0xd443e78311100d 0x10442644311900e 0x11c61bc858487fb) (w 0x224052809f0439 0x87619382fd05f2 0x1cd41cf82c10dd9 0xd7400742c18706))) (q (q (w 0xbde17b838c86bb 0x1ba1c6c4350c39 0xa92255c2f505e6 0xbcc201840b056e) (w 0x161c0e542b78912 0x13dc12284f889ab 0x13963fe84c2848b 0x86a07fc4ab01fd)) (q (w 0x52c44d421b9052 0x204c06980590a5e 0x1a3402080a70182 0x19d441481d30d36) (w 0x1a9c23d8483096e 0x21ba28ac3030fc6 0x21dc1e2875b0faa 0x155e44c85288a97)))) (q (q (q (w 0x22a2b7c359001d 0x164611782350336 0x8ec037459d81e2 0x8ee24381b50a2e) (w 0x12d22d0c4f10ce9 0xc522d1c49709d6 0x52c2a545ab8dbe 0x15be1ab856e8b5b)) (q (w 0x1ba057c0af00dd 0x1b922d7c1b3036a 0x94c03045b7802e 0xe1c42a4253873a) (w 0x18cc3aa4387802e 0x4be09782f68bdb 0x8ea17bc14d09ed 0x1c241df423b8366))) (q (q (w 0x48c19b836a8c17 0x17407a873c8c2b 0xeec18a405d8576 0x1894275835300ae) (w 0x189627a868e8c43 0x8c2319c3490d55 0x1f0434946498432 0x114622886908ccb)) (q (w 0x1a4233cc5eb0b09 0x1fdc34646df8fee 0x14cc06a46e58d62 0xa7614e86388de3) (w 0x6d60da82750c15 0xd4c23f865d0b55 0x126c23088050656 0xbd4255848508ee)))))) (q (q (q (q (q (w 0x1894349427589da 0x9dc065831488ff 0x12143b882b68b57 0x175c34642b78956) (w 0x10c34646258cfe 0x43608682ba8087 0x1e9a2d5c0770b55 0x896102822508ea)) (q (w 0x10fe434843f101d 0x10fc34a85d70d7d 0x18e619380e8887f 0x10fc40d84e910d1) (w 0x1a9c31c869a887f 0x1a6a31cc4e90d1a 0x15542ff8757099e 0x100232ec5a50ae2))) (q (q (w 0x19741cc833d0532 0x190409986390c4a 0x3c21f82b70856 0x1214244834506a2) (w 0x10fe1f484ab091a 0x1d5c34d87bf0d9d 0x17d42f785550df6 0x4cc31c88030c4a)) (q (w 0xd0c16183a50802 0xda41b0812105e2 0xc54035827b05a2 0x11dc24480cb087e) (w 0x74c17a82f3090a 0xd5415d406b87d2 0x1a5a21fc077023a 0x1bec427888f0be6)))) (q (q (q (w 0x130c2fa85ef0b6a 0xadc312c4e90bfa 0xf2c18a85ab0776 0xade43c82f50196) (w 0x3c2f484470c49 0x21e415b830f06a2 0xbcc244806b07c2 0x1c541e5827505ea)) (q (w 0x11dc24d84b903a6 0x1ae19584f1087e 0x1e6a13ac41b0a09 0x1ac23b82b789e2) (w 0xf7c125827480d7 0x3c064831484eb 0x1a6c08a86b885e7 0x212c20341158d86))) (q (q (w 0x6d217ac88b0d72 0x1f20d9c48b0366 0x26203ec4990922 0x11cc1f28461008e) (w 0x78c0c888290246 0x1ed204cc3390932 0x1c143cf41b5827e 0x216444e84a2861f)) (q (w 0xeee24d81e30246 0x3ba0cdc19b0309 0x182077c3890306 0x8bc11680f50312) (w 0x6ac1d340f58586 0x29c0154183841e 0xae346869b03b6 0x66e11a819b045d))))) (q (q (q (q (w 0x1204418877d09e2 0x108c0ef86ed0922 0x8b624084910b7a 0x1244161c4f1096d) (w 0x13c42c843a783be 0xe9c1cc81bf01e2 0x77c11684250b7a 0xd9a078c4230efa)) (q (w 0x15ba116c3630962 0x125c40e84dd0896 0xa21b1c4eb0982 0x30434043998982) (w 0xe9e31e83090e9e 0x137c22482190019 0x13b424b845509b6 0x9943b2400d8982))) (q (q (w 0x124438844078c3a 0x13a440b443f87ce 0x13c425e803f088f 0xf9c1cc80f1087e) (w 0x10fe1f38829066a 0x13c411780f70fbd 0x81c2de811f03c6 0xd7a23bc43f008e)) (q (w 0x6c41b584ad0656 0x1226045807900ea 0x8941b582d306c9 0x3cc24482330966) (w 0xaa079c4f108ea 0x1741a286390c26 0x74c259808b00f2 0x3cc0908591095e)))) (q (q (q (w 0x108c206820709e2 0xe6407884250b7a 0x8b202ec477087e 0x1e403a81b106be) (w 0x13c42c882310116 0x1d40d8806c81e7 0x111c10d406d80f2 0x16dc0b9421b8e2a)) (q (w 0x205c015412b8256 0x13a428a86b08057 0xb3c16a812b0816 0x86c1a283670362) (w 0xe1407981f100da 0x48401584250846 0x81c21f84f10b7a 0x11dc248805d0e2a))) (q (q (w 0x17620680f10732 0x14407a81d30c71 0x1034278802b00ba 0x10fc103839901e2) (w 0x1efc415402b88ee 0x29c19382fc80bb 0x1762eb805c80db 0x75426187e50dad)) (q (w 0x174079c6bf0d36 0x8740f1868c80bb 0xdec0f881fd0b22 0x162c2f885850992) (w 0x1a9c0ea86d70abe 0x195c317867b0d36 0x48402e881b09d2 0x10942de840d09e2)))))))) (q (q (q (q (q (q (q (w 0x176015839901e2 0xcd425a84e9007d 0xf9c24884e710ba 0x3d6395821e807f) (w 0x3d435584351055 0xfc1f384910e2a 0x3c41cc802b00ba 0x17401f80f3081a)) (q (w 0xe64078840d0056 0xfe1a4875e8057 0x1ba009c0130195 0x2b4037405d811e) (w 0x23e22180ee80df 0x115a056c303074d 0xa0417c40cb89d2 0x95418d40ef84fe))) (q (q (w 0xe7c1ce80f1828a 0x219c2ee840d04b2 0x121c23984830d9e 0x11f435740f3841a) (w 0x3cc21584590fae 0xf7c35280dd0796 0x3ce26583d50d7a 0x120c13983290621)) (q (w 0x3cc043412b890a 0x138c3e2853e81e7 0xbf20b9c4fb09ee 0x6c604e806f0222) (w 0x86e2708345020d 0x1364174811d06cd 0xa4c41f84ef0436 0x62c21382bd05d6)))) (q (q (q (w 0x44402283af0482 0x121423984830d16 0x166404386af0796 0x1b0420884c30bea) (w 0x1a9407986c50982 0x13bc30a421b87be 0x6c4308877d057a 0x130c2fa858d090a)) (q (w 0x1a9426086c10822 0x94411f41b183ba 0x6c2112c4850906 0xc6c12a838b10ca) (w 0x77438182c1028a 0xa9c3528225090e 0x11cc260847b0796 0xf7c04380f30d8a))) (q (q (w 0x62c432821a8363 0x4441d782410716 0x121423984830362 0x130436080870796) (w 0xf7c35280f30d8a 0x138408d82308223 0xd0c23a883f00b6 0xd941b482ef05da)) (q (w 0xd1427783370246 0xa6c0ea87cc8237 0xcf407380e3053e 0x7dc345811b067e) (w 0x1a9408886990e46 0x18ac329867707be 0x15b42fa85550d5e 0x1b0420884c30bde))))) (q (q (q (q (w 0x38e07986c50982 0x38c35e83770a4d 0x1b0420884c30bea 0x38e07986c50982) (w 0x1a92079c3d50d79 0x38c1e5812b07be 0x7ec0f640e381e6 0x10cc21885e281e7)) (q (w 0x912088c3f907f6 0x1ee41c983910272 0x107409e87ae8237 0x1c6c18a413987b2) (w 0x73a09ec0ab0626 0x14741c641b1875a 0xce4396421b8dce 0xbfc29b80d2845b))) (q (q (w 0xcba05dc0bb013e 0x474324423f89e2 0x2034319875e848b 0x126c24b86bf1036) (w 0x15bc270427f8932 0x106420b861e8503 0xb3e1ad835c8527 0x11fa169c5fb0c39)) (q (w 0x143434b85070b62 0x1be400381130cca 0x140c35642e989d6 0x3a40ef869085d7) (w 0xc7c275807d03a6 0xc4619c832b0d06 0xbe42c786db09e9 0xc7c188873b0496)))) (q (q (q (w 0xcac35683350d3a 0x1d8c2b7881c8623 0xca61b18310862b 0xca4175c2eb0d55) (w 0x1832194c32b06c6 0x92c20b82f90e0a 0xc56275831486b7 0x8740fc84210991)) (q (w 0x189c35186890f5a 0x17c42c5864f0ce6 0xd762cb87eb0b2e 0xd7e35183a10d11) (w 0xd7a1b2c5bf0349 0xcd419c835d0a06 0x1dfa1b4c32906c6 0x1a7c1368371048e))) (q (q (w 0x140403e83cb0af2 0x157436a81df0cea 0x1fb406081d90616 0x104405f86a10cc6) (w 0x13ac24b86a30d02 0xd8c19a8339063e 0x1c5a05fc3690652 0x73c36a809f05ee)) (q (w 0x1040ec80d30db2 0x2b4060878504ba 0x9763f686230cde 0x8bc11982010115) (w 0x113c226800f023a 0x1652045c4b309d6 0xca404584e1068a 0x19d4045c4eb063e)))))) (q (q (q (q (q (w 0xda419a849704ba 0x13ac18f83390652 0x8062af80bf0a62 0x1a1412ec1df00f9) (w 0x1a2434383df06b6 0xd8c2af80bf0402 0x13ac18f833906d2 0x22c03e8684817f)) (q (w 0x13ac33a81df0672 0x7e4264408b892e 0x188c3378687043a 0x16141b8808a8403) (w 0x804350408b817e 0xce42c2837f0116 0xc7c3f68369066a 0x2fc2f8858b0652))) (q (q (w 0xe1c44f408b8822 0x96c12586b507c2 0x1a8c344878505f2 0x2fc2c5808b0d76) (w 0xd8c19a8339063e 0x22e1b484930652 0xbe4125825d0d69 0x165c2c586bb0d46)) (q (w 0x2740f88610817f 0xc5417e81df0992 0xda405f84110b16 0x13ac18f833506c6) (w 0x9b604585970be2 0x192c100837f0b09 0x2fc208826d0d42 0x22c2cb858b0be2)))) (q (q (q (w 0xcd419c831f09d6 0x3a2045c36906c6 0x2fe344869703b6 0x80634780e90d01) (w 0x1a12136c7950a95 0xf7c1ad869301d2 0x8e40a342f78402 0x1d40ab82791126)) (q (w 0x51e2a5826d00f2 0x12cc24b80bf05ee 0x19fa11cc31f03a6 0xbdc13cc1d503b2) (w 0x11cc11c807d017e 0xc7c27583150906 0xd8c19a83390656 0x9943ae40bf8116))) (q (q (w 0x1a1a11cc35d06be 0x8e417bc69501d2 0xf4c17b435b8402 0x2fc13c820106b6) (w 0xcd419c831f0116 0x2122045c32906c6 0xec1af40bf86de 0xee16387310856)) (q (w 0x99c0aa809f05f9 0x14a42ab81d10a12 0x185c340834b0182 0x16fc41682cd0076) (w 0x81c24b855f0afa 0x2b41a2836f0116 0xce419a83cd017e 0x1614275831f0656))))) (q (q (q (q (w 0x7640e6403b86de 0x30409d855f017f 0xec35086870496 0x81c19a8339063e) (w 0xe6433c403b8116 0x1a1413287850b2e 0xce401d869f0d66 0x159c05f403b866a)) (q (w 0xd7c344859f0182 0xce41cc858506ee 0x2fe0458207066a 0x27c27b853b0231) (w 0x354069864501da 0x1b642b285350a56 0x188c325804103b2 0x1aec3f7837f0182))) (q (q (w 0x1a8434385850732 0xcd419c831f017e 0x8e205fc08b040e 0x3434386810796) (w 0x18b40e981d9096e 0x2b41a28491092e 0xec05f855f0b2e 0xcd419c831f09d6)) (q (w 0xee04582070656 0x8740b1817902c9 0x158c1bd858b0a8a 0x54431484d50abe) (w 0x199c02083d703b2 0x81c35586430c36 0x1a0c19a869d0116 0xee195803b0672)))) (q (q (q (w 0x124424b821704d9 0xcac19a838307c2 0x6205fc03b0116 0x117434483d9081e) (w 0xcd419c86810d0a 0x199200cc03b0226 0x1b64067855f1082 0xce400c81d908a2)) (q (w 0x22c103832b066a 0x2fe05f803b0226 0x3b601d81130621 0xec05f84eb04b9) (w 0x1f0c3c8869e8277 0x704099815910f6 0x124c00c84c903e2 0x77c2fe80ed0e72))) (q (q (w 0x17342438483089a 0x85c2b78219001e 0x1b6c2c485490116 0xbf42c685f50b1e) (w 0x44c19a84eb017e 0x55609d831f0076 0x166443d87850d3d 0x13242fa80190b6a)) (q (w 0x4cc0ac87c304b6 0x2740e181c503e2 0xcd439c849302aa 0x4ec08985fd01da) (w 0x120c22680bf03be 0x86400785cd090e 0xec04582170ade 0xee214801989d6))))))) (q (q (q (q (q (q (w 0x201c26487e508a5 0x88c17682d107d2 0x7dc2d184b90322 0x136c02b85fd08e6) (w 0x1a4c00c84eb092e 0x86400782070076 0x15e10b856f001a 0x1a1435481d7019d)) (q (w 0xb54091813d0bd6 0x15c17082df089a 0x8642b7800f001a 0x13ac24b8207042e) (w 0x15e01d86930032 0xa0422685030d65 0xd8c35a84eb00f2 0x1fac2df408b80ae))) (q (q (w 0x1ad435985eb0eaa 0xaec08e800e817f 0x2fc286844f019f 0x22c02b836309b2) (w 0x642d183cb0856 0x1543aa40bf89d6 0x1acc2f580c102a2 0x2fc3c783150d52)) (q (w 0x6441e581d30d0a 0x13ac24b85a30972 0x10ac02b83630032 0x17ac2c2836480ab) (w 0x15423983150d66 0x15602b83630d6a 0x1acc33c81511121 0xb42fc84c8817f)))) (q (q (q (w 0x1a7c020832501db 0x1a1406080bf0a1a 0x17f425c819103a6 0xd4c23981f70d52) (w 0x22c02a84e109ba 0xec349805706c6 0xee00c84eb092e 0x156402083250059)) (q (w 0x6d41b885e70d46 0xba2016c0c10bfa 0x216422e40558032 0x64275802d036a) (w 0xec08980470bfa 0x15e37e86ac805b 0xf2c0e98055005a 0x11cc2d184b90a1a))) (q (q (w 0x137403c807506a6 0x13ac24b828109c2 0x156089803b0032 0x154436880991079) (w 0x17f40da83710bce 0xec00c85a30796 0xb203ac3030226 0xd5c2e383cb07ca)) (q (w 0x1d423984db06b2 0xc0c10384eb092e 0x1dd4347402d80aa 0x168c28683cb0dba) (w 0x13ac01680070d2e 0xb6089803b0032 0xc0c016809904f1 0x75400384b8805b))))) (q (q (q (q (w 0x85c007407583a6 0xd4c035810f1112 0x1a442d1850d0c42 0x1ae00c84eb000e) (w 0x132c1a980370ed5 0x44c02b84eb0a1a 0xdc3a48056806f 0x154016807500d6)) (q (w 0xec00c84eb092e 0x17ac0da402d8226 0xf2c01d87930bfa 0x1bba01bc0190b46) (w 0x4fc1c985bb0ab6 0xec2f585fd0f26 0x12e40e983cb005a 0x642d184eb092e))) (q (q (w 0x1b7c33f402d8732 0x85c2b7403b8d1e 0x11cc02ac4dd09b6 0xb624b84eb005a) (w 0xb200ac01504f5 0xb600c84970136 0x1141a182bf0521 0xb841b080ab0242)) (q (w 0x1cfc0d4800f05da 0x125c239881d08c2 0xda022c4eb0032 0x26c00680450ca2) (w 0xb400c84eb092e 0x26c2258036801b 0x15bc2278019092e 0x2201bc02d001a)))) (q (q (q (w 0x1c022c5fd03ee 0x112c22785eb006e 0x36016800d0ade 0x6401bc5a307d2) (w 0x1ae03b810c80af 0x1124022c5eb0089 0x20740d4806b001e 0x34016801909d6)) (q (w 0x11203ac057000e 0x1c03a856f0896 0x3a022c02d00ae 0x113418a856f00d6) (w 0x642758045089e 0x33a022c00d005a 0x1364006844f089a 0x13ac00c8045005a))) (q (q (w 0x1142398036801b 0x215a006c00d0032 0x304076402d8872 0x1a1c2088041064a) (w 0xde35586a10d76 0x1161bb84110011 0x1ba402bc8710d2d 0x114035c6a30d12)) (q (w 0x118411881f1006e 0x1160fb804480eb 0x125c03583770076 0x30440085948077) (w 0x1a843438041064a 0x1d408b803b0d56 0xd5c10b84dd033a 0x1be41a283530ade)))))) (q (q (q (q (w 0x12e40e985a307ce 0x26c230839909d6 0x640068491092e 0xa5c11082e08077) (w 0x12e437c84db103a 0x125c00c800d0922 0xee01d839909d6 0x1ae175881f06b5)) (q (w 0x140c35180570d11 0x1be41a9806a80af 0x74c2d183e70796 0x124425c809b0732) (w 0x13ac24b8019001a 0x14c42f884c880d7 0x10419280c101aa 0x1aec34382d70822))) (q (q (w 0x1d60e980570d42 0x1ab435580450d21 0xb7c00a404580ea 0x138402287010ec2) (w 0x45c110811d00d6 0xf9c27584b90df2 0x124424b809b0b46 0x12141cc8019001a)) (q (w 0x21d415d40158076 0x1762022c3530e02 0x1322035c6ad1076 0x74c208862d0fca) (w 0x15c35d407583ee 0x1d4281869480ef 0x1384103806b00ee 0x74c37c82bb05c2)))) (q (q (q (w 0x11404d83990972 0xf9c01d8485002a 0x125c00684910b46 0xda035c4eb0032) (w 0xd5c0e9805705ae 0x121400a804500d6 0xf9c04d83990076 0x1be424884b90b46)) (q (w 0x6424b800d09d6 0x121400a804505d6 0xf9c37c83990076 0x6400684910b46) (w 0x64326401589d6 0x12442758015092e 0x12a4403400d801a 0x128438783310192))) (w 0x661f08720802b 0x2034216800d0d7d 0x3787ca 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2028429149014349121198275170451460),(3,16712114228),(4,7248560188),(5,1040437),(6,2089209),(7,13825851550),(8,188022394642463),(9,89620802109591),(10,69823915659919975909998745),(12,9187577556774311207108),(13,136904768684213),(14,145140366901257),(16,250086859961356359794186911750),(18,1396185707231567897),(19,14094708658575849750559),(20,140204511797483),(21,1121526615115612389),(22,14462747309973788819462),(27,9187532519126755827819),(28,968380583385440407),(30,7971764432618747155669478375735300),(31,576530578674647127),(33,1144040764491366424),(34,77380661267709590159032480),(35,1638537),(39,15089778950057228369924),(40,15906611389),(41,9150548884762573602886),(42,1153061709118619886),(44,26598434238008628525301768),(46,13020446739),(48,13691617436),(52,14942214005766452543494),(54,186921876103193),(55,873797844385079445),(56,131407411994782),(57,1112492474403037348),(61,69824827269145),(62,1153058409308528824),(67,16644866153),(68,186922882932809),(70,9002857885867424759845),(71,9408965506706834014406),(75,1878015339741216787),(77,136905708208309),(85,1148539965267378329),(86,103371643980128195497885783),(87,873797844385112213),(89,107212853936277),(90,1720445434923302959),(93,26599578071266229970165768),(94,391846156688597017),(99,71939609631197679930515607),(101,8634040106776013955173),(102,1541626553982344917482255098626052),(104,20804206599),(110,139654621200512),(113,138005353332841),(116,48382270152729),(117,572017632393019454),(119,186922413137991),(120,604183957590916937946605330585),(121,172626144370714),(122,576530578540257342),(126,170428060672031),(127,75566866777479716114153634),(131,188022797295641),(132,1927017100693637863179502787624964),(133,130869688240410236721250326),(136,492746814049863046870769224268059196309508),(138,1144042963514851454),(140,158331889238044),(141,4382581011548450427458792370138170240649969668),(146,1342130966160039973),(149,1130531065322725577),(150,11678343335),(151,75567051303468347809915043),(152,9076870067985376157862),(156,195719848337453),(163,41377211445752870247285719045605228724),(164,125356406513826),(169,1612349146718330915),(172,11678310565),(173,131407075926178),(174,1896048432230342692),(175,1720445434923409502),(183,14462675243585872461830),(185,427412432859333708664956366552239777562628),(187,1026938371308290143),(192,11544125607),(193,4722938500502709403695),(194,11879694501),(197,9003056068993060733101),(198,13826089157),(201,136353804386393),(202,576517933686865988),(203,188022797295623),(204,126941269622481847776002086),(205,1153024871049240736),(208,1153061708111732943),(209,9076843046387410395307),(210,24025849959),(211,628947897529000667961380946118),(216,11437445250892131926038),(217,9076843046386672246963),(218,486445941139456053),(220,1531271706625613849),(223,846777897163456660),(228,16711868597),(250,169328549208093),(258,13758865588),(263,210015311880239),(266,170979897147417),(269,4722938496653009002521),(270,841821291233733168532583137284),(271,1720445434923245630),(274,9261305982423756513475),(275,1540300897455366166),(276,999920078052524221),(278,1153058410314768537),(283,30830375736082308503060484),(285,71335294344899594626162860),(286,9076865566584973615307),(287,136904701567177),(290,1153061704957296799),(295,11953940561512800755778),(297,604186074354943536045881655452),(299,112163609419970),(300,1117019713328840793),(303,17115291237433247915540746219387142148),(305,15533302549721576448053),(308,2089303612203088261587729672962052),(309,12027664488512367419458),(310,40878710352803456243501419556895097006),(314,70375522770997),(316,12080840761),(319,1121532112605642854),(320,1153061708312854702),(321,257518127749484415953385586710),(324,111527244178577625526616072),(325,12101964889459450740753),(329,564533605090672458328319442972),(330,140204511649967),(334,2170403532500891916573695763595268),(339,74357940971377536163160267),(344,15200603549482059644996),(347,136905573982361),(349,9445732883617648541856),(352,604184865392230410178604187812),(353,1121531563521933496),(354,1720445434923196495),(359,140202699579566),(361,1661898639767617623),(376,121509458256066),(377,67103352950438944593789081),(378,1144039663100477547),(381,55530236583961),(391,12581165904211053412405),(395,128654940938292),(396,1144042958414012440),(397,9002929941811993870489),(398,5192928279894472835220511044911254),(407,1153058409308414153),(413,1121531562515046553),(448,122105418950243317287764002),(451,9003056068991315779747),(453,9003074084491283210436),(458,1603418372179566597),(459,1603340847951945733),(471,70375925547076),(473,1612345848116297735),(477,9187591056575996043400),(481,75566534736084739202343082),(483,195719982784548),(484,609138438938087854518849495198),(487,1747605571219095556),(510,25502244924),(512,9224435015574619766949),(514,1071986469458493610),(515,316951037510582242058508509222),(544,1720445434923376719),(554,9445881521099734081711),(560,140204511772831),(561,576521232691560528),(562,13577380159482854441008),(567,3539042),(568,27985240131),(570,14832730301),(594,4722938500501367087126),(595,102768066297849342734139445),(597,14430134434),(606,1153058409375531192),(607,2973794),(619,1153061708111863998),(624,1153061708313116862),(625,14610172612439680614406),(626,70375992705098),(633,14351864145614343290884),(634,195720251220041),(635,14499438098204019703812),(636,14499483139698522718212),(637,14647012050793696116740),(638,14942159955973048942596),(639,14794631044877875544068),(641,876647),(643,3383394),(644,3514709),(645,3547433),(646,1153058410180960457),(648,14315015698961427202052),(649,579387977797812130688010534940),(650,5192925807944067360082699003871319),(651,75566571647587285130903714),(652,1860000941231734803),(653,14351918195407746891782),(655,1603340298196131876),(656,1932058535269662739),(657,9445881505704222269647),(658,1121531563521802424),(659,3448930),(660,3506274),(661,3514711),(662,70375522975812),(665,3449113),(668,3514715),(673,3449129),(676,3383639),(677,40878710352803456243501419556895096998),(679,3547451),(681,3416373),(682,3449141),(685,3547445),(688,3449143),(691,3547447),(692,3383611),(693,3416379),(694,3383643),(696,3416411),(699,3252551),(703,3449161),(704,3514697),(705,3219787),(706,3416162),(707,2547810),(709,3416405),(710,3449173),(712,1153024871049298080),(716,3449175),(718,9445579743635849846933),(720,136905708339381),(723,8781708652006201671846),(726,40878710352803456243501419556895096871),(727,13020602547),(729,3416421),(730,3449189),(734,130307900350620),(736,3449191),(737,3481959),(741,3481963),(746,3481969),(747,8590975029),(749,188570002571286),(750,115763650284169736538292312),(751,3121250),(752,12080996517),(754,9187577554023518503065),(755,169331569131573),(758,1724939137402593378),(760,3416445),(761,70375522631733),(766,15705342061),(770,1044962120633442483),(771,210015311880286),(772,9187577526534184140948),(773,9076843046387410583714),(775,107603769945659106587902020),(778,1153042464846192793),(780,1121523316177961144),(782,1720445434923434071),(783,564530883937658145445458984988),(792,9076838540037124382759),(793,1035945570563047519),(794,1612358492768501863),(802,188022327074841),(806,9445854497302812229785),(810,188186834870868058884301438980),(812,2576059161281805723769204740505604),(816,3837174989803856510984),(820,74357498236005667501809827),(822,170432825589798),(824,12544930002085792956469),(826,1153058410315186357),(830,1612349146919665767),(867,136354878750825),(868,14462598659850004201478),(869,1582191371073917402547305542893572),(870,1040453574143393993),(871,210015311880302),(873,9003074083389556826275),(874,170428060786710),(875,170431215026232),(880,9224435015574619676847),(881,9076843046385531347107),(882,76774685436608919787814985),(883,186922815627289),(885,3383655),(887,169328549208100),(888,127242689393615866515603464),(889,1540287703315832911),(891,1720445434923180094),(892,1153058409308528856),(893,3383679),(894,58830650540085),(895,2793801),(897,1044961019980849315),(899,196266382622740),(901,60480119693410),(902,9445854496202495287497),(904,1121531563521933528),(905,1121531563521933527),(906,136905574121687),(908,1153058410315055285),(910,17047683201),(911,2924841),(914,576493741410787348),(915,4722938496653076389961),(916,576530578674532412),(919,1531279404549349396),(920,1612347497383649353),(922,9003056070092773687460),(923,569483248557709473859642834972),(929,70377267904572),(930,104576031423259203002744836),(931,23958585412),(933,4722938500499622002726),(937,1121527164602982598),(940,1153058408234393753),(943,576530578674647134),(947,25502416949),(948,25502417003),(949,9445881521099197104343),(950,1144040764491595828),(953,9445881521098995851486),(955,8590819426),(956,70375522893897),(957,1071985918092066983),(958,13691756725),(959,486445941139456068),(962,1540278906216038425),(963,1121524415688654920),(964,3121521),(965,4722861938209263845436),(966,1540300897455366214),(972,210015311880295),(974,562167573737104751929296164252932563320836),(975,13134568226422339960885),(976,136899466543240),(977,28253708355),(978,25502416997),(980,1040449724778717363),(981,1144042963514286180),(983,13134568226422340001828),(984,1333122668064702481),(985,74357719596936201283944610),(986,486445941139456036),(987,139653681111143),(988,14499595759925105573892),(989,9003074085041173471396),(990,1144042960293060660),(994,1765453939110707206),(995,186922882736147),(996,9187541525778134745252),(1002,963883583378350277),(1003,1071983720276877513),(1004,99135754527523827993837593),(1005,136355147186275),(1007,1121497472553877640),(1008,1657395038999347245),(1009,1144031966519083097),(1011,9445854487954076975157),(1012,9002929941811993804948),(1014,188022394642439),(1016,13624737989),(1017,10921499369529458204689),(1018,1657395038999347217),(1020,195720251220021),(1021,139654621610212),(1023,13577380159482653089872),(1028,9187577530382676279444),(1029,24764219500),(1030,128658296529007),(1032,136905707921561),(1034,576530578674221094),(1035,1035926880543309951),(1037,139653412823142),(1039,109961364054103),(1040,117661167190105),(1041,579424855053383284955158495288),(1042,8523413693780387553451),(1044,16712007833),(1045,576530578674647102),(1047,99139296374458968636465169),(1049,1121532109519233172),(1052,7969853728537095381128),(1055,140204377227455),(1057,170426852646934),(1058,170430141087769),(1059,16644472889),(1061,1144039663100477509),(1062,1540287703718486089),(1064,76774685562724004548542520),(1065,6913040437),(1068,1121513965563879560),(1069,1144040764491874390),(1070,1153058409174081720),(1071,15906717853),(1072,15436677225),(1073,169328347742233),(1074,130307833176236),(1076,139653681234023),(1077,136899466543252),(1078,1153061708111790255),(1083,9076843046387410657446),(1084,9371972920122736312446),(1086,10921499411314121310225),(1087,1144045712696787135),(1088,1121530463137636505),(1089,75264192591709439994003618),(1090,1053952272491208776),(1098,136354744303685),(1099,10920940922625908408328),(1103,9187523510829869220002)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478963,get4 s2478963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc01dc00d0d85 0x1afa01bc3e5101a 0x15e406800d0f6e 0x27434681e30fbd) (w 0x212c17c8301064e 0x1ae27a85b90a12 0xdc02386a70f56 0x34217805707c2)) (q (w 0xee274803a80eb 0x3436181c90195 0x1a5c0ed85f280ef 0x1de01d86b500ee) (w 0x1a8c40882750d2d 0x1a2424c803b0d6a 0xf8401b807500ee 0x15243c2403780ae))) (q (q (w 0x1b9c3a9858904b6 0xcac44286ad1046 0x76c406842b066a 0x10bc26583190f7a) (w 0x17d42aa886280eb 0x17f43d584c3027e 0x203427880750df2 0x1ef421783190076)) (q (w 0x203424c85a10996 0xdc414403b806e 0x1524113403b8076 0x124438a40758b12) (w 0xcac25e4077806e 0x1a6a045c03709e2 0x266353868d05f6 0x1dc01d800d0f56)))) (q (q (q (w 0x22c0f1823f03be 0x2114358407780ae 0xe8c09488828117 0x9b403c87d4817f) (w 0xe0c3a983c1017e 0x1e624c82f50922 0x1ef403c87e70229 0xdc21584f10b42)) (q (w 0x3436180570932 0x1b0a01bc0770076 0x11c03540578ed2 0x1ae35c83e50d4e) (w 0x1ac03bc8690d7d 0x6d434d406b8d86 0xdc419a801b07b6 0x13d4193874680f3))) (q (q (w 0x1a3403c86a71096 0x104435c806b1052 0x20cc2d0406b8d86 0x19c417e869b013a) (w 0x20a434686b10646 0x21dc28a812e80f3 0x9fc1c1860b034e 0x1b0c35387310d7e)) (q (w 0x32e24887150d62 0x33e3f3801b0d35 0xc2c12d80cb066a 0x1e42c486eb0a92) (w 0x1a3435883230182 0x1e624888290e2a 0x1ac03c83e100ed 0x15c27384c903e2))))) (q (q (q (q (w 0x1afa02bc6c30822 0x17043618499034a 0x1682035c0570bea 0x1afa03bc06b07ce) (w 0xf7c2d0867d07c2 0x1b0c01b80770d4e 0x1ac02b85f50b82 0x26c19a884a80ef)) (q (w 0x1ae41ed860f00f3 0x17d42da806b00ee 0x1b4346406b80ae 0x16341318491056e) (w 0x13c43f3406d8d36 0x1fe435c40778d36 0x1a6c2da80770197 0x15c2fa806d0d4e))) (q (q (w 0x32a036c6c300d6 0x1b0c35384f10fce 0x1a6c02b85f50b6a 0x904253407780d6) (w 0x1a6c2a580bf1052 0xe0c248827d0d62 0x1cc435f827f07c2 0x1b4358807704c6)) (q (w 0x17042c686c30822 0x1ac34d80570bea 0x1ae169846a80af 0x100c20482db0549) (w 0x1f7c147804680db 0x18407c80f706d6 0x8cc1178205030e 0x1de41481e30246)))) (q (q (q (w 0xf9424c85a10d35 0x8fc0fb88508197 0x6dc1f281d51052 0x13c406740cb8196) (w 0x1afa067c33507ce 0x33c35c80cb10a6 0x7c404683c681ab 0x141c2fa84c90b62)) (q (w 0x1c640ef84810a4e 0x354003869b0836 0x33c35c836f066a 0x23627880cb0d7e) (w 0x1f1413082e50505 0x7341b9837509ee 0x3043bf80bb042a 0x19ec317865703b2))) (q (q (w 0x1ac4192804107be 0x106c1c7849900f2 0x1e604686a70d1a 0x1e435f836f0dc9) (w 0xe3c43c808d0d4e 0xc3c34d4079811a 0x126404e809b05fe 0x212c3f183e90fbe)) (q (w 0x1e419c882903c6 0x23435383df008e 0x1c1a03cc41b071e 0x78c3ef87af013a) (w 0x23435383df008e 0x72434d813f0836 0x1e40e4809900f2 0xeec25c4079811a)))))) (q (q (q (q (q (w 0x234023833903c6 0x26603c86b90922 0x1e142cf85670115 0x22e358826502a2) (w 0x2fc0cf87f10785 0x168428a854b04da 0x22c35f849907c2 0x1e435c83850922)) (q (w 0x1a9c04c868d00ae 0x1a6a02bc6b1011a 0x1a3419381c901d2 0x74c04686a70132) (w 0xcac24d84910972 0x13c403c86b900ae 0x1e60fb872480af 0x1df4045c0af1011))) (q (q (w 0x16ba046c4230b7a 0x124438640998c0a 0x94403640af87ce 0xe7c1ce85e104aa) (w 0xcec40b406d870a 0x15c015806d08f6 0x1432036c3e70922 0x1b424880bb89e2)) (q (w 0xa34046838a80db 0x26430c889f04de 0xf9c0ef87030922 0x1df40458060811b) (w 0x51412a82510476 0x234015839f073a 0xf9c24881df0e06 0x13a4036408b870a)))) (q (q (q (w 0x15a036c08b00ae 0xfc348408b89d2 0xec05785d7062e 0x13c4045806d00ae) (w 0x6e19a801a8077 0x1ee201dc3e70076 0xfe29683010126 0xfc15582470541)) (q (w 0x10ec08186c90b06 0x163426784d3016a 0x130c2f786fb0bea 0x13a43d2403f8836) (w 0x11c407384f280db 0xf3c19f843502a6 0x65c036866b0d66 0x17042f88571072a))) (q (q (w 0x18042ff85b50b32 0x216c1e584e90c0e 0x6c42d834900ae 0xec02b81c90176) (w 0x41c354406d8926 0x662046c1770d0a 0xb2c19e40b582d6 0x109a065c26b0592)) (q (w 0xd0a067c39d0316 0x19ea06ac05f00b6 0x1d9c074c00d09d2 0x19ea076c6770be2) (w 0x13a426340f7801a 0x15a07cc5f103ee 0x3e607c8103801a 0x436329862b0d95))))) (q (q (q (q (w 0x127c0d08461001d 0x3a087c4c109de 0x13bc02a84610892 0x5bc19f41138982) (w 0x107c01e865503d6 0x7dc23884c902fa 0x3b42b8856b0be2 0x1614093862b0ca6)) (q (w 0x154c37780f90d5e 0x12742218054807b 0x1af208ac4c109de 0x3e43608115007a) (w 0xf60fb85f107fa 0x1b04087c86d021d 0xf41a984c90822 0x3e427785f103ee))) (q (q (w 0xd4c277810e807b 0xf60ea803c821f 0x44e27784550225 0x17c40fb871d098d) (w 0x11a01ec03d01f2 0x36606c80db066e 0xe140a28495073d 0x49e30e8642822f)) (q (w 0x19da097c3e10ced 0x45433d413b8932 0x15f42c5872e827b 0x556331882f013a) (w 0xf2c1f281330c12 0x13a4014805682c7 0x15f42f8841b098a 0x58c243882f03e2)))) (q (q (q (w 0x58e1e583e50cc6 0x19ea0b7c82f0cc5 0x106c23684e90052 0x15fc2e98083010a) (w 0xf941e5848702de 0x4cc0aa81c68053 0xf2c3d881630052 0x19c024812f0c3e)) (q (w 0x12c026806300ca 0x20ba014c67707ca 0xa40aac5470b02 0x124097861f0796) (w 0x134031806500ce 0x19dc1f286630096 0xa40aa887c8053 0x124097861f0796))) (q (q (w 0x134031806500ce 0x19dc1f286630096 0x15042a985e68053 0x187c1e5865f10fa) (w 0x1940338049025e 0x26c025804d00c6 0x4ec33b8029063e 0x198c18f882e8053)) (q (w 0x11b42e9857f0a4a 0x3402b841b09d2 0xf2c041808507ca 0x187c01481d30276) (w 0x1940338049025e 0x19dc025804d00c6 0x119c12d86308053 0x142c2e8828502c2))))))) (q (q (q (q (q (q (w 0x16e42dd85b30b02 0x198c20d824b0f3e 0x21400383e5027e 0x19dc1e5808300fe) (w 0x4bc30f813b0052 0x18c02680490096 0xa61c4806700ca 0x1304097c5d700ad)) (q (w 0x1024222818c82ab 0x19dc1c481550806 0x5561cd867701d2 0x11a407cc0f90ba1) (w 0x10ac221805709d2 0x6405f840d0782 0x21433b84910932 0x55401483890106))) (q (q (w 0x119a00cc65f0bc2 0x12641e0842b01f2 0x21420d83db0cee 0x4a401483890106) (w 0x12c00c861f0292 0x194031804d0092 0x4b200cc65f00ce 0x2fe1c480290346)) (q (w 0xe7c07cc4910ced 0x64014838907fe 0x4a405f83c08253 0x19ea05fc0290712) (w 0x8f420584c10016 0xa41c48491073e 0x11a2005c0190cbe 0x103433d84e91016)))) (q (q (q (w 0x2c1cf842b0886 0xe2404180850922 0x2fc33b80190052 0x3b42e8400b8276) (w 0x13a409e40198cbe 0x106c1ed801908da 0x214025800b0c3e 0x194031804d0092)) (q (w 0x19d2005c08300ce 0x12642d040198932 0x2e00580290cee 0x8b2014c2410515) (w 0x214208878b09ce 0x198c01b81f107be 0x144c0f085e50382 0x134032804900c6))) (q (q (w 0x124c24c804b00ce 0x19aa05fc00b0cee 0x103420783cb0f76 0x20c04284690fea) (w 0x14cc0ec80d681db 0x27403f80810ba6 0x3b205fc0bf0cb6 0x1240318513006e)) (q (w 0x12c033804d00ca 0x19dc249800b017e 0x2fc18f809a817f 0x182433b80e90932) (w 0x1f2204dc6770926 0x1034149838307c2 0x194031804d0092 0x6e433340bf80ce))))) (q (q (q (q (w 0x20a438a82410cb6 0x19ac1f084910e6a 0x174c2da858d0ff2 0x20c042803708d2) (w 0x2c28980bf01d2 0x134032804900c6 0x26c32f804b00ce 0x1fcc38f87f88137)) (q (w 0x134024804b0c3e 0x2fe033806500c6 0xea04dc09b0ced 0xa206bc677001a) (w 0x103437c839d063e 0x174c235846709ce 0x2142a385430b02 0xa61f083830106))) (q (q (w 0xc7c12d82890fe9 0x1f425d83c509ce 0x1ec40b081d30296 0xf8401b83df0052) (w 0x35c33186770932 0x1fc042838301f2 0x26c099800b0106 0x74c24c82c281af)) (q (w 0x174c2da851e81db 0xf2c01b840f08ce 0x4cc041808501da 0x144c06b861f0136) (w 0x19402480630016 0x3b60258067009a 0x1ec42a085b30a3d 0x19402480630a26)))) (q (q (q (w 0xf6c0258067009a 0x26c09980ed01f3 0x19c02480d70c3e 0x12c026806300ca) (w 0x75407c40ed8016 0x4cc00580ed000e 0x12406b861f0136 0x134031806500ce)) (q (w 0x204204dc6770096 0x75432f86770902 0x76432d40d78136 0x16d427a40d781ae) (w 0x198c20784670ba6 0x1f41e583e50c3e 0x20c04281df0032 0x19402480630a26))) (q (q (w 0xdc0258067009a 0x19ea00cc6770016 0x173c37d86cf09da 0x19dc01b841108d2) (w 0x2c2898083010a 0x134032804900c6 0x64273804b00ce 0xccc2d681648033)) (q (w 0x2fc30c83e10052 0x2c289808300fe 0x134032804900c6 0x11e4245804b00ce) (w 0x197c06b809b0902 0x198c01b83df0032 0x11e400581e31102 0x2ec33140298136)))))) (q (q (q (q (q (w 0x2ee04d847907be 0x119c2e980c10de1 0x21437c8411063e 0x13c4041807f0102) (w 0x20438a86668103 0x2ec01b80bf07c2 0x2c28980290cb6 0x134032804900c6)) (q (w 0x26c23c804b00ce 0x19dc00c865f01ae 0x1fc0ea88968017 0x13400587370106) (w 0x19402580670092 0x1cdc1ea854300c6 0x19c024804d0016 0x6603180650096))) (q (q (w 0x174c235843501ed 0xf5404180850032 0x124026800b0e6e 0x18c032804b00ce) (w 0x72432f401981d2 0x10d403540198032 0x20c042800d0cf6 0x19c024804d0e6e)) (q (w 0xf5403180650096 0x124026800b0e6e 0x18c032804b00ce 0x19dc00c866701d2) (w 0x6627780448017 0x5625582730029 0xa63e380c300e9 0x134a024c32d0155)))) (q (q (q (w 0x40a025c33f03ca 0x10d432b404d8692 0x170c1da800d00c7 0x194c026830d0b36) (w 0x1360198031006a 0xc0c1d584e9024d 0xc342cc8601009a 0xedc01a80310692)) (q (w 0xc342cd85c3086a 0xd401980310692 0x195c0068652809b 0x13c4329404d809a) (w 0x159c0ea80d080cb 0x76431b40678b8a 0x13432186530eb2 0x19c31d81cf00ca))) (q (q (w 0x17142b380330062 0xb3a035c3b300cf 0x130426e876b0dc2 0x19c1da842b00c6) (w 0xdbc32786470056 0xd4035836d06ee 0x126c03283a90066 0xae02686430ca6)) (q (w 0xac05783d70c7d 0x134321865300ca 0x1341e88646809b 0x1264389402b8056) (w 0xac32583e10922 0xf7409f8660809b 0xc43ac863b03aa 0x1343238033005e))))) (q (q (q (q (w 0x192c278832f0c7e 0xbec31b40338056 0xcbc31f86470066 0x134015864b09e2) (w 0x13c424c87190c76 0xce195802b0c96 0x14bc026c5490fd9 0xbc01880a701a6)) (q (w 0x18c2d0863a80c7 0xac325849907c2 0x15ea031c0330c86 0x1361ec8287009a) (w 0x18c032c6470496 0x190c190802f006a 0xd402640638066 0xcc3218321005e))) (q (q (w 0x1f2026c6470496 0x18c0e9804d09e2 0x20a2026c02b0c96 0x18dc015864b07c2) (w 0xd41908065009a 0x1360198643005e 0x754053832301a5 0x6c414863b0c6e)) (q (w 0x190c01780310a5e 0x13431f83e50066 0xc3200dc02b0c96 0x152401880350692) (w 0x190c00686570036 0x3a00dc6530066 0x1642015c35106aa 0xcfa017c2350312)))) (q (q (q (w 0x1bec2b6815f007e 0x106c27284c30bde 0x145a018c00b0036 0xe406d4033802e) (w 0x2c3a2403580de 0x2c28840398036 0x13600584f8807f 0x13fa027c00b009d)) (q (w 0x2c03440638016 0x6c28d40658036 0x2c27140678016 0x2c36440698036) (w 0x6c279406b8036 0x1fe00d84fa80eb 0x13f2040c01b09ed 0x6c32c40838036))) (q (q (w 0x6c3dc40858016 0x2ae00581088137 0x82057c00b04d1 0x1e72010c01b0016) (w 0x195205dc01b0016 0x1f1205fc01b0016 0x12068c00b0036 0x2c1e740058036)) (q (w 0x6c005821c81a7 0x6c005825e81af 0x2c00d80cc81b7 0x2c00d811a819b) (w 0x2c00d829c81d3 0x2c00d811081db 0x6c005817281ef 0x6c005802c81f3)))))))) (q (q (q (q (q (q (q (w 0x2e005810c8037 0x210a016c34910b5 0x9940568681060a 0x2e406d410382a2) (w 0x1d2c01281b10426 0x186c34e868303b2 0xec40a983b50206 0x18042b085990b82)) (q (w 0x1e12012c151099e 0x54406081d90bb6 0x1d401f40db84ca 0x42619c83ba8207) (w 0x1664300808b0c0d 0x1b40238109015a 0x43624c849700ae 0x1aac21a84e90049))) (q (q (w 0x44440f810c8223 0x1b4023810910c2 0x126424d849700ae 0x46e30086ce821b) (w 0x2940d681ab0155 0x2240b286d7076a 0x150c2b085c105fa 0x764020811b0b1a)) (q (w 0x1a743418435064e 0x54404583490c36 0x1264430810d0c66 0x11c084849b00ae) (w 0x1aca086c49700da 0x217408dc81b0062 0xbf404e87df008e 0x15c319862309e2)))) (q (q (q (w 0x4d411b412783c6 0x27402381bd04fa 0xcf405b886b01be 0x15b42ad82270f1a) (w 0x49c2c485930a92 0xce431986230052 0x1ec343812303c6 0xa60ea80570d56)) (q (w 0xa419087870235 0x1a1c41486330c46 0xa602b86ab00f6 0x125c24d84990d2a) (w 0x176c083407b821a 0xb442d80430182 0x126c24c82790076 0x544086849700ae))) (q (q (w 0x20e403b402d80f6 0x434278849b10b2 0x10e01681e3066a 0x3542c8820508e9) (w 0x48c021828f0c2a 0x13c401681e31052 0x10d4012402d821a 0x2ec2c4402590c2)) (q (w 0x10402c82fd0172 0x1a0c1a78327014e 0xd2430d869d0d22 0x92021c151069a) (w 0x9e402180570116 0xb4023810900ae 0x126c24b810d00f6 0x10bc36040258932))))) (q (q (q (q (w 0x10041d2402d806e 0x42a01bc3850982 0x1ea42474059818a 0x15ca03bc4a10772) (w 0x5a4076404f809e 0x15c42cb407b82d6 0x10141de815a8117 0xb7404740bb8302)) (q (w 0x1dcc26b883f05b2 0x10ec035408f8982 0x42621e8182820f 0x42e20885f50985) (w 0x924173829b0561 0x941f08146821b 0x2cc02d859c8237 0x54c3f080d680b7))) (q (q (w 0x16342e085d50167 0x212093c6010c06 0x13c127408583f6 0x8c00f8300809f) (w 0x1c286876c8253 0x13a4097412d801a 0x1b402b84f1025a 0xee006803b001a)) (q (w 0xe0c1f087150235 0x46e1c1811a80db 0x1a0434383210e4d 0x1c9c34a412d8d06) (w 0x34014413b8d1e 0x4b405b87a08053 0xa421a821b094a 0x11c00680570276)))) (q (q (q (w 0x10c08840298076 0x10e34881d50d56 0x10c088c3390c99 0x3402b802509e2) (w 0x78c29240438076 0x10c014831f103e 0xec01283cb07c2 0x9418f8710825b)) (q (w 0xec08d80288277 0x10a014c12d0276 0xec08d802910c2 0x1694300804a8053) (w 0x15a021c00d00ae 0xa415b800d102e 0x1a4a014c03b00da 0xec34783270ef2))) (q (q (w 0x3402b85d70cfe 0x9427881110052 0x1c006812e8053 0x2440e640078052) (w 0x70402d85ae8053 0xd24018404b837e 0xbe4125869d00b7 0x1e942fa858d0252)) (q (w 0x2044410800d00ae 0x94003803b0392 0x2362cc808c80db 0xcfc26381e5043d) (w 0x2342d285f50c02 0x2044006805702ee 0x1c0e486a9004a 0x1664056406d80da)))))) (q (q (q (q (q (w 0x208402b83490086 0x3401d80251022 0x77c278806d00fa 0x1342021c0070392) (w 0x10d40938441010a 0x1aac34e861b0d06 0x48403082a90086 0x5fc02581450336)) (q (w 0x124c26384c303e2 0x72401d85a10796 0x3402b80251022 0x77c278806d00fa) (w 0x10d40594043800e 0x12e355869d0d06 0x4a402583490159 0x16342cc85c10baa))) (q (q (w 0x1f402185f50bee 0x168441083cb00da 0x77c40884f10392 0xec0068057004a) (w 0x3402b84e9000e 0x12042438054800f 0xc000804e801b 0xa7c14d80cc8003)) (q (w 0xe19f833d0126 0x2ba012c4950581 0x19c069403b8186 0xbbc30a4043841e) (w 0x13e226800e8097 0x121c006829508c2 0x152006c49d09de 0x13bc14a8461009e)))) (q (q (q (w 0x3f408c404f893a 0x1b604e80d880ab 0x9aa03ec7a90625 0x2161d883b506f2) (w 0x23614f829b0205 0xfd202bc0570d89 0xa0203dc3f700f6 0x1c363409189ce)) (q (w 0x2be00386b6815b 0xfaa059c0070d79 0x1c34540cd800e 0x3f6003869881a7) (w 0x1a92081c0070d5d 0x1c3604111800e 0x46e003862a8233 0x64a06ec00701b9))) (q (q (w 0x1c3fd4121800e 0x4a6003871c824f 0x21a096c007107d 0x1c44a4087800e) (w 0x14e0038052825f 0x38a09dc00704b1 0x1c3ed40e3800e 0x2e003800a827b)) (q (w 0x211a047c007011d 0x109408b4007800e 0x4fe24a8386822f 0x9120a3c48b0475) (w 0x1304089414989de 0x1601180048227 0xc72011c4130219 0x31401d410d859e))))) (q (q (q (q (w 0x3a61cb80e88077 0x6ca001c01f0005 0x177c263401f8902 0x9cc33480fe8297) (w 0x46207fc3e30706 0x125436941558822 0x1054209803e82b7 0x1040ec816482bf)) (q (w 0x58e091812082c3 0x31606280c30015 0x1ac073809b0a4d 0x10f4083409b820a) (w 0x5be43f83c8820f 0x5ce1308347060d 0x3da041c0830701 0x1f204ac0950202))) (q (q (w 0xbe203ec4a1091a 0x9cc2d34101855e 0x5e625f83f682ef 0x5ac0f7808d0129) (w 0x1a406881f30daa 0x57c040807f01f2 0x27c04b407580ea 0x38203fc0e70172)) (q (w 0x2360ee811f0162 0x25607380e50015 0xdaa04bc0e70015 0x12c088409f82c6) (w 0x2c608181210642 0x2a60ff80a90e49 0x1ffa05cc03d01f9 0x3860358107058a)))) (q (q (q (w 0x3e60fe814102b9 0x3a412680a30601 0x83c05480e1009a 0x16d42c680f9004e) (w 0x3f408d87a50bea 0x157c02b80af0836 0x21c05c85ff0ba2 0x45409e8506804f)) (q (w 0x106c01384c30bde 0x1bf408c4027815e 0x9c2738129011e 0x9e00380af01fa) (w 0xdbc20d81b501f9 0x2bc01380ad0166 0x23e082833c804f 0x212054c34f09a5))) (q (q (w 0xb3c17940858aee 0x9cc19886e3089a 0xf8c24e80150fae 0x2a610880a8802b) (w 0x372022c32d0089 0xec1da40ad8252 0x15842e081cf0077 0x107c17384628173)) (q (w 0x7dc1bb800881bb 0x3f408781550232 0x82c00d80b88013 0xf540a886d70412) (w 0xdec2fa80a30102 0x52c263807906f2 0x40c01e855f0236 0x3f40fb80ad0012))))))) (q (q (q (q (q (q (w 0xee0a9803a80f3 0xd14287884d0039 0x117c270806702ca 0x82c01d842b086e) (w 0x1b5c0e782070412 0x2f403c83d502a2 0x2408184ef0236 0x15040fb80ad0166)) (q (w 0xf42df85970abe 0x54022400981fa 0xd2c3d18074803b 0x46c0018135068e) (w 0x172c01e855f0232 0x17bc2b685690bee 0x40c05181f50dde 0x29c0698123003a))) (q (q (w 0x13242fa85550376 0x3f408a81f702aa 0x13bc0278485004e 0x1482001c0ad0012) (w 0x1c0014009813a 0x1e18f809e8007 0x763f8803304ad 0x48c0ee832d01bd)) (q (w 0x7ec26440278006 0xe74159801c8067 0x2dc06c401d8a2e 0x12429182ba8077) (w 0x13bc1a9832d0032 0x3c41cf40198246 0xc24a83e30716 0x11608a8128807b)))) (q (q (q (w 0x1d60d5814f0169 0x23401a85bd04a5 0x1c0c1c28495065a 0x1e60018123022e) (w 0x8ac0c785bd02dd 0xd440158825035e 0x121c00f807d00ee 0x1840a281c1091a)) (q (w 0xc25084950efa 0x1de24a8002803f 0xa03ec1dd0005 0x514001409f8286) (w 0x29e0e180028147 0xa056c1c70005 0x80c00140b58382 0x2f638180028173))) (q (q (w 0xa06fc31b0005 0x1fa400140e18efa 0x3c609d800281d3 0xa07cc13f0005) (w 0x51c001407380e6 0x4162d7800281fb 0xa037c06f0005 0x45c00140998132)) (q (w 0xd601a8002820f 0xa012c0250005 0x234001411782b6 0x2362f684ce8007) (w 0x73a08fc03300f5 0x3f406f41358b0e 0x1dc083839d04aa 0xde407540fd870a))))) (q (q (q (q (w 0x10d419f81e5017e 0x15d406540eb8236 0x17042b8804d076a 0x18042ff81fb06f2) (w 0x10d43cc87430e16 0x46c20f842102a2 0xf5413e80570252 0x1a2065c3030166)) (q (w 0xd3c10985c1010a 0x1d7c41585f5069a 0x4a418180cb0986 0xf5413e8057086a) (w 0x3aa034c0b302a2 0x108420f837b0ae2 0x1d7c04687290bfe 0x1a408183490c3a))) (q (q (w 0x15c21a812907aa 0x170408540698166 0x21608c83d50c6a 0x74c0ec807901a5) (w 0x10d40938129102a 0x236059815100ae 0x23203cc07d00f1 0x23603480cd008e)) (q (w 0x54404684070205 0xf4c02b84350252 0x21405980690222 0x1a605980570252) (w 0x4cc26481f100e5 0x1f428387b50bde 0xdbc089841b07aa 0x21603480b3015e)))) (q (q (q (w 0x34c0ec80c10269 0xdbc0878103010a 0x2cc0a88069015e 0x2360878068810b) (w 0xda039c19b00e5 0x95402582b50b7a 0x48c03980b901c2 0x13bc089807700fa)) (q (w 0xab40d58466806f 0x1400d800b0202 0xbe404086450de6 0x162c03f85d50a56) (w 0xde42af85630aca 0x54409a81cf06f6 0x48408d80c103b2 0xf5413e803701a6))) (q (q (w 0x7200dc103071e 0x44c24080df0846 0x41c069807d017a 0x6c08880cd01b6) (w 0x1dc1c2808d0206 0x1a405984c1010a 0x6c28181188037 0x4bc0ca401b8166)) (q (w 0x23c1a0401d815e 0x12e1d4801a806f 0xd040bb82990ef5 0xd1404d842b0d9a) (w 0x181c36781090dee 0x1bec2fa8087041a 0x11426185ef0ada 0x6c02b80af0836)))))) (q (q (q (q (q (w 0x16c08140698236 0x15c057804500d2 0x7ba02dc01b0236 0x153406e8125099a) (w 0x2c04980a1007e 0x1ebc180806700ca 0x15a41a6834f0272 0xc408485b50b1a)) (q (w 0x17d42f7837306ea 0x44409784c3003a 0x21c02283ed00b6 0x46c02b80af0836) (w 0x7600d81150036 0x10ac1cf840d1055 0x12843eb812b01fe 0x26403b80450712))) (q (q (w 0xc600d801d07c6 0x10342ee80fd01e1 0xc408180f5043e 0x1dc022838907c6) (w 0xbe2018c01b003a 0x34c07887d90dfe 0x182c120825b00f2 0x1dc1c480f9073a)) (q (w 0x4441ef8047003a 0x2ea02dc01b0942 0x1c401a80c70546 0xd600d805f0192) (w 0x8a420281710055 0x2d417887f10572 0x5c04f8117020a 0x324038801f006a)))) (q (q (q (w 0x48c03e80270006 0x7403b8389065a 0x834018805b008e 0x59a00bc01b00ae) (w 0x16342a180d7035a 0x7e08d804107be 0x180437b80a90085 0x20a013c11b0bea)) (q (w 0x19b40148243029a 0x3c40ec82fd05f2 0x741c783ed01a6 0x83401385610b1a) (w 0x6c025811b008a 0xc2de80168053 0xa4023801d065a 0x44402280270a4e))) (q (q (w 0x6c02b820d0062 0xbf405b806c8007 0xc0818321044e 0x149c014812300fa) (w 0x444013858d0b32 0x15c10680450062 0xe00d81150036 0xc08c401782aa)) (q (w 0xb4106882a803b 0xc00b80570252 0x9c24e801a804f 0xc09e87768053) (w 0x39c07b402b802e 0xfbc1f880370682 0x17dc2e5877706fe 0x743b485ef0ada))))) (q (q (q (q (w 0x1cd2016c0170236 0xf141d7824102b2 0x1f5c13980f1089e 0xf8c1c18077002a) (w 0xa400e801b0056 0x3544324015804e 0x13bc0788007007a 0xf8c04c838305f2)) (q (w 0x1e013801b0006 0x406180a10a31 0x1c1568005017e 0x17bc13e838f0fc2) (w 0x40c2fb85d50b1a 0x1e8c016846305c6 0x1ddc1bf87690bea 0x7408d802b002a))) (q (q (w 0x38c0274001802e 0x600d80270002 0x9dc08680130f65 0x13840968219042e) (w 0xd4c27780078032 0xa400d80010056 0xfda009c42b004e 0x7400b837f02da)) (q (w 0x34c0d680d6802b 0xd4c00081110092 0xb8c00a80270236 0x172c009846308ca) (w 0x17d42fb858d0baa 0x4e00b801d0ed2 0xfbc01b80970681 0x74219843106fe)))) (q (q (q (w 0xb600b87768057 0x17bc121856d0056 0x4441908769075e 0x7400981030002) (w 0xfcc07980ec8063 0x2fc19f83410696 0xb41be87e10356 0x44406e80130206)) (q (w 0x17bc2b685690002 0x172c00a85d508ca 0x46c01887690bee 0xf7c0884013803a) (w 0x139c000c0130002 0x9c006801a8027 0x6c0278026801b 0x52016c483002b))) (q (q (w 0x121400a403188e6 0x13d40788746806b 0x1b340888019025e 0x7400d80af06a6) (w 0x2201bc035004e 0x8405680c5017e 0x13240f8817b026e 0x91c12681330066)) (q (w 0x1dfc3da85290bea 0x10cc01b81030a4e 0x4f4057845b0862 0x5c00680310236) (w 0x260018001003a 0xcc076834b0071 0x17d40b5816907ea 0x149c0bc85a50b92))))))))) (q (q (q (q (q (w 0x2409e81030043 0x5c001811b003a 0x82c04b4009806e 0x1d201bc1e903da) (w 0x1a01cc01d0412 0x9c00987d706a6 0xea003c01b0052 0xc3403e812300de)) (q (w 0x1614029859701e2 0xc3201dc01b0206 0xdfc062802b0116 0x55c1a2803b06fa) (w 0x9c4096809109c2 0xa9c1df822504b6 0x10cc21883e30262 0x2421580070206))) (q (q (w 0x4c013801b003a 0xb401480150002 0x162000c0310006 0x74c02a80e50696) (w 0x29c29e806701a2 0x274031803f009a 0x132417e81f103f2 0x1624011855f0066)) (q (w 0x141c2c2846f0bea 0xc8421984310a4e 0x1c08180010222 0xc400680090856) (w 0xee00e80170236 0x7bc01981f90155 0x8c184830b006e 0x15b42cc854f0bf2)))) (q (q (q (w 0x3142d285a90a72 0xdfc1f8802b012a 0x444190803b06fa 0x10cc00381030002) (w 0x46c004842b0862 0x47a000c01d002e 0x5c00085c90bea 0x2b2011c11b003a)) (q (w 0x13240f88149030a 0x29403d85cb0bee 0x8c2c682fd013a 0x6407880d30002) (w 0x3c07d83530d9a 0x24003844d089e 0x5c013800d0062 0xd400d811b003a))) (q (q (w 0xd040f383f88047 0xcc26481f901da 0x16942e485f50072 0x46c00e80170002) (w 0x219415e83668057 0x2740ba80e9074a 0xbf406b81330482 0xac2c6801f05f2)) (q (w 0x4740ec802306fe 0x3c06980f101f6 0x113422781110032 0x2400383530d9a) (w 0xc401680030026 0x6c00e811b001a 0x82003c035004e 0x7400381030002))))) (q (q (q (q (w 0xcfa007c0170236 0x169401580e50696 0x2c200cc0070206 0xbc051806100a2) (w 0xf8c01e802510be 0xc8403e81230222 0x1c081800901e2 0x6c00680030026)) (q (w 0x174002400d805a 0x33c112809f0552 0x9f41f182a70e6a 0xdfc1be8009071e) (w 0x3417c8241001e 0x6c00a80190b1a 0xa401680030062 0x440814003803a))) (q (q (w 0x3400c8599000e 0x13243c48466800b 0x13407781f9035a 0x2c035830b0142) (w 0xdfc1be8001018a 0x2241ef82fd001e 0xc08881730b1a 0x16640038103001a)) (q (w 0x46c00b80050032 0x48c06c4001803a 0x72c06980b703a6 0x6ac0a7816103a2) (w 0x4441ef80010412 0x3417e809d0006 0x642c685430ac2 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h25 h27 h29 h42 h45 h56 h58 h59 h60 h62 h84 h96 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u93 := (R u29 Z1428 29)
  have u32 := (R u96 Z1587 96)
  have u106 := (R u42 Z2117 42)
  have u109 := (R u45 Z2276 45)
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u45 Z3111 45) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u45 (R u42 Z2070 42) 45) 57)
  have good : Claims4 f s2478963 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u96 Z1518 96),Z2747,Z3883⟩,⟨(R u7 (R u6 Z317 6) 7),Z1804,(R u121 Z2938 121),Z4020⟩,⟨(R u7 Z697 7),(R (R (R u42 (R Z2142 u41 41) 42) u46 46) u58 58),Z3328,(R u7 Z697 7)⟩,⟨(R u70 Z1089 70),Z2511,Z3658,(R u70 Z1089 70)⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R u96 Z1619 96),(R u62 (R u56 Z2768 56) 62),Z3926⟩,⟨(R u42 Z428 42),(R Z1875 u5 5),(R u121 Z3039 121),Z4107⟩,⟨(R u112 (R u96 Z781 96) 112),(R u42 Z2225 42),Z3386,(R u112 (R u96 Z781 96) 112)⟩,⟨(R u71 Z1150 71),Z2590,Z3733,(R u71 Z1150 71)⟩⟩,⟨⟨(R u20 Z161 20),Z1693,Z2823,Z3956⟩,⟨(R u27 Z484 27),(R u70 Z1950 70),(R u121 Z3142 121),(R Z4159 u60 60)⟩,⟨Z863,(R (R (R u45 (R Z2301 u41 41) 45) u46 46) u61 61),Z3509,Z863⟩,⟨Z1317,Z2642,Z3787,Z1317⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1751,(R u56 Z2879 56),Z3984⟩,⟨Z579,(R u71 Z2004 71),Z3261,Z579⟩,⟨(R u20 Z974 20),(R u112 Z2482 112),Z3575,(R u20 Z974 20)⟩,⟨Z1417,Z2675,Z3839,Z1417⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u29 (R u27 Z1545 27) 29),Z2751,Z3898⟩,⟨(R u71 (R u70 Z343 70) 71),Z1824,(R u121 Z2942 121),Z4027⟩,⟨(R u7 Z706 7),(R (R Z2193 u41 41) u59 59),Z3337,(R u7 Z706 7)⟩,⟨(R u70 Z1099 70),(R u121 Z2525 121),Z3707,(R u70 Z1099 70)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u96 Z1629 96),(R (R Z2805 u120 120) u126 126),Z3930⟩,⟨(R u42 Z440 42),Z1905,Z3088,Z4125⟩,⟨(R u65 Z821 65),(R u112 Z2254 112),Z3403,(R u65 Z821 65)⟩,⟨(R u71 Z1156 71),Z2594,Z3741,(R u71 Z1156 71)⟩⟩,⟨⟨(R u6 Z255 6),(R u42 Z1704 42),Z2846,Z3966⟩,⟨Z507,(R u7 Z1971 7),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),Z507⟩,⟨(R Z895 u84 84),(R u45 Z2394 45),Z3515,(R Z895 u84 84)⟩,⟨Z1321,Z2646,Z3805,Z1321⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1763,(R u56 Z2883 56),Z3996⟩,⟨(R (R (R Z631 u69 69) u93 93) u109 109),(R Z2033 u48 48),(R u62 (R u56 Z3266 56) 62),(R (R (R Z631 u69 69) u93 93) u109 109)⟩,⟨(R u29 Z1013 29),(R u112 Z2486 112),Z3589,(R u29 Z1013 29)⟩,⟨(R (R u29 (R Z1450 u25 25) 29) u61 61),(R (R Z2696 u84 84) u120 120),Z3861,(R (R u29 (R Z1450 u25 25) 29) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u29 Z1550 29),(R u62 (R u56 Z2755 56) 62),Z3904⟩,⟨(R u1 Z370 1),Z1847,(R u121 Z2974 121),Z4053⟩,⟨(R u71 Z730 71),Z2214,Z3372,(R u71 Z730 71)⟩,⟨(R u7 Z1118 7),(R Z2562 u58 58),Z3713,(R u7 Z1118 7)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1637 96),(R u56 Z2809 56),Z3938⟩,⟨Z459,(R Z1926 u46 46),Z3097,Z4131⟩,⟨Z840,Z2258,Z3433,Z840⟩,⟨(R (R Z1212 u84 84) u120 120),(R Z2616 u59 59),Z3775,(R (R Z1212 u84 84) u120 120)⟩⟩,⟨⟨(R u70 Z271 70),Z1722,(R Z2853 u120 120),Z3970⟩,⟨Z529,(R u71 Z1991 71),(R (R Z3233 u59 59) u61 61),Z529⟩,⟨(R u27 (R u20 Z907 20) 27),(R u112 Z2413 112),Z3563,(R u27 (R u20 Z907 20) 27)⟩,⟨(R (R u27 (R Z1348 u25 25) 27) u59 59),(R u20 Z2651 20),Z3827,(R (R u27 (R Z1348 u25 25) 27) u59 59)⟩⟩,⟨⟨(R u71 Z309 71),Z1778,(R u121 Z2930 121),Z4004⟩,⟨(R u70 Z670 70),(R Z2060 u120 120),(R u112 (R u96 Z3309 96) 112),(R u70 Z670 70)⟩,⟨Z1043,(R u57 Z2493 57),Z3620,Z1043⟩,⟨Z1481,Z2713,Z3874,Z1481⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z1570 96),(R u62 Z2762 62),Z3916⟩,⟨(R u65 Z396 65),Z1852,(R u121 Z3027 121),(R Z4060 u60 60)⟩,⟨(R (R Z763 u32 32) u48 48),Z2220,Z3380,(R (R Z763 u32 32) u48 48)⟩,⟨Z1132,Z2580,Z3719,Z1132⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u65 Z1670 65),(R u56 Z2813 56),Z3944⟩,⟨(R u27 Z477 27),(R u70 Z1944 70),Z3101,Z4152⟩,⟨Z854,(R u112 Z2268 112),Z3467,Z854⟩,⟨(R (R Z1291 u25 25) u58 58),Z2623,Z3782,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨(R u70 Z276 70),(R Z1744 u106 106),(R u56 Z2860 56),Z3978⟩,⟨Z574,(R u71 Z1999 71),Z3251,Z574⟩,⟨(R (R Z945 u84 84) u91 91),(R u112 Z2418 112),Z3569,(R (R Z945 u84 84) u91 91)⟩,⟨(R u27 (R u20 Z1383 20) 27),(R u56 Z2659 56),Z3831,(R u27 (R u20 Z1383 20) 27)⟩⟩,⟨⟨(R u71 Z313 71),Z1794,(R u121 Z2934 121),(R Z4010 u60 60)⟩,⟨(R u70 Z679 70),(R (R (R u42 (R Z2138 u41 41) 42) u46 46) u58 58),Z3320,(R u70 Z679 70)⟩,⟨(R u6 Z1069 6),(R u57 Z2502 57),Z3651,(R u6 Z1069 6)⟩,⟨(R u62 (R u29 Z1490 29) 62),(R Z2724 u61 61),Z3878,(R u62 (R u29 Z1490 29) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u96 Z1519 96),Z2748,Z3884⟩,⟨(R u7 (R u6 Z318 6) 7),Z1820,(R u121 Z2939 121),Z4022⟩,⟨(R u7 Z700 7),Z2170,Z3331,(R u7 Z700 7)⟩,⟨(R u70 Z1093 70),(R u121 Z2516 121),Z3663,(R u70 Z1093 70)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u96 Z1620 96),Z2785,Z3927⟩,⟨(R u42 Z431 42),Z1884,Z3083,Z4108⟩,⟨(R u112 (R u96 Z784 96) 112),(R u42 Z2227 42),Z3388,(R u112 (R u96 Z784 96) 112)⟩,⟨(R u71 Z1152 71),Z2591,Z3735,(R u71 Z1152 71)⟩⟩,⟨⟨Z163,(R u42 Z1695 42),Z2843,Z3959⟩,⟨(R u27 Z490 27),(R u70 Z1951 70),(R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62),Z4161⟩,⟨Z880,(R (R (R Z2380 u106 106) u109 109) u126 126),Z3510,Z880⟩,⟨Z1318,Z2643,Z3789,Z1318⟩⟩,⟨⟨(R u7 Z285 7),Z1752,(R u56 Z2880 56),Z3991⟩,⟨(R u45 (R u29 Z590 29) 45),Z2011,Z3262,(R u45 (R u29 Z590 29) 45)⟩,⟨(R u20 Z975 20),(R u112 Z2483 112),Z3577,(R u20 Z975 20)⟩,⟨(R u96 Z1420 96),Z2676,Z3840,(R u96 Z1420 96)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u29 (R u27 Z1546 27) 29),Z2752,Z3900⟩,⟨(R u71 (R u70 Z344 70) 71),Z1825,(R u121 Z2943 121),(R Z4029 u60 60)⟩,⟨Z709,(R (R Z2194 u41 41) u59 59),Z3339,Z709⟩,⟨(R u70 Z1102 70),(R u121 Z2528 121),Z3708,(R u70 Z1102 70)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u96 Z1634 96),Z2806,(R Z3933 u60 60)⟩,⟨Z442,(R u6 Z1912 6),Z3093,Z4126⟩,⟨(R u65 Z824 65),(R u112 Z2255 112),Z3408,(R u65 Z824 65)⟩,⟨(R u56 (R u20 Z1170 20) 56),Z2595,Z3756,(R u56 (R u20 Z1170 20) 56)⟩⟩,⟨⟨(R u6 Z256 6),(R u42 Z1707 42),Z2847,Z3967⟩,⟨(R Z521 u91 91),(R u7 Z1976 7),Z3211,(R Z521 u91 91)⟩,⟨Z898,(R u45 Z2395 45),Z3519,Z898⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),Z2647,Z3806,(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩⟩,⟨⟨(R u71 Z301 71),Z1768,(R u56 Z2884 56),Z4001⟩,⟨(R u6 Z638 6),Z2038,(R u112 Z3296 112),(R u6 Z638 6)⟩,⟨(R u29 Z1019 29),(R u112 Z2487 112),Z3591,(R u29 Z1019 29)⟩,⟨(R (R u29 (R Z1451 u25 25) 29) u61 61),(R (R Z2698 u84 84) u120 120),Z3866,(R (R u29 (R Z1451 u25 25) 29) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u27 Z1552 27),(R u56 Z2756 56),Z3907⟩,⟨(R u1 Z373 1),Z1848,(R u121 Z2976 121),Z4056⟩,⟨(R u71 Z732 71),Z2217,Z3373,(R u71 Z732 71)⟩,⟨(R u7 Z1124 7),(R Z2563 u58 58),Z3715,(R u7 Z1124 7)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 Z1638 96),(R u56 Z2810 56),Z3940⟩,⟨(R Z469 u106 106),(R u70 Z1938 70),Z3098,Z4147⟩,⟨Z845,Z2259,Z3434,Z845⟩,⟨(R u121 Z1251 121),(R Z2618 u59 59),Z3776,(R u121 Z1251 121)⟩⟩,⟨⟨(R u70 Z273 70),Z1725,(R Z2854 u120 120),(R Z3973 u60 60)⟩,⟨Z551,(R u71 Z1993 71),(R (R Z3234 u59 59) u61 61),Z551⟩,⟨(R u27 Z913 27),(R u112 Z2414 112),Z3564,(R u27 Z913 27)⟩,⟨Z1375,(R u56 Z2653 56),Z3828,Z1375⟩⟩,⟨⟨(R u71 Z310 71),Z1780,(R u121 Z2931 121),Z4005⟩,⟨(R u70 Z673 70),(R u121 Z2104 121),Z3317,(R u70 Z673 70)⟩,⟨(R (R Z1051 u69 69) u93 93),(R u57 Z2496 57),Z3641,(R (R Z1051 u69 69) u93 93)⟩,⟨(R u29 Z1486 29),Z2719,Z3875,(R u29 Z1486 29)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1586 u91 91) u93 93),(R u62 (R u56 Z2764 56) 62),Z3919⟩,⟨(R u65 Z408 65),(R u45 Z1860 45),(R u121 Z3028 121),Z4062⟩,⟨(R u112 Z772 112),Z2221,Z3382,(R u112 Z772 112)⟩,⟨(R u71 Z1144 71),Z2586,Z3721,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u65 Z1673 65),(R u56 Z2814 56),Z3947⟩,⟨Z478,(R u70 Z1946 70),Z3102,Z4153⟩,⟨(R u20 Z856 20),Z2269,Z3470,(R u20 Z856 20)⟩,⟨(R (R Z1292 u25 25) u58 58),Z2626,Z3783,(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R u70 Z277 70),Z1746,(R u56 Z2864 56),Z3979⟩,⟨Z576,(R u71 Z2000 71),Z3258,Z576⟩,⟨(R Z947 u84 84),Z2425,Z3570,(R Z947 u84 84)⟩,⟨(R u20 Z1389 20),(R u56 (R u20 Z2660 20) 56),Z3833,(R u20 Z1389 20)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1795,(R u121 Z2935 121),Z4013⟩,⟨Z686,(R (R u42 (R Z2139 u41 41) 42) u46 46),Z3321,Z686⟩,⟨(R u6 Z1074 6),(R u57 Z2503 57),Z3652,(R u6 Z1074 6)⟩,⟨(R u62 (R u29 Z1491 29) 62),(R Z2725 u61 61),Z3880,(R u62 (R u29 Z1491 29) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1532 u93 93) u126 126),Z2749,Z3896⟩,⟨(R u7 (R u6 Z319 6) 7),Z1822,(R u121 Z2940 121),Z4025⟩,⟨(R u7 Z701 7),Z2179,Z3333,(R u7 Z701 7)⟩,⟨(R u70 Z1095 70),(R u121 Z2519 121),Z3671,(R u70 Z1095 70)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u96 Z1625 96),Z2786,Z3928⟩,⟨(R u42 Z434 42),(R (R Z1900 u69 69) u109 109),Z3086,(R Z4110 u60 60)⟩,⟨(R u1 Z798 1),Z2232,Z3390,(R u1 Z798 1)⟩,⟨(R u71 Z1153 71),Z2592,Z3737,(R u71 Z1153 71)⟩⟩,⟨⟨(R Z188 u84 84),Z1699,Z2844,Z3960⟩,⟨(R u27 Z493 27),(R u7 Z1967 7),(R u62 (R (R Z3180 u58 58) u61 61) 62),(R Z4166 u60 60)⟩,⟨Z889,Z2382,Z3512,Z889⟩,⟨Z1319,Z2644,Z3792,Z1319⟩⟩,⟨⟨(R u7 Z286 7),Z1754,(R u56 Z2881 56),Z3992⟩,⟨(R u45 (R u29 Z596 29) 45),(R u56 Z2017 56),Z3263,(R u45 (R u29 Z596 29) 45)⟩,⟨(R u20 Z976 20),(R u112 Z2484 112),Z3578,(R u20 Z976 20)⟩,⟨(R u29 Z1431 29),Z2681,Z3841,(R u29 Z1431 29)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u29 (R u27 Z1547 27) 29),Z2753,Z3901⟩,⟨(R u71 (R u70 Z345 70) 71),Z1827,(R u121 Z2944 121),Z4031⟩,⟨(R u71 Z720 71),(R (R Z2196 u41 41) u59 59),Z3341,(R u71 Z720 71)⟩,⟨(R u70 Z1103 70),(R u121 Z2529 121),Z3710,(R u70 Z1103 70)⟩⟩,⟨⟨Z88,(R u96 Z1635 96),(R u56 Z2807 56),(R Z3934 u60 60)⟩,⟨Z450,(R u6 Z1918 6),Z3095,Z4127⟩,⟨(R u65 Z830 65),(R u112 Z2256 112),Z3417,(R u65 Z830 65)⟩,⟨(R u56 (R u20 Z1176 20) 56),Z2610,Z3763,(R u56 (R u20 Z1176 20) 56)⟩⟩,⟨⟨(R u6 Z257 6),(R u42 Z1710 42),Z2849,Z3968⟩,⟨(R Z524 u91 91),(R u7 Z1978 7),Z3231,(R Z524 u91 91)⟩,⟨(R u27 (R u20 Z900 20) 27),(R u45 Z2396 45),Z3524,(R u27 (R u20 Z900 20) 27)⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),(R u56 Z2648 56),Z3823,(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩⟩,⟨⟨(R u71 Z302 71),Z1769,(R u56 Z2885 56),Z4002⟩,⟨(R u6 Z644 6),(R u112 Z2042 112),(R u96 Z3297 96),(R u6 Z644 6)⟩,⟨(R u29 Z1022 29),Z2488,Z3596,(R u29 Z1022 29)⟩,⟨(R (R u29 (R Z1453 u25 25) 29) u61 61),Z2700,Z3868,(R (R u29 (R Z1453 u25 25) 29) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u27 Z1553 27),(R u56 Z2757 56),Z3908⟩,⟨(R u1 Z379 1),Z1849,(R u121 Z2981 121),Z4057⟩,⟨Z735,Z2218,Z3375,Z735⟩,⟨(R u7 Z1127 7),(R Z2565 u58 58),Z3716,(R u7 Z1127 7)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z1639 96),(R u56 Z2811 56),Z3941⟩,⟨(R Z472 u106 106),(R u70 Z1940 70),Z3099,Z4148⟩,⟨(R u20 Z847 20),(R u112 Z2266 112),Z3437,(R u20 Z847 20)⟩,⟨(R u121 Z1252 121),(R Z2619 u59 59),Z3778,(R u121 Z1252 121)⟩⟩,⟨⟨(R u70 Z274 70),Z1731,(R Z2855 u120 120),(R Z3974 u60 60)⟩,⟨Z552,(R u71 Z1994 71),(R (R Z3237 u59 59) u61 61),Z552⟩,⟨(R u27 Z916 27),(R u112 Z2415 112),Z3566,(R u27 Z916 27)⟩,⟨(R u27 (R u20 Z1377 20) 27),(R u56 (R u20 Z2654 20) 56),Z3829,(R u27 (R u20 Z1377 20) 27)⟩⟩,⟨⟨(R u71 Z311 71),Z1786,(R u121 Z2932 121),Z4006⟩,⟨(R u70 Z674 70),(R u121 Z2106 121),Z3318,(R u70 Z674 70)⟩,⟨Z1057,(R u57 Z2497 57),Z3644,Z1057⟩,⟨(R u29 Z1487 29),(R Z2721 u61 61),Z3876,(R u29 Z1487 29)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u96 Z1614 96),(R u56 Z2766 56),Z3920⟩,⟨Z421,(R u45 Z1866 45),(R u121 Z3036 121),Z4103⟩,⟨(R u112 (R u96 Z775 96) 112),Z2222,Z3384,(R u112 (R u96 Z775 96) 112)⟩,⟨(R u71 Z1146 71),Z2588,Z3722,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u65 Z1679 65),(R u56 Z2815 56),Z3948⟩,⟨(R u27 Z480 27),(R u70 Z1947 70),Z3103,(R Z4155 u60 60)⟩,⟨(R u20 Z858 20),(R (R (R u45 (R Z2297 u41 41) 45) u46 46) u61 61),Z3472,(R u20 Z858 20)⟩,⟨(R (R Z1293 u25 25) u58 58),Z2627,Z3784,(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R u70 Z278 70),Z1748,(R u56 Z2867 56),Z3980⟩,⟨Z577,(R u71 Z2002 71),Z3259,Z577⟩,⟨(R u20 Z952 20),Z2427,Z3572,(R u20 Z952 20)⟩,⟨(R u96 Z1413 96),(R u20 Z2663 20),Z3835,(R u96 Z1413 96)⟩⟩,⟨⟨Z315,Z1799,(R u121 Z2936 121),Z4014⟩,⟨(R u7 Z691 7),(R (R (R u42 (R Z2140 u41 41) 42) u46 46) u58 58),Z3325,(R u7 Z691 7)⟩,⟨(R u6 Z1076 6),(R u57 Z2505 57),Z3653,(R u6 Z1076 6)⟩,⟨(R u62 Z1499 62),Z2729,Z3881,(R u62 Z1499 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1534,Z2750,Z3897⟩,⟨(R u71 (R u70 Z342 70) 71),Z1823,(R u121 Z2941 121),Z4026⟩,⟨(R u7 Z704 7),(R (R Z2191 u41 41) u59 59),Z3335,(R u7 Z704 7)⟩,⟨(R u70 Z1097 70),(R u121 Z2523 121),Z3689,(R u70 Z1097 70)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u96 Z1626 96),(R (R Z2803 u120 120) u126 126),Z3929⟩,⟨(R u42 Z437 42),(R Z1901 u69 69),Z3087,Z4112⟩,⟨(R u1 Z802 1),(R u42 Z2238 42),Z3401,(R u1 Z802 1)⟩,⟨(R u71 Z1155 71),Z2593,Z3739,(R u71 Z1155 71)⟩⟩,⟨⟨(R Z190 u84 84),(R u42 Z1701 42),Z2845,Z3965⟩,⟨Z504,(R u7 Z1968 7),(R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62),Z504⟩,⟨(R Z892 u84 84),(R u45 Z2393 45),Z3514,(R Z892 u84 84)⟩,⟨Z1320,Z2645,Z3801,Z1320⟩⟩,⟨⟨(R u7 Z287 7),Z1760,(R u56 Z2882 56),Z3995⟩,⟨(R u45 (R u29 Z599 29) 45),(R u56 Z2023 56),Z3264,(R u45 (R u29 Z599 29) 45)⟩,⟨(R u20 Z977 20),(R u112 Z2485 112),Z3579,(R u20 Z977 20)⟩,⟨(R u29 Z1436 29),Z2687,Z3854,(R u29 Z1436 29)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u29 Z1549 29),(R u56 Z2754 56),Z3902⟩,⟨Z368,Z1844,(R u121 Z2945 121),Z4051⟩,⟨(R u71 Z729 71),Z2207,Z3351,(R u71 Z729 71)⟩,⟨Z1105,Z2541,Z3712,Z1105⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 Z1636 96),(R u56 Z2808 56),Z3937⟩,⟨Z453,(R u6 Z1924 6),Z3096,(R Z4129 u60 60)⟩,⟨(R u65 Z832 65),Z2257,Z3432,(R u65 Z832 65)⟩,⟨(R u96 Z1191 96),(R Z2615 u59 59),Z3773,(R u96 Z1191 96)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1716,Z2850,Z3969⟩,⟨(R Z526 u91 91),(R u71 Z1988 71),(R (R Z3232 u59 59) u61 61),(R Z526 u91 91)⟩,⟨(R u27 (R u20 Z903 20) 27),(R u45 Z2398 45),Z3539,(R u27 (R u20 Z903 20) 27)⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),Z2650,Z3826,(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩⟩,⟨⟨(R u71 Z308 71),Z1775,(R (R (R (R u57 (R (R Z2929 u25 25) u41 41) 57) u58 58) u59 59) u61 61),Z4003⟩,⟨(R u6 Z650 6),(R u112 Z2048 112),(R u112 (R u96 Z3300 96) 112),(R u6 Z650 6)⟩,⟨(R Z1027 u5 5),(R u57 Z2490 57),Z3613,(R Z1027 u5 5)⟩,⟨(R (R u29 (R Z1454 u25 25) 29) u61 61),Z2712,Z3873,(R (R u29 (R Z1454 u25 25) 29) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u96 Z1569 96),(R u62 Z2758 62),Z3915⟩,⟨(R (R Z391 u25 25) u41 41),Z1850,(R u121 Z3026 121),Z4058⟩,⟨Z739,Z2219,Z3376,Z739⟩,⟨(R u7 Z1130 7),(R Z2567 u58 58),Z3718,(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u1 Z1653 1),(R u56 Z2812 56),Z3943⟩,⟨Z474,(R u70 Z1941 70),Z3100,(R Z4150 u60 60)⟩,⟨(R u20 Z849 20),(R u112 Z2267 112),Z3439,(R u20 Z849 20)⟩,⟨Z1269,(R Z2620 u59 59),Z3780,Z1269⟩⟩,⟨⟨(R u70 Z275 70),(R Z1741 u106 106),(R Z2856 u120 120),Z3977⟩,⟨Z553,(R u71 Z1997 71),Z3239,Z553⟩,⟨Z937,(R u112 Z2416 112),Z3568,Z937⟩,⟨(R u27 Z1378 27),(R u20 Z2657 20),Z3830,(R u27 Z1378 27)⟩⟩,⟨⟨(R u71 Z312 71),Z1789,(R u121 Z2933 121),(R Z4009 u60 60)⟩,⟨(R u70 Z676 70),(R (R Z2112 u106 106) u109 109),Z3319,(R u70 Z676 70)⟩,⟨(R u6 Z1063 6),(R u57 Z2499 57),Z3645,(R u6 Z1063 6)⟩,⟨(R u62 (R u29 Z1488 29) 62),(R Z2722 u61 61),Z3877,(R u62 (R u29 Z1488 29) 62)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u96 Z1617 96),(R u62 (R u56 Z2767 56) 62),Z3925⟩,⟨(R u42 Z425 42),(R u45 Z1869 45),(R u121 Z3037 121),Z4106⟩,⟨(R u96 Z777 96),Z2223,Z3385,(R u96 Z777 96)⟩,⟨(R u71 Z1148 71),Z2589,Z3724,(R u71 Z1148 71)⟩⟩,⟨⟨Z141,Z1687,Z2817,Z3955⟩,⟨Z481,(R u70 Z1949 70),Z3104,Z4157⟩,⟨(R u20 Z860 20),(R (R (R u45 (R Z2299 u41 41) 45) u46 46) u61 61),Z3508,(R u20 Z860 20)⟩,⟨Z1316,Z2641,Z3786,Z1316⟩⟩,⟨⟨(R u70 Z279 70),Z1749,(R u56 Z2868 56),Z3983⟩,⟨Z578,(R u71 Z2003 71),Z3260,Z578⟩,⟨(R u20 Z953 20),(R Z2434 u109 109),Z3574,(R u20 Z953 20)⟩,⟨(R u96 Z1414 96),(R u56 (R u20 Z2666 20) 56),Z3837,(R u96 Z1414 96)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1800,(R u121 Z2937 121),Z4016⟩,⟨(R u7 Z694 7),(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3327,(R u7 Z694 7)⟩,⟨(R u6 Z1077 6),(R u57 Z2506 57),Z3654,(R u6 Z1077 6)⟩,⟨(R u62 Z1500 62),Z2730,Z3882,(R u62 Z1500 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
