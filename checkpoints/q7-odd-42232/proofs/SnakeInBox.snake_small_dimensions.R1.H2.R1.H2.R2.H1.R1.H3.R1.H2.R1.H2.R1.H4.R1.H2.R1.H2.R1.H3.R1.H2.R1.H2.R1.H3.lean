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
private def s2477880 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (lf 12282290339) (lf 141300197744825) (lf 15906414757)) (node (node (lf 270353) (lf 12885426193) (lf 270353) (lf 270353)) (lf 16040468655) (lf 8560226109437932765320) (lf 3113052)) (node (node (lf 48930482233367) (lf 139650862661696) (lf 48930482233367) (lf 48930482233367)) (lf 104465886920854) (lf 14832836821) (lf 3162391)) (node (lf 14966595743) (lf 35738221977629) (lf 6510321749) (lf 3522881))) (node (node (node (lf 73733) (lf 10200743941) (lf 73733) (lf 73733)) (lf 128104447402149) (lf 6644359235) (lf 16712016073)) (node (node (lf 1269907) (lf 100065759117336) (lf 1269907) (lf 1269907)) (lf 106114751783081) (lf 15906513101) (lf 140754603065566)) (node (lf 101715094446217) (lf 101717107974297) (lf 12618104422856248573974) (lf 3211553)) (node (lf 87046200935750735069642768) (lf 864795044384964764) (lf 123709890928797) (lf 3440975))) (node (node (node (lf 1122313) (lf 17046683653) (lf 1122313) (lf 1122313)) (lf 10994520702001000833058) (lf 7822338331541218279556) (lf 1040495)) (node (node (lf 117110136316053) (lf 123156577386536) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608782356) (lf 14966989007) (lf 3227907)) (node (lf 1946378261) (lf 136902151184537) (lf 53332287332377) (lf 3506473)) (node (lf 87650737709102135901454371) (lf 69823216672815) (lf 8523603999) (lf 3391835))) (node (node (node (lf 1679533) (lf 14362402902) (lf 1679533) (lf 1679533)) (lf 15906250925) (lf 48933166964805) (lf 974947)) (node (node (lf 100615582834835) (lf 117659958689846) (lf 100615582834835) (lf 100615582834835)) (lf 30239992635415) (lf 123709085556937) (lf 3178765)) (node (lf 14832607389) (lf 103916399583387) (lf 136903762026697) (lf 3473719)) (node (lf 12148121765) (lf 140200551866543) (lf 12986944728738600517712) (lf 3441009)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359103) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663461) (lf 141300197728417) (lf 15839297700)) (node (node (lf 1319057) (lf 14227767313) (lf 1319057) (lf 1319057)) (lf 16040452263) (lf 1663051) (lf 25502122044)) (node (node (lf 84628054252200188107210772) (lf 16644636744) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339772813337) (lf 14295802005) (lf 3375385)) (node (lf 12819095703) (lf 4094074925) (lf 6241820749) (lf 3342661))) (node (node (node (lf 1122437) (lf 12214255621) (lf 1122437) (lf 1122437)) (lf 8560081976655523119240) (lf 1630403) (lf 16712016041)) (node (node (lf 46731190509587) (lf 116558433779736) (lf 46731190509587) (lf 46731190509587)) (lf 3691421747) (lf 1695823) (lf 140203706269886)) (node (lf 7969822190145161576596) (lf 136902151184567) (lf 14967038151) (lf 3178789)) (node (lf 123705863954585) (lf 35738356244511) (lf 6510338135) (lf 3424597))) (node (node (node (lf 110512261243017) (lf 10200743943) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 12027628456416746422278) (lf 8523735087)) (node (node (lf 7822230220957683957892) (lf 102266661453876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916265447589) (lf 16040845519) (lf 3293443)) (node (lf 4093878293) (lf 9150449853405433594008) (lf 12691792317210438467608) (lf 3457325)) (node (lf 93469629776035) (lf 106115691405495) (lf 140202833862871) (lf 3408225))) (node (node (node (lf 1302673) (lf 17046683655) (lf 1302673) (lf 1302673)) (lf 1433647) (lf 48933703852041) (lf 8523800663)) (node (node (lf 118209782161559) (lf 105565599039546) (lf 118209782161559) (lf 118209782161559)) (lf 93694038668630720082395158) (lf 1745091) (lf 3293453)) (node (lf 4228128799) (lf 103366643761306) (lf 123709622395033) (lf 3359035)) (node (lf 30239321546787) (lf 7084410014100092207262) (lf 12986944728738332016672) (lf 3539313)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (lf 89462576903014139050622984) (lf 9445602264933595545760) (lf 15973810342)) (node (node (lf 1543675923) (lf 15033171985) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 614467) (lf 1720444884563640414)) (node (node (lf 101715094462613) (lf 16644735060) (lf 101715094462613) (lf 101715094462613)) (lf 35737953542185) (lf 52232775720983) (lf 3490073)) (node (lf 1318945) (lf 106115557187757) (lf 761885) (lf 3342663))) (node (node (node (lf 73735) (lf 13422362629) (lf 73735) (lf 73735)) (lf 1400875) (lf 46734412161093) (lf 7449894955)) (node (node (lf 46732801155093) (lf 139648178307096) (lf 46732801155093) (lf 46732801155093)) (lf 3959873587) (lf 7449747535) (lf 141303956119745)) (node (lf 1269787) (lf 106115288703145) (lf 1777753) (lf 3211559)) (node (lf 8264866511433774596240) (lf 69823350956087) (lf 69825498701911) (lf 3359063))) (node (node (node (lf 237573) (lf 12214255623) (lf 237573) (lf 237573)) (lf 4094009381) (lf 13893181639) (lf 17114718383)) (node (node (lf 47832447000599) (lf 117659824472116) (lf 47832447000599) (lf 47832447000599)) (lf 103366442524820) (lf 6510223439) (lf 3449251)) (node (lf 10537361557) (lf 34638710399019) (lf 136904298930391) (lf 3391797)) (node (lf 29140078370853) (lf 106115691372719) (lf 140202699579599) (lf 3514795))) (node (node (node (lf 1433735) (lf 11274616849) (lf 1433735) (lf 1433735)) (lf 4228243499) (lf 12101460473106039078920) (lf 141303956185273)) (node (node (lf 6715326495144419672198) (lf 123157785346106) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 93696104730989123407757334) (lf 117661972840594) (lf 3244303)) (node (lf 6375596059) (lf 35738222026797) (lf 6376104011) (lf 3277117)) (node (lf 10846928735012479320070) (lf 35738356162593) (lf 8302034753247350751392) (lf 3473779)))) (node (node (node (node (lf 1597587) (lf 1105925) (lf 1597587) (lf 1597587)) (lf 10920724719606218145800) (lf 4765294659) (lf 15973531814)) (node (node (lf 10403094675) (lf 17046683665) (lf 10403094675) (lf 10403094675)) (lf 3288703017) (lf 6241755205) (lf 14093884494345342271550)) (node (node (lf 101715094462601) (lf 139652339056726) (lf 101715094462601) (lf 101715094462601)) (lf 11511025036863824265240) (lf 12617996333166656798742) (lf 3244315)) (node (lf 35736342732825) (lf 106115557138605) (lf 6510321693) (lf 3457353))) (node (node (node (lf 1122439) (lf 14362386518) (lf 1122439) (lf 1122439)) (lf 3959791659) (lf 14295802051) (lf 199018987208746)) (node (node (lf 117108257235091) (lf 105564391079976) (lf 117108257235091) (lf 117108257235091)) (lf 33538930286613) (lf 7449731143) (lf 3162371)) (node (lf 10404224882845128286226) (lf 136901614280873) (lf 53332287348809) (lf 3375401)) (node (lf 2885984291) (lf 34638576148511) (lf 6376054863) (lf 3490135))) (node (node (node (lf 1417361) (lf 13422362631) (lf 1417361) (lf 1417361)) (lf 12684992683) (lf 14430101703) (lf 24696963120)) (node (node (lf 84023517438318590189256710) (lf 102266795671606) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638441930775) (lf 6510223433) (lf 3383707)) (node (lf 12684894365) (lf 32439015923739) (lf 136903762043033) (lf 3522869)) (node (lf 99517413499043) (lf 140200686117023) (lf 1843297) (lf 3457387))) (node (node (node (lf 1695919) (lf 12214255633) (lf 1695919) (lf 1695919)) (lf 91277957943850287122169894) (lf 114912455614601) (lf 140754200363192)) (node (node (lf 1253401) (lf 116561118134336) (lf 1253401) (lf 1253401)) (lf 104465954168998) (lf 1531274456747122708) (lf 3358995)) (node (lf 86441664369572614550798358) (lf 4094124085) (lf 190221820592154) (lf 3375425)) (node (lf 100617059377319) (lf 11806208975238779502624) (lf 9445746396616225063072) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 286725) (lf 286725)) (lf 12282355879) (lf 141300197744817) (lf 15839592644)) (node (node (lf 401425) (lf 12886089792) (lf 401425) (lf 401425)) (lf 11745452199) (lf 8560262138234951729288) (lf 3113020)) (node (node (lf 48932092846103) (lf 116561655005256) (lf 48932092846103) (lf 48932092846103)) (lf 1515577) (lf 14564368581) (lf 3211543)) (node (lf 10671579287) (lf 4362575925) (lf 6510321741) (lf 3547567))) (node (node (node (lf 172037) (lf 11274616837) (lf 172037) (lf 172037)) (lf 128104984289447) (lf 6644392003) (lf 16712016041)) (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 14832738501) (lf 140754603065534)) (node (lf 119307280490633) (lf 136901614297269) (lf 14564384967) (lf 3244321)) (node (lf 87046201075363972919820304) (lf 1564735) (lf 123160135041180) (lf 3342673))) (node (node (node (lf 40134926082057) (lf 17046741118) (lf 40134926082057) (lf 40134926082057)) (lf 102815948431523) (lf 1630279) (lf 909391)) (node (node (lf 117110136348821) (lf 16644374568) (lf 117110136348821) (lf 117110136348821)) (lf 11363446580124630417428) (lf 16040730831) (lf 3252619)) (node (lf 2214830101) (lf 136901614182553) (lf 48933972287513) (lf 3522857)) (node (lf 11208532131) (lf 69823216672799) (lf 69825364418639) (lf 3440987))) (node (node (node (lf 918828892453732484) (lf 15033171975) (lf 918828892453732484) (lf 918828892453732484)) (lf 12684992677) (lf 48933703852103) (lf 974899)) (node (node (lf 118207768879251) (lf 123157516910646) (lf 118207768879251) (lf 118207768879251)) (lf 34638307581975) (lf 941365585509941392) (lf 3195149)) (node (lf 1302559) (lf 104466222637226) (lf 119311307448473) (lf 3506487)) (node (lf 6641602578041397330052) (lf 140200551866527) (lf 106389051217826615441096736) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 141300197630113) (lf 16040927431)) (node (node (lf 1450129) (lf 14228267092) (lf 1450129) (lf 1450129)) (lf 16040583343) (lf 5167996995) (lf 25502122044)) (node (node (lf 84628054252196339615170568) (lf 139651399532616) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953558569) (lf 119311307415701) (lf 3408153)) (node (lf 14966579351) (lf 4094074909) (lf 761941) (lf 3162439))) (node (node (node (lf 1220741) (lf 12482723845) (lf 1220741) (lf 1220741)) (lf 8560118005452542083208) (lf 1613893) (lf 15638012073)) (node (node (lf 46732801122323) (lf 117657945423896) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 5436465227) (lf 141304358969569)) (node (lf 7969822186296669536392) (lf 101717107875993) (lf 14430036119) (lf 3195173)) (node (lf 123708011454623) (lf 69823350956091) (lf 6510338127) (lf 3473749))) (node (node (node (lf 6198790635083801870468) (lf 11274616839) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3020251173) (lf 12027664488512300269574) (lf 8523735119)) (node (node (lf 1237015) (lf 105565196386356) (lf 1237015) (lf 1237015)) (lf 103916265447573) (lf 8781650092566125297862) (lf 3326211)) (node (lf 6241361941) (lf 9150449853405433495704) (lf 123709622509781) (lf 3457327)) (node (lf 1351717) (lf 106115691405487) (lf 123710025162911) (lf 3440993))) (node (node (node (lf 1433745) (lf 17046757502) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 99135164195684672269221896) (lf 8523800631)) (node (node (lf 100615985488019) (lf 109963645616186) (lf 100615985488019) (lf 100615985488019)) (lf 93696104730989123407855654) (lf 1745043) (lf 3326221)) (node (lf 6375612447) (lf 104466155389082) (lf 136904298930329) (lf 3391803)) (node (lf 30239724216359) (lf 9371810785588483047582) (lf 12986944727638820388896) (lf 3359091)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (lf 10920724719606218145828) (lf 9445602264933595480224) (lf 130857454583974)) (node (node (lf 1812111379) (lf 15033573472) (lf 1812111379) (lf 1812111379)) (lf 3288719401) (lf 5167996997) (lf 1720444884563640382)) (node (node (lf 88520954929289) (lf 139652204838996) (lf 88520954929289) (lf 88520954929289)) (lf 35737953542169) (lf 65426915254295) (lf 3522841)) (node (lf 35736342749209) (lf 106115557187741) (lf 53332555767885) (lf 3375433))) (node (node (node (lf 188423) (lf 14227767301) (lf 188423) (lf 188423)) (lf 25841543503907) (lf 11953832472922519257092) (lf 6644391979)) (node (node (lf 46732801187861) (lf 98967321215016) (lf 46732801187861) (lf 46732801187861)) (lf 3691405347) (lf 5302214727) (lf 141304291852512)) (node (lf 3959660571) (lf 106115288703129) (lf 53332287348821) (lf 3227943)) (node (lf 8265006124671624773776) (lf 69823350956079) (lf 53332690001951) (lf 3408215))) (node (node (node (lf 368645) (lf 12482723847) (lf 368645) (lf 368645)) (lf 11068316686594672508964) (lf 14430052551) (lf 139654017433774)) (node (node (lf 47832446984211) (lf 123157382692916) (lf 47832446984211) (lf 47832446984211)) (lf 101167217803412) (lf 53331750395977) (lf 3482023)) (node (lf 12684861595) (lf 34638710399003) (lf 123709622509721) (lf 3424565)) (node (lf 10773096719422698307588) (lf 106115691372703) (lf 140202699579551) (lf 3539297))) (node (node (node (lf 1695879) (lf 11275477032) (lf 1695879) (lf 1695879)) (lf 4228243495) (lf 114912455614661) (lf 141303956054201)) (node (node (lf 7895918115861830975622) (lf 16644522042) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 93696104730988573316399126) (lf 1744981) (lf 3260687)) (node (lf 4228112407) (lf 4362575931) (lf 6376103963) (lf 3277119)) (node (lf 96218610196643) (lf 35738221944865) (lf 9445746397716005191840) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 139269) (lf 1597603) (lf 1597603)) (lf 10920724719606218129416) (lf 5033730115) (lf 2040041)) (node (node (lf 1220755) (lf 17046839422) (lf 1220755) (lf 1220755)) (lf 4362477613) (lf 12249052440094493458500) (lf 141304358887647)) (node (node (lf 119307280507017) (lf 16644833376) (lf 119307280507017) (lf 119307280507017)) (lf 11511056563710617518104) (lf 12618104422856315822102) (lf 3277083)) (node (lf 53330676293661) (lf 106115557138589) (lf 6241820749) (lf 3490121))) (node (node (node (lf 1237127) (lf 15033171973) (lf 1237127) (lf 1237127)) (lf 32438747488291) (lf 13758963909) (lf 199018181902378)) (node (node (lf 99516339626131) (lf 109962437656616) (lf 99516339626131) (lf 99516339626131)) (lf 31339638464533) (lf 7449862223) (lf 3187075)) (node (lf 102815008776339) (lf 136901614280857) (lf 53332287348761) (lf 3408169)) (node (lf 6644080675) (lf 69823216705591) (lf 8523604055) (lf 3539287))) (node (node (node (lf 1679505) (lf 14227767303) (lf 1679505) (lf 1679505)) (lf 15906218155) (lf 7896134315035445444742) (lf 202317522141232)) (node (node (lf 84023517546404981246148614) (lf 105565330604086) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 31339772698647) (lf 101553310987325458780586000) (lf 3178761)) (node (lf 14832378013) (lf 11584834534455804051498) (lf 123709622493385) (lf 3359031)) (node (lf 12148056227) (lf 105015911309487) (lf 53332690051105) (lf 3285391))) (node (node (node (lf 927837191354318982) (lf 12215001142) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 119310502125705) (lf 140754200232120)) (node (node (lf 18143619768341) (lf 117660629778496) (lf 18143619768341) (lf 18143619768341)) (lf 104465954168982) (lf 1531272257522401300) (lf 3178773)) (node (lf 10805829787) (lf 4094124077) (lf 190221686226970) (lf 3408193)) (node (lf 11745435815) (lf 11806208975238511067168) (lf 811075) (lf 3375485))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 548869) (lf 548869)) (lf 6715398561535624495238) (lf 141300197728441) (lf 15839592612)) (node (node (lf 663569) (lf 13422362641) (lf 663569) (lf 663569)) (lf 16040452267) (lf 8560262142083443769480) (lf 25502122044)) (node (node (lf 84626873552489231146975240) (lf 117661166649416) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35737953558581) (lf 14564368533) (lf 3227927)) (node (lf 12819095707) (lf 4362575917) (lf 794717) (lf 3178821))) (node (node (node (lf 303109) (lf 12080021509) (lf 303109) (lf 303109)) (lf 101716168335497) (lf 13356277955) (lf 15638012073)) (node (node (lf 29138736029715) (lf 105563317338136) (lf 29138736029715) (lf 29138736029715)) (lf 797232803100295312) (lf 15906480325) (lf 140754602934462)) (node (lf 6789122479188201341064) (lf 106115288719529) (lf 14564384919) (lf 3277089)) (node (lf 88521357631641) (lf 35738356244535) (lf 121510263619740) (lf 3375445))) (node (node (node (lf 79790579942186610048679940) (lf 1187847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 102816082649251) (lf 47833655337027) (lf 909359)) (node (node (lf 6641530511650192507012) (lf 139649252048936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363464594523139899412) (lf 14966972615) (lf 3260675)) (node (lf 4093911069) (lf 7084382990303170461848) (lf 53332287234073) (lf 3195179)) (node (lf 11476967587) (lf 96111964126363120197550110) (lf 69825364418591) (lf 3318163))) (node (node (node (lf 385055) (lf 2031623) (lf 385055) (lf 385055)) (lf 15906218149) (lf 48933703852101) (lf 811059)) (node (node (lf 100615985504407) (lf 16644489270) (lf 100615985504407) (lf 100615985504407)) (lf 65425170161687) (lf 1008921229322190992) (lf 3244301)) (node (lf 2214846491) (lf 104466222637210) (lf 136903762026649) (lf 3522871)) (node (lf 1368103) (lf 140200551833775) (lf 12986944728738600517664) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (lf 31339370061861) (lf 7121298999747529801888) (lf 16040927399)) (node (node (lf 1712273) (lf 14362001425) (lf 1712273) (lf 1712273)) (lf 1450033) (lf 630859) (lf 2089087)) (node (node (lf 84628054252200188107210760) (lf 117661971955796) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953558553) (lf 990910679573102740) (lf 3424537)) (node (lf 14966841503) (lf 95507501207548606221221916) (lf 6241820701) (lf 3211591))) (node (node (node (lf 1351813) (lf 12483338298) (lf 1351813) (lf 1351813)) (lf 8560118009301034123400) (lf 46734143692867) (lf 136904835670185)) (node (node (lf 29139004497941) (lf 123155503644696) (lf 29139004497941) (lf 29139004497941)) (lf 3557187619) (lf 5436465223) (lf 141304358969537)) (node (lf 7969822190145161576584) (lf 136901614297257) (lf 122609976533143) (lf 3309861)) (node (lf 123708011454617) (lf 35738356211759) (lf 8523620447) (lf 3490133))) (node (node (node (lf 7379382255801213173892) (lf 12080021511) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288703013) (lf 13490512067) (lf 8523735087)) (node (node (lf 47830433718291) (lf 109963242962996) (lf 47830433718291) (lf 47830433718291)) (lf 101716973625493) (lf 1712209) (lf 3350935)) (node (lf 6241624093) (lf 9150449853405299277976) (lf 136903762043093) (lf 3211569)) (node (lf 29139809902627) (lf 106115691405471) (lf 140202833862863) (lf 3473761))) (node (node (node (lf 1695889) (lf 10200743953) (lf 1695889) (lf 1695889)) (lf 7449485359) (lf 12101460469257547055112) (lf 7986667575)) (node (node (lf 118209782145171) (lf 116560715481146) (lf 118209782145171) (lf 118209782145171)) (lf 93696104730989123407855638) (lf 1761475) (lf 3162383)) (node (lf 2080595991) (lf 1548349) (lf 136903761928345) (lf 3440955)) (node (lf 10846892702916925472774) (lf 1581121) (lf 141302345490653) (lf 3391859)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (lf 10920688686960707141640) (lf 9445602264933327044768) (lf 15570878630)) (node (node (lf 10109040946669330530323) (lf 2031633) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 4362477615) (lf 5436448837) (lf 1720444884563509310)) (node (node (lf 101715631349911) (lf 123159664394326) (lf 101715631349911) (lf 101715631349911)) (lf 31339638497305) (lf 52232641372183) (lf 3162395)) (node (lf 53328528793625) (lf 103916399665325) (lf 6510321749) (lf 3408201))) (node (node (node (lf 319495) (lf 14228168788) (lf 319495) (lf 319495)) (lf 32438747504683) (lf 11953868503918561476612) (lf 199018987405386)) (node (node (lf 83417800140907063963435012) (lf 100066832859176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691405331) (lf 7449731147) (lf 141304291655872)) (node (lf 3959676955) (lf 136902151184565) (lf 48934106603593) (lf 3260711)) (node (lf 1335331) (lf 69823350956063) (lf 69825498701903) (lf 3424599))) (node (node (node (lf 9887797121271134814212) (lf 12483354682) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686315) (lf 13893165251) (lf 7449747505)) (node (node (lf 47832447049751) (lf 16644472884) (lf 47832447049751) (lf 47832447049751)) (lf 103366241058964) (lf 5436448841) (lf 3514795)) (node (lf 14832345243) (lf 33539064422427) (lf 136903762043081) (lf 3473717)) (node (lf 10773132750418740527108) (lf 140200686117047) (lf 1008928926440472734) (lf 3359083))) (node (node (node (lf 1433759) (lf 12080021521) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 119310502125765) (lf 136904835801273)) (node (node (lf 7896026202252887867526) (lf 139650460008506) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015777091751) (lf 1531274456747122756) (lf 3293455)) (node (lf 6375596055) (lf 33539064504365) (lf 6375956507) (lf 3309887)) (node (lf 100616656707747) (lf 11806208975238779568176) (lf 9445746397716005126304) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 1187845) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824421) (lf 6644342851) (lf 1908937)) (node (node (lf 10403111059) (lf 92369177608216) (lf 10403111059) (lf 10403111059)) (lf 4362477609) (lf 14027432133) (lf 141304358887615)) (node (node (lf 119309428007063) (lf 139653010145376) (lf 119309428007063) (lf 119309428007063)) (lf 106115288719541) (lf 12618104419557713690646) (lf 3522847)) (node (lf 53330676293657) (lf 864795044787617948) (lf 6241820701) (lf 3539273))) (node (node (node (lf 1368199) (lf 2031621) (lf 1368199) (lf 1368199)) (lf 3959808043) (lf 14295834821) (lf 15906472108)) (node (node (lf 117110136283283) (lf 116559507521576) (lf 117110136283283) (lf 117110136283283)) (lf 93089501971846011145191444) (lf 100949364644900102929465414) (lf 3195139)) (node (lf 86871888846994) (lf 106115288604825) (lf 48934106505241) (lf 3424553)) (node (lf 3422871587) (lf 69823216705583) (lf 6376054815) (lf 3178841))) (node (node (node (lf 1417373) (lf 14228185172) (lf 1417373) (lf 1417373)) (lf 11879686309) (lf 1646665) (lf 202317522141232)) (node (node (lf 84023517546408279781031942) (lf 109963377180726) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 65424767508503) (lf 123709085573325) (lf 3211529)) (node (lf 12684861589) (lf 11584834534455804051482) (lf 136904298930389) (lf 3408183)) (node (lf 11611218085) (lf 105015911309471) (lf 53332555800609) (lf 3375473))) (node (node (node (lf 1187857) (lf 12482723857) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 119310502109321) (lf 136904768684216)) (node (node (lf 48929945346069) (lf 123158187999296) (lf 48929945346069) (lf 48929945346069)) (lf 101167352037526) (lf 1531274456545656852) (lf 3227925)) (node (lf 10805829783) (lf 4094124061) (lf 190221820444698) (lf 3440961)) (node (lf 12282306727) (lf 11806208974138999439392) (lf 811043) (lf 3391869))))) (node (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (lf 1384489) (lf 141300197728433) (lf 15570862244)) (node (node (lf 1187977) (lf 13422960712) (lf 1187977) (lf 1187977)) (lf 12819226791) (lf 8560262142083443753096) (lf 25502122044)) (node (node (lf 84628054144109948558278664) (lf 123158724870216) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 31339772813353) (lf 14832803989) (lf 3277079)) (node (lf 14966579355) (lf 4362575901) (lf 6510321693) (lf 3227973))) (node (node (node (lf 565253) (lf 12080685108) (lf 565253) (lf 565253)) (lf 8560118009301034123428) (lf 1614019) (lf 16712016073)) (node (node (lf 46730922074131) (lf 109961363914776) (lf 46730922074131) (lf 46730922074131)) (lf 864788446912544912) (lf 15906611405) (lf 1153061708313116862)) (node (lf 7969714099905612644488) (lf 106115288719513) (lf 122610110881991) (lf 3457315)) (node (lf 106113677910169) (lf 35738356244527) (lf 1826911) (lf 3391829))) (node (node (node (lf 79791760605864921497911300) (lf 1187975) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 95669055742114) (lf 47834058006599) (lf 8523735119)) (node (node (lf 7822122132367603810436) (lf 100067638165556) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464596172608667668) (lf 16040714439) (lf 3285391)) (node (lf 6241394717) (lf 9150449853405433594024) (lf 12691792317210438565960) (lf 3260715)) (node (lf 11476983971) (lf 96114251522628260181950494) (lf 123710025162959) (lf 3375457))) (node (node (node (lf 9961593105864873607174) (lf 2031751) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906349229) (lf 44535120437257) (lf 203417570787378)) (node (node (lf 118208171548823) (lf 139650191573046) (lf 118208171548823) (lf 118208171548823)) (lf 65424633159703) (lf 1761493) (lf 3260685)) (node (lf 2214846487) (lf 855787295844155546) (lf 136904298930377) (lf 3178809)) (node (lf 25841275035683) (lf 140200551833759) (lf 12986944728738600452128) (lf 3506545)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (lf 26940786647049) (lf 9445602264933595545776) (lf 15973810374)) (node (node (lf 1204243) (lf 14362484822) (lf 1204243) (lf 1204243)) (lf 3288719405) (lf 647243) (lf 69826438225983)) (node (node (lf 84628054252200188107194376) (lf 123159530176596) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339772715033) (lf 1761367) (lf 3473689)) (node (lf 8191210140627843104918) (lf 106115557187765) (lf 761933) (lf 3227975))) (node (node (node (lf 1613957) (lf 12885426181) (lf 1613957) (lf 1613957)) (lf 8560118009301034107016) (lf 46734412128323) (lf 7449894987)) (node (node (lf 46731190542357) (lf 16644243480) (lf 46731190542357) (lf 46731190542357)) (lf 3557187603) (lf 6376005711) (lf 141304358772929)) (node (lf 7969822190145161560200) (lf 136901614297241) (lf 999917878962077846) (lf 3162407)) (node (lf 7084274890716363292816) (lf 35738356211743) (lf 6510338079) (lf 3539285))) (node (node (node (lf 7379454313395251101828) (lf 12080701492) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094042157) (lf 118211393167559) (lf 17114718415)) (node (node (lf 47830836387863) (lf 116560312827956) (lf 47830836387863) (lf 47830836387863)) (lf 103366442524836) (lf 5436465225) (lf 3416479)) (node (lf 10805813403) (lf 1531963) (lf 123709622509769) (lf 3375413)) (node (lf 29140078338083) (lf 140200686117051) (lf 140202833862815) (lf 3490145))) (node (node (node (lf 1302663) (lf 10201735192) (lf 1302663) (lf 1302663)) (lf 3154468903) (lf 12101460473106039095304) (lf 141303956185305)) (node (node (lf 118209782210711) (lf 117660227125306) (lf 118209782210711) (lf 118209782210711)) (lf 93696104703966975552176150) (lf 1761427) (lf 3211535)) (node (lf 4228112411) (lf 35738222026805) (lf 8265118743802991411352) (lf 3522875)) (node (lf 10846928731713944436742) (lf 35738356260897) (lf 141302345474257) (lf 3424627)))) (node (node (node (node (lf 1335443) (lf 57349) (lf 1335443) (lf 1335443)) (lf 10920724715757726105608) (lf 9445602263833815416992) (lf 130857454583974)) (node (node (lf 10134659219) (lf 2031761) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 6241787981) (lf 1720444884026638398)) (node (node (lf 119307817394327) (lf 16644751446) (lf 119307817394327) (lf 119307817394327)) (lf 35737953443865) (lf 12618104422856315822150) (lf 3195163)) (node (lf 53330676293663) (lf 103916399665309) (lf 53332555767837) (lf 3424585))) (node (node (node (lf 581639) (lf 14362001413) (lf 581639) (lf 581639)) (lf 32438613270563) (lf 13490495683) (lf 199018987405354)) (node (node (lf 83418980732527781374738436) (lf 102265856147496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1482805) (lf 6375989319) (lf 141303889002688)) (node (lf 3959644179) (lf 101716973658265) (lf 48934106603545) (lf 3309863)) (node (lf 2617548835) (lf 34638576148527) (lf 69825498701855) (lf 3473751))) (node (node (node (lf 1286289) (lf 12885426183) (lf 1286289) (lf 1286289)) (lf 11611234469) (lf 14430036163) (lf 24696963152)) (node (node (lf 84022336846697872777953286) (lf 139650057355316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1499191) (lf 6510223437) (lf 3547567)) (node (lf 10805813397) (lf 34638576050203) (lf 119311441666201) (lf 3506485)) (node (lf 11342749859) (lf 140200686117039) (lf 1144036915261587614) (lf 3391851))) (node (node (node (lf 1695903) (lf 12080783412) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 110514274869385) (lf 140754200363224)) (node (node (lf 7896026205551422750854) (lf 109964048269376) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642742935) (lf 12544200349672429617172) (lf 3326223)) (node (lf 6375858207) (lf 33539064504349) (lf 190221820592202) (lf 3350935)) (node (lf 11342766243) (lf 11806208975238779568160) (lf 9445746397715736690848) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 1187973) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 5033746499) (lf 1908905)) (node (node (lf 1237139) (lf 98966247473176) (lf 1237139) (lf 1237139)) (lf 91880723694654925561987088) (lf 14832771277) (lf 141304358756543)) (node (node (lf 88520954912905) (lf 17047683198) (lf 88520954912905) (lf 88520954912905)) (lf 101717107974313) (lf 103367511432038939215052822) (lf 3178785)) (node (lf 87045020344130017658339344) (lf 851282596235411612) (lf 123709890928845) (lf 3457357))) (node (node (node (lf 1630343) (lf 2031749) (lf 1630343) (lf 1630343)) (lf 3959775267) (lf 14295867589) (lf 1957999)) (node (node (lf 99516339658901) (lf 117659019165736) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608782372) (lf 14027448519) (lf 3219847)) (node (lf 2214830107) (lf 136902151184553) (lf 53332287332425) (lf 3457321)) (node (lf 6644129827) (lf 69823216705567) (lf 8523604047) (lf 3359067))) (node (node (node (lf 1679517) (lf 14362001415) (lf 1679517) (lf 1679517)) (lf 12685025453) (lf 44535120453701) (lf 24696717360)) (node (node (lf 87421443301523) (lf 116560447045686) (lf 87421443301523) (lf 87421443301523)) (lf 34638307680279) (lf 123709085573321) (lf 3326217)) (node (lf 14832345237) (lf 11584825526706189451290) (lf 123709622493337) (lf 3424567)) (node (lf 12148088997) (lf 140200551866551) (lf 53332555735073) (lf 3408241))) (node (node (node (lf 139273) (lf 12483436602) (lf 139273) (lf 139273)) (lf 12819243183) (lf 8560262142083443769540) (lf 1153058409375531192)) (node (node (lf 31338296188951) (lf 16644571200) (lf 31338296188951) (lf 31338296188951)) (lf 855785096552431766) (lf 12544200349672429617172) (lf 3277077)) (node (lf 12819112095) (lf 35738221977645) (lf 1810525) (lf 3473729)) (node (lf 11745419427) (lf 141300197744829) (lf 15637979301) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244448b85331235 0x248e0ef86069243 0x1852492c1fd0c29 0x13bc00e492783ee) (w 0x1b44400492989da 0x24b637780669257 0x19c35e87f90ddd 0x24c61c18682925f)) (q (w 0x24ce33583bb0d25 0x1d6a49ac38f06c9 0x1fdc35c49379016 0x1ae43fb86e09273) (w 0x2249dc00900aa 0x1afc37146b98d72 0x1bbc49ec0550dc7 0x250636c87a4927f))) (q (q (w 0x250e36787a709f1 0x1afc05586bd0011 0x251e4a087b0928b 0x1aa24a4c0d105d9) (w 0x224a5c3e30ba6 0x2c4469492f925e 0xa2c03d494d915a 0x254640587d4929f)) (q (w 0x188c30a49538ff6 0x131c03d495583ee 0x131c4a749578ca2 0x18142528440929f) (w 0x3ec17649598c0e 0x1de43af82c107ee 0x203c36c86d10e9e 0x19ea4adc2a91012)))) (q (q (q (w 0xafa4aec6ab0ad6 0x1d1a4afc2ab06f2 0x4e4120871b0fb6 0x14c02880030002) (w 0x114c310861480a7 0x11b425684708e8f 0x258e3a3883c92c3 0x20f44b2c32305f9)) (q (w 0xf641eb807a92cf 0x24cc42086ad082a 0x206441783350c86 0x2024254828d103a) (w 0x133c23887930db2 0x17824b4c0270042 0xa744b4496b8b0a 0x844b049698322))) (q (q (w 0x25a44124961804e 0x1e543678751057a 0x25a6012802312c2 0x176c27384f71065) (w 0x13644b580270046 0x1f2c14e896d8346 0x1e5c36786d10f4e 0x1e3c225846d0f2a)) (q (w 0x1bc435d86c30e3e 0x20c44b480670dda 0x8400288170e8e 0xd64028881b004e) (w 0x20f441b805306aa 0x79408080ff01a2 0x20c24b4c16d04de 0x1cd40f8496f92c2))))) (q (q (q (q (w 0x143c06e87070d8e 0x9bc0018001102e 0x25ce221861492e3 0x18fc31a49758a2e) (w 0x18844ba86610c22 0x1ec43ea879512de 0x1d3c3a886d90d9e 0x20f44b28825057a)) (q (w 0x1bc4033848f0b72 0x205c0f887330d86 0x206c01280230006 0x1f56414826f03ca) (w 0x259e15e89671049 0x25be01280230e9e 0x25a44b887d5106d 0xd6408080ff0196))) (q (q (w 0x5b4137805306aa 0x1bc43f9878e8fab 0x11b4033844b12d3 0x1e6c4b1883112c2) (w 0x205c10d87410daa 0x9c0128021000a 0x3444b1c8371036 0x25c60f2810101fe)) (q (w 0x1cec367875112cd 0x9401180210436 0x1ed43fa880e92cf 0x20bc0ce883a92eb) (w 0x25c44b3882892ef 0xd640f280ff0196 0x5b4137805306aa 0x158433b40538faa)))) (q (q (q (w 0xd6636a879a86ab 0x21043eac6470d25 0x186c33b49678d5a 0xcd4161882492e3) (w 0x20bc4b3841712f3 0x94011836d07e6 0x105a4bdc28d0322 0x20bc4b3838f066a)) (q (w 0xaf44158825053a 0x20243a8897b06b6 0x1e5436c86cf0ed2 0x9401189610f26) (w 0x25b215ec28d0322 0x1e9c3e5835b07e6 0x1b6436786d10ed2 0x11b43c987950f2e))) (q (q (w 0x1c5c3c781390896 0x1aec35f86c30e3e 0x19c37686ef0de2 0x140008817057a) (w 0x14440d80270042 0x20f43a38831106e 0xb9c17181eb12c6 0x40407f816d05c2)) (q (w 0x1641b805303ca 0x121a15ec3590e81 0x139c41942e1887a 0xca44b384168e83) (w 0xd6c1b683f3105e 0xa340c887691012 0xbfc194882e8f1f 0x1e3c4b0c3a307e2)))))) (q (q (q (q (q (w 0x19c1bc896f0db2 0xaac40d881704d6 0x1e3e0f28965104a 0xb0a4b1c3290cf5) (w 0xaac4b3c0250046 0x86c13581f092db 0x25b43a886cf0e76 0x4e441e8965104a)) (q (w 0x1afc36387170e6a 0x20a406e87030e0e 0xc0008817000a 0x32c02880250042) (w 0x160f280ff02da 0x20641ee83db00f5 0x1e3c09c496f903a 0x1afc36187170de2))) (q (q (w 0x14400087310e66 0x25ee4b783008f1f 0x7c24bec6d90ed1 0x9ac00188170f1e) (w 0xde41ad478f9052 0x1afc3b487170272 0x7c43a787310db2 0x205c3c786630586)) (q (w 0x9401180030002 0x9ac4b2882500a2 0x1da60f2882912c2 0x1e3e4b2896d1049) (w 0x9d44b0c6690d25 0xf7c377884100ce 0xc0425486bf0746 0x20ac09c897b0e2e)))) (q (q (q (w 0x1b3c40487510f1e 0x86c39c873b0db2 0x344414883d0ed2 0x840008817000a) (w 0x32c028881b004a 0x14c0f280ff02da 0x14e4bc8678800b 0x1cca3b4c3290cf1)) (q (w 0x7c437887338fe6 0x206c001881700ce 0x25fe2c286848f1f 0x256a4c0c80b1011) (w 0x209442086930706 0x184419c86ab0c7e 0x20ec2a8867d0cee 0xce433e495b833a))) (q (q (w 0x149c0c7807a9307 0x19e430a840308b2 0x149e40e88190cfa 0x149a4c2c7ff0f4d) (w 0x1d1c026822d0542 0x7c4ad882f067e 0x64407c881d1032 0x256e3e887568a4f)) (q (w 0x262616189878f5a 0x149a4c5c6d50f59 0xb9c171883d0c52 0x79407f81310196) (w 0xb9e41b80051046 0x149e3ff87510585 0x1c1c363873503dd 0x440b82e701ba))))) (q (q (q (q (w 0xe002816d0006 0xbf20f7c6d70eb1 0x208c0f2883d065a 0x1400180d11052) (w 0x18fc30840038196 0xb9e18e82fa800b 0x25da363c3cf1269 0x260c33c85510d5a)) (q (w 0x24dc3a747358672 0xaa416182eb12ef 0x11c24c6c0250046 0x13fc3d386cf0f2a) (w 0x20cc41884d90b2a 0x15442a685551076 0x8c01086231306 0x13fe4c68825004e))) (q (q (w 0x85a4c7c3350cf1 0x1d024c8c0250042 0x1b3c3d3899389f6 0x1ce410b49958e76) (w 0x26663ad86d9132f 0x8414e89950421 0x265601380250046 0x15344cdc61b0cf9)) (q (w 0x1e9c27d8833133b 0x8410b873b0d9e 0xcd401380250046 0x208c4ca882f133f) (w 0x13fe4c6882509fe 0x1d5c36a87ad1325 0x188c39a88250586 0x1cd601380250046)))) (q (q (q (w 0x12fc229849f09c5 0x17242fb852f0be6 0x85a25fc5510d56 0xb0c3a886cf0e76) (w 0x267c4cac825131b 0x12fc41d819d105e 0x19ac42087351046 0x8c01084ff0cc6)) (q (w 0x13fe0c8881d004a 0x267e013802309f5 0x268619681fd05f9 0x24a24d1c54d0cf5) (w 0x7c4b289a58402 0xf5417d49a79032 0x2094155898c9353 0x844d08823134e))) (q (q (w 0x19f24c6c0250046 0x263409c49ab8a9a 0x37438186bf0e2e 0x440b84ff1052) (w 0x3fc0b680cb00a2 0x20dc41e80030202 0x2636358867689ff 0x1ffc3fe49ad8aa2)) (q (w 0x1c5c3fc8702935f 0xeac1d8813901ba 0x5b40288001102e 0x26c425f88409363) (w 0x32c40e819d1076 0x267a25fc8370322 0x153436788330f4e 0x264419a867b0e76))))))) (q (q (q (q (q (q (w 0x1cd441189950d5a 0x1cd601280230042 0x19e24c8c6470d21 0x208a4cac623067e) (w 0x20244c849b3842e 0x68c03386d90b6a 0xb0c38f86ef0e9e 0x1c5c41286bb0d7e)) (q (w 0x20ac09c89350e2a 0x1cd442083bb0782 0x440b82e505be 0x14440d80250046) (w 0x40407f816d0262 0x1cd641783a30006 0x20a44dac32905f5 0x20f425f882f0e6a))) (q (q (w 0x13fc1d188370196 0x173c328807a897f 0x206435286a30b9a 0x13fe41e86ab103a) (w 0x1a1239ac6d30e7d 0xc8c17d49b786e6 0x26ee2dd86949373 0xb1c3a786d91012)) (q (w 0x20f44dc88250706 0x210433480250046 0x20a40ce883b09fe 0x12fc06580ff01a2) (w 0x26f60fe882289ff 0x1b3c39d89bf842e 0x157441984fb0f4e 0x200434149c18cf6)))) (q (q (q (w 0x1b4c3bf49c38da2 0x85c14e873f07ea 0x9401081fd1046 0x20443f2874a938b) (w 0x19c324896104f2 0x12a411886bf0dde 0x4e44b783690e2e 0xdb41b983f31056)) (q (w 0x440b8965138a 0x210409880511036 0x270c3a942318d56 0x8c1c182c704f3) (w 0x8c4412474b804a 0x2702118c83b0e96 0x8c01089650646 0x26ca4b0c027004a))) (q (q (w 0x20cc2ae867b065a 0x1b5439d87ad133e 0x843a887570d9e 0xe0c163496f804a) (w 0x2584412896f1383 0x94011883d0462 0x40407f816d0196 0x12fc06888290006)) (q (w 0x8c627f819d1076 0x844411832d05f5 0xb1c3a886cf0e76 0x8441e89b9104a) (w 0x13fe1d180250046 0x13fa4e1c2111045 0x32c11883f107de 0x344414800301fe))))) (q (q (q (q (w 0x12e43484231897e 0x26d441e43ef8a2e 0x20921f8c82f1052 0x944b7896112be) (w 0x1c5409c883d0d62 0x17640d1871f0d76 0x20a4028881b0002 0x10141b244ff905e)) (q (w 0x88e11189c292df 0x257c41289bf12c9 0xf2441580250042 0x202436c87390e9e) (w 0x16c441e86951387 0xe8c1ea88410cd2 0x20a427f883b07e2 0x12fc0688231105e))) (q (q (w 0x32c07f81010006 0xa7410d400382da 0xfc601280210463 0xfc425fc6291045) (w 0x271e3fc871689ff 0xdb41b983651055 0x9c01189929393 0x43c38586cf0f4e)) (q (w 0xc3400180230042 0x18b44c149939052 0x13f24e6c8231397 0x150441d49cf8b16) (w 0x274627386ab1066 0x1fdc38a49d3907a 0x27563a088368e2b 0x20c44ebc1e50e8d)))) (q (q (q (w 0x20f427388330a86 0x1d6c405877893b3 0x20ec2a0874093b7 0x8c3d289ce93bb) (w 0x114c29749df804e 0x278e34a85a713c3 0x278c40486d913bd 0x139c41985431062)) (q (w 0x277e29889d31082 0x20f44e8c9d11081 0x20a441b89df0cd6 0x27962e486a493bf) (w 0x20c44f3c6210ced 0x139c4198543107a 0x188441849e98a62 0x20c42e489e093d7))) (q (q (w 0x20cc2a085431076 0x277c4f449ed89ce 0xa141b549df906e 0x1a8c35285d300f6) (w 0x1bbc03384a913a6 0x20ac09c87170d7e 0x26c41d683a51082 0x205c4c989df0746)) (q (w 0x2064028881b0002 0x5b409880cb103a 0x20f24c9c829106e 0x1d042a0883b0d62) (w 0x274e40086808e83 0x13dc4efc7a90da2 0x27a627388330b2a 0x20f44f7c6b11076)))))) (q (q (q (q (q (w 0x1c424f8c0270046 0x1d044f849f38fa2 0x27d62d6869493e3 0xbac4fbc9370e71) (w 0x209441182a9042e 0x8433d8335067e 0x40c41e89f9804a 0x27e24fdc9f10a62)) (q (w 0x13ec419883d0a9a 0x43c38586cf0f4e 0x27f601380230042 0xc3c41189951079) (w 0x27c400189fb13fa 0x27b629889ec93f7 0x209441983351345 0x1d443d382c309f6))) (q (q (w 0x27b4087870b0d9e 0xb74335883d1082 0x9401180210cc6 0x11b216ec0cb004e) (w 0x169c2a8852f0886 0x844fa86951076 0x25e433d49a3804e 0x20c24bcc0250046)) (q (w 0x268e41e89d71346 0x844fec4d908e1 0x8c02949ff804e 0x15442974053804a) (w 0x11b441d84430b92 0x844eb883113fe 0x268c420883d004e 0x1b6436988090f32)))) (q (q (q (w 0x276408787090e1e 0x27c416e89fb05b6 0xc06580230042 0x1f1c2c285e685b7) (w 0x13444c888090db2 0x1afc37780670b6a 0xf041dd81390e2e 0x1ac4356883b1082)) (q (w 0x14440d8001102e 0x268e3ff87508ddf 0x19ea377c6ef1079 0x18b44d949d7866a) (w 0x26ca4f8c0250042 0x94010867b067e 0x149c39d49b38a62 0x14c44eb88251366))) (q (q (w 0x27ee41780250046 0x19ec2a884d91075 0x20c44118471067e 0x1e6402989f1042e) (w 0x1b3c36987510e7e 0x27ec087870b0e1e 0x9c01280230042 0x12c43484053905e)) (q (w 0x1bbc029883c93f7 0xb6417182e505be 0x20a44c9882f05b6 0x14e41b800302da) (w 0x25b416cc9a30ef5 0x269c1b9882507ee 0xc8c33d42db905e 0x20f416d883685bf))))) (q (q (q (q (w 0xca43a0867a85b7 0x32c298810305b6 0x1c5c09c88370006 0xb5c06e87030d7e) (w 0x5b4000881700a6 0xfda16dc83d00a2 0x1792172c82f06e6 0x210441d85ad0b0a)) (q (w 0xb9617283d50d62 0x20cc377c58109ed 0x15442a6883b1327 0x20944dc82e505be) (w 0x1e9c3be87cb12da 0x1c3436786d10ea2 0x8c010810f0e16 0x250440442e5804e))) (q (q (w 0x1a1436a88049283 0x2684411496d8f5a 0x280641789a7862e 0x1a5c323864900cd) (w 0x17943e386d91012 0x20ec42085ad0b0a 0x205c50086b10d5a 0x1f2a501c2e51036)) (q (w 0x1ea42f58a058da2 0x281e2c084f709b2 0x155441d88331062 0x209416f85510a9a) (w 0x282601380230626 0x1792505c28700f5 0x26a44204a0d8b5a 0x1e9c36787c9141a)))) (q (q (q (w 0x20ec419858109ee 0x20bc33d85510a9a 0xb941818a031412 0x32c013802305b6) (w 0x1b0c37888370006 0x1afc38b81390e0a 0x14c16b80dd0e06 0x1440b68001102e)) (q (w 0x25fc41d42db907a 0x20bc4d888410d56 0x1b4440088370e82 0x8c08182c70ea6) (w 0x20f41d189b9104a 0xb6c1a980250196 0x1c0c35f87170272 0x205c02982d701ba))) (q (q (w 0xb96000805102da 0x26c43a0c9ed1081 0xb9433d8329105e 0x20f416d88370a62) (w 0x1c2a172c0cb00a6 0x43c16389a99346 0x26c601280230042 0x1a444f6c9810f8d)) (q (w 0x26c418182fa9407 0xd4c4dc882505ca 0x32c41e82db0746 0x1afc38b81390006) (w 0x14c16b80dd0e06 0x1440b68001102e 0x5b6229860e80a7 0x174416dc64f0d41)))))))) (q (q (q (q (q (q (q (w 0xa744e6882485cb 0x1de41fb83fb0706 0x210434a88090db2 0xd4e35886ab105e) (w 0x1b3c14e877b07f9 0xb1c19687511046 0x26e4412838305f6 0x1ac41a9882f0746)) (q (w 0x20f441d883113ce 0x14ec29e85110206 0x9401185310a26 0xd4e06888290196) (w 0x20aa35fc6691375 0x2724381c37307be 0xfdc35f88410e2f 0x19a434a49c98262))) (q (q (w 0x20ec42089cd8b62 0x272441786b10d5a 0x1b6440486be9393 0x8c08787091413) (w 0xf7c1b24a0f8042 0x1c5e09887169423 0x844b281e5137d 0x7f430849bf804a)) (q (w 0x28561e482fa9427 0xa340f282230cf1 0xca41ea840f05fe 0x283c4208717105e) (w 0x26fc41289b106da 0x20243be873f1392 0x1c3c36c86d10da6 0x8408787090e1a)))) (q (q (q (w 0x269c111c0250046 0x269e313867c8e2f 0x20c441989c98ac2 0x17a42f284d90b2a) (w 0x1a5440486d90f8e 0x20bc358883b0b62 0x19a411183030e2e 0x283e30d86788e2f)) (q (w 0x283a50bc99f1065 0x88c38b8a198606 0x14c068882906a6 0x1ea238bc0cb0006) (w 0x25b44cf4a1b9256 0x1ab4500496d8b2a 0x1c5c4208a190446 0xc1a980cb0446))) (q (q (w 0x88e02980d11052 0xc4c38bc3831361 0x24ae49587529363 0x20944d889b5105d) (w 0x32c11183a31372 0x14c1a980d11052 0x10f430140038006 0xe001883c80a7)) (q (w 0x14c4111c6291305 0x1b4439e821a9363 0x26d614e83fb0efa 0x9401089b11046) (w 0x28763a588249403 0x24ac3424a019402 0x1d02510c2c7143f 0x4040658a010762))))) (q (q (q (q (w 0x24a23a0c8370206 0x28061b682cf0386 0x1cf4368877d07ee 0x7c4d88823042e) (w 0x79440c80250042 0x19f24d8c9650646 0x28961968a238c52 0x25ea4d8c9b11439)) (q (w 0x19c41584a9134a 0x7c40b83b30756 0x25fa4bdc8191036 0x1d4c3688a1d9002) (w 0x1bc44bd89d0944f 0x5cc06e87050d86 0x32c00088171362 0x20a441b81030202))) (q (q (w 0x1fd439e41738e82 0x9401089b48d87 0x14c433d832d1046 0x206400f89a492f7) (w 0x5cc4bd83a30602 0x40406587411052 0x27720b9c8370206 0x27644fc47418d62)) (q (w 0x40c3a0810105ba 0x1d444bc42dd8a62 0xb8c4d9873b0d9e 0x258c41482a905ba) (w 0x20bc3a089d7104a 0x20dc081853102e6 0x5ce36b87428207 0x4041a981031079)))) (q (q (q (w 0x40e27388368203 0x1c2c36787a70ddd 0x8416ec19d021e 0x19f21a9c0270046) (w 0x190434947418646 0x25ee36c88090e87 0x8c441149b18f4a 0x26c433588291342)) (q (w 0x267c3d386cf0e76 0x9401081031066 0x20c2081c1010196 0x20944e589b193fa) (w 0xfdc14e83831046 0x1b4c3be879907f6 0x43c386870f0da2 0x2104355883b033a))) (q (q (w 0x9c01180210206 0xb7441941038202 0x40c2a8854d1076 0x40401380230042) (w 0x8c4f44103906e 0x1ac416ec83b004e 0x40408189b3905e 0x26941804103906e)) (q (w 0x206400f83b11052 0x40c1d188370196 0x1e9c27389928207 0x674087870b0d9e) (w 0x40c42086ab1076 0x40401380230042 0x27bc4174103906e 0x40401380230206)))))) (q (q (q (q (q (w 0x1d5c1634103906e 0x264e3d683830daa 0x17e42d3857f0af1 0x64422184cd0a5e) (w 0x1e54087846d08e2 0x1b6436787bf0e16 0x8c01087a50f4e 0xd4c41d899f004e)) (q (w 0x139c41989e71062 0xc08088370206 0x1eb44cf40038196 0x25e441987570daa) (w 0x258c41482a909ce 0xc41789d7104a 0xe08188370202 0x27fa081c4d90bc1))) (q (q (w 0x1e9c36783538f2a 0x9c011859509ee 0x15444d2c83b12f3 0x1554418854d1066) (w 0x9c01186ee936b 0x4044da80028ddf 0x7d44944003906e 0x20a4412882312ca)) (q (w 0x7c1868313062e 0x1f2450649d19032 0x165427b87a70d9e 0x20ec42084e71066) (w 0x274441786b10d5a 0x1f224e8c0270046 0x281a4ecc7a70ffe 0x26e24eec0270046)))) (q (q (q (w 0x19ea4f4c8250746 0x1e544fe49ef8606 0x27ba4fcc7a70d9e 0xc07f89d1136a) (w 0xe41b81010196 0x85c16782211045 0x79433e83f706da 0x26e44b283230746)) (q (w 0x20924dac0250042 0x20a44da89d18e2e 0x1cfc38686d10efa 0x8c087870f0da6) (w 0x27c441849fd8042 0x26441de84d90f1e 0x16c441586950bd2 0x210433e8a150cd2))) (q (q (w 0x27f441786ad0652 0x1c2436c88091052 0x1cfc38686d10f96 0x8c087870f0da6) (w 0x265c411478f8042 0xb3c40482210db2 0xe8c1ff81e50d2a 0x9401082e712ca)) (q (w 0x88635688410652 0x941bc827912bd 0x2094110867c932f 0x19a42d8882b132e) (w 0x1ab41948841142a 0x20a43c7819d105e 0x273438188408443 0x202417d83a307ee))))) (q (q (q (q (w 0x1b443be87090db2 0x84011810f0e1a 0x27344cb89e88e07 0x1ab450a88411056) (w 0x1b644048703105e 0x8c010810f0e12 0x7944e189cc8e07 0x209417389650746)) (q (w 0x2854420882b132e 0x1c0c0ce882f0d5a 0x88641482210ce6 0x20944da855d142d) (w 0x1e9c3be873f0e2e 0x1c3c36786d10da6 0x84087870b0e1a 0x1c0e358882f0046))) (q (q (w 0x26f238bc3231335 0x1e9c367873b0422 0x20cc4e2899f07e6 0x1c5c1d181e50aba) (w 0x1d2c41289b912ca 0x20ec358882f0e06 0x20a401280210442 0xfce4b1882e8443)) (q (w 0x1cec36787511381 0xcb4411829d0436 0x9401180210cf6 0x20a41f982df104a) (w 0x1cfc4df89d087e7 0x84087870f0da6 0x7944b046d38046 0x264c4cf470392ca)))) (q (q (q (w 0x15744198703104a 0x8c369819d1076 0xca450746d3804a 0xfcc369882f0e07) (w 0x32c08080cf0442 0x88600180d11052 0x1b6431087931361 0x20ec42089cd1012)) (q (w 0xc5c41786b10d5a 0x26e41d186231046 0xc0c33e80270042 0x209418a84be87e7) (w 0xfce181867d07e6 0x20ca369c3171379 0x13642ca88310ac2 0x1b643e385e90bca))) (q (q (w 0x21042d889cd1012 0x20bc35886ad1076 0x26e44b283a30da6 0x13642f446d387e6) (w 0x1b3c41887c90e7f 0xb1441987510ac2 0x16c4155837912da 0x285441d88411056)) (q (w 0xc4c41786b10d5a 0x8c1f986d3104a 0x3fc50c8303004a 0x34441482210202) (w 0x1bda001c0cb0006 0xb3a080c0670d9a 0x12bc4fd4221871e 0x1bcc3ed877287e7))))))) (q (q (q (q (q (q (w 0x20f21e2c067078a 0x64409640038006 0x1df44f183fb009e 0x1cf436c86d11012) (w 0x208c14e821b0e72 0x94010801f0c52 0x1564065881d1032 0x19ac1d880031042)) (q (w 0x20cc29f89ea8d9b 0x257441d86d389ce 0x156433e86cd1082 0x1bde00188210676) (w 0x17641fd81670341 0x1b443be86b5053a 0x268441182170e7a 0x14440d80250042))) (q (q (w 0x1a341f680030196 0x20ec29f883280a3 0x144420895d09ce 0x1aec38f86271062) (w 0x259438083a303ca 0x1bdc41480db1372 0x19ec0658001102e 0x208419d85590cfa)) (q (w 0x19f237bc8370006 0x19ec358883b0da6 0xc410833b0ab2 0x1b4e41b86f7105e) (w 0x79435d871f00a1 0x26e44b287010746 0x205c366882901b6 0x19ec33e80cb0002)))) (q (q (q (w 0xc410833b0ab2 0x257416e4051906e 0x208419d80511082 0x26cc36988370006) (w 0x208419d85590cf6 0x14636988370006 0xe8c1d889b91051 0x208419d867c85bb)) (q (w 0x1ce427f85310006 0xec434a88090db2 0x13fe02885110a26 0x144631385391061) (w 0x20a2289c67d1076 0x13fe29884ff0e2e 0x14c4366c33b0cf5 0x1446288867c8da7))) (q (q (w 0x13fc420895d0a25 0xc410833b0a62 0x25044e644ff80a2 0x15ac419883b133e) (w 0xb7433e85138aca 0xc410833b0196 0x11ac28a85e08def 0x1e9c36787950f92)) (q (w 0x20c44cf859509b2 0x19f42b2856d1066 0x1bdc420895d1076 0x208419d80270042) (w 0x1a3435a446b8006 0x4ac310804e8a2b 0x1e9c4cf88330182 0xa7410d873b0d9e))))) (q (q (q (q (w 0x8400f86291046 0x32c40e8819004a 0x19bc00188210676 0x1bde27f805108d6) (w 0xb7419d85130cf5 0xb7600188210196 0x15b441989791061 0x257441d867b0aca)) (q (w 0x13fc37b82dd1082 0x14400188210676 0xcec298851085bb 0x1ac441d80031042) (w 0x13fe02882dd105e 0x13643d48a050bc1 0x20cc418899f0b2a 0x20ca289c5650ada))) (q (q (w 0x4ac0c880c113ba 0x1884418804f025a 0x13fc289867d0c52 0x1ab441d88410b62) (w 0x207440c801f0d62 0xc410833b0196 0x14616e882f00a2 0x145a27fc80b0f61)) (q (w 0x269441846f7928e 0x15942b6856b1066 0x1b4c4eb80031042 0x208416e882f00a2) (w 0x1fd43da40518006 0x1b4e4ba851685bb 0x1dce33583b10d29 0x13f23c7c38312fd)))) (q (q (q (w 0x8c27388330b02 0xec41fa47b5804e 0x1aac4208383053a 0x1dec3d687b51076) (w 0x1d443ab86cf0daa 0x20bc41182a90586 0xcbc1a083431052 0x14441280250046)) (q (w 0x28823dac0031042 0x162c40dc0250046 0x20ec358882f0706 0x275431388310a7e) (w 0x156402888250cfa 0x20dc3da80031042 0xaa44144961907a 0xaa4293835292f3))) (q (q (w 0x206a1a9c0250046 0x25e2293c3830b2a 0x1d5c41582c3142a 0x206c41786d506f2) (w 0x1bbc2ca85270f5a 0x139c41980250046 0x267c4c9882e8a4f 0x20cc293883b0d62)) (q (w 0x20dc3da896109ce 0x209406580250046 0x1dca293c83d00a2 0xe0c1fa47b58b62) (w 0xa7410882e312c3 0x124bcc0250042 0x1dec4bc400583ca 0xb0c3a886cf0e76)))))) (q (q (q (q (q (w 0x20a441788230552 0x8c19783410686 0x20940018821004a 0x161440d497980a2) (w 0x206e02888250706 0x20ac367875112bd 0x20a42388a150f2a 0x189c418835309b2)) (q (w 0x9401085110cfa 0x14c42894353804e 0x21042d883530a23 0x32c40d882f0d5a) (w 0x14441280031042 0x1d2c417435392f2 0x149c1a9883b0d62 0xd4e41e8051104a))) (q (q (w 0x1d44367873b07e1 0x20bc41182a90586 0xcbc1a083431052 0x285a1f8c0250046) (w 0x20ea293c5310aca 0x15ac293883113f2 0x19ec293c5310ada 0x20941f880270042)) (q (w 0xd4c001882100a2 0x16c42894051907a 0x11ac41786ad1082 0x15ac2ac883b106e) (w 0xc410867d0a62 0xfc618584be86a7 0x4b40c88a0107f1 0x1b443be8627009e)))) (q (q (q (w 0x81c14e82150e7a 0x79435d87670632 0x26e44b287010746 0x205c1f8882901b6) (w 0x94010801f0002 0x2084065881d1032 0x20941a9866f0006 0x20dc41e80510606)) (q (w 0x20cc29f89dc81b7 0x4b409581910182 0x18a43108831009e 0x32c40e8819003e) (w 0x19bc18180031042 0xc6641786b11076 0xc0c412835301b6 0x267a06dc83d00a2))) (q (q (w 0x4ac06088330a6a 0x1e9c3138831009e 0xa7410a873b0d9e 0x25940f286231046) (w 0x8400f83f11052 0x32c40e8819004a 0xd4c33780031042 0xd4c06d83190606)) (q (w 0x20940288303107a 0x36e2ac867c803f 0x1fea18cc0031042 0xe0c4b643539302) (w 0x15942b588331076 0xc410867d0a62 0xd4c34043f18606 0xc66181831887f3))))) (q (q (q (q (w 0x20dc2d885110cf9 0x1ab441d88410632 0x20841f8882f0d62 0x12fa18cc3030006) (w 0xc1c25f43f18622 0xde451382c488d7 0x20a450a882b0556 0x20bc358883b08d6)) (q (w 0x94011831907e2 0x20f400f83030196 0x84293401f80a2 0xc41089ef004e) (w 0x7e41e8051003e 0x852028c33b0cf1 0xeec4e6431983ca 0x11ae2d485e487e3))) (q (q (w 0x1e6225fc20105f9 0x7d417e45118fca 0x149e228860e8a27 0x1fec36c87eb0ccd) (w 0x244a3a5c6890e7b 0x43a3a8c9190a9a 0x24523ccc3150086 0x24123d3c5550ace)) (q (w 0x205e3d389070aa2 0x180a40cc1ff0c29 0x8b240dc4a1093a 0x25e6192896d83fa) (w 0x1fec36c88091265 0x123449d49938d0a 0x15dc09981370922 0x8e611c823f0af2)))) (q (q (q (w 0x13e24cbc0b10581 0x1ae24c5c8051316 0x2c427c46b98d76 0x1b8637080548d77) (w 0xb024d0c0b109f5 0xce411749a5815a 0x65c1d783fa9363 0x26d615482ec9367)) (q (w 0x26f6128824d07f9 0x19a4dfc4430a39 0x1fe435e493f927e 0x1cc600487310d7b) (w 0x1c224e0c0a305a5 0x197a4e1c75b1016 0x136432b49c589b2 0x275619182ce93a3))) (q (q (w 0x226c1ea86ad0829 0x224336866910f6 0x34443749dd8116 0x27a62d8869093c7) (w 0x1cfa36bc6d70f01 0x80430a473f833a 0x27ae10086188f03 0x1a424f7c3390cf1)) (q (w 0xcb44b649f18c82 0x27ee045808713f3 0x146a4fec29d0cb1 0x19b406886d90f62) (w 0x34428d47b18f4a 0x15c050813c93ff 0xa7410c4a0180d2 0x27fe33689fe940b))))))))) (q (q (q (q (q (q (q (q (w 0x1d8a37bc6f709f1 0x28363dc8a078fa2 0x1b564e286d50fcd 0x285e02d80570b49) (w 0x286607483270259 0x203c3afc7f50ebd 0x289e29f81029443 0x1792514c0b10585)) (q (w 0x28b62a08a2b833a 0x1212517c5550cf9 0x28c622986210aaa 0x19a519c08d010e) (w 0x1564366496992d2 0xd1c060834a946b 0x28e636187ca946f 0xafa36ac6d50f9d))) (q (q (w 0xcbc0964a3b8552 0x28f6044808701d2 0x28fe33e83290d69 0x1a14520c9af0f91) (w 0xd4c3484a438bca 0x291e1a98684948b 0x1f72524c0c1025d 0x195c525c8091016)) (q (w 0x201c0f782be949b 0x29462738a16949f 0x294e03680690bad 0x24e438f4a5594a2) (w 0x295e27f87c69273 0x105a52cc3790d09 0x22c044840d0d3e 0xf54194841494b7)))) (q (q (q (w 0x2976356808b0112 0x297e1b6857f0d09 0xbbc15f82090cb1 0x1b443ad87df0ea6) (w 0x1ff440086d90d9e 0x34431f8a5f0ff6 0x21cc43786a30552 0xcfc1a0836d10ee)) (q (w 0x10542098303066a 0x19b4356808b0112 0x295444b8a5d10f6 0xbb2530ca51111e) (w 0x19b4181834113c6 0x221c081889293c7 0x19ec29885610aba 0x1b3c3ad87c913c6))) (q (q (w 0x278e3fd87fd0db2 0x21dc1b6833514b5 0xac44f18a590d0a 0x29841d183cf10fe) (w 0x223c50b85a70afe 0x297443d86ad14a2 0x17924f1ca55112e 0x296e0ce89ff14ae)) (q (w 0x15942ae886f1126 0x18844434a6192e2 0x294444788970a7a 0x2449c81a094c7) (w 0x108c0dd813f0126 0x15e42bb866702de 0xb04422881d00fa 0x1d4c1fa83fd057e))))) (q (q (q (q (w 0x1b443df87eb0ef6 0x1ff440086d90d9e 0x221c29c86850ff6 0xe0c154829d0c42) (w 0x1b341a1887710e6 0x19ec1818a6310de 0x220c33685310cee 0x2944447889713c6)) (q (w 0xafa09fc57f0b4e 0x18fc32c46cd943e 0x278c53088828db3 0x285c528888f112e) (w 0x4fe09f857f0b4e 0x21bc2b0833b1491 0x179426c819d110e 0x1fae04480870bc2))) (q (q (w 0x21c19d85651491 0x17b42ea49398112 0x29440368069027e 0x21cc18882c0827f) (w 0x19f4097862d0146 0x21bc4438a1f865e 0x21c298853b0a72 0x158450f4a618112)) (q (w 0x13640ce888710de 0x21c53085e10bca 0x17b44b84a1f8112 0x1d4c50f88930aba) (w 0x200436786d10f92 0x15fc4db82ab0ffa 0x285c528888f0b4e 0xe0c09f887b112e)))) (q (q (q (w 0x2842368c9e31106 0xe84368887f1402 0x295402c805710ee 0x1b4609f887b13c6) (w 0x225c50b850105bd 0xb7e09f887b0da2 0x1b3c16887fd14bd 0x1fac07987c9017a)) (q (w 0x1a7c44989b90a76 0x24e443782df0bda 0x4fc43d86d10646 0x295444b89e31106) (w 0x169c50b8a51111e 0x4fe2bf8069108e 0xb7e02d80570b45 0x18da280c6ab112d))) (q (q (w 0x1f443e745ed92a6 0x1b4637880668d9f 0x13c2378c9370f49 0x1a42278c0170036) (w 0x15742d246d38da6 0xb7c02b805b112e 0x1f3e1d5869285bf 0x1eb63d6895b0581)) (q (w 0x1fae0ef861f0c0d 0xb824a9c7e50fc5 0x1a12170c08d010e 0x189c170495b8706) (w 0x278e2bf868085c3 0x2806405880913e1 0x16ec4f18a178ff6 0x140444d49e3911e)))))) (q (q (q (q (q (w 0x168c2fb89e3143f 0xb7c044805700b6 0x287a4f1c13f011a 0x223c4f18a518cd2) (w 0x15c02d85a30bee 0x4fc04682df0112 0x278e30d861085bf 0x16c2d284e705bd)) (q (w 0x14e408142df80ae 0x295619e840c8207 0x1e5a52fc7830ec9 0x281c3cd47978fea) (w 0x1c363fa870c8f37 0x13d23d4c7f50f51 0xb82503c6811436 0xb3430342e18ac2))) (q (q (w 0x298e14e865e94c3 0x21ba532c2a91291 0xafa533c0cb024a 0x1f6c3834a698556) (w 0x35e03380d70de6 0x2362376c7f70dd9 0x282a535c2ab0552 0x1fb43334a0b807a)) (q (w 0x256401786068fdb 0xb3c0ae80c692b3 0x14cc27a4a6d85a6 0x10141ff82f894df) (w 0xf761ee894e94e3 0x29ce068853d0a39 0xf0c53ac5c50d29 0x1a140a285e494ef)))) (q (q (q (w 0x29e640087cb0b32 0xc0253dc4510c29 0x19b44774a7d8402 0x19a44734a7f91b2) (w 0x19b448c4a8191c2 0x236a540ca810cd6 0x24cc3498a838756 0x2a1e0fe82f8950b)) (q (w 0x1b6a3c5c7f70f15 0x1f7a36dc0670dda 0x2a2e3418a89935e 0x10dc2414a8d8cb2) (w 0x2a46316867e951f 0x2a1a549c6290cf1 0x53c0d84a95864a 0x77c11041b182f6))) (q (q (w 0xd940d8840c952f 0x2a6e27085f09533 0x114c31289271251 0x2a7642e8835121a) (w 0x2a7e3ff87fd0d05 0x19f42b6809f01e9 0x2a74488885d0a1e 0x121a07aca950c56)) (q (w 0x3444544aa18092 0x11c32486da9547 0x4344f48a7709a2 0x1f1c38488150bd2) (w 0x1d6c3b2880b0f06 0x1b6e06885b10cda 0x1d6e4f4863f0c2d 0x43438887d11026))))) (q (q (q (q (w 0x794116804108f6 0x34418486db05de 0x243c298856d1152 0x1ab4358867d1226) (w 0x81c444883310b6 0xaa4315866d08ba 0x2a7420681911222 0x2a5446f8a97119e)) (q (w 0xafc4bb82ee8083 0x8bc11681cb03ca 0x20543ad47118552 0x72c15f87590f06) (w 0x1d66154866d044e 0xbbc3adca9f0eb9 0x1c4423d875903ca 0x15b445480d10612))) (q (q (w 0x1ac433e8913121e 0xaa4315866d0d5a 0x233c020836d1222 0x2a5446f8a9d152e) (w 0x1c462c286808083 0x1d66024856d0259 0x1f8c34085df0cbd 0x1b6c3ff87e50ffa)) (q (w 0xc24177875d0ec2 0x87411088cf0552 0x2224419885b03ca 0x14ec146866d040e) (w 0x292c32c421d81a2 0x183a2efc9e90443 0x18fc2ef46db8886 0x874315866d0c22)))) (q (q (q (w 0x1d64489890f1152 0xa3422e86ad0d62 0x71c1b1421d8816 0x10410e89108817) (w 0x3d454a88df153a 0x3d602481248083 0x87604c81510191 0x24422efc1cb057d)) (q (w 0x1e1a020c0411526 0x1b8c3a647598fe6 0x2214fc29f00aa 0xcfc48846bd8d7a) (w 0x190448940418082 0x1b8a3a6c6ad0dc7 0x1d963a6863f0d46 0x202c40485ad0d21))) (q (q (w 0x2a64146865d0fba 0x136454a88df0cd6 0x222c0208903121e 0x8b40fb89288f0f) (w 0x1040268787080e 0x1e1e42e888b106a 0x1e1a404c3f913e1 0x244c51185590cde)) (q (w 0x1d9419f86ad0d62 0x1e1e54586568ecb 0x1d9619f87651525 0x147a419c9af0f65) (w 0x34418482ef141a 0x27a2494c2a90cda 0x13643a68a8b949a 0x1ab43588913121e))))))) (q (q (q (q (q (q (w 0x243433680411206 0x265454a88df0eca 0x1f8c3f287cc8083 0x1d9626c8a8a8e9b) (w 0x1ba23f1c5bb0a2d 0xb02374c0550f8a 0xe2c160414b8296 0x16dc34a40ad815a)) (q (w 0x9d41754a8b8786 0xe2c342427584ee 0x10d254ec5991533 0x10d623784710832) (w 0x1a9a552c1910bd5 0x96c1234aa78b9a 0x1bb6376806684b7 0xd92020c0411221))) (q (q (w 0x1ffc3eb4aa9830e 0x1d4e3fa87528faf 0x25ca555c43b0c0d 0x124097497383ca) (w 0x1f663f287d8955b 0x1b8a4f6c9ed0bd1 0x1c42371c041079e 0x20343fec7ff0ffa)) (q (w 0x1ac448786e30d26 0xf3c489866b0746 0x10602083c911be 0x2442371c9ff1151) (w 0x10648889950082 0xe82557c0490259 0xc4c1fb4ab180c2 0x9541534ab3833a)))) (q (q (q (w 0x185e4df8616956b 0x8724dfc2f103ca 0x2240d8421d8056 0x78e01681e28363) (w 0xa9a0d9c0890365 0xbc22042a78116 0x3de01d80f68883 0x3ca102c03d0409)) (q (w 0xec07840f38076 0x253e01f894e81e3 0x12a026c0390099 0x2240d7404b8072) (w 0xa9604582a4835f 0x31a064c02b0191 0xac06240c78056 0x31604684e28057))) (q (q (w 0x13a271c08d09c9 0xfc22d40398072 0x116e31189fa809f 0x2a5a272c5591479) (w 0x22c55a49fb8662 0x2a5e3138a2e947b 0x11a05ac0230169 0x8402240478042)) (q (w 0x136e04284da808b 0x1122219c0270865 0xdc2254449806e 0x7c601a81f08897) (w 0x3720f6c03503d9 0x940e940dd8066 0x75601281d483a7 0x68205bc023016d))))) (q (q (q (q (w 0x2040d141a18102 0x67e040819e8347 0x255a06cc03301b1 0x187453d4957807e) (w 0xf7601f83dc94f7 0x29ca4f4c66913d1 0x19ac53b4a738cda 0x2a2e3358a8a94ef)) (q (w 0x223b2c6690ec9 0x1b1400446c18d82 0x1b2636480088d8b 0x152004c6cb0011) (w 0x1b9402a46cb8dce 0x15637580548dcb 0x19a373c6f300cd 0x1be404a40678dea))) (q (q (w 0x5e638e8178812b 0x94a0e0c7270381 0x1e7c24d42538e92 0x12f63d084bc8937) (w 0x199a375c7f10ccd 0x1f940e046678fde 0x94e3f282528383 0x1ee224dc7e50935)) (q (w 0x1e0c38946f38fa2 0x1be63c1876e8deb 0x1efa0bcc78302f1 0x202c04a47139016) (w 0x1c763ff876a812b 0x1fb2393c7ff0f81 0x1fd433347498ffe 0x1c063fb87008ccf)))) (q (q (q (w 0x1caa397c7f70e5d 0x1fe43a2472b8ff2 0x1bf63f986fc8e8b 0x1b02382c7f30e09) (w 0x1f6c36246c18fe6 0x1b2e3ed86ca8d8b 0x1b22373c7db0dcd 0x1f1403346c98f8a)) (q (w 0x1b7e3bb86de80cf 0x152004c7770011 0xec00e40558eee 0x1ce039801c8077) (w 0x7201ec03d0039 0x1bc00e403f807e 0x1c6038801c80df 0x723b5c8470039))) (q (q (w 0x213c00e476f90aa 0x1e0e435801c8eef 0x723cfc8670039 0x218400e47a190ba) (w 0x46008807a803b 0x1ea009c01300f5 0xc40234015802a 0x1160188044808f)) (q (w 0x112023c07f008d 0xa4026404580fe 0x12e014804a809b 0x28f2014c0290071) (w 0x207c3b5403984f6 0x1dae416876e80f7 0x1e0a3b7c8270eed 0x20fc3cf47779086)))))) (q (q (q (q (q (w 0x1e7e41a87a08f07 0x23c200ec8390039 0x276c1fa47a18b0a 0x1efe12b81e28f73) (w 0x1f060ce831707f9 0x1f161d2830b07e9 0x1efa3e8c7a10d01 0x71c17c47bf838a)) (q (w 0x18623edc8e50f06 0x234a3f2c03f007a 0x1a0434183790b0a 0x22823e8c7d10fdb) (w 0x22723f7c3170616 0x1fbe3f788b5061a 0xbba3f8c0870051 0xeec34a47f3941a))) (q (q (w 0x1a5454187f58cd6 0xeac1dd88da8fef 0x1ffe29e89fe8ff3 0x722405c1ff0c31) (w 0x247240fc2850512 0x34428f48278b0a 0x30c1cd82d0905b 0x135c268893e906b)) (q (w 0xe941b983f49073 0x13042628484907f 0x210e2c2891a8983 0x2462423c2b105d5) (w 0x2452427c91d0b52 0x213e42785ad0b76 0x1e4242ac5a911a1 0xdc25984490012)))) (q (q (q (w 0x2186365872490bb 0x1d244064867833e 0x1b424edc7f510d7 0x1e2c22447058e0a) (w 0x19e23c5c4330f0a 0x19a44864a3d865e 0x8e431b4a839226 0x19ea4a8c71312a2)) (q (w 0x12543c54ab58682 0x108425684f508be 0x10cc0048788895b 0x145c25685e08013) (w 0x17a255bc6cf095b 0x11ba55cc0850102 0x159455a4abb89b2 0x2af609b893a956b))) (q (q (w 0x19ea55fc0cb05f5 0x2b0e2b28ac1865e 0x19ec194832f1149 0x3ec07e85e4958b) (w 0xefc1de893e81fb 0x2b26149865c958f 0x183a565c29d1389 0x131c0274acd8c36)) (q (w 0x2b464068690959f 0x1c62569c3bb05d9 0xc441fa46fd8dfa 0x2b144704719853a) (w 0x2b5e4ba869095ab 0x2b6629985391205 0x2b644878535120d 0x6c0e1895895b3))))) (q (q (q (q (w 0x181a56ec20515b7 0x2b862158adf8396 0x23f2571c4fb0586 0x1fd41d588e30ed2) (w 0x8e41ad4ae58d2a 0x199a11cc76d0f86 0x204c3d482dd156e 0x23723b6c533101e)) (q (w 0x1f023e1c8f70652 0x6dc0f84ab7853a 0xfd20f8c21b0432 0x9940f14ae7853a) (w 0x1782574c6070c06 0x1782269c58309a6 0x239a230c46108be 0x1f043e288b1065e))) (q (q (w 0x2bae2a686768b07 0x1364576c6410cad 0x2bc620c844a95df 0x1aea579c209108d) (w 0x3a40944af58a82 0x13642a285e095ef 0x2c44c48af495f3 0x2bee288870e9313)) (q (w 0x2bf62cb85931279 0x2b9257fc55912e1 0x156433d4ae58c36 0x2c0e32089329603) (w 0x862582c04308e1 0x4401e4b078086 0x2cc1604b09802a 0x199a585c2ab06ee)))) (q (q (q (w 0xa4c41c4b0d8bf6 0x279a587c6590cae 0x7445344b118ada 0xd04580437586ea) (w 0xd0419488a09603 0x2c562aa89e69627 0x21ec43784e5111d 0x2c661f985e0962f)) (q (w 0xbb413a870501b1 0x1c1621784f484eb 0x2c6e03f80830435 0x239a58ec5591581) (w 0x1c1258fc901074a 0x1b4436086e115fa 0x256257ec6ed125a 0x181a590cacd08ae))) (q (q (w 0x16c428d4b238856 0x1b8438286bc964b 0x2c9e057810e8e0b 0x1c1637687051259) (w 0x2b5258cc5b51631 0x2b144504ad59602 0x12e625c85169653 0x13e21f7c5c307dd)) (q (w 0x2cc1624b2b8156 0x2cbe57f88ac965b 0x1b84598c4311215 0x107430386b90c4e) (w 0x246453786670856 0x2ac05888b115fe 0xb0448f81cb039a 0xde45348b0b06ea)))))))) (q (q (q (q (q (q (q (w 0x226443488410556 0x296440087530f52 0x73449d4b338b2a 0x42a59aca6906ea) (w 0x42a59bc75713e6 0xe01180210006 0x2ce62a685651155 0x22fa59dc3790d05)) (q (w 0x1b3c2f24b3d89ce 0x24ac0564b3f900a 0x4c3c14a9d953a 0x247c56188b09683) (w 0x2d0e183831511ce 0x1a442bb862f0ccd 0x1fec38989810b5a 0x27d25a2ca591002))) (q (q (w 0x27d652c87fb1302 0x27d25a3c3530d29 0x3a417d49f58b0a 0xaac2c28b449693) (w 0x2d3604288389697 0x2b125a7c43d0c0d 0x1c0c48d4ac58a62 0xeec1d588e311fa)) (q (w 0x2c4597884e96a3 0x1d4c4c082c10d2a 0x162c52c88010ff6 0x213a597c2ab06f2) (w 0x260434a861b15d6 0x2cbc48787ed0ff6 0x1fb65a58b511236 0x2cbe15588431689)))) (q (q (q (w 0x2b9258ecb1d109d 0x162c52c87fb1302 0x22b45618b1d121e 0xc1c5a588e31236) (w 0xc6a572c7ed062a 0x15dc25a86ed0ece 0xc6e2d6869115ea 0x179445f80ff0a35)) (q (w 0x227433d85310a9a 0xc6c45e88c31586 0xb7438989810d9e 0x1fec40288b50f52) (w 0xeec1de83ab1002 0x16b44fa8a59077e 0x2304438884b0b0a 0x3fe3f6830315ca))) (q (q (w 0x67c38f85fd0d71 0x4d456284230bca 0x15dc2bc8133026e 0x239c48f88b1163a) (w 0xc1c18883150cce 0x210448e82ab1666 0x1fec389880110d2 0x209c52c88050d9e)) (q (w 0x1d9e273884e8637 0x239c1d28ab51201 0x40c3a847ed9586 0xca4313867b1216) (w 0x2adc4804ac58ed2 0x20e42f04ac5958a 0x2b9644c88691082 0x2464485862715d5))))) (q (q (q (q (w 0xee4572853b0a8a 0x2a7456288e7076e 0x247c3b387ed1162 0x2474155837906ea) (w 0x201436788010ea6 0x209c52c88070dae 0x2d0c462831b1226 0x1fb6462831b1226)) (q (w 0x1ae4365848b0aed 0x210405b86fb0dfe 0x179205bc89910d2 0x3f417646fb81f6) (w 0x1d9c05b8ac511ce 0xdd416081cd123e 0x1d7c3a9891d14d2 0x201436787131002))) (q (q (w 0xc6c48988070dae 0x1fb41ae8133026e 0x29643fd897d0556 0x2d0c4628379104e) (w 0x3fc462831b1226 0x3f642388c6816f 0x4400a80130edd 0x6741fb40ff90ee)) (q (w 0x232a37fc3730637 0x1a5446383ab0e06 0x1c0e46985ad0fea 0x1c0c40689af0fa1) (w 0x2b4a381c34f11aa 0x26bc340476f8562 0xefc1de892c8fa3 0x29a63248ac88fdb)))) (q (q (q (w 0x2de05b870311ad 0x1c0e15583771349 0x52a4d2c44308dd 0xc9c5a4414b86ee) (w 0xeec1d588e311fa 0x18740b64a9d8746 0x2b2627388fa958b 0x21620a5c2ab0295)) (q (w 0x2aee01b80311576 0x67c569c6e70e49 0x11bc5788b0495cb 0x2c7626a865695e3) (w 0x136408181470bd1 0x2aca5a1c5391667 0x21825a2c3ab06de 0x17840b3819f09ae))) (q (q (w 0x1acc05b48618bca 0x2cbe597891a96a3 0x134c5a9c195127d 0xeac34a4b558bd2) (w 0x1c661b7871896af 0xdd449e4b598756 0x269a381c3150e06 0x15640964b5b8ada)) (q (w 0x18840b64b5d81d2 0x147c27f879296bf 0x296452085e08f27 0xb125b1c58516c3) (w 0x19625b2c023004a 0x285c59d4b678532 0x2da649582c0942f 0x29625b5c315132d)))))) (q (q (q (q (q (w 0x189c2204b6d9256 0x266a5b7c6050c12 0x26bc3ae4b718aca 0x2dd654f880c96e7) (w 0x2daa5bbc767142d 0x2de61bc82ab04f2 0x166c2ce8b67158d 0x2cc2188ac696f7)) (q (w 0x241c56c84f909ea 0x243c44888631076 0x2dec3d48b5b16ce 0x218c41d8891121e) (w 0x254c2df8a9d122a 0x22b459d88011006 0x243c50b868f16f2 0xeec471832916ee))) (q (q (w 0x2cbc5a586b51182 0x1d4c1604a9d816e 0x2d2e1bc8b74965f 0x1d0a5bbc5591335) (w 0x2a7654e8b4b9696 0x362569cad30341 0x17ec36040d98122 0x4bc5ad802896f3)) (q (w 0xff42c188b10322 0xa6462889b0f82 0x2d822c1c627169d 0x242c48e84d9104e) (w 0x247c4af81cb0b06 0x64436785e696fb 0x29641a0812f100a 0x14c42a288271162)))) (q (q (q (w 0x242c48e84d916fa 0xaac16080a30b06 0x247c4af81cb06f2 0x2cfe59f8a5896fb) (w 0x239c01483a515e5 0x1fc45be86b48053 0x247c4af81cb0b06 0x189c5984af38ece)) (q (w 0x10ac20e8607166a 0x21a442084f50cce 0xb040558b0b1132 0x257c0e587a90556) (w 0x29644008379118a 0xa44804b318b2a 0x242c54b8341065e 0x14c4299853f1232))) (q (q (w 0x201c3af86d71662 0x2dac52c88b11002 0x28c57989130b2a 0x2474155895f0582) (w 0x9e4462891f06f2 0x2dc4458402986f2 0x179a579c303062a 0x2d744274b319482)) (q (w 0x201436785eb0322 0x165429f8a5916c2 0x136447388b1123e 0x2bcc4894b35923a) (w 0x2d6c3f8890b166a 0xc1c18a88b10606 0x2a74462891f0052 0x18740294029816e))))) (q (q (q (q (w 0xc6e1d5831a953b 0x1a02578c79715e1 0x1bec28d4af39482 0x1ea416e86cf09f2) (w 0x20e429885e08df7 0x20e6342837d134e 0x2d9c41c8599161d 0x204c4d789530d9e)) (q (w 0x1904348880d1022 0xeec1de88c70652 0x21d44268825077e 0xc0c19480fc9073) (w 0x2c3e2ca868081fb 0x13e259ac9c9119e 0xb743d4851b01f6 0x26bc1948b3496bb))) (q (q (w 0x2df641c8695101a 0x794068874711a1 0xd0407e82ed113e 0x231c1588b350606) (w 0x20343af89af16fa 0x233441c8695101e 0xdee1bd868281fb 0x1f2c53c84d30dc1)) (q (w 0x20e62218acc8e8f 0x18fc26c804308de 0xb7441c8516966b 0x20941bd874716fb) (w 0x21d432386ed0c7e 0x14e41de83bf109a 0x197e14c865e96ff 0x1b3c59984d3158e)))) (q (q (q (w 0x2dfc401880512a6 0x21d442688250a72 0x1d1a599c64709b2 0x20942a28b350f2e) (w 0x21d41df86470dda 0x1d1e1bd83bd109a 0x200259ac3291691 0x1514021874715e2)) (q (w 0x2ccc4688b35113e 0x213432381010f22 0x1ad407e84d910ea 0x22cc4698b51016e) (w 0x231c1de83bf0746 0x1d1e01488d70776 0x13643a38a4d0d21 0x2d4405b86b501fa))) (q (q (w 0xa446b88b311a6 0x17a42cc8b528e8f 0x13642a28af909a6 0x20444a98aec8b33) (w 0x3f426c87470d2a 0x2d4446b88d31166 0x16b405b86b50052 0xa601488d711a6)) (q (w 0x2cb205bc31111fd 0x147207ec2ab06ee 0x17da3a3c0370066 0x2862576c089011a) (w 0x17e250cc1ad0aa6 0x2bb4044808d027e 0x2bb61ac8756827f 0xef4578c6490d25))))))) (q (q (q (q (w 0x214041865c965b 0x3342fe86c09667 0x2c3416e851b0cce 0x1e6457d8b04819b) (w 0x1c0c0d184d50862 0x2bee05883151616 0x17ca4cbc313132d 0xa541fa4b35835a)) (q (w 0x2bde1938af696a3 0x15da5a9c6f9100d 0x24425bfc7fb0e26 0x166c5634b818b16) (w 0x29641bd8b838b3a 0x22bc0d68af6970b 0x245c273891116d6 0xaac16080a30b76))) (q (q (w 0x23fc1dd88e506f2 0x9e61bc82790756 0x251658685fd1289 0x22bc5a485bb122d) (w 0x239413c8303062a 0x2cb213cc3a30776 0x24f437c892d102a 0x15cc2c7859106ba)) (q (w 0xde41558a5906f6 0x1fea37cc5c10b7e 0x219441e86f912f6 0x1e6213cc279112a) (w 0x1e660588b6b1352 0x244457d892b1709 0x154c2a58909115e 0x1bb448b871f0a9e)))) (q (w 0x17642df85bb0fda 0x14c444a8865107a 0x25ee1d583bd077e 0x1d4c4578b6b1221) (w 0x245c40085530a96 0xde415585bb0df2 0x25ec44a8865107a 0x9e60148a1704f2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1261056277933662213),(2,15570165799),(4,188188649182078803550041849860),(8,927837191354343568),(9,927837191689978000),(10,927848737300267152),(14,963876983758012502),(15,188421),(20,9371954894728304967739),(21,810733705035423890),(28,12886352043),(29,873787398286360708),(30,873790147803627652),(31,896322989347455108),(32,954869236425367636),(34,145138219417609),(35,145140367032329),(37,92369178460297),(38,109961364504713),(39,963883583378350274),(40,1153058409375244441),(41,129757943079113),(42,15089778950057228369924),(51,14942214005766452543494),(55,873787398823231620),(56,873794545850138756),(57,932351786366419076),(61,106663500726417),(74,15237235799160585879571),(86,11363446580124630360089),(90,10182836931263069331474),(91,1116998264529788969),(98,114912791199944),(99,954848893111279762),(100,954862087519248530),(102,69958675686976109799850639897743376388),(107,1582161660512826952449269436645382),(108,10256777031044749778965),(109,1121523864993988761),(110,10256777044239291965458),(120,819742003801809042),(121,963857191877664914),(122,60755311598650549368701076),(123,963870386419851410),(126,11363577187812560371741),(127,927840490963058740),(128,15089787958356128956422),(129,12986944728738600509513),(159,140752589619345),(165,11363613216609780801565),(182,130857454723273),(185,3547433),(188,130869688240410236721250326),(207,10625612834976808796184),(208,10625756950164884652056),(209,10625756967207516225564),(215,864779649745649816),(216,123156108107928),(217,1008911880453079196),(224,128451984121095870547787811),(233,1315075283132653602),(234,1315079681447600162),(241,810742502202319010),(246,1324083581899038754),(247,3547445),(248,732949361370965355011336642568),(258,819750800968704162),(270,116560313409685),(272,25703596080),(273,136903694655657),(280,10920765256400910974984),(284,69786376553010534377058747752011317252),(297,15680002705022060412964),(301,130303806234786),(314,231980319689544655200211602975298627634224229861425158),(316,5152346111994870396988058885333033),(335,1541621601013594069809542570573828),(338,97318457409704),(339,105564995961004),(350,2695465),(364,2629941),(365,140754602934479),(366,3449175),(367,1810577),(368,136903493492881),(370,140754602877135),(371,869299193969549462),(396,10921224619164856254472),(397,792320012116377257676477235225),(425,3137917),(426,1153058409375506633),(428,3514697),(442,11363460092572981370921),(445,25501851693),(482,1582186424452580546205703156662278),(494,8818439988574923710608),(503,115465033918165533286129743),(504,14093884482798926389303),(505,1720444884563402831),(508,3137628),(517,855787295844130979),(537,1459208065542299714),(538,6653432561742672270328814633025540),(544,954875284611965122),(548,1468216364308684866),(549,1468220762757849154),(557,136901479964817),(560,106389051217826614434390085),(565,12986944727638820446240),(589,15680146837804470059076),(598,479174404017812610725330506104018398011477),(604,103367511508603431482482767),(606,126941269766614630185648198),(607,101167352012950),(608,8560293671679284551816),(617,12986944728738331992137),(621,12396644407632502292552),(625,123159329751244),(626,1121514516997415057),(632,14363033763),(639,3383639),(640,141304358772881),(648,3481929),(649,828762948092846230),(650,141302278127743),(659,130857454657737),(705,136903493492900),(716,479133691420869892115369451692353715748868),(751,11363937476332707291186),(758,209464347869226),(779,846822926517504091083363770390),(815,202315508588585),(819,231455117295666),(860,14351864145614343290884),(861,12544200349672429494297),(862,14499438098204019703812),(863,210015244443710),(864,14647012050793696116740),(865,3449129),(866,14794586003383372529668),(867,1148524020402397338),(868,14942159955973048942596),(869,14794631044877875544068),(870,3394471156330082484260),(871,3514721),(872,14610172612439680614406),(873,38387748699813513714655302),(874,194070312460336),(875,3547457),(876,24698019888),(877,15973810247),(879,3350793),(880,14315015698961427202052),(881,846815065547873268534287695927),(882,14610163604140780027908),(883,14794640053176776130566),(884,14942204997467551956996),(885,233104384737330),(886,14351918195407746891782),(887,1531277205526192133),(888,2793783),(889,3514711),(890,3547417),(891,292182262422707962826025648148),(893,71288390460592420228592800441469411353),(894,2318613),(895,96717644530288698228932633),(896,3186967),(897,7971749568271073798052581579292676),(898,254426609642326730393683722865885989214686525366779908),(902,3449113),(904,3113057),(905,3383643),(906,3186971),(907,136903694672053),(908,11806208975238712434729),(910,3416379),(915,3416411),(917,3219749),(919,3186983),(920,10883876259756947587076),(921,3252519),(922,3481897),(926,209464884740146),(927,106389051217824415411085337),(928,1121523865061089461),(929,210015244697662),(930,3219755),(931,1540295949653041159),(932,229256094040114),(933,531478638273986610),(934,3023201),(936,9372067505057135509588),(937,3449141),(940,3252549),(941,2547772),(943,3449143),(946,572017632325853257),(947,139653010858079),(948,1153058409375342775),(949,873800593164091450),(950,948297736983371661381382873138),(951,93696437024585678647123990),(953,1720444882952658999),(955,1144020968852832382),(960,127556637876387),(961,136352462291090),(963,7382630460),(965,2878034388657554104386),(967,208913719369781),(969,99438502518291394397257750),(971,3449161),(972,1785062516993135567928189341925401),(973,2695479),(975,954869784503271508),(976,123157785321530),(979,1121515617716535382),(980,3449173),(982,12580949705037439189012),(984,12581102845019237572633),(986,14093884482798926438455),(988,11474167581912007639088),(991,98967523492005),(992,96717644530287597978984473),(993,9187379370342488735798),(994,96716463916148333144834089),(999,14093884494345342033979),(1000,3416156),(1002,1720444884563386430),(1003,3416427),(1004,3481963),(1005,74960559008592703884771382),(1009,12618144968447101689926),(1010,1071963374814904452),(1013,13154820265),(1014,118479416146543790858043398),(1015,819747501359243321),(1016,13423149193),(1017,103669742715787666243502102),(1018,1720444882952609847),(1019,115459500142646349741670459),(1020,864791192536604731),(1022,3416161),(1023,12617996332615961337881),(1028,69826907979868),(1029,130855172694179),(1035,1121515610670022728),(1036,127556637810851),(1037,15570968781),(1039,131403384914083),(1043,139653010145373),(1046,846786653651262990049712988185),(1049,3121495),(1050,959372835851509917),(1052,16712056903),(1055,11806208973589243682864),(1057,16644833373),(1059,93696104730990772742447142),(1063,139653010866271),(1066,963869282814124084),(1070,22670015768712770910044164),(1072,3925063200120050147087199016412886177262206980),(1075,1541621599501957116888347532460036),(1077,210564396367922),(1168,1117015867253227609),(1169,127556503642281),(1170,127556637876393),(1171,127556637761699),(1172,232759326963731764562383650841),(1173,3121461),(1174,14462598659850004201478),(1175,1582191371073917402547305542893572),(1176,25501900853),(1177,1720444884026351671),(1178,869299194237984922),(1179,3383607),(1180,1121513417351569553),(1181,1541626551262151142884897198227460),(1182,14499483139698522718212),(1183,1582216129875072045039775274549252),(1184,3137877),(1185,1878051628054650900),(1186,69958594557339206239609875565350273028),(1187,2810197),(1188,767558490878627124790486777881),(1189,1148548761293119647),(1190,8264952076524132671509),(1191,1076469725167599760),(1192,8376907542738933651558567149355012),(1193,3481969),(1194,136902486597795),(1195,1148549309974954128),(1196,1044951675205861540),(1197,208913383825461),(1198,1148554809278136473),(1199,1387141124581662756),(1200,11806208975238511108144),(1201,1153058408301600951),(1202,1121496924677259414),(1203,1387139475112869893),(1204,12064521930267762491398),(1205,1585320401457315920),(1206,8560118013149794607240),(1207,9482495753080947548314),(1208,17181909208),(1209,15569838119),(1210,3137879),(1211,2548021),(1212,8560158545546440941704),(1214,3383611),(1215,25502163004),(1216,3383679),(1217,1121523865061073065),(1218,3416405),(1219,2793781),(1220,240188176051413633051618738201),(1221,1715922041469313044),(1222,1121523865665339585),(1223,1153058409375342773),(1224,1720444884563509327),(1225,4685968441262798757943),(1226,140754200043689),(1227,93090424349585941761245209),(1228,11474127037969012654088),(1229,16711876792),(1230,136903627808952),(1231,186922882998277),(1232,12544182333623511719961),(1233,3416373),(1234,12101960377063193518088),(1235,136903694819512),(1237,1121523864994226360),(1238,1121523865665331393),(1239,3416445),(1240,75264192375509168277454984),(1241,96717644530285399425548319),(1242,93696104730989123407880214),(1243,208913383825467),(1244,1121500773102297238),(1245,1720444884563451966),(1246,11806208971939237896224),(1247,465557790360468409021856160273033511493654),(1248,101167217803285),(1249,2547993),(1250,202316649668656),(1251,3219739),(1252,136903493492920),(1253,1121515067961417897),(1254,1720444883154165822),(1255,186922681532436),(1256,202317522280521),(1257,3440732),(1258,1121499673590669476),(1259,1153058408301600949),(1260,2892117),(1261,38387748645770316239790130),(1262,9187347844600240726103),(1263,2793564),(1264,999917878962102422),(1265,16712056998),(1266,1153061707440644286),(1267,140754200232137),(1268,1720444884026662999),(1269,130855172759715),(1270,14130642861308324216864),(1271,1153058409375244457),(1272,210015244697694),(1273,3514649),(1274,4686004472808731009077),(1275,2548009),(1276,9187523484438033145992),(1277,106115422920873),(1278,202317522018345),(1279,12617996333166656675865),(1280,227057674928222),(1281,1589840495369896030),(1282,10920765256400910991368),(1283,50583441154116),(1284,227057674674238),(1285,927846537807249552),(1286,2810167),(1287,17181909176),(1288,1148521271623344282),(1289,130857454461097),(1290,869297544769233046),(1291,572022030170808373),(1292,8302003213204337139848),(1293,3121493),(1294,28186517564),(1295,141302344851582),(1296,3137847),(1297,136903694680233),(1298,136903694672041),(1299,12986944728738600493129),(1300,93090424309049696622772249),(1301,106389051217826615440973849),(1302,106389051217826615239647257),(1303,1121523864994128056),(1304,1121514518675529864),(1305,136903627710609),(1306,1153058408234393753),(1307,74961259993875254596665493),(1308,2892073),(1309,11363464596172743024676),(1310,1153058409375260825),(1311,77682855977753234525323447),(1312,3121505),(1313,3579091739248066789408),(1314,1715941284936269918),(1315,25703448636),(1316,65289853400927223680278664),(1317,3137905),(1318,25703596112),(1319,14056689230934203318308),(1320,1157548809024102487),(1321,139652943757457),(1322,58337681405927365620793497),(1323,2892119),(1324,208913383776309),(1325,240188780772721991278920130585),(1326,1148554807130644625),(1327,3547447),(1328,1044942878106099861),(1329,202315508752425),(1330,767558490878627124790486802457),(1331,55616491326988997663850519),(1332,1657394487229800489),(1333,102266795630643),(1334,64079857656636174083702916),(1335,12544222869869724082244),(1336,1157531219791372454),(1337,12617964799721787023385),(1338,14093884494343798505503),(1339,1720444882482815007),(1340,1891565176118509597),(1341,13893181606),(1342,104465886896278),(1343,963872587053457466),(1344,139652339515511),(1345,1144031967324332116),(1346,115459500142646349741801531),(1347,104465954169001),(1348,3121521),(1349,1720444883153903647),(1350,7382466608),(1351,8560262138234951721096),(1352,9445854480807251869865),(1353,140754199969961),(1354,106115624263849),(1355,136903627710648),(1356,208913383727133),(1357,68010268698602297154412704),(1358,15839437001),(1359,3416124),(1360,70125667467947571225632921),(1361,7822104082230603603991),(1362,12987232960764019671120),(1363,9445881514501254799550),(1364,1004407183126257823),(1365,127557107785892),(1366,65289410679062857581273236),(1367,65289410679062857581273238),(1368,923343489412268188),(1369,96717644530288698296016921),(1370,1153058408100274329),(1371,11806353092076122742809),(1372,1585320401457315857),(1373,1477290635450580999),(1374,12629004745080765877029493596563226628),(1375,104465954168855),(1376,1153058408301519001),(1377,1153058408100192409),(1378,15973671113),(1379,21103076649220553042591711637287256068),(1380,117110873964608),(1381,1657377994085769257),(1382,16712057030),(1383,1076477972109123778),(1384,1873567271894237278),(1385,1947304454500553425822304321011718),(1386,5192913417963507139407849697230872),(1387,1544804499096191070),(1388,1008922878186037335),(1389,1044951675205640355),(1390,70125519857955737693388967),(1391,15570862117),(1392,15569821733),(1393,6896781906426712285833626521059348),(1394,1582186419313723367543556622385158),(1395,11806208975238779568169),(1396,1044942877770449058),(1397,1153058409375523029),(1398,2695477),(1399,202318663131209),(1400,1720444884563247151),(1401,2891868),(1402,12544222869869589602329),(1404,12986944728738600394777),(1406,254427066361588396300845661517396213053130167845699588),(1407,140754200223897),(1408,1153058408234492057),(1409,210015244214327),(1410,99135164195684672134783001),(1411,89463204128345290686382105),(1412,62266099929281262238433412),(1413,11363577187812761837597),(1414,231455117041714),(1415,25502163029),(1416,140754200109209),(1417,1121502422502916120),(1418,140754200223945),(1419,1121476027580071960),(1420,945892580172161090201049563215),(1421,1333096278779002897),(1422,202317522116681),(1423,9371810780636921716795),(1424,75264413966143077150687396),(1425,15570600005),(1426,103367843581523604913446934),(1427,693273021504043187489242030088),(1428,77380439906746061229047832),(1429,12544200349672429494291),(1431,15532428756830967447572),(1432,14056855885013754445856),(1433,24696963089),(1434,77379554490089514531823769),(1435,93392766444402401131790344),(1436,1121515618521759768),(1437,25501851701),(1438,117109263351848),(1439,29319919527920163071893536),(1440,74961001748459372992938128),(1441,12986944728738264850461),(1442,96718751479049958145302553),(1443,1715941284936138814),(1444,968378385838825625),(1445,572022028023324725),(1446,240184850066509599230654464004),(1447,127557644656804),(1448,11806208975238779568175),(1449,3121467),(1450,263406532488255783147240129673469165438386304068927492),(1451,14093884494344268292155),(1452,11806488200064876847145),(1453,136902688047257),(1454,8539186625399775956444618816757785),(1455,136905171329225),(1456,29319919527920164481228853),(1457,3579091737048506654773),(1458,1387141674136125445),(1459,202317521854505),(1460,14056689230934203318292),(1461,93090424327064095132295193),(1462,169880720990261),(1463,9187541514781340483748),(1464,136903493353625),(1465,3121463),(1466,3137596),(1467,136903627571353),(1468,14647160669581399343108),(1469,4103509998250801911391127470797268236814565380),(1470,127248630064910016803700823),(1471,209463274078282),(1472,16644735069),(1473,21103380907652062144249986033825923076),(1474,63140905876276550781627303469537869828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2477880,get4 s2477880 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2477880 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x258a2a5c25f0549 0x215c42886f98d62 0x20a437c882e92f7 0x220437c88789053) (w 0x259c59b88209353 0x860118021003e 0x21b444487991109 0x16fc56347998102)) (q (w 0x23e437c88de958f 0x22943588b2895ef 0x2ca63588ab495f7 0x52c56384970cad) (w 0x2a320a5c3750d1e 0x135424d420f841e 0x4343338547083a 0x29435e80dd0916))) (q (q (w 0x1ac456a40dd8e1a 0x37224bcac915f6 0x1c0c05681a3041e 0x1c7c3de8707092e) (w 0x16ec3f686ed0dce 0xb040e6814b0b7e 0x200c3a9895312be 0x26a457b8b3b1002)) (q (w 0xaac2ec882912f6 0xef41dd83bf06f2 0x37650b868f0756 0xc5457b85bb092d) (w 0x285c06e83ab0776 0x1fb458686bc81bb 0x734055865707e6 0x254c4c0895f0582)))) (q (q (q (w 0x200440187fb0ea6 0x20a44bd89a91676 0xeac1dd83790556 0x152427a414b8d1e) (w 0x24f2107c49509aa 0x2a345b3820d01fa 0x1bb43de85bb041e 0x195c1f987ed16f6)) (q (w 0xc5434783bd077e 0xde43a98b650f52 0x25ec4d480fd8556 0x52c1d583bb0bb2) (w 0x1fec4c0880312a6 0x285c06e8b3b1002 0x52e2dd890c81bb 0x10c5b58aed08dd))) (q (q (w 0x12dc25788171156 0x1c12106c5310b86 0x2ac5c18b851436 0xb041ba8849039a) (w 0xaac5b58b0b12be 0x83e1de83bf06f2 0xc442480b10215 0x27cc4038b850066)) (q (w 0x834107875703de 0x14c43cc80210296 0x3f2010c2ab06f2 0x200c3fd89531302) (w 0x20841068b851002 0x8418a88a91092 0x15742a885670f32 0x176406e85310ad6))))) (q (q (q (q (w 0x8650b83790556 0x2a7a06eca9f0ef5 0x845a540fd86f2 0x1b4a010c02904f2) (w 0x2002106c647088e 0x8343688b85019a 0x3361de83bf0556 0xb145c1824d1519)) (q (w 0x20043d487530d76 0x33434785c3170a 0x22f445f88bb0162 0x15742a88567113a) (w 0x230c37c85310ad6 0xeec1d588b51172 0x208c43883790556 0xa40108b4b1096))) (q (q (w 0x8362ae8962819b 0xea107c53d122d 0x120a13cc013002a 0xb02162c62b0092) (w 0x1472052c0a5055e 0x9cc17743bd888a 0x5dc49643bf85da 0x27921f9c4b702ef)) (q (w 0x1ab458044458d5e 0x151e32786a8892f 0x261c27c45498ba2 0xde42c5868f8582) (w 0xdc49e83f28da7 0x1c0e1ef836287e7 0xbb41df83af0dd9 0xe1c0cc83fc8e0b)))) (q (q (q (w 0x1d5e0ef86048e0f 0x1e661b2825906d5 0xb423dec5371341 0x208e19d87ed8182) (w 0x14cc4ff894715e9 0x25ee316867c9053 0x40c3e582dd0a2d 0x26a630d8606930f)) (q (w 0x67435d89d90bc9 0x2796336894893b3 0xa9a3e2c29d0f89 0x285e115822f04fa) (w 0xbaa54fc6b113ad 0x16a40814ac78762 0x5340a484f895ab 0x2bb60a184f88293))) (q (q (w 0x5260a483f7028e 0x5161fd814507e9 0x2bde32385c30d31 0xe8c57dc5a70d51) (w 0x2c2e14082a49603 0x26a2596c0b10da5 0xe32016c02f005a 0x1e0a017c6cb0ee2)) (q (w 0x3c006800b005a 0x3606a851a8017 0x1a02007c9770581 0xe24341402d8b36) (w 0xbb40ba8694871b 0x1bb20bac66b0786 0x2da4341464b8c96 0x1e0e3fd86808ee3)))))) (q (q (q (q (q (w 0x25de08589c305dd 0x14dc35d85bb0f61 0x14dc3d686ba8f63 0x150434747ad8162) (w 0x26a61c180b10b2a 0x2cde2e184470a2d 0xc141d780d505d9 0x256a5b2c66d0552)) (q (w 0x2d1e2c585bb168e 0xbac4b0c20912c1 0x1d4c3af86d7057e 0xaa4182880f102a) (w 0x24c25b5c3830762 0x2e0e3ae8b7b935e 0xfaa5c2cb7b0ef5 0x1ccc0f64b878516))) (q (q (w 0x1dec4d7895a9713 0x2e362ca8a589717 0xfd25c7c24b1275 0x9361bf82bf049a) (w 0xafa398c73103d9 0x19721bfc37f03a2 0x1ed25c8c29d09b2 0x162c27c4b939302)) (q (w 0x2e5e2c58684972b 0x25c25ccc53713fd 0xb744df4b9b8d56 0xfd24dfc66d0ebe) (w 0x10b449d4b9d81ba 0x2e7e506851c9277 0xafa5d0c26b07e9 0x2e820dec1bd036e)))) (q (q (q (w 0x26bc3bd4ba184e6 0xa741c18a8c9747 0xc9c0748a14974b 0x9fe13f82a6974f) (w 0x146a592c6691649 0xf7c3514ba98b52 0x32c1d182fa9757 0x2ebe2ca8af4975b)) (q (w 0x146a5d8c19d0211 0x3bc1804bb38b76 0x4d41d48178976b 0x2ede065830082f3) (w 0x3ca5dcc5bb13e1 0x2db44af4bbb8306 0x836358820c96db 0x279a222c3d50889))) (q (q (w 0x159c33b4bbd8ace 0xc941e48a86977f 0x146c0b581089783 0x12dc28d4109819e) (w 0x16c42f044b78a3a 0x17141da86989787 0x5de25781768d33 0x10ca257c5bb0d21)) (q (w 0x2c0314bc58f0a 0x29b60058a6c80c7 0xfa3f2c00b0fc9 0x2c01e403f8016) (w 0x1ce0058072807b 0x1ba01dc00b0075 0x2c038406f8016 0x2c260058b0880e3))))) (q (q (q (q (w 0x145a005c00b04f1 0xa6c49f42798832 0x66c2cb85e4978f 0x135c2c98bc29793) (w 0xaa418282ea9797 0x2f3e3568994979b 0x18a5e8c3d90d49 0x1aea5e9c4a702c2)) (q (w 0xcec0254bd58a6e 0x99c0314bd78672 0x181c0ae84a517b3 0x2f6e16982cf0c0a) (w 0xe561ca839700c5 0x5745ec4bdd859e 0xb420aec2d3059e 0x54449a4bd9863a))) (q (q (w 0x3da5efc3c917b2 0x2f86097812d012e 0x1dc25f1c1e50c29 0x102c1024be58706) (w 0x21ae43589ba97cf 0x26ee20a83cf073d 0x2fa63a4875d1291 0xfda5f5c551027d)) (q (w 0x162c3404bed9746 0x249630f892497df 0xfd24a4c3b11291 0xdcc3414bf1870a) (w 0x2fd650d8b9497e7 0x162c0588bf792b6 0x2fee1fc877297f3 0x186c33e832310f6)))) (q (q (q (w 0x2fe62c58bf910ee 0x2fe42a18a33110d 0x1ac42d3889b1106 0x15445f585f10d56) (w 0x22444782df112e 0x20225f5c86f011a 0x2fac2dd8beb14a2 0x2ff6358889697f3)) (q (w 0x8c25fccbf9143d 0xb52118c043062e 0x26041f74bff83b6 0x12ec25c43ef89fe) (w 0x33c2e2851a8973 0x300605882c68b8b 0x2fe2601c45b10e5 0x32c4dc4bf98b16))) (q (q (w 0x143c3468a52980b 0x301e19a8a0e94a7 0x22416f8a530be9 0x294e5f58bf9011a) (w 0x21dc43f83df1371 0x2974441895b136e 0x21dc1918a0e9813 0x20043d488778d76)) (q (w 0x146c43d80cb1812 0x162c3e887b313fe 0x22416f85f50b4e 0x2fac4378537011a) (w 0x225c529889b17f2 0x21de29b88769813 0x4c41b68a1110fd 0x20042bc8b97136e))))))) (q (q (q (q (q (q (w 0x21dc3d287a90e26 0x17d444185a70b16 0x225c43d82df14ba 0x294c44d8c090cda) (w 0x21bc046808917f2 0xf54352487797d6 0x2fae2b5889694a7 0x2f1a5fcc877027e)) (q (w 0x14045fc4bc7852a 0x2fe6197867c8a03 0x4bc09680970191 0x3026044808700ae) (w 0x2034605c9af17dd 0x17c42d38695181b 0x140444d82df011a 0x303e04488770ad6))) (q (q (w 0x303c3358a51162d 0x21dc07c856b027e 0x175a528c5011136 0x29441d8887b09ca) (w 0x1b416f856b0be2 0x21dc046808900d2 0x139644b85011136 0x14062cd843109e9)) (q (w 0xe1c2cdc59d0d09 0x220c5fe813e870f 0x139643b8beb09ca 0x222c09f855d112d) (w 0xaa4160413f89ca 0x2dec40648778706 0x1394273888a94a3 0x1a34034806d0bae)))) (q (q (q (w 0x222c44b855d0be2 0x22416f808d09ca 0xc44601887a811b 0x23450f42df860a) (w 0x139c447408d827e 0x13961708896827f 0x1a0250fc5331649 0x165428b8b259066)) (q (w 0x2ff633485b117d7 0xbba601ca470d25 0xaa417749999332 0x13bc276807a981f) (w 0x304e1e786a29823 0x105a0fac1f505f1 0x22402c80571376 0x2dec3ef49bb8116))) (q (q (w 0x1ab455a4b7b94c6 0x305e1a0899a982b 0x224c26c8b7b1106 0x15941708887011a) (w 0x1ac034893901fe 0x1d9409f493980da 0x23444982e1110e 0x19da09fc89b0c82)) (q (w 0xfca09fc13f0d5a 0x1c1c13982510932 0x17ac2f483fd07f6 0x86410d8b0508de) (w 0x1b0c3cb86cf0dae 0x298c3f087e70fd2 0x4fc441819d053a 0x10c03e881d09b2))))) (q (q (q (q (w 0x21cc49c886f0a8a 0x23444982e1110e 0x4fe4cd861b0606 0x16402d863d0c05) (w 0x225c09f85030c36 0x9461a1867c827f 0x77c4d842738aca 0x13c4aa889685c3)) (q (w 0x13a427584e700f6 0x1ee272813f00da 0xb8209fc383149d 0x22e314808b010e) (w 0x26ea170c62904e5 0xfce04586ad067e 0xb02272c3730f89 0x2c82383c0b10612))) (q (q (w 0x82430d8a330db2 0x254c09380cb05de 0xb0440181cb0146 0x220c1c1895b057e) (w 0x30241a1834110e6 0x21bc58b85590552 0x224c2ca8089010e 0x3fc03d888b011a)) (q (w 0x225c036806b00d2 0x1b66287875f0ea6 0x234449859515ea 0x1a407f807b1116) (w 0x2ba23b2c06d00d6 0x49c1a1867509e2 0x21c5d480cb024a 0x223c04688930112)))) (q (q (q (w 0x29bc43780a30856 0x1d9444786bb09f2 0x234449859505ba 0x1a407f807b1116) (w 0x1aee44b806d00d6 0x222c0468b0f1125 0x1aec4e9476580f6 0x222c04688930b2a)) (q (w 0x20043b246bb80f6 0x256c44149398f52 0x302436c83411002 0x1504299886f111e) (w 0x224c2ca86bb0a62 0x3fc03d888b011a 0x24e4036806b00d2 0x156444746bb912e))) (q (q (w 0x1b661a08c0913ba 0x72c30d863d0c09 0x1b644418383057e 0x21bc3b288010ea6) (w 0x24e435d866315ea 0x165402c805b112e 0x1ec445808d1126 0x1b4035806901fe)) (q (w 0xb7e16f888280b7 0x1ac03480ff0db2 0x24e457a46bb80da 0x224c2ca86bb10de) (w 0x3fc03d888b011a 0x225c036806b00d2 0x28540658a1e8d77 0xa418a887f162e)))))) (q (q (q (q (q (w 0x297444d845b10e6 0x3fc046889305ae 0xc0c036806b00d2 0x2ff222dc80105ba) (w 0x226c53785b108c2 0xfcc2988887111e 0x21cc604856d0ab2 0x21ec184830710de)) (q (w 0x234449859508b6 0x1a407f807b1116 0x1aec181806d00d6 0x1b3c40087a9112e) (w 0x224c2ca8681100a 0xb7c03d888b011a 0x1b407f805b112e 0x289a02dc06b00d2))) (q (q (w 0x2c5c5ad88870b52 0x21cc18b830b10de 0x220c04688930116 0x225c40286cf0606) (w 0x1ec44585950d02 0x1a6046889300b6 0xb5419d809b018d 0x221a035c057059e)) (q (w 0x13e4063853f16b6 0x15c05182cb0136 0x1b6445808d1126 0x2bc24a893d02ed) (w 0x17941fb8291052e 0x1f0427c84f50bd6 0xcec4378541033a 0x1ac1b6806d05a6)))) (q (q (q (w 0x224c422807d103a 0x21cc441888b011a 0x27fc533406b8116 0x21c16485a91752) (w 0x19b404688930112 0x21bc0688ba880db 0x28c03682d10676 0x1ac299866d09f2)) (q (w 0x201436788070dae 0x1d9440087a905ba 0x224c445859500d2 0x1b602d807b011a) (w 0x76c0368c11111d 0x1b3c40386d700d6 0x1d9440087a9100a 0x224c445859500d2))) (q (q (w 0x1b602d807b011a 0x24c05a86fd0271 0x17942bc819d032e 0xe741a785a91792) (w 0x14cc27c80a305a2 0x21ec1918c11111e 0x15c03581db00da 0x1ec445859500b2)) (q (w 0x224c441805b056e 0x20043d48069011a 0x201436787fb0e26 0x225c3b288070dae) (w 0x13e40ed89c080af 0x1d9440087a91822 0x2a5c443853f0b2a 0x225c02d8057066a))))) (q (q (q (q (w 0x1ec445808d1126 0x16cc0a1893e80b3 0x17ac14c826d0972 0x1b3c4e286570206) (w 0x1a2c401880512a6 0x140405182d106da 0x20743d482dd09f2 0x14cc2ca884500fa)) (q (w 0xcd44ee807b1116 0x21cc02c888f00ae 0x224c26c805b0116 0x222c2ca89d3011a) (w 0x1a6046889300f6 0x16c440086fb1009 0x19e4356889b0d02 0x16545ad862710de))) (q (q (w 0x222c04688930a66 0x16c19a89dd00f6 0x15e02c888f00ae 0x225c02b8069110d) (w 0x1662ab848680af 0xbf2015c0170055 0xbe202dc0e90642 0x16c44f8406987be)) (q (w 0x1b63df836280d7 0x25aa03dc5230ced 0xc1451d407d8b5a 0x29b2044c383010f) (w 0x1472045c01703b6 0x1654537408d976e 0x3fe1dd8846816b 0x40e18e83d505f1)))) (q (q (q (w 0x2d6a136c5951311 0x1bd43d74291865e 0xb7e0098b088597 0x230a1f9c0571415) (w 0x4c3f2445b83fa 0x118602b8011002a 0x185225cc09d1775 0x15c327895707e6)) (q (w 0x149e29384608d17 0x2eca0bbc08502ed 0x19b441646bb8cd2 0x107e20f885c8db3) (w 0x2cda1bfc31106fd 0x19a457b46fb8cd2 0x1d9618989a88dfb 0x2b1a3e0c66d14c9))) (q (q (w 0x19a42e2481d8cd6 0x1ae334806a8b8b 0x2b92416cac51641 0x19a45a348458102) (w 0x21be1558b2c90bb 0xfba439c6691291 0xadc06643ef8cd2 0x21ee29b8b5c819b)) (q (w 0x82369c2ab0da5 0x2ae443040218d1a 0x1f0618487c090c3 0x2daa416c61b1059) (w 0xc34439487f8cd6 0x33634680cc90e7 0xb7a010c2070041 0x220e14482df80ae)))))))) (q (q (q (q (q (q (q (w 0x253a443c049045d 0x3c4f2488b8312 0x223e0c58882801f 0x224e05883131761) (w 0x27620fcc1f905f1 0x32409748978a82 0x162c48740e381c6 0x44005489b8b0a)) (q (w 0xc4445a400b80ae 0x1cf43404939860a 0x14cc2d485e09293 0x232415888c692d7) (w 0x26c61a98b569353 0x18424ddc26306c5 0x7dc11549c18406 0x27761a98bf293b3))) (q (q (w 0x19ac5224a0b8f9e 0x254c32c4a338d02 0x37e06f806e9477 0x29161dd82b105e5) (w 0x17da499c80d1265 0xa6c1fa4a5d835a 0x1cbc394429b870a 0x299630e86108e5f)) (q (w 0x3ca533c6510d51 0x75c40f4a6d8032 0x2b960768300958f 0x1daa57bc6230c21) (w 0x15c0098011002a 0x167c2d080628ed7 0xa2410245a180ae 0x2aa60c68aa89613)))) (q (q (q (w 0x184258bca890cad 0x15c17e86151116 0x11fc2b6804a9117 0x2c8602b86210902) (w 0xe72596cba317e5 0x15c1ca4b3782c2 0x2d1e27780f0872b 0x17cc2fb849f0189)) (q (w 0x2d763be84e4893f 0x1d5c30384a502b9 0x1a925b5c05703be 0x545a04b7b8b4e) (w 0x99416a4b4180ae 0x2ece0a9813c9763 0x184a3f6c1590fd9 0x15c0314bb788a2))) (q (q (w 0x253e02b894e80c7 0x12a026c0570099 0x15c4ab404b80ae 0xf7602b83dc92af) (w 0x4200ac0570029 0x15c009401180ae 0x2eee02b8bda8027 0x5725e4c05717b9)) (q (w 0x15c5eb415d80ae 0x15e02b8bd297af 0x20725e9c5811235 0x2f6e18582b303d2) (w 0x151a5eec3c905f1 0x28dc16a45478b9a 0x123449f4a37859e 0x302630e8526927f))))) (q (q (q (q (w 0xe461c9839100c5 0x13a1c9c6510d45 0x304630c86110c3a 0x30662ae86b10cf5) (w 0x185260dc36d12fd 0xb3a567c611159e 0x234419a8c1b03b6 0x1a5440689af13ea)) (q (w 0x13ac274801d0b5a 0x23424fac4e7122e 0x30644eb833f019a 0x27d448a855d0d62) (w 0x25fa4ebc4e7122e 0x277447d497f935e 0x275e3a184e713ae 0x2776194820105f1))) (q (q (w 0xeac1dd88fb11c2 0x13a400e89d70746 0x76273891709d6 0x299a4ebc1d70c0d) (w 0xb6415f49f587ca 0x200449842d987ea 0x7b439781d29833 0xafc12682090e5f)) (q (w 0x8261c18ba107ea 0x9361cd839900c5 0xb421cdc58b0af5 0xc9c50a4ba1817e) (w 0x192e326864a9837 0x179a13ec27d0549 0x6b4094464d9406 0x92c3974a03867a)))) (q (q (q (w 0x1aa2137c1b704de 0x574304472f87be 0x1944005415d83c2 0xf9417c4c1d8c9e) (w 0x76c1694c1f8406 0x308e12e82a49843 0x309630882030a4d 0x8b4115825d054d)) (q (w 0x1bfc4bf877a8457 0x193c553425d86e6 0x6ba153c20305be 0xa7454641af82b2) (w 0x2a9e18f8a8692ff 0x29f427684ef00dd 0xbf2613c0ef07ce 0xfcc18e83d10016))) (q (q (w 0x6645934c2987a6 0x2c9e1e483648333 0x1852615c4570c31 0xe0c1fb4c2d8c3e) (w 0x2ed61f38bb4985f 0x2b9460e8c2b0075 0x3072615cbb50602 0x1b4c4744c3181de)) (q (w 0x39417f4c338162 0x193c5db4c3587ce 0x30de1958c34976f 0x202a61ccb5306b9) (w 0x80c1808c2b0a5a 0x2aa412c82468a5b 0xb7a12cc18706d6 0x812554c5d30ba2)))))) (q (q (q (q (q (w 0x4cc55e4c2b850e 0x30ee30f8610957b 0x1faa1e3c775078d 0x75c4ac47758856) (w 0x30b261fc61f187b 0x9345d04c4183ee 0xee44964ba180c6 0x1841cf43b7876e)) (q (w 0x19ac522439f80be 0x60c04e80f68773 0x6240c1836a948b 0x311624e84409887) (w 0x311e472866d122d 0x22aa624c595140d 0x312e48a890d0a82 0x313629985371159))) (q (q (w 0x3134454853b121d 0x312448d4c4b9896 0x2d44894c499222 0x2462626c919123a) (w 0x313e48e89130a66 0x322628c31d059d 0x326095812d02ae 0x242448b85391235)) (q (w 0xf9c1f2801298a7 0x8601088d498ab 0x315e1f083e30025 0x239262cc2450391) (w 0x1841ce4c5b8cd6 0x24846244c5d80be 0x247c33489169893 0x239418288fe98bf)))) (q (q (q (w 0x318e29f891498c3 0xfa2632c425009d 0xdbc1ae43e980f2 0xc4104c678556) (w 0x242c29a89188007 0x31ae32088d698d3 0x230a634cc691225 0x86479891f0042)) (q (w 0x2352636cc5b123d 0x822637c8f31676 0xe5416a41bd837a 0xde41b988ca8413) (w 0x31ce19082d298e3 0x230c46a8ba511fd 0x29763578a5c98eb 0x31de47780d11145))) (q (q (w 0x233a63cc31f05a5 0x31ee4768913019a 0x235c48088971161 0xb4263ec91d1226) (w 0x289c47b4c7f866a 0x22bc2a089109903 0x29ac4d44c839236 0x23a41d888d89353)) (q (w 0x321659d88d294d7 0x23e20f9c1f30391 0x25c01d4c87874a 0x118440587e4812f) (w 0x1f9615888e488c3 0x2242405cc8711bd 0x259c4124c879572 0x322e1c188e89913))))) (q (q (q (q (w 0x245c4888537115d 0x22f455b88f8991b 0xc7c1674c8f9152 0x2c7e58f88f49923) (w 0xea1acc3590fcd 0x444180409d813a 0x394005411185f2 0x31c464588c88fcf)) (q (w 0x23244ad88e89917 0x26da638c68518e2 0x318c48649b19362 0x2a7a56ccad9120a) (w 0x80c17c4c638ad6 0x316662c80129927 0x1a0a5bccb790da1 0x90c0e445ed8bda))) (q (q (w 0x31640ff8012992b 0x27c4320822098b3 0x23941d888fe992f 0xd8c13d840e9933) (w 0x327626486529937 0x327e48784d91205 0x23523fcc7f9163d 0xe82650c8ff0706)) (q (w 0x26ec0f14ca384c6 0x2d060088b409377 0x1a4a5d0c3331741 0x5d413a4ca587f2) (w 0x240c2ca890682eb 0x326664c891e84eb 0x329e1bc82ab06b5 0x25fa070c0e10075)))) (q (q (q (w 0x1840ae4ca986e6 0x30a661482fa82bb 0x1f3c110c29d0441 0x166e1c5859a9957) (w 0xfea14bc29717e1 0x105a5f8c0810106 0x17aa20bc33d035a 0x234a656c0850102)) (q (w 0xbc2657c8f10556 0x5641684cb194be 0x218428d415782ae 0x54008879e82b3) (w 0x10323cfc3e318ae 0x1abc5e848618546 0x315e39081a097a3 0x2282529c6af14a5))) (q (q (w 0x238c46f88c715ea 0x32d61d289e49967 0xfa265bc15300c5 0x77c63c43e980ee) (w 0x2fcc1d28c3898f3 0x252261cc2b106e6 0xf645a04cb98b2a 0x2a243434cbb87ae)) (q (w 0x235265ec37313fa 0x70c01e4cbf860e 0x14d429e88a89983 0x2b062b58ac09987) (w 0x3441878cb10f75 0x2c5c3404cb194e6 0x331e1ac846e998b 0x22823dcc7b91799))))))) (q (q (q (q (q (q (w 0x3012664c307062a 0x286c5d74c058746 0x1d963b288b09997 0x26604c8151018d) (w 0x31e480876511ad 0xc4c0588b2f1831 0xc1418488a48ecb 0xac41868cb4965f)) (q (w 0xdcc1558764996b 0x333619186788ecb 0x30e41ad8093171d 0x1fec4be8373074a) (w 0xd0433f4b8f97e6 0x2d6a667c6b10ad6 0xcec5ad4cd18686 0x33560ed895899a7))) (q (q (w 0x335e597830d113d 0x21a66cc3430cfd 0x15ac5fc4cdb8396 0x268457082c699bb) (w 0x2c429b87a90ea6 0x2c4184800e9343 0x296450d8bd4801f 0x3386356867899bf)) (q (w 0x8ba671c1db1775 0x101e0ef8c91080e 0x237a551caa31219 0x243447c88a9196a) (w 0x1dae1f3876a9923 0xff2672c1970bc9 0x221a673c0810106 0x99c02b4887867a)))) (q (q (q (w 0x335e1f68cd680af 0x1dba3fcc34f0ff1 0x129c31e476f8cd6 0x2f462e78bd099d3) (w 0x25aa34cc6690d31 0x1504449496b8b02 0x30fe00d8c3e9127 0x9625e5c5331795)) (q (w 0x1944296425980ea 0x326e1e58c9a8a5b 0x32c2435c66910d5 0xc143dc4cb18cda) (w 0x261e29c89868f73 0x2e3a0acc53302b1 0x15b466c4b8f8562 0xe5c5ef4cd98c5a))) (q (q (w 0x9660c68258872f 0x3a296c3e50a59 0x1904655400f8552 0x2e3e0128b8e97bf) (w 0x165e059859709f1 0x17ca633c3a918cd 0x1f3a0d4c5690352 0x1f6437547cf901a)) (q (w 0xa8c0ee88868dd7 0x221e25084e283bb 0x2a4a655c56f0cf5 0x27fc4734ceb8686) (w 0x2f544584ced9162 0x2a4619f8a9099df 0x32d2678ca41144d 0x19e2679c9ff141a))))) (q (q (q (q (w 0x287a67ac3390c5a 0x1fca50fc80f05ba 0x16543e847f381a2 0x276e15889da99ef) (w 0x1e7a67cc567134d 0x18b4128479f87c2 0x33ee0698c0e84a3 0x33f6485829111cd)) (q (w 0x91a67fc383156d 0x34c28e47998f32 0x340e15680089a03 0x18a4682c33916d5) (w 0x34262ca8a5a9a0f 0x342e02f805d0c79 0x2f52686c34116b5 0xd042b74d0f8f52))) (q (q (w 0x1a12689c6771a23 0x254c4fe4d1596d2 0x144e07485129a2f 0x8b268cc2670741) (w 0xc144da422d8502 0x7e61ed81f8936b 0x2a4a063c2a9018d 0xcb44bd43db865a)) (q (w 0xb7e16f822a9a37 0x23e4454830d11bd 0x347e1a180da9a3b 0x265a18dc31b113d) (w 0x23f445688d306de 0x36a4cbc8f1121e 0x12742714d218676 0x22a224ec4850906)))) (q (q (q (w 0x229a691c53f0a8a 0x348e69189030a82 0x256a063c0c711ad 0x231c4508d259996) (w 0x3bc0054d278b2a 0x34a62ca8d248017 0x28a2695c55512f5 0xf3c3524d2d8612)) (q (w 0x34c61a18a229a5f 0x34ce15483051a29 0x99630382650c05 0x2ba2383c2a90e0d) (w 0x342c68c4d358036 0x236c5cc88a49a33 0xcb40fc4d3791f6 0x34e6660861483f3))) (q (q (w 0x131e30884c70c29 0x34ee30a88830c1d 0x247269ec32d150d 0xa243294d3f8c82) (w 0x1ee26a0c6150c1e 0x114459047b9853a 0xf401f86149a87 0x35161458652807b)) (q (w 0x34ec1f9894f0c21 0x2ac602f8ab087e7 0x33be4898cef1231 0x22c26a3c4df1a85) (w 0x246446b88e70f82 0xa0c14286108f83 0x352e2b58d309a93 0x183a3ccc79906d5)))))) (q (q (q (q (q (w 0x1a426a6c4c50992 0x344433c4a47948e 0x353e03a87989a23 0x299a6a8cc8f121d) (w 0xf841c94d5387c2 0x34de69b88f89aab 0x23a445b8ba51191 0xcb44458a869aaf)) (q (w 0x1842204d5983fa 0x11064ac8ae903c6 0xd526adc04f1a75 0xf5c1c943558c4e) (w 0x357e2b089ca9abb 0x8b25b9cb731969 0x1b62116c2df1106 0x2da44ad42df94ae))) (q (q (w 0x2da61c18d329107 0xc026b0c3111139 0x7f41154d638972 0x359e1f283929acb) (w 0x220e15483831105 0x29520fdc1fb1875 0x32144784a55834e 0x23743e288ba990b)) (q (w 0xcdc5b54d6991ee 0x2cd62af8b34866f 0x17826b5c32105f5 0x2d3224cc499092a) (w 0xcf45574195832a 0x35b630e8264955f 0x23524ebc62b13ad 0x15c5d84c6198c2)))) (q (q (q (w 0x2ede0fe8bb69763 0x2d26b7c4f9121d 0xe143704a1b9436 0xcc06b4d718dda) (w 0x35ce30d8d3a81af 0x32e2006c5b30019 0x34c25b4d758cda 0x35aa6bbc6ed0d72)) (q (w 0x7f461d4d6b81ca 0x35e461b89569af3 0x91a61bc92503fa 0x1dd4503425784ae) (w 0x35dc06983be8eeb 0x35de37286e10d82 0x35ee301826519d1 0x3d26bec1c70409))) (q (q (w 0x2c468a40f58146 0x32443368b9e9aff 0x243447688df1546 0x360633688dc973f) (w 0xba61d2830505d1 0x1a1a6c1c62313dd 0x36161b984e51746 0x361e47688df117a)) (q (w 0x2b626c4c42b140d 0x1a826c5c53113ce 0xf7c3524d8d8ca2 0x364630f87569b1f) (w 0xbb2550c4df1541 0x24620b3c16902ce 0x1a740c7400d801a 0x2e0c4394d938d36))))) (q (q (q (q (w 0xe0c2c587ac90e7 0x258440e47ad8626 0x1d4c3af86d7057e 0xec44ad8c19100e) (w 0x2e2c1fa481d8706 0x30424b0c383053a 0x296a6cac61b098e 0x1764287884f0b0a)) (q (w 0x34163168d049b2f 0x34ca063c0c71225 0xcfc48083830b16 0x239c1a188b10162) (w 0xce446b8913065a 0x15943f6812e9a67 0x1fc43f6c0c30676 0xcd441a4d9985c2))) (q (q (w 0x36646cb88b0906b 0x1d4429888351202 0x1d462ae891d09e6 0x1b5c0868c050dfd) (w 0x17943e587d30e1a 0xe5442788f50b0a 0x231416883170086 0x1d444738c790646)) (q (w 0x15742a6891d033a 0x242c061805f0a62 0x20d44808d991162 0x17fc0b0850c8dff) (w 0xc8c3a082d305a2 0x15cc34345ff8186 0x33cc4d7871d06ba 0x24644f2853d0eba)))) (q (q (q (w 0x23d458f84e70562 0x242c02f836d072a 0x1bfc2ff88e7061a 0x366445888351202) (w 0x13a4275877680bf 0x17c16a857383b6 0x15cc2c1405f8186 0x1874301405f80be)) (q (w 0x113421b84808187 0x24941e9894e8ae7 0x188c6ac45ff9426 0x241c2a188ac8dff) (w 0x2c8c27e471d9a46 0xb1c0e586270b16 0x1ea418989130162 0x72c16347518ea6))) (q (q (w 0x158428680a30c0e 0x70c5674777887a 0x32607480c8906b 0x344336853b1751) (w 0x2a145358692980b 0x365e2d68af8950b 0x240446b887711cd 0x6ce0bd81b29b33)) (q (w 0x3940d280bf0249 0x6962c588f8817f 0x22ac48a8a2b11f5 0x211c63b82f09b37) (w 0x2c7c3fc8a6a908f 0xd8c0c28b868ff3 0xb744ff4a6b86d2 0x161448a4b1f901e))))))))) (q (q (q (q (q (q (q (q (w 0x22b465a88f09b3b 0xd6a6cfc8fd11c6 0xdb4523423d847a 0x168e02e85a29b43) (w 0x20b40e1821f0881 0x2b3422b8ac50c36 0x1ac42b38a909b47 0x29f4563800a9523)) (q (w 0x131c6bc8ae5007a 0x249422b81fd0c3e 0xf658486148017 0x2cb441f4ac7959a) (w 0x2d7c2618d4095cb 0x225a584c4531462 0x23dc45385810b5a 0x34926d2c90b119a))) (q (q (w 0x13cc2ec88a704ea 0x244a13ac8f7119a 0x167c54d4da78b2a 0x153e2a789e08b3f) (w 0x32924f0c3cf06c9 0xe0c3dc4a9b8b16 0xfc6b947b98762 0x2d040088013002a)) (q (w 0xc141548be48023 0x565068c0e8027 0x1f2201fc2a910e5 0x2d062f288738ffa) (w 0x16ec56b4be5833a 0x179256bc6690d76 0x126427a4da9908a 0x36b6016893c9b57)))) (q (q (q (w 0x36be0ce85450bd5 0x36c656784290c29 0x296a260c4c10939 0xc8c1684db38a76) (w 0x36de1f380109b6b 0x14326dcc6ab0ced 0x2f5c24385ef14c2 0x189c4e4843d06aa)) (q (w 0x2986358867e8bdf 0x25cc2364dbb866a 0x11b639a8511140a 0x239c4708a81095d) (w 0x13642c28cc492e7 0x36fe3148ce09b7b 0x9de34882770d29 0xcc01a8c0f10a1))) (q (q (w 0x253c0c482fc9b83 0x35e400581fd124a 0x370e3158336929f 0x426e2c7130ff5) (w 0x2ede1f283e7176e 0x1afc6e3c9750d75 0x372e0e182049b93 0xa925a4c3211691)) (q (w 0x1abc6ae4dcd84aa 0x256c5d18cfe9b9f 0x367445588d1117e 0x33fe35687689747) (w 0x42523ca47123d 0x1be037807300e2 0x1c630884c70ca5 0xd8a039c3cd0021))))) (q (q (q (q (w 0x7dc0e443cd879a 0x374e64f85e09ba3 0x242a6eac18b17c1 0x243a6ebc9070b5a) (w 0x150c4844dd98b5a 0x114c6edc8af1222 0x187c5b54ddd991a 0x18746a68d3a9bbf)) (q (w 0xeec6524de18b96 0x239462188f30b16 0x18fc0e380f118da 0x187456286150f02) (w 0x13bc276806f123e 0x3c66f0854f1222 0x1e041a58bd11839 0x18740458c41158a))) (q (q (w 0x1bc6f0854f01e2 0x376c64184ef09da 0x18a078cc8d1bba 0x181430181e1087e) (w 0x31060be85f08697 0x76c484861d169d 0x13a4273806f041e 0x2d3e07888af09d6)) (q (w 0x245c457853d1211 0x1bc21e89d69bbb 0x8b24ebc4eb09d2 0x1c42116c22b00ea) (w 0x24ea6f0c58516fe 0x13d428080af014e 0x2fba49dc543172a 0x327c03e4bf597ea)))) (q (q (q (w 0x34b26f1c913121e 0x16b45194d2d8552 0x379e3678af89bcb 0x17826d7c4d91b5d) (w 0x174c008474d8e9a 0xb9435283931bd3 0xf8c1f080109bd7 0x37b61728deb07c3)) (q (w 0x22b45ea89471731 0x32024a3c8d3122a 0x2bd44c287c9112e 0x236c41488a4912f) (w 0xfaa640c8fb1196 0xfae1b48363030a 0x4aa6e9cdd3121d 0x4ae2b2833b0182))) (q (q (w 0x1ba600c3831801 0x2fea6f7c4ef09da 0x234446785bb0b16 0x2fee46588d7118e) (w 0x200414d83871b59 0x159c35a43878efa 0xcb433c867d1b5b 0x2dfc3404df18c4a)) (q (w 0x186c688897096ff 0x330430686049a23 0x34d26f9c01b002e 0x131c30a8acf18ca) (w 0x37d65208ad49a6b 0x24744138df78e22 0x37ee00d8ace9bf3 0x37f6262818b0021)))))) (q (q (q (q (q (w 0x347a6ffc5cf0021 0x1ac44c74e018c46 0x381626485d49c07 0x2bba703c0cb15ad) (w 0x266a577c06b1496 0x1272704c33b0ad6 0x155456284530c9e 0x382e6f784ed19aa)) (q (w 0x2b1c220845518c9 0x2ba433c83451622 0x37fe2e68dfe9c1b 0x1ba239c4731889) (w 0x6c66a40bb8176 0x2b14261849c988b 0x15543138a3108a6 0x14bc03b8b469463))) (q (q (w 0x285a24ec4c1093a 0x154435a44c183be 0x36e250bc67d0cf2 0x9842604b478aa2) (w 0xce40ef8d91045e 0x1342b786b10983 0x287c0354cd59b06 0x27fc506876e943f)) (q (w 0x17826c8c0d1061e 0x296a0cac5e5032a 0x1b546d74a5b8b52 0xf601e860e8dab) (w 0xd8a13ec27d05f1 0x956206827d04aa 0xb946f583d90021 0x182c2974d5d9aba)))) (q (q (q (w 0x182e35585c90d42 0xd12609c6ad1825 0x14bc6188c1d01ce 0x114c35a869b0cfa) (w 0x383e2aa8b150c42 0x28ae4698a2b1195 0xd9201dc0eb0075 0xc6c46540eb82aa)) (q (w 0x27920aac8d31192 0x1c34086431b8776 0x228c2a288f09c23 0x240433488fa9c27) (w 0x24fe247893e9c2b 0x232a554caa91939 0x240a597ccd7165e 0x1ab46ae4c9d9b4a))) (q (q (w 0x188c03d89549abb 0xd14507407b9bde 0xb9462a8d5d00f6 0x148c307407b9bde) (w 0xd144cd466f8cde 0x1ec34e866f1aba 0x315422c89ea8cdf 0x19bc0fb8af688b3)) (q (w 0x37bc03d869d08b2 0x19be61f8dee80f7 0x1a6c2304af789ce 0x13bc27685290ba6) (w 0x25642918d3888c3 0x13b41a2861b1336 0x2bdc6ae84e709de 0x14a41008bb48a53))))) (q (q (q (q (w 0x15242308a670022 0x1ee6f7807b1bd6 0x23e44528c331195 0x14a64008c7088c3) (w 0x229447b854308c1 0x162c5b6446191f2 0x22ca2a4c89f1146 0x22e22e9c8cb062e)) (q (w 0x174e2e983150626 0x174c4528d61113d 0x16344a1870a8ba7 0x1dec5ac41998332) (w 0x14ac6a28a7c8b1b 0x1ec3c084c70c22 0x14ae30d8def0402 0x186c33e8c3f0689))) (q (q (w 0x14ac2a884e71bde 0x2ac468c8b6e8a57 0xdac5d983629287 0x2ac630d89ac94cf) (w 0x37142bc452b8a56 0x24ec1c2868495ef 0x1f2c3e487a9135e 0x235c2a085ad1456)) (q (w 0x227c46988cf119a 0x21d442688251196 0x34944804a2b9136 0x226c5fb4b599162) (w 0x2ece058871d16df 0x139c47e88ad121e 0x29044ad4bb58a56 0x226c47c8dd91ba6)))) (q (q (q (w 0x2fde678895a9483 0x16b45fb88971149 0x225e44d8d231482 0x226c44b8b591225) (w 0x1ec2958bb5193a 0x37bc0da8a2b09ce 0x225e295807b09ce 0x22cc515c6291879)) (q (w 0x29c35c86e10cbe 0x13e42168431015e 0x1f343d4895309ea 0x16042d68af90f96) (w 0x233c46688d709b2 0x21d44268825113e 0x288a412cd23036a 0x25566f789550a46))) (q (q (w 0x29062768a2b1bdd 0x72c4ac4b5989ce 0x198c4c4861b176b 0xc543d2898113e2) (w 0x16b445388bb175e 0x1f2451349898b02 0x16b42c08baf130a 0x1ae432f86e097ef)) (q (w 0x13d4595842d0862 0x1f343d489530b2e 0x227451384d90f96 0x2fdc424886d1042) (w 0x160469181b51312 0x1ec4128b590b5a 0x26266f784ed09ce 0x19ac1d189dd11bd))))))) (q (q (q (q (q (q (w 0x1f1c4c086910d2e 0x3764691889b1ba6 0x225c29589890c82 0x1a0234bcdef09ce) (w 0x2ebc3d488011b4e 0x37bc27688251162 0x1ec27386971226 0x1a5e19f895480f7)) (q (w 0x10041b186d311e1 0x148c33b867d080a 0x256466081c50c2a 0x1a5c46083150c36) (w 0x243c46980b10e3a 0x14ac44b807b115a 0x139c27784ed1bde 0x1ec1a08b7680f7))) (q (q (w 0x14ae5bb807a8a47 0xb6615483b105b1 0x186c3a985df12b1 0xe0c188895b1002) (w 0xcbc47182a91136 0x234c46088fd0a56 0x148c03d84e709da 0xaa4188881c8a57)) (q (w 0xb9408a849e8bbf 0x1724355895d0c16 0x182e2ac849f9b72 0x139c277832f0191) (w 0x1d4c66d40c98ab2 0x256c400861b12b2 0x244c480858b0706 0x207627384ed0c16)))) (q (q (q (w 0x1a4c0e5863f1059 0xc1c1c1887f05b2 0xb661d8829d0cd6 0x33040e28a6b13c5) (w 0xb62412c61b12b2 0x293c5cb42d989ce 0x20944ac836d0396 0xb6447c88e90c36)) (q (w 0x32427784ed1bde 0xc1c154807b0fe2 0x139c346866b019a 0xdaa16cc07b103a) (w 0x256465181c502a6 0xe8c3fc861b104a 0x162c188860b12c2 0x37bc16c88df11b6))) (q (q (w 0x32427384ef09da 0x5d216cc07b0fe2 0x300c3af89810c8e 0xec440087fb0156) (w 0x23145cb8d150cd6 0x24e42c5860b0706 0x22e445e88710552 0x143c16c88b51096)) (q (w 0x1fc406480f909ce 0x1924569417580f6 0x1a4c1fd81450b82 0x260436b87730faa) (w 0xec433587fb100e 0x21d446388d70d02 0x233c2c588cb109a 0x22cc185829d093e))))) (q (q (q (q (w 0x139c0ba88c71196 0x14ac291855901f2 0x28ac03d87f10192 0x5d627384ed1bde) (w 0xcbc06485130fe1 0x14ba064c07b1bde 0x27fa16cc01101ce 0x4224fc5e914ae)) (q (w 0x1a9416d8d8d07c6 0x14ae22b860e8a47 0x24744628acb1215 0x159c026460b9202) (w 0x1f560278d408ee7 0x207647185a911c1 0x209646583b111ad 0x2284463831311b5))) (q (q (w 0xcfc35a4897965e 0x1666223859892ab 0x1e0622987811bdd 0x37ba4aec18d07e5) (w 0xcbc07484bf897e 0x5b46dc8e0e9313 0x4fc4ad49dd8c42 0x6c22b8ac6827f)) (q (w 0x15b4310867e9457 0x383456d8d348cff 0x186c588856500a2 0x28f4527c97119d6) (w 0x9dc6d44ad38c36 0xfbc3e48a7914ee 0x1e944c287a91302 0x2e0c5e64a778b62)))) (q (q (q (w 0x2cbe2c28de495b7 0x3da5acc0c118e5 0x29240be84eb09ce 0x1fc4095833b0aca) (w 0x56c130806281ef 0x4ae2538411081e 0x56e00d81ff1b29 0x23aa0f9c1d703e5)) (q (w 0x131c11642619c26 0x103e68686b4845b 0x129e511895512e1 0x1d4c27b8ae11a59) (w 0x369c48e44c78f52 0x17c433985f489ef 0x23841d888fa92ab 0x9744874b778b76))) (q (q (w 0x2e0e47688a911f2 0x23aa0e4c1db0391 0x262c3884bf79ad2 0x33cc48a498b921a) (w 0x23c447188fd115a 0x22e418788da9807 0x972619c7ef114a 0x14ec52d4c3d874a)) (q (w 0x23dc62ac585187f 0x327648388a711ba 0x328e4e889fd11ed 0x27124b1c6ad12c5) (w 0x6441fe4a899512 0x23ec50d87109983 0x348c38e890e9437 0x209641288c68e3b)))))) (q (q (q (q (q (w 0x33ba66dc58b0f61 0xa441948a9713be 0xe0c3a8880099e7 0x162c67989010d02) (w 0x33ce14888b11226 0x296e2c2854514b5 0x234c46888cb113e 0x2b52692c8c7119a)) (q (w 0x2c45fa4d398b0a 0x4fa6aec8d11156 0x24042c582a9060a 0x339209fc8e71226) (w 0x2c44414ce58b02 0x1c644514883861a 0x3226b0c8a5113a 0xc4c43749a7934e))) (q (q (w 0xf7c3ed8a669ad3 0xc5446147db85ae 0x23fc1ea81f50da6 0x31ba0fac0b11ad2) (w 0xdbc16087531002 0x320c22288ff0626 0x2c447982ab03ea 0x22bc48888d50fb6)) (q (w 0x269c07784ed09de 0x37bc27380e90116 0x14ba077c4bf0a4a 0x23b20fac44f0aae) (w 0x1a040d283730b16 0x113e2c588bc888b 0x3ca25fcb971151 0x5c09e40f3802e)))) (q (q (q (w 0x6600c813c802f 0x1ba047c08f00dd 0x13ac037409f813e 0x26e04d806e827b) (w 0x1ba050c0a100dd 0x3b403740b98172 0x4ee09d806e81db 0x4f2037c0bd00dd)) (q (w 0x19a425740bd89d2 0x12be2998bfc827b 0x248209dc13b1a9d 0xaac17444eb9b16) (w 0x13be33487e285d3 0x30023edc6691771 0xac418d47e38626 0x269e33589da8637))) (q (q (w 0x25824cbccaf132d 0x14ec24f49618622 0x2be0578198893f 0x23020ccc66d1aed) (w 0x2f24edc2311b5e 0x118c27a4a678402 0x19046de445f88be 0x78421d8ba088c7)) (q (w 0x1b441db823c9743 0x8f615886c10d7a 0x18ec322864316f1 0x129431e463b8c72) (w 0x2d4e5a98ca696f3 0x75c6e84bfd9676 0x7b639b81ec9803 0x1cde46489a90f59))))) (q (q (q (q (w 0xb0a3d6cdff0d49 0x2a52157c2af0156 0x23ba2ffc61f0bfe 0xecc3494ca789ce) (w 0xed453a4caf8c92 0x353e100803a94eb 0x153e2e580e70a9d 0x37fc16d876b0d49)) (q (w 0xc9c20a476b9ace 0x159433e4d67835a 0x23bc0ce846a9ad3 0x14c42b685551146) (w 0x14ec2d88b1e88d7 0x221c02947b58f6a 0x35de67b87c8963f 0x36562c08d8b944e))) (q (q (w 0x1f8a6d2c1cb0461 0x1d4c3de87e395c2 0x26426d4c8c90f52 0x18fc6ab45c38b86) (w 0x3b41008d590c22 0x13ec165810a81db 0x11b457082308597 0x11b618b80430e6a)) (q (w 0xe1a27dc6b1180d 0x1bf4496863f137e 0x214c53a8caf150a 0x19ac474882b10fa) (w 0xcbc4cd438791b2 0x1f1c4c0806a8dfb 0x78e0e181e280d7 0x16624c8c6b50ced)))) (q (q (q (w 0x1b3c1df851f071a 0x204c3af82dd135e 0x19044f4880f101a 0x214c46489a90612) (w 0x16c4451882b10fa 0x31dc477866911e2 0x15744b8459991b2 0x2a162c588ed0f42)) (q (w 0x31dc29e8dc70fb5 0x23d447580f71146 0x23b42ae82230d56 0x23643d08a850b16) (w 0x1e842ae85ef11de 0x23b4273858b11da 0xb8445b4ae18b16 0x26d435f8c7710fe))) (q (q (w 0x3064273875f11de 0x23a43358ae11192 0x1aac35888f50ff2 0x162c47688d9150a) (w 0x186c66e487f8f42 0x11b24dac7a110fe 0x1ddc4758a858a7a 0x15fc40788110ea6)) (q (w 0x23a44da88a30626 0x23b43d0887f041a 0x278a4dac61b0b16 0x4f4570c63f14ce) (w 0x186c6dc88f5136a 0x834645855d1192 0x162c47687a110fe 0x21fc51288b7194e)))))))) (q (q (q (q (q (q (q (w 0x162c47687a10aba 0x23b42ae887f0e2e 0x3ca3d0c7a10b16 0xbe44b2887f8312) (w 0x29c40ec8b36936b 0x141c53382d105a6 0x8044da41d9817a 0x62453645078646)) (q (w 0x259619182f912ca 0x1534283c5070179 0x76428649b58e2e 0x26d42b28ac30182) (w 0x102462e41d98646 0x98c3f68a4900c6 0x2b0c5ac88230fe2 0xc8c4e482e10aca))) (q (q (w 0x1f344ed88e88813 0x1e74288824d02e6 0x10ac45b8b05087e 0x23ac47884d90396) (w 0x25b4203827e8fdb 0x1fb43118d83154e 0x98c38b85310aba 0x7643d082d105a6)) (q (w 0x2724204804d1146 0x7660ec85090646 0xb7a131c55d1335 0x23bc2218bc30b62) (w 0x186c4d58ce3007a 0x23c426c87a111ea 0x236410389c911d6 0xa7436a427f83b2)))) (q (q (q (w 0x1e8413f86ad11d2 0x98447888eb1146 0x23a213fc9c904c6 0xb7e3d08bcf187e) (w 0x101e2d88a010f8d 0x29fc16f88f51786 0x22dc111854d11de 0x76446c87a104fe)) (q (w 0x23c426c82611146 0x283c4e488eb04c6 0x1e8461f8ca684c7 0x76446c88a311e2) (w 0x9fe131833511d2 0xb7e1d7819307f5 0x1814284c1db0179 0x18042d0850c8dab))) (q (q (w 0x1fb62ae82cd03c2 0x19ac32082210e85 0x186c6dc88f50ff2 0xce445b81d911b2) (w 0x1574131833511d2 0x334c07b426384fe 0x98c411c2e104ff 0x2e6c47a41d983b2)) (q (w 0x2324131c7a10bbe 0xb8445b856503b2 0x2b2a4b6c8e911b2 0x23c44ad880312a6) (w 0x23243d088e912da 0x23ac17088b703b2 0x160a4b6c565182e 0x322c36685838396))))) (q (q (q (q (w 0x26a4183896d1a1a 0x76446487a111b2 0x159437e82e1116e 0x764273859892db) (w 0x26d6475896d04c2 0x2b544edca571809 0x23d43568aeb11de 0x228c3d088f1136a)) (q (w 0x23ac46c861b12da 0x26362ae898c936b 0x120c2438451163d 0x280630d8561087a) (w 0x2ba43cb842b08e1 0x34d45e182010f96 0x33fc4d588f511de 0x98402184d90652))) (q (q (w 0x12c50088eb136a 0x228c0ec87a1116e 0x186c4c688f112da 0x18fc4c089e8936b) (w 0x13645e18d790f8e 0x23d447588ef0b32 0x2f3c4e489ab0a62 0x23c44da833f1446)) (q (w 0x7643d0861b131a 0xfc653459992da 0x36e451288f511b2 0x23a44b688a30aba) (w 0x764464861b0b32 0x36bc4eb88ea807f 0x2014367896d1146 0x232401f88f10f1e)))) (q (q (q (w 0x1e842cc88e903b2 0x36bc23687cc807f 0x28044758261136b 0x23a445187a10bb2) (w 0x12c45b861b0b32 0xc02130c96d007e 0x79447784ed01da 0x10c2368a050a7a)) (q (w 0x200c4cd834511d6 0x200436189610746 0xc4c3d0855d12b6 0x25b445181d91192) (w 0x23a430d826111e2 0xfe01f88b70b32 0x10f43bb8d6d0b41 0x20043a9803f01db))) (q (q (w 0x984478895b1916 0x166447483130f42 0x25b445181d91192 0x368c4f1403f8c36) (w 0xeb45a68a6283b3 0xa744b088f11366 0x34c445b81d104c6 0xc14366882b10a6)) (q (w 0x23a45b480b30552 0x1b5c401895311da 0xadc6458685100e 0x13d2130c03f0f42) (w 0x181c21582610a62 0x1b3440081cb0f52 0x23a464583050d0a 0xadc01f88ed0f42)))))) (q (q (q (q (q (w 0x1f245e142618552 0x23d4477826399ee 0x338406d853f09b2 0x34341a088f111d6) (w 0x23b43d08261199e 0x16a46ca4261807e 0x15ac478803f11da 0x334c477867d11d6)) (q (w 0x9844648d210676 0x1fe41fc838684c3 0x23a418687a111ea 0x23bc29b8c7705ae) (w 0xfc47682611146 0x22dc23688ea870f 0x1cdc4018d83177a 0x23c41c386ab0d02))) (q (q (w 0x1e844778c3f0a6e 0x228c16b803f11da 0x23aa1c3c8e904c2 0x1fac6d7804b1462) (w 0x220c21586cf1192 0x1e843408a07100a 0x228c478854111d2 0x2d1c130803f11da)) (q (w 0xfe43a14387870e 0x19ac16b87f90f42 0x12a1c3c38711ea 0x166654b8a31067e) (w 0x1d5430a85111349 0x23242208d2d0386 0x23ac45b804311da 0x25640e582611146)))) (q (q (q (w 0x1f443ca4441807e 0x3114563844308de 0x22dc51580430882 0x228c2a082d70f42) (w 0x23ac26c803f11da 0x26b447882610b32 0xc241364441870e 0x72c0ef88c91352)) (q (w 0xfc476845712b2 0x166447888a305ae 0xe1c2208261135a 0x183c31f8b2e84db) (w 0xcfc6df88f504da 0xe1c4d688f10882 0x127434b804a84db 0x155458a84530d62))) (q (q (w 0x23d450f88f08883 0xfc47686ad0d62 0x9b463b88ef070e 0x82c5c4445784c2) (w 0x42469681b70da2 0x303c1df84b70216 0x24dc27f86f503de 0xc245ea87a50f5e)) (q (w 0x214c46489a90162 0xb5c53f87a110fa 0x9b4477853718ee 0xfc47682611146) (w 0x42422b898e8213 0xf12084c61b070e 0xca453041ef833a 0x23a45798dae8417))))) (q (q (q (q (w 0x186c4c48cff1146 0x23c46ca85a911de 0x236401f88ed0f42 0x1daa130c8eb0212) (w 0x42446c82610d56 0x23a46d4852884c3 0x1e8430d8769199a 0x23b4477810911b2)) (q (w 0x200c340426d807e 0x1e8430d88b708da 0xfc47688eb0a6a 0x8b4509438791de) (w 0x1341c3832d03fa 0x23a430d8cdd1146 0x8b608488d90d62 0x2364560826d1145))) (q (q (w 0x289a116c22d0212 0x8b447885b100d6 0xfc47687a111de 0x1ae13088f511d6) (w 0xfc47685ad1b29 0x23c413088f511d6 0x986196894e845b 0x23a4236880318e1)) (q (w 0x22dc30d89ad0e82 0x150c1168551144a 0x23ac03589891146 0x236401f88ed0f42) (w 0x1f8c27e406b8212 0x2c440087a90ea6 0x1be44648c7111d2 0x23b43d085670e82)))) (q (q (q (w 0xa444518621007e 0x8b6035810911b2 0x9b63108a3f13cd 0x9dc2e28b1903dd) (w 0x1ecc3e485e5139a 0x19a467b85b107f2 0x1504136855511de 0x214c346822d11e2)) (q (w 0xfc47687a110fa 0x42446c82911146 0x35dc23541ef80d6 0x23a401f88ed0f42) (w 0x23640f788f519fe 0x8b603586210212 0x23241c3c0b116dd 0x23c42a0822d0e82))) (q (q (w 0xa44451803f11da 0x7bc47a8cff11d2 0x1ac310810911b2 0xfc3558bbc807f) (w 0xfe03581ef11ea 0x1a52035c383172d 0xbe2084c5c1076a 0x2fbc46f41ef9116)) (q (w 0x2740c18018845b 0xed40c18016876b 0xf2450a8935076b 0x4222bc397063a) (w 0x37ba1e8c3d107a6 0x28841f843d3924e 0x11ae2d08b3487e3 0x37a2294c5911531))))))) (q (q (q (q (q (q (w 0x2fb434245d18ba2 0x16f4067851a8e6f 0x378431789488e87 0x292c09e47558b0a) (w 0x2d4c52c476b93fa 0x232c70a80cc8f43 0x188c50947af8d1a 0x1be62a886f88fa3)) (q (w 0x37fa415cbef119d 0x214e35585231aaa 0x2384236877f09c9 0xcd419188bf11f6) (w 0xc0c43788d11b06 0x14c43558a0f0c36 0x15744868567120a 0xfc2b585511156))) (q (q (w 0xe4c3d6487d90a6 0x21bc4f788c68727 0x1eb645088df116a 0xf21c9c6ab0725) (w 0x24ea451cd83188a 0xe6415248b78b16 0x6ae0d58411082a 0x2334481886f114d)) (q (w 0xe6656e8d34854b 0x356c6b9842515d1 0xe6403c807503fe 0x236610388c99a6a) (w 0x22cc45e886f1139 0x6fc2188b8e91d3 0x252450380b3161a 0x162c369880117fa)))) (q (q (q (w 0x21b442484bf0a92 0x3e1d2866d001e 0x1a0a218c75b1921 0x10c4007889f16e6) (w 0x23a44ca8c8b08c2 0x19d415288d90f5a 0x26a401f85310606 0x227c18788c6801f)) (q (w 0xc5c57344319992 0x152640d80c4897f 0x1aac507800f10f9 0x15442ae85670ad6) (w 0x19b45f4400f90a6 0x37fc16d80108ceb 0x1aac00783e507ce 0x35ec4aa400f8726))) (q (q (w 0x25742a48c6502fe 0xcd445183e907e6 0x1aac507861b0646 0xe4c2b3855d0aa2) (w 0xfa007c00f10a6 0xe4e1b6837906c6 0x3e355800f12e1 0xfce4658cbd1165)) (q (w 0xed22a4c5d902e9 0x38242a4415182a2 0x234c42a8d088d57 0x14c42aa856711a2) (w 0x18844e4867d119e 0x235c4128dc88da7 0x1b4c466853d01a2 0x1d6e44f88c71196))))) (q (q (q (q (w 0x1d6c0078a5b11a5 0x232c44f86d3119a 0x1ec468475b918e 0x231c46586d30eb6) (w 0x382a03dc345113e 0xee2369c61b09ce 0xee6068844317c6 0x359c208825f04f9)) (q (w 0x9f61ea8327035a 0x226a3adc36d1b69 0x37ba3d6c54d0aa2 0x22b448788b7036a) (w 0x218c41d88910ab2 0x23045b388010f52 0x200c4a9850f102e 0x15442a687ad0d02))) (q (q (w 0x2542412c5511a7e 0x260432089f10cc2 0xe3c5cb803f0ff6 0x23340518db506da) (w 0x274c3d48baf172a 0x23dc442883110b2 0x1d6a429c5e5033a 0x1a14466875b8146)) (q (w 0x1ea44d78baf172a 0x229c42987cb0f92 0x214e6eb890b1206 0x1f626c8af300f9) (w 0x235c191808b1bdd 0x244c2ac87a9175e 0x214c03e89d30a9a 0x15642a887ad104a)))) (q (q (q (w 0x1f6298854d0aaa 0x214c03e84631161 0x15442ac85550a62 0x1f641287ad0a9a) (w 0x25a2412c61b1455 0x2a2434048538b5e 0x228e2ae8a9e90fb 0x32b420c88530895)) (q (w 0x2c1455d8ad515f2 0x20143cb86cf08de 0x13642c286811002 0x2d0c5aa44198086) (w 0x2012225c5450b52 0x161434085ad1bce 0x33e067817890a7 0x30140bcca0d13c9))) (q (q (w 0x298a46cc89f118e 0x200458748e992a6 0x16c433485e510f6 0x29d44ba85c491d7) (w 0xcd467045c58cd2 0x1b4e00786d291db 0x195435485a70bcd 0x67461783fd0746)) (q (w 0x23be189863f0706 0x25c2478c7fd0fbd 0xaf450248f58d6a 0x70c6f7492788de) (w 0x18fc4168611126b 0x106249dc4e70c36 0xd0406d44198a8a 0x25a61a08d6892a3)))))) (q (q (q (q (w 0x1f343f0865f0895 0x10c23785110f2e 0x2464322864309b2 0x242c69f88b1118a) (w 0x14c443488411132 0x24ec320899b19c2 0x18fc4b48acd0886 0x1e6c237444b8c36)) (q (w 0x151402180d1181e 0x239c5408c6b09b2 0x34fc45888c51232 0x2cec46c465f9216) (w 0x319426286a70746 0x5cc10b81cb0c0e 0x11bc3ca879d135e 0x18440f284430086))) (q (q (w 0x24a23cdc4d90c7e 0x22d4459896d8b52 0x18440f284430f36 0x3f43ca479b8c7e) (w 0x22fc468804308de 0x110c4b484d90f36 0x304c4d4803f159a 0x1ab44b885310c7e)) (q (w 0x1f0c4b688cc8f37 0x110c1f6879b120a 0x18fc30881e5159a 0x14c419a83290606) (w 0x2ba23cdc6ad12e2 0x1d523e1c6070386 0x22ac589866d0b52 0x304c4d489690f36)))) (q (q (q (w 0x1e6e194863f066a 0x22b44838cb11181 0xe8c3cd891511c6 0x1f0c63284c50d4e) (w 0xca419a865f0d5a 0x110c0f2844b0606 0x190431f8acd0c22 0x112e30d89691276)) (q (w 0x190449d8df91231 0x19042258bcf1216 0x13dc3ba89128897 0x112c56c864111da) (w 0x211232fc61b1276 0x1ea400685eb0b2e 0x3e440087b30f92 0x190c26c868119ee))) (q (q (w 0x244c635856f0c8a 0x21a44858d3f09ee 0x36fc4cd88e71502 0x19041f6863f1af2) (w 0xcfc49d844b15b2 0x344c670400d8cbe 0x2bb4422465f8d5a 0x17ac3d480430b66)) (q (w 0x1f24400846f144e 0x33dc22186810f2a 0x242c26c8acd1b4e 0x231448c86450c86) (w 0x197c4348d3f1226 0xfb42258ad9001a 0x24ec320861b0c7e 0x1b)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1261091464453488645),(2,15570165799),(4,188188649182078803550041849860),(5,118210252169385),(6,1121519465940918383),(7,17114800353),(8,13825851550),(9,35737819324436),(10,103669742715787666444828694),(11,89620802142363),(12,107212988186779),(14,959336547537829947),(15,188421),(16,9372062984418702458998),(20,9371954894728304967739),(21,810737553594581141),(22,25502064717),(23,1541621604640814286542195166150660),(28,12886352043),(29,873798943896756375),(30,1044943977416294562),(31,16711630906),(32,954869236425367636),(34,145138219417609),(35,145140367032329),(37,11275534473),(38,13423018121),(39,963883583378350274),(40,1153058409375244441),(41,129757943079113),(42,15089778950057228369924),(43,15906611389),(44,70125630574459423806398600),(45,968374537346662553),(47,9372067502861803823230),(49,13691617436),(51,14942214005766452543494),(52,1148520721666203814),(53,208912914063413),(54,7010609527555993436325),(55,959373385405841557),(56,139653547409574),(57,927847638929727662),(61,75262716640489070096744500),(62,9372067505063108993192),(67,11363487116369903132708),(68,1387144423049437220),(69,954864288220340376),(70,846808417599887796309731237958),(71,13020446739),(74,15237235799160585879571),(75,106663500767381),(76,116558635663509),(77,13020446869),(78,106663500800151),(79,13020446871),(80,13020446875),(82,11363464596172608577555),(86,11363446580124630360089),(87,26599504270779136518332424),(90,1531277205459083332),(91,1116998264529788969),(92,959373384130699413),(93,873797844385112213),(94,1745058),(95,55617340025842873998188680),(97,15839338692),(98,114912791199944),(99,628937620109773210803749265463),(100,1121514518138511540),(102,756674564305936437),(103,1072084486987926497087228993561),(107,193134968324319696343904960528),(108,10256777031044749778965),(109,1121523864993988761),(110,2629692),(111,873787398823288983),(112,873798943896707223),(113,35893517129199707563795977033854673032),(117,995399983871516829),(118,6247598722190278141811540166639669),(119,140202162454711),(120,1117009267968376921),(121,963859941059395735),(122,60755311598650549368700949),(123,75263491484806059574755481),(126,27984879669),(127,93696437024585678647124006),(128,15089787958356128956422),(129,1148524020133961894),(132,1720444884563271711),(136,855784545655660693),(149,77379997207428838781845688),(157,873802793865199775),(158,210015244632151),(159,76774611829807397913141284),(162,11806208975238511067165),(164,841895944026637555944877654045),(165,963886877013434452),(168,10403111061),(170,53173663566573049668037835915203641396),(171,101167217778845),(172,32156849609338208919944425795012963857554053726212),(173,1121527163461689507),(174,107764489035949),(179,93696104703966975552135199),(182,130857454723273),(185,3547433),(186,1121514518138486880),(187,14462675240287337824262),(188,103668599044677244106981401),(202,479133691420904558969941265896560167796740),(204,17176050708345997806291394274155232019613418779577232843128836),(207,10625612834976808796184),(208,10625756950164884652056),(209,10625756967207516225564),(210,116561118208064),(212,77379554490089513524912281),(213,5192853989890187437569917161111711),(215,864795043109781656),(216,123156108107928),(217,1008911880453062811),(222,6491133663880066565162089870409767),(224,128451984121095870547787811),(228,99517212180643),(233,1315075283132653602),(234,1315079681447600162),(236,9187550523630399463604),(238,8560194579840816717977),(241,810742502202335397),(246,1819479540909793314),(247,127555698352294),(248,732949361370965355011336642568),(249,96218677321891),(250,8191322756459869184150),(252,1121499123834806441),(253,15973343401),(258,819750800968704162),(260,918837140468826260),(261,9187523507530461880503),(262,1121520016569147575),(263,1117010361305341977),(270,116560313409685),(272,210563859226665),(273,136903694655657),(277,70124781916130796891324552),(278,208921437847606),(280,10920801290145732263961),(284,69786376553010534377058747752011317252),(286,3501323175235135221917032013573445037508837380),(294,112163139592373),(296,1121515067961319577),(297,15680002705022060412964),(298,477902286077406527009322238112),(299,95668988584098),(300,122608097181855),(301,130303806234786),(302,3578961118364252438553),(304,136903627563177),(305,38386973855494326018809936),(306,15570862253),(310,9372067508911466946743),(311,23642184671269),(313,1121523864859648153),(314,60453375341187265523785800),(315,1720444884563509295),(316,103367511432038939215044675),(318,77380661308229890365259929),(319,9187437915495692828825),(328,136902688039065),(331,11806208975238511042601),(333,1441187619047669805),(335,1541621601013594069809542570573828),(338,524947029589494430078106820664),(339,77380661308228241097810078),(343,11363577186163292930067),(350,2695465),(354,7969898772232433639577),(357,217903139096903148601212043272),(364,67103352950438944593789081),(365,140754602934479),(366,3449175),(367,96716463898131735142195225),(368,136903493230745),(370,140754602877135),(371,869299193969549462),(372,93694149362605961423142934),(396,10921224619164856254472),(397,93696436884974090198638617),(411,127555496911001),(421,1062977069703930012),(425,3137917),(426,140754200207561),(428,3023177),(442,11363460092572981370921),(445,25501851693),(447,11363487112521276825641),(451,67707667714269987448725529),(454,25501802541),(456,112163139592379),(457,1121500772228898869),(458,112162871140533),(459,869297544702107805),(460,574468863582086137460003553448),(461,190221216464922),(463,112712626946228),(474,10470252695),(475,118477608298068373619736582),(476,767592946740338265856019980313),(478,103367511405016790755467286),(479,93696104703966975552249878),(482,1582186424452580546205703156662278),(483,122106156644342787438133278),(486,869298094726267039),(488,113262651236535),(489,127557778849961),(493,140754199961769),(494,1076469725167837367),(496,140201558532283),(500,932350688801276086),(501,76773873942032803559751850),(503,1860056470998671439),(504,11474446824332170059831),(505,58035080926033952536748084),(508,3137628),(515,1589840495369789527),(516,9187437917694850408601),(517,855787295844130979),(519,9482770505096293327001),(523,77379554359467530467483801),(524,60449870000402664584978457),(527,2767335909264548052996),(536,819754098428944425),(537,1459208065542299714),(538,6653432561742672270328814633025540),(544,75264192528645301114159256),(546,1711484419519758397),(548,1468216364308684866),(551,116559507595304),(555,106115422937269),(556,9408911452513504780451),(557,136351724134440),(559,12544200348022893781063),(560,524947030032369460817370284088),(561,8523620425),(565,77379554490085664697450649),(566,128456928019661454789910553),(569,954878033323925698),(587,1148554808607121561),(588,12986944728738331992133),(589,15680146837804470059076),(590,4706073690474714653192976615014536),(591,29319919505397766619922457),(595,1144051209583919273),(598,479174404017812610725330506104018398011477),(599,572010484829167686),(603,12618104419557713764374),(604,117658147291287),(606,126941269766614630185648198),(607,11806208975238779445273),(608,9187523489386171015304),(611,8539468875124122525858998337609748),(617,12986944728738331992137),(621,12396644407632502292552),(625,123159329751244),(626,1441187618846335017),(629,1153044664272191577),(631,1540300897455366214),(632,14363033763),(635,1144037464882528349),(637,136904298733749),(639,3383639),(640,1531272257522475081),(643,9187442436137884754072),(644,14295670949),(648,3481929),(649,7932928714643200041113),(650,141302278127743),(657,140754602934459),(659,1071984268153307294),(660,25501802525),(661,130857454723267),(662,1148540514955878575),(675,140202833731774),(676,1121520016703422644),(677,103915728519336),(679,1013428127148531865),(697,1044949476249723016),(705,136903493492773),(710,15348263062217110757417),(715,12544222867670566346781),(716,9187487473234878144664),(717,208912913965085),(719,68010268680586249377489056),(720,123709890928812),(721,123160135041197),(737,1720444884563451983),(738,4685869359322552852505),(744,140202699579566),(745,864790095777169465),(751,4685887361625763520553),(758,60479716687914),(759,9187491977385066700981),(767,12953510057),(773,111230547359451609105236094),(779,846822926517504091083363770390),(797,7342415504342694549418094119403524),(805,14352138907523615948806),(806,314472437348885818448208855072),(819,231455117295666),(823,118211728703657),(826,29621892593281207156228121),(831,1153058407294894233),(837,1148549312189816990),(839,227807566732758231721431154708),(843,136903627645097),(844,14093884489945752018975),(853,1121520016703422617),(860,14351864145614343290884),(861,1540300897455366166),(862,14499438098204019703812),(863,210015244443710),(864,14647012050793696116740),(865,3449129),(866,14794586003383372529668),(867,1148524020402397338),(868,14942159955973048942596),(869,14794631044877875544068),(870,3394471156330082484260),(871,3514721),(872,14610172612439680614406),(873,1148554808607023240),(874,129757943079093),(875,3547457),(876,103366625961301252495564825),(877,15973810247),(879,3350793),(880,14315015698961427202052),(881,846815065547873268534287695927),(882,14610163604140780027908),(883,14794640053176776130566),(884,14942204997467551956996),(885,199569280090162),(886,14351918195407746891782),(887,1531277205526192133),(888,2793783),(889,3514711),(890,3547417),(891,292182262422707962826025648148),(892,1121520016703365303),(893,12618144951954360098889),(894,136903694672025),(895,16711606441),(896,3186967),(897,1148521271623344298),(898,529530872907334386163222392835525446860806),(899,11363577188362450542617),(902,3449113),(904,3113057),(905,3383643),(906,3186971),(907,136903694672053),(908,11806208975238712434729),(910,1008922878186553433),(915,3416411),(917,3219749),(919,1148548761762881719),(920,163421989308510949497330778116),(921,3252519),(922,3481897),(923,3394493677627224031264),(926,209464884740146),(927,106389051217824415411085337),(928,1121523865061089461),(929,12618104419557713371161),(930,3219755),(931,1540295949653041159),(932,229256094040114),(933,531478638273986610),(934,13614134027244725272656),(936,69955775626778745384568088317546373145),(937,3449141),(938,531485785435390002),(939,129757942816937),(940,3252549),(941,1121496924676399125),(943,3449143),(946,382841706414252057),(947,139653010858079),(948,1153058409375342775),(949,572017631654584361),(950,948297736983371661381382873138),(951,11437553315291949621270),(952,270246767524986900),(953,1121520016837247113),(954,815244447461343317),(955,6247598722190093674370803071123509),(960,127557778874551),(961,3375196),(963,7382630460),(965,2878034388657554104386),(967,208913719369781),(969,99438502518291394397257750),(971,3449161),(972,855786745215860890),(975,9408794353975390855252),(976,414365254538403882),(979,1121515617716535382),(980,3449173),(982,136903762042973),(983,64684615709847265741373499),(984,38386789365533939371253785),(986,4685909891719199383577),(988,38387748497130087657054246),(990,12544177830023884349465),(991,98967523492005),(992,767599599042507517036168462398),(993,1044942877770449063),(994,11806208974139200823337),(999,15348263091357591543867),(1000,136905171067049),(1002,9371990942219572412610),(1003,3416427),(1004,3481963),(1005,25636626519),(1009,93095847782420553524486169),(1010,136351656140851),(1011,927842140230459543),(1013,13154820265),(1014,75264377041128631016267941),(1015,819747501359243321),(1016,13423149193),(1017,849262533471435200785973297177),(1018,1720444882952609847),(1019,115459500142646349741670459),(1020,1144019870952112191),(1022,3416161),(1023,12617996332615961337881),(1028,69826907979868),(1029,7822284278442500808763),(1035,1121515610670022728),(1036,127556637810851),(1037,15570968781),(1038,1008923976489754678),(1039,131403384914083),(1041,1121513417418907801),(1042,1121514517802959016),(1043,139653010145373),(1044,240188780772717486579110027289),(1045,208921437831220),(1046,1121527163529101476),(1049,3121495),(1050,8560253130485672485027),(1052,16712056903),(1055,11806208973589243682864),(1057,16644833373),(1058,193137990638882247014594314246),(1059,6288076871689490927918813700087846),(1063,139653010866271),(1065,69825498521625),(1066,963869282814124084),(1070,4685864854623414108213),(1072,58337681405931763935813792),(1075,1541621599501957116888347532460036),(1077,572011034584793138),(1079,3247009795380559126553),(1081,2891873),(1083,11363487114170879877140),(1085,1042381179858371087883290550297),(1086,53332488560688),(1087,963875334557728919),(1089,3394583751268703313945),(1091,130307161989326),(1093,1044940129259937958),(1095,1076482920313839767),(1097,84628386424216047893815318),(1099,864791196094103609),(1101,15034122333),(1105,1121520016569147573),(1115,6896229737112766133370399467028484),(1124,616564265157818362023965524136),(1132,3691844252221506959610827910840370),(1140,233651590144041),(1141,871548174630763207855002263577),(1142,1148554809747972277),(1143,7140200539183647247122087052484633),(1144,3022945),(1146,1144051209583919296),(1168,1117015867253227609),(1169,127556503642281),(1170,13289054377),(1171,1785050137593111703053408605093896),(1172,232759326963731764562383650841),(1173,3121461),(1174,14462598659850004201478),(1175,1582191371073917402547305542893572),(1176,25501900853),(1177,1873567271356948535),(1178,14429773989),(1179,3383607),(1180,819747495520706613),(1181,16711868527),(1182,14499483139698522718212),(1183,185704910163181211339875991556),(1184,3137877),(1185,75263454564301812486537380),(1186,69958594557339206239609875565350273028),(1187,4543789643962058442975809127489591),(1188,64877763461170),(1189,1148548761293119647),(1190,8264952076524132671509),(1191,118209849516201),(1192,1121523864994062489),(1193,3481969),(1194,75263934305763912939151520),(1195,140203773190302),(1196,1044951675205861540),(1197,208913383825461),(1198,127558315786431),(1199,1387141124581662756),(1200,414366904007172137),(1201,1148554808674230455),(1202,75263528355776758612803736),(1203,1387139475112869893),(1204,1121523864859844761),(1205,1585320400987529296),(1207,9482495753080947548314),(1208,17181909208),(1209,14094456504279408427062),(1211,19607897928538539447156311339269521416),(1212,8560158545546440941704),(1213,1121515067961442473),(1214,3383611),(1215,60477502095401),(1216,3383679),(1217,1121523865061073065),(1218,3416405),(1219,35666890770370808653619270),(1220,136903627563161),(1221,64685353205769660992765972),(1222,1121523865665315009),(1223,1153058409375342773),(1224,9372067513310050451648),(1225,4685968441262798757943),(1226,140754200043689),(1227,762638771867976949219611312224),(1228,2393462999139871951393564320251912),(1229,16711876792),(1230,136903627808952),(1231,186922882998277),(1232,1042415633985944147740091392025),(1233,3416373),(1235,572011035054530615),(1236,102266796671027),(1237,1121523864994226360),(1238,1121523865665331393),(1239,3416445),(1240,4686004471161476882491),(1242,574433498074139368776983191577),(1243,208913383825467),(1244,1121500773102297238),(1245,57430876324719855861538978),(1246,11806208971939237896224),(1247,8539483772716997645945365988827158),(1248,130857454461103),(1249,2547993),(1250,202316649668656),(1251,3219739),(1252,136903493492920),(1253,1121515067961417897),(1254,1720444883154165822),(1255,186922681532436),(1256,202317522280521),(1258,1121499673590669476),(1259,14295834793),(1260,8560118005452407857288),(1261,1589824000614653977),(1262,631424683637776775140894736552),(1263,2793564),(1264,1148524020469555354),(1265,16712056998),(1266,93694961032856553415655449),(1267,140754200232137),(1268,1720444884026662999),(1269,130855172759715),(1270,14130642861308324216864),(1271,1153058409375244457),(1272,210015244697694),(1273,3514649),(1274,140202632208559),(1275,2548009),(1276,9187523484438033145992),(1277,106115422920873),(1278,202317522018345),(1279,12617996333166656675865),(1280,1121519466813399176),(1281,68010047216050380687458452),(1282,10920765256400910991368),(1283,50583441154116),(1284,227057674674238),(1285,572022031244599355),(1287,17181909176),(1288,1148521271623344282),(1289,130857454461097),(1290,869297544769233046),(1291,9372067513309446275256),(1292,8302003213204337139848),(1293,7896071208008161984576),(1294,28186517564),(1296,3137847),(1297,136903694680233),(1298,136903694672041),(1299,12986944728738600493129),(1300,93090424309049696622772249),(1302,106389051217826615239647257),(1303,1121523864994128056),(1304,1121519466947616904),(1305,572017632124567607),(1306,1153058408234393753),(1307,614082641869839596455638401188),(1308,2892073),(1309,28522168368),(1310,1153058409375260825),(1312,1121514518943957161),(1313,3579091739248066789408),(1314,117659959255191),(1315,76775939662074748009676860),(1318,25703596112),(1319,9445854479707136245913),(1320,25703227445),(1321,1148541614937350327),(1322,58337681405927365620785305),(1324,208913383776309),(1326,77077323035183657678020761),(1327,3547447),(1329,202315508752425),(1330,15973556390),(1331,14295687335),(1332,1657394487229800489),(1333,76775607953990680858509482),(1334,963877533245440151),(1335,12544222869869724082244),(1336,1157531219791372454),(1337,12617964799721787023385),(1339,464166252368157671110584656214919416578054),(1340,1891565176118509597),(1341,13893181606),(1342,104465886896278),(1344,139652339515511),(1345,1144031967324332116),(1346,128456928015157855162540057),(1347,104465954169001),(1349,1720444883153903647),(1350,7382466608),(1351,8560262138234951721096),(1352,1121520015763841193),(1353,140754199969961),(1354,106115624263849),(1355,136903627710648),(1357,572022031244763198),(1358,15839437001),(1359,1121520016770474165),(1360,574472188275695565923736166553),(1361,7896161310237211942935),(1362,12987232960764019671120),(1363,104465887043753),(1364,1076482920917876903),(1365,127557107785892),(1366,65289410679062857581273236),(1367,65289410719595254227607702),(1368,136904298913985),(1369,96717644530288698296016921),(1370,1153058408100274329),(1371,11806353092076122742809),(1372,1585320401457315857),(1373,1477290635450580999),(1374,1541626555795991928347776360955908),(1375,104465954168855),(1378,15973671113),(1379,9187523492684772999330),(1380,117110873964608),(1382,16712057030),(1383,1044952774717489318),(1384,1873567271894237278),(1385,1153058408167375001),(1386,1585320401323089993),(1387,572017631721873430),(1388,1008923978503880793),(1389,4353724369459785146406),(1391,15570862117),(1392,136903493345391),(1393,6896781906426712285833626521059348),(1394,292766415130648624),(1396,1044942877770449058),(1397,1153058409375523029),(1399,69825498636361),(1400,1720444884563247151),(1401,2891868),(1402,12544222869869589602329),(1403,209463274078234),(1405,140203706007647),(1406,254427066361588396300845661517396213053130167845699588),(1407,140754200223897),(1408,140203705229375),(1409,210015244214327),(1411,89463204128345290686382105),(1412,9372067513309446348936),(1413,131403519197352),(1414,231455117041714),(1415,25502163029),(1416,140754200109209),(1417,1121502422502916120),(1418,140754200223945),(1419,25569378384),(1421,1333096278779002897),(1422,202317522116681),(1424,9187415407944057520296),(1425,15570600005),(1426,2809948),(1427,869298094726373530),(1428,1121520016569147545),(1429,12544200349672429494291),(1430,21542477883),(1431,69826371133495),(1432,14056855885013754445856),(1433,24696963089),(1436,1121515618521759768),(1438,117109263351848),(1439,29319919527920163071893536),(1440,436900847076180000),(1442,96718751479049958145302553),(1444,968378385771700377),(1445,572022028023324725),(1446,240184850066509599230654464004),(1447,136351589793881),(1448,11806208975238779568175),(1451,14093884494344268292155),(1452,959367338091905177),(1453,136902688047257),(1454,1891547581583384617),(1455,136905171329225),(1456,29319919527920164481228853),(1457,3579091737048506654773),(1458,11437373174605322559519),(1459,202317521854505),(1460,414366903537410068),(1461,127555698335913),(1462,414363605069635620),(1463,67707667714269987448725524),(1464,136903493353625),(1466,3137596),(1467,7896071254740224958527),(1468,15906414764),(1469,140754602672223),(1470,127248630064910016803700823),(1471,6308986954),(1472,16644735069),(1473,554661217752677415904747175992),(1474,21542477877),(1475,9372022455321329320094),(1477,176477790806069),(1478,1711421190419472437),(1480,13577299087540454170665),(1481,15237582615368918638647),(1482,186922882998292),(1483,25502064700),(1484,12617996332616766644249),(1486,292768064666533936),(1487,4340960599793416821997590314385478),(1488,7416478432872851873945),(1489,554661821772784300657885233217),(1490,60477502038057),(1491,968380035307593881),(1492,12618104424505583263766),(1493,1153061708312830135),(1494,101167351193623),(1495,1531277205324603417),(1496,1067474619869798548),(1497,554661218047672161861854732313),(1498,1044951675205861413),(1499,9408884423219159163049),(1500,210015244697687),(1501,127555698335908),(1502,140754200305865),(1503,1153058409375604937),(1504,106115422937257),(1506,1747438441694011458),(1507,1582216135617654155650000949919748),(1508,918837140670292132),(1509,12987079838376353505357),(1510,93696104744503220824875046),(1511,140204444229801),(1512,140202833617055),(1513,136354474991701),(1514,12544200349122673680409),(1515,136901614280841),(1516,869298094457921684),(1517,11437553318590417281059),(1518,869297544769233062),(1519,572022028224651305),(1520,534854781291855223646099546248),(1522,3579091739248066830361),(1523,57430913249739798144680103),(1525,35666890770368609630462022),(1527,3113045),(1528,1441187619047669777),(1529,25501900859),(1530,5906276372),(1531,792342078518011601296166551612),(1532,1121523865061089433),(1533,76774685706861186616033332),(1535,103366241050772),(1536,11409891491),(1537,4543789647590090667758162960695384),(1538,1540284404713578521),(1540,130855374012574),(1541,3416149),(1542,3137621),(1543,93696104703966975753502742),(1544,1071974372884365478),(1545,1148554810150625467),(1546,1148554808472903833),(1548,28186255413),(1549,869297544701878422),(1550,140203772854423),(1551,140200082071727),(1552,101167217795220),(1553,97318457376933),(1554,1071984268153381022),(1555,140202162446495),(1556,7600927854263769931926),(1557,860287595661549730),(1558,13288939686),(1559,11806208975238511108128),(1560,1148549311048900759),(1561,864791195288797241),(1562,9408668240539762811033),(1563,140200014848153),(1564,35738087776282),(1565,15973294246),(1566,3578961116714783662105),(1567,3579082729298489434137),(1568,68010268698602297355395223),(1569,102815747006615),(1570,1044951675205755043),(1571,136353804632183),(1572,1117015867253227588),(1573,1008923978503487577),(1574,102768066622156902805520452),(1575,9371954913422955495513),(1576,869298094457921700),(1577,1117015867253129305),(1578,436896996973273113),(1579,14462679717496471388184),(1580,927844338582708382),(1581,136351656697975),(1583,139654621479031),(1584,1116998272919437369),(1585,1121520015226871961),(1586,963883583378350277),(1587,11584848044704527540250),(1588,9371909876326364856409),(1590,139654621216887),(1591,208923853799604),(1592,1711473424000778332),(1593,824258248618221716),(1594,1116998272785121390),(1596,100617462030484),(1597,76774611802784703456395348),(1598,5152286700545276938076911628435548),(1599,1121502422705283220),(1600,35560743560554982290906414365668974656),(1601,1117015867118518361),(1602,1711491016186822752),(1603,1585390220445679633),(1604,1387207645035118597),(1605,105565599989821),(1606,1117010369560379481),(1607,792345705295389363892958953532),(1608,767587509710569431545368182843),(1609,104465954169007),(1610,842268249215500451),(1611,69826907979824),(1612,1144050657680343103),(1613,9445602263834016809135),(1614,67707225460839911818715208),(1615,1008922878185996369),(1616,136352328220733),(1617,13577704463736203124777),(1618,572022031244820542),(1620,60477502087209),(1621,633900564011490943318269296792),(1622,1585320401323098129),(1623,1720444884563271727),(1625,841866934382196247516467134518),(1626,11437373174605591011353),(1627,112162871017627),(1628,531478638609735730),(1629,1148554258247327935),(1630,495446540908191785),(1631,1116991667460038697),(1632,11806641322452274577456),(1633,954846689859657801),(1634,7382728784),(1635,13614093487150222327816),(1636,819738698890780713),(1637,1715924790046793753),(1638,1153058409375260853),(1639,1121523865665151129),(1640,136902687924377),(1641,136902688022681),(1642,5050894461079616227440683493171352),(1643,810731500172943415),(1644,1153058407294771353),(1645,4685864854622742945817),(1646,1121523865665069209),(1647,3394592769463342768153),(1648,1148554809747972280),(1649,127555698335907),(1650,106389051217824416216391711),(1651,1441187618913452049),(1652,15906611372),(1653,140754199847065),(1654,846827760376045096232773419095),(1655,841876001399765426124029132853),(1656,14056855885013754486857),(1657,76775976978951294153637941),(1658,1153058407294869673),(1659,27985190997),(1660,136904298799288),(1661,767558490878600102642832424979),(1662,9372067469872763306038),(1663,1148554809747972279),(1664,103367511405016790554042387),(1665,1541641414099589644268478501273604),(1666,136902688022697),(1667,16711590057),(1669,1941661),(1670,136902688120985),(1671,15532572889063621042201),(1672,77380439942808953041780929),(1674,3394471156330082484244),(1675,233653603409961),(1676,130305014341812),(1677,1121515067961434281),(1678,7822284278447064383545),(1679,1121523864993865881),(1680,1121523864993964185),(1681,954873082366664793),(1682,554661822510762166495569182772),(1683,55012766304932638266761270),(1684,436895897461628953),(1685,1121514518205628585),(1687,1153061707239137467),(1688,136903694557337),(1689,9372067502312316543102),(1690,8560253130484732985510),(1691,846815672224833769138912215104),(1692,193520556761161),(1693,127557174870174),(1694,136901949841577),(1695,139653010022496),(1696,139653547671750),(1697,9187415411242793730216),(1698,139654017433791),(1699,9187491972436459028648),(1700,15570690219),(1701,136904298537113),(1702,15571083471),(1703,873798944232300695),(1704,792349332810826065919706038332),(1705,140202632241327),(1708,136904768413865),(1710,7896017195049404776533),(1711,1121513418693976233),(1712,792339660444930361860221739032),(1713,7896062248093343768728),(1714,70124781916135745029218440),(1716,1121523864859771033),(1717,855784546662342809),(1718,13490487469),(1719,102766959763404405464563732),(1720,12961514582983450210848475824967958532),(1722,3615998735445387567154),(1723,23690223701),(1724,15973408937),(1726,819750801170038951),(1727,27808430067875769167003673),(1728,900819989018894408),(1729,140754199945385),(1730,414366903805861929),(1731,64079931448118263545495617),(1732,108308070072405),(1733,436900847076155465),(1734,140754602934447),(1735,1153061707239088311),(1736,314465182982266336189729808409),(1737,77682892826165798889537686),(1739,12987079838376688951321),(1740,762647838073709256691606290452),(1741,7139962842307603423298379156488278),(1742,123159664369750),(1743,767590531287221683572158758999),(1744,6973441281893455347804),(1746,10921215625711107514393),(1747,1144030862041161821),(1749,871612549930666696256900472909),(1750,9482770505095823564992),(1751,12986944727637813633049),(1752,127557711757478),(1753,29319919527919613718749209),(1754,1121499673590669460),(1755,1148531167496429742),(1756,1148554809748234456),(1757,9187523507530461880501),(1758,7382769737),(1760,11437801045707048001543),(1761,110513066680473),(1764,572005537026654230),(1765,819750800968704165),(1766,97318457401512),(1767,140202833617071),(1770,4523512196395614359763882800767112),(1772,1008922873287139412),(1773,1117009269243445337),(1774,1117010368755073113),(1775,12349513897),(1776,6510329930),(1777,106394844080999690012393556),(1781,140754602877118),(1782,140754602877115),(1783,1761442),(1784,9372067496265472467113),(1785,131407478579363),(1786,1715924790516834377),(1787,53332488675401),(1789,1044952774717259939),(1790,122608902586519),(1791,140202833862830),(1792,136903627448473),(1793,1121523865665151157),(1794,1076483471210889374),(1795,680113370104004695),(1796,136904298635417),(1800,127242689393615866515603464),(1802,1144031965982154816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2477880 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b543e689530c15 0x24ec48589191b4e 0x112e69f8641001a 0x129c35a8ad30add) (w 0x112e225800d1276 0x127e48c884f093d 0x22c40ce87d111ce 0x34480863f05c2)) (q (w 0x242c69f893b09b2 0x127a253c44b0c82 0x24ec32084d9033a 0x15944c8449f9a7e) (w 0x186c473849f1162 0x242c225800d1202 0xcbc6b4449f8c82 0x110c0f289268b67))) (q (q (w 0x186c31f8acd1a6a 0x24ec48c853909b2 0x182e320890b118a 0xc5c30586b51999) (w 0x127c2d988b10086 0x34fc22584a7118a 0x190430d89011216 0x1bb45e2444b801a)) (q (w 0x12343678ce5093f 0x2c3c5bf88050922 0x19143218a070b52 0x21644428903120a) (w 0x182e14e887c894f 0x22f445f8df5161d 0x2b64253889b0c16 0x37dc47b44a79136)))) (q (q (q (w 0x129e44d84a711f6 0x184423381cb0631 0x1b0c4a98a630c0e 0xa7440088030856) (w 0x243c4608681140e 0x226c25388fd120e 0x3457087d115b2 0xc6631f861b1276)) (q (w 0x36bc45f82e11155 0x20144a986cf14c6 0x23ec26c86811006 0x182e48289151b3a) (w 0x197e28d8b01137d 0x19b418680d10a7a 0x1b3c69c88e3115a 0x1e6e400880505ba))) (q (q (w 0x230241cc83914e5 0x20e43db84c108da 0x13447188ad0a7a 0x32743cd89311a4a) (w 0x112c006863f0c36 0x1e6c38883191276 0x342258319193a 0x34e2225c63f0c36)) (q (w 0x23f446d88a513b6 0x3418c8c9d0896 0x19b45be87ca8897 0x236c2d4853915aa) (w 0x1e6e47e88f70b0a 0x145a41cc5851bed 0xad415982dd083e 0x1c443aa8de11002))))) (q (q (q (q (w 0x233215ac5a90cda 0xaa456c82e101ee 0x19b42d48755056a 0xc6441c883111ba) (w 0x298a20fc44b1276 0x254c0f28a0508d2 0x20044018d350d86 0xc0c46088d31262)) (q (w 0x2b6433e82e101ee 0x24ec3cd844b0a62 0x18fc00683190c36 0x340207bc41f120e) (w 0x2d94307863b0886 0x1f642fe862f0c62 0x200c333875f05ba 0x18fc49882a91002))) (q (q (w 0xc2c10944698cda 0x184446081e5053a 0x1b0c30387eb0396 0x1a0450388010856) (w 0xcec6b4889b121e 0x238c07b846911a6 0x107c448883b10c6 0xc6430d879b0896)) (q (w 0x243207bc63f001a 0x35a456c84a70eea 0x84e6ce89150676 0x2b644868b23140d) (w 0xaa4366860b0396 0x23ec6ce8383060a 0x298c26088be883f 0x22ac6d787cd12a6)))) (q (q (q (w 0x107c4688213009a 0x23846ce88fb09b2 0xc6407b8905122a 0x36006861b1276) (w 0x10f405e81c30c0d 0x2ae455b80d681ef 0x1b3c36b89970a32 0x1914321875305ba)) (q (w 0x31c44008805100e 0x322c05e889b1896 0x58c04789b904b2 0x110c2268dfd0402) (w 0x183c30889c10a4e 0xa4416b83ed0c7e 0x186c49d86a90b4e 0x3022047c00d0c7e))) (q (q (w 0x18fc04783e507ce 0x15b463e408f801a 0x1ad41aa8677199a 0x186c047884f104e) (w 0xfb4006893b0c82 0x70e62782b4811f 0x34fc47386b506aa 0x117449d86411082)) (q (w 0x2282109c3ed001a 0x1b5c6cf8ab7107e 0xdcc40088070ebe 0xa741f6803f0d02) (w 0x20745f288a084b3 0x1d42ea8d528633 0x208415a441f80f2 0x312c18c85a91b66)))))) (q (q (q (q (q (w 0x185a253c89b0897 0x200427882dd040a 0x22b4340866d01a2 0x96420f84a711c6) (w 0x186c31f8c4b1136 0x84c006845d1276 0x9661f6808f1866 0x129e16e866d0cbd)) (q (w 0x1a0a18cc53b0631 0x1df440082df1ae2 0x182e07b8a6485bf 0x3430d863f04b2) (w 0x186c31f860a84b3 0x14cc15a4617801a 0x107c27887988cbf 0x29bc6c3879f0efb))) (q (q (w 0x29943e184510856 0x24ec30d863f159a 0x20043d4889b001a 0x6ca3cdc2130e22) (w 0x87423b8127029e 0x2b3453287c3148a 0xfb430d863f0f36 0x185c0068cd30ada)) (q (w 0x53e49d808f04b2 0x107c0d9c4f10409 0x2b9401f8a650c16 0x53c46988e31272) (w 0x23c109825919a6 0x24ec30d863f053a 0xaa43aa408f801a 0x227466988b3029f)))) (q (q (q (w 0x16142d4866d187e 0x227429d8be48427 0x161410988b50522 0x3404788c10b52) (w 0x20bc32f88f8811f 0x34346278cec8427 0xb7401f82131826 0x1c443aa88010562)) (q (w 0x16a4336845d0c7e 0x2c4a12cc63f0c16 0x19e446388df19be 0x1ab4476803f06aa) (w 0x96447388db1826 0x190430d863f0b0a 0x966047800d1276 0x3ec59084430a31))) (q (q (w 0x13e44b585e5099a 0x1ea416e86cf0856 0x20144528c4b1436 0xa442d488f91002) (w 0x11de67f85850e22 0x17942488165093d 0x213c6f084990af2 0x21a4321864508ba)) (q (w 0x146224fca071132 0x350c22183d1157e 0xca42f084cd1642 0xbec6a780108c2f) (w 0x11341e88c9305f2 0x197e1948b211a86 0x201438986cf093d 0x1a044898c4f0ff6))))) (q (q (q (q (w 0x18fc305847709ee 0x24ec006808f04b2 0x22b212cc61b0c82 0x234c218890f10de) (w 0xfc1aa84eb1622 0x304c35688ed19fe 0x96469f88fd1182 0x24ec30d863f011e)) (q (w 0x182c625408f801a 0x20ec448863f08d2 0x129c400425990c6 0x357c44d8c4b0d02) (w 0xc34068825911a6 0x23f466888ad11c6 0x34f212cc63f179e 0x34fc12c8431976e))) (q (q (w 0x23c006893b0c36 0x1174668844a84b3 0x112e4e4889b0862 0x96422e821311b5) (w 0x340478431179e 0x24ec4e4844b0c36 0x186c006808f04b2 0x227c2d4814e8427)) (q (w 0x112e62a814f8cda 0x112c29d882f0569 0x2f3c12c845d029e 0x23c10983390686) (w 0x161418c414f801a 0xd0c0a788db1142 0x186c5e784310426 0x964047800d1276)))) (q (q (q (w 0x184c22883d0829f 0x84e6f881fd152a 0x24ec19f89c90385 0x239c420825908ba) (w 0x186c006808f0426 0x70e0a786410c7e 0xd5466c89ef018d 0x84c47381c30d6a)) (q (w 0x18fc0478259029e 0x23e00686410c36 0x201c36786d711dd 0x16144688931100a) (w 0x312c3ba40c7922a 0x22ac0638d5f121a 0x23ec48a89190b0a 0x23c320800d19a2))) (q (q (w 0x182c27840c79276 0x107c30882d7040a 0x31c45f8d85007e 0x3430d863f11f6) (w 0x245432089190b0a 0x22aa063c93b011e 0x2434686830310de 0xd5433c84eb11a2)) (q (w 0x304c35688ed007e 0x36d41b68ab6829f 0x262c40380a30dae 0x1d044e485310e22) (w 0x2e8c45588bf0646 0x31c47082910862 0x18fc2c2814f11f6 0x246448a800d0c36))))))) (q (q (q (q (q (q (w 0x36047893b0c82 0x3374462846d1161 0x3c4858c691af2 0x22c454288c4811f) (w 0x23c2ae85b3144a 0x3c48089191216 0x182c3a888b0811f 0x200c047845d19fa)) (q (w 0x239c49883831002 0x2fba047c00f1202 0x1f44462846d1006 0x15742b389131216) (w 0x33743a088b10a62 0x18fc480808f11ae 0x1904473893b0c36 0x19e2047c00d001e))) (q (q (w 0x23c063c3290d62 0x3c320861b11ce 0x1e4632408f801a 0x265430887c30732) (w 0x1ac47018bbd159a 0xb5c30d863f131a 0x53e49d800d011e 0x21a448989450ccd)) (q (w 0x79467d41c39082 0x17ec2fe86110d7a 0x1d7c5b2892d0cce 0x24c415483051002) (w 0x19b444c884110d2 0x1482109c00f1232 0x24f416e892d0b7a 0x16442c7838505be)))) (q (q (q (w 0x34433686810d06 0x29cc305890a84b3 0x110c12c880105ba 0x226442088690c1e) (w 0x260c462829d0606 0x157433e833b1162 0x240410988d71232 0x1914321808f029e)) (q (w 0x18fc30d893b001e 0x147212cc641001a 0x382445880d10a6e 0x2464336860f0886) (w 0x53c480821311ae 0x186c3228643011e 0x964489893b0c7e 0xb74006800f0c82))) (q (q (w 0x9644898bef1002 0x23e320800d001e 0x1ad419f804b1401 0x24720a7c3551392) (w 0x142430342138e22 0x82464a806e84b3 0x10e421f81e50c7a 0x13943038a05007e)) (q (w 0x1b5c3f688e70086 0x1d0418188b10d86 0x38243f087e90696 0x23144fe861b1336) (w 0x242c54f89010446 0x1574047805f0bde 0x17e5f789130426 0x2404037c6b112e1))))) (q (q (q (q (w 0x157402f88d71262 0x17e5f789130426 0x246456a8d051215 0x1b3c48e88271bde) (w 0x18a4671805f100a 0x154466a42098672 0x18a42ae85670ad6 0x3622104c2230412)) (q (w 0x159c22184830b16 0x2e64068884f0a3a 0x239c48c8a810a6e 0x1d046d68ccc8427) (w 0x200416e8213056b 0x10ac30b421380be 0x24744278c4d19da 0x14dc1098e03104e))) (q (q (w 0xb743d48b091232 0x17c40286cf1002 0x334c02588b10c4e 0x53a109c9130412) (w 0x334c10985610bde 0xb7e4fe89008427 0x13ec18cc9d11239 0x23c109890b05be)) (q (w 0x231402f880312a6 0x103c0a742098412 0x1664677421386aa 0x2c44458434b9a1a) (w 0x24741a586b5175e 0x1ea410984f71226 0x82446b805f1002 0x33bc6998d2a8697)))) (q (q (q (w 0xc64485440f99a2 0x200c4a9808f0696 0x11742a4431980be 0x103c35883448697) (w 0x235c5de8cf919e6 0x103e3d489130b16 0x2e1c30a89430815 0x153c0e58def007e)) (q (w 0x13945af845309da 0x33f4462813f1202 0x189c6988cf31a1a 0x20041a5890b081e) (w 0x235c02f88070dae 0x4fe18c85510412 0x4fa1a5c6b11779 0x6dc398413f89ce))) (q (q (w 0x34417783ad077a 0x22c43e0853d014a 0x21a44cd83031a62 0x2a0446289191082) (w 0xe0c47380870552 0xb7c4628a2511ae 0x1d7c3a9808f1202 0x824401895305ba)) (q (w 0x17c40083190aba 0xc642ae806f027e 0x6de35889e6814b 0x2314310831101d9) (w 0x15740db89010706 0x239c2c1808681db 0x24041c180ed1a36 0x1574052890b036e)))))) (q (q (q (q (q (w 0x235c02f88010ea6 0x22c2043c3190412 0x24041c1875119a2 0x17c400820911ae) (w 0x70c62b40a5810e 0xaa43368b650286 0x33f414883fd1b32 0x294462829d0622)) (q (w 0x24041c187511162 0x1b5c400875f0ea6 0x82446b805f100e 0x4fc48c83190bb2) (w 0x242c1a5890b010e 0x1ef445840a58632 0xb7c3e18ccf0856 0x246446b88c51a6a))) (q (q (w 0x2652076c61b08ba 0xc4c4d041b78d62 0x34cc4cd856b1162 0x3b40db89010706) (w 0x21c48980a50c36 0x23c18c813f1232 0x200c4a988010f52 0x17e10488d700be)) (q (w 0x350408c8d4d03e9 0x23ea043c4531612 0x2fec4b988bf0bbe 0x34344cd8251010e) (w 0x23c148856d0c4e 0x1fec4c087db00be 0x17c669858b0d02 0x2cbc46f40a589e6)))) (q (q (q (w 0x23c14885d90426 0x84c48740ed80be 0x24c4669882a8233 0xec4349880d135e) (w 0xa4446f88f90cd6 0x3514036413f811e 0x181c6a3803f1a32 0x232c5058a9d0c16)) (q (w 0x17bc02f808f0c4e 0xd4c349406d887a 0x70e33583b11262 0x7141f58a6b02b5) (w 0x2ba430384e71a32 0x1b4066803f00a6 0x17bc02f86270cd6 0x26044b9406d887a))) (q (q (w 0x231c49887fb010e 0x23c148806d11b6 0x15b42f78627199e 0x17c09f89c90686) (w 0x189c0768119199e 0x1d42eb406d814a 0x1ac4014408780f2 0x3b60c28016814b)) (q (w 0x43208cc3350d69 0x36d209fc19d062e 0x1d6c5ca415b8146 0xde468a4185972e) (w 0x1b32104c03f03eb 0x1f0c69a42518552 0x251c48742df8856 0x2cac681876c8633))))) (q (q (q (q (w 0x14cc4cf8bcb04f2 0x203c16e87a914de 0x121a13cc8130d9e 0x20221a9c4e10876) (w 0x226c58a8a81109e 0x35f403843bd8d6a 0x25740c3807506ce 0x64422889550bae)) (q (w 0x133467c83fb090a 0x196c1b684450762 0x30cc14e8683045a 0x12c1de85670c82) (w 0x205436b881112a6 0x34dc340844f0afe 0x203c16e880d135e 0x189c15a8a8113e2))) (q (q (w 0x2a6a116c05f00da 0x1904116814b16ee 0x189c15a8a8100be 0xef63138b08845b) (w 0x8b6036804b045a 0x1f8c3d480b1139d 0xe0c5cb88010ea6 0xfae48688fb1156)) (q (w 0x1f6a207c9810279 0x1f6a20fc38316ea 0x23e44528bd51282 0xfae1f5841f034a) (w 0x233c4688c0d0fb5 0x8b4313805f07d6 0x12c1de422d80da 0x36d2116c22d00da)))) (q (q (q (w 0x10dc12680630176 0x189c19a8ce30876 0xfae1fc86908177 0x162c1fc813d1ab9) (w 0xd2c625805f0c82 0x1b402583bd045a 0x11165418808883f 0xd2c427889b083e)) (q (w 0x12c116805f077a 0x128431e43bd80da 0x78405d80c30cbe 0x2ee31383351776) (w 0x226c4278a8107d5 0x17c320834b0176 0x8b41de8335152e 0xef62b38dba8177))) (q (q (w 0xfae3488b770d25 0x107e64987e705f5 0x18f2225c5af19c9 0x1782227c60304ca) (w 0x1e2a234c4d10b56 0x15dc28b84930966 0xcfc511441d883a 0x120e3568a0e88ef)) (q (w 0x35344ae44858652 0x1a841eb8dfe893f 0x20f449744a78d46 0x15a43f844b390ca) (w 0x360a275c1250252 0x139c44644ed8d6a 0x224429f85391112 0x16c43d6888c89ef)))))))) (q (q (q (q (q (q (q (w 0x224444c8c87195a 0x2143c345098a62 0xcec167808f06da 0xffc507454f912a) (w 0xb3c43c888105ce 0xc0c18783170196 0x1f84386810f020e 0x28c44a807f0102)) (q (w 0x2cca083c54f10da 0x2254083810f811e 0x21e41718218820f 0x339c5f8836d13aa) (w 0x2044408317020a 0x1b0c386808300fe 0x43c3f486d70fc2 0x13dc3108884820b))) (q (q (w 0x41419a8a9f0cfa 0x153c43681070a62 0x43a082c8950146 0x2204673877f12a6) (w 0xb54181833506da 0x41644a810505a6 0xe0c18880dd19cd 0x16545798cac820f)) (q (w 0x1ef4446410f8a66 0x26b4215886d1112 0x186c3038ccf131a 0x23c32d87e10f52) (w 0x41c4408083010a 0xb8e0478dbc820f 0x23c173c8f10cb5 0x41c4488083010a)))) (q (q (q (w 0x41644a810510ea 0x4f444c869d0725 0x21d43a989810eee 0xb340e287e10fba) (w 0xc0c28680bd0cb6 0xd544e4860b0ac2 0x9946748895011e 0x20c042843d153a)) (q (w 0x114c446861d020a 0x1f344a9865a820f 0x16042d485330bc6 0x2ec047800f1122) (w 0x22340418081010a 0x114c08388951112 0x28e41084107840e 0x21b4448831712d6))) (q (q (w 0xa44007888d1102 0x222405d878119fe 0xa240f280f71b96 0x21444a8acd0c2a) (w 0x72c103808300fe 0x3de08281070c3a 0x21436187e10cb9 0x331c59941078106)) (q (w 0x19f430a85310886 0x2c6c10a830303ca 0x225430d808f020e 0x1fc04280f7110a) (w 0x3de08281cb0106 0x339a082c3231775 0x18ac5b541078706 0x161459886848423))))) (q (q (q (q (w 0xb3604080850b5a 0x21c21c9c1df059d 0x226444a80f7179e 0x21431f82e687ff) (w 0x225400788910106 0x30fc3e888788107 0xb844d5886d111a 0x224407b88710c46)) (q (w 0x220444c8895001e 0x21cc2f542e787fe 0x222404080850a7e 0x22442c2808305ce) (w 0x13de44a8899001e 0x22140b6810f1119 0x20c173888909ee 0x161407b88710c46))) (q (q (w 0x225444c800f1122 0x21d45c581068107 0x3dc43883030672 0x22442c28083112a) (w 0x220444c8895001e 0xa043e8408387fe 0x16a44f689cc820f 0x21d2087c081010a)) (q (w 0x21b444484ed1a52 0x3dc43885590a9a 0x1764041868d112a 0xe0c166428187da) (w 0x188c140898310ea 0x20c07b8871112a 0xa0423b88808503 0xb3644a80f710e2)))) (q (q (q (w 0x22241668d770a11 0xa04440833f1356 0x21c444a86230bb2 0xa06041868d01ee) (w 0x3804440888310d9 0x21d45128879135a 0xa0444885511306 0x225407b88710c46)) (q (w 0x139c44442818b16 0x28243bc42818502 0x2041d88305185e 0xb360418281111a) (w 0x18fc16e86db09dd 0x14cc4b5864d0f96 0x1ec44368ccf1122 0x204042858b0b76))) (q (q (w 0x3dc43888950c46 0xb3444080830cd2 0x2164448281111a 0x3441848e110f95) (w 0x288c43685310a12 0xcfc04282e1131a 0x1fc04082cd1102 0x3dc43888950c46)) (q (w 0xa0444680830d1a 0x43c1d18d3c80ff 0xa0444680831122 0x1fc43c8a250a62) (w 0x20644a80f710e2 0x1344fc81070455 0x2042b586b10ace 0xcb451281fd1526)))))) (q (q (q (q (q (w 0x2254311807f10f2 0x335203fc0f710e2 0xa042b585670aba 0x1fc43a86231306) (w 0x20644a80f710e2 0x20444884070a11 0x19a403f88751306 0x22543118281111a)) (q (w 0x20c34680f710e2 0x13bc60587b280ff 0x20e29d89288103 0x16a456a8d810a2d) (w 0x181c2128958810b 0x41e42a88d281ef 0x7f4553831f1115 0xa062a98a5c821f))) (q (q (w 0x114c30a89350c0d 0x2ec42d042cd8c3a 0xb9e060850d0c12 0x16a402f800f10c5) (w 0x161443143ff8b76 0xcac2894407801e 0x34bc64d85d0884b 0x23b403e44ef871e)) (q (w 0x2ebc09f884d10ae 0x1e543ce89850dea 0x212429880310066 0x266c2a8886301b6) (w 0x212c30d89ab10b6 0x14c454b8abb04c2 0x13de4cd855110c6 0x218c4cd85311575)))) (q (q (q (w 0x72c18782168a13 0x10ac3f586071096 0x5cc5d784f5109a 0x14243ca879d130a) (w 0xd401884f710a2 0x36c4248531152e 0x266c2a888630b02 0x85e30d89ab10b6)) (q (w 0x674426898f10ad 0x21244bb810d0162 0x1564339886310b6 0xcc29885510a9a) (w 0xc0c30d80350062 0x1cd450244f7842e 0x19ac1d882f10ec2 0xc0c01a80310066))) (q (q (w 0xce4425833510ae 0x1b4c4344509842e 0x142610b8bd70a12 0xc0c01a80311409) (w 0x216a289c857042e 0x2124383854f89ce 0x1d4c289884b1a3e 0x256c1c188010d86)) (q (w 0x1424426861b10ae 0x2162203c40710a2 0x125c2cc893b1b7a 0x101e0078863080e) (w 0x365a289c06b0a9d 0x218c42488590b0a 0x215c35883410b32 0x1b3c27b86770a26))))) (q (q (q (q (w 0x1d743b189af13e6 0x101c434866b1b82 0x186c284884d0552 0x101e42882170606) (w 0x101c3c083230191 0x28a2064c61b042e 0x181c3a381cb0cc6 0x1c2421589a309fe)) (q (w 0x2c408582cb0e16 0x21a210bc0310066 0x1d1c4318669001e 0x11b438787b7027e) (w 0x85c42684c11096 0xc401983ed0c36 0x32442f885b0a6a 0xb2e22e80f9009a))) (q (q (w 0xcd4701856f1335 0x217c30d8217109a 0x215c07c885b0192 0x216c29a845d0596) (w 0x213210bc0c910be 0xc5c189884b0982 0x283c2b786b110ae 0x85c181861b1336)) (q (w 0x117406480f9009a 0xb2e30d8336842f 0x1e740e581730429 0xc2c4288abb020a) (w 0xc4165884b053a 0x216c29a845d006a 0x218c30d80c910be 0x41610b88491c12)))) (q (q (q (w 0x98a0b9c7c90bc1 0x217c67088690b2a 0x98e30d885b0192 0x86610c82bd1575) (w 0xb2c082884b053a 0x218c26c826310ae 0xd40188e090676 0x217c42d853508ba)) (q (w 0x41610b88490192 0xc414e83110431 0x261a10cc45d006a 0x226c42883ff0cda) (w 0x85c42485d9186e 0x1ad401b80c910be 0x14d42ec82191096 0x414426885f10b6))) (q (q (w 0x212406483ed15a6 0x1ee44254219842e 0x21a469888511502 0x218c007856b19ba) (w 0x213430d80350432 0x85c42480c9020a 0x218c26c8262820b 0x41442b8341199e)) (q (w 0x217c42d85350c36 0x41610b88490192 0x2aea10bc3ff0a31 0x14e428c87b70a22) (w 0xdc007886307fe 0x1174064885f0066 0x144422e8aba8433 0x19a4019851f0f6e))))))) (q (q (q (q (q (q (w 0x32442f821910d2 0x28144254263806e 0x215c5128313057b 0x98c431820d0aba) (w 0xd4018892910a2 0x147c3db8735020a 0x86443486690066 0x98e01b80c910be)) (q (w 0x88c42583171409 0xc4451855d10ae 0x218a19bc105006a 0x98c42683371576) (w 0x147c3db87350a22 0x19a422e8033006e 0x32442f821910d2 0x21a4064885f0b76))) (q (q (w 0x27dc60742638432 0xc0c4268851140a 0x186c4cd8e0919ba 0xc40198b2910ae) (w 0x8644348669006a 0x212c2b280c910be 0x414131884905c2 0x16c43c98aba84c7)) (q (w 0xcc01b826310c6 0x864434866908ba 0x27c2131c0c910be 0x21a4064885f0cd2) (w 0x21a42dd89810432 0x866064885f0432 0x72c4268b5910a1 0x281410a83110616)))) (q (q (q (w 0x212c14e82190e72 0x212459482e110ae 0x98c29c853d10c6 0x217c01a8031020a) (w 0x15fc3bb41058192 0x1fec310838312b6 0x21644e483030e9e 0x15843a0884d020a)) (q (w 0x86608288590c42 0xcc44982911091 0x216c384810510b2 0x10c427642638432) (w 0x334c424813f1096 0x218c2998263109a 0x32442f80310066 0x1c2408288590c42))) (q (q (w 0x4fe10c885b07da 0x3c2b38a250175 0x41442c8219027e 0x8663fd8930827f) (w 0x334c4e587ef0579 0xc42b38219109a 0x1ce40828859006a 0x14ec0864219827e)) (q (w 0xc4019819d061a 0x334c3c7884c84c7 0x86443182631092 0x32442f813f10a2) (w 0x1c243fd810510b2 0x21240418850827f 0xdc2b0896904da 0x41442c8621006a))))) (q (q (q (q (w 0x217c43188690b62 0xdc25740358192 0x866064885f0107 0x32442f808310d1) (w 0x4fc42b803510b6 0x86442d403590c6 0xd442683351392 0x215c082885910d2)) (q (w 0x19fa01ac863027e 0x2ebc42480838682 0x1ab4426835510b6 0x1884431803511da) (w 0x215c3d2810510b2 0x14dc0854035827e 0x216c4248cc90162 0x333c425884d0416))) (q (q (w 0x2a441de8567131a 0x1c2409f8857006a 0x32442f80310066 0xc608288590c42) (w 0xcc01b85bb0a41 0x21a4334803109fe 0xd6064885f001e 0x19b442485b310a1)) (q (w 0xffc28c85210a76 0x32442f8033006e 0x13fc08288590c42 0x41601a88630062) (w 0x41442d8533042d 0xc427f803510c6 0xcc01b80c910be 0xce22983d28063)))) (q (q (q (w 0x309c69d40358c4a 0x114c562861d0c9e 0x3266f98614806f 0x2192082c325129d) (w 0x48c24040318062 0x1874226881b08fe 0x172c0084123886e 0x17242f9413f8b8e)) (q (w 0x9ec6e6420b8d5e 0x8663f288f2842f 0xbe20c3c1871c09 0x3682131c2fd10fe) (w 0x16a447d426d8c7e 0x1ed444f427b91fa 0xc3603f86e0857b 0x1b92188c07f1279))) (q (q (w 0x1fc02a432580fe 0xcde03f86e880ab 0x19a1dec07f0d95 0x1b9a033c03100fe) (w 0x4021e9c03100fe 0x1bb2080c03100fe 0x1b421ffc07f0062 0x24b2203c03100fe)) (q (w 0x1ae223fc03100fe 0xc436044818062 0x1fc0188238895f 0x13de01886bc8473) (w 0x1b22284c0310d89 0xc45a645118062 0x146601888448a27 0x147e03f80310e09)))))) (q (q (q (q (q (w 0x192a0bbc03102ed 0x2af2290c03100fe 0xeda2a7c03100fe 0xba1dbc07f0062) (w 0x1fc5e3402f80fe 0x1fc14f45838062 0x260188008853f 0x2bf206bc07f01ad)) (q (w 0x6622d0c03100fe 0x22da0ccc03100fe 0x6522d5c03100fe 0xc453b41958062) (w 0xc403f83c48b63 0x1fc018893e878b 0x1fc018863a8b67 0xc403f823c8baf))) (q (q (w 0xc60188278847b 0x12ca13cc07f10cd 0xc3c178407f80fe 0xffc18644b381a2) (w 0x182e0688dc88bc7 0x120418646138762 0x84e10980ba8c2f 0x18ee4618cbf11c9)) (q (w 0x245a203c733080d 0xd1a325c91b0b52 0x4a60948127044a 0xb4a112c3e51b6d) (w 0x88c19c87eb0a16 0x33a402943e583be 0x2f40fb8dfa8a17 0x139c1008db08c9b)))) (q (q (q (w 0x2d146b0465d817a 0x4232fc03f0756 0x2342339c5d51b1a 0xaf646588c7057a) (w 0x22ac47d873f1209 0x13643a689d08cff 0x1af661080bc8d73 0x1af2360c0c10642)) (q (w 0x358c50840c18182 0x1842d146bd87be 0x1b162d489068b47 0x132a364c33b0181) (w 0x132e112869d0d3e 0x25c2365c0550f11 0x4662a6899d0232 0x23ec45f8d9d1b09))) (q (q (w 0x16a4456454d91c2 0x7c620381f08da3 0xc3c18d8a211605 0x101e41a86048637) (w 0x1b6e03c86511821 0x1b8603c80750ba9 0x26ea372c6290981 0x19ac56d46e78f7e)) (q (w 0x1b94165804c8dd3 0x121c40d863c8597 0x1d5a132c2650c06 0x8bc15187eb16f2) (w 0x18a40ef8d1f009a 0x2bc2117c335152e 0x1f2447546038782 0x13bc0c38c128dcb))))) (q (q (q (q (w 0x1ab400786c71a5e 0xd642384187866a 0x22ea1acc4d913a2 0x149a238cca313a2) (w 0x148c42744ef8c42 0x14440f645278b4e 0x8fc33085fb108e 0x1f6400186390c6a)) (q (w 0xa7414a870d0ebe 0x20044018575026e 0xc0c5f98c3915ca 0x2b4c4b88a0f0a62) (w 0xb6c1d18225103a 0xfc13d85a70d4a 0x2452001c08f0a4e 0x197c0aa41ed9746))) (q (q (w 0x24545698ccd065a 0x201c3348a810dae 0x19e41818bf31416 0xfc1b9861b00be) (w 0x556047827b0a4e 0xa5646085a9117d 0xbfa001c00302a9 0x13408d87d10d3a)) (q (w 0x7f451284311aca 0x46e311832d13ea 0x55605580b30c2d 0x674056858307f9) (w 0x55448682731156 0x124412581b90b5e 0x17b448a848f091a 0x188c330866d0c6a)))) (q (q (q (w 0x200c3ec8383011e 0x21dc04488070dae 0x2074154830512ce 0x20043a985a70236) (w 0xc13d81071262 0x24428f40ad909e 0x9240e987290902 0x181468584a500c6)) (q (w 0x12443a585fd0c0e 0x72c13d848f0ae2 0x244240872884e7 0x17f412582ef03a6) (w 0x18d431c826f0bf6 0xaa44b380ad04e6 0x1f64182808910ee 0x200440187530ebe))) (q (q (w 0x9ec08383831262 0x20740478623040e 0x169c001884f0236 0x181c23e82ca8007) (w 0x77c31189830982 0x26e2001c0030123 0xfc1ef8a1102a2 0x2b61b683731b6a)) (q (w 0x9920a8c1530769 0x200a125c43d0ac2 0xa7404786811476 0x9ec001829504e7) (w 0x34433283be85b7 0x207431a83ff0cda 0xe1405687d7061a 0x23c4fe8a8d0fbe))))))))) (q (q (q (q (q (q (q (q (w 0x16e42de829d109e 0xc14a827b062e 0xbbe41d86c90da2 0x16441778ba5020d) (w 0x36742c285710b1e 0xa5413d82db1136 0xbbe047875f0006 0x1b1223ec74508fd)) (q (w 0x189c12544c1960e 0x12cc3b087350982 0xffc33681eb075a 0xe14056830d103a) (w 0x12c36883170d06 0xa54427829d0d92 0xbbc400827b0006 0x16f444d85910b1e))) (q (q (w 0x161441d8d9d0b72 0x24c4083400385b6 0xc177880104f6 0xf6432786728007) (w 0x213c35686a50d42 0x23b214ac0030b4e 0x1b8435442db8c36 0x12ce2a5841085df)) (q (w 0x13065178bd71461 0x2fe2288c2831af9 0x1ac45df451f8ada 0x149c23b82128a4f) (w 0x272405d42138c4e 0xd1223bc3290bfe 0x35240ff81c903e6 0x26ac2e385cb0022)))) (q (q (q (w 0x18fc70382fe8393 0x1e9431f840e83e7 0x15844bd42ff959a 0xfc61f8876e881f) (w 0x149e084827708fd 0x152e3d2874f15c5 0x19ac54186f911bd 0x23222b8c00f00be)) (q (w 0x15d60db861b131a 0x42e17689c30215 0x13e22c1c61b08d9 0x13cc44d894d13be) (w 0xb2c1c388d28b8f 0x13cc48d8bcf11fa 0x13cc38e85c68b97 0x2e642c187b68b8f))) (q (q (w 0x160c38b88e28b07 0x23042b78915052a 0x172c2e382db11fa 0x13cc38e8907115a) (w 0x33fc03e899a85b7 0x19da2c1c61b0652 0x1a122e5c6b500fa 0x172c2e3889b015a)) (q (w 0x160c47e846d1006 0x1c7445682070c36 0x23022e5c90709e6 0x238a130c5cb04c2) (w 0x33fc47682950632 0xc663568627162a 0x202241c3410905 0x4f431f8acd0886))))) (q (q (q (q (w 0x254456c891507f2 0x20630d858b09e6 0x264c01f45cb8b8e 0x11bc1b6838f0caa) (w 0x110c0218c7f0436 0x2b1c46081cb061e 0x984117860711c6 0x22c2b780a30856)) (q (w 0x266c30d8b9509ea 0x1e5c04088ad0e3a 0x2fbc40087a90d86 0x241c27985cb066a) (w 0xe142d540818b16 0x200c4718bdb0d0a 0x11b419187ab0ec2 0x162c41d8a0f0c36))) (q (q (w 0x22b438e82cb1182 0x1ad447e890709e6 0x2b4a10dc68d0102 0x20435a821b146a) (w 0xcbc507421b8d1a 0x33ac46085df11c6 0x162c34686b511fa 0x8be10d88d30102)) (q (w 0x234c1178bb31159 0x13cc04088fd0436 0x171c36982da8103 0x86e040891d009a) (w 0x162c16582731181 0x2b7c044422f91fa 0x14c427a88e30856 0x98630d8d31186e)))) (q (q (q (w 0x13cc56c82df09e9 0x162c13081750c36 0x20043a987a90436 0x23f411788d300d6) (w 0x2892117c081123a 0x17a130c6970ade 0x132444740818102 0xca46c78bdd142a)) (q (w 0x202139cc130d5a 0x20610d822f0906 0x2e6210dcb5711f9 0x8be4568295164a) (w 0xff40b483570271 0xa7418b829704a6 0x72c460871500aa 0xb4c63c87850f12))) (q (q (w 0x28c04981410866 0x15dc2bc841b0926 0x1c4c36b84f51ade 0x200c3fd88070f52) (w 0x23f40568b971002 0x117441d88ed1136 0x1d042988cd3115a 0xc8c54b82950c4e)) (q (w 0xad202ac4f30102 0x13cc02a80bb0bfe 0x93202ac0810c4e 0xce41c986b51556) (w 0x13cc05d8d8303be 0x242056c0810c4e 0x2b4040862711da 0x28c41178914815b)))))) (q (q (q (q (q (w 0x238c44d80ad0096 0x2042798cd300aa 0xc645b488fc80ab 0x1544698081129a) (w 0x16ca056c4f31136 0xeb41d78b7f03a2 0x258414a80b30d9a 0x23f44ee8b690706)) (q (w 0xc1c056856d0906 0x234c040883b0552 0x2304279889b00aa 0x23f46258b6e815b) (w 0x147c67f8037129a 0x234c040862709e6 0x2b4471416980aa 0x346c47140ad82d2))) (q (q (w 0x25341c38b690a62 0x2f3c66888fd115a 0x204279889b015a 0x1ad2056c05511a6) (w 0x2ec0b4c3db0bfe 0x74604084f3015a 0xa542a584ff1731 0x84c2cc85310f4e)) (q (w 0xaa4184801311fa 0x22b44a681d111c6 0x234c05680bb19a2 0x13cc040862700aa) (w 0xe2413b819480ab 0x34543e5880f14f2 0x20a418484c7106e 0x13e2040c2a90b2a)))) (q (q (q (w 0x165404088ab0b62 0x191c28c85e48103 0x27a454582770f92 0x2cc455803119ee) (w 0xc62ca80810162 0x22844708cf70dc9 0x2e62018c5950062 0x23444638cf70f66)) (q (w 0x10ec1264081913e 0x202056c3930fd6 0xfb422e80ad0062 0x14c42aa82951502) (w 0x15402f8213067e 0x22aa018ccd10c5a 0x34a469387fb1726 0xa5415e8c8112b6))) (q (q (w 0xc435a8b1519ea 0x334402f80550b2a 0xc427980ba8063 0x6562ca89de8063) (w 0x16543358d8b11b9 0x15402f85ad0062 0x16b451388dc83a3 0x50409c422f80be)) (q (w 0x14fc219424d8126 0x13f427c841b0926 0x271c11787f5049a 0x5bc1ff847f0f0a) (w 0x12d438986cf0af2 0x1c446f087fb100a 0x9dc34886950b2a 0x6540e8805f0b5a))))) (q (q (q (q (w 0x16541fc80550062 0x160c47a403180aa 0x1f601886ff00fa 0x16543348d8b1209) (w 0x17c4f881d180be 0x13cc05d829500aa 0x1542ca83f900fa 0x8bc311810e845f)) (q (w 0x9b4307410f8062 0x38408b845504aa 0xa401f8c1b083e 0x80433e856f03a2) (w 0xa540b4832905f2 0x17c03e810f0b2a 0x2ec01884f300aa 0x8be01884f302d2))) (q (q (w 0x19dc51e80bb0add 0x1f40b4822f0d6a 0x8be30d84f30062 0x285401f81d10051) (w 0xbd417b86790d6a 0x8bc05d861b1a6a 0xc402a84f302d2 0xa6087807d052a)) (q (w 0x15e40b784b50789 0x1a5434882770aee 0x12b2018c9810e26 0xa44482407d8a66) (w 0xa4444f410f9156 0x13e40518db5119a 0x232a087c10f0a66 0x150451684f902b6)))) (q (q (q (w 0xa4447b410f821e 0x43c5d78383114a 0xa5402a8595144e 0x8ec2f6410f86da) (w 0x1c541ff824d0c8a 0x59421980090f0a 0x126451380930836 0x13d42bb857908d2)) (q (w 0x1c4c36786ef09f2 0x20043fd88050f52 0x24e2ca8b971486 0x56e2ca8cf1172d) (w 0x10c4590416980aa 0x145c45384430c42 0x13d421582dd10f6 0x188467041d18f52))) (q (q (w 0x8be19489630ade 0x744330810f0125 0x13342f288010f52 0x312c14a8d9b0bc2) (w 0x1542ca88050d9e 0x34e42798029045e 0xa5402a85951b36 0x13cc014822f1896)) (q (w 0x165434088050d9e 0x11646f7410f80aa 0x8be19180ee83a3 0x8ee112864f03a1) (w 0x30c41128a7d1bdd 0x74435442558c9e 0xa408781d184aa 0x9b629685d084ab))))))) (q (q (q (q (q (q (w 0x43e014810f04aa 0x27a12ac6a90051 0x49426584f108aa 0x17840518191099a) (w 0x2b643f884f90bca 0x89419784f309de 0x262414a859507ce 0x1224087802900aa)) (q (w 0x1ea438986cf0aee 0x1a0440087fb100a 0xa5402a85950236 0xf5408789f51312) (w 0xcbc507802904aa 0x89420f409f821e 0xcbc014809f0c9e 0x183461a409f821e))) (q (q (w 0xcbc34d8e05147a 0x131456642559312 0x27c12a832f083e 0x283a12ac10f0052) (w 0xcbc04f82550d3e 0x175204fc029021e 0x43e0c683e915fe 0xa40878ded149d)) (q (w 0x125c688410f813e 0x2c44279810f031b 0xa54513410f8052 0x19dc645855917ee) (w 0x1b3c36b861b00a2 0x16543408805100e 0x2c44675810f0a46 0x63402a8029013e)))) (q (q (q (w 0x14601484f31622 0xa1c6e5882d09e1 0x13cc04f869d1856 0x1a74308802900a2) (w 0x43e30d802900a2 0x5a20c6c66d17d5 0x23ec48288d10706 0x5a614a80290d5a)) (q (w 0x33dc3d987c90109 0x183c221809102d2 0x186c0878d1f15b2 0x27c02a859509e6) (w 0xa4028869d0d5a 0x29942788c2a810b 0x1a740428b5f19a2 0x27c01484f300a2))) (q (q (w 0x104412f8b0a80a3 0x6045278341082a 0x33ac6f586a51c0a 0x14404f80290d46) (w 0x338c1028db0810b 0x27c27983990676 0x364a087c0290ca2 0x34840738127043a)) (q (w 0x214279810f0ab2 0x194432780110fe2 0x2db41f9410f8052 0x72c3df836b007e) (w 0x14bc18180f7011e 0x13cc2ac8d2101b6 0x60602a80510b2a 0x60414a8ad91681))))) (q (q (q (q (w 0x43c0c8817d02f6 0x193c328869b0022 0x1ab402a859509e6 0x3da087c029010a) (w 0xbbc56689e31b96 0x3de04f802909e6 0x3dc69081d901b5 0x36e02884f3021e)) (q (w 0x1fec6ba87130839 0x19b44ad82a9140e 0x289c46e88f7119a 0x5a467b87b30f92) (w 0x347c14a8ad90122 0x27c2ca84f301b6 0xa404286ad00aa 0x6cc30840858c36))) (q (q (w 0x4c46c940db85de 0x43e27984f081ef 0x290c2bc819101ed 0x15343fd85330e26) (w 0x37c01f8c8b18e2 0x43c01e844d0276 0x36c32786510022 0x334c028859509e6)) (q (w 0x1540148621013e 0x1460428b11052a 0x142041c6ad0105 0xa4042808319a2) (w 0x14401a89dc80a3 0x214669856d0106 0x114c24e40518052 0x23da041c6210aaa)))) (q (q (q (w 0x1b4c13a40859b7a 0x20c04780551b7a 0xa404f80510096 0x2c3c26c8b1681b7) (w 0xc0c0ec82a50c7e 0x20c69188ed141e 0x14402a809f0096 0x1ab46f6803f09e6)) (q (w 0x20e30d802901b6 0xcc04184f31481 0xca041c0830c46 0x1f433340338c46) (w 0xaa43d482dd0d9e 0x22ac40088050cda 0x2041c3895b1142 0x16545e780911902))) (q (q (w 0xa5404f802900aa 0x14427980831896 0x24c330807c81b7 0x7b43d482dd0d9e) (w 0x256c1c18801100a 0x1542ca807b1902 0x20c6258295013e 0x1ee06d805109e6)) (q (w 0x1ecc3e4807d1971 0xaa44558cf70cda 0x13cc2ca8cb3175e 0x278401f40938102) (w 0x2e5c52c813106da 0x1ea438988010af2 0x165404080930f4a 0x14414a809f00aa)))))) (q (q (q (q (q (w 0x1ee041807b0052 0x366c516818d1141 0x110c16e86cf1a6e 0x1a0401e8801100a) (w 0x312c2ca860703b6 0x65427a403d89e6 0x1542ca803d0856 0x20c6258295013e)) (q (w 0x23b406d805109e6 0xa6014861b00f6 0x200453c838d02b1 0x1463658432807b) (w 0x15625584b51989 0x2ea03dc0ed06d1 0x159c00780819396 0x23ec3d888da8107))) (q (q (w 0x200468788e08127 0x2c4049806b16d2 0xec442e40938b16 0x24c45588a51142) (w 0x231c29b86128127 0x24c46588d1113e 0x346c04080350127 0x2ec668805f0426)) (q (w 0xa4007856709e6 0x26b406385748103 0x186c464409f8c36 0x1d9435f88aa81b7) (w 0x3f4230880d0756 0x3c02f84f3069e 0x35a06fc0810052 0x1bec35d8b2b0766)))) (q (q (q (w 0x22ac4538cc310ba 0x241206bc58b09e6 0x2c45ea84f90a86 0xb744c0810901ae) (w 0x1ac40087fb0f52 0xc43d2406b8b16 0x229447d85bb17aa 0x3c02f80df00d6)) (q (w 0xc62c580810052 0x385445583831afd 0x17c01886630cd2 0xc62c58029001e) (w 0x1bdc27c844305fd 0x4e2035c5bb0cd2 0xfbc2938579138e 0x16ec33489810e26))) (q (q (w 0x26c403580a70f06 0x19a42dd85c5015e 0x234444f85430086 0xc446688b31196) (w 0xa4007805f0ba6 0xb5c6ac858b0102 0x5d401480c719ba 0x186c04080290bb2)) (q (w 0x6dc6a580928063 0x36c014800f00be 0x5d4018808109e6 0xc604080290bb2) (w 0x162c1fc808f07d5 0xa40078a8100be 0x26144d7818480d7 0x2eb435d40938062))))) (q (q (q (q (w 0x16ec1fc87b30d2a 0x3c02f858b0126 0xc8c4cd85310052 0x8c445f40af8062) (w 0x31e47d88171156 0x3c02f8669015d 0x24c39d80c70052 0x2eec50b85310396)) (q (w 0x3c2ec861b1336 0xc8c04082cb0052 0xc40148e090062 0x13cc6228def00d6) (w 0x13ec01880810c36 0x1632014c0310052 0x16242bb403181fa 0xc24437406b891a))) (q (q (w 0x22bc479891111aa 0x6b4105408191ca 0x402840938aa6 0x17f411e4001800e) (w 0x4dc248848f0cce 0x1c4c2bc8577026a 0x1e40087fb12fa 0x22d414e89c511b9)) (q (w 0x168c285405191b6 0x1d4c4a980510eee 0x161434288011006 0x236c1c1830311c6) (w 0xd0c19d88c70682 0x2a045288bb880a3 0x36e4473854911c2 0xd0446d856500a2)))) (q (q (q (w 0x36e4036833b118e 0x237a028c56500a2 0x15944b8406d8052 0x14433e40af80da) (w 0x1b2028c06d0aca 0x2bc028867116e2 0x2be4eb864c80a3 0x139c311802911be)) (q (w 0x26d2063c02911be 0x92c46e85450b0a 0x228401488df0c36 0x14446d804b116a) (w 0xd1206bc8e3018e 0x14406389c90bde 0x37e01488df0aba 0x236c3ed846d1021))) (q (q (w 0x3c47380c7116a 0x14445088e10a7a 0x37e06f88dd0c36 0x1440a78aef11b9) (w 0x237c47388e311c2 0x161435c40ed8052 0x1ab4047835511ba 0x238c29d881d00da)) (q (w 0x3b402888a111c2 0x1bc06f405181ae 0x14401488df0aba 0xa427388de80a3) (w 0x1b6472805180a2 0x3102033c067078d 0x19a4066406f8316 0x276206bc8bf1166)))))))) (q (q (q (q (w 0x2daa06fc1d70c3e 0x10f412c40ed8662 0x187453381ee81ef 0xaa449582c28213) (w 0x239448d88d50e22 0x37fc2cf410f8c76 0x206c243811f021e 0x1b6c685844f0056)) (q (w 0x35b40f181cb00a6 0x28c30e843d0c0e 0xd4c08f859e829f 0x342c22780870056) (w 0x139c05e80530ca6 0x3dc0f18a6514f6 0x10f46b6861d0c0e 0x53c043c50513ae))) (q (q (w 0x141427384e9017a 0x47e4eb861d01ee 0x21e08f800f010d 0x12c0908b5b021d) (w 0x3dc0e5808704ca 0x275c30e843d0c0e 0xaa043c5050146 0x14c07b80bd1a16)) (q (w 0x8946a2402b8c3a 0x29ec043802b0222 0x181c07b81e314ca 0x275c21e8d6d0c3a) (w 0x21e674850c8057 0x35b430e80530ac6 0x992087c02b087a 0x23ca088c43d0c3a)))) (q (q (q (w 0x310c42188d516da 0xd341e8830101e6 0x12c08885610ab6 0x139c05e81cb021e) (w 0x3dc0f18a7b0f7e 0x275c21e8d6d0c0e 0x42608483030c3a 0x203c16e8517122d)) (q (w 0x139c3b3891f0d22 0x210c12888d4821f 0x32841e688f28223 0xdb442188d516da) (w 0x43c03689570222 0x156c298863f0886 0x139c2b08c470c76 0x299430a87bf0396))) (q (w 0x187430380f703c6 0x4244eb843d1ada 0x1874029802b010e 0x202015c43d1ada) (w 0x225c5c180291896 0x3c646808080a7 0xf641f183a300a6 0xa7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2804229396313126699027),(1,1121519466880434271),(2,15570165799),(3,7727890241253709013370544023027716),(4,22972247214609228948979716),(5,118210252169385),(6,16711942255),(7,17114800353),(8,13825851550),(9,35737819324436),(10,103669742715787666444828694),(11,89620802142363),(12,107212988186779),(14,959336547537829947),(15,188421),(16,9372062984418702458998),(20,2039893),(21,1745097),(22,25502064717),(23,188186231035255650212670308356),(24,571992890763812905),(25,136903627710633),(26,14430052521),(27,140202162593975),(28,12886352043),(29,873798943896756375),(30,314313468941246701739440330853406818847135829195948036),(31,16711630906),(32,954869236425367636),(34,145138219417609),(35,145140367032329),(37,11275534473),(38,13423018121),(39,963883583378350274),(40,16711598134),(41,631414105389173097708716810392),(42,6174662731),(43,15906611389),(44,70125630574459423806398600),(45,968374537346662553),(47,17047691390),(49,13691617436),(51,38084041293694983679098910),(52,1148520721666203814),(53,190221820534861),(54,1490998),(55,8302025743848535482519),(56,139653547409574),(57,927847638929727662),(61,7047503015702741409948),(62,58492969240455640957681946545900675157),(63,74956278805445373977673746),(64,74961223073363860011548760),(65,1121520016502104245),(66,900825485973135424),(68,1387144423049437220),(69,954864288220340376),(70,846808417599887796309731237958),(71,2039919),(72,136902084042921),(73,9408852908468738728089),(74,15237235799160585879571),(75,106663500767381),(76,116558635663509),(77,13020446869),(78,106663500800151),(79,1121520015696732340),(80,13020446875),(82,636377956169578832653504659515),(86,905329640323063977),(87,127557711863977),(90,1531277205459083332),(91,1116998264529788969),(92,959373384130699413),(93,1144051208778490024),(94,1745058),(95,55617340025842873998188680),(96,117110337872025),(97,15839338692),(98,114912791199944),(99,136901412855862),(100,1076490068884504739),(102,756674564305936437),(103,1072084486987926497087228993561),(107,7896017203848114823208),(108,10256777031044749778965),(109,75263528432347298194161832),(110,2629692),(111,101166412488840),(112,873798943896707223),(113,35893517129199707563795977033854673032),(117,995399983871516829),(118,127556302315689),(119,140202162454711),(120,1117009267968376921),(121,963859941059395735),(122,60755311598650549368700949),(126,27984879669),(127,93696437024585678647124006),(128,224855362748446),(129,1148524020133961894),(130,118210453495977),(131,1008923976355536948),(133,19607897943394122334557262227976650760),(140,9372067508911399936181),(141,77682892871235882238533801),(145,923348437617025173),(148,41210449345230768672788138308089856148),(149,77379997207428838781845688),(157,873802793865199775),(158,210015244632151),(159,123710025162926),(162,11806208975238511067165),(164,841895944026637555944877654045),(165,963886877013434452),(168,12684845207),(170,210472778704296257388619669508),(171,101167217778845),(173,436900846606295100),(174,107764489035949),(179,93696104703966975552135199),(182,130857454723273),(185,15348127970173423124560),(187,1765463286167887918),(188,103668599044677244106981401),(195,1148554807130677429),(204,255943100278764930461218867810893535906276386671919108),(207,10625612834976808796184),(208,10625756950164884652056),(209,10625756967207516225564),(210,116561118208064),(212,77379554490089513524912281),(213,5192853989890187437569917161111711),(215,864795043109781656),(216,123156108107928),(219,136904298733737),(222,6491133663880066565162089870409767),(224,128451984121095870547787811),(225,572017630178107445),(228,41376927444973976957593313775688376472),(232,140202632470711),(233,1315075283132653602),(234,1315079681447600162),(238,8560194579840816717977),(248,6003786378253976903974113354432520),(249,591792769544069535412492370007),(250,3394466652730455113748),(252,1121499123834806441),(253,15973343401),(260,75262494874168041679503380),(262,1121520016569147575),(263,1117010361305341977),(264,110513268105385),(267,11879669928),(268,136351925583923),(269,945853896944050695591487586363),(272,210563859226665),(273,136903694655657),(274,140201558532279),(277,70124781916130796891324552),(278,9372067502313390473384),(279,1148554808607039669),(284,1039898046150960540429633077252),(285,140202162512055),(294,1270046982769172501),(297,15680002705022060412964),(299,95668988584098),(301,130303806234786),(302,3578961118364252438553),(304,616561847232338109427025780888),(305,7896035226495579611288),(310,140202699579575),(311,23642184671269),(313,1148554807130677431),(316,188186230407953749620159610884),(317,1008923977160843328),(318,77380661308229890365259929),(319,9187437915495692828825),(320,77077323035183107922206873),(328,136902688039065),(330,136904231796831),(331,11806208975238511042601),(333,1441187619047669805),(335,188186230592479744849797677060),(339,77380661308228241097810078),(343,11363577186163292930067),(354,7969898772232433639577),(358,14430052548),(364,67103352950438944593789081),(366,3449175),(368,136903493230745),(369,16710901833),(370,140754602877135),(371,68010047306137218521006233),(372,93694149362605961423142934),(390,1747438439814627332),(392,1769956437951479812),(397,4685864840329091686425),(402,1783467236833591300),(411,1823999633479925764),(421,136904298799297),(428,4058720593763367419912),(442,11363460092572981370921),(445,25501851693),(447,11363487112521276825641),(454,25501802541),(456,112163139592379),(458,112162871140533),(459,869297544702107805),(461,190221216464922),(463,112712626946228),(474,10470252695),(475,1765453939111059511),(476,767592946740338265856019980313),(478,1805985234970443780),(479,93696104703966975552249878),(482,23576414949485369715179550),(488,113262651236535),(489,220457316237342),(493,140754199961769),(494,1076469725167837367),(496,140201558532283),(498,136903493329065),(501,115460311844451826409586798),(504,38386973832960382882734102),(511,213860246470686),(515,8707908155565625852067),(516,9187437917694850408601),(517,855787295844130979),(519,1121513418694000809),(523,77379554359467530467483801),(524,60449870000402664584978457),(527,927845989192491161),(530,968374536541331609),(537,1459208065542299714),(538,6653432561742672270328814633025540),(544,75264192528645301114159256),(546,76774685706825446581829716),(548,1468216364308684866),(549,12986944725439595683871),(555,106115422937269),(557,136351724134440),(559,12544200348022893781063),(561,8523620425),(564,1585320401323098191),(565,77379554490085664697450649),(568,13577704463740095545441),(569,954878033323925698),(571,1144051208040226999),(574,164382223220766),(575,215509513912350),(576,1751936541212688388),(578,140204444229815),(589,15680146837804470059076),(591,15571083455),(595,1153061708313141441),(599,1787965338231652356),(601,633883637795502614265554337952),(603,12618104419557713764374),(604,117658147291287),(606,126941269766614630185648198),(607,11806208975238779445273),(608,9187523506980639023285),(617,12986944728738331992137),(621,12396644407632502292552),(625,123159329751244),(626,1441187618846335017),(629,68008866511834724789567636),(630,9372067508909856170153),(632,14363033763),(635,1769950939722170372),(637,136904298733749),(639,3383639),(640,1531272257522475081),(643,9187442436137884754072),(644,1805979736741134340),(648,100067035119783),(649,29319439705384472562335748),(650,141302278127743),(652,23576414872910430543773720),(656,213863535337502),(660,25501802525),(661,130857454723267),(675,140202833731774),(679,22972025808632253532823556),(696,9187491975184700596308),(697,1044949476249723016),(705,1121514517668749480),(715,12544222867670566346781),(717,208912913965085),(720,3791258727931803409767831288537326649623068676),(725,102761830942522974809563140),(729,2767218800830561091588),(737,1720444884563451983),(744,140202699579566),(745,864790095777169465),(747,109410516982416727385194500),(753,23576857594774246886965252),(759,9187491977385066700981),(767,12953510057),(769,1720444884563189807),(773,4685869359322351722521),(797,1116992775226982457),(805,136354475982943),(806,1044952775589953705),(814,127557644648631),(819,231455117295666),(823,118211728703657),(826,29621892593281207156228121),(831,7139938079275577347043328464191574),(837,1148549312189816990),(839,227807566732758231721431154708),(844,14093884489945752018975),(853,1121520016703422617),(862,77076917053675704140742808),(863,210015244443710),(864,117110270763161),(865,3449129),(867,1148524020402397338),(868,136903493329049),(869,1463711663290286084),(870,3394471156330082484260),(871,3514721),(874,129757943079093),(875,3547457),(876,103366625961301252495564825),(877,1148535565744201894),(879,3350793),(880,123160269340847),(881,846815065547873268534287695927),(883,7010605020107270037666),(884,4685765762786557075494),(885,199569280090162),(888,2793783),(889,3514711),(892,1121520016703365303),(894,136903694672025),(895,16711606441),(896,3186967),(897,1148521271623344298),(902,3449113),(904,3113057),(905,3383643),(906,3186971),(907,136903694672053),(908,11806208975238712434729),(910,1008922878186553433),(915,3416411),(917,3219749),(919,1148548761762881719),(923,3394493677627224031264),(926,209464884740146),(928,1121523865061089461),(929,12618104419557713371161),(932,229256094040114),(937,3449141),(939,129757942816937),(940,3252549),(943,3449143),(947,139653010858079),(948,1153058409375342775),(949,572017631654584361),(951,11437553315291949621270),(952,270246767524986900),(953,1121520016837247113),(958,77077286105664513008689306),(960,127557778874551),(963,7382630460),(971,3449161),(972,855786745215860890),(976,414365254538403882),(980,3449173),(983,64684615709847265741373499),(993,1044942877770449063),(994,11806208974139200823337),(999,15348263091357591543867),(1000,136905171067049),(1002,9371990942219572412610),(1004,3481963),(1005,25636626519),(1013,13154820265),(1014,75264377041128631016267941),(1016,13423149193),(1017,849262533471435200785973297177),(1018,1720444882952609847),(1019,115459500142646349741670459),(1020,1144019870952112191),(1022,3416161),(1023,12617996332615961337881),(1028,69826907979868),(1029,7822284278442500808763),(1036,127556637810851),(1039,131403384914083),(1041,1121513417418907801),(1042,1121514517802959016),(1049,3121495),(1057,16644833373),(1059,6288076871689490927918813700087846),(1065,69825498521625),(1072,58337681405931763935813792),(1077,572011034584793138),(1091,130307161989326),(1099,864791196094103609),(1101,15034122333),(1105,1121520016569147573),(1132,3691844252221506959610827910840370),(1140,233651590144041),(1142,1148554809747972277),(1168,1117015867253227609),(1169,127556503642281),(1170,13289054377),(1176,25501900853),(1177,1873567271356948535),(1179,3383607),(1188,64877763461170),(1189,1148548761293119647),(1192,1121523864994062489),(1193,3481969),(1196,1044951675205861540),(1199,1387141124581662756),(1200,414366904007172137),(1202,75263528355776758612803736),(1204,1121523864859844761),(1207,9482495753080947548314),(1208,17181909208),(1212,8560158545546440941704),(1214,3383611),(1215,60477502095401),(1216,3383679),(1218,3416405),(1220,136903627563161),(1226,140754200043689),(1228,2393462999139871951393564320251912),(1229,16711876792),(1233,3416373),(1235,572011035054530615),(1236,102266796671027),(1237,1121523864994226360),(1239,3416445),(1243,208913383825467),(1246,11806208971939237896224),(1250,202316649668656),(1252,136903493492920),(1266,93694961032856553415655449),(1268,1720444884026662999),(1269,130855172759715),(1272,210015244697694),(1276,9187523484438033145992),(1277,106115422920873),(1278,202317522018345),(1279,12617996333166656675865),(1280,1121519466813399176),(1281,68010047216050380687458452),(1282,10920765256400910991368),(1283,50583441154116),(1287,17181909176),(1288,1148521271623344282),(1289,130857454461097),(1290,869297544769233046),(1292,8302003213204337139848),(1294,28186517564),(1297,136903694680233),(1298,136903694672041),(1299,12986944728738600493129),(1305,572017632124567607),(1307,614082641869839596455638401188),(1313,3579091739248066789408),(1315,76775939662074748009676860),(1318,25703596112),(1321,1148541614937350327),(1322,58337681405927365620785305),(1326,77077323035183657678020761),(1327,3547447),(1329,202315508752425),(1330,15973556390),(1331,14295687335),(1332,1657394487229800489),(1334,963877533245440151),(1336,1157531219791372454),(1342,104465886896278),(1345,1144031967324332116),(1347,104465954169001),(1349,1720444883153903647),(1350,7382466608),(1351,8560262138234951721096),(1353,140754199969961),(1354,106115624263849),(1355,136903627710648),(1359,1121520016770474165),(1360,574472188275695565923736166553),(1361,7896161310237211942935),(1362,12987232960764019671120),(1364,1076482920917876903),(1366,65289410679062857581273236),(1367,65289410719595254227607702),(1368,136904298913985),(1369,96717644530288698296016921),(1370,1153058408100274329),(1371,11806353092076122742809),(1378,15973671113),(1380,117110873964608),(1383,1044952774717489318),(1384,1873567271894237278),(1386,1585320401323089993),(1387,572017631721873430),(1388,1008923978503880793),(1397,1153058409375523029),(1399,69825498636361),(1401,2891868),(1402,12544222869869589602329),(1403,209463274078234),(1405,140203706007647),(1409,210015244214327),(1414,231455117041714),(1418,140754200223945),(1422,202317522116681),(1427,869298094726373530),(1428,1121520016569147545),(1429,12544200349672429494291),(1430,21542477883),(1431,69826371133495),(1436,1121515618521759768),(1438,117109263351848),(1439,29319919527920163071893536),(1444,968378385771700377),(1445,572022028023324725),(1447,136351589793881),(1448,11806208975238779568175),(1454,1891547581583384617),(1456,29319919527920164481228853),(1457,3579091737048506654773),(1458,11437373174605322559519),(1459,202317521854505),(1460,414366903537410068),(1461,127555698335913),(1462,414363605069635620),(1469,140754602672223),(1471,6308986954),(1472,16644735069),(1473,554661217752677415904747175992),(1474,21542477877),(1478,1711421190419472437),(1480,13577299087540454170665),(1482,186922882998292),(1483,25502064700),(1486,292768064666533936),(1487,4340960599793416821997590314385478),(1488,7416478432872851873945),(1490,60477502038057),(1491,968380035307593881),(1492,12618104424505583263766),(1493,1153061708312830135),(1498,1044951675205861413),(1499,9408884423219159163049),(1504,106115422937257),(1508,918837140670292132),(1509,12987079838376353505357),(1510,93696104744503220824875046),(1511,140204444229801),(1512,140202833617055),(1513,136354474991701),(1516,869298094457921684),(1517,11437553318590417281059),(1518,869297544769233062),(1519,572022028224651305),(1520,534854781291855223646099546248),(1523,57430913249739798144680103),(1527,3113045),(1529,25501900859),(1530,5906276372),(1531,792342078518011601296166551612),(1535,103366241050772),(1536,11409891491),(1537,4543789647590090667758162960695384),(1538,1540284404713578521),(1540,130855374012574),(1542,3137621),(1546,1148554808472903833),(1548,28186255413),(1550,140203772854423),(1551,140200082071727),(1552,101167217795220),(1553,97318457376933),(1554,1071984268153381022),(1555,140202162446495),(1556,7600927854263769931926),(1558,13288939686),(1561,864791195288797241),(1563,140200014848153),(1565,15973294246),(1566,3578961116714783662105),(1569,102815747006615),(1571,136353804632183),(1572,1117015867253227588),(1573,1008923978503487577),(1576,869298094457921700),(1577,1117015867253129305),(1580,927844338582708382),(1581,136351656697975),(1583,139654621479031),(1584,1116998272919437369),(1585,1121520015226871961),(1587,11584848044704527540250),(1590,139654621216887),(1591,208923853799604),(1593,824258248618221716),(1594,1116998272785121390),(1597,76774611802784703456395348),(1601,1117015867118518361),(1602,1711491016186822752),(1604,1387207645035118597),(1605,105565599989821),(1606,1117010369560379481),(1607,792345705295389363892958953532),(1608,767587509710569431545368182843),(1609,104465954169007),(1611,69826907979824),(1612,1144050657680343103),(1614,67707225460839911818715208),(1615,1008922878185996369),(1616,136352328220733),(1618,572022031244820542),(1620,60477502087209),(1621,633900564011490943318269296792),(1623,1720444884563271727),(1626,11437373174605591011353),(1627,112162871017627),(1628,531478638609735730),(1629,1148554258247327935),(1630,495446540908191785),(1632,11806641322452274577456),(1634,7382728784),(1637,1715924790046793753),(1638,1153058409375260853),(1640,136902687924377),(1641,136902688022681),(1643,810731500172943415),(1645,4685864854622742945817),(1646,1121523865665069209),(1649,127555698335907),(1652,15906611372),(1663,1148554809747972279),(1667,16711590057),(1669,1941661),(1670,136902688120985),(1674,3394471156330082484244),(1675,233653603409961),(1676,130305014341812),(1678,7822284278447064383545),(1680,1121523864993964185),(1690,8560253130484732985510),(1692,193520556761161),(1694,136901949841577),(1700,15570690219),(1701,136904298537113),(1702,15571083471),(1704,792349332810826065919706038332),(1714,70124781916135745029218440),(1717,855784546662342809),(1724,15973408937),(1730,414366903805861929),(1735,1153061707239088311),(1736,314465182982266336189729808409),(1743,767590531287221683572158758999),(1746,10921215625711107514393),(1749,871612549930666696256900472909),(1752,127557711757478),(1753,29319919527919613718749209),(1758,7382769737),(1761,110513066680473),(1764,572005537026654230),(1765,819750800968704165),(1767,140202833617071),(1770,4523512196395614359763882800767112),(1772,1008922873287139412),(1773,1117009269243445337),(1774,1117010368755073113),(1775,12349513897),(1777,106394844080999690012393556),(1781,140754602877118),(1782,140754602877115),(1783,1761442),(1790,122608902586519),(1791,140202833862830),(1792,136903627448473),(1794,1076483471210889374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2477880 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a410f84750c0d 0x211c0364087824a 0x226c27a87a5126e 0x311c02b8b9f0be2) (w 0x11d416a8b4f0606 0x2dac683842b08e6 0x248c0ef87571b86 0x1134221802b0c3a)) (q (w 0x3344024808681ef 0xf8c04d80f700a6 0x11340c4817f07b2 0x7ec60481e503ee) (w 0xac0b68c3b0c1e 0x14e30e849f0746 0x145c1b782dd0471 0x2f4c32588d511fe))) (q (q (w 0x23cc41e89171222 0x21e10f8c2d0886 0x2f4c17586f109e9 0x79462388e51222) (w 0x181c2158475185a 0x49c2988569010e 0x1244d4861d024a 0xd46688c61188e)) (q (w 0x15a427140878056 0x10a42b98123058a 0x13c4043809b084e 0x12401a802b0c3a) (w 0x5fc0c4864f0746 0x14c34583e307b2 0x320c04040878c3a 0xac44b8b830052)))) (q (q (q (w 0x29c2fe84f68103 0x1b7c023810b1222 0x12dc224878d0f22 0x322421088af01a2) (w 0x1d8c4d187490de6 0x11e64688470eba 0x1bcc28e80d1115d 0x239442380470ec6)) (q (w 0x323462388971352 0x11ec23c85f6808f 0x11c0f28c2d0456 0x2040078349122e) (w 0xe8c103845d010e 0xf640bf869d0516 0x14c345803507c6 0x11e015861d093e))) (q (q (w 0xb541338d0b0739 0x1d5c27884370136 0xd4023892303be 0x14c34583d907c6) (w 0x1c92023c02b0c3a 0x37fc35b40538a12 0x21e1d7847e8103 0x2b204dc7f11431)) (q (w 0x193c00840a78662 0x1abc6e78bd1094e 0x3de0b381a2815b 0x107a039c3cb00e5) (w 0xaa40de4109864e 0xdaa085c3830dd2 0x54c00b410f82a2 0x47e1c482788223))))) (q (q (q (q (w 0x23ca090c05f123d 0x1ec1b14123807e 0x8c01282c680f7 0x49e3108780804b) (w 0x33742b3804d1ac9 0x4a63148a25065a 0x104094851507b5 0x34f2094c1f90052)) (q (w 0x4a6094812107be 0x17c0a5889b0889 0x111402f414f8052 0x2ec04f41518052) (w 0x20344d78931034a 0x54448682b70fb6 0x17c014814b029e 0xa7464b414f8252))) (q (q (w 0x53c4678457034a 0x17c0a588bd02a2 0x53e09480291506 0x243c0a8c8531205) (w 0x2e9c09380291152 0x17c01488f90df2 0x5444544153829e 0xa44878989024e)) (q (w 0x3694167415180be 0x233c1b686c30646 0x27f45d28a8d0fc2 0x1904355829d1152) (w 0x54411680291206 0x17c0a7815307da 0x53e0948029117a 0x254c5c881271205)))) (q (q (q (w 0x22f400687111006 0x9cc47c890f0252 0x1df2006c029001e 0x1fec38985790262) (w 0xa54014890f0e22 0xf7c44d800d001e 0x1972006c14f001e 0x34094c02b0c36)) (q (w 0x71c087840a801b 0x5460b083a0829f 0x17c20a9c55d0be1 0x12ba0acc4c90986) (w 0x15ec0dd81618846 0x2a8c6e441698cce 0x15442b58175921a 0x17c1d880290a62))) (q (q (w 0x10406d417d801e 0x14c43714041801a 0x203c54f8c6305ba 0x52c57789f1121e) (w 0x240c020818700be 0x34028890d0cda 0x52e41987108083 0xd2c454890f180a)) (q (w 0x144020890d1a1a 0x25442204041801a 0x118c487417f8c42 0xf3c3568dea8303) (w 0x2ac40c08902830b 0x1040c2805f02fe 0x27f445e4041801a 0x204446789530446)))))) (q (q (q (q (q (w 0x19ac04786930386 0x14402088f90762 0x23e402f817d001a 0x5f600680510082) (w 0x5f444d8dd91011 0x34028805f0cd6 0x36cc66888a882fb 0x22f4019890d0006)) (q (w 0x200c481895313fa 0x226c04787111b7a 0x1440be800f121e 0xa402088f9001a) (w 0xc31180ae8007 0xa020c00309ce 0x1ffc48a40af89ce 0xb74273817d852a))) (q (q (w 0x14448386590fc2 0xa74015827f115a 0x10400188fd1182 0xa0bfc08f001a) (w 0x1f7c23841818056 0x5fc0c0808f0ffa 0x1ff4568417f8082 0x4640be41818b5a)) (q (w 0x2724483880f05ba 0x4643b386908233 0x19ac0478181115a 0x5fc0c3833500be) (w 0x104001827f00a2 0x139c1f54119801a 0x19ac00188a3011e 0x14408c800f00be)))) (q (q (q (w 0x27f445f417f801a 0x23c02080af11f6 0x61600181191146 0x16ec0bf881112a6) (w 0x5fe08c800f00be 0xfec266819102a5 0x15742f741538cb6 0x1f520c3c0030232)) (q (w 0x186c05e8d4d0392 0x34020827f09d2 0xc08c88a3001e 0x227414e81528313) (w 0x19ac1d882f101a2 0xba0a9c00f00be 0x1a0c1248153105e 0x794303843f0c7a))) (q (q (w 0x13a436a8acf0fda 0x2bc0c2861b1336 0x15fc2c785910312 0x254c36b81871466) (w 0x204440a875f135e 0x5fc4f8880f101a 0x23c2ae82b7069e 0xc13f88a31866)) (q (w 0x3c02f866b0082 0x2be00680510232 0x2454068801502f9 0x1ea00ac8ad120e) (w 0x2f42038d0b1a32 0x36c4006851109d2 0x2bc020802b09ce 0x2f9a03dc61b0006))))) (q (q (q (q (w 0x19f403d83910802 0x1f0c21f85030cee 0x2f42738db103fe 0xac0578041001a) (w 0x902001c61b0006 0x71412b400d88fa 0x186c3a080508083 0x1b24452853d1b22)) (q (w 0xfc28785bb0f5e 0x17c56488b90006 0xac47b855d001e 0x144335801c80f7) (w 0xfc007805f003b 0x2be2ae87170006 0x17c0018bdf007d 0x174c59683f48233))) (q (q (w 0xc414e88d10d56 0x3c02f83ab0056 0xc01f807b06e6 0x2c0a057c0af167a) (w 0x1443e287791302 0xfc1b9800f00be 0x54e2ae87170006 0x186c3a0860b00a1)) (q (w 0x157445d889d0a7a 0x17c001803f0756 0xac0a986c9001e 0x35a0a9c0af00f6) (w 0x143c334815317be 0xc01f807b015e 0x227a03dc00f00be 0x20343af80fd13ca)))) (q (q (q (w 0x26a444b86bf101e 0x289417080510ff2 0x3c02f8003007e 0x1574111807b0aba) (w 0x289400e40af80f6 0x3c02f807b015e 0x762ae8003007e 0xa40078a830231)) (q (w 0xa400e88bd11f2 0xc5c14e8b9c80f7 0x1ec04186ab1152 0xdcc007805f0756) (w 0x22f4001803f11f2 0x233a03dc01d0052 0x23e445e807b0062 0x3c02f8029003a))) (q (q (w 0x4a018c003007e 0x4e189876f01f6 0x31c512877313f1 0xfd41fb828d0026) (w 0xdcc1d580f90626 0x3f43bd875d0c46 0xc01f800f00be 0x4c6a588a88027)) (q (w 0xc4014801d11f2 0x4c04888ce8027 0x4e014801d0062 0xfc07e86c911a5) (w 0x22b4014890f0006 0xb84487401d8026 0xc600988ad0052 0x230400184e5007d))))))) (q (q (q (q (q (q (w 0x1ec37e805080f7 0x1594018801d0ef6 0x22b447e8029121e 0x13b4469401d8026) (w 0xa5410d880d01fa 0xc01f805f0cd2 0x1f42018c013122a 0xcb4549811b0d36)) (q (w 0x26bc1118c8480f7 0x367c601875d0a62 0x7407c800300f6 0x4c14a8031122a) (w 0xa4273890e8063 0xc601880838026 0x4c048c029121d 0x367c13180bc815f))) (q (q (w 0xc28e87bb14be 0x2724483853d01f2 0x31e0098915003a 0x32c06882fd00a1) (w 0x110c30d861481af 0x245406b80af018e 0x34d2063c01d0026 0x14430d8acf12ca)) (q (w 0x7407c80c70cda 0x2bc4e489150062 0x299c6cf40c78026 0x7945028739126e) (w 0x27244838043018e 0xc5c07c8003122a 0x4c47e80311182 0x2bc27380af003a)))) (q (q (q (w 0x31e13681d0815f 0x197206bc0fd0ef5 0x12c30d80911402 0xc400e80f9068a) (w 0x2d72025c013015e 0xc8c0288d9f0ebe 0x2bc04189150096 0x7407c80311182)) (q (w 0x4c001803f11fa 0xac69c8c9c803b 0x2ea416e87cb0026 0xc62878507003a) (w 0xdcc2c280070d0d 0x10e430340078562 0x34400388a48097 0x16a4001803f00a2))) (q (q (w 0x141c018801f003a 0xac45340318a1e 0x74018853b0a72 0x20e20488228063) (w 0xc4336850700a1 0xc600180830a1e 0x1f1421083710331 0x5244d38bcb17b6)) (q (w 0x1b5c28b88a5113a 0x1ea43af82dd0d9e 0x7c55180d101aa 0xfc44078813102a) (w 0x1443fc87f70562 0xce419d83231896 0x143c001803f0606 0x19a4009801d0b52))))) (q (q (q (q (w 0x1ad4655401f80be 0x143c00984ed0176 0x324200fc031003e 0x334c00f8d5100f6) (w 0x1b3c36b8ad51206 0x200440288070ebe 0xa447c8373136e 0xfc28780311136)) (q (w 0x7e00e80130006 0xa400f802b1219 0xc600986210982 0xc01f880b1705) (w 0x21203dc0290026 0x1ea042c01d011e 0x2466908c3309ce 0x4c666822f0d69))) (q (q (w 0x202c68e825c815f 0xce44d588f91152 0xfc69080af0122 0x186c014801d0006) (w 0x2adc1f288be8123 0x151433f87d30dae 0xa5404183731156 0x244482890d11f6)) (q (w 0xc01f80290062 0x7e00f801d0026 0x67462582950bc9 0x2014367801d1152) (w 0xc01f88f9136e 0x3472018c0130052 0x229a03dc07b0052 0xfa048c5390a76)))) (q (q (q (w 0x233a057c00316c6 0x4a400f81198052 0xa4409480308237 0xc609480131136) (w 0x327c56c80af0235 0x24342d480310026 0xc600e81290052 0x23a43bf411b89ce)) (q (w 0x49c64788bd193e 0x23e41b789890dfe 0xc01f811b119e 0xc400f801d0026) (w 0x258445e40318052 0x740148585119e 0xc01f83a5003e 0xcc08dc03100a2))) (q (q (w 0x49e01488f88067 0x362019c4e70066 0x74c17487290e02 0x1f1414d81b904de) (w 0x2da436687a1032e 0x30f439b875d0ef6 0x26a400e80fd0b0a 0xc141b783a5003e)) (q (w 0xc01f803100a2 0xc4700807a81b3 0x20945da407b89ce 0xa408d88f88253) (w 0x1ec08d80848293 0x23ea019c4e70066 0x2fdc56a88d101b2 0x16143fe877b0f92)))))) (q (q (q (q (q (w 0x74001802b1916 0x5240198031003e 0x216170811880f7 0xc44d4801d11b2) (w 0xcc468807b0006 0xc01f83a5003e 0x335a06cc03100a2 0x14400f80d9010a)) (q (w 0x2872042c07b0062 0xc01f808506de 0x9400340d9803a 0x742d4836f0ea6) (w 0x21418280d90cda 0xc01f803100a2 0x22ac06b8ab2800f 0x2141b78051074a))) (q (q (w 0xcc001803f0062 0x2432012c007003a 0x1c012802905c2 0x232a003c07b0066) (w 0x4c13d801f015e 0x1c47d853909b2 0x49a009c01d0066 0x1c00988f7081e)) (q (w 0x1eca009c07b0686 0x14ec5d4802581fa 0x19b400988a501a2 0xcc00388cb11f6) (w 0x7400f803100a2 0x2ea2003c003007e 0x24445380d10296 0x4e01580510cda)))) (q (q (q (w 0x233200ecd0d000d 0x203407e801d0106 0x305402f83bb0d2a 0xfc028866d0026) (w 0x4e2d480070006 0x7607e880d13d1 0x305455a80830149 0x7e0038003007e)) (q (w 0xfc06685071199 0x7c009850f0006 0xc62428006803f 0x25e420181f31af1) (w 0x2a4c0fe8531009a 0xca451282e10c46 0x7a019c05f000e 0xc402f80330cd2))) (q (q (w 0x4c19489c90026 0x1d744f24013800e 0x23341dd830301fa 0x14433d88a71352) (w 0x2ca4451855d00be 0x241c007820d0d62 0xc01f80130056 0x139c4824013800e)) (q (w 0x1a009c02b0026 0xa40ba401f88ee 0xcfc5118a970a62 0xfc1dd80071a1a) (w 0x7c02880bb0006 0x27fa00fc01300be 0x243445488cf004a 0xc01f8029052a))))) (q (q (q (q (w 0x33fc47680511896 0x4c6868627162a 0x1c00f86ad001e 0x7c0148902803f) (w 0x1fcc4ff40138026 0x2344083889f0cda 0x23c6de8014803f 0x265469a81e5003e)) (q (w 0x1da402880031352 0x25c42988a0f0606 0x27c30d896915d6 0x56009845d000e) (w 0x2454047804306b1 0x543368b39117e 0x34d402887c30856 0x25c457587690a62))) (q (q (w 0x4c22e809f132a 0x1b6200ac0070c36 0x234c44f85390772 0x1d7c16e80fd11a2) (w 0xfc3fa880f101a 0x7e14a80130006 0x17c00f865d00a1 0x27c4b480150d5a)) (q (w 0x1c30d801308ba 0x12cc20a401589ce 0x186c09480da803f 0x233c45e830716da) (w 0xc4028889b0052 0x1c001803f179e 0x9600a801308ba 0x31ec335858300a1)))) (q (q (q (w 0x9402f80070006 0x822018c0150052 0x17ac184876f01f6 0x226c38e88a900a2) (w 0x1c0188e0104c2 0x117464f802500be 0x1d74155890f0026 0xa446780fd0f92)) (q (w 0xc6001803f002a 0x1f240188ad91bc5 0xfc01488cf01fa 0x54009845d0006) (w 0x15c40034025804a 0xc600a80250052 0x3c00381b718f5 0xc01280150052))) (q (q (w 0x13ec00340038062 0xb8c009400f8006 0x3e014800f121e 0xcd430d8ce30179) (w 0xe001800f000e 0xc48b820f13fd 0x1a8c04086a8800f 0x5c508400f8006)) (q (w 0x4e0ac815101d6 0x561b1811106d5 0x17446fe8e0513d5 0x60c4b740178316) (w 0x363c0018c1d0d6e 0x53c03480170e5e 0x11ec037401787be 0x13c114815108f2)))))))) (q (q (q (q (q (q (q (w 0x309c616861f0d7a 0xd3400d8c1d0c9e 0xc1ef814f00d2 0xe439781c50486) (w 0x9600b8dff14a6 0x45408e80130021 0x53c034802501ca 0x294c397824307be)) (q (w 0x2ffa009c0171bfe 0x1822012ca110132 0xe540ac84a319d2 0x139c2928025035e) (w 0x714121801101e6 0x5c6ff8a530e5e 0x53c03480130642 0x25fc47f402587be))) (q (q (w 0x60c1b2836d1186 0x18fc009831f004a 0x5c6ff872f14a6 0xc1ef814f00d2) (w 0x5662180148027 0xf7c00a82450025 0x91c02e83b48027 0xc63a40158f32)) (q (w 0x2e0457b8682802f 0xc84012c0031942 0x172435784e90972 0xa145d5872f0b4e) (w 0xf7c00a828300d2 0xa6009809d0262 0x1cbc014826d0dc1 0xf7c0098015050a)))) (q (q (q (w 0x1d453686da8053 0x1540b780668063 0x2e04012896116fe 0x13a446188d511fe) (w 0x1a3401880e10642 0x7ec001826905ae 0x169c1a786b70b92 0xd9453880690e5e)) (q (w 0xa145d582830052 0xc1ef8013002a 0x4c08783628027 0xb24373401387be) (w 0xbec53e8605002b 0xc040fe83df0026 0x3a012c3df0026 0x18341018bab080a))) (q (q (w 0xa61ef82fb0602 0x181a012c013004a 0x29f40fe8029002a 0x94133863d094a) (w 0xf7c00982fb0602 0x182421380a0802b 0x2844141825b0082 0xc0400a840b0e06)) (q (w 0x15da009c3df0026 0x56001864b1086 0x2352012c003115d 0xc48840298006) (w 0xce00189208063 0x242201cc003122d 0xc35b403f8006 0x13600186b28083))))) (q (q (q (q (w 0x23fa027c003068d 0xc41e40518006 0x17e001891a80ab 0x2da033c0031185) (w 0xc22d40698006 0x1ee0018c5280df 0x82040c003188d 0xc51b40218006)) (q (w 0x2160018c8c8107 0x317a047c00318dd 0xc62440918006 0x2760018c6c8133) (w 0x328204fc00318b5 0xc64c40a58006 0x2de0018cba815f 0x2d3a05dc0031905))) (q (q (w 0xc6ed40cd8006 0x36600180f081af 0x291a06dc0031bb9 0xc03f40e58006) (w 0x3ae001821880ff 0x18ea078c0030c95 0xc63040f38006 0x3ee2128dee8007)) (q (w 0x772083c4370589 0x18945db410f8c56 0x4561448aa88223 0x30a208cc0570255) (w 0x19ac07f411b863a 0x47618f821081ff 0x422093c4e70c99 0x444023410987a2)))) (q (q (q (w 0x260138008808f 0x9f2013c5691541 0x8c0aa41118d5e 0x4a633485c28047) (w 0x33a095c5d10d41 0x1d40d540cf8b7a 0x5262c0807c80eb 0x33a05fc321017d)) (q (w 0x157c17340cf8326 0x5262d481488297 0x53e036830b00cd 0x29720a8c73d172d) (w 0x178a0a9c4df0ad2 0x920aac19b032e 0x4c0364159862a 0x3220b7c2a90246))) (q (q (w 0x18746f78ac508a6 0x5d627380908193 0x1c2006c2710019 0x32401f407183fa) (w 0xc402f853f0066 0x10cc0a086ca8193 0x5062bb85790922 0xe20bec3090049)) (q (w 0x6c6f7417f8b76 0x18402e85a48037 0x60e0d6808480bb 0x17ca0c2c2dd0979) (w 0x48a096c12d1baa 0xe8c1dd840d0722 0x62630f8126830f 0x169c0c5c58b1011)))))) (q (q (q (q (q (w 0x62e2dd818a831b 0x65604e81938072 0xc40c685f10aa6 0x137425280270312) (w 0x274090806319d2 0xa41848025035a 0x3cc30f800300da 0x6362c58030804f)) (q (w 0xa8c0c38ca5024e 0x187c0138061021e 0x6b404e80f30606 0x1b40148309004a) (w 0x342c09086410006 0x2cbc090402780be 0x484320806d004e 0x1dc3278c08804f))) (q (q (w 0x8cc129407780f2 0x9e438f828f0902 0xae42168519033e 0x14042f585af0576) (w 0x165c5ca84f51656 0x1ea4401853f144e 0x1c4440286cf1002 0xc203cc4d90b0a)) (q (w 0xe403c810f89ce 0x1dc2c2803f15aa 0x17c38888050d9e 0x15400184a907da) (w 0x1de03680290612 0x61e1518267082d 0x17342618ce90be9 0x66626e863c832f)))) (q (q (q (w 0x6fc011823500fd 0x13d42808667085a 0xa04298808109f2 0x4dc09a819914ba) (w 0x1ea44be835d06b6 0xde434488010ff6 0x1a9c1d183cf0246 0x11ac018858b032e)) (q (w 0x1abc0a9803f030e 0x9403b85cd035a 0x9c01482a90612 0x1b407980030952) (w 0x17d425080c48047 0xa840088dff0352 0x6b435784150232 0xac0a48030804f))) (q (q (w 0x20456a803f1292 0x1b401482a90072 0x200416e87a90b0a 0x1de38888050d9e) (w 0x166024862b00b1 0x3002062c65103f5 0xe7c0c7813b06c2 0x440d38a5501ce)) (q (w 0x17c03b80c50036 0xc2401280b7004e 0x3cc011806d0052 0x63a00dc3030006) (w 0x29540738267196e 0x31400840e7834e 0x17c03b801b01ce 0xc2401280b7004e))))) (q (q (q (q (w 0x3cc011806d0052 0xfa00dc3030006 0x18f42528059138a 0x221c00d828d0546) (w 0x1dc388880312a6 0x9405b802700be 0x8c03680290612 0x6e181800301e6)) (q (w 0x1dc00d80c50ba1 0x3cc181802700be 0x1b40148309004a 0x6e0018023016e) (w 0x48a013c557155d 0x1661d180731696 0x17c43ed85530071 0x622039c9f10b4e))) (q (q (w 0x2fbc01880778056 0x1284039880d135e 0x2184685806319d2 0x27402c81ad0606) (w 0xc24012801b0242 0x3cc03680230052 0x65401840238006 0x169c2f8855f0aa6)) (q (w 0x27431e89f10942 0xc240128003035a 0x99c02b806d0052 0xdb434187fb1302) (w 0x8e00d81210046 0x48c1b683cb0819 0x15e4d780fd0d06 0x4840368641165d)))) (q (q (q (w 0x6e00d802300be 0x37c04b844d020d 0x8e0248aad155e 0x146c27c80cb01e9) (w 0x5ca02cc5810a66 0x1ec26c85850ffa 0x18e01f805f01e2 0x133c3238a4d0251)) (q (w 0x354069807e80e7 0x1b40be802880f7 0x37e0408948816f 0x8e0d685690045) (w 0x1b743ac80450869 0x134c18883250b2a 0x39e2ee8808808b 0x2a2c34886470a31))) (q (q (w 0x1142f040f58c06 0x136402a80f9040e 0xe34367803f00be 0x20344098797135e) (w 0xfb407380f5101e 0x3292022c05f01f2 0x16d428c86490782 0xfb402285db0b6e)) (q (w 0x392022c05f01f2 0xe2c0a385ad0c82 0x179a022c05f008a 0x17c26c858515e6) (w 0x17c02285ad007e 0xa405b800301e6 0x11604e812100da 0x3962dd8def0071))))))) (q (q (q (q (q (q (w 0xa340eb81f7044d 0x254c32c861f01ca 0x3cc18186811006 0x48404e88090242) (w 0xc442df847e81cb 0xf0c2c780550b22 0x1b430186910d26 0x15f40da816081cf)) (q (w 0x21ac50181390172 0xbcc01c80cb01a6 0x1941e0826b027e 0x1964146829f00ae) (w 0x6b4154820707da 0x1c6c19280fd0e4e 0x169c2af8055077a 0xc42af84e90be2))) (q (q (w 0x133426a85910b16 0x6b403680f30606 0x1d7c2bf80b70006 0x20344088953101e) (w 0xa4090809d01ce 0x39c40889530cae 0x63202bc09d0242 0x1a442d385f10abe)) (q (w 0x1fec3c38981099a 0xa402b8389071a 0x6b404e8121007e 0x15fc05b8003008a) (w 0x116090864101ca 0x324367846900f1 0x1c4409388050062 0x6c05b80f907da)))) (q (q (q (w 0x187c01f802900aa 0x2b402f858501e6 0x9a00dc0450006 0x57c2ab804901c6) (w 0x27c01a8192804f 0x3cc00d802b0062 0x15e015801a808b 0x6b455680270125)) (q (w 0x138452e40278ad2 0x2f840af85a50b9e 0x1abc5568027025a 0x9e02481ad0ad2) (w 0x1ea427f87c90079 0x16201ec7a5130a 0x290c4d781910f66 0xf45ca82b90d0a))) (q (q (w 0xe404080f10066 0xa402a80f907da 0x9c02f80310b16 0x6c022812100ae) (w 0xc0c00180f3016e 0xe079801b006a 0x1a5200dc0fd1265 0x9e07e83bb101a)) (q (w 0x21a022c58b1291 0x16bc23f4049875a 0x166100826280af 0x19a032c14f00a1) (w 0xc4402b407993fa 0x5542f585e90b0e 0x21e1d38b5080af 0xb02049c13518cd))))) (q (q (q (q (w 0x27e15583770286 0x35e4005828b00e1 0x18743c0400b8c3e 0x274057869280e3) (w 0x2e62c98daa816f 0x3ba071c31f1bbd 0xe0434740e5863e 0x2e40a040e78166)) (q (w 0x15401c80f115aa 0x2e62c084f90bb2 0x1cb417581eb03a5 0xc4419b804908fe) (w 0x3ce37586368093 0x1f1a07ac42f0935 0x41e225809312fa 0x15c3d5848b01e9))) (q (q (w 0x2ac28985a100fe 0x154073868f010e 0x11a4083836f0556 0x45416c40578b02) (w 0x1854300881f0c9e 0xb346f7861d158a 0x2ec29880c908a6 0x17c29f803f0066)) (q (w 0x5e44ff40bb8062 0x8e19e80228193 0x17e2073c13700fd 0x2cc68a40f58306) (w 0x5ba059c38b0b3a 0xec408541078556 0xffc1e08692822b 0x85c20941198a42)))) (q (q (q (w 0x2e9c59383630362 0x5c42bb41278792 0xc342c78680825b 0x4ee60686908273) (w 0x249419583dd150d 0x564014413f9426 0x162c57b86808283 0x53e1c481d2828f)) (q (w 0xe34016859b0621 0x193c2e882d8805b 0x2b1422985571032 0x26a0a9c61d1bde) (w 0x19ba04dc10500e2 0x299c5ee4035806a 0xaac0fa4155864e 0x48c31f801c82b3))) (q (q (w 0x1a1200ecbc11af2 0x49a0afc5951996 0x482093c15f06da 0x17c09086410302) (w 0x14fc552812482c3 0x1c401f87f109b2 0x94051832701d2 0xc42ca815f02b2)) (q (w 0x3f41bc87c902ea 0x24404e810500be 0xac429803e81d3 0x4940938030824b) (w 0x3a40918ba7004a 0x584048809d020a 0x484014805f009a 0x49623284fc81d3)))))) (q (q (q (q (q (w 0x1b400d800501fd 0x3f43ae861f020a 0x18fc6bc806c800b 0xe42dd813d004e) (w 0x48c07e880d000a 0x1609080290042 0x6e320813b021d 0xabc395814f1a29)) (q (w 0x1d4c03f847f0156 0x20042fd85fd0782 0x162c5f78045194a 0x16fc2e084e70062) (w 0x81c09086410036 0x145e0806d0552 0x336c012401b8052 0x8e01580230062))) (q (q (w 0xc2013c5bb0275 0x8c32080270312 0x2f04036801b0072 0x1407481210052) (w 0x102c1d18ca48037 0x162c21d8def0722 0xc416686150c7e 0xac30e845302da)) (q (w 0x9e32081208047 0x2ca03fc4d51989 0x5dc1e283110552 0x254c5b386590526) (w 0x32942df85c11006 0x1fc09d8bef198a 0x9c27380310b16 0x1541f68023007e)))) (q (q (q (w 0x141a781210052 0x1d0a07fc01b00ce 0x49e01c802501b6 0xaa406a83c305d9) (w 0xffc093815500da 0x1cc64b81390526 0xb744d7838d0a52 0x4f4407880d0ebe)) (q (w 0x154015803f004e 0x6c03380050052 0x48407f80390b76 0x6e0c58120800b) (w 0xe4002818b0061 0x35a002c12101fe 0xc40588bf500e2 0x27404d802509ce))) (q (q (w 0xa407480050122 0x32e41568008800b 0x1f24249807d0836 0x2cac3fe8b7f0f66) (w 0xc402f8585016a 0x9e01980f10072 0x67c21681cf00a5 0x17ac27a85af04f2)) (q (w 0x136429f8a270a02 0x139c03140538b0a 0x47c15f40738056 0x140402985eb0b5e) (w 0x2bd405984d9144e 0x1b32029c5851656 0x12441c48009039e 0x3c400a80b900d6))))) (q (q (q (q (w 0x94029803f02a6 0x2ec57a8a071656 0x1c4c36780730062 0x1fec40287a90ea6) (w 0x161408387111002 0xa402a83ed00be 0xf5454a4015800a 0x14056801480a7)) (q (w 0x560a08066800b 0x5d407d8ba70041 0x382035c0050006 0x31c001407388aa) (w 0x165c28c407d800a 0x29a43d485b70b6a 0x1f7c4008b610bd6 0x3f45c685950f92))) (q (q (w 0x48c01884d90a7e 0x1c45d3806b007e 0x4140338141062a 0x14001802907da) (w 0x2a3a035c12100be 0x2bbc01f40718c3a 0x115408b811300e2 0x324c10080e1003e)) (q (w 0xf245ee8a150212 0x7403380210282 0x13403580910072 0x17c18180290242) (w 0x9a00ec0050006 0x17c2c28055007a 0xcc01880f10072 0x79c11b81c0803f)))) (q (q (q (w 0x4d4004851904f2 0x15e42bb841b0576 0x2d42cb8b951656 0x135c26887a90e26) (w 0x2cfc40088030ff6 0x154091808f16c2 0xe4078805f0b0a 0x140018c3700ce)) (q (w 0x198c33080330062 0x3e422e802b003e 0xfb4014801d00fa 0x7400280030026) (w 0x1f403185ff002a 0x760028003003a 0xc04d81050029 0xc200ac01d000a))) (q (q (w 0x17fc01081550036 0xe404880050006 0x17fc0334015802a 0x1400180150282) (w 0x19c0888140802b 0xc00e801500a6 0x4a423f4005800a 0x23200accaf0d32)) (q (w 0x7f449283dd0886 0x190400b401b9af2 0x1a34005401d800a 0x2e1408a400b803a) (w 0x2c0368c190ea6 0x2e00280510052 0x14401480fd0f9d 0x36c56b401f800a))))))))) (q (q (q (q (q (q (q (w 0x32c09f80390056 0x7f449283dd0602 0x284c31f801f0246 0x8634680910c3e) (w 0x26bc407802d0029 0x21400d87b305ba 0x48c09f80210062 0x187c509863f003e)) (q (w 0x14028802900aa 0x5601c868d0122 0x42a005c00b003a 0x2bc60c8753170a) (w 0x14028802900da 0x2b3a005c00b0d1a 0xac30f81fd0096 0x11fc04f83108037))) (q (q (w 0xdd432183fd09aa 0x19c00b829d14c6 0x257c04981cb0036 0x20043fd875312fa) (w 0xac01f80c7011e 0x1f7c005812100aa 0xa407e877b010e 0x14052812300a2)) (q (w 0x17c05d8056802f 0x2c090800500a2 0x48c07e87c90ef6 0x2dfa00dc0310052) (w 0xffc32c84b50976 0x6c2ec81a10e3e 0xa741ba81cd07fa 0x24c0128c3700ce)))) (q (q (q (w 0x2db43a9897d0162 0x2cc40087fb02b2 0x5c0188b970b16 0x3f43bd87df010e) (w 0x14401481230556 0x2c0908005014a 0x5e00581210026 0xe9438c818900cd)) (q (w 0x3f43bd801700da 0x48c00280510052 0xd4040401b8056 0x2db43d0826f179a) (w 0x19c00d80310b16 0xe943ae877b0e32 0x144014812301fa 0x6e00b806d000a))) (q (q (w 0x12200ec4e70071 0xff425884d50286 0xdfc5b281bb14c6 0x199c4a986d70112) (w 0x200c40387530ebe 0x24c43b88ba51002 0x20403b8067053a 0xac01f84e70072)) (q (w 0x14052805100aa 0xa400b806d0552 0xf845bd815a803f 0x2940a982e5007e) (w 0x2da405880250036 0x14400581210b16 0xc4014801700da 0x17c0028041003e))))) (q (q (q (q (w 0x2040a481508043 0xaa402f80210072 0x1ea4014801700da 0x2014367880105ba) (w 0x29400f8031172e 0x33040974021800a 0x19c02787f1053a 0x1b5c0a98553006a)) (q (w 0x28c0528b97100e 0x162c5b480b1004a 0x1b4028800b0242 0xc40148005002e) (w 0x74a005c021003e 0x1c8439481a1137a 0x2cc02a84f70902 0x2ac05888070dae))) (q (q (w 0x2d9401085d916d2 0x2e5c400875f0072 0x2040a881bb00a2 0xc42c586cd0016) (w 0xaa400280a5003e 0x2c34014801700da 0x2045cb8801040e 0x5c03682a90016)) (q (w 0xc400280a50052 0x9340b44027803e 0x68438f87230e2a 0x9c033829d07fa) (w 0x2c01c808116ca 0x2c405580210bb2 0x1b343af87130dae 0x20043fd880716d2)))) (q (q (q (w 0xc45cb858b0166 0xaa400d834f003e 0xa402a801700da 0x2e00280a500a2) (w 0x9407d80150241 0x19c00180510626 0xa4002800b00d2 0x1441898025186e)) (q (w 0x2c03480670006 0xadc001c0050052 0x2e29880f4800b 0x5600183330181) (w 0x5e001831d01dd 0x18740618ba10c09 0x1d4153401b8006 0x1abc18e83d50206))) (q (q (w 0x1c9407b401f8006 0x16405e402187a6 0xc30f80ec804f 0xb6029801e8053) (w 0x190c22384cf0309 0x82019c4b70b72 0x15e2010c3bf02ce 0xf60d0816b02ca)) (q (w 0xa024c3210005 0x76c001404b83be 0x13e0f08002809b 0xa029c38f0005) (w 0x140ea405785a2 0x1a618e800280b3 0xa035c7eb0005 0xe5c001407193f6)))))) (q (q (q (q (q (w 0x1de1ca800280eb 0xa02dc05b0005 0x3084001407d8116 0x20e0418002810b) (w 0xa043cc730005 0x14017408982ba 0xbe0ab8002800b 0xa045cd6b0005)) (q (w 0x334001408d817e 0x24606c8002811f 0xa049cb490005 0x1b1c001409b9792) (w 0x29608d8002813f 0xa055cc510005 0x47400140b18296 0x2d636080028167))) (q (q (w 0xa05fcbd90005 0x370c00140a7814e 0x30e07180028183 0x26a001c0e50005) (w 0x62027c061009e 0x91c206836702f6 0x324c0268c23012e 0x2fc055804f142a)) (q (w 0x14c03483c900ea 0xdb434140198052 0x50c2d78518809f 0x12fc02840538bd6) (w 0x162c096839a80c3 0x113401d80a480eb 0xee3078c2508a2 0x9e05a84e7004d)))) (q (q (q (w 0x37bc100805b00f9 0x1fec4c087db0072 0x484013803117de 0xdcc06e8060804f) (w 0x12402880250756 0x30c033802700d2 0x6600c81210246 0x484320876b0039)) (q (w 0x6402880c300ce 0x16e68b8802804f 0x144013803117de 0x190406180670032) (w 0xc6c00e40198242 0x64090806d0246 0x94015818900ce 0x139c0bf8c96804f))) (q (q (w 0x5342c78005049e 0xd3c1f686830d02 0x2740908015004e 0x72002c0550032) (w 0x1200ec1210fb6 0x1600e880d135e 0x140288221016d 0x1904015818900ce)) (q (w 0x32002c0190242 0x16fc02286370566 0x2d9c3ec813b0b82 0x19c5f7880312a6) (w 0xeec09180af00e2 0x1904018858b194a 0x48400c806d013a 0x4945fa400d800a))))) (q (q (q (q (w 0x17ec2fe84f70152 0x331458e830d001a 0x1c401f806716ce 0x46423f81230046) (w 0x2bc3d489531302 0x170401c83c10776 0x200440187fb0b7e 0x2fbc09d818b194a)) (q (w 0x27400280310b16 0x484320801900da 0x169c0a3400580aa 0x27c1e781310d52) (w 0x125426d400d800a 0x281c1b98a63156e 0x9404780510f46 0x58c045803b0202))) (q (q (w 0x30940378201044a 0x1b5c401895308ba 0xc42c58681100e 0x299432286430056) (w 0x187431f860f08a2 0x4dc2eb4019800a 0x18bc31880750736 0x6407580df0bfa)) (q (w 0x1c4c40187d90246 0xc42c586810ff6 0x15431f8ac50056 0x3c6a4836a8033) (w 0x341f084f10142 0x183c228844d0032 0xc430e863f158a 0x181a006c0050056)))) (q (q (q (w 0x281c215806b1b96 0x114c04786510c2a 0x187401b8153158a 0x1401580310b16) (w 0x26405d80b8801f 0x2d9c028801f00be 0x1ea40598067197a 0x1c4c40189531002)) (q (w 0x1a0440286cf0ff6 0x3c01580310b16 0x33a200cc005001a 0x244005801b00ba) (w 0x162c04c84f50d5e 0x2e002802b0062 0x406980a90129 0x2c24a80090a9e))) (q (q (w 0x1174053806716ce 0x200c4a987a90ff6 0x3466284cd0072 0x1a044008b0d00da) (w 0x20402285fd0b16 0x640758031001e 0x602a802b0246 0x32d403380c10049)) (q (w 0x1b400080511952 0x20043af81230032 0xac018858b0d02 0x6006800f0072) (w 0x2b409880f1028d 0x3c0158031013e 0x10dc0504009800a 0x31403580470f32))))))) (q (q (q (q (q (q (w 0x2402889fd00ce 0x254c006800109e2 0xc42c586811006 0x6002800f0056) (w 0x7c2004c58b021d 0x18402183170752 0x24c1b9829d004a 0xc11d805100ce)) (q (w 0x401f82d7002e 0x201c36b88010d86 0x14c5ca4003800a 0x2ec26c8a270832) (w 0x1ea4000803f00be 0x1a0440286cf1002 0x4aa005c0050062 0x172435786a707ae))) (q (q (w 0xfb401480670016 0x2562006c0050012 0x19c30f804b0a56 0x1b400680511b0a) (w 0x190c32284e70006 0x2434080010c7e 0x19c65e80508007 0x17c0048189015a)) (q (w 0x401f80031b7a 0x8fc31b400d800a 0xa64033400f8bfa 0xa0401280290b56) (w 0x1542e48001007e 0xd40334017800a 0x3c00b805113fa 0x133402f800d0062)))) (q (q (q (w 0xc66286591b7a 0x200c3d489530fb2 0x401f86811002 0x16f406440038012) (w 0xc44006c3ff076e 0x16443228643061a 0x43200bc0550b1e 0x2004386875f0042)) (q (w 0xc3c00b837b0033 0x20407580d10086 0xb4012808f00da 0x48c01f83ed002a) (w 0x190c03185d90072 0x1644000818900ce 0x10c0f84017800a 0x2d401280cf062e))) (q (q (w 0x1b0c36b84e500da 0x2fcc14e8801100e 0x190c0018039007e 0x40c480670c8a) (w 0x43409980208037 0x1c343af87130af6 0x252440087fb0c5e 0x1a040688043061e)) (q (w 0x23c036808101d6 0x540168017004a 0x624033801b00a2 0x18c2ec8039007e) (w 0x190c00081230006 0x39c1cd4017800a 0x190c2fe862f00ea 0x3ac06f401b8c8a))))) (q (q (q (q (w 0x13ac0398618803b 0x23401781e50022 0x2240e5839d042a 0x21c60f808500ae) (w 0x14414e87f10092 0x48c0018063003e 0x1403580670002 0x33c18b81f08023)) (q (w 0x298c2338011004a 0xb5c00f8051053a 0x19c051801b003a 0x254c389806b172a) (w 0x10ac21687a90d86 0x200440187fb100e 0x162c29a8681140e 0x190c32280170062))) (q (q (w 0x4031803f0c7e 0x1409180030072 0x3cc1a886748023 0x6e2478032802f) (w 0x3402c81eb1331 0xc3418885fd0e5a 0x1a0c1bd8017066e 0x34400d830f0086)) (q (w 0x144016808100da 0xc01c80631952 0x1402a8001007e 0x10c187801b0032) (w 0x1b404080eb01a2 0x540168025011e 0x6240338ca900a2 0x162c2c8858f0062)))) (q (q (q (w 0x18c2ec8039007e 0x4400081230006 0xdf41af400d800a 0x15ec2de86330b66) (w 0x2d9c149854f0af2 0x7401485fb00ce 0xe4031802d01d6 0x401f807f0006)) (q (w 0x19643fd871312fa 0x200c3ec800f12a6 0x48c008800d0d02 0x13d2007c00500aa) (w 0x1ac018842b0a6a 0x1444fe80670312 0x200c3d48953001e 0x4400686811002))) (q (q (w 0xc01c8001007e 0x191400540038246 0x16146de84e70c86 0x2b4033805f00c6) (w 0x401f83ed00e2 0xf2005c0050006 0x13541de85ab0e4a 0x298c0a2829707f6)) (q (w 0x254c38986d70746 0xa742ec85470f52 0x200440187fb100e 0x19c032804118b2) (w 0x6d402686810062 0x139c3378ded1296 0x401f8def0012 0x2c02880030026)))))) (q (q (q (q (w 0x1a006c00500aa 0xfd401283a315f6 0x201c16e86d70162 0x1dc027843f1002) (w 0x13414e808306da 0x62405e806700ca 0xc009806d007e 0x34031800b00a2)) (q (w 0x1ea003c0050002 0x119c28e8a0503d2 0x19c0328a6308be 0x1b0c16e895300d6) (w 0x200c215842d0f52 0x14d43408a071002 0x20400380310b16 0x190c322800d0072))) (q (q (w 0x1b4000803f0c7e 0x2c02880030026 0x16c0334007800a 0x24273866f0d02) (w 0x1c00580510002 0x20c1b68a8c8013 0x2f4033804d053a 0xc00980010312)) (q (w 0x14003800b00a2 0x254c03580788007 0x1a0450388030856 0xc018858b0a6a) (w 0x14400380090072 0x803f0016 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h45 h52 h53 h54 h56 h58 h60 h62 h64 h105 h114 h115
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u109 := (R u45 Z2276 45)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u117 := (R u53 Z2700 53)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477880 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u115 Z939 115),Z1620,(R u114 Z2586 114)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3989,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1146 71),Z1848,(R (R u62 (R (R (R Z3179 u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z534,Z4101,Z534,Z534⟩,(R (R Z1374 u89 89) u123 123),(R u105 Z2144 105),Z3422⟩,⟨(R u71 Z721 71),Z1493,(R u45 Z2330 45),Z3619⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3903,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z981,(R u1 Z1656 1),(R u115 Z2681 115)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z4017,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1194,(R u70 Z1947 70),(R (R Z3258 u123 123) u125 125)⟩,⟨Z567,Z1404,(R Z2196 u41 41),Z3470⟩,⟨Z761,(R Z1533 u126 126),Z2368,Z3683⟩⟩,⟨⟨⟨Z141,Z3937,Z141,Z141⟩,(R Z1025 u5 5),Z1741,(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨Z463,Z4040,Z463,Z463⟩,(R Z1292 u58 58),(R u71 Z1993 71),Z3321⟩,⟨(R u6 Z638 6),Z1420,Z2236,Z3514⟩,⟨Z814,Z1552,(R u45 Z2398 45),Z3735⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3960,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1099 70),Z1801,(R u57 Z2920 57)⟩,⟨⟨Z503,Z4067,Z503,Z503⟩,Z1336,Z2048,Z3372⟩,⟨(R u70 Z679 70),Z1462,Z2263,Z3577⟩,⟨(R u114 Z889 114),Z1575,(R Z2456 u64 64),Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3880,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z952,Z1629,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3993,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1155 71),Z1852,(R u62 (R (R (R Z3183 u54 54) u58 58) u61 61) 62)⟩,⟨⟨Z550,(R Z4110 u60 60),Z550,Z550⟩,Z1378,(R u105 Z2152 105),Z3432⟩,⟨(R u71 Z729 71),(R u62 Z1499 62),(R u45 Z2334 45),Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3909,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1000,(R u105 (R u65 Z1681 65) 105),(R u114 Z2688 114)⟩,⟨⟨Z428,Z4021,Z428,Z428⟩,(R u57 Z1220 57),Z1958,(R (R Z3263 u123 123) u125 125)⟩,⟨Z576,Z1408,(R u105 Z2207 105),Z3488⟩,⟨Z772,Z1537,(R u45 Z2383 45),Z3710⟩⟩,⟨⟨⟨Z187,Z3943,Z187,Z187⟩,Z1057,(R Z1769 u51 51),(R u56 Z2815 56)⟩,⟨⟨Z472,Z4049,Z472,Z472⟩,Z1306,(R u71 Z2004 71),Z3325⟩,⟨(R u6 Z650 6),Z1424,(R Z2248 u60 60),Z3531⟩,⟨(R (R Z840 u89 89) u113 113),Z1561,Z2414,Z3759⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3977,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1110,Z1817,(R u57 Z3011 57)⟩,⟨⟨Z510,Z4077,Z510,Z510⟩,Z1343,(R u121 (R u105 Z2098 105) 121),Z3378⟩,⟨(R u7 Z694 7),(R (R Z1479 u89 89) u125 125),Z2267,Z3589⟩,⟨Z900,Z1581,(R Z2460 u64 64),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,Z1636,(R (R u115 (R Z2642 u113 113) 115) u123 123)⟩,⟨⟨(R u1 Z370 1),Z3999,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1168,(R u53 (R u45 Z1869 45) 53),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z556,(R Z4120 u60 60),Z556,Z556⟩,Z1386,Z2177,Z3437⟩,⟨Z739,Z1509,(R u62 (R u45 Z2339 45) 62),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3915,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1004,Z1704,(R u53 Z2713 53)⟩,⟨⟨Z437,Z4031,Z437,Z437⟩,(R u57 Z1229 57),(R u7 Z1968 7),Z3309⟩,⟨Z580,Z1412,Z2223,Z3500⟩,⟨Z787,Z1541,Z2388,Z3716⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3949,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1074 6),(R u115 Z1778 115),(R u115 Z2850 115)⟩,⟨⟨Z484,Z4053,Z484,Z484⟩,(R (R Z1318 u89 89) u122 122),(R u56 Z2019 56),Z3333⟩,⟨(R u70 Z664 70),Z1430,Z2255,Z3564⟩,⟨Z856,Z1565,Z2425,Z3763⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3981,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1124 7),(R Z1825 u52 52),Z3096⟩,⟨⟨Z521,Z4082,Z521,Z521⟩,Z1347,(R (R u105 Z2112 105) u109 109),Z3385⟩,⟨(R u7 Z701 7),Z1483,(R u45 Z2278 45),Z3602⟩,⟨(R Z924 u51 51),Z1595,Z2483,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3896,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z976 u52 52),(R u1 Z1644 1),(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩,⟨⟨(R u65 Z399 65),Z4013,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u56 Z1176 56),(R u6 Z1923 6),(R Z3236 u64 64)⟩,⟨⟨Z561,Z4131,Z561,Z561⟩,(R Z1399 u60 60),(R Z2192 u41 41),Z3445⟩,⟨Z751,Z1518,(R u62 Z2345 62),Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3920,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u53 Z1013 53),(R u114 Z1727 114),(R (R (R u53 Z2724 53) u54 54) u61 61)⟩,⟨⟨Z451,Z4035,Z451,Z451⟩,Z1281,(R u7 Z1977 7),Z3317⟩,⟨(R Z601 u5 5),Z1416,Z2228,Z3508⟩,⟨(R u1 Z798 1),Z1546,(R u45 Z2393 45),Z3722⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3955,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1091 70),(R u115 Z1789 115),(R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64)⟩,⟨⟨Z496,Z4063,Z496,Z496⟩,Z1328,(R u56 Z2028 56),Z3341⟩,⟨(R u70 Z673 70),Z1445,Z2259,Z3570⟩,⟨Z876,Z1570,Z2435,Z3806⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3985,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1132,Z1832,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z527,Z4091,Z527,Z527⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2140 u41 41) u58 58),Z3401⟩,⟨Z709,(R u62 Z1488 62),(R (R u45 (R Z2299 u41 41) 45) u61 61),Z3614⟩,⟨Z929,(R Z1611 u64 64),Z2487,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u115 Z942 115),Z1622,(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3990,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1148 71),Z1849,(R (R u62 (R (R (R Z3180 u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z537,Z4102,Z537,Z537⟩,Z1375,(R u105 Z2145 105),Z3424⟩,⟨(R u71 Z723 71),(R u62 Z1494 62),(R u45 Z2331 45),Z3620⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3905,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z984,(R u1 Z1659 1),(R u115 Z2682 115)⟩,⟨⟨Z421,Z4018,Z421,Z421⟩,Z1200,(R u70 Z1949 70),(R (R Z3259 u123 123) u125 125)⟩,⟨Z568,Z1405,(R u105 Z2198 105),Z3471⟩,⟨Z763,Z1534,(R (R Z2379 u109 109) u126 126),Z3696⟩⟩,⟨⟨⟨Z161,Z3938,Z161,Z161⟩,Z1035,Z1746,(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨Z466,(R Z4045 u60 60),Z466,Z466⟩,(R Z1293 u58 58),(R u71 Z1994 71),Z3322⟩,⟨(R u6 Z644 6),Z1421,Z2238,Z3515⟩,⟨(R u65 Z821 65),Z1553,Z2399,Z3737⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3963,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1100 70),Z1804,(R u57 Z2922 57)⟩,⟨⟨Z504,Z4069,Z504,Z504⟩,Z1339,(R Z2060 u120 120),Z3373⟩,⟨Z686,(R (R Z1476 u89 89) u125 125),Z2264,Z3578⟩,⟨Z892,Z1576,Z2457,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,Z1633,(R u115 Z2626 115)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3994,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1156 71),(R u45 Z1857 45),(R (R u62 (R (R Z3184 u54 54) u58 58) 62) u64 64)⟩,⟨⟨Z551,Z4112,Z551,Z551⟩,Z1380,Z2158,Z3433⟩,⟨(R u71 Z730 71),(R u62 Z1500 62),(R u62 (R u45 Z2335 45) 62),Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3911,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1001,Z1693,(R u114 Z2689 114)⟩,⟨⟨Z431,Z4022,Z431,Z431⟩,(R u57 Z1223 57),(R u7 Z1962 7),Z3296⟩,⟨Z577,Z1409,(R u105 Z2211 105),Z3489⟩,⟨Z775,Z1538,(R u45 Z2384 45),Z3712⟩⟩,⟨⟨⟨Z188,Z3945,Z188,Z188⟩,(R u6 Z1063 6),(R Z1772 u51 51),(R u53 Z2820 53)⟩,⟨⟨Z474,Z4050,Z474,Z474⟩,Z1307,Z2005,Z3327⟩,⟨(R u6 Z651 6),Z1426,Z2250,Z3540⟩,⟨Z845,Z1562,Z2415,Z3760⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3978,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1116 7),Z1821,(R u57 Z3012 57)⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,Z1344,(R u121 (R u105 Z2100 105) 121),Z3380⟩,⟨(R u7 Z695 7),(R (R Z1480 u89 89) u125 125),Z2268,Z3591⟩,⟨Z903,Z1585,(R Z2461 u64 64),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z973 u52 52),Z1637,(R u115 (R Z2643 u113 113) 115)⟩,⟨⟨(R u1 Z373 1),Z4000,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u56 Z1170 56),(R u6 Z1912 6),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z558,Z4122,Z558,Z558⟩,Z1387,Z2180,Z3439⟩,⟨Z745,Z1510,Z2340,Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3917,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1005,(R Z1716 u50 50),(R u53 Z2719 53)⟩,⟨⟨Z440,Z4032,Z440,Z440⟩,(R u57 Z1231 57),(R u7 Z1971 7),(R (R Z3311 u120 120) u126 126)⟩,⟨(R u45 Z590 45),Z1413,Z2224,Z3501⟩,⟨Z789,Z1543,Z2389,Z3718⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3951,(R u6 Z259 6),(R u6 Z259 6)⟩,(R Z1079 u54 54),(R u115 Z1780 115),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z490,Z4055,Z490,Z490⟩,(R (R Z1319 u89 89) u122 122),Z2022,Z3335⟩,⟨(R u70 Z667 70),Z1431,Z2256,Z3566⟩,⟨(R Z868 u50 50),Z1566,Z2427,Z3764⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3982,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1127 7),Z1826,Z3097⟩,⟨⟨Z522,(R Z4087 u60 60),Z522,Z522⟩,Z1348,Z2117,Z3386⟩,⟨(R u7 Z703 7),(R u62 Z1485 62),(R u45 Z2280 45),Z3610⟩,⟨Z925,Z1601,Z2484,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3899,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z977 u52 52),(R u1 Z1647 1),(R u115 (R u114 Z2675 114) 115)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z4014,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u56 Z1178 56),(R Z1926 u54 54),Z3245⟩,⟨⟨Z562,(R Z4144 u60 60),Z562,Z562⟩,(R Z1400 u60 60),(R Z2193 u41 41),Z3446⟩,⟨Z755,Z1519,(R u62 Z2346 62),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3923,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1015,(R u114 Z1731 114),(R (R (R u53 Z2725 53) u54 54) u61 61)⟩,⟨⟨Z453,Z4036,Z453,Z453⟩,Z1283,(R u7 Z1978 7),Z3318⟩,⟨Z618,Z1417,Z2230,Z3509⟩,⟨(R u1 Z802 1),Z1547,(R u45 Z2394 45),Z3724⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3957,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1093 70),Z1794,(R (R u56 (R Z2883 u54 54) 56) u64 64)⟩,⟨⟨Z498,Z4064,Z498,Z498⟩,Z1330,Z2033,Z3351⟩,⟨(R u70 Z674 70),(R Z1450 u61 61),Z2260,Z3572⟩,⟨(R u114 Z880 114),Z1571,Z2439,Z3823⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3986,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1139 71),Z1834,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z528,Z4092,Z528,Z528⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2141 u41 41) u58 58),Z3412⟩,⟨(R u71 Z714 71),(R u62 Z1490 62),(R (R u45 (R Z2301 u41 41) 45) u61 61),Z3615⟩,⟨(R u115 Z931 115),(R Z1612 u64 64),(R u57 (R u53 Z2505 53) 57),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R u1 Z7 1),(R u1 Z7 1)⟩,Z945,Z1626,(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3991,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1152 71),Z1850,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z548,Z4103,Z548,Z548⟩,Z1376,(R u105 Z2147 105),Z3425⟩,⟨(R u71 Z726 71),(R u62 Z1496 62),(R u62 (R u45 Z2332 45) 62),Z3632⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3907,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z985,(R u65 Z1670 65),(R u115 Z2683 115)⟩,⟨⟨Z424,Z4019,Z424,Z424⟩,(R Z1212 u120 120),(R u70 Z1950 70),(R (R Z3260 u123 123) u125 125)⟩,⟨Z574,Z1406,(R u105 Z2200 105),Z3472⟩,⟨Z766,Z1535,(R (R Z2380 u109 109) u126 126),Z3707⟩⟩,⟨⟨⟨Z162,Z3940,Z162,Z162⟩,Z1041,Z1748,(R u56 (R u53 Z2810 53) 56)⟩,⟨⟨Z468,Z4047,Z468,Z468⟩,(R Z1294 u58 58),(R u71 Z2002 71),Z3323⟩,⟨(R u6 Z647 6),Z1422,Z2241,Z3519⟩,⟨(R u65 Z824 65),Z1555,Z2401,Z3756⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3973 u60 60),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1102 70),Z1810,(R u57 Z2927 57)⟩,⟨⟨Z506,(R Z4074 u60 60),Z506,Z506⟩,Z1341,(R Z2061 u120 120),Z3375⟩,⟨(R u7 Z688 7),(R (R Z1477 u89 89) u125 125),Z2265,Z3579⟩,⟨Z898,Z1578,(R Z2458 u64 64),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,Z962,Z1634,(R u115 Z2627 115)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3995,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1163,(R u53 (R u45 Z1860 45) 53),Z3211⟩,⟨⟨Z552,Z4113,Z552,Z552⟩,Z1381,(R Z2169 u122 122),Z3434⟩,⟨(R u71 Z732 71),Z1502,(R u45 Z2336 45),Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3912,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1002,Z1695,Z2693⟩,⟨⟨Z433,Z4024,Z433,Z433⟩,(R u57 Z1225 57),(R u7 Z1965 7),Z3297⟩,⟨Z578,Z1410,Z2214,Z3495⟩,⟨Z784,Z1539,(R u45 Z2385 45),Z3713⟩⟩,⟨⟨⟨Z189,Z3947,Z189,Z189⟩,(R u6 Z1069 6),(R u115 Z1775 115),(R u53 Z2821 53)⟩,⟨⟨Z478,Z4051,Z478,Z478⟩,Z1309,Z2011,Z3328⟩,⟨(R u6 Z653 6),Z1427,Z2252,Z3546⟩,⟨Z847,Z1563,Z2416,Z3761⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3979,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1120 7),(R Z1823 u52 52),(R u57 Z3015 57)⟩,⟨⟨Z516,Z4079,Z516,Z516⟩,Z1345,(R u121 (R u105 Z2104 105) 121),Z3382⟩,⟨(R u7 Z697 7),Z1481,Z2269,Z3593⟩,⟨(R Z921 u51 51),Z1587,Z2464,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z974 u52 52),Z1638,(R (R u115 (R Z2644 u113 113) 115) u123 123)⟩,⟨⟨(R Z391 u41 41),(R Z4009 u60 60),(R Z391 u41 41),(R Z391 u41 41)⟩,(R u56 Z1172 56),(R u6 Z1918 6),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z559,Z4124,Z559,Z559⟩,Z1389,Z2188,Z3441⟩,⟨Z746,Z1512,(R u62 Z2341 62),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3918,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1006,(R Z1718 u50 50),(R (R (R u53 Z2721 53) u54 54) u61 61)⟩,⟨⟨Z442,Z4033,Z442,Z442⟩,(R u57 Z1232 57),(R u7 Z1974 7),(R (R Z3314 u120 120) u126 126)⟩,⟨(R u45 Z596 45),Z1414,Z2225,Z3503⟩,⟨Z792,Z1544,Z2390,Z3719⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3952,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1086 70),(R u115 Z1784 115),(R u56 Z2869 56)⟩,⟨⟨Z493,(R Z4060 u60 60),Z493,Z493⟩,(R (R Z1320 u89 89) u122 122),(R u56 Z2023 56),Z3337⟩,⟨(R u70 Z668 70),Z1436,Z2257,Z3568⟩,⟨(R Z870 u50 50),Z1567,(R Z2430 u109 109),Z3801⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3983,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1129 7),Z1827,Z3098⟩,⟨⟨Z524,Z4089,Z524,Z524⟩,Z1353,(R (R Z2138 u41 41) u58 58),Z3388⟩,⟨(R u7 Z704 7),Z1486,(R u45 Z2291 45),Z3611⟩,⟨Z926,(R Z1609 u64 64),Z2485,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z978,(R u1 Z1650 1),(R u115 (R u114 Z2676 114) 115)⟩,⟨⟨(R u65 Z405 65),Z4015,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u56 Z1181 56),(R u70 Z1944 70),Z3246⟩,⟨⟨Z563,Z4146,Z563,Z563⟩,Z1402,(R Z2194 u41 41),Z3467⟩,⟨Z758,(R Z1531 u126 126),(R u62 Z2348 62),Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3933 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u53 Z1019 53),(R u114 Z1733 114),(R (R (R Z2803 u117 117) u120 120) u126 126)⟩,⟨⟨Z457,Z4037,Z457,Z457⟩,Z1290,Z1979,Z3319⟩,⟨(R (R Z628 u69 69) u109 109),Z1418,Z2232,Z3510⟩,⟨(R u1 Z806 1),Z1549,(R u45 Z2395 45),Z3725⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3958,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1095 70),Z1799,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z500,Z4065,Z500,Z500⟩,Z1332,Z2039,Z3352⟩,⟨(R u70 Z676 70),(R Z1451 u61 61),Z2261,Z3574⟩,⟨(R u114 Z884 114),Z1572,Z2448,Z3826⟩⟩,⟨⟨⟨Z315,Z3987,Z315,Z315⟩,(R u71 Z1142 71),Z1840,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z531,Z4094,Z531,Z531⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2142 u41 41) u58 58),Z3415⟩,⟨(R u71 Z717 71),(R u62 Z1491 62),(R (R u45 (R Z2302 u41 41) 45) u61 61),Z3616⟩,⟨(R u115 Z933 115),(R Z1613 u64 64),(R u57 (R u53 Z2506 53) 57),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,Z951,Z1628,(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3992,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1153 71),Z1851,(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z549,Z4105,Z549,Z549⟩,Z1377,(R u105 Z2150 105),Z3427⟩,⟨(R u71 Z727 71),(R u62 Z1497 62),(R u45 Z2333 45),Z3635⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3908,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z999,(R u105 (R u65 Z1675 65) 105),(R u114 Z2687 114)⟩,⟨⟨Z425,Z4020,Z425,Z425⟩,(R Z1213 u120 120),(R u70 Z1951 70),(R Z3261 u125 125)⟩,⟨Z575,Z1407,Z2201,Z3483⟩,⟨Z771,Z1536,Z2382,Z3708⟩⟩,⟨⟨⟨Z164,Z3942,Z164,Z164⟩,(R (R Z1053 u69 69) u117 117),Z1751,(R u56 Z2814 56)⟩,⟨⟨Z469,Z4048,Z469,Z469⟩,(R Z1295 u58 58),(R u71 Z2003 71),Z3324⟩,⟨(R u6 Z648 6),Z1423,(R Z2244 u60 60),Z3522⟩,⟨(R u65 Z830 65),Z1560,Z2413,Z3758⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3974 u60 60),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1103 70),Z1812,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u61 61)⟩,⟨⟨Z507,Z4076,Z507,Z507⟩,Z1342,(R u121 (R u105 Z2093 105) 121),Z3376⟩,⟨(R u7 Z691 7),(R Z1478 u125 125),Z2266,Z3581⟩,⟨Z899,Z1579,(R Z2459 u64 64),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,Z963,Z1635,(R (R u115 (R Z2641 u113 113) 115) u123 123)⟩,⟨⟨Z368,Z3996,Z368,Z368⟩,(R u56 Z1167 56),(R u53 (R u45 Z1866 45) 53),Z3231⟩,⟨⟨Z553,Z4115,Z553,Z553⟩,Z1383,Z2170,Z3436⟩,⟨Z735,Z1508,(R u62 (R u45 Z2337 45) 62),Z3645⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3913,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1003,Z1698,(R u53 Z2712 53)⟩,⟨⟨Z434,(R Z4029 u60 60),Z434,Z434⟩,(R u57 Z1226 57),(R u7 Z1967 7),Z3300⟩,⟨Z579,Z1411,(R Z2221 u123 123),Z3498⟩,⟨Z786,Z1540,(R u45 Z2386 45),Z3715⟩⟩,⟨⟨⟨Z190,Z3948,Z190,Z190⟩,(R u6 Z1071 6),Z1777,(R u115 Z2849 115)⟩,⟨⟨Z481,Z4052,Z481,Z481⟩,(R (R Z1317 u89 89) u122 122),(R u56 Z2017 56),Z3331⟩,⟨(R u70 Z661 70),Z1428,Z2254,Z3563⟩,⟨Z850,Z1564,Z2418,Z3762⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3980,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1122 7),(R Z1824 u52 52),Z3095⟩,⟨⟨Z519,Z4080,Z519,Z519⟩,Z1346,(R u121 (R u105 Z2106 105) 121),Z3384⟩,⟨(R u7 Z700 7),Z1482,Z2271,Z3596⟩,⟨(R Z922 u51 51),Z1590,Z2475,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3895,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z975 u52 52),Z1639,(R (R u115 Z2645 115) u123 123)⟩,⟨⟨(R u65 Z396 65),(R Z4010 u60 60),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1174,(R u6 Z1920 6),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z560,(R Z4129 u60 60),Z560,Z560⟩,Z1392,(R Z2191 u41 41),Z3443⟩,⟨Z749,Z1513,Z2342,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3919,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1009,(R u114 Z1722 114),(R (R (R u53 Z2722 53) u54 54) u61 61)⟩,⟨⟨Z443,Z4034,Z443,Z443⟩,Z1269,(R u7 Z1976 7),(R (R Z3316 u120 120) u126 126)⟩,⟨(R u45 Z599 45),Z1415,Z2227,Z3505⟩,⟨(R u1 Z795 1),Z1545,Z2392,Z3721⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3953,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1089 70),(R u115 Z1786 115),(R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64)⟩,⟨⟨Z495,Z4062,Z495,Z495⟩,Z1322,(R u56 Z2025 56),Z3339⟩,⟨(R u70 Z670 70),Z1442,Z2258,Z3569⟩,⟨(R u114 Z875 114),Z1569,(R Z2434 u109 109),Z3803⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3984,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1130 7),Z1829,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z526,Z4090,Z526,Z526⟩,Z1365,(R Z2139 u41 41),Z3390⟩,⟨(R u7 Z706 7),Z1487,(R (R u45 (R Z2297 u41 41) 45) u61 61),Z3613⟩,⟨(R u115 Z928 115),(R Z1610 u64 64),Z2486,Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z3902,Z35,Z35⟩,Z979,(R u1 Z1653 1),(R u115 (R u114 Z2677 114) 115)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z4016,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1184,(R u70 Z1946 70),Z3247⟩,⟨⟨Z564,(R Z4166 u60 60),Z564,Z564⟩,Z1403,Z2195,Z3469⟩,⟨Z760,(R Z1532 u126 126),Z2366,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3934 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u53 Z1022 53),(R u114 Z1736 114),Z2806⟩,⟨⟨Z459,Z4038,Z459,Z459⟩,(R Z1291 u58 58),(R u71 Z1991 71),Z3320⟩,⟨(R u6 Z635 6),Z1419,Z2234,Z3512⟩,⟨(R u1 Z811 1),Z1550,(R u45 Z2396 45),Z3733⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3959,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1097 70),Z1800,(R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64)⟩,⟨⟨Z501,Z4066,Z501,Z501⟩,Z1334,Z2042,Z3359⟩,⟨(R u70 Z677 70),(R Z1453 u61 61),Z2262,Z3575⟩,⟨(R u114 Z886 114),Z1573,Z2450,Z3827⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3988,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1144 71),Z1846,(R Z3103 u123 123)⟩,⟨⟨Z533,(R Z4099 u60 60),Z533,Z533⟩,(R Z1373 u123 123),(R Z2143 u58 58),Z3417⟩,⟨(R u71 Z720 71),Z1492,Z2329,Z3617⟩,⟨(R u115 Z937 115),Z1617,(R u114 Z2583 114),Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
