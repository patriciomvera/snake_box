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
private def s2339279 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16040911055) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 3211535) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548349) (lf 102266661453876) (lf 1548349) (lf 1548349)) (lf 14832853197)) (node (node (lf 647185) (lf 8121147495) (lf 647185) (lf 647185)) (node (lf 11879686309) (lf 3391859) (lf 11879686309) (lf 11879686309)) (node (lf 1564847) (lf 136351925076026) (lf 1564847) (lf 1564847)) (lf 1925347)) (node (node (lf 29139004497941) (lf 8389615675) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 15704342533) (lf 12148170899) (lf 12148170899)) (node (lf 129207314784459) (lf 136355146301546) (lf 129207314784459) (lf 129207314784459)) (lf 62129454243913)) (node (node (lf 10537361557) (lf 139104999932092) (lf 10537361557) (lf 10537361557)) (node (lf 66524279136309) (lf 16643981329) (lf 66524279136309) (lf 66524279136309)) (lf 6107586579) (lf 68727060930667))) (node (node (node (lf 303109) (lf 111225898279995991730552880) (lf 303109) (lf 303109)) (node (lf 12148121765) (lf 3391797) (lf 12148121765) (lf 12148121765)) (node (lf 68723570810925) (lf 12080513076) (lf 68723570810925) (lf 68723570810925)) (lf 1810589)) (node (node (lf 139273) (lf 113643749955258445950943320) (lf 139273) (lf 139273)) (node (lf 11879702699) (lf 3424633) (lf 11879702699) (lf 11879702699)) (node (lf 12819308705) (lf 917576) (lf 12819308705) (lf 12819308705)) (lf 15638225093)) (node (node (lf 12147957909) (lf 2056427) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025198314593337364) (lf 15704342535) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7315628109) (lf 138555109113976) (lf 7315628109) (lf 7315628109)) (lf 66528037642313)) (node (node (lf 1319071) (lf 2048190) (lf 1319071) (lf 1319071)) (node (lf 66524279119897) (lf 119856968712216) (lf 66524279119897) (lf 66524279119897)) (lf 1605780) (lf 68727060930605))) (node (node (node (lf 368657) (lf 111830139851395718072385586) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582280) (lf 3391803) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12685058205) (lf 14630469686) (lf 12685058205) (lf 12685058205)) (lf 1802448)) (node (node (lf 1319057) (lf 113643749955258445145505848) (lf 1319057) (lf 1319057)) (node (lf 11215841098488869093392) (lf 3187075) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103366442483872) (lf 128657491050586) (lf 103366442483872) (lf 103366442483872)) (lf 129757540286628)) (node (node (lf 12416458905) (lf 16846119099) (lf 12416458905) (lf 12416458905)) (node (lf 828761849185206420) (lf 12080021521) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906480325) (lf 15638257833)) (node (node (lf 1319071) (lf 3162371) (lf 1319071) (lf 1319071)) (node (lf 16711622837) (lf 98967321215016) (lf 16711622837) (lf 16711622837)) (lf 51133398212635) (lf 16980484269))) (node (node (node (lf 1679533) (lf 16779067570) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 3391851) (lf 129205167055019) (lf 129205167055019)) (node (lf 139100905971885) (lf 119859250413626) (lf 139100905971885) (lf 139100905971885)) (lf 7181492323)) (node (node (lf 10403094675) (lf 2039992) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 3383707) (lf 3959857203) (lf 3959857203)) (node (lf 1679557) (lf 15435956326) (lf 1679557) (lf 1679557)) (lf 15638257831)) (node (node (lf 120409073868947) (lf 114852675792889672658288700) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437512781245968695334) (lf 589841) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 1695947) (lf 109412288176133265261412394)) (node (node (lf 2885984291) (lf 3482023) (lf 2885984291) (lf 2885984291)) (node (lf 16711622825) (lf 126455112319016) (lf 16711622825) (lf 16711622825)) (lf 1810525) (lf 61030076833839)))) (node (node (node (node (lf 1597587) (lf 16040911023) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 3490073) (lf 11611185315) (lf 11611185315)) (node (lf 33539064504349) (lf 12080185396) (lf 33539064504349) (lf 33539064504349)) (lf 14832853149)) (node (node (lf 9961593105864873607174) (lf 8121147447) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906250925) (lf 3252619) (lf 15906250925) (lf 15906250925)) (node (lf 1564831) (lf 138550948364346) (lf 1564831) (lf 1564831)) (lf 1859779)) (node (node (lf 10268876947) (lf 8255266907) (lf 10268876947) (lf 10268876947)) (node (lf 12550824099) (lf 917509) (lf 12550824099) (lf 12550824099)) (node (lf 129207314800843) (lf 138554169589866) (lf 129207314800843) (lf 129207314800843)) (lf 62129454243881)) (node (node (lf 14832345243) (lf 139104060407996) (lf 14832345243) (lf 14832345243)) (node (lf 66524279136297) (lf 16912449553) (lf 66524279136297) (lf 66524279136297)) (lf 14832672917) (lf 68726792478797))) (node (node (node (lf 1220741) (lf 111225898279994892218925104) (lf 1220741) (lf 1220741)) (node (lf 56628540153895) (lf 3359031) (lf 56628540153895) (lf 56628540153895)) (node (lf 68723570810909) (lf 136351522422836) (lf 68723570810909) (lf 68723570810909)) (lf 16980353229)) (node (node (lf 270353) (lf 113643749955258445950943288) (lf 270353) (lf 270353)) (node (lf 12819243183) (lf 3449251) (lf 12819243183) (lf 12819243183)) (node (lf 104466222612640) (lf 16643981384) (lf 104466222612640) (lf 104466222612640)) (lf 129757943185604)) (node (node (lf 12147990677) (lf 2056411) (lf 12147990677) (lf 12147990677)) (node (lf 93091568007182266614972436) (lf 917511) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 14832738507) (lf 66528037642281)) (node (node (lf 1302683) (lf 1949886) (lf 1302683) (lf 1302683)) (node (lf 66524279021593) (lf 10201464856) (lf 66524279021593) (lf 66524279021593)) (lf 14765555860) (lf 15906726093))) (node (node (node (lf 630801) (lf 2056419) (lf 630801) (lf 630801)) (node (lf 89464347826477860678565896) (lf 3514795) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 16980091061) (lf 15435874358) (lf 16980091061) (lf 16980091061)) (lf 14765654176)) (node (node (lf 1450129) (lf 113643749955257345633878072) (lf 1450129) (lf 1450129)) (node (lf 11879686313) (lf 3391869) (lf 11879686313) (lf 11879686313)) (node (lf 13624713411) (lf 14630649946) (lf 13624713411) (lf 13624713411)) (lf 13208400242012188368994)) (node (node (lf 50031738724379) (lf 2072701) (lf 50031738724379) (lf 50031738724379)) (node (lf 846776247694688404) (lf 442385) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906611405) (lf 16712016041)) (node (node (lf 1319069) (lf 3219847) (lf 1319069) (lf 1319069)) (node (lf 101716973658265) (lf 11274731560) (lf 101716973658265) (lf 101716973658265)) (lf 137453719216330) (lf 1135037413930401964))) (node (node (node (lf 918828892453732484) (lf 8389599349) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3020251173) (lf 3441009) (lf 3020251173) (lf 3020251173)) (node (lf 9298010295745849426076) (lf 126456320278586) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 7181459523)) (node (node (lf 1269907) (lf 2056315) (lf 1269907) (lf 1269907)) (node (lf 3959873587) (lf 12482723845) (lf 3959873587) (lf 3959873587)) (node (lf 1892547) (lf 136354877866086) (lf 1892547) (lf 1892547)) (lf 1071984270166999206)) (node (node (lf 837756402579759250) (lf 114852565098911132447113276) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515577) (lf 15435874321) (lf 1515577) (lf 1515577)) (lf 1958095) (lf 9224444023324234498250)) (node (node (lf 8338730055520019054755) (lf 3178765) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 94905178124558541550665770) (lf 11275206696) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 68725718605901) (lf 16040943847)))) (node (node (node (node (lf 106663500726404) (lf 111225898279995991999184976) (lf 106663500726404) (lf 106663500726404)) (node (lf 99517413531813) (lf 3457321) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570860085) (lf 119858847760436) (lf 68723570860085) (lf 68723570860085)) (lf 1810637)) (node (node (lf 1695903) (lf 7986798647) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 3375481) (lf 15906218149) (lf 15906218149)) (node (lf 12819325103) (lf 14630469704) (lf 12819325103) (lf 12819325103)) (lf 1859747)) (node (node (lf 12147925139) (lf 8255135803) (lf 12147925139) (lf 12147925139)) (node (lf 12550824083) (lf 16643981317) (lf 12550824083) (lf 12550824083)) (node (lf 1053955576194228418) (lf 16643981424) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 66527500755017)) (node (node (lf 12684861589) (lf 2048238) (lf 12684861589) (lf 12684861589)) (node (lf 66524279136281) (lf 98966247473176) (lf 66524279136281) (lf 66524279136281)) (lf 1802436) (lf 68726792478765))) (node (node (node (lf 1613957) (lf 974965) (lf 1613957) (lf 1613957)) (node (lf 56628540203047) (lf 3408183) (lf 56628540203047) (lf 56628540203047)) (node (lf 12685107381) (lf 138550545711156) (lf 12685107381) (lf 12685107381)) (lf 16980353181)) (node (node (lf 401425) (lf 113643749955258445950812216) (lf 401425) (lf 401425)) (node (lf 12819226791) (lf 3473785) (lf 12819226791) (lf 12819226791)) (node (lf 104466222547104) (lf 16912449608) (lf 104466222547104) (lf 104466222547104)) (lf 129757943185572)) (node (node (lf 10604445842) (lf 2056379) (lf 10604445842) (lf 10604445842)) (node (lf 846777897163571364) (lf 10200743953) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027432133) (lf 66527500509225)) (node (node (lf 12819095707) (lf 16779165886) (lf 12819095707) (lf 12819095707)) (node (lf 12416622761) (lf 136349643374616) (lf 12416622761) (lf 12416622761)) (lf 66526426767385) (lf 15906726061))) (node (node (node (lf 9887797121271134814212) (lf 2056371) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218878664867) (lf 3408231) (lf 96218878664867) (lf 96218878664867)) (node (lf 16980091053) (lf 917558) (lf 16980091053) (lf 16980091053)) (lf 1802400)) (node (node (lf 1712273) (lf 2040040) (lf 1712273) (lf 1712273)) (node (lf 797232803100295312) (lf 3416479) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1663171) (lf 136354072559706) (lf 1663171) (lf 1663171)) (lf 108203214782563847118798886)) (node (node (lf 50031738707987) (lf 114852675792889672658419804) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 1187894) (lf 846777897163456660) (lf 846777897163456660)) (lf 1712335) (lf 59930565173291)) (node (node (lf 1319065) (lf 3227907) (lf 1319065) (lf 1319065)) (node (lf 136901614280857) (lf 102265856147496) (lf 136901614280857) (lf 136901614280857)) (lf 137453719216282) (lf 1957999))) (node (node (node (lf 253969) (lf 8121131061) (lf 253969) (lf 253969)) (node (lf 11879686315) (lf 3457393) (lf 11879686315) (lf 11879686315)) (node (lf 1564735) (lf 128655343566906) (lf 1564735) (lf 1564735)) (lf 7181459491)) (node (node (lf 1220629) (lf 8389615723) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 14630469637) (lf 12550840499) (lf 12550840499)) (node (lf 1892559) (lf 138553901154406) (lf 1892559) (lf 1892559)) (lf 1908841)) (node (node (lf 6241361941) (lf 139105000063196) (lf 6241361941) (lf 6241361941)) (node (lf 31339772813353) (lf 15704342545) (lf 31339772813353) (lf 31339772813353)) (lf 114912791199888) (lf 9224444022773874507946)) (node (node (lf 1351717) (lf 3195149) (lf 1351717) (lf 1351717)) (node (lf 94905178115550791936065562) (lf 136350717116456) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 68725718605853) (lf 16040943823)))) (node (node (node (node (lf 172037) (lf 111225898279995991999184944) (lf 172037) (lf 172037)) (node (lf 12148088997) (lf 3211569) (lf 12148088997) (lf 12148088997)) (node (lf 68723570860077) (lf 128654940913716) (lf 68723570860077) (lf 68723570860077)) (lf 2072797)) (node (node (lf 113261375897744) (lf 2039929) (lf 113261375897744) (lf 113261375897744)) (node (lf 15906349229) (lf 3408249) (lf 15906349229) (lf 15906349229)) (node (lf 12819325087) (lf 15435874376) (lf 12819325087) (lf 12819325087)) (lf 15772475619)) (node (node (lf 10537345173) (lf 2072827) (lf 10537345173) (lf 10537345173)) (node (lf 93091568025198314593337380) (lf 15435874311) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241787981) (lf 16912449648) (lf 6241787981) (lf 6241787981)) (lf 66527500754985)) (node (node (lf 14832607389) (lf 16779165886) (lf 14832607389) (lf 14832607389)) (node (lf 66524279119913) (lf 10200989720) (lf 66524279119913) (lf 66524279119913)) (lf 1802388) (lf 68727060930637))) (node (node (node (lf 237585) (lf 1007715) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 3473719) (lf 1384489) (lf 1384489)) (node (lf 12685058221) (lf 12482723894) (lf 12685058221) (lf 12685058221)) (lf 16980353181)) (node (node (lf 663569) (lf 113643491687329514818043960) (lf 663569) (lf 663569)) (node (lf 16040583343) (lf 3506553) (lf 16040583343) (lf 16040583343)) (node (lf 104465954111648) (lf 126458467762266) (lf 104465954111648) (lf 104465954111648)) (lf 127558517031076)) (node (node (lf 10330573028833030774792) (lf 16846250203) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 846777897163571348) (lf 11274616849) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832771277) (lf 16712016103)) (node (node (lf 1564831) (lf 70926889590897) (lf 1564831) (lf 1564831)) (node (lf 12416622745) (lf 138548666662936) (lf 12416622745) (lf 12416622745)) (lf 51133398278171) (lf 16980484301))) (node (node (node (lf 1679517) (lf 1859763) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 3457383) (lf 129204227498147) (lf 129204227498147)) (node (lf 16980091037) (lf 16643981366) (lf 16980091037) (lf 16980091037)) (lf 1704096)) (node (node (lf 1220755) (lf 16712007864) (lf 1220755) (lf 1220755)) (node (lf 3691421747) (lf 3441021) (lf 3691421747) (lf 3691421747)) (node (lf 1614019) (lf 138553095848026) (lf 1614019) (lf 1614019)) (lf 13208400238713586335782)) (node (node (lf 120409073885339) (lf 114852675792889672658419772) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437512784544570728498) (lf 12482723857) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 16040730831) (lf 109411845445267746617638954)) (node (node (lf 2617548835) (lf 3449251) (lf 2617548835) (lf 2617548835)) (node (lf 12416524441) (lf 119858042454056) (lf 12416524441) (lf 12416524441)) (lf 137453651968154) (lf 62129856929895))) (node (node (node (lf 385041) (lf 8389566517) (lf 385041) (lf 385041)) (node (lf 15906218155) (lf 3482023) (lf 15906218155) (lf 15906218155)) (node (lf 1564859) (lf 12483166266) (lf 1564859) (lf 1564859)) (lf 1892579)) (node (node (lf 29138736029715) (lf 8389615707) (lf 29138736029715) (lf 29138736029715)) (node (lf 12148170915) (lf 15435874309) (lf 12148170915) (lf 12148170915)) (node (lf 15436726466) (lf 15704391786) (lf 15436726466) (lf 15436726466)) (lf 66528037642343)) (node (node (lf 6241624093) (lf 139105000063164) (lf 6241624093) (lf 6241624093)) (node (lf 31339772813337) (lf 917521) (lf 31339772813337) (lf 31339772813337)) (lf 6107586627) (lf 1941613)) (node (node (lf 29139809902627) (lf 3244301) (lf 29139809902627) (lf 29139809902627)) (node (lf 9224227824150620029098) (lf 12080037940) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1810651) (lf 16040943791)))))
set_option maxRecDepth 65536 in
private def p2339279 : Prog := (q (q (q (q (q (q (q (q (w 0xd2e0df82210455 0x836119820d0461 0xa2a118c14302e5 0xac413d42338572) (w 0x9c6000801504e2 0x9f213dc1f70369 0xa0400a827384e6 0x16602c817484fb)) (q (w 0xa5a140c12704d9 0xa3e147828b853e 0x9a14bc2b5054d 0x56c01340af815e) (w 0x56c05742b18406 0x2e408280c6815f 0xae610e822e818f 0xa221a6c11304bd))) (q (q (w 0x73c11a4297852e 0xd3e14f82ac846b 0xa6e15482ab0535 0x5d208ac1150035) (w 0xd3c14242ab82fe 0x32e05c80ca869f 0xa9c159c2b50565 0x3e411b435184b2)) (q (w 0xd4e0f8801a81f3 0x6d213cc2790509 0x8b2142c2ad0516 0x86c1164355843a) (w 0x9de13b82a886af 0xa22141c2930505 0x3c411c4289856a 0x2b6056802681e3)))) (q (q (q (w 0x24003821d0195 0x260898260800f 0x32e05e810d0199 0x4b207ac0f50471) (w 0x6ba037c06900de 0xd40cb412d833e 0x48c05740318062 0x452149c26504d2)) (q (w 0xd4c12e825f031a 0x62c0f7825c84bf 0x45212fc25f0553 0x1040644115822e) (w 0x45e05b80d68083 0x972011c27d0045 0x114069425d848e 0x7dc0cc81b284fb))) (q (q (w 0xde01b804c8367 0xd66120810504b1 0x9521adc2a70695 0xd521aec23d03c2) (w 0x7440d7435581d2 0xa721afc19f010e 0x5b4106429d853e 0xd860fd8264853f)) (q (w 0xd8e05c80b7061d 0x2e005800d02d1 0xc62006c2a10421 0x63400d4211849a) (w 0x77c105418b8316 0x32e04380ca8543 0x2c400a8273050d 0x8f40f082568163))))) (q (q (q (q (w 0xa1e15a829884e7 0x2d2108c24b0421 0xd40ae40338066 0x2d61268280806b) (w 0x8c2065c0ed0195 0x87c063415d849e 0x8c610f8358818f 0x207cc1d301f1)) (q (w 0x9fc00a400184ea 0x74e15a8290802b 0x2006c2b50019 0x27c0ee40018546) (w 0x90418c41db83b6 0x30410c41dd847e 0x8fc11e833084eb 0x12c08880ce847b))) (q (q (w 0xbc407082f2819f 0x38c07382fe847f 0x154138423f847e 0x66c0af800c80ab) (w 0xb6c16380228337 0xa060b0800084ff 0x6860d081ed0361 0x24e014802d0125)) (q (w 0x9c2148c13702c9 0x40c020407f80fe 0x7a412b40418172 0x8aa083c1070207) (w 0x61c0b341e98396 0x7be0f7835284e3 0x826017802d0411 0x6520c6c18d04c1)))) (q (q (q (w 0xa5c064426180ea 0x9ee0cc827a852f 0x8aa14cc0870359 0x6a102c2050536) (w 0xa4a0f5c1ed03d6 0x43407f41ed842a 0xa8e08980d281ff 0x22c071828503d1)) (q (w 0x48c1344285844a 0x40e0848102856b 0x99a03fc08100fd 0x2c00d408183f6) (w 0x42600581148037 0x62a08ac00b04bd 0x2c002418b8016 0x7ae00581ea800b))) (q (q (w 0x9a005c00b03dd 0x48413341ef85aa 0x57c140425f8406 0x54c033801a82bf) (w 0x194053801a8503 0x202032c0d1019a 0x1240b340818492 0x73e0e78236858f)) (q (w 0x36209ac135027d 0x91c00440b7816e 0x36612682188013 0x8de10f810504ad) (w 0x2b216ac0c30431 0xc401340ad8062 0x4d60ac8134804f 0x66a0acc241046d)))))) (q (q (q (q (q (w 0x904083419b8486 0x40e10f8102820f 0xa1211bc2bf04fd 0x7fc133427f838e) (w 0xa160fe826484cf 0x16a149c0310525 0x52c0a2403b8076 0xc0405d82fe8297)) (q (w 0xafe03a81968177 0xea16dc0e505fd 0x80c136403b80d6 0x6140c4801a85e3) (w 0x18c01d42f38062 0x29c05280d480c7 0x65c0a7803486a7 0x62c0f9414f832a))) (q (q (w 0x29406941f38062 0x60c0c0801a814b 0x47c13441818062 0x6e018801a8307) (w 0xac2057c031015d 0xc408442b18062 0x45601881148213 0x7b20c5c0310315)) (q (w 0xc40f541ed8062 0x2e018800a83d7 0xa02032c03100c9 0x61c12e40318062) (w 0x884111831284bb 0xa0612382688443 0x5cc02b81410035 0x43c00d405782ea)))) (q (q (q (w 0xbcc0b341118222 0x28605080328283 0x592189c0350325 0x9b21acc01b0272) (w 0x4ec002426d8496 0xd9e123821886cb 0x9aa029c05300a9 0x15609082210406)) (q (w 0x7ba06ac08501a9 0x15602a8221027a 0x940f7c069029d 0x1561118055004b) (w 0x15407481c5045d 0x4560c681148443 0x46e00b80190235 0x6d20c6c1f704fd))) (q (q (w 0x18402d41b58332 0x494093802680b7 0xd2410e830c80c3 0x86c10f830a824f) (w 0x16a093c1270447 0x22c13d40398072 0x4ce099800480b7 0x34a003c0070575)) (q (w 0xe40b3427b8222 0x9f215dc24b02ea 0x5ca13ec1110182 0x16612880590266) (w 0x4ce184835d060d 0xc1e05f80c10009 0x3f205dc3630175 0x214066435d820a))))) (q (q (q (q (w 0x38407482e6810b 0x87414b822a81d3 0x92c0358174852f 0x9041ae42bb8576) (w 0x6360cc818c85cf 0x9ea15dc17f0575 0x16415d427b860e 0xaec12881a905aa)) (q (w 0x89418b405982fe 0xd1a0d4c0550676 0x15a128c3430366 0x4c202bc24f0302) (w 0x45a07bc0f700ea 0x76c02b411781c2 0x1b401c40578286 0x9a01cc17502d6))) (q (q (w 0x50e09081238246 0x5ae0f880830361 0x18e0b9806302ed 0xcf20c0c0dd0615) (w 0xd0a0edc33904de 0xc8a0f8c33f04de 0x132127c31f04de 0x2340da40038006)) (q (w 0x29c018408d83f2 0x5ae0d2816a8063 0x8aa0dac0550451 0x15411641f980aa) (w 0x8ae02a822e8453 0xae2116c05506ad 0x1541aa422f80aa 0x54e0a981f28573)))) (q (q (q (w 0x45a0f9c0b905cd 0x1540f4411780aa 0x8860b6822083d3 0xa5a02dc22500b5) (w 0x154102429780aa 0x4541548108840b 0x45610e82208213 0x99a02dc1c300b5)) (q (w 0x4d40b941c38242 0x5dc0a58174826b 0xb2416e80228297 0x5540cb40238582) (w 0x2b405781ba82e7 0x2be09282f0815b 0x5140a580170075 0x83c0eb401780c6))) (q (q (w 0x5c030826c8077 0x1ac09e813b0562 0x9a00bc24b0556 0x92c0578057016a) (w 0x2b202bc1fb034e 0x5d401c806d00b2 0x2040d3824b02ba 0x5e00b805702fe)) (q (w 0xe60df81c9064d 0x15e0d280830359 0x5c125817f0269 0x4840ff826a802f) (w 0xee01d81d880b3 0xb92030c19f01b1 0x292031c0e905b6 0xa3c02d40318062))))))) (q (q (q (q (q (q (w 0x78c0f2801480b7 0x1b60cf821880d7 0x20608880d50035 0x60a041c0850035) (w 0xd440fc4085849a 0x2b605f8364814b 0x2be186826f0611 0xad40e18285004d)) (q (w 0xce04e8032816b 0x2fc002813706bd 0x444041409d8182 0xd7a041c0ed019e) (w 0x20e04e808302a2 0x67c03682750159 0x12c0c4816680db 0x22409c801a813b))) (q (q (w 0x54a056c1ad0356 0x1ea018c1670062 0x27c1b2807b8372 0x9c0348192813f) (w 0x1ec04a813d006a 0x8540228163000a 0xd62034c27b0032 0x25c03d409585e6)) (q (w 0x6b409b827d000a 0x640cf81eb0342 0x85404e80950112 0x67c034407b80da) (w 0x27404a80890032 0x13200cc13700da 0x28c053804500de 0x67c00c80ad0062)))) (q (q (q (w 0x1b410a809d012a 0x11404f401980f6 0x640b481af0362 0x2540368089042a) (w 0x9a00cc19f013a 0x54403240318242 0x1360cf812d035a 0x19615b827703f1)) (q (w 0x422034c0c50009 0x7fc013406d848e 0x90c19b407b83fa 0x62a04bc23d0686) (w 0x24077834d06a6 0x282004c2470092 0x30c034409f8156 0x4c404f812a80d3))) (q (q (w 0x28612480b4813f 0x99413481fd0245 0x62403981948147 0x10e021800480e7) (w 0x232002c0450009 0x86c0524045844a 0xd60aa8034811b 0x2c04a80570085)) (q (w 0x9c40c380470522 0x11e04182988087 0x15e191801703b9 0x2da002c1a30009) (w 0x894050831d00b6 0x37418f831b0116 0x3e417a830f0602 0x53401a405b81e2))))) (q (q (q (q (w 0x16e11a805a806b 0x992052c2f304c1 0xc09f40ab849a 0x4a4038826b02b6) (w 0x53a001c239046a 0xe001807182e6 0x8e4001805100e1 0x14600582628007)) (q (w 0x58c0d8816b0009 0x62c044818f0016 0xc1c09b81b0800b 0x22400280d3042e) (w 0x4640c7818b0016 0x1a403040058316 0x18613782728017 0x82a034c19f0531))) (q (q (w 0x2d60da80ad8536 0xb7a032c06504a9 0xacc11880b784de 0x30607082d2817f) (w 0x2e4064803d02cd 0x3041448105043e 0x59a05fc0bf02f2 0xb82060c25902f2)) (q (w 0x2fe05f80c38006 0x7ca029c05301f9 0x1e60b7815f00f2 0x74c0cd81d500a5) (w 0x14e120819d03ca 0x2e402980790019 0x74c1208105043e 0x5f40358149017e)))) (q (q (q (w 0x41410f815904b2 0x31605f82b30482 0x74414581b703b5 0x57c17d82ad00ee) (w 0x6f4035807f045e 0xbac0d6804102da 0x1c414980750426 0x14c00681610652)) (q (w 0x90412981df03c6 0x2e403e819b017e 0xccc14480c7018a 0x18416182cb002e) (w 0x15410f81050566 0xfc13082ea8083 0x1e4006819d0002 0x87c0cd81d30482))) (q (q (w 0x5e416182cb0172 0x9aa000c0170666 0x4740b8803b03ea 0x5404d80fb01fa) (w 0x96c0bd817d0002 0x2e406380c90082 0xa1c0e982890482 0xccc1618055017e)) (q (w 0x87c08282b300c2 0x38418a4001802e 0x41410f80610002 0x98407440018566) (w 0xc54137825902f2 0x302006c21f01c2 0x94c02c801583e2 0x400680c9007a)))))) (q (q (q (q (q (w 0x87c05c82410566 0x5201dc289020a 0x34064803d04a6 0x2e412082b30002) (w 0x61448105043e 0x9a006c2490145 0x34000401583fa 0x9241b040018076)) (q (w 0x64401a8164801b 0x78412d803582f2 0x87c1a280a10682 0x41598241020a) (w 0x124166403b8006 0xfe1a78092807b 0x73a020c1cb03d2 0x2b40f4405381b6))) (q (q (w 0x6b414e82a080b3 0x1040f4807d055a 0x106016802f0396 0xb7a01fc03f03f1) (w 0x9cc16f40618396 0xacc035c0d30202 0x8c10d81f9054e 0x4c00f800f003a)) (q (w 0xb8a03bc0110042 0x3403b80798546 0x2dc03c407780c2 0xb6203bc07700ff) (w 0x5b401e409382da 0x1de03b82d9007b 0x1dc04dc0e305a5 0x28e07780d080ef)))) (q (q (q (w 0x3c00e806b0045 0x440108013003e 0x8b415382b30436 0xb340758077001a) (w 0x1ae03c807f0146 0x44c025800500a1 0x78405a400580d6 0xb401781bd05be)) (q (w 0x10416f404b8436 0x2dc025804d01b6 0x740068023033e 0x84009801f001e) (w 0xb8c10d80770022 0x162002c0c3000a 0xbc0e581e104de 0x12e16f8041805a))) (q (q (w 0x39c10e806d05c6 0x14168823505c2 0x3c00e800d0046 0x440108013003e) (w 0x9bc03682e2800b 0x86c1b382e2809b 0x1403e809b007e 0x1616c81cd033e)) (q (w 0x1401fc04d05bd 0x1411a82e0800b 0x26c02982e0800b 0x14e07a82e080a3) (w 0xa0c014802b009d 0xabc026820c80b3 0x24c030805100b2 0xb7c07882e1059a))))) (q (q (q (q (w 0x8c10d804a80b3 0x4c00f800f003a 0x3402880110042 0x12c00482e28097) (w 0x2602c805300b2 0x8c020810905c5 0x7c007801d001a 0x85400880210026)) (q (w 0xb8410e8051000a 0xb7c00482d1046a 0x24404582d2800b 0xa41a582ad04f2) (w 0x1411b81c7005a 0x44010800f0026 0x9bc10d801d003e 0xb8404d800305c2))) (q (q (w 0xb7c03682e30006 0x2740c28080800b 0x384168803d058e 0xb640b682cd05a6) (w 0x2606d8005059e 0x784006c0a105b9 0x1b4171821b016a 0xb640e4802d005e)) (q (w 0x2600482df009a 0xa7410481f70019 0x714004820d055a 0x4c11b82df05b2) (w 0x7c0088021001e 0x1d4038400d803a 0x340b682cd001f 0x20c034400d85b2)))) (q (q (q (w 0xae414f82d1037a 0x5b40048005059e 0xabc141804e8023 0x24014802b0022) (w 0x4616c816d001a 0x49c0fc81c905bd 0x89c0cf8043008e 0x1416782d90012)) (q (w 0x260068011059a 0xb4405f800b05ad 0x67c021804705c6 0xb3c09d8009054e) (w 0x44166800d000a 0x14167800d03a2 0x7dc1024005807e 0x140614009837e))) (q (q (w 0x7741228336800b 0xac4018826a8017 0x2a4019400d804a 0x2e00580568023) (w 0xc5a002c0050161 0x4e11f82fd0302 0x3fa00ec0f301a9 0x854132401f817a)) (q (w 0x8440c183188043 0x1bc00a4023802e 0x7c04c801104d6 0x92408f80cb021a) (w 0x5607083108023 0x7e0018335060a 0x72014c005040d 0xba40248141021e)))))))) (q (q (q (q (q (q (w 0xc19a831101ca 0x38c188401d803e 0xc19a801d05ee 0x7e0368336803b) (w 0x460ee80110479 0x81c022805f0009 0xa2c0a38257020e 0x19413f82b3053a)) (q (w 0x240fb82a7055a 0x9bc10d834b037e 0x724192400583c2 0x9a004c003066a) (w 0x8412f82b50402 0x1d404f4021842a 0x840668019010e 0x8407780188043))) (q (q (w 0xa9c15982570202 0x26197800903f2 0x7410d82bd000a 0x44001833504de) (w 0x7c050833103c2 0x66400440058622 0x9bc00e821b000a 0x7840088003066a)) (q (w 0x8c00f80a10662 0xa3408b40058666 0x1418283370002 0x1b41888003066a) (w 0x9ac08e811f0632 0x80c0f780268003 0x8a000c0010402 0xa9c03683370076)))) (q (q (q (w 0xccc000832f0696 0xcd40028305043a 0x9bc00f40018006 0xc19a83330002) (w 0xc140018335002a 0xec1ad4001800a 0x2602d8320800b 0x2a000c0170001)) (q (w 0xad2005c0170156 0x2e005807b0476 0x2e0058017012d 0xbb2008c0030675) (w 0xc18540158006 0x66001832a802f 0xd1200ec0030691 0xc18b401f8006))) (q (q (w 0x8e00183408043 0x49a013c0030589 0xc111402b8006 0xbe00181a8805b) (w 0x42001c0030025 0x93c004401383b6 0xce05780168063 0x4ca003c007004d)) (q (w 0x86c0324027805a 0x28401a8026805b 0xa9c159830d0066 0x1b401540278502) (w 0xa9411980d68057 0xac00b80550456 0x5b400782e4806b 0x4741818017006a))))) (q (q (q (q (w 0xd604280bb05fe 0x9c140803303f1 0x9e0158017006a 0x9c18481c90605) (w 0x9e00b800f00c6 0xc7201ac0df0029 0x18a002c33f000a 0x3da010c021001e)) (q (w 0x5405280b3014e 0xc01380e101be 0xd400b40158042 0x50a010c02100c6) (w 0xd601082bf02aa 0x19c1898157057d 0x46c059801b04d6 0x36c01a812b025e))) (q (q (w 0x21401080750006 0xc00a825c8007 0xbd40c6830e8007 0x2a00ac31b063a) (w 0x17414b400b80da 0x6e005810b011a 0x2c0f3817b0059 0xb6036832c8043)) (q (w 0xd1a01ac06d0679 0x1b4177403d80da 0x106036830c807f 0x40a00ec06d0039) (w 0x1b4009400b8016 0xc603680308027 0xca021c06d04a1 0x5b4194403380da)))) (q (q (q (w 0xc7a023c00f05d6 0x8a4153803b010a 0xc18480470056 0x7840fb8028808f) (w 0xc3c0508005008a 0xa74145800b000e 0xab415982890076 0xd2c010801b054e)) (q (w 0x1605d802b037e 0xec153803903f1 0x23c00080050636 0xbe2000c0470056) (w 0x52002c1e90696 0x14153803b0142 0x9c023802b0002 0xca2000c003010a))) (q (q (w 0xe01d82a7022a 0xbac00180850061 0x9bc0198013001e 0xa2c02140018002) (w 0x4540164003855a 0xc020800f007e 0xd40df80550142 0x32000c001007a)) (q (w 0x60008003827a 0x1605081b30045 0xa5400281c10031 0x7404280090076) (w 0x44000801f002e 0x6001802f0002 0xdc044810f01a5 0x1cc0f68025012a)))))) (w 0x1001e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2339279 : (runProg 5 (evenMask 217) (s2339279,get4 s2339279 0) p2339279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h91 h96 h100 h106 h107 h112 h114 h120 h127
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u108 := (R u112 (R u107 (R u106 Z2250 106) 107) 112)
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u123 := (R u127 (R u121 (R u107 Z3037 107) 121) 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u99 := (R (R (R (R u107 (R Z2217 u105 105) 107) u108 108) u111 111) u123 123)
  have u75 := (R (R (R (R u107 (R Z2219 u105 105) 107) u108 108) u111 111) u123 123)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u11 := (R u75 Z474 75)
  have u35 := (R u99 Z1746 99)
  have good : Claims4 f s2339279 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u127 Z2849 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3384,Z856,Z856⟩,⟨Z1481,Z4049,Z1481,Z1481⟩,(R u106 Z2360 106)⟩,⟨⟨(R u7 Z287 7),(R u57 Z3001 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1095 70),Z3835,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨(R u127 (R u96 Z1569 96) 127),Z4087,(R u127 (R u96 Z1569 96) 127),(R u127 (R u96 Z1569 96) 127)⟩,(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z433,(R u57 Z3112 57),Z433,Z433⟩,⟨(R u121 Z1252 121),Z3929,(R u121 Z1252 121),(R u121 Z1252 121)⟩,⟨Z1886,Z4159,Z1886,Z1886⟩,Z2653⟩,⟨⟨(R u70 Z664 70),(R (R Z3207 u122 122) u128 128),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1379,Z4009,Z1379,Z1379⟩,(R u57 Z2083 57),Z2755⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2884,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u114 Z889 114),Z3564,(R u114 Z889 114),(R u114 Z889 114)⟩,⟨Z1499,(R Z4059 u120 120),Z1499,Z1499⟩,(R u112 (R u106 Z2368 106) 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3073,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1139 71),Z3860,(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨(R u96 Z1619 96),(R (R Z4109 u100 100) u120 120),(R u96 Z1619 96),(R u96 Z1619 96)⟩,(R u114 Z2570 114)⟩,⟨⟨(R u106 Z463 106),(R u127 (R u121 Z3142 121) 127),(R u106 Z463 106),(R u106 Z463 106)⟩,⟨Z1292,Z3969,Z1292,Z1292⟩,⟨(R u6 Z1925 6),Z4165,(R u6 Z1925 6),(R u6 Z1925 6)⟩,Z2664⟩,⟨⟨(R u75 (R u71 Z717 71) 75),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128),(R u75 (R u71 Z717 71) 75),(R u75 (R u71 Z717 71) 75)⟩,⟨Z1391,Z4023,Z1391,Z1391⟩,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z2768⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2929 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z976,Z3591,Z976,Z976⟩,⟨(R u96 Z1519 96),(R Z4068 u91 91),(R u96 Z1519 96),(R u96 Z1519 96)⟩,(R (R u112 (R (R Z2482 u108 108) u111 111) 112) u128 128)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3077,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1184 u32 32),Z3866,(R Z1184 u32 32),(R Z1184 u32 32)⟩,⟨(R (R u96 Z1639 96) u128 128),Z4135,(R (R u96 Z1639 96) u128 128),(R (R u96 Z1639 96) u128 128)⟩,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u75 Z559 75),(R u121 Z3150 121),(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R Z1319 u122 122),Z3983,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1950 70),(R u114 Z2677 114)⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z3317,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,⟨(R u96 Z1414 96),Z4032,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2285,(R u114 Z2797 114)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z3803,Z1045,Z1045⟩,⟨Z1525,Z4081,Z1525,Z1525⟩,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z399 65),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1223 57),Z3881,(R u57 Z1223 57),(R u57 Z1223 57)⟩,⟨(R u114 (R u106 Z1736 106) 114),(R Z4154 u120 120),(R u114 (R u106 Z1736 106) 114),(R u114 (R u106 Z1736 106) 114)⟩,(R u99 Z2630 99)⟩,⟨⟨Z625,Z3181,Z625,Z625⟩,⟨(R Z1346 u11 11),(R Z3991 u100 100),(R Z1346 u11 11),(R Z1346 u11 11)⟩,(R u99 (R u71 Z1997 71) 99),Z2724⟩,⟨⟨(R u1 Z798 1),Z3335,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u96 Z1419 96),Z4042,(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2329,Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u127 Z2850 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z878 114),Z3437,(R u114 Z878 114),(R u114 Z878 114)⟩,⟨Z1487,(R Z4051 u100 100),Z1487,Z1487⟩,(R u106 Z2362 106)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z3003 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1099 70),Z3854,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨(R u127 (R u96 Z1570 96) 127),Z4088,(R u127 (R u96 Z1570 96) 127),(R u127 (R u96 Z1570 96) 127)⟩,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨(R u106 Z451 106),(R u57 Z3122 57),(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u121 Z1260 121),(R Z3931 u120 120),(R u121 Z1260 121),(R u121 Z1260 121)⟩,⟨Z1892,Z4160,Z1892,Z1892⟩,Z2654⟩,⟨⟨(R u70 Z668 70),(R (R Z3210 u122 122) u128 128),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1384,Z4011,Z1384,Z1384⟩,(R u106 Z2161 106),Z2761⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2885,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z907,Z3572,Z907,Z907⟩,⟨Z1500,Z4060,Z1500,Z1500⟩,(R u112 Z2369 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3074,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1144 71),Z3861,(R u71 Z1144 71),(R u71 Z1144 71)⟩,⟨(R (R u96 Z1636 96) u128 128),(R Z4110 u100 100),(R (R u96 Z1636 96) u128 128),(R (R u96 Z1636 96) u128 128)⟩,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨(R u106 Z466 106),(R u127 (R u121 Z3143 121) 127),(R u106 Z466 106),(R u106 Z466 106)⟩,⟨Z1293,(R Z3971 u120 120),Z1293,Z1293⟩,(R u70 Z1940 70),Z2665⟩,⟨⟨(R u75 (R u71 Z723 71) 75),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128),(R u75 (R u71 Z723 71) 75),(R u75 (R u71 Z723 71) 75)⟩,⟨Z1395,(R Z4028 u120 120),Z1395,Z1395⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u114 Z2785 114)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z2939 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z977,Z3763,Z977,Z977⟩,⟨(R u96 Z1520 96),(R Z4071 u91 91),(R u96 Z1520 96),(R u96 Z1520 96)⟩,(R u112 (R (R Z2483 u108 108) u111 111) 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3078,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u96 Z1200 96),Z3874,(R u96 Z1200 96),(R u96 Z1200 96)⟩,⟨(R u65 Z1673 65),(R Z4136 u120 120),(R u65 Z1673 65),(R u65 Z1673 65)⟩,(R Z2615 u35 35)⟩,⟨⟨Z590,Z3158,Z590,Z590⟩,⟨(R Z1320 u122 122),(R Z3985 u91 91),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1951 70),(R u114 Z2688 114)⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z3320,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,⟨Z1415,(R Z4033 u91 91),Z1415,Z1415⟩,(R (R Z2323 u105 105) u111 111),(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2947 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1063 6),Z3828,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1532,Z4084,Z1532,Z1532⟩,(R u57 Z2505 57)⟩,⟨⟨(R u75 (R u65 Z405 65) 75),Z3105,(R u75 (R u65 Z405 65) 75),(R u75 (R u65 Z405 65) 75)⟩,⟨(R u57 Z1229 57),Z3911,(R u57 Z1229 57),(R u57 Z1229 57)⟩,⟨(R u107 (R u99 Z1786 99) 107),Z4155,(R u107 (R u99 Z1786 99) 107),(R u107 (R u99 Z1786 99) 107)⟩,(R Z2642 u123 123)⟩,⟨⟨(R Z627 u69 69),Z3183,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1375,Z4003,Z1375,Z1375⟩,(R u99 (R u71 Z2003 71) 99),Z2747⟩,⟨⟨Z840,Z3372,Z840,Z840⟩,⟨Z1450,(R Z4044 u120 120),Z1450,Z1450⟩,Z2337,(R u127 Z2843 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z2880,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z882,Z3512,Z882,Z882⟩,⟨Z1488,Z4054,Z1488,Z1488⟩,(R u112 (R u106 Z2366 106) 112)⟩,⟨⟨(R u71 Z312 71),(R u57 Z3014 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),Z3858,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R u127 Z1575 127),(R Z4104 u100 100),(R u127 Z1575 127),(R u127 Z1575 127)⟩,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R u106 Z457 106),(R u57 Z3124 57),(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R u121 Z1261 121),Z3933,(R u121 Z1261 121),(R u121 Z1261 121)⟩,⟨(R Z1901 u69 69),(R Z4162 u120 120),(R Z1901 u69 69),(R Z1901 u69 69)⟩,Z2655⟩,⟨⟨(R u70 Z676 70),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1385,Z4016,Z1385,Z1385⟩,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z2762⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2914 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z916,Z3574,Z916,Z916⟩,⟨(R u96 Z1508 96),Z4061,(R u96 Z1508 96),(R u96 Z1508 96)⟩,(R u112 Z2371 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3075,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1153 71),Z3862,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R (R u96 Z1637 96) u128 128),(R Z4111 u100 100),(R (R u96 Z1637 96) u128 128),(R (R u96 Z1637 96) u128 128)⟩,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨(R (R u75 (R Z521 u67 67) 75) u91 91),(R u127 (R u121 Z3144 121) 127),(R (R u75 (R Z521 u67 67) 75) u91 91),(R (R u75 (R Z521 u67 67) 75) u91 91)⟩,⟨(R Z1317 u122 122),Z3979,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1944 70),Z2667⟩,⟨⟨(R u71 Z726 71),(R u127 (R (R Z3263 u111 111) u123 123) 127),(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u96 Z1412 96),Z4029,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2243,(R u114 Z2786 114)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z2941 121),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1031,Z3786,Z1031,Z1031⟩,⟨(R u96 Z1522 96),(R (R Z4073 u91 91) u120 120),(R u96 Z1522 96),(R u96 Z1522 96)⟩,(R (R u112 (R (R Z2484 u108 108) u111 111) 112) u128 128)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1212 u120 120),Z3875,(R Z1212 u120 120),(R Z1212 u120 120)⟩,⟨(R u99 (R u65 Z1679 65) 99),Z4137,(R u99 (R u65 Z1679 65) 99),(R u99 (R u65 Z1679 65) 99)⟩,Z2616⟩,⟨⟨Z599,Z3179,Z599,Z599⟩,⟨(R Z1321 u122 122),(R Z3986 u91 91),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u99 (R u71 Z1991 71) 99),Z2707⟩,⟨⟨(R u112 (R u96 Z784 96) 112),Z3321,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,⟨Z1417,Z4034,Z1417,Z1417⟩,(R (R Z2325 u105 105) u111 111),Z2806⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2950 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1086 70),Z3829,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1534,Z4085,Z1534,Z1534⟩,(R u57 Z2506 57)⟩,⟨⟨Z421,(R u57 Z3110 57),Z421,Z421⟩,⟨(R u121 Z1249 121),Z3921,(R u121 Z1249 121),(R u121 Z1249 121)⟩,⟨(R u107 (R u99 Z1789 99) 107),Z4156,(R u107 (R u99 Z1789 99) 107),(R u107 (R u99 Z1789 99) 107)⟩,Z2647⟩,⟨⟨(R u6 Z651 6),(R (R Z3205 u122 122) u128 128),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1377,Z4005,Z1377,Z1377⟩,(R (R Z2060 u100 100) u120 120),Z2752⟩,⟨⟨Z845,Z3373,Z845,Z845⟩,⟨Z1453,Z4045,Z1453,Z1453⟩,Z2339,(R u127 Z2846 127)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2881,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u114 Z886 114),Z3546,(R u114 Z886 114),(R u114 Z886 114)⟩,⟨Z1490,Z4058,Z1490,Z1490⟩,(R u112 (R u106 Z2367 106) 112)⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3052,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R u70 Z1103 70),Z3859,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R u127 Z1576 127),(R Z4107 u100 100),(R u127 Z1576 127),(R u127 Z1576 127)⟩,(R u121 Z2525 121)⟩,⟨⟨(R u106 Z460 106),(R u127 (R u121 Z3132 121) 127),(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1291,Z3967,Z1291,Z1291⟩,⟨(R u6 Z1920 6),(R Z4163 u120 120),(R u6 Z1920 6),(R u6 Z1920 6)⟩,Z2656⟩,⟨⟨(R u70 Z679 70),(R (R u127 (R Z3259 u123 123) 127) u128 128),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1390,(R Z4017 u91 91),Z1390,Z1390⟩,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z2767⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z2923 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3577,Z951,Z951⟩,⟨(R u96 Z1518 96),(R Z4063 u91 91),(R u96 Z1518 96),(R u96 Z1518 96)⟩,(R u106 Z2374 106)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3076,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1156 71),Z3863,(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R (R u96 Z1638 96) u128 128),Z4134,(R (R u96 Z1638 96) u128 128),(R (R u96 Z1638 96) u128 128)⟩,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R Z552 u11 11),(R u121 Z3148 121),(R Z552 u11 11),(R Z552 u11 11)⟩,⟨(R Z1318 u122 122),Z3981,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1946 70),(R u114 Z2675 114)⟩,⟨⟨(R u75 (R u71 Z729 71) 75),Z3275,(R u75 (R u71 Z729 71) 75),(R u75 (R u71 Z729 71) 75)⟩,⟨(R u96 Z1413 96),Z4030,(R u96 Z1413 96),(R u96 Z1413 96)⟩,Z2283,(R u114 Z2796 114)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z2943 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,Z3789,Z1037,Z1037⟩,⟨(R u96 Z1523 96),(R Z4074 u91 91),(R u96 Z1523 96),(R u96 Z1523 96)⟩,(R (R u112 (R (R Z2486 u108 108) u111 111) 112) u128 128)⟩,⟨⟨(R u75 (R u65 Z396 65) 75),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u75 (R u65 Z396 65) 75),(R u75 (R u65 Z396 65) 75)⟩,⟨(R u57 Z1220 57),Z3876,(R u57 Z1220 57),(R u57 Z1220 57)⟩,⟨(R u114 (R u106 Z1727 106) 114),Z4138,(R u114 (R u106 Z1727 106) 114),(R u114 (R u106 Z1727 106) 114)⟩,(R Z2618 u35 35)⟩,⟨⟨Z616,Z3180,Z616,Z616⟩,⟨(R Z1345 u11 11),Z3987,(R Z1345 u11 11),(R Z1345 u11 11)⟩,(R u71 Z1994 71),Z2723⟩,⟨⟨(R u1 Z795 1),Z3333,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u96 Z1418 96),Z4039,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R (R Z2328 u105 105) u111 111),Z2807⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2953 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1093 70),Z3830,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R u127 (R u96 Z1564 96) 127),(R Z4086 u120 120),(R u127 (R u96 Z1564 96) 127),(R u127 (R u96 Z1564 96) 127)⟩,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z424,(R u57 Z3111 57),Z424,Z424⟩,⟨(R u121 Z1251 121),Z3927,(R u121 Z1251 121),(R u121 Z1251 121)⟩,⟨(R (R u99 (R Z1795 u67 67) 99) u100 100),(R Z4158 u120 120),(R (R u99 (R Z1795 u67 67) 99) u100 100),(R (R u99 (R Z1795 u67 67) 99) u100 100)⟩,Z2652⟩,⟨⟨(R u6 Z653 6),(R (R Z3206 u122 122) u128 128),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1378,(R Z4007 u120 120),Z1378,Z1378⟩,(R u57 Z2081 57),Z2753⟩,⟨⟨Z847,Z3375,Z847,Z847⟩,⟨Z1476,(R Z4048 u91 91),Z1476,Z1476⟩,(R u112 (R u106 Z2356 106) 112),(R u127 Z2847 127)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2339279 ok2339279)
