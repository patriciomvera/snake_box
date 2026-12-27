import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2477613 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3288719405) (lf 5704933395) (lf 3383707)) (node (lf 7748434236364146507923) (lf 35737953558553) (lf 136904298930329) (lf 3473749)) (node (lf 4093911069) (lf 851282596235411612) (lf 123710025212121) (lf 2031749)) (node (lf 11611218085) (lf 5704818755) (lf 2023543) (lf 117659824472116))) (node (node (lf 1613957) (lf 12550840499) (lf 102762974726248130400518164) (lf 3408153)) (node (lf 117110136348821) (lf 136901614280857) (lf 761933) (lf 3440993)) (node (lf 6375596059) (lf 69823216705567) (lf 15839297700) (lf 2031751)) (node (lf 101716168335525) (lf 5973270597) (lf 140754200477912) (lf 139650460008506))) (node (node (lf 1417373) (lf 93091568025198314593222676) (lf 103367511432038939215052822) (lf 3375413)) (node (lf 100615985488019) (lf 103916399583387) (lf 8523620447) (lf 3449251)) (node (lf 35736342732825) (lf 140200551866551) (lf 15906472108) (lf 14228267092)) (node (lf 95669055742114) (lf 14832771277) (lf 1720444884563509310) (lf 95669055742114))) (node (node (lf 401425) (lf 93696104703966975552176150) (lf 6510288983) (lf 3375425)) (node (lf 101715094462613) (lf 35738221977645) (lf 123710025162911) (lf 3539327)) (node (lf 87650737709102135901454371) (lf 141300197728433) (lf 974931) (lf 123155503644696)) (node (lf 3288719399) (lf 16040714443) (lf 141304358969537) (lf 3288719399)))) (node (node (node (lf 1335443) (lf 106114751783081) (lf 679955) (lf 3162383)) (node (lf 46731190509587) (lf 101717107974297) (lf 6376022091) (lf 3408215)) (node (lf 12684861595) (lf 35738356244527) (lf 141302345474209) (lf 10200743943)) (node (lf 1368103) (lf 14295802051) (lf 17114800375) (lf 102266795671606))) (node (node (lf 581639) (lf 12282388643) (lf 121510330671253) (lf 3522845)) (node (lf 1237015) (lf 136901614182553) (lf 53332555767837) (lf 3359083)) (node (lf 10805829783) (lf 96114251527134608588390430) (lf 16510730406) (lf 10201735192)) (node (lf 828755251310133384) (lf 1663051) (lf 140754200232120) (lf 16644571200))) (node (node (lf 9961593105864873607174) (lf 103915996881045) (lf 118211661586583) (lf 3522869)) (node (lf 6715326495144419672198) (lf 9224227824150619963546) (lf 69825498701903) (lf 3391869)) (node (lf 87046200935750735069642768) (lf 140200551833759) (lf 909359) (lf 15033573472)) (node (lf 3288703013) (lf 15906611405) (lf 141304358985951) (lf 3288703013))) (node (node (lf 1450129) (lf 101717107859607) (lf 53332287332377) (lf 3522881)) (node (lf 6789122479188201341064) (lf 4362575901) (lf 140202699579551) (lf 10200743941)) (node (lf 11476983971) (lf 9445602264933595545760) (lf 679987) (lf 12215189558)) (node (lf 7449600047) (lf 6510223439) (lf 141303889002688) (lf 7449600047)))) (node (node (node (lf 1089541) (lf 1466419) (lf 14430134467) (lf 3293455)) (node (lf 46732801155093) (lf 136902151184567) (lf 1558297154291384346) (lf 3539287)) (node (lf 12684861589) (lf 35738356211743) (lf 9445746397715736690848) (lf 12214255623)) (node (lf 11342766243) (lf 5839052867) (lf 2089207) (lf 123157516910646))) (node (node (lf 1630343) (lf 1482805) (lf 990909030104334484) (lf 3457315)) (node (lf 47832446984211) (lf 9150449853405433495704) (lf 6241820701) (lf 3457393)) (node (lf 12819095703) (lf 140200686117051) (lf 7449894987) (lf 12080783412)) (node (lf 25841543503907) (lf 614467) (lf 25502318652) (lf 16644735060))) (node (node (lf 1302663) (lf 846776247694688404) (lf 9076798002144061571222) (lf 3506487)) (node (lf 18143619768341) (lf 35738222026805) (lf 6376054815) (lf 3506557)) (node (lf 123708011454617) (lf 11806208975238779568176) (lf 17114718383) (lf 17046839422)) (node (lf 11611234469) (lf 6375989323) (lf 140204578824415) (lf 11611234469))) (node (node (lf 1812111379) (lf 9076653869361651925158) (lf 136903762043093) (lf 3408201)) (node (lf 7969822190145161576584) (lf 106115557187765) (lf 1843297) (lf 12214255621)) (node (lf 29140078338083) (lf 97322144410151951708749891) (lf 2023603) (lf 14362673238)) (node (lf 16040468655) (lf 6510223437) (lf 3219847) (lf 16040468655)))) (node (node (node (lf 565253) (lf 3959873587) (lf 102762974726248130400632900) (lf 3162391)) (node (lf 117108525670547) (lf 106115288703145) (lf 6510321741) (lf 3277151)) (node (lf 2214846487) (lf 34638576148527) (lf 15906414757) (lf 14362001415)) (node (lf 11745419427) (lf 14430036163) (lf 2023607) (lf 116560715481146))) (node (node (lf 9887797121271134814212) (lf 93091568025198314593337380) (lf 103367511432038939215151174) (lf 3211559)) (node (lf 118207768879251) (lf 11584834534455803985946) (lf 121510263619740) (lf 3391859)) (node (lf 1318945) (lf 140200686117039) (lf 199018987405386) (lf 12483436602)) (node (lf 3959775267) (lf 12249052440094493458500) (lf 2089087) (lf 139652339056726))) (node (node (lf 1695919) (lf 65425170178103) (lf 1777753) (lf 3522875)) (node (lf 84628054252196339615170568) (lf 33539064504349) (lf 69825364418591) (lf 3408255)) (node (lf 2885984291) (lf 141300197744829) (lf 958563) (lf 102264782405656)) (node (lf 15906250925) (lf 100949364644900102929465414) (lf 9445881521099197104318) (lf 15906250925))) (node (node (lf 12013707411) (lf 9076653868811560468630) (lf 136903762043033) (lf 3490127)) (node (lf 3959676955) (lf 103916399665309) (lf 12986944728738600517664) (lf 14362001413)) (node (lf 11342749859) (lf 14161600707) (lf 137455463973042) (lf 100067638165556)) (node (lf 12819226791) (lf 1728595) (lf 3416479) (lf 12819226791))))) (node (node (node (node (lf 1204359) (lf 4362477615) (lf 712787) (lf 3178765)) (node (lf 1220629) (lf 35737953542169) (lf 1008925627905638552) (lf 3490133)) (node (lf 6241394717) (lf 864795044384964764) (lf 141302345490653) (lf 17046683653)) (node (lf 12148088997) (lf 46734412128323) (lf 8523800663) (lf 123157382692916))) (node (node (lf 73735) (lf 12148170915) (lf 119311307530437) (lf 3424537)) (node (lf 6641530511650192507012) (lf 106115288604825) (lf 761885) (lf 3490145)) (node (lf 6375596055) (lf 69823216672815) (lf 16577847463) (lf 17046683655)) (node (lf 6789194545579406164104) (lf 729159) (lf 140754200477880) (lf 116561118134336))) (node (node (lf 1679517) (lf 99517816152213) (lf 119311441748167) (lf 3391797)) (node (lf 118208171532435) (lf 7010609527555859234970) (lf 6510338079) (lf 3187075)) (node (lf 53330676293661) (lf 140200551866543) (lf 1957999) (lf 14362001425)) (node (lf 102266259734699) (lf 15906513101) (lf 1720444884026638398) (lf 102266259734699))) (node (node (lf 663569) (lf 93696104730989123407757334) (lf 53332287348761) (lf 3408193)) (node (lf 101715631349911) (lf 35738221977629) (lf 140202833862863) (lf 1105925)) (node (lf 11208532131) (lf 141300197728417) (lf 974899) (lf 16644243480)) (node (lf 3154468903) (lf 14966972615) (lf 141304358772929) (lf 3154468903)))) (node (node (node (lf 1597587) (lf 106114751766697) (lf 14430150867) (lf 3211535)) (node (lf 46732801122323) (lf 136901614297269) (lf 6376022043) (lf 3424599)) (node (lf 10805813397) (lf 35738356244511) (lf 8302034753247350751392) (lf 1376263)) (node (lf 1324083581831888902) (lf 14295867589) (lf 2040055) (lf 105565330604086))) (node (node (lf 1122439) (lf 12282388627) (lf 990910679573217476) (lf 3178785)) (node (lf 47830433718291) (lf 7084382990303170461848) (lf 6510321741) (lf 3441003)) (node (lf 10671579287) (lf 106115691405495) (lf 16510402726) (lf 1376273)) (node (lf 828759099802173576) (lf 5167996995) (lf 17114816699) (lf 139650862661696))) (node (node (lf 1302673) (lf 846777897163571364) (lf 122609976533143) (lf 3359031)) (node (lf 7895918115861830975622) (lf 9224218816401005428890) (lf 69825498701855) (lf 3416479)) (node (lf 106113677910169) (lf 9371810785588751483038) (lf 8523735119) (lf 2031633)) (node (lf 4094009381) (lf 1695823) (lf 141304358985919) (lf 4094009381))) (node (node (lf 1712273) (lf 100617327796375) (lf 5973385241) (lf 3547567)) (node (lf 7969714099905612644488) (lf 4094074925) (lf 1008928926440472734) (lf 1376261)) (node (lf 12013854883) (lf 9445602264933595480224) (lf 13651122103079349665842) (lf 12483625018)) (node (lf 11879702699) (lf 663631) (lf 3162371) (lf 11879702699)))) (node (node (node (lf 73733) (lf 3691421747) (lf 14430134419) (lf 3490067)) (node (lf 46732801187861) (lf 101717107875993) (lf 1558296054108602394) (lf 3359067)) (node (lf 14832345237) (lf 69823350956087) (lf 9445746396616225063072) (lf 12482723847)) (node (lf 100617059377319) (lf 5839118407) (lf 17114783959) (lf 16644489270))) (node (node (lf 6198790635083801870468) (lf 33538930286613) (lf 990910679573102740) (lf 3178789)) (node (lf 47832447049751) (lf 1531963) (lf 123709890928845) (lf 3482023)) (node (lf 14966579351) (lf 106115691372719) (lf 7449894955) (lf 12214255633)) (node (lf 32438747504683) (lf 113813212455107) (lf 208914994659388) (lf 139652204838996))) (node (node (lf 1695879) (lf 846777897163456660) (lf 9076770979996205891734) (lf 3522871)) (node (lf 31338296188951) (lf 35738222026797) (lf 8523604047) (lf 3539325)) (node (lf 8264866511433774596240) (lf 11806208975238779568160) (lf 139654017433774) (lf 11275534360)) (node (lf 12684992683) (lf 7449731147) (lf 9445881521099734106334) (lf 12684992683))) (node (node (lf 82814444134824463330082835) (lf 9076653869361651925142) (lf 119311441764505) (lf 3424585)) (node (lf 7969822190145161560200) (lf 106115557187757) (lf 53332690051105) (lf 12482723845)) (node (lf 1315075282931302404) (lf 13356277955) (lf 2056403) (lf 15033761888)) (node (lf 11745452199) (lf 794705) (lf 3227907) (lf 11745452199)))) (node (node (node (lf 1122437) (lf 3959840803) (lf 102762089264516544363790356) (lf 3227927)) (node (lf 117110136283283) (lf 136902151184565) (lf 794717) (lf 3318163)) (node (lf 4228128799) (lf 34638576148511) (lf 1933508) (lf 14362402902)) (node (lf 12282290339) (lf 14430101703) (lf 16577650871) (lf 117660227125306))) (node (node (lf 1286289) (lf 93091568025198314593337364) (lf 103366625961301253300994070) (lf 3227943)) (node (lf 100615985504407) (lf 11584825526706189451290) (lf 1826911) (lf 3424627)) (node (lf 35736342749209) (lf 140200686117023) (lf 199018987405354) (lf 12885426193)) (node (lf 102816082665643) (lf 13758980293) (lf 69826438225983) (lf 16644833376))) (node (node (lf 927837191354318982) (lf 93694038668630720082395158) (lf 53332287348821) (lf 3277117)) (node (lf 84628054252200188107210760) (lf 4094124085) (lf 105785658228184424395685918) (lf 3441023)) (node (lf 6644080675) (lf 141300197744825) (lf 958547) (lf 105563317338136)) (node (lf 12684992677) (lf 16040730831) (lf 9445881518900173848766) (lf 12684992677))) (node (node (lf 10403111059) (lf 1515577) (lf 136904298930389) (lf 3375445)) (node (lf 3959644179) (lf 106115557138605) (lf 12986944728738600452128) (lf 14362386518)) (node (lf 11611185315) (lf 945866985711370435) (lf 958549) (lf 102266661453876)) (node (lf 16040452263) (lf 5839167571) (lf 3449251) (lf 16040452263))))) (node (node (node (node (lf 1335431) (lf 4362477613) (lf 5839151171) (lf 3195149)) (node (lf 29138736029715) (lf 106115288719541) (lf 6376104011) (lf 3539285)) (node (lf 85837127663781805736280084) (lf 1564735) (lf 123710025212065) (lf 17046741118)) (node (lf 12148121765) (lf 5704884293) (lf 8523800631) (lf 16644472884))) (node (node (lf 188423) (lf 12148170899) (lf 121510599237781) (lf 3490073)) (node (lf 7822122132367603810436) (lf 136902151184553) (lf 53332555767885) (lf 3514795)) (node (lf 6375858207) (lf 69823216672799) (lf 16040648871) (lf 17046757502)) (node (lf 828759099802173604) (lf 663621) (lf 1153058410315055288) (lf 117660629778496))) (node (node (lf 1679533) (lf 103916265447589) (lf 122610110881991) (lf 3424565)) (node (lf 118209782145171) (lf 9224227824150620029098) (lf 69825498701911) (lf 3219847)) (node (lf 53330676293657) (lf 140200551866527) (lf 1040495) (lf 14362484822)) (node (lf 1417261) (lf 14832738501) (lf 14093884494345342271550) (lf 1417261))) (node (node (lf 1187977) (lf 93696104730988573316399126) (lf 5973401625) (lf 3440961)) (node (lf 119307280507017) (lf 4362575925) (lf 140202833862815) (lf 1187845)) (node (lf 11476967587) (lf 7121298999747529801888) (lf 811091) (lf 139648178307096)) (node (lf 4228243495) (lf 16040714439) (lf 141303956119745) (lf 4228243495)))) (node (node (node (lf 1597603) (lf 797232803100295312) (lf 14295916739) (lf 3244303)) (node (lf 29139004497941) (lf 106115288719529) (lf 6375956507) (lf 3473751)) (node (lf 12684894365) (lf 69823350956091) (lf 9445746397716005191840) (lf 12080021511)) (node (lf 96218610196643) (lf 954875284410613892) (lf 16712130775) (lf 116560447045686))) (node (node (lf 1237127) (lf 12550824099) (lf 990910679573217428) (lf 3211553)) (node (lf 47830836387863) (lf 9150449853405433594024) (lf 6510321693) (lf 3457387)) (node (lf 12819095707) (lf 106115691405487) (lf 135255903748262) (lf 1376401)) (node (lf 828759099802157192) (lf 630859) (lf 17047707834) (lf 117661971955796))) (node (node (lf 1433745) (lf 846777897163571348) (lf 9076798002144061571270) (lf 3408183)) (node (lf 7896026205551422750854) (lf 9224227823600260169882) (lf 6376054863) (lf 3441021)) (node (lf 123708011454623) (lf 1581121) (lf 8523735087) (lf 2031761)) (node (lf 11068316686594672508964) (lf 6376005711) (lf 141304358887647) (lf 11068316686594672508964))) (node (node (lf 1204243) (lf 105015642742935) (lf 6510288921) (lf 3457347)) (node (lf 7969822190145161576596) (lf 4094074909) (lf 1144037465621381278) (lf 12080021509)) (node (lf 801734203301724323) (lf 9445602264933327044768) (lf 2056439) (lf 12886278208)) (node (lf 11879702695) (lf 6510223439) (lf 3187075) (lf 11879702695)))) (node (node (node (lf 172037) (lf 3959857203) (lf 963886882651390098) (lf 3195157)) (node (lf 83418980732527781374738436) (lf 136901614297257) (lf 1810525) (lf 3391835)) (node (lf 14832607389) (lf 69823350956079) (lf 811075) (lf 12885426183)) (node (lf 11745435815) (lf 118211393151171) (lf 17114783927) (lf 139650191573046))) (node (node (lf 684626317392527492) (lf 31339638464533) (lf 1761367) (lf 3195173)) (node (lf 84022336846697872777953286) (lf 11584834534455804051498) (lf 123709890928797) (lf 3506545)) (node (lf 14966841503) (lf 106115691372703) (lf 7449698347) (lf 12215001142)) (node (lf 3959791659) (lf 113263389532354) (lf 25502122044) (lf 123159664394326))) (node (node (lf 1433759) (lf 1499191) (lf 9076798002144061472918) (lf 3359035)) (node (lf 48932092846103) (lf 35738222026781) (lf 8523603999) (lf 3359103)) (node (lf 1335331) (lf 11806208974138999439392) (lf 202317522141232) (lf 98966247473176)) (node (lf 15906218155) (lf 6375989319) (lf 9445881521099734106302) (lf 15906218155))) (node (node (lf 10134659219) (lf 9076626847213796245654) (lf 136904298930391) (lf 3457353)) (node (lf 1269787) (lf 106115557187741) (lf 53332690018337) (lf 12885426181)) (node (lf 95119098552483) (lf 13624713411) (lf 2056371) (lf 2031784)) (node (lf 12819226795) (lf 123709085573325) (lf 3260675) (lf 12819226795)))) (node (node (node (lf 1220741) (lf 3959840787) (lf 102762974726248130400632852) (lf 3277079)) (node (lf 117108525703317) (lf 101716973658265) (lf 6510321693) (lf 3375457)) (node (lf 6375612447) (lf 69823216705591) (lf 1933476) (lf 15033171975)) (node (lf 12282355879) (lf 963883583311200390) (lf 136905775325369) (lf 123157785346106))) (node (node (lf 1417361) (lf 93091568007182266614972436) (lf 103367511432038939215151126) (lf 3309863)) (node (lf 118208171548823) (lf 11584834533905444192282) (lf 6510338135) (lf 3506547)) (node (lf 53328528793625) (lf 105015911309487) (lf 199018987208746) (lf 12886089792)) (node (lf 102815948431523) (lf 15906480331) (lf 1720444884563640414) (lf 139653010145376))) (node (node (lf 139273) (lf 93696104730989123407855654) (lf 5973401685) (lf 3277119)) (node (lf 84628054252200188107194376) (lf 4094124077) (lf 123710025162959) (lf 3473791)) (node (lf 3422871587) (lf 141300197744817) (lf 958515) (lf 116558433779736)) (node (lf 15906218149) (lf 13893198023) (lf 9408965512754617893054) (lf 15906218149))) (node (node (lf 12013723795) (lf 35737953558581) (lf 123709622493337) (lf 3391829)) (node (lf 102815008776339) (lf 106115557138589) (lf 12986944728738332016672) (lf 15033171973)) (node (lf 12148056227) (lf 1613893) (lf 958517) (lf 105565196386356)) (node (lf 16040583343) (lf 696403) (lf 3514795) (lf 16040583343))))) (node (node (node (node (lf 1597575) (lf 106114751783085) (lf 680003) (lf 3260685)) (node (lf 46730922074131) (lf 101717107974313) (lf 6376103963) (lf 3359063)) (node (lf 10537361557) (lf 35738356244535) (lf 141302345490593) (lf 1187975)) (node (lf 6641602578041397330052) (lf 117111747289283) (lf 7986667575) (lf 139650057355316))) (node (node (lf 319495) (lf 12550856883) (lf 119311307415701) (lf 3522841)) (node (lf 7822230220957683957892) (lf 136902151184537) (lf 6510321749) (lf 3539297)) (node (lf 10805829787) (lf 96111964126363120197550110) (lf 16510730438) (lf 10200743953)) (node (lf 792726454291169416) (lf 12101460473105837752328) (lf 136905708208312) (lf 123158187999296))) (node (node (lf 918828892453732484) (lf 101716973625493) (lf 122609976631495) (lf 3506485)) (node (lf 118209782210711) (lf 9224227824150620029082) (lf 53332690001951) (lf 3375485)) (node (lf 87045020344130017658339344) (lf 140200551833775) (lf 909391) (lf 15033171985)) (node (lf 3020251173) (lf 15906480325) (lf 141304358985967) (lf 3020251173))) (node (node (lf 1319057) (lf 105015777091751) (lf 6510288981) (lf 3506497)) (node (lf 119307280490633) (lf 4362575917) (lf 140202699579599) (lf 1187973)) (node (lf 12013838499) (lf 9445602264933595545776) (lf 811059) (lf 12080971828)) (node (lf 7449468967) (lf 16040845519) (lf 141304291655872) (lf 7449468967)))) (node (node (node (lf 873787397950718084) (lf 864788446912544912) (lf 14295916691) (lf 3260687)) (node (lf 46731190542357) (lf 106115288719513) (lf 1558297154291384394) (lf 3490135)) (node (lf 14832378013) (lf 35738356211759) (lf 9445746397716005126304) (lf 12080701492)) (node (lf 100616656707747) (lf 1630279) (lf 16712130743) (lf 117659958689846))) (node (node (lf 1368199) (lf 12550824083) (lf 972894631594852500) (lf 3277089)) (node (lf 47832447000599) (lf 9150449853405433594008) (lf 6241820749) (lf 3285391)) (node (lf 14966579355) (lf 106115691405471) (lf 135255903748262) (lf 12080021521)) (node (lf 1400875) (lf 647243) (lf 25502318684) (lf 123159530176596))) (node (node (lf 1695889) (lf 828761849185206420) (lf 8191327264458147414166) (lf 3424567)) (node (lf 1253401) (lf 1548349) (lf 8523604055) (lf 3473789)) (node (lf 106113677893785) (lf 35738221944865) (lf 17114718415) (lf 17046683665)) (node (lf 11879686315) (lf 7449747535) (lf 141304358887615) (lf 11879686315))) (node (node (lf 1543675923) (lf 7010591510958326464662) (lf 123709622509781) (lf 3375433)) (node (lf 7969822186296669536392) (lf 95507501207548606221221916) (lf 1144036915261587614) (lf 12080685108)) (node (lf 1351717) (lf 9445602263833815416992) (lf 2023635) (lf 14228455508)) (node (lf 12819243183) (lf 6510223437) (lf 3195139) (lf 12819243183)))) (node (node (node (lf 303109) (lf 3557187603) (lf 1744981) (lf 3227925)) (node (lf 117108257235091) (lf 136901614297241) (lf 6510321749) (lf 3490139)) (node (lf 2214846491) (lf 69823350956063) (lf 811043) (lf 14227767303)) (node (lf 12282306727) (lf 13893165251) (lf 2023639) (lf 105565599039546))) (node (node (lf 756683911430455428) (lf 93089501971846011145191444) (lf 52232641372183) (lf 3162407)) (node (lf 84023517438318590189256710) (lf 11584834534455804051482) (lf 123160135041180) (lf 3359091)) (node (lf 8191210140627843104918) (lf 140200686117047) (lf 6644391979) (lf 12482723857)) (node (lf 3959808043) (lf 13826097355) (lf 208914994659388) (lf 16644751446))) (node (node (lf 1695903) (lf 34638441930775) (lf 9076798001593970114710) (lf 3391803)) (node (lf 84628054252200188107210772) (lf 4362575931) (lf 69825364418639) (lf 3383707)) (node (lf 2617548835) (lf 106115691421881) (lf 974965) (lf 100065759117336)) (node (lf 11879686309) (lf 7449862223) (lf 9445881521099733975230) (lf 11879686309))) (node (node (lf 10403094675) (lf 9076653869361651826838) (lf 123709622509721) (lf 3457357)) (node (lf 3959660571) (lf 103916399665325) (lf 12986944728738600517712) (lf 14227767301)) (node (lf 99517145063587) (lf 14161584323) (lf 1728691) (lf 17047027838)) (node (lf 16040452267) (lf 114912791199888) (lf 3293443) (lf 16040452267)))) (node (node (node (lf 1351813) (lf 12282405043) (lf 102762974708232082422267924) (lf 3375385)) (node (lf 117110136316053) (lf 136901614280873) (lf 761941) (lf 3408225)) (node (lf 4228112411) (lf 69823216705583) (lf 1605796) (lf 2031623)) (node (lf 6715398561535624495238) (lf 5436399685) (lf 141303956054201) (lf 16644522042))) (node (node (lf 1679505) (lf 93091568025196665124454420) (lf 103367511405016791359471638) (lf 3457325)) (node (lf 118209782161559) (lf 138001528627387) (lf 6510338127) (lf 3252619)) (node (lf 53330676293663) (lf 105015911309471) (lf 199018181902378) (lf 14227767313)) (node (lf 102816082649251) (lf 14027432133) (lf 1720444884563640382) (lf 17047683198))) (node (node (lf 270353) (lf 93696104730989123407855638) (lf 48934106603545) (lf 3309887)) (node (lf 84122774184073) (lf 4094124061) (lf 140202833862871) (lf 3506559)) (node (lf 6644129827) (lf 141300197728441) (lf 974947) (lf 117657945423896)) (node (lf 15906349229) (lf 14966972619) (lf 141304358969569) (lf 15906349229))) (node (node (lf 14161240211) (lf 31339772813337) (lf 136903762026649) (lf 3424597)) (node (lf 86871888846994) (lf 864795044787617948) (lf 12986944727638820388896) (lf 2031621)) (node (lf 99517413531813) (lf 5167947843) (lf 7852433461) (lf 116560312827956)) (node (lf 1450033) (lf 5704933443) (lf 3547567) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x114a3e0c1970a55 0x64429547c3817e 0x1f1e2fd86cc8f8b 0x182a3e4c60b0091) (w 0x1f2e02485ef0d8a 0x16fa3e6c2e50b61 0x1f023e7c585063a 0x1b5c32547d18ae2)) (q (w 0x17ac36186028fa7 0x23eac0010072 0x17c430245eb8bd6 0x181630585f18072) (w 0x1a1c305c6010cf5 0x1f66057825e8faf 0x164c1a284e90bb9 0x1f2e3e580008fb7))) (q (q (w 0x1f763b080910f05 0x16a3e6c57d0f99 0x1b5c35447df83fa 0x15e23f1c6c70fc3) (w 0xf9402d47e58b16 0xf943ef47e78aa2 0x14741e3838c8fbf 0x34412f47e98a3e)) (q (w 0x1984327823b06a6 0x1b6c30085fb0c82 0x11423f5c2130daa 0x16923f6c40b08e2) (w 0x1fbe2c485df0902 0x1fc610a82db0471 0x87c2c7828b04e9 0x1fd61fe841e8fe7)))) (q (q (q (w 0x1fde34586c10db5 0x90232ac6010ca9 0x8f211bc2370aba 0x11c437686f70afe) (w 0x1fe62d185a10536 0x3a31dc6bf0c75 0x1b8c008822b0452 0x1ff624d85b28ff7)) (q (w 0x1faa3ffc6d70da9 0x1c0c2df857d05ca 0xa7c2ef85430dda 0x16342d385a10a52) (w 0x1fae0a286fd08ea 0x19f2400c29f0b4d 0x1a9432348038d96 0x8f4403c683100b))) (q (q (w 0x19262ff86489013 0x176a405c5430a51 0xe6c292805b0676 0x203637286e308ae) (w 0x203427384e900b5 0x1142406c6e50dc6 0x203e205846f09be 0x204610f828504e5)) (q (w 0x1902409c4bb08a1 0x1b342d748158fa6 0x206633f85fb102f 0xa6c2d1481b8842) (w 0x11d42ef85a0903b 0x543fa481f8b1a 0xe643e847f58032 0xa540cb82750ff6))))) (q (q (q (q (w 0x67440647d18b1a 0xcdc13982770aee 0x1fee148858d0bc2 0x169a3e8c7d10dd5) (w 0x1f44378480d88e2 0x20862bd86f68fa3 0x11d4411c5e50b41 0x1b2c36448258b1a)) (q (w 0x20a615285a2904f 0x203a415c54b0b79 0xa54375480f8b26 0xb5c2d9482d84e6) (w 0x87c1458272905f 0xfec20f48318b1e 0x20d626785c09067 0x16c241bc38b008d))) (q (q (w 0x20ca41cc5fb0d9a 0x191241dc019002a 0xb9411b88399072 0x168a41ec017002a) (w 0x21062c7883f8516 0x9ca421c28b0b4d 0xd7c1634845844e 0x1fcc0cb86ea86bf)) (q (w 0x1fc4424c6ed108f 0x10341bd484b802e 0x11c00783870766 0x5f40c2809b0142) (w 0xe3c10f824d0496 0x15ec21c86ed0dee 0xd64425855b0afa 0xccc19a805b0022)))) (q (q (q (w 0xcac37986e50dc6 0xcdc38184c50b06 0x16ac16340118522 0x106c2ad8420870f) (w 0x106e2c685a08767 0x206a210c58d0fd9 0x206e37b84a70af6 0x106a312c6a50c49)) (q (w 0x209437e484b88e2 0x5c00a87f8909b 0x213e36586428ff3 0x2132428c29b0b49) (w 0x16f2426c6f508da 0x210c37643cf879e 0x2156331835290a7 0xeca42bc49b09f1))) (q (q (w 0x216e37b8859892e 0x1b42305c60b0da9 0x217634185b30bfa 0x13fc42fc5fb0d41) (w 0x7e402d48618cfe 0x21962be87fc90c7 0x37411b884f0c41 0x219e00b80150026)) (q (w 0x16f4434c7ff0d39 0x21b62a785d290d7 0x160c41a486f89ce 0xb5c1a086f290e3) (w 0x13142c185c090e7 0x180436a887090eb 0x89c1a0838690ef 0x21e60cb8528870f)))))) (q (q (q (q (q (w 0x215a422c32b1089 0x170436a86010d3a 0x21f62c785a290f7 0x1f1c33f487f84f6) (w 0x129c42e883a9103 0xb94433485d8af6 0x1f1e3e386449107 0x163437584591001)) (q (w 0x221e2be883c910b 0x16ca442c8850dda 0x90612088898f8e 0x35637c80d51109) (w 0x20b2442c2950b4d 0x354426482d844e 0x35623286ff0df2 0x161411e88530de1))) (q (q (w 0x190c2e085570ac6 0x188430085f90daa 0x213600b80150c3e 0x161437581950fd5) (w 0x1bf4270805b0fa2 0xf8c42680dd028a 0x102c3f684530976 0x1b9437180150026)) (q (w 0x1be42c680d50152 0x17e433e88588dc7 0x1b960a280dd0c42 0x1fae00c80150026) (w 0x1b54426c5450b7d 0x1f42429c67b0c02 0x15ec3fa88530b0a 0x35405486e30dee)))) (q (q (q (w 0x200437646e38df2 0x19941a982e50dd6 0x51406e86230bf6 0x1b8c38185df0dfa) (w 0x163406a80150026 0x1b9437b46e38df2 0x1b8c23a84710dfa 0x35400c80150026)) (q (w 0x15142e146e38df2 0xe9c33786010daa 0x1fb422984bb071e 0x163400c80130816) (w 0x12ec22a466f87e6 0x1a7c1d384f7071e 0xecc33e85f90ce2 0xfcc33786f7094e))) (q (q (w 0x163400c80150026 0x1a7c26084f68cdf 0xfcc1d9867d0bf2 0x11c437b86e5894e) (w 0x178437e87030cde 0x5437186f50bca 0x1be406a80a90032 0x1bcc41686f08cdf)) (q (w 0x1634054830d0626 0x19be33783050df2 0x216a371c4bb10ad 0x19f435086e30fda) (w 0x188431185f90bf6 0x177c37e814501ba 0x54009866f0e06 0x163406a80a90032))))) (q (q (q (q (w 0x126c27b466f8df2 0x19cc2fd86a10dc7 0x12ec1c783f3074e 0x4c20587ed08a6) (w 0x179437e858d0032 0x1bd42f286fd1036 0x2a400c80150cde 0x1c0a337c6f901aa)) (q (w 0x1fac37a85e10dca 0x11d423886fd0dee 0x35400c80150cde 0x191c11b466f8df2) (w 0x19ce34182e50bfa 0x106e37c866f0835 0x1b923e8c3f309ed 0x11c437b8019002a))) (q (q (w 0x1bb2372c4750dfa 0x168c3fc829b0426 0x1fec37847f58b1a 0x1a0c2fe86470fea) (w 0x6400a84a70766 0x1b9438187eb0dea 0x11c437b84750dfa 0x354054866f0836)) (q (w 0x16342d3441b8df2 0xeca337c27b0bfb 0x5425383f310c2 0xc1441843b38032) (w 0xecc37b46e58dda 0x19bc23a84710dfa 0x1be406a841b01a6 0x106e2c788428767)))) (q (q (q (w 0x106c337c8830dd9 0xa442d347eb8de2 0x163c3f587f58dea 0x20e43f847eb8de2) (w 0x1fe600b857d05b6 0x163c3f581450fe9 0x21cc38147eb8de2 0x1fd6182835310ea)) (q (w 0x89c43382d10de5 0x1fd441882730dda 0x187c30086d50b1e 0x37431185fb0cca) (w 0x1b923fac013002a 0x1c0c37988750ff2 0x1fd437a85e1108a 0x37430f86010daa))) (q (q (w 0x3762c780150026 0x17ec320868b0021 0x21d436a86db0c02 0x1fe43768811060a) (w 0x178442287030de6 0x167c06e81450dea 0x46378858f0fd6 0x179437a88871091)) (q (w 0x4637880110dfa 0x376378858f0b41 0x20ea2fdc8410cdd 0x2104376857f0ce6) (w 0x51437e847b0dee 0x17ee00b80150bf6 0x1bd4337c29110f9 0x35400880dd0bf6))))))) (q (q (q (q (q (q (w 0xecc05786f10152 0x17e434f88568023 0x85416d823f0c86 0x1c0c379857d098a) (w 0x17942f088450dfa 0x211c37682830dea 0x9ec2c78017002a 0x17ee2c785a481bb)) (q (w 0x35406980dd10fd 0xecc05786f10022 0xbc412540118152 0x8241b240d38442) (w 0x3761e683ce81ab 0xc9c30786af0cb9 0x4437f42f18092 0xc4c41886f08023))) (q (q (w 0x11e42fe4327860a 0x1ba415086f90767 0x162c2d343cf8022 0x4437482a10c87) (w 0x169a339c4590cbb 0x21d2372c7030b12 0x1bdc37e883b0c16 0xc9c321847f0902)) (q (w 0x4437482a10152 0xe9c21b84f6864f 0x19f42fc86710d3e 0x1bdc41d84a707e6) (w 0x162437e85a708fe 0x4c19387030fde 0x4437482a10032 0x10de33983cf064f)))) (q (q (q (w 0x1bd42f284610df9 0x13da305c3cf086e 0x129c1f9867f10be 0x19c623f86f71076) (w 0x1c0c262860b0c86 0xa842f285e10dfa 0x1bd41e780110dd2 0x1b5c34343cf886e)) (q (w 0x182e2c585a2886f 0x4437482a1079e 0x19ce23f8820879f 0xf3c00886e90cba) (w 0x1976360868a879f 0x170233ec7f70871 0x1baa345c5850626 0x4437487eb8552))) (q (q (w 0x5c00a82408fdf 0x1ba423c85a68483 0x1fbc2c687f58022 0x9023fcc6ff0df2) (w 0x1a2a120c2e5094e 0x1b5437287fb898a 0x84c11e86410c02 0xf3c3768017002a)) (q (w 0x1fbc2d346418fde 0x190632086f10b1e 0x190423f82410ded 0xf3c37680110dd2) (w 0x190622c86708483 0x178438184c50c86 0x4437482410dea 0x20f437a42418fde))))) (q (q (q (q (w 0x1fe412086fd0bca 0x15f437f83cf0dda 0x90637f83cf0dda 0x4437487eb0b45) (w 0x90637f82410b16 0x178438184c50ce1 0x1bf437c83270dea 0x169c22c848108f2)) (q (w 0x9ec37f80110dd2 0x1bfc2c586ed0482 0xf3e3ff86c6864f 0x1bdc37e82e510b9) (w 0x169c22c847f0902 0x4437487f50df2 0xf3c2d7467184f6 0x1bc613d87f48dcb))) (q (q (w 0x1be426286410b4d 0x178437e87030de2 0x1ba433886f50bca 0xc9c2c5827b0022) (w 0x169a193c2410dfe 0x9ec00886e90ce6 0x90437f83270b16 0x162c13d85a2864f)) (q (w 0x90637f8241064e 0x1692193c2a10b45 0x66c13a46418542 0x19ce35986748ce3) (w 0x15aa33ac18f04e9 0x1aa435b85390912 0x12262db86c70c02 0x1aa6094813106d5)))) (q (q (q (w 0x1bc63dc84710f65 0x9c237bc3c50719 0xefc28d46f9851a 0x65c0d543bf8786) (w 0x3223f7c28d0fd7 0xeb43ea47f580fa 0x123c07b80fb0762 0x1fe60da81b90922)) (q (w 0x10722f5c5ed0bd5 0x206e1fd85ed8122 0xe2410c5450ea1 0xb441a946038c06) (w 0x20ce0488832905b 0x97a41cc29f0359 0x7241aa483b8426 0xe3c21f41cb8396))) (q (q (w 0x18163028048907b 0x18e42f7c6c50bdd 0x1b5c30f46398002 0xc1c12f464b8c96) (w 0xcdc2f0836c908f 0x161c2c187350ea2 0x97a424c06900ce 0x13142de48538432)) (q (w 0x17fe2ff866890af 0x14ba334c19b0a55 0xfec20e48598336 0x217614f85a290b7) (w 0x1faa42fc5450b79 0x1a40328861852a 0x21ce1fd841890cf 0x2bc30086870879)))))) (q (q (q (q (q (w 0x10f2300c67b0b0e 0x15fc40d4687815e 0x1a1e2c3868690fb 0x21fe01f803b0971) (w 0x220e34786a50ca1 0x1b6c327c6c10c9d 0x119c3e8488784ba 0x2236048823c9117)) (q (w 0x11a4447c14509f1 0x190623c86409123 0xab6156809f0561 0x12da449c2130471) (w 0x225601f803b09be 0x19405f829701e1 0x1b242d7489780ce 0x226634f85f98bf2))) (q (q (w 0x168244dc8270d3d 0xf3c2de489d8a06 0x22861e785b2913f 0x13b2451c09f01e5) (w 0x2254027804b0a06 0x1b4c3248238912b 0x38403a80c8914b 0x1d32070c04b0e0e)) (q (w 0x225644a887f1096 0x229e027804b09dd 0x10dc34e48a9912a 0x22b616d85b29157) (w 0x19c19b829106d9 0x13e2457c5e100d2 0x22c60a286871156 0x12c2d0847b09d5)))) (q (q (q (w 0x1d342c4887f009e 0x228a43fc8951152 0x19c03282a108fe 0x21fc28184ea9153) (w 0x21fe44a804f0096 0x15e244ac4610fa1 0xec25b48b38b56 0x177c3a648b5807e)) (q (w 0x22e61c4851a916f 0x3223f1c7e30a75 0x12c383809f0136 0x1a8e35286a29177) (w 0x17662ec856d0bb5 0x10522edc60d0091 0x97a20ac009001a 0xa0434383131106))) (q (q (w 0x19f42de460d815e 0x1d3423d84b8917b 0x22d645a803b007e 0x8ea45fc30d0b7d) (w 0x147a341c683100a 0x102c22648058306 0x230e2c9844c9183 0x16ca358c6b30d61)) (q (w 0x1cd2462c2e50afa 0x1ca4232860d0836 0x1cc42f288a90e7a 0x18362ae857d0e9a) (w 0x1834463c4950b5d 0x12e43a28403099e 0xec01f84b70a22 0x21fc03588b500ce))))) (q (q (q (q (w 0x1b5c36a885e8c1b 0x133c30686c71193 0x22dc3a8460d8e8a 0x12dc288860d1197) (w 0x22d4033803b007e 0x232a306c87f00d6 0x1d1430688cd8b06 0xec01f84b70a22)) (q (w 0x21fc03588b500ce 0x19c45b85108c1b 0x1cb2467c87f00d6 0x234e39a88d190ce) (w 0x1d4446ac5850e9a 0xc4c42648cf919e 0x1b5636386d70daa 0x9a446bc5530a51))) (q (q (w 0x1cd4026804f0b4e 0x1b562d786d50b72 0x14a437085430b7d 0x24329819f0cd6) (w 0x1cd4064831304be 0x169c400827b0516 0x15742be87311152 0x1fb439e80a90daa)) (q (w 0x12c38385e50b1a 0x1ac0338511009a 0x233c43f84950e9a 0xfc25b84b90c1a) (w 0x144446588b50076 0x19c01d803f096e 0x12e645a887f00d6 0xd92306c1910a51)))) (q (q (q (w 0x87c2bc46538546 0x1b34327825e8dab 0x84c462827d0dc3 0x1b0431148a98626) (w 0x19fe360867e8c47 0x22d62d788810831 0x8e2467c2130fb1 0x1abc30e48d9842a)) (q (w 0x2d602480b50c1e 0x18221bac3750769 0x164c3db43b58d86 0x4c422b46098b12) (w 0x102c238842c8c3b 0x854109878891b7 0x218e017886291bb 0x15aa46fc1790a39))) (q (q (w 0xc1c12e46b98d72 0x8428f48e18432 0x2923f4c7e911c7 0x2396127824b0222) (w 0x1f7a473c45b10e5 0x119421f48e9867e 0x166433448eb815e 0x136626c85c08cd3)) (q (w 0x12b42d9810109f1 0x21e2476c6cd0d42 0x15c413748ef8b32 0x4d43f6426f84ee) (w 0x66c13c42778262 0x1e242c3879a8fdb 0x1e3c2c1879491e3 0x16142c387b891e7)))))))) (q (q (q (q (q (q (q (w 0xc343c548f391e6 0x23de3e785bf11eb 0x89c47cc19704e1 0x23f62cc828d11f7) (w 0x113a069c18301a5 0x15b4228444f8ade 0x150c2ee48ff8ae6 0x240e3fb86869203)) (q (w 0x149a482c49b0b5d 0x5a41624907871e 0x41c053490982d6 0x15a4343490b80ee) (w 0x17be2f78000921b 0x16ba487c5450f65 0x1b9442f44ab8956 0x244e260849b1223))) (q (q (w 0x110248ac8270d11 0x2bc13f82611106 0x1dfa48bc2130b0e 0x10e248cc57d01a6) (w 0x8ea48dc4cf0806 0x170248ec08d05da 0x97248fc3250996 0x16ca0f3c1e903ce)) (q (w 0x702490c4ad05da 0xed4024492383aa 0x24962c58828876b 0x246448949278f62) (w 0x17943d987af0b0a 0x23f43c682a50bc2 0x24a62cb857891fb 0x191233ec4030cf9)))) (q (q (q (w 0x23f43d846458d82 0x1acc35648fd924e 0x21a643484fc8d5b 0x16c2489c5851225) (w 0x243a493c6cb0d92 0x2412487c8fd0662 0x1b64364c6cb0d92 0x1ebc48c890f0b7e)) (q (w 0x1ecc2c283050bca 0xd6c195878d0662 0x23f641487b111fa 0x1ec2487c39b0a5d) (w 0x23f63d8858b11fa 0x24660a2828306a5 0x14b2495c1cf041d 0x97c0c48569107a))) (q (q (w 0xeec1ba452d84c6 0xeee00e890a86eb 0x83a0c3c01f030d 0x841c6420f80d2) (w 0x33601680cc871b 0x32a0cfc02f033d 0xb406440cb805a 0x1f7e01887de8193)) (q (w 0xd20a9c06702a5 0xac01940358056 0x836034820c8067 0x292053c01d014d) (w 0x7405140a5803a 0x28e03583f6803b 0xda1fbc5ab0fb5 0xc41ce402b8056))))) (q (q (q (q (w 0xe7601687f4806f 0x225a010c0210ded 0xa6406946f788f2 0x1f6e034892a81a7) (w 0x62a13bc58d04ed 0x5c0b9418b804e 0x25600a809482e7 0x51a0a4c05f0291)) (q (w 0x9405b414780be 0x1f9e01887e6816f 0x1b523f8c57d0fe1 0x15f445646d58b32) (w 0x20f62cc88f88feb 0x1fb244bc59911f5 0xc447447ed8452 0x215e2c18856915b))) (q (q (w 0x2482474c58711d5 0x161448f48eb8afa 0x23ee2be891c91f3 0x22f9c5f30001) (w 0x17dc00045f58bea 0xe630380388003 0x1222fbc60f0091 0x184c03940498c22)) (q (w 0x416314810480e7 0x7320b0c63102c1 0x19b41b841cd8c7e 0xee633b83b886e3) (w 0x15aa1ecc67907b1 0x1aec2b546078d6e 0x15ae35e856a8c1f 0x7320b0c6b302c1)))) (q (q (q (w 0x1acc1b841cd8d66 0xee635983b886e3 0x1a5a308c6a50d1d 0x1a9403946138d4a) (w 0xf6635283d880e7 0x1962313c66b0c4d 0x19ac08246298cd6 0x18c636b8692820b)) (q (w 0x195a303c6d70c0d 0x1b2c34a463f8d96 0x196636586b88caf 0x1862307c6c10c1d) (w 0x1b0c31b46198d86 0x185636286148c6f 0x185a31ac6c50c69 0x1afc30d46178d7e))) (q (q (w 0x17ce35f85f28c37 0xe22fac6af0be9 0x1abc2fb40398d5e 0x634d80008bef) (w 0x3a024c69b0091 0x14c007402d805a 0xbe017800e80a7 0x3a018c031001d)) (q (w 0x1c1c007405180a2 0x19b6387800e8cd7 0x3a33bc725001d 0x1c6c00746798e42) (w 0xe001805a801f 0x16a002c00500b5 0x6c01a4007800e 0xce00d8032806b)))))) (q (q (q (q (q (w 0x1f6a00dc01b0055 0x1b9c335402b83d6 0x7ae2c587c480b7 0x19b2335c5990fd9) (w 0x1c1433b466d8dde 0x19e638086788cef 0x61a007c6fb001d 0x9c2347c16503a2)) (q (w 0x1a4e3c9867902d2 0x1a56018802f0a5d 0x15e234bc0c504e5 0x10aa34dc225081e) (w 0x1d4a352c42f0226 0x6a357c7690502 0x11b43b1401b80ca 0x220c13046b38f76))) (q (q (w 0x161418e85c08d6f 0x7e00f88e28d73 0x1aee3cb868b0f11 0x1af62e086b911e9) (w 0x1afe186831d0f15 0x114a360c4650d0d 0x14ba361c031005a 0x7ec0b646c58332)) (q (w 0x12c27646cb83ee 0x126c3de44ed809e 0x1b9e05784408daf 0x1bbe05082fd0499) (w 0xfc61f883ed0c09 0x1bee18382d706a1 0x1c0627384e9000d 0x1aea382c49b0f75)))) (q (q (q (w 0x86412e46bb8d7a 0x1ef425e87b88d7b 0x130426787b48e0f 0x12f43c047078e0e) (w 0x51c01c862e8e1f 0x1c8632c86d88e37 0x168a30dc61b0bb5 0x160c3d64725852e)) (q (w 0x1fe429d47c58f66 0x10623edc6310fc2 0x17c27e47e1873e 0x3ec3ea47ed80c6) (w 0x169614b85a491c7 0x169247ac58f08fe 0xc7c30245a58b1e 0xe241bd490b8642))) (q (q (w 0x162c293491d881a 0x24861f28036923f 0x97a495c6d90b79 0x1fdc2de492d863a) (w 0x118422e87ae925f 0x340b187e89263 0x8f249ac19f1267 0x61a49bc015002e)) (q (w 0x24e628f851b03ba 0xfbe24c83ef09ed 0x13da24cc0bf08a1 0x36a1cfc3a1073e) (w 0x166c3e143a1828a 0x102620485f28f87 0x24ee25d80a90841 0x3b22f6c4690bd9))))) (q (q (q (q (w 0x11b427b493d817e 0x20242f6493f87e6 0x12942f848098122 0xc01744a58952) (w 0xfec21e4941800e 0xffc28a860e9287 0x1fb438d84f8928b 0xa9c1488756928f)) (q (w 0x1ca437b87449293 0x37427b494b8e6a 0x12662cd849881bb 0x97c0f3861b016d) (w 0xffc1c1841883cf 0x66c1cd894087ff 0x1eac18387948c37 0x253e1fd87b8929b))) (q (q (w 0x97c2e080a91025 0xffa409c64d0db2 0x176c2f98603094a 0x1fa2252c3b50f92) (w 0x147a4a8c91f0732 0x163c392495386fa 0x255626289428e4b 0x1f2430183ff0bdd)) (q (w 0x132406e43ff876a 0x1004045841c81bb 0x255e049823e8803 0x3624acc3890855) (w 0x4600a80130022 0x4e238847f0ebd 0x17ea4adc08311b5 0x1433c45fb8522)))) (q (q (q (w 0x257e1e785c092bb 0x258624d84c10fea 0x258e05f859b04e5 0x19b24b2c40b085d) (w 0x1cc40018007000a 0x259e0a283528cdb 0x864496496985ae 0x25ae31f8662925b)) (q (w 0x41e08380770039 0x25b60a385f70c5d 0xfcc44a810309f9 0xb4448c496f88c2) (w 0x18124b8c30d1233 0xc342e0413d827a 0x25d61fd843892e7 0xfc24bbc4710bf9))) (q (q (w 0x226c27b43f180c6 0x25ee24d89798fea 0x8ea4bec4050871 0x1f1c3fa497f8f8e) (w 0x1b44351893e8f8f 0x130424d87f51303 0x261623f85a69307 0x163c14889830ea6)) (q (w 0xc7418687690eda 0x209c32649838eea 0x260e4c18960930f 0x1b1c3ff84c110bd) (w 0x260c3b784a70fea 0x2626322823a9307 0x10b24c1c9830ee5 0x1bc05b498b88e6))))))) (q (q (q (q (q (q (w 0x26360418430816f 0x17ca4bec39112f9 0x17fc353498f8a2a 0x264e44d84fe9323) (w 0x1dda4cac89b09f5 0xc344b349839306 0x265e16e85b092cf 0xfbc27e84ad0279)) (q (w 0x4f61f9846d127e 0x107a4c1c9830ecd 0xb644ab49998122 0x9421f42d9842a) (w 0x1ac28849578052 0x102c216499b80ce 0x1ac43f8512933b 0x16fa289c99b00ce))) (q (q (w 0x13744a0487f8a9a 0x145c2f9499b89c2 0xfec4a1860f0156 0x16824a1c9450cba) (w 0x544286499f8b16 0x268e10183509343 0x252147c28f1279 0x1b4a49ec0fb01ee)) (q (w 0x18c424746298c52 0x12bc48549a58d8e 0x1fd44cb890b8962 0xa3e0a8828e932f) (w 0x249a4d3c5e50bf5 0xe4c45e492785b6 0x250c36648bd8a96 0x85445e85db132e)))) (q (q (q (w 0xc7e1fd831f0642 0x242c0e483a50aa9 0x1ac440d841f047e 0x1b34367867f0c8a) (w 0xc7c2dd84d7132e 0x1dbc3b8809107f6 0x120423d84750ea6 0x1db43ba89a708b2)) (q (w 0x85418e830d0ed2 0x1c2c375872b05b6 0xc8636c884c863f 0xc7e4c1831f124e) (w 0x12421d2c0750039 0x11ec2fd45bb87fa 0x242e23287b6917b 0x249e00280070059))) (q (q (w 0x10b42178115106d 0x21410b823a906f 0x10141c8843e9287 0x97c0f282608723) (w 0xf5409287c8880b 0x26a609580c8932f 0x164c273854f0bb9 0x8ec403841c9357)) (q (w 0x15fc16d849f100f 0x26be1458270935b 0x26c62d583410589 0xed22b3c5670471) (w 0x26ce12f84050622 0xc4c10986e10f99 0x26d60c1851c8dc3 0x74e16381d30599))))) (q (q (q (q (w 0x26624dbc4030c1d 0x9324ccc3fb08be 0x26ee15089b9813e 0xd4a4cec46f1339) (w 0x226427c49919322 0x1a1c3eb85ec937b 0x1b1a3ebc45b07f6 0x226444a49bf8c0e)) (q (w 0x270e2c387d89383 0x83a4e2c5e50cdd 0x271e0d481ad03da 0x972428c5e510a1) (w 0x12f444a49c98626 0x152c26b85c4912b 0xc1425d85dc8b8b 0x273604889ac9397))) (q (q (w 0xe601c865b05dd 0x168a177c0b30879 0xff44e6465b8b12 0x93c1ab8250939b) (w 0x205640a823a86af 0x16c24e7c4af0b5d 0x48c2e049d185d6 0x48e2c2832504be)) (q (w 0x274e2be897f0b61 0x192e06c864b04c1 0x117c40d84cf0c01 0x2312300c3fd0afe) (w 0x275611d86450d9a 0x24422f86831035 0x24425389d48d07 0x265a4eac2e50afa)))) (q (q (q (w 0xc1c41649978bde 0xe4c21c482d84fa 0x2cc12f49d789ae 0x161c109827d0622) (w 0x133c4af88c48167 0x18ec0c54311893e 0x257e41387cc8c77 0x209c46249d98c9a)) (q (w 0x11cc4b249db8cc6 0x27760e387d492cb 0xb8411c81c906a1 0xb8631c818a8393) (w 0x18e61fe849f0839 0x15ec4efc49f0b65 0x278e22f868693c3 0x14b24f2c0af04c5))) (q (q (w 0x14b62c3864f0cba 0xd424f3c3810fa9 0x55c11c41e183c2 0x7940f0415d82ba) (w 0x796413866283c3 0x25520f7c1ef041d 0x12f421e49558b06 0xc1413949e98806)) (q (w 0x15a42f649eb8152 0x10f22b4c4a713aa 0x9e24f6c403099e 0x133c42f49ef818e) (w 0x27ce09580ca93e3 0x22f23e3c7c70fe1 0xa3413748bd8bca 0xa34195889693eb)))))) (q (q (q (q (q (w 0x10f408e80d693ef 0xf5421e40ad815a 0x131427b40d7887e 0x27e62cb852e87ab) (w 0x16f24fdc5750499 0x7c02349fd899e 0x239600f88e4808f 0xc234ac01f0d29)) (q (w 0x7c3614031803e 0xbe00f802e8d87 0xb2029c01f00a5 0x7c028402d803e) (w 0x250600f894080a3 0x20da30dc01f0c35 0x7c4934837803e 0x7e00f899a924f))) (q (q (w 0x159a4cdc2050c09 0x9f412e45678ab2 0x1784492425d8426 0x280619d85d693ff) (w 0x13e41f481010c09 0x1022080c3ef09ee 0x45402343e9880e 0x11c421541158792)) (q (w 0x117c43e44078816 0x21f60ef80468813 0x147428f8111078e 0x280e111824f0496) (w 0xbe617b82f9008d 0x93c125811110f9 0x281600580a490fb 0x10b2503c191034d)))) (q (q (q (w 0x1d40664a09813e 0x14aa505c0f301e2 0x1ffc4154a0d8312 0x1940258a0a9057) (w 0x24240cf4a0b80ce 0x100c3908834941f 0xdb419883008e43 0x284623a8512906b)) (q (w 0xd4a509c4a70b5d 0x15ec45a4a1583ca 0x285e24f85ae916b 0x1f6250cc3850771) (w 0xb5c2d847d98626 0x231444086389437 0x287624f857b0122 0xa2c39a86e50d15))) (q (q (w 0x2874398857b0b4e 0x1d4439e846b093e 0x142c2ef85e50976 0x1d3423a8a110b1a) (w 0x1ac03387450972 0x15ec372468b8e52 0x1a2c466885f1423 0x1d3250ec68b099e)) (q (w 0x28744654a1f8bca 0x2886146883c943b 0x2872511c091046d 0x16e44534a1d893e) (w 0x19c25c850f086a 0x229e3458a1d00d6 0x20c2512c57b0bf1 0x20bc39887390682))))) (q (q (q (q (w 0x289e457873d118a 0x20fe40d883f0e61 0x2a451386cd0cfe 0x1a24343843d0e6a) (w 0x143c25d849f144a 0x1ac03384b90b12 0xfec394845f0af6 0x229c3a88a1d0d16)) (q (w 0x117c41f4a258e9a 0xb3c1c38738907f 0x16ec4ef882f01ea 0x19ec33f86310d9a) (w 0x1cf425d849f107e 0x1cd425c88af0a1e 0x28942c085870e9a 0x19c50e88a70ea2))) (q (q (w 0x1a2c394857b00d6 0x16ee240874c8b03 0x266a345c5810a26 0x22dc345483f8406) (w 0x229e14b85a68d17 0x3cc0788075014d 0x22be03380650076 0x22de45782a90e59)) (q (w 0x209c4cdc57b142d 0x170450bc6d913bf 0x12e4035850b0976 0x1604240868b0ea2) (w 0x23344a54a1d80ce 0x12042898a1d0b0a 0x1a2c3a88581019e 0x16342c78a0a919b)))) (q (q (q (w 0x1cd437b84ee9297 0x120428588cd0626 0x19c025804f0972 0x1a2c3a8858100d6) (w 0xe1420c468b8e9a 0x16ca257c57b095e 0xba62bd82e90962 0x1a2c39e8a1f0a25)) (q (w 0x1d322c0c5810b76 0x16043a0851308f6 0x144c50f873c8a27 0x1d342ef88208b77) (w 0x84c11d468b8a26 0x210c39846f785ca 0x16043a0847b0f9a 0x5f428e47318b1a))) (q (q (w 0x114c1b9854100b6 0xf401f809b1176 0x1634205840708f6 0x12e42c0874111b6) (w 0x1bde2be86f69043 0x1cc439a88210cda 0x1b6c36c8645104e 0x236c04188d50b7a)) (q (w 0x16ec026804b009e 0x11ec28584bb0d16 0x1ac2c087410e9a 0x13c27780670972) (w 0x11ec28585b90096 0x1ac2c087410e9a 0x1cd2035c0670972 0x169a277c8d10502))))))))) (q (q (q (q (q (q (q (q (w 0x13bc394868b9296 0x1d3423d806b04f6 0x232c2dd85810e82 0x116c4aa406b8a26) (w 0x144e10f89ae89df 0x16ba2b4c2830ad1 0xfec2538439122a 0x16fa2c0c583098a)) (q (w 0x2c00e45bb9142 0x208610982608e63 0x214a45dc3310ba9 0x240534853860e) (w 0x63e0c782709197 0xf401d883506dd 0x33241ac06900ce 0x62440548cd88f2))) (q (q (w 0x2356189825c9017 0x11c42fe80e10841 0x164445940e191b6 0x11fc154868a9167) (w 0x1b6c32e86870e52 0x247c39a85430b7a 0x1314201874d10ce 0x1d1401b84610b06)) (q (w 0x1ac3a4872d009e 0x1082345c00b0ea2 0x1d3448ac8db00ea 0x1ac34584b909da) (w 0x1d3443380e08d17 0x1cb403584b909da 0x2004154801c81c3 0x13b62c5803b0c86)))) (q (q (q (w 0x11fc21388050039 0x7aa276c03b09da 0x10c41c4805b006e 0x13b602784b909da) (w 0x1cb434580e10e9a 0x15f416d85b081c3 0x20e60c188388d17 0x1d32433c3891009)) (q (w 0x102c02d803703d6 0x13c070840d081e 0x5e450340e18e5a 0x212a4a5c06900ca) (w 0x12e43a689150b9a 0x13c294852b006e 0x16e4a5805b0b22 0x9f43e682e51149))) (q (q (w 0x84c3a689ff0e7a 0x1474336816f0afa 0x65c39a8541136a 0xf4027803f00b6) (w 0x384396804d0096 0x12e420384ec80b7 0x2c1c4840d0e9a 0x20e202dc72d00b6)) (q (w 0x69a070c06900ca 0x3a2203c17902d6 0x12c15488af119a 0x384053806700ca) (w 0xa9441a44b98076 0x3a2276c0e10bc2 0x1ca439a826b84d6 0x8fc11c809104fa))))) (q (q (q (q (w 0x1940d681ab02de 0x20d6108806900ce 0x9ec15489d50e51 0x1f343668645106a) (w 0x15ec035874905ca 0x19b4108805b0e82 0x13c026804b01c2 0x1cd41138738906b)) (q (w 0x223411f827f05b6 0x20e6108857b0122 0x20e4394826b0971 0x5bc2d786cd0c8a) (w 0x1cf415281ad0356 0x38433680a7106a 0x194026804b009e 0x129c01d806900ce))) (q (q (w 0x1d042bd806b0e92 0x1fa201dc72d00b6 0xf407482a9030e 0x8ea034c06700ca) (w 0x1ca4135c09104fe 0x16dc366864500d2 0x1ce4336873505b6 0x8bc03e82250456)) (q (w 0xec004800b00f2 0x129c026804b009e 0x1d042bd806b0e92 0x274a01dc21100b6) (w 0xec3a6406985b6 0x129c4a984188077 0x1fc40b7806b0e92 0x119c3a444b98af6)))) (q (q (q (w 0xff425c47f180d6 0x1b3433f86450fe2 0x1d2425382db0b6e 0x16c3a0857b00d6) (w 0x13c026804b0cda 0x1ca423c88b68973 0x18e23f8c74d00b6 0x1d042bd87f10122)) (q (w 0x134025866d00b6 0x1f841ea4835809e 0x16bc2c086d10d46 0x1d141fd85ab0ea2) (w 0x15ec0358749094e 0x15e241cc05b0e82 0xaa42ce8939082a 0x27a405480e901d6))) (q (q (w 0x1ac3a4806700ca 0x5bc28f40658e8a 0xdf441c806480cf 0x216c47387290106) (w 0x197441a87451036 0x15ec0358749094e 0x19b401d805b0e82 0x1d34027804d0096)) (q (w 0x1d2201dc4b90e72 0x1d042bd806b1426 0xec40b406580b6 0x15ec0358749094e) (w 0x206201dc05b0e82 0x15ec0358749094e 0x1d1225cc05b0e82 0xec234845b0fe2)))))) (q (q (q (q (q (w 0x16c3a0806b0e92 0x11e43a2403b8972 0x167615388af1092 0x8e40b785410a39) (w 0x19142ce873d05ca 0x17b439480650d9a 0x12e401d85610ac6 0x129c01e803f0e9a)) (q (w 0x1d042bd806b0e92 0x134025866d00b6 0x9f4469403b809e 0xe7c2c0403d8e7a) (w 0x1d143a888e7098a 0x22bc23c84ed08b2 0x1cd413f87290e5a 0x1ac3a484a711a2))) (q (q (w 0x19b402d87410af6 0x9ec027804d0096 0x1a8c366867f0e9a 0x1d2425385af0da2) (w 0x16c3a0857b00d6 0x19b401d874d007a 0xee026804b009e 0xec3a680e10e59)) (q (w 0xf62bd8a128077 0x9d200ec0090039 0x87c2cd80bf0512 0x89c1a08270807f) (w 0x131442f404b8b2a 0x13e22185a0809b 0x15e202dc4c10dc5 0x15e2032c5930816)))) (q (q (q (w 0x9f4449406b845a 0xe7e2be82e501c3 0x12e6004817d11c9 0x982276c31d0d79) (w 0x189c34245618432 0x167600289408b03 0x1dd2371c03b10c5 0x1434a4729832e)) (q (w 0x1cb601d8003000e 0x26a239ac07b13e5 0x89c4d8473980f6 0x1a5e2cd86968e7b) (w 0x27b2200c57f0801 0x15ec31c47418b06 0x1d162c9886e8c73 0x17b2373c5870dcd))) (q (q (w 0x15f44e845ed8afe 0x1d362c189d68e93 0x27522e2c5830b89 0x161c46747518506) (w 0x205e2c289c88fe3 0x13240dc57f1119 0x17c4b6404d8b06 0x1f5e2bf87d6906b)) (q (w 0x1a0a370c27d0dc1 0x160c18846838afe 0x20e610a89cc8623 0x20223ecc5830fb1) (w 0x8c418f48098afe 0x212610a89ac863f 0x1a5a3f0c5590fc1 0x9fc3f846978456))))) (q (q (q (q (w 0x1b862c286e08fe3 0x1f622b4c57f0ad1 0x16e418f47d98502 0x21261fe8848863f) (w 0x16723f0c5650fc1 0x1d443ab459d8076 0x31c22847518f16 0x21be0fd859c90c7)) (q (w 0x270a446c1310fbd 0x4cc4374815902a 0x22960c982709127 0x22be24d849f0f5d) (w 0x22de01d8003124d 0x2336140830712d1 0x1df43bc87550ef6 0x234613e8768919f))) (q (q (w 0x211a469c9bf0b5d 0x12f427b484784fa 0x8643bc48e588b6 0x86446948e78ef6) (w 0x249e1e78972922b 0x14a24a0c1db0589 0xc141b6494b833a 0x25b623a844c92ab)) (q (w 0x286a4d4c1910351 0x1be24d6c8bf079e 0x161444f41938326 0x86413246f98b5e) (w 0x1b643e74265863a 0x30e06180508f9f 0x19b626e84e10cd9 0xd4244fc1510a21)))) (q (q (q (w 0x18ca102c2e7040a 0x15442ee46378c6e 0x26c600580ca935f 0x9e24e4c1790d95) (w 0x162c29449cd818a 0x12cc25a804693a3 0x7ec0cf49d58076 0x27b603a80c893af)) (q (w 0x114420584130149 0x223429440a593da 0xec2cc82750a56 0x7960f28a1a911b) (w 0x27ce0ef81dd04a5 0x28a17cc03b05f1 0xf0628685110782 0x21f2286c57d063d))) (q (q (w 0x60c4da851f078e 0x1c0433c45118076 0xec27484e7000a 0x12f430485d6940f) (w 0x139c00146098976 0x281e01d8a0709d2 0x282e2be80850475 0x257601d800712b9)) (q (w 0x3fa509c1dd04a1 0x15dc2164a1d8212 0x27c086810f1372 0x11e01d8046943f) (w 0xd23efc03b0fbd 0xec01940358076 0x1f9e01d87e68067 0x1c02456c03b1159))))))) (q (q (q (q (q (q (w 0xec00347018076 0xe01d8002800f 0x186a002c03b0009 0xec41b461b8076) (w 0x7e01d801e906f 0x21f2501c03b1405 0xec08a487d8076 0x45619582708077)) (q (w 0x153c2ee83e30a5d 0x942512c5730ade 0x1812156c24b055a 0xbcc0234605875a) (w 0x15442ea4a2785ea 0xb3c24d85b49453 0x14a4490852a9457 0x28ac0be824a9243))) (q (q (w 0x209c4b087810536 0x15dc26085c10db2 0x1edc207840d001e 0x11ec41149618816) (w 0x15bc4b087b51047 0x21ea4b0c40b0f6e 0x4c3da8707028a 0x102c3db845908f6)) (q (w 0x209c2da40138b72 0xa2c40b878e90f7 0x5b40c485a704f6 0x1e0415a81af02fa) (w 0xb5c2d8868b0aba 0x18fc41386db0c9e 0x3c2bb856f0db2 0x4c3db840f081a)))) (q (q (q (w 0x213420589610f4a 0xa440cd82708027 0xc743d2878f0c7f 0x15bc0098305061a) (w 0x103c206800f0aee 0x1f52007c40b0f6e 0x86c10e82df05ba 0x9c2009c2bd0572)) (q (w 0xd1c0ce89af0aea 0x11c446049618b32 0x1b343e64a2b8b1a 0x62c31b8172945b) (w 0x15f411c81c90c6f 0x11a0e4c2e503c2 0x124a0f0c2fd05f6 0x113c22a42fb893e))) (q (q (w 0x65c2cc827485fb 0x115643584fa889f 0x3b6151815101d9 0x55c0f181c70c6d) (w 0xd042d585dc83c7 0x1ddc40287868c6f 0x1c04208845690d7 0x153c2a888b68e03)) (q (w 0x6741a38270945f 0x28ce0be824e9463 0x28d623e89d50859 0x142a106c1d70419) (w 0x28de021810b0146 0x28e6023838b0855 0x6ac0d481d7041d 0x198c41387fc8353))))) (q (q (q (q (w 0x115a0ebc2d712d2 0x243a107c19d0c36 0x1ff60cd80050a9e 0xe641cd80030061) (w 0x87c143883c921f 0x115c20980509477 0x15433585250e02 0x149627480c70692)) (q (w 0xa1419988b704e9 0x1c0619a86e3043e 0x19de00180070ced 0x13f251ec3990a5d) (w 0x21bc2954a3f8d46 0x290e17283529483 0xb24f7c34913dd 0x9e44e68a2f147a))) (q (q (w 0x31c5174a4593de 0x29261cc8030948f 0x292e04888490f2d 0xd2405dc0bb04dd) (w 0x125c2f64a4d8526 0x29461148050949f 0x1a2c529c629056d 0x6744e64a5585b6)) (q (w 0x1b1252bc22b0006 0x67413c8a450896 0x8a4524852e948b 0x139c52b819d148a) (w 0x14941074a4589d2 0x295e2ec8a4704f2 0x296627484e70b39 0x238a52dc1f9033d)))) (q (q (q (w 0x27c4b248e381ee 0x12432f832894bb 0xe6c05e88b68093 0x2012194c8c308a2) (w 0x5e43f4465f86fa 0x88c11280309187 0x8742f94a5f8af2 0x298e1fe841894c3)) (q (w 0x138426e80050ced 0x60c14c82528cef 0xc6418d87c894cb 0x10c02283008637) (w 0x9962c282648603 0x299e098812b0599 0x21b2534c59708a5 0x161c3db486d8b22))) (q (q (w 0x11a43af4a6b8f26 0x1d82536c7b50f5a 0x1eba537c45b08be 0x29b4537875d08c6) (w 0x1e6c1fd879894db 0x784142824a94df 0x3c408580a694e3 0x11843dd40a781de)) (q (w 0xd1c00240f18f6e 0x15d40b64a738692 0x29de0df816c94eb 0x1e1253cc5850f25) (w 0x11417f4a7b8afa 0x160c3db42ff8086 0x9f43d44a7d8f7e 0x119c3da4a7f8f26)))))) (q (q (q (q (q (w 0x2a0e1b980369503 0xada542c21f049d 0x1ba2543c21505a2 0x85415b40118022) (w 0x942544c79f0f0a 0x85452a4a8b83c2 0x2a363cf878514ab 0x1efa547c5450f0d)) (q (w 0x15ec3bf4a9194f2 0x1a2c3c24a938afa 0x5740e44a958f3e 0xbe617c82508393) (w 0x1df254bc2850499 0xad254cc2db05ae 0xa245424a9b8c52 0x227e2f1889e953b))) (q (q (w 0x1d62538c21f14e1 0x2a1254fc79b015e 0xc7c3bf4aa1850e 0x1b0a18fc7990f66) (w 0x2a8e2b88223044a 0x2a6e54c8a9b0fe9 0x1b0a17cc22105f1 0x165c2bc822f045a)) (q (w 0x2a9e2cb844c954b 0x1e0a554c58f0af1 0x67413c48cf919e 0x237646e88e69557) (w 0x1b0e22980750d85 0x1e22473c2db0575 0x1e0a556c7970626 0x5fc1254aaf8d16)))) (q (q (q (w 0x29461158a5082ff 0x5b2558c17502d9 0xc1c3d1418d831a 0x1d603a802c9567) (w 0x1a5639686c50d29 0x1d1a362cab30f19 0x53c075472d8fda 0x2ace1728796829f)) (q (w 0x92a55ac2190575 0x27d2125c21f050e 0x1eca55bc02d005e 0xc4c3cb494f929e) (w 0x25364a687a09573 0x1dea03dc07b0059 0x1e5a55dca991566 0x16cc54c877b118a))) (q (q (w 0x2a2e5518a8a957b 0x1eb2493c927105d 0x12498c9311502 0x263c2ed4a7794ee) (w 0x1f8e3f185b0931f 0x12540c1bd02d9 0x8b453b8aa38332 0x2afe2c485d694ef)) (q (w 0x2b063c983130f51 0x28a2561c2db0f09 0xf9c2a94a298b22 0x144e2c78512958b) (w 0x1eba4b6c58d12d9 0x1afc4a64ac787e6 0x2b262c684568d7f 0x2b2e3d482e50f09))))) (q (q (q (q (w 0x16ca566c1db0605 0x25040c34acf85d6 0x2576001895c9283 0x79a372c6e50b7d) (w 0x2b043df41238246 0xb6c10a82b483cf 0x2b4635686dc9583 0x2572380c70104e5)) (q (w 0xdba569c32d065e 0x63a1b7c2a302a2 0x17c27f418f8452 0x8543c14ad580c6) (w 0x1a5c55b4ad78f3a 0x2ade2cd828d031e 0xdae513832d06d5 0x2a0256cc2150c0d))) (q (q (w 0x4341264a81845a 0x2e4016410b8216 0x4362ca86368173 0x280231bc20b06c9) (w 0xdec0294a018bc6 0x270a56dc3e507c2 0x4240234add860e 0x2a860c18aa095bf)) (q (w 0x1e8c3be881b0eb5 0x286c1838a5295c3 0x2572529c21905ae 0x3224aec3390676) (w 0x58c0174ae38016 0x1174232875c95cb 0x169624085a495cf 0x25a225cc2230971)))) (q (q (q (w 0x22042b449698502 0x2ba60ed80468ad3 0x2444c4c9891459 0x193c4234aeb8506) (w 0x25a43c64847945a 0x1d6a4b4c7a30d8a 0x2b72576c27d04fe 0x2baa56ec2190502)) (q (w 0x2772575c2d7042a 0xc1c52982b500e2 0x286c363865505ae 0x120415385a880e3) (w 0x86442345a98bca 0x27760b78952908f 0x1d52577c17d0fd1 0x229a578caed0502))) (q (q (w 0x8da453c58f0902 0x19fc322883313ba 0x205211bc09108be 0x25e240ac09104fe) (w 0x17842d1483387e6 0x5f45014af38b12 0xd861b081ac9407 0x1e32125c1830496)) (q (w 0x1eb43d1875d15ba 0x2bde09f84f895eb 0x2be602f806106a9 0x28ca01dc1df0075) (w 0x137c33b4a338446 0x1f062cc87c08cef 0x1afa578c34d15e1 0x67430d46bf8566)))))))) (q (q (q (q (q (q (q (w 0x24b62c2892c8c37 0x26ba4e6c59b1399 0xf242a049af8b22 0xa3e23b828e95f7) (w 0x28c24f7c59313dd 0xff45274a318b2a 0x239e10a88e6949f 0xb62500c4e51401)) (q (w 0x85403442d98afe 0x282e10b8a0a80d3 0x1ff2472c49711c9 0x16644a547fd8b2a) (w 0x2bf600688c29297 0x28da291c5230a49 0x165c19441138226 0x83e2cd820e8653))) (q (q (w 0x2052292c5511489 0x160c39048158afe 0x135e26b882a8e43 0x2a6a415c59514ad) (w 0x15f45754a37842a 0x8de2bf8236948b 0x402409c5851025 0x86403841018fda)) (q (w 0x1fb611589cc80e3 0xbea42cc59910b1 0x15444a542fb87fa 0x26662bf89989297) (w 0x2052292c3470a49 0x160c26b48158426 0x27361188a3689af 0x1c2423c585108d)))) (q (q (q (w 0x12a420e4017802e 0x2a1a038c57f0126 0x1b6445f44a98616 0x9ae2bf826a917f) (w 0x222a51bc2a90b45 0x220c56e4a579136 0x19742774a9b8d0e 0x2bc35b44ef8db6)) (q (w 0x17e625385f88d6f 0x20824c9c9931189 0x129c2d94aeb8162 0x70257fc57f05ca) (w 0x2c421f41d383a6 0x2c0e14f85109603 0x2c1602180410a81 0x120a583c67f0811))) (q (q (w 0x16ca584c5a1054e 0x221c2df497f92fe 0x2c2e3718274910f 0xc0a33ac0bf0ce9) (w 0x7c40d5430383be 0x2c360c0851c8357 0x229241dc27d1075 0x168a452c227067a)) (q (w 0x16740d44b0f852a 0x1d74140878c8b3b 0x259c3aa4b118f46 0x97c4968ab892cf) (w 0x2c4e15083b29573 0x1d7258ac2a90765 0x231258bc46708da 0x209c40945698ad2))))) (q (q (q (q (w 0x22de06388b69633 0x258a2b4c4a70ad1 0x163405f82971616 0x2c6e13f881a9617) (w 0x25fa58ec2a90b4d 0x146a58fc21304fa 0x9aa590c51f03ba 0xef4023426b8426)) (q (w 0xdaa591cb210a36 0x3449c436b840e 0x2c9e057875a964b 0x278a181cb050605) (w 0x1e2c3ad89e387f6 0xa544524b298f4a 0x2b96572852a914b 0x2cae29483e50a55))) (q (q (w 0xf761f083dd0a4d 0xf86295886f0a4d 0x1ef2596c295112d 0x290434a4b2f8a8a) (w 0x149c0fd85529483 0xc429541fb8a56 0x2b442df402f805e 0x7f42a94ad18a72)) (q (w 0x1b8c3ef85289663 0xe6c4b64b3387c2 0x1e543f88764966b 0x227259bc7b90f0e) (w 0x7dc29445018a02 0x7b429441f783e6 0x120458e41ed83e2 0x74e0e982cc913b)))) (q (q (q (w 0x2ce61f183e70a4d 0x74a450c8a10b79 0x2cee02a8051045e 0x2cf62a783970a4d) (w 0x28a259fc343135d 0x2ca43d14b418686 0xa54446883c9653 0x1141c64b43832e)) (q (w 0x2d163f48939030e 0x25fa5a3c03707c1 0xce4514497f8afa 0x233c17282389693) (w 0x1b3436986450bfe 0x261c56e4b4b91ba 0x2d3e04b842e969b 0x6ae2ce886f0355))) (q (q (w 0x2c7a2cec47f1639 0x8a42bc486f85ca 0x1cd639a827896a3 0x1f925a9c1970351) (w 0x6542944b55845a 0x194e0a5865296af 0x2cf25acc22f005d 0x2d642bc4b5b8b22)) (q (w 0xd92035c38900d6 0x1e12103c2f3040e 0x2abc3ce48339066 0x146c5828b22955f) (w 0x14421bac3dd06ea 0x5ec28e43dd853a 0x268623e89a09647 0x1e120d2c1810349)))))) (q (q (q (q (q (w 0xec5094a7f94fe 0x2d66054843a9427 0x2d76145821f1461 0x17c205ac0250169) (w 0x131c1774b5f85a6 0x1e4418387a685df 0x64459544c78f3a 0x21e452687e696c3)) (q (w 0x29362c887c1032e 0x22d20e8c1d10381 0x5a40cf4b638cbe 0x2d9e29189ee96cb) (w 0x10fa5b4c09112fd 0x9f412d443f8c22 0x2a643bd425b860e 0x16442a885d28c23))) (q (q (w 0x16541a085d69533 0x2db6582851c96d7 0x46608d811904bd 0x46e4a782ef0f71) (w 0x253e2e685cf026d 0x2dbe3cf80690f09 0x1a0a5b8c9d90fb1 0x1a0e14182e5093e)) (q (w 0x2af2432c2e510c9 0x2c7a5b9c6bb079e 0xa943d582e5093e 0x1e5415487650122) (w 0x1e1c3d9857f052a 0x287c0794b1f853e 0x3ce05082a108fe 0x15d441e81971119)))) (q (q (q (w 0x1f0419a87de907b 0xb944c44a1f91de 0x2c5c23587609313 0x2dde1c7891e96eb) (w 0x11a5bcc1631241 0x2fc0534b7b830a 0x11fc2078b4e814f 0x161c23189e8969f)) (q (w 0x5fc0234b7d815e 0x1e44189883a82ff 0x16fa5bfc7830f4e 0x2ae247bc8f7155a) (w 0x193c2c286bb1276 0x1aee33087ff0cca 0x113255cc4c1127d 0x2acc4e94b818266))) (q (q (w 0x11d4228406980d2 0xb5c2da4ab389c2 0x2e1624f87a29707 0x1d7c3da888f0f49) (w 0x1af454f8262970f 0x253435f8aac8d7b 0x100c1fe87ac8d7f 0x243648687d8929b)) (q (w 0x1fec36d864f0cba 0x2ab60c889208ff7 0x1e725c4c49b0f69 0x1e9c3c8876115ba) (w 0x2d7e16a8b5e9717 0x1fea5c6c1b70569 0x6845a247fb88c6 0x247c1cc895102c6))))) (q (q (q (q (w 0x28241e284b6971f 0x102c23f80f314ba 0x10bc1c584b69723 0x14825c9c40b11b6) (w 0x10341c484310076 0x22162c78884972b 0x8a433589c9116d 0x2cac43c87ed005e)) (q (w 0x1f041cc81970b2e 0x27264eb852a8fdb 0x1bea4ebc58b123e 0x29245c041e583ca) (w 0xe7610f8223073a 0x29a2320c58d0c81 0x2e0659c83e10266 0x165c225813307c1))) (q (q (w 0x2e6610f8510972f 0xb0a5cdc4a70f65 0x2562161c2c90aea 0x162c52042c988fa) (w 0xc33cc0310cf2 0x2622520c005000e 0x26262be827d0426 0x1fea441c8831041)) (q (w 0x84c5b847fb898a 0xc42c583e096e3 0xe0028003000e 0x160c3a084cf125d) (w 0x250c0398646800b 0x100c07d80ab010a 0x16242d04007842a 0xff440440318bbe)))) (q (q (q (w 0x20d427c4073892e 0x73c0d3408581ba 0x3762c8852a8157 0x13fa0e7c9cf0be1) (w 0x14aa323c14508da 0x9321bcc92106f2 0xf1c21548098516 0x250e1a48a40925f)) (q (w 0x7a62de81e90b81 0x9401388210e21 0x27f4267867c939f 0x8a452487a50b06) (w 0x2d0c1c785430456 0x11642c787c110f2 0xe64528467d910a 0x1f043ef813104ea))) (q (q (w 0x165c43c87ed032e 0x21c43fb874084eb 0x2e761fe88d294a3 0x4025cfc163033d) (w 0x40626088f903d2 0x2d22144c28912c5 0x197421d49638bc6 0x2bcc3944ba18d9a)) (q (w 0x1654294876d050a 0x17843374ba391de 0x228645087be974b 0x1ae25d3c49f0f61) (w 0x1edc26784031206 0x1efc3b187930f3e 0x14e02986789207 0x88c1128867005d))))))) (q (q (q (q (q (q (w 0x7840bf402f8ae2 0x14a0bfc2990dde 0xd8440e405180a2 0x2012029c2990b16) (w 0xbe017817f078e 0x114a0f0c1350c39 0x165c2bb82231492 0x14a459585528533)) (q (w 0x27e40f086e286c3 0x2b6c0fd41e19492 0x18762cb8a490a4e 0x5b2197c32f1481) (w 0x2b1c27b46798322 0x2b6e26087ae90cf 0x2ea63b1846b0f61 0x24a434d839d0531))) (q (q (w 0xe2430e42998b2e 0xf94553439d801a 0xf963658ac50aa6 0x2a2c0a684290a15) (w 0x290405182b109c2 0xe6c0cd81910332 0xe2c1f285270a52 0x1440be8a030a3e)) (q (w 0x15d42cb86b3073a 0xe7622c8ba90532 0xf9605084b50859 0x146c0c2838b008d) (w 0x284c57d45538a3a 0xf7c1db461d885a 0x23fc094850a876f 0x275451c43df89c2)))) (q (q (q (w 0x3242f186a88d37 0x5b40cd81910562 0x26c1ce8051101e 0x7540ec81df10fa) (w 0x1141c485530c3a 0x1acc1f2869b030a 0x2ea448582990aea 0x61428f876308b2)) (q (w 0x116435983e50d36 0x102c48540c99752 0x3265d487630192 0xe763db84650ec5) (w 0x1aa65348b97154d 0xe64509caa709ba 0x66436585289473 0x6445b088d70d97))) (q (q (w 0x29a62b6857511af 0x5fc0b6802b034d 0x2ac2015c22302ee 0x6aa055c1750156) (w 0x24120bac1a900aa 0x279a0bbc49b134a 0x1064257808f010e 0x15ec1fe846b0c72)) (q (w 0x23e0858152810f 0x147c28e83c710f9 0x220431c410b843e 0x16a0bfc99b02a7) (w 0x6ae3d987af158e 0x14243ec2131635 0x10b44ac80998132 0x1be24d2c47b0d36))))) (q (q (q (q (w 0xfcc32349e78982 0x2ac63de87ab1517 0x1d543c18a8b0ef9 0x2c6e2748a40958b) (w 0x28a63a28abf1452 0x2d861a283431481 0x222a5cbc7451452 0x17b45d5c8030d3e)) (q (w 0x163e2c78b0e975b 0x1df43c587d70eb5 0x219c3d747d78f4a 0x15c02c834a90cf) (w 0xe6c59c8a2a8697 0x27c0774b0f8b1a 0x2112077c47f0542 0x12f421c4baf851a))) (q (q (w 0x288e1728a229763 0x2ece209841100a1 0x1b3410282e9039d 0x2ecc49441cf8cca) (w 0x24845418b2485d3 0x24e2592cb2b0a56 0x226c44a4bb580d6 0x1ef436b8905176f)) (q (w 0x2eee00689209773 0x15aa05dc2930175 0x4cc520443f887e 0x8bc028456b87c6) (w 0x155c2ac8ad0845f 0x13962728a4095a3 0x20724c8c9911515 0x15c45814bbd8bca)))) (q (q (q (w 0x2f061f384ea977f 0x2a4a5e1c0a90009 0x162c2f08bc5903a 0x232434e4bc78f62) (w 0x1ebc0d584c11193 0x2a4c5898b170f66 0x2f1c2ab88250f5e 0x17942414bc98f62)) (q (w 0x2f2e14d881d0c86 0x2a4c3d88bc90b16 0x6ae49881aa979b 0x1b7c3518bcd0b52) (w 0x2f363d88bc9178e 0x1343d785e51789 0x1ecc5e487ad179a 0x2f163d8858b178e))) (q (q (w 0x1ebc23a841b1525 0x1e3426784c10f5a 0x155c42f85bf0626 0x2f143d187b10a8a) (w 0x162c400876e978f 0x1dba5e4ca930f62 0x11d42f38bcd90ba 0x16e45e2858b1792)) (q (w 0x1e325e4c7b11526 0x2104498875d121a 0x1ebc2f384c5064e 0x1eb42dc87a30b16) (w 0xa842408642921b 0xa2c5cc876e979f 0x1d743ec878d1733 0x2f243d6890d179e)))))) (q (q (q (q (q (w 0x1e8c3d8855d1526 0x1b6c32e864f178a 0xe3c3e0490d978e 0x225444d8b82978f) (w 0x1ec458987ad115e 0x2f263d78bc50f46 0x25a63ae8b9912d1 0x199c35188af1515)) (q (w 0x1e8c3d7875d12d2 0x25a65e287b11792 0x2e665d9841115dd 0x2c0e1108b030edd) (w 0x25a63d889690f32 0x162c4b485df1799 0x243648687b30f62 0x275c5a283971505))) (q (q (w 0x243454949699272 0x139627184e4921b 0x2a4e111822500a1 0x2bba5e2c543123d) (w 0x60c4e34aef801a 0x168c23a85e6938f 0x271a2fec58d0bfa 0x60c4da81ad03b2)) (q (w 0x120c2f289c7853e 0x2f262c5885d006a 0x24325e2c38f1789 0x13bc026490d8af6) (w 0x22c625e88b089df 0x26460a282811321 0x29024e4c9c90a4d 0x2d243a28a290676)))) (q (q (q (w 0xaec10d8a609693 0xc242ed87c916be 0x8743ea430b8616 0xaf416982d50436) (w 0x22ea10ec30b0572 0xae62d585890bc2 0xaf63c1888f0ef9 0x1d52016c0c10059)) (q (w 0x1e0c387877d1536 0x20402840c18f02 0x1dec4b3877c8103 0x8543b342d38f06) (w 0x100c3dc42d58ed6 0x1f5631180da8617 0x223e3ac846d0f39 0x22ee3d585830f49))) (q (q (w 0x1df2302c3af0c09 0x259e3d18a4f138e 0x87c1128a491391 0x2bc4576877c94c3) (w 0x15cc2f08b4895db 0x163402781ea95e3 0xaac2d1404f9766 0x29cc2c68af1009e)) (q (w 0x13e5d985730e8a 0x2d262c684430a4d 0x2bc45afc2ab0c85 0x2d2602785cf1692) (w 0x29ce539839b10b1 0x29cc5a4819113a1 0x13e5d9804f0b9e 0x27462058afd1765))))) (q (q (q (q (w 0x111c27485cd0d29 0x2b92223c4130822 0xaac32187e90886 0x2bc420584130822) (w 0x27ba34ac58d13a2 0x26bc52086950336 0x13c51489ab088e 0x2ecc2bb85730b1a)) (q (w 0x1d6c525877c809f 0x226c4f044478f46 0x22bc3bf8ac50c22 0x1a563668abc8c23) (w 0x1e8c3ad846b088d 0x1d6424f87c69497 0xa0c3b64abd8eaa 0x19aa562c7530ece))) (q (q (w 0x2cac29484491662 0x66c027858d0cd2 0x2bf415544499766 0x102c5d9858d0b4e) (w 0xb12224c44908ea 0xf02334c2cd143a 0x287602b814d09c2 0x16ca224c8250891)) (q (w 0x19fc413808705ce 0x130415e86a10d3e 0x1e0c3bf878708d2 0x1c34376877d0eaa) (w 0xaf6457890d0e5e 0x1eac57f88810bd9 0x54c46242e78eca 0x2445ba8153915e)))) (q (q (q (w 0x1e9c3b087af08d3 0x2312376c4490816 0x1e8c56d88671136 0x295c4624881915e) (w 0x2b945d6875a95cb 0x22bc58b88810982 0x220417387b29103 0x13c22486ed115e)) (q (w 0x55415e83f90816 0x1124027840b1766 0xaf6461876682ab 0x2ecc0f584430c85) (w 0x125c5d58a4e83d7 0xaf44e887530982 0xb9e5d984110816 0x1614182863f0f19))) (q (q (w 0x1a743ff85bd0b86 0x2b6c58b88af10ce 0x15dc2c682e70a8a 0x2ecc20581550892) (w 0x2e6c48685ae85cf 0x1d94527867f0d9a 0x1ecc5d98411057a 0x13e027840b05ce)) (q (w 0x13c3b982a503d5 0xeca027c44902aa 0x7ae0278155854e 0x29a15ec4790061) (w 0x11e42058413052e 0x1ffc2a58122814f 0x1b1c04585bb0c9e 0x25fc2c283130d9a)))))))))) (q (q (q (q (q (q (w 0xaf4172877713c2 0x1cac10988d1093e 0x1da4385876d0ede 0x33c205890d086a) (w 0x1d9c027801b014e 0x2ecc461877303d6 0x6a091c40b0822 0x163414b80a70cea)) (q (w 0x13e0278bb30aee 0x29e27e88ab0d0d 0x21b454c83451481 0xaa430541eb957e) (w 0xb9e1cc8526857b 0x20021fcc1ed034d 0x88c53044498b16 0x18fe01b81fa8b77))) (q (q (w 0x1bb623f82a90c85 0x219e3c884bd0f1d 0x22063be83130f0d 0x1d5c3bc82830f15) (w 0xa942f348c395da 0x163442585a711a3 0xe4c09e49d188e2 0x298609a8b32827b)) (q (w 0x2926524844b0cd5 0x2cac59c826d041d 0x8ac0f04a999666 0x4d458587df0452) (w 0x11e43e1839b0932 0x78434b8a4883c3 0xa5c23c84990f86 0x19c63388bb283c3)))) (q (q (q (w 0xa5c05f81e10aee 0xe644eb41e18b16 0xe643544697801a 0x1f7e44482388f87) (w 0x28245c885091145 0x2e5a284c2a108f2 0x24cc59248898b56 0x28dc23f832712d2)) (q (w 0x1c94193c58b133e 0x24ce4ec825c8e4b 0x2a724b4c49b13cd 0x297406649d9813e) (w 0x11fc4518129169e 0x19024f3c0ef0542 0x93a284c40b0a12 0x8941c589b915d2))) (q (q (w 0x4a44f38509019a 0x6c07988a301de 0x33604f82a108fe 0xd9c08781d9008d) (w 0x8ba077c3c906d2 0x5e40c6410f845a 0x5d65958174831b 0x89632188d1133d)) (q (w 0x1ef2116c18913f1 0x167c287422f9736 0xc4c3d243678a16 0x1eba1b4c4cf0f1e) (w 0x1e643ae87a303ae 0x5f40b64641921a 0x1d8454d87b482db 0x23463ce87910f4e))))) (q (q (q (q (w 0x75a357c6af0ed9 0x12d44d249b9860e 0x22c623188b0896b 0x1eba2fdc5e10bf5) (w 0x1de24f3cb1716ea 0x11ac31c49f99102 0x2ee43784a098122 0x22c2378c41708f6)) (q (w 0x1e043be87550936 0x2252524c7790f06 0x125c57b4a5d8936 0x2a7614188389537) (w 0x9541a086930cd1 0xcdc0c787748cd3 0x1e7c5d48a9d0f52 0x1d8c3d887850cd2))) (q (q (w 0x104c2bb85730b36 0x12e402780c70822 0x19c45d9840b017e 0x83a027c5770b36) (w 0xfc1a4834714b2 0x87c0278289017e 0x15c027820e807f 0x63e4f0875c809f)) (q (w 0x13c0628b5b00a1 0x1b8a01fc03f0972 0x2584520404f8692 0xfc0278273018e) (w 0x296201fc21f0b36 0xfe10f803f1462 0x105c4868019083d 0x9d200cc01507f6)))) (q (q (q (w 0x24065404f8522 0x2600480fe8197 0x142005c00b01fd 0x8ac028406d80da) (w 0x1de03b805081ff 0x142107c40f00a1 0x1fc028407d80fa 0x1e603c805080ff)) (q (w 0x14204bc09700a1 0x3f402840c5818a 0x14604d805081fb 0x83a04dc22901fd) (w 0x10344ac40ff881a 0x8ae2c189fc841f 0x5b2144c4111471 0x2ecc361416d8446))) (q (q (w 0x3f607e8b3a8447 0xbba114c2290ce9 0x85412d42ef8b0e 0xd262c189f084b7) (w 0x12d2207c2831445 0x2434482441381fe 0x12e62be886e896b 0xc7a334c0ff1349)) (q (w 0x1614443431f921a 0x29e23180a68ce3 0x17e233ac57d0fbd 0x230c5a545f98af6) (w 0x1aee12a86ba8d27 0x15e2361ca8b0ee5 0x11dc24c47df81fe 0x21be3f687748933)))))) (q (q (q (q (w 0xd243db85c3060a 0x16bc54886c70ffe 0x1efc2a28ba7121a 0x1e122e1c79f0b56) (w 0x1dd404180911542 0x12643b18ba902fe 0x170c25d84c10f76 0x1edc3d885731522)) (q (w 0x16bc36387ff0692 0x16ac3df8ba7121a 0x116414444998f3e 0x145c2f7840100da) (w 0x1e14109860f128a 0x1f243ba8afd01a6 0x21bc3c981e70646 0x134c26a83050f76))) (q (q (w 0x126442f884d0982 0x19fc3ff83490f6e 0x16bc1fe86cd0d8e 0x1d2c48687b1174e) (w 0x16ac3df86ff0e3e 0x5e446b406d8f3e 0x16ac2b685750eea 0xb0c0958a768933)) (q (w 0x2754513817b037a 0xf7c53b41bd8966 0x44c02380a302f6 0x6f4215842d0716) (w 0x2a9c1cd856d08a2 0xb0a0dec57308de 0x12cc4ea81bb144e 0x1d4061842d1482)))) (q (w 0x2a9c228839b00f6 0x170e237856d0ae6 0x2754281850506d5 0x6ec161436b8966) (w 0x26403b8a27008e 0xdac215842d0716 0x170c26e84e11482 0x3bc57308de)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(1,136903023509662),(2,572017631721873430),(3,287228385464659873974190284819),(4,89620802142363),(5,107212988186779),(7,7859263304748552077371),(8,1261091464453488645),(9,52173740461114651251205836322795208708),(11,1293546678321769575445306566635001869188071430),(12,1531272257656758277),(13,1376393),(14,810737553594581141),(15,8302039254095380144290),(16,121510263562434),(21,64382826981305529478176904),(22,873798943896756375),(23,1067470222628659369),(24,140204444491992),(25,11275534473),(26,1245321),(27,117661570228418),(28,1541621604640814286542195166150660),(29,15906611389),(30,25502163029),(31,77076954055248593349419175),(35,13691617436),(36,2555776748051376639547262783062022),(37,1148520721666203814),(38,210015244525655),(39,1121514517668749481),(40,959373385405841557),(41,75262753565502964730462344),(45,1585336894333059152),(50,1148555358363099314),(51,1605669),(52,7084387424625041489940),(53,9224480039475191783611),(54,138005354020922),(56,102762273731957281459183645),(57,29319587324378007657021465),(58,106663500767381),(59,5091441948521869688600626422309026),(60,106664641708181),(61,106663500800151),(62,106664641708183),(63,116011497177243),(64,63475763668198435427893396),(66,285878490688006545720827451032988253381124674264694790),(67,6896247071900093587538135578886148),(71,67706635115487758793293976),(74,10182981046451145187346),(75,959373384130699413),(76,959373384130732181),(77,13020618931),(81,14027440332),(82,4990022473165680812016753639096469),(83,240188780588227525095098417177),(85,6567820105896009425032),(86,56830176186674624883840518558694187028),(89,11437373174605322559519),(90,193134968324319696343904960528),(91,10256777031044749778965),(92,968380583385440407),(93,7010586999661312336025),(96,37222724793056208254452566532599242804),(97,968380583385489559),(98,968380584794800279),(100,136351589793881),(101,963859941059395735),(102,9187437915495692828825),(105,106115422920873),(106,58337681405931764070031520),(107,103367511405016791359545366),(110,17114382502),(112,93091568047718511887687716),(118,68010047216050380687458452),(119,77379997207428838781845688),(120,136354475982937),(121,9187437914944326279304),(126,9224245839648641007775),(127,14295916706),(128,4259921471595861698996825163097680426007838724),(130,130869614444426742494085140),(131,98966449619093),(133,101167352160420),(134,1148548761762881719),(135,13020651699),(137,8302034751047655989397),(138,74356059191786443801772198),(140,93696104703966975552135199),(141,56829649081746895622618752094952677407),(145,1121514518876684384),(158,479133691420892174431613678729987312631812),(163,10625612834976808796184),(164,10625756950164884652056),(167,65289115409551691525292168),(169,67707667714269987448725524),(170,136903627645081),(174,93091568025198314593247267),(176,128451984121095870547787811),(182,99517212180643),(185,160531650748450),(186,74357756314759222277750920),(187,522470889397829706),(191,5906276372),(195,810742502202319010),(197,161631296610338),(198,801736952349270179),(199,1711484416834371608),(201,74356059205296692592500905),(207,819750800968704162),(210,828759100070633638),(212,7084378482304758366344),(213,12987651865356541788244),(222,5091441950637563745470915236290723),(228,53175367100776296077086331572805058599),(229,11806208971939237896224),(230,15680002705022060412964),(231,8519585089466564895038757339791364),(232,95668988584098),(233,75564874330933331580174490),(235,35062427729942610318917657),(240,136903627563161),(241,2886000677),(242,4279937391515746623536),(243,1144050657680343103),(244,1720444884563509295),(245,9445881521099935301819),(246,16510230703),(247,105565935509676),(251,16510214315),(253,139654487195846),(258,1441187619047669805),(259,58337681401428164442693792),(262,97318457376933),(263,120960776315075),(270,427407614367284170649693415173317279662084),(273,74356907868122321326981269),(274,1144051209583919273),(276,74356870835014337444470937),(277,210015244632151),(278,130856313733159),(279,1144037464882528349),(283,127242652630747503533662233),(288,188421),(293,77680605182215325259997320),(301,93694149362605961423142934),(302,93696104744503220824875046),(306,11437553315291882373142),(309,11363577188362450542617),(311,855785096552431766),(314,118209849516201),(315,1121514519010992287),(324,123709555400899),(327,8302003213204337139860),(332,75565833687745197912793240),(342,5030565002197725974164590453653668),(348,1148554810150625467),(350,140754199847065),(353,855787295844155546),(356,8302025742199402553497),(361,53173663566573049668037835915203641396),(362,102266662354995),(364,11363577187812560371741),(368,19948973299755241034530820),(371,135255903887555),(372,137453383336098),(375,103366736641765695558180895),(376,1582186424452580546205703156662278),(380,918837140468826260),(381,190221216464922),(382,999917878962077846),(383,112712828297402),(384,112712626946228),(385,130305014341812),(389,139652339056723),(392,4685864854623414108213),(397,118477608298068373619736582),(399,76774611802784703456395348),(400,228706942369854),(403,1153058408167293081),(404,77077212327697068034736281),(407,927847638929727662),(420,25636626519),(421,1144028117692047546),(427,7121303499498463723668),(431,636376745177710374819410100378),(432,139654486933670),(435,75263934305763912939151520),(436,7896071254740224958527),(439,77379554359467530467483801),(440,128451984265228652957433923),(442,2015435),(444,135254293242022),(451,1148521271623344282),(454,116561924366530),(456,12618104419557713666070),(462,136353804386393),(463,1387144423049437220),(464,693275741697858330437659836424),(466,810733705035440277),(473,136903627571353),(474,14351918195407746891782),(475,14966948043),(476,15680146837804470059076),(477,116560313409685),(479,1712333),(480,9445746397715736674464),(487,3137917),(490,106390158035981836896362576),(492,129661352860747545828737094),(494,99517749076121),(495,75868397206561829718458527),(496,135253756264606),(498,8302007727800892956829),(500,1787974684080390148),(503,1585320401457315917),(504,240184850066509599230654464004),(507,1148548761293119647),(508,9076586307119763193992),(511,2084280745487468967503862696441191810643741593103576907780),(512,12544200349672429494291),(514,93696104703966975552249878),(515,806241101665296520),(516,12544200349122673680409),(519,11363577191111095255065),(521,9187491975733047476381),(522,117661972979875),(525,136903694672053),(528,1121518367436087446),(539,3383639),(543,2393611564941940917623192165957654),(547,524944611959342265679284273208),(548,136903694655657),(551,828762948696875158),(554,314472437348885818448208855072),(564,67707668002500363600437273),(580,292188912178843670334820286514),(588,138005353816227),(594,2084280745944188229169769858379843320867580036746055827460),(596,11584848044704527540250),(597,208914994700365),(599,1531272257522516045),(602,25503105121),(604,414366903537410068),(611,8265006138417130242111),(619,227057674674255),(620,14093884494343798505503),(626,140202833862830),(630,93696437024585678647124006),(631,572010484829167638),(640,1121531562246791389),(644,9187446939737377677448),(646,756674564305936437),(648,101167217918121),(649,1121500773102297254),(657,9408915956112595148959),(658,9408947485710180868271),(662,8539503581571014941451708136874006),(681,129756667748508),(688,93696104717478324525645846),(691,11363640238757300838436),(692,436895897461628953),(693,122608902586519),(704,2793753),(711,140754199961769),(718,1121531561441042585),(722,1153058408905498777),(724,136904298733721),(733,1108003717981298856),(738,1720444882483011646),(748,1153061708313116862),(749,14610172612439680614406),(757,14351864145614343290884),(758,102762273749971679968665625),(759,14499438098204019703812),(760,14499483139698522718212),(761,14647012050793696116740),(762,14794586003383372529668),(763,14794640053176776130566),(764,27985190997),(765,1148554808674230455),(766,1144051208979742904),(767,3547457),(768,38386789365533939371253785),(769,14315015698961427202052),(770,185704910163181211339875991556),(771,15237542093418371104818),(772,9445881521095974854751),(773,17181909176),(774,135255903510691),(775,15532689998597723930674),(776,67707668182699881750790196),(777,3514715),(778,3219733),(779,3252501),(780,3186967),(781,968383333573910686),(782,71636824764988802626633876),(785,3449113),(786,3514649),(787,3547417),(788,3121467),(792,3383643),(794,3219749),(795,58337681405931763935813792),(796,186922882998292),(797,218256145440802),(799,1144049559645307074),(800,554661217752677415904747175992),(801,16711876792),(802,3449141),(803,12986944727638283395097),(804,3547445),(805,19607897928538539447156311339269521416),(807,3449143),(809,58337681405927365620785305),(810,3383611),(811,3416411),(812,15385116046008047517746),(813,140754603155640),(814,3449175),(815,12148088901),(820,9187491979584089718946),(821,104465886896278),(822,8302039254095782854708),(823,140754200043703),(824,38387453335714659312222246),(825,3481929),(826,3394471156330082484260),(827,1013432526134689918),(828,801734203503050915),(830,9187343340452468219968),(831,3449173),(833,3210116310531473555481),(835,103366625961301253300871193),(837,25501851701),(839,98967523492005),(841,63309027034433033272842455581899366436),(842,15496129815311140421724),(843,1121514517802959016),(845,8302007727800892883100),(849,3514721),(850,972894631594852509),(852,972895731106562246),(854,3481963),(855,864791195288797241),(856,3481969),(857,136354475475033),(859,849262533471435200785973297177),(860,1720444882952609847),(861,53340324183239657943196282027401207858),(862,6288076871689490927918813700087846),(863,1144019870952112191),(864,12617996332616565317657),(865,12987516726573206609945),(866,7822284278442500808763),(868,27985346657),(869,1107983376613408931),(874,137453047832757),(875,139653010145373),(880,571992890495377430),(881,113262516822174),(882,4686004483257312968766),(883,103366625961301252495564825),(886,136903493230745),(887,7859182271295569412253),(888,9372067505062974308468),(891,11363487114170879877140),(892,4685995472758449602615),(893,11806208973589243682864),(896,609128766129389224053651685526),(898,16644833373),(899,139653010866271),(903,963869282814124084),(909,1541621599501957116888347532460036),(912,4685995466160909828146),(914,140754200215705),(916,16644497575),(918,1585390220445679633),(920,878300893853974677),(922,609131183870343482520330526872),(924,100065961246871),(926,1148521271623344298),(928,1540300897455366166),(930,1153061709118365903),(932,25501802541),(934,12618144951954360123471),(936,475423986818625585493139955762),(992,13289054377),(993,972895731106562243),(994,1144031967324332116),(995,414363605069635620),(996,14462598659850004201478),(997,1582191371073917402547305542893572),(998,25501900853),(999,1873567271356948535),(1000,1585320401457348696),(1001,3383607),(1002,127242689393615866515603464),(1003,35560743560554982290906414365668974656),(1004,93696436884977388666372121),(1005,68623626590117344473671388519116881924),(1006,8264952076524132671509),(1007,1126035161068486818),(1008,102762347536949624275869767),(1009,522478036491665450),(1010,137455665299634),(1011,140203773190302),(1012,14228668580),(1013,828762948562657416),(1014,118210252169385),(1015,869295345208991880),(1016,11437373172956055117849),(1017,1121496924677259414),(1018,208913383776309),(1019,3137879),(1020,7017946483399183001078007953670148),(1021,4685909891719199383577),(1022,9408807852128748200094),(1023,3383679),(1024,1121531561642467497),(1025,3416405),(1026,13154820265),(1027,19275672138467955724214219629283131412),(1028,9187325326054764462228),(1029,16509689895),(1030,1121531561575620792),(1031,1148541614467752086),(1032,9076667383459068944534),(1033,69124845788433208184215325432263139378),(1034,26297272802366881110859801),(1035,93696436785893249061896230),(1036,22885072988),(1037,93090424309049696622772249),(1038,1153058410314866869),(1039,140204444491991),(1040,93696104703966975753502742),(1041,1121531562246709441),(1042,136904298913985),(1043,3416445),(1044,1153058410314866857),(1045,633902377326437891466637795506),(1046,11806208973589176557600),(1047,1711431636249747515),(1048,1121500773102297238),(1049,74960042080874391346544699),(1050,193137990638882247014594314246),(1051,7969952822024562114708),(1052,3247009795380559126553),(1053,93696104744503220824875030),(1054,138001058816169),(1055,1582216135617654155650000949919748),(1056,140754199961781),(1057,1121531561642483893),(1058,9076667381809868628118),(1059,4685765761137289633814),(1060,3247009795380559126548),(1061,140754200223957),(1062,210015244697662),(1063,3416373),(1064,9187586557925245067445),(1065,93696104744501571624558614),(1066,15347983837391013478432),(1067,1720444884026662999),(1068,130855172759715),(1069,102762974726248130534875156),(1070,1153058410314768553),(1071,210015244697694),(1072,1121496924341739656),(1073,74357129233564152391721119),(1074,208913719369781),(1075,1008923976489754678),(1076,14130642861308324216864),(1077,139651131097140),(1078,1153061709118423247),(1079,136353871806647),(1080,210015244443710),(1081,102762974726248130534875204),(1082,1720444883154165822),(1083,227057674674238),(1084,135255903625385),(1085,27985150012),(1086,11363577185613537116185),(1087,1720444884563247151),(1088,9371810779533182165044),(1089,103669742715787666444828694),(1090,136903694672041),(1092,1153061709051257019),(1093,1585320401457348693),(1094,860288696179900582),(1095,1008908581313650746),(1096,106389051217826615239647257),(1097,1076482920313839767),(1098,193520556802135),(1099,855786745887121577),(1100,23690379356),(1101,3121505),(1102,1121531562246348953),(1103,77077323035183657678020761),(1104,628948497711743366089264562236),(1105,65289853400927223680278664),(1106,9187586537032309399721),(1107,136904298651801),(1108,38387748618732775288512534),(1109,2892119),(1110,1076469725167837367),(1111,15034122333),(1112,29319845718422571964620825),(1113,140201826934962),(1114,414379549934633028),(1115,968387181864665239),(1116,15839436995),(1117,1144031965982154816),(1118,1121520016569147575),(1119,15348263091357591543867),(1120,9076798002144061595846),(1121,864791196094103609),(1122,208913383825461),(1123,25503178868),(1124,194072326094942),(1125,954862087989067925),(1126,11806353092076055748633),(1127,792349332072929289072020750388),(1128,37222724793058022750274870974016585810),(1129,4353954072834473607218),(1130,93696437024588977114882086),(1132,93091568025199964062130212),(1133,1121517267924459668),(1134,102266796671027),(1135,15839076515),(1136,93696104744501571624558630),(1137,1541626555795991928347776360955908),(1138,1585320400987529296),(1139,1414162722144469018),(1140,12617964804669589348377),(1141,208913719271453),(1142,15495787492805421236253),(1143,15973408937),(1144,963872587053457466),(1145,139652339515511),(1146,1153058408100192409),(1147,115459500160690985425092718),(1148,1720444883153903647),(1149,11363446580124630360089),(1150,954869236425367636),(1151,1130525566757953686),(1152,9408965512753543889007),(1153,76775940094462099585171544),(1154,25502318689),(1155,16510730311),(1156,9224227824150619938979),(1157,136353803870233),(1158,1736821),(1159,968383332969889950),(1160,572022031647490140),(1161,69826773786679),(1162,35667591764660007790403639),(1163,232759326963731764562383650841),(1164,96717644530288698228908057),(1165,12618144968447101689926),(1166,117111545970883),(1167,16712057030),(1168,135254293102758),(1169,130303806234786),(1170,140754200043689),(1171,38387748726835111747133499),(1172,137453383598258),(1173,1873567271894237278),(1174,11437553315291949621270),(1175,8744747601617900683469),(1176,123159665344601),(1177,4353724369459785146406),(1178,954863188238991527),(1179,11363716797751741530117),(1180,107764220493986),(1181,1121514519010205719),(1182,10182981063493776769045),(1183,1585320401457348633),(1184,5071072874651769747075927280754850),(1185,1148531167496429742),(1186,15532689998596851392562),(1187,3925063200120050147090826531813553906076811268),(1188,1121502422502916120),(1189,17114259631),(1190,14363033683),(1191,77682892826165798889537686),(1192,1121527163529101476),(1193,1343557),(1194,9445602261634255159359),(1195,12618104419557713788935),(1197,1121517267924459541),(1198,1148554258247327935),(1199,27984928821),(1201,1148555359034024111),(1202,968391031027605652),(1203,6896635823461284814001726254743577),(1204,572020931733233719),(1205,2629947),(1206,9187491980683735875782),(1207,1585320401457307677),(1208,96718751479049958145302553),(1209,14093884494344268292155),(1210,103367511432038939215175750),(1211,136903627808952),(1212,29319919527920164481228853),(1213,3579091737048506654773),(1214,12618104422856315822147),(1215,3394471156330082484244),(1216,1715924790651093017),(1217,9371954894728304967739),(1218,1121531561441165465),(1219,3121463),(1220,35737819324436),(1221,8117535783464169840788),(1222,990909030104334357),(1223,2008151683311545330576795398881284),(1224,29319845619332384710647833),(1225,29319845722925072080347168),(1226,14056855885013754445856),(1227,15786022664454862723915522857144205316),(1228,12544177830023884349465),(1229,3113045),(1230,1013430876867567764),(1231,17181909208),(1232,77379554490089514330497177),(1233,11806208975238779568175),(1235,1121520016770474167),(1236,828755251175907464),(1237,1148555358363050174),(1238,4686004483257312747579),(1239,1148555358832672943),(1240,963877533245440151),(1241,529530872907334386163222392835525446860806),(1242,15839174825),(1243,15532689998597723971634),(1244,35062427729940960850141209),(1245,9187437918794227794073),(1246,4280081525947692154912),(1247,14056950472700959801394),(1248,522470889397911639),(1249,93694961032856553415655449),(1250,136904298733751),(1251,1121501872479608968),(1252,1107994372199481506),(1253,9408965512754616852543),(1254,7083964089559006224426),(1255,11437801045707048001543),(1256,9372067508911399936169),(1257,270246767524986900),(1258,123709890928812),(1259,1121505171081592994),(1260,959367338091905177),(1261,176477790806069),(1262,565285),(1263,3416149),(1264,25502064700),(1265,12617996332616766644249),(1266,767558490878627124790486679577),(1267,123159530635353),(1268,12618104424505583263766),(1269,9076626847213795401751),(1270,819742003801809045),(1271,9408807852129016660127),(1273,1067454278904684692),(1274,7121298996997744017558),(1275,106115422937257),(1276,9371810780640545595444),(1277,1130506872912519316),(1279,140204444229801),(1280,9408965512753745240223),(1281,12349513891),(1282,954870333856481429),(1283,1148554259388358830),(1284,186922681409561),(1285,11363464596172608577555),(1286,16510402599),(1287,619027450555939877247706792103),(1288,25703448661),(1289,1013428677844287686),(1290,14056711752231344865312),(1291,3137621),(1292,15680146840553450479690),(1293,208914994438203),(1294,9445746394417134575775),(1295,106115691372713),(1296,869299193969524905),(1298,1148533917349298342),(1299,112163139592379),(1300,9445881521099935244478),(1301,1121518367436087494),(1302,28186255413),(1303,140203772854423),(1305,101167217795220),(1306,8301994215350193037460),(1307,1153058410314670233),(1309,104465887043753),(1310,1108016364646850726),(1311,15827743316089602965536),(1312,13825851550),(1313,11806208975238511108128),(1314,382841706414252057),(1315,1148549311048900759),(1316,554661822215569224218551402548),(1317,64080152827068147665731640),(1318,140200014848153),(1319,1531277205324603417),(1320,572005537026654230),(1321,522453294862753818),(1322,34088820318234),(1323,1715924790651093077),(1325,860287595661549730),(1326,23623114839),(1327,9224480037825186119861),(1328,135254897180863),(1329,12544308438262711230532),(1330,869298094323605652),(1331,9224214307853038772375),(1332,1144052305404133539),(1333,136353804632183),(1334,1008923978503487577),(1335,963886880972759098),(1336,918840439138066596),(1337,9408911452513504780451),(1338,1130496976099770531),(1339,927844338582708382),(1340,136351656697975),(1341,16644472949),(1342,139654621479031),(1343,1116998272919437369),(1344,842268249215500451),(1345,117661570228421),(1346,828762948898160788),(1347,11584848046354197815322),(1348,94909827262577441050689562),(1349,1585320401322909721),(1350,1116994974249369626),(1351,139650057232436),(1352,139654621216887),(1353,13020602547),(1354,208923853799604),(1355,7121289989799294681236),(1356,9076766473646524260510),(1357,106389051217824416216391711),(1359,7896044216645155479575),(1361,113260906176670),(1362,9224344932585882271931),(1363,999917878962176198),(1364,1126036810134642866),(1365,9076653868811560542358),(1366,1108003169097818275),(1367,1711491016186822752),(1368,106394844080988689930092569),(1369,75264709082523058977366166),(1370,11584825526706524995610),(1371,7932973756138441334953),(1372,1585336894333091865),(1373,105565599989821),(1374,56221692124540668425306136),(1376,1414164371814653994),(1377,136351521939515),(1378,864790095777169465),(1379,123159530078289),(1380,9187478466036227424406),(1381,136352328220733),(1382,864795044384907420),(1383,1711431636249649197),(1384,572021481488859198),(1385,1117005970239119547),(1386,1585320401323098129),(1387,1008908583192756275),(1388,124825944829283296090742837),(1390,11437373174605591011353),(1391,112162871017627),(1392,6247507102536452345763377940152356),(1393,878301993499820183),(1395,116558433820759),(1397,767558490878600102642832424979),(1399,14228562083),(1401,140204444229816),(1402,767587509710569431545368182843),(1404,1441187618913452049),(1405,15906611372),(1406,14228463779),(1408,846786653429897554816791928851),(1409,1121512867998638164),(1410,1941661),(1411,15532572889063621042201),(1412,633900564823192719658080280761),(1414,15839109289),(1415,136903627808975),(1416,7822284278447064383545),(1417,136903627546777),(1418,136903627448473),(1419,116558433886297),(1420,63309473306874201240261169543536631858),(1421,1148540514956066990),(1422,1121531561642369177),(1423,9372067502312316543102),(1424,1605805),(1425,15839109283),(1426,1108003168158285990),(1427,7084234319280879362071),(1428,846815672224833769138912215104),(1429,16510476454),(1430,1121500773370749097),(1431,139653010022496),(1433,135253756207262),(1434,9187491980683735875791),(1435,767599599042507517036168462398),(1436,16510607567),(1438,140204243017923),(1439,1148555358832648367),(1440,1153061709118136495),(1441,136901480038569),(1442,954869785711411362),(1443,1108003169903329438),(1446,14056810833072347340825),(1448,1126035160867201187),(1449,7084378487252896260232),(1450,1126036810134675619),(1451,135255903559849),(1452,103368728917147804045557830),(1454,1148554806459539631),(1455,75263602129241704745992344),(1456,140201558532283),(1457,6678482513603324452946),(1458,819750801170038951),(1459,9408915956112595239071),(1460,27808430067875769167003673),(1461,9445881521098123075767),(1462,1343645),(1463,1116994974249320468),(1464,4685864843627626668057),(1465,3894683212608501075214329256329308),(1467,16712056903),(1468,1108003169097785507),(1469,112162334089372),(1470,1540284404713578521),(1471,6288101632304772448849593203687446),(1472,9076802505743688941766),(1473,208913383825467),(1474,116561118208064),(1475,7139962842307603423298379156488278),(1476,123159664369750),(1477,767590531287221683572158758999),(1478,11584834534455804051503),(1479,75264413889580232405844135),(1481,75263897385251419312062612),(1482,959373935698542740),(1484,118211728793781),(1486,4353954072834473631794),(1487,819750800968704165),(1488,115153652702543887754379286),(1489,1148548759145586752),(1490,140204444229815),(1491,16644735069),(1492,136353670168665),(1495,9076667381809801404566),(1496,103367511445549738097262662),(1497,14430134434),(1498,619044376439855271282241503394),(1499,209463475404887),(1500,1144037459111084119),(1501,135254292873379),(1502,1121531562246545589),(1503,136905775030441),(1504,1076483471210889374),(1505,680113370104004695),(1506,16711016519),(1507,12282306631),(1508,75263639121825536708780184),(1509,75264709032981812668178584),(1511,136904298635417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2477613,get4 s2477613 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2477613 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25a43ba80d314f5 0x12643cf41bb8a8a 0x230425983b686d7 0xede1cc820f123a) (w 0x1eec237836b00ee 0x15b418281e70376 0x16ac3df879300da 0x11bc1db436b8f3e)) (q (w 0x6fc0c68774876f 0x13845698a4100ee 0x15b41db857509ba 0x2b4c0de80768967) (w 0x15cc2598aa70736 0x1de2b683b708de 0xab417c8a6900a1 0x1a6c02282f7030a))) (q (q (w 0x1ea43e6878507ca 0x15cc23783b700ee 0x1de2d5856d0aea 0x155427d834f0f51) (w 0x13041f981bb0b6a 0x1a8c03b87bb0e0a 0x1b7436f88270d62 0x15141b585bf0db2)) (q (w 0x1efc53c879300da 0xd8203bc79f0b56 0x1dd439487ed067a 0x1e7c03b85ab0ada) (w 0x15b4394852a80ef 0x100c53e8439071e 0xd2436d865d099e 0x6ee3db85ab0f7e)))) (q (q (q (w 0xe743ba82931079 0x6ee3cf80770376 0x11f4216820f012d 0x1be43dd8495037b) (w 0x15cc1ee8a7b12d2 0xe7434342ad8aea 0x1dd424c82ad0ec6 0x133c201806d0a8a)) (q (w 0x1edc1a486db0cba 0x1e7c2d587bf00ee 0x20f2036c1bb0f26 0x1f0c0614077851a) (w 0x150202bc57300ae 0x109c1c5825103be 0x15d40c18805136a 0xacc2dc85ac8377))) (q (q (w 0x20e43c242ad80da 0xa4c1438ba90ec6 0xd3e3d8883d04f6 0xd3c3c98a6b1229) (w 0xdae3db8403174e 0x23640b78a830a3d 0x29ec54a86cd0c8a 0x9ec1438abb0f0a)) (q (w 0x1f0441e80770a9e 0x1efc03682b311de 0x265a03bc775055a 0x1c28a8517080a) (w 0x1fc405788e90d0e 0x1d8c16d860704fe 0x6ec23e878514f6 0x1bfc38f874b08b2))))) (q (q (q (q (w 0x193c36382190806 0xf02003c6cd0cba 0x149c2a783e1029a 0x1ea41c784bb0bc6) (w 0xe7456e88e90d0e 0x1edc201856d0ec6 0x2e320a6c65d0c9e 0x17cc2f785db0636)) (q (w 0x14dc249431b8432 0xede318865511ce 0xe4c1e0c3af07b1 0xc6c26683eb0a8e) (w 0x145c1db80f901f6 0x29ec16d86070a2a 0x1c0a683dd0f0a 0x15d45db87bb0eea))) (q (q (w 0x100c37f871f0e96 0x29ac15687bf0f6e 0x1b403b87930432 0x1b1c32a86d10d9a) (w 0x83c55680968727 0x1dd4003814d085a 0x1b341c984950e0a 0x1efc036856d0ae6)) (q (w 0x29ac3c987b7055a 0x644028400780ee 0x6ec1c4842d1242 0x15cc24a8775100a) (w 0xbc4da40778ada 0x2e0c3d48775029b 0xacc0038a9500ee 0x2b0c18d400780da)))) (q (q (q (w 0x3e407d83af07ba 0x278c248848f0ec6 0x1bfc38f874b0aea 0x3ec18d40778806) (w 0x145432a82db076e 0x2ea453143938a2e 0x1e1440283dd06fa 0x1dc26684d10726)) (q (w 0xdac3c985150a2e 0x1d2c2ba8775069e 0x100c03686ff0e3e 0x197433f87b10f6e) (w 0x1b1c31886550d9a 0x1c4868ba70b5e 0x1dd41ee8762800f 0x4c0da81b9010e))) (q (q (w 0x124c54683b1075a 0x1d2c2ba8121024a 0x1b415986ff0e3e 0x1b3433f87b107fa) (w 0x16bc36386310caa 0x41203bc90d174e 0x22426d863909ea 0x18142f7869905be)) (q (w 0x6d40db87c90bee 0x22624683af0762 0x181402482df1569 0xeb400983af043a) (w 0x171c41540498762 0x4162ba85731746 0x12615d82dd0091 0x4143c982190632)))))) (q (q (q (q (q (w 0x8740098785060a 0xebc246808911ce 0x1c7c3a583b1075a 0x12ec21a87bf0dfe) (w 0x15242a3898e8027 0xdc2044c53d0a7e 0x113428a8383071e 0x1f2422c85ef0be2)) (q (w 0x4162b6857307fe 0x14e428a8a1911c5 0x6dc08283d7079a 0x3ec07b8089036a) (w 0x1c7c3a5801305f6 0x12ec35683fd0dfe 0x152424680488027 0x145c0dc853b0a7e))) (q (q (w 0x1d2c03b80130436 0x1c03686ff0e3e 0x1b3433f86d30f62 0x18c432a86cf0d5a) (w 0x24345d385af0d8e 0x5bc0b04013855a 0x14a417381890fd2 0x86c28b87db0a86)) (q (w 0xff431887f90ada 0x1d2c38f86ff0f62 0x1de1e385408093 0x7340b7851f0a3a) (w 0x176c0e282dd0402 0x1fe402485f311c6 0x3e43a5871f0dfe 0xeb41d8849101f6)))) (q (q (q (w 0xff4318848f075e 0x1b3c36380130f62 0x1b44868ba70b5e 0x1c144194013800e) (w 0x116423781bb0f76 0x1c009877500da 0x5345c187a88093 0x25e434f8785104e)) (q (w 0x151c1e0410589ee 0x3dc1838319106a 0x239c56084fb01f2 0x1b1c36886550d46) (w 0xf743c98785152a 0xe8c23686b3149a 0x15d427883f3020a 0x1efc03682b30e3e))) (q (q (w 0x4160098775055a 0x178c50e8a2f0bb1 0x21bc3c983070f52 0x2b020b0c4df060a) (w 0x876345821b8c52 0x29421480a307bd 0x201430e82870716 0xf9428889b507ba)) (q (w 0xe6c0b0821d0f0a 0x15cc26f880f1426 0x1efc036856d0aea 0x1c0098775055a) (w 0x1eec3828104814b 0xaa052c049014a 0xd41c580510322 0x26d41ee88050c3a))))) (q (q (q (q (w 0x14fa015c5750ae6 0x1e4c245848d0726 0x1ab432a886f11ce 0x87436786c7060a) (w 0x1c7c3a58785152a 0xaa082c2b30dfe 0xae0dd88050712 0x123408283d70a79)) (q (w 0x87409288e7090e 0x1b3c3568785014a 0xac54a86c70caa 0xacc00980070eea) (w 0x275421540a580da 0x238c1dc837d1642 0x11bc2b28515076e 0xf441e687bb0a72))) (q (q (w 0x1d2c2b984bf07ae 0x41635686ff0e3e 0x2b6449e82591511 0x20f43c9839304fe) (w 0x5cc3e3823f04f6 0x176c30a863507d2 0x1bfc38f874b0f92 0xb6c10a87750566)) (q (w 0x2a220ddc6550f0a 0x6ea090c121024a 0x19540908417020a 0x416159878505b6) (w 0x203c23781611511 0x29ec0828705090e 0x1914367878505b6 0x2a5436386550d9a)))) (q (q (q (w 0x4c00387750056 0x6dc0dc81b50566 0x1b415687bf014a 0xae0bc86788027) (w 0x2d5c487406d8aea 0x15b402b8a2f0a4e 0x281c2e88b5680af 0x124036805711fe)) (q (w 0x1dd405281af0026 0x15b415687bf000e 0x4e31e818a800f 0x1263bd88dd0d05) (w 0x29610b808b0479 0x4162a683150b7d 0x23e2092c31709b1 0x17e434f41618ffe))) (q (q (w 0x125c0d7c88b0317 0x26644ee840e8377 0x85e3bd867f0c8a 0x243420f858101b1) (w 0x12045e44259882e 0x11243b542ad8892 0xb7e14d860a8577 0x1f242a1852d039d)) (q (w 0x49408288f70b8a 0x162c37987370e26 0x16143cb8417121a 0x1bb43b541058f12) (w 0x1a743ff804c824b 0xbee4838438839f 0x101422087490279 0x193c32e88270d46))))))) (q (q (q (q (q (q (w 0x215c36d86d90dbe 0x1dec46e827f0a8a 0x1d6437987370e26 0x1e6c2c1879d098a) (w 0x1e7209ec789153e 0x11ec4cf43198936 0xd3e24f87990632 0x1e6418c847b0575)) (q (w 0x49454f42bb893e 0x28b44ce864f1076 0xaec3bd89890106 0x1e8435f87970b0a) (w 0x1e241a785df0bca 0xc6424f8799092a 0xd3e30d82788577 0x11ec15d88850ed5))) (q (q (w 0xaee24f87990632 0x9c43f981310195 0x13dc43d869e8197 0x109412682cf097a) (w 0x1e6c22c821f0576 0x11ec3ce83f308e2 0x66c06543198516 0x32e145821f0b16)) (q (w 0x9c43f981311361 0x1daa138c28b043e 0x10c40288271032e 0x11c418c80cb01fe) (w 0x106a18cc58b0836 0xbfa18cc31908fe 0x3cc451804706c6 0x27644dd801b03b6)))) (q (q (q (w 0x87c376847f11ea 0x92c0f740f38516 0x1dac42e8a3b0fd6 0x162c1268a8503b6) (w 0xa2c0798035043e 0x76c213864283b7 0x190a0edc28b0632 0x100c45841ef88f6)) (q (w 0xaec4ff87970497 0xd8e26288c88633 0x23c418c87a107aa 0x1dac22484710f36) (w 0x1d640ed87890576 0x7bc3ce83f3111e 0x7bc14f876a83df 0x6140be841283df))) (q (q (w 0x10ca18cc51d0aa6 0x91c0c2851913aa 0x1bb4066436b88f6 0x76e0ed81ef06e3) (w 0x215a0f7c8ab16f9 0x21e434e85430ffe 0x1e6c09e83f307aa 0x27fc4bb84590f42)) (q (w 0x1e743b582a50b4e 0x76c15d858b1046 0x24ec3cd413d824a 0x16145b88b731152) (w 0xc444287a10f12 0x4943ac82bb08f6 0x1dec2be813d0f2e 0x2a2c3ac439383b6))))) (q (q (q (q (w 0x219436886a3024a 0x76c3bd83930f3a 0x1dac15d813d0f2e 0x4f65c78528824b) (w 0x76e2c58b1d0ed5 0x116423c88730f35 0x19fc28f837d03b6 0x16cc33a86cd02de)) (q (w 0xaec3cb8abb04fa 0x8c40928799121a 0x1a7c1ea41db8426 0xfcc3d0879b0bf2) (w 0x1e7457983b308ce 0xaec0ed85a9054e 0x6ea0edc1250f32 0x1e740928799097a))) (q (q (w 0xa843cd85a70902 0x162c0ed877b1626 0x1afc508810483b7 0x1e5c14082bb0f42) (w 0x1e6c22f8a9f04aa 0x4943cc81db0eb2 0x12442e876a820b 0x92c3ce81050bbe)) (q (w 0x1e6415d858b0f36 0x76c3ac8255024a 0x1a8c54540498f2e 0xaec082c5af0da2) (w 0x1d643ce8797121a 0x12440f81db024a 0xaec508884c8093 0x95435f81250f32)))) (q (q (q (w 0x12602487a10b0a 0x1dec46e827f00e5 0xe643f4816f0306 0x1d6412a81250f32) (w 0x1dac0ed88250f3a 0x150c4b440738092 0x2bcc3d080730a4e 0x24342c5876b054a)) (q (w 0x124412879d024a 0x1e84277879c80e7 0x4943cc85e10bca 0x1cc54f879b0092) (w 0x18ec2ed439383b6 0x35c056887d02ae 0x189c3248821080a 0x19ec34287d3086e))) (q (q (w 0x2374048827f0812 0xaec39b87130ef6 0x2a7c12a88f114de 0x1d64039879b08be) (w 0x1ce092879903b6 0x12403983931039 0x4143cb40498b16 0x1e6c0f08ba50eb2)) (q (w 0xaec3ce81bb097a 0x1e240928799121a 0x163c3b540738092 0x1243c480730bbe) (w 0x1e5c10b869480e7 0x243415d866f1082 0x1e643cd80490f12 0x1e242d28759024a)))))) (q (q (q (q (q (w 0x5d447740ad8092 0xd43b58295032e 0x1e242c585e5114e 0x222a056c0ad0092) (w 0x2b43ce84c5039e 0x4943cc82bb0f36 0x9d2039c0730f42 0x1cc3b580ad852a)) (q (w 0x54a024c0490f12 0xb944f040738122 0x135418b85c081af 0x11bc1cd844c820b) (w 0x1ec095800a824b 0x2c09580088017 0x1ee10f87008017 0x54e19983351481))) (q (q (w 0x14ba0bac3990135 0x246a0e7c59904da 0x165c09241db8b06 0x85e4ea89a0824b) (w 0x16ca136c4e71635 0x138443142bb942a 0x14c446943178b36 0x5de24d840302ee)) (q (w 0x269a10dc21b0fe9 0x2d04272433588ea 0xe4e2ef85ab03d6 0x20e43c0885d0ee1) (w 0x177c2c4860b04f6 0x1d7c23d87ad08b2 0xe4c024848108ea 0x20e442e87788747)))) (q (q (q (w 0xede3ab878d0ed2 0xb543b786830ea5 0xa4414a84470ece 0x272216ac27b0516) (w 0x21a1e0c85d15de 0x23a43b44087893e 0x162442e83c1071e 0x11d44a683a31082)) (q (w 0x1d4a1e6c5df08f6 0x12042c483cd10ba 0x145c04343cd8bbe 0x864057843f05ba) (w 0x1e2c38a838f0b6e 0xf043ad873b170a 0x2434305828b0536 0x664868a1b0032))) (q (q (w 0x286c00c82df0f45 0x25344138803121a 0x116424083a308ea 0xf3434485890bbe) (w 0x1da200cc47b0092 0x177c2c4885d1082 0x661d180190b0e 0x116416a85df0cb5)) (q (w 0x21e1d1847b0902 0x24e216ac9351649 0x6645a383e106e6 0x2c9416a805900aa) (w 0x1dbc41c875285bb 0xe1400b43c18ece 0x22d4049894502be 0x2124366821d11a6))))) (q (q (q (q (w 0x1c240c78abd093e 0x161c48688150e4e 0x261c2d84017860e 0x16c20c7c90d15ea) (w 0x63c00b8755169a 0xf044928abb1496 0x11642c4827b076e 0x2374024894d121a)) (q (w 0x177c2c480870b46 0xe8c23d848108ea 0x28a00bc3930032 0x5c0184019877e) (w 0xc60ea82c2802f 0x5ec0108afb0a35 0x38c1b340218fd2 0x21e23a858d08a2))) (q (q (w 0x232c1dd81110585 0x21c283844b01d6 0x841ef8b330b5a 0x1fa434781670af2) (w 0x168400d8017168a 0x48c509839b0032 0x169c58e828909e2 0x1d9a010c58d08ea)) (q (w 0x1b2c53b821100d2 0x138434d8a4102f6 0x21c041809d012e 0x9ec4128b1d11b6) (w 0x13c40918a130736 0x163423a85a70512 0x1ddc423876880d3 0x15f437240878092)))) (q (q (q (w 0x21c3d5878b0b0a 0x14a435f85430ece 0x29040bd819914ee 0x114405480bd0172) (w 0x1a424a850313aa 0xa241cd80190042 0x20942d088a71426 0x11d42c68017163a)) (q (w 0x1f32010c4f10246 0x1a610983131632 0x88a043cb130041 0x69a00ec731003a) (w 0xaac0ca80e38302 0x1634321890f03da 0xd406180c502cf 0x101c0c880aa831f))) (q (q (w 0x147415580ab83b2 0x8460bd80350c86 0xb32111c5ab1549 0x126c56743858b56) (w 0xe8e5ca8a928727 0x22ca1dbc21f1011 0x102c5cc43bf821e 0xe3c5068264879b)) (q (w 0xe8c1294265815e 0xe24549424f849e 0x61441b842f049a 0x63c5154253849e) (w 0xe242c689d50a02 0x63c02b85e6831f 0x16342d085a70556 0x1f4062840b1252)))))))) (q (q (q (q (q (q (q (w 0x1cc403a40578712 0x102c02b842f0d4a 0x12dc1e4851a80af 0x114421586a50a02) (w 0x63e20584710b1a 0x173428e8b57030d 0x179c0208b0504da 0x61e2c68501096e)) (q (w 0x2acc5208aab02cd 0x11c49485c90bce 0x61c216809900f2 0xe2c01a899f14c2) (w 0x114c1f1818f0712 0x11c42c6840b08a2 0x83c03a842c82cf 0x11c4205816700ae))) (q (q (w 0x59e16783b680af 0x61e2388475115d 0x9aa0b3c08302cd 0x2c14502418f85b6) (w 0x26d40298a651526 0x63c3c385110306 0x1a8c5588777054a 0x16bc36686d10c8a)) (q (w 0xd43d987650f2a 0x61c238890d08f2 0x114c2708ae280a7 0x11d4208858d12da) (w 0xe8e23d8850831f 0x26021dbc4030d81 0xf4624d85af0982 0x24a21eac29b15e5)))) (q (q (q (w 0x88611085ab079a 0x149c294839b1545 0xb9c55243cd9766 0x2cfc222858d0a86) (w 0xf342d5839b1482 0x247c2a1858d07ee 0xc1c3b443cd8a86 0xdfc1dc43d78092)) (q (w 0x3dc41f86550636 0x14d40dc811701f6 0xaec0f286cf0d8e 0x15f43e689cd14aa) (w 0x1da43b3849b07e6 0xf5c375872b0e16 0x9ec1e680491576 0xa8415481e10a8e))) (q (q (w 0x1db400b82a90ee6 0x179c4cf40f78552 0x11e415080f70042 0x16bc44d8ab081ef) (w 0x179c425890d045e 0x151458f8776822f 0x66402882aa86ff 0x19dc4ce861b032a)) (q (w 0xd9a1e6c50309c2 0x58c094851f0852 0xd9e134807513da 0x5ac591861d0421) (w 0x1f430e83188423 0x26744ea821100ae 0xf34210826906ce 0x247c2948b0f0032))))) (q (q (q (q (w 0x11d41bf884b0816 0xb9c2a28765022e 0x6607b858b0a86 0x2e0c36886a30d85) (w 0x68403ec7530eda 0xf1425b8b050a3a 0x3dc46d842f092a 0x88c0248529002e)) (q (w 0x102c2c5854305ce 0x264208bc4710032 0x1da416b849b060e 0x6443a9876d0ee6) (w 0x3dc134811700ea 0x88c0248529002e 0x102c2c5854305ce 0xaaa03ac4710032))) (q (q (w 0x19430d81951526 0x10842e484e904da 0xb9c293852900ea 0x6407b858b0a86) (w 0x5c03e40759096 0x2a4c4598049053e 0x5c457858b05ce 0x6403a80f70a86)) (q (w 0x3de0a289928033 0x162c2a180190279 0x58c4a8401980ea 0x1d400c8bb30a52) (w 0x169a00cc58b0a86 0x1d62c585270886 0x1f6349851100f9 0x1e9c3ad89670ed9)))) (q (q (q (w 0x271c3494117806a 0x1f2108c58b10f2 0x8445a28a93007e 0x16bc366867f022e) (w 0x5bc1d98035121a 0x22bc294895102c6 0x179c1df8049101a 0x1d4305864308ea)) (q (w 0x162c2a182e70032 0x1d614d8b8e8033 0x293c45a837d10d5 0x16bc366867f07fa) (w 0x2cbc11787650f66 0x24344f3807515e6 0x162c29488250a8a 0x1dda03ac5430032))) (q (q (w 0x212c40685e1054a 0x642c5854500ea 0x261200cc01902aa 0x2bcc3bb4075854e) (w 0x12f448b407d8a8a 0x6241c787690ece 0x247c3b885430a52 0x267c22c85430b16)) (q (w 0x45e14d82910bc2 0x58e28f81631271 0x161c25e857d02ed 0x45c3af89490eaa) (w 0xa6c15c88dd00ea 0x1dcc148858b0a86 0x642a2807d0eee 0x1ee42be8bb880fb)))))) (q (q (q (q (q (w 0x1e1a08bc5450032 0x1f44ff8117029a 0x2d8c3d9407d8a8a 0x15144a683d5045e) (w 0x45e00c807d1262 0x46c27f80711069 0x1b34344869f0cfe 0xfcc2d785f9019e)) (q (w 0x2a3c24185490a8e 0x1c8c597822f0f66 0x2bcc321879511e6 0x24341a6854310f2) (w 0x1f44988545129a 0x45c2c582a50032 0x17845848af2822f 0x45c3bb858b0237))) (q (q (w 0x1f600c854500fa 0x120a08bc5450eed 0x6411285e70e4a 0x29a08bc11700fa) (w 0x1e543dc830b0e0e 0x1bb43b2814511de 0xfcc03e87ab0a86 0x45c2a28b2f0032)) (q (w 0x45e14b8984814f 0x29e2a280a70eed 0xe3c21c85571209 0x100c25e858b0a4e) (w 0x1a8434f865d104e 0x5143b884bd09fa 0xfcc2a188ef0032 0x1f43b6417788da)))) (q (q (q (w 0x8440bb87528423 0x150c2c5811711de 0x5de2a188ef0ee6 0x1dc4108cbb70079) (w 0x9a6457876f0447 0x640bb88ef0ee6 0x1bb43af41778a86 0x1b443518a8b0ee2)) (q (w 0x1ed45c487a50b5e 0x156c4a684030617 0x14b21b3c07d0032 0x2bc232843d1396) (w 0x1d842c385ab0502 0x1a8c52e87911716 0x1b34368864f0cba 0xdf4402877286ff))) (q (q (w 0xd44e38772878b 0x162c1bf87cd1492 0x29c1b3807d0a86 0x2ec21e6c1770032) (w 0x1a842ab865d16ee 0x118424d8a5d0b5e 0x5dc1b3837f079a 0x150c2c5807d014e)) (q (w 0x1d6c0f78a5c814f 0x5dc05387a70f16 0x2ddc21c40a780fa 0x161c0f7c6a10cba) (w 0x1e2c25e8461112a 0x22521bfc7a70936 0x118425e849b03de 0x1a7c2ab86c883df))))) (q (q (q (q (w 0xd9c24d889503de 0x1bb43b941ef8a86 0x7bc00c80a71262 0x2241c78b00879b) (w 0x14c429980b30a4e 0x193c32e86ad0a2e 0x84c36686cf0c1e 0x161c2a187cd0afa)) (q (w 0x1ebc1e288b48113 0x1e0c1508985115e 0x1c743c883cd0112 0x162c0f787470dfa) (w 0x5dc1b3837f014e 0x1eb2044c54300fa 0x2614498826916c6 0x2e243da858b0542))) (q (q (w 0x1eb44a988b4814f 0x19d4185816f1262 0xb942be827d0426 0x1dc20f7c7a51712) (w 0x1e040538035138e 0xd9c044878f03de 0x22603e801902ee 0x16402a84eb167d)) (q (w 0x23bc3bb40a78b56 0x5c2a287950a86 0x16454141778112 0x20a4294816305aa) (w 0x17945de858b123e 0x9542c585431046 0x7be00c808902ee 0x14a42f7818915d5)))) (q (q (q (w 0x1f244db85150a2e 0x9f4366864f0166 0x162c2be87cd0426 0x161c3a787030e46) (w 0x1dda134c0170f72 0xc2e2c5847b1002 0x7bc3d582690f0e 0x642a4854702ee)) (q (w 0x151404480170a86 0x1e1c156877686cf 0x5dc0f787ab04d2 0x150c00c85490a8e) (w 0x22400b854506ce 0x1e1c2be89048033 0x5342f341778f7a 0x1ddc14f8bbf0b46))) (q (q (w 0x5de4cd87b302ee 0x7be4cd87b30616 0x1eac134c5e5133d 0x11ec0f787870f9a) (w 0x5de4cd87b302ee 0x1ee2029c0ad00a5 0x34c0248053112a 0x1a8c3de86d70bce)) (q (w 0x217440081770da2 0x11d45e440538b16 0x2004029847b0902 0x1bc2029c7770b16) (w 0x89402987870afa 0x293c3b240d38eee 0x8bc445870708f2 0x1ddc11280d30f66))))))) (q (q (q (q (q (q (w 0x1a8c366867f0f7a 0x14c3c381770da2 0x84504876481a7 0x1b343d987870cfe) (w 0x7be069805302ee 0x6440bc83f906c1 0x20943bb858d00ae 0x14c0f78021006a)) (q (w 0x55c170405781a6 0x2bc130830f0722 0x1d9459b84651416 0x1c8c321827b163a) (w 0x1ddc2c587b90e06 0x1e54070821311e6 0x22143c382e50afa 0x193c32287ab0eee))) (q (q (w 0x34c23d80530cba 0x9a402b81770d9a 0x20a2070c0d308f6 0xa0c11b41578bca) (w 0x2c7c32184810eca 0x1ddc0ab87ab05ca 0x1ee407087b30b16 0x5dc36680d300ae)) (q (w 0x16fa029c0530f0e 0x161418987cd079e 0xcfc19e8a4080af 0x17944c140d3858a) (w 0x5de096800881c3 0x179a0f7c0970859 0x59c31c42258536 0xb6c4bf416793c2)))) (q (q (q (w 0x27c129422f8092 0x16f41b485be846f 0x9a604d8aa884a7 0x1502156c4c31535) (w 0x13da170c51b1642 0x1a2a185c3ed097e 0xa942d3430f904e 0xd9e59c8a60867f)) (q (w 0x17542e9833909c9 0xdfe4ea898c86d3 0xe4638f86ff0f95 0x162c1e2c5e710b9) (w 0x5e40c08668879b 0x6042098046879f 0x146c28e838b02f2 0xf6610f8a9687af))) (q (q (w 0x2b5426281870e85 0x11643a3874f0e5a 0x63e1cc818e830f 0x2be2085c28b0215) (w 0x89c08a43dd85ca 0x126c4ca85b2822b 0xf7e02f80630982 0x1d3c3a589ff0e55)) (q (w 0x2b5422c864287c3 0x150c2aa86b50d46 0x5c3a3806100c6 0x23bc39940618e96) (w 0x203439387430496 0x1d1c395858b0dda 0x1cec3a7874b002e 0x209c25a43e387c2))))) (q (q (q (q (w 0x18c23384ff0d3e 0x1841f1873f00be 0x1d3c00b87470936 0x276c1ee40618e96) (w 0x1cac13d829f0e5e 0x1d1c24d80610e96 0x1cec3a7874b002e 0x7c4477406187c2)) (q (w 0x12f4434887483e3 0x1cba1eec05f00c6 0x1c9c39f83cd0ad2 0x1d2c395847908e2) (w 0xd3427880610b72 0x15f417283de879b 0x162c1e688010e5e 0xf36030872b0e96))) (q (q (w 0x1cac1e6833f0e75 0x61a1efc74b0b16 0x203439f83df0316 0x13c41e6873b054a) (w 0x16e4395874b0b16 0x24425c418b80c2 0x209458a873b0e4e 0x200439788850e66)) (q (w 0x162c0c5874708ea 0xf3624f874b0e56 0x102c46180690e75 0xf3439f86ed1046) (w 0x221440087330e5e 0x162c0c5874708ea 0x1a6030872b0e96 0x9f452188770cc1)))) (q (q (q (w 0x1a43a1805f0626 0x241c0ed418b80c2 0x115435085430cba 0x16a43a3845b11ca) (w 0x127c26786010e4e 0x1d2c2c5805f00c6 0x62c39d80610b06 0x18e39f80690e86)) (q (w 0x2bc13f87d50d41 0x190c3938459030e 0xa9403186ed1046 0x17402f818b0e76) (w 0x16e4395874b0b16 0x176034874300c2 0xc141878b2d0e6d 0x1d1c0c383dd0d3e))) (q (q (w 0x1a43a180610b72 0x174399888508b2 0x6a202fc74b0e56 0x179401a886103e2) (w 0x65c305805f0902 0x1743998295110a 0x2f2202ec72b0e96 0x2004034848108f6)) (q (w 0x1cac02e872f0b16 0xd8c0c3405f8e96 0x1cbc400805f0e8e 0x1a43a1858300ba) (w 0x16e4395874b0b16 0x277c344405d80c2 0x9b4194405f83b6 0x147c1b987e880c3)))))) (q (q (q (q (q (w 0x1a6387878280c7 0x65c51d82871119 0x11dc44f4187843e 0x14c00b871c8317) (w 0x1c720d4c4cf097a 0x26a0f8c0170936 0xa4c11442878712 0x201438542298b36)) (q (w 0x293c20c870d06fa 0xe9a194c49707fa 0xa41f9870b0cbe 0x2b438543638046) (w 0x36413f8711074f 0x189c1b1870d0122 0xca434086850ce6 0x243422c8023004a))) (q (q (w 0x1c242c5880d0e2e 0x190c23a871d0766 0x1c3416f87148653 0x192c06d8091028a) (w 0x167c38e87170e12 0x116423a847108f2 0x9ec0138023004a 0xa7c38540db8652)) (q (w 0x2e4c38b43cd8652 0x2c543848b0504d6 0x124444859f0e16 0x193c0b7825b0a3a) (w 0x1b3433a80830c8a 0x1c5446282e50972 0xca413d8027004a 0x1c441e6870d0426)))) (q (q (q (w 0x1c2a0f8c01703e2 0x162c0f885e11052 0x12544ad871683e3 0x9ae46280d70dee) (w 0x1c74384849b1571 0x9ac38a85e5054e 0x189435180db0b42 0x19343288827109e)) (q (w 0x7c43918585139e 0x162c1e6870d0426 0xe9c388832904f6 0x1c44370870c81b7) (w 0x7c601288850892 0x255c0b785631035 0xdf442784370a3e 0x36412c86210c3e))) (q (q (w 0xfec01180250122 0x1c344e3870a81b3 0x11741a680d904b3 0xd406d87190e2e) (w 0x2f2c386426b819e 0x36c38c858b01b2 0x9ac38a80cf0e2e 0x36c38c871708ba)) (q (w 0x1c54141825881b3 0x190c30584830bca 0x33c01a80d904f6 0x27cc2a040d981b6) (w 0x20144da80e7078e 0x39e1508643138e 0x243445781a91381 0x96606d871909e2))))) (q (q (q (q (w 0x1c742408b1d0e15 0x364384858b04b2 0x1c5414183a081b3 0x16744ff870d0e12) (w 0x19cc313870b06c6 0x118421d868d0d22 0x5c38e84030352 0x162c01180250052)) (q (w 0x8e06c80db0e32 0x110432e86db0099 0x8c3918583004a 0x13601480db0e32) (w 0x1c7423d88850e15 0x9c48b8711009a 0xa406d871901b2 0x11ec224870a804f))) (q (q (w 0xd8c38e404d81b2 0x19cc013870d009a 0x9401484410d1a 0x1c6401187230b06) (w 0x7c438a402581b6 0x1c8c2c588230e16 0x9e06c847b0046 0x36c38c84cf0049)) (q (w 0x1c2a011c0230e46 0x36401187090dda 0x1184013871c8047 0x8e06d87190046) (w 0x1c7a012c28d04e9 0x138452040238046 0x23b4042402789ba 0x2672014c02303d2)))) (q (q (q (w 0x12f43d2404d93aa 0x1fec3aa40858f4e 0x36e02e860281b3 0xed20d4c05d0be1) (w 0x176a0f8c05d0046 0x1f2212cc02300ba 0x17aa135c02300ba 0x8c2f942758046)) (q (w 0xd8e01185ee8653 0x21d0c0230be9 0x8c1f840018046 0xed60118834874f) (w 0xf3602e80231365 0x20fa01cc05d0071 0x2d21eec02300ba 0x17425240b580ba))) (q (q (w 0x8c08043df8046 0x8c02e82f08203 0x174011860485e3 0x8c02e831a87c3) (w 0xc6e02e871a8047 0x1e0202ec05d0721 0x7c406d43919312 0xf8e0578a5083e3)) (q (w 0x9d406d43e98626 0xfae201878081b7 0x1a7c36c8b7d0051 0x196430783250d12) (w 0xa2192c4030e42 0xbb404a40298d42 0xca40ad8567047a 0x95c12c86450c2e))))))))) (q (q (q (q (q (q (q (q (w 0x84c43a81e90052 0x251a014c0b10afa 0x1a8c475839307de 0xa436c86df104e) (w 0x25f43a689e905de 0x126c23083250806 0x402014c2130afa 0x1a8436d85b30726)) (q (w 0xa4344865d104e 0x1ba424d857d08c2 0xa620b847f0ec2 0x154a04ac0b908a1) (w 0x6142ba825103be 0x7d40b640b1808e 0x23fa05cca410dc6 0x109c05c8131026a))) (q (q (w 0x1040e1410180a2 0x5b40cd82b0830b 0x2c4239818500da 0x9dc15f82ff11fe) (w 0xd5c02a8131026a 0x5f451980b904a2 0x202036c39b0aea 0x15d42b980c3025a)) (q (w 0xe642b6806d1666 0x5f428f406d8736 0x1b402881010163 0x1eda036c39b0732) (w 0x35205cc7bb097a 0x35602c828d02a6 0x3fa080c1890ce1 0x10c2058c90d0162)))) (q (q (q (w 0xd1c4a1412d8076 0x6165bd8a708263 0xa7c4028427049d 0x2eea0e1c1830892) (w 0x76407141f58322 0x2c4123842e81c7 0x169c486851f0ece 0x233402440b18b16)) (q (w 0x1a9c3b885ff0442 0x11b424d84ff0496 0x1db43a98769028a 0x179c3b981d987e6) (w 0x1d9c20d82a10536 0x162c2d385a10afa 0x15140808a808443 0xbe40508051008e))) (q (q (w 0x142080c90d0aba 0x7540c4825102da 0x15142a0867103be 0xdac3b687690626) (w 0xe2420d8a930632 0x157405887670716 0x208c2d3827b0afa 0x5c029858b121a)) (q (w 0x1fec3b840b18442 0x21043b687530ed2 0x15f43b987670bce 0x243423f847108f6) (w 0xbea110c0b10b72 0x1a843ef865d0b8e 0x12f4420821f0196 0x155c3b881d914ba))))) (q (q (q (q (w 0x1dcc2c5890d0ab6 0x884029857d0ece 0x11fc238847b08b2 0xf620ecc90d0162) (w 0x275c028881106b2 0x10f41c780a9123a 0x215c36d865d0872 0x24342ad8557098a)) (q (w 0xa6c50182df0b16 0x2243b883d500a6 0x11c40ec87730ece 0x2434058845908f6) (w 0x2f0a044c57d0752 0x23bc50f89f50a86 0x14c19f8459032e 0x20340e1878115e6))) (q (q (w 0x2c62c5890d054a 0x1a1c32e86a100b5 0x1e0c3c0870f07e6 0x70c3aa80b10ef2) (w 0x2034579845900a6 0x156c1528157067e 0x24342c5859d0afa 0x163c3fd87788163)) (q (w 0x16e44e885e70f02 0x162c2ce87550efa 0x2f1c21c41d98f06 0x13e43bc86a10cba) (w 0x155c3c0870f0496 0x16743aa81450ab6 0xefa110c90d0b16 0x17fc35488cf0732)))) (q (q (q (w 0x1df454586a7161e 0x15f43c1849b0eaa 0x221448684710816 0x1e1c2c5859d08e2) (w 0x7662be890d03b2 0x7643c084630441 0x1d543be87830936 0x24342c5859d0afa)) (q (w 0x193c36d887083b3 0xe92110c55d0fb2 0xfe2089c4510226 0x2c3c089866d032a) (w 0x16741e788db006a 0x8f6205847b0b16 0x97c32786db1099 0x8f428084510152))) (q (q (w 0x27e411087810816 0x169c442827b0ef2 0x76400b847b00a6 0x2c43be855d0aae) (w 0x2242ce857d0eaa 0x2240e1890d0b16 0x1c4944089921a 0x20141c48a930816)) (q (w 0x240a058ca7b121a 0x16443df81e70202 0x29ec54980c90af2 0x1e4c3b187a90502) (w 0x15bc0fa80fe8193 0x22400380c88203 0xe2c1c480b10202 0x60c4868805029a)))))) (q (q (q (q (q (w 0x2243ba808914f6 0x32604487748163 0x27c14e8183049d 0x243405880c9029b) (w 0x2472058c08914f6 0x66c1bc41d98732 0x8862cc80ff0816 0x29ec05881870191)) (q (w 0x25c43a940898112 0x2bc5bf40b18092 0x3263b087b50f22 0x3663bc80d90f01) (w 0x8f643081ed16a5 0x1df2125c47300c1 0x15f43b340d981b2 0x95e5418b20849f))) (q (q (w 0xa6213bc57d0f05 0xa36284840b08e2 0x27c11b8a3301fd 0x8de028842c813f) (w 0xa661a08735070d 0x27a14ec40b1315 0xd3a04fc47f0542 0x15b42ba801d074a)) (q (w 0x4440df82c2803b 0xcf4083801d0132 0x30c210401d9482 0x6440ca801f1482) (w 0x8944cf401f961e 0x20f2088c47112ee 0x6d41f04195852a 0x2de428e41b7836e)))) (q (q (q (w 0x16442a88528844b 0x16402a84ea857f 0xbbe347894080ab 0xd217cc5851265) (w 0x26d2073c9c701ce 0x6b4105880500ee 0xa6c0c18b15006a 0x6b6191887e80ef)) (q (w 0x1c1c0f5c5ab03d5 0xa543b942fb8976 0x1af4000801285ff 0x14e40dc855f0a2a) (w 0x193c35680110a7a 0x123407d82030c46 0x294c0f286cd0d9e 0x12f45c540019436))) (q (q (w 0x1aac42e864f0ee2 0x2242be85390182 0x9ec00085590ab6 0x1c944cf860b08b2) (w 0x21b4182813110ce 0x2142c584bb0bae 0x4600c82fb0092 0x2e2424d82ff1715)) (q (w 0x1ab432786cf1706 0x156404485390d56 0x162c2d180190092 0x1dc425e82fe8027) (w 0x442c585a3032a 0x219c18380008023 0x21439280130022 0x9ec00c82fb0092))))) (q (q (q (q (w 0x162c2d084590b46 0x460448ad08003 0x210414a80b105a5 0x23cc2ff87b50e4a) (w 0x286c4d686d30b06 0xc342d1827b0022 0x12416b858b00a6 0x4600c808505f6)) (q (w 0x4e3b984bd0ee1 0x2daa000c0010021 0x173c13740118b56 0x2d4c01a80e511de) (w 0xa544a58197110a 0x22c04980da8163 0x23ec1ee83548183 0x1eb4376875f028a))) (q (q (w 0x71c0ac84c30182 0x1ed41d783ad0762 0x157c2c385390fc6 0x1b3c35682e50032) (w 0x1bdc1cf86d30bfe 0x219c109827d126e 0x1b34322857d0162 0x404280690f9a)) (q (w 0x1bc1e640db8e0e 0x7140b9863304ea 0x147458283c7008e 0xec424485170a3e) (w 0x6404283af090a 0x9d431940e582de 0x71c130817300de 0x14f40f185150a2e)))) (q (q (q (w 0x24dc06d80e50a72 0x9f41cf86f70426 0x1b3c322864f0d5a 0x15f417287cd0d9a) (w 0x219c00c808500d2 0x39c00087070162 0x1be084800a8003 0x2ed2000c0010025)) (q (w 0x4a042cb550b16 0x4e000870713fe 0x17742ec858b0bd1 0x7cc5b2405580aa) (w 0xaac203818c81b7 0x7dc0f6819902da 0xd426e84e11482 0x29d2072c58b101a))) (q (q (w 0x5b60bd8b2303aa 0x5ee2a18bc304dd 0x1ffc0ed8bc50455 0x636350869d0cba) (w 0x16143e283350f19 0xb720cac01700a6 0x6e62c581571046 0x75a0e3c3dd06a1)) (q (w 0xc1c20b890d0502 0x198c25781c683ab 0xaec33f811d097e 0x24c34a8979061e) (w 0x230c3aa82d1100e 0x75437489c707e6 0x279c48683fd006a 0xacc24b8255082e))))))) (q (q (q (q (q (q (w 0x476183834d0432 0x47435781d70ea5 0x105c486834d060e 0x206420e411d84aa) (w 0x105c457890d0fba 0x1cc3c141c787fa 0x1eec4ff87a701ce 0x279c0e341d5882e)) (q (w 0x7543b941c7882e 0x75620b89e70ec2 0x17a0f2c2a715e5 0x8ac2a1891f071e) (w 0x55449887b51422 0x71c02fc49f082e 0x120c03b877282ab 0x55414d805f0c86))) (q (q (w 0x39c3b9405f882e 0x1dca0aac05f00ef 0x16e42f3858b146e 0x11a43b041c780be) (w 0x1e9c0aa8783038e 0x1ef202fc41700be 0xe7a0aac05f03aa 0x298c3c8837d00ce)) (q (w 0x162c58e8a4d08b2 0x55424f87730af6 0x35c36686450cfe 0x1ef43d380770f06) (w 0x120c442406780be 0x17c029404f809e 0x21141f3889280bf 0x162c1488011022a)))) (q (q (q (w 0x17a03bc2b90bc2 0x17e0aa806703ca 0x278a033c9730f4d 0x1e043bc85f90d12) (w 0x15ec40c41158eaa 0x13040dd4155894e 0xbc20ddc05f00a6 0x123c248811f07a6)) (q (w 0x18c42e085bd03d2 0x105c1e0411f8ffe 0x1f8447241c7958a 0x27820eac45b12ea) (w 0x17c0f4c4a714ae 0xa0624185fa83db 0x17c2538a5d170d 0x6ec1408a6d0026))) (q (q (w 0x16bc36886a3082e 0xa0602f84a70af6 0xe6c5d981cf1591 0x144a153c13114e6) (w 0xa9a01fc28b007e 0x9b401f81310a9e 0x5d4564403f96ba 0x19ac2918bb313de)) (q (w 0x154452381311482 0x2c5c0e341758a9e 0x17c0ba810d0092 0x6ec140803f015a) (w 0x149413641c7882e 0xa9c2f085d88573 0xa0415c8175038e 0x222a0bac1bb0b16))))) (q (q (q (q (w 0x17c0f08013094e 0x16bc36886a302ea 0x5d602f84a70af6 0x168423c80131115) (w 0x162c2d786d10d46 0x71e02f84a70af6 0x5ac3f289510829 0x173c52d81f9173e)) (q (w 0x71c20b81750b96 0x173c2c585290376 0x25d20b5c1bb038e 0x7862c385f90d12) (w 0x1e943c082e503d9 0x7b600981bb0bc2 0x5ac58a80e70422 0x71c2f0805f094e))) (q (q (w 0x28a4193416b8376 0x71e0b581750376 0x3a43b8865d16b1 0x15e42d782430d9a) (w 0x67c1c7806306f2 0xb541508a031392 0x105c2c580131262 0x5d41fe84a70af6)) (q (w 0x6ec2a8801b00be 0x3ac1dd894e81d3 0x3a423c8b13017a 0x290400d81c7082e) (w 0x3a60dd85510a9e 0xe1402487c70ecd 0x9ec031816f0d1e 0x1841d982fd0aee)))) (q (q (q (w 0x129c20b84791626 0x3ae02f816b0376 0x3ac00989311379 0x3a409c8129024e) (w 0x153c2a885cd1482 0x17c253857b082e 0x18a074c1bb038e 0x15448f8529173e)) (q (w 0x5d40dd84170b16 0xecc2c5813c80ab 0x105c07480551626 0x6ec0e385e102d6) (w 0x2c5400981ae80ab 0x15602f84a700aa 0x3a602f84a70445 0xb9c2e481990129))) (q (q (w 0x1842a885a10a52 0x3ae2b9858b08f2 0x39c351889503d9 0x79415e85af0da2) (w 0x15ec02a80eb01d2 0x1560dd805f094e 0x1b4435186470ea5 0x1db425383f3007a)) (q (w 0xf0201ec05500be 0x2c5c1ea860b04f6 0x12420b805500be 0x6ec01e85e11112) (w 0x237408e8750807b 0x105c0248a4b0c22 0x3a60ba88c300be 0x3ae1be81550831)))))) (q (q (q (q (q (w 0x3a41df839906f6 0x2bf44e383751766 0x105c2c58b17006a 0xff402f84a70af6) (w 0xf40dd89ff00aa 0x1a8c0ea860e807b 0x161c109867f0cba 0x1d5c3af86cd0da2)) (q (w 0x1f5c08a8073118a 0x129c2bd89ff01ce 0x5d40dd83fd00be 0x105c01e8a6d0026) (w 0xb940f4407380aa 0x17c25387670fae 0x15401e801302ea 0x105c2c5811b00e6))) (q (q (w 0x1d5a074c03d0376 0x2ca45c3889103c2 0x1b441c7865d0d46 0x5f42d789c90d9a) (w 0x29b4253857b0a3e 0x15ec2c580eb082e 0x5d41fe805f094e 0x105c01e8a6d0026)) (q (w 0x3a41ea807300aa 0x26e43b6403d8376 0x5dc16540558ea6 0xc4c13e881280bf) (w 0x18043c540738426 0x2c1c3c740e98f4a 0x3a406b84b90d9a 0xc42074c49f0122)))) (q (q (q (w 0x1d7c3ad87570626 0x117c1f440e981d2 0x1df43c087550ef2 0x68403140e981d2) (w 0x3ae2c58529123e 0x45641289c50371 0x1d7a08dc58b05b9 0x1b641868a4510e2)) (q (w 0x105c159830f1496 0x47601e801700a6 0x1d0420083150169 0x1d7c57383110e9a) (w 0x2d624f83fd082e 0x2d4048846b0839 0x19fc32e87ff020a 0x15ec06b86cd0d8e))) (q (q (w 0x19ea05ac49f07fa 0x1e942678409023e 0x14c08e80b50eb6 0x127c1fe803d002e) (w 0x1d7c1728b6881af 0x35c2b185831176 0x127c01e801700a6 0x416562876701af)) (q (w 0x249c5a182270091 0x1df43c08583099e 0xf400b80530af6 0x160c3af411d893e) (w 0x35c33e80b50506 0x5c0298105023a 0xf44e288a704aa 0x244235817e816b))))) (q (q (q (q (w 0x2214453875301af 0x22143b3803d08ea 0x2d601e80b508ea 0x162c0ab889d01d1) (w 0x46c01e801700a6 0x2d7a074c0b5082e 0x11d404380b5022a 0x2b82082c0e9007a)) (q (w 0x16fc18989f90426 0x1b3432288c30b0a 0x1d5a08dc6c70ffe 0x16bc08d877901ae) (w 0x5bc24f857b082e 0x284c07580630a86 0x21c278812300a6 0x105c08281570b4e))) (q (q (w 0x3a423a8017016a 0x2cd2043c03d0b16 0x6412940b589ba 0x14c24f8a1101af) (w 0x3a601e801711e6 0x21c401882702cd 0x17044f5874081d7 0x3ac2678a110d12)) (q (w 0x5c029858b093e 0x190c22c821f007a 0x14c2c180870516 0x17f43b8803d002e) (w 0xa2c073803d002e 0x3a607480eb810e 0x243c59981f70585 0x16ba082c7390186)))) (q (q (q (w 0x3d424886130da2 0x41447f80810976 0xff424f8bb30b5a 0x2d412382450af2) (w 0x17f42dd86971766 0x15ec2c580e908ea 0x18c01e8bcf002e 0x105c0738aef13ae)) (q (w 0x162c5de808701d6 0xbe201ec087007a 0x1fdc0ed40818626 0x3a61098404810f) (w 0x3ae2b8857506d1 0xebc30785170045 0x3e407d80890762 0x19543188491091e))) (q (q (w 0x1da2011c6cd0d8e 0xf43c640f58552 0x162c07a85a6820b 0x35a07ac10508fe) (w 0x1f3436387ff11e6 0x1de400b87950f16 0x1e34411847b0892 0x44a06bc58b007a)) (q (w 0x2754026866901ca 0x102c05a801f01c6 0xd41eb80d7031e 0x11242c5882301ea) (w 0x35e01e878d08f6 0x16e406b89d10209 0x11c44008778820b 0xf424d878d1326)))))))) (q (q (q (q (q (w 0x1e2c236814507e6 0x162c082879513fe 0x35c3c880f50eae 0x1e2c24d80f6820b) (w 0x4143c7846313fe 0x3d43ab80d70f22 0x126c0c6893e81ef 0x219c1f980f70f2a)) (q (w 0x1e44082878f08c6 0x1de407a875701ae 0x1da401e878d0386 0x3de07f823681eb) (w 0x1dc43b385830a19 0x46e0bc89a8820b 0x14408ec12d13f5 0x2ecc22b411f9406))) (q (q (w 0x49e1d0862e8247 0x1ea096c63b04b1 0xd9404781290b32 0x1ee142821f02a6) (w 0x2804047c54f1481 0x178c2ba80eb12c6 0x23c1b440eb8b22 0x16442f189631402)) (q (w 0x4a6196832e811f 0x7f409a83e71481 0x4e60ff8954826b 0x1cc40838079058d) (w 0x3fc021838b0862 0xbe410981c88087 0x1bc166407985ca 0x34e11380d3027b)))) (q (q (q (w 0xc6a004c1090011 0x14c3df410985d6 0x20b44b58a8682a7 0x1243cf4155860e) (w 0x17e02f82c482cf 0xa54453803516a5 0x39e073877e82d7 0x5ac2c785b90bcd)) (q (w 0x162c452803d11fa 0x54c1a08b2c82d7 0x21c438416b82d6 0x5d601e876e810f) (w 0x5b4062416b82d6 0x7430d804d04f2 0x2d41448a131532 0x162c08b8227062e))) (q (q (w 0x106c4428221010a 0x244200ec16b08f6 0x1dc412784cf0b06 0x1a3c56682c2816b) (w 0x248c18182c282db 0x2640b6851c82ef 0x2d204cc10702ee 0xe2404c842d092a)) (q (w 0x6740cd826702c6 0x106c110801d164a 0x14c2c58643022e 0x5ac45e847b110a) (w 0x11640028770803b 0x1f44bb86430152 0x2d0c0298291108a 0x1f62c5822702d6))))) (q (q (w 0x212c05a849b0ee5 0x1f402985e71082 0x740b582271686 0x156c044848e803b) (w 0x195c24d890500fb 0xc0c28e4099904e 0xa5c069829902ca 0x1940258513144a)) (q (w 0x162c335819b16aa 0x1dc1a0816b044e 0xe12032c01d0b56 0x16ac0b4890900de) (w 0x162c03287de80df 0x742d5816b044e 0x3b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1121519466880434271),(1,136903023509662),(2,572017631721873430),(3,2056440),(4,103914788864155),(5,10470252695),(7,7859263304748552077371),(8,1153061707239088311),(9,136904231796831),(11,17114800353),(12,2039919),(13,1376393),(14,16711639223),(15,75263934274234866317205671),(16,1121520016703258777),(17,63306876856350385049192741678849867780),(18,118210453495977),(19,123710025162926),(20,2776747706277453595368317725454002744512127000),(21,97867944763555),(22,873798943896756375),(23,1067470222628659369),(24,8744612478234171646106),(25,11275534473),(26,1245321),(27,117661570228418),(28,188186231035255650212670308356),(29,15906611389),(30,2039893),(31,9408960992110815142069),(33,41542837525815845590174013437267689624),(35,13691617436),(36,16711630906),(37,1148520721666203814),(38,1013428127953944724),(39,75263897367224924161515672),(40,959373385405841557),(41,17047691390),(42,475419755578342509281353859127),(43,572017630178107445),(45,1585336894333059152),(46,74956278805445373977673746),(47,75564800543957036473540764),(48,9408812373322977624217),(49,14228709540),(51,945853896944050695591487586363),(52,1008923976355536948),(53,9224480039475191783611),(54,9261233916033424154805),(55,77076031605451617578803351),(56,102762273731957281459183645),(57,8438091526908350608424722544123957),(58,1121531561441239193),(60,6491133682620409040070099583033397),(61,554659404400850506356599685272),(62,190223364112476),(63,116011497177243),(64,571992890495377446),(66,75567051163845212677505192),(67,572005537026719806),(68,958539),(71,140204511600833),(74,609133602681357536393717629081),(75,959373384130699413),(76,27985191006),(77,13020618931),(79,136903493329049),(81,14027440332),(82,93091568137788305277485075),(83,1148541064644616367),(85,1067448230785343624),(86,136903627563177),(88,9482775008693773066409),(89,11437373174605322559519),(91,10256777031044749778965),(92,136354475982943),(93,7010586999661312336025),(96,210472778704296257388619669508),(97,968380583385489559),(98,968380584794800279),(100,51512128626313080018107321961973465184),(101,9187442419645075972248),(102,9187437915495692828825),(106,7121289989798891954336),(107,1121520014488576054),(108,529896371968909834191821873204),(109,100067035119783),(110,17114382502),(112,636377956169578832653504659515),(113,1067448230785368200),(114,5050877131732491859526127734513816),(115,9187433417392817602612),(116,93696104703966975753576470),(117,140202833617075),(118,68010047216050380687458452),(119,77379997207428838781845688),(120,136354475982937),(121,9187437917694850408601),(122,16711598134),(123,8117540287062723698850),(126,9224245839648641007775),(127,14295916706),(128,117662040088745),(130,963869287579115579),(131,98966449619093),(132,1541621604640629733525368569266180),(133,136901480063140),(134,1148548761762881719),(135,13020651699),(136,9372067508911399936181),(137,40878324962257652087651308144438739093),(138,136904298733748),(140,93696104703966975552135199),(141,101166412488840),(142,621517536435331903864467529876),(143,621517536435331903865138643125),(144,94909827262577443265282079),(145,9076798001593164513430),(146,8302034750498370371791),(147,1301576578475638788),(148,113262651236539),(150,351306062319861790),(152,140201558532279),(154,16040845503),(156,9445602261633180622897),(158,75564874339945478905741463),(163,10625612834976808796184),(164,10625756950164884652056),(166,117110136447129),(167,65289115409551691525292168),(169,2080894),(170,2398342472200383365146),(171,1121531562246545577),(174,93091568025198314593247267),(176,1860056471602389023),(177,107764220493991),(179,1523770),(185,160531650748450),(186,16711844008),(187,586841614071216772610243444890),(189,591792769544069535412492370007),(194,918840439138066588),(195,12282405033),(197,77077323035183107922206873),(198,1589907566182989911),(199,9187491976834102771864),(201,74356059205296692592500905),(202,9187491975184700596308),(210,828759100070633638),(212,1769956437951479812),(213,12987651865356541788244),(214,1720444884563189807),(219,2767277347075961094148),(222,8302025742199402283161),(225,136903493329065),(229,11806208971939237896224),(230,15680002705022060412964),(231,1071965575784620183),(232,95668988584098),(233,75564874330933331580174490),(234,58492969240455640957681946545900675157),(235,35062427729942610318917657),(236,118211795828931),(237,1540300897455366214),(241,2886000677),(243,1144050657680343103),(244,53332622876732),(245,1153061709051314363),(247,66498890031626629506416793),(248,23576857594774246886965252),(250,135254292897955),(251,16510214315),(253,139654487195846),(258,1441187619047669805),(259,58337681401428164442693792),(262,97318457376933),(263,120960776315075),(267,77379554490085664697450649),(269,414365254538403882),(270,34088820318250),(272,14295916727),(274,1108015265068105891),(276,968374536541331609),(277,210015244632151),(278,130856313733159),(279,75262494874168041679503380),(286,75264708933887227032051848),(288,188421),(293,9408807868623838625945),(297,115460311844451826409586798),(299,117661570228397),(301,93694149362605961423142934),(302,93696104744503220824875046),(306,767597177980706917058131451929),(308,1126036810134732983),(309,215509513912350),(310,140202699579566),(311,855785096552431766),(312,616568496398110442686495637656),(314,1751936541212688388),(315,123157382864992),(323,117111210303667),(324,123709555400899),(326,9224493551373786718344),(327,8302003213204337139860),(334,990910129816936596),(342,12986944725439595683871),(348,1148553159876731063),(349,35062243262501873290510368),(351,17114194086),(353,855787295844155546),(356,8302025742199402553497),(364,11363577187812560371741),(367,140754200043701),(368,1671364),(372,137453383336098),(375,619027450519014861703470162082),(382,999917878962077846),(384,112712626946228),(385,130305014341812),(389,1585320401323098191),(391,27984879669),(396,1121526064688570549),(397,188186230407953749620159610884),(399,76774611802784703456395348),(400,228706942369854),(420,25636626519),(421,1144028117692047546),(431,636376745177710374819410100378),(432,139654486933670),(433,1769950939722170372),(435,16510607551),(437,75264377041128631016267941),(439,77379554359467530467483801),(440,1121513417418907801),(442,2015435),(444,135254293242022),(447,8301994215351803805717),(451,1148521271623344282),(454,116561924366530),(456,7896017158763977302036),(462,136353804386393),(465,9187586557925043740853),(467,29319439705384472562335748),(474,23576414872910430543773720),(475,1540282755446136857),(476,15680146837804470059076),(479,140201826992315),(482,76775977132086326472384681),(487,9187491979584089694373),(488,69826773786649),(490,140204444229813),(491,1121526064688570537),(495,31058203368547383385446218526063014877849519800324),(496,2767218800830561091588),(497,4685869359322351722521),(498,8302007727800892956829),(501,117659824447540),(512,12544200349672429494291),(525,136903694672053),(528,1121518367436087446),(548,136903694655657),(551,828762948696875158),(596,11584848044704527540250),(597,208914994700365),(599,1531272257522516045),(604,414366903537410068),(611,8265006138417130242111),(619,227057674674255),(626,140202833862830),(630,93696437024585678647124006),(681,129756667748508),(688,93696104717478324525645846),(693,122608902586519),(718,1121531561441042585),(748,1153061708313116862),(758,102762273749971679968665625),(767,3547457),(772,9445881521095974854751),(773,17181909176),(774,135255903510691),(775,15532689998597723930674),(780,3186967),(794,3219749),(795,58337681405931763935813792),(796,186922882998292),(799,1144049559645307074),(800,554661217752677415904747175992),(801,16711876792),(802,3449141),(803,12986944727638283395097),(807,3449143),(809,58337681405927365620785305),(810,3383611),(811,3416411),(814,3449175),(821,104465886896278),(823,140754200043703),(824,38387453335714659312222246),(826,3394471156330082484260),(831,3449173),(833,3210116310531473555481),(835,103366625961301253300871193),(841,63309027034433033272842455581899366436),(845,8302007727800892883100),(849,3514721),(854,3481963),(855,864791195288797241),(856,3481969),(857,136354475475033),(859,849262533471435200785973297177),(860,1720444882952609847),(861,53340324183239657943196282027401207858),(863,1144019870952112191),(866,7822284278442500808763),(874,137453047832757),(882,4686004483257312968766),(883,103366625961301252495564825),(886,136903493230745),(887,7859182271295569412253),(892,4685995472758449602615),(893,11806208973589243682864),(920,878300893853974677),(924,100065961246871),(926,1148521271623344298),(930,1153061709118365903),(932,25501802541),(992,13289054377),(995,414363605069635620),(998,25501900853),(999,1873567271356948535),(1000,1585320401457348696),(1011,140203773190302),(1014,118210252169385),(1015,869295345208991880),(1022,9408807852128748200094),(1023,3383679),(1024,1121531561642467497),(1026,13154820265),(1027,19275672138467955724214219629283131412),(1029,16509689895),(1030,1121531561575620792),(1031,1148541614467752086),(1033,69124845788433208184215325432263139378),(1035,93696436785893249061896230),(1041,1121531562246709441),(1043,3416445),(1044,1153058410314866857),(1046,11806208973589176557600),(1047,1711431636249747515),(1048,1121500773102297238),(1056,140754199961781),(1057,1121531561642483893),(1059,4685765761137289633814),(1061,140754200223957),(1065,93696104744501571624558614),(1066,15347983837391013478432),(1067,1720444884026662999),(1068,130855172759715),(1069,102762974726248130534875156),(1071,210015244697694),(1072,1121496924341739656),(1080,210015244443710),(1088,9371810779533182165044),(1089,103669742715787666444828694),(1090,136903694672041),(1093,1585320401457348693),(1098,193520556802135),(1099,855786745887121577),(1100,23690379356),(1101,3121505),(1102,1121531562246348953),(1103,77077323035183657678020761),(1104,628948497711743366089264562236),(1110,1076469725167837367),(1111,15034122333),(1113,140201826934962),(1114,414379549934633028),(1115,968387181864665239),(1116,15839436995),(1119,15348263091357591543867),(1120,9076798002144061595846),(1121,864791196094103609),(1122,208913383825461),(1123,25503178868),(1126,11806353092076055748633),(1128,37222724793058022750274870974016585810),(1130,93696437024588977114882086),(1134,102266796671027),(1135,15839076515),(1136,93696104744501571624558630),(1141,208913719271453),(1143,15973408937),(1145,139652339515511),(1148,1720444883153903647),(1150,954869236425367636),(1152,9408965512753543889007),(1154,25502318689),(1156,9224227824150619938979),(1157,136353803870233),(1158,1736821),(1159,968383332969889950),(1160,572022031647490140),(1161,69826773786679),(1164,96717644530288698228908057),(1166,117111545970883),(1167,16712057030),(1168,135254293102758),(1169,130303806234786),(1173,1873567271894237278),(1174,11437553315291949621270),(1175,8744747601617900683469),(1176,123159665344601),(1180,107764220493986),(1181,1121514519010205719),(1183,1585320401457348633),(1186,15532689998596851392562),(1189,17114259631),(1190,14363033683),(1198,1148554258247327935),(1199,27984928821),(1202,968391031027605652),(1204,572020931733233719),(1207,1585320401457307677),(1211,136903627808952),(1212,29319919527920164481228853),(1213,3579091737048506654773),(1215,3394471156330082484244),(1217,9371954894728304967739),(1220,35737819324436),(1224,29319845619332384710647833),(1229,3113045),(1230,1013430876867567764),(1231,17181909208),(1233,11806208975238779568175),(1237,1148555358363050174),(1239,1148555358832672943),(1242,15839174825),(1244,35062427729940960850141209),(1247,14056950472700959801394),(1249,93694961032856553415655449),(1256,9372067508911399936169),(1257,270246767524986900),(1258,123709890928812),(1264,25502064700),(1266,767558490878627124790486679577),(1267,123159530635353),(1268,12618104424505583263766),(1274,7121298996997744017558),(1275,106115422937257),(1279,140204444229801),(1287,619027450555939877247706792103),(1291,3137621),(1295,106115691372713),(1296,869299193969524905),(1299,112163139592379),(1301,1121518367436087494),(1302,28186255413),(1303,140203772854423),(1306,8301994215350193037460),(1310,1108016364646850726),(1311,15827743316089602965536),(1312,13825851550),(1315,1148549311048900759),(1318,140200014848153),(1326,23623114839),(1327,9224480037825186119861),(1331,9224214307853038772375),(1333,136353804632183),(1337,9408911452513504780451),(1340,136351656697975),(1341,16644472949),(1342,139654621479031),(1343,1116998272919437369),(1344,842268249215500451),(1349,1585320401322909721),(1352,139654621216887),(1353,13020602547),(1354,208923853799604),(1362,9224344932585882271931),(1367,1711491016186822752),(1371,7932973756138441334953),(1373,105565599989821),(1379,123159530078289),(1381,136352328220733),(1384,572021481488859198),(1387,1008908583192756275),(1390,11437373174605591011353),(1391,112162871017627),(1405,15906611372),(1406,14228463779),(1409,1121512867998638164),(1410,1941661),(1414,15839109289),(1416,7822284278447064383545),(1417,136903627546777),(1418,136903627448473),(1424,1605805),(1426,1108003168158285990),(1427,7084234319280879362071),(1429,16510476454),(1436,16510607567),(1438,140204243017923),(1439,1148555358832648367),(1448,1126035160867201187),(1450,1126036810134675619),(1451,135255903559849),(1456,140201558532283),(1459,9408915956112595239071),(1462,1343645),(1463,1116994974249320468),(1470,1540284404713578521),(1472,9076802505743688941766),(1476,123159664369750),(1477,767590531287221683572158758999),(1481,75263897385251419312062612),(1486,4353954072834473631794),(1488,115153652702543887754379286),(1495,9076667381809801404566),(1497,14430134434),(1499,209463475404887),(1502,1121531562246545589),(1504,1076483471210889374),(1505,680113370104004695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2477613 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xe1a283430005 0x11ec05780290ea9 0x1961c887a48053 0x1203bc3c9125d) (w 0x2c9c3d240298052 0x1dba05ac81704c2 0x2c543ae40d391fa 0x22bc44a8a8b0f5a)) (q (w 0x54c35180170f5e 0x643e680570da2 0x1dfc3b780d30f46 0xf400e80f51606) (w 0xf24181804280af 0x2cf428d82e10006 0x179c2d583bf00d6 0xe02b86ed0b16))) (q (q (w 0x15c2c581f50202 0x1d5444089e48087 0x62405a82130f02 0x404582869b01c6) (w 0x1b6c32783d7006a 0x14c479801904a6 0x3d4021801708f6 0x15c376801d1186)) (q (w 0x14ac1c781da8087 0x36410980b50312 0x1b6c327865d0192 0x3262c388c310be) (w 0x13ac28d812f02ed 0x7ac03583671672 0x168423d85ab014e 0x1e92053c0570b16)))) (q (q (q (w 0x32436c878112be 0x29c02988f310be 0x7d4376801d01ea 0x11ec00084590202) (w 0x15c2c580430b42 0x5c5aa80028003 0x4425840b0b56 0x179c425400380ae)) (q (w 0x1502053c0570087 0x7c1eb807701c6 0x7401a80a7031e 0x15c238840b0dda) (w 0x3d2000c0010006 0xe22c801d0052 0x1e045c4857d0b5d 0x16f436c88270006))) (q (q (w 0x14c47980130032 0xa944ff880d0c86 0x162c000834d1046 0x70c02b86ed003a) (w 0xedc3da400180ae 0x43b940038026 0x1d4c5be87708053 0x264053c68900ef)) (q (w 0x32600e80f50026 0xcc2d58029051a 0x400e8057019a 0x33408880c88053) (w 0x15c014801d0002 0x24aa014c0010ee6 0x1dcc019c4c10132 0xc6417b80308193))))) (q (q (q (q (w 0x1ce452f869b00da 0x63c2108a2b07ca 0x4066858b0816 0x15c014847b003a) (w 0x34e000877100db 0x5c02984bb099e 0x1f437c40d98052 0x2ce4072863e80fb)) (q (w 0x4066820f01ee 0xe8c23d8017003a 0x3962c580570052 0xc4c13180af0ea5) (w 0x3de00b80530b0a 0x71407b86f50071 0xe2c2ae85410b62 0xdac0c4851f016a))) (q (q (w 0x190c10783191242 0x128c072806d01a6 0x195c03e84950942 0x1b6c36c864f104e) (w 0x8c415980d910be 0xe8c357801908f6 0x402b80cd0b16 0xa400b80530b0a)) (q (w 0x1db2014c01d01ea 0x1b6c327876711aa 0x8459282530312 0x408a86430556) (w 0x642c5847b0052 0x5c029858500ae 0xa010c01d01ea 0x1d843da80af1106)))) (q (q (q (w 0x2c14181805e8007 0x103407f82250aee 0x102c1bc801d01b6 0x162c0148001010a) (w 0xd6c507403980ae 0x16842d38039144e 0x6640b1838b0846 0x21407f840b06f2)) (q (w 0xa4000801d0b16 0x1614064402980ae 0x6401485ab00a6 0x400e80f50042) (w 0x760b281d08003 0x80c2d883e115a1 0x64413813b0282 0x1aec409835306a2))) (q (q (w 0x162c3b886eb0ea6 0x1abc3b682d7061a 0x1a6c0e28219013e 0x3d42c2800f07ca) (w 0x4024801700a6 0x11ec2c5884308f6 0xa242d682688043 0x5c00087710816)) (q (w 0x1cc07a402988f6 0x1d9c014840b061e 0x5c029858b0ee2 0x1db423d80010092) (w 0xf8c07a40218042 0x11ec3a984650836 0x14c0008049061a 0x843b6809f002e)))))) (q (q (q (q (q (w 0x1240108435020a 0x8600b80530002 0x193c18789c30ea9 0x230c43886db0db2) (w 0x167407a86bf11ba 0x4024858b110a 0x8423d801700a6 0x8423d858b1002)) (q (w 0xe623d84488053 0xc3c42380d110a9 0x1e943c0875f00ca 0x2aec00b80530092) (w 0x27541e740578002 0xf5c00f80e3034e 0x1bec0ff8035031e 0x1aec409830f0efa))) (q (q (w 0x230c2c28057001e 0x167407a86bf11ba 0x840148039110a 0x12400b80530b16) (w 0x1dbc007c47b0002 0x3444c4401f807a 0x2182010c283125a 0x7fc01080d7006a)) (q (w 0x33c141835106a6 0x198c32682d7061a 0x12400b8053061e 0x22743ae40218002) (w 0x3c3d1858b0042 0x7c073801f007a 0x1eba007c03d001e 0x3c3b0803d0dda)))) (q (q (q (w 0x1e0a00fc00f0ee6 0x19c36c830f078a 0x162c02985830026 0x3c3da80010092) (w 0xa54058860a8043 0x209c2248aae8053 0x2e2c468864d08b2 0x7c06780010052)) (q (w 0x4c01087b50806 0x78c12d4021801e 0x195411d82b501a2 0x1b3436386930c8a) (w 0x1934331882d0f9a 0x2b5c3c18277061e 0x200413d80f5098e 0x1ebc2388977110a))) (q (q (w 0x1242c5803d05ae 0x33c00787a70002 0x2c9200fc021003e 0x862c5892104e2) (w 0x7e007801f0ee5 0x27a432e86a114b9 0x8c2da4029803e 0x8e10c82d70936)) (q (w 0x1d6a01cc3890a3d 0x12407a80af0046 0x100c00f84bd0002 0x1b52011c0290482) (w 0x10d401180cb01fe 0x21c1c781fa8047 0xc142e580530696 0x1a22014c0010b16))))) (q (q (q (q (w 0x20c405489e90132 0x7c25e88410052 0x1a8424d87d08053 0x1dc00f84bd0cba) (w 0x10d40e1802901ea 0x7c2308023003e 0xa607983708047 0x16bc1c780a91741)) (q (w 0x172c48f88310936 0x190c30584590b8e 0xa2c06580ff0daa 0x160c2c3815301ea) (w 0x12f421a80230aae 0x100c0008029003e 0x1e8c5db882e8047 0x8c48688af007a))) (q (q (w 0x7c00780010092 0x12436286408047 0x15e01e800f0002 0x3d400080550091) (w 0x123a02ac01f0d5e 0x193c32b88531276 0x402486650cc6 0x17c466875280bf)) (q (w 0x1542ab855b0112 0x126c07a80010092 0x1db43578057003e 0xfc2f340559626) (w 0x162c1458841101a 0x2c440eb403f801e 0x24343d1875d0d8a 0xfc02a829f101a)))) (q (q (q (w 0x4024858b1626 0x1dc201fc03d003e 0xf401f87ad0386 0x6dc29c40238046) (w 0xf4588403f8a76 0x26434f405580ae 0x4c02bc49b0fa2 0x1dc202fc01f001e)) (q (w 0x17e00f805f08c2 0x196000897b0091 0xd414a858b0479 0x1dfa02fc05f0dda) (w 0x19402f8023007a 0x12f40078ac71262 0x7c02f803d0f5a 0x10e007804300bf))) (q (q (w 0x31c062894b0ff9 0xae451584210732 0x10e02f858b0086 0x17c02180ad0edd) (w 0x126c4c84043807a 0x7c58a87551576 0x3d40008049060e 0x8c3b380230086)) (q (w 0x18cc30c80b680bf 0x5640f1817304b6 0x19d410d813f040a 0xaec32686630972) (w 0x15f4187849b1372 0xc1c01188dd003e 0x10c07a827d05a2 0x10d4032c0010092))))))) (q (q (q (q (q (q (w 0x19e3b6805f80be 0x20c0b78b6d1725 0x2aec24d897f0cea 0x1df40338b151186) (w 0x7c007847100be 0x8c000804311ba 0x10c58a805480bf 0x16144c1404380be)) (q (w 0x17c021817480ab 0x1e0403287a48087 0x126c04c869f112a 0x8c00f800f0026) (w 0xc3c36c400f8086 0xc3c36c8856803f 0x24741cb807a8047 0x4741de811f0492))) (q (q (w 0x154c0ce838b041a 0x840c286d50216 0x3c10f82910dde 0x23ba010c0cb01fe) (w 0xd43f7835d02f6 0x1bb4305819708b2 0x14c0078291110a 0x161c35b86868087)) (q (w 0x1e0403483eb0eaa 0xc3c053800280bf 0x2c940c4805f0092 0x3d400088dd1052) (w 0x1164305827b0cde 0x162c03a884b133e 0x1dc2001c00f022a 0x19bc07a80030b0e)))) (q (q (q (w 0x162c00788291096 0x118413286e68007 0xc3c3c087830eaa 0x1b6c36c864f0cba) (w 0x4024858b0d72 0x63402d405f8026 0x124021810480cb 0x14c02f80f50002)) (q (w 0x162c03a80030bc2 0x25e2033c00f022a 0x19c3c083f31712 0x116400980010092) (w 0x17c07a82910c86 0x1d400185e100a6 0x4e00781150b16 0x1ed4021858301c1))) (q (q (w 0x12402f80f50026 0x162c03a81150002 0x3c00185e100a6 0xa4402a80f48027) (w 0x14c009897713a2 0x12408a80030bc2 0x5d2001c00f0002 0x4e001800f13fe)) (q (w 0x8ba021c00302e9 0x13fc13f892d01a2 0x22bc4f3875d01ea 0x3c0218b15009e) (w 0x1ebc563801300a6 0xc3c34f864d042a 0x124001803d0efe 0xc3c34f81ab0002))))) (q (q (q (q (w 0x4024803d0efe 0x3a009c0130006 0xc009803d032a 0x162c0ab831e8087) (w 0xc01e8017001e 0xe02180010026 0x4e2c5800f177a 0x1d743d7890d07a1)) (q (w 0xf540a940178026 0xf4001800f002e 0x3c16f8002802f 0x24c403287ac8087) (w 0x17840298ac70f5e 0x3c01e80130086 0x4e00b80031626 0xc009829b1019))) (q (q (w 0x1dca00bc58b001e 0x162c00783a30386 0xca01ec0030026 0x841ea805311e6) (w 0x162c00783a30386 0x4c0008029002e 0x601e80190006 0x43db890b0d0d)) (q (w 0xb1400482cc8007 0x15ac5e088588013 0xd7a007c13304da 0x16ac51785e90256) (w 0x3c08680110002 0x89c1a0806f0096 0x2d9c01b80dc801f 0x1bc0068a2f0a9e)))) (q (q (q (w 0x139408682270682 0x299c004400f801e 0x240df800e8013 0x261a082270b56) (w 0x74c0e080410015 0x2c0f982be8017 0x89c2d583410012 0x2409e82c48013)) (q (w 0x261a082270b56 0x1474005c24505dd 0x242d582730cd6 0x65c11383410b2a) (w 0xd042ca800904f2 0x2c28f400f844e 0x15041e3866b032e 0x9e42d5800f03be))) (q (q (w 0x89c1a0800904e6 0xddc03f400b8b2a 0x248c00e88b30a42 0x242439e838703e6) (w 0x165400482790016 0x261a082270b56 0x1e12005c0010ec5 0x43d8400f8002)) (q (w 0x4e00087b68023 0x1e4a00bc0010bd1 0x415740198002 0x8600087a8803b) (w 0x1eea014c0010dfd 0x43ba40378002 0x10600082b0807b 0x3c2021c0010d65)))))) (q (q (q (q (q (w 0x453540498002 0x13e0008a7a8097 0x29f2029c0011529 0x454840558002) (w 0x1960008a7880bf 0x79a033c0011595 0x44ae40698002 0x1be0008b6e80db)) (q (w 0x2282039c0010739 0x400340758002 0x1de0008120800f 0x2e202ec00100b9) (w 0x453f407b8002 0x3c00f86b88003 0x7e04d8a930032 0xe6451e813508ad))) (q (q (w 0x65c227826f0136 0x2fc1148bb30b36 0x1fe2c882b880fb 0x1f2042c5ab167d) (w 0xcb4103407d8526 0x22620682c8810f 0x3ba04cc57f0149 0x102c092409f8076)) (q (w 0x29e2c284ec814b 0x64a056c40b0201 0x5406040af8666 0x2c62bf8806802b) (w 0x29205ac49703a9 0x12f405a40a589ba 0xff44df89e0816b 0x984517822c816f)))) (q (q (q (w 0x290205cc0a9017a 0x26ac2ee89af16ce 0x48a05fc59500fe 0x1fc1cd8a73039e) (w 0x306098854f0b2a 0x3160a1813f03e1 0x84c0b380090031 0x16640cb8360818f)) (q (w 0x4423380368193 0x199c2438a3e8197 0x51448c899102aa 0x26c0168278819b) (w 0x153c1b987e70262 0x23bc0cb87c10a36 0x2fa016c59111be 0x60c02040bf8182))) (q (q (w 0x52020c24d04a2 0x9fc00540d38a2e 0x34e28a80d281af 0xdea06cc19713e9) (w 0x3600683991766 0x1a6a06dc4770511 0x132070c2f305ea 0x59a071c69b013a)) (q (w 0xc1418e8365144e 0x11f4056842a81cb 0x3be24f891081cf 0x133c07740f18976) (w 0x11dc077c05f0026 0x39c00880f10a16 0x11c57d83f5078e 0x2c0a8805f02a6))))) (q (q (q (q (w 0x400c800f04fe 0x42078c03d009e 0x2240f740f3893e 0x1254079847d015a) (w 0x69407281910dca 0x9ec07880450416 0x2c0a8805f007a 0x400c800f04fe)) (q (w 0x2c140a98545009e 0x25a40a94045806e 0x15140278019008a 0x6c40e6404582a6) (w 0xc6c315820104ea 0x8cc1c083b5028e 0x12bc27f84c3046a 0x1c431c84190802))) (q (q (w 0x1b3c23383fd1116 0x1b4435186cd0cfe 0x1c61f9849b120a 0x1c4008840b0495) (w 0x1a8c24d88950026 0xd3401b89050da2 0x402783cb00b2 0x3c13f800b0052)) (q (w 0x77c1b740598032 0x2bec28740898416 0x1502072c4e307b6 0x6cc02e40f187ea) (w 0x183c1c0815f002a 0x12c42d8419095e 0x227c0c584590026 0xad407d80f901e2)))) (q (q (q (w 0x1b1c33f8655056e 0x59c16d85b70d9a 0x3942ec83050662 0x85c00883fd093e) (w 0x138c0a885e30112 0x84c13f800b00b2 0xf2c022804f001e 0x5600c803d0002)) (q (w 0x139428783c30145 0x178c1b6809f0412 0x2254009404582a2 0x241436886a30936) (w 0x15445ab4059809e 0x43c160802a8113 0xc0409b85ab01fa 0x29040a58653017a))) (q (q (w 0xef41e38089001a 0x11401b80590b26 0x3c13f800b00da 0x401e80150032) (w 0x2b7c09b400d84f6 0x52c32980bd03be 0xac0448a408057 0xdc02c8593001a)) (q (w 0x9fc005806d008a 0xf400a8019001e 0x2402006c27b0002 0x7fc1f98555000e) (w 0x241436786b1001a 0xdc02c8593009e 0x9fc005806d008a 0xf400a8019001e)))))))) (q (q (q (q (q (q (q (w 0x9b2006c27b0002 0x1642c9800d0112 0xf413d8045006e 0x64007827f0016) (w 0x36000801500da 0x4a40b3830f0641 0x11dc009402b860a 0x217c25d850b0692)) (q (w 0x266c0738010808b 0xf1c02286d9104e 0x2c140238afb0786 0xac0a8827b0c6e) (w 0x2c006815300be 0x6400a800f04fe 0x4200ac001007a 0x142c23e847701de))) (q (q (w 0x150442f83c30976 0x2c000815100be 0xec00c800f04fe 0x16c436387ff03be) (w 0x13c0a98015059e 0x244c00c4015801a 0x5401b804f02a6 0x12402b400d801a)) (q (w 0x3a00ac03700f6 0x23aa015c01901ae 0x6a201dc96f1136 0x1d240d6826b0956) (w 0x209c3ff84d702c2 0x131401d869f0d3a 0xfcc014846100b6 0xba400f81668077)))) (q (q (q (w 0x102c45c8aa511be 0x1c02d84590196 0xed200fc03707e6 0x6b447c85bd0a96) (w 0x1b7c351801e808b 0xdc067834d008a 0x153419186e4803f 0x13cc26584c9076a)) (q (w 0xdc067834d003e 0x13042a28074803f 0xdc00f82ed0206 0x226427d401f8026) (w 0x130401b83f30936 0xf401b803b003e 0x3c006802b0002 0x17c0a9804f0032))) (q (q (w 0x36c2cb8094803f 0x4c23b803b9766 0xea022c4bb099e 0x11201dc477004e) (w 0xac01e86f911be 0x640278153001a 0x27434d4045803e 0x11f4056842d161a)) (q (w 0x11424a80f30093 0x7c006802b007a 0x147200fc1530a8a 0xc6a022c00d02de) (w 0x12bc0f484ff00ee 0xb6c014846705b2 0x3c0b3830f0d3e 0x195436686450cfe))))) (q (q (q (q (w 0x15e24d83f30d8e 0x15a02cc0ad0495 0x4c02c801107fa 0xd3401e849b112a) (w 0x1a7c01580cf0002 0x15e0078167061e 0x2dc22e84af01a5 0x4c025894d0022)) (q (w 0x237c586803b146a 0x15c01b808f0ae6 0x19fc322823f0106 0x3401580010d9a) (w 0x164404480190426 0x59c16d8045007a 0xc2c038400d801e 0x16400880cb00af))) (q (q (w 0xd3401b80150936 0x1a7c014802b019e 0x2240078167061e 0x7c000803d0b22) (w 0x4e40e6405b809e 0x5442f181b5043a 0x14c367800d00b6 0x9ec0b382db008a)) (q (w 0x13c007802b0002 0x1a8c02b400d803e 0x16436880110196 0x33c1a68015120a) (w 0x13c00780290056 0x126c01e85910112 0x16ac000808f006e 0x1f3a000c01f001a)))) (q (q (q (w 0x1b642e0400d861e 0x2e7200fc30f063a 0x2e04226402b893e 0x2ac02840458b2e) (w 0x20141c58389008e 0x9aa028c0a1136a 0x13f424e81a90986 0x115a029c0c509fe)) (q (w 0x26c2ee8399148e 0x164405f807f0182 0x16e18489a280af 0x332036c0f90951) (w 0xdc1f9800b0086 0x322038c30705a2 0x1d647787ed03fa 0x1de04982e30161))) (q (q (w 0x15e02b8577017d 0x1ee261811909f1 0x1a7203fc3830771 0x1b6156806d0caa) (w 0x14c34083ab00fd 0x22c1d383df00ba 0xa403b80b100b6 0x1b4168821507fa)) (q (w 0x44a029c4970616 0x165c052846f0816 0x1b6398843080b7 0xbb4258809312fd) (w 0x1fe10a80c680ef 0xa3c054825f0031 0xc4c03c409381da 0x2bc01388c0812b)))))) (q (q (q (q (q (w 0x26e237859b044e 0x854256808d12fd 0x2bc45b408d85b6 0x276113859b175e) (w 0x27e16181071339 0xcac04e8395156d 0x285c2de409b8136 0x15e41438938813b)) (q (w 0x2862cc822116a2 0x1f0414988ad112d 0xbac0b940a391de 0xa8c31b80e28157) (w 0x2be237840b02a2 0x150201dcafd0075 0x6440bc8a810716 0x1260de842b0092))) (q (q (w 0x2904170830101a9 0x2ec4908b2b06e6 0x27dc0cb8a1f0f82 0x11f402440b18b32) (w 0x15140194049815a 0x8a019c03702a6 0x27dc47781670a86 0x2ee012803c8047)) (q (w 0xcc02fc05500be 0x2a041ca80968067 0x68c04980df05fa 0x19c436d81890c9e) (w 0xc1409480270b7e 0x2bc1058181010e 0x3840a882a301c6 0x26c00c840b08de)))) (q (q (q (w 0x3440580a6810f 0x19342cb80250032 0x23bc00c400d861e 0x133c115801f0a86) (w 0xc3c36c800d0026 0x54c007803d02ce 0x27c0fb8026801b 0x2674070812900b6)) (q (w 0x124237840b014a 0x244404e84950022 0x7e2a28597009e 0x13439c80311619) (w 0x16c07084510252 0x11bc20580a5010e 0x165c4fb80190426 0x3c00f84bb0a8a))) (q (q (w 0x960a98033001a 0x26431a80ab12fd 0x191402e826b0116 0x1b3428a85170646) (w 0x127c4cd802b0dca 0x134c26a80250022 0x54c0278545003e 0x27dc00c82130066)) (q (w 0x27200fc00f001a 0x231c0244025899e 0xc00580250022 0x1b6c36c865d104e) (w 0x100c26785450456 0x27dc00c801f0026 0x340198153009e 0x3fc0de4003807a))))) (q (q (q (q (w 0xe02f8002801b 0x51c1c08171024d 0x13fc20c84c30636 0xfcc233888b095e) (w 0x1c02b401f8936 0x2e2012c003002a 0x12dc00d814f0896 0xe2c0448339135e)) (q (w 0x11cc4b2829d00c2 0x4b200dc40b0b22 0x3442b080e902ba 0x10c18584ff00f6) (w 0xdc1f9849b0016 0x1c00d402785b6 0x59c0378083004e 0x193c322800f00fe))) (q (q (w 0x241436886a30d9a 0xc00a804f006e 0x76200dc0250032 0x102c2c883bf06ea) (w 0xf2012c003002a 0x164423980610112 0xcec48740278816 0x2d5c30685dd0a4e)) (q (w 0x130c01f803d0a86 0x2c046893f0976 0x1ab42c88029004e 0x241436886a30d9e) (w 0x157c00380370936 0x5401281670036 0x6e0278003001e 0x13fc26181090471)))) (q (q (q (w 0xfcc44584af003e 0x10041fe85ed00ee 0x6c00880cb0936 0x1b4433f86450d46) (w 0xdc03f89050d9a 0x3c014834d009e 0xcdc510401b8006 0x6c003808e803f)) (q (w 0x7c01e40038006 0x402b85750037 0x2ec000401f8006 0x8c01e40258006) (w 0x3c0a980250026 0x8e0018001006e 0x7e011801f0029 0x40a880b10079))) (q (q (w 0x8e012801f0006 0x150c06c80731785 0x8c01e88ef143e 0x40a980250026) (w 0x3ac00d40238006 0xc000801f0046 0x2cac12b89d48007 0x360c4800d01ba)) (q (w 0x6e01e85b900e9 0x150c33087ff0b7d 0x6243228529012a 0x640348081145a) (w 0x13c2cb801b00ca 0x16e40018021001e 0x3c18788be8037 0x1200fc0030042))))))) (q (q (q (q (q (w 0x2a4051801300e6 0x16643e088ad04f2 0x7c0b38227032e 0x16e402a88ef0a86) (w 0x1e44af8662800b 0x640348a2d0c8a 0xc010800f009e 0x1401e401f8b72)) (q (w 0x248200dc01b003e 0x14a00fc1970072 0x8402780370196 0xc3c34f86630006) (w 0x8e008800f02ce 0x2c1428c8afb00d9 0xb400f892103ba 0x2841108197149a))) (q (q (w 0xf200fc0570b22 0x44341800b149a 0x1c02b8013003e 0x3c0048167042a) (w 0x6c0a980030042 0x1c402c8014800f 0x1c00c803d0112 0x59c0018021001e)) (q (w 0x2600d81530b22 0x7401a811b0185 0x29402c82891482 0x1c001880f08de) (w 0x6c0a985910112 0x2384006800a802b 0x4c02581f515ba 0x54c2c88009002a)))) (q (q (q (w 0x6401e864d0036 0x84007830f000e 0x12a004c1670006 0x2c12e80230076) (w 0x86c04881e302b2 0x4424f84b90f8e 0x81401e80890012 0xc3c183864d0cc6)) (q (w 0xc010800f02ce 0x6400d81530b22 0xe245524009800e 0x4c205847312ca) (w 0x1a8c32388950016 0x231425c86d10106 0x84007849b07e6 0x16ac00380190006))) (q (q (w 0x3600d81530012 0x1ac4e98b2106fd 0x16440018067015a 0x3c00380190426) (w 0x6c0a980090b56 0x3601e800d006e 0x1d145b0860903d1 0x54c00485ab00ce)) (q (w 0x5c00680110036 0x2da00ac0370006 0x54009804b016a 0x64109804f006e) (w 0x197433f800f000e 0x278436886a30d9a 0xc033800d0022 0x21401d803c802b))))) (q (q (q (q (w 0x244005800909be 0x6c0a9849f0972 0xc00380190042 0x540068011001e) (w 0x5240e581728013 0xd8c13a862d0c66 0x1b4c2ff80770052 0x13c425c808b0122)) (q (w 0x193c00980b3002a 0x56c01089e10d9a 0x13c004804b016e 0x34008849f0cea) (w 0x64109800300ce 0x1b344a2800f000e 0x84c004804b13c2 0x19c00780070032))) (q (q (w 0x13c00680110006 0x1f40028152800f 0x401082830016 0x3c0018007007a) (w 0x84141800b149a 0x3c003803d0002 0x77c02040018006 0xd40238a9300a2)) (q (w 0x53458283c70712 0x40c389b5100a 0xe00089b5005e 0x2002c1830001) (w 0x26d40004007900a 0x261bb838c8003 0x116422e80450025 0xff424f88b50012)))) (q (w 0x441be83c700c6 0xc0008007000a 0x7a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h36 h45 h52 h53 h56 h60 h62 h64 h100 h113 h114 h115 h117 h120 h122
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u109 := (R u45 Z2276 45)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u116 := (R u52 Z2647 52)
  have u20 := (R u56 (R u52 (R u36 Z2666 36) 52) 56)
  have u54 := (R u62 (R u56 (R u53 Z2755 53) 56) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477613 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 Z1167 56),(R u57 Z2074 57),Z3341⟩,⟨Z417,Z1381,Z2268,Z3712⟩,⟨(R u6 Z647 6),(R Z1532 u126 126),Z2462,(R Z3934 u60 60)⟩,⟨(R u114 Z884 114),(R u36 Z1695 36),Z2999,Z4053⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z1249 121),Z2143,Z3433⟩,⟨Z466,Z1417,(R u62 (R u45 Z2337 45) 62),Z3760⟩,⟨(R u7 Z701 7),Z1550,(R (R u114 (R Z2592 u113 113) 114) u122 122),(R Z3974 u60 60)⟩,⟨Z979,(R u36 Z1801 36),(R (R Z3099 u116 116) u122 122),Z4089⟩⟩,⟨⟨(R u70 Z277 70),Z1295,Z2195,Z3563⟩,⟨Z512,Z1462,(R u45 Z2385 45),Z3861⟩,⟨Z751,Z1573,(R (R (R Z2803 u117 117) u120 120) u126 126),Z3994⟩,⟨(R (R Z1053 u69 69) u117 117),(R u70 Z1946 70),(R (R Z3234 u61 61) u64 64),(R (R Z1053 u69 69) u117 117)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1346,(R u36 Z2228 36),Z3614⟩,⟨Z556,Z1492,Z2415,Z3886⟩,⟨Z814,Z1628,(R u57 Z2921 57),Z4024⟩,⟨(R u7 Z1116 7),(R u71 Z2000 71),Z3297,(R u7 Z1116 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1194,(R u57 (R u45 Z2083 45) 57),Z3382⟩,⟨Z428,Z1404,(R u45 Z2287 45),Z3718⟩,⟨(R u70 Z667 70),Z1536,Z2477,Z3943⟩,⟨Z898,(R u114 Z1727 114),(R u121 Z3026 121),Z4063⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z1257 121),Z2161,Z3458⟩,⟨Z474,Z1421,Z2342,Z3801⟩,⟨(R u71 Z717 71),Z1559,(R (R u115 (R Z2642 u113 113) 115) u116 116),Z3980⟩,⟨(R Z1001 u116 116),Z1852,(R (R Z3104 u116 116) u122 122),(R Z4099 u60 60)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1312,Z2211,Z3570⟩,⟨Z521,Z1478,Z2390,Z3874⟩,⟨Z761,Z1579,(R u56 (R u53 Z2810 53) 56),Z4000⟩,⟨(R u6 Z1069 6),(R u70 Z1951 70),Z3240,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1356,Z2236,Z3619⟩,⟨Z574,(R u62 Z1497 62),Z2427,Z3903⟩,⟨(R u65 Z830 65),Z1636,(R u57 Z2928 57),(R Z4033 u20 20)⟩,⟨(R u7 Z1130 7),(R u36 Z2016 36),(R (R Z3316 u120 120) u126 126),(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨Z35,Z1216,(R u121 Z2104 121),Z3388⟩,⟨Z437,Z1408,(R (R u45 Z2299 45) u61 61),Z3724⟩,⟨(R u70 Z676 70),Z1540,Z2486,Z3949⟩,⟨(R u115 Z928 115),(R u36 Z1748 36),(R u121 (R u115 Z3036 115) 121),Z4069⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1269,(R Z2168 u122 122),Z3483⟩,⟨Z490,Z1426,(R u62 Z2348 62),Z3829⟩,⟨(R u71 Z729 71),Z1564,(R u53 Z2712 53),Z3984⟩,⟨Z1005,(R u53 (R u45 Z1869 45) 53),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R Z4120 u60 60)⟩⟩,⟨⟨(R u71 Z308 71),(R Z1320 u122 122),Z2219,Z3578⟩,⟨Z528,Z1482,(R u45 Z2395 45),Z3878⟩,⟨Z784,(R Z1609 u64 64),(R u115 Z2850 115),Z4014⟩,⟨(R u70 Z1089 70),(R u7 Z1973 7),Z3251,(R u70 Z1089 70)⟩⟩,⟨⟨(R u1 Z373 1),Z1370,Z2252,Z3653⟩,⟨Z578,Z1508,Z2435,Z3909⟩,⟨Z850,Z1661,(R u121 Z2938 121),(R Z4038 u20 20)⟩,⟨(R u71 Z1146 71),(R u56 Z2025 56),Z3320,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z1229 57),Z2138,Z3422⟩,⟨Z454,Z1412,(R u45 Z2331 45),Z3754⟩,⟨(R u7 Z691 7),Z1545,(R u114 Z2586 114),Z3959⟩,⟨(R u115 Z937 115),(R u115 Z1786 115),(R u121 (R u115 Z3040 115) 121),Z4079⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1291,Z2191,Z3500⟩,⟨Z504,(R Z1452 u61 61),(R (R Z2380 u109 109) u126 126),Z3835⟩,⟨Z739,Z1569,(R (R (R u53 Z2721 53) u54 54) u61 61),Z3988⟩,⟨(R u53 Z1022 53),(R Z1926 u54 54),Z3211,Z4131⟩⟩,⟨⟨(R u71 Z313 71),Z1329,Z2223,Z3596⟩,⟨Z551,Z1487,Z2401,Z3882⟩,⟨(R u1 Z798 1),Z1617,(R u57 Z2916 57),Z4018⟩,⟨(R u70 Z1099 70),Z1979,Z3261,(R u70 Z1099 70)⟩⟩,⟨⟨(R u65 Z402 65),Z1374,Z2259,Z3686⟩,⟨(R u45 Z596 45),Z1513,(R Z2458 u64 64),Z3919⟩,⟨(R u114 Z875 114),(R u65 Z1681 65),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z4048⟩,⟨(R u71 Z1153 71),Z2064,Z3331,(R u71 Z1153 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 Z1172 56),(R u57 (R u45 Z2076 45) 57),Z3372⟩,⟨Z421,Z1387,(R Z2271 u100 100),Z3713⟩,⟨(R u6 Z648 6),(R Z1533 u126 126),Z2464,Z3937⟩,⟨(R u114 Z886 114),Z1698,(R u57 Z3011 57),Z4055⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1251 121),Z2145,Z3434⟩,⟨Z468,Z1418,(R u62 (R u45 Z2339 45) 62),Z3762⟩,⟨(R u7 Z704 7),Z1552,(R u115 Z2638 115),Z3977⟩,⟨Z998,(R u52 (R u36 Z1807 36) 52),(R (R Z3100 u116 116) u122 122),Z4091⟩⟩,⟨⟨(R u70 Z278 70),Z1303,Z2198,Z3564⟩,⟨Z513,Z1475,(R u45 Z2386 45),Z3866⟩,⟨Z755,Z1575,Z2806,Z3995⟩,⟨(R (R Z1054 u69 69) u117 117),(R u70 Z1947 70),(R (R Z3235 u61 61) u64 64),(R (R Z1054 u69 69) u117 117)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1347,Z2230,Z3615⟩,⟨Z559,Z1493,Z2416,Z3896⟩,⟨(R u65 Z821 65),Z1629,(R u57 Z2922 57),(R Z4029 u60 60)⟩,⟨(R u7 Z1122 7),(R u71 Z2002 71),Z3300,(R u7 Z1122 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1200,(R u121 Z2093 121),Z3384⟩,⟨Z431,Z1405,(R u45 Z2289 45),Z3719⟩,⟨(R u70 Z670 70),Z1537,Z2483,(R Z3945 u20 20)⟩,⟨(R (R Z921 u20 20) u51 51),(R u114 Z1736 114),(R u121 (R u115 Z3027 115) 121),Z4064⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1258 121),(R Z2164 u122 122),Z3469⟩,⟨Z478,Z1422,(R u62 Z2343 62),Z3805⟩,⟨(R u71 Z723 71),Z1561,(R (R u115 (R Z2644 u113 113) 115) u116 116),(R Z3981 u20 20)⟩,⟨(R Z1002 u116 116),(R u45 Z1857 45),(R u121 Z3144 121),Z4101⟩⟩,⟨⟨(R u71 Z301 71),(R Z1317 u122 122),Z2214,Z3572⟩,⟨Z522,Z1479,Z2392,Z3875⟩,⟨Z771,Z1584,(R u56 Z2814 56),(R Z4009 u60 60)⟩,⟨(R u6 Z1074 6),Z1958,Z3241,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1362,(R u36 Z2238 36),Z3620⟩,⟨Z575,(R u62 Z1499 62),(R Z2430 u109 109),(R Z3905 u20 20)⟩,⟨(R u65 Z832 65),Z1637,(R (R u57 Z2929 57) u61 61),(R Z4034 u20 20)⟩,⟨(R u71 Z1139 71),(R u56 (R u36 Z2017 36) 56),Z3317,(R u71 Z1139 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z1220 57),(R u121 Z2106 121),Z3408⟩,⟨Z440,Z1409,(R (R u45 Z2301 45) u61 61),Z3733⟩,⟨(R u70 Z677 70),Z1541,Z2487,Z3951⟩,⟨Z929,(R u36 Z1751 36),(R u121 Z3037 121),(R Z4074 u60 60)⟩⟩,⟨⟨Z188,Z1281,(R Z2169 u122 122),Z3488⟩,⟨Z493,Z1428,Z2366,Z3830⟩,⟨(R u71 Z730 71),Z1565,(R u53 Z2713 53),Z3985⟩,⟨Z1006,Z1879,(R (R u62 (R Z3181 u61 61) 62) u64 64),Z4122⟩⟩,⟨⟨(R u71 Z310 71),(R Z1321 u122 122),Z2220,Z3579⟩,⟨Z533,Z1483,(R u45 Z2396 45),Z3879⟩,⟨Z787,(R Z1610 u64 64),(R (R Z2856 u117 117) u120 120),(R Z4015 u20 20)⟩,⟨(R u70 Z1091 70),(R u7 Z1974 7),Z3258,(R u70 Z1091 70)⟩⟩,⟨⟨Z391,Z1371,Z2253,Z3654⟩,⟨Z579,Z1509,Z2439,Z3911⟩,⟨(R (R Z868 u20 20) u50 50),(R u65 Z1670 65),(R u121 Z2940 121),(R Z4040 u20 20)⟩,⟨(R u71 Z1148 71),(R u56 (R u36 Z2028 36) 56),Z3321,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z1234 57),Z2139,Z3425⟩,⟨Z457,Z1414,(R u62 (R u45 Z2332 45) 62),Z3756⟩,⟨(R u7 Z694 7),Z1546,(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z3960⟩,⟨(R u115 Z939 115),(R u115 Z1789 115),(R u121 Z3041 121),Z4080⟩⟩,⟨⟨(R u70 Z271 70),Z1292,Z2192,Z3501⟩,⟨Z506,(R Z1453 u61 61),Z2382,Z3837⟩,⟨Z745,Z1570,(R (R (R u53 Z2722 53) u54 54) u61 61),Z3989⟩,⟨Z1032,(R u70 Z1938 70),Z3231,(R Z4144 u60 60)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1343,Z2224,Z3602⟩,⟨Z552,(R u62 Z1488 62),Z2407,Z3883⟩,⟨(R u1 Z802 1),Z1620,(R u57 Z2917 57),Z4019⟩,⟨(R u70 Z1100 70),(R u71 Z1994 71),Z3262,(R u70 Z1100 70)⟩⟩,⟨⟨(R u65 Z405 65),Z1375,Z2261,Z3707⟩,⟨(R u45 Z599 45),Z1518,(R Z2459 u64 64),Z3920⟩,⟨(R u114 Z878 114),(R Z1687 u113 113),(R u62 (R u57 Z2952 57) 62),Z4049⟩,⟨(R u71 Z1155 71),(R u57 Z2067 57),Z3333,(R u71 Z1155 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u56 Z1178 56),(R u57 Z2078 57),Z3373⟩,⟨Z424,Z1402,(R u45 Z2278 45),Z3715⟩,⟨Z656,Z1534,Z2465,Z3938⟩,⟨(R u114 Z889 114),(R u36 Z1704 36),(R u57 Z3012 57),(R Z4060 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z1252 121),Z2156,Z3437⟩,⟨Z469,Z1419,Z2340,Z3763⟩,⟨(R u7 Z706 7),Z1553,(R u115 Z2639 115),Z3978⟩,⟨(R Z999 u116 116),(R u52 (R u36 Z1811 36) 52),(R Z3101 u122 122),Z4092⟩⟩,⟨⟨(R u70 Z279 70),Z1306,Z2201,Z3566⟩,⟨Z516,Z1476,Z2388,Z3868⟩,⟨Z758,Z1576,(R u56 (R u53 Z2808 53) 56),Z3996⟩,⟨Z1057,(R u70 Z1949 70),(R Z3236 u64 64),Z1057⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1348,(R u36 Z2232 36),Z3616⟩,⟨Z562,(R u62 Z1494 62),Z2418,Z3900⟩,⟨(R u65 Z824 65),Z1634,(R u57 Z2926 57),Z4031⟩,⟨(R u7 Z1127 7),(R u71 Z2003 71),Z3309,(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1212 u120 120),(R u121 Z2098 121),Z3385⟩,⟨Z433,Z1406,(R u45 Z2291 45),Z3721⟩,⟨(R u70 Z673 70),Z1538,Z2484,Z3947⟩,⟨Z925,(R Z1741 u100 100),(R u121 Z3028 121),Z4066⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1260 121),(R Z2166 u122 122),Z3470⟩,⟨Z481,Z1423,(R u62 Z2345 62),Z3806⟩,⟨(R u71 Z726 71),Z1562,(R (R u115 Z2645 115) u116 116),(R Z3982 u20 20)⟩,⟨(R Z1003 u116 116),(R u53 (R u45 Z1860 45) 53),(R (R (R Z3155 u109 109) u117 117) u126 126),Z4113⟩⟩,⟨⟨(R u71 Z302 71),(R Z1318 u122 122),Z2217,Z3574⟩,⟨Z526,Z1480,(R u45 Z2393 45),Z3876⟩,⟨Z775,Z1587,(R u56 Z2815 56),(R Z4010 u60 60)⟩,⟨(R Z1079 u54 54),(R u7 Z1967 7),Z3245,(R Z1079 u54 54)⟩⟩,⟨⟨Z368,Z1365,(R u36 Z2241 36),Z3627⟩,⟨Z576,(R u62 Z1500 62),(R Z2432 u109 109),Z3907⟩,⟨(R Z840 u113 113),Z1638,(R u121 Z2935 121),(R Z4035 u20 20)⟩,⟨(R u71 Z1142 71),(R u56 Z2019 56),Z3318,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z1223 57),(R Z2112 u109 109),Z3413⟩,⟨Z443,Z1410,Z2329,Z3735⟩,⟨(R u70 Z679 70),Z1543,(R u57 (R u53 Z2505 53) 57),Z3953⟩,⟨(R u115 Z931 115),Z1783,(R u121 Z3038 121),Z4076⟩⟩,⟨⟨(R Z189 u100 100),Z1283,Z2170,Z3489⟩,⟨Z495,(R Z1450 u61 61),Z2368,Z3831⟩,⟨(R u71 Z732 71),Z1566,(R u53 Z2716 53),Z3986⟩,⟨(R u53 Z1013 53),(R (R Z1901 u69 69) u117 117),(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64),Z4124⟩⟩,⟨⟨(R u71 Z311 71),Z1322,Z2221,Z3589⟩,⟨Z537,Z1484,(R u45 Z2398 45),Z3880⟩,⟨Z792,(R Z1613 u64 64),(R (R u56 (R Z2883 u54 54) 56) u64 64),Z4016⟩,⟨(R u70 Z1093 70),(R u7 Z1976 7),Z3259,(R u70 Z1093 70)⟩⟩,⟨⟨(R u65 Z396 65),Z1372,Z2255,Z3656⟩,⟨Z580,Z1510,Z2442,Z3913⟩,⟨Z872,(R u65 Z1673 65),(R u121 Z2941 121),(R (R Z4045 u20 20) u60 60)⟩,⟨(R u71 Z1150 71),Z2039,Z3323,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z1235 57),Z2140,Z3427⟩,⟨Z460,Z1415,(R u45 Z2333 45),Z3758⟩,⟨(R u7 Z695 7),Z1547,(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z3963⟩,⟨(R u115 Z942 115),(R Z1794 u100 100),Z3088,Z4082⟩⟩,⟨⟨(R u70 Z272 70),Z1293,Z2193,Z3505⟩,⟨Z507,(R Z1454 u61 61),(R u45 Z2383 45),Z3840⟩,⟨Z746,Z1571,(R (R (R u53 Z2724 53) u54 54) u61 61),Z3990⟩,⟨Z1035,(R u70 Z1941 70),(R (R Z3232 u61 61) u64 64),Z4146⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1344,(R u36 Z2225 36),Z3610⟩,⟨Z553,(R u62 Z1490 62),Z2413,Z3884⟩,⟨(R u1 Z806 1),Z1622,(R u57 Z2918 57),Z4021⟩,⟨(R u70 Z1102 70),(R u71 Z1997 71),Z3263,(R u70 Z1102 70)⟩⟩,⟨⟨(R u65 Z408 65),Z1376,Z2262,Z3708⟩,⟨Z618,Z1519,(R Z2460 u64 64),Z3923⟩,⟨(R u114 Z880 114),Z1693,(R u62 (R u57 Z2953 57) 62),Z4050⟩,⟨(R u71 Z1156 71),(R u57 (R u45 Z2070 45) 57),Z3337,(R u71 Z1156 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1191,(R u57 (R u45 Z2081 45) 57),Z3376⟩,⟨Z425,Z1403,(R u45 Z2280 45),Z3716⟩,⟨(R u70 Z664 70),Z1535,Z2471,Z3942⟩,⟨Z892,Z1724,(R u57 Z3015 57),Z4062⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1255 121),Z2158,Z3439⟩,⟨Z472,Z1420,(R u62 Z2341 62),Z3764⟩,⟨(R u71 Z714 71),Z1555,(R (R u115 (R Z2641 u113 113) 115) u116 116),Z3979⟩,⟨(R Z1000 u116 116),(R u36 Z1821 36),(R (R Z3102 u116 116) u122 122),Z4094⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1309,Z2207,Z3569⟩,⟨Z519,Z1477,Z2389,Z3873⟩,⟨Z760,Z1578,(R u56 (R u53 Z2809 53) 56),Z3999⟩,⟨(R u6 Z1063 6),(R u70 Z1950 70),Z3239,(R u6 Z1063 6)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1353,(R u36 Z2234 36),Z3618⟩,⟨Z568,(R u62 Z1496 62),Z2425,Z3902⟩,⟨(R u65 Z826 65),Z1635,(R u57 Z2927 57),(R Z4032 u20 20)⟩,⟨(R u7 Z1129 7),(R u71 Z2004 71),(R (R Z3314 u120 120) u126 126),(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1213 u120 120),(R u121 Z2100 121),Z3386⟩,⟨Z434,Z1407,(R (R u45 Z2297 45) u61 61),Z3722⟩,⟨(R u70 Z674 70),Z1539,Z2485,Z3948⟩,⟨Z926,Z1746,(R u121 Z3029 121),Z4067⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z1261 121),(R Z2167 u122 122),Z3472⟩,⟨Z484,Z1424,(R u62 Z2346 62),Z3823⟩,⟨(R u71 Z727 71),Z1563,(R u115 (R Z2646 u113 113) 115),Z3983⟩,⟨Z1004,(R u53 (R u45 Z1866 45) 53),(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),Z4115⟩⟩,⟨⟨(R u71 Z303 71),(R Z1319 u122 122),Z2218,Z3575⟩,⟨Z527,Z1481,(R u45 Z2394 45),Z3877⟩,⟨Z777,Z1601,(R u115 Z2849 115),Z4013⟩,⟨(R u70 Z1086 70),(R u7 Z1968 7),Z3246,(R u70 Z1086 70)⟩⟩,⟨⟨(R u1 Z370 1),Z1369,Z2250,Z3652⟩,⟨Z577,Z1502,(R Z2434 u109 109),Z3908⟩,⟨Z845,Z1639,(R u121 Z2937 121),(R Z4037 u20 20)⟩,⟨(R u71 Z1144 71),(R u36 Z2022 36),Z3319,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z1226 57),Z2117,Z3415⟩,⟨Z451,Z1411,(R u45 Z2330 45),Z3739⟩,⟨(R u7 Z688 7),Z1544,(R u57 (R u53 Z2506 53) 57),Z3957⟩,⟨(R u115 Z933 115),(R u115 Z1784 115),(R u121 (R u115 Z3039 115) 121),Z4077⟩⟩,⟨⟨(R Z190 u100 100),Z1290,Z2188,Z3498⟩,⟨Z496,(R Z1451 u61 61),(R (R Z2379 u109 109) u126 126),Z3833⟩,⟨Z735,Z1567,(R u53 Z2719 53),Z3987⟩,⟨(R u53 Z1019 53),(R (R (R Z1902 u69 69) u109 109) u117 117),(R u62 (R (R Z3183 u54 54) u61 61) 62),(R Z4129 u60 60)⟩⟩,⟨⟨(R u71 Z312 71),Z1328,Z2222,Z3591⟩,⟨Z550,(R u62 Z1485 62),Z2399,Z3881⟩,⟨(R u1 Z795 1),Z1614,(R u57 Z2914 57),Z4017⟩,⟨(R u70 Z1095 70),(R u7 Z1978 7),Z3260,(R u70 Z1095 70)⟩⟩,⟨⟨(R u65 Z399 65),Z1373,Z2256,Z3675⟩,⟨(R u45 Z590 45),Z1512,(R Z2456 u64 64),Z3917⟩,⟨Z873,(R u65 Z1675 65),(R u121 Z2944 121),(R Z4047 u20 20)⟩,⟨(R u71 Z1152 71),(R (R Z2060 u100 100) u120 120),Z3325,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z1246 121),Z2141,Z3432⟩,⟨Z463,Z1416,(R u62 (R u45 Z2335 45) 62),Z3759⟩,⟨(R u7 Z700 7),Z1549,(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),(R Z3973 u60 60)⟩,⟨Z945,(R u36 Z1800 36),Z3097,(R Z4087 u60 60)⟩⟩,⟨⟨(R u70 Z273 70),Z1294,Z2194,Z3531⟩,⟨Z510,Z1458,(R u45 Z2384 45),Z3854⟩,⟨Z749,Z1572,(R (R (R u53 Z2725 53) u54 54) u61 61),Z3993⟩,⟨Z1041,(R u70 Z1944 70),(R (R Z3233 u61 61) u64 64),(R Z4166 u60 60)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1345,Z2227,Z3611⟩,⟨Z555,(R u62 Z1491 62),Z2414,Z3885⟩,⟨(R u1 Z811 1),Z1626,(R u57 Z2920 57),Z4022⟩,⟨(R u70 Z1103 70),(R u71 Z1999 71),Z3296,(R u70 Z1103 70)⟩⟩,⟨⟨(R u65 Z412 65),Z1378,Z2265,Z3710⟩,⟨(R (R Z628 u69 69) u109 109),(R Z1531 u126 126),(R Z2461 u64 64),(R Z3933 u60 60)⟩,⟨Z882,(R u36 Z1694 36),(R u57 Z2956 57),Z4052⟩,⟨Z1163,(R u57 Z2072 57),Z3339,Z1163⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
