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
private def s2478443 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 127007486173379) (lf 16712130791) (lf 139650057355316)) (node (lf 810733704834072708) (lf 6376103963) (lf 3162371) (lf 810733704834072708)) (node (lf 7046832165) (lf 1876069) (lf 3375433) (lf 7046832165)) (node (lf 4094074909) (lf 130307430383788) (lf 3391869) (lf 4094074909))) (node (node (lf 1237127) (lf 15906513101) (lf 25502416988) (lf 131956831289446)) (node (lf 14832345243) (lf 123160135041180) (lf 3260685) (lf 14832345243)) (node (lf 15906349229) (lf 57731273482311) (lf 3318163) (lf 15906349229)) (node (lf 4362592287) (lf 140203907735759) (lf 12080685108) (lf 4362592287))) (node (node (lf 918828892453732484) (lf 8781650092566125297862) (lf 9445881521099734106302) (lf 918828892453732484)) (node (lf 6509830173) (lf 1843297) (lf 3211553) (lf 6509830173)) (node (lf 132504104607917) (lf 7047274597) (lf 3457383) (lf 132504104607917)) (node (lf 11806492703664705601568) (lf 132507192074449) (lf 15301640199) (lf 11806492703664705601568))) (node (node (lf 270353) (lf 14832836757) (lf 8658034753) (lf 270353)) (node (lf 6778363941) (lf 8302034753247350751392) (lf 3359031) (lf 6778363941)) (node (lf 2539582) (lf 991337) (lf 3391859) (lf 2539582)) (node (lf 6644392003) (lf 2023635) (lf 15301640209) (lf 6644392003)))) (node (node (node (lf 1204359) (lf 180326886850628) (lf 206716776947816) (lf 131954281152576)) (node (lf 2293792) (lf 190221686226970) (lf 3227907) (lf 2293792)) (node (lf 162734700625956) (lf 128108474425541) (lf 3440975) (lf 162734700625956)) (node (lf 4362575925) (lf 7584211023) (lf 3506557) (lf 4362575925))) (node (node (lf 368657) (lf 1695823) (lf 25502122044) (lf 139654083887216)) (node (lf 14832607389) (lf 6510338127) (lf 3244303) (lf 14832607389)) (node (lf 11879702695) (lf 13208337187768711561254) (lf 3473761) (lf 11879702695)) (node (lf 516127) (lf 1144045712428351662) (lf 15436128358) (lf 516127))) (node (node (lf 9961593105864873607174) (lf 7583965261) (lf 9408965512754617893054) (lf 9961593105864873607174)) (node (lf 123708011454623) (lf 12987084341976450596896) (lf 3408169) (lf 123708011454623)) (node (lf 1482805) (lf 8121032807) (lf 3391851) (lf 1482805)) (node (lf 141300197744829) (lf 9445818464107210014896) (lf 16107044871) (lf 141300197744829))) (node (node (lf 1450129) (lf 1098997070428668052) (lf 70926621089889) (lf 1450129)) (node (lf 125906229502117) (lf 9445746396616225063072) (lf 3506487) (lf 125906229502117)) (node (lf 12886417588) (lf 136905372803301) (lf 3539315) (lf 12886417588)) (node (lf 1613893) (lf 2056371) (lf 16107044881) (lf 1613893)))) (node (node (node (lf 1597603) (lf 647243) (lf 141303956283609) (lf 126458870415456)) (node (lf 253979) (lf 794717) (lf 3449251) (lf 253979)) (node (lf 11544125602) (lf 130307497435301) (lf 3408215) (lf 11544125602)) (node (lf 106115557138605) (lf 69826572574767) (lf 3408255) (lf 106115557138605))) (node (node (lf 1417361) (lf 7449862223) (lf 1720445434923434046) (lf 1417361)) (node (lf 6375858207) (lf 1040479) (lf 3490067) (lf 6375858207)) (node (lf 16040583343) (lf 8781695141208057757862) (lf 3391845) (lf 16040583343)) (node (lf 8523341855) (lf 13577380161132323209264) (lf 1187847) (lf 8523341855))) (node (node (lf 1302663) (lf 132506252353741) (lf 8658083937) (lf 1302663)) (node (lf 6644080675) (lf 141302345490653) (lf 3440943) (lf 6644080675)) (node (lf 169328347742228) (lf 7584161893) (lf 3375473) (lf 169328347742228)) (node (lf 106115557171377) (lf 9445818463007429755056) (lf 17046683655) (lf 106115557171377))) (node (node (lf 7748434236364146507923) (lf 22952001606) (lf 141304358969537) (lf 7748434236364146507923)) (node (lf 3154436131) (lf 843875) (lf 3440955) (lf 3154436131)) (node (lf 4228210715) (lf 6644391979) (lf 3424633) (lf 4228210715)) (node (lf 15369543875) (lf 9224480056518695862450) (lf 17046683665) (lf 15369543875)))) (node (node (node (lf 1613957) (lf 6241787981) (lf 9445854497302812360888) (lf 126459138850916)) (node (lf 2214830101) (lf 6510321741) (lf 3383707) (lf 2214830101)) (node (lf 4094042157) (lf 9003056068993060733092) (lf 3539287) (lf 4094042157)) (node (lf 1564735) (lf 8523735087) (lf 1089543) (lf 1564735))) (node (node (lf 1679493) (lf 16040730831) (lf 140204578693311) (lf 1679493)) (node (lf 1318945) (lf 140202833862863) (lf 3490073) (lf 1318945)) (node (lf 7583703085) (lf 1908841) (lf 3539301) (lf 7583703085)) (node (lf 139650795946142) (lf 13577380161131920359472) (lf 12885426183) (lf 139650795946142))) (node (node (lf 1695903) (lf 1728659) (lf 70927023808577) (lf 1695903)) (node (lf 1351717) (lf 123710025113761) (lf 3424565) (lf 1351717)) (node (lf 9002857885867424759956) (lf 860261) (lf 3482023) (lf 9002857885867424759956)) (node (lf 9445602264933595480224) (lf 2007267) (lf 12885426193) (lf 9445602264933595480224))) (node (node (lf 3557007381) (lf 22952001606) (lf 141303956250849) (lf 3557007381)) (node (lf 6912598055) (lf 15369789635) (lf 3473729) (lf 6912598055)) (node (lf 1548349) (lf 199018181902378) (lf 3539321) (lf 1548349)) (node (lf 581699) (lf 2007269) (lf 125356405981236) (lf 581699))))) (node (node (node (node (lf 1204357) (lf 113263053914246) (lf 17114783975) (lf 123158187999296)) (node (lf 10134634630) (lf 6375956507) (lf 3187075) (lf 10134634630)) (node (lf 162730942447652) (lf 1603338648727339076) (lf 3408201) (lf 162730942447652)) (node (lf 499765) (lf 1957999) (lf 3416479) (lf 499765))) (node (node (lf 1368199) (lf 14832738501) (lf 25502416956) (lf 136354877866086)) (node (lf 10805813397) (lf 1826911) (lf 3293453) (lf 10805813397)) (node (lf 3154468903) (lf 57731273252903) (lf 3375457) (lf 3154468903)) (node (lf 8523358271) (lf 140203907735727) (lf 12885991488) (lf 8523358271))) (node (node (lf 253969) (lf 6510223439) (lf 9445881521099733975230) (lf 253969)) (node (lf 6510092321) (lf 53332689952801) (lf 3277089) (lf 6510092321)) (node (lf 864788446912544912) (lf 66528037642343) (lf 3506535) (lf 864788446912544912)) (node (lf 11806492703664571285536) (lf 132507057856721) (lf 15301927012) (lf 11806492703664571285536))) (node (node (lf 401425) (lf 14564237461) (lf 8657969249) (lf 401425)) (node (lf 6778429477) (lf 9445746397716005191840) (lf 3408183) (lf 6778429477)) (node (lf 2539558) (lf 132506789404901) (lf 3424627) (lf 2539558)) (node (lf 13356277955) (lf 2023603) (lf 15302008932) (lf 13356277955)))) (node (node (node (lf 1335431) (lf 180326886932550) (lf 25233981561) (lf 136352327729216)) (node (lf 18790744084) (lf 190221820444698) (lf 3260675) (lf 18790744084)) (node (lf 368683) (lf 130307497681093) (lf 3211601) (lf 368683)) (node (lf 4362575917) (lf 7584210991) (lf 3539325) (lf 4362575917))) (node (node (lf 630801) (lf 5436465223) (lf 2089087) (lf 139654620758136)) (node (lf 8117414157133615939732) (lf 8523620447) (lf 3260687) (lf 8117414157133615939732)) (node (lf 16040468655) (lf 13208364209916567142438) (lf 3490145) (lf 16040468655)) (node (lf 1040447) (lf 1974385) (lf 16107217008) (lf 1040447))) (node (node (lf 1302673) (lf 7584096337) (lf 2105473) (lf 1302673)) (node (lf 123708011454621) (lf 12987084341976316379168) (lf 3424553) (lf 123708011454621)) (node (lf 1387141674136010772) (lf 8121032807) (lf 3441003) (lf 1387141674136010772)) (node (lf 106115691389105) (lf 8892402629997261095088) (lf 16107233392) (lf 106115691389105))) (node (node (lf 1712273) (lf 1098999269451923604) (lf 70926084087873) (lf 1712273)) (node (lf 810742502000967812) (lf 1859683) (lf 3522871) (lf 810742502000967812)) (node (lf 16644513972) (lf 131957033582820) (lf 3252619) (lf 16644513972)) (node (lf 6778560579) (lf 1859795) (lf 16107315312) (lf 6778560579)))) (node (node (node (lf 873787397950718084) (lf 614467) (lf 141303956185305) (lf 131956428636256)) (node (lf 221203) (lf 6510321693) (lf 3482023) (lf 221203)) (node (lf 3288703019) (lf 9003074085041039229124) (lf 3424599) (lf 3288703019)) (node (lf 106115557138589) (lf 8523735143) (lf 3441023) (lf 106115557138589))) (node (node (lf 1679505) (lf 100949364644900102929465414) (lf 1720445434923302974) (lf 1679505)) (node (lf 12819112095) (lf 778271) (lf 3375385) (lf 12819112095)) (node (lf 8781505959783715651750) (lf 9076843046387410583718) (lf 3424613) (lf 8781505959783715651750)) (node (lf 140200686117039) (lf 13577312605488242360368) (lf 1105937) (lf 140200686117039))) (node (node (lf 1433735) (lf 1008921229322190992) (lf 8658083905) (lf 1433735)) (node (lf 2886000675) (lf 123710025212065) (lf 3211569) (lf 2886000675)) (node (lf 103916265447573) (lf 7584161893) (lf 3408241) (lf 103916265447573)) (node (lf 141300197728441) (lf 3031138) (lf 17046757502) (lf 141300197728441))) (node (node (lf 1220629) (lf 2801758) (lf 141304358904033) (lf 1220629)) (node (lf 319523) (lf 811075) (lf 3375425) (lf 319523)) (node (lf 172627486801962) (lf 199018987405386) (lf 3449251) (lf 172627486801962)) (node (lf 15369609413) (lf 16712114405) (lf 17046839422) (lf 15369609413)))) (node (node (node (lf 1105927) (lf 13758980293) (lf 9445854497302812229816) (lf 131956697071716)) (node (lf 6241361941) (lf 6510321693) (lf 3178765) (lf 6241361941)) (node (lf 15906250925) (lf 9003074083391570215076) (lf 3359067) (lf 15906250925)) (node (lf 532543) (lf 140203907735783) (lf 1106053) (lf 532543))) (node (node (lf 1417373) (lf 14966972615) (lf 140204310257855) (lf 1417373)) (node (lf 4362346527) (lf 140202833862815) (lf 3522841) (lf 4362346527)) (node (lf 7583834161) (lf 62129454243941) (lf 3359079) (lf 7583834161)) (node (lf 1581121) (lf 132507192107241) (lf 12886007872) (lf 1581121))) (node (node (lf 1695919) (lf 14564352197) (lf 70927023611969) (lf 1695919)) (node (lf 3557072931) (lf 123709890961617) (lf 3473717) (lf 3557072931)) (node (lf 9002839869819446395028) (lf 8121098345) (lf 3506545) (lf 9002839869819446395028)) (node (lf 9445602264933327044768) (lf 2007219) (lf 12886089792) (lf 9445602264933327044768))) (node (node (lf 10537312403) (lf 16711950553) (lf 141303956250817) (lf 10537312403)) (node (lf 127005338427555) (lf 15369789603) (lf 3522881) (lf 127005338427555)) (node (lf 4362575925) (lf 132507057823949) (lf 3187075) (lf 4362575925)) (node (lf 647239) (lf 16443547829) (lf 126455917625396) (lf 647239))))) (node (node (node (node (lf 1335429) (lf 5436399685) (lf 2039929) (lf 125357211287616)) (node (lf 10604437638) (lf 190221820592202) (lf 3195139) (lf 10604437638)) (node (lf 162734700544036) (lf 1603338648727339044) (lf 3424585) (lf 162734700544036)) (node (lf 499757) (lf 7584211047) (lf 3441021) (lf 499757))) (node (node (lf 1630343) (lf 15906480325) (lf 208915799965756) (lf 139653412798566)) (node (lf 14832378013) (lf 794719) (lf 3162383) (lf 14832378013)) (node (lf 4228243495) (lf 13208364209916567371846) (lf 3408225) (lf 4228243495)) (node (lf 69823350956063) (lf 140203773452495) (lf 15033475168) (lf 69823350956063))) (node (node (lf 385041) (lf 7583965263) (lf 9445881521099197104318) (lf 385041)) (node (lf 87046201075363972919820304) (lf 12987084341976450695248) (lf 3309861) (lf 87046201075363972919820304)) (node (lf 12148170915) (lf 7584161895) (lf 3539303) (lf 12148170915)) (node (lf 106115691421881) (lf 132507057660081) (lf 15435874311) (lf 106115691421881))) (node (node (lf 663569) (lf 1098999269854691524) (lf 8657969217) (lf 663569)) (node (lf 10773348927599370608674) (lf 9445746397716005126304) (lf 3424567) (lf 10773348927599370608674)) (node (lf 20804255782) (lf 136904835916005) (lf 3473779) (lf 20804255782)) (node (lf 13624713411) (lf 2056419) (lf 15435874321) (lf 13624713411)))) (node (node (node (lf 1597575) (lf 180326886932548) (lf 25233924200) (lf 139650862661696)) (node (lf 1946378259) (lf 1810525) (lf 3350935) (lf 1946378259)) (node (lf 385067) (lf 130307766132933) (lf 3342673) (lf 385067)) (node (lf 4362575901) (lf 69826572574823) (lf 3359103) (lf 4362575901))) (node (node (lf 1207006484530167824) (lf 6375989319) (lf 69826438225983) (lf 1207006484530167824)) (node (lf 1302559) (lf 69825498701855) (lf 3326223) (lf 1302559)) (node (lf 12819226791) (lf 9076870068535266394310) (lf 3514795) (lf 12819226791)) (node (lf 8523341871) (lf 70926083956785) (lf 16644087928) (lf 8523341871))) (node (node (lf 1433745) (lf 101553901350691461298487312) (lf 8658083961) (lf 1433745)) (node (lf 864779649745649808) (lf 123710025212121) (lf 3457321) (lf 864779649745649808)) (node (lf 169328817643556) (lf 860263) (lf 3457387) (lf 169328817643556)) (node (lf 106115691389089) (lf 9445818464107209818288) (lf 16643981319) (lf 106115691389089))) (node (node (lf 1812111379) (lf 1098999269854576788) (lf 141304358969585) (lf 1812111379)) (node (lf 1026915284114751620) (lf 6913040483) (lf 3359035) (lf 1026915284114751620)) (node (lf 16644571321) (lf 136355549880548) (lf 3375481) (lf 16644571321)) (node (lf 6778626117) (lf 1859763) (lf 16643981329) (lf 6778626117)))) (node (node (node (lf 1220741) (lf 13691871426) (lf 136904835801273) (lf 136354475212896)) (node (lf 87421711769747) (lf 761933) (lf 3514795) (lf 87421711769747)) (node (lf 3020251173) (lf 9003074085041039229092) (lf 3473751) (lf 3020251173)) (node (lf 105565801250972) (lf 7449927727) (lf 3473791) (lf 105565801250972))) (node (node (lf 1286277) (lf 14027448519) (lf 141304358756543) (lf 1286277)) (node (lf 14966841503) (lf 8523604047) (lf 3408153) (lf 14966841503)) (node (lf 1450033) (lf 9076870068535266164902) (lf 3457381) (lf 1450033)) (node (lf 140200686117023) (lf 13577380161132323012656) (lf 12080021511) (lf 140200686117023))) (node (node (lf 1695879) (lf 1080978823360118928) (lf 70927023808625) (lf 1695879)) (node (lf 6644097059) (lf 123710025179345) (lf 3375413) (lf 6644097059)) (node (lf 6936804533563976614036) (lf 8121032805) (lf 3441009) (lf 6936804533563976614036)) (node (lf 7121298999747529801888) (lf 2023669) (lf 12080021521) (lf 7121298999747529801888))) (node (node (lf 1946329107) (lf 2801734) (lf 141304358904001) (lf 1946329107)) (node (lf 385063) (lf 811043) (lf 3408193) (lf 385063)) (node (lf 172627486801946) (lf 199018987405354) (lf 3473785) (lf 172627486801946)) (node (lf 1026932878448541828) (lf 2040053) (lf 105565196386356) (lf 1026932878448541828)))) (node (node (node (lf 319495) (lf 14027432133) (lf 2081019) (lf 136354743648356)) (node (lf 6241624093) (lf 15101305037) (lf 3195149) (lf 6241624093)) (node (lf 12684992677) (lf 9003074085041038983332) (lf 3391835) (lf 12684992677)) (node (lf 8523358271) (lf 132507192058063) (lf 1089553) (lf 8523358271))) (node (node (lf 1679517) (lf 16040714439) (lf 140203773386943) (lf 1679517)) (node (lf 6509830175) (lf 123160269275294) (lf 3490077) (lf 6509830175)) (node (lf 91882494649641645491191824) (lf 66527500755045) (lf 3408231) (lf 91882494649641645491191824)) (node (lf 35738356162593) (lf 141303419363565) (lf 15033171975) (lf 35738356162593))) (node (node (lf 927837191354318982) (lf 14832836805) (lf 8658034801) (lf 927837191354318982)) (node (lf 6778298403) (lf 141302345474265) (lf 3506485) (lf 6778298403)) (node (lf 9002857884217955877012) (lf 8121098345) (lf 3539313) (lf 9002857884217955877012)) (node (lf 9445602263833815416992) (lf 2056439) (lf 15033171985) (lf 9445602263833815416992))) (node (node (lf 12147925139) (lf 16644833497) (lf 141303956119745) (lf 12147925139)) (node (lf 95668720124038) (lf 15504007363) (lf 3547567) (lf 95668720124038)) (node (lf 532541) (lf 132507057823917) (lf 3219847) (lf 532541)) (node (lf 843847) (lf 2007221) (lf 131953475846196) (lf 843847))))) (node (node (node (node (lf 1597573) (lf 7047094341) (lf 206716776947816) (lf 126456722931776)) (node (lf 2293780) (lf 190221820592154) (lf 3219847) (lf 2293780)) (node (lf 162734700625958) (lf 1603336999258325028) (lf 3457353) (lf 162734700625958)) (node (lf 499741) (lf 8523751535) (lf 3473789) (lf 499741))) (node (node (lf 237585) (lf 15906611405) (lf 208915799965756) (lf 136355548954736)) (node (lf 12684861589) (lf 8523620447) (lf 3211535) (lf 12684861589)) (node (lf 91277957943850287122169894) (lf 13208364209916567371814) (lf 3440993) (lf 91277957943850287122169894)) (node (lf 516143) (lf 140203773452463) (lf 15301910628) (lf 516143))) (node (node (lf 647185) (lf 6510223437) (lf 9445881518900173848766) (lf 647185)) (node (lf 123705863954589) (lf 12987084341976450695200) (lf 3375401) (lf 123705863954589)) (node (lf 12148170899) (lf 7584161895) (lf 3359083) (lf 12148170899)) (node (lf 106115691421857) (lf 9445818464107210014928) (lf 15436144742) (lf 106115691421857))) (node (node (lf 1319057) (lf 1098999269854691476) (lf 8657838145) (lf 1319057)) (node (lf 125906229436579) (lf 9445746397715736690848) (lf 3473719) (lf 125906229436579)) (node (lf 136902151184565) (lf 136905372803303) (lf 3506547) (lf 136902151184565)) (node (lf 15235326147) (lf 2056403) (lf 15436226662) (lf 15235326147)))) (node (node (node (lf 1597587) (lf 630859) (lf 206716776947816) (lf 125359358771296)) (node (lf 237595) (lf 6510321741) (lf 3416479) (lf 237595)) (node (lf 352291) (lf 128108474179749) (lf 3359063) (lf 352291)) (node (lf 4094074909) (lf 69826572574799) (lf 3383707) (lf 4094074909))) (node (node (lf 1286289) (lf 7449731143) (lf 1720445434923434078) (lf 1286289)) (node (lf 4228128799) (lf 778319) (lf 3358995) (lf 4228128799)) (node (lf 16040452263) (lf 9076870068535266394278) (lf 3375461) (lf 16040452263)) (node (lf 8523341855) (lf 13577380161132323209296) (lf 17046741118) (lf 8523341855))) (node (node (lf 1695889) (lf 132506252353743) (lf 8658083953) (lf 1695889)) (node (lf 2617548835) (lf 123710025212113) (lf 3522857) (lf 2617548835)) (node (lf 169328817643540) (lf 66528037642341) (lf 3285391) (lf 169328817643540)) (node (lf 141300197744825) (lf 9445818464106941382832) (lf 16644104312) (lf 141300197744825))) (node (node (lf 150634837999635) (lf 22952001606) (lf 141304358969569) (lf 150634837999635)) (node (lf 1368103) (lf 827491) (lf 3391803) (lf 1368103)) (node (lf 4228358187) (lf 7449894987) (lf 3408249) (lf 4228358187)) (node (lf 1459221259950268482) (lf 1728691) (lf 16644186232) (lf 1459221259950268482)))) (node (node (node (lf 1351813) (lf 5436448837) (lf 9445854497302812360920) (lf 139653010145376)) (node (lf 10470252690) (lf 761885) (lf 3547567) (lf 10470252690)) (node (lf 3288703013) (lf 8707908163813707907236) (lf 3490135) (lf 3288703013)) (node (lf 103915929829532) (lf 8523735119) (lf 3506559) (lf 103915929829532))) (node (node (lf 1417349) (lf 14966989007) (lf 140204578824415) (lf 1417349)) (node (lf 8191210140627843104918) (lf 8523603999) (lf 3424537) (lf 8191210140627843104918)) (node (lf 7583703087) (lf 9076870067985174806694) (lf 3506533) (lf 7583703087)) (node (lf 105565935485086) (lf 111225898279995991730552880) (lf 12080701492) (lf 105565935485086))) (node (node (lf 1433759) (lf 1728707) (lf 70927023808609) (lf 1433759)) (node (lf 11208532131) (lf 123710025179297) (lf 3391797) (lf 11208532131)) (node (lf 9002857885867424759972) (lf 8121032805) (lf 3457393) (lf 9002857885867424759972)) (node (lf 9445602264933595545760) (lf 2056437) (lf 12080783412) (lf 9445602264933595545760))) (node (node (lf 3556941843) (lf 22952001606) (lf 141304358772929) (lf 3556941843)) (node (lf 843815) (lf 15504023779) (lf 3440961) (lf 843815)) (node (lf 172627352436762) (lf 199018987208746) (lf 3506553) (lf 172627352436762)) (node (lf 1630279) (lf 16712114357) (lf 123157382692916) (lf 1630279)))) (node (node (node (lf 581639) (lf 14832771277) (lf 8657805373) (lf 139653278580836)) (node (lf 85837127663781805736280084) (lf 15101304989) (lf 3244301) (lf 85837127663781805736280084)) (node (lf 15906218149) (lf 1892455) (lf 3440987) (lf 15906218149)) (node (lf 4362592303) (lf 132507192058031) (lf 1187973) (lf 4362592303))) (node (node (lf 1679533) (lf 16040845519) (lf 9445881521099734106334) (lf 1679533)) (node (lf 4362346525) (lf 139652943691934) (lf 3178785) (lf 4362346525)) (node (lf 132504104607919) (lf 7047274597) (lf 3424615) (lf 132504104607919)) (node (lf 11806492703664705601584) (lf 132507192107217) (lf 15033491552) (lf 11806492703664705601584))) (node (node (lf 1187857) (lf 16443482329) (lf 8658034785) (lf 1187857)) (node (lf 3557138469) (lf 9445746397716005191888) (lf 3522869) (lf 3557138469)) (node (lf 20804255782) (lf 925801) (lf 3359091) (lf 20804255782)) (node (lf 4765294659) (lf 2023651) (lf 15033573472) (lf 4765294659))) (node (node (lf 12147990677) (lf 6376104011) (lf 141303419248833) (lf 12147990677)) (node (lf 3288653861) (lf 15504007331) (lf 3227973) (lf 3288653861)) (node (lf 4094074925) (lf 131957301805228) (lf 3375485) (lf 4094074925)) (node (lf 6912860231) (lf 17114800375) (lf 136351522422836) (lf 6912860231))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1612316c34f0811 0x18c6210862f8922 0x129a319c4a70091 0x18d602484850afa) (w 0x10c231bc1890845 0x163c27046398356 0x120231ec56d0c77 0x15ec24d463f8af6)) (q (w 0x1906000802d0902 0x1272240c4810001 0x129c243c02d090e 0x129e07b815e893b) (w 0x2321c4930a69 0x15642a046358c6a 0x15ba323c4e70c8b 0x1842324c5310b06))) (q (q (w 0x11b421f464b870a 0x4c402e464d87fe 0x151e2c785468c9f 0x193a328c2ef06e5) (w 0xdf4020464f847a 0x194e18c8315044a 0x195624884e502c1 0x5740c981910081)) (q (w 0xc12131c1f304c6 0x163c29d465785da 0x196e0c1814c8cb3 0x9ba32ec479082d) (w 0x10620ffc2af03fe 0x164a32fc16708f6 0x105a330c5130ae6 0x1264276466386ca)))) (q (q (q (w 0x141c2ac857489db 0x15c42b985548ccb 0xc9432c856c8ccf 0x19ae2c7858c8cd3) (w 0x125c26f466d8ada 0x19be1c1832e89bf 0x14f2338c2a70865 0x59c20c4673891e)) (q (w 0x19de23e84168ceb 0x15bc33cc5830b01 0x19f61cd84408cf7 0xf4c26a858f0abd) (w 0x133624984cc8cff 0x10c2340c17d0849 0x102a341c4330462 0x12442b8468588c2))) (q (q (w 0x13842c784f28d0f 0x1a2632c852289e7 0x15dc25cc52d0971 0x131a346c08b0d17) (w 0x160c29844c78c76 0x135e2c184d68d1f 0x1a461fb81670835 0x172349c367082d)) (q (w 0xe9421f4695825a 0x1a6611e83ce8d2f 0xca234dc68f0991 0x136234ec1fd05da) (w 0x15cc265462f8c5e 0x133e24b84ce8997 0x140234fc37b0081 0x5d2350c53b0b1e))))) (q (q (q (q (w 0x123425646a38306 0x7f4192448d8092 0x1a961788343095b 0x412353c58f0a1d) (w 0x15cc28946a981ee 0x1986330826e8d57 0xaac356c1a30865 0x126429d83288d5f)) (q (w 0x1ace335857e8d63 0x156428346b58842 0x192632484068a0f 0xcb235bc13f0371) (w 0x157c1e946b98736 0x15fc35ec4990d77 0x1b0617b83188d7f 0xd64361c5a90b4e))) (q (q (w 0xce400b8019069a 0x1b1e1ac861a8d8b 0xf42364c3590c3d 0xc4019806b0702) (w 0x1b361cd85e68d97 0x1b1a367c39f079d 0x3ec19746c786be 0x87418946d1873e)) (q (w 0x83c32046d38442 0xa1404780930426 0x1b56085810f050e 0x17aa36bc1830851) (w 0x1a42f186cb069e 0x7f413746d98672 0x120624184808db7 0x15b424c850f04e5)))) (q (q (q (w 0x1b76151840d0907 0x1ac03386df85ca 0xfe436c425f84be 0xfd42f7425f84be) (w 0xbbc1e9425f84be 0x1b841fc85e28dc3 0x101c2b684990abe 0x97c20885ef0896)) (q (w 0x17bc1aa85e28abf 0xfe42af825f0822 0x1046318857084bf 0x17bc2afc355081d) (w 0x15c61fc85e307ea 0x1604318c2910841 0x1b962b786e3891e 0xfd42f7845f0ae2))) (q (q (w 0xb212fc25f0bbe 0xe6c1e6449b8936 0x1b9e0bd814c8ae3 0xc41cd83810795) (w 0x1ba603580690066 0xe2424ec49d0091 0x12162be84848dd7 0x1b2a2bec5610dc1)) (q (w 0xbbc18146e1882a 0x13842c784b28ddb 0x10f41e646ef8112 0x17cc2f582e503b6) (w 0x113422e85df0bb6 0x108c225845f08c2 0x19c01980310702 0x1bc6180806b00d2)))))) (q (q (q (q (q (w 0x1bce0f581f90411 0x103237ac1ed0605 0xcf420346f786ae 0x123c2b786f68df3) (w 0x92c1dc46f78afa 0x92c1d746fb88d6 0x1bfe0cc81608dfb 0x1c0612584630771)) (q (w 0x19c20986ff03b5 0x1bdc2f784e300d2 0x6e2209c57d091e 0x12c20c81db07fe) (w 0x6e60348067009a 0x17aa381c3870df9 0x17cc381870588f6 0x112c23e84710bbe))) (q (q (w 0x17bc2a984130372 0x97c2be848f0dee 0xd4c38281b88827 0x17bc12f84130672) (w 0x38c2eb41b98dee 0x1bdc2f781b902ce 0x97e0cd81608373 0x176c2be848f09c6)) (q (w 0xa4421441b98372 0x15f6155842e8827 0x1ba41c1844b0be6 0x17ac2f383cb07a2) (w 0xc1419c8351067e 0x1264248858d0a66 0x177c209857f0b0a 0xcc018838104f6)))) (q (q (q (w 0xbbc180806b00d2 0x125c27d46e98372 0x13ee0bc86e8892f 0x1614378828d0851) (w 0xd5c18285330922 0x1ba60bc82ef02a6 0x124c29a83570609 0x1ba42eb814b09b6)) (q (w 0x5e403981b905de 0x101a0a5c4fb0bde 0x192418244938ade 0x103226dc2ef06ae) (w 0x14c424784fb8ade 0x136c22586d9060a 0x77226dc30105de 0x118c2ed85eb0dc2))) (q (q (w 0x1a4033844b08ce 0x14d625685e68a63 0x1244324c5850c61 0x177c18286d98a66) (w 0x1b8617781b904f6 0x14bc1648207060d 0x10bc2c684990a46 0x30c0dc82ef0556)) (q (w 0x11ec1c185f30bb6 0xd442f583cb08da 0x9ec2ef806b00d2 0xd442f542078672) (w 0x1b8419c820707a2 0x17bc13d85df0a62 0xc40a5838109b6 0xc0403580690066))))) (q (q (q (q (w 0x1af4297414b8372 0x6e41778305040f 0x136e23185de860f 0x1aba183c359060d) (w 0xe1c217453188b6 0x1b8623186308d5f 0xec2374c27b0bbd 0x1a9c2b646f18276)) (q (w 0x14442c185608e07 0x145c29684e88e0b 0x1bec24a855a8e0f 0x1bee2b9853e8ab7) (w 0x164c272c57309c9 0x1582385c15f0e13 0x3dc1e983270ce6 0x1c3612582c48ce7))) (q (q (w 0x195a387c367079d 0x132c293465781c6 0x156e2ad852a8e23 0x1c4e1c282f10649) (w 0x178a38ac6790a49 0xd9c1b485e70cae 0x154238bc4170672 0xebc38cc58d0b1e)) (q (w 0x18b6208862c8e37 0xafe027804b057d 0x314000863f097d 0x1e405781e101aa) (w 0xf4c0b1816100ee 0x13a40438089050a 0x1254259851d0ac2 0x144428b8499091e)))) (q (q (q (w 0x16c402f82730a1e 0x3560dd86910bae 0x786247856107a5 0xbb424ac3290a7a) (w 0x179c2f180f703fa 0x11942f5836706d2 0xce422580d50bb6 0x105c151828d0582)) (q (w 0x12c15e844b07ea 0x9ec15e40d5809e 0xffc027804b01aa 0xbc42f340d5857e) (w 0x15b420645618736 0xce428784990c7f 0x1a42b083cf04e6 0xd84206471d80d6))) (q (q (w 0x1aea390c56d0e3f 0x1c8435dc4990e3a 0x17bc38ec45d0bd6 0xafc151844b01aa) (w 0xa8c35d857e81ab 0xbc0cb81d88d77 0x1c8603480670062 0x14cc1fa84150e2d)) (q (w 0x161435d84910bde 0x65c0c181dd0852 0x1c8421e843b079e 0x19c018802f0bae) (w 0x58220ac06b00d2 0x12640cc849189c2 0x5e42b681d90e2f 0x17bc35d84250816))))))) (q (q (q (q (q (q (w 0x1aee034806702ce 0x1a72390c339080d 0xda42f385e301ee 0x15bc39085ef06ce) (w 0x160424c848f0a76 0xf3c19c84270afe 0x76c0ee843d02f2 0x1a403384150d76)) (q (w 0xda41c0441580d6 0xcc01883cf079a 0x108221ec06b00d2 0xc9c29d84990afe) (w 0x1a24194453b8672 0x30c0fe834d058e 0x14ec20b827b0bbe 0x148a29dc3f501ee))) (q (q (w 0x14ec2f346898d4e 0x10f41c1839b0ac2 0x15bc342443d87fe 0x14ee2108581091e) (w 0x1a1624785810841 0x1a761e784110e41 0xa8c21e853b0bdd 0xafc06a84150bb6)) (q (w 0xb4415e4415851a 0xb46027804b082a 0x102a20ac28d0d01 0x1604247843d8ade) (w 0x1aee0c184248a77 0x19c0ea843503b9 0xa8c139443580d2 0x143e2b684990a1e)))) (q (q (q (w 0x65a390c0d50816 0xbc0ed81d902ce 0x11c403480670062 0x1c8e15f87210bde) (w 0x15fc248c4990921 0x5e40b384348933 0x126435d84250bae 0x35414687230332)) (q (w 0x10d615f87210bde 0x9cc390c689058d 0x66c0df47238186 0x160424784f50e4b) (w 0x17ac0be813b084a 0x35421a85db05a2 0x14b429540d5851a 0xbc01982a085a3))) (q (q (w 0xf3c1a486cc886b 0x10d416e871c891f 0x1b36241840a8a57 0xd8c189452b8a56) (w 0x17cc22686cc8e3b 0xf74223452b8a56 0x19ec2034445888a 0xd6c33dc421088f)) (q (w 0x7f433484068e4f 0xe6c2b085e70692 0x1c9c2f546698706 0x1cae0fe82748e53) (w 0x1a439486690d39 0x158429a466980d6 0x1bfc22283830736 0x15642c7854109c2))))) (q (q (q (q (w 0x138620685750ada 0x1384247c339091d 0xa34334845d0bd6 0xb7406a806b00d2) (w 0x14ac15885f3086a 0x12a6254804885bb 0xc12248c4910ad9 0x1c1c0b044e185de)) (q (w 0x14d6330842e8a57 0x10d416e827b0bdd 0x10d60ce843085bb 0x10922a0c5590aad) (w 0xa3439446698312 0x19c15082e70896 0xcc01780d500d6 0x112c356469d85ba))) (q (q (w 0x1a7423f85db0562 0x1ac16e806705ce 0xbc01982a101aa 0x15cc28982728d3b) (w 0xac434e85138b26 0x176c22584148d3b 0xb9c34e85ef08fa 0x19c01780330542)) (q (w 0x105606a806b05ba 0x15fc2c7858d0d5d 0x17bc23c85eb082a 0xb9c22582b10d3a) (w 0x19c01780330542 0x105606a806b05ba 0x176c1ad84470d01 0x11cc23b85ef0bd6)))) (q (q (q (w 0xa3420a85f308de 0xcc15082e70896 0x1ac16e8067005e 0xd9419742dd81aa) (w 0x111e2008692882b 0x1452256c3390959 0x163613783250c8a 0x13aa349c6450649)) (q (w 0x15cc28244eb89fa 0x1ab624c86688d3b 0x1652357c4710835 0x15cc25b46938d26) (w 0x14ce2b98532896f 0x17aa394c13b0771 0x64135472d8736 0x1c14137472f802a))) (q (q (w 0x15ec252473187a6 0x15ee34d8104894b 0x1c161e9870504e5 0x1cce00a801904d1) (w 0x57a34ac0230d29 0x119c33447358336 0x1ce611082528e6f 0xeba39dc0190631)) (q (w 0x1cf61258385068a 0x14fc2b985930861 0xd4c378453f8656 0xdf61be869e8e7f) (w 0x108c34fc6790aa5 0xf6418e47418762 0x16042114317862e 0x1acc211431d8b06)))))) (q (q (q (q (q (w 0x13fe2b584fe8b03 0x82a242c4850001 0x9da282c5730a0a 0x14a23a1c1630e0e) (w 0x15f22abc5570ab2 0x1c6e227824b0e36 0x1d161e48221079d 0x128e01685210945)) (q (w 0x53a04dc09b029d 0x10ca0c7c079031e 0x7ba0d8c1b1055a 0x77e105820d03be) (w 0x15ba252c4a50091 0x160c2a44521863a 0x13662b984d88a93 0x15323a3c5210815))) (q (q (w 0x19b4205454d8ab2 0x19b638c84308ab3 0x3aa38cc0c30381 0x5c07640eb802e) (w 0x7d600c81f481db 0x20a07ec02301f9 0x8404240838042 0x216012864e8043)) (q (w 0x50a066c0670199 0x54040414380d2 0x95603582548103 0x80a129c06b04a5) (w 0x1ac39c4203804a 0x936032824c8c9f 0x4f2062c0610189 0xbfc368413d80c6)))) (q (q (q (w 0x195e1a086568da3 0x1b2a352c3850d49 0x118c39e46cb80d2 0x1cf622e862c8e73) (w 0x2131c01904c5 0x122c00044898912 0x122e250802c8003 0x122016c49f0059)) (q (w 0x12bc03740498956 0x1be258806e893f 0x49a04fc4bd013d 0x1424119412789a2) (w 0x12862b283d28467 0xf4a255c56307a5 0x15a41e944af8ace 0x12c6296851687a7))) (q (q (w 0x27a037c52d00dd 0x13f425d409f8a5a 0x12f62c7851a8977 0x13ba24fc58f093d) (w 0x160c28e44d18b06 0x12ae2b984aa89df 0x2244c56b0911 0x153c24540018a9e)) (q (w 0x1262a780488917 0x4a02ac0550025 0x8c009401b8036 0x9601280128047) (w 0x4a028c0510025 0x16cc009405380a6 0x14262e1801289fb 0x4a28bc5c70025))))) (q (q (q (q (w 0x174c009451b8b6e 0x14b62e780128a3b 0x4a2a7c5bf0025 0x172c00945638b76) (w 0x26004805c8027 0x172005c00b00b9 0x166c02e400d801a 0x6e2cc801a80bb)) (q (w 0x17227ec59d09f9 0x169c284405d8b3e 0x145e2d485168a13 0x147228dc5a10a35) (w 0x16b4296451d8b5e 0x153e2d2854e8a5b 0x4a2b1c5a30ac5 0x11442be40138b56))) (q (q (w 0x159e23286368acb 0x98a2b4c45d0e4d 0x13cc0df426387fa 0x15ae0cd80f702be) (w 0x3b22b9c1f504c9 0x3b60ad8159023a 0xcda08ec0e30cb5 0x108a2bec0250046)) (q (w 0x160e0c1811d0c5e 0x17da2c7c2910a9d 0x166e21181830522 0x167e0a3825907e1) (w 0x183a2cdc59b0841 0x1c1c0b145b38522 0x16ee0a283f08b6f 0x1cea2dfc1ab0865)))) (q (q (q (w 0x52c2f145c3802e 0x171e1c283728297 0xe401a82a10e5d 0x3ee07d83368b97) (w 0x5622e7c2910c2d 0x174e1fe807f0326 0x18de0cd817d037d 0x1c9e15882a50c2d)) (q (w 0x82a39dc2a50c1d 0x24c32047498496 0x1d361b384188e97 0x1d3e0d781ad0939) (w 0xcb23a8c137076d 0x1d4e17b83650802 0x10ba3aac23d0405 0x6ac0b047578b22))) (q (q (w 0x16360fe858c8eb3 0x5ca3adc6890e19 0x1b56278851f0daa 0xd941b4824b0c41) (w 0x5fc06f814c8ebb 0x94e369825282ff 0xc64189811f01d5 0x1b4e05c81d881d7)) (q (w 0xa3e14782470589 0x12723afc2f303c1 0x18e23b0c5e50b8a 0xd8c18a4763870e) (w 0x24011476585ee 0x4041da4767801a 0xe1c3044101875e 0x1dae1c3861a8ed3)))))))) (q (q (q (q (q (q (q (w 0x18323b6c0630211 0xe1c309476f8336 0x1dce1c385fc8ee3 0x1902117c22f04dd) (w 0x5340bf877581b6 0x162416882c68eef 0x1dee005852c8ef3 0x14ec3bec1830845)) (q (w 0x2c415486328eff 0x1aec35984328f03 0x10ca359c291054e 0x166c2bf866b0e4e) (w 0x1c9c13947838356 0x173c35d85850d56 0x2c28d47838f06 0x1e162eb8009001a))) (q (q (w 0x108a38cc17d0e31 0xa9c2df4787830a 0x166a3c5c5f70f13 0x18043c585910cf2) (w 0x60404d459b8f06 0x60600f87488137 0x18723a4c08f050d 0xa4c3a4478385de)) (q (w 0x1e2e05e849c8e93 0x1e360c7817f090d 0xec23c7c7150589 0x18bc0a747918272) (w 0x18be31786ba8f27 0x9ba2c0c5810865 0xbcc244479583f2 0x79410d81f48f2f)))) (q (q (q (w 0x86e09c83b883cb 0xa3c164829b0f15 0x1e66125878b8e1a 0xa6e14d81870849) (w 0xa6c24d82990841 0x5f42c0479b8f0e 0xd74204419d833a 0x1e7e17881e08f3b)) (q (w 0xb9a3d0c01f04e9 0xba23d1c06700d6 0x1e8c033806b01aa 0x6b41c8843081ab) (w 0x1e8e07184e0835b 0x1e8a331c4010cc5 0x78c0fa47a586a6 0x16060d585808f4f))) (q (q (w 0x12f414247a98306 0xa5c3a747ab8afe 0x14843ce47ad852a 0xac43d447af8306) (w 0x22425d85188f53 0x1ece18e84f48f63 0x10ba3dac1410799 0x7cc38e47b7856a)) (q (w 0x1ee603b814e8e3b 0x58a3ddc1f904e9 0x18ca092c161024a 0x153a3dec22d0162) (w 0x153e2ef800b0012 0x12923dfc2070605 0x1f060b081250342 0x1f0e0c680bf0385))))) (q (q (q (q (w 0xbbc103c2070f45 0x9b61fa826c8f8b 0x1f1e1d786670811 0x18ec3e4c0f702c5) (w 0x1f3631d81628f97 0xf4a3e7c51104e9 0x6f40b243d389d6 0x12ec27581070112)) (q (w 0x9d428a8519099a 0x6f607b81fd069a 0xe02350c6a10415 0x1cba3e8c03d0076) (w 0xa823e9c3ef07b6 0xa863e980350072 0xce41b287c50b4d 0x1c4e0fe87128fa7))) (q (q (w 0x1cca3eac4b104e9 0xfbc1ed87d784f6 0x1c9609d87248fb3 0x3f2150c7d90541) (w 0x1a423ecc333073e 0xbc438247db88fa 0x14ae29582728fbb 0x1723efc28d0e5d)) (q (w 0x110c1d183a10576 0x1f861f483e30882 0xce42e183570b4d 0xa8429683db07da) (w 0x1f8e00380050006 0xa8429684110815 0xa3400380050006 0xa84205852c8fcb)))) (q (q (q (w 0x1f9e00380050006 0xa84296844d0fc9 0x1cbc00380050006 0x14aa397c3ef07b6) (w 0x10fc22082a30332 0x172a3f2c3e907c6 0xe8402e81b50fc2 0x1cbc2d787e50746)) (q (w 0x18fa397c3ef07b6 0x169c19e863f8d7a 0x14b41ed83ed0b86 0x1c00280030542) (w 0xe6c28b83bb05e2 0xeee0038003000a 0xa842e1c4610a59 0x168c00380050006))) (q (q (w 0x7842b747e18e5e 0xcf43f087e58812 0xbc41dd831b0b4e 0x6400b839b0a2e) (w 0xa8429683db07da 0xeee00380050006 0xe0c2b6866b0869 0x14b41dd85af08b2)) (q (w 0x1c00280030542 0x11643f3872f0b46 0xa8429683bb0b5e 0x168c00380050006) (w 0x68c0b043bb8e5e 0x11643f3856d0c76 0x1cbc2d182a10a5a 0x10d60038003000a)))))) (q (q (q (q (q (w 0x11840af863d0fcd 0xc641b1851701ee 0xf6c1f68019002e 0x1400182a10a5a) (w 0x66439785a3000e 0xfa421a85af0882 0x7821ddc3bb07c6 0x169c2b7843585de)) (q (w 0x11843f343bb8776 0xc150852d0776 0x1cbc2d18007000a 0xfbc1ed87de8777) (w 0xeec225841087b7 0xeec22587e707b6 0x1f8c1ed867a8777 0x14b41dd801308ba))) (q (q (w 0x1c00280030542 0xeee152870c8543 0xf6e1c282f10ce5 0xc28b80130676) (w 0x104600380050b4e 0x116602e83a1074a 0xf6a31ec16702b5 0x6400b83170672)) (q (w 0x145c01b803906fe 0x1c00280030026 0xe841d28459062f 0xe9c208445980ba) (w 0xe9c18b84590746 0x2da18bc4590746 0xc5c0da80c90106 0xd40018097086e)))) (q (q (q (w 0x5400b863c8107 0x20c2e540978542 0x1f12041c3d707ce 0x1b042d380b786a6) (w 0x16a41cd80130fa6 0x146c00c801701ee 0x140018007012e 0x146427583f502c6)) (q (w 0x11c422182a304e6 0x102a208c1b507fe 0x12c42bb845988be 0xa8c15d82730b4a) (w 0xaa4252879a8c7b 0x15b433c86a704e6 0x11dc20585a50ade 0x49431e84430896))) (q (q (w 0x6d4056859d0b32 0x1400184110a5a 0x1692056c3d5000e 0xaec22142a988b2) (w 0x15e4154847708b3 0x6d41ea80ad09d6 0x1400184110a5a 0xc642d340ad800e)) (q (w 0x6400b8339067a 0x18f63e5856c8553 0x145c154872f881a 0xaec22183df0806) (w 0x104429681b508ee 0x2b400380050006 0x7823cdc3170106 0xa9413947cb85d6))))) (q (q (q (q (w 0x15b435385a50fa7 0xc208852d081a 0x145a3efc007000a 0xc1ef84030552) (w 0x1b0a154c007000a 0x6400b834f0686 0xd2c28b46c38672 0x1f7c36185ab0736)) (q (w 0x104429680ad0f36 0x1400183170106 0x74c0ae4083800e 0xa8400a801702b6) (w 0x74e31e840a815b 0x57405681c50889 0xa8400a801702b6 0x7240e78154862f))) (q (q (w 0xf541eb8449087e 0xa8400a8017062e 0x169c2c7873c82ab 0x11d4296801307f2) (w 0x10fc0e4c47708e2 0xc00383d507ae 0x163c35d4317800a 0x104600380050006)) (q (w 0x1b0c204856f0cf2 0x11d429680130893 0x146c225847708e2 0x14001800702aa) (w 0x14ec2084155862e 0x172a208c2c108be 0x10fa29dc2c1062e 0x14ec35dc3e107ce)))) (q (q (q (w 0x734171453b82aa 0x1cf63ea84e88d87 0xb6c120816103ee 0x6400a826b0e66) (w 0xc5c0038039042a 0x6cc0da805d0332 0x16940aa86bb088a 0x172a01cc0830a76)) (q (w 0x11c422083e70fae 0xb34399415587fe 0xe400c801504d6 0x10442d2421587ce) (w 0x20c0aa852d042a 0x85600380050006 0x16da166c4eb02c5 0x174099827301de))) (q (q (w 0x7442e582b90576 0x8542d0815b02ba 0x5400b83e70222 0xe415182a1006e) (w 0x1b72088c0050106 0x14b408884410552 0x1c041803902aa 0x146a088c003000a)) (q (w 0x11d405680130892 0x14b4088844b08ee 0x14003808302aa 0x1dfc28d40ad8006) (w 0x1c002800307fa 0xf5c0e484408223 0x1c04180ad07aa 0x442056c003000a))))))) (q (q (q (q (q (q (w 0x1b52088c5a508be 0x169c0c182ef0956 0x16b41fb83f30a36 0xa8c2ce85990222) (w 0x4460018005000e 0xbc407783370b51 0x1394255815f05d6 0x60c2ce85990daa)) (q (w 0xae42c7823b0546 0x4ce0018007000a 0x16840ad81c502b9 0xae42c781110266) (w 0x6cc0da843b00ba 0x20c01c80ad0332 0x1c0028003002e 0x129201cc2a1002a))) (q (q (w 0x57c14c849b0246 0x1e1c0b981b10d06 0x19ac31d84250536 0x15bc2b6867909a2) (w 0x57429681790816 0x140018017012e 0x16742cc8015000e 0xff422881ab0542)) (q (w 0x146a02ec0390b5e 0x1694228805d0d66 0x6ac00380050006 0x1ea202ec0390b5e) (w 0x19fa041c013089e 0x169c28b811d05da 0x14001836906ce 0x135c08e40ad800e)))) (q (q (q (w 0x5842d384e30223 0x105c1ef80eb0247 0x1423e81490032 0x4cc1f981228267) (w 0x140018083015a 0x9ec2d781ab000e 0x2b6226877e8107 0x1400180830a5a)) (q (w 0x102a041c5af000e 0x16bc22681ab0922 0xfdc04b41238072 0x20c2d081230b5a) (w 0x1cc201cc03900ba 0x1c0c13a405d85da 0xe5c25240838816 0x48e3c98422812f))) (q (q (w 0x4ce18c83df082d 0x9b20aac1690835 0x5520d8c019002a 0x1ab20e2c0390896) (w 0x9a41f081c50336 0x6400a81b1051a 0xe42d1814907ea 0x195427b41b184f6)) (q (w 0x169423380c30382 0xe42d181890362 0x18cc0fd8276838b 0x1eec06784850f02) (w 0x1aac3dc814d02c6 0x16742cc84d909ca 0x14001858e8393 0x7242c28737000e))))) (q (q (q (q (w 0x67c0c481b10b4a 0xe42d181c50342 0x6c623085a28343 0x9cc3de87bb0909) (w 0x4940b180cf04ea 0x1a9c3dc814d02c2 0x15bc2b684d70c76 0x6c42ce85990816)) (q (w 0x168c0d0852d0312 0xc00380050072 0x37e06f8774819f 0x7f407b838d0a7d) (w 0x6c623c84468343 0x3dc09d85a90b56 0xfdc0ae8179037e 0x168c1508015002e))) (q (q (w 0x71606785a10072 0x1422381fd0a2d 0x4ca0e4c0070006 0x6600c801706d2) (w 0x169c17681c90651 0x1b1422385170032 0x16ac2d281c508f2 0x7040df813b0186)) (q (w 0x16b41fb815d02f2 0x191427b85790816 0x58427384e509d6 0x1c0028003002e) (w 0xe42d182a1002a 0x170a00cc0cf0b42 0x1c002800307ee 0x33c2d080390b46)))) (q (q (q (w 0xc0ca815c8007 0xd400a80170032 0x168401c82a1006e 0xe42d1819b019e) (w 0xe40cd85a28007 0x30c23381c0800b 0x5740bc80390b46 0xfdc002865509ee)) (q (w 0x5400b80cf0b42 0x9ec2d240058542 0x222001c003000a 0x5e43a340058186) (w 0x5b2003c3fd02ba 0xff40ad80030072 0x5400b80cf0b42 0x8ac12640038542))) (q (q (w 0x5e33c84f4802b 0x10ca00cc3d70885 0x11bc20d40358562 0xf1a01bc3f504f6) (w 0xac41394039849e 0x4ce15b8432819f 0x8220b6c2a504dd 0x196a00ac20d002a)) (q (w 0x8b413941958c5e 0x28c0ec41bf84ea 0x5661f481588147 0x1020e0c22503e9) (w 0xc32940418006 0x726001837c838b 0x9210ac0030af9 0xc01140258006)))))) (q (q (q (q (q (w 0x15600180548047 0x14a028c00300a1 0xc3b340538006 0x1134230860c8007) (w 0x8b60da84428457 0x9a6135831102b9 0x2a611380a90081 0x9ba14cc4650e81)) (q (w 0x119431b429b8d4e 0xaa622a842e8543 0xcd216dc2e10bbd 0xd9c365431787be) (w 0x9ec06a433585ee 0x11442f7837d8bbe 0x582208c44b089a 0x664212c1e109c6))) (q (q (w 0x10ee2888272885f 0x10bc221879f0546 0x179c1ef83e505d6 0x10442f9844b0893) (w 0x17ac231837c8923 0xcd6248844b066a 0x17bc22e85710bd5 0x124417b8381066a)) (q (w 0xc401984110be6 0xcd6225806b00d2 0x7d20e0c1e70381 0x1cc045437d83ce) (w 0x124618482648823 0x146e32185870841 0xfac019837d04c9 0x105c24883d905ba)))) (q (q (q (w 0xb741f583df07b2 0x14b61d483ca8923 0x79c019830103e9 0xfac1ec82dd04ca) (w 0xc24185852c8a77 0x11b429d85e305ee 0x1ac034804d009e 0xf6416e82650922)) (q (w 0xa9416d449187d6 0xd141c2858d0546 0x1ac03382f70bce 0x12442f582dd05d6) (w 0xcc13281e703ea 0x79e16e83eb07b2 0x9aa16dc3010296 0x12461f583d906fa))) (q (q (w 0xc0416e803305b6 0xcc0a5849085b7 0x11b41d4414b85ba 0x13402783cb07a2) (w 0x11221e8c06b00d2 0x13402783a9077a 0x178c17b836907a2 0xd3434943a985b6)) (q (w 0x11b42f983930aca 0x1a40fe83a9079e 0xda42f382eb00d6 0x1ba416d85e305ee) (w 0x9ec0f343a983ce 0x155437d871283cf 0x179c1e8c3450e72 0x177c16d85e305ee))))) (q (q (q (q (w 0x79e1d485eb03ce 0x108a16dc51b0605 0x15bc33c830382fa 0xc2c1e543a9880e) (w 0x1a4019837d0612 0xc942f5838300d6 0xbac1a481fd0d4a 0x79c2f782f70bce)) (q (w 0x179c19a81d28613 0x52c0f385ef05ee 0x15d432283088297 0xbdc2f38349080e) (w 0x9940f385ef066a 0x9941be83eb07b2 0x52c1f583d90066 0x2f4163414b85ba))) (q (q (w 0x79e1ae86f083a7 0x572184c4550f39 0x8c4117433581ce 0x8c61b28418845f) (w 0x1ac034839b0e1d 0x1ac034848e86fb 0x11742f985eb0dbe 0x35413d85ef089a)) (q (w 0xb7403580670896 0xb9415186cd0797 0x17bc035806705ba 0xc2206ac0d504f6) (w 0x17bc23f85eb0906 0x176c23b85f308fa 0x11dc2f982b101aa 0x121a184c0d50bb6)))) (q (q (q (w 0x1b6a1f5c297052a 0x9fc1b944498562 0x5f41e5874688ab 0xafc17043098612) (w 0x19c16e806b04f6 0x17ba06ac0d508de 0x14c206ac0d50612 0x116c15fc2910d6a)) (q (w 0xe1c336873e85c3 0x35417085de8613 0x5e406c815685c3 0xf2e1778423060a) (w 0x4ec125855b0591 0x15ca22dc3590186 0x202007c00f04b2 0xaac02e44838d22))) (q (q (w 0x179c0fe80d50bbe 0x58c263810480bb 0x12460bc8580891f 0x4643cc44c78896) (w 0x150416884230e02 0x16442ca85970cf2 0x131c0ea81990ce2 0xaac38d838f0722)) (q (w 0x16c4034806700be 0x17ac22580d50bbe 0x17ac1a8816708f6 0x75617085db08f6) (w 0x9b4133825703e9 0x754040439187ea 0xc1c00783910906 0xbc019805d0802))))))))) (q (q (q (q (q (q (q (q (w 0xb7417085db0602 0x115c210400f87ea 0x3c2f780d50bbe 0x3542ef82910cf2) (w 0x3542ef8457087a 0x1f4a007c00f0bde 0x3542ef802f8d56 0x20606a84da80bb)) (q (w 0x2041d7805d0aa9 0xe0c1cd85eb0496 0x3c2f980d50bbe 0xcdc0fb850480bb) (w 0x3c2f9840300ba 0x177c12580ef0296 0x3fc18241d581aa 0x1a3c17780810772))) (q (q (w 0x17ac125820b0a06 0xcdc0fb80d50bbe 0x3c2f9840300ba 0x7542aa80ef0296) (w 0x5b42ef40818bd6 0xb0c044416d81aa 0x1b40bb41d584ee 0x42404381190226)) (q (w 0x18cc243848501c2 0x16c402f80bd0182 0x15d4266856f09a2 0x177c20685770972) (w 0x91c0f5808901aa 0x12e410582090486 0x10342ba85770a0e 0xd9c2f780f301ea)))) (q (q (q (w 0xcdc19781f70102 0x3bc201814b00ba 0x3c2f980d50bbe 0xd44396832e80bb) (w 0x52c077805d0672 0x17600785f30806 0x17ac02fc46d06f9 0x17cc1aa83510bde)) (q (w 0x7541054081801e 0x15dc28386a70972 0x177c20685750ada 0x44e0fb808101aa) (w 0x175c1fe81b904c9 0x103208cc2dd01c6 0xaf435d41d58aea 0x354025804f0232))) (q (q (w 0x1334082800f0be6 0x4420681f50aea 0xcc089833701fa 0x100c180814b009a) (w 0x17bc1cd808100ba 0x44e00785f300be 0x12e406a80050bbd 0x11d42ed840f0aee)) (q (w 0x3c2f9805f0bde 0x1604081130896 0x82a089c18b0845 0xebc1c1832d03ee) (w 0x103c2ba85410a0e 0x3c2f984030296 0x177c234824b0102 0xdb400285eb01aa))))) (q (q (q (q (w 0x4661808405000a 0x7d626a863b02bd 0x4142eb81b90d21 0x20402e8403023a) (w 0x17cc08c85ef08e2 0x108c2c284cb001e 0x175c0b381dd02f2 0x66423181f5023a)) (q (w 0x3542ef806900ce 0x11c400285eb00ba 0x4642f7800f0be6 0x38c2bd87a28373) (w 0x13c0ed81670f0a 0x1a4033804d0096 0x6e400785f308e2 0x4642f7808100ba))) (q (q (w 0x132c2aa83b88233 0x11ac125813b020e 0x176c0dcc0d50bbe 0x20400285eb0232) (w 0x1264211400580ba 0x76c0ee819902f2 0x176034806702ce 0x1742ed80f70371)) (q (w 0xcec06a85df08c6 0x1e1202ec0050bce 0x12c027805d0cae 0x12e00285e7009a) (w 0x3542ef84630c59 0x177c02585ef0522 0xa442ef404b81aa 0x17bc316805d81aa)))) (q (q (q (w 0x118c00785f308e2 0x12e02580d50bbe 0x179c02581bd0bb5 0x5f42b5404b800a) (w 0xc0436540678276 0xf3422584208103 0x163428883830cf2 0x7f414882a502da)) (q (w 0x177c0358069067e 0x142f382ed01aa 0xc41c0804b0bd6 0x176a025c3010066) (w 0x17bc22584710606 0x179c00785f30df2 0x190c2c38575000a 0x12a007c44b0096))) (q (q (w 0x46606a85df0db2 0x12b41c183810799 0xcc23185eb0102 0xc0403580690062) (w 0x3c297865905da 0x177c00285e70096 0x58a002c11901aa 0x177a007c0f709ca)) (q (w 0x12e2aa80d50e72 0xb1a040c1fd0415 0xaac14d852300ba 0x177c23380c303fa) (w 0x12e4044411981aa 0xe0c2b083250a86 0x4642f9846d079e 0x177c03580690186)))))) (q (q (q (q (q (w 0x178c1b481fd01aa 0xb342a24119800a 0xe0c07b832b02db 0x4642ed847b079e) (w 0x7f4035806906d2 0x12a034c0050bc6 0x1a42f5824b0a0a 0x12e06a85df03fa)) (q (w 0x1a6101801101f9 0x1ae1c18753065e 0x82c34e8555075e 0x13402784630496) (w 0xd9406a85df0296 0x179c20080050bc6 0xa6c28041198096 0x6e606a85df0556))) (q (q (w 0x4142b280ef0cdd 0x145435584cd0b26 0x7a418c80d904ee 0x17cc15581b90412) (w 0x52c08c85eb00be 0xd9406a85df07f2 0x179c20080050bc6 0x35c07e41198096)) (q (w 0x7d628985648373 0xdfc02f85f30556 0xe0c07e80d7062a 0x4640fb8333065a) (w 0x12c2f383650802 0x52c02680310066 0x178c1fc80d50bbe 0x1742104031800a)))) (q (q (q (w 0x117c204856f0cf2 0xc42f780d50bbe 0xce37284088063 0x17cc06a81f50bbd) (w 0x179c1af85eb00be 0x177a025c031069a 0x12a02ec0d50556 0x52c026804f00d6)) (q (w 0x17c2f9805d0802 0x142f1835f0bd6 0xc419c834d0bce 0x12e20183f0800b) (w 0xc400283610bdd 0xc60be8724800b 0x197a026c1830245 0x100c196404f86d2))) (q (q (w 0xe005800280bb 0x85202fc0050d29 0x14004800d0016 0x24006856280d7) (w 0x145a06ac0050016 0x140058009001a 0x48e18581c08233 0xda0a5c3f30cc5)) (q (w 0xff42cf403787fe 0x3ee17f80fa8383 0x197a0fac3450e25 0xfdc027424387ee) (w 0x91e1b08108809f 0xc213bc37b0e39 0x119c38c403188ca 0xb0e18b83308537))))) (q (q (q (q (w 0xf6a13bc3f904ed 0x1400142cd868e 0xa6a16ec12f0007 0x1afc210429b8336) (w 0xcb411d805e85c3 0x2d41ea83d9065e 0xb7e12a82de860f 0x18fa169c2d303b1)) (q (w 0xd8c197430b85de 0x3dc1a68328862f 0xcae1ff86ae8653 0x1414e829f0081) (w 0x4be09780fc853b 0xcc622e84610c11 0xcee30a84630c4d 0xcec22e845f0c25))) (q (q (w 0xcfe34f83ae8677 0xd200bc0170605 0x87c12a43458ab2 0x182210fc2e305ce) (w 0x1dea1bec6290346 0x5721bfc005001a 0xa9436d4391823e 0x2c01282c287b7)) (q (w 0x140018009001a 0x106002804088af 0x712042c0050109 0x1413141c5800a) (w 0x72600281c884c7 0x22006c0050019 0x140054009800a 0x1600280a88017)))) (q (q (q (w 0x2a61ab834b0c31 0x1102241c20f0939 0xf9c1f084ad874e 0xae40d9800a898f) (w 0xf8435d8441016a 0x6d422c44d587ce 0x13541d183a10016 0x116623a83e707c2)) (q (w 0xadc31983eb0841 0x19e43c384330d06 0x15b433581ad0ade 0x1e1c3d68420835b) (w 0xe3c15a82a887d7 0x19e433581ad07d6 0xcca0d6c56f0ada 0xda154c32f0eaa))) (q (q (w 0xd743e3403782ce 0x64402042b588ba 0xe6404b41938326 0x51c0a2851c812f) (w 0x8d611a8202871f 0xfae207868b010d 0x135602081f304c9 0x111226dc13b0531)) (q (w 0x50a282c39b08ea 0x50e1e783c70236 0x1472289c0b90111 0x18a228bc009001a) (w 0x11d4220452388ba 0x4b609680fc8a5b 0xdb2298c08f0e95 0xdb619b82c305ee))))))) (q (q (q (q (q (q (w 0xfc40a281470049 0x114c31543f187f6 0x145a29dc22b0c16 0xd2420645178016) (w 0x69c0d486328a7f 0xf401f81968a87 0xf941b386b8807f 0x100c34b419787ba)) (q (w 0x119423186028a8b 0x18a422986088ab7 0x113c23186168ac3 0x18a422886128ac7) (w 0xbc430c45638ac6 0xaac309456585de 0x114430a45718c52 0x117c30b4573889a))) (q (q (w 0xc9e17883268af7 0x15ce2b9857b0c55 0x17fa1e6c47f0799 0x113c2b0457b8f52) (w 0x148e22685228afb 0x148c315844f0c4d 0x185c234862a8a47 0x11942fa44698c52)) (q (w 0x119c30945818bfa 0x80a2adc55b0c12 0xe4c2fd458f83c6 0x165e02d81b68b2b) (w 0x166630381f50c11 0x15842be84650c19 0x15f60c9815c8ac3 0x18022cec1cf0d85)))) (q (q (q (w 0x15ec315459f8ee6 0xbac19b85648af7 0x114c22886028b43 0x189c232860a88a3) (w 0x73c17343318662 0x4c421f41cf839a 0x117c23086028b47 0x182c23386148b4b)) (q (w 0xe4c31045a58b4a 0x4fc1e645a7870e 0x60c0bb43cd873e 0x166e2b9859a8b53) (w 0x1ae03580fb0429 0x762051c0a70145 0xc0c30640a785b2 0x8560b581da81f7))) (q (q (w 0x5722d5c7a90bf9 0x8320e8c15b03a2 0x3dc39a45ad8cca 0x6ac38586388b5f) (w 0x12a22d8c0f7071a 0xb3431445c38f2e 0x18940de860c8b97 0x176e23180128baf)) (q (w 0x12b22efc3ff0885 0x119c30644ad8806 0x762228c4510c2e 0x118c30d45e3827e) (w 0x59c0ab45e78c1e 0x17f407181948bd7 0x15a400941958c36 0x17be0d5876e8ad3))))) (q (q (q (q (w 0x9321bfc00906fd 0x85e104820b042e 0x85a2f9c18302e5 0x136a10bc48d0a1a) (w 0x1a04303448d82fa 0x206032808089b7 0x592286c00d0a9d 0x1a04301454f89d6)) (q (w 0x18be06582e48c5b 0x16c1d081b70889 0x34284464380b2 0x2042f246538016) (w 0x16bc32383288cab 0xe8c0d984448b5f 0x171e17885c68c8f 0x165a116c4770459))) (q (q (w 0x6d41bf459780b2 0x117431046578366 0x197e22f86108cb3 0xf2a2cac5950c01) (w 0x14621e5c68f0cf2 0x194a2a7c2750a9e 0xcfc21046538012 0x198e2328302867f)) (q (w 0xcaa192c6a10649 0x16ea195c3f702ce 0x19e421445bb85f6 0x19be1fb86748cdb) (w 0x10c2338c4f304bd 0x1062218c79f0b22 0x53a2c8c3ff08e2 0x3e419346758cfe)))) (q (q (q (w 0x18c0e140f9872a 0x48400241c380c2 0x9de17b8276800b 0x10321cac4750c8d) (w 0xaec116433d867a 0x16ee1fd85ba845b 0xfaa0cec4530339 0x11ac22d43eb86c2)) (q (w 0x3ee2b080fa88b7 0x44a0d6c45d0359 0x1534250411388a6 0x191e32783c88943) (w 0x1c1c12f464f879e 0x1252340c2730cff 0xb1a24ac01f003a 0x19c31440c18182))) (q (q (w 0x3a40e240678c1a 0x19c31242c78076 0x17042f0849c80cf 0x1a4e00880ea8d07) (w 0x1a561ac834d0c31 0xb9a033c56100cd 0x8f419946978166 0xb74196423d865e)) (q (w 0x1dc430b42dd8666 0x8c01283328d3f 0x17c042832e8047 0xfcc075408585ba) (w 0x1a863b5861e81d7 0x4ae0958129065d 0x1a9611d823f0659 0xcb2356c6d10015)))))) (q (q (q (q (q (w 0x115a357c3a50402 0xca222bc3670736 0x5b60fe80f702da 0x181a194c1b30959) (w 0x181a359c61108ce 0x19c414d46b582da 0xc74271429b8c26 0xb6a18ec25f02fa)) (q (w 0xbb40b642db86a6 0xd4e1cd864c82db 0x1d3214dc29b0c11 0x1aba326c3ff08da) (w 0x180a357c40305fa 0x60c2fd46b98e6a 0x1b0e23086068d7f 0x12e175804b0ac9))) (q (q (w 0xe42362c1830bf9 0x138c0b14005800a 0x1b2e22f860e8723 0x1882366c1410791) (w 0x1c1236ac34906b6 0x5e436946d985de 0x2c1d585688da7 0xbdc16e45698012)) (q (w 0xbdc18b46db86ca 0x1b760df84a4862f 0x3b236fc38b0ea1 0x1b72076c3d905fe) (w 0x15a21ecc49b024a 0xd3c3f24569801a 0x3dc08346dd85de 0xbdc1b1832c8dcb)))) (q (q (q (w 0x58417783d28dd3 0x143422b85da8df3 0x176e004800d0016 0x46e08d812103b1) (w 0xb0a057c0af02c1 0xa44391412181de 0x175a380c2c10e4e 0x59c2e947078802)) (q (w 0x9ca383c3e30e0e 0x185c393870d0d12 0x9ac146829d0ac6 0x18a41f7838f03e2) (w 0xfd40b3804f0ba6 0x174e383807f0076 0xa7422887010c2d 0xe3c0f8826b0d13))) (q (q (w 0x1fc01d83f507de 0x18321c7c5d30c1a 0x185c2e983ef8e02 0x174c13d845104f6) (w 0x5d414084268e03 0x1a04225867909a2 0x175c0b0814b09c6 0x183438081790ede)) (q (w 0x96428e44278ba6 0x1a24136826703e2 0x1c04213815d01ce 0xfd42e9860d071e) (w 0xb9a01dc07f0076 0x54211cc239047e 0x1f4c309415180ee 0x5661eb815884db))))) (q (q (q (q (w 0x102060c2930181 0x1892149c03b01d2 0x11ec36484470d52 0xe3c3d28628871f) (w 0x5a40b580e307ea 0x52418084cb0a66 0x7dc077854e871f 0x704236841c884f)) (q (w 0xbdc1b384010046 0xbdc3ec86e88047 0x111e09586ce8383 0x80c22380fd0479) (w 0x100401181c1046a 0x14d2011c2f706ce 0xe6c22882930e4e 0x94c22381430706))) (q (q (w 0x1b04189837b04f6 0x7040fb81e30402 0x100412183f7082e 0x70601182f706ce) (w 0x1d4c0fb86610b7d 0xc4c01d83bd0e4e 0xb1c13b81f10082 0x8c1fb82f706ce)) (q (w 0x70423c846d0896 0x57439384908047 0x11b41fb807f0076 0xbdc0e281450896) (w 0xfdc01180e706ce 0x80c1ce81428383 0x1b440088243046a 0x461b380230802)))) (q (q (q (w 0x4600884790381 0xc6412d841d0b75 0x1d941de841705ee 0xe6c1fb802301ce) (w 0xd9c20080110dd2 0x11e413d84168023 0x8e1b3840107ee 0x1aac0a1c5930b7d)) (q (w 0x164c27287588383 0x94e31d825e8403 0x1144148831d0c05 0xd9c20082430046) (w 0xa8c0cb835284b7 0x19fc13a827303ee 0x90c12d82910c06 0x96e01183670802))) (q (q (w 0x9ca149c25f0c05 0x185a0e0c7270382 0x8c12181c107de 0x100420c844b0c9a) (w 0x5ca0e0c3f706ce 0x1b8c288431d821a 0x15fa1dec7d306f7 0xef4301862d04a6)) (q (w 0x8c1b384010486 0x1fc134425384b6 0x96e1f183e107f6 0x1d4c097c12f0665) (w 0x18da134c40105ee 0xe7c3234017802e 0xb921dec4470256 0x17f210ec21d0446)))))))) (q (q (q (q (q (q (q (w 0x12c4067422388ba 0x6ac1f7c16109d2 0x1caa248c51708f3 0x46428ec0f70b6e) (w 0x115e24884570a6b 0x142422b80b70025 0x2401284010db6 0x1baa248c00d0016)) (q (w 0xebc10d86df017a 0x15543a482c9051e 0xa94017851f0a4e 0xd4412584fd0036) (w 0x9420086db0a12 0x2400684570026 0xf4408c402f8016 0x3422b8013005e))) (q (q (w 0x1432017c00b0012 0x4a05ec02f04f6 0x2400684570b62 0x100408c85170016) (w 0x1f6c3d48784851f 0x2f4017850d051e 0x124429a428f8a2e 0x2f4147832b0f0a)) (q (w 0x12e4289821e817b 0x97c34084e90546 0x2e4151821e851f 0x12e4258808904e6) (w 0x1434237828e8593 0x2f406a8457005e 0x1ee403784dc851f 0xa3a037c09300ee)))) (q (q (q (w 0xbe017850d04f6 0x115c00983090a11 0x68c0058009001a 0xbc28b80bd01aa) (w 0xd940d08118851f 0x3422b80130672 0x145c0d1800b0012 0xa3c05e80d5005e)) (q (w 0x4641c684308343 0x9414781a104d2 0x2400684570026 0x2f406a81a30016) (w 0x4a017c02f0a2e 0x240178457089e 0xba05ec00b001a 0x2422b801308ca))) (q (q (w 0x176a0d0c00d0016 0x3542488785006e 0xbc05e85170342 0x1c0c29f402f8a6a) (w 0x100c19940378e56 0xd0c329811905ee 0x940018339069e 0xdfc005800d0012)) (q (w 0xdc1bf40bd805e 0x18f420340d5805e 0xd141bf41a1889a 0x1e8a0d5c1ab005e) (w 0x11340d5426986ae 0x7820d5c02f06fe 0x1ba4206856f0b42 0x4641b084030736))))) (q (q (q (q (w 0x34004802501aa 0xc0d585170016 0xdfa001c02f06fe 0x4c05e802f0616) (w 0x2c004800d0006 0x9ca147c1ab0a2e 0x4dc31983098566 0x1a9c3c883b1090e)) (q (w 0x27410c82450a82 0xad43a385750ada 0x6c22e840b0ad2 0x2f4017837f09fa) (w 0x1ac1c180030026 0x24005802505ee 0x340d585170806 0xa3c32980d50232))) (q (q (w 0x2606182ca8007 0x110a005c22504c9 0x362cb8441047e 0xcfa009c6810c09) (w 0x6e12584630522 0x181a012c2010069 0x11142b7839b067a 0x1c140cc81e10546)) (q (w 0x58a017c2ef0df2 0xcb407781f70e7a 0x181c1b1839b065e 0xf9401780370c0a) (w 0x1014198844b07ba 0x1ae21e802f8456 0xac401785590b7d 0x1ba40fb8082817b)))) (q (q (q (w 0xbbc30386050736 0x2f430681e10f3e 0x1ae035802f07ba 0xbc27585790815) (w 0x2f62a181608107 0x2f208cc3af048a 0xa5424381190712 0x15043c38421052e)) (q (w 0x10242b785750cf2 0x17642dc835b0106 0xbe0358609005e 0x19a2035c4770651) (w 0xa9406182910ef2 0x2f612f86068107 0x4661eb83d50a59 0x6ae1cf839d0005))) (q (q (w 0x14e02a80530005 0x14a02ac4bf0189 0x1a9416e405180a2 0x3a40f9804080a7) (w 0x8061fe83150626 0x35210cc29d09a9 0x18ba06ac1b50366 0x1eac318422b88fe)) (q (w 0x1ec028423f8522 0x11ac125800880f7 0xa3e2ab82c48013 0x57a15ac75b07b5) (w 0x10043a642c587a6 0xaa42c786928617 0xeea195c23d0666 0x173c199c6310e2a)))))) (q (q (q (q (q (w 0x1f54257433d8c2e 0x80c11a86988687 0xd3e15d8002868b 0xd461ff846f082d) (w 0xd3a1bfc0ef0655 0xa34143434f8572 0x5140a38050871b 0x4be097832c828f)) (q (w 0x76e09f81b303b5 0x89c08f81c90701 0xf405282de823f 0x6d40ec403d843e) (w 0x4860fb8120814b 0x14216fc2ef0bf1 0x14443e9407180e2 0xe762b281e08703))) (q (q (w 0xb12120c7a70481 0x12dc044419b8336 0xe7e2ca858c858b 0x19f21d7c2110905) (w 0xf406643d18806 0x2cc10f403d843e 0xb0a01ec03d0167 0x2d404240cd8356)) (q (w 0x10041f98230882f 0x10c6048849c8463 0x5a21ec6810c05 0xa441dd40178276) (w 0x96612c80508777 0x14204ac09500a1 0x95c12c405180fa 0x95e1cf85fa80fb)))) (q (q (q (w 0x9661b2875d0c21 0xc721cfc35f0c4d 0x122424284a90a86 0x170a22bc093063b) (w 0xddc1bc838b0712 0x11961a7844286f3 0x1f3a0e9c2ad03a5 0x1c841ed42ad83fa)) (q (w 0x1421edc291054a 0xda432e448385f2 0xd7c394449187e6 0xfd413d8676897f) (w 0xfd413d81b089ab 0xadc0d2843289fb 0x29606480a4834b 0xade167858f04c9))) (q (q (w 0xf22167c34f0889 0x10ce0d58003027e 0x10ca284c1b50a09 0xe623f81ab0072) (w 0xc2a219c2bb0a11 0x1a3c3d1450982d2 0x17d42c080168a1b 0xe32289c5fd0366)) (q (w 0x38406e82650a62 0x7a40f681eb09c2 0x1af43df851f0a5e 0xd3c28984c70956) (w 0xce42ea85b50546 0xfd41a882df0bf2 0x177a1c6c46f0296 0x66a289c4ad069e))))) (q (q (q (q (w 0x11bc289419b81ee 0x6c40de86188a27 0x9ec1fb87db0c0a 0x139412f451787fe) (w 0x14d633880308a5b 0x1f6c30285170c36 0x55228bc27b07fe 0x145c13d846f07fe)) (q (w 0x1264214453f87ea 0x106c2ce828d0933 0xffc21f83d70306 0x145c2fc827b08de) (w 0x14fc0d9834f0332 0xe942b284248aaf 0x6cc0da80030aae 0x18622abc53f0332))) (q (q (w 0xe841d2861b059a 0x155c237805b059e 0x15a63cf853c8ab3 0x160630c85650ce5) (w 0xe9c10f80c90005 0x156421b85810362 0x9ec1a883390706 0x160229fc53f08de)) (q (w 0xd4419c853f0a26 0xfd41c1855704f6 0x18641ce82ac8a7f 0x63c14a802c8b03) (w 0x1374244842902fe 0xb2417982f50b12 0x1bc2c081b10e0a 0x110415183d70306)))) (q (q (q (w 0x155c2ac853f088a 0x17842e085170bf2 0x145e13d846f07fe 0x145a1c6c27b0719) (w 0xce41c6853f8f8a 0x11041eb83510362 0x9ec23783ff088a 0xd4419c87c48363)) (q (w 0x14fa1c6c51704f6 0xf5c21f83070672 0x6c423783ff071a 0xe3416f8424871b) (w 0xf20d8c1b10332 0x145a01ec4450b2e 0x1594103438d82da 0x9ec1a883390a2e))) (q (q (w 0xfd40d8838d0bf6 0x1ad4176819a8363 0x138a18fc31f05da 0xe36303825f073a) (w 0x8c01e82a30db1 0x1f6c28b831f071a 0x6c423783ff04f6 0xd3c1d1836a807b)) (q (w 0x6c613d8351007a 0x9ec1b5c36b06a1 0xf0434b80028a7f 0x177c098853f0742) (w 0x9ec23783510362 0x1640594131807a 0x4c61fa81308167 0x144c1a780b30005))))))) (q (q (q (q (q (q (w 0x4c41cd83a7074a 0x2ce01e827b08de 0x87c00180c902d1 0x10dc1cd83a7074a) (w 0x2cc1eb841b007a 0x4c623783ff04f6 0x9ec05983d706d5 0x3240aa41318262)) (q (w 0xe841e0800305ce 0x10dc1a881310746 0x11bc1ff80b307ae 0xe32059c03d04f6) (w 0x9ec3ed8517063e 0x12ba098c0b307fe 0x8c1d282ef0592 0x145c01e80b30262))) (q (q (w 0x2f201ec27b08de 0x181a007c4e5001e 0x13dc17886210062 0xf40a58491001e) (w 0x16bc23783ff04f6 0x15a42cc400f83fa 0x52c1ff8491001e 0x3e01e827b08de)) (q (w 0x181c05e84f30541 0x3c31086070276 0x9ec01e814b0922 0x10a2007c46f07fe) (w 0x1dda059c2c90b12 0x1d7c214809b052a 0x1bc25a867909ae 0x17942fd86bf0112)))) (q (q (q (w 0x188204dc51d0b8a 0x2e404d40bd8a3a 0xffc3ed846f0296 0x4c6007827b007a) (w 0x17ea0aac1830931 0x11140cc81550a3a 0x87c1718239051a 0x4c400787db0296)) (q (w 0x9ec1ff803d0922 0x13743bb413188de 0x1bc14b829505e6 0x1afc05987050592) (w 0xae428e85c50bf6 0x4c4151809b00c2 0x11bc0a5800f0fb6 0x9ec1ff803d0922))) (q (q (w 0x18a429a860c801f 0x26e17d8482807b 0x2ce15782b30951 0x4c62b0800f0ab5) (w 0x69425280970f6d 0x6c6098833082ab 0x100c23b832908c9 0x8e622e8422843f)) (q (w 0x1382150c5850841 0xa4419942c98a36 0x192c17dc46305c7 0x169c1c28625001e) (w 0x156c17140bd817a 0x18cc05d8088863f 0x1f0c194c0e1090e 0x14cc25b849709c2))))) (q (q (q (q (w 0x10840f685850b16 0x7b609d82ef05b6 0x14cc25b832909c1 0xa5c14a86630b0a) (w 0x16f42ee833903da 0xc7c30183650c1e 0x156c05e83890716 0x18c4162858483db)) (q (w 0x182430982db8186 0x7b60f6829a863f 0x7b400783870079 0x2ec1628592807b) (w 0x121c24d863302aa 0x10840898297052a 0x3c31485e90b92 0x23403a809e8177))) (q (q (w 0x12240c68297017e 0x3840f584a90936 0x1bd40d2815501ba 0x14cc33584e10dda) (w 0x2ec2c2857f0b12 0x17a43148399072e 0xbbc2b0803d0b92 0x7b400786a10672)) (q (w 0x183201ec0bd06ca 0x7b4007803d0ed2 0x23613d87da807b 0x9ec34882070c01) (w 0x27e35082ef08fa 0x18a404f85630679 0xd9401e84010672 0x30424e409f817a)))) (q (q (q (w 0x38416886f503a6 0xa8416485890a66 0x1a7c1488631054e 0x17a42e486a10ac6) (w 0x1e8c04685fc8177 0x5842168272817f 0x2fc297863b0d4e 0xe1c1cc83970176)) (q (w 0xce435082ef013e 0xf405e83650802 0x2ee1528704813f 0x2fe238842f0889) (w 0x2fe05f82a30e09 0x30630780b70bed 0xf404f8383017d 0x183c152823e807b))) (q (q (w 0xf4177836f0bce 0x27c00780bd06ca 0x27e152878a807b 0x2fe30787c50bed) (w 0x9e2089c7b1019d 0x139435581650242 0xe0c15880350b26 0xf41be85a708a6)) (q (w 0x4861c3842b0376 0x13542b885630285 0x4843b483870856 0x50e01e85a70802) (w 0x50c355838704d9 0xf4090876909aa 0x1642090c5a70802 0xc7a0a1c3f702ce)))))) (q (q (q (q (w 0x18a40a181b1001e 0x14420aac03d0242 0xa4436287d30cda 0x18a40aa800f0c26) (w 0xbec06041558242 0x17da060c1550292 0x2ee0a182df0176 0xbfc17e805101d9)) (q (w 0x1f3428040ed87da 0x7dc07781a58416 0x59c076832d065e 0x2ec34f86010496) (w 0x48401e83830182 0x1b1c05e840102aa 0x155410d809e8177 0x82c283869d0a52))) (q (q (w 0xe2c1c4824b06be 0x158c2e885f10d3e 0xfd40aa81210b22 0xe0c05d875303ee) (w 0x69204fc03d017a 0x30634f824b06be 0x35e18c80d701d5 0x8ec22281990a9d)) (q (w 0x30423880d70b1e 0x7dc077809f02ce 0x2ec17b8753065e 0x10041fa81550706) (w 0x10fa04fc03d017a 0x2ee1eb8441060e 0x139416883bb0525 0x126a060c5850b12)))) (q (q (w 0x10840c6818b052a 0x177418484a50846 0x1f0424d40d78b7a 0x3b612484be81d7) (w 0x108c0c6818b01d5 0x14642a084eb01da 0xe2c1c480d70a2a 0x156c06085dd0b7a)) (w 0x3043188155013e 0x3060aa809f0ab6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(1,13825851550),(2,73753219748578353382531220),(3,6678523085586416271481),(4,1585329197751697473),(5,9003078582042724286669),(6,9445881521099733852352),(7,17114800353),(8,1121528813870424245),(9,125357211287646),(10,101561870416201543454392388),(11,8590860353),(12,9445881518900643610814),(13,62129789796449),(16,1294487),(17,1121528813870391477),(18,8590975038),(22,1783467236833591312),(23,138001595179072),(24,21475762241),(25,70376865202273),(26,210015311880254),(27,991335),(28,72846488539946320928448670),(29,9372067511657896845438),(30,136905305694319),(31,13758865588),(32,13691617436),(36,14794640053176776130566),(37,77078245471473132161613923),(38,8590368788),(39,9187586566722210504885),(40,106664775925909),(41,74357498236005669179801758),(42,14315105781949426548764),(46,9408911461862038323398),(47,113262516822174),(51,1144046262184050814),(52,113263053750439),(53,9408965504507408031919),(55,4026966035),(56,63475763668198435427893396),(61,106663500816533),(62,1728674),(64,180326887120913),(65,70375254270005),(66,74357498236005668038893726),(70,1121531562246545589),(74,873787398823321755),(75,14352138907523615948806),(77,125909316575381),(79,1121528263644553327),(81,9445602264932790018197),(82,77380661308229890700869791),(83,633893310419657238951633584304),(84,126459139006569),(86,8523817013),(87,20804018207),(89,1783477682328174598),(91,7584129077),(93,77380661402834073533874407),(94,136905305669743),(95,1026943872423231584),(96,1121528263643881537),(98,10625756967207516225564),(102,8892375605648435757214),(103,2801791),(106,1148531167630712935),(111,188186835202922963559845593094),(124,196819561537583),(125,1711507512485216382),(126,11678310562),(128,13577380161132323012645),(136,27985223733),(137,1040416),(140,9408942992007701733566),(141,9445800424966601416864),(142,20670357557),(143,1085497817156591772),(144,136905304825967),(145,15906660549),(146,2539567),(147,126941269622481847776002086),(149,9076843046387410411695),(150,12819161250),(151,9076843046387410583714),(152,136905305358465),(153,1720445434923040799),(158,11216124835161333678124),(161,1148554809747972277),(163,13020602547),(165,1153058409308528856),(168,169328347742227),(170,136905304703087),(172,1130506872912519316),(182,843877),(191,20669964333),(192,1477242807164608519),(199,20669964317),(201,112163139592373),(202,8855464075060262600796),(203,9408970018003714105542),(205,6913015873),(206,8523595841),(208,69827109388391),(213,132507192058014),(214,13909417055257714884614),(216,16107700353),(220,11678310565),(222,843841),(223,2801743),(224,1121528813870055605),(225,1441222253865304081),(226,73753367372096930460237980),(228,132507057823900),(231,68010268680583499793031353),(232,73751596254954232512544916),(234,28455149672),(237,77380661380287484470354080),(239,12102523335814050086988),(240,3416162),(242,15302484165),(243,13577380165530571096129),(250,24025899111),(255,22952075343),(256,8707908163813707784348),(257,13826056386),(266,77380402909696020886978720),(267,54500619714577705045180772606235770886),(268,73752924618706816140148892),(270,9445746397714998403232),(271,9408965504507408031934),(273,1080962875273453620),(277,72846082666534654589804701),(278,9408965512753745240223),(279,22952140879),(280,1153058409308528824),(281,126941269766614630185648198),(282,14027382978),(284,208915330375740),(286,9076843046387410657446),(288,589328375662850275977620701381),(289,9187586566722411831477),(291,162735841476644),(294,12396716473473078771788),(297,1121528813870030976),(298,131955422773452),(299,76775275858507973096357940),(300,9187528013329648631889),(301,74659914149339563430420637),(303,2539585),(305,69219009947180751809560740),(308,195721190744117),(315,132506655170765),(327,13614273640482575450192),(332,4169459613796336631856),(333,131956429291632),(334,15101305004),(340,9076843046387410550950),(342,3407975),(346,4722875446258897240156),(347,604182749476839646898570248391),(351,70377267798081),(353,1071984270166769830),(354,3448864),(355,73753367372096930460377261),(358,925799),(359,9445881514501254660270),(361,633893310419711282147162030256),(365,8590729281),(366,74357498236005668038951070),(367,125356405973044),(368,8590737500),(369,8590860385),(385,25502416961),(388,2801695),(389,9445854496203099398328),(395,9076883582632683413670),(398,6368869754142242818511428909137926),(402,4058752127208774041670),(403,1612349146718330918),(405,609140252363733295254430187686),(408,136355549544577),(410,73752924452054386326397076),(413,136355549806721),(415,4722875450107657683024),(417,802886),(418,9445818460806191792304),(423,140202833862830),(425,9408965514404086735070),(438,74962477695186041887572134),(444,7342512073337460531922744715116550),(445,23019389025),(447,609140252363733295254430187559),(448,3407969),(455,127248814433308397884186677),(456,3407910),(458,1148550411030372527),(462,27986280676),(463,136355548954729),(468,70376865202241),(471,22669056416403956462387206),(478,5192905997880496997113129476931759),(485,1032515744028220710168321392741),(486,72846488535439421625344175),(488,9445881521099398504638),(489,2547810),(492,846844681426323515874050441222),(493,70375657185312),(501,8590925844),(503,1040446),(504,619044377030223151880644083893),(520,18791702560),(521,25502163004),(522,75264709141078651501822118),(523,74357498236005669179867327),(530,802878),(531,13356032062),(536,193141617416390629398440706054),(537,9408924972110761697439),(538,3416165),(541,3407966),(542,123158187999326),(546,1153061708313116862),(547,633899657944396606092911181999),(548,22952271975),(552,139653010686081),(554,1630363544825094237),(555,6368869754142242818511429513117702),(556,9408924968811287290019),(557,508962289740398657),(564,9372063014108468879486),(572,127),(576,1751936541212688390),(578,1769950939722170374),(579,1769956437951479824),(580,1787965338231652358),(581,1805985234970443792),(582,62129789796417),(583,6979633188),(585,228707009503336),(586,57181517660167),(587,3547457),(589,1747438439814627344),(591,227050896130067),(592,2973794),(593,1823999633479925776),(594,14351918195407746891782),(595,20804591678),(597,3448930),(598,9445881521098727080111),(600,3514711),(603,3449113),(604,3514649),(605,3547417),(606,3383643),(611,9445881510652024438959),(613,3449129),(614,3481897),(615,3547433),(616,3416379),(618,1121531562716569793),(619,3416373),(620,3449141),(621,14020561429495261479004),(623,3547445),(624,195720049893412),(626,3449143),(629,3547447),(630,3383611),(631,3416411),(637,27918278760),(638,136905372786913),(639,3252549),(642,9408924972110560370878),(643,3481929),(644,77380440032895790271168692),(646,229255154540597),(647,3088607),(654,103),(656,25301090364),(657,139654621692033),(661,770110),(662,3448897),(664,22972025741072761094275078),(665,3449189),(666,925761),(669,139654621298817),(672,3481969),(673,1765453939110707206),(674,9445881521098727342287),(675,3383659),(676,3416427),(678,3481963),(685,131956429291649),(687,206716776947813),(688,139654084427905),(689,139654084690049),(690,15436906595),(691,208914793111605),(693,576517381514821680),(697,139654621560961),(701,1144050656874594424),(702,73752002137368698985676948),(705,8590762037),(711,13826056389),(717,139654621561012),(719,1144046258827943988),(721,77380661420849020725092527),(722,136354475802753),(724,172626882674714),(725,1080962875206393968),(726,207264921813060),(729,125359358771293),(731,2809894),(739,199019188772938),(741,139654083887207),(751,9445881521099935301822),(753,77380144655278989490118816),(757,75264635151416730710327460),(759,17047224383),(761,172627486744618),(792,25502416993),(793,14462598659850004201478),(794,193138595101796557928137883654),(796,210015311880302),(797,3383607),(798,3088487),(799,8121024610),(800,188186834870868059434191552518),(801,9445881516150320914624),(802,3481959),(804,28186771553),(806,9408961008055680295096),(807,77380144857964064882147504),(808,199018987429962),(810,180335342845969),(811,9408956483562110443640),(812,1080990363064148070),(813,20669964324),(815,1035951068255559782),(818,3088713),(819,3088753),(821,3383679),(823,9445854497302006735029),(826,53880096727060),(828,3416445),(829,70376865202268),(832,770113),(833,564530883937658145445458984988),(834,27985444956),(835,3449209),(837,3088665),(838,25300303892),(839,3416421),(842,15436906601),(845,2924841),(846,3449161),(849,172627486744602),(850,9076843046387410788559),(851,3383639),(853,3449175),(854,74357830281905343217033374),(855,1148545463832142019),(856,15237479035876762239014),(857,1035951072483483750),(858,126456722899008),(859,9372031463070339834014),(860,1396239042672853030),(861,1153061708313116883),(862,3383394),(864,9003056070092773687460),(865,1035933476069515366),(867,16107995241),(868,139653278580841),(869,1026943869000818788),(870,77380144857966264442167469),(873,9445602264932789231649),(874,131956831363177),(875,25502122037),(876,827486),(878,70376865276005),(880,25502294113),(881,27985444961),(882,162734701076528),(883,169329153187876),(884,9076883582632683413702),(887,2547744),(888,13577380161132323209281),(889,180326887104579),(890,1603338648727339085),(891,991333),(892,827454),(893,3449191),(894,13577380161132323209313),(895,2539711),(897,3088727),(898,802910),(900,3137847),(902,12987084350772745060444),(904,2892073),(907,3383487),(911,3080313),(914,1441222257086570556),(915,17047486559),(919,8121024615),(925,125359358771295),(926,2547782),(928,4722875450107657420848),(929,6308806694),(930,9445818464106941358256),(931,8590925884),(935,314460346836157925264795500550),(939,1873567822254030942),(940,2539647),(943,3416131),(944,569483248557709473859642834972),(945,210015311880305),(946,9003096605238333579428),(950,162734700527633),(955,6247170344760175740013939213336582),(958,25502416949),(959,8590925877),(961,136354743648355),(963,25502416941),(964,210015311880289),(966,1770083983447990288),(967,14056995498251604688976),(968,13577380161132323209261),(970,22952001603),(975,3416167),(976,2801671),(977,195720049893429),(978,195720653873205),(980,8590975029),(983,70376865275957),(985,21542993980),(986,77380144857966262831554733),(988,169328817643539),(989,2801731),(991,57181383442500),(994,6980149301),(996,2539623),(997,3416291),(1000,15906668701),(1001,2801761),(1005,9187586557925245067445),(1006,843870),(1010,70376865202274)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2478443,get4 s2478443 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2478443 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156c06082e30c05 0x135204fc09f02aa 0x27c05e8401007a 0x35e07781628183) (w 0x139425582eb065e 0x13dc01840eb8802 0x2f4060860d01d6 0x3c1c1803d02aa)) (q (w 0x185a01ec121013e 0x17aa04fc6290dc2 0x864033819101d2 0xfd41f083e30802) (w 0xee01d809f04f6 0x1bc42ae84970061 0x1f6c30681b106be 0x27c13d803d0076))) (q (q (w 0x172c31240318c52 0x159c306847d0296 0x9ec31480310c02 0x2dc3004031813e) (w 0xc6018861f0c52 0x27c13d87db01f5 0xb3431240318062 0xc631480310802)) (q (w 0x18a420081f50c49 0xee01885850df6 0x18a430685610de1 0x185c2b186fc80cf) (w 0xf4033808d013f 0xec01885870a82 0x18a201dc62906be 0x150401e835f013e)))) (q (q (q (w 0x27e31480310b0e 0xf4314835f00cd 0x19e01885870a82 0x106c0a5838f0c3d) (w 0x1894200806708fa 0x161437d862903ea 0xfd401d86010062 0xeac018c09f04f6)) (q (w 0x19e28e86248077 0xee01d862909fa 0x58c20082f706fd 0x27e0a4851d0c4a) (w 0x185c30684510105 0x13a425887d28107 0xec30b8369013e 0x1b4a04fc03107ea))) (q (q (w 0x584044814d0332 0x42409a808308f6 0x18ec25c84cf09be 0x1e8c29785370a72) (w 0x27c30f86c901c6 0x1892041c03b0062 0x185c061809f87b6 0x2de01d84510c1a)) (q (w 0x94c314872708b5 0x180430b861f016e 0xec228860d0106 0x27c0088030816f) (w 0x18340618451016e 0x20c300803b0c2e 0x59c0e080308077 0x20c300803b00ce))))) (q (q (q (q (w 0xee12f86088063 0x1b82033c10d024d 0xd6c203856f0cf2 0x18ac30b84690c52) (w 0x101c33383b88107 0x2de3778162813f 0x1b9c24080f10279 0x13340a88247020a)) (q (w 0x15bc26b817f0aea 0x60c3dc40bd881a 0x126c26980bd01be 0x5fc2f885d10f1a) (w 0x10342b784d7031e 0x195205ec0310c56 0x1d9419c840d0cca 0x1a9417240c1862a))) (q (q (w 0x1b040f18203046a 0x100c1b1839b065a 0x72406582f10bca 0x17a432d80d90182) (w 0xa342f885d90bba 0x1134230845f08ba 0xbac3be84290896 0x135c33c818303c2)) (q (w 0xe4c19240c187f2 0x47434140e983fa 0x11c01480430182 0x135c0158027008a) (w 0x17c400785dc8183 0x3b633c877c81d7 0x3c6231844f01d5 0x17c400784130bb9)))) (q (q (q (w 0x18433c81830226 0x10a2060c0c10bda 0xffc01840fb852a 0x118c310410588f2) (w 0x19e436b41138c22 0xc243dd831c8243 0x58c27484b1037e 0x1b040f882a901de)) (q (w 0xfcc06084d106ca 0x36417581830f72 0x78426b865b01a2 0x49e178861081a3) (w 0xa442de81e101a2 0xc41ff800f0242 0x1a9420b40d188f2 0x4f623c80308243))) (q (q (w 0x4f400781110b65 0x19e40c1842901a2 0x4463cf862281a3 0x1a8c086808f0861) (w 0x173406084d10be6 0x60c209414b81a2 0x3640a641518cf2 0x1414151828a82ab)) (q (w 0x7840cc865f06e2 0x14c40ba85a90f3e 0x60c21482950ebe 0x30427784d10cf2) (w 0x16f407685a50676 0x185432d80db02fe 0x36e0a884d701a2 0xf04172825d05cd)))))) (q (q (q (q (q (w 0x110a0a8c4730192 0xc5a0c6c3df07ca 0x10fc00680b500be 0x100c1e8861d001b) (w 0x1e7c0f0862305de 0xf44006860480bf 0x78430382ef0806 0x3602f84610f3e)) (q (w 0x110421f81b3069d 0xacc157845680bf 0xa8c22281990d46 0x10342b686a704e6) (w 0x196c06c83150672 0xbd402581918b8a 0x60c3cf81e105d6 0x1d7c06084d109ae))) (q (q (w 0xf841ea80db08e6 0x11cc02f840307c6 0x100c068811101b6 0x3406d847300be) (w 0x3606d847301a2 0xcb4127812b00d1 0x12e1e383c9065e 0xa5c0a780770eed)) (q (w 0xd8c2e08429052a 0x135c33c81830096 0xf9406d84730182 0xbcc177800d07ba) (w 0x644311404b83c2 0xbcc17a804b073a 0x135c0c1879f03c2 0x11cc06880c109a2)))) (q (q (q (w 0x341eb83e501b6 0x12e2e68634801b 0xc6a00cc3d50031 0xe84001831502a2) (w 0xe8c1a78019031a 0xe74361815508e6 0x36c26b81830f3e 0x181a034c00d0736)) (q (w 0x118403481b50f3e 0xe841d180030736 0x341cd8111001a 0x7241ce400d81a2) (w 0xd3c00182e5018e 0xe6c1d083a3077e 0xb72034c28d08e6 0x1f415b82650246))) (q (q (w 0x11cc1e180bb0d5a 0x47430e40c78806 0x48e06884d706c6 0x1114095c2d5056d) (w 0x1ab4042832d00fa 0xc09184470176 0x21620180db08e6 0x6642f9810b0295)) (q (w 0x21402d8229059e 0x21606d847309a2 0x42c049875f0c81 0x6642f986a3021e) (w 0x4440428057059e 0x173414a82970f96 0x1a423980c109a2 0x36c33c81830852))))) (q (q (q (q (w 0xbc21f408581a2 0x100c23984330576 0x79411282408247 0x53c0e4807304d6) (w 0xc12781b70456 0xf5c017839502a3 0x135c22286bb087e 0x48c201828d08e6)) (q (w 0x10a4034808508c2 0x36c00686790306 0xd8c08e860482ab 0x47620184170366) (w 0x340428461005d 0x64606d847307a2 0x89416b811b0081 0x53c039826b04ce))) (q (q (w 0xf5c26383630fa2 0x6961a7847307a2 0x69422382d5018d 0xae41a7811d0322) (w 0x135c201812302aa 0x10a4034828d08e6 0x118406d86790306 0x3404281e105d6)) (q (w 0x47622c807c818f 0x46c02080a304ce 0x181a091c4730232 0xb64091415585e2) (w 0x6cc11083c505aa 0x7242b24123869e 0xc341ce41918196 0xfc02080a304d6)))) (q (q (q (w 0xf3c0c881d90236 0x6cc08c8123027e 0x4742398149069e 0xf541eb805e807f) (w 0xe5422281b502a2 0x31c0aa811d007e 0x1a4146847309ae 0x36c33c81830852)) (q (w 0x3404281e108c2 0x1222006c6790efa 0x1d7c0f082f500ee 0xb201fc00d0b92) (w 0xa5414b803f02fe 0x30426b814f0852 0xfe0c186790472 0x87c02f83a50cad))) (q (q (w 0x952034c40308ee 0xc06482e5043a 0x11dc1d38437074a 0xb5c094821480ef) (w 0x163c1678445066e 0xf9420184770cae 0x4540a5408580d2 0x8a416781990be6)) (q (w 0x9ac03b808500b6 0xa5403483e704ce 0x5240888429051a 0x36c23b84d10cf2) (w 0x196c068800d007e 0x135c0c1814f00e6 0xf5c034811080ef 0x36c068803f00ee))))))) (q (q (q (q (q (q (w 0xfc198877c807f 0x360688679001a 0x19e41d585230ef9 0x196a01fc00d01a2) (w 0x11343be406989ae 0x1d7c06f40778cf2 0x63c06080fb0b9a 0x19e403484d70f72)) (q (w 0x3a2034c0d10306 0x1a2042c34d05e2 0x16b438f406980ee 0xd843af80bc80ef) (w 0x18ac01f867901f6 0x60c006806901a2 0x19ba01fc493001b 0x148420340698802))) (q (q (w 0xd8c37b86828147 0xf5c2be81d10e8a 0x10cc20181ab00be 0x117c2f885e90bba) (w 0x9c021844d08ba 0xa4023802b008a 0x1c23085d90896 0xd8c03f81c4800f)) (q (w 0xfec17b845d0bd2 0x2f4346840a817b 0x2f6003807300c2 0x1032060c0610115) (w 0x1a0c1ab80c10d16 0x10c0038073017a 0x11c0158045004e 0x1941da40078052)))) (q (q (q (w 0x12dc04540bd80c6 0x30603980610aaa 0x2f61d5803d0179 0x2f605e82530bd1) (w 0x30600385ed0182 0x90c2ee84670bb1 0x8e20083670046 0x31e01180f10bd1)) (q (w 0x30600385ed0182 0x70c27c85410179 0x5740b381790bb2 0xfdc06380c102b6) (w 0x70a003c0070bda 0x114c07540bd8f66 0x62405e80c188ce 0x3a60068380818f))) (q (q (w 0x3c42f484fd0bba 0x3ee1b284d481d7 0x155429987a50bc2 0x13f42f4803d076a) (w 0x3ac200806300ca 0x6a063c0c70bb2 0x4462f4803d06be 0xbdc19580ef016d)) (q (w 0x2de20083f500c2 0x2241ac850d0969 0x11c013868300c2 0xa40158043008a) (w 0x44205bc5d5016e 0x31c2ee80b706ce 0x31e00380b78baa 0x1941ae845d013d))))) (q (q (q (q (w 0x19403b409f80c6 0xd840f480c70bda 0x27c2f483630d82 0x1db203bc0c70bda) (w 0x38c1ab82690d36 0x17841fc80768223 0x175406385ed0222 0x1c440814007800e)) (q (w 0x31e26681d480ef 0xd8400380d90eda 0x3bc03b82ca8207 0xe6c2ee84150522) (w 0x18c0308065001e 0x1754075840105ee 0x11e42f840778022 0x17b400380d900ee))) (q (q (w 0x15541d940778206 0x1db403180650996 0x1dc2f4803d06be 0x1c06c81030bda) (w 0x132434784e080ef 0x1c06c83590eda 0x11c01380770d06 0xa40158043008a)) (q (w 0xecc1628554800f 0x18403280690672 0x1a61d5803d00c6 0xeca03bc52d0aa9) (w 0x1a42ec807706be 0x18c03283ab007a 0x17a4011825280d3 0x184044402380d2)))) (q (q (q (w 0x1a617787e480c3 0x10242bb84b900c1 0x17a030c5ed06c2 0x3662ee85f10736) (w 0x118422f844d0bb2 0x1c1f483e300c2 0x17a2075c0230bda 0x8c2f680eb013e)) (q (w 0x8c22580608047 0x18e423885f080c3 0x154403b866b0bb2 0x94c2f4803d076a) (w 0x112c031806500c2 0x3642f440238046 0x112c22e845f089a 0x1de23d830a80c3))) (q (q (w 0xfa04fc023016d 0x1c1f483e300c2 0x8c2ea809f0bda 0x1e04f85ed06c2) (w 0x17640c484610179 0x1e01185d5000e 0x1e003809f0bd9 0x1c3b080630dc9)) (q (w 0xa402380270056 0x8e2658043008a 0x1c3b084f7069a 0xa402380270056) (w 0x70a030c043008a 0x186060806102fa 0x2040fe86b10a01 0x1a0c176834101ee)))))) (q (q (q (q (q (w 0x9c01580070ec2 0x10c0228029008e 0xffc04285f08103 0x1c3b08065009e) (w 0xa402380270056 0x17640408043008a 0x34281406180c2 0xd3432a80610baa)) (q (w 0x9c01580070ec2 0x10c0228029008e 0x1d841a3802280c3 0x11c013802b000e) (w 0x17a402180450052 0xf41db402380c2 0x18c03280230aaa 0xac0038761068e))) (q (q (w 0x1140148047004e 0x1842f480f10086 0x3dc06381068047 0x1c3b0834b00c6) (w 0xa402380270056 0x8c2f68043008a 0x8e1cd80ba800f 0x1e82013c2a50bed)) (q (w 0x1252014c40d0e06 0x3c2de402b85e2 0x10e15882a50062 0x1c32015c34d0055) (w 0x3442da40458522 0x7c1558742808f 0x172427e85bd003a 0x11a030c02b0b8a)))) (q (q (q (w 0x22406185b902ce 0x9c428885190976 0x1842e8864d0086 0x7c2e484fd0b7a) (w 0xae1fa802b0b8a 0x1454283835f0301 0x3c2de804304e2 0x1d0a015c02b003e)) (q (w 0x1744158801f003a 0x254055401d8056 0xd84014401f80f6 0x76a00ec01d0b9a) (w 0xa94301402988ea 0x10e003849a8057 0xb2023c007090d 0x1c251402d800e))) (q (q (w 0x18e003848a80c3 0x12600e80070091 0x196003801d0949 0x1ee00e80070c65) (w 0x1222040c01d0901 0x742424085803a 0x600e8000813f 0x2de003801d0e9d)) (q (w 0x2ee003801d0359 0x25e00e8007012d 0x2f600e80070a61 0x306003801d0a85) (w 0x30e00e800707b1 0x31e00e8007042d 0x346003801d01bd 0x366003801d075d))))) (q (q (q (q (w 0x37e003801d06f1 0x3ae00e80070639 0x7600e80070165 0x672003c0070095) (w 0x204021404b8562 0x180c0d180248167 0x1aac2c98788804b 0x114401880250fa6)) (q (w 0x3c61528614804b 0x98a081c27f0841 0x4460f88311028e 0x177a08ac35f0c25) (w 0x41415e80030b46 0x92c14786fc8233 0x42c06c411b88c6 0x1c243b14123821a))) (q (q (w 0x26402a41298eb2 0x156043808900ca 0x52e14a8297008d 0x58c20683230cbd) (w 0x664271856f0a0a 0x54621281e10686 0x55628282f10cbd 0xce4190805d0c21)) (q (w 0x15e413a840d03ee 0x13a427583a10962 0x6640da81610006 0xe540a882eb02aa) (w 0xcec2d2857308be 0xd1202ec2a301e2 0x65c03b86af0396 0x6cc0da800306ce)))) (q (q (q (w 0x109c11e415187ae 0x1cea0aac105065a 0xf940aa83650df2 0x66422583a50a8a) (w 0xa8c0d981b50006 0x1474308415580ba 0x556152815502b7 0x35a0adc2a502b5)) (q (w 0x2fc006832b09c6 0x4540c681430bee 0x1414152844b0032 0xa8c082815502b6) (w 0x3fc1d9401980ba 0x9d4270820502c6 0x138c28885530a5e 0xbbc3df81e10d7a))) (q (q (w 0xe0c00c83650e76 0x112c08a8613088a 0x56c282805d054a 0xd4a00cc1550546) (w 0x35206bc50502a2 0x356221843f0742 0x1ae200cc0190e4d 0xcbc0fb80ef0e7a)) (q (w 0xd4c1b383e5032e 0x11440d881050736 0x3fc0de86b281ff 0x6401584670546) (w 0xf414c401980ba 0xce41b386130276 0x1844093819a80bb 0xa94015817d00ba)))))))) (q (q (q (q (q (q (q (w 0x6400b829a80bb 0x1e406c40178056 0x3fe15282b30bee 0x6f4093c2a50c21) (w 0x54601587270736 0x5f42b581350c9d 0x49c129816882ab 0xfd420c815102aa)) (q (w 0x6415187270c86 0x5c02e802b020a 0x161408185c6802f 0xd7c1d8405d8a96) (w 0x6421085870a82 0x5c393846d007a 0x192081c02b0276 0x1d040c58043024a))) (q (q (w 0x1c9c236803d0032 0xabc159813b002e 0x1c9c23681150056 0xa4414a8297002e) (w 0x184a081c4e50206 0x11542104151854a 0xbbc2a986790a92 0x11b4081815082ab)) (q (w 0x41a081c0170e4e 0x642104107822a 0x41a08ac1030b0a 0x67c0b284e7099a) (w 0x62c021806501ea 0x54409d80190846 0xac00b872708da 0xa5c14a81030b0a)))) (q (q (q (w 0x45414882af0566 0x108413f8650802f 0xf40aa83b08057 0x5c41bb41038756) (w 0xa5c06141078506 0x138c07f8289052a 0x6402680ed0a22 0x41c058802702fe)) (q (w 0xcac077815f034e 0x4040fa812704b2 0x13642a684bd029a 0x108c2c285870afe) (w 0x60c1fa8151007a 0x3b42a9853d09c6 0x1360138019020a 0x13406b87c9024d))) (q (q (w 0x1c9c23880ed09c6 0x9c00c80170546 0x35c0b68126809b 0x5c151872708e2) (w 0x1e940a840b18e76 0x1df42c285330162 0x641f2804d0e76 0x12ac02e4027804e)) (q (w 0x544093804d85e2 0x6d408c83a1074a 0x11c40138443087e 0x41400c82a30e4e) (w 0x640264027802e 0x21a026c151024e 0x374021808500ea 0x1a7427086f50de6))))) (q (q (q (q (w 0x1761778533096e 0x1742a585850055 0xacc157801d00ca 0x1cec0818139026e) (w 0x50c19c804d06ca 0xf401380170032 0x1c9a015c72702a2 0x664253404d8856)) (q (w 0x14f41938383088a 0x1cec1f483cb09c6 0x3dc026803101aa 0x1dc0278695024e) (w 0x9c0b3802b08f6 0x41400c82a307ea 0x51419a4017802e 0x36c288401987f6))) (q (q (w 0x9e30985fd0fa6 0xc2015c10501f5 0x137c32d404d8f52 0x17607182690a72) (w 0x1de1f183e900bd 0x188400486850a49 0x1844148800f0c22 0x342004c607001e)) (q (w 0xa140368213041e 0x100c18b406d850e 0x30e256834e8163 0x1ee117838b00f5) (w 0xa000c0010985 0x1ac11680d5874a 0x100c23b83e900ee 0x8b406a805e80ef)))) (q (q (q (w 0x17e201847700d6 0x312035c0af0189 0x4fc05340018002 0xc0c983950366) (w 0x29e23f824f04a2 0x1d1a062c1c705c9 0x83c05940d5830a 0xc431540b38426)) (q (w 0x2e113800a81af 0x9ca06dc1690461 0x1b8c3ab40dd802e 0xd643d140e3854e) (w 0x1422076c5f70c1e 0x16dc06e40f787ea 0x3fe00684e281f7 0x22080c00f0279))) (q (q (w 0x10f2004c3ab08d6 0x112081c101002e 0x13ac293803b0262 0x40c15285190d56) (w 0x4608180110fa6 0x40c15286d90025 0xdca008c0110027 0x188201dc3750246)) (q (w 0x2608186070012 0xa6a012c1010049 0x4c408082a5056a 0x1ad2022c1030522) (w 0x41e23386b305e2 0x45608080170fb9 0x41c08a82db0c0d 0x44083c1030202)))))) (q (q (q (q (q (w 0x9423680f70023 0x11602280f7820e 0x2602280f70011 0x5ec392800d09e9) (w 0x36c22582e2808b 0x40414d80090026 0x9407b80110206 0x3428880ce8013)) (q (w 0xab2008c00f0062 0x4e2fb8611001a 0x1354178833904ad 0xc400885fb0562) (w 0x240828013001e 0x147407485fa8023 0x3bc07d40118022 0x4141b282f70656))) (q (q (w 0xfd400880090056 0x3c00d80be8027 0x17e4363803d009a 0x4a4018401b8026) (w 0x17da015c00f004b 0x6c2c1802b05c6 0xa443c784208037 0xa440ca402b8496)) (q (w 0x16ac06b800f0c26 0x3e009801b080a 0x161429987d301d9 0x13f4006877d0a22) (w 0x6e00780130022 0x6c026c2df0e09 0x3c27e80170026 0x3421d400f8022)))) (q (q (q (w 0x5c01384630bee 0x3e080800f0ac6 0x134006851101b9 0x4c00784fd002e) (w 0xe74288400f8022 0x70400b804f04e6 0x3c082808d02ce 0x23400b40118012)) (q (w 0x4e0828009001e 0x44310811305c5 0x24007808d0c22 0x1b6200bc51d020a) (w 0x3c046860f0026 0x9200dc1050012 0xd9411881430896 0x2340b386130036))) (q (q (w 0x5c00881050012 0x38c018401b801e 0xd9411881430896 0x3c00b800902ce) (w 0x2600d8011007a 0xa4408d86d90c35 0x4401e80130d8e 0x97a004c0090036)) (q (w 0x2430e400f87a6 0x4e00486228023 0x9f200bc0090bfd 0x24313401b8012) (w 0x9e004816a804b 0x1852018c0090c15 0x2429d403d8012 0x13e004833a809b))))) (q (q (q (q (w 0x15ea046c00906d9 0x242d240bf8012 0x36e004859a819f 0x148a06ec0090ae5) (w 0x241cf40e38012 0x3b6004878281d3 0x20a003c009000d 0x2407840838012)) (q (w 0xbe01780308013 0x4a078c6590025 0x1b0c00940f78cbe 0x406365801081f7) (w 0x2c2081c223002d 0xfec16340b18736 0x29623b80a4820b 0x4aa011c4030045))) (q (q (w 0x16c1de4107846e 0x5e409a80a480b7 0xe9421180030762 0xe0c31e85fb074e) (w 0x5c1ae850f088a 0x15042b7867908ee 0x2961d581030aea 0x5c20483ab0205)) (q (w 0x15b438b80a48207 0x5a052c5fd0206 0x41c2234103881a 0x14c01183e7059e) (w 0x17c1cd84330a0a 0xb7c2fd83630806 0x6640f0879f05d6 0x15b431d847702c2)))) (q (q (q (w 0x8e05281030ade 0x8e0118361002d 0x1a9c01187d30bed 0x102c00b40538ada) (w 0x17dc00b845f00a6 0x30c22140238046 0xea400b40538806 0x5c1b080230bea)) (q (w 0x8c2fa801708c2 0xbe40f88312814b 0x6e416140c387f2 0x41e28e80128207) (w 0xe2066c3630199 0x30c00f411386c6 0x4563558232803f 0xf402780090055))) (q (q (w 0x1a9c0df402b804a 0x1a208cc40f0ada 0x184a034c61f06aa 0xc1208dc60f0dba) (w 0xdd2070c2ef01c2 0x2ec20541238942 0x2ce05980de824f 0x37e0498091000d)) (q (w 0x18fa003c093000d 0x187a054c0a90aca 0xe5c05b412980ba 0x19ac01a863901c2) (w 0x25e04b8638806b 0x19ec14a82970069 0x1a3c2b683570c02 0x1dfc2fc855f0ade))))))) (q (q (q (q (q (q (w 0x2de14a867a806b 0xd8401a803f0149 0x11340948600806b 0x15bc38f4035806a) (w 0x174052403f801a 0x3427d4035806a 0xd401f85f880bb 0x3863668040806b)) (q (w 0x18c2094c00d0c01 0x1f12080c60f0202 0xd4008801706b2 0x10c14a84208023) (w 0x1761a4805c806b 0x1892095c3490341 0x17ea02ec0ad00ba 0x17602e86010256))) (q (q (w 0x1444009844901ad 0x17602e8017001a 0x2b630080ff02c1 0x5e40eb86b703b9) (w 0xe40e484230196 0x11fc1b1856f0cf2 0xe420580be8073 0xe602e80db0022)) (q (w 0x3fe226803f0c01 0x3fc095c47901ad 0x38201cc0270072 0x80c08140e18392) (w 0xfe41b180c30eca 0xf1405a822a8207 0x1d1c0bc81dd03ae 0xd8c070829f0206)))) (q (q (q (w 0x15c02c847f04ee 0x18e409440b58192 0x15b433580b50706 0x9c07f840b0ade) (w 0x4406d805d0072 0xfbc05640278256 0x292013c0270bde 0xe4201cc027007e)) (q (w 0x41c05880ef001a 0x9c05280110072 0x14c090843e8023 0x38c3d440278806) (w 0x49c2fe40398022 0xe600880e30072 0xe430087af0c51 0x4ca01cc01101c6))) (q (q (w 0xfc0114053835e 0x38c05f40238072 0xcfa01cc0230022 0x14f40fa403f8492) (w 0x440128017001a 0xaa009c0230026 0xec202ec0110046 0x20403d8043022e)) (q (w 0x196c17982f5013e 0x1df42c284d90956 0x1444008802501d2 0x1ee00b800d0aa6) (w 0x22c17982f50001 0x34408440018cea 0x82410681f9075a 0x4039826b03d2))))) (q (q (q (q (w 0xc24037807b06be 0x6ec1468297052a 0xf9c1eb82c1004a 0x140c26484b50306) (w 0x5c02f800d0a22 0x8c008801300ba 0x43400e40018072 0x2140bf806d0166)) (q (w 0xbd4184806f00f2 0x12f432d814f05e6 0x15fc26c84ab0a9a 0x421485850b0e) (w 0x342888183004a 0x60118011002e 0x400881b10efd 0x6c42cf81e6801b))) (q (q (w 0x17f400085f5014a 0x15d42a08011001a 0x4400081b10812 0x3400885fd06b6) (w 0x5c0d88044801b 0x4401280010062 0x360a48001801a 0xc3c0a380510af9)) (q (w 0x41fd81f303e2 0x4e0c384288023 0x5e30880f70065 0xa4433c83030c05) (w 0x33c204867b0ade 0x5e3978016803b 0xc240d382af00a9 0x1a9c25c816104e6)))) (q (q (q (w 0x1c7c2b685770c76 0xd840dd80170582 0x7fc18480c6802f 0x191428380f903fa) (w 0x10342b686a70aea 0x93415787948047 0x13fc00a81df03de 0xa5c023802d0a16)) (q (w 0x3ec26d80d5052a 0x2a418083ab0046 0x19e400b801d0582 0x1a9c2ba85070ade) (w 0x561b0840d0ada 0x11c260806b0111 0x763e48620802f 0x4943b082970841))) (q (q (w 0xdc1398309055e 0x18ec35380b70f0e 0x10242b7856d0cf2 0x72011c0150daa) (w 0xd2c206856d0c76 0x5401180f108ba 0x417b8104802b 0x192405d8612803b)) (q (w 0x8e34380e30106 0x10c0348053012d 0x19e43358423030a 0x15bc2b68297052a) (w 0xb61b084090cf6 0xb422686f70c3d 0xce37b8100805b 0x41fe841104cd)))))) (q (q (q (q (q (w 0xb3c16b85e2806f 0xe623a839b0a0a 0x47403580370dfe 0x5e403184c30066) (w 0x18ec25c8423030a 0xa5c14882950cf2 0x15bc2b68577051a 0xd840dd84090cf6)) (q (w 0x4a022c015005a 0xa8c2824013852e 0x54c01440518332 0x2c11282d704d6) (w 0xff428282cf079a 0x29c08e84750736 0x2e00081930866 0x11d400584390189))) (q (q (w 0x421980a700be 0xba405c80368017 0x34c11480ea8053 0x5cc00180930122) (w 0x6640d9815f02ea 0x1d7c00580290072 0x134423a828d083e 0x15dc25c856d0c76)) (q (w 0x4741b0840d0ade 0xe0008433014e 0x2e40e6841102b1 0xa401c843905ca) (w 0x10342bb84b908ea 0x29c08e805f06c2 0x1412005c0010866 0x73a014c47505a6)))) (q (q (q (w 0x55c13080290872 0x5043da811f000a 0x5e4005829d053e 0x10cc05380030852) (w 0x19e4019805f00ee 0xd84022840d0ade 0xb400a839b08ea 0x46a001c00107fa)) (q (w 0x1b1c027867b0522 0x61400b40058006 0x28c33d809d052a 0x15b431d82c10376) (w 0x1420685770972 0x186a002c0030d8e 0x15bc002845d086a 0xe00186c7081a))) (q (q (w 0xc0c002c6f70c09 0xc204856f0cf2 0x1184002400b86c2 0x185a001c0030016) (w 0x40c1c186390fa6 0x1c4010805900ae 0x1fc00d82670142 0x1f400e82770082)) (q (w 0xfec1b180c3028e 0x32c00f40058002 0x640028113053a 0xd8c00e804100fe) (w 0x1600082770326 0x96c0f883f1025d 0x1433d828d04d6 0x1f41fd82f7083a))))) (q (q (q (q (w 0x74020807f0032 0xc13b819306c6 0x15b4353866b002a 0x99a002c0010812) (w 0x4b4146805b0072 0x11d4058867b01fa 0xfec17b80050806 0x10403f801900fa)) (q (w 0x9dc0c98363003a 0x160008003002a 0x25407781f70199 0x2ac0b181f104ea) (w 0x37414e80cb04d6 0x1fc00c807d07f6 0x64c1b1801d0082 0x111a005c00104ee))) (q (q (w 0x3f402b805b014e 0x2c20180178162 0x112c2b6863b0d4e 0x1fc00c8005081a) (w 0xbdc13b81930082 0x540018363003a 0x11d400b40058002 0x41b182f70806)) (q (w 0x161b080048017 0x100c09781f70411 0xc4c07381e90046 0x141c17b83fb062a) (w 0xd8402784090aea 0x40028003002a 0x6e03983ea802f 0x6403e801104d5)))) (q (q (q (w 0x108c14681790036 0x19e41fd80170cf6 0xd8402784090ade 0x4600080050006) (w 0x1f4135811104cd 0xa340bc801b0032 0x19e4008867b0846 0xfec02784090ade)) (q (w 0x4002800306c2 0x11c0608160800b 0x15b431d81850232 0x108c33d8295052e) (w 0xd84206856f0cf2 0x124261806a8023 0xabc0928089002f 0x6ec00982730612))) (q (q (w 0x18ec2b786790582 0x15dc25c856d0d4e 0x161b08005081a 0xd8c1cd802f004d) (w 0x1340d880cf08c2 0xbdc00280110896 0xea001c0150006 0x24c24f80750706)) (q (w 0x3cc0fb809f011a 0xc243dd80c101de 0x5840b181bf04ea 0x162a3863b0d4e) (w 0xe240fd82450229 0x5a008c1bf055e 0x19a00ac125015e 0x200bc13701ea))))))))) (q (q (q (q (q (w 0x34072401b87fa 0x7e03f8000801b 0x2010c1930001 0x26c00040238402) (w 0x600c80008053 0x7c01481c90045 0xc402580d68033 0x8e0018106803f)) (q (w 0x1c12014c0030255 0x3b4011842500a2 0xc2016c0030052 0xc076802d001e) (w 0x4005812a801f 0xd8c00c82770042 0x60018023001e 0xf401882bf01ad))) (q (q (w 0x2e0018001019e 0xf4004837b04dd 0xe6c37481f70006 0x3c067800b0806) (w 0x7a004c0010046 0x190a005c0030002 0x9ac340858f0546 0x11cc374802707ce)) (q (w 0xa7400584030736 0x6400080310012 0x3c17b8363003a 0x600180230036) (w 0x2600080030049 0x2e01484030045 0xc07682b30e09 0xa5c3c3803500ca)))) (q (q (q (w 0x241c583890842 0xc07684aa801f 0xea007c00f0b0a 0x152c14b85110612) (w 0x3c25582e103c2 0xdd2007c00301da 0x14aa00cc2f5021e 0x6e03280c10566)) (q (w 0xe2c1c48043008e 0x760048295052e 0x139400fc0150111 0x962c28021896e) (w 0xb040dd801d0f0e 0x2414b83890056 0x22013c0010006 0x23c00a40298a6a))) (q (q (w 0x139425e82890112 0x16142bf836f096e 0xc4013842105c2 0xe2401582c10052) (w 0x9e00080030012 0xb6091816f0849 0x4600482110021 0x6c00680f5091d)) (q (w 0x10c02382f5098a 0x108c3c3802d00c2 0x94008800f0602 0xa5c14a848d0022) (w 0xc013802b0582 0x5da006c0090002 0xacc1b880d9030e 0x4dc05e82870512))))) (q (q (q (q (w 0xfc17082f30f22 0xec42bf84bd09da 0x161c2a680190a82 0x24013800d0842) (w 0x341af8008801b 0x342318008801b 0x13c41408176801f 0x3420f84ab0e0a)) (q (w 0x5dc0d480068033 0x13c2003c00302e6 0xbcc17a80070042 0xa5c00e810b0032) (w 0x3c1c58011083e 0x66004800d0052 0x12cc2718013003d 0x4400281e10afe))) (q (q (w 0x40058029001e 0xc06f40018046 0x22404c80148007 0x3c25b84e5010e) (w 0xc14440058052 0xbcc1c5801906de 0x1428f800105ea 0x302005c0090022)) (q (w 0x1c0ba810b0296 0x1e006841f0006 0x2600481a7002d 0x10a4159818501b1) (w 0xc0038289050e 0x1614009800b0012 0xbd400284f10a3e 0x8800105e6)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h2 h12 h20 h27 h29 h36 h41 h43 h44 h45 h53 h54 h58 h59 h62 h106
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u11 := (R u43 (R u27 (R u12 Z484 12) 27) 43)
  have u76 := (R u12 Z527 12)
  have u84 := (R u20 Z951 20)
  have u91 := (R u27 Z1322 27)
  have u28 := (R u27 (R u20 (R u12 Z1383 12) 20) 27)
  have u93 := (R u29 Z1428 29)
  have u100 := (R u36 Z1799 36)
  have u42 := (R u106 Z2117 106)
  have u107 := (R u43 Z2170 43)
  have u109 := (R u45 Z2276 45)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u29 (R u27 Z1229 27) 29) 57)
  have good : Claims4 f s2478443 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1784,(R u121 Z3027 121),Z4062⟩,⟨(R Z468 u76 76),(R u45 Z2280 45),Z3317,(R Z468 u76 76)⟩,⟨(R u20 Z964 20),Z2541,Z3652,(R u20 Z964 20)⟩,⟨(R u29 Z1487 29),(R (R Z2804 u117 117) u126 126),Z3874,(R u29 Z1487 29)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u70 Z1947 70),(R u62 (R (R (R Z3179 u54 54) u58 58) u61 61) 62),Z4154⟩,⟨(R u70 Z668 70),(R (R Z2379 u109 109) u126 126),Z3376,(R u70 Z668 70)⟩,⟨(R u70 Z1103 70),Z2597,Z3756,(R u70 Z1103 70)⟩,⟨(R u27 Z1540 27),Z2840,Z3908,(R u27 Z1540 27)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z2005,Z3259,(R u70 (R Z280 u69 69) 70)⟩,⟨(R u12 Z752 12),Z2435,Z3470,(R u12 Z752 12)⟩,⟨Z1204,(R u20 Z2651 20),Z3789,Z1204⟩,⟨(R Z1610 u28 28),Z2891,Z3965,(R Z1610 u28 28)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u106 Z2156 106),(R u62 Z3277 62),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u20 Z858 20),Z2483,Z3572,(R u20 Z858 20)⟩,⟨(R (R (R u27 (R (R Z1345 u11 11) u25 25) 27) u28 28) u59 59),(R u36 (R u20 Z2667 20) 36),Z3835,(R (R (R u27 (R (R Z1345 u11 11) u25 25) 27) u28 28) u59 59)⟩,⟨(R u1 Z1659 1),(R u121 Z2937 121),Z4001,(R u1 Z1659 1)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u36 (R Z1823 u4 4) 36) u44 44),(R (R (R Z3074 u28 28) u58 58) u59 59),Z4098⟩,⟨(R (R (R u12 (R (R Z552 u4 4) u11 11) 12) u28 28) u44 44),(R (R u45 (R Z2301 u41 41) 45) u61 61),Z3321,(R (R (R u12 (R (R Z552 u4 4) u11 11) 12) u28 28) u44 44)⟩,⟨(R (R u20 (R Z977 u4 4) 20) u28 28),Z2570,Z3683,(R (R u20 (R Z977 u4 4) 20) u28 28)⟩,⟨(R u62 Z1494 62),(R u53 Z2809 53),Z3878,(R u62 Z1494 62)⟩⟩,⟨⟨(R u6 Z256 6),Z1958,(R u62 (R (R (R Z3183 u54 54) u58 58) u61 61) 62),Z4164⟩,⟨(R u70 Z679 70),(R u43 Z2387 43),Z3385,(R u70 Z679 70)⟩,⟨(R u71 Z1142 71),(R Z2618 u59 59),Z3761,(R u71 Z1142 71)⟩,⟨(R u29 (R u27 Z1546 27) 29),(R Z2858 u117 117),Z3928,(R u29 (R u27 Z1546 27) 29)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u36 Z2023 36),Z3263,(R u7 (R Z298 u5 5) 7)⟩,⟨Z775,(R Z2460 u44 44),Z3509,Z775⟩,⟨Z1269,(R u36 Z2655 36),Z3803,Z1269⟩,⟨Z1617,Z2907,Z3971,Z1617⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u106 Z2167 106),Z3281,(R u71 (R u70 Z344 70) 71)⟩,⟨Z889,Z2487,Z3578,Z889⟩,⟨(R (R (R Z1422 u76 76) u84 84) u91 91),Z2684,Z3841,(R (R (R Z1422 u76 76) u84 84) u91 91)⟩,⟨Z1693,(R u121 Z2941 121),Z4007,Z1693⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u53 (R u45 Z1866 45) 53),Z3090,Z4141⟩,⟨(R u45 (R u29 Z596 29) 45),(R u62 (R u45 Z2332 45) 62),Z3333,(R u45 (R u29 Z596 29) 45)⟩,⟨(R (R (R Z1055 u69 69) u93 93) u117 117),Z2586,Z3718,(R (R (R Z1055 u69 69) u93 93) u117 117)⟩,⟨Z1518,Z2815,Z3882,Z1518⟩⟩,⟨⟨(R u70 Z272 70),(R u7 Z1978 7),(R (R Z3233 u59 59) u61 61),(R u70 Z272 70)⟩,⟨(R u7 Z706 7),(R u45 (R u43 Z2394 43) 45),Z3408,(R u7 Z706 7)⟩,⟨(R u71 Z1156 71),Z2643,Z3776,(R u71 Z1156 71)⟩,⟨(R u27 Z1553 27),(R Z2881 u54 54),Z3940,(R u27 Z1553 27)⟩⟩,⟨⟨(R u71 Z308 71),Z2051,(R u62 Z3267 62),(R u71 Z308 71)⟩,⟨(R u1 Z802 1),Z2464,Z3539,(R u1 Z802 1)⟩,⟨(R (R (R Z1293 u25 25) u28 28) u58 58),(R u36 Z2659 36),Z3826,(R (R (R Z1293 u25 25) u28 28) u58 58)⟩,⟨Z1624,Z2911,Z3977,Z1624⟩⟩,⟨⟨Z417,(R (R u43 (R (R Z2192 u11 11) u41 41) 43) u44 44),Z3297,Z417⟩,⟨(R u20 Z899 20),(R u57 (R u53 Z2499 53) 57),Z3593,(R u20 Z899 20)⟩,⟨(R u29 Z1442 29),(R u53 Z2719 53),Z3860,(R u29 Z1442 29)⟩,⟨(R u106 Z1727 106),(R u121 Z2945 121),Z4013,(R u106 Z1727 106)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u6 Z1920 6),Z3100,Z4147⟩,⟨(R u6 Z644 6),(R u62 Z2343 62),Z3341,(R u6 Z644 6)⟩,⟨(R u6 Z1071 6),Z2591,Z3724,(R u6 Z1071 6)⟩,⟨Z1534,(R u53 Z2821 53),Z3897,Z1534⟩⟩,⟨⟨(R u70 Z276 70),(R u71 Z1994 71),Z3253,(R u70 Z276 70)⟩,⟨Z739,Z2416,Z3437,Z739⟩,⟨(R u20 Z1176 20),Z2647,Z3783,(R u20 Z1176 20)⟩,⟨(R (R Z1586 u91 91) u93 93),(R Z2885 u54 54),Z3953,(R (R Z1586 u91 91) u93 93)⟩⟩,⟨⟨(R u71 Z312 71),(R u121 (R u106 Z2100 106) 121),Z3271,(R u71 Z312 71)⟩,⟨Z845,Z2470,Z3566,Z845⟩,⟨Z1318,(R u36 (R u20 Z2663 20) 36),Z3830,Z1318⟩,⟨Z1637,(R u121 Z2932 121),Z3989,Z1637⟩⟩,⟨⟨(R u12 Z433 12),(R (R u43 (R (R Z2196 u11 11) u41 41) 43) u59 59),Z3307,(R u12 Z433 12)⟩,⟨(R u27 Z916 27),(R u121 Z2522 121),Z3617,(R u27 Z916 27)⟩,⟨Z1481,(R (R (R u53 Z2725 53) u54 54) u61 61),Z3864,Z1481⟩,⟨(R u43 (R u36 Z1748 36) 43),(R u121 (R u106 Z2980 106) 121),Z4056,(R u43 (R u36 Z1748 36) 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1794 u100 100) u107 107),(R u121 Z3036 121),Z4094⟩,⟨(R (R (R Z524 u76 76) u91 91) u107 107),(R u45 Z2291 45),Z3318,(R (R (R Z524 u76 76) u91 91) u107 107)⟩,⟨(R (R u20 (R Z972 u4 4) 20) u28 28),(R (R Z2562 u54 54) u58 58),Z3653,(R (R u20 (R Z972 u4 4) 20) u28 28)⟩,⟨(R u62 (R u29 Z1488 29) 62),Z2806,Z3875,(R u62 (R u29 Z1488 29) 62)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u70 Z1949 70),(R u62 (R (R (R Z3180 u54 54) u58 58) u61 61) 62),Z4155⟩,⟨(R u70 Z670 70),Z2382,Z3378,(R u70 Z670 70)⟩,⟨(R u7 Z1122 7),Z2604,Z3758,(R u7 Z1122 7)⟩,⟨(R u27 Z1541 27),Z2841,Z3914,(R u27 Z1541 27)⟩⟩,⟨⟨(R u7 Z285 7),(R u36 Z2016 36),Z3260,(R u7 Z285 7)⟩,⟨(R u12 Z758 12),Z2444,Z3472,(R u12 Z758 12)⟩,⟨(R Z1210 u84 84),Z2652,Z3791,(R Z1210 u84 84)⟩,⟨(R Z1613 u28 28),Z2897,Z3966,(R Z1613 u28 28)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u106 Z2158 106),(R u62 Z3278 62),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u20 Z860 20),Z2484,Z3574,(R u20 Z860 20)⟩,⟨(R (R (R u27 (R (R Z1346 u11 11) u25 25) 27) u28 28) u59 59),Z2674,Z3837,(R (R (R u27 (R (R Z1346 u11 11) u25 25) 27) u28 28) u59 59)⟩,⟨(R u65 Z1670 65),(R u121 Z2938 121),Z4002,(R u65 Z1670 65)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u36 (R Z1824 u4 4) 36) u44 44),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59),Z4099⟩,⟨(R (R (R u12 (R Z553 u4 4) 12) u28 28) u44 44),(R (R u45 (R Z2302 u41 41) 45) u61 61),Z3323,(R (R (R u12 (R Z553 u4 4) 12) u28 28) u44 44)⟩,⟨(R u53 (R u29 Z1013 29) 53),Z2573,Z3690,(R u53 (R u29 Z1013 29) 53)⟩,⟨(R u62 Z1496 62),(R u53 Z2810 53),Z3879,(R u62 Z1496 62)⟩⟩,⟨⟨(R u6 Z257 6),(R u7 Z1965 7),Z3211,Z4166⟩,⟨Z682,(R u43 Z2388 43),Z3386,Z682⟩,⟨(R u71 Z1146 71),(R Z2619 u59 59),Z3762,(R u71 Z1146 71)⟩,⟨(R u29 (R u27 Z1547 27) 29),Z2859,Z3932,(R u29 (R u27 Z1547 27) 29)⟩⟩,⟨⟨(R u71 Z301 71),(R u36 Z2028 36),Z3264,(R u71 Z301 71)⟩,⟨Z781,(R Z2461 u44 44),Z3510,Z781⟩,⟨(R (R Z1290 u25 25) u28 28),(R u20 Z2656 20),Z3805,(R (R Z1290 u25 25) u28 28)⟩,⟨Z1618,Z2908,Z3972,Z1618⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u106 Z2168 106),Z3284,(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z892 u84 84),Z2488,Z3579,(R Z892 u84 84)⟩,⟨(R (R (R Z1425 u76 76) u84 84) u91 91),(R (R Z2696 u84 84) u100 100),Z3854,(R (R (R Z1425 u76 76) u84 84) u91 91)⟩,⟨(R u36 Z1696 36),(R u121 Z2942 121),Z4008,(R u36 Z1696 36)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u53 (R u45 Z1869 45) 53),Z3095,Z4143⟩,⟨(R u45 (R u29 Z599 29) 45),(R u45 Z2333 45),Z3335,(R u45 (R u29 Z599 29) 45)⟩,⟨(R u6 Z1060 6),Z2588,Z3719,(R u6 Z1060 6)⟩,⟨Z1519,(R u53 Z2817 53),Z3883,Z1519⟩⟩,⟨⟨(R u70 Z273 70),Z1979,(R (R Z3234 u59 59) u61 61),(R u70 Z273 70)⟩,⟨(R u71 Z720 71),(R u45 (R u43 Z2395 43) 45),Z3432,(R u71 Z720 71)⟩,⟨Z1158,Z2644,Z3778,Z1158⟩,⟨Z1569,(R Z2882 u54 54),Z3941,Z1569⟩⟩,⟨⟨(R u71 Z309 71),(R Z2059 u100 100),(R u62 Z3268 62),(R u71 Z309 71)⟩,⟨(R u1 Z804 1),Z2465,Z3546,(R u1 Z804 1)⟩,⟨Z1307,(R u20 Z2660 20),Z3827,Z1307⟩,⟨Z1626,(R (R (R (R u57 (R (R Z2929 u25 25) u41 41) 57) u58 58) u59 59) u61 61),Z3978,Z1626⟩⟩,⟨⟨Z421,(R (R (R u43 (R (R Z2193 u11 11) u41 41) 43) u44 44) u59 59),Z3298,Z421⟩,⟨(R u27 (R u20 Z900 20) 27),(R u57 (R u53 Z2505 53) 57),Z3614,(R u27 (R u20 Z900 20) 27)⟩,⟨(R (R u29 (R Z1450 u25 25) 29) u61 61),(R (R (R u53 Z2721 53) u54 54) u61 61),Z3861,(R (R u29 (R Z1450 u25 25) 29) u61 61)⟩,⟨(R u106 Z1736 106),(R u121 Z2974 121),Z4014,(R u106 Z1736 106)⟩⟩⟩,⟨⟨⟨Z88,(R u70 Z1938 70),Z3101,Z4149⟩,⟨(R u6 Z651 6),(R u62 Z2345 62),Z3372,(R u6 Z651 6)⟩,⟨(R u70 Z1099 70),Z2592,Z3733,(R u70 Z1099 70)⟩,⟨(R u29 (R u27 Z1535 27) 29),Z2837,Z3898,(R u29 (R u27 Z1535 27) 29)⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z2002 71),Z3256,(R u70 Z277 70)⟩,⟨(R u12 Z745 12),Z2418,Z3439,(R u12 Z745 12)⟩,⟨(R u20 Z1181 20),Z2648,Z3784,(R u20 Z1181 20)⟩,⟨Z1587,Z2886,Z3954,Z1587⟩⟩,⟨⟨(R u71 Z313 71),(R u106 Z2145 106),Z3274,(R u71 Z313 71)⟩,⟨(R u20 Z847 20),Z2472,Z3568,(R u20 Z847 20)⟩,⟨Z1319,(R u36 Z2664 36),Z3831,Z1319⟩,⟨Z1638,(R u121 Z2934 121),Z3990,Z1638⟩⟩,⟨⟨(R u106 Z454 106),(R u106 Z2261 106),Z3308,(R u106 Z454 106)⟩,⟨Z937,(R u121 Z2523 121),Z3619,Z937⟩,⟨(R u29 Z1482 29),Z2791,Z3866,(R u29 Z1482 29)⟩,⟨(R u43 (R u36 Z1751 36) 43),(R u121 Z2981 121),Z4057,(R u43 (R u36 Z1751 36) 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u36 Z1800 36),Z3052,Z4095⟩,⟨(R (R (R Z525 u76 76) u91 91) u107 107),(R (R u45 (R Z2297 u41 41) 45) u61 61),Z3319,(R (R (R Z525 u76 76) u91 91) u107 107)⟩,⟨(R (R u20 (R Z975 u4 4) 20) u28 28),(R (R Z2563 u54 54) u58 58),Z3654,(R (R u20 (R Z975 u4 4) 20) u28 28)⟩,⟨(R u62 (R u29 Z1490 29) 62),(R u53 Z2807 53),Z3876,(R u62 (R u29 Z1490 29) 62)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u70 Z1950 70),(R u62 (R (R Z3181 u58 58) u61 61) 62),Z4157⟩,⟨(R u70 Z674 70),(R u45 (R u43 Z2383 43) 45),Z3382,(R u70 Z674 70)⟩,⟨(R u7 Z1127 7),(R Z2615 u59 59),Z3759,(R u7 Z1127 7)⟩,⟨Z1544,Z2849,Z3924,Z1544⟩⟩,⟨⟨(R u7 Z286 7),(R u36 Z2017 36),Z3261,(R u7 Z286 7)⟩,⟨Z763,(R Z2456 u44 44),Z3495,Z763⟩,⟨(R u121 Z1251 121),(R u36 Z2653 36),Z3792,(R u121 Z1251 121)⟩,⟨Z1614,Z2901,Z3967,Z1614⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u106 Z2164 106),(R u62 Z3279 62),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z870 u2 2),Z2485,Z3575,(R Z870 u2 2)⟩,⟨(R (R (R u27 (R Z1347 u11 11) 27) u28 28) u59 59),Z2675,Z3839,(R (R (R u27 (R Z1347 u11 11) 27) u28 28) u59 59)⟩,⟨(R u65 Z1673 65),(R u121 Z2939 121),Z4003,(R u65 Z1673 65)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u36 (R Z1825 u4 4) 36) u44 44),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4101⟩,⟨(R u45 Z587 45),Z2329,Z3328,(R u45 Z587 45)⟩,⟨(R u53 (R u29 Z1019 29) 53),Z2579,Z3696,(R u53 (R u29 Z1019 29) 53)⟩,⟨(R u62 Z1497 62),Z2811,Z3880,(R u62 Z1497 62)⟩⟩,⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),(R u7 Z1976 7),Z3231,(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,⟨Z686,Z2392,Z3390,Z686⟩,⟨(R u71 Z1153 71),Z2641,Z3763,(R u71 Z1153 71)⟩,⟨(R u29 Z1549 29),Z2879,Z3934,(R u29 Z1549 29)⟩⟩,⟨⟨(R u71 Z302 71),Z2035,(R u62 Z3265 62),(R u71 Z302 71)⟩,⟨(R Z786 u76 76),Z2462,Z3512,(R Z786 u76 76)⟩,⟨(R (R (R Z1291 u25 25) u28 28) u58 58),(R u36 (R u20 Z2657 20) 36),Z3806,(R (R (R Z1291 u25 25) u28 28) u58 58)⟩,⟨Z1619,Z2909,Z3973,Z1619⟩⟩,⟨⟨(R u1 Z373 1),(R u106 Z2169 106),Z3295,(R u1 Z373 1)⟩,⟨(R Z894 u84 84),(R u57 Z2490 57),Z3589,(R Z894 u84 84)⟩,⟨(R (R (R Z1426 u76 76) u84 84) u91 91),(R (R Z2699 u84 84) u100 100),Z3858,(R (R (R Z1426 u76 76) u84 84) u91 91)⟩,⟨(R u36 Z1705 36),(R u121 Z2943 121),Z4009,(R u36 Z1705 36)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z1903 u69 69) u109 109) u117 117),Z3098,Z4144⟩,⟨Z607,(R u62 (R u45 Z2337 45) 62),Z3337,Z607⟩,⟨(R u6 Z1063 6),Z2589,Z3721,(R u6 Z1063 6)⟩,⟨(R (R Z1531 u93 93) u126 126),(R u53 Z2819 53),Z3884,(R (R Z1531 u93 93) u126 126)⟩⟩,⟨⟨(R u70 Z274 70),(R u71 Z1991 71),Z3247,(R u70 Z274 70)⟩,⟨(R u71 Z732 71),(R u45 Z2396 45),Z3433,(R u71 Z732 71)⟩,⟨Z1163,Z2645,Z3780,Z1163⟩,⟨Z1570,(R Z2883 u54 54),Z3947,Z1570⟩⟩,⟨⟨(R u71 Z310 71),(R Z2060 u100 100),Z3269,(R u71 Z310 71)⟩,⟨(R u1 Z808 1),Z2466,Z3563,(R u1 Z808 1)⟩,⟨Z1316,(R u36 Z2661 36),Z3828,Z1316⟩,⟨Z1634,(R u121 Z2930 121),Z3983,Z1634⟩⟩,⟨⟨(R u12 Z422 12),(R (R (R u43 (R (R Z2194 u11 11) u41 41) 43) u44 44) u59 59),Z3299,(R u12 Z422 12)⟩,⟨(R u27 (R u20 Z903 20) 27),(R u57 (R u53 Z2506 53) 57),Z3615,(R u27 (R u20 Z903 20) 27)⟩,⟨(R (R u29 (R Z1451 u25 25) 29) u61 61),(R (R (R u53 Z2722 53) u54 54) u61 61),Z3862,(R (R u29 (R Z1451 u25 25) 29) u61 61)⟩,⟨(R Z1742 u100 100),(R u121 (R u106 Z2975 106) 121),Z4050,(R Z1742 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u70 Z1944 70),(R (R (R (R Z3155 u93 93) u109 109) u117 117) u126 126),Z4150⟩,⟨(R u6 Z653 6),(R u106 Z2366 106),Z3373,(R u6 Z653 6)⟩,⟨(R u70 Z1100 70),Z2593,Z3735,(R u70 Z1100 70)⟩,⟨(R u29 Z1538 29),Z2838,Z3901,(R u29 Z1538 29)⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z2003 71),Z3257,(R u70 Z278 70)⟩,⟨(R u12 Z746 12),(R (R Z2430 u107 107) u109 109),Z3456,(R u12 Z746 12)⟩,⟨Z1187,Z2649,Z3786,Z1187⟩,⟨Z1595,Z2887,Z3963,Z1595⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u106 Z2154 106),(R u62 Z3275 62),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u20 Z849 20),Z2473,Z3569,(R u20 Z849 20)⟩,⟨Z1320,(R u20 Z2665 20),Z3832,Z1320⟩,⟨Z1639,(R u121 Z2935 121),Z3999,Z1639⟩⟩,⟨⟨(R u106 Z457 106),(R (R (R Z2274 u76 76) u100 100) u107 107),Z3309,(R u106 Z457 106)⟩,⟨(R (R Z945 u84 84) u91 91),(R u121 Z2528 121),Z3620,(R (R Z945 u84 84) u91 91)⟩,⟨(R u62 (R u29 Z1485 29) 62),Z2792,Z3868,(R u62 (R u29 Z1485 29) 62)⟩,⟨(R u43 (R u36 Z1754 36) 43),(R u121 (R u106 Z2982 106) 121),Z4059,(R u43 (R u36 Z1754 36) 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u36 Z1811 36),(R (R (R Z3073 u44 44) u58 58) u59 59),Z4096⟩,⟨(R (R (R u12 (R (R Z551 u4 4) u11 11) 12) u28 28) u44 44),(R (R u45 (R Z2299 u41 41) 45) u61 61),Z3320,(R (R (R u12 (R (R Z551 u4 4) u11 11) 12) u28 28) u44 44)⟩,⟨(R (R u20 (R Z976 u4 4) 20) u28 28),(R (R Z2566 u54 54) u58 58),Z3656,(R (R u20 (R Z976 u4 4) 20) u28 28)⟩,⟨(R u62 (R u29 Z1491 29) 62),(R u53 Z2808 53),Z3877,(R u62 (R u29 Z1491 29) 62)⟩⟩,⟨⟨(R u6 Z255 6),(R u70 Z1951 70),(R u62 (R (R Z3182 u54 54) u61 61) 62),Z4162⟩,⟨(R u70 Z676 70),(R u45 Z2385 45),Z3384,(R u70 Z676 70)⟩,⟨Z1132,(R Z2616 u59 59),Z3760,Z1132⟩,⟨(R u29 (R u27 Z1545 27) 29),Z2850,Z3926,(R u29 (R u27 Z1545 27) 29)⟩⟩,⟨⟨(R u7 Z287 7),(R u36 Z2022 36),Z3262,(R u7 Z287 7)⟩,⟨Z769,(R Z2458 u44 44),Z3508,Z769⟩,⟨(R u121 Z1252 121),(R u20 Z2654 20),Z3801,(R u121 Z1252 121)⟩,⟨Z1616,Z2906,Z3968,Z1616⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u106 Z2166 106),(R u62 Z3280 62),(R u71 (R u70 Z343 70) 71)⟩,⟨Z880,Z2486,Z3577,Z880⟩,⟨Z1414,Z2678,Z3840,Z1414⟩,⟨(R u65 Z1676 65),(R u121 Z2940 121),Z4004,(R u65 Z1676 65)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u53 (R u45 Z1860 45) 53),(R (R (R Z3078 u28 28) u44 44) u58 58),Z4140⟩,⟨(R u45 (R u29 Z590 29) 45),(R u45 Z2331 45),Z3331,(R u45 (R u29 Z590 29) 45)⟩,⟨(R u53 (R u29 Z1022 29) 53),Z2583,Z3716,(R u53 (R u29 Z1022 29) 53)⟩,⟨(R u62 Z1500 62),Z2814,Z3881,(R u62 Z1500 62)⟩⟩,⟨⟨(R u70 Z271 70),(R u7 Z1977 7),(R (R Z3232 u59 59) u61 61),(R u70 Z271 70)⟩,⟨(R u7 Z694 7),(R u45 (R u43 Z2393 43) 45),Z3401,(R u7 Z694 7)⟩,⟨(R u71 Z1155 71),Z2642,Z3775,(R u71 Z1155 71)⟩,⟨(R u29 Z1550 29),(R Z2880 u54 54),Z3938,(R u29 Z1550 29)⟩⟩,⟨⟨(R u71 Z303 71),Z2045,(R u62 Z3266 62),(R u71 Z303 71)⟩,⟨(R u1 Z795 1),Z2463,Z3515,(R u1 Z795 1)⟩,⟨(R (R (R Z1292 u25 25) u28 28) u58 58),Z2658,Z3823,(R (R (R Z1292 u25 25) u28 28) u58 58)⟩,⟨Z1620,Z2910,Z3974,Z1620⟩⟩,⟨⟨(R (R (R Z391 u11 11) u25 25) u41 41),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3296,(R (R (R Z391 u11 11) u25 25) u41 41)⟩,⟨Z898,(R u57 (R u53 Z2493 53) 57),Z3591,Z898⟩,⟨(R u29 Z1430 29),(R u53 Z2712 53),Z3859,(R u29 Z1430 29)⟩,⟨(R (R Z1718 u2 2) u42 42),(R u121 Z2944 121),Z4010,(R (R Z1718 u2 2) u42 42)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u6 Z1918 6),Z3099,Z4146⟩,⟨(R (R (R Z631 u69 69) u93 93) u109 109),(R u62 (R u45 Z2339 45) 62),Z3339,(R (R (R Z631 u69 69) u93 93) u109 109)⟩,⟨(R u6 Z1069 6),Z2590,Z3722,(R u6 Z1069 6)⟩,⟨(R (R Z1532 u93 93) u126 126),(R u53 Z2820 53),Z3885,(R (R Z1532 u93 93) u126 126)⟩⟩,⟨⟨(R u70 Z275 70),(R u71 Z1993 71),Z3251,(R u70 Z275 70)⟩,⟨Z735,(R u45 Z2398 45),Z3434,Z735⟩,⟨(R u20 Z1170 20),Z2646,Z3782,(R u20 Z1170 20)⟩,⟨(R (R Z1581 u91 91) u93 93),Z2884,Z3948,(R (R Z1581 u91 91) u93 93)⟩⟩,⟨⟨(R u71 Z311 71),(R u121 (R u106 Z2098 106) 121),Z3270,(R u71 Z311 71)⟩,⟨(R u65 Z821 65),Z2468,Z3564,(R u65 Z821 65)⟩,⟨Z1317,(R u20 Z2662 20),Z3829,Z1317⟩,⟨Z1636,(R u121 Z2931 121),Z3984,Z1636⟩⟩,⟨⟨(R u12 Z424 12),(R (R (R u43 (R Z2195 u11 11) 43) u44 44) u59 59),Z3300,(R u12 Z424 12)⟩,⟨(R u27 (R u20 Z907 20) 27),(R u121 Z2516 121),Z3616,(R u27 (R u20 Z907 20) 27)⟩,⟨(R (R u29 (R Z1453 u25 25) 29) u61 61),(R (R (R u53 Z2724 53) u54 54) u61 61),Z3863,(R (R u29 (R Z1453 u25 25) 29) u61 61)⟩,⟨Z1746,(R u121 Z2976 121),Z4055,Z1746⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u70 Z1946 70),(R u62 Z3174 62),Z4152⟩,⟨Z656,(R u106 Z2368 106),Z3375,Z656⟩,⟨(R u70 Z1102 70),Z2594,Z3737,(R u70 Z1102 70)⟩,⟨(R u27 Z1539 27),Z2839,Z3902,(R u27 Z1539 27)⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z2004 71),Z3258,(R u70 Z279 70)⟩,⟨(R u12 Z751 12),(R (R Z2434 u107 107) u109 109),Z3469,(R u12 Z751 12)⟩,⟨Z1198,(R u36 Z2650 36),Z3787,Z1198⟩,⟨(R Z1609 u28 28),Z2888,Z3964,(R Z1609 u28 28)⟩⟩,⟨⟨Z315,(R u106 Z2155 106),(R u62 Z3276 62),Z315⟩,⟨(R u20 Z856 20),Z2482,Z3570,(R u20 Z856 20)⟩,⟨(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),(R u36 (R u20 Z2666 20) 36),Z3833,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59)⟩,⟨(R u1 Z1644 1),(R u121 Z2936 121),Z4000,(R u1 Z1644 1)⟩⟩,⟨⟨(R u106 Z466 106),(R u45 Z2278 45),Z3310,(R u106 Z466 106)⟩,⟨(R u20 Z952 20),(R u121 Z2529 121),Z3635,(R u20 Z952 20)⟩,⟨(R u29 Z1486 29),(R (R Z2803 u117 117) u126 126),Z3873,(R u29 Z1486 29)⟩,⟨(R u43 Z1763 43),(R u121 Z3026 121),Z4060,(R u43 Z1763 43)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
