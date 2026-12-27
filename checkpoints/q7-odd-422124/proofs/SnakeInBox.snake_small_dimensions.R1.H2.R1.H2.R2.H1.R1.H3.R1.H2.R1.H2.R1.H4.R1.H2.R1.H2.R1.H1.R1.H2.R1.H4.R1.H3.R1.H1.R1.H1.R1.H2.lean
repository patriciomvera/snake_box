import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s1836921 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 14027432133) (lf 3375433) (lf 141838207991812)) (node (lf 12282159239) (lf 14564384981) (lf 138553498501216) (lf 12282159239)) (node (lf 1044931881915957412) (lf 1062975421309026468) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 103915996946589) (lf 2056419) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 9597689991) (lf 1712209) (lf 3473761) (lf 9597689991)) (node (lf 6936696433977169445004) (lf 14967070875) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11879702695) (lf 66527500509225) (lf 11879702695) (lf 11879702695)) (node (lf 140750240579760) (lf 16712130791) (lf 140750240579760) (lf 140750240579760))) (node (node (lf 13490004101) (lf 14698586323) (lf 3506553) (lf 13490004101)) (node (lf 1843361) (lf 9298167940976811278492) (lf 1843361) (lf 1843361)) (node (lf 16174686377) (lf 136904835670185) (lf 16174686377) (lf 16174686377)) (node (lf 1026937276964839556) (lf 141304224653533) (lf 1026937276964839556) (lf 1026937276964839556))) (node (node (lf 117110136283283) (lf 1540279456911376406) (lf 126455112319016) (lf 117110136283283)) (node (lf 100617059377319) (lf 106390194929471084095471648) (lf 100617059377319) (lf 100617059377319)) (node (lf 1107989974220161190) (lf 1648378493358686254) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 128107132035271) (lf 17249050865) (lf 128107132035271) (lf 128107132035271)))) (node (node (node (lf 4630585349) (lf 15906480325) (lf 3162443) (lf 4630585349)) (node (lf 14563942551) (lf 123709622493385) (lf 1867876) (lf 14563942551)) (node (lf 385069) (lf 1908841) (lf 385069) (lf 385069)) (node (lf 12819325111) (lf 1859763) (lf 12819325111) (lf 12819325111))) (node (node (lf 11208417415) (lf 62128917192721) (lf 3359079) (lf 11208417415)) (node (lf 8191210140627843104918) (lf 68725987057749) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16040583343) (lf 128108608659625) (lf 16040583343) (lf 16040583343)) (node (lf 1613893) (lf 16577781943) (lf 1613893) (lf 1613893))) (node (node (lf 918828892453732493) (lf 12544200349672429617172) (lf 3416479) (lf 918828892453732493)) (node (lf 99517145063557) (lf 53332690001999) (lf 99517145063557) (lf 99517145063557)) (node (lf 12550856883) (lf 9150666052579047833768) (lf 12550856883) (lf 12550856883)) (node (lf 118211393167559) (lf 1153060609606910140) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 14295408773) (lf 8191327264458147414166) (lf 1474612) (lf 14295408773)) (node (lf 127005875364007) (lf 9445746397716005191840) (lf 127005875364007) (lf 127005875364007)) (node (lf 31339772813353) (lf 111225898279995991999184976) (lf 31339772813353) (lf 31339772813353)) (node (lf 119310502109321) (lf 17248952545) (lf 119310502109321) (lf 119310502109321)))) (node (node (node (lf 13221568645) (lf 15906480269) (lf 3391829) (lf 13221568645)) (node (lf 118757994446996) (lf 14564368585) (lf 136355548954736) (lf 118757994446996)) (node (lf 7315267629) (lf 62129454243913) (lf 7315267629) (lf 7315267629)) (node (lf 12819226783) (lf 991317) (lf 12819226783) (lf 12819226783))) (node (node (lf 40134925950983) (lf 123709085556937) (lf 3309933) (lf 40134925950983)) (node (lf 53328528777233) (lf 123709890978005) (lf 53328528777233) (lf 53328528777233)) (node (lf 62125695639569) (lf 132506789388489) (lf 62125695639569) (lf 62125695639569)) (node (lf 125907840344261) (lf 140754200477928) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 96217938911367) (lf 990910679573217428) (lf 116558702215196) (lf 96217938911367)) (node (lf 125905692565637) (lf 1008928926708908190) (lf 125905692565637) (lf 125905692565637)) (node (lf 103366241173652) (lf 139104396091621) (lf 103366241173652) (lf 103366241173652)) (node (lf 1035941177416278150) (lf 2105473) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 1237015) (lf 1777753) (lf 125357748158536) (lf 1237015)) (node (lf 89464347826477860678565896) (lf 13134568226422339960868) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 16980091067) (lf 9445818464107210014896) (lf 16980091067) (lf 16980091067)) (node (lf 8560262142083443769480) (lf 3326211) (lf 8560262142083443769480) (lf 8560262142083443769480)))) (node (node (node (lf 13221666949) (lf 16040730831) (lf 3318163) (lf 13221666949)) (node (lf 837756402579759250) (lf 16711885001) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11611185293) (lf 57731273269289) (lf 11611185293) (lf 11611185293)) (node (lf 17248526513) (lf 1024053) (lf 17248526513) (lf 17248526513))) (node (node (lf 11342520455) (lf 132506252353737) (lf 3482023) (lf 11342520455)) (node (lf 10805829777) (lf 139103322218709) (lf 10805829777) (lf 10805829777)) (node (lf 16174686383) (lf 128108474212521) (lf 16174686383) (lf 16174686383)) (node (lf 117111747289221) (lf 16980599003) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 7748434236364146507923) (lf 1761367) (lf 136350046027806) (lf 7748434236364146507923)) (node (lf 1026919682362613892) (lf 53332689952801) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1396149973103861782) (lf 1135039063399366828) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 99135164195684672269221896) (lf 141304224751857) (lf 99135164195684672269221896) (lf 99135164195684672269221896))) (node (node (lf 14429642899) (lf 66526963769431) (lf 1736788) (lf 14429642899)) (node (lf 97318121808009) (lf 130307497435301) (lf 97318121808009) (lf 97318121808009)) (node (lf 12685058205) (lf 2056439) (lf 12685058205) (lf 12685058205)) (node (lf 1794253) (lf 3522857) (lf 1794253) (lf 1794253))))) (node (node (node (node (lf 1106053) (lf 14832771277) (lf 3424585) (lf 1106053)) (node (lf 14429642887) (lf 136904298930391) (lf 1835104) (lf 14429642887)) (node (lf 1044928033423917192) (lf 1062977070777794724) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 139100905971885) (lf 2056403) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 10134560903) (lf 62128917192781) (lf 3490145) (lf 10134560903)) (node (lf 8117414157133615939732) (lf 9224371956933029675162) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819243183) (lf 132506789404901) (lf 12819243183) (lf 12819243183)) (node (lf 140750240579744) (lf 16712130775) (lf 140750240579744) (lf 140750240579744))) (node (node (lf 13490069641) (lf 14295916691) (lf 3539321) (lf 13490069641)) (node (lf 1351717) (lf 9298167940976408625308) (lf 1351717) (lf 1351717)) (node (lf 12282405043) (lf 9150666052579048063176) (lf 12282405043) (lf 12282405043)) (node (lf 1630279) (lf 141304224522429) (lf 1630279) (lf 1630279))) (node (node (lf 12147990677) (lf 12617996333166656798742) (lf 131952670539816) (lf 12147990677)) (node (lf 96218610196615) (lf 106390194929471083827036192) (lf 96218610196615) (lf 96218610196615)) (node (lf 1107989974220161174) (lf 132507192058031) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 128106595147913) (lf 17249050849) (lf 128106595147913) (lf 128106595147913)))) (node (node (node (lf 4630814725) (lf 13758931085) (lf 3195211) (lf 4630814725)) (node (lf 14563860617) (lf 136904298930389) (lf 131956831289446) (lf 14563860617)) (node (lf 1433773) (lf 57731273498697) (lf 1433773) (lf 1433773)) (node (lf 12819325087) (lf 1728691) (lf 12819325087) (lf 12819325087))) (node (node (lf 13355901063) (lf 123709085573321) (lf 3408231) (lf 13355901063)) (node (lf 8191210140627843072142) (lf 53332555767837) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8781505959783715618958) (lf 136904835915977) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 46734412161093) (lf 2039929) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 918828892453707908) (lf 121510599237829) (lf 3383707) (lf 918828892453707908)) (node (lf 125906229469349) (lf 53332690001951) (lf 125906229469349) (lf 125906229469349)) (node (lf 1482805) (lf 1941613) (lf 1482805) (lf 1482805)) (node (lf 113812943986823) (lf 1153060609606779068) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 14295670933) (lf 9076798002144061571222) (lf 125356540198966) (lf 14295670933)) (node (lf 1035927981531652230) (lf 9445746396616225063072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 66524279136297) (lf 111225898279995991730552880) (lf 66524279136297) (lf 66524279136297)) (node (lf 128106595131529) (lf 1157563659344281824) (lf 128106595131529) (lf 128106595131529)))) (node (node (node (lf 11074117765) (lf 8707854109071898083468) (lf 3359063) (lf 11074117765)) (node (lf 118757323341960) (lf 16711885013) (lf 1966192) (lf 118757323341960)) (node (lf 11879686309) (lf 62129454243881) (lf 11879686309) (lf 11879686309)) (node (lf 860289795624386718) (lf 991285) (lf 860289795624386718) (lf 860289795624386718))) (node (node (lf 40134925950981) (lf 132505178579145) (lf 3211631) (lf 40134925950981)) (node (lf 10805829777) (lf 139103322218715) (lf 10805829777) (lf 10805829777)) (node (lf 11879702697) (lf 132506789388457) (lf 11879702697) (lf 11879702697)) (node (lf 125908377215173) (lf 140754200477912) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 6493974569610265067656) (lf 972894631594852500) (lf 138548935098396) (lf 6493974569610265067656)) (node (lf 125906229436549) (lf 1008928926440472734) (lf 125906229436549) (lf 125906229436549)) (node (lf 99517749035156) (lf 139104396091565) (lf 99517749035156) (lf 99517749035156)) (node (lf 1035945575865442438) (lf 70926889590881) (lf 1035945575865442438) (lf 1035945575865442438))) (node (node (lf 47832446984211) (lf 53332287348821) (lf 131954818023496) (lf 47832446984211)) (node (lf 97318121824421) (lf 130307766132933) (lf 97318121824421) (lf 97318121824421)) (node (lf 103916399665309) (lf 9445818464107209818288) (lf 103916399665309) (lf 103916399665309)) (node (lf 8560262142083443753096) (lf 3350935) (lf 8560262142083443753096) (lf 8560262142083443753096)))) (node (node (node (lf 13221798021) (lf 14966972615) (lf 3375457) (lf 13221798021)) (node (lf 981886983952629915) (lf 9150593986187843240136) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 15906218149) (lf 66528037642313) (lf 15906218149) (lf 15906218149)) (node (lf 17248526497) (lf 827477) (lf 17248526497) (lf 17248526497))) (node (node (lf 13490004103) (lf 8855378520966094717072) (lf 3375481) (lf 13490004103)) (node (lf 15100813471) (lf 139103053717709) (lf 15100813471) (lf 15100813471)) (node (lf 11879686313) (lf 136905372803273) (lf 11879686313) (lf 11879686313)) (node (lf 125908377182341) (lf 16980598971) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 1220629) (lf 52232641372183) (lf 1294366) (lf 1220629)) (node (lf 1026919682631049348) (lf 106390194929471084095537232) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1396146674501730326) (lf 1080994217999302828) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 99135754527527676485877768) (lf 141304224751841) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 10671546503) (lf 66526963769417) (lf 125358687682646) (lf 10671546503)) (node (lf 128104447385737) (lf 1062977070778040516) (lf 128104447385737) (lf 128104447385737)) (node (lf 16980091061) (lf 2023651) (lf 16980091061) (lf 16980091061)) (node (lf 1794255) (lf 3506487) (lf 1794255) (lf 1794255))))) (node (node (node (node (lf 1204357) (lf 15906513101) (lf 3457353) (lf 1204357)) (node (lf 7896026205551422750854) (lf 14564384969) (lf 136354743648356) (lf 7896026205551422750854)) (node (lf 1044931881915957384) (lf 1612345848116068390) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 139100905971869) (lf 2056371) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 13355786375) (lf 62128917192777) (lf 3514795) (lf 13355786375)) (node (lf 8117414157133615890572) (lf 1810525) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819226791) (lf 136904835916005) (lf 12819226791) (lf 12819226791)) (node (lf 140750240481440) (lf 16712130743) (lf 140750240481440) (lf 140750240481440))) (node (node (lf 13490266249) (lf 14430134419) (lf 3187075) (lf 13490266249)) (node (lf 99517413531813) (lf 1826911) (lf 99517413531813) (lf 99517413531813)) (node (lf 12550840499) (lf 8855486620552901755048) (lf 12550840499) (lf 12550840499)) (node (lf 47834058006599) (lf 139104127525053) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 14295474325) (lf 122609976533143) (lf 1376296) (lf 14295474325)) (node (lf 127005338443943) (lf 106390194929469984315408416) (lf 127005338443943) (lf 127005338443943)) (node (lf 1107986125593821334) (lf 131957436235950) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 128107132035269) (lf 17249018097) (lf 128107132035269) (lf 128107132035269)))) (node (node (node (lf 10000343173) (lf 15906611405) (lf 3244363) (lf 10000343173)) (node (lf 14563942549) (lf 15101272277) (lf 138553901154406) (lf 14563942549)) (node (lf 1532077) (lf 57731273498665) (lf 1532077) (lf 1532077)) (node (lf 12819292335) (lf 1024121) (lf 12819292335) (lf 12819292335))) (node (node (lf 13356032135) (lf 132505178595529) (lf 3457383) (lf 13356032135)) (node (lf 1318945) (lf 53332555702301) (lf 1318945) (lf 1318945)) (node (lf 1450033) (lf 136904835915945) (lf 1450033) (lf 1450033)) (node (lf 46734143692805) (lf 13872528070709319761976) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 96216999387271) (lf 121510330671253) (lf 136349106503696) (lf 96216999387271)) (node (lf 99517413499013) (lf 1008928926708973774) (lf 99517413499013) (lf 99517413499013)) (node (lf 103915996995749) (lf 68727060930661) (lf 103915996995749) (lf 103915996995749)) (node (lf 118210990497927) (lf 1139548160517701820) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 117110136348821) (lf 9076770979996205891734) (lf 138550679928886) (lf 117110136348821)) (node (lf 26940786663433) (lf 15504023779) (lf 26940786663433) (lf 26940786663433)) (node (lf 66524279119913) (lf 111225898279994892218925104) (lf 66524279119913) (lf 66524279119913)) (node (lf 7969930299079227113608) (lf 3227907) (lf 7969930299079227113608) (lf 7969930299079227113608)))) (node (node (node (lf 13221601413) (lf 14027448519) (lf 3473751) (lf 13221601413)) (node (lf 118757994446984) (lf 15101272265) (lf 2031736) (lf 118757994446984)) (node (lf 15906250925) (lf 66527500755017) (lf 15906250925) (lf 15906250925)) (node (lf 17248542881) (lf 1024101) (lf 17248542881) (lf 17248542881))) (node (node (lf 40134926016521) (lf 114912724066449) (lf 3342703) (lf 40134926016521)) (node (lf 1319071) (lf 139103053766869) (lf 1319071) (lf 1319071)) (node (lf 132503030849705) (lf 136904835899593) (lf 132503030849705) (lf 132503030849705)) (node (lf 117111478853765) (lf 136905708339416) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 10134659219) (lf 990909030104334484) (lf 1277980) (lf 10134659219)) (node (lf 810742502202318980) (lf 1004422578034032798) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 846776247694688404) (lf 139104127590605) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1646665) (lf 70926889525345) (lf 1646665) (lf 1646665))) (node (node (lf 47832447049751) (lf 48934106603593) (lf 138551887888456) (lf 47832447049751)) (node (lf 92919941079177) (lf 130307766132901) (lf 92919941079177) (lf 92919941079177)) (node (lf 139100906021045) (lf 9445818464106941382832) (lf 139100906021045) (lf 139100906021045)) (node (lf 181425459019852) (lf 3482023) (lf 181425459019852) (lf 181425459019852)))) (node (node (node (lf 7231862348606289805445) (lf 14966972559) (lf 3408225) (lf 7231862348606289805445)) (node (lf 981886983818403986) (lf 14967087323) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15906349229) (lf 66528037642281) (lf 15906349229) (lf 15906349229)) (node (lf 17248428193) (lf 827445) (lf 17248428193) (lf 17248428193))) (node (node (lf 9731907717) (lf 8855446076609906966672) (lf 3449251) (lf 9731907717)) (node (lf 1319069) (lf 139103053717661) (lf 1319069) (lf 1319069)) (node (lf 11879686289) (lf 136905372803241) (lf 11879686289) (lf 11879686289)) (node (lf 954875284611965060) (lf 2072701) (lf 954875284611965060) (lf 954875284611965060))) (node (node (lf 12147925139) (lf 1540282755513507910) (lf 109962437656616) (lf 12147925139)) (node (lf 1368103) (lf 106389051217826615441096736) (lf 1368103) (lf 1368103)) (node (lf 1396149973036613654) (lf 1135039063399170220) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 99135754527527676485861384) (lf 17249050873) (lf 99135754527527676485861384) (lf 99135754527527676485861384))) (node (node (lf 12282224791) (lf 119311441764553) (lf 136353804124246) (lf 12282224791)) (node (lf 128104984289417) (lf 1062977070778040484) (lf 128104984289417) (lf 128104984289417)) (node (lf 16980091053) (lf 2023635) (lf 16980091053) (lf 16980091053)) (node (lf 14631420108) (lf 3522871) (lf 14631420108) (lf 14631420108))))) (node (node (node (node (lf 9798992004) (lf 14832738501) (lf 3490121) (lf 9798992004)) (node (lf 10805764245) (lf 16711885015) (lf 138553766936676) (lf 10805764245)) (node (lf 1044931881915941000) (lf 9076843046387410583718) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1564735) (lf 1859795) (lf 1564735) (lf 1564735))) (node (node (lf 10134610055) (lf 53331750363153) (lf 3391845) (lf 10134610055)) (node (lf 7010483411371519295630) (lf 53332555816989) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16040452263) (lf 128108608659657) (lf 16040452263) (lf 16040452263)) (node (lf 140750106263712) (lf 16577781975) (lf 140750106263712) (lf 140750106263712))) (node (node (lf 7379454313395251101828) (lf 1744981) (lf 3219847) (lf 7379454313395251101828)) (node (lf 125905692598437) (lf 53332690034775) (lf 125905692598437) (lf 125905692598437)) (node (lf 12148170899) (lf 9150634525732254580904) (lf 12148170899) (lf 12148170899)) (node (lf 56630687899719) (lf 1153060609606910172) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 12147925125) (lf 9076798002144061571270) (lf 125356405981236) (lf 12147925125)) (node (lf 127004935774343) (lf 9445746397716005191888) (lf 127004935774343) (lf 127004935774343)) (node (lf 1107989974220062870) (lf 1974385) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 128107668906181) (lf 17249018081) (lf 128107668906181) (lf 128107668906181)))) (node (node (node (lf 11074084997) (lf 14832738445) (lf 3293515) (lf 11074084997)) (node (lf 87970997764232) (lf 136903762026697) (lf 1884262) (lf 87970997764232)) (node (lf 12483674284) (lf 66528037642343) (lf 12483674284) (lf 12483674284)) (node (lf 12819292319) (lf 991333) (lf 12819292319) (lf 12819292319))) (node (node (lf 1122313) (lf 114912858284177) (lf 3506535) (lf 1122313)) (node (lf 53328528793629) (lf 68725987057693) (lf 53328528793629) (lf 53328528793629)) (node (lf 62125695688745) (lf 136905372803301) (lf 62125695688745) (lf 62125695688745)) (node (lf 11953940565911115702276) (lf 141303956185305) (lf 11953940565911115702276) (lf 11953940565911115702276))) (node (node (lf 96217938927759) (lf 990910679573217476) (lf 1179664) (lf 96217938927759)) (node (lf 125906229502117) (lf 1008928926708973726) (lf 125906229502117) (lf 125906229502117)) (node (lf 103366241173668) (lf 13429788191944442740780) (lf 103366241173668) (lf 103366241173668)) (node (lf 127008023044231) (lf 1153060608667254972) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 117110136283269) (lf 9076798002144061472918) (lf 1490998) (lf 117110136283269)) (node (lf 89464347826474012186542088) (lf 1876069) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12685107381) (lf 141303419347121) (lf 12685107381) (lf 12685107381)) (node (lf 8560262138234951729288) (lf 3252619) (lf 8560262138234951729288) (lf 8560262138234951729288)))) (node (node (node (lf 11074183301) (lf 14966989007) (lf 3490135) (lf 11074183301)) (node (lf 118757994430600) (lf 16711950553) (lf 2064508) (lf 118757994430600)) (node (lf 12684992677) (lf 66527500754985) (lf 12684992677) (lf 12684992677)) (node (lf 12685025441) (lf 1024085) (lf 12685025441) (lf 12685025441))) (node (node (lf 9731907719) (lf 132506252353741) (lf 3457393) (lf 9731907719)) (node (lf 15100813471) (lf 123709890928845) (lf 15100813471) (lf 15100813471)) (node (lf 11879702673) (lf 136904835899561) (lf 11879702673) (lf 11879702673)) (node (lf 125908377247941) (lf 140754200363224) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 12013723795) (lf 990910679573102740) (lf 125354929586206) (lf 12013723795)) (node (lf 1026915284316102788) (lf 1843297) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 103366241058964) (lf 139104127590573) (lf 103366241058964) (lf 103366241058964)) (node (lf 99135754527527676485877828) (lf 70926621089889) (lf 99135754527527676485877828) (lf 99135754527527676485877828))) (node (node (lf 10671546515) (lf 53332287348809) (lf 1638472) (lf 10671546515)) (node (lf 128104447402149) (lf 128108474179749) (lf 128104447402149) (lf 128104447402149)) (node (lf 12685058221) (lf 9445818463007429755056) (lf 12685058221) (lf 12685058221)) (node (lf 1695949) (lf 3547567) (lf 1695949) (lf 1695949)))) (node (node (node (lf 1105927) (lf 8781650092566125265038) (lf 3440993) (lf 1105927)) (node (lf 981886983952621714) (lf 14832853147) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15906218125) (lf 62129453998121) (lf 15906218125) (lf 15906218125)) (node (lf 104466222547104) (lf 696373) (lf 104466222547104) (lf 104466222547104))) (node (node (lf 11342520453) (lf 14430150867) (lf 3473785) (lf 11342520453)) (node (lf 1319057) (lf 9298167940976811344028) (lf 1319057) (lf 1319057)) (node (lf 16174686381) (lf 132506789159081) (lf 16174686381) (lf 16174686381)) (node (lf 1026932878649892996) (lf 141304224768189) (lf 1026932878649892996) (lf 1026932878649892996))) (node (node (lf 14295408787) (lf 1540282755513507862) (lf 125355600674856) (lf 14295408787)) (node (lf 56628540153895) (lf 106390194929471084095537184) (lf 56628540153895) (lf 56628540153895)) (node (lf 855784546461073558) (lf 1135037413527748780) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 128106595147973) (lf 141304224686305) (lf 128106595147973) (lf 128106595147973))) (node (node (lf 14429708439) (lf 136903762043093) (lf 1753174) (lf 14429708439)) (node (lf 792726454291169416) (lf 1044961022799544484) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16980091037) (lf 2023603) (lf 16980091037) (lf 16980091037)) (node (lf 7315497029) (lf 3178821) (lf 7315497029) (lf 7315497029))))))
set_option maxRecDepth 65536 in
private def p1836921 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12660e3827704b9 0x57e0af837f02cd 0x1a0b3c14302c5 0x109a24dc03b0082) (w 0x5e40a844278892 0x127e2258412893b 0x10541fa842d0609 0x71c18c80df04c6)) (q (w 0xd4400c81be87eb 0xee41e3824f04a2 0x19c00344158482 0x1ec003442d80ba) (w 0xdf413744a180ee 0x6d4129426984d2 0xde41e3426f80de 0x62c0c8810e8947))) (q (q (w 0x129603582508317 0x125a253c341076d 0x112c20d44a987ba 0x12a625484948837) (w 0xbea208c4490821 0x106c20944498672 0x108a20dc2dd0827 0x3140874423884a)) (q (w 0x12b619d83b68957 0xbaa257c13b021d 0xd2c1e642398472 0xe8c23f44b1854a) (w 0x12d61a883ce8967 0x11e225bc3850791 0xeca25cc46900d6 0xe941d944bb8746)))) (q (q (q (w 0x12fe1a083b4897b 0xf2a260c23f04a1 0xeec08744c3830a 0x7bc10081f0898b) (w 0x1326089810e898f 0x41a214c44b0851 0x1a225c13b018a 0x412265c08300f2)) (q (w 0x21408780290266 0x15e2258057028a 0x112e05e8063012d 0xcfe19f81410209) (w 0x1336034805f000d 0x67a267c0430129 0xd72268c1250242 0x6cc17f44d38412))) (q (q (w 0x100e21e840289ab 0x46c1ae443d883e 0x43a26bc2fb05fe 0xbea0bac1750306) (w 0xfcc1f844d986aa 0x4541b784d287e3 0x32c17e810705fe 0xfce212841686df)) (q (w 0x52408743fb87f6 0x105e1fd815a8293 0x2203c425080d 0x6821f6c3ef07da) (w 0xd7a1f7c1250242 0xdd61b88375040a 0x3a6074814902c5 0xfe20a4c143029d))))) (q (q (q (q (w 0xfdc1fe43f987ee 0x89418f81da87ef 0xc7e21e82e483b7 0x43a1fec40d03e9) (w 0x5cc087440d82de 0x10e421b41738302 0x109600b81508303 0x101221bc11702a1)) (q (w 0xd5c17e44058872 0x105e20b82608873 0x1a21ec1bb05fd 0xf741d844d38036) (w 0x137614983b489b7 0xed226fc2bd04a1 0x11404b44e18532 0x982272c29909c7))) (q (q (w 0xed20aec15d07f6 0x5dc20643fb850e 0xec2273c151081b 0xa5c1db44e98742) (w 0x13b614b83b489d7 0xed2277c23f04a5 0x44c06b44f184fe 0x68c09b840c89e7)) (q (w 0xbd40a744f5834a 0xde41bf84f78792 0x12ea27cc3b70766 0x44c0a742838506) (w 0x44e08a83c9070a 0x43a25dc28b0765 0x13f60c484fb831a 0x522141c3e70505)))) (q (q (q (w 0x53a212c143084a 0x13fe086814501ae 0x19c04b800f02a5 0x13ae1f384ea8a03) (w 0x11a2281c3950911 0xed2282c46f02d2 0x692283c3a1064a 0x5dc206818b0242)) (q (w 0x69c09e818a8a13 0x13c095450b8346 0x1034284818b026e 0x542027c50b02ee) (w 0x4fc087412b870a 0x68c0d38189031a 0x3400781568313 0x14261c68496801b))) (q (q (w 0x1322286c3510791 0x55c0a284c98246 0x94a287c1a702a2 0xe240a7451180d6) (w 0x14561c481528a27 0x228bc23f0a21 0xe9c183400187e2 0x772183c2ed0646)) (q (w 0x4e420643f1806a 0x5bc0bb84fa8a33 0x57227dc1a7034a 0x11dc13a815d838e) (w 0x146e237847908fe 0x59228ec2f701ad 0x5960a18167024a 0x21221bc43702a5)))))) (q (q (q (q (q (w 0xc1228fc0050006 0x6cc06b4521838e 0x692291c15304a6 0x43a05dc0bb0316) (w 0x94a292c17d02e2 0x1a404b85278022 0xbcc1e3452986fa 0xc8418e84728a57)) (q (w 0x13ec28c81888a5b 0x5ec28781a28313 0x50c0a3808489f7 0x4c08c80d68a1f) (w 0x4661d184f08027 0x1272278c2810a2d 0xdfc0a8449d80c6 0x146618585208a2f))) (q (q (w 0x3a2089c1830225 0x2e428540e98752 0x13e05c804e8753 0x7d2204c40903e9) (w 0x103c0fa440b8816 0x1026222840883eb 0x7d2205c4470815 0x3a40af41f58832)) (q (w 0x57e0fc841481d3 0x15a1b7c33706dd 0x3c06b40578286 0xf2a207c153086e) (w 0x54a20ac35b023a 0x54a20cc0cb028e 0x10541e344458192 0xe341c78486882b)))) (q (q (q (w 0x93c1048414888f 0x5e00b814e8a17 0x43c27fc4ff028a 0x69c0d181130246) (w 0x4c052452189f6 0xc7c0ee40a582ae 0x83408d835a83bb 0xdfc1e483cb029e)) (q (w 0x454262420d86f2 0x148208ac3cf0796 0x13fc0a8431f82f6 0x4dc08743cf828a) (w 0x12c41b64137827a 0x10c41a7413d85ca 0x63c22d41f583ea 0x82c025434f88de))) (q (q (w 0x82e00d81be8097 0x5ec218c14302a1 0x13160bd81488963 0x125c27fc3e10925) (w 0xd4e1a980d68a43 0x14be12982070581 0x148a298c18d0341 0x9bc0a38061086e)) (q (w 0x8b411981fc8a47 0x94c10381be8467 0x14030853384a2 0x14de1dd83c88a6b) (w 0x103216ec42105b9 0xea402784f50252 0x4e4087404f8172 0x7240fe4129827e))))) (q (q (q (q (w 0x131c0e081ee827f 0x7c4263823c8393 0x5e00b815083e3 0x53a0aac24d02a9) (w 0xdfc1e4801706a6 0x8240df43a986f2 0x7660e181d88843 0xeca070c0e102c1)) (q (w 0xafa0b0c3a3050e 0x110215fc2c303f2 0xa3c25642c38846 0x1040338096851f) (w 0x12b601281d08083 0x97a11bc23703f9 0xeca12fc2df0826 0xb0c171441387ba))) (q (q (w 0xf601e80968587 0x2cc263c07b0129 0x20c04a4539806e 0xea4106453b806e) (w 0xea600d851c841b 0x14760488023012d 0x66c0ab453d8336 0x14fe008801b012e)) (q (w 0x54c2a0c43701ad 0x50c0b284e68a87 0x139e18d846282cb 0x9b22a2c32f0761) (w 0xf642a24547847e 0xea2251c3510946 0x4dc0cf4545886e 0x6cc12740b98172)))) (q (q (q (w 0x6412842898512 0x51c2694549849e 0x954269c15702a2 0xb2c057825e8a97) (w 0x32c0ab454d80ea 0x154608d80d48a9f 0xf2a2a9c0b50121 0x6cc129417f82fe)) (q (w 0x9ac10d826c8aab 0x9ae06080908437 0x155e128820704a5 0x12fa297c52f04a1) (w 0xe408244bf8532 0xe2c1e181508ab3 0x137a2adc51104ae 0x62c0cf44df80ca))) (q (q (w 0xf8c06082e8833f 0x157e0a083768abb 0x158603581b304ad 0x1740a3824500b1) (w 0x4940d2405980f2 0xd4429b41018202 0x91608f835c824b 0xf1a29bc2430aa9)) (q (w 0x804102824f0706 0x158e05b82d48403 0x99a2b2c32d0769 0xb040fd829d03a2) (w 0x18c05145678aae 0xa442b040a3817a 0x1ac14084c08ac3 0xbfc2a882fa8983))))))) (q (q (q (q (q (q (w 0x17c29b4551870e 0x15a601d80948a6f 0x54a2b5c2930765 0x64049456d80d6) (w 0x7e416840118022 0x15be03584b085a3 0x15c6065805d02a5 0x53e0658145029d)) (q (w 0x1382257c133095d 0x6c06a44e18742 0x8ac11881fc8ae7 0x11414880968457) (w 0x6360c680e08463 0x11122bac2930a21 0xa44137406f80de 0x15de1c58152888b))) (q (q (w 0x68a2bcc0cf0871 0x9f42aa457b816a 0x1ac118427d847e 0x90c291457d8182) (w 0x67e05a819e8a47 0x138a11cc2950471 0x11414d44e3852a 0xbaa2bfc091011e)) (q (w 0x6c0de4581842e 0x84610882448b07 0x802122c2910a6d 0xf6425142018406) (w 0x28e0bc80a28947 0x57a195c32b09c1 0x6429f415f856a 0x406099810089c3)))) (q (q (q (w 0x4ce16781fb05a5 0x14d2167c1470ae1 0x640e442d38486 0x4ac261401983de) (w 0x4ae15e806d030a 0x15b224ec49d08d1 0xdf41bf85110a8a 0x130e149806b0766)) (q (w 0xbec17e82070b05 0x6fa251c3510946 0x155c29ac01b05ee 0x1a29bc06b0a22) (w 0xe3c24a453f8072 0x544244837f0766 0x15c61c784888a8b 0xe4425c45838196))) (q (q (w 0x160e0a5858302ae 0x56a130c1c704c1 0x19c01e415b80e6 0x1e402e8090807b) (w 0x1ac2a0856c8b0b 0xa3406080968a83 0x103407285668b0f 0x2d40cb851f01fe)) (q (w 0xc04b85490126 0x5ec0a1837f007e 0x1ac064815702f2 0x159e037838b088a) (w 0x92c00e820f0091 0x10bc28c84888093 0x123c0e381d7080e 0xdcc110847f08ee))))) (q (q (q (q (w 0x37407281270686 0x6e41af840d0612 0x12412a81a90376 0x65c0cd80ff020e) (w 0x5ec0bb803f017e 0x1ac064815702f2 0x9c4037838b088a 0x692024c2930502)) (q (w 0xe5429041b9895e 0x6e41f583670912 0x147c0c5814502f6 0x55c0bb806f0286) (w 0xccc108406f8192 0x6ec21e8301003a 0x124037808e8423 0x159c14082930422))) (q (q (w 0x3240ab851502f6 0x11fa024c06b007e 0x1252037c45b0596 0x846149817b088e) (w 0x3fa199c17b088d 0x32c0038029095e 0x1240458211059e 0x38c206408b82de)) (q (w 0xe4047819701fe 0x1ac16780cb000e 0x22e108808b0092 0x97a108c559000d) (w 0x11ac23d845700ea 0x160c24a425f871e 0x3fa045c08b0526 0x1dc003434381c6)))) (q (q (q (w 0x129c1be853680ef 0x66c08280ff0ad6 0xd34254435f832e 0xb8420e842705e2) (w 0x8a42a280ad07a2 0xcfc18482cb0922 0x15c226845908fa 0x2fc05a80830052)) (q (w 0x12fc1188093090a 0x6a400382a5008a 0x155c12984a5037e 0xdfc1c581470186) (w 0x1ac2a7815102ae 0x25c1af849480af 0x15c03580f701f6 0x8c6024808b0906))) (q (q (w 0x25a108c0490421 0xb4a0cbc19701f2 0x32c0828211008a 0x846035808b032e) (w 0xdd40fd81d303e1 0x1e409380e50a5e 0x1c087824305a6 0x2fc0cd802900f3)) (q (w 0x84407a80970126 0x1ac0658231032e 0x5e40b7817b02ee 0x124045848300ae) (w 0x12bc1a1810e81cb 0x49e0a380070072 0x5dc0b780e502a6 0x22c024806b00ae)))))) (q (q (q (q (q (w 0x5bc09340578906 0x1ac0ab815302ee 0x66c03c40e58092 0x32c024817b02de) (w 0x112c07b80f3018a 0x24c0148097017e 0x22c03580e501ea 0x134c278850e80f3)) (q (w 0x2d4014807902a2 0x1ac07a80970126 0x111a014c0e50116 0x1e602b80e50196) (w 0xf4412f827908fd 0x20c03c83c900de 0x2b405a809306b6 0xa9428e8039067e))) (q (q (w 0x94c2528007037e 0xe141c581470aae 0x12403581510862 0x32c02b84830116) (w 0xa601480e5018a 0xa4065833300ad 0x1604174402981ca 0xdac08881f48093)) (q (w 0x1064169405786d2 0x94134406180c2 0xd5c1e340238046 0xc6c1d64079882a) (w 0xd0402281068117 0x3ce1d0848e81cb 0x3de16482c707f9 0x6d4034829104ad)))) (q (q (q (w 0x49e1c585108223 0x1ac28e815109a6 0x7c62228540832f 0xa20fdc069012d) (w 0x15cc17d42118afa 0x127c24c423185fa 0x2f4032809084bf 0xb4e258846e84d3)) (q (w 0x2f403181790149 0x58e27e8162814b 0x11a2170c3c50601 0x120a169c49705a6) (w 0x2407742e987c6 0x60ad80010016 0xdb2004c35701a9 0x2e1b48361025e))) (q (q (w 0x3be01c807b011d 0x15ec0d3813b0315 0x5c425780ba825f 0x56e1f1812f02fa) (w 0x12bc071803901fd 0x39c19481028073 0x2de05b815a81cf 0x103207fc0fb012d)) (q (w 0xe4424a415b831a 0x103427e80e0831b 0xe940a18151086e 0x56e0a1815a81c3) (w 0x2040ad8425000d 0x6341d280e100aa 0x58c062814880ab 0x6341d2805502b6))))) (q (q (q (q (w 0x13a202ac4690286 0x38c0824081865a 0x10e408740c5826a 0x4840ba814f0a26) (w 0x14fa070c103020e 0xf941ae40e3807e 0xdfc08e82090762 0x14540a982ff05fa)) (q (w 0x4d606583370a9e 0x526031817302ad 0x13b41db837b06dd 0x3da0a7c337052e) (w 0x6ac0d6807307da 0xfcc124826104ba 0xc14215842f0822 0x7c073848d038e))) (q (q (w 0xaac02d8067000e 0x12040a48453026a 0x40c0a780dd0242 0x32c16780e3020e) (w 0x11b423a8487066e 0x63402a83970736 0x16e0e081f2803f 0x48400c802d01d5)) (q (w 0xd04072810302a6 0xe841bf8299008a 0x85402d4019897e 0x25202dc1c903ee) (w 0xb40158105033a 0x3240e4805b03a6 0xe841db836f0032 0x11414c801986f6)))) (q (q (q (w 0x91c00f8341097e 0x7e0c6805504b2 0x814175856305cd 0x10541e381f703f2) (w 0x16e1cd8488805b 0xb3c07180cb01c1 0x7c0c6805b066e 0x1ce13a8476803f)) (q (w 0xd0425f80450031 0x9c412c824700e6 0x129c1ed84828033 0x9cc13a801908ee) (w 0x63402a801f04e2 0xcf41ec83b68033 0x1561d08564803f 0x5440ab81450955))) (q (q (w 0x6600c846880e7 0x4204ac1bd09ad 0xe5c24b40118a3e 0x38614c84a681bb) (w 0x62a071c1cb03f9 0x3961e481a306ae 0xed2073c1c304b9 0xe7c00c40eb866e)) (q (w 0x40e070847681ef 0x12a2082c337076d 0x62c0dc4121877a 0x2d4097817d02e2) (w 0x4560918114825f 0x4d6209829908ed 0x13e20a4c17b08d1 0x11a423b820d0532)))))))) (q (q (q (q (q (q (q (w 0xe7c07b8149026a 0x54417a84b6826b 0x11a41cd848902ae 0x11a20a7c1490762) (w 0x5240a7815b8a2e 0x58e18f8468829f 0x43c1dd814509ed 0x48c0b184690226)) (q (w 0x5241d881a3034e 0x119a089c413011a 0x146a091c20d0736 0x11bc22d80df00ea) (w 0x68c0c3846501e6 0x11a427c808d01ca 0x75412c82470246 0x52408983a506f2))) (q (q (w 0xe7c07b8135029e 0x5f407440f787ba 0x3dc18484da8227 0x4d614c845c8247) (w 0xc3418483b70206 0xf7407b80f30616 0x128c238414f8246 0xc4c18c829908e6)) (q (w 0xc241ee83b706f6 0xc44251846282c7 0xc2409a845f0532 0x40c1888492826b) (w 0x4d414c84890946 0x91c07983b702c6 0x48c1bd80f70612 0x3de0c6814f07ba)))) (q (q (q (w 0xbfa091c03b011d 0xdda004c2fb0012 0x4a40d881fd045a 0x119209ac2fb0772) (w 0x14b422e414f82da 0x4941c0813482c7 0x124a09ac3510a1a 0x122a0b6c465063a)) (q (w 0x4d20b9c461063a 0x4d624484770662 0x13620bac1250251 0x45c17e419d8362) (w 0xde41bd850d0462 0x6ae19783d906a2 0x12a0d6c0770121 0x3141ad4015802a))) (q (q (w 0x8240df81e903ce 0x35c0a2810f04a2 0xbe42a580030236 0xe141e6838b04aa) (w 0x1b40ab82bd02a2 0xa3c1ad404b830a 0x15240df83cb023a 0x93c10483b705e6)) (q (w 0xae41e3828b06fa 0x1b61ed84bb06f2 0x31619d8299076d 0x35e23b83350911) (w 0xb61dc82b30059 0x118a08ec0df02b9 0x58a0aec30f062e 0xc020b1c52d09ce))))) (q (q (q (q (w 0x69a0c2c355036e 0x20208ac1a3022a 0x894161408187ba 0x134029408b8116) (w 0x14e1f18114809b 0x7f208ac3930929 0x57c11b41b18432 0xae411c82eb0092)) (q (w 0x3041ef828d036f 0xa4c1d084128373 0x70613c8494837b 0xedc0e4c39d01ad) (w 0x70413b827107a2 0xdf41bf81f083cf 0xedc261846883d3 0x40e1e8810307a2))) (q (q (w 0x7020f8c4c3076d 0x9c413b81e70206 0xad4120824e8207 0x12541eb84928383) (w 0x116022833e83cf 0x2ac05382a10139 0x94402f800700a2 0xe7424440518a92)) (q (w 0xe3c1fa81348413 0xa4232413580ea 0xa209ac17b026a 0xd8c087420d85ae) (w 0x5d409283710af2 0x12241a882ed0646 0xb5c09a848f071e 0x11ba09ac46902f6)))) (q (q (q (w 0x1bc22d81350ade 0xf4412c846903ce 0xc0210cc1150206 0x6840c580cf02aa) (w 0x14340ba8381070a 0xe3c2448351096a 0x79c0aac46902f6 0x86610c811507a2)) (q (w 0x8b6085810d0325 0x13ea10cc2190929 0x104a118c0b500d6 0x5a423242378526) (w 0x1524210824e82d3 0x6ac1044239878e 0x86423481ab846e 0x5fe15e817e8493))) (q (q (w 0x92400fc293003d 0x93417042498432 0x149406a818b00a2 0x244294817d02e2) (w 0x1d422d80b501ca 0x35c0e3841700e2 0x5fc06f839d0912 0xdf4079846f0a0a)) (q (w 0x12f41db837906f6 0x40c1e88293046e 0x106a028c4650432 0x115413182a5015e) (w 0x8940e380750472 0x11dc237833702fe 0x12f41db837906fa 0x8dc070806f08b6)))))) (q (q (q (q (q (w 0x123c12c812f0526 0x40c1e884930102 0x92423480510432 0x20614981f080a3) (w 0x8341e880510432 0xa34241405180a2 0x120c06081b681af 0x35e02883d101ae)) (q (w 0x120a070c06b02a1 0x8040fe405180a2 0xa3406082eb005a 0xf4412c802d8572) (w 0x132079c05101ae 0x17c09b8007006e 0x540b885250476 0x1e4144854904a2))) (q (q (w 0x9040e083cb02fe 0xbac10081fd0772 0x5614682b90182 0x14406b80f307a2) (w 0xa340608048806f 0x14415c83d10093 0xae40244037806e 0xae4024802c809b)) (q (w 0x14614984bc805b 0x70203cc293076d 0x11e206bc3b90a56 0x116a01bc0f7006e) (w 0x9640aa806f026a 0x40e1c9846881e7 0x33c087413582f6 0x4940ba84c50a62)))) (q (q (q (w 0x52c079817b08de 0x120c2b8810304f2 0x10c07381ec81e7 0x12e416940e78522) (w 0x93a092c16b021f 0xf2c1c181378522 0xb7c23b82a50366 0x9e401b82cb0116)) (q (w 0x5fe118845a82ab 0xeb4220842302aa 0x4942498279006e 0x3dc1de839308d2) (w 0x5fa092c16d08ca 0x11a40958455015e 0x3cc09a81250726 0xa4409341258ae2))) (q (q (w 0x6cc09b412781c2 0x49609284828257 0x67a09ac291032d 0x4d209bc3cd0236) (w 0x4d6234847702f6 0x4da086c10d0171 0xb9409e82a5025a 0x3840ab8225070a)) (q (w 0x11a405a817b026a 0x3dc12c806f0972 0xab416d412d806e 0x44400441358446) (w 0x7b2004c1b30ac2 0x6cc07340e381c6 0x22c1148477089e 0x127c171822109fe))))) (q (q (q (q (w 0xeb422084230876 0x6ba045c03704f2 0x8940ed81d70066 0xd8408481f48067) (w 0x10cc01981c70016 0x15c204840b07fe 0xe4c0964033844a 0x10fc0c084410846)) (q (w 0x148401b8279075a 0x1a02bc08b077a 0x914021853903f6 0x11dc22780b50522) (w 0x101c019408b80de 0xeb421f81810882 0x15c092403384f2 0x95a02bc57105ae))) (q (q (w 0xf0400440e780ca 0x5cc0d982ed05f6 0x1482004c30902c6 0xef42328057063a) (w 0x3a202bc2d7024a 0x972074c18f021a 0x4d41538033038a 0x89416d843b093e)) (q (w 0x9e41d684410846 0x115402581028213 0xbbc07b83bd0212 0xbb41a4404b806e) (w 0xd2c06183010606 0xfc41b680f10352 0xd60ea8131006a 0x11942b8804b09fd)))) (q (q (q (w 0x2e2025c2d7024a 0x3840a28159030e 0xfdc1c9846902f6 0xdc13c83ad0886) (w 0x1f408980e88173 0x123c05c846f069e 0xeb421d849f04c2 0x2a03ec03704f2)) (q (w 0x60008435060a 0x3b40008393021d 0x75c01881ff06da 0xfdc03e825b03b6) (w 0x1bc165844307f2 0xb24163803304b2 0x6041de80f705de 0x10a42208407087e))) (q (q (w 0xdc13c83ad0876 0xb642908035089e 0xeac1de83e10096 0x15c2b882d7024a) (w 0x1104203844307f2 0x9e41d6843f0302 0x7f2000c465006e 0x24a005c235045e)) (q (w 0x1c131806900e2 0x2c0f685390386 0xa4412280430382 0x11dc227845b0366) (w 0xeb421d849f0002 0x2c42b8803704f2 0x2c40458057015e 0x402b857104b2))))))) (q (q (q (q (q (q (w 0xa4415e80e68017 0x2c23b84550366 0x22000c0010ae2 0xb5c09283e102ba) (w 0x43a000c5710002 0x11940b5814f077a 0x40a000c0f70002 0x600082d70052)) (q (w 0x11a2004c3e10abd 0xce426a400b8052 0x124c18d84768053 0x57c10081b08063) (w 0x5041f0800906e2 0xc5423b400986a2 0x6e40794033891e 0xba4092403587c2))) (q (q (w 0x1a42a840378002 0x9641f1802c8097 0x15e01a8037005b 0x15c1f1804d0029) (w 0x120a00ac035006e 0xd401640378002 0xbe41e3402d806e 0xee406b81c10202)) (q (w 0x157402982d50a4a 0x2dc14680c10092 0x96417484830572 0x600a802d0002) (w 0x1e424a4015892a 0xd1a016c0010242 0x11a401683450356 0xb40408014805b)))) (q (q (q (w 0x145c1e18250805b 0x1ac14983b506fa 0x4090802c806b 0x14442ab820a805b) (w 0xa4c0ab81510716 0xea42b6403780d6 0xf0c25282570716 0xa4c03580370306)) (q (w 0x6f400a4049806a 0x12c1274015805a 0xa3423c402d84ae 0x11e407b847e8097) (w 0x14e0c68478809b 0x155a02bc21503f9 0xe2c133407d8716 0x2340b2408b86fe))) (q (q (w 0xc9417f40898112 0x2be2ab81be811b 0x94a058c3e50189 0x13240d340b784fe) (w 0x1a412940b98346 0x155c29a82528187 0x372073c157018b 0xaa424b40e981ee)) (q (w 0xefc0a840ed81ee 0xd0401a40f1870a 0xda079c293094e 0x3ce06580f302f6) (w 0x12840138133043d 0x7f41b280930996 0x7940ef81eb056a 0xf34269807d0656))))) (q (q (q (q (w 0x60c08d84370092 0xea400d82f70216 0x3c41ec80350ab6 0xa4c03680f30102) (w 0x15d417b8502804f 0x38428b838b076a 0x9e01384970526 0xa4c2a1819b0a01)) (q (w 0xd6013814d0102 0xa4c121853d000d 0x1284037825e8093 0x66c0eb80910802) (w 0x71c241822504ee 0x12cc18c84eb0926 0x11dc08c83e5076a 0x15d42aa81a90752))) (q (q (w 0x141c069848f0092 0x2042328293006a 0x6fa013c027022e 0xdf42ba85570422) (w 0x15d201ac293076a 0xeca024c293015e 0x25c024837d0336 0xd41a080fb006e)) (q (w 0xa4c01380cb0192 0x125423484790972 0x6c17b80d8804f 0xbd408b83c8806b) (w 0x94c03480d901aa 0xde41be8079006a 0xd6149841307ba 0xd401bc399092d)))) (q (q (q (w 0x71c20b40358296 0xd424a404981be 0x1e41cc84a8806b 0xcdc104406f892a) (w 0xd624a803500de 0x9a037c23f016d 0x12e2013c479006a 0x9f401ac0270726)) (q (w 0x132c135407d88f2 0x8fc14082530036 0x125a057c479006a 0xeac1e981e70012) (w 0x100c0ec83068013 0x77420f80330062 0x9ec07a800905ca 0xb72004c02f08ee))) (q (q (w 0xfc40118405058a 0x2423280470642 0x11dc227822704f6 0x24405680bf0126) (w 0x94415281a9018a 0xa04129801b0996 0x11e403e8035047e 0x15c40578483004e)) (q (w 0x132c1364009804e 0xc62788468805f 0x1422019c29f013d 0x11e4004847f0002) (w 0x4a41f54009804e 0xd6176808c804f 0x125a03ec1b50185 0x85c11e406d80da)))))) (q (q (q (q (q (w 0x4e42928174811b 0x1c0e7802e815b 0xf84056402f874e 0x2be0fb82d0815b) (w 0x15fa05bc0690a4d 0x78c25640c3816a 0x22062c21b04da 0x7e416640cb848e)) (q (w 0xf740b040d583ee 0x37e1d183fa81b3 0x35a077c0b501dd 0x3dc24b40d7856a) (w 0xcf41f283b081e3 0x3d6033815681e7 0x3ee12082b10511 0x1a055c0d50155))) (q (q (w 0x3c2bb40d58a3a 0x15a2081c06b016e 0x1a084c083050a 0x2fc267410b801e) (w 0x43e10780a0821b 0x1760a3805d02a1 0x5ec05683cf0251 0x103423440ad8282)) (q (w 0x103406781568223 0x15b2089c1910316 0x2c423b41178286 0x2240c441198926) (w 0x131a044c3a507ca 0x48603b811b8076 0x66c0a8808702cd 0xe9425e8143032a)))) (q (q (q (w 0x16140848006810f 0x3bc03b41098082 0x1de0ab80c90186 0x13ba077c2850211) (w 0x874053410989a6 0x33407a40a78152 0xaa415784508153 0x4961cd8478819b)) (q (w 0x11fa096c5070911 0x36424b413181d2 0xa1c1cd812c8267 0x15dc128412d8262) (w 0x104c01b41318526 0x12e409841358742 0x2423c813508d2 0x4b423c8293025a))) (q (q (w 0x4d627084688263 0xeac24483950951 0x4b423c824b0a0e 0x4c412583b30262) (w 0x4c609684790742 0x8fc02f8069005d 0x11e4098806f04fe 0x15dc2ba402f825a)) (q (w 0x11e401b84690972 0x11e402a80150012 0x2409880350656 0xa4c017847f025a) (w 0x1a017c12d08f2 0x42423440358a76 0x161400680d4806f 0x2f4225806302f2))))) (q (q (q (q (w 0x1be0a8846880ab 0x2cc29c803d0359 0x94c1be83b48167 0x3560d983350532) (w 0x11a2084c17908d1 0x1fc2a940818102 0x5e00b846880ff 0xb614881b30059)) (q (w 0x11a2031c06308d1 0x65c234412d828e 0x4de0a984688263 0x11a209cc16f08d1) (w 0x1ac234413d82ee 0x5060ab846880d7 0x11a2033c06708d1 0x53423440c98192))) (q (q (w 0x5160a284688287 0x11a2067c0cf08d1 0x52c06d40d381a6 0x36006846881b7) (w 0x11a20a3c51108d1 0x13d4234414d8a02 0x5461e78468829f 0x11a20a9c50f08d1)) (q (w 0x12c42344155881e 0x566218846882af 0x11a20aec52308d1 0x13c234415f84de) (w 0x1060208468809f 0x11a20b1c56108d1 0x164234416589a6 0x59e216846880b3)))) (q (q (q (w 0x11a20b5c56d08d1 0x111423440a38146 0x5be260846882db 0x11a20b9c58508d1) (w 0x184234403d807a 0x5d6108846880c3 0x11a2052c0a508d1 0x384234407380e6)) (q (w 0x5de0f4846881c3 0x11a2093c12708d1 0x3d423440e781ce 0x40e081846881eb) (w 0x11a208bc11708d1 0x3bc234407780ee 0x21e043846881df 0x11a2089c11308d1))) (q (q (w 0x2b423440a98152 0x17602e8468815b 0x11a2044c08908d1 0x2cc234405580aa) (w 0xb60a5802c8167 0x10204dc29f0135 0x59c048414b8182 0x2d4020811b0242)) (q (w 0xecc1bf81368237 0x21e04480868243 0x5540078335008d 0xedc04b851d0242) (w 0x41a044c3b306fe 0x47c00e41078612 0xc0200ec0d10602 0x74123835d0012))))))))) (q (q (q (q (q (q (q (w 0x423f401d870e 0x8fc00e80d1892a 0x7b40e584cd000e 0x7cc19a833103ee) (w 0x6cc122849b0522 0xac0358092803b 0xc9c11f801d03a6 0xa440d981ed03e6)) (q (w 0xcd408a82450936 0x126c14881b303e6 0xcd424a401d848a 0x4de10182c0823f) (w 0x8ac09b811f0059 0xd72016c241003a 0x11240638233040a 0x9041c381b30052))) (q (q (w 0x35424a4029803a 0xe4c014802d00ca 0x7bc0ce80568053 0xcd4068402d870e) (w 0xa440d98029005a 0x90400e849b047e 0x127409b4029848a 0x35424a847f0002)) (q (w 0x8ac014816300d6 0xe2c120823f003a 0xadc11580e2803b 0xec09581b301f6) (w 0x7403e8245000e 0x43411e40298522 0xe4c0a3402b8056 0xb60d9801d0522)))) (q (q (q (w 0x1c01482150055 0x80c148807d048a 0x7ba014c01d0256 0xb401d8029023e) (w 0xa4403e8245000e 0x7ca014c1b3003a 0xec0168029023e 0x1f40d98245000e)) (q (w 0x1254058801d0522 0xa4400e81470726 0x84c09f401d8366 0x8b40d0402983c2) (w 0x14341a983c88057 0xee0648140805b 0x1c26581cd0a8d 0x740bb815d02be))) (q (q (w 0x7611f828102ea 0x14cc05b85870905 0x7411f828100d6 0x26c02c401d88fe) (w 0x59400381090272 0xa0403f803102de 0x524160405780d6 0x8c2a3829d02b6)) (q (w 0x24c13480c1004a 0xa0403580830a3a 0x8e0b78031040e 0x8c02b81bb0039) (w 0x63200ec47f0062 0x11fc24184790506 0x524037401d803a 0x1661c4806e804b))))) (q (q (q (q (w 0x18e03181090281 0x3d2032c13d0151 0x8c01b407d81a6 0x52423c806b0502) (w 0xe441c6849708fe 0x2c0928488806f 0x3aa035c01d05ae 0x1ac24a82870746)) (q (w 0x1252035c47f006e 0x5142644037806e 0x1274041c1a70346 0x15a031c0bd00c6) (w 0xf401a40238046 0xd614380bf02e6 0x125c01ec39708f1 0x24c1c580c480af))) (q (q (w 0xe8c143802f00de 0x36402b409381be 0x2340f640238046 0xa202bc265015e) (w 0x26402b808b0546 0x5141a283590026 0x3404983850716 0x37c00b807d01ea)) (q (w 0x1940028035005e 0xc415f806700fe 0xf9402a80d9026a 0x22a002c28702c2) (w 0xd740fb80af03a2 0xd141c481430602 0x140cd80ef029a 0x19c032813500fe)))) (q (q (q (w 0x37c1f280230006 0xbc14380d902c2 0xb5c23f806b006e 0x1ec0914003803a) (w 0x1c28e829b000b 0x4b4065801784b2 0x67c05a80650006 0x13cc00b80e10282)) (q (w 0x5e0a08003016a 0xc12c800b00ed 0x414d851c803b 0x51409483eb000e) (w 0x44c037819f0346 0x96405a8017019e 0x5e00e81410006 0x2d400b8005000d))) (q (q (w 0x1341f5401780ba 0x96409381510252 0x8e05a81a30006 0xa6c0008151004d) (w 0x67c04b81a30046 0x1f4006801b0316 0x96405a801700ca 0x12540a0801d0006)) (q (w 0x361c2806e8003 0x5e05080330149 0x50400180f10011 0x137414980e68037) (w 0x76070838b02b6 0x3b413983d50a99 0x24241845b08aa 0x504001849308de)))))) (q (q (q (q (q (w 0x156200dc1590036 0x1c268851d075e 0x2f401d8073095e 0x1bc0a2805d00c6) (w 0x50400980168047 0x43c0514013817a 0xebc04a81f9013e 0x1c28e82990526)) (q (w 0x514011801300fa 0x1641f5806f00ba 0x4e00d8063017a 0xc00980f70011) (w 0x54c03740138282 0xc12c851d0122 0x14a00bc0130182 0x4c00b828d052e))) (q (q (w 0x2e41f380528027 0x2d40a0806f028a 0xa3409840178026 0x5e00980b5002e) (w 0x1414c8041000d 0x14740858096800b 0x2403e805a8037 0x2ac04a40238282)) (q (w 0x23c01085030226 0xebc011800700f6 0x125c002801d0036 0x2e400b800107ba) (w 0x2d40378145025a 0x16400182590026 0x32c14d40058282 0xc0a082590027)))) (q (q (q (w 0x147402e8006802f 0x3e0a0800f002e 0x5e03783e50105 0x5c0078013012d) (w 0x140a0800304b2 0x6340048140801f 0x1d408e848e8027 0x61c00bc46f08b6)) (q (w 0xecc09482710342 0xf9408c814508ca 0xbc03780f3010e 0xc00780b50026) (w 0x3e002836702b6 0x2c4009c38d0929 0x11e200dc005001e 0xfbc022802d02da))) (q (q (w 0x6841c581450326 0xf840568157004a 0x400d849701e2 0x34001800f0162) (w 0x1ba000c0050282 0x3041f480b9028a 0x60a080050002 0x52c003815d00a5)) (q (w 0xa5406084e30a3a 0x141f38088800b 0xa5427180970086 0x9d400b40058182) (w 0x53c0c38009005e 0xf9c0908089009e 0x304001829708ee 0x11e2003c465000a))))) (q (q (q (q (w 0x634006c00902d6 0x1c001825902a6 0x2cc06080910a3a 0x3c1468052801f) (w 0x1474023400f800e 0x3042c3828d0206 0x5c0038052802f 0x14fa003c005001e)) (q (w 0x161c14680610206 0x1c00283e700a6 0xa5c07f8120801f 0x11e200bc0c109d6) (w 0x3e405d808500c2 0x44200dc13d04b2 0x54c006401d8202 0x6940c5800304b2))) (q (q (w 0x24400d801d01fa 0x4f4001851d012e 0x3c00b818d0182 0x12c0008005000e) (w 0x1c0078017031a 0x5240098496800b 0x1e23c800b0102 0x1a006c0050905)) (q (w 0x140a48497072e 0x153422d40078002 0x1422007c46f08aa 0x4e24a80010292) (w 0x2440a9800902d5 0x66c12382930a3a 0xd9c1f5800304b2 0x40a48007000a)))) (q (q (q (w 0x11e4139800e802f 0x125c0848017019a 0x400383d10292 0x1252006c003001a) (w 0x1c006849307ca 0x40a48497071a 0x25c0818046801b 0xa4c08d80b30a3a)) (q (w 0x1c00680010336 0x11dc1888018801f 0x139423c848f0926 0x66c001802f07ca) (w 0x32408340178002 0x11e42508019007e 0x96400580170186 0x1c0cc80050006))) (q (q (w 0x372002c00d0002 0xf2003c0010292 0x125c0028013001e 0x11e2000c0010292) (w 0x32c08b4005800e 0x12e2000c001000a 0x6001800101d2 0xe23281690091)) (q (w 0x11fa002c3990001 0x1e00280f10266 0x17c0c5809d014d 0x394048817d02e2) (w 0x1c403a845b016a 0x61413b81fd0006 0x400484770906 0xdec1bc806d000e))))))) (q (q (q (w 0x35c11b837d09be 0xa4c099847f002a 0x123c24b83dd00f2 0x142c1e34003805e) (w 0x2e00881be8013 0xf141ad813b0055 0x149406d8038801b 0x341e4817d02e2)) (q (w 0x2c1298069099a 0x4bc08280090576 0xa4c0998001003e 0xdf41bc83dd00a2) (w 0x11ba004c497046e 0xf7402880090006 0x7240004003892e 0xf7400181d500f2))) (w 0x1c23c4003892e 0x2001c0050006 0x3022a 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1836921 : (runProg 5 (evenMask 217) (s1836921,get4 s1836921 0) p1836921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h32 h58 h63 h92 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u76 := (R (R (R Z3939 u12 12) u63 63) u127 127)
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u96 := (R (R (R Z4078 u32 32) u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s1836921 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u101 Z1932 101),Z3652,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u76 Z546 76),(R u76 Z2253 76),Z4139,(R u76 Z546 76)⟩,⟨(R Z1037 u92 92),(R Z2592 u122 122),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1543,(R u121 Z2939 121),Z1543,Z1543⟩⟩,⟨⟨(R u65 Z115 65),Z2011,Z3761,(R u65 Z115 65)⟩,⟨Z718,(R u101 Z2317 101),Z718,Z718⟩,⟨(R u85 Z1156 85),Z2667,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u96 (R Z1654 u92 92) 96),(R u121 Z3027 121),(R u96 (R Z1654 u92 92) 96),(R u96 (R Z1654 u92 92) 96)⟩⟩,⟨⟨(R u76 Z182 76),(R u121 Z2096 121),Z3863,(R u76 Z182 76)⟩,⟨(R u96 (R u76 Z822 76) 96),Z2379,(R u96 (R u76 Z822 76) 96),(R u96 (R u76 Z822 76) 96)⟩,⟨(R u96 Z1226 96),Z2693,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z1763 u97 97),Z3198,(R Z1763 u97 97),(R Z1763 u97 97)⟩⟩,⟨⟨Z495,(R (R Z2194 u41 41) u59 59),Z4027,Z495⟩,⟨Z967,Z2459,Z967,Z967⟩,⟨(R Z1389 u92 92),(R (R Z2832 u53 53) u63 63),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z1850,(R u96 Z3305 96),Z1850,Z1850⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 Z1937 101),Z3661,(R u1 Z39 1)⟩,⟨(R u76 Z598 76),Z2260,(R (R Z4147 u63 63) u127 127),(R u76 Z598 76)⟩,⟨(R u21 Z1044 21),Z2647,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u96 Z1580 96),(R u121 Z2943 121),(R u96 Z1580 96),(R u96 Z1580 96)⟩⟩,⟨⟨(R u65 Z128 65),Z2031,Z3784,(R u65 Z128 65)⟩,⟨Z773,Z2341,Z773,Z773⟩,⟨(R u85 Z1170 85),Z2677,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1712,(R u121 Z3040 121),Z1712,Z1712⟩⟩,⟨⟨(R Z297 u69 69),(R Z2139 u41 41),Z3875,(R Z297 u69 69)⟩,⟨Z923,Z2387,Z923,Z923⟩,⟨(R u121 Z1274 121),Z2698,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1796,(R Z3206 u122 122),Z1796,Z1796⟩⟩,⟨⟨(R u76 Z500 76),Z2218,(R (R Z4049 u63 63) u127 127),(R u76 Z500 76)⟩,⟨Z980,Z2484,Z980,Z980⟩,⟨Z1396,Z2880,Z1396,Z1396⟩,⟨Z1859,(R u96 Z3310 96),Z1859,Z1859⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1941 101),Z3708,(R u65 Z65 65)⟩,⟨(R (R u76 Z614 76) u92 92),(R u76 Z2264 76),Z4162,(R (R u76 Z614 76) u92 92)⟩,⟨(R u21 Z1080 21),Z2653,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u96 Z1587 96),(R u58 (R u57 Z2949 57) 58),(R u96 Z1587 96),(R u96 Z1587 96)⟩⟩,⟨⟨Z151,Z2048,Z3816,Z151⟩,⟨Z792,Z2356,Z792,Z792⟩,⟨Z1201,Z2685,Z1201,Z1201⟩,⟨Z1750,(R (R Z3100 u92 92) u122 122),Z1750,Z1750⟩⟩,⟨⟨Z343,(R Z2166 u122 122),Z3950,Z343⟩,⟨Z928,(R Z2432 u127 127),Z928,Z928⟩,⟨(R (R Z1337 u92 92) u122 122),Z2790,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R Z1814 u97 97),Z3264,(R Z1814 u97 97),(R Z1814 u97 97)⟩⟩,⟨⟨Z512,Z2223,Z4106,Z512⟩,⟨Z1015,(R Z2564 u49 49),Z1015,Z1015⟩,⟨(R u96 Z1530 96),Z2907,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z1869,Z3327,Z1869,Z1869⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1987 101),Z3756,(R u65 Z70 65)⟩,⟨(R Z665 u69 69),(R u76 Z2269 76),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1108 85),Z2657,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u96 Z1647 96),(R u58 (R u57 Z2953 57) 58),(R u96 Z1647 96),(R u96 Z1647 96)⟩⟩,⟨⟨(R u76 Z175 76),Z2054,Z3830,(R u76 Z175 76)⟩,⟨(R u96 Z811 96),Z2367,(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u96 Z1217 96),Z2689,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1756,(R u121 Z3137 121),Z1756,Z1756⟩⟩,⟨⟨Z455,Z2170,Z3978,Z455⟩,⟨(R Z933 u81 81),Z2444,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1364 u25 25) u59 59),(R Z2801 u117 117),(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩,⟨Z1840,Z3301,Z1840,Z1840⟩⟩,⟨⟨(R u76 Z542 76),Z2229,(R (R Z4123 u63 63) u127 127),(R u76 Z542 76)⟩,⟨Z1027,Z2586,Z1027,Z1027⟩,⟨(R u96 Z1538 96),(R u121 Z2935 121),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u101 Z1891 101),Z3515,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1933 101),Z3654,(R u65 Z19 65)⟩,⟨(R u76 Z547 76),Z2255,(R (R Z4140 u63 63) u127 127),(R u76 Z547 76)⟩,⟨(R Z1039 u92 92),(R Z2593 u122 122),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1544,(R u121 Z2940 121),Z1544,Z1544⟩⟩,⟨⟨(R u65 Z116 65),Z2025,Z3762,(R u65 Z116 65)⟩,⟨Z720,Z2325,Z720,Z720⟩,⟨(R u85 Z1157 85),Z2674,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u96 (R Z1655 u92 92) 96),(R u121 Z3028 121),(R u96 (R Z1655 u92 92) 96),(R u96 (R Z1655 u92 92) 96)⟩⟩,⟨⟨(R u76 Z185 76),(R u121 Z2100 121),Z3864,(R u76 Z185 76)⟩,⟨Z883,Z2381,Z883,Z883⟩,⟨(R u121 Z1265 121),Z2694,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1765,Z3200,Z1765,Z1765⟩⟩,⟨⟨(R u76 Z497 76),(R Z2195 u59 59),Z4030,(R u76 Z497 76)⟩,⟨Z968,Z2460,Z968,Z968⟩,⟨(R Z1390 u92 92),Z2839,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z1854,(R u96 Z3306 96),Z1854,Z1854⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u101 Z1938 101),Z3663,(R u1 Z45 1)⟩,⟨(R u76 Z600 76),Z2261,Z4150,(R u76 Z600 76)⟩,⟨(R u85 Z1060 85),Z2650,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u96 Z1582 96),(R u121 Z2944 121),(R u96 Z1582 96),(R u96 Z1582 96)⟩⟩,⟨⟨(R u65 Z129 65),Z2042,Z3786,(R u65 Z129 65)⟩,⟨Z775,Z2342,Z775,Z775⟩,⟨Z1180,Z2681,Z1180,Z1180⟩,⟨Z1723,Z3052,Z1723,Z1723⟩⟩,⟨⟨(R Z298 u69 69),Z2154,Z3881,(R Z298 u69 69)⟩,⟨Z924,Z2389,Z924,Z924⟩,⟨Z1288,Z2753,Z1288,Z1288⟩,⟨Z1798,(R Z3207 u122 122),Z1798,Z1798⟩⟩,⟨⟨(R u76 Z501 76),Z2219,Z4057,(R u76 Z501 76)⟩,⟨(R Z988 u81 81),Z2487,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1403,Z2884,Z1403,Z1403⟩,⟨Z1860,(R Z3311 u127 127),Z1860,Z1860⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1957,Z3716,(R u65 Z67 65)⟩,⟨(R (R u76 Z615 76) u92 92),(R u76 Z2265 76),(R (R Z4164 u63 63) u127 127),(R (R u76 Z615 76) u92 92)⟩,⟨(R u85 Z1103 85),Z2654,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R Z1605 u127 127),(R u58 (R u57 Z2950 57) 58),(R Z1605 u127 127),(R Z1605 u127 127)⟩⟩,⟨⟨Z157,Z2049,Z3820,Z157⟩,⟨(R u76 Z808 76),Z2358,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R u96 Z1213 96),Z2686,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1752,(R (R Z3101 u92 92) u122 122),Z1752,Z1752⟩⟩,⟨⟨Z400,(R Z2167 u122 122),Z3959,Z400⟩,⟨Z929,(R Z2433 u127 127),Z929,Z929⟩,⟨(R (R Z1338 u92 92) u122 122),Z2794,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R Z1817 u97 97),Z3276,(R Z1817 u97 97),(R Z1817 u97 97)⟩⟩,⟨⟨Z528,Z2224,Z4110,Z528⟩,⟨Z1016,Z2579,Z1016,Z1016⟩,⟨Z1532,Z2909,Z1532,Z1532⟩,⟨Z1870,Z3328,Z1870,Z1870⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1995 101),Z3758,(R u65 Z71 65)⟩,⟨(R Z668 u69 69),Z2270,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1109 85),Z2664,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u96 Z1648 96),(R u58 (R u57 Z2954 57) 58),(R u96 Z1648 96),(R u96 Z1648 96)⟩⟩,⟨⟨(R u76 Z176 76),Z2060,Z3858,(R u76 Z176 76)⟩,⟨(R u96 Z813 96),Z2372,(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u96 Z1219 96),Z2690,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1758,(R u121 Z3138 121),Z1758,Z1758⟩⟩,⟨⟨Z459,Z2188,(R (R Z3980 u63 63) u127 127),Z459⟩,⟨(R Z934 u81 81),Z2456,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1365 u25 25) u59 59),(R Z2802 u117 117),(R (R Z1365 u25 25) u59 59),(R (R Z1365 u25 25) u59 59)⟩,⟨Z1843,Z3302,Z1843,Z1843⟩⟩,⟨⟨(R u76 Z543 76),Z2240,Z4125,(R u76 Z543 76)⟩,⟨Z1031,(R Z2588 u122 122),Z1031,Z1031⟩,⟨(R u96 Z1539 96),(R u121 Z2936 121),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u101 Z1895 101),Z3578,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u101 Z1934 101),Z3656,(R u65 Z21 65)⟩,⟨Z564,(R u76 Z2258 76),Z4145,Z564⟩,⟨(R Z1040 u92 92),(R (R Z2618 u49 49) u59 59),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1545,(R u121 Z2941 121),Z1545,Z1545⟩⟩,⟨⟨(R u65 Z118 65),Z2028,Z3763,(R u65 Z118 65)⟩,⟨Z723,Z2329,Z723,Z723⟩,⟨(R u85 Z1166 85),Z2675,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u96 (R Z1657 u92 92) 96),(R u121 Z3029 121),(R u96 (R Z1657 u92 92) 96),(R u96 (R Z1657 u92 92) 96)⟩⟩,⟨⟨(R u76 Z187 76),(R u121 Z2106 121),Z3866,(R u76 Z187 76)⟩,⟨Z920,Z2382,Z920,Z920⟩,⟨(R u121 Z1268 121),Z2696,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1770,Z3204,Z1770,Z1770⟩⟩,⟨⟨(R u76 Z498 76),Z2214,(R (R Z4033 u63 63) u127 127),(R u76 Z498 76)⟩,⟨Z969,Z2461,Z969,Z969⟩,⟨(R Z1391 u92 92),(R (R Z2854 u117 117) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z1856,(R u96 Z3308 96),Z1856,Z1856⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1939 101),Z3665,(R u65 Z63 65)⟩,⟨(R u76 Z604 76),(R u76 Z2262 76),Z4152,(R u76 Z604 76)⟩,⟨(R u85 Z1062 85),Z2651,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u96 Z1584 96),(R u58 (R u57 Z2947 57) 58),(R u96 Z1584 96),(R u96 Z1584 96)⟩⟩,⟨⟨(R u65 Z130 65),Z2043,Z3789,(R u65 Z130 65)⟩,⟨Z777,Z2344,Z777,Z777⟩,⟨Z1182,Z2682,Z1182,Z1182⟩,⟨Z1727,(R Z3077 u59 59),Z1727,Z1727⟩⟩,⟨⟨Z332,Z2161,Z3915,Z332⟩,⟨Z926,(R Z2429 u127 127),Z926,Z926⟩,⟨Z1319,Z2764,Z1319,Z1319⟩,⟨Z1800,(R Z3209 u122 122),Z1800,Z1800⟩⟩,⟨⟨Z504,Z2220,Z4063,Z504⟩,⟨Z995,(R u121 Z2516 121),Z995,Z995⟩,⟨Z1409,Z2885,Z1409,Z1409⟩,⟨Z1866,Z3321,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1985 101),Z3721,(R u65 Z68 65)⟩,⟨(R (R u76 Z616 76) u92 92),(R u76 Z2267 76),(R (R Z4166 u63 63) u127 127),(R (R u76 Z616 76) u92 92)⟩,⟨(R u85 Z1106 85),Z2655,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u96 Z1642 96),(R u58 (R u57 Z2951 57) 58),(R u96 Z1642 96),(R u96 Z1642 96)⟩⟩,⟨⟨Z160,Z2050,Z3825,Z160⟩,⟨(R u96 (R u76 Z809 76) 96),Z2361,(R u96 (R u76 Z809 76) 96),(R u96 (R u76 Z809 76) 96)⟩,⟨Z1215,Z2687,Z1215,Z1215⟩,⟨Z1753,(R (R Z3102 u92 92) u122 122),Z1753,Z1753⟩⟩,⟨⟨(R u65 Z434 65),(R Z2168 u122 122),(R (R Z3960 u63 63) u127 127),(R u65 Z434 65)⟩,⟨(R Z930 u81 81),(R Z2434 u127 127),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1339 u122 122),Z2796,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z1818,Z3278,Z1818,Z1818⟩⟩,⟨⟨Z531,Z2225,Z4112,Z531⟩,⟨Z1018,Z2580,Z1018,Z1018⟩,⟨Z1533,Z2910,Z1533,Z1533⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3335,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩⟩,⟨⟨⟨Z87,(R u101 Z1999 101),Z3759,Z87⟩,⟨(R Z669 u69 69),(R u101 Z2304 101),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1111 85),Z2665,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u96 Z1652 96),(R u58 (R u57 Z2955 57) 58),(R u96 Z1652 96),(R u96 Z1652 96)⟩⟩,⟨⟨(R u76 Z178 76),Z2061,Z3861,(R u76 Z178 76)⟩,⟨(R u96 (R u76 Z815 76) 96),Z2374,(R u96 (R u76 Z815 76) 96),(R u96 (R u76 Z815 76) 96)⟩,⟨(R u96 Z1222 96),Z2691,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z1760 u97 97),Z3158,(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z2191 u41 41) u59 59),Z4022,(R u76 Z488 76)⟩,⟨Z936,Z2457,Z936,Z936⟩,⟨(R (R Z1367 u25 25) u59 59),(R Z2803 u117 117),(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨Z1844,(R u96 Z3303 96),Z1844,Z1844⟩⟩,⟨⟨(R u76 Z544 76),Z2251,Z4130,(R u76 Z544 76)⟩,⟨Z1034,(R Z2589 u122 122),Z1034,Z1034⟩,⟨(R u96 Z1541 96),(R u121 Z2937 121),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3579,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u101 Z1936 101),Z3658,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u76 Z592 76),(R u76 Z2259 76),Z4146,(R u76 Z592 76)⟩,⟨(R Z1041 u92 92),Z2644,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1553,(R u121 Z2942 121),Z1553,Z1553⟩⟩,⟨⟨(R u65 Z125 65),Z2029,Z3776,(R u65 Z125 65)⟩,⟨Z771,Z2333,Z771,Z771⟩,⟨(R u85 Z1168 85),Z2676,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u96 (R Z1658 u92 92) 96),(R u121 Z3039 121),(R u96 (R Z1658 u92 92) 96),(R u96 (R Z1658 u92 92) 96)⟩⟩,⟨⟨Z190,Z2117,Z3868,Z190⟩,⟨Z922,Z2383,Z922,Z922⟩,⟨(R u121 Z1271 121),Z2697,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1773,(R Z3205 u122 122),Z1773,Z1773⟩⟩,⟨⟨(R u76 Z499 76),Z2217,Z4042,(R u76 Z499 76)⟩,⟨Z972,Z2482,Z972,Z972⟩,⟨(R Z1392 u92 92),Z2859,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z1858,(R u96 Z3309 96),Z1858,Z1858⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1940 101),Z3668,(R u65 Z64 65)⟩,⟨(R (R u76 Z612 76) u92 92),Z2263,(R (R Z4153 u63 63) u127 127),(R (R u76 Z612 76) u92 92)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2652,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u96 Z1585 96),(R u58 (R u57 Z2948 57) 58),(R u96 Z1585 96),(R u96 Z1585 96)⟩⟩,⟨⟨Z141,Z2044,Z3791,Z141⟩,⟨Z781,Z2345,Z781,Z781⟩,⟨Z1189,Z2684,Z1189,Z1189⟩,⟨(R Z1737 u33 33),Z3095,(R Z1737 u33 33),(R Z1737 u33 33)⟩⟩,⟨⟨Z334,(R Z2164 u122 122),(R (R Z3917 u63 63) u127 127),Z334⟩,⟨Z927,(R Z2431 u127 127),Z927,Z927⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z2778 u53 53),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z1811,(R Z3210 u122 122),Z1811,Z1811⟩⟩,⟨⟨Z505,Z2221,(R (R Z4064 u63 63) u127 127),Z505⟩,⟨Z1013,Z2541,Z1013,Z1013⟩,⟨(R u96 Z1527 96),Z2900,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z1868,Z3322,Z1868,Z1868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1986 101),Z3722,(R u65 Z69 65)⟩,⟨(R (R u76 Z617 76) u92 92),(R u76 Z2268 76),(R (R Z4167 u63 63) u127 127),(R (R u76 Z617 76) u92 92)⟩,⟨(R u85 Z1107 85),Z2656,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u96 Z1646 96),(R u58 (R u57 Z2952 57) 58),(R u96 Z1646 96),(R u96 Z1646 96)⟩⟩,⟨⟨(R u76 Z172 76),Z2051,Z3829,(R u76 Z172 76)⟩,⟨(R u76 Z810 76),Z2366,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u96 Z1216 96),Z2688,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1755,(R (R Z3104 u92 92) u122 122),Z1755,Z1755⟩⟩,⟨⟨(R u65 Z446 65),(R Z2169 u122 122),Z3973,(R u65 Z446 65)⟩,⟨(R Z932 u81 81),Z2435,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2797,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z1839,Z3281,Z1839,Z1839⟩⟩,⟨⟨(R u76 Z539 76),Z2228,(R (R Z4113 u63 63) u127 127),(R u76 Z539 76)⟩,⟨Z1019,Z2583,Z1019,Z1019⟩,⟨(R u96 Z1537 96),Z2911,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u101 Z1889 101),Z3339,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨Z88,Z2009,Z3760,Z88⟩,⟨(R Z670 u69 69),(R u101 Z2311 101),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1112 85),Z2666,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u96 (R Z1653 u92 92) 96),(R u58 (R u57 Z2956 57) 58),(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩⟩,⟨⟨(R u76 Z181 76),(R u121 Z2093 121),Z3862,(R u76 Z181 76)⟩,⟨(R u96 (R u76 Z820 76) 96),Z2378,(R u96 (R u76 Z820 76) 96),(R u96 (R u76 Z820 76) 96)⟩,⟨(R u96 Z1223 96),Z2692,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z1761 u97 97),Z3188,(R Z1761 u97 97),(R Z1761 u97 97)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z2193 u41 41) u59 59),Z4026,(R u76 Z489 76)⟩,⟨Z945,Z2458,Z945,Z945⟩,⟨(R Z1388 u92 92),(R Z2804 u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z1847,Z3304,Z1847,Z1847⟩⟩,⟨⟨(R u76 Z545 76),Z2252,(R (R Z4132 u63 63) u127 127),(R u76 Z545 76)⟩,⟨(R Z1036 u92 92),(R Z2591 u122 122),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u96 Z1542 96),(R u121 Z2938 121),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u37 Z1911 37),Z3632,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1836921 ok1836921)
