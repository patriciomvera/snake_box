import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2351710 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522857) (lf 57349) (lf 57349)) (lf 1318945) (lf 96114251527134608856825886) (lf 69825498701911)) (node (node (lf 84122371432581) (lf 3473751) (lf 84122371432581) (lf 84122371432581)) (lf 10846928735012546469894) (lf 127007083520135) (lf 108203214782563847118569510)) (node (node (lf 1946361877) (lf 83572547584016) (lf 1946361877) (lf 1946361877)) (lf 7449468967) (lf 14966989007) (lf 13577312604388730732592)) (node (node (lf 7969822186296669536392) (lf 123158187999296) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015777091751) (lf 103367511432038939215151126) (lf 17249067233))) (node (node (node (lf 4630814725) (lf 3408183) (lf 4630814725) (lf 4630814725)) (lf 53330676293661) (lf 140200551768223) (lf 123710025162959)) (node (node (lf 42333143965709) (lf 3309923) (lf 42333143965709) (lf 42333143965709)) (lf 22542605918217) (lf 99135754527523827993837576) (lf 16175145191)) (node (node (lf 47830836387863) (lf 105563317338136) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446959) (lf 62127843418185) (lf 1007699)) (node (node (lf 1286173) (lf 1835104) (lf 1286173) (lf 1286173)) (lf 12953526441) (lf 5973401625) (lf 3293443))) (node (node (node (lf 4765048839) (lf 3547567) (lf 4765048839) (lf 4765048839)) (lf 123705863954577) (lf 141300197744801) (lf 1843297)) (node (node (lf 1187857) (lf 3244399) (lf 1187857) (lf 1187857)) (lf 8560118009301034107016) (lf 1794255) (lf 15906472108)) (node (node (lf 118207768879251) (lf 126454307012636) (lf 118207768879251) (lf 118207768879251)) (lf 106114751766697) (lf 132505178579145) (lf 17248887001)) (node (lf 8117414157133615939732) (lf 4362575931) (lf 15101272217) (lf 3211543))) (node (node (node (lf 40134925950983) (lf 3244363) (lf 40134925950983) (lf 40134925950983)) (lf 2751766533) (lf 13691822212) (lf 8302034753247350751392)) (node (node (lf 7674638256168252833928) (lf 3187075) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315365933) (lf 13758931085) (lf 140203773452495)) (node (node (lf 7896026202252887867526) (lf 117659019165736) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4094058517) (lf 5839151123) (lf 14093884496544902529118)) (node (lf 105014166282391) (lf 35738356244511) (lf 761947) (lf 3211553)))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 1204357) (lf 1204357)) (lf 53328528793629) (lf 106115691372719) (lf 69825364451415)) (node (node (lf 110511187370117) (lf 3440987) (lf 110511187370117) (lf 110511187370117)) (lf 127005338443943) (lf 963883583378350214) (lf 131407143297191)) (node (node (lf 237589) (lf 105562780467216) (lf 237589) (lf 237589)) (lf 11879702671) (lf 16040714439) (lf 141303419363537)) (node (node (lf 32437673631771) (lf 139650862661696) (lf 32437673631771) (lf 32437673631771)) (lf 855785096552431766) (lf 122610110881943) (lf 141304358772929))) (node (node (node (lf 10000375941) (lf 3522871) (lf 10000375941) (lf 10000375941)) (lf 53330676293649) (lf 1581121) (lf 123710025097375)) (node (node (lf 95118293082253) (lf 3424615) (lf 95118293082253) (lf 95118293082253)) (lf 10920940888539839889416) (lf 128106595147913) (lf 128108608430249)) (node (node (lf 30238650327059) (lf 1245208) (lf 30238650327059) (lf 30238650327059)) (lf 62126769446957) (lf 62128917192777) (lf 679987)) (node (node (lf 85837127663780156267462668) (lf 1884262) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1531963) (lf 6510288969) (lf 3416479))) (node (node (node (lf 13355786375) (lf 3342661) (lf 13355786375) (lf 13355786375)) (lf 123705863938201) (lf 9445602264933595545776) (lf 12986944728738600517712)) (node (node (lf 44532435656713) (lf 3408241) (lf 44532435656713) (lf 44532435656713)) (lf 163831125229612) (lf 7315529805) (lf 62129856897071)) (node (node (lf 100615582834823) (lf 100066161770526) (lf 100615582834823) (lf 100615582834823)) (lf 132503030833297) (lf 132505178579089) (lf 1007707)) (node (lf 1302559) (lf 532541) (lf 6376104027) (lf 3408153))) (node (node (node (lf 40133852274697) (lf 3359055) (lf 40133852274697) (lf 40133852274697)) (lf 11275640964) (lf 56630687899719) (lf 9445746396616225063072)) (node (node (lf 5570224147) (lf 3416479) (lf 5570224147) (lf 5570224147)) (lf 11879686285) (lf 8707854109071898083468) (lf 1144046262788145326)) (node (node (lf 18143619768329) (lf 131952670539816) (lf 18143619768329) (lf 18143619768329)) (lf 169328146415636) (lf 1531274456747098180) (lf 14093884494345342271550)) (node (lf 122606218076311) (lf 69823350956087) (lf 6510321741) (lf 3326241)))) (node (node (node (node (lf 872488965) (lf 3211569) (lf 872488965) (lf 872488965)) (lf 35736342749201) (lf 140200686117039) (lf 52232641437727)) (node (node (lf 110512261177481) (lf 3375457) (lf 110512261177481) (lf 110512261177481)) (lf 127005875364007) (lf 44535120453701) (lf 127558852591782)) (node (node (lf 83572884127876) (lf 1179664) (lf 83572884127876) (lf 83572884127876)) (lf 16040452263) (lf 8781650092566125265038) (lf 8892402629997261095088)) (node (node (lf 10404369013426501156891) (lf 126457259802696) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 104465886920854) (lf 999917878962077846) (lf 141303419248833))) (node (node (node (lf 13221666949) (lf 3309887) (lf 13221666949) (lf 13221666949)) (lf 88521357631641) (lf 1441187619047702576) (lf 140202699612319)) (node (node (lf 918828892453707908) (lf 3211625) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716168335497) (lf 7969930299079227113608) (lf 15638012073)) (node (node (lf 47830836371463) (lf 86871887822876) (lf 47830836371463) (lf 47830836371463)) (lf 62126769446929) (lf 101553901283135817486237712) (lf 8523800631)) (node (node (lf 103914386186381) (lf 139653412798566) (lf 103914386186381) (lf 103914386186381)) (lf 8254873627) (lf 123709622509769) (lf 3383707))) (node (node (node (lf 11208417415) (lf 3375433) (lf 11208417415) (lf 11208417415)) (lf 106113677861009) (lf 9445602263833815416992) (lf 12986944728738332016672)) (node (node (lf 114908697043081) (lf 3506545) (lf 114908697043081) (lf 114908697043081)) (lf 12483674284) (lf 7315628109) (lf 69826438291503)) (node (node (lf 118208171532435) (lf 123155906297886) (lf 118208171532435) (lf 118208171532435)) (lf 132504104607889) (lf 132506252353681) (lf 8255283261)) (node (lf 52229017165847) (lf 499757) (lf 104576584825608357357961242) (lf 3522841))) (node (node (node (lf 79791760533807327459983364) (lf 3391829) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 25841275035655) (lf 56630151012359) (lf 61029942616135)) (node (node (lf 10403111059) (lf 3539325) (lf 10403111059) (lf 10403111059)) (lf 12684992653) (lf 7449747535) (lf 62129856946257)) (node (node (lf 10330573011789929414664) (lf 117659958689846) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 34638307680279) (lf 1531274456746983444) (lf 141304358756543)) (node (lf 122606218043535) (lf 34638576148511) (lf 123709890977949) (lf 3211559)))) (node (node (node (node (lf 2483134469) (lf 3473717) (lf 2483134469) (lf 2483134469)) (lf 35736342732825) (lf 140200551866527) (lf 105785658228184424664121374)) (node (node (lf 7379454317793297612932) (lf 3490145) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1035923583082487942) (lf 57729796874311) (lf 62129454243881)) (node (node (lf 30238247673875) (lf 85772107743256) (lf 30238247673875) (lf 30238247673875)) (lf 8781505959783715618958) (lf 44535523123217) (lf 1007735)) (node (node (lf 120407194837147) (lf 1753174) (lf 120407194837147) (lf 120407194837147)) (lf 101717107875993) (lf 122060220711062) (lf 3195139))) (node (node (node (lf 2617319431) (lf 3440961) (lf 2617319431) (lf 2617319431)) (lf 88521357598865) (lf 1441187618913386528) (lf 140202699514015)) (node (node (lf 96217938927759) (lf 3244397) (lf 96217938927759) (lf 96217938927759)) (lf 8560118009301034123428) (lf 8560262142083443753096) (lf 7584194605)) (node (node (lf 84023517438318590189256710) (lf 109961632350236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030849705) (lf 132506252353743) (lf 2105561)) (node (lf 121508719730837) (lf 12819325083) (lf 119311441666201) (lf 3178765))) (node (node (node (lf 1122313) (lf 3490121) (lf 1122313) (lf 1122313)) (lf 7084274890716363292816) (lf 1459208065542299652) (lf 141302345490641)) (node (node (lf 7674566190327676371080) (lf 3506547) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315267629) (lf 15906513101) (lf 140203907735783)) (node (node (lf 118209782210711) (lf 139648580960286) (lf 118209782210711) (lf 118209782210711)) (lf 483379) (lf 712787) (lf 208915397312572)) (node (lf 52231030431771) (lf 105565801365676) (lf 122060556427418) (lf 3293467))) (node (node (node (lf 110510650499207) (lf 3539285) (lf 110510650499207) (lf 110510650499207)) (lf 56627600613383) (lf 118211393167559) (lf 61029808136231)) (node (node (lf 1677893651) (lf 3441023) (lf 1677893651) (lf 1677893651)) (lf 3288719399) (lf 7449862223) (lf 62129722499121)) (node (node (lf 119307817394327) (lf 131953610063926) (lf 119307817394327) (lf 119307817394327)) (lf 11437512784544503578646) (lf 48934106488855) (lf 140754602934462)) (node (lf 8191075032088930599054) (lf 69823216672815) (lf 1826911) (lf 3408169))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 155653) (lf 155653)) (lf 18144022470681) (lf 106115691405495) (lf 53332690001951)) (node (node (lf 92918464454789) (lf 3490135) (lf 92918464454789) (lf 92918464454789)) (lf 10847144907794660253702) (lf 127008023109831) (lf 131407277777095)) (node (node (lf 1677893637) (lf 85771570872336) (lf 1677893637) (lf 1677893637)) (lf 7449600047) (lf 16040730831) (lf 132507192107217)) (node (node (lf 7969822190145161576584) (lf 1572928) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091735) (lf 103367511405016791359471638) (lf 17249067201))) (node (node (node (lf 10000343173) (lf 3424567) (lf 10000343173) (lf 10000343173)) (lf 35736342700049) (lf 7084410014100092207262) (lf 140202833862871)) (node (node (lf 9887797121270329483268) (lf 3342691) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 57727112224777) (lf 99135754527527676485877768) (lf 132506789404873)) (node (node (lf 30238247673863) (lf 109961363914776) (lf 30238247673863) (lf 30238247673863)) (lf 35737416605737) (lf 44535388905489) (lf 1007667)) (node (node (lf 33537051025429) (lf 126458870415456) (lf 33537051025429) (lf 33537051025429)) (lf 12953526425) (lf 53332287348809) (lf 3318163))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (lf 123708011454623) (lf 106115557171377) (lf 53332690051105)) (node (node (lf 26939175854089) (lf 3285391) (lf 26939175854089) (lf 26939175854089)) (lf 385069) (lf 14631420108) (lf 1957999)) (node (node (lf 87421443301511) (lf 131951865233436) (lf 87421443301511) (lf 87421443301511)) (lf 132503030833321) (lf 114912724066449) (lf 17248755897)) (node (lf 8117414157133615939724) (lf 499771) (lf 14564270233) (lf 3277079))) (node (node (node (lf 22541666164741) (lf 3260747) (lf 22541666164741) (lf 22541666164741)) (lf 3020201989) (lf 1630279) (lf 9445746397716005191840)) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (lf 7315234829) (lf 15906611405) (lf 140203773452463)) (node (node (lf 7896026205551489900678) (lf 123156577386536) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4093943829) (lf 6241804309) (lf 14093884496544902529086)) (node (lf 122606352326807) (lf 69823350956091) (lf 6510321741) (lf 3244321)))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (lf 18144022437905) (lf 106115691372703) (lf 52232909938719)) (node (node (lf 110512261111941) (lf 3211615) (lf 110512261111941) (lf 110512261111941)) (lf 100616656707719) (lf 1035941177416278150) (lf 130857454854342)) (node (node (lf 172037) (lf 109960827043856) (lf 172037) (lf 172037)) (lf 16040468655) (lf 13893165199) (lf 141303419363505)) (node (node (lf 50029859676187) (lf 117661166649416) (lf 50029859676187) (lf 50029859676187)) (lf 104465954168998) (lf 119311441649815) (lf 17248952545))) (node (node (node (lf 11074117765) (lf 3391803) (lf 11074117765) (lf 11074117765)) (lf 87045020344130017658339344) (lf 35738356260897) (lf 140202833862815)) (node (node (lf 112710479126669) (lf 3457383) (lf 112710479126669) (lf 112710479126669)) (lf 10920940892388331929608) (lf 119310502109321) (lf 16175145161)) (node (node (lf 47830836371475) (lf 126454038577176) (lf 47830836371475) (lf 47830836371475)) (lf 35737416572945) (lf 53331750363153) (lf 13651140118577370775602)) (node (node (lf 85837127663781805736230924) (lf 1966192) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 4228358203) (lf 6510288921) (lf 3449251))) (node (node (node (lf 10134610055) (lf 3227975) (lf 10134610055) (lf 10134610055)) (lf 106113677893777) (lf 9445602264933595545760) (lf 106389051217826615441096736)) (node (node (lf 82209907429036952849072136) (lf 3441009) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1433773) (lf 6241755205) (lf 69826572574799)) (node (node (lf 118207768879239) (lf 105563719991326) (lf 118207768879239) (lf 118207768879239)) (lf 106114751733905) (lf 132506252353737) (lf 1007675)) (node (lf 18144022454295) (lf 4362575917) (lf 6376087635) (lf 3424537))) (node (node (node (lf 40134926016521) (lf 3457359) (lf 40134926016521) (lf 40134926016521)) (lf 11544076420) (lf 47833655336967) (lf 23757373539)) (node (node (lf 82814444134824463330082835) (lf 3441021) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906250925) (lf 1695823) (lf 1144045712428351662)) (node (node (lf 10330320810210796666888) (lf 139649252048936) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387141673934684180) (lf 1531274456747098132) (lf 115457101795695841518534718)) (node (lf 105014032031887) (lf 35738356146207) (lf 6510321693) (lf 3178789)))) (node (node (node (node (lf 1409359877) (lf 3375413) (lf 1409359877) (lf 1409359877)) (lf 53328528793617) (lf 140200686117023) (lf 69825364418591)) (node (node (lf 110512261243017) (lf 3408225) (lf 110512261243017) (lf 110512261243017)) (lf 127005875298439) (lf 48933166964805) (lf 130857387475110)) (node (node (lf 85771907383428) (lf 126453501706256) (lf 85771907383428) (lf 85771907383428)) (lf 12819226767) (lf 1712209) (lf 9445818464107209818288)) (node (node (lf 10404369013426501148690) (lf 131954818023496) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115288719529) (lf 122060287959190) (lf 1157564758318907584))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88521357631633) (lf 1441187619047702560) (lf 140202699579599)) (node (node (lf 17043571204103) (lf 3228009) (lf 17043571204103) (lf 17043571204103)) (lf 128104447402121) (lf 8560226109437932765320) (lf 1080992019110232232)) (node (node (lf 47832447049751) (lf 92369446043676) (lf 47832447049751) (lf 47832447049751)) (lf 91880723694654925561987088) (lf 123709085573321) (lf 7986798679)) (node (node (lf 121508719730843) (lf 139654083887216) (lf 121508719730843) (lf 121508719730843)) (lf 94905178124558541550665754) (lf 15101272279) (lf 3178761))) (node (node (node (lf 13355901063) (lf 3408201) (lf 13355901063) (lf 13355901063)) (lf 123705863905425) (lf 1613893) (lf 12986944727638820388896)) (node (node (lf 114910844559501) (lf 3539313) (lf 114910844559501) (lf 114910844559501)) (lf 1417261) (lf 7315496973) (lf 13503521126143398363182)) (node (node (lf 118209782145171) (lf 1294366) (lf 118209782145171) (lf 118209782145171)) (lf 8855301943827497320616) (lf 8855446076609906966728) (lf 7315628093)) (node (lf 52231030448159) (lf 499741) (lf 14967087323) (lf 3195163))) (node (node (node (lf 79791760605864921497911300) (lf 3424597) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 56628003282983) (lf 56630687883271) (lf 57731273252903)) (node (node (lf 84672462880915) (lf 3359103) (lf 84672462880915) (lf 84672462880915)) (lf 15906349229) (lf 6375989319) (lf 62129856946225)) (node (node (lf 10330573015638421454856) (lf 123157516910646) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 34638307581975) (lf 1761367) (lf 140203773386943)) (node (lf 122608365592727) (lf 69823216705591) (lf 123709890863261) (lf 3227943)))) (node (node (node (node (lf 4630618117) (lf 3506485) (lf 4630618117) (lf 4630618117)) (lf 53328528777241) (lf 105015642808479) (lf 123710025195735)) (node (node (lf 7379454317793767399558) (lf 3514795) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1035927981531652230) (lf 57729259970569) (lf 57731273269289)) (node (node (lf 47830433718291) (lf 86871619387416) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 62128917192783) (lf 974931)) (node (node (lf 120407060603027) (lf 126458199326806) (lf 120407060603027) (lf 120407060603027)) (lf 12416639145) (lf 1777753) (lf 3227907))) (node (node (node (lf 4764803079) (lf 3473729) (lf 4764803079) (lf 4764803079)) (lf 106113677910169) (lf 106115691389105) (lf 9371954918371161194702)) (node (node (lf 113810124972175) (lf 3309933) (lf 113810124972175) (lf 113810124972175)) (lf 8560081976655523119240) (lf 181425459019852) (lf 1639371844329504812)) (node (node (lf 84023517546408279781031942) (lf 117658213859356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106114751783057) (lf 123709085573265) (lf 2105529)) (node (lf 121508719730829) (lf 104466222637210) (lf 14564384921) (lf 3244301))) (node (node (node (lf 13745036271623) (lf 3539273) (lf 13745036271623) (lf 13745036271623)) (lf 8264866511433774596240) (lf 112713432342661) (lf 141302345490593)) (node (node (lf 7674638247921714299016) (lf 3539315) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094009381) (lf 14027432077) (lf 132507192058063)) (node (node (lf 118209782145159) (lf 100066832859176) (lf 118209782145159) (lf 118209782145159)) (lf 417811) (lf 745555) (lf 1711434935858593852)) (node (lf 52231030431767) (lf 103916332482716) (lf 1810525) (lf 3440925))) (node (node (node (lf 92919001325703) (lf 3359063) (lf 92919001325703) (lf 92919001325703)) (lf 30239724199943) (lf 127007486189767) (lf 108203214782563847118798918)) (node (node (lf 1946329107) (lf 3473791) (lf 1946329107) (lf 1946329107)) (lf 4228259887) (lf 7449731087) (lf 13577312605488510992464)) (node (node (lf 6789122479188201341064) (lf 139650191573046) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437512780695877238806) (lf 52232641372183) (lf 1153061708313116862)) (node (lf 8191210140627843104918) (lf 69823216672799) (lf 53332690034775) (lf 3424553))))) (node (node (node (node (node (lf 141838207991812) (lf 3195179) (lf 141838207991812) (lf 141838207991812)) (lf 18144022470673) (lf 106115691405471) (lf 69825498701903)) (node (node (lf 110510650499205) (lf 3539287) (lf 110510650499205) (lf 110510650499205)) (lf 10847144912193109417990) (lf 118211393151111) (lf 131407277777063)) (node (node (lf 1677893637) (lf 86871082516496) (lf 1677893637) (lf 1677893637)) (lf 11879702695) (lf 14027448463) (lf 132507192107185)) (node (node (lf 7969822190145161560200) (lf 126456722931776) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107859607) (lf 103367511432038939215052822) (lf 141304358904033))) (node (node (node (lf 11074084997) (lf 3473719) (lf 11074084997) (lf 11074084997)) (lf 53328528744465) (lf 9371810785588751548590) (lf 123710025162911)) (node (node (lf 86321394720901) (lf 3359079) (lf 86321394720901) (lf 86321394720901)) (lf 10920688686960707141640) (lf 99135754527527676485861384) (lf 15638257865)) (node (node (lf 47830433718279) (lf 117657945423896) (lf 47830433718279) (lf 47830433718279)) (lf 62125695672361) (lf 62128917192781) (lf 811091)) (node (node (lf 51129505521685) (lf 131956428636256) (lf 51129505521685) (lf 51129505521685)) (lf 12416524441) (lf 53332287348761) (lf 3326211))) (node (node (node (lf 10134560903) (lf 3227973) (lf 10134560903) (lf 10134560903)) (lf 88521223381137) (lf 106115288670369) (lf 53332689952801)) (node (node (lf 26939175837705) (lf 3342703) (lf 26939175837705) (lf 26939175837705)) (lf 483373) (lf 1679437) (lf 69826572574823)) (node (node (lf 100615985504407) (lf 139648446742556) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766673) (lf 132506252353741) (lf 140753059381432)) (node (lf 8117414155484147122316) (lf 4362575917) (lf 1008925627905540248) (lf 3293463))) (node (node (node (lf 40133852209157) (lf 3293515) (lf 40133852209157) (lf 40133852209157)) (lf 1315075283132653572) (lf 47834058006599) (lf 9445746397716005126304)) (node (node (lf 1543675923) (lf 3375485) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 14832738445) (lf 140203773255855)) (node (node (lf 1253401) (lf 1376296) (lf 1253401) (lf 1253401)) (lf 169328817618980) (lf 5570600981) (lf 14093884496544902398014)) (node (lf 122606352326799) (lf 35738356211759) (lf 794717) (lf 3277089)))) (node (node (node (node (lf 9798992004) (lf 3326251) (lf 9798992004) (lf 9798992004)) (lf 35736342749209) (lf 140200686117047) (lf 69825364451359)) (node (node (lf 92919001391241) (lf 3244383) (lf 92919001391241) (lf 92919001391241)) (lf 127005875314855) (lf 1035945575865442438) (lf 130857454854310)) (node (node (lf 86321931657363) (lf 117657408552976) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 16040845519) (lf 9445818464107210014928)) (node (node (lf 10404224882845128286226) (lf 123158724870216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954168982) (lf 122609976533143) (lf 17248952513))) (node (node (node (lf 13221601413) (lf 3211583) (lf 13221601413) (lf 13221601413)) (lf 87046200935750735069642768) (lf 35738356162593) (lf 140202699612375)) (node (node (lf 112710479093893) (lf 3506535) (lf 112710479093893) (lf 112710479093893)) (lf 10920940892388331913224) (lf 119311039013001) (lf 16175145129)) (node (node (lf 47832446984211) (lf 131951596797976) (lf 47832446984211) (lf 47832446984211)) (lf 62126769446953) (lf 62127843385361) (lf 8523800679)) (node (node (lf 88521223397525) (lf 2080894) (lf 88521223397525) (lf 88521223397525)) (lf 8254890043) (lf 5973286937) (lf 3514795))) (node (node (node (lf 11208351879) (lf 3293511) (lf 11208351879) (lf 11208351879)) (lf 123705863938193) (lf 9445602264933595480224) (lf 12986944728738600517664)) (node (node (lf 97316511015053) (lf 3457393) (lf 97316511015053) (lf 97316511015053)) (lf 1532077) (lf 7315497029) (lf 69826572574767)) (node (node (lf 118209782161559) (lf 109961766567966) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607913) (lf 123709085524113) (lf 8523833435)) (node (lf 34636831121435) (lf 4362575901) (lf 6376087579) (lf 3473689))) (node (node (node (lf 40134926082057) (lf 3178833) (lf 40134926082057) (lf 40134926082057)) (lf 1368103) (lf 56629748359175) (lf 1892455)) (node (node (lf 10134659219) (lf 3473789) (lf 10134659219) (lf 10134659219)) (lf 12684992677) (lf 5436465223) (lf 1974385)) (node (node (lf 84628054144109948558278664) (lf 105565330604086) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 169328817504276) (lf 1531272257321074708) (lf 141304358887647)) (node (lf 122606218076303) (lf 69823350956079) (lf 761933) (lf 3227941)))) (node (node (node (node (lf 2483101701) (lf 3391797) (lf 2483101701) (lf 2483101701)) (lf 53330676293663) (lf 105015911309471) (lf 69825364353055)) (node (node (lf 6198790635083801870468) (lf 3440993) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 819750800968704134) (lf 57729259987013) (lf 1908841)) (node (node (lf 1237015) (lf 131951059927056) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 53331750412361) (lf 9445818464106941382832)) (node (node (lf 87421711769747) (lf 139651399532616) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719513) (lf 118761685827734) (lf 3162371))) (node (node (node (lf 1105927) (lf 3375425) (lf 1105927) (lf 1105927)) (lf 106113677910173) (lf 11806208975238779502624) (lf 122609976598687)) (node (node (lf 43432789811215) (lf 3342697) (lf 43432789811215) (lf 43432789811215)) (lf 101716705222793) (lf 8560262138234951729288) (lf 1941613)) (node (node (lf 47832446984199) (lf 100066027552796) (lf 47832446984199) (lf 47832446984199)) (lf 91882494582086001678942224) (lf 132505178595529) (lf 7986798647)) (node (lf 88521223348365) (lf 12819341499) (lf 123709622509721) (lf 3211529))) (node (node (node (lf 13356032135) (lf 3424585) (lf 13356032135) (lf 13356032135)) (lf 123708011454617) (lf 5167980613) (lf 123710025212121)) (node (node (lf 97317584773257) (lf 3359091) (lf 97317584773257) (lf 97317584773257)) (lf 3288703013) (lf 14027432133) (lf 13503584177088541343790)) (node (node (lf 100615985488007) (lf 126454441230366) (lf 100615985488007) (lf 100615985488007)) (lf 8855234388183685070992) (lf 8855378520966094717072) (lf 208915397443676)) (node (lf 34636696870935) (lf 106115557187741) (lf 14832853147) (lf 3244315))) (node (node (node (lf 84122371432583) (lf 3473749) (lf 84122371432583) (lf 84122371432583)) (lf 30239321546759) (lf 12027664488512367419398) (lf 61029808365639)) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (lf 15906218125) (lf 7449731143) (lf 62129722695761)) (node (node (lf 10330573015638421438472) (lf 1490998) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11437260579116744491030) (lf 52232775721031) (lf 140754603065566)) (node (lf 122608365592719) (lf 69823216705567) (lf 123160135155916) (lf 3309863)))) (node (node (node (node (lf 2483200005) (lf 3522869) (lf 2483200005) (lf 2483200005)) (lf 35736342732817) (lf 140200551833775) (lf 140202833862875)) (node (node (lf 7379454317793767399556) (lf 3539297) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1384489) (lf 99135754527527676485877828) (lf 62129453998121)) (node (node (lf 17044108140551) (lf 92369177608216) (lf 17044108140551) (lf 17044108140551)) (lf 35737416622121) (lf 53331750412305) (lf 974899)) (node (node (lf 981886983818403986) (lf 131955757547606) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416639129) (lf 6510288983) (lf 3252619))) (node (node (node (lf 2617434119) (lf 3506497) (lf 2617434119) (lf 2617434119)) (lf 123705863954585) (lf 106115691389089) (lf 9371954918371161129118)) (node (node (lf 927837190414786694) (lf 3342701) (lf 927837190414786694) (lf 927837190414786694)) (lf 8560118005452542083208) (lf 1695949) (lf 132507057627309)) (node (node (lf 87421443301523) (lf 123155772080156) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607919) (lf 132505178595473) (lf 1908921)) (node (lf 6936696433977169445004) (lf 1548349) (lf 15101272265) (lf 3457297))) (node (node (node (lf 22541666164743) (lf 3162443) (lf 22541666164743) (lf 22541666164743)) (lf 1351717) (lf 13691846853) (lf 141302345375905)) (node (node (lf 7674638256168252850316) (lf 3252619) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3020201997) (lf 14832738501) (lf 140203907735759)) (node (node (lf 6715326495144419672198) (lf 105564391079976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959873587) (lf 679955) (lf 208914457788476)) (node (lf 88521357615255) (lf 1564735) (lf 6510321755) (lf 3490077))) (node (node (node (lf 110511187370119) (lf 3408215) (lf 110511187370119) (lf 110511187370119)) (lf 56628540203047) (lf 127008023060679) (lf 108203214782563847118798886)) (node (node (lf 172051) (lf 3506559) (lf 172051) (lf 172051)) (lf 7449485359) (lf 100949364644900102929432590) (lf 13577312605488510992432)) (node (node (lf 7969714099905612644488) (lf 109964048269376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11437512784544503480342) (lf 103367511432038939215151174) (lf 140203706269886)) (node (lf 8191210140627843104910) (lf 69823216607263) (lf 69825498701915) (lf 3457321))))) (node (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (lf 35736342749213) (lf 140200686117051) (lf 69825498701855)) (node (node (lf 92919001325701) (lf 3391835) (lf 92919001325701) (lf 92919001325701)) (lf 100617059377319) (lf 127008023044231) (lf 128108608413863)) (node (node (lf 204821) (lf 100065222246416) (lf 204821) (lf 204821)) (lf 12819243183) (lf 14966972615) (lf 132507192074417)) (node (node (lf 1269787) (lf 131954281152576) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 122610110881991) (lf 141304358904001))) (node (node (node (lf 13221568645) (lf 3506487) (lf 13221568645) (lf 13221568645)) (lf 53330676293657) (lf 9371806279240076607646) (lf 140202833862863)) (node (node (lf 95117487743109) (lf 3408231) (lf 95117487743109) (lf 95117487743109)) (lf 10920940892388331929636) (lf 119310502125705) (lf 15638257833)) (node (node (lf 47832447000599) (lf 123155503644696) (lf 47832447000599) (lf 47832447000599)) (lf 35737416605713) (lf 53331750395921) (lf 811059)) (node (node (lf 85837127663781805736280084) (lf 139653010145376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 864792845495894168) (lf 48934106505241) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3293509) (lf 11208302727) (lf 11208302727)) (lf 106113677893785) (lf 7121298999747529801888) (lf 53332555735073)) (node (node (lf 26940249612297) (lf 3375473) (lf 26940249612297) (lf 26940249612297)) (lf 483375) (lf 6241787981) (lf 62129856897103)) (node (node (lf 118208171548823) (lf 92369580261406) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607917) (lf 123709085556881) (lf 1040507)) (node (lf 8117414157133615890572) (lf 4362575901) (lf 1794139) (lf 3375385))) (node (node (node (lf 22541666230281) (lf 3342667) (lf 22541666230281) (lf 22541666230281)) (lf 95119098552453) (lf 56630151028807) (lf 9445746397715736690848)) (node (node (lf 1812111379) (lf 3391869) (lf 1812111379) (lf 1812111379)) (lf 12685025453) (lf 15906480269) (lf 1080995317645164718)) (node (node (lf 18143619768341) (lf 126455112319016) (lf 18143619768341) (lf 18143619768341)) (lf 169328817618964) (lf 6241853461) (lf 14093884496544365527102)) (node (lf 122608365609119) (lf 35738356211743) (lf 6510321693) (lf 3293473)))) (node (node (node (node (lf 1089541) (lf 3178801) (lf 1089541) (lf 1089541)) (lf 53328528793625) (lf 106115691307167) (lf 69825364418639)) (node (node (lf 110511187435657) (lf 3318163) (lf 110511187435657) (lf 110511187435657)) (lf 127004935774343) (lf 1646665) (lf 1071984270166769830)) (node (node (lf 86321931657349) (lf 123154966773776) (lf 86321931657349) (lf 86321931657349)) (lf 11745419407) (lf 16040714383) (lf 9445818464107210014896)) (node (node (lf 10404368998033204142098) (lf 1638472) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167352037526) (lf 122060287959238) (lf 17248821441))) (node (node (node (lf 11074183301) (lf 3277119) (lf 11074183301) (lf 11074183301)) (lf 87046201075363972919820304) (lf 11806208975238779502624) (lf 122610245099679)) (node (node (lf 112711552966797) (lf 3539303) (lf 112711552966797) (lf 112711552966797)) (lf 101716705222823) (lf 8560262142083443769540) (lf 132506789159081)) (node (node (lf 30238650327047) (lf 139648178307096) (lf 30238650327047) (lf 30238650327047)) (lf 62125695639569) (lf 62128917192721) (lf 8523800663)) (node (node (lf 88521223397517) (lf 131956831289446) (lf 88521223397517) (lf 88521223397517)) (lf 4228341787) (lf 53332287234073) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3342663) (lf 13355835527) (lf 13355835527)) (lf 123708011454621) (lf 9445602264933327044768) (lf 12986944728738600452128)) (node (node (lf 97316510998665) (lf 3482023) (lf 97316510998665) (lf 97316510998665)) (lf 1532079) (lf 5167947789) (lf 69826438291535)) (node (node (lf 100615985488019) (lf 117658348077086) (lf 100615985488019) (lf 100615985488019)) (lf 132503030800529) (lf 132505178546321) (lf 8523833403)) (node (lf 34636831121431) (lf 4094009373) (lf 8255135771) (lf 3490073))) (node (node (node (lf 79790579942186610048679940) (lf 3375445) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 30239724216359) (lf 56630687948871) (lf 57731273482279)) (node (node (lf 10403094675) (lf 3506557) (lf 10403094675) (lf 10403094675)) (lf 15906218149) (lf 6376005711) (lf 62129856946281)) (node (node (lf 10330573015638421454868) (lf 109963377180726) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1499191) (lf 1531274456344330260) (lf 141304358887615)) (node (lf 105014031999119) (lf 69823350956063) (lf 761885) (lf 3309861)))) (node (node (node (node (lf 4630585349) (lf 3424565) (lf 4630585349) (lf 4630585349)) (lf 18143888220177) (lf 140200551866551) (lf 105784551419033653416149022)) (node (node (lf 7379454313395251101828) (lf 3473761) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1035927981531660455) (lf 40136939708425) (lf 62129454243913)) (node (node (lf 17044108140563) (lf 139647641436176) (lf 17044108140563) (lf 17044108140563)) (lf 16040452239) (lf 62127843434569) (lf 9445818463007429755056)) (node (node (lf 102815008792731) (lf 123159664394326) (lf 102815008792731) (lf 102815008792731)) (lf 12953526455) (lf 999917878962077846) (lf 3187075))) (node (node (node (lf 1543577607) (lf 3408193) (lf 1543577607) (lf 1543577607)) (lf 123705863954589) (lf 1441187619047604256) (lf 140202699579551)) (node (node (lf 87420906365063) (lf 3178861) (lf 87420906365063) (lf 87420906365063)) (lf 6789194545579406164104) (lf 8560262142083443769480) (lf 7584194637)) (node (node (lf 84022336846697872777953286) (lf 105563585773596) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751783081) (lf 114912858284177) (lf 7986667575)) (node (lf 121506572181645) (lf 12685107355) (lf 14564384969) (lf 3293449))) (node (node (node (lf 7305658333200028598407) (lf 3457353) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 123708011454609) (lf 4899512325) (lf 123710025179297)) (node (node (lf 6493974569610265067656) (lf 3391859) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094042157) (lf 14832771277) (lf 13503584176538181550126)) (node (node (lf 118208171532423) (lf 131951999451166) (lf 118208171532423) (lf 118208171532423)) (lf 450611) (lf 8855446076609906966672) (lf 208915397443644)) (node (lf 52228882915351) (lf 106115557073053) (lf 14967070875) (lf 3277083))) (node (node (node (lf 92918464454791) (lf 3490133) (lf 92918464454791) (lf 92918464454791)) (lf 56628540153895) (lf 12027736546106405347334) (lf 61029808365607)) (node (node (lf 1677893651) (lf 3408255) (lf 1677893651) (lf 1677893651)) (lf 8707709976289488437388) (lf 5302181903) (lf 62129722695729)) (node (node (lf 101715631349911) (lf 126456051843126) (lf 101715631349911) (lf 101715631349911)) (lf 11437512784544503578662) (lf 52232775720983) (lf 140754603065534)) (node (lf 7010483411371519295630) (lf 34638307647519) (lf 121510666272924) (lf 3375401)))) (node (node (node (node (lf 4630683653) (lf 3359031) (lf 4630683653) (lf 4630683653)) (lf 53328528777233) (lf 140200551833759) (lf 123710025195679)) (node (node (lf 24740957921293) (lf 3228003) (lf 24740957921293) (lf 24740957921293)) (lf 26940786663461) (lf 99135164195684672269221896) (lf 1621353597059530792)) (node (node (lf 30238650343447) (lf 100065759117336) (lf 30238650343447) (lf 30238650343447)) (lf 62125695688745) (lf 53331750395977) (lf 1007715)) (node (node (lf 981886983952621714) (lf 139652339056726) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288604825) (lf 5973401673) (lf 3260675))) (node (node (node (lf 4764917767) (lf 3522881) (lf 4764917767) (lf 4764917767)) (lf 106113677910161) (lf 141300197744817) (lf 9371950412022486253726)) (node (node (lf 927837191354310790) (lf 3211631) (lf 927837191354310790) (lf 927837191354310790)) (lf 8560118009301034123400) (lf 1794253) (lf 16108069036)) (node (node (lf 100615582834835) (lf 1277980) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849681) (lf 123709085556937) (lf 1777849)) (node (lf 8117288054694580748428) (lf 4362575931) (lf 123709622395033) (lf 3358995))) (node (node (node (lf 40133852209159) (lf 3195211) (lf 40133852209159) (lf 40133852209159)) (lf 3020234789) (lf 13423386756) (lf 9445746397716005191888)) (node (node (lf 7674638256168252850312) (lf 3449251) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315234853) (lf 15906480325) (lf 140203907735727)) (node (node (lf 7895918115861830975622) (lf 109962437656616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405331) (lf 6107619411) (lf 2089087)) (node (lf 122606352326811) (lf 35738356244535) (lf 6510321755) (lf 3522845))) (node (node (node (lf 110512261111943) (lf 3424599) (lf 110512261111943) (lf 110512261111943)) (lf 56628540137479) (lf 118210990497927) (lf 108203214755541699262988326)) (node (node (lf 1946361877) (lf 3539327) (lf 1946361877) (lf 1946361877)) (lf 4228243495) (lf 14027448519) (lf 13577312605488242360368)) (node (node (lf 7969822190145161576596) (lf 117660629778496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 93696104730988573316399126) (lf 103366625961301253300994070) (lf 17249067249)) (node (lf 8191210140627843072142) (lf 96111964126363120197550110) (lf 53332690001999) (lf 3506473))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26d623485a30af9 0x26de23785ff0af9 0x22524dcc0810019 0x26f63e589bb91be) (w 0x17940b789bf8c9a 0x1d924e0c5ab020e 0x1cc41fd89c38e8e 0x271e2ac8580938b)) (q (w 0x27263aa87210ad1 0x272e203841105a1 0x273638d87210ec9 0x18a40ff80530a21) (w 0xb3c183830b033e 0x1f4044800c939f 0x161438d857e93a3 0x1f1c3d8887b0aff))) (q (q (w 0x180c2d2858582e6 0x180c2d2857e93a7 0x275e083836693ab 0x18cc2c749d986ae) (w 0x277647a887a93b7 0x1f1c4efc8f5103d 0xd5c0b7837913c3 0x27124f2c10713c7)) (q (w 0x23a447349e78c0e 0x1d544f5c89313d3 0xdda4f7c64d13db 0x99416483f904de) (w 0x1e5c3ce87eb100e 0x1cc400287950f36 0x13942e984c293e3 0x5ba272c1bd0382)))) (q (q (q (w 0x1d8a4f9c1270b42 0xedc0cf49f58d8a 0x1f1a4fbc1bf038e 0x27ee2c089f993ba) (w 0x209c3b2872306f1 0x220c3d587ad11f2 0x1ca42c049fd90fe 0x187426149ff8e3a)) (q (w 0xde2501c6271403 0x281e0998a0586ae 0x28262ac859f0ad5 0x23ca505c1470b25) (w 0x283e4728a0d91ea 0x184c508c7590eca 0x32509c7470e5e 0x285e09e8a158286))) (q (q (w 0x4040b54a19814a 0x27a44644a1b8432 0x287e37d8755143b 0xf1c510c0ff06cd) (w 0x4844ea4a238e52 0x28961d2895c93ab 0xb42513c23d0305 0x60a514c405081e)) (q (w 0x17044c64a2b8476 0x16f44934a2d8b86 0x21ba517ca2d1246 0x28ce43d8a3191ea) (w 0x289251ac8e9106d 0x28de3a28a258746 0x254251cc8e310bd 0x7da51dc2550476))))) (q (q (q (q (w 0x23d44484a3d8826 0x1944520c8f3147f 0x1ec446a872a9487 0x29163c4866291ab) (w 0x1de2523c8df102d 0x292e31b8a498826 0x293645588cf1101 0xe22527c9df1025)) (q (w 0x1d12528c28d083e 0x107c1c64a538d62 0x295e474887094ab 0x28fc43d4a599126) (w 0x204a52dc57d147f 0xa343484a5d8f62 0x248c48e847d14bf 0x298648f892b124a))) (q (q (w 0x20f4531c89b1131 0x2052533c65114cb 0x29ae2178a69946a 0xec62e783b10325) (w 0x173e4c48a5512d9 0x29b63d4881506d1 0x248c48e86a914c1 0x11f42ca4a619256)) (q (w 0x24741d0892094df 0x237c4394a25944a 0x29ce312859294e3 0x15f453ac7210ec1) (w 0x28f611d8a3c94ef 0x18dc2cbc47f0b2d 0x29ee1f4876494f3 0x1f4a53ec8f51069)))) (q (q (q (w 0x91c49847d391c6 0x4de3e0813694ff 0x7da540c9df1069 0x291c1b64a838462) (w 0x1aac3a24a859072 0x2a261d28932950f 0x19a2545c34105a1 0x23d44634a8d8a96)) (q (w 0x1f12548c8a5151f 0x2a0421b47a38f46 0x1f763d687dc8f8b 0x2192549c8e91191) (w 0xb2425d880b111e 0x13dc27d8a76952b 0x13ee1ee838c89ef 0x29de11d8413089d))) (q (q (w 0x203616487a71019 0x165254bc1331269 0x27342be4a9988fe 0x102c14583889537) (w 0x2a7e20981fe953b 0x2712550c6371415 0x12da551c64f1482 0x205226ac4b509aa)) (q (w 0x226c40d4aa591d2 0xda4554c877154f 0x29643294aab8ada 0x2abe20b82d0955b) (w 0x10dc53eca7d11e5 0x2ace53484389563 0x2ad61b587290add 0x21da55bcaad0ae1)))))) (q (q (q (q (q (w 0xd341604ab99136 0x92412389809577 0x9241188950957b 0x2b063128590957f) (w 0x1d92561c8f51149 0x1ca42b64ac58e9a 0x202e40582c8958f 0x2b2611e862b0ccd)) (q (w 0xafa547ca8f11e5 0x130a565c6a9051e 0x12e425b84dd08f6 0x14243754acd8d52) (w 0x2b4626f870c959f 0x141c2e984dd0985 0x1762569c6670cd2 0xd34227419b8336))) (q (q (w 0x90c3158a9e95ab 0x52c0a0800c953f 0x2b662f581aa95af 0x1abc16082ef0e1d) (w 0x2b7609f800c95b7 0xd3415f4adf8292 0x2b7c4bd4ae18d5e 0x2b96540843295c7)) (q (w 0xd9c573ca4711d5 0x17ac1e9875915d3 0x2b9c3ac4aeb81fe 0x1d62577c36d15db) (w 0x23c0be4af18bd6 0xc6c100843895e7 0x2bde23e899895eb 0x239257cca0f0ead)))) (q (q (q (w 0x1cc43ac837713be 0x25ba57dc74707d2 0x16a44914afd8b52 0x2c062d4898e95ff) (w 0x10ca581c3e906ed 0x2c1610087b1106a 0x111a583c5e50eb1 0x32584c30d060a)) (q (w 0x2c360878b0b821a 0xdda57bcaf71601 0x2c3e39883e915ca 0x10cc51aca3511cd) (w 0x2c4e1e48afa9623 0x2c5640a88e90ff1 0x2c5e08a80f50301 0x274458cc10f0309))) (q (q (w 0x274258dc13f15be 0x2c6c0c1817f021a 0x2bde2ce8af69637 0x141c58ec5d70c75) (w 0x23c258fc1ff03ee 0x1ca41b34b218f5e 0x2c9610a891a9647 0x1b4c25d8a39117d)) (q (w 0x23e44418a9a917f 0x208c41387ab0f5a 0x1cdc1f4860106ee 0x2c9e46f887e9537) (w 0x2cae2be8b2991f2 0x2a6c391872914f6 0x215254dc7310c02 0x128c44a8b2d91be))))) (q (q (q (q (w 0x1d5a598c651165f 0x208a590c8291642 0xddc411c8f911be 0x1ac4804b338eca) (w 0x2cde46e879a966b 0x1fea59cc005100e 0x2cf64658b3b91be 0x12ec0028b3710c1)) (q (w 0x27b64f68648966f 0x2cfe3d488e70eb1 0x194c5a0c9eb0eb1 0x2d161ab83649687) (w 0x15f25a3c8dd10c1 0x2d2e3978b498c02 0x2d3643888e910a5 0x1cc45a7c35706ed))) (q (q (w 0x2d4e520876496a3 0x7fc0fc83b90849 0x1e963d387a496ab 0x1e9e47e8a630c91) (w 0x23925abc9e70c0e 0x226c4414b5993ba 0x270a5aec82716b7 0x23e432687590856)) (q (w 0x1ec43d5889111ca 0x1cbc2be887b10fe 0x2d7e2f287470ab2 0x2d425b0c3c90eb1) (w 0xfa45994b5187d2 0x2d96392856c96c7 0x2d9e2f381090ad5 0x1cc430383fb1665)))) (q (q (q (w 0x100c2254b698e8e 0x1934532843296d7 0x2dbe52d864c96db 0x204c4ec83c91305) (w 0x1c6c1bb881f0f62 0x29643264b718e52 0x47c1e4894a96e7 0x207c40d837513b2)) (q (w 0x21bc43b87b10f5a 0x25d41ab8b710ad6 0x161c31b87450742 0x179457b868704da) (w 0x154186829507ba 0x104c4a74b71820e 0x1cdc1e4811f12fe 0xd5c1bb89d906ea))) (q (q (w 0x21bc3d8881f07ba 0x2dd643b87ad1036 0x104c4b682270c99 0x2dd44b889d51292) (w 0x1ec43d4887b1126 0x2dd62f2886f10e2 0xd043a284a70581 0x9744bf89cb0742)) (q (w 0x204c4ec83690792 0x25c41bb881f0f62 0x15ac38d87290ab2 0x1794231848916ea) (w 0x41c1ee85070bf2 0x9b4186829516e2 0x2dc657b868700aa 0x11325bac7370af9))))))) (q (q (q (q (q (q (w 0x2de61008b77877a 0x1dda5bac55916e9 0x2dc6494868916e2 0x10ca5bdcb110eb1) (w 0x2dfe1b38b7d94d2 0x1dd25c0c5290ca5 0x15aa5b8c68916e2 0x2d043264b838ab2)) (q (w 0xe061c08776970b 0xbae38a82eb0e19 0x27545c3ca3f0c99 0x107c4a98999041e) (w 0x1dd43bb85f90b0e 0x17945b883810e8a 0x2bdc344868708c6 0x161c3ba49d59252))) (q (q (w 0x1cdc50345878e8a 0x1c3417586c0940f 0xc14157829485d7 0x2e2651a875696e3) (w 0xabc14a839706a5 0x89c1e48b0e855f 0x2d741bd4b8b86ae 0x49c1ab857f171b)) (q (w 0x2e4635c8756971f 0x21624e9c12113a5 0x2e563ff8b939136 0x1a7429482ab0946) (w 0x1bcc3ab4b97865a 0x1f463d787d09733 0x2e764788b9b82ea 0x28a25cfc62f0b25)))) (q (q (q (w 0x11442278ba187ae 0xf542254ba3846a 0x2e961a082d11452 0x19425d3c2351746) (w 0x8d45d24ba98a5e 0x2eae53888ea974b 0x15aa5d6c7550ae2 0x21dc5d7c7590e42)) (q (w 0x206c3d587ad11d6 0x2e2c4ba4bb1902e 0x2ece3f582649717 0x2ed600287950f2e) (w 0x844ba837b0246 0x15741b3836907a2 0x15c42b5871b0e52 0x1eac40f881710e6))) (q (q (w 0x41c47288eb0f62 0x24fc1d08ba6902f 0x125d3c98312a6 0x2e9a5dbc79d0f36) (w 0x2e2c144835716d2 0xa3440b875907a6 0x17941368af7053a 0x26b414689750e8e)) (q (w 0x1eac439856a902f 0xd9c47587291717 0x127a5d3cbb10eb2 0x5d25dcc571169a) (w 0x27544d64bbb8f92 0x21ec5a58998977b 0x17942b5886f0f62 0x2f062ac8998977f))))) (q (q (q (q (w 0x28cc5a44bbf977e 0x2d262ac872f0ad6 0x2bdc231847d177d 0x118c57b8bbe9787) (w 0x2efe4948107177a 0x11343aa82011739 0xa4438783a70d6a 0x11225cec30d060a)) (q (w 0xb425e2c30d060a 0x1ca42b54bc7868e 0x2f2640a887106d2 0x2f2e18683050899) (w 0x5d25e6c06d131d 0x83c30389bf937e 0x263c205806d12a6 0xe5c3a2858b071a))) (q (q (w 0x194c29489aa979f 0x5d43e587ab112a 0x8042f2806d173a 0x2f3c14a8bc51796) (w 0x2f0c5df898f1306 0x1545d383bd0792 0x179457b86890d0e 0x24a408389d5102e)) (q (w 0x205c4b28bbd0e8e 0x1b0240bc92913aa 0x1366387871509b2 0x5ca4eac19703f5) (w 0xf245d34b9d80ce 0x2efe40688c4977b 0x25925e1c4cd0ea9 0x1fea5e2c975051a)))) (q (q (q (w 0x1ebc40047fb9376 0x2ef24ddc2ab1003 0x1ebc4144bbd820e 0x1d1c2f28bbc9797) (w 0x26aa5e7c92915ee 0xf743b14bd18d3a 0x2f4e18d86f3088e 0x194c155871b0402)) (q (w 0x21c444a87ff0ad6 0x1ea43d587ad11e6 0x214c42a88590f62 0x14a434e84a310a2) (w 0x17943a3898f00da 0x1d7c32087931356 0x14a434e84a28f57 0x26ac44ac06d0fff))) (q (q (w 0x239c3d48853131e 0x260c3c687ab0eaa 0x2f140838ba7077a 0xdbc2f2874704da) (w 0x1eae23e8af708c6 0xda25e2c1970385 0x20725eac10706ae 0x14a45dc47af8f5e)) (q (w 0x544d5898f0042 0x201c3ce879b000a 0xfe409181190592 0x206c1bb837b17aa) (w 0x21dc3d887ad103e 0xf441ab873110de 0x41c3a38ba70786 0x115c4c7479d8bca)))))) (q (q (q (q (q (w 0x24441a584468f5b 0x5d41bb822507ba 0x2cca40ec7c91042 0xb2425d83f90c0a) (w 0x2ee6398880310ba 0x20741bd81690ca5 0x2f243d488211126 0x2ee43cb87eb04ca)) (q (w 0x14a45848295053a 0x24fc4a989ab046a 0x156c3d6898f08aa 0x1e343ce85710ad6) (w 0x2bac398805508c6 0xef4136835716d2 0x1d1c5d383c307a2 0x1e7657b85e5020e))) (q (q (w 0x260a40ecb390591 0x11f43d589750f3a 0x2f3c40b89290e76 0x1eae35a87548f3b) (w 0x1c8c584cbb106cd 0x2ef41e481071673 0x2ef63c189829773 0x2ee43ce8bc9935a)) (q (w 0x205c2f2892915ee 0x201e40382c88f3b 0x15aa5e7c72706ed 0x1d525ebc7551756) (w 0x21bc472856b0e42 0x2f6e03684a097b3 0x1d725eec8610975 0x1c843ac4bdf946a)))) (q (q (q (w 0x21c4473856917c3 0x233c4664be38f52 0x1df25f2c897119b 0x23a43e44be7861a) (w 0x293c5814be9902a 0x41c1b44b038e62 0x47c1fd89e497d7 0x233c42b4bed8e62)) (q (w 0x5d45f7c7cd10af 0x2fce5a6856c97e3 0x2fd6294852f1215 0x2fde3d488710ae1) (w 0x2fc60368bf10ffd 0x2fe60ba89bd0ca5 0x2fee398811f06f9 0x2ff6113821b126d))) (q (q (w 0x1f225ffc7230ec9 0x178c2b44c0194ae 0x1e5c3ca80049807 0x1e5e1fd8bfa8f2b) (w 0x1ff25fdc9dd1025 0x30163e687fd919e 0x160a603c9f90b05 0x49c1ab8c09971a)) (q (w 0x10343bb4c0b8e6e 0x303e3c189ac981b 0x41c5a48bb91791 0x18045af4c118bca) (w 0x2bdc2318c1096bf 0x304e3d78bea9823 0x5ba608cc111331 0x15aa60ac56b1802))))) (q (q (q (q (w 0x30444944c179802 0x111a3cec8170f3a 0x83c4e94817847e 0x1f2e46f87ca93a7) (w 0x30660b78c119072 0x306e49a8a9b1289 0x307639b83e706f9 0x2e1e3008b871695)) (q (w 0xdd260fc5591695 0x25c21bac37d0e3a 0x25221bec97f072e 0x2fa41b44c218242) (w 0x30961ab837a9847 0x5ca5c7c737171d 0x30a621c8c279822 0x2dee3a383e916f5))) (q (q (w 0x1df2615c1150719 0x1cec1c64c2d883e 0x30c60818174985f 0x1ec63d8881f06f5) (w 0x2b945a74c33823e 0x30de05480dc986b 0x30e61b387230eb1 0x1ea63d4881511ce)) (q (w 0x20563e78aa706cd 0x15fc553ca3f0ca1 0x30f61a480dc9877 0x3ca61fc11503fd) (w 0x10643be4c41832a 0x2e6c44e4c4385a2 0x311639183669737 0x311e477881b1871)))) (q (q (q (w 0x35c06f80ab0aa5 0x29943294c49848a 0x307c2948aa69897 0x2a9e300896f12f2) (w 0x2d8a626c08101b1 0x154a5b1c3570e62 0x244406f80d709b6 0x26ac5cb805900d6)) (q (w 0x313e320898f1306 0xfa45a8832d0f89 0x1f1610089751356 0x207c628c8f50fed) (w 0x267454d897898a7 0x23450c80d898ab 0x306c4838a1996aa 0x85411082291292))) (q (q (w 0x9b454d8aa70402 0x2a6e214875f08c6 0x253c49d8a191219 0x10a410a82210452) (w 0x243404680de9433 0x286421b831b0662 0x24ec122890c9433 0x2c3c21b83c70662)) (q (w 0x23d441a8a190402 0xd5c1f48b51103e 0x13fc2838a9b12e2 0x1d7c02a84890a16) (w 0x2866136846318aa 0x2d9a54dc7371811 0x2a9e2ac85e7155a 0x5fa556c2010309)))))))) (q (q (q (q (q (q (q (w 0x2c22604cb0d0462 0x251260dc3d30212 0x5fa62ac9591812 0x2d245c380f50402) (w 0x4540998c1b18aa 0x154231826d1536 0x1cec2ac85e506ae 0x1e7457b89990e72)) (q (w 0x316607781f898af 0xc3c05e808d0529 0x23dc3b283dd03ee 0x239c39880ef11d2) (w 0x8c5838bc9001a 0x28ac49f817f07a6 0x1ce460484290476 0x2512077c0550e76))) (q (q (w 0x260c5b18bc99836 0x17941ab826d01de 0x15439d87391812 0x3bc3a38bc881df) (w 0x51c2c98c090bf2 0xd5c39c873b00aa 0xf9c5a740ef8bca 0xd5c1368b6896c7)) (q (w 0x120c07789ad12a6 0x3be3ce8af718ae 0x2f261e482151709 0x15aa077c0ef12e9) (w 0x79c4e6817f01ea 0x2e9a0f3c3dd0bf2 0x79c2c9893b0212 0x23a446f88f710e6)))) (q (q (q (w 0x2d7c3ac88e711d6 0x30244d683c90bca 0x1cec39c84631306 0x31542f28c1a83cf) (w 0x102c0f387230e8e 0x1cec0e48145185e 0x2df41b241e78e72 0x238c40282c896fb)) (q (w 0x30265df86d2900b 0xf0c1fe84f10de2 0x19243b2876105c2 0x224447c87550eb2) (w 0x21fc47a88df11ca 0x1d1c397857f10f6 0x45423189990c0e 0x2e1262ac5e5029a))) (q (q (w 0x260a62bc3d30412 0x24fc586817f048e 0x1cec2f28bc918ae 0x315430387470e72) (w 0x79c4a989ad0cda 0x1e7457b805501de 0x13c41818c0881df 0x270c17086f10786)) (q (w 0x1d543ac86490ec2 0x237c472889111f2 0x307c43d887f11ea 0x79e2f287470e5e) (w 0x79a43fc3571625 0xd5c5b441e78c02 0x1ae41e887569627 0x315651f864896d3))))) (q (q (q (q (w 0x2f24326871914b5 0x15644c18603042a 0x3bc3c18af708c6 0xe7458d4a5b8bca) (w 0x296e52d89989637 0x28e625d8a391115 0xf625e4c0a51899 0x6fc1738c4d876e)) (q (w 0x317606e81c718b7 0x33c15787390309 0x1df2067c77f060a 0xabe1678295082e) (w 0xf640e0819512a5 0x33c06f808d055e 0x2f240068c5d0152 0x24ca067c783161a))) (q (q (w 0xabe02c808d172e 0x36418282e91885 0x24c4157c2af01be 0x884100826d019e) (w 0x654043800c85d3 0x2a6c08a81f902f6 0xa5448383a506ae 0x118c136830d083e)) (q (w 0x2a6a20bc055161a 0x4540a2890706ae 0x2414481841703fe 0x13fc28585f505d2) (w 0x122425e84c10a0e 0x154231826d091e 0x8044cc85590c82 0x105a174c2290442)))) (q (q (q (w 0x1543be830d017a 0xe940498184882f 0x170c58d4c438b86 0x5f40ca89d09637) (w 0x2a6c1ec811509ca 0xa541ab82cb059e 0x105c6218b1b120e 0x242c586847b0b86)) (q (w 0x118c13689051206 0x1e7457b868900aa 0x139611482210402 0x175c4988b0d0381) (w 0x130c3be86310ba6 0xc341ec80df0a86 0xb2c1678305061e 0x310c14a45d7811e))) (q (q (w 0x274602a8b0d1636 0x15423d85d7127e 0x7e262ec79d0d12 0x2f240068a17032a) (w 0x317e28384ff0a16 0x3174244894d1272 0x1a2402a82e909ca 0x1e0c52d89990ab2)) (q (w 0x80457b879d01de 0x175c4e842e98442 0x255c48a8c5f0912 0x88411482e91286) (w 0x1e7434480550402 0x296c07787830efe 0x21dc44d8c4685d3 0x3174272cb670212)))))) (q (q (q (q (q (w 0x175e2ac85e515ee 0x1e742eb823912a5 0x24c42948aa68baf 0x8e41228957129a) (w 0x15642f284e498bb 0x317c4ab44e58792 0x1540674c5f9286 0x33e28584ff0a0e)) (q (w 0x33c49882af1271 0x17d462e84e518be 0x130428384ff0a16 0x9b42eb8489097a) (w 0x1904344805508c6 0x1dfc3c18a5b1332 0xf2457b879d01de 0xcc421a40cf85d2))) (q (q (w 0x20f43be83dd1222 0x14a432988991136 0x20f421c42af8bca 0x139632988991136) (w 0xabc48583310a5e 0xf242f28af70d12 0x15424485071356 0x175e1958438855f)) (q (w 0x8c441e8c4312d2 0x22644a1889b161a 0x2f9a62ec653154e 0x15f411889d10bf2) (w 0x1d645b387191286 0x23d4477887110f6 0x224c448889b11d2 0x15642f284631132)))) (q (q (q (w 0x107c5a7897890f7 0x1d6438c877d07ba 0x27461e4882711de 0x25e41ab81351535) (w 0x250c00282311636 0x15ac5b3801f01fa 0x274444d88770ad2 0x12ec43088dd0f36)) (q (w 0x21ec32685f90bf6 0x245462e85270a3a 0x154231826d12ae 0x14761e485590bca) (w 0x24144818231082d 0x193432985f90a5e 0x179443b889916ce 0xcc448344178ab2))) (q (q (w 0xf7420f8435169e 0x10d419889048a4f 0x17e43be83dd0a4e 0x23bc3ac871916de) (w 0x105c44d883d104e 0x33c157847b0a3a 0x118c13683c905d2 0x26642ac85e50d12)) (q (w 0x1e74077877f14b6 0xf4c49b40cf95ee 0xdfc5ae8582855f 0x33c4c142e98e6e) (w 0x2952067c0ef0f06 0x5342c94417828a 0x164c0a689748a3b 0x16ec28e45278b76))))) (q (q (q (q (w 0xe945f382948f37 0x207c582818490c3 0x2b5c1ba8295010e 0x164c1ee830d022a) (w 0x2c2407a88610efa 0x9b43cd852706ae 0x149e2f283c90b76 0x226c4138b6312a5)) (q (w 0x2e1432687191132 0x1cec1e4817f0402 0x9b41ab8b0901ea 0x1e6e2fc85e50792) (w 0x1dc43cd8c2f12e9 0x154293858d0c6e 0x1e0c06789830b76 0x1e7457b868901de))) (q (q (w 0x15450c8294819f 0x79c4bf40ef935a 0x3be23180ef1312 0x23a443e8c1f1331) (w 0x118c3a3875911ce 0xef4293c9ad0bca 0xee45d284268f37 0x91c0e084510896)) (q (w 0x79c49d41c1961a 0x70429383d3128a 0x1dd417580ef0f36 0x130428384ff0bea) (w 0x16ec2e18489097a 0x19b414a83a50e8a 0x1a24343805508c6 0x33c3ce8af70c82)))) (q (q (q (w 0x19b40f3899881df 0x7064d685bb08c6 0x109e3b08a8f0df9 0x702293c6cd063e) (w 0x170c24485070eea 0x1541ce87450b76 0x1e7457b86890d0e 0x1f14627479b819e)) (q (w 0x21fc4ad47c59306 0x11f424187c5146e 0xe8c26c81e71332 0x19b413681c10e8a) (w 0x1ddc2f2830f08c6 0xb2c1828289061a 0x1e74067879b01de 0x26b4343868915ee))) (q (q (w 0x1e6c077830d0eee 0x1222067c689019e 0x161c2e187750a0e 0xe9414a40ef8e8a) (w 0x1ddc18680ef073a 0x1dda077c055135a 0x70602a8295061a 0x26644ba85591815)) (q (w 0x293c1b3479b9252 0xf240998c1d0f3b 0x247c512891b06ae 0x2a041ba47c58b42) (w 0x243408f8331086e 0x26744bf894f12e2 0x3d43cd87c5124a 0x80400680db01e6))))))) (q (q (q (q (q (q (w 0x12e4334845b09c2 0x1364501853f159a 0x108c05f82cd0772 0x16f430e862b02c6) (w 0xf7414e846304da 0x1dd428384890eee 0x70414483a10562 0x154344868716e2)) (q (w 0x265c2d08b8e82c7 0x17e40b1892712e6 0x33c231826d0eea 0x16b44c641638d12) (w 0x1e6e3ba8623124e 0x41c1ba89e102dd 0x25cc4c0811f041a 0x1f1631b862312a2))) (q (q (w 0x1dd240fcae90ead 0x1ddc1ee826d0f8a 0x249c31187748f8b 0x58c23e879b0f8a) (w 0x33c34481c10742 0x26820b1c6890702 0x1dd428384890b7a 0x1540b187450b0e)) (q (w 0x26b406786890d0e 0x3be343868901de 0x26820b1cb3d0555 0x3bc4d68781019e) (w 0x70660c843881df 0x164a1c0c5ef1835 0x1ad417b45878c6e 0x1f161188c428f37)))) (q (q (q (w 0x218630983ef0ec9 0x21de1ce81450719 0x21ee1e985ef174d 0x282443fcbab0eb1) (w 0x22661e981090bde 0x27461fd813305d1 0x1a741558c0502e9 0x11ec2e24a1980da)) (q (w 0x1b41554a5b8906 0x1c7c3b54acd8d3a 0x1c9433d4ae98cf6 0x272a582c58315ef) (w 0x2c262258451068a 0x1d8258dc0b901bd 0x17bc2b54b3d8d8a 0x6240c58a9496bb))) (q (q (w 0x2e3e54786fe8317 0x237c47c4ba58ec2 0x24003815e97cf 0xc2c17383549817) (w 0x129260cc44f0896 0x18842c74c1b969a 0x317630d858e989f 0x15aa62fc1530b29)) (q (w 0x242a630c9c71466 0x22b2631c06d00ce 0xf5c1684c659136 0x18ac3bc4c6787aa) (w 0x21fe43f856a98d3 0x305c0b64c6b8bde 0x173e2e7894a982f 0x2162636c74718d5))))) (q (q (q (q (w 0x4842e7485998ca 0x40463645cf822a 0x31be127845098cb 0x2fbe2518bef02d9) (w 0x31c60298055071d 0x1ba2639c5f70cbd 0x1b4454a4c758a12 0x1c9433f4c778d9e)) (q (w 0x1bf4548867a98f3 0x31ee46f88ca9523 0x2a5263ec30d0531 0x1ae41f983f90c12) (w 0x1d8c3b084ef0992 0x231c47c86ff0dfa 0x229445488f511be 0x1cb43a382770d02))) (q (q (w 0x231c37f4c7f8d8a 0x320e136838e9903 0x1652642c0470305 0x31c463e4c87829a) (w 0x5342ca838f071a 0x604124811298fb 0x2c00380470306 0xe3c1c6830d0532)) (q (w 0x282451985829913 0x156439984690b3e 0x322e30989c49467 0x20943b5872306fd) (w 0x22ac46f88cf11f2 0x22b433f476b9152 0x220e44187271136 0x2ad2646c5c11251)))) (q (q (q (w 0x2ad608483d30bde 0x113c228840918cd 0xb446338b6a991f 0x2dae6478347067a) (w 0xba2648c6c50df9 0xba639985831106 0x2104393882906fd 0x322c3b588ff0cfa)) (q (w 0xdfe1fd81330c26 0x23ca3b5cbab0eb5 0x2f9c454482994ba 0x144c2fc86669107) (w 0x23ce51888f294bb 0x28a2518c7471749 0x2e962258451068e 0x28ca455c8cf1155))) (q (q (w 0x14e43334be78bde 0x325631286669927 0x325e29c86210ccd 0x198a64cc5f30cd1) (w 0x229264dc61b0be2 0x22458c48a598a2 0xf4c2f78a1298a3 0x17e41ee89c2993b)) (q (w 0x1ddc342838a993f 0x1a1c1c74ca1881a 0x328e0a686878b2a 0xe3a652c899127d) (w 0x329e2c0826d022a 0x32a60c1802302fd 0x1e2c655c6a10e89 0x215663d8854995b)))))) (q (q (q (q (q (w 0x1ac29684a50e02 0x32be182844e98f7 0x112c22883451451 0x30ae1ee8c2a9963) (w 0x11442018409178d 0xa441c54bc78896 0x31e663c85828523 0x32ce35a845309d1)) (q (w 0xeea65ac40305a1 0x2ca44e34cb7832e 0x32ee206838a9973 0xc341c380510529) (w 0x32f62ac899a870f 0x32fe4ce84691325 0x4cc3098cb91915 0x1243484c8b8e6e))) (q (q (w 0x33062fc81fe9973 0x12661c6c51461 0x27c0c547a58f4a 0x27e10281a70356) (w 0x28ca0c5c59f1915 0x32bc1c54cc58266 0xa4c1c74cc78812 0xdfe362837e8527)) (q (w 0x33264bc813312ad 0x7fa665c4690d01 0x2dc06f4ccd8172 0x33463978860999f) (w 0x1f6c2be81d7034d 0x21cc47488df10fa 0xfbc50941d790e2 0x21c620e8aae8fb7)))) (q (q (q (w 0xe2a439c5ef0eb1 0x21542514aaf8622 0x215629686c50dfe 0xe22669c6230b25) (w 0x1bf266ac26d07ba 0x2452473c8e71526 0x1f6a549c32d0656 0x20fa66bc3cd0bde)) (q (w 0xfbc21a483f9082 0xe2418781fe99b3 0xc141c4430f8836 0x2184594858099b7) (w 0x1cbc3a38cdd8c26 0x3386172835299bf 0x24b2671c7470eb1 0x3192672c901065e))) (q (q (w 0xcbc4854ce78ab2 0xcbc4884ce99326 0x28a42274ceb9356 0x1cdc1bf4ced8486) (w 0x33be2cf89c686ff 0x198a454c8df1151 0x4245ae48df8bf2 0xb2c16783da99e3)) (q (w 0x102466d844e87b7 0x31862ac8c6099b7 0x28c2679c6c30d25 0x15f267ac32f0a5a) (w 0xcbc4c34cf788d2 0x2be44e14cf99212 0x33ee0a2817e95f3 0x1dd2651cca318f9))))) (q (q (q (q (w 0x1d1c3b14cfd8d06 0x2a1e2de8a8699ff 0x2502430c74710c1 0xf743bc4d01879a) (w 0x2112681c72306f2 0x2d1e22c84bb168e 0xfbc5584d058d6e 0x10643bc4ab190c2)) (q (w 0x184c4e14d0785a2 0x2a1e3c58a869a13 0x29e254ec1551539 0x1fc5654a7982ae) (w 0x307e2ce8c1e9597 0x26d25e4c2451791 0x1cb44fa49b58e66 0x26de39989b69a17))) (q (q (w 0x2a6253dc73114f5 0x16bc44a4d0d8b6e 0x30760998c1c912b 0x3422430c72f10c1) (w 0x1cc44fe4d098e5e 0x2b6e1a18ada93fb 0x2d7a5a4c59d1691 0x49c2e74b5f8b3a)) (q (w 0x21ee084887a8b9f 0x339a553c59d154d 0x8fc6584ce78b42 0x13de30784f69963) (w 0x79a599c7311665 0x17ac62b41e78b3a 0x2ba63968ae898af 0x2ac263dc32f18f5)))) (q (q (q (w 0x1c646814ab18e5e 0x273e18489ce9a07 0x31fa42ac69710a9 0x1e840024c7f8d32) (w 0x1e663cc80048f43 0x3aa002c79f0009 0x200c16440eb8f7e 0xb2640482c88f3f)) (q (w 0x12ea1d9c82b0765 0x217c25d47bf90ba 0x202643184ba9007 0x12ea415c8650975) (w 0x21a427e44bb90ce 0x13f643584fc90bb 0x174242fc8870ba1 0x227c33545d19112))) (q (q (w 0x2196451866a90c7 0x1caa335c8a10cd5 0x236c395486791ae 0x1cae46c872a90d3) (w 0x2172075c8f501d5 0x23a41d9485d91ea 0x217e474885e8767 0x1ef2433c8e910cd)) (q (w 0x233c27e47bd919e 0x1f3e44d87ce89fb 0x1e7a3efc8410fbd 0x23843df479f91c2) (w 0x1e6647187988f7f 0x1fb2401c8e31005 0x23743f947ed91ba 0x210646e88448fe7))))))))) (q (q (q (q (q (q (q (q (w 0x22ca422c8dd1095 0x2374431484b91ba 0x16461800490c7 0x2022164c8c30591) (w 0x223c3db48099186 0x1f6644787d88f6f 0x211a3f3c88f0fcd 0x223c4264847911e)) (q (w 0x1e8644787a0909b 0x1fa2415c88f1055 0xe4c54e47e99066 0x13de39784f69067) (w 0x273a435c69d18f5 0xd6440e48878016 0xd9c130888986b6 0x1ea441b488f86da))) (q (q (w 0xf1c2f784391137 0x4cc1bc489f8212 0x2f2c1bc48a187ce 0x28ca459c8ff1147) (w 0x4241e98cf103ae 0x75e2f784690ab2 0x2b2c15e82e504d5 0xe32461c28f0d52)) (q (w 0x11ac5db48cf90e2 0x235e2c0857f0ac2 0x23661f783e712f5 0x75a46dc1490019) (w 0x281a0ebc59f0e66 0xf9c46ec3570f3a 0x238e4fe89c691c3 0xd92474c411089d)))) (q (q (q (w 0xd1465a48f59566 0x273e228844b0676 0x2cda54ec5af1701 0x1292559c55d0ab6) (w 0x30042b84acb8a52 0xd9a63dc1751703 0x2b1e5528a57158e 0x207259ccb39174d)) (q (w 0xb425d3c27304f2 0x2eda65ac3450676 0x17f45624d0f8232 0x146c29284ba958b) (w 0x344e19684389a23 0x3ca68ac7d111a5 0x8fc4884d1782a2 0x143e14d1992a6))) (q (q (w 0x193268dc13b0f87 0x17f45628d1d9482 0x102c1c64ac58bba 0x25ec20989489a3f) (w 0x102c20689589a43 0x27342b54d219a42 0x224c4488a57141a 0x1c6c1bc4d238c9a)) (q (w 0x295c4ef856b0e52 0x47c0b787c90f8e 0x138627080b09a4b 0x276a693c2770cfd) (w 0x2940704d2988f2 0x34b613a837a9a57 0x34be052808501c1 0x15aa667c079199d))))) (q (q (q (q (w 0x104c2264d318bb6 0x34d629286529a67 0x343a69bc3f50ec9 0x1b40b94d0f8246) (w 0x92c11a89049a73 0x165e0ab85969a77 0x20ba69ec5e50ca5 0xb261d584010592)) (q (w 0x1642200c1571531 0x1d2c3ac4a998c6a 0xbec17e87629a7f 0x350e11a8d329a83) (w 0x19fa699c7871a65 0xf0469f4d458e4e 0x352611f8d329a8f 0x352e01e803f0cfd))) (q (q (w 0x11226a6c6d90e29 0x11f43454d4f881a 0x354e31b89489aa3 0x25ea6aac06d0945) (w 0x14542514d539aa6 0x3e4074856a9aaf 0x301660282ac81d3 0xe426acc1150b21)) (q (w 0x17e42c84d5b82b2 0x241a6aec11508c6 0x1b4a6afc97906a2 0x18143b246d39182) (w 0x245c1a889b29ac3 0x35963a787629ac7 0x29226b3c11f06f5 0x22ec35d4d698f0e)))) (q (q (q (w 0xc8c4054d6b9056 0x56c2ca4d6d863a 0x2cbc329447f88fe 0x35be13c867e965f) (w 0x35c63e588390865 0x1d9a6b9cc1102e9 0x28343b3c7690e32 0x10dc53e87668ed3)) (q (w 0x35de44187669aeb 0x35e63c389cb0ef1 0x1e1c1a389cb0eed 0x35f650687649af7) (w 0x202a6bfc2770551 0x118c2c84d8187f2 0x279e41189e69b07 0x2c4467147978f2e))) (q (q (w 0x347668e89c29623 0x1dfc6c2c6d90ee9 0x36263a38b849b0f 0x2f2c4574d8b8c0e) (w 0x363e21087789b1b 0x20aa5c4cb890865 0x2f726c8c6050bfa 0x1d8a6c9c6050bfa)) (q (w 0x1da44484d958e62 0x365e46a886e8ed3 0x5aa6ccca650c99 0x36764138d9b8f9e) (w 0xb426cfc5e50c99 0x1f1a6d0c347067a 0x26f43284c339866 0x11e42614da382ea)))))) (q (q (q (q (q (w 0x349e39a8d269b4b 0x369e41a89df06f1 0x150c6d4c45b0971 0x1ae45ef84389b57) (w 0x18d42c74bdf8796 0x1e425b4dad88f2 0x135423084b49b5f 0x1a2c18882949b63)) (q (w 0x2146d542958d22 0x36ce52c85709b57 0x9e25b8027095d 0x15aa6dac461095d) (w 0x1d8a6dbc64d14b2 0xc543734db9941a 0x193452087609b77 0x36fe3a387609b7b))) (q (q (w 0xcfc16884190eed 0x1b741754dc18692 0xcfc05c80dc9b87 0x1b7c21087769b8b) (w 0xa4620d82909b8f 0x35d26e4c0b701ad 0x1c526bac60707de 0x47c4a74dc19b82)) (q (w 0x37360808b5c9b97 0x373e08f83e706f1 0x1aec22c88471175 0xf9413e8376908f) (w 0x9fc1bd4dd18e6a 0x201c3d08d0f1ba7 0x13b433d4dd59016 0x18b42c744f189e2)))) (q (q (q (w 0x375639a8dd49baf 0x1d7c34580ef0d19 0x376e1e487569bb3 0x1a0e34185090915) (w 0x14c283858d0911 0x67e078819e9bbb 0x1aac6efc78d0e89 0x378e08a83889bc3)) (q (w 0x18a46f2c5330ccd 0x1b143a38a1e9bcf 0x20d450689c2943f 0x1d1c2134435886a) (w 0x1d72213c72d0d8a 0x141c2464de991e2 0x31f423e8c5e9bd7 0x37be46686fe9bdb))) (q (q (w 0x35ea6f8c5db0cc5 0x11a442a4df38db2 0x37de024848a9beb 0x37e62da814714e5) (w 0x193a65cc0471971 0x28fc2c04dfb93d6 0x1d1c62b4dfd8c9a 0x2cfc47b4c578c0e)) (q (w 0x612700c7471bff 0x7da701c10f0102 0xc4414c4e058172 0xe341c58ca10292) (w 0xe3a650cc0d0e8a 0x1e0c5244e07819e 0x38263018dfc9493 0x16542c985070915))))) (q (q (q (q (w 0x38360a181829c17 0x19ea707c0750472 0x1d9a708c6c708ce 0x2f943294e138d8a) (w 0x1140c24e158dfe 0x1c846fe4e1782fe 0x210c22c4e19970a 0x1d3c3b24e1b8f2a)) (q (w 0x1e0c2fc87789c3b 0x38861eb84469c3f 0x33ba711c7830ef1 0x8845534e258266) (w 0x389e087800c954f 0x38a634580cf0d19 0x2dba715c41b10ed 0x2040bd4e2d842a))) (q (q (w 0x1cbc4e14e2f821e 0x1b643bf8dc09c63 0x38ce2d58d9e9b83 0x32557c315155d) (w 0x271a71ac14f02aa 0x14343734e378e66 0x1ad428987129c73 0x38f602882989c77)) (q (w 0x10343bc85890719 0xf5465a8ba29c7f 0x2d4e5a9864c9c83 0x1e92721c6cb0ec1) (w 0x235c722c11b024a 0x2172723cbdd0976 0x2774365846509ee 0x17143a244f7941a)))) (q (q (q (w 0x3926526867a90bb 0x19fa59ec72d1679 0x11f42574a4d949a 0x2a3c37d4e4b8b6e) (w 0x39363628b3d151f 0x32c2727c72f18c1 0xc2c6334e419c82 0x8d4209844b0ef6)) (q (w 0x32d42234e519746 0x61c0d34e53847e 0x27745618b04830f 0x39561828298960b) (w 0x1c5a72bc8510945 0xf4c5084e598a96 0x1bfa508c7470bde 0x7a40df4e5b8662))) (q (q (w 0x152c33341e983c6 0x15aa72fc5b11cbb 0x160a730c5c90b96 0xd5c1b34e63824e) (w 0x399e3c786629ccb 0x16ac5c0cb8102dd 0x39a6080821b0bce 0x2c62735c2551ccd)) (q (w 0x89c0b74e6d810e 0x4042f385709cdf 0x10c45cc87629ce3 0x39ae2e08e6a9733) (w 0x37f2739caa906cd 0x39d609986030412 0x39de2a585b10cbd 0x27da3dcc7b90145))))))) (q (q (q (q (q (q (w 0x189c3bd49f7815a 0x4241b34e798dba 0x39f611d817e9cf7 0x1dea73fc62b0ef5) (w 0x36d236ec6dd0c72 0x228c4424db5804e 0x3a063d783669147 0x5ba741c53b0ccd)) (q (w 0x141c2ca4e8593f2 0x9540bf4e878b26 0x160a744c3a30b82 0x8e45794e8b9d0a) (w 0x2354409836695e7 0x3a3e2d98a729d1b 0x3a461ab811f06f1 0x3a4e11c808d02f5))) (q (q (w 0x10ca738c5ab1ce1 0x91c0bf4e959b4e 0x8543264e978746 0x3a6e107864c9d33) (w 0x135274ec32b086d 0x29ea74fc47d0d4a 0x1e3c3a24ea18e8e 0x19ea751c5c10746)) (q (w 0xd5c4334ea59106 0x144c2ed86609d4f 0x3a461fd8e909d53 0x164a755c2410ccd) (w 0x1642756c58f00a6 0x10da242c157090a 0x2762757c3e7042a 0x121c3484eb18792)))) (q (q (q (w 0x1442db8594890f 0x3ad602885949d67 0x198a75bc6231d59 0x32e46d84eb98492) (w 0x3aee00386a50902 0x1de275ec2370cc5 0x2cca6ddc7751b76 0x18047504ebf84ee)) (q (w 0x3b0e28986489d83 0x10ca762c53f0cc1 0x3b261f38ec7841a 0x197a765c62b0cc9) (w 0x18a43304ecd8c46 0x3b4604984b69d9f 0xde25c8c3cb1721 0x18ac7554ed387d2))) (q (q (w 0x3b5608f8d9c9d57 0x1bfa76bcb2d1071 0x2a941b24ed9865a 0x2b0c33f4edb84ba) (w 0xa5475986909dbb 0x1d9a759c6a508fa 0x16ac5dc4edf9486 0x18041f489fc9dc3)) (q (w 0x3b9660081709dc7 0x12e2773c6030c99 0xa3415e4ee98a96 0x3bb603e81829dd7) (w 0xa341c74eef8292 0x321e0248c869de3 0x16fc779c0930305 0x3bde1e484329deb))))) (q (q (q (q (w 0x3be64cc87331351 0x3bee4b681271449 0x12bc01384df08c1 0x3bfe08389f29dfb) (w 0x1e1425e85391b85 0xf7c072881c9b87 0x3c061bb8dd106f6 0x2c3c57d86431665)) (q (w 0x1ba2781c3e90e8e 0xcdc5454f058616 0x1424024848c9517 0x1182783c4af0972) (w 0x8245b94f098062 0x12ea2f3c5e716ce 0x2a525b9c4d10b92 0x5b2785c3f307f2))) (q (q (w 0xc041404f0d80b2 0x294a787c67b0cfe 0x1d1c6de4f118736 0x384278ac5e51e27) (w 0x89c5924e118d2e 0x3f408587a4964b 0x3c662f28be29e2f 0x67262cc0ed18b1)) (q (w 0x14fc261419d8772 0xde278dc5330773 0x277c093873713fe 0x1e945b94f1d93ba) (w 0x1d641b38757003a 0x22241b34f1f86ca 0x6760ce81f89113 0x2bc63a383d315e1)))) (q (q (q (w 0x1642790c3d10eb1 0x992791c14d0b6a 0x1e843f681351a5a 0x1d72792c80b100e) (w 0x143c3734f2785be 0x3c9c1b24f29862e 0x3c9e4f48aa507a2 0xf6616582cf07b1)) (q (w 0x2a82795c4ed08ed 0x2d6c6774f2d8b76 0x1cdc5038133104e 0x3cc641a84309e5f) (w 0x5ba799c28d0715 0x11a44e94d719ae2 0x14a459749d380da 0x37c0da80da9e6b))) (q (q (w 0xa2c078815e836b 0x3ce610384329e6f 0x5d253aca750b01 0x321c0c14f3b80ce) (w 0x3cfe11d844a9e7b 0x1d8a6bbcd770cf9 0x17e459e4f419046 0x1d1c30087609e87)) (q (w 0x2e0e2f28b829e8b 0x2b527a3c52b0ca5 0x14242444ad5881a 0x83c7734f498d1a) (w 0x3d2e206838c9dcf 0x37627a6c78118d1 0x17043a24f4f8db2 0x3d4e2df8a8c9ea3)))))) (q (q (q (q (q (w 0x3cfa69ac5e31a69 0x14043344f3f873e 0x3d3e3508f4e9eab 0x2bd672c8af50cd1) (w 0x198a7abc5e51671 0x21c0c24f598c46 0x5045374f5b873e 0x1c5c28186ea9ebb)) (q (w 0x154464a4f5f8e1e 0x94c2a886669ec3 0x3d961ca8b6a9ec7 0x3d72784c4dd1e11) (w 0xd446a44f5d8b72 0x3a7e2db8e9e9a93 0x382a450c7371141 0x1cdc7314e0b8016))) (q (q (w 0x221e26088869cc7 0x35d2461c0071185 0x1ccc5824d75842a 0x2f7e1948bde960b) (w 0x29d227bc60f09ed 0x1c04e4a758e5e 0x1cbc7a2409b8136 0x230e03f88c2813b)) (q (w 0x36c227bc51709ed 0x16527a2c4b50062 0x1cb46bb4f6781da 0x17742f184ba9aef) (w 0x318c59a89228bbb 0x1b843138774966b 0x201c63b886298c7 0x1d8417083030756)))) (q (q (q (w 0x217c47e87551c62 0x21f45ad89e910ce 0xd7c09680e7138e 0x3602073c5590e62) (w 0x1d5471882e10756 0x21f45ad89e911fa 0x1d5417088069b03 0xeac1fc88d511ca)) (q (w 0x219a7b4c73106e2 0x3da43b288f706c2 0x36042be846910ca 0x4d45db87a10f4a) (w 0x68c0c64f698e62 0x1aec365882b0ba2 0xeac1fc879f116e 0x1d54718876105c2))) (q (q (w 0x36044f488fd0fb2 0x271c43e8b5b164e 0x156439880e71ed2 0x115422b859f1916) (w 0x1e9443288d481cf 0x11ac234812d06e2 0x28342be85811c62 0x15aa0d1c73113ba)) (q (w 0x2394437875901ce 0x15642cf84570346 0x1cac406886481cf 0xdc41d583f905c2) (w 0x38c43aa875908d2 0x2834477857d0b02 0x15a44378ab913ba 0x15642cf873101ce))))) (q (q (q (q (w 0x68e60d856881cf 0x160a1b8caa906d9 0x11a42d385610236 0x107c3bc45d18e66) (w 0x5bc4fc89c68e57 0x3da60938a329b03 0x1ca43ac8bab16b9 0x2f3c33e4f6b8e46)) (q (w 0x3db6234867a979f 0x3d8a7b7c12702e1 0x44a7b1c6230b6a 0x18627b8c00b000e) (w 0x160a401c8031116 0x15a2445c73308d2 0x1e9470d84bb0bc2 0x4b41af837a9ee7))) (q (q (w 0x17b45e1856886bf 0x1b5a7bac9e914ae 0x180c4cf4f778602 0x18044ac4f798c0e) (w 0x327bccf79129e 0x87c4984f7b827a 0x84c4814f7d920a 0x264a7becf7d0412)) (q (w 0x3c0a7bfc52f0a56 0x198a781c3570792 0x28fc4e34f559eaa 0x3e062f2859d0c92) (w 0x15ac2b884571565 0x19927c1c7530d6e 0x390a7c2c5450be6 0x31a2721c7210e36)))) (q (q (q (w 0xa3465d4f878826 0x290c59e4f898726 0x369e6d384309f17 0x3e361f4873106ae) (w 0xde41bb803d0271 0x11402485909f1f 0x3e4e0a885929f23 0x31725c7cb8f0ecd)) (q (w 0x18243b04f9588fa 0x182c2c04f978e9a 0x213c23b4f998242 0x18243078a949f37) (w 0x275e1ac89d69f3b 0x3e7e2a3853b0985 0x3e86090820d02e5 0x3a3a763c3ef1d8d))) (q (q (w 0x1c745ff4fa382b2 0x3e9635389a897ff 0x1fd63d087f50505 0x270a7d3c46d0cfd) (w 0xe3a7d4c60707de 0x1a9c7144fab829a 0x3ebe0838b7e9f5b 0x367a7d8ce0b0019)) (q (w 0x181c219883d14c6 0x38a26cfc3ef042a 0x367c4d48b010d4a 0x1d9c3618fa90e5a) (w 0x338a580c60707de 0x2c0447b89e90bca 0x367e78b84ba9603 0x3ea617782e50e21)))))))) (q (q (q (q (q (q (q (w 0xa023d9c7950f65 0x1bfa7d9c8070fe6 0x1ec0c14fb58a52 0x1cdc0938d809f6f) (w 0x10e41ef8d6c9f73 0x319c6374fbb8866 0xdec393867c98df 0x2d3a7decbcb1586)) (q (w 0x9f436883f91e82 0x3efe0a985929e83 0x7160e281df038d 0x77e15f80250571) (w 0x19a27e0c5ad12bd 0xe027e1c2550b6a 0x71a7e2c8990e46 0x271a7e3c2f505e6))) (q (q (w 0x745da4fc98b42 0x35a5dac36506ce 0x29e0408cb5014e 0x11a42358f1710c9) (w 0x4de3cc81369f97 0x2f72243c28f090d 0xe327e6c5ff0bf6 0x42461c4fcf8736)) (q (w 0x30e64f48aa50bde 0x2cda7e8c3c71cf5 0x179474c4fd388aa 0x1cdc09383789fab) (w 0x4842c04fd786ae 0x38c27ecc72f0c26 0x211423b4fdb8c02 0x18040734fdd97ba)))) (q (q (q (w 0x3b40c240e78e8e 0x314c1554fdf8306 0x3f8e13b8b4e9fc3 0x3f9613b811f06e9) (w 0x31da4fac74713e9 0x3f9e3b189c30c1a 0x1a027f4c10702e1 0x1ae454a4d839b06)) (q (w 0x3fb63c187769fd7 0xe327f7c14102fd 0x127271ec38b1c7a 0x1e947cd4ff188d2) (w 0xdec3948e629f37 0x3fd6087817a9fe7 0x32127fbc12d0b01 0x5340c14c8580a2))) (q (q (w 0x14c0278b549ff3 0x16cc2de84889ff7 0x3ffe0a28a269ffb 0x1232800c0930b7e) (w 0xf14406500380a6 0x29a42185005877e 0x1b3c78b8b7294d3 0xd9c3ab8ce304fe)) (q (w 0x27a45a7876314f6 0x20dc4ef8a0d154a 0xfa41ab8431106a 0x401e1e487470e5a) (w 0x40261ac835b174d 0x1c2805cbb71b25 0x4d463c47b38f66 0x4f47494c7988e6))))) (q (q (q (q (w 0x17843aa500d821a 0x107c634500f8e92 0x35166a28376a023 0x1662809cbcb1586) (w 0x1b4156501582b2 0x16546fb817ca02f 0x378e1ee8de282fb 0x122a75ac0551d69)) (q (w 0x1b2454a501980aa 0x17942ce864ca037 0x407e1b18438a03b 0x3cc2770c5e51dc1) (w 0x3f5a798c9df065a 0xca454a4ae595ca 0xe343b88592a043 0xde40728bb48ee3))) (q (q (w 0x9fc1ab8fe306ce 0x1d1c1e48b511722 0x27a447f87af1796 0x408e1f489f511ee) (w 0x22a44da87251ed9 0x180404e88f9164e 0xcbc51850258e5a 0x40a63008648a04f)) (q (w 0x2b1a815c5290b46 0x10e2816c5ad020e 0x35cc21c4d999b32 0x27f44ff88b2a05f) (w 0x1cbc1f481271d42 0x1cb45958b3c9167 0x1c944548f6c93fb 0x1cb459e89fd11f2)))) (q (q (q (w 0x60a818c4690d8a 0x2e6c54e503380ea 0x40d639690229737 0x1cb44fa8a7d0861) (w 0x13e027848aa06f 0xdda81ccd0f100d 0x1b3c3b0503b86ba 0x1e7c45b503d8c0a)) (q (w 0x41065d3867ea07f 0x12ea821c6790551 0x3a468d50458c1e 0x411e03684a49a37) (w 0x41264038275176d 0x3442825c32d0861 0x413632686510bbe 0x413e3a583c30ead))) (q (q (w 0x1d1c59e5051952a 0x1bfc16c86faa0a7 0x3bde1138ef6a0ab 0x194a82bc393089d) (w 0xe47f945e38bc6 0x1fc27f9c1270076 0x1bea141c283100a 0xf8c40550598d6e)) (q (w 0x102c82b505b87da 0x41762ac8f74a0af 0x2cf482fc71f0cf9 0x21c7fa50618d8a) (w 0x418e09a8bb69feb 0xa7e218829f169d 0x3e3a63cc27f18f1 0xb8438047c38f86)))))) (q (q (q (q (q (w 0x3e3e294864885c3 0x3a72832c5b91de5 0x42c5db50678452 0x1740928170a0d3) (w 0x13e427786fea0d7 0x41be70d8568a0db 0x39143d284730b05 0x15f427a8dbea0e3)) (q (w 0xbe414250738c1e 0x130a142c2a9055a 0x41de2f890758be6 0xaa283cc0670559) (w 0x93c4a8507b8082 0x125c5a3507d846a 0x160c0b884f3002e 0x41fe0cb81f6892f))) (q (q (w 0x132c7e48e61092d 0x125e2ac856b0ada 0x183c3a3905d0975 0x119425d50818c12) (w 0x49408d8e451c36 0x115c2328b36a107 0xeb61d688d4a10b 0x384a843c3951e95)) (q (w 0xb42844d06119aa 0xe34204c4030812 0x4c00e82aca117 0xa163f88284a11b) (w 0x1fc612f83c506d9 0xab269bc74f1a6d 0x1d3446a508f85b2 0x156422a90851f96)))) (q (q (q (w 0x97c4f84fcb81fa 0x2dc02b509186ae 0x1d3c1d58764a127 0x1d3e415866a8757) (w 0x201a84ac2491ea5 0x2f7284bc325063e 0x386a84cc5ed0bc2 0x426e2b5856d0996)) (q (w 0x3d9284ec7230ea9 0x25144bd89b3048e 0x13414c4f65925e 0x11542359084809b) (w 0x42862df8e5ca13f 0x41ea851c23d1261 0xdc154507b8076 0x41ee83d8583007a))) (q (q (w 0x19f2852c06b122d 0x1c9c1ad8359174e 0xaaa854c25f214f 0xf3c1b650ab80b2) (w 0x2af485050ad84be 0x248449b898112fa 0x42862068778957b 0x2402857c2770d01)) (q (w 0xd7446a50b18656 0xeb61ae83aca167 0x42ca85ac0e5026d 0x90c48d50b38e96) (w 0x24f285bca3b124e 0xe2285cc24704aa 0xcb438050bb82aa 0x42fe1f2880aa17b))))) (q (q (q (q (w 0x3c2c54a83f11005 0x2af655e8986a183 0x430e2df808f144d 0x43164c382351285) (w 0x24c2863c235127d 0x41f683e893d0486 0x112c22883411395 0x432e7938bb4a193)) (q (w 0x24fa866c1092171 0x1bf2867c9531ca2 0x2a2c22750d1919a 0x8ec53f50d39396) (w 0x112c2018a8a94ff 0x108416850d588a2 0x435e083891e8843 0xeec1c581dd1e6d))) (q (q (w 0x246a0eec8cf05a2 0x352c78748cf820e 0x3cde1e4875c9e1f 0x242a86cc72306c9) (w 0xb5421850db811a 0x202a86ec365176a 0x24ca86fc3bf078a 0x43643ac50e1879a)) (q (w 0x438e2358582a1b3 0x1dec872cf2903fd 0x43a6083892ca1cf 0x43ae08381091231) (w 0x438a876c1071251 0x428c49e50ef826a 0x8e44814abf957e 0x91448250a38462)))) (q (q (q (w 0x3962878d0a31262 0xf5c86950f38d5e 0x434e3c490c907aa 0x5ca87ac0b901ad) (w 0x48424b405b80b6 0x17b42f285c91006 0xce41a182d0a1ef 0x252a87cc6af0576)) (q (w 0xb4287dca7f0462 0x93c4a550fd832e 0x90c4a450ff846e 0x9541248936a203) (w 0x438e09890e2a207 0x441620d841505a1 0x772710c3411c41 0x103422483370682))) (q (q (w 0x441e08590b483bb 0x5fa884c5090ee9 0x1d2442f510b821a 0x426e010909a90bf) (w 0xe3272dc52d1cb5 0x4542e7910d9a42 0xf945a745cf8242 0x1bfa7bbc6d71eee)) (q (w 0x44044b9510f8d92 0xa2e14590baa203 0x42ee03d814302f5 0x1144888c3411451) (w 0x16fc7774f3f9e7e 0x3f4e22b8fd2a227 0x445607c81050f49 0x5ea88bc6cd0ec5))))))) (q (q (q (q (q (q (w 0x446607a8109157e 0x10c288dc2df06c9 0x2da482d87630de6 0x44763a383c90eae) (w 0xb423c8c79116d5 0x10c288fd10513aa 0x1b3437e51219a82 0x44965db9098a247)) (q (w 0x15a4893c0fd0216 0x219443351298ada 0x420e841857ca257 0x44b60ef826b0571) (w 0x992897c5350dd5 0xcdc63342db85b6 0x91c86ad0d5191e 0x17bc1e9876aa263))) (q (q (w 0x17040bf476b99e2 0x51411e817ea267 0x1a9c7a48690a26b 0x44de42984a09e93) (w 0x44e67a48c710d21 0x44ca89dc5bd14a5 0x2f9437f51338492 0x93c3c790d497cb)) (q (w 0x44f60908cdea1ab 0x31ae3a383cd18d5 0x3bca89fc8830d01 0x1642504ef38b86) (w 0x8a47a344a190ae 0x4cc30189c69e8f 0x29365268e62a283 0x450e30182151bf9)))) (q (q (q (w 0x4cc70451458266 0x451e2a886689c13 0x3b8e3008ee3138d 0x1f3c8a4cb5b092d) (w 0x452e410882714ae 0x395e27b84651cad 0x37f28a6c30703fd 0x3f4a8a7c1150402)) (q (w 0x92c2235151825a 0x1ec0a18a26a2a7 0x455e3c58744a2ab 0x283c75051598d5a) (w 0x39e2f280e6a2b7 0x457635386e31bb1 0x457e006813d12a5 0x254a8b0c1152286))) (q (q (w 0x5fa8b1cb6f0c06 0x254c85d9165a2be 0x45a603d8f48a2cf 0x222c24e85fb22a1) (w 0x43bc23489b5136e 0x234a8a8c5590e6e 0x1cdc73a516b907e 0x45b65068d0a9ceb)) (q (w 0x40928b7c26d0579 0x350489151718d8a 0x45ce0208f9aa247 0x342e4458b291a15) (w 0xba6239827f05d1 0x26c28bac5e51829 0x37f28bbc9850f06 0x1adc7f55179841e))))) (q (q (q (q (w 0x33b417684509fd7 0x1c135517b8486 0x45ba8bec2e51e92 0x45f415f516f84ba) (w 0x45ac21b517d857a 0x45e63019178a2d7 0x3b962b680151dc9 0x128a8bfc3010ec5)) (q (w 0x363c683518190ae 0x22ac47e8ae89b1f 0x1b3c2be888116b6 0x45628c1c46f0c1e) (w 0x85c60a51858b82 0x46262e18a52a30f 0x136289cc28d2271 0x136663383d70dbe))) (q (q (w 0x295c5ad90ef2251 0x238c41088270c1e 0x462e1ab83e906f2 0x11947508b2916e9) (w 0xec7ee518d8c1e 0x5c47e485830c1e 0xee2ac87c910fa 0x462e2cf85592315)) (q (w 0x1d62890c3ed2241 0x2a944f483670ace 0xde42bb8ea0a31f 0xfa48c7882111ee) (w 0x17c0b8518f86ae 0x3f248389044a323 0x3f5a01dc5590076 0xfa4822c9d9149e)))) (q (q (q (w 0x45a68b4917ca327 0xa44346847b0dd1 0x1232148c28d14be 0x45f625a84b909fe) (w 0x39b48998e1715b9 0x43b449f85c10492 0x3256ec0f50212 0x434513919580f6)) (q (w 0x39b44a99167028a 0x42144c751678492 0x2c9c77a856d0afa 0x4542f685e114ae) (w 0x4ac09888f711f2 0x334466f87db0c26 0x1cbc2e0824922ce 0x1564635893f0e8e))) (q (q (w 0x27a47f58dda99a3 0x21f41f683e30c1e 0x1d1c4458d0b2062 0x26a47d291389a17) (w 0x26b42b9898f1a16 0x12d4275848c9a17 0x34007808b168e 0x114c247814f02aa)) (q (w 0x2a543d789d69deb 0x460c169832111fe 0xf74882903713ea 0x17b439783c90ab2) (w 0x3a02842cbb90bc2 0x21f401d887906b6 0x34563856d001e 0x30bc145814f1dea)))))) (q (q (q (q (q (w 0x16f414889a9210a 0x15cc685848f0d62 0x17b4397878b1356 0x44f44a98bb90bc2) (w 0x2b741e48cd11252 0xee2ac8781135a 0x3bc44d49085185d 0x44f44a9803b022a)) (q (w 0x156456e8cd11252 0x1e044d6878b1356 0x39b48af403b8792 0x43b489990bb0b82) (w 0xa464a9823701ea 0x2e62740c6f31bb5 0x1ebc506883711e2 0xa441b38813154a))) (q (q (w 0xfa4645887b127e 0x26ac01d897506ae 0x1d1c39783c90f16 0x3f5a01dc781135a) (w 0x24a41f481272296 0xe6c1d2897521da 0x1e044d6872f0076 0x310c12489448077)) (q (w 0x463a77ac0f50212 0x42163a3872f0792 0x3bbc8b3cfdf0019 0x335c49f82491cda) (w 0x24c4ba900112a6 0x26b4494898f210a 0x167c2d0859b0f02 0x24bc842891ea31f)))) (q (q (q (w 0x16848c7839b074a 0x75a01dc7810076 0x3ca43be41d7840e 0x222c431477d83fe) (w 0x18244338b5b17ba 0x208441384550c1e 0x15641bc918b11c6 0x42161f4874706ae)) (q (w 0x4372865caa52195 0x2a945ad883521c6 0x3f4410882713be 0x156447088a107ce) (w 0xf9479248a186ae 0x3c9c1bc83651a8e 0x21f45e587af13d2 0x462e1ab83c9110a))) (q (q (w 0x437641f87af21b9 0x44a467185e11fa5 0x463486e887911e2 0xfa48428135025a) (w 0x42161ab83c90ab2 0xd9c3358c791e2d 0x41744558b5b1056 0x1824552908110ce)) (q (w 0x208441288270c1e 0x1d1c1f4837911c6 0x19ae1ab83c90ab2 0x27743e78ab9092d) (w 0x276424bc8131036 0x3d261468f4898f3 0x36e2840d1051f9d 0x19489b4db987ba))))) (q (q (q (q (w 0x42647e98bb7205a 0xf2423490310c1e 0x44de5dc85e10e8e 0x21a678b886510d1) (w 0xfa4811813521ba 0x156407e90d706ae 0x463e3a3872f0792 0x23c447f88371731)) (q (w 0x4b41b390dd154a 0xf241ab83e9026a 0x31e25ccc7470e5e 0x13cc8b95197824e) (w 0x15642c189c706f6 0x269c66f8950a2e7 0x466e38c8b84a333 0x271a8a1d143042a))) (q (q (w 0x1cbc8cecce316b2 0x17947bc914312b2 0x46662ac85732332 0xc6c4108edb0581) (w 0xfa40438f8d06f2 0x269c006873706ae 0x39c4d64edb92e6 0x46728d0c975233f)) (q (w 0x26b48cec5e50c02 0x25ea8d2c3c92347 0x46948d3c72f0e6e 0x5140a1813d1db6) (w 0xf24356877f2332 0x450a76dc115074a 0x17944a991438c06 0xf242ac81451342)))) (q (q (q (w 0x1f1449a5199822a 0x3ddc82c51a592de 0x231425d88211192 0x17ec2948f172196) (w 0x263c279846908d6 0x462c3e28583138e 0x3c49f80f501fa 0xd5c8b083811672)) (q (w 0x254c4ba89ab0286 0x4542f29143053a 0x25d2462c5590792 0x26844628f778e6e) (w 0x3b6c3c9875f2332 0x268276dc03b0852 0x26c282cc3c92346 0x432e39787331de2))) (q (q (w 0xfc47591071715 0x15645af8b0119c6 0x26b45c5c5e50792 0xdbc86590591342) (w 0x2ce282cc3a502ca 0x170c049818101ea 0x441e1d283c9132a 0x4674671915b1715)) (q (w 0xf248d091070c02 0x26848d385e502ca 0x416676d803b20b2 0x3a62883c6b1131d) (w 0x180c7164e998c06 0x11a452a89531c5b 0xe942ac8ef11352 0x29542319162a287)))))))))) (q (q (q (q (q (q (w 0x6040c18f450402 0x441c4c785c30126 0x17941d285592286 0x294477c51079342) (w 0x23bc5318e9912a6 0x179488387190eb2 0xe941e485731342 0x8a419884e494a3)) (q (w 0x3a4c3e289111efe 0x2ce44a9893f01ea 0x26ac1ab91450702 0xe941e4855912ea) (w 0x26847bb87c58bca 0x3b6c82c877f14a2 0x13cc87b4a518076 0x3a6601d89a09d27))) (q (q (w 0x2e2e1e48b8b2339 0x3a6476dcee11251 0x2aa47e84a5194a2 0x3a661ab8b671553) (w 0xd9a7bbc8710715 0xc1414d50598e4e 0x441e16082bd21ef 0x3b0401e90dd11fd)) (q (w 0xd5c7818ee307d2 0x17941e48b3901fa 0x277442b9150a1bb 0x26828a1c86f10ea) (w 0xec52891518b3a 0x3408689368077 0x25f4654807b1132 0x400411e8a27226a)))) (q (q (q (w 0x29462058c2e944f 0x23f45b48f0b0ec5 0x183c30488e520ba 0x11a4582887d16b6) (w 0x1564362888b2062 0xdcc3b151358e8e 0x21bc5618a0d0d02 0x18240968fd30ada)) (q (w 0x40c423491350c1e 0x456e3a385590d8a 0x44a488c84a110e9 0x4b409a8fd322b6) (w 0x11a489a860f0c12 0x1d1c39b85592062 0xc6c37f44a19916 0x31e2894c5132233))) (q (q (w 0xec4c14c79820e 0x2a528b0c78f22b7 0x26828b1c5ed0bc2 0xf4c6325161a2c2) (w 0x9940108ee4a333 0x4202772c79f0fd6 0x38861d0840b1c42 0xb22697c34b1a5d)) (q (w 0x40fc35d519d85fe 0x362c0e78a12a07f 0x14a462a89b49427 0x34ae1a58d2a98ab) (w 0x144c0438943122a 0x3408482010426 0x31846fe8f8112ae 0x4540a28149027e))))) (q (q (q (q (w 0x24528d1c5e50ab2 0x310c0bd8f7f011a 0x37f47c080f50402 0x469e2f2855918c2) (w 0x264c40386d12049 0x3d40858c43176e 0x2d247798cbea353 0xf0c1e882472352)) (q (w 0x4ac0988a131286 0x469c528895718ae 0x18048d18ef1135e 0xe842b9892d1366) (w 0x32fe2f2878d0f06 0x14bc4918d2f1201 0x43ac10085130a52 0x18046308dfd1f02))) (q (q (w 0x5140a7800d125e 0x4542f285591066 0x242c0438d2a9067 0x4fc6218939001a) (w 0x1bc43aa4d2b8292 0x24bc697c747013a 0x14bc4f488fd1a56 0x2d6c10085130a52)) (q (w 0x3e0407a810910fa 0x3de463089c71bfa 0x15642b981151066 0x348461748338bca) (w 0x34ae1b786030c02 0x436e0bd8c4321b5 0x3bc43a38b3d1255 0x14bc47e90db125e)))) (q (q (q (w 0x3d45ad82010a52 0x31844e38dfd1f02 0x1e0c1d085591a56 0x18048864d2b8bca) (w 0x44361b783a10c06 0x438c50983611f95 0x45dc50485691696 0x3bc452b89dd12aa)) (q (w 0x315432488931122 0x284e2f285590a52 0x3c547c586cb1f35 0x3dfc1098131170e) (w 0x156462190db129a 0x30ba7c5c7470bca 0x3e2c4ca44418882 0x3f408584411886))) (q (q (w 0x1e343c183a101ea 0x2743788bd68883 0x3f2e2f285590e8e 0x265435885c31da1) (w 0x192423185131f96 0x277450688930afa 0x11042b5886f14ae 0xec2ac8a511426)) (q (w 0x17948ad87830742 0x42c7b94441a2c2 0x295c82e856b01fa 0x27f423788f7007e) (w 0x1d1c4958b3d2062 0x4434220892f1de2 0x156465f88331a56 0x17948ad87830742)))))) (w 0x441a2c2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(19,8560262142083443769477),(29,1157518019946799169),(38,1035923583082487951),(39,1035941177416278159),(45,84628054144109948558254087),(77,900812294652559497),(78,1720444884026662999),(79,47189460025189667374672626098035130385),(83,477901076598062975933941399685),(103,127006949040225),(115,572010484829069367),(116,12544200349668402716691),(117,124824616366432827151122451),(119,127006949040254),(155,16321605477540953080250372),(177,13614165527149926465544),(190,4665489063924219245439207366377620),(195,85839452097665674579779604),(197,572004986331258911),(205,999920078253432979),(206,4503234731599910820776388678795406),(207,981886983952621719),(209,257519336712206529777726160904),(218,62870636581021727692275848),(224,217897094172621145327458762772),(226,67405731857672160349945996),(235,3800421132488285610013),(238,42540468409462913530623630655437938840),(239,8560118009301034123397),(243,572013234279342150),(244,67405731727066671241920652),(321,30829748429675369062522886),(322,7951437456570546440298380358909958),(325,7010591510957722427527),(328,8301863588420003282965),(329,1040432681274491015),(330,8560329690579020873862),(335,6491138631658601506050866701213733),(343,105563585773629),(356,38083524784862568542208030),(365,1315084628981489668),(368,111225344837124888237309997),(372,2109625641027444646747068654862343),(373,9445818464106941382860),(391,67102172214685994126139542),(431,11437512798288398827539),(440,187470759362580),(442,1396149973036613654),(446,963872030854742070),(447,314470925970277389024216006687),(448,5905989661),(451,105014636109975),(469,14093884494344268259387),(470,124825944748209705295765559),(472,1270082716897075218),(473,126035017979635242799349786),(476,1013429776953229513),(492,12886450351),(493,12685009052),(512,972895730502197383),(516,106115691372716),(523,1148519072331456665),(528,1148522920823586975),(531,38387564223371075929227312),(538,314472436758445875307093557280),(544,636356494784463809433261760536),(575,972895730502393991),(578,8191327264457945768071),(579,1044962121572753543),(587,93393873393196096842547220),(592,2051876835998974010153646795701216800355721271),(605,224306412503116),(618,8560262140434176327816),(620,633902378027490718115350053021),(624,887303695062114436),(626,240188176162202190482673893408),(632,108203214755541699263078479),(635,124826276857160326758129737),(637,101167351906367),(638,128452427041132916653998094),(654,999917878961954969),(659,2576168112700828905866535981408297),(703,12617996333166656798742),(706,232759326963731751916120752136),(707,1148536666664984726),(715,8191327264457543114887),(743,455617247462238665378004934679),(744,12618036865012607426579),(747,11806208974137992675345),(750,224306882388046),(753,12986944725439260237856),(755,3579091737048640643101),(821,314472437127484353316945059862),(833,1076488417469587590),(835,70428452361209932601024662),(873,14610325770565971460142),(878,9445881516149314142367),(917,1153061707239055519),(935,459421593857802316),(947,1720444884026638398),(948,1589840494832894014),(949,549498534073352221),(952,77682892722613245707739286),(958,631421964071222995437049077910),(968,72846082535910472508768413),(970,213856219611140),(971,4685909874125201203225),(972,216055242866692),(973,6936768500367971418221),(974,170978085060628),(975,213858904293420),(976,222652312633348),(977,3318039),(978,224851335888900),(979,14130642861308592717904),(980,229254348898324),(981,208923115077724),(982,13422338053),(983,3547445),(984,15237542059880044871702),(985,21761550277852453192908804),(987,3318025),(988,14315015698960621871108),(990,3481873),(991,213861052039244),(993,421969742839342269307199717212789095317508),(994,39880531690565321016744862891096334401),(997,3449113),(999,3514649),(1000,3547417),(1001,3219739),(1004,3318043),(1005,4685887373721062572063),(1006,3514653),(1007,3547421),(1011,3318049),(1012,3350817),(1014,3252517),(1016,1387144422378250260),(1017,3252519),(1018,30829305680793252013326340),(1021,2892073),(1022,3481897),(1023,812122821504678280811744927752),(1024,3547433),(1025,38084705520614419095715870),(1026,216057927548972),(1027,217707194990636),(1028,220458121805900),(1029,222105241501740),(1030,224854020571180),(1034,154485410643988),(1035,58337681405931764137058449),(1038,2140029502323630850052),(1039,549498532194041876),(1041,3137847),(1044,3137845),(1045,222657145061452),(1055,3547457),(1056,3252549),(1058,3252551),(1059,33853944681730844303654916),(1061,3252585),(1062,3318087),(1066,2576145825245727450618361171550216),(1067,3481929),(1068,2941257),(1070,77379812753510446111588504),(1071,15385007946422381330458),(1072,1720444882482896927),(1073,26643054691),(1074,27381252195),(1075,15385134061506068627506),(1076,1069617070533957817343450193926),(1077,34156139297190099395354641),(1080,140200551833772),(1081,208915397050397),(1083,104465886863513),(1085,8188002333),(1087,4501419933534863720468),(1089,3137895),(1091,557135889458790364289495687303),(1092,93089501926805065055649796),(1093,103366958002694580072947734),(1095,93089501926805066465050630),(1098,99136086609449551411879961),(1100,67076048363549),(1101,176477790765076),(1103,35737349390365),(1104,2393542236974641430974068861239327),(1105,12654997893409333985302),(1106,2941225),(1108,3449191),(1109,3481959),(1113,38386863157014934019563545),(1119,33854018585810625662386222),(1121,1040442027190591623),(1122,2676337177469838213707371431502534713304342593),(1126,3481969),(1127,86871619387413),(1130,15237560108916392214578),(1131,8052963399303364421297108674592772),(1132,1144014365272825887),(1133,824242854582960260),(1134,3210012724991399026708),(1135,9445746396616224669791),(1136,3210026235790281138196),(1137,314472436758549471842552700950),(1139,14056927951404959334448),(1140,77380661164109754017374368),(1145,3137877),(1146,2398346973050896154656),(1242,103366958043230825345597513),(1243,103366958043227526810714191),(1244,689131017068421254),(1245,15975348768584749072392),(1246,2892057),(1247,240188780772721961039665725448),(1248,436900843049132054),(1249,1720444884563509310),(1250,1720444882952577055),(1251,12618104422856315822102),(1252,14021056779272367833156),(1253,140200686117036),(1254,1720444882952806462),(1255,77378373745326616365760657),(1256,2576083923407838528698169916964895),(1257,31133418915280303409061913),(1258,67102393593621030745907350),(1259,169328817692697),(1260,169328817659929),(1261,1148536666665377990),(1262,3383639),(1263,3383607),(1264,2547993),(1265,292180447927025247431390576660),(1266,35666558584841949149339670),(1267,1400689309610598431),(1268,3416445),(1269,3121505),(1270,36876222431866958167867472),(1271,36876222431866958167867424),(1272,51510160846302822969162764022959882244),(1273,10330568524683647590420),(1274,14093884494345543671870),(1275,4462669916623847844076646281920645),(1276,2810137),(1277,84931392682915844300881942),(1278,2576168111189302633407583976308806),(1279,12617996333166656643094),(1280,1148541615004565708),(1281,140202833862860),(1282,1396180759832092694),(1283,1396163717401862175),(1284,1531274456679915540),(1285,999917878961758361),(1286,3383679),(1287,3137917),(1288,572022030170832925),(1290,716156463526068356),(1291,87421443301508),(1292,2292130184724220264900957787332628),(1293,10330469431197724491784),(1294,3121521),(1295,38387564223371075929210960),(1296,1387141673934626841),(1297,1387154319324979225),(1298,101709120864280),(1299,2509127870704919109597390879464784808018370624),(1300,106115691282591),(1301,65289115531152180200521864),(1302,119307280056392),(1303,119303454654488),(1304,314472437459624835183314337840),(1305,3800443658183540654100),(1306,3121473),(1307,9445777919610364362792),(1308,192970331111500),(1309,869283249036984350),(1310,77076142159802075190575246),(1311,2892119),(1312,3137889),(1313,14130642861308324216864),(1314,77077323035185857238147232),(1315,3449141),(1316,140202632290463),(1317,1153061706769375391),(1318,160630559239959010684460686724348699263001),(1319,2548021),(1321,1153040265353035945),(1322,1148519072331456662),(1323,3416405),(1324,2892117),(1325,8523404687681248616600),(1326,9445746394413442785361),(1327,1044962120432017577),(1328,45942944668496099384033304),(1329,3514721),(1330,2892097),(1331,11843246596168339816480),(1332,1391648023146627120),(1333,11400380605617169367072),(1334,229251530129428),(1335,1040450275608436886),(1336,3449173),(1337,1013428677843869846),(1338,945889557857576023181557948438),(1339,77380661164109754017243289),(1340,9408812373322373521543),(1341,14093884496543291547703),(1342,3137857),(1343,869283249036443676),(1344,2629943),(1345,57429843203460139597349006),(1346,176475643084820),(1347,132506252288184),(1348,833251703238492188),(1349,106115355779241),(1350,77380144799410672119652512),(1351,14130714927699797540944),(1352,2393604140929220610521119093997616),(1353,1080943079768596521),(1354,3320765255823988736044),(1355,6715317452202982998039),(1356,7969961827575153287318),(1357,217903744076384856869003640854),(1358,106389641527147772021833753),(1359,9408852893621573304462),(1360,1148536666664984729),(1361,314466089898014505589134327839),(1362,3416373),(1363,436896997979987997),(1364,187471095021597),(1365,3246996289529076547604),(1366,7969822186296535220257),(1367,131403989049519),(1368,4685864843627156733983),(1369,373841655125557252),(1370,1531393202660343837),(1371,29319845722925072281501716),(1372,3514709),(1373,72846340790327503502999688),(1374,5192846561944842181932413807198232),(1375,725163659088871452),(1376,8302007728899599098006),(1377,3383655),(1378,38387748641265069291192352),(1379,1878049427689013268),(1380,77380661308242536426627225),(1381,812122821762973238486863740936),(1382,89464679944432381115809817),(1383,1144045712428294318),(1384,77380144857964063808397509),(1385,77379554463061318557016224),(1386,633902378027315072781677568160),(1387,118207768879236),(1388,85837312131222542831747084),(1389,633898146676301985933656662152),(1390,1013411083510423573),(1391,100615582834820),(1392,72845197092194933510815880),(1393,9371635123209427206198),(1394,26296534932603932728623129),(1395,3121461),(1396,7748766872050519959116362566647870),(1397,549492484208828441),(1398,169882734526524),(1399,549489736100904980),(1400,208915732897821),(1401,65289410566464070132859025),(1402,3568467720956407339791542307979041972538581052),(1403,108203214782563847118676038),(1404,38387896309802597393875004),(1405,38386789266441003673731110),(1406,900819987542515766),(1407,900803494868099096),(1408,572010483352567839),(1409,11400659830442998251558),(1410,1022571721747150195846537592854),(1411,208915397353532),(1412,77380661164111953577377937),(1413,707149264137011332),(1414,86321931657350),(1415,38385793119740276106379296),(1416,4685887361626233339936),(1417,572010482681298975),(1418,2531625),(1419,7969822186295728988181),(1420,65288783381671362859958405),(1421,62870636662092569238446216),(1422,9371954918370892693659),(1423,5152286701149998147341654684778638),(1424,170982246285372),(1425,169330361204756),(1426,711652310518341665),(1427,3449175),(1428,3137879),(1429,115759001083088888255889478),(1430,3449161),(1431,2109610786955935926285395525107720),(1432,2109610787560398836092710112460808),(1433,38387896201690914952200230),(1434,900803498021822473),(1435,3320765255821304053764),(1436,50583440949268),(1437,3449129),(1438,14093884496544566927454),(1439,229256362426428),(1440,194071990337596),(1441,36875816580976039080460320),(1442,169328817659940),(1443,3320765255824928448516),(1444,4685909894469454970900),(1445,103367843486943064869191750),(1446,2793801),(1447,1396180759832092710),(1448,1396185707835744294),(1449,2576168112700238546999185020272672),(1450,5152281742740121736583994464714894),(1451,38386973855494325548802079),(1452,3121495),(1453,3514711),(1454,1531272257320755220),(1455,572010484829044801),(1456,208915397312577),(1457,11437512786193770922015),(1458,1531278305037680660),(1459,1531277205526167581),(1460,208915397484589),(1461,77380144655275690619568285),(1462,240188780772721979184090939424),(1463,2393564522011669832017055712854048),(1464,833265998501306502),(1465,1837528577726980174),(1466,12617996333166656798775),(1467,9445602264932790042685),(1468,9445602264932789231649),(1469,4685887361626099081248),(1470,2398355985747843252256),(1471,2398355985747843219476),(1472,27808540784355812424466452),(1473,1531277205526208532),(1474,36875816589985437895327776),(1475,314466089824209518745889587232),(1476,4501491978483175751712),(1477,314472436869229936285011329048),(1478,12654997889560707645462),(1479,314470926191642825358326612016),(1480,1711434936193916973),(1481,3514697),(1482,2695465),(1483,2292152472179321693123684059103240),(1484,314470925342916936139058372628),(1485,2292152473388800928553180386721800),(1486,84628054184646193696653329),(1487,986407080079646870),(1488,869299744127836317),(1489,9445602261634255151261),(1490,77380144655277889709932703),(1491,31131979875570177766735876),(1492,106389641527148872540094481),(1493,3121493),(1494,4501491993328327622676),(1495,14021056770476006146068),(1496,1391662868298432532),(1497,1747420847360221188),(1498,93089501944819464907407366),(1499,218254266122244),(1500,50583440990233),(1501,15348087403687419478024),(1502,17249067072),(1503,201764276387884),(1504,1753171),(1505,1711434934784729157),(1506,66497856896837421320347788),(1507,77380144655277889710121120),(1508,7674552683927042113669),(1509,3547447),(1510,109953914445833),(1511,7261870196599025378302320429162534),(1512,131948442361897),(1513,519983528094140899050160071228239733694513),(1514,169328481959961),(1515,4501491993328327737364),(1516,1855542426279280660),(1517,812120101089475198925517692953),(1518,217709342736460),(1519,508957339790188576),(1520,208913383972924),(1521,1878051628054511676),(1522,13023910283276955811888),(1523,3800421132485869617172),(1524,2531609),(1525,169328146415641),(1526,4685869341728152215577),(1527,17281748995341499459303909360840900616),(1528,2292152472179321693110489315483668),(1529,1481732661419999252),(1530,900799097895395409),(1531,1878051628054511636),(1532,240188176162202172338382995464),(1533,2810165),(1534,864776896871931929),(1535,1720444882952634419),(1536,2793753),(1537,12544222867670365216836),(1538,10367538570177045364744),(1539,84931392655893696445202454),(1540,33854018585804027250196524),(1541,963857191877664901),(1542,1153061708312879287),(1543,17248559230),(1544,2629913),(1545,238047623151641),(1546,27808540847406207207653396),(1547,227807566621951649445096620040),(1548,5192891141994123632034088530215056),(1549,103064763441275221303656456),(1550,11437373174605322436639),(1551,1540300898059345990),(1552,6715326459403781218327),(1553,154484739440660),(1554,1396180759362191382),(1555,11843206029682604687368),(1556,217897094172621145327458762760),(1557,101167351193623),(1558,1148548761762848927),(1559,141299996352662),(1560,10330573015638421340165),(1561,84931392507254564823752729),(1562,35665710034617308832645152),(1563,62870636653085369849487502),(1564,27984887837),(1565,240188780625143531241661005846),(1566,72845455256526777146785932),(1567,8191210140627843006487),(1568,716158662482231443),(1569,905316444572688532),(1570,169333045559316),(1571,235301662851092),(1572,39881383643390443131807643919503704200),(1573,11843246595068828188704),(1574,105565801250971),(1575,1013428677844263110),(1576,65289410679057909577621637),(1577,2548009),(1578,2292167330180651074162833566089289),(1579,572010484895834141),(1580,8191075032088595030158),(1581,544751652698575308123723169932),(1582,1013430327178879174),(1583,972895730301067411),(1584,35666780080896968117895188),(1585,1153061707843379407),(1586,4685869356573438222361),(1587,106115557081245),(1588,1153061707440439455),(1589,4685869356573773766676),(1590,4685869356573438222356),(1591,77379554359465331444269213),(1592,109413756493959),(1593,633893310382804295846452625564),(1594,1144046262788087982),(1595,38387490413869084560539692),(1596,35666558697434690156175382),(1597,27808540784355812424450056),(1598,69521204589656107308613785),(1599,314470925933311833936910221353),(1600,15200626083974682902576),(1601,101167351906343),(1602,7969822193993922060423),(1603,7969961814377993674887),(1604,569520428118450452135226318998),(1605,572005537026596895),(1606,15101272088),(1607,77378373727311667630702749),(1608,111225861386506744800010288),(1609,77380144799411771631329440),(1610,77379554463065167451390111),(1611,77380144799408473029337248),(1612,77379554463061318959366301),(1613,77379554476576516559077533),(1614,572004985592864797),(1615,1720497666020860022),(1616,5192928273243978730658218756079769),(1617,70427898954367079189643417),(1618,85770094960713),(1619,6937039701696038407288552338112551),(1620,7969822190145161576581),(1621,1153054011261911224),(1622,1085494518890561720),(1623,77378373754333815083688096),(1624,9445602263833815277713),(1625,8117504253864033755205),(1626,106115355779217),(1627,855787295844065437),(1628,127558852092039),(1629,1148524020201087142),(1630,126458199326803),(1632,7010483411371250794591),(1633,314472437459597813035794300976),(1634,31133234447839567253069844),(1635,9445602261634725044384),(1636,8855256897381701705751),(1637,886400735498763035596462563366),(1638,67102393539577835217404049),(1639,62871559003799854343397511),(1640,306284706184847097629746549985129213165588),(1641,1148541614534877334),(1642,828762946816958503),(1643,572004985794191389),(1644,96718751334932020552007711),(1645,77378373727311667563593878),(1646,2576168112699906474075161754853398),(1647,38386641791579701098307606),(1648,8855301943827497287845),(1649,208915732856892),(1650,8855121781692070961176),(1651,572004985458630681),(1652,8855337954475728314409),(1653,131951059410985),(1654,77379554359465331444252831),(1655,12618104422856248598550),(1656,186922882973725),(1657,127006881923183),(1658,2576158207669246649821710585765905),(1659,846786653983331405525146026057),(1660,8855301925678172479529),(1661,65288783485255803959713940),(1662,9445881511752878506183),(1663,1720444884563640382),(1664,1035913683047817277),(1665,93701196901639459355156502),(1666,34156176199688195116933124),(1667,9445881505701738938527),(1668,1720444882482872351),(1669,23203568817626168461018968252237561296914242609174),(1670,118210990096519),(1671,1787959290313760772),(1672,1837530776884428881),(1673,11806425149670160670752),(1674,3023129),(1675,968361341395042451),(1676,106113676853264),(1677,56494056020445901363822927813426593796),(1678,314472436869256960633098190880),(1679,869295895434485910),(1680,869299739899117598),(1681,314466089898014509987650600980),(1682,227807565884185473137038794772),(1683,108202698242201285109932073),(1684,1148536666665377993),(1686,93696104699460626541625351),(1687,945901042652875874607135645777),(1688,1531345375247089684),(1689,77077913200374231879385247),(1690,12987016787981637361696),(1691,14093884494344268242975),(1692,84628054328766330044620822),(1693,869283249304879120),(1694,1585320401054597152),(1695,208913383784507),(1696,14093884496544902029359),(1697,77380661164111953040498845),(1698,7261870196598804012851694345314342),(1699,208913383825467),(1700,9408924951217557463185),(1701,108203214755541699262603271),(1702,77380661380308928101482672),(1703,77380661164111953577566384),(1704,1071984270166909129),(1705,8228216230858358964254),(1706,812120101089506725772310945817),(1707,812120101421584151194838286344),(1708,999917878962077719),(1709,968378385771577503),(1710,972895723387936791),(1711,7121262964898364047376),(1712,115457101795695840645996606),(1713,9371815281487770419216),(1714,14093884494345342009403),(1715,93696104699460626340372505),(1716,1148550411030372511),(1717,4132561614353581309996),(1718,1819489987478298665),(1719,886400735277397600362400391175),(1720,217897094246462164817825415188),(1721,11843206029682604670984),(1722,4685968444011913281567),(1723,314470019275912684102266372134),(1724,1148550411030372524),(1725,1148550412104114353),(1726,15237582629114894598206),(1727,89464348038150891455676424),(1728,292182262275129476396125175828),(1729,59487456041162078251922754660907933734),(1730,1153061708514517214),(1731,140203907670238),(1732,38386973864503724363710496),(1733,38386973855494324206436383),(1734,2941239),(1735,1153061707238965407),(1736,1824027674583752780),(1737,1783495277937418316),(1738,14093884496544365264951),(1739,12581228962302216781874),(1740,240188780772721979183956623392),(1741,15827450544176243048456),(1742,11474018942780788867080),(1743,405366852517273606),(1744,132504104681649),(1745,240188780625111979652970348552),(1746,981902929958609095),(1747,292173496603584993957834522646),(1748,70125667467949770584162437),(1749,8560262140434175893637),(1750,972895730905194655),(1751,70125667467947571359654023),(1752,8560262138234951237764),(1753,1589821251902799892),(1754,8560262142083645120710),(1755,29319919527920164615225364),(1756,15237870862240094011502),(1757,9445881515601102094542),(1758,2576168112700718175857000131002400),(1759,1720444884563640414),(1760,77077913376038258994307217),(1761,1148550411701723343),(1762,72845455265533977341075596),(1763,1153061708514058399),(1764,53198639737299335484866695),(1765,7895918079571503816727),(1766,1531272257320755225),(1767,93696104744499372198453273),(1768,11437445232199360462895),(1769,93696104915636158038458375),(1770,51509674068472335329081600336944316420),(1771,1148538315999994054),(1772,140203706351847),(1773,208915397443649),(1774,122608969900183),(1775,1085495068042207416),(1776,1085486270942552248),(1777,828762947890700311),(1778,77379554490087314904653984),(1779,77379554463060768935116959),(1780,237501760110652),(1781,1035950524204638342),(1782,534855084150508445653827526803),(1783,15680241429891131244592),(1784,9445746397715736297565),(1785,1148550411634352305),(1786,2576145825245727513670405222178824),(1787,1035941177416278153),(1788,123709487833241),(1789,14056855885013754445856),(1790,2393564522011669832017055712542742),(1791,210564664754236),(1792,210565000298556),(1793,65288783381671362860032133),(1794,57430433512784046031290513),(1795,8523292079547011481697),(1796,2393564521407059343750801230397471),(1797,8486475169636828758163),(1798,65288783381672462371586183),(1799,7969822189595405721735),(1800,108203214796074095909396553),(1801,14093884491596093440062),(1802,2292184663456931934276724996833312),(1803,7969822190145161560199),(1804,2393564522011669832017054236147734),(1805,2804229396311381688324),(1806,14093884494344268267579),(1807,140200686108767),(1808,58337423065933144002896022),(1809,140202632290494),(1810,103367511432038388519591967),(1811,707149264137109638),(1812,130857454854241),(1813,100617059295385),(1814,2393564521407059343750802237300767),(1815,55616491367525793297211525),(1816,1720444882952839230),(1817,1585320401456857113),(1818,100615985488004),(1819,12618036868861905264662),(1820,1080995317645303982),(1821,9445818464103182475345),(1822,8486358059002946240680),(1823,77380661272213188645421239),(1824,9445602261633114284177),(1825,14093884491595489370191),(1826,1842020078028251140),(1827,465525885967551004076928298734546093023236),(1828,103669742959008987713650758),(1829,8560329699926614810820),(1830,314473646385435442613838397520),(1831,38386863175029883760984084),(1832,77380661294719091550183581),(1833,58337681405932864185557137),(1834,1035925232349929606),(1835,2576145825547958968577912887386120),(1836,77380144848956865694474416),(1837,111225344864159680946511889),(1838,77380144799411771631280288),(1839,77380144799411771564171424),(1840,1531276106215915540),(1841,103366404595866019574505497),(1842,169328817659924),(1843,8302034753247350628512),(1844,436886549196644374),(1845,1013431976714576025),(1846,65288783422205409042309253),(1847,84628386437726844896854036),(1848,1531277204183556121),(1849,187470759477268),(1850,240188176162233725025578639389),(1851,77380144799411771899830473),(1852,9445881516150522241214),(1853,169328817618973),(1854,65289115531152180200521876),(1855,9445881514501254660255),(1856,14020074997303655014449),(1857,77379554490087314904318097),(1858,12654862768925824958484),(1859,118761685901462),(1860,1013416029299327124),(1861,2393542236974973494869998593818644),(1862,36876591371245432768708628),(1863,123709487833238),(1864,11437553347727475335193),(1865,3813890259493284761777598367251996115562864660),(1866,292173496603584993957834391574),(1867,7969862720892540469396),(1868,3579064712151200882717),(1869,106389051217826615440695321),(1870,11806208975237504303121),(1871,1040449725181534344),(1872,1720444882952658999),(1873,127558449897625),(1874,115759001155155279460712518),(1875,15385134061506068627511),(1876,8302034751044568457297),(1877,77380661308242536426627217),(1878,122060287959175),(1879,11806353092075787255839),(1880,169329153204249),(1881,1040449724912943272),(1882,118761685573767),(1883,1148541614534877319),(1884,77379554490089514531528857),(1885,127008090169479),(1886,77379554490089514531545245),(1887,314473646016437487651898409001),(1888,14093884482798926438455),(1889,12987449133546267705432),(1890,68010268698602297154412704),(1891,11806488200064943775769),(1892,11806208974138932191257),(1893,77380661308244735449890975),(1894,77380661308244735987212496),(1895,68010194893607205894095007),(1897,93696437024588977114857494),(1898,93996011761017758568054792),(1899,2695489),(1900,111225344864159681416273961),(1901,10201342017),(1902,124825944775242850415198246),(1903,314470019017617729175188652064),(1904,6510092313),(1905,314472436869229936285011337238),(1906,14623171254836522866439964275675152404),(1907,106389051208817217095589913),(1908,72846340934460285912645768),(1909,70126220762173494038659208),(1910,65289410679057909309161607),(1911,65289410679070554162667655),(1912,1040432681274646678),(1913,7416419872882147139734),(1914,76775091485678565994774549),(1915,1441205211435089945),(1916,15436791927),(1917,58035265456512438152527895),(1918,8744801644813093511366),(1919,1261055728110796825),(1920,421969743184150660209513889759633327833092),(1921,572010483352526886),(1922,1144046262788145329),(1923,591805464962424588981524570308),(1924,14832672917),(1925,38386715538020300621275180),(1926,84629862177234599719125012),(1927,59488916131983744046680402108340305943),(1928,1153040265353027753),(1929,314472437348885818448208920608),(1930,38387748699815163384758304),(1931,27447697414),(1932,1878054376833581116),(1933,123709689569481),(1934,124825059259460919809728537),(1935,7708078257327577286283247631876102),(1936,208915397312557),(1937,8302034750497363517593),(1938,421969742859614775390537176663127582982148),(1939,229254348816429),(1940,131957436235919),(1941,12027736547755672788998),(1942,140202162249881),(1943,3468379739161312550943),(1944,11474383756343523115049),(1945,1040435979876753577),(1946,2292169806060655839924442538180616),(1947,208914457788481),(1948,11806208975238779363357),(1949,84628054184646193696636945),(1950,534855083523314630902685024391),(1951,633883637721715633571730022553),(1952,4686022498754864013359),(1953,14094316844858177626215),(1954,8560262138234951344264),(1955,106389051208817216156344337),(1956,8523359642337515217030),(1957,1148524020201087126),(1958,140202833592479),(1959,17114734823),(1960,1153049063056670873),(1961,77380144799410671112683673),(1962,9445746396616225054880),(1963,53332220018708),(1964,77380661308244735987212448),(1965,65289115463598735545761925),(1966,1040449724912705683),(1967,633902075796053850299794063534),(1968,633898146196754211053176610961),(1969,77380661380305078736593041),(1970,633902074024670957282156314648),(1971,972895730300788883),(1972,31133234447839567253020692),(1973,3394597259318537723924),(1974,886400735498763035597200875593),(1975,84628054391824420939399176),(1976,10470203527),(1978,1878068120729043021),(1979,1148519072331563174),(1980,1144031963700273247),(1981,716156463525970052),(1982,711654512695975969),(1983,1080973868241920017),(1984,4353868502242194751510),(1985,6896299072636922002860717734264838),(1986,77380144799411770892746909),(1987,1153061707440464031),(1988,1148544911525994665),(1989,6626296641222888906346576924290093757800973129249449308644094563313664004),(1990,4685765761687045406742),(1991,106389641527148872808988745),(1992,999917878961578119),(1993,999917878961758355),(1994,8523409192380991725769),(1995,14093884494345342246999),(1996,846786653540582525608260788249),(1997,30830486416546749686530052),(1998,38386900045993434027507756),(1999,123709689569425),(2000,84628054391829918900232200),(2001,123709488029855),(2002,15637749862),(2003,886400735277397600362601693191),(2004,8892402627796626940069),(2005,968375087236694169),(2006,130857387237473),(2007,2398355985747843219481),(2008,69521204589664901186764932),(2009,17531416839961858464342022),(2010,111225344864159682557190192),(2011,65288783422205408773849223),(2012,28413003779744164785365012),(2013,122113313990051685577596960),(2014,8783305932520993448434993025302550),(2015,999917878961954963),(2016,900812290423848985),(2017,77379554481079565961142425),(2018,48384350691357),(2019,8744747577974843482260),(2020,12618104422856248205334),(2021,945824577578204352705792188436),(2022,1783478785128718412),(2023,104465886945430),(2024,169329153163293),(2025,3320765254175459262470),(2026,12986944728738331893791),(2027,1396163717401862169),(2028,103367843446410118131081241),(2029,1720444883154165822),(2030,30830929165428868883472390),(2031,7969822190145161552008),(2032,11474343214599618478088),(2033,11437512807084961751081),(2034,93695551328666361425813529),(2035,63473212966842433390983633909940846623),(2036,1261056275853262856),(2037,4169455102501000265774),(2038,140203706032318),(2039,65289927187891973176590483),(2040,812120101642945084477869203524),(2041,6937351642939786918192336760545287),(2042,55616823422432118175875205),(2043,846786653651262990050518294547),(2044,65289927187904618030112904),(2045,5152281744856110891827563379024007),(2046,1013429226996031622),(2047,68010047175525681025196168),(2048,68009493773203470409785497),(2049,1035945575865442455),(2050,224854490456110),(2051,572013781887410224),(2052,3800258986957171122180),(2053,38386973868998523199995908),(2054,55616823417928518548480145),(2055,25502253147),(2056,1153061707440382111),(2057,8783305932520772082984367411355686),(2058,999917328065290399),(2059,89464347903039054343864345),(2060,1035941177416278183),(2061,279808000370424894123485380652),(2062,1585320401457307680),(2063,11806208967540654473237),(2064,279801652587471656092023791662),(2065,4686004481607575543863),(2066,38387453524891685003911241),(2067,2576158207669246649821711055527953),(2068,106390158035981836896362576),(2069,106390158108042179981795401),(2070,1878041181351804953),(2071,217897094172621145327458746376),(2072,2576168111189339567431426643779657),(2073,65288783381669163635449991),(2074,572019281995767863),(2075,38387564200831634563891248),(2076,17531453733450004876681220),(2077,11437512784544772055078),(2078,115457101795695841048797263),(2079,4132561606655657492524),(2080,487303957653347351237809667385279079661572),(2081,732894054785826105828500078600),(2082,391847256468676633),(2083,812120101089506725772176728089),(2084,143617668984422448746939432964),(2085,11806425149670295044137),(2086,123323420617480157860134944),(2087,25502253115),(2088,114851937765476545377714220),(2089,1720444884228038750),(2090,13577312605488242360365),(2091,77378373722804219242872991),(2092,169331434946580),(2093,1819524072808636460),(2094,1878068120729083981),(2095,108203399286036679835312166),(2096,7748766872050815147554488925798438),(2097,14647106637931078631428),(2098,64987179224159200287596694),(2099,11806353092076256960529),(2100,218254467547142),(2101,84628054391816724358004743),(2102,13577312602189103489072),(2103,6896247072808190093975732392869892),(2104,67963718160773255231715762716331360260),(2105,945889557857612048679974879311),(2106,1013431426824650909),(2107,123709890871453),(2108,89464347790445215033270289),(2109,56830500705233119050761780671291883527),(2110,869283245211238428),(2111,57430876234641815261855886),(2112,824253301151490198),(2113,3813588057846177825398196770807351984699662340),(2114,314472436537184031662030643240),(2115,1148524020133732502),(2116,520010943340421845623038892738798383063134),(2117,869295895434592406),(2118,10920940892388331790341),(2119,89464532510089730620424200),(2120,6287861431433450028941630255448068),(2121,59847953106111429574983815),(2122,77380144799410671112659097),(2123,1783487578738401321),(2124,26575872078),(2125,6896237167474118115085676536020998),(2126,208914457788467),(2127,3320805786572240232466),(2128,1153061707239137463),(2129,725166961448943632),(2130,9371594577064925405193),(2131,7261394825205866787586428163661828),(2132,7261394825205866787586427962302468),(2133,10921089541962830520358),(2134,1387133426993438740),(2135,886400735498763035595321565225),(2136,5608458752491461615640),(2137,15237542083521692524599),(2138,16321605477540953281576964),(2139,869283245211238424),(2140,869283249036984348),(2141,55616823422433217687486599),(2142,111225344855152482161532969),(2143,14905261980171605827628),(2144,1947346557761733558664032065798188),(2145,68009493773190275196436625),(2146,8855162322339282550812),(2147,106113677910044),(2148,77380661164111953577451680),(2149,76773578771599728317489239),(2150,869283249036984341),(2151,77380661294719091549126684),(2152,15680241429891399876656),(2153,77077322904561673680715933),(2154,8301904129064732795037),(2155,100065759117333),(2156,1711537189365973028),(2157,455613017476545896048858038288),(2158,314472436869229936285011337256),(2159,222105711386670),(2160,756690503667785768),(2161,846786653429897554816993058823),(2162,594283460661206683532781674646),(2163,5192928280498898851525933378298006),(2164,131951596797973),(2165,10470227989),(2166,1245205),(2167,846786653429897554816993255431),(2168,725163654659670032),(2169,77380144848953015792959657),(2170,53199193144132843315757192),(2171,1035927981732978822),(2172,72845197060661489580671112),(2173,5940558740992907526172),(2174,783720903834050715),(2175,1013398437381013534),(2176,7121262956101197283358),(2177,1013398437112578076),(2178,105015642783903),(2179,574473698252265855907775185030),(2180,1153061707239252167),(2181,65288783381671362860073107),(2183,111225344837137533896097839),(2184,869299743322611871),(2185,68009493773203469805756551),(2186,224851805773830),(2187,115457101795695841719599151),(2188,13577600837514064363600),(2189,1387168612640768045),(2190,1000371018179327176931602735169),(2191,549700692219197856098387468438),(2192,945882908765622199109221318703),(2193,7748791630851748451635522859499567),(2194,418877647506948100),(2195,51132525355014),(2196,13577744987886713684072),(2197,126045569787493271028252722),(2198,8560118009301235474598),(2199,76775681952659249403863214),(2200,77378373727311667160916121),(2201,8301863581822666064020),(2202,21103888037224655129689529128378097686),(2203,172882219850902842403543673066383973957638),(2204,70126220897290829715398825),(2205,1153045213155360937),(2206,38386641791579701098307609),(2207,115759001155155279460483110),(2208,103367511445549738097041439),(2209,6916559197506809893454793941786679),(2210,2393564521407059343750801901674527),(2211,77380144799410672119316625),(2212,8701995603822441871450337532100628),(2213,93998336303003411429900308),(2214,67101913924231918769062030),(2215,3265841839746673893469335713407058),(2216,15033114711),(2217,58337681405931764137042065),(2218,68010047175517984443801735),(2219,1085495068646375608),(2220,1085491219751436457),(2221,1157530668692734039),(2222,140203236122793),(2223,689133765109252126),(2224,1157518019946872919),(2225,418877650191630380),(2226,534845713462633787401356476446),(2227,65288783381669162695835780),(2228,574474001590606477027607625881),(2229,1661864000788758560),(2230,15237582629114559127614),(2231,8560118005450527793189),(2232,38387564205356127261220937),(2233,3813849398691900482408127712232900618614882308),(2234,29319698121924493676036116),(2235,1157551556527964224),(2236,2393564521407059343750799619727382),(2237,77379554359465331444195487),(2238,574473699433001609407595872390),(2239,115457101795695838296924199),(2240,128452205653182433972502536),(2241,2576158204948905229210321284620350),(2242,1085491217603829913),(2243,227807566621938138646214508561),(2244,1153032017874854041),(2245,6957158675710298182528293690032132),(2246,38386641791578052368015415),(2247,3691774920024110901536008117084181),(2248,84628054328757533280468999),(2249,4685864843627962228761),(2250,761192459464155268),(2251,35666558697434690156175380),(2252,572005536690839577),(2253,35969122225274466014298144),(2254,38083524784862568407949342),(2255,1143967637505122359),(2256,1144014367420506185),(2258,450661257282510885697230389276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2351710,get4 s2351710 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2351710 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43c0868a151455 0x250c2e180931886 0xe044ab8a7f1326 0x26cc1ab8c8b01ce) (w 0x20ce1d0892d12f2 0x2652509c6011359 0x310c4f488fd1a5e 0x21f45ad82010a52)) (q (w 0x271c6fe8f8101ea 0x17942ac8a1318c2 0x1f9c4054a15822a 0x21f42978f270456) (w 0x37f47c083f907e6 0xe04528c8e3138e 0x24bc1ab8c8b0c02 0x156408a8a15123e))) (q (q (w 0x110441985e50076 0x45848ad87830f1a 0x284e3c18a12942b 0x804294852f21b5) (w 0x31846fe8f8101ea 0x25d265fc5e50ab2 0x295c8374d2b81ce 0x19244f688930d6e)) (q (w 0x42c86d8f7f1a5f 0x3b4677985e501ea 0x28344498fcb0c91 0x15642b5886f14ae) (w 0x4d47684f738bca 0xe842ac823b234a 0x3b4608480fd01ea 0x3e2c1238a9714fd)))) (q (q (q (w 0x3f4084810b1da2 0x1d1c6958f7301ea 0x284c4d683a1197e 0x45848ad878d0f06) (w 0x17942ac8a509427 0xd5c1c086011916 0x3c543628f2a94a3 0x1564297822b170e)) (q (w 0x1f8469786010bca 0x4d478b8799109e 0xe0407e810b14a2 0x39c3a386011ee6) (w 0x247c49783571916 0x11044198a151426 0x458401d85590bca 0x11068ad878d0f06))) (q (q (w 0x25e23f0c71f1c91 0x250c08a81271c42 0x18045788c61218a 0x2ae447789b312ae) (w 0x156408385e50ad6 0x213e3008f729067 0x284e112852f0ca5 0x3b9c419884f1359)) (q (w 0x17942b58a571126 0x1104419c1070ab2 0xec8ad87830f1a 0x10fc1c54441a2c2) (w 0x305c1078958887f 0x34497814f020e 0x77c02c804515c6 0xa3408a843f057e))))) (q (q (q (q (w 0xe843c1897b2196 0x45dc2f286a71306 0x110439787330e6e 0x10fe01d855922c2) (w 0x2682220c3fb1939 0x110485c4a158f1e 0x167450a89828883 0x19aa01dc03b087e)) (q (w 0x1cbc842443f8e5e 0xd5c5548cf08cd7 0x275620c89d494a3 0x3b0254bc62b1be1) (w 0x40ba554cce3141e 0x305e11180690662 0x2a541b3861113fd 0xfac1948aa513ba))) (q (q (w 0x7043e487c707c2 0x484106816f1ae2 0x327611d905687c3 0x29662b58a590c91) (w 0x1d5432486c31c75 0x32fe3a38601013a 0x1baa695c5410e2d 0x18a46ee8aaf14be)) (q (w 0x15441a786650e2a 0xfb41938f9c9a5f 0x35c40e08d8107c6 0x1cbc08389110446) (w 0x45469789830792 0x44ec8ac85c11252 0x176c356803b0736 0x35cc21943278bda)))) (q (q (q (w 0x372697c22300d2 0x1544054866503ea 0xd0c1e48d2f1222 0x24a408390811306) (w 0xf742ed91590b82 0xec1cd8327071a 0x34be5dc8982864f 0x45642e08929064e)) (q (w 0xe6c89d898f0736 0x1d1c65243278076 0x24e2710c9ad1be3 0x38844be8e3b98d6) (w 0x24a408389ad064e 0xe6c89d91590b82 0x2482193c03b0ab2 0x19ae14e891f0cd6))) (q (q (w 0x41d2724c3a52309 0x379c33386690c3e 0x248c51789190a96 0x247c490866b14a2) (w 0x25d2335c6410ab2 0x260c397829d210a 0x49c21f4ed1864e 0x3dce2de8a8c9e57)) (q (w 0x2ee42ed8f2b12de 0x17e42ed8e4e9f03 0x152c09386670cd2 0x3e044be896d0b7a) (w 0xec33581071da2 0x465a335c3271c92 0x41c1e48ed18e6e 0x19ac497898912f6)))))) (q (q (q (q (q (w 0x254a193ce49064e 0x260c335c559227a 0x3e0672489ad1252 0x3e2e4138b5b1f91) (w 0x24a2193c3271f01 0x40444ba4fcb9c92 0x3b46083803b1da2 0x15aa72ec5bd1cb9)) (q (w 0x2ae47318fc91d26 0x204c40d89dd0f9e 0x3b461e48ed09d27 0x31e6093873718f1) (w 0xc9c7e58ed11305 0x40be106816e9da3 0x26a41068e851115 0x3a16083855912a6))) (q (q (w 0x3a1482bc12112a5 0x3d3c4c18e85931e 0xc9c01d839b2276 0x25d2193cfcb1da2) (w 0x41be1e48ed198f2 0xc9e7e583271306 0x41d68758c6b1231 0x248483a82371f01)) (q (w 0xc9c7248559125e 0x26b47108e3aa0eb 0xec2ac839b2276 0xc9c11b9075020e) (w 0x25ec63589349c77 0x29447958944a103 0x41c2ac8e3b2102 0x38ee193823720ea)))) (q (q (q (w 0xe6c89d8e2112f9 0x21e43e88eff12da 0x8dc71d893719e2 0xc9c100803b0ab2) (w 0x3962710cf8120ea 0xf742174e3b9dfa 0x5d40d58c69018a 0x21e441f87d10fbe)) (q (w 0x24d44838cf10bde 0x2762062c3c9020e 0xf240628eff17d2 0x49c60a40c58ab2) (w 0x31449b896d0bde 0x156480882370482 0x3a12062c1070402 0xec1cd913b1e9e))) (q (q (w 0x3144c183c91da2 0xec1938e211f96 0x26b456e8cd0818b 0xc9e1cd83c91252) (w 0x1d1c2e08145144d 0xe6c19389891242 0x31a63538744944f 0x1ccc49789b10b82)) (q (w 0x1a9c4c24cd18e5e 0x170430987452062 0x252c4c3897d0e8e 0x289c19389891242) (w 0xec1cd913b018a 0x60c7ef88da864f 0x3409f838e91b7 0x39b446d807b0566))))) (q (q (q (q (w 0x3e940eb893f0492 0xe6c2e0874512a6 0x60c159838e944f 0x44ec513898e9c43) (w 0xec80889290736 0x3e92193c3271306 0x26ac4d689752046 0xec1d285c10e8a)) (q (w 0x247c8c7843e944f 0x3a1614e892d125e 0xec1d28cd1144d 0x3a145cc843e944f) (w 0x289c496892f123e 0x2284148443f853a 0xa744c78975127e 0xa4608483a50792))) (q (q (w 0x2286399873712ed 0x2ce44a98abf152d 0xa444ba8a5111c2 0x44ec3a286a71142) (w 0xec2ac83a50b82 0x10fc49483c90c82 0xa4606283271306 0x49477891371351)) (q (w 0x26b468581150236 0x15645dc85e11356 0x40444a943278736 0x2ee42f685e107c2) (w 0x41c06283271356 0xf2401d839b2276 0xe6c89d898f0522 0xe6c89c40c58076)))) (q (q (q (w 0x3144c143278d4e 0xf863158ebc818b 0x3a4a21fc107232d 0x289e09387370ab2) (w 0x3f5c1bd82ff1dc9 0x452c1e183d117aa 0xd5c093843f092e 0x314837896d0e6e)) (q (w 0xa44083829d0ab2 0x8341f389e4818b 0x10fe20f88768523 0x38b224bc72f1715) (w 0x26a477c895308d2 0x26b44c78327087e 0x24a42f284972312 0xdbc2ac85731342))) (q (q (w 0x3144c1803b0736 0x2a5e77089a0892f 0x125e06284971306 0x46223e2c8c50f89) (w 0x462c44548c5874a 0x3fd4620800c9717 0x8c485d8b8b022a 0xe944d4893f12a6)) (q (w 0x156445091451d32 0x2ce408580fd01ea 0x24a44c783c90bca 0x24a25c5c9a112ea) (w 0x2e2e01d8b8b118a 0x24a48d08f4f0f89 0x2e2c4ba873721ba 0x263a3e2c29d1342))))))) (q (q (q (q (q (q (w 0x2e664948b8b918a 0x27623e2c03b0f8a 0x3b844b98f2b144e 0x3141e487c5020e) (w 0x3882062c983092e 0xe8475185c104aa 0x28a41ea8cb6892f 0xf565d183411516)) (q (w 0x43223e2c24f21a5 0x319c2284a2798ce 0x91c5134cd1848e 0x104419b844e944f) (w 0x43ac6304d0b944e 0xe342fc8c67022a 0x2b5420690a103ba 0xa1c71c41dd8ae6))) (q (q (w 0x388665d90a1181a 0x272c7f68e391c45 0x9aa71cc341066e 0xf441644e8583be) (w 0x3f241bd82ff03a6 0x49c7eb8eff13b2 0x1f445e5873706ae 0x21bc4ee88790f5e)) (q (w 0x2abc29c86ea8593 0xafa749c70f0e2e 0x3a661468a5f094e 0x1d7c214872f1065) (w 0x3b467e589a09067 0x33c4772d131127d 0x180c4da887d14ae 0x263c19389531352)))) (q (q (q (w 0x15cc49488c5193a 0x2e2a64ec3a10ab2 0x32744ba892901ce 0x13648644f2b869a) (w 0x28cc084893f048e 0x26a453b89530266 0x17941a68975135a 0x1d142b9848f0b8a)) (q (w 0xec06283a10d5a 0x3d3c4d644d98c82 0x3e0426c8b989f03 0xd347688c9d1e56) (w 0x2f9a26cc0c50076 0x125c49f8fa5022a 0x2e6456e90d51d46 0x125e1d089a11252))) (q (q (w 0x26ac89a81150941 0x1cbc7d289751252 0x268475189288943 0x13641d084a115bb) (w 0x128601d80c5092e 0x4242f78cc512a5 0x26b43e2893f1f0e 0xe847d289751342)) (q (w 0x2e642508add092e 0x26aa24bc0c50076 0x25d2250cfa522e2 0x12843a285c51dca) (w 0x15cc24780e71132 0x2e643a386410742 0x125c26c80c50076 0xc9c71c8c9c8943))))) (q (q (q (q (w 0x33c48674be78ae6 0x31548a185f90c06 0x327629485e50ab2 0x254c466911914ed) (w 0x24fc5b38e7510ea 0x38a48ae86c3144e 0x25d464e8fa51352 0x26ac4d6852917ce)) (q (w 0x136406283a10ab2 0x128424789290bca 0xec5cc803b092e 0x43548cc893e892f) (w 0x112a250c3a10ab2 0xf4c1ee83fb20fa 0x452c63c8379077a 0x12844ba8357024e))) (q (q (w 0x1cbc08383a11342 0x128624b80c50076 0x268426cd13b131d 0x25cc89d896e944f) (w 0x26a42e7888a97cf 0xb244ee8975064e 0x1f1449f8cf110de 0x15642b989a1135a)) (q (w 0x289c24783a10852 0x3141d0803b0942 0xd3465f44a1892e 0x224c4378a0d1066) (w 0x15ac55c88ef14ae 0x20ce2ac81070bca 0x303477c8aaf03b9 0x26b44ba8f891c42)))) (q (q (q (w 0x17942b588330592 0x125c0b281070942 0x10a401d85590ae6 0x342a062c0c50742) (w 0x11bc59b41dd848e 0xec5cc42c988e6 0xee06285a10b3e 0x3161148331086d)) (q (w 0x271a24bc0bb01bd 0x304c43c44a19146 0x9fc2398a9a9067 0xf7c1f2881c9147) (w 0x2cde1ab8ed2944f 0xdb2609c3df217d 0x2a9452b8ac72136 0x3f445f48efe98f3))) (q (q (w 0x276264ec3570432 0xf94552880d078a 0x30543e485dd07be 0x2dda2eec5ff13ca) (w 0x2441604b7787ba 0x33162e08666997f 0x11a44fe87e10af9 0x21923f0c72f0d8a)) (q (w 0x4848174d0b8f4a 0x1144888844a9c43 0x9848484ed18486 0x2e365c685809da7) (w 0x228a772c26113e1 0xeb476948a3826a 0x342c43c886f1796 0x1ebc1b3836904c2)))))) (q (q (q (q (q (w 0x2a6a1d6c35710f2 0x2a6a685c27508d6 0x1a34345826d08c6 0x141c27f86649df3) (w 0x160408a90889e57 0x1cbc4ee8ac3141a 0x3e9635089a89f13 0x3ed2383c7071af5)) (q (w 0x1ac4844d7b919a 0x2e761128b9c9f97 0x24fa7fac2251e75 0x408e48889531c82) (w 0x5c2817c54d120d 0x379c4a44c05980a 0x184c1018d80a0df 0x199a83ac72f0242))) (q (q (w 0xfec25050818402 0x42b444750858c26 0x3db63998f6ca113 0x1a3a848c3110dcd) (w 0x3b4c1b4468f8db6 0x25cc2de896ea137 0x42fe5f48170a15b 0x43162268cb71b41)) (q (w 0x2e32842c1332109 0x1922865c13504ea 0x283483050cf9126 0x28404f50d39586) (w 0x484880409f8356 0xb6c4ec40a1824e 0x1fae3f582db97aa 0x436e1c982872259)))) (q (q (q (w 0x2c6a347c47b0d1d 0x29f45ff4b1b867e 0xd6c1ac9040a1bb 0xf8c63b50418e4e) (w 0x1082880c7650ec2 0x44140ff44198832 0x34571910a8843 0x2b8e4bd8c511dde)) (q (w 0x60a886d1050719 0x33ea888c39d028a 0x21f483d4cfb873a 0x3dec0bf507b8ff2) (w 0x434288ccc511c2e 0x2522868c6990d8a 0x208c70948d991b2 0x3b4c1b251359fc6))) (q (q (w 0x44e602e8172a26f 0x2a525f8c22717e1 0x924334513d86b2 0x1ccc67b51438b82) (w 0x456e1ab8fd099ef 0x1ffa0c8c5cd0321 0x1b2c64045cd80c2 0x437a27bc51709ee)) (q (w 0x2e5456547ff8642 0x406a009c013211a 0x43946164acb8d8e 0x10e25cac41f028a) (w 0x97c1b24a6794ce 0x320686e8b7e985b 0xd5c1f48a6906cd 0x342e09a8d0a94d3))))) (q (q (q (q (w 0x3e52016c02d09c1 0x68487d44e18b62 0x1a3e351868e9f2b 0x3d8a7cbc72f1f2d) (w 0x1e247c34f638f0a 0xd7e39b835e9f0f 0x2cda800c3992001 0xe947794b378e62)) (q (w 0x39763c58e5c9de7 0x3e62773c5a51dcd 0x1cb44fa4f998abe 0x3f8e39a8fe293eb) (w 0x40f280dc735215d 0xe5c86a503d8e5a 0x1e461278790a11b 0x43ba56ac78715a9))) (q (q (w 0xe7c0ee50af8e6e 0x43561ca913083bb 0x3ee27b5c5ef1ed5 0x167c7e24fb98b42) (w 0x3d063988f409f8b 0x3a6279fc23b1e7d 0xd3471c4e998d52 0xa4608f82909c73)) (q (w 0xba283ac5a120e9 0x1cb48c142e9826a 0x421639b9084a1bb 0x3602869c72d21a5) (w 0x1cb48304d818b42 0x3fce39b8ff2a0c3 0x3b8a818c6972061 0xdbc2e74ee38b3a)))) (q (q (q (w 0x31562d18c548b9f 0x45d23f0c6970fc1 0x145c72b50e58b56 0x2e3639b8b8c9caf) (w 0x4512250c7370941 0x16948bc50ef8e6e 0x432e39b90caa1f7 0x44d2838c73320e1)) (q (w 0x1cb488051318e62 0x391e2d38e46a203 0x3c92780c7351e01 0x1cc41d64f258e6e) (w 0x2b561c98ad4875b 0x30e2053c251014d 0xe7c79f4c3987a6 0x41d608090749e7f))) (q (q (w 0x173a771c72f1dc5 0x48487d45cf8ebe 0x44d639b9172a1f7 0x12ba7b7c06d1edd) (w 0x17e472e514588c6 0x80446f51618402 0x45c62e1874491bf 0x26ba8b9c23d1bcd)) (q (w 0x247a8bac69d0d36 0x5d28bcc3a50736 0x3f4a034c22300d2 0xe947a851838c12) (w 0x46161ee8fe29ea3 0x229c1bd85792035 0x12822bcc2771042 0x12861ab83e70266)))))))) (q (q (q (q (q (q (q (w 0x3e6e36586c51f35 0x33368828ccd223d 0x404e43c901310dd 0xa9a88fcd8d0cfd) (w 0x1ec43e351898d32 0x1b5e5df86d68f63 0x1a025dfc19903f5 0x9841b4518b9152)) (q (w 0x61478484b0a31f 0x320664084328963 0x465e11082271231 0x2a6a8ccc1271dc5) (w 0x49c39b8a4d0e4e 0x16842ce8926949b 0x16742cf898ca343 0x14bc62580c4a347))) (q (q (w 0x14ec33240c58452 0x11a4362901aa34b 0x46a60848940a34f 0x2d528d5c109127d) (w 0x48466e514da29a 0x2f2c4558d4499bb 0x4da6a2c8851102 0xc8440651ad88e6)) (q (w 0x10ac62251af8652 0x14ce2998ece8857 0x3dda338c6710af9 0x24c4c94c45851a) (w 0x27ec0b74ecf925a 0x2f965f2865093f7 0x368a8d8c9bd02dd 0x10da6d1c06d0a52)))) (q (q (q (w 0x1ffe82d84330ffe 0x37a8d9c0bb03fd 0x46d605d81ff0a02 0x1a9c7a4805314bd) (w 0x77c177826a9e93 0xc1c16851b78572 0x46ee53e9116a373 0x1f328dec5210df5)) (q (w 0xca482d5181a302 0x44141338eeaa37f 0x5540a7800d0706 0x470e17682d0a383) (w 0x10e28e2c35b06cd 0x437a8dfc433237e 0x1ffe3ff91bf0586 0xd9a640c3ef1901))) (q (q (w 0x153425c50df86b2 0xdb416a8438a37f 0x43f40fe51c7878a 0x43f628185010632) (w 0x47261f3820d15c9 0xfcc2c085612135 0x1cdc1bd82750c02 0x43fc49b509b86ae)) (q (w 0x235c27a86d2a397 0x1b4e397857f14ea 0x473602f846b0b09 0x44e2142c7990509) (w 0x4948e65139824a 0x160418189cca39b 0x1b4e39786d314ea 0xab2792c25f1e49))))) (q (q (q (q (w 0x1ff441e901fa03e 0xcb40b987cd0f9e 0x2f465e8898ea39f 0x1b4a152c25f0549) (w 0x3c92369c9dd141a 0x66c2614f2586ae 0x474e1ab8dcea3a3 0x473e036869d239d)) (q (w 0x407a610c1271841 0x194280fc83f1002 0x216c44e88950af6 0x89c19691cf203e) (w 0x473e34e806d0a52 0x3fda8eac55f0b01 0x7c0094ff78ac2 0x9bc5a740138d3a))) (q (q (w 0xcb453351d787f2 0x1ac1554a678a52 0x476e05b80d8a3b3 0xdb2696c1351a59) (w 0x5ba58ac2ad162a 0x27fc1b34815902a 0x1f243e38aa513ba 0x2c740ff49ff82de)) (q (w 0x2c7605c91b503ee 0x246a058c0b101b5 0x108a8dac133024e 0x3c72211c2cb059a) (w 0x2a944ef89dd2136 0x5d278ec7c90f8e 0x1c9488f509ba302 0x3dba88fca9b06f6)))) (q (q (q (w 0x3c7609386011e3a 0x29365268729223d 0x27ea7d0c06d1f41 0x36a4fdc6130406) (w 0x4844ff402d805a 0x11a40938a4ca303 0x1c9c7b64a4d84ee 0x477e3ce8fd6a3bb)) (q (w 0x42aa611cc231edd 0x1a644c850ab8636 0x259a8f0d1751326 0x47844b4895f0d2e) (w 0x259e1c98d4e92bf 0x5c26a7c6e71fd9 0x1cdc52651e381ea 0x199a526c69b0b4e))) (q (q (w 0x86c49551e58c4e 0xc7421b51e79282 0xfcc89b431d87da 0x10de1ab8d2d1fee) (w 0xd946968e1d1da5 0x10de1ab8ff7086e 0x4da19fc33f05a1 0xb9c1a94137839e)) (q (w 0x2cf43908f88839f 0x40c439087e086a7 0x387613b90d28fc3 0x10e421983291825) (w 0x3e2603a817a8653 0x3f72818c0631c89 0x434e2be8581007e 0x113a89bc9cd19ed)))))) (q (q (q (q (q (w 0x147c25d51e98402 0x47b63628f96a3d7 0x44de4ee8a0d226d 0x125a831c12d20c5) (w 0x28341a944978a6e 0x14de2348bda86a7 0x2cda5edc2410cc9 0xf1c79c51ef824e)) (q (w 0x47c62a084c29e73 0x11cc2bf51f38a6a 0xcbc83c51f5824a 0x205e1a58816a0f3) (w 0x473e2d191cf17e1 0x1dda2eac5d50be9 0x47de20687870db2 0x11228fcc24d0cc9))) (q (q (w 0x1aa434851fb98ce 0xf245c446a988fa 0x47fe3c18c0ca3fb 0x1de2900c5bb0b29) (w 0x16cc31187450706 0x1a0c35586e6a407 0x1de43ba841d0a12 0x1e043a2858f1d5a)) (q (w 0x1d9a341c5b30c46 0xe242c983dd0bf2 0x399e1278e668dcf 0x74e0e981db02dd) (w 0x76e10683ef23f9 0x15aa68fc3971a3d 0x56468f51fd9646 0xcb434c8a90a40b)))) (q (q (q (w 0x16ac083816e9523 0x4826352868aa40f 0x2e126efc3971bbd 0x86c905c5eb07a6) (w 0xa1c1a691faa41b 0x15043758fa8a3f7 0x41227d4c2cb097a 0x3a043b1504984de)) (q (w 0x204c3d78a0d11e2 0x1d1c1ab836714d2 0x3c941b24e818e62 0x483e1ab8bcb0f5e) (w 0x28a908c69d1f69 0x133435d44d389a6 0x13bc392857ca427 0x18d424544f189e2))) (q (q (w 0x122290ac5930b2a 0xe3c36d858b18e2 0xdea90bc68d0d22 0x3dc08190491a1e) (w 0x2b9c3ad521986ae 0xf4c08485ef06ce 0x3a463988e90a437 0x389639886131c49)) (q (w 0x167c3e78ab92291 0x4247398cf0a293 0x39ce3158e5099e3 0x2aae13084571555) (w 0x122a657c30d195d 0x293c4ec521d9d5a 0x1ca41ad8c78a43f 0x109618a842498f3))))) (q (q (q (q (w 0x4886111820d1209 0x48844a5820b1211 0x1cbc09089faa443 0x16c423c858e93f7) (w 0x18846f252238c42 0x13fc26152258b62 0x3a0e3108e82a44f 0x29bc2c7862502b9)) (q (w 0x5c2b852298b62 0x22743e8810502ea 0x3fc2915c89314ae 0x54c0064ff18d2e) (w 0x2ed20adc15b245b 0xd240704bb58d72 0x304c6d3522f8a9e 0xb3416783549b4f))) (q (q (w 0x30b61e88c2c86ab 0x15ac01b80171565 0x48c60b781750ae2 0x1d8a7b0c2411ec1) (w 0x18043f052339052 0x35f66be8834a46b 0x32b2703ce072401 0x1e345b552378b82)) (q (w 0x48ee1e48b00a473 0x48e61ce82472471 0xe742e08e491911 0x48d62d192349913) (w 0x404291ec32d206d 0x319c22550118f02 0x175a920c24f247f 0x182467b52438446)))) (q (q (q (w 0x1a9c77552458abe 0x16cc8ac4eeb8736 0x477e1ab91dea48f 0x17bc924c5591829) (w 0x2aea925c1652342 0x1aac8b84abb8d5a 0x10c2926c77f22e3 0x28e430b524f8792)) (q (w 0x28e62f98ec48c2f 0xd5c07e810b0f85 0x3b1607e90688f87 0xea834c55d0ad5) (w 0x1e348b852518d2a 0x378c58252538746 0x2c1650686c513ea 0x19226f1d16b1f69))) (q (q (w 0xfcc6b24db39b66 0x3ed61fc8fea9acb 0x272622a86b71391 0x44ea6bac6c51ae9) (w 0x398a8b5c78f0742 0x90c64a4bfb97f6 0x44c61fd9130a4ab 0x402292bc4d70cc5)) (q (w 0x11f4914500984c2 0xcc41118438a453 0x3cee1118f3aa4b3 0x163a795cf2b0911) (w 0x51c560525b8b66 0x2f2c59b4ac18b6a 0x17843ac525d91fe 0x4986311925aa4bf))))))) (q (q (q (q (q (q (w 0xca619483cb1825 0x498e1ab83c91d29 0x2722583c719160d 0x4143d049c98bda) (w 0x3fac3aa40f981f2 0x1a2c18886e8a4cb 0x1a6470e52678d22 0x22ac47f90609c3b)) (q (w 0x3fa2934c8251796 0x2e46334fe980da 0x49b62f28648a4d7 0x3db2937c20f240d) (w 0x186c75652718d8a 0x291612a8a44a4e7 0x160a558c2111561 0x3fc293ac7190e42))) (q (q (w 0x15642cf8569169a 0x2e7608f8b9c9fe3 0xee21f0c78107c1 0x198c7aa86690c3a) (w 0x476a93bc5bd0f02 0x2fec4ec407980f2 0x46025fdc5a10ab2 0x344a8c0c5a1020e)) (q (w 0x36d293cc75d146a 0x21fa93dc6a508f6 0x2ec41b587230e52 0x175e11485d690ff) (w 0x2ec655289e921b1 0x49f619582110871 0x33c293fc5470985 0xbbc7af4cf187a6)))) (q (q (q (w 0x30927afc2cb05ca 0xd5c6114c2584ee 0x2d145f481729847 0xcec6335281824e) (w 0x46261969188a507 0x175a5bec3c916f9 0x447a942c52b1896 0x4a1e39b827708d2)) (q (w 0x30ea944c32d249d 0x5ca61dc5ff0a2a 0x1ec602f827f0f62 0x28a405c8c67102d) (w 0x94015826701ae 0x14342c740258696 0x1b46bf528b8d16 0x313e2418c4e9aff))) (q (q (w 0x36e06d81e501c1 0x3c607680f10379 0x3f720f2c3c32091 0x16c19a4fdd89e6) (w 0x20143d08811024a 0x10e421982fb1016 0x6fc62681c680b7 0x3d6e0178f5a989b)) (q (w 0x4a361e6821d0871 0x164a1cac3951e79 0x1e2c32f4f3d8c36 0x16bc69c528f8a72) (w 0xaf475a91069a73 0x4a4e08680f2a523 0x2c7c58e83052125 0x1ca43b54b1d816e))))) (q (q (q (q (w 0xb541b64b1f8e46 0x13e43b1529585ae 0xf450691251d42 0x3a5441a801d01f6) (w 0x2dec2198b7d16fe 0x1cc43a38357161e 0x281a07dc3cd07d2 0x84474e4a0787ce)) (q (w 0x3a763c28d4c96f7 0x164a901d20319a5 0x14da1c1c7790706 0x18046c445378b4e) (w 0x34f62d58d3c9b13 0x499c25e850324f5 0x26f469c5297a412 0xfa481b52998ca2))) (q (q (w 0x38067008ea0a537 0x27de25f85f313ed 0x2c4218bc317017d 0x30643bb529d87de) (w 0x306612991468eef 0x3222558c32b1561 0x140c3ba4c89a46e 0x3ab46e1848aa53f)) (q (w 0x1cf639e858f1b0a 0xb426c2c10d2265 0x54400652a1862a 0x2f2c4548bcea547) (w 0x11e423e8dba979f 0x16c43c086230b1e 0x4a9e23e9296a54b 0x31a2954c1590b25)))) (q (q (q (w 0xbcc9504c698742 0x4a861da87170e2a 0x4aae386833d0dd5 0x4282956c3db1c79) (w 0x216434052af8f06 0x393a42cc69b112a 0x36da958c6010b3a 0x1922959c5e50ab2)) (q (w 0x23925a0c5e51682 0x33427dec8f11f7a 0x1e6a474c24711d2 0x16dc529479b84ba) (w 0x27bc3908db699a3 0x4aae955871693df 0x1d8c47f8bcf11f1 0x1e346554bcf8e62))) (q (q (w 0x44b6165912c9957 0x319a471c72f11c5 0x8d45d2cba5067a 0xc9438052b59746) (w 0x49c47152b78d3a 0x32dc65a52b98c02 0x323c94189cea577 0x1a3402a8b70939f)) (q (w 0x1a943a240558d16 0x30045044b718b7a 0x48746eb4c019ede 0x4a0e91385909baf) (w 0x2eda18bc50f062d 0x7f2287c06500be 0x1472935c44724d6 0x41241bd52bd8b72)))))) (q (q (q (q (q (w 0x2a8a95fc7290aba 0x119c7e94aa38c0e 0x13fc4ed52c188da 0x36561f48d94a587) (w 0x3112505c5bb1415 0x26dc54a42e585ca 0x352e6a58dd2988b 0x19ea6e9c01f168d)) (q (w 0x4b16392858f08c6 0x300a755c54d1d55 0x1d48ed4c0388aa 0x181428a8648a58f) (w 0x4145598568a593 0x4b360a9838ea597 0x43ee2f2855921f5 0x4b3e128835101c1))) (q (q (w 0xffa74dc6071d35 0xc0c1d58a950796 0x20c43a387651b7e 0x335483048319056) (w 0x319c5e24cd59c26 0x19825e2c33b196a 0xc4c05f4e13849a 0x143e2878bdc8627)) (q (w 0x482a830c3e920cd 0x2c8c5b350678e8e 0x295c44e87af0212 0xc543744b239126) (w 0x2408789f6a417 0x134441549f78492 0x1d5c3ac860f20b6 0x23c47cb8dbf0ec6)))) (q (q (q (w 0x1cbc40987af141a 0x51c5154f978e8e 0x13b627684f09457 0x13c61da82e72371) (w 0x3a1c2ca84a91bed 0x37de2a180788953 0x8cc65a840520fd 0x249407f893aa0ff)) (q (w 0x170c2dd9168a373 0x4745db51698d4e 0x309c6894117822e 0x2a4e5498cf8984f) (w 0x33e61c081091ed5 0x33c2968c3811275 0x250c4ce92d38ab2 0x156c2f0885ea5ab))) (q (q (w 0x4a36195928c90bf 0x47e27c4c1431f11 0x4b2c2b851f98aa2 0x4b5e79e8f9ea597) (w 0xf2c21882d90ead 0x38c41818dbe85b3 0x8f42e091108797 0xdc61b8856ca5b3)) (q (w 0x2cca96dc19703f9 0x134a96ec35707f6 0x18bc50544d385c6 0x29e16680a69417) (w 0x3fda8b9c5bf22e5 0xe8455d4ff78e6e 0x48060a692009577 0x359296fc5b714dd))))) (q (q (q (q (w 0x1cdc6964d658e62 0x4a2e241928a9a5b 0x3fa229bc69b0a6d 0x1a5c9384fe98b5a) (w 0x4a8627892a0a4e3 0x300a1cac1490729 0xf4c67c4c038b52 0x351639a8d4499f3)) (q (w 0x3332809c7352025 0xb2c86d4ccd8466 0x13b639984eca1b7 0x4aca93dc4bd24f5) (w 0x119461d52b38b3a 0x35fe34d8d7e9877 0x2f127dec7351f79 0x16bc5f84bc58496))) (q (q (w 0x33763978cdc97e3 0x4a1a8fdc39323f5 0x1cd46a552878d36 0x4b1638d92c49a97) (w 0x15e20bece8702f9 0x16bc6d145798e66 0x43f628290fc9b47 0x2aaa88fc733223d)) (q (w 0x4049254aab8216 0x492e2d792988203 0x4a123d8c1230f61 0x168460052858452) (w 0x27e102809e9803 0x1cf28a5c5a12295 0x1cc421b473d8f02 0x24c2df84b6886f)))) (q (q (q (w 0xd5c8a5837aa533 0xd341c982b8a5c3 0x15a46e9856aa5c7 0x43ac11b88ce9ba7) (w 0x2c7e58f8cf0919f 0xbaa338c6711b7d 0x37cc74e4ad195a2 0x1d3e3a788669be7)) (q (w 0x1d62433c7851591 0x130a74ec7490b92 0x3b1a972c5450a72 0x451a973c86114fa) (w 0x3d5493f51478f16 0x2c9c2c0527f8cd2 0x2cf46de88f902ce 0x1694300872f0d8a))) (q (q (w 0x2bc35e84e8a5d3 0x3c9c6098b6c815f 0x7c3d083c906ae 0x4d40968a570ad2) (w 0x40746db8dfd1126 0x4bae2f2859d0ab2 0x4bb60b28c8b216d 0x37da510c3d31441)) (q (w 0x2a40e14df78156 0x4bbe2078a2918ce 0x322275cc5f11d71 0xe5c5b54c89873a) (w 0x13cc17f90c096d7 0x398c7eb837b0b02 0x1cdc1ab89df13ba 0x9dc7ee52f1824e))))))))) (q (q (q (q (q (q (q (q (w 0x398c2c085ed0bc2 0x27742b58d2d06f6 0x1f243e38a5713be 0x49c39b85a10ab2) (w 0x1602979c10706ae 0x49c39b8e631fba 0x19ce339803a9fbb 0x495e31292571929)) (q (w 0x276297ad22724b5 0x1f1c409816f16f2 0xd2c65f4b79820e 0x6f427881fc997f) (w 0x206a62ccc59032a 0x13042fb4d9b9b36 0x1e042d99202a5ef 0x198c26b8666a407))) (q (q (w 0x487690e858ea5f3 0x5848e0839b1e65 0x2dfa605c0091816 0x351467b4f3386ae) (w 0x156413b869b08d2 0x51468f4d458b3e 0x16342839002a383 0x331433481830962)) (q (w 0x1704129854d011e 0x13746da44b196e2 0x495c94144af895e 0x169c6115003a4aa) (w 0x222c4fc8fe89847 0x2fcc29b49f98ab2 0x183c7e945378ab2 0x2b4c7744bf38c12)))) (q (q (q (w 0x152c0138241010a 0x38862d08e20a5f7 0x3aae2de87811d55 0x29ca648c6991921) (w 0x17c42ec4a7382b2 0x20fc14f52fd8332 0x174c2fa429f9796 0x485a2fac1c303f2)) (q (w 0x9aa97fc28d1d32 0x32ec97181df1ebe 0x2a491752e3869a 0xd341cf844ea45f) (w 0x1b6636c8e28873f 0x1ccc093827725c1 0x5c41508bd4a5c3 0x2e3444287d10f5e))) (q (q (w 0x15640938107138e 0x1eca980c3570e6e 0xaa615482a7065e 0x1de23d9c40d0eed) (w 0x4846c053038c62 0xef440b5305820e 0x27cc2ee8fb8902f 0x16742ac8737024e)) (q (w 0x35322eec227020e 0x18e458e49f38f0e 0x353611c8f88963b 0x3f4a15bc29b056d) (w 0x15c42b5855b0aba 0x52c2dc8eeca60f 0x16bc03689be9ddb 0x5bc8188174937f))))) (q (q (q (q (w 0x12ec68885e2a063 0x178e82685ff0bf6 0x152c433504d8b4a 0xbd427386c090cf) (w 0x4c2630083ca89cf 0x4c2e29782130ca5 0x309a7b6cacb1ed9 0x12046d7530d8242)) (q (w 0x392e3528e4a9b5f 0x32987c72f20e5 0x60c6288fdf00a6 0x1b24139867ca623) (w 0x355e2328d568d93 0x43ca71ecaaf1c79 0xd2419f50f3856a 0x326611b8c98867f))) (q (q (w 0x137427190f31dd1 0x36a60458da8a1e7 0xfbc10a860716a5 0x23fc41f9060a627) (w 0x310c8a78180a0c3 0xbc135514f874a 0xf342f584e4a62b 0x418476044e58442)) (q (w 0x15a424a8b74a0c3 0x224c4488a5713ba 0x2dba98bc5590c92 0x403a5b7c5fb0abe) (w 0x403e45e84bb0d76 0x3c8a61ec0a91879 0x1d5298cc4830c42 0x4c6e2f486490992)))) (q (q (q (w 0x333e1a8854f199d 0x1eca807c80d201d 0x1e243e2931d939e 0x4c861f2879ea63f) (w 0x116295bc6b9256d 0x11c14d48419082 0x4c9603284a4a647 0x36ea8c8c1232321)) (q (w 0x142c02753278982 0x6f40cb8e52809f 0x267c7bc8d1c8a17 0x324e3138c929a3b) (w 0xf742098fe5129d 0x152c3518df29fcb 0x19c6ce8fe49be7 0xd9a6cec40d12e2))) (q (q (w 0x4241ab83c714d6 0x132e2658bc294d7 0x2f0e10786032495 0x2f166338bc521e9) (w 0xb442618b1d0019 0x7fc0cb8199032a 0x2a450b82331506 0x3b044d64a838156)) (q (w 0x441420c898312ea 0x18a42614b1d9452 0x18bc2614ec18c3e 0x3442884fe58c6a) (w 0x14ec44380de81a3 0xc640698510910f 0x342069c9ad0dca 0x43f406f40d18092)))))) (q (q (q (q (q (w 0xc66006804500a2 0x1cdc09390ed18c1 0x1b960b285e50b3a 0x111a066c0cd20fd) (w 0x381463350f5872e 0x33487a82330362 0x17e41198c61022a 0x16742f280a9220a)) (q (w 0x3f944cc8ec11342 0x1e0c81140cd8156 0x1cbc4d683971c0b 0x7240d090ed019a) (w 0x1b944ba81650182 0x3b044d08fe51332 0x260a060c5f90156 0x268406080cd9dc2))) (q (q (w 0x32060c0ab1d82 0x7dc541819500ea 0x2ac7f28ec10466 0x2940608929142e) (w 0x7b4949800c8dcb 0x3044948a17016e 0x1d1c5b040c1814a 0x23dc4f48419135a)) (q (w 0x2a406086e5163a 0x266476089a10bca 0x260a0f6c0ab1fca 0x30437281ed1452) (w 0xc6426140c18152 0x7fc0cc8195196a 0x2ac11981fd25b6 0x2a451480c1014a)))) (q (q (q (w 0xb446338cb683db 0x2a451481ed0172 0x66c0dd8cb683db 0x2dc26182d1001a) (w 0x2ac05480bb0172 0x34a0cdc0c1014a 0x266444389a11dc6 0x114029805112ea)) (q (w 0x130c006815502ae 0x6640ca82d1022a 0x66c0fe92db03fe 0x29405580a90466) (w 0x34e0f689830182 0x55c49491991331 0x14ec02b89a1142e 0xc1c06880df09fe))) (q (q (w 0x260c1688425061a 0x10644d6910512ea 0x9f48a4847680af 0x398c7ce8845222a) (w 0xb641ba8bdd0976 0x2f2c4f48f75164e 0x23dc47c88fd107e 0x1444361876311fe)) (q (w 0x1d1c459853b0c12 0x16842ac91991342 0x285c0ab89291332 0xea47fd8b55022a) (w 0x260c2758057059e 0x44144ba873107ba 0x15e01a8419135a 0x17c40cc80c10bb1))))) (q (q (q (q (w 0x7b44c191991342 0x10644d6910512ea 0x2ac26180a901a6 0x285c0ab89291332) (w 0x15c261819903f2 0x30405280ab0466 0x15e05480d303da 0x2664876914b1fad)) (q (w 0x45450b81511252 0x15c006819503f2 0xf7406080a50466 0x26b488289750e62) (w 0x15e05480d30832 0x3407981b70bb1 0x2ec05b81eb0986 0x304069805703de))) (q (q (w 0x2a5a02bc0ab014a 0x7d4514898325fa 0x3f5c093914a814b 0x2f643cd8bd48183) (w 0x34641089df154a 0x15c418084cb1529 0x2ae447887631ac2 0x204c40d87af141a)) (q (w 0x1ad45d640d38e8e 0x9744f882f70042 0x2d3c09180d317aa 0x2ce41e180d106f2) (w 0x25d43a3873106ae 0xd14209840b135a 0x26842d58ee11306 0x15c2ed90770372)))) (q (q (q (w 0x24a407a83dd01c6 0x34e16985c7021a 0x1d8c6a084f922c5 0x20fc50684311386) (w 0x35aa06fc8f111ca 0x1d8c27c8a95222e 0xc846b540f39386 0x420c7e44199952a)) (q (w 0x3a3c4cc81990c1e 0x2b1c59384310042 0x23fc47b88f9107e 0x1ca406f8ddb01e6) (w 0x3b844d089d706ce 0x35aa06fcbb90bda 0x10c46ed84f90de6 0x20dc47889c30ec6))) (q (q (w 0x204c55287af141a 0x66406f836c8333 0x474206fcbb90bda 0x2ec26180a501a6) (w 0x296086892903ea 0xbcc27484ab08bd 0x13c41da80e105a2 0x41dc2a381c30cc2)) (q (w 0x298c964930681a7 0x48c40d898f1572 0x9a45028bd50122 0xbdc39880d104ba) (w 0x138c4d6897501c2 0x102c6338cb509ae 0x28a420292ef0826 0x8cc77085e51306))))))) (q (q (q (q (q (q (w 0x6662d583dd00ae 0x24a405280d31342 0x15c11980f5021a 0x7d405c80bb032a) (w 0x28347ed8998814b 0xf7467188e51a2e 0x493c532864881a7 0x361c4d5832d0a52)) (q (w 0x2edc7e68d451352 0x16a41ab85591a16 0x26642dd85928337 0x16a459c810b0336) (w 0x23c046898f12ca 0x135c0708ee11252 0x26842ed80e3098a 0xa7c5a2408da0ee))) (q (q (w 0x300c43c81b78f5e 0x42c39b85590336 0x40320ddc59d1672 0x170c57941eb874a) (w 0x7ac4b281bb131e 0x3b844948a0b1332 0x107c4ba808d0986 0x260c4d080d3135a)) (q (w 0x319c27885db20ee 0x2940de81bf077a 0x8cc05d80b903ea 0xf740ca80e300ae) (w 0x135c28084c2811b 0x6fc27885d301ba 0x3b042fa40a5837a 0x34e11981f900ae)))) (q (q (q (w 0x268406e83070331 0x6e406985f309ae 0x15c0fc80a501ea 0x151c76040d38466) (w 0x260c06e8ee11342 0x34c0e192ef09e2 0x7e4052810d1252 0x65402b8233011a)) (q (w 0x29629d9076811b 0x5cc3e389df1fad 0x16945d08983044e 0x37402c80a51342) (w 0x25d40df899901ae 0x544078892918b2 0x7bc0f9814f01da 0xf740468115142e))) (q (q (w 0x2360ca80570466 0x41dc05d862903f9 0x6fc4cc85dd1342 0x3b40a8892912ea) (w 0x15c1198a17029e 0xde2052c08d032a 0x9bc5e5920f07be 0xd5c4e38b8d110a)) (q (w 0x386a069c5590e6e 0xa9c2b48b75092a 0x97c43c88850ff2 0x304c1b9920f1e4e) (w 0x432c1ef83e5085a 0x42c069855906ae 0x124470d40d39672 0x22742b48b750c92))))) (q (q (q (q (w 0x15642ce8879110a 0x432c3d080d3036e 0x2ce40f5810b12ca 0x1cdc2ce855925d6) (w 0x2684770892901c6 0x38044d640d386ae 0x17e406989990c6e 0x34c43b897481a7)) (q (w 0x26842628ee11252 0x176c2e990770986 0x7dc05d81fb077a 0xdc2069c233032a) (w 0x427c415905b04be 0x15f48398e3121a6 0x156439789dd141a 0x376c659856c8333))) (q (q (w 0x19b40cc88e510de 0xe341cd89650532 0x22cc2f089750722 0x16842ac87471772) (w 0x26644d684c50a8e 0x2684312862b1d82 0x3d408689291dc2 0x17e405c80d3037e)) (q (w 0x8cc05281fb03ee 0x654071800b00ae 0x130a052c3bd011a 0x14040df85d309ae) (w 0x7f40fb80dd01da 0x260c63380b90676 0x65402b8233014a 0x1e0c31d40a5811a)))) (q (q (q (w 0x1cc43788dbe81a7 0xe5c3c689751356 0x295c50688930c92 0x1d1c2b58bd710de) (w 0x414c4418d2681c7 0x392c23189a90d32 0x259404c89ab0b2a 0xe843c6874312ea)) (q (w 0x26b40718725072e 0x113406d80d30c6e 0x260c2d585f9088e 0x26649489a11dc2) (w 0x34e4e68e431e15 0x3b844c192bb0131 0x24a483b84d71342 0x43478480bb0986))) (q (q (w 0x7dc2ed85d301ea 0x3c40e181bd03f6 0x2c0ca808d014a 0x43b2046c0570466) (w 0x41fc2b580d700ea 0xf24449898314ae 0x18ec5a0864902ae 0x19042f285a90a52)) (q (w 0x1d1c2fc80b700ae 0x263c25f84bd135a 0x1afa04cc2331bee 0x4b1c27481111f8e) (w 0x2644d085f30a8e 0x15c1198df708be 0x266376808d001a 0x2f5c52b86f1219d)))))) (q (q (q (q (q (w 0x154a052c5e50ad6 0x4b1c7cd8501091e 0x294876810b01fa 0x266404e81e70b3a) (w 0x2647608fe51342 0x15c11986ed20a6 0x17e4046800d006a 0x7da06dc9ad0e8e)) (q (w 0x3f940cb8999163a 0x35c2a4833f0692 0x8cc50b8075258e 0x23400680b700ae) (w 0x224c76180dc81af 0x15ac4c18a5706a2 0x24a48768ee10b56 0x15c11985e501ae))) (q (q (w 0x17e4046800d016e 0x4441a88c4c81af 0x37422f80af01c7 0x15446fb85f3258e) (w 0x35c4d080ed9d82 0x15c11980db1356 0x35e046800d016e 0x2dc02b823301d9)) (q (w 0x192206dc08d001a 0x3744c785130b52 0xf244c18351199e 0x36c4d085e50eb2) (w 0x3405b80570466 0x36e3a385f9011a 0x263c324851300f1 0x26642f2902b0b3a)))) (q (q (q (w 0x2647608fe51342 0x27a453180db1356 0x8cc06b88f711fa 0x17e4046800d00ae) (w 0x390c9834099935a 0x71452b8a0d01ea 0x19241de88931122 0x1c842fc85291682)) (q (w 0x37206bc5e50b52 0x152405792c701c6 0xd402b80d71356 0x18944d089ad016e) (w 0x3f946fb845f131e 0x8cc04c85591332 0x33201ac08d001a 0x37449480afa0fe))) (q (q (w 0x268401a84d7258e 0x26647f281570c4a 0x15c11980990ab2 0xd6046800d016e) (w 0x3744948045015d 0x15c11992c723b6 0x110c62d4099816e 0x35340e380751892)) (q (w 0x135c52c80f521da 0x179404c85130a92 0x130c2ac859d1bee 0x18e431889a11332) (w 0x8cc01a862b0c6e 0x23400680b700ae 0x41fc69740358bf2 0x176c96380451252))))) (q (q (q (q (w 0x2ec29d80dd01b2 0x8dc2f885f30986 0xd1451492da8133 0x16b45dc40af996a) (w 0x214494898f01af 0x3642ed800d0102 0x374057898318b2 0x130c05d80570a76)) (q (w 0x8dc2f98ec10be2 0x2be2d6898e810b 0x4b1c03c80991252 0x8dc02b853b010a) (w 0x1e62f885f30986 0x21743a285892141 0xe348ff8e3d0d0a 0x123c20681650716))) (q (q (w 0x29fa042c7830c82 0xd5c39b8cf11c12 0x2662ac85e50402 0xf4c5b387211685) (w 0x1794329889314ae 0x1e0c1d18ca081b3 0x2e945d140db881a 0x263c92989aa81c7)) (q (w 0x3c69888db081db 0x3dec088c07d1c19 0x280c6f284c282af 0xa520cac5f30be2) (w 0x3aec5b8847d072e 0x16f43c7916b0d4a 0x6661d08cd0832f 0x15aa0dcc6371491)))) (q (q (q (w 0xc348e141bb8bca 0x4a842568ae11576 0x294c2278451076a 0x1aac3c683a1069a) (w 0x267c1128bec837f 0x716486894f12e2 0x46020f5c74715f1 0x7aa0f6c959041e)) (q (w 0x1ad40e281ed0e5e 0x28a418a8f790e1e 0xf7420489cb05a2 0x3b7a0f5c3bd076a) (w 0x7b63af8f791efa 0x25c20f9c7471681 0x7cc30092d106ae 0x7b61ee81ed0816))) (q (q (w 0x104c6909045133d 0x34820f9c3dd0392 0x3084450860313ca 0x47c6ce41f787ba) (w 0x253c4b8899b2372 0x10340fb890d12c2 0x7e67be8f791e9e 0x24ec2f28b230c95)) (q (w 0x46048ef8d2083f7 0x7e40fd83dd020e 0x1b0c0f681f31efa 0x7ac1eb82f30e1e) (w 0xef495085130a9e 0x6fc355844f08a2 0x7ae6f085b70f1a 0x89408385e52491)))))))) (q (q (q (q (q (q (q (w 0x83c98241ed9ac6 0x3e2c7eb41f39292 0x3de40f6872f03e6 0x101c20281c51842) (w 0x3d5a0e2c3dd0806 0x112c1de81ed820e 0x7ac6d08351038a 0x7166f085b70f1a)) (q (w 0xdec2c081d32339 0x1cdc7eb83d12562 0x17941ab8e65024e 0x1ebc3e88bcb0ab2) (w 0x2e0c43789dd10f2 0x180c0f941eb820e 0x319c2268d331a42 0x25ec4f986df1142))) (q (q (w 0x1b0c58f809d126a 0x153c38b87150d6a 0x256c7fa89071abe 0x21bc3e88a0d03d6) (w 0x10a42ac8b8310f2 0x1aac3c68999020e 0x26ac0e28397037e 0xbd438741f381da)) (q (w 0x103c5a780d10dd6 0x43141ee843b1452 0x24fc4a983bd1b5a 0x179467c87971672) (w 0x1cb43af8277020e 0x30cc5ce40d192ea 0x254c1ab82770e6a 0x7e61a889751222)))) (q (q (q (w 0x18dc0fc91f10e2d 0x1e3469487790c5a 0x27920fcc5b70d56 0x25d44888735044a) (w 0x1dcc2a78593022a 0xf7421d870f0e2e 0x1aac3c6839703f2 0x161c4a941fb8b6e)) (q (w 0x7f61bd8d67022a 0x3bf40708049062d 0x153c6a480dd0e2a 0x3fd41de891106a2) (w 0x209c55287cf13b2 0x1cd408381fd1042 0x139c4ba835704ee 0x3acc06889ad03f6))) (q (q (w 0xe5c355878d0b6e 0x3acc4d481bf038a 0x25940df81c5072e 0x26ac07681bf03e6) (w 0x3c82068c5ab131e 0x24a20e2cc2d15ce 0x4ab2068c0ed01a2 0x2f1c0f9d1f7081a)) (q (w 0x7ee3c6839716d6 0x65c26184e32555 0x1247744269a44a 0x1262a58ad31bd6) (w 0x25ac4cf85a12601 0x39742fc80491e9e 0x1aac2a58669095e 0xa7c31189ac853f))))) (q (q (q (q (w 0x6fc3c689a11cba 0x164917890e853f 0x3bfc0b889510416 0x4bcc49e8d691af2) (w 0x15649808cf10bf2 0x258c4cb8107024e 0x166c2de85b7134e 0xa7e1ab81bf053e)) (q (w 0x263a153c3a122b1 0x26ac0688929053e 0x2b540f9429f81da 0x25bc1cb8b6b178e) (w 0x7ea0f9c78d132a 0x12425741bf837e 0x37cc334862303f7 0x25cc856854b1cba))) (q (q (w 0x6fe355878d037e 0x269c4bd8397150d 0x26ac14f81f3037e 0x2a1c4d041bf81a2) (w 0x13748a241f3872e 0x379c4ee84c30afa 0x31842b58c2110de 0x176c39785590b42)) (q (w 0x1e34134429f8cd2 0x39742e9854b0d56 0x17cc875829e84d3 0x82c982429f8cd2) (w 0x14344a487151abe 0x1cbc14f84c31bce 0x17e42e9826906fa 0x152c72e8a870cd2)))) (q (q (q (w 0x1e342148973215a 0x7cc35581bf0ebe 0x26ac06880ed1252 0x41c2d08e4e83e7) (w 0x19a42ed85f904d3 0x39742de878d0a96 0x61c1dd429f824e 0x206c48687dd042e)) (q (w 0x10ec1a884431b42 0x46e438b83d31442 0x1aac2f984e31276 0x152c33485db150e) (w 0x5aa0c3c5bd0f1a 0x209c48687cf0416 0x47c748835100b2 0x253c38a84b7020e))) (q (q (w 0x130c6f3850d0a0e 0xd5c355829f030e 0x1e342a586690ba6 0x36920c3ce5d0b7a) (w 0x65c25792ab09c6 0x19a42e98187244a 0x1e342de854b1cba 0x7cc4d086ab0ebe)) (q (w 0x3b44d580d11252 0xa6a068c98f037e 0x181c6914187861a 0x7ce4f38e90837f) (w 0x3fc510811f1b35 0x95c49c894d166a 0xd5c100824f0486 0x25840f5895a842f)))))) (q (q (q (q (q (w 0x8fc483425792c6 0x30543e88c211fea 0x17945c1855910f2 0x804214810703d6) (w 0x4bcc309897a853f 0x5bc60a85ef20fa 0x41c2ac85a11b02 0x3bfa17ac0a10402)) (q (w 0x3444cc820125e6 0x93c2f7893485ef 0xa7c0508973182a 0xbdc08385590b42) (w 0xa7e06882011332 0x2a8c4a980d9218d 0x1c5c0fc8513135a 0x1114355878d0402))) (q (q (w 0x17942db8de1087a 0x431c4a941f98b56 0x8043a38bed2436 0x47c5bc42f786ae) (w 0x6e40fe895313be 0x7e435a82f7135a 0x1e3413b87350b56 0x16dc6f0843d088a)) (q (w 0x7e675989a906ae 0x254c5108a4f1acd 0x26841278243127e 0x7e44d482770e6a) (w 0xa7c4ba83571d66 0x24ca0fcc0d1131e 0x168412b8cf1049e 0xd5c21489610ab2)))) (q (q (q (w 0x7e44b241fd92b6 0x347c7bc8e3283f3 0x295c08a85cf1126 0xe5c2148b8321ca) (w 0x41c10089a10ab2 0x1f243948a6c84af 0xa7e083920721ca 0x166c2db82571331)) (q (w 0x7e41cb8ddf150e 0x7e6068898f0d56 0x8044cb80a10201 0x1ebc73289708143) (w 0x2bc42f588f11b12 0x80407f83d30142 0x2fb411a894e8143 0x40610089711276))) (q (q (w 0x10a40f58bed20f9 0x41c95942578402 0x40412b8be70c02 0x2861d082010142) (w 0x2aea080c6012565 0x22147af87d11e1a 0x184c8fd8e370812 0x268c83e893d0242)) (q (w 0x1d7c10081070202 0x45ac3c683a125c6 0xe843558a530b36 0xf7468e42578f1a) (w 0x1794396823523f6 0x95c4cb899b1276 0x166c0cc916b0402 0x1aac971875f14a6))))) (q (q (q (q (w 0x1c3a12bc78d0742 0x1b02180c717225e 0x1504256870315b6 0x32fc205825a860f) (w 0x1b041798f5f0892 0xc1c38a86eb097a 0x45ac12b81a10602 0x1d7c3c683a114a6)) (q (w 0x3a64355834d21b6 0x6641a6916b0142 0x1e341d08a530b36 0x1fc1358aba8143) (w 0x3b40504257800e 0x2864c781f901a2 0x348402c812102d9 0xbcc7af84491576))) (q (q (w 0x1c5437584bd0d82 0x436c97f8301060e 0x21e43e88eff12f6 0x267c4d381071706) (w 0x294c2cd834d22d6 0x1e340cc83a10d56 0x3f3c0f1825a82db 0x259c20690a118ce)) (q (w 0x45ac048807f0536 0x37ac26f84b280ff 0xbbc6bc86c104ae 0x1c54188807f1576) (w 0x1aac1a68307236e 0x3d3c3c68a530332 0x4c0c12d407f8742 0x272c22491f318ce)))) (q (q (q (w 0x7dc63041e38a9e 0x41c4f28be70bca 0x308445083dd0742 0x259c22484131332) (w 0x1b7c55d81e305da 0x1fc38b870f095a 0x166c050816d1e9e 0xe841a6819914a6)) (q (w 0x263c35581f922d6 0x1e34068820101da 0xc0c01f881c80ff 0x42c5a983d10786) (w 0x362478a8dfd01fa 0x4043978b870e8e 0x2862f285590c02 0x1fe076807f1251))) (q (q (w 0x3462ac85a11829 0x26aa080c55b18ed 0x187c97e416d80fe 0x3a4441189c48333) (w 0x7de266884683c7 0x320fcc62d0b25 0x3bb48328ca91bda 0x1b0212bc14d0b72)) (q (w 0x11f4013425b89c6 0x1bac38a42ed8d46 0x199c2e9866885df 0x11c022838885e7) (w 0x11e30d8e76808b 0xffa180c2df06d9 0x2962183c805105a 0xc562f285291782))))))) (q (q (q (q (q (w 0xc5e3c687830dd1 0x17fc35b8a571ba5 0x366493c88370bf6 0x17942ac832d1a26) (w 0x15602a87148633 0x247a190c05303fd 0x2d342b8433f9dc2 0xdce1df89d68693)) (q (w 0x2bfa1bacee11259 0xe142ca43a98b5e 0x16940838b828777 0x1016506809c8807) (w 0x24da203c7231bb5 0x24844a5897f20ea 0x3c141728eea881f 0x1a3474c8509094e))) (q (q (w 0xa341cd86a714be 0x294c3b7920a85cb 0x297c34682e50a12 0xa341cd86a70716) (w 0x162c3b7874485cb 0x3bc42848f492416 0x1a9c1c58a5f0d1a 0x26b220cc28d0736)) (q (w 0x1062212c9990cd6 0x17e452442e585ca 0x10b66c887fe8833 0x276a172c2e512e9) (w 0x151c334443b8906 0x110e3c78b70887b 0x180c4bd8a491291 0x2482222c5f90c02)))) (q (q (q (w 0xaaa22fc39d072e 0x23e44008b27194e 0x1ac1ee8d0911fe 0x319c67589110896) (w 0x1cbc309893f139e 0x26642ac859f1132 0x254c3a38ca3198e 0x470434a898f135a)) (q (w 0x1e3c22180db04aa 0xe744b2864115ba 0x361400644779252 0xe741498ca90907) (w 0x337c4a942938492 0x15641498115028a 0x12ae7e2893f0b3e 0x27dc261861d1d71))) (q (q (w 0xa4c0a4813f001a 0x26b43c0841718c6 0xe747e2893f0956 0x12ae103889e8293) (w 0x27dc0c18c870019 0x12ac49f82491b0a 0x5344a98f3d0986 0x12ae1ce93191bf2)) (q (w 0x12ac4cc8149131d 0x4fc1494149865a 0x9246288eef001a 0x430c4884293873a) (w 0x227c4a9821d028a 0x26b4149893f19ae 0x26640a48b710f02 0x260c196839d0956))))) (q (q (q (q (w 0x25d4494896508ee 0xd9a0a4cc8d05ca 0x1ebc4778293880e 0x101e1e488791572) (w 0x493a23bc20d2619 0x1d1c54a905b2376 0x2b9c3f844ab9056 0x3a341ac84ab1722)) (q (w 0x1cbc27b909910c6 0xf844d684ab8e8e 0x1b434e847712a6 0x1564083832d0792) (w 0x16845dc85e10bda 0xd46d58ec0895b 0x153493b8661084a 0x1684256898f0d4a))) (q (q (w 0x12b6126866d0ae6 0x36bc0138c5f0019 0x135e352854d08fa 0x18940ac92d70cc1) (w 0x8346b98d1289cf 0x1b42d684e712a6 0x12b44cc84d7131e 0x12b608383c9049a)) (q (w 0x16844c78a6f1331 0x5ac0ba81150b5a 0x19c92c88390f96 0x49ec4c744d78446) (w 0x2ee426185ad0a76 0x12b42ed85f10be6 0x41c1e484d71222 0xcb41e484aa895b)))) (w 0x12ae2ac85e10bda 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289377796),(9,279803768576577343021398532101),(18,3914960666522433436688751250251909),(19,8560262142083443769477),(22,515042602433362833698198765704),(26,1004390138615308420),(29,11342250071),(34,855785096552194183),(35,77380144799410672321093833),(36,348489191426502555652731212554983773364384),(38,1035923583082487951),(39,126457260597391),(42,633898146676441623362977341622),(43,87421711687821),(45,239478005787909949887104313097480914553539721615785988),(52,84628054328779523714351121),(60,1013431422864826513),(63,132504104075336),(66,631407757495566416278643613721),(70,716158662280880260),(76,58336611337101667363119159),(77,900812294652559497),(78,1720444884026662999),(79,5760432131980570209328342092644369),(80,572010484896292896),(82,302091525835650985559899914260),(83,7121222419309793493125),(87,13422501913),(88,4219246330294658328979492876386436),(96,4353823448651587067924),(98,34155733486843122430754833),(102,12885696537),(103,127006949040225),(104,3394592740324002676756),(105,7748194939520539385906407246585900),(107,50582434357273),(108,436897547735531549),(109,9408812361226537730201),(111,14525345249749453062704381647179460750798083006484),(113,77380144655275689076056221),(115,572010484829069367),(116,12544200349668402716691),(117,124824616366432827151122451),(118,106113140654152),(119,127006949040254),(120,4706053878899470380751022174830724),(121,63473212966842433612407620886088597548),(124,222652782518278),(125,571992890495205405),(128,38387490413865236269842476),(136,65289410679057909711839367),(139,1787946096174227460),(155,155996766666115920032627212292),(164,8855477610597149229080),(171,534850852282842396359388225668),(173,118209782145156),(177,13614165527149926465544),(182,12952928328),(190,569517707998534876020811677844),(195,1035932929870848134),(197,572004986331258911),(200,10404391531424638009371),(202,633902377437145380805932220573),(203,1040455223410761921),(204,123709756268701),(205,23295157859723148410073412311433034693789305946116),(206,4503234731599910820776388678795406),(207,981886983952621719),(209,257519336712206529777726160904),(218,62870636581021727692275848),(219,130870573697653068282650665),(220,140202162528415),(221,1531277205526167572),(223,314466089824209504998638477332),(224,217897094172621145327458762772),(226,549489735429890089),(231,8855301950424768430248),(233,84628312650749450949697556),(235,3800421132488285610013),(237,4686022493254755541017),(238,9445881489758484668569),(239,8560118009301034123397),(241,572008833413799961),(242,18438148089152129175011332),(243,572013234279342150),(244,67405731727066671241920652),(245,3579064714899912843289),(246,53332220018713),(249,572010482681241625),(251,4132561604457372418052),(252,1148538315999994006),(253,2854823456165908935907174277726882155181187232),(254,64684652612342614696722457),(267,4564037395173951330082412814475289),(299,7933005276387560652953),(301,15906611372),(308,4685896383670572490774),(321,30829748429675369062522886),(322,49183545467196757096742478844696510468),(325,7010591510957722427527),(328,4353827953900481929241),(329,14020912664082479808532),(330,8560329690579020873862),(335,436868957211926550),(338,10920688689159931740168),(339,1085491219751510185),(340,402913099889380477215662886066372529405956),(343,105563585773629),(347,4665409825786960047547858786779270),(356,31133160660864922755940356),(364,14020966714974589665325),(365,11364509430735530303492),(368,111225344837124888237309997),(370,131956898865206),(372,257522661258232989104866779143),(373,9445818464106941382860),(374,72846304000439192561197189),(375,5192925804921125558684031422693550),(377,9445746396066469249184),(378,42206903821883421655069599664232013849),(379,58336611220014124365176857),(384,1387168612640727060),(387,19345137664825822487609374),(391,67102172214685994126139542),(393,927846537203146886),(394,64681700750444166013067284),(395,1157556509699743918),(396,2292152472179838210964948456382496),(398,11806488200064071442464),(400,67102725648525156399825031),(403,1040449175090028713),(404,122113314206227217007435808),(415,819738701575233590),(420,1481734860845907988),(425,68625127698887795788671582521348784215),(426,1080966726785761424),(431,1396163716931960851),(440,3246996289529747636244),(441,169329153237017),(442,1080947480969617473),(446,963872030854742070),(447,314470925970277389024216006687),(448,5905989661),(449,77380661294731738014490807),(451,105014636109975),(458,65289927228437014676447367),(463,77380144655278988214927513),(468,900803494868099145),(469,14093884494344268259387),(470,6916616142445832015077490223628294),(472,1270082716897075218),(473,126035017979635242799349786),(476,1013429776953229513),(477,7969961822626478743719),(485,14093884494344268472367),(490,9445602261633785389213),(492,12886450351),(493,12685009052),(496,9408852908468805558429),(512,972895730502197383),(513,186923486994457),(514,1860056472475148375),(515,187473980825620),(516,106115691372716),(519,64684615610761478547693632),(523,1148519072331456665),(524,140200685854815),(528,67102135271650004401569934),(529,864796144030818462),(530,9371909846632034213913),(531,38387564223371075929227312),(533,11363748327897606397972),(534,792320012706817202465853153312),(538,314472436758445875307093557280),(539,520008287440323363908683820595488255041577),(541,1148544913069760719),(542,77379554481080115515359377),(543,140200014766233),(544,477893520073671971425539776543),(545,1040455222471172280),(546,7121262920916758356022),(559,101717107015704),(571,2292130188956087908420708143931400),(575,972895730502393991),(577,68008866462291280396337284),(578,8191327264457945768071),(579,1044962121572753543),(587,62569327548896197049720968),(592,3468384250457722642463),(596,8597218685024631701641),(597,172882219850900368034659333367063577436180),(598,4685793756749960763703741049544729),(599,8560284664480096919750),(600,9445746386168716664977),(605,224306412503116),(613,208915397189701),(617,1207024624592855044),(618,8560262140434176327816),(620,1153045212014387272),(624,1040455223679312073),(626,3579064711051689197597),(630,886468435123296014099766976591),(635,314470925970209835031416348720),(637,101167351906367),(638,128452427041132916653998094),(645,32071479521656860513864413860519354508),(647,27203708975718360653381641),(654,999917878961954969),(659,2576168112700828905866535981408297),(665,68010194893606655735627935),(667,255042247670882127455470166036),(700,8437754773363609420150276335484969),(703,12617996333166656798742),(706,232759326963731751916120752136),(715,8191327264457543114887),(742,812122821504678280811744927751),(744,12618036865012607426579),(746,123160135041179),(747,11806353092076122742801),(753,123323420617480157457473568),(755,3579091737048640643101),(779,29017724957496355706208286),(824,63477573697286618966887176396935454802),(825,761164967713497127),(833,9408875429215654576311),(835,70428452361209932601024662),(839,1085494517682479270),(852,1040449724912836774),(868,886400735609443500039457857577),(873,68623971425745345577512485867504189444),(875,38085258954455229361668140),(876,1148550411701772385),(878,9445881516149314142367),(883,7748415323678461416582051009650798),(899,1148550411768570033),(917,1153061707239055519),(926,631422266118210472654589722809),(935,8458066897759407419364728250138674),(947,1720444884026638398),(948,1589840494832894014),(949,549498534073352221),(952,77682892722613245707739286),(955,5192928280497533648345992797618320),(958,631421964071222995437049077910),(968,8892344059559383851165),(970,213856219611140),(972,216055242866692),(974,170978085060628),(975,213858904293420),(976,222652312633348),(977,3318039),(978,224851335888900),(979,14130642861308592717904),(980,229254348898324),(981,208923115077724),(982,13422338053),(983,3547445),(984,2393579375478051402244477753171975),(985,5192928280497533621323845277581456),(987,3318025),(988,14315015698960621871108),(990,3481873),(991,213861052039244),(993,6287839156975481946862665123143686),(994,9408852893623251181725),(997,3449113),(999,3514649),(1000,3547417),(1001,3219739),(1004,3318043),(1005,4685887373721062572063),(1006,3514653),(1007,3547421),(1008,38387564200847579227545673),(1011,3318049),(1012,3350817),(1013,14316060540123096489988),(1014,3252517),(1016,1387144422378250260),(1017,3252519),(1018,30829305680793252013326340),(1021,2892073),(1022,3481897),(1023,14906410433264648462368),(1024,3547433),(1025,38084705520614419095715870),(1026,216057927548972),(1027,217707194990636),(1028,220458121805900),(1029,222105241501740),(1030,224854020571180),(1034,26598581866008262222200852),(1035,58337681387909118149402685),(1039,549498532194041876),(1041,3137847),(1044,3137845),(1045,222657145061452),(1048,63473212956931659042176572915288817694),(1049,187470088273945),(1055,3547457),(1056,1787970838340345860),(1058,3252551),(1061,3252585),(1062,3318087),(1063,4685981954812339216404),(1066,2576145825245727450618361171550216),(1067,3481929),(1068,19608405122490663825724948915696222233),(1070,77379812753510446111588504),(1071,229254483370010),(1072,1720444882482896927),(1073,26643054691),(1074,27381252195),(1075,77077913344504814795743385),(1076,1069617070533957817343450193926),(1077,34156139297190099395354641),(1080,140200551833772),(1081,208915397050397),(1083,104465886863513),(1085,8188002333),(1087,414379548256534548),(1089,3137895),(1092,93089501926805065055649796),(1093,103366958002694580072947734),(1095,93089501926805066465050630),(1098,99136086609449551411879961),(1100,67076048363549),(1101,176477790765076),(1103,35737349390365),(1104,126456051982423),(1105,31133086873891925379137543),(1106,2941225),(1108,3449191),(1109,3481959),(1113,38386863157014934019563545),(1119,33854018585810625662386222),(1121,1040442027190591623),(1122,140750978621593),(1126,3481969),(1127,1013398437045190677),(1130,15237560108916392214578),(1131,8052963399303364421297108674592772),(1132,9371765731442414837814),(1133,65288783485255803556921476),(1134,3210012724991399026708),(1135,9445746396616224137249),(1136,3210026235790281138196),(1137,38386863157014933818236950),(1139,14056927951404959334448),(1140,77380661164109754017226905),(1145,3137877),(1146,2398346973050896154656),(1199,1080990367829262441),(1242,103366958043230825345597513),(1243,103366958043227526810714191),(1244,689131017068421254),(1245,15975348768584749072392),(1246,2892057),(1247,240188780772654411993527296020),(1248,436900843049132054),(1249,1720444884563509310),(1250,1720444882952577055),(1251,12618104422856315822102),(1252,14021056782020878377033),(1253,140200686117036),(1255,77378373727311666556936337),(1256,2576083923407838528698169916964895),(1257,31133418915280303409061913),(1258,77077212197062438848536726),(1259,169328817692697),(1260,169328817659929),(1261,1148536666665377990),(1262,3383639),(1263,3383607),(1264,2547993),(1265,292180447927025247431390576660),(1266,35666558584841949149339670),(1268,3416445),(1269,3121505),(1270,36876222431866958167867472),(1271,32644576221334235783626772),(1274,1720444884228038718),(1276,31133086873886976637083670),(1277,314463369556620892705504043028),(1278,2576168111189302633407583976308806),(1279,232759326963686715919847047188),(1280,1148541615004565708),(1282,1396180759832092694),(1283,1396163717603188767),(1284,1531274456679915540),(1285,120410952949913),(1286,3383679),(1287,3137917),(1288,572022030170832925),(1289,106389641527147773028409361),(1290,17248559200),(1291,87421443301508),(1292,2292130184724220264900957787332628),(1293,10330469431197724491784),(1294,3121521),(1295,38387564223371075929210960),(1296,169328146358297),(1297,1387154319324979225),(1298,101709120864280),(1299,19647369106213181461676036),(1300,106115691282591),(1301,65289927228437564365152392),(1302,119307280056392),(1303,119303454654488),(1304,314472437459624835183314337840),(1305,3800443658183540654100),(1306,3121473),(1307,9445777919610364362792),(1308,68010268680581851062206621),(1309,869283249036984350),(1310,77076142159802075190575246),(1311,2892119),(1312,3137889),(1313,14130642861308324216864),(1314,77077323035185857238147225),(1315,3449141),(1316,140202632290463),(1317,1153061706769375391),(1318,3800421132487614603289),(1319,2548021),(1320,396361851547869213),(1322,1148519072331456662),(1323,3416405),(1324,29319919527920164615618580),(1325,8523404687681248616600),(1326,9445746394413442785361),(1328,45942944668496099384033304),(1329,3514721),(1331,2292152473993263838378639264915488),(1332,4685765761687045406740),(1333,2398355982998929932317),(1335,1040450275608436886),(1336,3449173),(1337,1013428677844066463),(1338,945889557857576023181557948438),(1339,77380661164109754017243289),(1340,9408812373322373521543),(1341,14093884496543291547703),(1342,3137857),(1343,869283249036443676),(1344,2629943),(1346,176475643084820),(1347,132506252288184),(1348,833251703238492188),(1349,106115355779241),(1350,77380144799410672119652512),(1351,14130714927699797540944),(1352,2393604140929220606014768808468521),(1353,1080969473349263401),(1354,3320765255823988736044),(1355,15032918041),(1356,7969961827575153287318),(1357,217903744076384856869003640854),(1358,106389641527147772021833753),(1359,9408852893621573304462),(1360,1148536666664984729),(1362,3416373),(1363,436896997979987997),(1364,38386973855493774786396215),(1365,3246996292277855657989),(1366,7969822186296535220257),(1367,131403989049519),(1368,4685864843626686963729),(1369,373841655125557252),(1370,1531393202660343837),(1371,29319845722925072281501716),(1372,3514709),(1374,5192846561944842181932413807198232),(1375,725163659088871452),(1376,1013428126947205273),(1377,3383655),(1378,38387748641265069291192352),(1379,1878049427689013268),(1380,77380661308242536426627225),(1381,34156250045217882449068076),(1382,89464679944432381115809817),(1383,1144045712428294318),(1384,9445818464106941382853),(1387,118207768879236),(1388,85837312131222542831747084),(1390,127556301619224),(1391,100615582834820),(1393,5152266890179807130077861703041078),(1394,26296534932603932728623129),(1395,3121461),(1396,7748766872050519959116362566647870),(1397,549492484208828441),(1398,169882734526524),(1399,549489736100904980),(1400,208915732897821),(1402,3568467720956407339791542307979041972538581052),(1403,108203214782563847118676038),(1405,38386789266441003673731110),(1406,900819987542515766),(1407,900803494868099096),(1408,572010483352567839),(1409,11400659830442998251558),(1410,562177046109385386655434278229407685075014),(1411,208915196026940),(1412,77380661164111953577377937),(1413,707149264137011332),(1414,86321931657350),(1415,38385793119740276106379296),(1416,4685887361626233339936),(1417,572010482681298975),(1418,31434285135464528206790664),(1419,7969822186295728988181),(1420,65288783381671362859958405),(1421,72845455265533977341075592),(1424,170982246285372),(1425,1589824000681803805),(1426,711652310518341665),(1427,3449175),(1428,3137879),(1429,115759001083088888255889478),(1430,3449161),(1431,2109610786955935926285395525107720),(1432,2109610787560398836092710112460808),(1433,38387896201690914952200230),(1434,900803498021822473),(1435,1396185707835744278),(1436,50583440949268),(1437,3449129),(1438,14093884496544566927454),(1439,229256362426428),(1440,4501442454831938273340),(1441,36875816580976039080460320),(1442,169328817659940),(1443,3320765255824928448516),(1444,4685909894469454970900),(1445,103367843486943064869191750),(1447,1396180759832092710),(1448,1396185707835744294),(1449,2576168112700238546999185020272672),(1451,38386973855494325548802079),(1452,3121495),(1453,3514711),(1454,1531272257320755220),(1455,572010484829044801),(1457,11437512786193770922015),(1458,1531278305037680660),(1459,1531277205526167581),(1460,208915397484589),(1462,240188780772721979184090939424),(1463,292183169117086185146678820896),(1465,1837528577726980174),(1466,12617996333166656798775),(1467,9445602257235134111805),(1469,11806208975237504294929),(1470,292768063995281440),(1471,2398355985747843219476),(1472,27808540784355812424466452),(1473,1531277205526208532),(1474,36875816589985437895327776),(1476,4501491978483175751712),(1477,140748831006792),(1478,232759326963785807757710770198),(1479,314470926191642825358326612016),(1480,1711434936193916973),(1481,3514697),(1482,631421964071222991588758380697),(1483,2292152472179321693123684059103240),(1484,140748830343192),(1485,2292152473388800928553180386721800),(1487,986407080079646870),(1489,9445602261634255151261),(1491,31131979875570177766735876),(1492,106389641527148872540094481),(1493,3121493),(1495,14021056770476006146068),(1496,229254348898340),(1497,1747420847360221188),(1498,762605220375858814148845649926),(1499,218254266122244),(1500,50583440990233),(1501,15348087403687419478024),(1502,17249067072),(1503,67103463518288104782012566),(1505,240186664709748228623375212566),(1506,4462608014786180301107984052879496),(1507,77380144655277889710121120),(1508,7674552683927042113669),(1509,3547447),(1510,109953914445833),(1511,314473646274736963220564008998),(1512,131954817966121),(1513,519983528094140899050160071228239733694513),(1514,169328481959961),(1515,4501491993328327737364),(1517,77379554490089513994674321),(1518,217709342736460),(1519,508957339790188576),(1520,208913383972924),(1521,1878051628054511676),(1522,2292184663456931943283924251574304),(1524,2531609),(1525,169328146415641),(1526,4685869341728152215577),(1527,17281748995341499459303909360840900616),(1528,279803768023161519357078741012),(1529,38386900045991785498034182),(1530,900799097895395409),(1531,1878051628054511636),(1532,240188176162202172338382995464),(1533,391851654515187737),(1534,864776896871931929),(1535,1720444882952634419),(1536,27808503913398308599701524),(1537,1531277205123473481),(1538,2109588490735310581551822616559624),(1539,84931392655893696445202454),(1540,33854018585804027250196524),(1541,4706091021029104417552505985089669),(1542,1153061708312879287),(1543,17248559230),(1544,2629913),(1545,1819489987813892140),(1546,27808540847406207207653396),(1547,279801047940044865693445947409),(1548,77380144799410672119259281),(1549,103064763441275221303656456),(1550,11437373174605322436639),(1551,1540300898059345990),(1552,819741999438700567),(1553,26296830048973468054265876),(1554,11437512807084491874326),(1555,2292130182306811347526169462489096),(1556,217897094172621145327458762760),(1557,101167351193623),(1558,169328146489385),(1559,141299996352662),(1560,10330573015638421340165),(1562,35665710034617308832645152),(1563,62870636653085369849487502),(1564,3416093),(1565,29319698144468333557448726),(1566,72845455256526777952116878),(1567,8191210140627843006487),(1568,716158662482231443),(1569,905316444572688532),(1570,465523393725906136170621633382547324256300),(1571,235301662851092),(1572,39881383643390443131807643919503704200),(1573,11843246595068828188704),(1574,66498004403236016451911820),(1575,1040455223477985487),(1576,65289410679057909577621637),(1577,2548009),(1578,279805582297442758076450619465),(1579,572010484895834141),(1582,1013430327178879174),(1584,35666780080896968117895188),(1585,1153061707843379407),(1586,4685869356573438222361),(1587,106115557081245),(1588,1153048512696950953),(1589,4685869356573773766676),(1590,4685869356573438222356),(1591,77379554359465331444269213),(1592,109413756493959),(1593,633893310382804295846452625564),(1594,1144046262788087982),(1595,38387490413869084560539692),(1596,126033763646074226286428166),(1597,27808540784355812424450056),(1598,69521204589656107308613785),(1599,314470925933311833936910221353),(1600,38386863053417296968278036),(1601,101167351906343),(1602,7969822193993922060423),(1603,7969961814377993674887),(1604,1085491217536589974),(1605,572005537026596895),(1606,15101272088),(1607,77378373727311667630702749),(1608,111225861386506744732450857),(1609,77380661380305078804144288),(1610,77379554463065167451390111),(1611,77380144799408473029337248),(1612,77379554463061318959358109),(1613,77379554476576516559077533),(1614,391848905400360985),(1615,1720497666020860022),(1618,85770094960713),(1620,7969822190145161576581),(1621,1085494518286393528),(1622,1085494518890561720),(1623,9445602261634188107936),(1624,9445602263833815277713),(1626,106115355779217),(1628,127558852092039),(1629,1148524020201087142),(1630,126458199326803),(1631,70125113998062017867710609),(1632,7010483411371250794591),(1633,314472437459597813035794300976),(1634,9445746397715199426713),(1635,9445602261634725044384),(1636,8855256897381701705751),(1637,886400735498763035596462563366),(1638,67102135271649454511538321),(1641,1148541614534877334),(1642,63477898356985088577031112086896042078),(1643,572004985794191389),(1644,96718751334932020552007711),(1645,77378373727311667563593878),(1646,314473645463003651239007477785),(1647,38386641791579701098307606),(1648,8855301943827497287845),(1649,208915732856892),(1650,8855121781692070961176),(1651,572004985458630681),(1652,8855337954475728314409),(1653,131951059410985),(1654,77379554359465331444252831),(1655,12618104422856248598550),(1656,48384014958621),(1657,127006881923183),(1658,2576158207669246649821710585765905),(1659,103366958029716727928602697),(1660,720925),(1661,7969817686545936883860),(1662,9445881511752878506183),(1663,1720444884563640382),(1664,1035913683047817277),(1665,93701196901639459355156502),(1666,34156176199688195116933124),(1667,9445881505701738938527),(1669,217903744076398367667885776903),(1670,118210990096519),(1671,1787959290313760772),(1672,1837530776884428881),(1673,11806425149670160670752),(1674,3023129),(1676,106113676853264),(1677,56494056020445901363822927813426593796),(1679,106115154305174),(1680,869299739899117598),(1681,314466089898014509987650600980),(1682,227807565884185473137038794772),(1683,108202698242201285109932073),(1684,1148536666665377993),(1685,77380144848956864352297136),(1686,11437373169107428777991),(1687,105559291002905),(1688,1531345375247089684),(1690,12987016787981637361696),(1691,14093884494344268242975),(1692,84628386370159656816549910),(1693,869283249304879120),(1694,1585320400517333017),(1695,208913383784507),(1696,14093884496544902029359),(1697,77380661164111953040498845),(1699,208913383825467),(1701,886458763716739102561779728391),(1702,6789117975588439728263),(1703,77077876473529167418736814),(1704,1071984270166909129),(1705,8228216230858358964254),(1706,812120101089506725772310945817),(1707,812120101421584155593287475208),(1708,999917878962077719),(1709,968378385771577503),(1710,972895723387936791),(1711,7121262964898364047376),(1714,1720444884026351671),(1716,1148550411030372511),(1717,4132561614353581309996),(1718,1819489987478298665),(1719,886400735277397600362400391175),(1720,217897094246462164817825415188),(1722,38387564200849226951163935),(1723,314470019275912684102266372134),(1725,128452537793668148296753200),(1726,11843381719552337100862),(1727,89464311009554755215458329),(1728,35666780058348179494715412),(1729,59487456041162078251922754660907933734),(1730,8301863581822666064019),(1731,140203907670238),(1732,38386973855494326018605088),(1733,38386973855494324206436383),(1734,2941239),(1735,1153061707238965407),(1736,1824027674583752780),(1737,1783495277937418316),(1738,14093884496544365289527),(1739,12581228962302216781874),(1740,240188780772721979183956623392),(1743,405366852517273606),(1745,279803768797938268057018507284),(1746,981902929958609095),(1747,8194385653371804626771605465694230),(1748,70125667467949770584432773),(1749,8560262140434175893637),(1752,8560262138234951237764),(1753,29319919527920164481302548),(1754,8560262142083645120710),(1755,29319919527920164615225364),(1756,15237870862240094011502),(1757,9445881515601102094542),(1758,2576168112700718175857000131002400),(1759,1720444884563640414),(1760,77077913376038258994307217),(1761,1148550411701723343),(1762,72845455265533977341075596),(1763,1153061708514058399),(1764,53198639737299335484866695),(1765,7895918079571503816727),(1766,1531272257320755225),(1767,93696104744499372198453273),(1768,11437445232199360462895),(1770,51509674068472335329081600336944316420),(1771,631418941461512557183219908808),(1772,140203706351847),(1773,208915397443649),(1774,122608969900183),(1775,1085495068042207415),(1776,1085486270942552248),(1777,2292184663456931848695686485114912),(1779,77379554463060768935116959),(1780,237501760110652),(1781,1035950524204638342),(1783,15680241429891131244592),(1784,85770430505033),(1786,2576145825245727513670405222178824),(1787,61964864567030738534408327),(1788,123709487833241),(1789,14056855885013754445856),(1791,210564664754236),(1793,65288783381671362860032133),(1794,9408708773477037080592),(1795,69823399011459476965474401),(1797,8486475169636828758163),(1799,7969822189595405721735),(1800,108203214796074095909396553),(1801,68010268698602297355378833),(1802,2292184663456931934276724996833312),(1803,7969822190145161560199),(1804,2393564522011669832017054236147734),(1805,2804229396311381688324),(1806,124826276857168573564903465),(1807,140200686108767),(1808,10330568530181138620436),(1809,140202632290494),(1810,12618144951403664564255),(1811,707149264137109638),(1812,130857454854241),(1813,100617059295385),(1814,2393564521407059343750802237300767),(1815,55616491367525793297211525),(1816,1720444882952839230),(1818,100615985488004),(1819,12618036868861905264662),(1820,1148544361770131625),(1821,5192893615759762727196541350101168),(1823,77380661272213188645421239),(1824,9445602261633114284177),(1826,1842020078028251140),(1827,56826890376898315890425389822840610820),(1828,132506252026009),(1830,314473646385435442613838397520),(1832,77380661294719091550183581),(1833,58337681405932864185557137),(1834,1035925232349929606),(1835,314470925970209835031416348680),(1836,77380144848956865694474416),(1837,111225344864159680946511889),(1838,1085491220154228896),(1839,77380144799411771564171424),(1840,1531276106215915540),(1842,169328817659924),(1843,8302034753247350628509),(1844,436886549196644374),(1845,1013431976714576025),(1846,65288783422205409042309253),(1847,84628386437726844896854036),(1848,1531277204183556121),(1849,77380661308229890432295069),(1850,240188176162233725025578639389),(1851,77380144799411771899830473),(1852,9445881516150522241214),(1853,169328817618973),(1854,65289115531152180200521876),(1855,9445881514501254660255),(1856,38387564029693199322112020),(1857,77379554463065167384281233),(1858,70124486732195721007906981),(1859,118761685901462),(1860,1013416029299327124),(1861,2393542236974973494869998593818644),(1862,36876591371245432768708628),(1863,123709487833238),(1864,1396185707164459033),(1865,42540448193915069576445265976418033840),(1866,292173496603584993957834391574),(1867,7969862720892540469396),(1869,106390158035981836895903769),(1870,208913585365052),(1871,1040449725181534344),(1872,1720444882952658999),(1873,127558449897625),(1874,115759001155155279460712518),(1875,15385134061506068627511),(1876,8302034751044568457297),(1877,1148541613527785617),(1878,122060287959175),(1879,11806353092075787255839),(1880,169329153204249),(1881,1040449724912943272),(1882,118761685573767),(1883,1148541614534877319),(1884,77379554490088964775714969),(1885,127008090169479),(1886,77379554490089514531545245),(1887,314473646016437487651898409001),(1888,123710025072799),(1890,26642391046),(1891,11806488200064943775769),(1892,11806208974138932191257),(1893,77380661308244735449890975),(1894,77380661308244735987212496),(1895,8855198339041673674776),(1896,77379554359467531004354719),(1897,767561209891778567986038849542),(1898,93996011761017758568054792),(1899,2695489),(1900,111225344864159681416273961),(1901,10201342017),(1902,124825944775242850415198246),(1903,314470019017617729175188652064),(1904,6510092313),(1906,51510160846302822969162766223258304518),(1907,12986944727638752878617),(1908,72846340934460285912645768),(1909,1040432130579267720),(1910,7933005276386017091719),(1912,1040432681274646678),(1913,905316444572688534),(1914,76775091485678565994774549),(1915,1441205211435089945),(1916,4827787959666039078907057969446934),(1917,58035265456512438152527895),(1920,51509674085803495879067913687473897476),(1921,572010483352526886),(1922,1144046262788145329),(1923,591805464962424588981524570308),(1925,38386715538020300621275180),(1927,59488916131983744046680402108340305943),(1928,1153040265353027753),(1929,314472437348885818448208920608),(1930,38387748699815163384758304),(1931,27447697414),(1932,1878054376833581116),(1933,123709689569481),(1934,2576106206630961601398310768418836),(1935,7708078257327577286283247631876102),(1936,208915397312557),(1937,8302034750497363517593),(1938,6287762396230307221039836760784900),(1939,229254348816429),(1940,131957436235919),(1941,633893310308999296356407574662),(1942,140202162249881),(1943,3468379739161312550943),(1944,11474383756343523115049),(1945,2398355985748178763796),(1946,2292169806060655839924442538180616),(1947,208914457788481),(1948,1441187619047464989),(1949,84628054292737532555853841),(1950,1013430327178879126),(1951,9445602263832808644761),(1952,572024229798010927),(1953,14094316844858177626215),(1954,8560262138234951344264),(1955,106389051208817216156344337),(1957,1148524020201087126),(1958,140202833592479),(1959,17114734823),(1960,1153049063056547993),(1961,77380144799410671112683673),(1962,9445746396616225054880),(1964,77380661308244735987212448),(1965,65289115463601484794634373),(1966,1040449724912705683),(1968,77380144799408473028944017),(1969,9408924968811555397777),(1970,633902074024670957282156314648),(1971,972895730300788883),(1972,31133234447839567253020692),(1973,396349755980226580),(1974,487303126885849985666127102890798314111020),(1975,693273021577906737622934560788),(1976,10470203527),(1977,9445818456959310438560),(1978,1878068120729043021),(1979,1148519072331563174),(1980,1144031963700273247),(1983,1080973868241920017),(1984,16175128702),(1985,6896299072636922002860717734264838),(1986,77380144799411770892746909),(1987,140202833617055),(1988,55616491376532992417734791),(1990,4685765761687045406742),(1991,106389641527148872808988745),(1992,999917878961578119),(1993,999917878961758355),(1994,725165861937610782),(1995,93394205533668618101293100),(1996,103367511418528140332621849),(1997,314470926228392185669124931588),(1998,38386900045993434027507756),(1999,123709689569425),(2000,693273021577906743120492748825),(2001,123709488029855),(2002,16175145062),(2003,886400735277397600362601693191),(2004,628946386297930151885490462885),(2005,968375087236694169),(2006,130857387237473),(2007,2398355985747843219481),(2008,69521204589664901186764932),(2009,17531416839961858464342022),(2010,314470926154686278018890416183),(2011,65288783422205408773849223),(2012,3468379729263694389268),(2013,122113313990051685577596960),(2014,115154243070420634778779670),(2015,999917878961954963),(2016,900812290423848985),(2017,77379554481079565961142425),(2018,5839069213),(2020,12618104422856248205334),(2021,7084198282787278888969),(2022,1783478785128718412),(2024,169329153163293),(2025,3320765254175459262470),(2026,12986944728738331893791),(2027,1396163717401862169),(2028,103367843446410118131081241),(2030,465523227430424843768002736549743055544326),(2031,7969822190145161552008),(2032,11474343214599618478088),(2033,1396172513494884393),(2034,122609976574111),(2035,63473212966842433390983633909940846623),(2036,1261048030589820950),(2037,4169455102501000265774),(2038,140203706032318),(2039,65289927187891973176590483),(2040,34155954847771458196283460),(2041,846844681869239042170750574599),(2042,84628386437713650757304337),(2043,12617996333166656675859),(2044,65289927187904618030112904),(2046,1013429226996031622),(2047,68010047175525681025196168),(2048,8301940157311056339097),(2049,42539859956989401428606873281764778134),(2050,224854490456110),(2051,572013781887410224),(2052,3800258986957171122213),(2053,38386973868998523199995908),(2055,114852085285384838806093868),(2056,140202833535135),(2057,103064763508823717417771046),(2058,999917328065290399),(2059,89464347903039054343864345),(2060,1035941177416278183),(2061,108202919607636518030991401),(2062,1585320401457307680),(2063,1072087508490742223327675457544),(2064,279801652587471656092023791662),(2065,9445602261624456183824),(2066,38387453524891685003911241),(2067,2576158207669246649821711055527953),(2068,106390158035981836896362576),(2069,106390158108042179981795401),(2070,1878041181351804953),(2071,8301976196004551507984),(2072,1012719580189832881592311422996),(2073,65288783381669163635449991),(2074,572019281995767863),(2075,38387564200831634563891248),(2076,17531453733450004876681220),(2077,11437512784544772055078),(2078,14093884496543895789647),(2079,4132561606655657492524),(2080,7261394823392441016057549279272964),(2081,732894054785826105828500078600),(2082,391847256468676633),(2083,812120101089506725772176728089),(2084,17531453724441157293981700),(2085,11806425149670295044137),(2086,123323420617480157389914137),(2087,25502253115),(2088,114851937765476545377714220),(2089,1720444884228038750),(2090,13577312605488242360365),(2091,86867257270295),(2092,169331434946580),(2093,1819524072808636460),(2094,1878068120729083981),(2095,108203399286036679835312166),(2096,38386973832963681350393873),(2097,1787976884513071108),(2099,4685909895569033396253),(2100,1531274456746590227),(2101,84628054391816724358004743),(2102,13577312602189103489072),(2103,5192853996842138166214283521081374),(2104,8296352310013491277394380142559236),(2107,123709890871453),(2108,89464680084040120937947153),(2109,8437774580403684574902514461474823),(2110,869283245211238428),(2112,9445746397715736690721),(2114,4685869359321881919519),(2115,1148524020133732502),(2116,93089501926803416392302598),(2117,869295895434592406),(2118,1013416031312748701),(2119,89464532510089730620424200),(2120,1080995317645164711),(2121,59847953106111429574983815),(2122,77380144799410671112659097),(2123,1783487578738401321),(2124,26575872078),(2125,2109588500407897883215809248133128),(2126,208914457788467),(2127,3320805786572240232466),(2128,1153061707239137463),(2129,725166961448943632),(2130,9371594577064925405193),(2131,7261394825205866787586428163661828),(2132,7261394825205866787586427962302468),(2133,10921269704093625294886),(2134,977381181140566070),(2135,103366404595866019775832071),(2136,5608458752491461615640),(2137,15237542083521692524599),(2138,16321605477540953281576964),(2139,869283245211238424),(2140,869283249036984348),(2141,55616823422433217687486599),(2142,111225344855152482161532969),(2143,11400484168065083408392),(2144,1947346557761733558664032065798188),(2148,77380661164111953577451680),(2150,869283249036984341),(2152,128453054316015210472013865),(2154,9445602261084029558937),(2155,100065759117333),(2156,1711537189365973028),(2158,314468205850222213968555532350),(2159,169328817692692),(2160,756690503667785768),(2161,846786653429897554816993058823),(2163,5192928280498898851525933378298006),(2164,131951596797973),(2165,10470227989),(2166,1245205),(2167,240188176162233725026249924639),(2168,725163654659670032),(2169,42540184500303976445697538473367904425),(2171,1035927981732978822),(2172,72845197060661489580671112),(2173,531478088182390809),(2175,1013398437381013534),(2176,7748194942240954539450896461865004),(2177,1013398437112578076),(2178,105015642783903),(2179,574473698252265855907775185030),(2180,1153061707239252167),(2181,65288783381671362860073107),(2182,828762948294140054),(2183,111225344837137533896097839),(2184,7969817686545936883848),(2185,68009493773203469805756551),(2186,224851805773830),(2187,115457101795695841719599151),(2188,534850852282842396359656677524),(2189,1387168612640768045),(2190,1000371018179327176931602735169),(2191,2109625641027444592700024500305942),(2192,945882908765622199109221318703),(2193,7748791630851748451635522859499567),(2194,418877647506948100),(2195,51132525355014),(2196,13577744987886713684072),(2197,126045569787493271028252722),(2198,8560118009301436801190),(2200,38387564200847577012576287),(2201,8301863581822666064020),(2202,465557787601704166824149251151514151567364),(2203,1022576859644949537476464681022),(2204,84628054391816724827807751),(2205,1153045213155360937),(2206,3320765255823518973996),(2207,115759001155155279460483110),(2208,103367511445549738097041439),(2209,9445746396615687774361),(2211,8892344074404938121361),(2212,129661647977123675874967572),(2214,5152281742740121750094793346826382),(2215,19732513558915946249482634096690358409364085858386),(2216,15033114711),(2217,58337681405931764137042065),(2218,68010047175517984443801735),(2219,1085495068646375608),(2220,1085491219751436457),(2221,169329153204253),(2222,140203236122793),(2223,689133765109252126),(2224,1085491218744074273),(2225,418877650191630380),(2226,534845713462633787401356476446),(2227,65288783381669162695835780),(2228,8523373144339364757657),(2229,123708548587689),(2230,15237582629114559127614),(2231,8560118005450527793189),(2232,1153054009248383129),(2233,9445746389468392448153),(2234,1080990361453142057),(2235,1157551556527964224),(2236,101716167409688),(2237,77379554359465331444195487),(2238,574473699433001609407595872390),(2239,115457101795695838296924199),(2240,3468379732012473507865),(2241,314465485176787227000478777350),(2242,1396220894757969961),(2243,227807566621938138646214508561),(2244,89464680079549715785760804),(2245,127243796441494256620191782),(2246,38386641791578052368015415),(2247,1387136175772434437),(2248,84628054328774026156212231),(2249,4685864843627962228761),(2250,761192459464155268),(2251,702645111263600673),(2253,35969122225274466014298144),(2255,1143967637505122359),(2256,123155503587415),(2257,123158724812887),(2258,77379554490089513927573649),(2259,7261417109033268289162141384499241),(2260,126454307012629),(2261,1277973),(2262,2089303612203383391475212316983300),(2263,1842034374364053553),(2264,13023797650400015990804),(2265,67103020796430335752716433),(2266,711652309847171095),(2270,111225344864161882050240585),(2271,70125999545369695016329352),(2272,106115154305177),(2274,169328817373203),(2275,11807303351596491210772),(2276,3210026235790281138201),(2277,8301899612812734611484),(2278,28413003779754060390014983),(2279,279803768539683866970218111001),(2281,11437512786193770864665),(2282,103367511432040588549742614),(2283,11437553347727475466281),(2284,89464347903039054343880721),(2286,108202919607636519171989555),(2287,3210012724991398977556),(2288,1080990367828746281),(2289,10330847766002016632840),(2290,77380661308242536427020448),(2291,8486204919017993150497),(2292,9445602264933327044641),(2293,15052980062794308763721),(2294,14093884491596093415511),(2295,11437553330685716389913),(2297,132505782591689),(2298,103366958029716727928135687),(2300,77380144799411771899355281),(2302,12545173129391166160916),(2304,118210789040281),(2305,1148545463429554359),(2306,118210453495967),(2307,1261061224125374486),(2308,130857387499718),(2309,1144046262788145343),(2310,4501442454831937855513),(2311,8782498778084036313992251207467012),(2312,111225344864155832655675433),(2313,1639371844329447468),(2314,69521204589664901790875782),(2315,596757225156464094129975386278),(2316,8052884171139521842743778692243477),(2317,67077457461277),(2318,8486502191785355886792),(2319,170978085101593),(2320,864777999537676313),(2321,123709488226505),(2322,9445746393866841956512),(2323,119860794851527),(2324,571996308160204285180441149574),(2325,13023815695585320837125),(2326,968374535333134468),(2328,6896712539472108586512007370579988),(2329,11400659861783307993150),(2330,4685981958111478079561),(2331,1085494518890299545),(2332,1085473625350578329),(2333,69825498456095),(2334,38387564200831634563891241),(2335,77378373754333815016521885),(2336,77379554359468630516023453),(2337,11806208974137992618001),(2338,103367843513966311968006217),(2339,1085491219684327593),(2341,240188780329932554224498057238),(2342,1148550409621012633),(2343,175926223028272),(2344,15637749847),(2346,77379554463065167451660447),(2347,77379554463065167250063519),(2348,11806425149670160539665),(2349,123709958054086),(2350,1724948480633790486),(2351,208915397304380),(2352,140202833797318),(2353,4353724369459784974358),(2354,940871306263765796420497915950),(2355,9372026980913873797318),(2356,93998668456996079970009126),(2357,36889991858557752255593822453834662033),(2358,1585320401457315920),(2359,1261061224058265622),(2360,108203546837467422681391177),(2361,1013430327178879111),(2362,12618126937555850543126),(2363,1148541614803198112),(2364,34156139315200099321454624),(2366,11806208974137992667153),(2367,77379554481081215765184657),(2368,217903743264660553184804282376),(2369,67103426741923787600134294),(2370,240188176162170665285282242577),(2371,255042247670882120309248696342),(2372,1441214007528112169),(2373,1044962121640239311),(2374,1441187617638162449),(2375,8892344075504718643407),(2376,4706088545755186001186284773867656),(2378,169328079380500),(2379,76775645027646454818742470),(2380,70125999509340898131779737),(2381,38387564200831634429632560),(2382,4685887361626098892831),(2383,1153061707239268559),(2385,968361341193601156),(2386,1148549861476065481),(2387,76775645027646454818857161),(2388,999917878961954975),(2391,140202632290487),(2392,4685909894469454577684),(2393,436900846740176916),(2394,9445818439364708130973),(2395,13577312588993487282217),(2396,38386973837479376075546649),(2398,999917328266616985),(2399,6287839156068640008206801287954436),(2400,3800434643287570685970),(2401,1148536666665394383),(2402,886432171481282662989499785299),(2403,62870046294220767264604295),(2404,106390158035981836896297033),(2405,841827035254888002932244160518),(2406,968375087236694163),(2407,72845455346594921403482248),(2409,48384350502941),(2410,8855401011470265942066),(2412,1013410532143865992),(2414,4686022485557503115295),(2415,127008023060630),(2416,3800421122591070298132),(2418,132506252427473),(2419,4685864843627962032153),(2420,21103969166862767283573406774688161813),(2422,477893520073671971425607147575),(2424,68623342616574039148522515526821707801),(2426,8302034752147772022988),(2427,121509928075420),(2428,9445746397715736666272),(2429,5192893615759762727192690240397445),(2431,596757225156464085333815197865),(2432,3468384250457051439129),(2433,1153061707037786271),(2435,102762089264512695468720134),(2436,14093884494344469798959),(2437,106389641527147773028458513),(2439,115465033918149040544563279),(2440,534850852836352805511755931784),(2441,314473646569853337156956200991),(2442,11544076437),(2443,2129893197164198116505741311942711),(2445,114860939920710150283526221),(2446,5192928280497533621323845277581469),(2447,631421963886624947013768446109),(2448,14351859657960319279148),(2449,1035927981531652233),(2450,812120101089506725772176596997),(2451,9445881515601102094555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2351710 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ac33293031f3d 0x12ac4d68781083e 0x11dc4888953049a 0x26642ed806d182e) (w 0x16cc5dc898f17a2 0x41c256859b0b7a 0x11de33683c912ca 0x254c3668613171d)) (q (w 0xb4c1ee840b1016 0x331c63382d10896 0x20ac4318e8d06b2 0x156439784f72132) (w 0x1d1c4e789110a5a 0x12ae59c85e10bda 0x136c633819f0385 0x331c90286870986))) (q (q (w 0x326c3a28f550cd2 0x176c25589990b66 0x263c127866d1672 0x67e1cb878f0886) (w 0x1c0405980b51f05 0x295c3de88cd0196 0x82c0ba87c90f9a 0xef4225840b12a6)) (q (w 0x16b42968107033e 0x244459a8355135a 0x4c7c4c78bd119d6 0x110c12789cf191e) (w 0x25944c183970f1e 0x110a059c47702ca 0x2cc4ba40b5872e 0x4c7a059c14905ca)))) (q (q (q (w 0x40444a940cb849e 0x263c2d68cf8833f 0xcb444f40b5816a 0x2d44c1821912ca) (w 0xb940a480b3127e 0x255a059c9ab12ea 0x180430189b31492 0x15ec61340b58bf2)) (q (w 0x1b48e78a630ca2 0x266441e85290b46 0x89c1e48d13131e 0x1a942db92a68293) (w 0xd561ce89288387 0x17e4598444392ea 0x11de2ca859308c6 0x25d41cb80cd0885))) (q (q (w 0x1d143b681c28887 0x16dc23e8e290b1e 0xb944b241c38d4a 0x110c70389748957) (w 0x53449444ad9252 0x368a256c975095a 0x254c303820f21da 0x26ac90289ad131e)) (q (w 0x12ac96f84ad02ca 0x135e4ba84431e96 0x135c26dc0cd0959 0x83c303924a89af) (w 0x263c4a989ad0a52 0x70c26d898f010a 0x12b426b811502b2 0x26ac4ba82e50956))))) (q (q (q (q (w 0x4845e140858886 0x1f2452b84028957 0x478c28544ad9a72 0x1d6444e83bd0fa2) (w 0x27ac3a385a52052 0x26b42f285a52052 0x24fc81180570f06 0x804112821b1222)) (q (w 0x102c0368443095a 0x26ac29484ab12a6 0x12b64ba80851332 0x8945d487fb1599) (w 0xf5c729891119d6 0x18043a3920d127e 0xe2416689ad04da 0x12b408a908b1e96))) (q (q (w 0x14a425589530816 0x260c4cc898f0b4a 0x2140a4844312ea 0xfc7cd41499356) (w 0x1cbc60f809d138e 0x4c72166c59d0c02 0x4fc4dc44ab8f06 0x12b60bf81851c2e)) (q (w 0x135e301821514cd 0x38bc046c08d0019 0x135c4a981451f12 0x4a1407a8911048a) (w 0x24fc1e485e51672 0x24a44c18999154e 0x5244c785a90a52 0x25d44d58443010a)))) (q (q (q (w 0x3c5c895889289af 0x2d0423583612056 0x15640f383150bca 0x1cbc30085a30a52) (w 0x19b426dc7471332 0x273c2f3893e89cf 0x254c3d985590c06 0x36c7a5814502f2)) (q (w 0x168c27389ad0f06 0x263c26b89291332 0x26ac4ba82e50292 0xc620a4c0850886) (w 0x10fc1e48953042a 0x123c2e180db1306 0x80490341798b3a 0x3d2c3e8844b022a))) (q (q (w 0x21e41de8783081a 0x100c5dc81ed1306 0x17942ce81791252 0x21bc052840482f3) (w 0x15642ce8403020e 0x4a5a052c7470c02 0x118c05289290b86 0x26640bc89ad03ce)) (q (w 0x2140a486a50cda 0xb944ba89ab0886 0x2cc4d082e512ca 0x41c5429242810b) (w 0x12f429c82ea8167 0x1e2c350868b1ffa 0x24fa0a4c085195a 0x2b40f4417990f6)))))) (q (q (q (q (q (w 0x8dc2618f850be6 0x1d1c0bc40ad8332 0x5c453a892483d3 0x23943e889dd141a) (w 0x6d46ed8b3511e2 0x17e40f886b50e0a 0x15147c285f309d2 0x3d401480310046)) (q (w 0x8dc05689830986 0x1b6c0f487910332 0x16cc0af81490d86 0x48dc6568a870b36) (w 0x1d1c0038009022a 0x21f2011c0850f16 0x3cac2c185db167e 0x1cbc2ac869108c6))) (q (q (w 0x4540af82371332 0xe143a380070012 0xe741cb89830792 0x214350878b0046) (w 0x326c7c284c28053 0x10e40b990b0815b 0x24120a4c83f0fa2 0x41c6b880b307de)) (q (w 0x6b4019825d1252 0x117426185d9035e 0x338c2ed865f0a8a 0x2cd404d814911e2) (w 0x37740568201049a 0x16cc0ac86912516 0x4544c183c90052 0x214350878b053a)))) (q (q (q (w 0x8c1c28397073a 0x66464c84c28053 0x16f434782ed02be 0x1c004878b0a96) (w 0x6d62d689288293 0x6d449180b31215 0x6bc0d6803304ba 0x151422e84c30bb2)) (q (w 0x93404d90770cbe 0x1b6c6ee8489015a 0xf242cd868d0d22 0x1c0a489830052) (w 0x214350878b053a 0x8c1c28397073a 0x24a450d893e8053 0x176c3ac88f10fa2))) (q (q (w 0xf2412c8b350cc6 0xfbc4a9409b9306 0x199c2ed82011622 0x377404d85510cbe) (w 0x4542d981590d22 0x1e2c4c183c90e8e 0x248a04dc0850d42 0x5e44cc85a10b3e)) (q (w 0x4a3204dc7470136 0x24644808c39106e 0x7042d08998815b 0x2b4488832b0446) (w 0x16848c340ad8792 0xdf448485ef0ab2 0x43ac056893708be 0x57c97d8397073a))))) (q (q (q (q (w 0x26c2a585bd05da 0xe741cb83850052 0x214350878b0046 0x8e0038009022a) (w 0x25d2014cae719c5 0x31b449940238046 0x12242ac85a10292 0x26e48e800712c2)) (q (w 0x3f041f7820d1ae1 0x26c0ac847d128e 0xf2434686910db6 0xe1448e895d020e) (w 0x4541ce83970736 0x26e04280230d42 0x2a1c2d9832712c9 0x214011809b195a))) (q (q (w 0x176c75e89348137 0x16b41e48b3910f6 0x1894153896f12da 0x57486b85b32452) (w 0x256c724891f02c2 0x1e2c01187470136 0x3e040038009010a 0x3e040424023810a)) (q (w 0x253c2d0891a8137 0x2c4487583ef1672 0x53c83b840f0792 0x197c100800d0bb6) (w 0xe5c1ce878b1cba 0x2b602984890a96 0xfbc3e8816b1235 0x376c5c490eb11e2)))) (q (q (q (w 0x396420783c90d6a 0x16404a80d5049a 0xbcc23082010972 0x340a7863f097e) (w 0x454244854b015a 0xe5c1ce878b0ebe 0x48b43a380530736 0x1a4434680530db6)) (q (w 0x1a8404d80230e7e 0x109204ac385010a 0x27ec4a940ad8ebe 0x1e440838559127e) (w 0x38d4056c0ad1306 0x26642d9859b1252 0x25491b8cad0b66 0x214011809b12ea))) (q (q (w 0x178406f40239342 0x260c16983c91772 0xe341ee8d1f221a 0x166c05681070e8e) (w 0x3d3c4d689990e5e 0x26840118cad0b66 0x8c6448929010a 0x37a04ac9a1010a)) (q (w 0x41c1ee910505a6 0x2ee42f087470792 0x2efa056c75f084a 0x8dc2a292e51d82) (w 0x35439f866881ab 0x1d7c2128237015a 0x176c3a381790e5e 0x26642d0809b1772))))))) (q (q (q (q (q (q (w 0x8c04a83971306 0x26e4d080850f16 0x376c2ed86b515e9 0x1ebc41b88f119c6) (w 0xf243a3854b154a 0x3561068c80815b 0xf2408389ad12a6 0x164c74789830bf2)) (q (w 0x8c04d85b32406 0xe5c04286a11342 0x8c6448929012a 0x8e4ba80851342) (w 0xd0c7758c0b04d5 0x3bc4029847d094e 0x45a434892ff242e 0x25d41cd828d0e8a))) (q (q (w 0x272029c0850d42 0x26244bf8b8311e6 0x166c04acee1020e 0x2174247816d1252) (w 0x1b0c7a786410dda 0x1a843a280231c52 0x2744cc409b810a 0x179467188e5141a)) (q (w 0x260c4d680df8792 0x253c62b893a8293 0x470491c89ad1be2 0x166c04d814900fe) (w 0x3d3c4ba86ed0e8a 0x1a840118e290d86 0x16ac04a409b810a 0x26c1cb8355012b)))) (q (q (q (w 0x38a43618f4f12ea 0x26e04286a10046 0x25944a98607137d 0x7b41de8bc70402) (w 0x1fc9028929020e 0x260a03fc5e50dda 0x16ec4d6807f1db6 0x25d401187450b36)) (q (w 0x2147a780530d42 0x33c1dd40538136 0x1d9a03fc9750046 0x17944d68ce3141e) (w 0x164c1c885f907ba 0x362c48d41498792 0xf242f289ad1dc2 0x260c0a48159164a))) (q (q (w 0x56491d894c82bf 0x57c0a489ad0752 0x1fc348847d1306 0x14c1ce83970e7e) (w 0x38a43618f4f12ea 0x26c04286a10046 0x1fe0a68e0680a7 0x214029878d1305)) (q (w 0xe7403f80228137 0x26c76d899912ea 0x3b8404d407f8046 0x42d436941498046) (w 0x2ce423588e50216 0x5242f28b5f0eb2 0x214376866d0b46 0x48ec3a3807f0c02))))) (q (q (q (q (w 0x263c04d83c90046 0x5260ad8a6e80ff 0x52436180df0135 0x14c39c80231c52) (w 0x214350897500fe 0x24940a2894e81bf 0x33c91d81e7071e 0x37c176802708c6)) (q (w 0x1fc04d89750cda 0x38a438487390e76 0x14c04286a10046 0x29bc176815a8137) (w 0x1b0c384809b012a 0x1a8403f87391c52 0x1dfc3c689750046 0x1dfc4d6808500a6))) (q (q (w 0x31a2011c08500a6 0x3fcc0b840538f1e 0x277c4ee87cf1fba 0x204c40d85ed0bc2) (w 0x49c08389d91772 0x1fe2d083c90ab2 0x97c2f685e125e1 0x3fa46118c010f8e)) (q (w 0x41c09385a10ab2 0x15642ce81ba810b 0x33e017800c8137 0x475206fc5b300a5) (w 0xcdc15c41498bf6 0x169c7b7415f8512 0x5ae38f875882c3 0x5e62d281eb0045)))) (q (q (q (w 0xb5440685e300b5 0x298c41a83650872 0x209c4ef8aa50f9e 0x3dc11385a51042) (w 0x1d6202dc3c90206 0x49d44068ddb16e6 0xb542ff89e913ba 0x30a42c287c90f8e)) (q (w 0xe402081732502 0xf7c02d837b0fea 0x1cdc1e48ae507ca 0xd5c11385a5024e) (w 0xa74336810301ee 0x399202dc1790046 0x1f2455281ad8792 0x8c093805b1cde))) (q (q (w 0x24fa02dc1790b4a 0x10644a9417983ba 0x42473a898f062a 0x31a42cd85730046) (w 0x24fc2f285590f06 0x24a43c188c503ba 0x2f41db8a3c835f 0x3cfc53b834b1516)) (q (w 0x42463081151992 0x7742f2828f1286 0x6bc49680b522d2 0x38a48ae859b0dc2) (w 0x1e0c1d08c691e9e 0x8c39b86a706de 0x2f67a789aa816b 0x3fdc2b4801f0599)))))) (q (q (q (q (q (w 0x23ac4ee8a0d14e2 0x1b0c6ca401f91ca 0x23941368a0d0d1a 0x6be3a38ce315f6) (w 0x7a0dacb6920a1 0x167442785590bca 0x27200fc0e70c02 0x1bd437790291482)) (q (w 0x1d1c00f87550076 0x8c05a859d135a 0x267200fc9990bca 0x27600f80b51e9e) (w 0x2744d680e71331 0x7e011801f02da 0x7e00f86a715b9 0x276011835719e1))) (q (q (w 0x24944ce83a5246d 0x3409e8d84816b 0x9244ab8e6d22aa 0x1e044d989431916) (w 0xe947a885c1246e 0x27449486a70046 0x159c0d7409d8ab2 0x26b4056836703d3)) (q (w 0x248c1e4878b1e9e 0xd5c3538921125a 0x4c420f8c59b0046 0x4a5c2f789430492) (w 0x3b3c4c983c9035e 0x48dc3c089871366 0x167c0f883a51ea2 0xd5c05a809d0b36)))) (q (q (q (w 0x268400f86a70046 0x1e040d789ac813b 0x8c1ab86a70e8a 0x159c66f40b58792) (w 0x39b470b811522be 0xe941249133016a 0x26b4494855901ea 0x7c66468109127e)) (q (w 0x7c4146c3e91d01 0x26641e48023135a 0x1e047a8892883e3 0x2744d086a703e2) (w 0x459204ec01f1306 0x24fc11890bb1cda 0xe0459c80f512a6 0xd5c1d283c921de))) (q (q (w 0x260c2ce85590bca 0x27400f89990046 0x1fb47e6931683e3 0x42c5d88265131e) (w 0xa3e2f283c91672 0x19241f285ff1fd5 0xa3c41b8893249e 0x1ae435b86f70dea)) (q (w 0x351c3ae803b0e92 0xf242f2829d0eb2 0x4c5c7628fcc851f 0x263c2948c03215e) (w 0x23ac4ee8a710076 0x26b405e828f11ca 0x17941e48b391552 0x166c147c5590046))))) (q (q (q (q (w 0x260c04e81f10b86 0x45bc5a241f1803e 0x23c441087af06f6 0x1c842b287591e32) (w 0x179459c83570e36 0x7c60f88998854f 0x2aa2166c03d0f85 0x44d216ac5e50792)) (q (w 0x23c44728bcb13ba 0x3f3413d8b8c85cb 0x3cdc35c86b7101a 0x1e6409a82e51a8e) (w 0x1a7c45888b51096 0x2ce424780fd0216 0x2f41ab83c9051e 0x8c33682d5135a))) (q (q (w 0x19048d0803b053a 0x24942ac801f1242 0x7e04e81f10bca 0x17e408a925d0ecd) (w 0x2761f4858f0b2a 0x23c45e582cd166d 0xfa47818b0119c6 0x23d209ac3c90e62)) (q (w 0xbc0c282010792 0x77c15e831b04ba 0x3bc0a0800d010e 0x37643b6858f0b26) (w 0x1d140118357135a 0x1a9c24385bb074a 0x3c14344912c81df 0x13e445f41f198ea)))) (q (q (q (w 0x10c48908d950de6 0x27a441a88ff1bb6 0x2ccc41089df1796 0x7c4346826d16a2) (w 0x2d43a385ed0bc2 0x19b493387930792 0x1a9c3a283570852 0x8c1f487310ebe)) (q (w 0x9ee56b8592816b 0x24f410085f91cda 0xe043a38b0f1666 0x38a4346826d0792) (w 0x16ec35383a506ae 0xa3e01180ef07d2 0x23fc3d783c906c9 0x5042c985f90ece))) (q (q (w 0xae40ef825d001a 0x1b0c385809d0d12 0x2d43c5828f03bf 0x121c94580ef07d2) (w 0x24a41d285bb0e8a 0x7c353802306ae 0xd5c2cd81de851f 0x159c3ce41df87d2)) (q (w 0x9b41e48afb16a2 0x4a2c05a81df0d1a 0x1a9c1d28745090e 0x2d6011859b06ae) (w 0x1a9c9238e29124d 0x80464d41df803e 0x159c261891916fe 0x4a2c0d785450bde)))))))) (q (q (q (q (q (q (q (w 0x3eb4493878b00aa 0xd5c353836f03be 0x166c1e4802307d2 0x15600f828f016a) (w 0x27a41b3856719c5 0x365447f88f70f5e 0xf243a380550d86 0x156147802306ae)) (q (w 0x24b41e481e91d01 0x1a9c1f480b500aa 0x8c1478357003e 0x154077892880ab) (w 0x32ac4c14055803e 0x289400f89290b76 0x499a05ac29d00aa 0x2d45de80ef83e2))) (q (q (w 0x1545128a371c52 0x24a42dd928b053a 0x260a00fc01f0d4e 0x1a9c00f8add00aa) (w 0x1adc1e180f2803f 0x1d540e287590c1a 0x1cc43a383fb138a 0x15647f88f106ae)) (q (w 0x2d63118cfd24c1 0xd9c1b483c31dc9 0x4540948e8901ea 0x1ebc5a7837904ea) (w 0xfec02a81c51796 0x1cc41ab89ab12a6 0xe8c6558df90e8e 0x2d44d689650046)))) (q (q (q (w 0x7c56e89a10f1e 0x12ec09487a480ab 0xab4365837904c2 0x28c413a8bcb1002) (w 0x33ac96e88ff00d6 0x49fc1fd89c51222 0x25944d5898f12a6 0xd5c4d687310e8e)) (q (w 0x17e4311861b0a26 0x37e47358fc30d2a 0xdbc759878f1d46 0x26841d18cab0046) (w 0x17bc2f685e12172 0x24a400f80550bb6 0x16ec2d9892680ab 0x272c7f6405580aa))) (q (q (w 0x182421b40b58dc6 0x3dd44ee8a0d0e9e 0x214c4288bcb0f5e 0x1a4c23184a310b6) (w 0x1ac296830b09ee 0x254c8118ba3065e 0x2d44d687470316 0xef41eb8c67195e)) (q (w 0x33c449f87370cda 0x15642cf802306ae 0x3c5c84c93068253 0x295c753886510c6) (w 0x128c2bd89c283bf 0x208442988f706f2 0x408c035852d03be 0x1cdc3a3818b09ee))))) (q (q (q (q (w 0x167c1ab8d0b19e2 0x17cc2aa418b8ab2 0x3cbc2fc8a45198a 0x39cc6318b0912a6) (w 0xf7418d818b135a 0x24fc094844b08a2 0x263c2cf835719e2 0x9542ac86950d4a)) (q (w 0x266456e89650746 0x19b43768c8d1252 0x26843c780550046 0xe8c91b4055803e) (w 0x268402a89291356 0xfa41f286d680ab 0x26b41f489828317 0x18ac4a941e98046))) (q (q (w 0x1e044c183e70ef2 0x7a44d083dd0046 0x1d4c43541e980aa 0x22ec16186ba83e3) (w 0x134427c882b117e 0x1d5c75087630b92 0x6dc47888ff19c6 0xb367e8893e851f)) (q (w 0xf243988747051d 0xa3c05e89ac851f 0x2f6336802303d2 0x25844a38bcb140d) (w 0x3a8430d861f11fe 0x198c2a285f90986 0x2a2412491431eaa 0x26b40d785ef0bb6)))) (q (q (q (w 0x1a8491b878b1e9e 0xd5c1e480bd12d2 0x24a44d085c10046 0x9d478f40bd803e) (w 0x3a846ca8b510d96 0x23fc07289df154a 0x3e3441a883711e2 0x1cc41969289036e)) (q (w 0xf2474083570e8e 0x2f401182e592ca 0x4122176c01f03d2 0x1d2c5a7837901ca) (w 0x42ca18ac3570e32 0x1e9482488650ac6 0x2d3c1bc827501ca 0xf241b3836504c2))) (q (q (w 0x277c1ab8aa5185a 0x198c12482cc864f 0xc9c39b89990c46 0x98418a87590bb6) (w 0x27a4616836506ce 0x20d441b89df154a 0xd5c1e489652512 0x2f417689ad0f02)) (q (w 0x7c0f480230cda 0x260c49489a10b82 0xf440f2405580aa 0x8c1b78eb2817b) (w 0x7a636c89ac83cb 0xb36350802301ce 0x14a42d485e516ad 0x2a62176c9ab131e)))))) (q (q (q (q (q (w 0x28340694327828e 0x13142ad86b91122 0x3f9452c89ed0c92 0x5fc13d80f50bf2) (w 0x254c11d81471952 0x1d1c2f285a905da 0x1544d5898f0a52 0x32ac00f836f1d66)) (q (w 0x34e01183a30b76 0x33ca13dc1471951 0x11dc70a8463070e 0x244403582131e6a) (w 0x25942948b090896 0xb9c05a8c668427 0x91c474831b0426 0x16a44a98cf9127e))) (q (q (w 0x1d1434a89ab0372 0x32ac06989ad0f06 0x15400f83a30b76 0x8c1b78eb3131e) (w 0x2d602a85e5003e 0xb3402a40d39332 0xb364d5821381a6 0x4cc3248a3f19dd)) (q (w 0x1dda176c7370c06 0xbb44a984131c82 0x2644d6893f0f06 0x14a426d85e519f2) (w 0x8c3368213059a 0x2d41d18055003e 0x34e4c180d30b36 0x8ec2098cb10eed)))) (q (q (q (w 0xb3639b91408427 0x34e2e180d3131d 0x4a5c23181e71331 0x1a943a28783135a) (w 0x2d402a866d131e 0x254a1aac3a31956 0xbb44b281290426 0x1a5404c89ab0a52)) (q (w 0x39c4d687830e8a 0x8c2f285a91332 0x32ac05a8055003e 0x260c06983550746) (w 0x37044d640999252 0x34e1f4828e816b 0x8e49634129935a 0x26b42318b5e8427))) (q (q (w 0x170c0478f4f096e 0xbb6350809900aa 0xbb44c780e70169 0x24a402a80230d42) (w 0xcc26e85d4816b 0x73c67081c7037a 0x2045e480e10172 0x84c11c808d021e)) (q (w 0x139429483188067 0xcc49f8221079a 0x19044b289ab065a 0x7c05a859d0852) (w 0xce494809900aa 0x24fc2ac859d14a1 0x154011803300ae 0x168c94240338132))))) (q (q (q (q (w 0xf242ce831880af 0x7c4b28055091e 0x20ac19440b58132 0x177c2f485ff107e) (w 0x378c70a8be511a6 0x62a05cc5a32422 0x3cd406283c108ca 0x2e42f2805717be)) (q (w 0x263c5e885a300d6 0x3d3c4d5852f016a 0x26b4114832b0cda 0xcc4b2891120c2) (w 0x1540118099003e 0x15dc4158da68067 0x193c35b85ff0bf6 0xd5c39b92790ca6))) (q (q (w 0x298c61685e50792 0x175c41b883d154a 0x25948308f8080af 0x1540118099003e) (w 0xd5c1e48056816b 0xcac11480b51356 0x7c4b2851300aa 0x37a202bc0230132)) (q (w 0xb1416186b9241e 0x6dc6968a26816b 0x2e61ab87371796 0x3fac5a383e50335) (w 0x17e42ff85fb0d6e 0x15a43248d471e6e 0x2e443c889d11e2 0x2ce407e810b016a)))) (q (q (q (w 0x16742ac85e50792 0x15401182d5135a 0x7c4b285130132 0x18c46c340b58066) (w 0x15244c784c3233e 0x2d44d5853d0a9e 0x15401180571222 0x4cc93140338066)) (q (w 0xcc4a983e7042a 0x26402a80230e6e 0xfa40f440339332 0x1a8404c80550046) (w 0x26b41f482e480af 0x34c55089ac816b 0x16ec04c80230cda 0x31600f89690066))) (q (q (w 0x31405a8f2d0065 0x254c04c8023003e 0xc545da40339252 0x745ef8f370eb2) (w 0x277c1ab8b7f16fa 0x20dc4f48aa5106a 0x4bc2f283c90866 0xf241f38b7f01ca)) (q (w 0x498a05ac21506ae 0x20dc4f480b5160e 0x8c1f383c90866 0x15404c8033042a) (w 0xa3c4b240339356 0x264011801f0cda 0x3e0401980570dda 0x150c25c401f8066))))))) (q (q (q (q (q (q (w 0x9e78d80268067 0x12d202ac1271b95 0x257202bc4811972 0x93421e4099a1c2) (w 0x326c74184c2816b 0x384a062c24d016a 0x208c6ca40e58a8e 0x26042d9897e8317)) (q (w 0x6f67bf89148337 0x23f43aa8fb50ec5 0x35943a3873111de 0x73e4378a0d1572) (w 0x4c1a0f4c7690c99 0x1f3c0b8421394ae 0xefc5bf428f904e 0xdec4f08fe885ab))) (q (q (w 0xd5c40390491a1e 0xbb6121925685cb 0xc564cb807f1301 0x7c02d8ee112fd) (w 0x7c011866d062a 0x48243848db4862b 0x3aec14a43198d4a 0x8c1b7831718d2)) (q (w 0x482435286910622 0x1c2308056862f 0x1d1418c855680af 0x140c34882b10122) (w 0x15c14a92091b6a 0xc66352802306de 0x29bc2c7862f02b9 0x36c400484c3062a)))) (q (q (q (w 0x140c18b82950632 0x8c1b792091b6a 0x15c247801f02ca 0x123c18a40578d4a) (w 0x7ae77081ea862b 0x7c4d083198b4a 0xd564cc83298046 0x26b202bc05708fa)) (q (w 0x1e0c07743658eda 0xe8463486ed1c52 0x12f4352848f02da 0x4a8c31e437d80ae) (w 0x70c2c7808b1e9e 0xc54537847d1d3e 0x15c25f84bd1186 0xac474f41c386fa))) (q (q (w 0x15c18a83858d52 0x2cda0e1c1c306fa 0xca0c5c7470316 0xca44cb40338122) (w 0x2741b243158386 0x1d1436189810b1e 0x11f41c28d51062e 0x12f43528023062a)) (q (w 0xd5202bc1c300ae 0x7a02bc05703ca 0x8c1f483c9208a 0x27643c580ac813b) (w 0x7c011809d133a 0x27602b83c90d4a 0x26b47a7807f1339 0x7c011866d013a))))) (q (q (q (q (w 0x3d344d6409d891e 0x2b601183dd07d2 0x7c011866d00fd 0x3a044d641c3891e) (w 0x253c48680ad1d56 0x2a9441b8ec924b2 0x2740e1810713b2 0x7c01189830792)) (q (w 0x491c933409d80ae 0x1a4494592610562 0x13840138db11d66 0x8c1b7809d08fa) (w 0x266204ec0570d4a 0x2b632081fd05ea 0xef4782920b0899 0x15642d08bfb1df2))) (q (q (w 0x19a20e1c12706ae 0x79683b81990772 0x1cc405681c31331 0x1bb40cb801f135a) (w 0x11ec231848f02da 0x8c1b78ebb052a 0x15c04e878f00a6 0x41dc93b40ad8d4a)) (q (w 0x2fec4cc41c3849e 0x118c0cb801f07a6 0x8c1b78ebb052a 0x1a9402b809d00a6) (w 0x11ec05681c3127e 0x2740298ebb052a 0x1a94011836f00ae 0x8c0f589a080a7)))) (q (q (q (w 0x14c2de859b003e 0x14e02985b71332 0x143eb83b115d5 0x47c08c81230022) (w 0x5d40b78ad9034e 0x17ac40d87cf0fba 0x8c1ab8a2107a6 0x16ac00f821b01fe)) (q (w 0x3a3c4a94005803e 0x45408f89991342 0x206c3e780ff02e2 0x8c1ab80051442) (w 0x1fd45a74005803e 0x134c16383af00ce 0x6ac3dd87d50326 0x48c0b48d0f034e))) (q (q (w 0x277c1e980ff023e 0x288440d87dd1026 0x2f343fa401186ae 0xdec502803905fe) (w 0x157400b921b0022 0x15c438d87210ab6 0x14c33685ef19e2 0x2ae440989df01fe)) (q (w 0x8c1ab8a211036 0x263a002c005003e 0x14c057401180a6 0x3ba002c005003e) (w 0x1e340714039a516 0x46c469e4057846a 0x1154785409d8b56 0x2be066801e815b)))))) (q (q (q (q (q (w 0x1c6c2ae825f05c9 0x305414f83f107ee 0x41c08f820f1a4a 0x1c6c95f40cd8bca) (w 0x276461681bb0786 0x1f1c5528a5713be 0x41c1ab8fe90f92 0x26b41fc8b3281c7)) (q (w 0x1c842c985f90c6e 0x201a0b4c02306ae 0xf0c05e8169038a 0x8c1ab872103da) (w 0x26b20b4c5e5003e 0x5a42b583ad0372 0x45408c81231a1e 0x1794066895301c6))) (q (q (w 0x3c4c78965020e 0x14c2d580230cda 0x8944df4169803e 0x254c2fc80351222) (w 0x8c08a811f0b26 0x7c0838053131e 0x1eb45fb40358bca 0xd47f480e30f92)) (q (w 0x24fc4b281070bca 0x14c2d58023131e 0xe201ac169003e 0x31a46558e290f06) (w 0xd601a86a70742 0x3c9c2b880ad131d 0x295c1ab81070bca 0x23fc3b18dbf0bfa)))) (q (q (q (w 0x1cc42d588211796 0x4542cc40398e8e 0x1a44136803906f6 0x3bc2758a5b0a1a) (w 0x1cc4320835702ca 0x3a140af40398d86 0x7c01c8022815b 0x1a9c4d6803500a6)) (q (w 0xcdc05640358742 0x38a201cc2cb0512 0x254a01ac6a7006a 0x1e341a6893f1746) (w 0x26b40f983a1006a 0x254a01ac023003e 0x26f450940ad80ae 0x20cc2b840ef9fea))) (q (q (w 0x57e08387ad04c2 0x2ccc52b8605260d 0x41248eb83f91042 0x38c08c812305ca) (w 0xf441e1896502be 0x4408385e503da 0x26b43988747006a 0x14c2d5802306ae)) (q (w 0x6e44a94035803e 0xd5c0af80cd02d3 0x14c4c7801f0046 0x47c04e415f8bca) (w 0x432429489530402 0x3d3c63389ab0372 0x259435383a10072 0x263c49f810702be))))) (q (q (q (q (w 0x7c02985ab0046 0x432201ac0350f06 0x2ba0afc7830742 0x325201ac005006a) (w 0x254c31292572506 0x26b2057c115023e 0x399c4a986231d22 0x313c26185f324ae)) (q (w 0x2bc7f487c713be 0x1e3c64d801f0046 0x24fc4b2824f0b66 0x2682057c0111342) (w 0x198a057c0af01be 0x6bc93185db0402 0x1cc41ab83c907d2 0x8045f691ca81bf))) (q (q (w 0x25f483b85ad0cc6 0x313c2c9811501be 0x18940f1895281bf 0x1a843c580df0bf2) (w 0x16cc029801f0046 0x3a044d540df927e 0x260c1f483c9020e 0x2bc00f802301be)) (q (w 0x260c1e48fae81bf 0x1de433183dd0402 0x1e04311843b20ee 0x8c1ab80df135a) (w 0x2bc49f85b3003e 0x37e1e4828c815f 0x1401a80af1341 0x16c00f40059332)))) (q (q (q (w 0x399201ac965000a 0x41c02dc16f17d2 0x8c00f8005024e 0x64e6458952815f) (w 0x1e3c3e28ed1135a 0xf4c4c1893f0742 0x268405783bd0792 0x169c011803512ca)) (q (w 0x2be00f80050022 0x158407581d90321 0x308c1308f2511ae 0x201c40592190fb2) (w 0x9bc7eb89dd0b4e 0x49c39b89df06f6 0xf0c4eb40eb86ae 0x2884075cc2d01d6))) (q (q (w 0x5cc3e487c7154a 0x442d380af00da 0x7c002812706ae 0x2a9407540af8046) (w 0x3ae1ab87c90f8e 0x5ce07f90bf1441 0x1b40b980eb1fd1 0x8c1ab81270b4e)) (q (w 0xd4075c005003e 0x1e3c6338ed0806b 0xe635383a10072 0x47bc0c586f31641) (w 0x1d1c09383c91f1a 0xe41c0893e82e7 0x322c4a981731306 0x1400f802306ae))))))))) (q (q (q (q (q (q (q (q (w 0xf240af89828073 0x452440d89d9077a 0x268401c89ad020e 0x8c093873712ca) (w 0x142d380eb0402 0xe601a80af003e 0x2d43318f551401 0x4601c8010815f)) (q (w 0xe61e8911b0ead 0xfcc1fc83d10505 0x206c7eb837b13b2 0x5c402f9149104e) (w 0x1cdc1ab866d02c2 0x142d38023024e 0x26b400f8107003e 0x42bc30781de816b))) (q (q (w 0x1f1c4ee85591f92 0x1cdc33680b50f92 0x7c2d38023024e 0x2d600289ad0e8e) (w 0x2d40b6807f12f9 0x14c00f80230cda 0x3d3c05ac011000a 0x261c1d087c481d7)) (q (w 0x25a440d89d90792 0x4b5408380852292 0x169c01a80eb134a 0x49c39b857306ae) (w 0x44011801f000a 0x3d3c4c94005816a 0x14c00880b5000a 0x1fc339837a800b)))) (q (q (q (w 0x27645fd881313be 0x49c39b83570792 0x17e41008d808023 0x370c83b865f0cd2) (w 0x25f449b85bd0a96 0x16842ac8cf10022 0x5b439b8127020e 0x7e3c083570dda)) (q (w 0x24048834f0161 0x57412c8423017e 0x3adc669907703c2 0x370c87986df0ef2) (w 0x152c72f865f0eea 0x25fc4be819b0c46 0x5b43c08f510c82 0x3c1a004c39b0dda))) (q (q (w 0x7842b78f3d08a6 0x96c3ad84230e42 0x17dc18d8e590d6a 0x176c87983dd085e) (w 0x197c3bc87750402 0xf241cd80051cba 0x8e2de854b0f02 0x266c4a787351b9d)) (q (w 0x8a01ac6230c56 0x152c6e1865f20ee 0x1cf2011c7810b7a 0xd4011898b0b66) (w 0x277c55c883711e2 0x204c40d8aa50f5e 0x1400483c913b2 0x7c1ab86ed02da))))) (q (q (q (q (w 0x24a41cd8975020e 0x1e0426c87811ea2 0x266400889288013 0x1e047a88009254a) (w 0x34c493b401f931e 0x16c40d82011572 0x49da011c10713b2 0xd62de8781032a)) (q (w 0x30541fb861122c5 0x8048e58fb913c6 0x8c1e883c3006a 0x41c2ac8cf1126e) (w 0x7c4908efb0b42 0x141ab89991142 0x4a948b58f51053a 0x1e0489d839b0012))) (q (q (w 0x44ec1cd8975131e 0x4944004c781131e 0x163c884921c803f 0x16cc029c6230047) (w 0x1400f898b0163 0x2600486b10f02 0x1dd425e850318e5 0x21ca00fd3271b76)) (q (w 0x3ae3a380b587a6 0x4964489415d935a 0x57e04980911256 0x1564511825714c1) (w 0x31c4283856f091a 0x57c25c84b708a6 0x196432d85ef0212 0x25dc680839b1e22)))) (q (q (q (w 0x29c44d69053130a 0x23ac41f87af141a 0xa740ae88f111ca 0x263c2de916b0d62) (w 0x57e00280090bf2 0x187c0068deb004d 0x255c0a7815502b2 0x28441ee83ef185e)) (q (w 0x261c4d9872d1e22 0x140af89af12f2 0x45ac35885f90012 0x9e49f898f0b7a) (w 0x40d41f48a111281 0x45ac4c18731000a 0x26b4013898f0bf2 0x6941b3415f8012))) (q (q (w 0xf341ab80fb19c6 0x23fc47b87af13d2 0x261c4d989431d42 0x263c8b5802702be) (w 0x31e2013c5f90012 0x41c2d08fc9024a 0x18944cc40fb8e3a 0x3ec1b3415f92a6)) (q (w 0x2c9c763815f020e 0x23dc47c883f0f5e 0x26a207dc5f911fe 0x17e400280fb167a) (w 0x244d687471356 0x24c988929881f7 0x44ec32c865b1252 0x1ac42de80fb22f2)))))) (q (q (q (q (q (w 0x3ee1e48027131e 0x5864b7908d12f9 0x5840b9d16b1305 0x24ba013c02701f6) (w 0x3ee4ec83671dea 0x1bf438084c71595 0x3ee1ab80fa82c3 0x444ac8625133d)) (q (w 0x3ec52783571b9e 0x1400489b10e6a 0x3ee00489ac8023 0x5cc07d90351351) (w 0x263c01389ab000a 0x12f42838db4804f 0x369402441918a96 0x19a417990f3095e))) (q (q (w 0x1b0472c40498a96 0xbac567830b0596 0x23620cac54b1b6a 0x65e3a38b8907d2) (w 0x65c4bd8011125d 0x247888e490792 0x16f454380490402 0x1401386ad0f16)) (q (w 0x41c76a8e908023 0x25b44c489212396 0x189412c81a10022 0x43e4783803300b2) (w 0x396413586b509be 0xc2c18882cb059e 0x8047888e49159e 0x6546d48a870092)))) (q (q (q (w 0x243c586ed02da 0x152c2de86ad000a 0xad47744011804e 0xce2a5871515a2) (w 0x1bac18580111c75 0x1ab400281910066 0x152c54385bd0f16 0x464c78009004e)) (q (w 0x197c33382490bed 0x236a013c4c1097a 0x24fc124803398a2 0x254c28e899919ae) (w 0xe942de89752002 0x263c00890350126 0x4c447a28c428093 0x16f435882490323))) (q (q (w 0x45f20cbc3a50126 0x2cdc018897704ae 0x3f7c7b881150226 0x1ac40028c431de6) (w 0x3362018c093074a 0x8f448989550662 0x2f2c018820104a6 0x17bc67188f1107e)) (q (w 0x1241e481971282 0x263c2de80051252 0xc40b9898e8063 0x261c72489208063) (w 0x97428e92908093 0x23ac3d78a71156a 0x114c671899d11e2 0x12e41e685ef19ae))))) (q (q (q (q (w 0x8f432e894312ae 0x16f435880050492 0xe9472488c50126 0x3bb406791068227) (w 0x310c358800504ae 0x33e1d280931fbe 0x2f2c56f8a0712f1 0x21844a188ff18a2)) (q (w 0x267477983a519ae 0x263c2de8113019e 0x441a067ce490022 0x5148aa8157005e) (w 0x310c77980cf12ae 0xe9472480930226 0x16f43588011000a 0xf2458840cf931e))) (q (q (w 0x45e432f83e90bb6 0x39748ac854b0402 0x124067892d0f16 0x16f48b580110062) (w 0xc600489ad131e 0x152c0ca90f30cbd 0x1ac4002878b22b2 0x29f44fa40498b7a)) (q (w 0x130a067c3ef1d8e 0x8dc0cc8a390a66 0x30e4671893f0bb6 0x4bda089c3c913d2) (w 0x56424684dd00f2 0xa2c25c84b70cc2 0x15340488241071a 0x49643b1891107ba)))) (q (q (q (w 0x254c089883711ee 0x1b144ba839b019e 0x26a44d5872d206a 0x16f435880050092) (w 0x4400483c90e8e 0x2601880fb131e 0x17bc1e98aed1441 0x2f2c47f89f48023)) (q (w 0x5ca024ce9107f6 0x498a004c98f0012 0x110451d407987d2 0x2774506867081f7) (w 0x8045a941138e5a 0x5341c68ef307ba 0x1564974884e82e7 0x65e3a385e50b56))) (q (q (w 0xf744a988171221 0x27d474d8a130eb2 0x2ae4506889311de 0x6963a3886f14ae) (w 0xef449f850b0aad 0x131417b802f0056 0x441c25c82a70022 0x3c0458b471a0a)) (q (w 0x544902800d12ea 0x3ab44a98479022a 0x181c1ee858f0b26 0x414c4fa903d0bf2) (w 0x26643a385ab1bc2 0x268400289a9032e 0x1ac41d0816d0012 0xae229855b0e52))))))) (q (q (q (q (q (q (w 0x100465f80250119 0x24fc4a98d191222 0x298c5788e9b1426 0xac47b88fd13d2) (w 0x43b40d281bb0ae2 0x16ac2f281971332 0x140b289a11352 0xe84358816d0012)) (q (w 0x3d6c07840259306 0x3c5449f92910402 0x254c3038c5702e6 0x1d1c04986b11456) (w 0x26a439683a10bca 0x3d48a7402b800a 0x26642ac8601109e 0x1cb42f280930056))) (q (q (w 0xae00289a90d8a 0x2bc449f82470321 0x181c82988f713d2 0x16744cc8a2b12a6) (w 0x24a44d480930056 0x5b41d086b1000a 0x244d080251306 0x16742f28568804b)) (q (w 0x9dc8c4402b8ab2 0x143598744811b 0x5461ef932081e3 0x32220b9c70701e1) (w 0x5147174191822a 0x1405841a58466 0x189464b921c8163 0x187499341af800a)))) (q (q (q (w 0xf7446e41c3800a 0x414a0ecc3d30212 0x26f454e41df8f4e 0x1e843f782da83c3) (w 0x7f63c18e5083d7 0x3ec2129c7831611 0x28ac0a38081011e 0x194a12dc0051c1e)) (q (w 0x3844983426ba362 0x1c846de426f8e4a 0x146c2ff86488507 0xa2e0a38e7c8513) (w 0x20c2146c479064d 0x186214ac9c31e16 0x188494742a79d3a 0xad631b8d8e8563))) (q (q (w 0x2dba167c5d10a1d 0xbec62242eb8bbe 0x3bdc21c872906b2 0x20f41b391c70bbe) (w 0x1f3c55287a913ba 0x89c1e487c90f8e 0xf2459c42f58b4a 0xbd42f487a885ef)) (q (w 0x18b46eb42f58f92 0x44f41b3430b8982 0x10cc21c82fb238e 0xc5652b8c028623) (w 0x4c0a18bc77f0db9 0x350437f4327883e 0x4cc94343298d9a 0x21e44788bae86ab))))) (q (q (q (q (w 0xd943ef81aa86cb 0x1ca45f5437d8bde 0xe1600b80150ada 0xc4a185c5b50615) (w 0xd5c73d41ef83de 0xe1e7b88e168627 0x185a1c8d1230369 0x1d1c3b189c309f2)) (q (w 0x113c855817a8753 0xeb666d923e82f7 0xdb21d7ce610c2d 0x53c00643b184be) (w 0x176c6ff9052876f 0x14fc33386690bf2 0x40e21dcc7470b7a 0xeee1ab837b23ae))) (q (q (w 0xf062b587250cf9 0xdea1e6c3f31da5 0x40c8c7428f851e 0x2d3c1f983ba87af) (w 0x2baa1ddc26104be 0xacc14c43e58e8e 0xace0c1838f190a 0x260c1f8c89b1a25)) (q (w 0x1016083893f07a6 0x26744ab812101a1 0x16f4002801e81a3 0x46044b0401f8f02) (w 0x3442028099128e 0x8644c14099820e 0x17bc49f40d1927e 0x188c0688099080b)))) (q (q (q (w 0x2400f85f90c56 0xaaa00fc929091e 0x2cc3f883672012 0x2a9459d869900ce) (w 0x20dc41c89a91222 0x26ac08383c91a26 0x9344c189651526 0x2400f80350402)) (q (w 0x7e494848f000a 0x2662d085591b99 0x397c78d84e1264d 0x10d2059c6230cce) (w 0xdea068c3ef0662 0x1c6482f43319fc2 0x106670e8890881f 0x10962f58dfb15e1))) (q (q (w 0xa4e55289e90525 0x261a217c7471fcd 0x8dc7c2443582da 0x10ee2cf87e0886f) (w 0xc7c5e7905d2181 0x31fc13b88a7064a 0x183c36287472036 0x295c8fe443d8c12)) (q (w 0x7545a74441954a 0x62482492bf03ab 0x6ac0d382e30036 0xc4c40d87dd0212) (w 0xde200dc55d0e36 0xdea0c4c1cb039a 0x1eea097c275025e 0x4bc17180a3176e)))))) (q (q (q (q (q (w 0x115410281890352 0x1d6c2b8801b08ae 0x33c438d87210aba 0x17bc08484411042) (w 0x206c55c87dd06ae 0x6e18987af11e2 0x28e1ab81d506f5 0x1aea097c25f211d)) (q (w 0xf243ac8ddb09a2 0x6a613b8f028313 0x11220e5c0051335 0x103a0e6c787067a) (w 0x7564128bcf1156 0x8161f48b510d8a 0xf2409a802906cd 0x2eca014c5e506ae))) (q (q (w 0x1ab451b413582a2 0x546214829d0f1a 0x3b62171c3c91869 0x7547f1433d8d8a) (w 0x45466041d584ee 0x1a644728fbd1c3a 0x7fa1bcc6c504ee 0x5141c4830f009a)) (q (w 0x1c9c3648888809b 0xdb41b3825f04c2 0x110e18f910e861f 0x156610805512e1) (w 0x3c4a22ec12700b5 0x4222230c6010d8a 0x1ebc13c847784e6 0x1d6445388f10d02)))) (q (q (q (w 0xf4c36287470f52 0x40c489c911488f7 0x2b0c57b857c88fb 0x17fc363846f13ba) (w 0x27743008a748903 0x1e1473c4487941a 0x129e0a283ac8913 0x2da2257c6071a6d)) (q (w 0x1d1c3d78f9711e2 0x12e676b84a2896b 0x2f6a25ec5a70fc1 0x41c03444bf8aa2) (w 0x131e294926c80d3 0x122a268c5170df5 0x134e2d98c5d24e6 0x135e22a851f0939))) (q (q (w 0x1cb46a082f9081d 0x136668a8e5a881f 0x130600284c109a5 0x4b12269cec5260d) (w 0x136e36287211e86 0x17c42618da513b5 0x2b9c05a44dd8be6 0x15bc39487211fa2)) (q (w 0x4692270cc471572 0xeec5ea44e58c52 0x13a6552831289cf 0x277c506917f169d) (w 0x344a278c3f90e62 0x248449684f98792 0x140e3a4925e8a03 0x9841878ba71f4d))))) (q (q (q (q (w 0x1c74393835906b6 0xc3e34d836706da 0x142608c81230f29 0x3621bac375130d) (w 0x1ebc3f5421f843e 0x194c04e889d0a12 0x3b14563409d820e 0x15f4232909f17ba)) (q (w 0x17b4098812b164e 0x337c47b88f90bc2 0xf2443086130fb6 0x218a095c59f0ab2) (w 0x140c5ee91251146 0x27a482e8ea719c6 0xd5c2ac83c90e8e 0x127a284c0fd0216))) (q (q (w 0x3f4c1168523018e 0x18242bd87e317ba 0x2cdc8578a7b20c6 0x21f447b84330862) (w 0x142441b882110a6 0x15641e4810b01fa 0x39c09587471132 0x484a063c59f231a)) (q (w 0x22dc2b68ddb05b2 0x1efc55c883711e2 0x17b440d8aa50f5e 0xbdc7328e810bc2) (w 0xf243a3918d018e 0x36da063c59f0ab2 0x1f2c91842838506 0x10b441b883914ae)))) (q (q (q (w 0x3854292851b0506 0x19e46bd87cc85b3 0x1b45f88a1902ea 0x10b6113832d0d32) (w 0x2052218ca8f0ec5 0x4242704509820e 0x142e11c91b289c3 0x33d2160c2c112c9)) (q (w 0x3e4448789650bf2 0x60c4c6807500f6 0x6f2286c14b1dda 0x32a48ca41bd97ea) (w 0x14466c68d268a1f 0x241a291c2512065 0x14ce4b989492616 0x14ee489930b12a9))) (q (q (w 0xdfe34c827706fd 0x44229fc783134d 0x1ec4b241118476 0x150e00289a880f7) (w 0xe8c75185c102e5 0x76449f41738f06 0x3e1c01a877712a6 0x25d44d082550962)) (q (w 0xe8c37680f101b6 0x23144c641d98f06 0x59451681d90062 0x2e2a0ecc0ed0f06) (w 0x461422544b18f06 0x2ce443c83bd1796 0x140c68245478ad6 0x23c401589b70eba)))))))) (q (q (q (q (w 0x16742ac8879110a 0x45474b45498bca 0xd5c13b837b2356 0x25d42a6c0f512ca) (w 0x3b439985491796 0x314c15445498216 0x25d413b88a30a9a 0x42c2a4836306c2)) (q (w 0x1a64399816501fa 0x170c06d854312ca 0x167407684b1131e 0x151a154c55903b2) (w 0x25d41668cf914fe 0xaa42b5886f13ba 0x25944c785c301b6 0x7642ce85e50962))) (q (q (w 0x150c3c185590746 0x2f74831844483b3 0x17ec5198115210e 0xba47e942a98bfe) (w 0x3f471183dd1a42 0x17fc22a84570552 0x3fc42fc86030bf6 0x156434b852918aa)) (q (w 0x7642cf85430ebe 0x104c4a942a98bca 0x277470f8cf6859b 0x15640848b5d10de) (w 0xba60ec859f0a86 0xd863c1839f1355 0x9dc0bd8115250d 0x3d41b089650d36)))) (q (q (q (w 0x21f44008a570136 0x388c2fc89b5110a 0xe8c16682e914fe 0x167c2a187830ab2) (w 0x5ee1ab82a903b2 0xd861ab928712c9 0x4cc519810902f2 0x167c2a1878302f6)) (q (w 0x5e20bdc5e503b2 0x48e449f41798f06 0x11121cfc9751356 0x277467b85f9255e) (w 0xe7c0848b5d10de 0x150c2ac82a902f6 0xba20bdc1d90b3e 0x4abc4ba8133059a))) (w 0x21bc4ee8cf70bf2 0x4242f78b5d1466 0x7642cf85430ab2 0x553)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,231),(4,15100878920),(8,67073564975129),(9,279803768576577343021398532101),(13,26599061526402820401782813),(15,9408920465210988822680),(17,77380661330763833635692744),(18,7969898756284883730496),(19,77379554490087314971811993),(20,4685909891169443569688),(21,186923486994500),(22,515042602433362833698198765704),(24,123706400112664),(25,534850852282945979700842012808),(26,1148541613527793821),(28,1711537191379157037),(29,11342250071),(34,855785096552194183),(35,77380144799410672321093833),(36,4685981958108659048473),(38,4665503911648092564115035444732057),(39,126457260597391),(41,77380661330765482903134408),(42,963870386418819095),(43,1085473625417703581),(45,26598581888526260359053332),(52,10330573038181094203409),(60,4686004455216074981398),(61,84121834545192),(63,3763527643791110889497),(66,3542166715455680880665),(70,89464680079549716725309476),(74,9371909865325208543257),(76,186922815430681),(77,186923486994452),(78,1967621539120760299387072071016452),(79,5760432131980570209328342092644369),(80,572010484896292896),(81,11437512780695071875099),(82,572019281593294873),(83,7121222419309793493125),(86,1085473625417687070),(87,633902377437140877203553362065),(88,1153061707440644296),(89,77380661308242536896733344),(90,25502367773),(92,8782498779595267375485733002428420),(94,2250750497514676436996),(96,4353823448651587067924),(98,77379554481080116186423441),(99,314472436500227488721580515352),(101,77077876451004021852266653),(102,240186966682867650455442497540),(103,38387564200831634429435929),(104,2576158207668656178352271963447313),(105,4685977453959947149353),(106,38386863053417296901120020),(107,50582434357273),(108,436897547735531549),(109,9408812361226537730201),(111,572019279445549076),(113,240186966682867650455039819780),(114,68010268698602297154052241),(115,572010484829069367),(116,12544200349668402716691),(117,25502408733),(118,106113140654152),(119,279803768724218845756121055249),(120,9445813948410538426536),(121,63473212966842433612407620886088597548),(124,222652782518278),(125,58336611337118160574406711),(128,38387490413865236269842476),(136,65289410719603500497707143),(137,1022576859718777049466551328850),(139,1787946096174227460),(148,9371450448682173259817),(149,4686004467311911116831),(151,10920963441173062819848),(154,19647369106213182938324996),(155,155996766666115920032627212292),(164,103367511445551387431854102),(168,1085486270405484697),(171,534850852282842396359388225668),(173,118209782145156),(174,25503449117),(175,123710024106014),(176,61146779985817827149733313980473409580),(177,13614165527149926465544),(180,140202162528286),(181,208913853808700),(182,12952928328),(185,77077322936091819411570841),(188,1148524019194208284),(189,1148524018120007767),(190,569517707998534876020811677844),(195,1035932929870848134),(196,14021164873361348108332),(197,572017630178107414),(200,1085491217536589847),(201,711638566019194935),(202,5192925804921125558693377942847689),(203,4685981958111478079513),(204,123709756268701),(205,977386678698819648),(206,4503234731599910820776388678795406),(207,140202833535006),(209,257519336712206529777726160904),(210,55617339926762582415908997),(212,4685936918814521745449),(214,169329153204244),(215,633898146196754211055860973727),(218,940871306263837854014535991342),(219,130870573697653068282650665),(220,140202162528415),(221,1531277205526167572),(222,1080973871396167761),(223,314466089824209504998638477332),(224,217897094172621145327458762772),(225,1153061708447359195),(226,549489735429890089),(229,14362132566),(230,77077913200375332196516015),(231,844313494356861719158444376119),(233,84628312650749450949697556),(234,38387453524891682654838825),(235,3800421132488285610013),(236,1148524018119925832),(237,4686022493254755541017),(238,9445881489758484668569),(239,314470925933356883129806815312),(240,84931208228988104170799129),(241,572008833413799961),(242,633893310161389315516850757789),(243,572013234279342150),(244,314470019017617731374748778528),(245,93089317432332284701229060),(246,53332220018713),(247,927846536733384838),(248,279802559650757739388682444817),(249,572010482681241625),(251,4132561604457372418052),(252,1148538315999994006),(253,2854823456165908935907174277726882155181187232),(254,9408839382824368988317),(258,38387564205356125113475110),(265,126033911292094307081814022),(267,4564037395173951330082412814475289),(271,436897547735506961),(297,9408708775686396182673),(299,7933005276387560652953),(301,65289927228437564365152401),(308,4685896383670572490774),(309,240188176162202172338383011860),(311,487340844014208877417160907958922493722630),(317,65289927187891973579284613),(321,2576158206762072624727727477620756),(322,49183545467196757096742478844696510468),(324,106389641527147773028917327),(325,65289927228437564365152404),(326,7969961827575354613913),(327,2393542227302386202213211216969736),(328,4353827953900481929241),(329,1878060422603964436),(330,63473212956931659042176572915288735774),(335,436868957211926550),(338,10920688689159931740168),(339,940940215515117193347193077790),(340,1148524018119925789),(343,105563585773629),(344,8892344074404938571983),(345,4726370955357693968969663755002006),(346,1153061706769203359),(347,4665409825786960047547858786779270),(352,8560118009300698333224),(356,31133160660864922755940356),(359,6936839127301005099447128328183817),(362,2398355985198087405588),(364,11601985144106664062824114001697191345740572729364),(365,11364509430735530303492),(368,111225344837124888237309997),(369,4353724369459785023520),(370,19607593697346244681694551034478870532),(373,35666890756857810748227616),(374,77379554463065167250333855),(375,5192925804921125558684031422693550),(377,9445746396066469249184),(378,695753435497298990399945383956),(379,50583440990228),(384,1387168612640727060),(387,19345137664825822487609374),(389,77077507516136843392909465),(391,7261865243327452568210673274003476),(392,6491133671436443305626423227842580),(393,169328817659933),(394,1878054376431001673),(395,1148550410023714975),(396,53332152868889),(398,11806488200064071442464),(400,67102725648525156399825031),(403,1153061707037728927),(404,7748791630851748451635522590867503),(408,2393581841383643379426801429430280),(414,911162256478245238451875618857),(415,819738701575233590),(420,1481734860845907988),(425,68625127698887795788671582521348784215),(426,255042247670882120309248696351),(431,1396163716931960851),(432,50778684849458210369101846),(434,1945605622465003540),(440,3246996289529747636244),(441,169329153237017),(442,1080969473886650465),(444,63308337353270184876523066916518420521),(446,3246897190544655679500),(447,38387564200843728721879071),(448,5905989661),(449,77380661294731738014490807),(450,102770058257923397380022277),(451,7969822190145362927751),(456,4259959623264132820716617501960124643932749900),(458,65289927228437014676447367),(468,7748194941031770447402637820674078),(469,14093884494344268259387),(470,633883637795502617563149607062),(471,6896256978444345967311715857317908),(472,1387141673599180820),(473,126035017979635242799349786),(475,824246153117745284),(476,5192853993517370616667344330350652),(477,767561212105387856831252307993),(480,59489849122827325449165343868127068180),(485,14093884494344268472367),(486,767561210076246008723134365702),(490,9445602261633785389213),(491,1387136175772475397),(492,12886450351),(493,12685009052),(496,9408852908468805558429),(498,572010482345680921),(504,34155548897789800622587924),(512,972895730502197383),(513,186923486994457),(514,1278045),(515,187473980825620),(516,106115691372716),(519,945894393560854487196821233711),(523,1148519072331456665),(524,106692389562949135944310825),(528,67102135271650004401569934),(529,864796144030818462),(530,4685909895568496525341),(531,38387564223371075929227312),(533,11363748327897606397972),(534,2292167330180429627652908660236308),(535,7748194941032028638756079623569439),(536,2576168112700828914875934930763838),(538,131948912115776),(539,77380144799411770892738717),(541,4685981958111276752969),(542,172882219850902844821690527766913734860841),(543,140200014766233),(544,1878051628054446100),(545,111225344837137533896089641),(558,26599578035236883665199124),(559,101717107015704),(560,2576158207668988363878382755831840),(571,762602196253443283911400652806),(573,21103888037224655129707534178891046932),(574,123622995628641709178748953),(575,972895730502393991),(576,8376927354313403025639790586028111),(577,68008866462291280396337284),(578,8191327264457945768071),(579,124826276843654475745517590),(580,1148550411231813822),(587,62569327548896197049720968),(592,3468384250457722642463),(595,5192774760820757443077321715327129),(596,8597218685024631701641),(597,631421962705992793348948361373),(598,65288783485255803557019793),(599,14093884494344469569567),(600,1148524019194208328),(602,93394205547192062843559996),(604,97020134343202075430141960),(605,224306412503116),(606,38387564200847579160322073),(607,77380144799411771899371665),(608,123709756727496),(611,12987016787982040105033),(613,208915397189701),(616,111225344864161882050256969),(617,119998431797101617549484038),(618,8560262140434176327816),(619,99135754568064471447183430),(620,84931208287541496396652561),(621,7748766898952993365385630368718931),(622,77077323030680058520477853),(624,414368553475997725),(626,77379554481075164693127313),(627,767615916331050546601486762009),(628,229252201373725),(630,886468435123296014099766976591),(632,1860056473280110639),(635,314470925970209835031416348720),(636,1441214007527940128),(637,101167351906367),(638,128452427041132916653998094),(640,96722920871100408651841560),(641,25502113852),(644,3246897200440461697046),(645,67103020796429785594249361),(646,20463431695787493203625392201401368922954840997984),(647,534845713794706708675372925065),(648,93997819861729392307134505),(654,999917878961954969),(657,65289115531148881464270983),(659,2576168112700828905866535981408297),(665,7139962832634942451765981850828854),(667,255042247670882127455470166036),(669,7139977680661342310189806297776216),(671,1157548262489571424),(673,102),(700,8437754773363609420150276335484969),(703,12617996333166656798742),(715,8191327264457543114887),(742,812122821504678280811744927751),(744,12618036865012607426579),(747,11806353092076122742801),(779,29017724957496355706208286),(833,9408875429215654576311),(868,886400735609443500039457857577),(873,68623971425745345577512485867504189444),(883,7748415323678461416582051009650798),(899,1148550411768570033),(917,1153061707239055519),(947,1720444884026638398),(949,549498534073352221),(952,77682892722613245707739286),(958,631421964071222995437049077910),(968,8892344059559383851165),(970,213856219611140),(972,216055242866692),(975,213858904293420),(976,222652312633348),(977,3318039),(978,224851335888900),(980,229254348898324),(981,208923115077724),(983,3547445),(984,2393579375478051402244477753171975),(987,3318025),(988,14315015698960621871108),(991,213861052039244),(999,3514649),(1000,3547417),(1001,3219739),(1004,3318043),(1005,4685887373721062572063),(1006,3514653),(1007,3547421),(1008,38387564200847579227545673),(1011,3318049),(1012,3350817),(1014,3252517),(1016,1387144422378250260),(1017,3252519),(1022,3481897),(1023,14906410433264648462368),(1024,3547433),(1025,38084705520614419095715870),(1026,216057927548972),(1027,217707194990636),(1028,220458121805900),(1029,222105241501740),(1030,224854020571180),(1034,26598581866008262222200852),(1039,549498532194041876),(1044,3137845),(1045,222657145061452),(1055,3547457),(1056,1787970838340345860),(1058,3252551),(1062,3318087),(1063,4685981954812339216404),(1066,2576145825245727450618361171550216),(1067,3481929),(1068,19608405122490663825724948915696222233),(1070,77379812753510446111588504),(1071,229254483370010),(1074,27381252195),(1075,77077913344504814795743385),(1076,1069617070533957817343450193926),(1080,140200551833772),(1083,104465886863513),(1087,414379548256534548),(1089,3137895),(1093,103366958002694580072947734),(1095,93089501926805066465050630),(1098,99136086609449551411879961),(1100,67076048363549),(1103,35737349390365),(1104,126456051982423),(1105,31133086873891925379137543),(1106,2941225),(1108,3449191),(1109,3481959),(1113,38386863157014934019563545),(1119,33854018585810625662386222),(1122,140750978621593),(1126,3481969),(1127,1013398437045190677),(1130,15237560108916392214578),(1133,65288783485255803556921476),(1135,9445746396616224137249),(1136,3210026235790281138196),(1137,38386863157014933818236950),(1139,14056927951404959334448),(1140,77380661164109754017226905),(1199,1080990367829262441),(1242,103366958043230825345597513),(1243,103366958043227526810714191),(1245,15975348768584749072392),(1248,436900843049132054),(1249,1720444884563509310),(1251,12618104422856315822102),(1252,14021056782020878377033),(1253,140200686117036),(1255,77378373727311666556936337),(1256,2576083923407838528698169916964895),(1257,31133418915280303409061913),(1258,77077212197062438848536726),(1260,169328817659929),(1262,3383639),(1263,3383607),(1265,292180447927025247431390576660),(1266,35666558584841949149339670),(1268,3416445),(1271,32644576221334235783626772),(1274,1720444884228038718),(1276,31133086873886976637083670),(1278,2576168111189302633407583976308806),(1279,232759326963686715919847047188),(1282,1396180759832092694),(1284,1531274456679915540),(1285,120410952949913),(1286,3383679),(1288,572022030170832925),(1289,106389641527147773028409361),(1290,17248559200),(1291,87421443301508),(1294,3121521),(1295,38387564223371075929210960),(1300,106115691282591),(1301,65289927228437564365152392),(1302,119307280056392),(1303,119303454654488),(1304,314472437459624835183314337840),(1305,3800443658183540654100),(1306,3121473),(1309,869283249036984350),(1311,2892119),(1312,3137889),(1313,14130642861308324216864),(1315,3449141),(1317,1153061706769375391),(1318,3800421132487614603289),(1319,2548021),(1320,396361851547869213),(1322,1148519072331456662),(1323,3416405),(1324,29319919527920164615618580),(1326,9445746394413442785361),(1329,3514721),(1332,4685765761687045406740),(1333,2398355982998929932317),(1336,3449173),(1337,1013428677844066463),(1340,9408812373322373521543),(1344,2629943),(1347,132506252288184),(1350,77380144799410672119652512),(1352,2393604140929220606014768808468521),(1354,3320765255823988736044),(1355,15032918041),(1357,217903744076384856869003640854),(1358,106389641527147772021833753),(1359,9408852893621573304462),(1360,1148536666664984729),(1362,3416373),(1365,3246996292277855657989),(1366,7969822186296535220257),(1367,131403989049519),(1368,4685864843626686963729),(1369,373841655125557252),(1371,29319845722925072281501716),(1372,3514709),(1374,5192846561944842181932413807198232),(1375,725163659088871452),(1376,1013428126947205273),(1377,3383655),(1378,38387748641265069291192352),(1379,1878049427689013268),(1380,77380661308242536426627225),(1381,34156250045217882449068076),(1382,89464679944432381115809817),(1383,1144045712428294318),(1387,118207768879236),(1390,127556301619224),(1391,100615582834820),(1393,5152266890179807130077861703041078),(1395,3121461),(1396,7748766872050519959116362566647870),(1398,169882734526524),(1399,549489736100904980),(1400,208915732897821),(1403,108203214782563847118676038),(1405,38386789266441003673731110),(1406,900819987542515766),(1407,900803494868099096),(1408,572010483352567839),(1409,11400659830442998251558),(1410,562177046109385386655434278229407685075014),(1413,707149264137011332),(1414,86321931657350),(1417,572010482681298975),(1418,31434285135464528206790664),(1419,7969822186295728988181),(1420,65288783381671362859958405),(1421,72845455265533977341075592),(1425,1589824000681803805),(1426,711652310518341665),(1428,3137879),(1429,115759001083088888255889478),(1430,3449161),(1431,2109610786955935926285395525107720),(1432,2109610787560398836092710112460808),(1433,38387896201690914952200230),(1434,900803498021822473),(1436,50583440949268),(1438,14093884496544566927454),(1440,4501442454831938273340),(1441,36875816580976039080460320),(1443,3320765255824928448516),(1444,4685909894469454970900),(1445,103367843486943064869191750),(1451,38386973855494325548802079),(1452,3121495),(1453,3514711),(1455,572010484829044801),(1457,11437512786193770922015),(1458,1531278305037680660),(1459,1531277205526167581),(1460,208915397484589),(1462,240188780772721979184090939424),(1466,12617996333166656798775),(1467,9445602257235134111805),(1469,11806208975237504294929),(1472,27808540784355812424466452),(1474,36875816589985437895327776),(1478,232759326963785807757710770198),(1480,1711434936193916973),(1481,3514697),(1482,631421964071222991588758380697),(1483,2292152472179321693123684059103240),(1484,140748830343192),(1485,2292152473388800928553180386721800),(1487,986407080079646870),(1489,9445602261634255151261),(1491,31131979875570177766735876),(1493,3121493),(1496,229254348898340),(1498,762605220375858814148845649926),(1499,218254266122244),(1500,50583440990233),(1501,15348087403687419478024),(1506,4462608014786180301107984052879496),(1509,3547447),(1513,519983528094140899050160071228239733694513),(1514,169328481959961),(1515,4501491993328327737364),(1518,217709342736460),(1519,508957339790188576),(1520,208913383972924),(1521,1878051628054511676),(1525,169328146415641),(1527,17281748995341499459303909360840900616),(1529,38386900045991785498034182),(1530,900799097895395409),(1532,240188176162202172338382995464),(1533,391851654515187737),(1534,864776896871931929),(1535,1720444882952634419),(1537,1531277205123473481),(1538,2109588490735310581551822616559624),(1539,84931392655893696445202454),(1540,33854018585804027250196524),(1542,1153061708312879287),(1543,17248559230),(1544,2629913),(1545,1819489987813892140),(1546,27808540847406207207653396),(1547,279801047940044865693445947409),(1548,77380144799410672119259281),(1549,103064763441275221303656456),(1550,11437373174605322436639),(1552,819741999438700567),(1554,11437512807084491874326),(1557,101167351193623),(1558,169328146489385),(1559,141299996352662),(1560,10330573015638421340165),(1563,62870636653085369849487502),(1564,3416093),(1565,29319698144468333557448726),(1566,72845455256526777952116878),(1567,8191210140627843006487),(1568,716158662482231443),(1571,235301662851092),(1572,39881383643390443131807643919503704200),(1573,11843246595068828188704),(1574,66498004403236016451911820),(1576,65289410679057909577621637),(1577,2548009),(1578,279805582297442758076450619465),(1579,572010484895834141),(1586,4685869356573438222361),(1587,106115557081245),(1589,4685869356573773766676),(1590,4685869356573438222356),(1591,77379554359465331444269213),(1592,109413756493959),(1595,38387490413869084560539692),(1596,126033763646074226286428166),(1597,27808540784355812424450056),(1598,69521204589656107308613785),(1599,314470925933311833936910221353),(1601,101167351906343),(1603,7969961814377993674887),(1605,572005537026596895),(1607,77378373727311667630702749),(1608,111225861386506744732450857),(1609,77380661380305078804144288),(1610,77379554463065167451390111),(1611,77380144799408473029337248),(1612,77379554463061318959358109),(1613,77379554476576516559077533),(1614,391848905400360985),(1615,1720497666020860022),(1618,85770094960713),(1620,7969822190145161576581),(1626,106115355779217),(1629,1148524020201087142),(1630,126458199326803),(1633,314472437459597813035794300976),(1634,9445746397715199426713),(1635,9445602261634725044384),(1637,886400735498763035596462563366),(1638,67102135271649454511538321),(1641,1148541614534877334),(1642,63477898356985088577031112086896042078),(1643,572004985794191389),(1646,314473645463003651239007477785),(1647,38386641791579701098307606),(1649,208915732856892),(1650,8855121781692070961176),(1651,572004985458630681),(1652,8855337954475728314409),(1654,77379554359465331444252831),(1656,48384014958621),(1659,103366958029716727928602697),(1660,720925),(1661,7969817686545936883860),(1663,1720444884563640382),(1665,93701196901639459355156502),(1666,34156176199688195116933124),(1667,9445881505701738938527),(1669,217903744076398367667885776903),(1670,118210990096519),(1671,1787959290313760772),(1672,1837530776884428881),(1673,11806425149670160670752),(1674,3023129),(1677,56494056020445901363822927813426593796),(1680,869299739899117598),(1681,314466089898014509987650600980),(1683,108202698242201285109932073),(1684,1148536666665377993),(1685,77380144848956864352297136),(1686,11437373169107428777991),(1687,105559291002905),(1690,12987016787981637361696),(1692,84628386370159656816549910),(1693,869283249304879120),(1694,1585320400517333017),(1695,208913383784507),(1697,77380661164111953040498845),(1699,208913383825467),(1701,886458763716739102561779728391),(1702,6789117975588439728263),(1703,77077876473529167418736814),(1705,8228216230858358964254),(1706,812120101089506725772310945817),(1707,812120101421584155593287475208),(1708,999917878962077719),(1709,968378385771577503),(1710,972895723387936791),(1711,7121262964898364047376),(1716,1148550411030372511),(1717,4132561614353581309996),(1718,1819489987478298665),(1719,886400735277397600362400391175),(1720,217897094246462164817825415188),(1722,38387564200849226951163935),(1723,314470019275912684102266372134),(1726,11843381719552337100862),(1727,89464311009554755215458329),(1729,59487456041162078251922754660907933734),(1730,8301863581822666064019),(1732,38386973855494326018605088),(1733,38386973855494324206436383),(1736,1824027674583752780),(1737,1783495277937418316),(1738,14093884496544365289527),(1739,12581228962302216781874),(1740,240188780772721979183956623392),(1743,405366852517273606),(1745,279803768797938268057018507284),(1746,981902929958609095),(1747,8194385653371804626771605465694230),(1749,8560262140434175893637),(1753,29319919527920164481302548),(1755,29319919527920164615225364),(1756,15237870862240094011502),(1757,9445881515601102094542),(1758,2576168112700718175857000131002400),(1759,1720444884563640414),(1762,72845455265533977341075596),(1763,1153061708514058399),(1764,53198639737299335484866695),(1768,11437445232199360462895),(1770,51509674068472335329081600336944316420),(1775,1085495068042207415),(1779,77379554463060768935116959),(1783,15680241429891131244592),(1786,2576145825245727513670405222178824),(1787,61964864567030738534408327),(1788,123709487833241),(1793,65288783381671362860032133),(1794,9408708773477037080592),(1797,8486475169636828758163),(1799,7969822189595405721735),(1800,108203214796074095909396553),(1802,2292184663456931934276724996833312),(1803,7969822190145161560199),(1804,2393564522011669832017054236147734),(1805,2804229396311381688324),(1806,124826276857168573564903465),(1808,10330568530181138620436),(1809,140202632290494),(1810,12618144951403664564255),(1811,707149264137109638),(1813,100617059295385),(1814,2393564521407059343750802237300767),(1816,1720444882952839230),(1818,100615985488004),(1819,12618036868861905264662),(1820,1148544361770131625),(1823,77380661272213188645421239),(1824,9445602261633114284177),(1826,1842020078028251140),(1827,56826890376898315890425389822840610820),(1830,314473646385435442613838397520),(1834,1035925232349929606),(1835,314470925970209835031416348680),(1836,77380144848956865694474416),(1837,111225344864159680946511889),(1838,1085491220154228896),(1839,77380144799411771564171424),(1842,169328817659924),(1843,8302034753247350628509),(1844,436886549196644374),(1845,1013431976714576025),(1846,65288783422205409042309253),(1848,1531277204183556121),(1851,77380144799411771899830473),(1855,9445881514501254660255),(1856,38387564029693199322112020),(1859,118761685901462),(1860,1013416029299327124),(1861,2393542236974973494869998593818644),(1864,1396185707164459033),(1865,42540448193915069576445265976418033840),(1866,292173496603584993957834391574),(1873,127558449897625),(1874,115759001155155279460712518),(1875,15385134061506068627511),(1876,8302034751044568457297),(1879,11806353092075787255839),(1880,169329153204249),(1882,118761685573767),(1884,77379554490088964775714969),(1887,314473646016437487651898409001),(1888,123710025072799),(1890,26642391046),(1891,11806488200064943775769),(1893,77380661308244735449890975),(1894,77380661308244735987212496),(1897,767561209891778567986038849542),(1902,124825944775242850415198246),(1903,314470019017617729175188652064),(1904,6510092313),(1907,12986944727638752878617),(1910,7933005276386017091719),(1920,51509674085803495879067913687473897476),(1925,38386715538020300621275180),(1927,59488916131983744046680402108340305943),(1930,38387748699815163384758304),(1931,27447697414),(1932,1878054376833581116),(1933,123709689569481),(1934,2576106206630961601398310768418836),(1936,208915397312557),(1937,8302034750497363517593),(1938,6287762396230307221039836760784900),(1939,229254348816429),(1940,131957436235919),(1944,11474383756343523115049),(1945,2398355985748178763796),(1947,208914457788481),(1948,1441187619047464989),(1949,84628054292737532555853841),(1950,1013430327178879126),(1952,572024229798010927),(1953,14094316844858177626215),(1955,106389051208817216156344337),(1961,77380144799410671112683673),(1962,9445746396616225054880),(1964,77380661308244735987212448),(1966,1040449724912705683),(1968,77380144799408473028944017),(1969,9408924968811555397777),(1970,633902074024670957282156314648),(1971,972895730300788883),(1972,31133234447839567253020692),(1973,396349755980226580),(1974,487303126885849985666127102890798314111020),(1976,10470203527),(1977,9445818456959310438560),(1978,1878068120729043021),(1979,1148519072331563174),(1980,1144031963700273247),(1985,6896299072636922002860717734264838),(1990,4685765761687045406742),(1991,106389641527148872808988745),(1992,999917878961578119),(1993,999917878961758355),(1994,725165861937610782),(1996,103367511418528140332621849),(1998,38386900045993434027507756),(1999,123709689569425),(2000,693273021577906743120492748825),(2001,123709488029855),(2002,16175145062),(2004,628946386297930151885490462885),(2005,968375087236694169),(2007,2398355985747843219481),(2009,17531416839961858464342022),(2011,65288783422205408773849223),(2013,122113313990051685577596960),(2014,115154243070420634778779670),(2015,999917878961954963),(2018,5839069213),(2021,7084198282787278888969),(2022,1783478785128718412),(2024,169329153163293),(2025,3320765254175459262470),(2026,12986944728738331893791),(2028,103367843446410118131081241),(2031,7969822190145161552008),(2033,1396172513494884393),(2036,1261048030589820950),(2037,4169455102501000265774),(2039,65289927187891973176590483),(2040,34155954847771458196283460),(2043,12617996333166656675859),(2044,65289927187904618030112904),(2047,68010047175525681025196168),(2049,42539859956989401428606873281764778134),(2050,224854490456110),(2051,572013781887410224),(2053,38386973868998523199995908),(2055,114852085285384838806093868),(2056,140202833535135),(2057,103064763508823717417771046),(2058,999917328065290399),(2059,89464347903039054343864345),(2060,1035941177416278183),(2061,108202919607636518030991401),(2062,1585320401457307680),(2063,1072087508490742223327675457544),(2064,279801652587471656092023791662),(2065,9445602261624456183824),(2066,38387453524891685003911241),(2067,2576158207669246649821711055527953),(2068,106390158035981836896362576),(2069,106390158108042179981795401),(2070,1878041181351804953),(2071,8301976196004551507984),(2072,1012719580189832881592311422996),(2074,572019281995767863),(2075,38387564200831634563891248),(2077,11437512784544772055078),(2078,14093884496543895789647),(2079,4132561606655657492524),(2080,7261394823392441016057549279272964),(2081,732894054785826105828500078600),(2083,812120101089506725772176728089),(2085,11806425149670295044137),(2086,123323420617480157389914137),(2087,25502253115),(2089,1720444884228038750),(2090,13577312605488242360365),(2091,86867257270295),(2092,169331434946580),(2093,1819524072808636460),(2097,1787976884513071108),(2099,4685909895569033396253),(2100,1531274456746590227),(2101,84628054391816724358004743),(2102,13577312602189103489072),(2103,5192853996842138166214283521081374),(2104,8296352310013491277394380142559236),(2107,123709890871453),(2108,89464680084040120937947153),(2109,8437774580403684574902514461474823),(2110,869283245211238428),(2112,9445746397715736690721),(2114,4685869359321881919519),(2115,1148524020133732502),(2117,869295895434592406),(2120,1080995317645164711),(2121,59847953106111429574983815),(2122,77380144799410671112659097),(2123,1783487578738401321),(2124,26575872078),(2125,2109588500407897883215809248133128),(2126,208914457788467),(2127,3320805786572240232466),(2128,1153061707239137463),(2129,725166961448943632),(2130,9371594577064925405193),(2131,7261394825205866787586428163661828),(2132,7261394825205866787586427962302468),(2134,977381181140566070),(2139,869283245211238424),(2140,869283249036984348),(2142,111225344855152482161532969),(2144,1947346557761733558664032065798188),(2150,869283249036984341),(2152,128453054316015210472013865),(2154,9445602261084029558937),(2156,1711537189365973028),(2158,314468205850222213968555532350),(2159,169328817692692),(2161,846786653429897554816993058823),(2163,5192928280498898851525933378298006),(2164,131951596797973),(2165,10470227989),(2166,1245205),(2168,725163654659670032),(2171,1035927981732978822),(2173,531478088182390809),(2175,1013398437381013534),(2176,7748194942240954539450896461865004),(2177,1013398437112578076),(2178,105015642783903),(2181,65288783381671362860073107),(2182,828762948294140054),(2184,7969817686545936883848),(2185,68009493773203469805756551),(2186,224851805773830),(2187,115457101795695841719599151),(2188,534850852282842396359656677524),(2190,1000371018179327176931602735169),(2191,2109625641027444592700024500305942),(2192,945882908765622199109221318703),(2194,418877647506948100),(2195,51132525355014),(2196,13577744987886713684072),(2200,38387564200847577012576287),(2203,1022576859644949537476464681022),(2207,115759001155155279460483110),(2209,9445746396615687774361),(2211,8892344074404938121361),(2212,129661647977123675874967572),(2214,5152281742740121750094793346826382),(2216,15033114711),(2217,58337681405931764137042065),(2219,1085495068646375608),(2221,169329153204253),(2224,1085491218744074273),(2225,418877650191630380),(2227,65288783381669162695835780),(2230,15237582629114559127614),(2232,1153054009248383129),(2233,9445746389468392448153),(2234,1080990361453142057),(2235,1157551556527964224),(2237,77379554359465331444195487),(2240,3468379732012473507865),(2241,314465485176787227000478777350),(2245,127243796441494256620191782),(2248,84628054328774026156212231),(2249,4685864843627962228761),(2251,702645111263600673),(2253,35969122225274466014298144),(2255,1143967637505122359),(2256,123155503587415),(2257,123158724812887),(2259,7261417109033268289162141384499241),(2260,126454307012629),(2261,1277973),(2262,2089303612203383391475212316983300),(2263,1842034374364053553),(2266,711652309847171095),(2270,111225344864161882050240585),(2271,70125999545369695016329352),(2274,169328817373203),(2276,3210026235790281138201),(2278,28413003779754060390014983),(2281,11437512786193770864665),(2284,89464347903039054343880721),(2286,108202919607636519171989555),(2287,3210012724991398977556),(2288,1080990367828746281),(2290,77380661308242536427020448),(2291,8486204919017993150497),(2292,9445602264933327044641),(2293,15052980062794308763721),(2294,14093884491596093415511),(2295,11437553330685716389913),(2297,132505782591689),(2298,103366958029716727928135687),(2300,77380144799411771899355281),(2304,118210789040281),(2305,1148545463429554359),(2306,118210453495967),(2307,1261061224125374486),(2310,4501442454831937855513),(2312,111225344864155832655675433),(2313,1639371844329447468),(2314,69521204589664901790875782),(2318,8486502191785355886792),(2319,170978085101593),(2320,864777999537676313),(2321,123709488226505),(2322,9445746393866841956512),(2323,119860794851527),(2325,13023815695585320837125),(2329,11400659861783307993150),(2330,4685981958111478079561),(2332,1085473625350578329),(2333,69825498456095),(2334,38387564200831634563891241),(2336,77379554359468630516023453),(2337,11806208974137992618001),(2338,103367843513966311968006217),(2342,1148550409621012633),(2346,77379554463065167451660447),(2347,77379554463065167250063519),(2348,11806425149670160539665),(2349,123709958054086),(2354,940871306263765796420497915950),(2356,93998668456996079970009126),(2357,36889991858557752255593822453834662033),(2359,1261061224058265622),(2360,108203546837467422681391177),(2362,12618126937555850543126),(2366,11806208974137992667153),(2370,240188176162170665285282242577),(2371,255042247670882120309248696342),(2372,1441214007528112169),(2375,8892344075504718643407),(2378,169328079380500),(2381,38387564200831634429632560),(2382,4685887361626098892831),(2383,1153061707239268559),(2386,1148549861476065481),(2388,999917878961954975),(2391,140202632290487),(2392,4685909894469454577684),(2393,436900846740176916),(2394,9445818439364708130973),(2395,13577312588993487282217),(2396,38386973837479376075546649),(2398,999917328266616985),(2400,3800434643287570685970),(2401,1148536666665394383),(2404,106390158035981836896297033),(2405,841827035254888002932244160518),(2406,968375087236694163),(2407,72845455346594921403482248),(2409,48384350502941),(2412,1013410532143865992),(2416,3800421122591070298132),(2418,132506252427473),(2419,4685864843627962032153),(2422,477893520073671971425607147575),(2426,8302034752147772022988),(2428,9445746397715736666272),(2432,3468384250457051439129),(2433,1153061707037786271),(2435,102762089264512695468720134),(2436,14093884494344469798959),(2439,115465033918149040544563279),(2440,534850852836352805511755931784),(2441,314473646569853337156956200991),(2442,11544076437),(2445,114860939920710150283526221),(2449,1035927981531652233),(2450,812120101089506725772176596997)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2351710 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254c099817906c1 0x7741b042cd8b3e 0xba64a8893d0266 0xb3671184130599) (w 0xf747f1817912c9 0x17e467b88851796 0x15642a182a9059a 0x5ca1cfc1d90b3e)) (q (w 0x47620b9c0051c72 0x2594487917504ee 0xba40ee8e4100ae 0x113c18d8173127a) (w 0x33dc4428801073e 0x141d182cd0bf2 0x123c2a187830ab2 0xaa485c81d90b3e))) (q (q (w 0x435425542cd82f6 0xe8c4b9893d2472 0x24d2174d0b90f06 0x5cc474844f081a) (w 0xaa485c82cd05d2 0x1e0c0ec848f02f6 0x1ac42a41738746 0x48e486a80f082f7)) (q (w 0x17041d1893f12ea 0x3409f8d8483b3 0x25d42e08c512226 0x26841d181d9127e) (w 0x348425341d9a172 0x48d462a86031ef2 0xa12154c5730746 0x3f4085880106c6)))) (q (q (q (w 0x1ac44e8b4108d6 0x40ac30081e7109e 0xaa44d889130e8e 0x43544e7896512be) (w 0x5cc2ac80050746 0x14a437685e50b3a 0x25dc91a897a850b 0xa160b98005050a)) (q (w 0x1d547909309207d 0x27a47ba88fd095e 0x4ad443e8b5b1292 0x15644bb8979136a) (w 0x1d1c39785e50b3a 0x28fc81442a98c02 0x273c4d781bd136a 0x3d9430082a92472))) (q (q (w 0x59400283a3050a 0x17942ce81730ab2 0x6f40ef428583b2 0x25bc3768601139e) (w 0xa140768991132a 0x16740b980050746 0x24fc12381d90bca 0x27744488532850b)) (q (w 0x23c00689c7027e 0x61470b8115142e 0x180442780f502fe 0x24fc5718c510e5e) (w 0x17942ce864102e6 0x123c07683a30b86 0x1182047c1d9050a 0x25044a282a98e66))))) (q (q (q (q (w 0x3b40478201048e 0x16742f28285091e 0x23e0b9800503b2 0x25144a1859d0551) (w 0x91c85c89410bca 0x116401541d98402 0x149478b8a571092 0x2cf40ef847311ee)) (q (w 0x17942ac923513fa 0x213c08586010e8e 0x170c25642858b3a 0x14bc29489131322) (w 0xfc09b42a9800a 0x277450685810eca 0x28415490291122 0x42c142897703ce))) (q (q (w 0x180442780f501fa 0x140b2872f0e8e 0x4de2f2859d0ab2 0x1320f3c5c315c5) (w 0x180c7bc803b1a42 0x265462a86970bf2 0x4dc8bb897b03ce 0x15642b983a30852)) (q (w 0x5cc047878d03b2 0x1362f2893f000a 0x4b2498483ab201d 0x224447e87591e42) (w 0x27745ad89e91eea 0x1d1c3008b4b10fa 0x26cc4d784690e5e 0x16742f2804d01da)))) (q (q (q (w 0x1e340b98559000a 0x23c3c789a1011e 0xe2c5cc8e54809b 0x167c0028a15089e) (w 0xf7451d838712ea 0x59482989f50c26 0x31b42cd81a10746 0x2834084855907a6)) (q (w 0x1343a380b511ca 0x5cc4d680051352 0x25ec0c88a32811f 0x144d389b11366) (w 0x2d43a38898816b 0x4240b9808f01da 0x26b2047c04d0bde 0x5cc55c88ef15e2))) (q (q (w 0x16742ac804d16ce 0x285c885404d811e 0x26b2047cc51001a 0x446205ac173050a) (w 0x255407a91a90b86 0x322c42782011322 0x2d44d880a101ce 0x1340b983a3000a)) (q (w 0x467c07640b58b3a 0x2d60268173016a 0x13209bc1731359 0x32920b9c1370326) (w 0x1d1c1d1817307aa 0x2ba20c8c78f026e 0x22ac47e86770cde 0x21f44408b5b1d4e)))))) (q (q (q (q (q (w 0x389430983fb13a2 0x11a439b83570ab2 0xec34b89a48327 0xee00289a300ae) (w 0x254401d88991279 0xe8c0c889a30326 0x1d1c05a804d000a 0x944c6403b826e)) (q (w 0x10a401d8a2d0012 0x23a004c137016a 0xe8c516898d0222 0x11a421e87e08077) (w 0x15c4d286990076 0xe8c4d18951127a 0x259405a92ed000a 0x246788137210a))) (q (q (w 0x15e02683570ab2 0x277c1b483cd1fc5 0xaac3fc87f7154a 0x3a240c180f500b2) (w 0x9dc1b08115025a 0x3a8c34a85c10746 0x25941ab85591a16 0xe8c95a86b2811f)) (q (w 0x15c751878f000a 0x28220c8c009091e 0xf7486e90132132 0xc6c744844f01ea) (w 0x11a4047811520c6 0x2504047c27706c2 0x4dc97683a3000a 0x1a543c78cf1016a)))) (q (q (q (w 0x259455580571d46 0x1564026800906ae 0x64404789548327 0xe8c0028aab0326) (w 0x259405a92ed0ab2 0x4dc1ab8009210a 0x3a8c34a878f009a 0x41dc735408f80ae)) (q (w 0xee48b9893f1d82 0x11bc8b141918f1e 0x2da40c9c75918fe 0x24e4633830906f2) (w 0xef418d81730322 0xf741f9844b089e 0xe8c3628f4103aa 0x259405a92ed0e8e))) (q (q (w 0xd5c2ac800919e2 0x3a8c34a878f009a 0x4dc04780ed00ae 0x4440ab84828013) (w 0x25544a0899118a2 0x15c2e0808f0012 0x14976908519e2 0x1341ab85590746)) (q (w 0x64a004c137016a 0x113c61683bd0636 0xfcc55289e90896 0x25940ea857907ba) (w 0x3a8c3c780310d2a 0x3ec1ab83a302ca 0x1d1c7a086c5016a 0x134004859f01da))))) (q (q (q (q (w 0x24f202bc1370a86 0x15e44a88c390076 0x944b2869906fe 0xd5c21480572346) (w 0x2d402680fb0b36 0x3b409b85430d8a 0x263a004c0090b3e 0x303c462403b804a)) (q (w 0x1342588994809b 0x26642dd84290076 0x2c347f7403b8012 0x91c6288eed001a) (w 0x15e2dd83a3009b 0x20843ee80a3034d 0xf4c1048c39188e 0x254c2f2893f2356))) (q (q (w 0x26a439a82771342 0x26b40dc8057011f 0x15e0048999000a 0x15c4ca878301e1) (w 0x244cc85bb0746 0xec4b280ed0dda 0x28e2fc8a3080af 0x148c7c881bd19d2)) (q (w 0x28ac7058ca9001a 0x2c4c4a6823b028e 0x26444af86c504ee 0x16ec1d18005131a) (w 0x1cc44b280ed0dda 0x414c441901a816b 0x26a407dc6c50d32 0x3d9c2c984630bf2)))) (q (q (q (w 0x51c1458ca9001a 0x16ec002823b0222 0x15c05a896501da 0x244cc83a30076) (w 0x444026808e8223 0xec4b28057016a 0x26642dd83a3000a 0x12a47ef403b8012)) (q (w 0x23ac0ae404d8282 0x24fc1e98313148e 0x3bb4026800d18a2 0x1e3c01880f10166) (w 0x59401d82551d46 0x26642dd83a3000a 0xc607686ed0012 0x2664018825712e9))) (q (q (w 0x3201dc3a30012 0xe5470580579952 0xec4b7808f829a 0x26642dd83a3000a) (w 0x109201dc0310012 0x6f484389950c0e 0x263449c894d029a 0x2d607686ed12de)) (q (w 0x14214802518f9 0x8ec12880b50b76 0xec1008255048e 0x244cc83a30062) (w 0x26640a69087135a 0x9601889750012 0xc6488821f127d 0x16ec1d18005011d))))))) (q (q (q (q (q (q (w 0x1e0c0bc80f08077 0x6844d6808f8746 0x16ec37685290062 0x16a424780091332) (w 0xf4c00d4031804a 0x36c4ba8953127e 0x1c1c0a888e912ca 0xe8c0dc87450b52)) (q (w 0x244cc85bb0f06 0xc44d689ab004a 0xd44474893e8037 0x250a018c3a30f06) (w 0x1e0c01880f103ba 0x244cc85bb0746 0xc64d68025091e 0x382c65485230019))) (q (q (w 0x9442dd83a3000a 0x2d47018ad6816b 0xc4376808f128a 0x244cc85bb0746) (w 0x6c1288025091e 0x36410489528063 0x23e0a385a90a52 0x3c41ed8e39056d)) (q (w 0x23c4d9878304a6 0x340408185005e 0x1405a814d0282 0x6841c38025091e) (w 0x16ec00d82510062 0xbe1d180091332 0x29c967850503dd 0xbc40068ca90102)))) (q (q (q (w 0xf6c1da804d05a2 0xd443a28451089e 0x6841c3802f0f1a 0xe8c00d82510062) (w 0x244cc85bb000a 0xbe3c7853e8037 0x144d680531341 0xbc012848f0b76)) (q (w 0x6e00489990036 0x24fc41083d309d1 0x19a41fd85f31fc6 0x325c26192e512a6) (w 0x25d412a84c1035e 0x942478fa51342 0x31f44b287450036 0xe8c3c6800502a2))) (q (q (w 0xbe00489990b76 0x2c4c018c0ad127d 0x25d413b83570702 0x31f401785a91f4a) (w 0x1e340a8874512ca 0x26642dd80050746 0xbe00d80250012 0x51c5158e0b0a1d)) (q (w 0x16ec1d180050476 0x140a08e0a809b 0x52c7db40818b76 0x2b601789aa814f) (w 0x6c00281df1351 0x2b429485e50b52 0x3e4404b40db804a 0x25e11d8a2b1952))))) (q (q (q (q (w 0x2554482832f02f5 0x142c88463012e 0x259424785bb0746 0xcbc0358330812f) (w 0x24141ab873104ee 0x4540a3894912aa 0x25944af851d012e 0x25e24785bb000a)) (q (w 0x24c2026c04d12a5 0x96c0478ad71c06 0x13404b8251016a 0x16ec1d180db0bf2) (w 0xbc24780091332 0x942d4801b015a 0x25dc123803a811f 0x315c5ab81df1282))) (q (q (w 0x1794294808f0c0e 0x244cc80050b52 0x2b400d8025091e 0x39b4508893e811f) (w 0xfec35980a7001a 0x59401d897515ba 0x20401785bb000a 0x150c3968025091e)) (q (w 0xe8c0048999011e 0x3ac85c40978036 0x414c47b89e9012e 0x23c2a180ad0036) (w 0x24fc736800c812f 0x3f8c0758965014e 0x23fc47b8bcb13d2 0xec4ba83fb13ea)))) (q (q (q (w 0x123c040801b0b76 0x26642a180ad004a 0x27a01dc3a30012 0x1f7c50688cd0652) (w 0x14b447888e511da 0x243c1e985ef01d6 0x95412890b9219a 0x1d1c04b86150076)) (q (w 0x1cb401280ad0d2e 0xee00d808f0a86 0x14344a8827b0019 0x28ec02680f10f1e) (w 0x1a5c362872d0076 0x204056808f0a86 0x94247801b005e 0xe8c00489990b76))) (q (q (w 0x6e15e89648013 0x10e41f183231019 0x9618e90050866 0xbe2f5821b1685) (w 0xee35b85e9143d 0xea2026c7350395 0x834493408f941a 0x243a04bcb2512a2)) (q (w 0x249a04fc901044e 0x11d2053c2230452 0x18cc26140ad8a36 0x1e1476640b58c5a) (w 0x3b6357896481b7 0x7ba026c7370099 0x16ac57f404b8096 0x446002917681e3)))))) (q (q (q (q (q (w 0x70a09bc5b90519 0x18d424241418f02 0x27e053809e82a3 0x219a053c0050d05) (w 0x8cc6fb415d8b7e 0x53e0a78c4082e7 0x2ca072c5f301c9 0x10440e640b38b62)) (q (w 0x5ee12084e482f3 0x47320c8c0051b75 0x92c4e741938b4e 0x6be2d18c3a834f) (w 0x355a0dec72f0795 0x1a6436441c38b46 0x7362d484d68397 0x27e20ecc6990885))) (q (q (w 0x16ac0f641dd8b4e 0x7b62d292b883cf 0x1a2057c24d015d 0x1ccc24040698b5a) (w 0x8262d484c683df 0xa4a10fc2fd081d 0x16bc216423b8792 0x76e3a381da8483)) (q (w 0x1ec2123c3c91d01 0x1d1c89042518e6a 0x95611f8bc484a7 0x3c72068c21101a1) (w 0x98479242118b4e 0x9ee11f926a84b7 0xe12060c1070181 0xf4c2704105820a)))) (q (q (q (w 0xa2e1ab8da6850b 0x38a10bc2171245 0x16ac06640e38b5a 0xa361d28964819b) (w 0x1ab44b242938e8a 0xade1a089648553 0x259215ec34312c9 0xcdc4b2426784ce)) (q (w 0xba61a58964859b 0x2592178c34d12c9 0xe6c4b243098d62 0xca61d08964863b) (w 0x2592198c39312c9 0xce44b24337869e 0x24604889648673 0x2592049c09312c9))) (q (q (w 0x20c4b24087810e 0x1de03b89648107 0x25921a0c39912c9 0x22c4b24287850e) (w 0xae615c89648117 0x259215fc2bf12c9 0xa7414b42bb8576 0xa6614e8298852f)) (q (w 0xe9a1a1c29d0d65 0x1cb4217429d853a 0xbd61e482f48697 0x455a1a6c69908f5) (w 0xd3e14682a90b82 0x111c143c28718cd 0xcc40ac840b0712 0xde6198844e86c3))))) (q (q (q (q (w 0x1e821bfc3411f55 0x261207cc0f920d2 0xe06002892b0012 0xb4615e833905a1) (w 0x3aba1c2c5e51e6d 0xf9c1968fe31502 0xe2635b8458870f 0x2ae43d788ef21b1)) (q (w 0x3b425b439390f2 0x130426143958126 0x1e2c97c8c971cbe 0x16cc15843998b66) (w 0x1fc442088068563 0xe7e36384d08737 0x10e070804301b9 0x3fac1ab85cb11a9))) (q (q (w 0xbfc0208fb309e6 0x27d459e867d0cf6 0xf445068ac30d8a 0x32020c7510786) (w 0x2c2a022c8db008a 0x5340c1817f190e 0x10341bc40dd9952 0xe3420e829881c3)) (q (w 0x1f40068f5d259a 0x5340c080890126 0x226168871080fb 0x122a168c3e71e65) (w 0x5341ce859518e2 0xbfe0a68e87000a 0x2d8c1bcca812511 0xde47f143a187ce)))) (q (q (q (w 0x34a4848437987ba 0xe5c3768c0d1976 0x123c002816d0f06 0x20ac831828a8747) (w 0x1d743a486b717ba 0x96a1d2c3c90eb2 0x3cc460e425b87be 0x2321d3c27707ce)) (q (w 0xddc1af8dd104b6 0x204c40c89df0ffa 0x23613b83570e6a 0x2b0c478816b1a4d) (w 0xa4a0b5c8130f5e 0xa6a12dc2a90efe 0x136c46a429b9d6a 0xd7e3968ac3141a))) (q (q (w 0x1b9c2fc826d1b05 0x1b145618a0d19aa 0x164402781fe86ef 0xeae2888fe28753) (w 0xed61f78b7b121d 0xdfc90085072031 0xa621bfc0050a3a 0x4b341c6830d861a)) (q (w 0x7d461e415382a6 0x1ec58641f5a20a 0x6120bfc17f0306 0x50c50b8b0d010e) (w 0x43dc00d414382fe 0x1b1489f401b8582 0x31a1dcc69713ea 0x1b1425a40c787d2)))))))) (q (q (q (q (q (q (q (w 0xf361e190de8797 0xf562c184f30b01 0xc8c6b68c132075 0xf7e03b8dc887b7) (w 0x7042f683eb2041 0x184430583591ae2 0x4604284810705ee 0x33fa0e0c3c90242)) (q (w 0x41aa1f5c3ed0da2 0x1ccc0928473180e 0x18c1308b14881f 0x1a6413b8204883b) (w 0x169430091f4840b 0x422c0288298884b 0x5e417883471eee 0xaea028c40d0892))) (q (q (w 0x3b4695417984ce 0x1c3419c86ea8577 0x9a076c0ed0576 0xf4c18940278a72) (w 0x157c1eb8e468577 0x130a19cccf70e52 0x4894179866909c6 0x21c00643478b62)) (q (w 0x107c3be407b80f6 0x46bc25d40878c6e 0xb5e16b82e0885b 0x22e200ec01d0269) (w 0x3fe209ac2650fda 0x2d9433e42e18682 0x10f6238867a885f 0x110e12682371209)))) (q (q (q (w 0x130a136c26d1995 0xc2c013824925f2 0x9e31187850b6a 0x130a09ac1350311) (w 0xc2e3c284892606 0x63c3a5835d0765 0xcd440887d3100a 0xcd67088fd2831f)) (q (w 0xf7c12a80830019 0x111c13d81b30362 0xe7a041c24b05d2 0x7e426141b1976a) (w 0x4de2dc8137028e 0x92404983410065 0x1adc3ae40338b7e 0x6ce84c850317ba))) (q (q (w 0x1e1473b85b109b9 0x2f840dd41f98c46 0x6ee2f28a5713d2 0x1c7c70d86c70879) (w 0x1d743ac86b71a0a 0x27a42f28f190a06 0x95617491528497 0x24412a8287057d)) (q (w 0x3b7213dc33105d2 0xb3492042878e4a 0x49ba15fc24f089e 0x3c6c3344341823e) (w 0xcfe19f897286bb 0x1ea1d9c5450985 0x173209ec185027a 0x56404343df88da))))) (q (q (q (q (w 0x10f61ee9288810f 0x3fa456681190179 0x2f46879096817b 0x32a402240bd9fd2) (w 0x111623e904c808b 0xe12153d06d054d 0x35a20fbcf2703ee 0x1d7c4b689491aa6)) (q (w 0x1186266903e88b3 0x27a478c92130eb9 0x1847e9446b8bca 0x11ee1ab8c2c88e3) (w 0xe1478c8d4708c1 0x11861e489e90bca 0x6da240c3c31a7d 0x70c19c44838792))) (q (q (w 0xc8424541c380da 0x35ac8274321809e 0x1e1c07042c5858a 0xabe1e482ae81c3) (w 0x1d9a242c1591235 0xcf2215c7610856 0x18d4210433d8a52 0x56429e80bb187a)) (q (w 0x9425d40bb8466 0x962fe851f0c8a 0x108624e84710945 0xbfa238cc2d207d) (w 0xd6416a42ff8b76 0x12160a6848485ab 0x122611881470305 0xc42245c021168d)))) (q (q (q (w 0x1f243e78aa5107a 0x14543678ede8623 0x122c1b6449d8c0a 0x248a245caa5158e) (w 0x1352253c92b0d2e 0x1dc40ad858d0116 0x16dc184831d0e8a 0xc743a240b5816a)) (q (w 0x1af4567808882b7 0x106c20a91050a82 0x3a1c5cf838d0986 0x1418e81590b2a) (w 0x1caa044c5b70552 0xe0c3a244158efe 0x16ec1ce80dc8707 0x8c420dc14d01bb))) (q (q (w 0x43b44ba89530953 0xa5e18282968957 0x24a2182c6370829 0x130220ac15f01aa) (w 0xecc023c78b008e 0xac43c59143095f 0x17e41e484148963 0x197c9618190882b)) (q (w 0x3d620c8c7810c46 0x136403444c78f02 0x91441a83b4899b 0xe7420d8377157e) (w 0x1cb41028973029a 0xed634c85bb0342 0x1a4268cc112485 0x3efc0fa8d5a80d3)))))) (q (q (q (q (q (w 0x5cc6e28299001a 0x8cc26180ab1b56 0x3cea05dc54f0176 0x2e7c05d417389a2) (w 0x2ee355800502b2 0x2e002800b02a5 0x204a09ac4570269 0x145c7f5408f811e)) (q (w 0x1b1439684271462 0x7d63f8830e82a7 0x1052119c5e51341 0x35f42194415a1da) (w 0x197c20a89ac884f 0x11c261854501b6 0x176c2b982b10f16 0x4aa44ba44158b66))) (q (q (w 0x26ac4d4832d2536 0x18942d983c9000a 0x13462d983e1135a 0x24b448d83ef2479) (w 0x255408380d489ab 0x283407940d59256 0x3ce41a86b90e3a 0x13544a980cf1355)) (q (w 0x134400289a90792 0x2b2c38e90a689af 0x2a941b987f106ce 0x107441a88371586) (w 0x83434c832d0872 0x24bc08389591366 0x263c034892889b3 0x1e04057801f1222)))) (q (q (q (w 0x16cc1e4842909b2 0x105426b89a909a2 0x17b42f080050bb6 0xf9c75f40698466) (w 0x10564bc895706ae 0x4a6c268c3ef1291 0x2a5226bc32d247a 0x185419188f1058a)) (q (w 0xf9c8038f41036e 0x135c4bc8957082a 0xb163a383c90e5a 0x29a413a856310d1) (w 0xd5c39883a1036e 0x25544bb832d07de 0x1d1c6fc82c5135e 0x17b42f083c9000a))) (q (q (w 0x176c25882490836 0x9d62d984c6836f 0xb1639a82770741 0x26c44ac89b312f6) (w 0x12c40db8df904ea 0x176c03482490836 0x1342034c233000a 0x354396842707d2)) (q (w 0x474a06ac3c90e8e 0x25644bd8735243e 0x80406a892f1362 0x197c64c86690bf2) (w 0x130c18e854501b6 0xac43c580470e8a 0x16cc1e480050552 0xfa404789d881ab))))) (q (q (q (q (w 0x23e1e4892d12f2 0x3e7c34b84cd120d 0x3c6a06dc4c112de 0x40d448f80db0332) (w 0x15cc396808f0d8a 0x189433081c901aa 0x23e11b8fa30b66 0x26bc4bb810701bd)) (q (w 0x147d1808f1256 0xc041a5408f81aa 0x20d441b8a0d154a 0xfbc0ed8ec705aa) (w 0x43a44968957041a 0x33c4a940db8792 0x36c49480cf8792 0x3ebc16a80f281b7))) (q (q (w 0x8341f781db1d8e 0x24ac4d78955020e 0x143a3808f01b6 0x642047c0d50792) (w 0x23c4d680db8b66 0x3bb48b3408f81aa 0x389a079c09318a2 0x1ec0c181850296)) (q (w 0x92414680f30102 0x8cc2d98069011e 0x17942ed85e10bda 0x197c94784ae80d3) (w 0x16cc3c0862301b6 0x1a60348404811f 0x1d1206dc5e51301 0x1e3415480f38652)))) (q (q (q (w 0x1ff41dd8d7e8297 0x1cb4409881913be 0x83c6d1418384ee 0x7cc4ab41918c0e) (w 0x1b14218419992f2 0x1dc0c341b78e5a 0x97412a82b90582 0xba44ec8bd5077a)) (q (w 0xf341e88a9480ef 0xf441d841879cca 0xccc06184a283b7 0x203c28b846709fa) (w 0x1b140a9879f152a 0x414c47c8b2d11f6 0x4a5447340c38d2e 0x10ba0a9c6b916d2))) (q (q (w 0x115c52b88a90502 0x99447b88f90002 0xf0c1fa836b0ec6 0x2a543f687f306b2) (w 0x1d1c39690990c2e 0x48ca000c5ed0bc2 0x1cb454a800107ea 0x17b42f086170e8e)) (q (w 0x54c1e680c28003 0x1b1482988ff0f5e 0xd0a061c6970e8e 0xe342c487450746) (w 0x141cb840d255e 0x3ca43bd41538f06 0x16dc184874484ab 0x1454521903c84eb))))))) (q (q (q (q (q (q (w 0xb5611a83608503 0x278c1e183f71529 0x47c25d911500b6 0x44541e8805a8603) (w 0x16e08f84bb0602 0x2a9447f9117030d 0xfec30a88211796 0x1d1c39881e31d22)) (q (w 0x1bec68a81d2830f 0xdb20dbc6c5036e 0x9941fe91171052 0x6dc3a986b90002) (w 0x17842f681870e8e 0x1fb4362872d020e 0x35da000c6152132 0xff417c87af20b2))) (q (q (w 0x30c518875311fe 0x1b140008e4d20a6 0x178408387470e5a 0x1d4c37d40018bda) (w 0x214c5c98ac711a2 0x422b8065094a 0x4c92000c1070d8a 0x119c02d40c388ae)) (q (w 0x82c08f825117de 0x458a02dc73506ae 0xc3c3a9839f0a4e 0x22a446681db079a) (w 0x23fc47c88fb0f5e 0x1a643968747167a 0x2a941e68a94830f 0x3fa460287c904be)))) (q (q (q (w 0xf320dbc06d020e 0x1be454a81b515ce 0x74e3a3831f064a 0x9843a991c50f49) (w 0xab437e916304e2 0x23340ed83cd159a 0x1f243e68aa50ffa 0x12ec34e806d020e)) (q (w 0x1baa105c5ed0bc2 0x13fc90e4271955e 0x16cc002925b0cbe 0x16b400089aa855b) (w 0x323c15b84088003 0x26b4000895285f3 0x24a44c785730a86 0x101412786690a26))) (q (q (w 0x1d1434a82ad0c4a 0x1a43c7832904ea 0x8cc04785b30c82 0x603489830bb6) (w 0x25644aa81871299 0x61c4b742ad92ae 0x61e08381e312ee 0x25e402dc5ad00b5)) (q (w 0x61c21a89af122a 0x61e08385e123c2 0xe5c0f1c3430e89 0x16c4bd4301800a) (w 0x61c4d88995122e 0x17848f08107055a 0x33943968cc280b7 0x16c495892f125a))))) (q (q (q (q (w 0x13148f08b350602 0x189426185131e36 0x3d543348c9b0bf2 0x10141278e67018a) (w 0x16cc00280690f1e 0x8cc00085db011e 0x1012000c0691306 0x130c2a28669049e)) (q (w 0x16cc2ed82b1008e 0x260c11980010f16 0x181c898400180d2 0x16e0048982808f) (w 0x2f52000c0690002 0x2a944ef8dd50042 0x4432034c55d079e 0xcc416a8159056e))) (q (q (w 0x2a74915809c811f 0x156c960409d8a52 0xfe403441878aba 0x30543e487c707e6) (w 0x39a40b789e3102a 0x1cd41ab80ff0436 0x1efc3dc81aa80d3 0x18143ef851f0a56)) (q (w 0x419c4788b430bfa 0x3fe1e98af10e8e 0x3992119c115051d 0x22c0bc42ad95da) (w 0x19349158d0e82f3 0x201c4058d911382 0xf0c1e888068563 0x34d46c8864c85ab)))) (q (q (q (w 0x1f4441e889d0ffe 0x224c50943318f9e 0xc074807314ae 0xdc3db87a30276) (w 0x295c0828d1a8007 0xc3ff8837154a 0xcc40ba9207006e 0x6fa001c107044e)) (q (w 0x41c113800307de 0x22546ae86488007 0x1f2442988931fd2 0x47413540738a52) (w 0x132c6828e1b0a36 0x15742ad83d70eaa 0x15ac2b887290e42 0x41c5528a5713d2))) (q (q (w 0x20fc01240e9841e 0x2d0c5c288f10a2a 0x4161e4874719c6 0x1d542ad84551ad5) (w 0x295c4f4856b0ae2 0x384423693068277 0x6fe5618a710cf6 0x30e22b83490185)) (q (w 0x202c2b8845701f1 0x204c40d84f11572 0x1c94020426b820e 0x295c4f4856b0eaa) (w 0x1cb43a387c90f8e 0xb92020c7d106ca 0x13c41eb856b0aba 0x1f243e38aa514ae)))))) (q (q (q (q (q (w 0xcc63988357020e 0xf5c7698c530179 0x464408c826b17aa 0xf0c1ab83311fd2) (w 0x1d1c0838b3907a2 0xcc60279014817b 0x295c454826f0ad5 0x1cb482988f711f2)) (q (w 0x1cd45278c2484df 0x4842199c11f0576 0x1a74362827702c6 0xd2e20c86488693) (w 0x231a0ffc33103fd 0x2c8c329433186ee 0x16e455043598b52 0x1cb419886fe86c3))) (q (q (w 0x6740ff43318d8a 0x3efc0a68f3d047a 0x13e791804f0b6a 0x4be20cec7890165) (w 0x119c5594365847a 0x11543928d4b0cfe 0x2ae42b88b6708ae 0xc4c41088a71036)) (q (w 0x42439a83570882 0x13ec5ff43138b52 0x4b2441b802486d7 0x2c8c22083590c9a) (w 0x16a40848221078e 0xb7400c80fe804b 0x3f4207fc37d10fe 0x1ebc56184932082)))) (q (q (q (w 0x33e4142825f04c2 0x338c57788f111ca 0x1a6c1e3872d0e8e 0x28a422542dd8212) (w 0x1ac1978348871b 0x40f452092c88693 0x1b4418a8a948743 0xefc24e87211126)) (q (w 0x2b1432681e9078a 0x181c58083ef2626 0x84a0f4c72d042a 0x224c2368467203e) (w 0x8a47a38b2f113a 0x1a6c035852b0656 0x9f479384608427 0xf9c21982e3106e))) (q (q (w 0xf2410a83570e6a 0x2ec412f846a8453 0x28c401d8d90862b 0x1cb4362832f0a5e) (w 0x11e41ca43a38d32 0xb8a1cac5b90a6a 0xec639a827707ce 0x27a424089c91529)) (q (w 0xf0c7f543bf94ae 0x227441f84f8878b 0xf3e10a85290ca6 0xfbc6718a352511) (w 0x1a449f43f58792 0xa0a034c9291352 0x83c362872d0c0e 0x24a44d489531356))))) (q (q (q (q (w 0x8d415b838c87ef 0x43b41fb438d9746 0x181c107828287ef 0xbe1e9802e880b) (w 0x10268f380d91281 0x233410f9055077d 0x18142fe8ac3141a 0x38544498891112e)) (q (w 0x1b142948a9d0506 0x24d210fc6970e5a 0x111c7f5840b1e82 0x99443f83bd0786) (w 0x17f46c886b90fde 0xec50f82e90742 0x24c4481874703be 0x2ff410d82250652))) (q (q (w 0x1014061821f0402 0x102434b872d0d8a 0x449480050a52 0x645a38e708507) (w 0x13bc2fe852514e2 0xbc475887f06fa 0x2bc410d83d31b7a 0x24e4362872d0e8e)) (q (w 0x414189231322 0xf4c07f4019800a 0x261c0b689430436 0x166c8758019125a) (w 0x464413540198002 0x260a017c10705b6 0xbc1fb8975011e 0x1fbc132887f0786)))) (q (q (q (w 0x287c02086b91b22 0x30c3a381df0076 0x1408385430d2e 0xee207fc5290b36) (w 0x3c2c269846d04fe 0x246c047891f039e 0x181c2fe8d930d72 0x77c01d8a1f0742)) (q (w 0x129c362872d0e8e 0x14a407f89211256 0x3fe4c780050b36 0x2d0c44983d10275) (w 0x1f3c8c841cf9a7a 0xf0c1e8881b04d6 0x25e43a082ad00ee 0x255c48a808f1c82))) (q (q (w 0x166c002820f044a 0x1de3a3832902da 0x3d041e183d10561 0x402135c747055a) (w 0x10146db83c307a2 0x23c4ab86071b16 0x73c28f826b12f2 0x1cb43a383a100ee)) (q (w 0x26bc4c3816d21d2 0x400c80ff125a 0x24a200cc59b000a 0x166c00080191772) (w 0x23ac39281be8033 0xf4c0758c6511ca 0x1a5c39686c5020e 0x28341fe89f480ef))))))))) (q (q (q (q (q (q (q (q (w 0x3e0c306886f1fd6 0x17c5f740ff84de 0xb52080c46d023a 0x1d1c0178f410fda) (w 0x644d0402f8786 0x86c06c40198b66 0x1574080833481b3 0x256438d87250ab6)) (q (w 0x295c561808f0ad6 0x2adc449889112f6 0x1a5c0838a9d013a 0x3644a28ee11312) (w 0x644d6409d8a52 0xc7c13981628033 0x48144bb40d983b2 0x144c28955017a))) (q (q (w 0xe842fe83c482c7 0x1d1c0ef8a1f1672 0x2ee40c8816301b2 0x14a48f0810700da) (w 0x646494859b000a 0x41c113832d05b1 0x295c68292ca837f 0x364464805d00c6)) (q (w 0x18142fe8a9503b2 0x1760ef803b143e 0x25bc205815903fd 0x41c78a826b0bf2) (w 0x2a520acc9910e5a 0x15ac392855b0396 0x23dc47c8a571152 0x14940ac864520a6)))) (q (q (q (w 0xf0c1e8805d0a36 0x6fc4be823f03ce 0x3bc202890b129a 0x264408386c50e5a) (w 0x148f081911246 0x11b4805405d8b36 0x15ac6aa864b0aba 0x1f4452b8857113a)) (q (w 0x5d422a87c90f9a 0x566061806d18f6 0x15ac98387251add 0x1f1c28a8a571586) (w 0x5d40ac84910f92 0x566396806d18f6 0x17f45598d6b17ad 0x3554324845508da))) (q (q (w 0x1d1c1d080c3208e 0xc0c81f8bd68323 0xa544e18dbf0ab6 0x23dc0c8851f0c8a) (w 0xf4409d88531126 0x1d1c0f383a10786 0x43a43968159041e 0x17449689af1326)) (q (w 0x17600291e10b36 0x15aa09dcc1b0ae1 0x1f1c52b8ac315ee 0x31ec0ba84910f92) (w 0x21bc3a68db88323 0x17e41d7861703fe 0x61c6aa41bf8ae6 0x1f3452b88570ad6))))) (q (q (q (q (w 0x61e036813b0f92 0x2f2c396827709cd 0x229456641cb8f5e 0x4c1c24882790d02) (w 0x7fa0efc5170ae2 0x8bc205832f0146 0x1f9c08a820112a2 0x202c7f48175022e)) (q (w 0x30c06c818705aa 0x1dc39686c500da 0x25cc5dc89811346 0xf441e1898d017a) (w 0x74a051c1071672 0x41c2b581df0ab6 0x145c290872d0d8a 0x7440df8950822f))) (q (q (w 0x28347f49053022a 0x45c43c886f0fa2 0x148428b81910402 0x1cb405e89730146) (w 0x2694083806d0d8a 0x174493898d1346 0x148f085b30b36 0x660008019135a)) (q (w 0x1ca43f7826517d5 0x23342b580f905ae 0x126c3d78a570882 0x2274449889700be) (w 0x2adc54e8bf908ae 0x15740f5405d8a52 0x47c3e48c15154a 0xca4702405f8682)))) (q (q (q (w 0x86c11282271306 0x166c00c805d041e 0x24a408389ab0002 0x28e2d989a1131e) (w 0x26144d782271735 0x45e0c8818681f3 0x18dc6a189d51969 0x244c69d8955022a)) (q (w 0x10241de80cd01c6 0x14a459c80c301de 0x33608389af12ee 0x25e40c384911a4d) (w 0x2b0c2b5872503c2 0x31ec3e487c714ae 0x2ce2071c06d02ea 0x104c87341bf85aa))) (q (q (w 0x3640df41d18c6e 0x1cd413b828f1a1e 0x25d40dfc10706ae 0x33403685290186) (w 0x54c08380050f06 0x8cc0e841d38b36 0x255c1ab873504ee 0x80410781d312f2)) (q (w 0x1b408380cd01c6 0x54c3c1859b000a 0x33600291e11252 0xb540438d0f12d9) (w 0x61c0f3894b1fd2 0x2fe406c8201041e 0x41c07c82410186 0x38e1ba852900da)))))) (q (q (q (q (q (w 0x6ca07ccc4b0a01 0x1fe476281d193d2 0x2e5c155846d08ce 0x20820e9c32d0792) (w 0x4e41458c251e4e 0x1843cc87a10f82 0xd5c39a827703a6 0x8545928087067e)) (q (w 0x3f408580f90402 0x24841e4832d05ee 0xdd429480e31256 0x16cc2cd8573019a) (w 0xd02030c00523c2 0x2534043c0e90f92 0x1e0c0a9896f1496 0x248c4c98ee112fa))) (q (q (w 0x28c4d0859b00c2 0x6600085b30032 0x41c2d7821f0139 0x1ae401782ac80c3) (w 0x287c020874712ea 0x30c49f89ad011e 0x16bc2948697020e 0x18410789530436)) (q (w 0x24a400085431356 0x42d78d2e805f 0x402017c929005e 0x254c7088fd3041e) (w 0x1c942ad855d1352 0x146d9856b0e36 0x2244561889314ae 0x41c2d785290c92)))) (q (q (q (w 0x1d1401186950bf2 0x419487831496 0x8e0178019000a 0x172017c6971351) (w 0x260c11381070b5e 0x8e4d580010046 0x1ea45d8801d0865 0x194c44e8893107e)) (q (w 0x24a200ec3c917be 0x48c98340238046 0x140b189b08083 0x2b2c233885880bb) (w 0x1c6c1e683bf174e 0xda412f855d0ab6 0x16bc52b856b0e52 0x17406c8107154a))) (q (q (w 0x2fe422a820f044e 0x1cc08380c30276 0x1b42d7800523c2 0x30c0df405d8a52) (w 0x1b410789551292 0x16bc5fc85af0a52 0x292c083852900da 0x174071878302a6)) (q (w 0x26ac2d7800523c2 0x6400080231252 0xbb497a4023931e 0x15cc4a9815f24aa) (w 0x176024878f0982 0x18612782f9057d 0x18449f85ad00ed 0x26a44d6805d12ea))))) (q (q (q (q (w 0x17600283290f1e 0x2622039c0d71309 0x35c4b6407781ae 0x25d495480ce811f) (w 0x239450690530bf2 0xf244d68ce3206a 0x268402e89831352 0x640008929000a)) (q (w 0x14a02ec9ab0046 0x144d0809d8f02 0x176011801900ba 0x263a051ca731299) (w 0xfd44aa405d80ba 0xc3a066c9851362 0x229c478825f0f5e 0x1d1c3d4875915de))) (q (q (w 0x21e445783c0819f 0x38e39681cb04ee 0x16b428990810321 0x3e62208bba81d3) (w 0x40608383c70432 0x25dc05ec5ad0179 0x37bc41241399362 0x41c2d680e28277)) (q (w 0x45c0ba415f8d8a 0x409a08bc5ad00da 0x19a42fc89070a26 0x3fa2062c663018a) (w 0x199c0c392271ab2 0x41dc2f9862101d2 0x33e449a824f018a 0x1cb40af81070b5a)))) (q (q (q (w 0x31603691e10d8a 0x256431282432005 0x1cd41478115023e 0x41c2d6835704ee) (w 0xc0409c80c512f6 0x130403680050f1e 0x23e05e808e818b 0x3fc3e8811d1fd1)) (q (w 0x1d1c2b58bd710f2 0x2f61e185ad020e 0xd7c08a87c71fd1 0x2f439487250b26) (w 0x488407284c309d6 0x1d1c2608fa31296 0x2ee467c8937019e 0x1cb408381170b5a))) (q (q (w 0x9e48c540bd8d8a 0x414c13788f908da 0x41c2d680bd0bf2 0x1cc362872d011e) (w 0x47840628077000a 0x4641724073800a 0x1b4423d83cd07ae 0x9dc0718183051e)) (q (w 0x41c396806d06ae 0x1cc4d540778b5a 0x8c00c80011342 0x4ec612407380ba) (w 0x144c7cf811519ca 0x42dc3128c950752 0x7541ee83fb1236 0x47843c78301123e))))))) (q (q (q (q (q (q (w 0x24b436289270982 0x23e002892b0e5a 0x233c31283dd0751 0x33c26a9037090a) (w 0xcb448f83c907ea 0x24bc0478921040a 0x1cc495892d124e 0x17401180190002)) (q (w 0x44a42264073800a 0x25341ee83bd24aa 0x85c02481d50eb2 0x72c46988f10e8e) (w 0x47843c7830112de 0x26444c986c51246 0xfd4051408f800a 0x23c4be820512de))) (q (q (w 0x26344c88993132a 0x8c00c800100e6 0x268202ec00500ba 0x1404e40238046) (w 0x6600c805d0046 0x2ab2011cb171d29 0x16a417b801d01ea 0x6ec449401d8a52)) (q (w 0x60410080f50ca6 0xf242d4814d05c2 0x14a44c1801d12ea 0x16ec004808100f6) (w 0x44d089ab051a 0x5341bb401d8032 0x338c396897511ca 0xf244d489ad206a)))) (q (q (q (w 0x144d5802f1306 0x2742dd828d0012 0x16ec0028001003a 0xd2a00ec98f0032) (w 0x8e41d485f90b52 0x252c1ee8909028e 0x25b402381d50692 0x14a48f085bb073a)) (q (w 0x2400289850d8a 0x16442858320805f 0x24242fc81470472 0xd241a5894b07ba) (w 0x1b14294804703aa 0x3d467d405d930a 0x181c98382011296 0xf7c32492c90ca6))) (q (q (w 0xddc428886f1122 0x16a402e896d029a 0x26244c2872d005e 0x2400291e10b76) (w 0xa44d8402f8a52 0x1760b280050ae6 0x1ce11083c706b1 0x296423182871121)) (q (w 0xa5c2fc90930c92 0x8e48f08c49229a 0x3d40a88075016e 0x1cc4a2817d161a) (w 0x51c10989170472 0x9dc39a89590b52 0xdbc02e8205070e 0x14a400480050b76))))) (q (q (q (q (w 0x12a44aa405d805e 0x144bb83cf1282 0x300c2698d92811f 0x136c1ef86492592) (w 0x2b0c5068b2d14c6 0x231c46588d114ae 0x16a4294833d1192 0x245c122841a8147)) (q (w 0x84c051897b128a 0x1742d48073011e 0x47842dd8529005e 0xf74022402f800a) (w 0x20d4689904b0402 0xf1c0a6839d06ee 0xed4102893d12e6 0x268c4c089a70e5a))) (q (q (w 0x20400485bb005e 0xea2017c00523c2 0x252c0a38625047a 0x26140ea83dd07f6) (w 0xabc881841a80bb 0x23943a3875907a6 0x25b40a6839d06ee 0x1b1439685bb00ba)) (q (w 0x1760048005130a 0x2b0464a9257244d 0x2402e8988811f 0x338a02ec00523c2) (w 0x1cc41e4848311e2 0x144d880a387d2 0x23e11e808e816f 0x189411e83790751)))) (q (q (q (w 0x8141628959028e 0x1742dd8005016e 0x2de0008019003a 0x189411e80dd009d) (w 0x25dc0a680cd009f 0x416a05ec009000a 0x396c35c822d0fce 0x20fc4668d131922)) (q (w 0xb7467188f111da 0x1b141fa83c9206e 0x190400291e102ca 0x1402740c5865a) (w 0x3144d6404f829a 0xbc02e80b7017a 0xbe0008019003a 0x261c00281a9135d))) (q (q (w 0x43c420d405d8012 0x9410981e91286 0x261c00289af0b52 0x269402e89790012) (w 0x28c4c340259366 0x26cc00e80010012 0x3744a1405d8032 0xf2494e8201040e)) (q (w 0x25e40a6804f12ae 0x26cc4c3802500ba 0x640048001005e 0x51c0be4025803a) (w 0x4a144aa80f521e2 0x16a403983cf05ee 0xbe4d185290792 0xbdc02ec0f502f9)))))) (q (q (q (q (q (w 0x344a05bc1472146 0xf244a982151896 0x16a41098073016e 0x16ec02d802f0a52) (w 0x1404e89a1000a 0x8541d8402f8b76 0x1cc550895680e7 0x1dc43a240b7935e)) (q (w 0x140a6839d0686 0x2dc4d240bd8b76 0x244c385bb000a 0x27401780bd12f2) (w 0x16ec0028001004a 0x15a012c01d0032 0x2fd44a682391c1e 0xfd44a6402f9aea))) (q (q (w 0xcc4017898d009e 0x8144b7814d073a 0x478404085bb132a 0x25f419680051322) (w 0x2532017c9930012 0x26442dd83871542 0x244be8993000a 0x2632027c0bd12de)) (q (w 0x94017804f013a 0x400c85bb003a 0x2b9c15d4019800a 0x20c034401d81d6) (w 0x16ac14f82251222 0x9741338a291252 0x3408a808b0036 0x10041b78f930b26)))) (q (q (q (w 0x15c401082da804b 0x43b43f685ab17aa 0x3c9c24088071252 0x23dc3d78a5713d2) (w 0x942fc8b3d11fe 0x26b43a383571e82 0x24a40f98952804b 0x141948025135a)) (q (w 0x260c2a183090b6e 0x16ac1fb40259342 0x144ba92051252 0x9d2017c025135a) (w 0x13e3c9896d063a 0x94027802f1341 0xca43c78274804b 0x24ba012c0251306))) (q (q (w 0x144d490351dc2 0x400c80251342 0x25cc2d58002805f 0x9d418e891f12f6) (w 0x123c2b9802f0f26 0x400c80250852 0x91c083892a8007 0x46fa017c3e9206a)) (q (w 0x114c488804f8122 0x41c1b387290ade 0x23c43d7883f24b2 0xf2467188eb14e2) (w 0xc49489ad0612 0x642db8001004a 0x3c262900a8007 0x3e4c2c8800d1b4a))))) (q (q (q (q (w 0x4642fc8b9f0b2e 0x279469181150246 0xfa487485ab0332 0x1cb42db800106de) (w 0x89c4d98005135e 0x642478435134a 0x9d2012c003125a 0x944bc831d0f26)) (q (w 0x64247800302da 0x3b1c7d18956804b 0x1ea4156883712f2 0x941e4874721d2) (w 0xc49689b3086a 0xe00c848f0002 0x260c194878304e9 0x2a5a012c0190006))) (q (q (w 0xc0128929254a 0x16ac07140038032 0x18142fe9264804b 0xeec68792691f7a) (w 0x9dc1ab836907ae 0x1b140ea83f30e6a 0x3d0415682d50d32 0x48c23a40578e8e)) (q (w 0x2834612901b207a 0x15c40989df1586 0x1cd434c82d5108a 0x1d1c1568f410d8a) (w 0x150c24789ad0ae6 0x4083848f086a 0xea02bc0030032 0xee2fe8d911a22)))) (q (q (q (w 0x3094327803f0159 0x387407d92691122 0xe8c00e822b0076 0x202c40687e7109a) (w 0x7540e28f4107e6 0x1cd402386c50e8e 0x24ac49782770d32 0x14000857300ae)) (q (w 0xd5c00c848f086a 0x326c78d403b8006 0x254c127878f24aa 0x744d0893f1306) (w 0x150c4d685b70092 0xec494848f086a 0x48141fb401d8032 0x144ba89830b56))) (q (q (w 0x42a201dc929135a 0x30e40088aef114e 0x41dc1ae401187a6 0x4449f824f1936) (w 0x488c23f800d001e 0x1a642db89a10f1e 0x1d1c08383970016 0x25d44c186c50e5a)) (q (w 0x26b424784350a86 0x400e89290076 0x26a2005c0030032 0x26b44d58005040a) (w 0x28347a192a88023 0x26a4671895311ca 0x25d41e4874707ea 0x442db80050002)))))))) (q (q (q (q (q (w 0x26ac00580190006 0x16ac043400b935a 0x10d44c1897502d2 0x54c4c14011891e) (w 0xccc49f40118022 0x674121824f12a6 0x26a44d0898312ea 0x260200ec929000a)) (q (w 0x4400e8153003e 0x7677080119252 0x44214801f1341 0xc0058929003a) (w 0x2392001c0190002 0x1d1c67183ef22da 0x144d489ad12a6 0x454502400b8792))) (q (q (w 0x17e495e859312f2 0x23945e58a0d0eca 0x1d1c67183ef11e2 0x26bc4d989570e5a) (w 0x37e44c183c90016 0x9d400480050f26 0x4af2008c28d0b6e 0x8c168401d816a)) (q (w 0x85439a83e706ae 0x24c4d4895312ea 0x7402d89a10792 0xa3400892a51542) (w 0x26b2008c5b7000a 0xdda00ec975040a 0x10e441a89ad0e5a 0x8041e48699065a)))) (q (q (q (w 0x8e0a6839d04ae 0x4402d801d0a85 0x8c00080190006 0x150c02d80110b6e) (w 0x26ac00080190006 0xe1c1b08952803b 0xfc2011c9750a86 0x95c07a82010792)) (q (w 0x16dc011839d00fa 0x254a011c01100b6 0x4da01dc543058a 0xec311878106ca) (w 0x29a01dc5b71342 0xfe4ba89a1073a 0x16c00880230076 0x64001801d1356))) (q (q (w 0x147c81f40038002 0x461e183d10da2 0xca40f983e50061 0xd5c4948983135a) (w 0x48144ba40198006 0x362c00889ee803b 0x181c20283a1039e 0x1cb43a38107041e)) (q (w 0x7449489ad12a6 0x1bb40a5816d0b36 0xc00c85431306 0x16cc4d040118002) (w 0x764c180198296 0x72011c78b02b5 0x17a008c0030022 0x94414f8b810042))))) (q (q (q (q (w 0x254c083820f023e 0xb0200ec3571252 0x150a010c2b92646 0x1bb40b680f1003a) (w 0x38fc4ba401d8372 0x1dfc194814b003a 0x14c4c0401d9306 0x1dfc00e80190336)) (q (w 0x1400085730022 0x1b3c02040118006 0x72c012828f10f2 0x24a44d6806d020e) (w 0x6639a827706ae 0x83c10d82252045 0x25d41cb90ed02b2 0xc4a00ec929135a))) (q (q (w 0x1a6c00c402587a6 0x3c4376816d0a86 0x150c34d801c8033 0x4400080f10032) (w 0xc3c686ed02da 0x150c03b89ac8033 0x3e200ec6ed02da 0x254c49f820307a6)) (q (w 0x25d41cb8a730f22 0x26842d985ad21da 0x1bb40b6806d003a 0x25d2018c9290d2a) (w 0x1a6c2d9801d1bbe 0x1bb40b685431342 0x400c80311252 0x664c180110006)))) (q (q (w 0xa3a00ec11f02d1 0x9dc39a801d020e 0x1bb40b6806d06ae 0x7241828458803b) (w 0x1f2410781748063 0x41c036844112a6 0x25d41cb8051077a 0x142a1801d0062)) (w 0x3c4376816d0efe 0x6400880011252 0x118006 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761373),(1,1966295),(2,231),(4,1581209),(5,1144001174354755649),(8,7933000777733654716480),(9,279803768576577343021398532101),(12,1144032516275109952),(13,574473698252265853157117050920),(15,9408920465210988822680),(16,574473698252265859756737200168),(17,8892375602351108972584),(18,257522661590296895481503334429),(19,631422266302691423639804551321),(20,4685909891169443569688),(21,186923486994500),(22,515042602433362833698198765704),(23,8486186890876326256695),(25,8301940157310250983464),(26,1148541613527793821),(28,1711537191379157037),(31,1148536112747905078),(33,7674638256168252833927),(34,534847527736942039470343110802),(37,113262516691087),(38,14362271799),(39,70125999545369695016329256),(42,963870386418819095),(45,1253440),(46,569517707998534876020811677717),(48,77379554359465331913891880),(57,3800466164085841797151),(60,4686004455216074981398),(61,84122438541352),(63,3763527643791110889497),(64,118210923012243),(66,3542166715455680880665),(68,76775681844556913683193896),(69,110510113595432),(70,93393688993309356842213417),(71,77379554472072916931698841),(72,110510650499112),(73,110511187370024),(74,9371909865325208543257),(75,1008893188150665249),(76,186922815430681),(77,186923486994452),(79,1008889889078911009),(80,572010484896292896),(81,572007734573457449),(82,572019281593294873),(87,77380661308244735986737297),(88,1153061707440644296),(89,9445881507353758081184),(92,8782498779595267375485733002428420),(93,4888595569564203076100146882289705),(96,531472588946726937),(97,257519336712197518726959104005),(99,38387748596219175869276184),(101,77077876451004021852266653),(104,314472437459552756146517565457),(105,4685977453959947149353),(106,596755109130442368066406326312),(107,50582434357273),(108,34155991790795351010910216),(109,123158187974720),(110,7932924198398383562902),(111,572019279445549076),(112,77077913200371483100315688),(115,572010484829069367),(118,42540448193915069502559200045826646056),(119,279803768724218845756121055249),(121,1153049062452764712),(125,38387564200847578019323945),(128,3394597262065840365576),(130,314466089824209511048167104544),(136,141295700721728),(137,1022576859718777049466551328850),(148,9371450448682173259817),(149,4686004467311911116831),(151,10920963441173062819848),(154,7707617740609836878515520730890277),(158,534845713462660811749040750632),(160,140203840512219),(161,65288783381672462640160808),(164,103367511445551387431854102),(165,132505648242728),(167,824246153520513171),(171,534850852282842396359388225668),(174,9408924968810615922841),(176,61146779985817827149733313980473409580),(181,765078380150118639083020804137),(182,12952928328),(185,26598766378489943393730577),(188,70125113921494776686878760),(189,9445746396615620681873),(190,569517707998534876020811677844),(191,65288783381671362860073000),(196,14021164873361348108332),(197,572017630178107414),(199,312046677091776346899787008673230552019921352104493072),(201,3468379739159299039239),(202,5192925804921125558693377942847689),(203,4685981958111478079513),(207,140202833535006),(209,257519336712206529777726160904),(210,55617339926762582415908997),(211,9445602261634724896913),(212,4685936918814521745449),(214,169329153204244),(215,3579060206902842753046),(216,4103756363183136320329802589394623481262522374),(217,1783634367231934524),(218,940871306263837854014535991342),(219,141572420239108167844093534662075653234710),(222,1720444882952839215),(224,34155401422919150923407385),(225,255944746921231099231917124820141127424978218505281561),(226,549489735429890089),(230,12101532540046194319430),(232,1878218755499737148),(233,153824911901537765534598038403961944449032),(235,3800421132488285610013),(236,13577312601638340780073),(237,169327810912276),(238,3800421132486674948118),(241,77380107928438322740265001),(242,633893310161389315516850757789),(243,6510051353),(246,4685909891718998056985),(247,1022572628441514911766288195663),(248,279802559650757739388682444817),(250,7261865243327452568213423126814740),(251,69293716873266016155448085980733915140),(252,9408924968811555791005),(253,2854823456165908935907174277726882155181187232),(254,9408839382824368988317),(260,1585329197751713865),(261,5699636906323889370192223425339417),(264,314466089639674506419445637140),(276,277329702218862988126897758239),(285,229255422681108),(293,4650192677851470816525260166652966378179543044),(297,115464222261426288522133551),(298,77380661375804228358357135),(301,1148550410627391528),(308,4685896383670572490774),(310,886415545135228242131799433289),(312,9372022476213056897207),(317,574464933872151079666161164328),(320,2576168108166766723442125987979296),(322,50582098812957),(324,106389641527147773028917327),(326,12416393256),(328,4353827953900481929241),(329,1153049062452437032),(332,1035923583015108649),(333,8486475169635620995239),(334,864792845495762985),(338,10920688689159931740168),(339,517290349306787926918459301910273935671326),(340,16175145000),(345,4726370955357693968969663755002006),(346,1153061706769203359),(347,106114751766568),(350,132503030833192),(351,77379554359468630515884072),(356,31133160660864922755940356),(358,106114751782952),(359,6936839127301005099447128328183817),(362,26575609902),(366,38387195216414962719465501),(369,4353724369459785023520),(372,106114751537192),(373,35666890756857810748227616),(375,5192925804921125558684031422693550),(376,132504104607784),(377,9445746396066469249184),(378,84930839294103880663769108),(379,50583440990228),(383,118210923258009),(387,19345137664825822487609374),(388,15638011944),(389,9408924968810817503391),(390,1035932928863944745),(391,7261865243327452568210673274003476),(392,695749505787359428458263609364),(394,1032552009146099652779003314217),(395,1148550410023714975),(396,53332152868889),(398,12416639016),(403,1153061707037728927),(404,12953526312),(411,132503030603816),(412,3813846676432985412165606913291851367593615385),(415,1008906382290198582),(419,77379997225455333127299232),(422,2576158207668988341348286836482068),(423,132506251894824),(425,68625127698887795788671582521348784215),(426,255042247670882120309248696351),(437,115459204999257415003914291),(440,3246996289529747636244),(441,169329153237017),(447,7969961823725855907880),(448,6845628440),(449,77380661339771032890433719),(450,208914457829441),(452,11953999126449898430468),(454,77378373745326614755123240),(456,4259959623264132820716617501960124643932749900),(457,187472907042852),(458,8892299031260832145448),(460,1085491220154343584),(461,51176819479133360659569867402776838148),(463,111225344855152483705151561),(466,517248806124904384450336563784946461016068),(467,279805581928377254618731978783),(469,31435871780650793260474409),(470,633883637795502617563149607062),(473,1085491219885859022),(475,824246153117745284),(476,314472437459593292941881753638),(485,93394205547188214552862780),(486,20670013460),(487,279803768724218863350991626271),(490,103367511405016791359545366),(491,1387136175772475397),(492,12886450351),(493,1000349247847331761490623799334),(496,9408852908468805558429),(501,14093884494344872271919),(512,972895730502197383),(513,186923486994457),(515,187473980825620),(519,255042247670922645007635742727),(523,1148519072331456665),(526,31434285135464527468593157),(528,54500457420636136954010524010649296914),(529,864796144030818462),(530,103367843513969610435272711),(533,7748643078046886596010700022489108),(534,34155475169369098644045873),(539,77380144799411770892738717),(541,4685981958111276752969),(542,1441256891702845481),(543,140200014766233),(544,1878051628054446100),(545,1013398437380734992),(546,7140101461063121271011548516843545),(558,26599578035236883665199124),(559,101717107015704),(560,126034649202395149131694124),(565,126043946428967242502209580),(568,762604918144475972484307730473),(571,762602196253443283911400652806),(573,169328482033705),(574,123622995628641709178748953),(576,25502122043),(577,15975411828326790520873),(579,124826276843654475745517590),(580,65289927187891423689253000),(581,1032469196841926757952390660116),(587,62569327548896197049720968),(592,3468384250457722642463),(597,968360235171561493),(598,65288783485255803557019793),(602,93394205547192062843559996),(604,97020134343202075430141960),(605,224306412503116),(606,38387564200847579160322073),(607,77380144799411771899371665),(620,345766764836544115588846150455475388776489),(630,886468435123296014099766976591),(635,314470925970209835031416348720),(641,25502113852),(644,3246897200440461697046),(667,255042247670882127455470166036),(669,7139977680661342310189806297776216),(673,102),(703,12617996333166656798742),(744,12618036865012607426579),(747,11806353092076122742801),(873,68623971425745345577512485867504189444),(949,549498534073352221),(970,213856219611140),(972,216055242866692),(975,213858904293420),(976,222652312633348),(978,224851335888900),(981,208923115077724),(983,3547445),(991,213861052039244),(999,3514649),(1000,3547417),(1004,3318043),(1005,4685887373721062572063),(1007,3547421),(1008,38387564200847579227545673),(1012,3350817),(1014,3252517),(1016,1387144422378250260),(1017,3252519),(1022,3481897),(1024,3547433),(1025,38084705520614419095715870),(1027,217707194990636),(1028,220458121805900),(1034,26598581866008262222200852),(1039,549498532194041876),(1045,222657145061452),(1055,3547457),(1067,3481929),(1070,77379812753510446111588504),(1071,229254483370010),(1074,27381252195),(1080,140200551833772),(1083,104465886863513),(1087,414379548256534548),(1093,103366958002694580072947734),(1095,93089501926805066465050630),(1098,99136086609449551411879961),(1103,35737349390365),(1104,126456051982423),(1105,31133086873891925379137543),(1109,3481959),(1113,38386863157014934019563545),(1119,33854018585810625662386222),(1126,3481969),(1130,15237560108916392214578),(1133,65288783485255803556921476),(1135,9445746396616224137249),(1136,3210026235790281138196),(1137,38386863157014933818236950),(1242,103366958043230825345597513),(1243,103366958043227526810714191),(1245,15975348768584749072392),(1249,1720444884563509310),(1252,14021056782020878377033),(1253,140200686117036),(1257,31133418915280303409061913),(1262,3383639),(1263,3383607),(1265,292180447927025247431390576660),(1268,3416445),(1274,1720444884228038718),(1278,2576168111189302633407583976308806),(1279,232759326963686715919847047188),(1284,1531274456679915540),(1285,120410952949913),(1286,3383679),(1289,106389641527147773028409361),(1294,3121521),(1303,119303454654488),(1305,3800443658183540654100),(1318,3800421132487614603289),(1320,396361851547869213),(1322,1148519072331456662),(1323,3416405),(1324,29319919527920164615618580),(1326,9445746394413442785361),(1333,2398355982998929932317),(1340,9408812373322373521543),(1347,132506252288184),(1350,77380144799410672119652512),(1352,2393604140929220606014768808468521),(1354,3320765255823988736044),(1355,15032918041),(1357,217903744076384856869003640854),(1359,9408852893621573304462),(1360,1148536666664984729),(1362,3416373),(1365,3246996292277855657989),(1368,4685864843626686963729),(1372,3514709),(1374,5192846561944842181932413807198232),(1375,725163659088871452),(1377,3383655),(1379,1878049427689013268),(1380,77380661308242536426627225),(1391,100615582834820),(1393,5152266890179807130077861703041078),(1405,38386789266441003673731110),(1406,900819987542515766),(1408,572010483352567839),(1409,11400659830442998251558),(1410,562177046109385386655434278229407685075014),(1414,86321931657350),(1420,65288783381671362859958405),(1421,72845455265533977341075592),(1428,3137879),(1429,115759001083088888255889478),(1430,3449161),(1432,2109610787560398836092710112460808),(1433,38387896201690914952200230),(1436,50583440949268),(1443,3320765255824928448516),(1444,4685909894469454970900),(1452,3121495),(1453,3514711),(1455,572010484829044801),(1460,208915397484589),(1462,240188780772721979184090939424),(1466,12617996333166656798775),(1467,9445602257235134111805),(1478,232759326963785807757710770198),(1480,1711434936193916973),(1481,3514697),(1482,631421964071222991588758380697),(1489,9445602261634255151261),(1493,3121493),(1499,218254266122244),(1500,50583440990233),(1509,3547447),(1513,519983528094140899050160071228239733694513),(1515,4501491993328327737364),(1518,217709342736460),(1521,1878051628054511676),(1529,38386900045991785498034182),(1533,391851654515187737),(1537,1531277205123473481),(1540,33854018585804027250196524),(1545,1819489987813892140),(1547,279801047940044865693445947409),(1548,77380144799410672119259281),(1552,819741999438700567),(1554,11437512807084491874326),(1557,101167351193623),(1558,169328146489385),(1559,141299996352662),(1560,10330573015638421340165),(1563,62870636653085369849487502),(1564,3416093),(1567,8191210140627843006487),(1574,66498004403236016451911820),(1576,65289410679057909577621637),(1578,279805582297442758076450619465),(1587,106115557081245),(1589,4685869356573773766676),(1591,77379554359465331444269213),(1595,38387490413869084560539692),(1596,126033763646074226286428166),(1599,314470925933311833936910221353),(1601,101167351906343),(1605,572005537026596895),(1607,77378373727311667630702749),(1608,111225861386506744732450857),(1609,77380661380305078804144288),(1614,391848905400360985),(1615,1720497666020860022),(1630,126458199326803),(1634,9445746397715199426713),(1635,9445602261634725044384),(1638,67102135271649454511538321),(1641,1148541614534877334),(1643,572004985794191389),(1646,314473645463003651239007477785),(1647,38386641791579701098307606),(1649,208915732856892),(1651,572004985458630681),(1654,77379554359465331444252831),(1656,48384014958621),(1659,103366958029716727928602697),(1660,720925),(1661,7969817686545936883860),(1665,93701196901639459355156502),(1666,34156176199688195116933124),(1667,9445881505701738938527),(1669,217903744076398367667885776903),(1670,118210990096519),(1673,11806425149670160670752),(1680,869299739899117598),(1684,1148536666665377993),(1686,11437373169107428777991),(1692,84628386370159656816549910),(1693,869283249304879120),(1697,77380661164111953040498845),(1702,6789117975588439728263),(1703,77077876473529167418736814),(1706,812120101089506725772310945817),(1711,7121262964898364047376),(1732,38386973855494326018605088),(1738,14093884496544365289527),(1739,12581228962302216781874),(1740,240188780772721979183956623392),(1743,405366852517273606),(1759,1720444884563640414),(1763,1153061708514058399),(1768,11437445232199360462895),(1779,77379554463060768935116959),(1786,2576145825245727513670405222178824),(1804,2393564522011669832017054236147734),(1808,10330568530181138620436),(1813,100617059295385),(1814,2393564521407059343750802237300767),(1816,1720444882952839230),(1818,100615985488004),(1819,12618036868861905264662),(1826,1842020078028251140),(1835,314470925970209835031416348680),(1836,77380144848956865694474416),(1838,1085491220154228896),(1855,9445881514501254660255),(1861,2393542236974973494869998593818644),(1865,42540448193915069576445265976418033840),(1874,115759001155155279460712518),(1876,8302034751044568457297),(1880,169329153204249),(1884,77379554490088964775714969),(1890,26642391046),(1891,11806488200064943775769),(1893,77380661308244735449890975),(1904,6510092313),(1907,12986944727638752878617),(1920,51509674085803495879067913687473897476),(1927,59488916131983744046680402108340305943),(1931,27447697414),(1932,1878054376833581116),(1933,123709689569481),(1939,229254348816429),(1940,131957436235919),(1947,208914457788481),(1948,1441187619047464989),(1952,572024229798010927),(1955,106389051208817216156344337),(1961,77380144799410671112683673),(1962,9445746396616225054880),(1968,77380144799408473028944017),(1969,9408924968811555397777),(1972,31133234447839567253020692),(1973,396349755980226580),(1974,487303126885849985666127102890798314111020),(1976,10470203527),(1977,9445818456959310438560),(1990,4685765761687045406742),(1991,106389641527148872808988745),(1993,999917878961758355),(1994,725165861937610782),(1996,103367511418528140332621849),(1998,38386900045993434027507756),(1999,123709689569425),(2000,693273021577906743120492748825),(2001,123709488029855),(2002,16175145062),(2004,628946386297930151885490462885),(2013,122113313990051685577596960),(2018,5839069213),(2021,7084198282787278888969),(2022,1783478785128718412),(2025,3320765254175459262470),(2026,12986944728738331893791),(2028,103367843446410118131081241),(2033,1396172513494884393),(2036,1261048030589820950),(2037,4169455102501000265774),(2040,34155954847771458196283460),(2043,12617996333166656675859),(2047,68010047175525681025196168),(2051,572013781887410224),(2056,140202833535135),(2059,89464347903039054343864345),(2061,108202919607636518030991401),(2062,1585320401457307680),(2066,38387453524891685003911241),(2070,1878041181351804953),(2071,8301976196004551507984),(2072,1012719580189832881592311422996),(2074,572019281995767863),(2075,38387564200831634563891248),(2081,732894054785826105828500078600),(2085,11806425149670295044137),(2089,1720444884228038750),(2091,86867257270295),(2093,1819524072808636460),(2097,1787976884513071108),(2103,5192853996842138166214283521081374),(2104,8296352310013491277394380142559236),(2107,123709890871453),(2108,89464680084040120937947153),(2109,8437774580403684574902514461474823),(2110,869283245211238428),(2122,77380144799410671112659097),(2124,26575872078),(2125,2109588500407897883215809248133128),(2126,208914457788467),(2127,3320805786572240232466),(2128,1153061707239137463),(2130,9371594577064925405193),(2134,977381181140566070),(2142,111225344855152482161532969),(2144,1947346557761733558664032065798188),(2152,128453054316015210472013865),(2161,846786653429897554816993058823),(2163,5192928280498898851525933378298006),(2165,10470227989),(2173,531478088182390809),(2175,1013398437381013534),(2176,7748194942240954539450896461865004),(2177,1013398437112578076),(2182,828762948294140054),(2184,7969817686545936883848),(2186,224851805773830),(2190,1000371018179327176931602735169),(2191,2109625641027444592700024500305942),(2194,418877647506948100),(2195,51132525355014),(2203,1022576859644949537476464681022),(2209,9445746396615687774361),(2211,8892344074404938121361),(2212,129661647977123675874967572),(2216,15033114711),(2221,169329153204253),(2224,1085491218744074273),(2225,418877650191630380),(2232,1153054009248383129),(2237,77379554359465331444195487),(2240,3468379732012473507865),(2241,314465485176787227000478777350),(2249,4685864843627962228761),(2251,702645111263600673),(2253,35969122225274466014298144),(2256,123155503587415),(2259,7261417109033268289162141384499241),(2261,1277973),(2262,2089303612203383391475212316983300),(2266,711652309847171095),(2270,111225344864161882050240585),(2276,3210026235790281138201),(2286,108202919607636519171989555),(2287,3210012724991398977556),(2288,1080990367828746281),(2290,77380661308242536427020448),(2292,9445602264933327044641),(2293,15052980062794308763721),(2294,14093884491596093415511),(2295,11437553330685716389913),(2297,132505782591689),(2300,77380144799411771899355281),(2305,1148545463429554359),(2310,4501442454831937855513),(2314,69521204589664901790875782),(2321,123709488226505),(2330,4685981958111478079561),(2333,69825498456095),(2334,38387564200831634563891241),(2336,77379554359468630516023453),(2337,11806208974137992618001),(2338,103367843513966311968006217),(2342,1148550409621012633),(2360,108203546837467422681391177),(2362,12618126937555850543126),(2366,11806208974137992667153),(2370,240188176162170665285282242577),(2371,255042247670882120309248696342),(2382,4685887361626098892831),(2383,1153061707239268559),(2392,4685909894469454577684),(2393,436900846740176916),(2394,9445818439364708130973),(2395,13577312588993487282217),(2398,999917328266616985),(2409,48384350502941),(2412,1013410532143865992),(2416,3800421122591070298132),(2418,132506252427473),(2419,4685864843627962032153),(2432,3468384250457051439129),(2439,115465033918149040544563279),(2440,534850852836352805511755931784),(2442,11544076437),(2445,114860939920710150283526221)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2351710 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x764d0877f0161 0x260c00c80030022 0x2684011896e8023 0x2ee4758859b0b5a) (w 0xaa467188f10f5e 0x24a477089ad0792 0x8e77080108033 0x25342d9878b1ec1)) (q (w 0x3b1c06b898d1216 0x338c478883f2486 0x6401189ad0792 0x24a400880010006) (w 0x44011801c8023 0x260a008c9290006 0xc376801982da 0x3b200ec011091e))) (q (q (w 0x197c0ca84e32446 0x142a5878b0c4a 0x962011c5b70d56 0x138c26f80d5009e) (w 0x65491180ed068e 0x26842a5878b0046 0x16dc35580051dc2 0xc6376848f02da)) (q (w 0x23c441f8ec712a5 0x3e8c4d683c919c6 0x3b844d08a87053a 0x5b4000801d0062) (w 0xc3768011091e 0x984267839a8063 0xdb41e682850356 0x2ec87591971232)))) (q (q (q (w 0x247c04485d71202 0x15cc91d891b0052 0x1f7c3d7883f0b6e 0x239450683eb11e2) (w 0x1cb43a383c90eb2 0x2484002892b125e 0xee376848f02da 0x5b40118fa30539)) (q (w 0x8e54386ed091e 0xfbc94e91611385 0xec49380231236 0xf243ac88e5141a) (w 0x2484497872d0e8e 0x1400080311256 0x1bb4008848f02da 0xaf40bc40238006))) (q (q (w 0x3e4c14d829d001a 0x18dc53c8dc70706 0x123c0b68005056a 0x1aac3bf87450dda) (w 0x3b8400e40318b6e 0xcdc016804e803b 0xa7402584230122 0x480c669877904b2)) (q (w 0x7e42a586230166 0x1d14376848f02da 0x16dc69486ab0efe 0x744d0402d8062) (w 0xc0088023005a 0x3dc40c040119252 0x760a38489242a 0x8e91d80291291))))) (q (q (q (q (w 0x1ec1bf801d135a 0x16ec0028573051a 0x7602d808102ca 0xb61d5871f1665) (w 0x172018c1a901a5 0x2bf408282f70402 0x144d6803112de 0x16c00e85bb0dda)) (q (w 0x12ac8d54031828e 0x263c01dc5a905ee 0x16c018836f0392 0x10606989768063) (w 0x1040d4923b1291 0x48ec01d894c808f 0x1bb4002804706de 0x26b4018801d00b6))) (q (q (w 0x16ec3c5808e803b 0xc600e89a11416 0x7401dc34f1341 0x80406e8940808f) (w 0x5341f7929d1e72 0x20fc002897712aa 0x1261e48ce311e2 0x17e406e83991279)) (q (w 0x4a7479c89c30402 0x25d40a6895307de 0x20fc50680490e5a 0x338c47888e50146) (w 0x74018805b0792 0x5f200ec9ad008e 0x24fc07a81470462 0x941e48b3912a6)))) (q (q (q (w 0x263c34d85a90452 0x16c376800504ee 0x150c2dd801d04b6 0xf74535402592ea) (w 0x1de449f821d0656 0x3d8c31180271222 0x1dfc4c189a1007e 0x142dd800904b6)) (q (w 0x7600e82ff004a 0x5942b980291359 0x2244aa402580b6 0x144d889772476) (w 0x6c7d49314804f 0x282c20081810986 0x142b98023028e 0xa341ca809302ca))) (q (q (w 0x4af200dc5bb0d56 0x6c0a68c2f193e 0x1cb467188e5141a 0x9c2dd86ab0526) (w 0x16c00e80250792 0xc341c7401b935a 0xe748b88d0d185e 0x26b2011c005029a)) (q (w 0x6c012c05b0146 0x7400d802312ea 0x25d4012801b8076 0x6e00e801b0046) (w 0x26a44ba807312a5 0x2cc0bb8cd28047 0x2a844c180231342 0x49343bf825b073a)))))) (q (q (q (q (q (w 0x16ec004801d0036 0x400280030022 0x2b0c1368b048003 0x82a001c4690d8a) (w 0x1a747f481b70d9a 0x1072008c5e10bda 0x46c7228fd303e2 0x41c1978011024a)) (q (w 0x1a7472b85e10976 0x26da008c5ed00da 0x23341c8401b96b6 0x1f1c3e689e9141a) (w 0x27d200ec7470f92 0x1ebc50683cd07fe 0x1d1c0da88f111ca 0x27f2011c809105e))) (q (q (w 0x26ea012c46f0c1e 0x58411788d300ce 0xb0c18f82732062 0x1a64011801d058e) (w 0x7640487e50976 0x8bc5a3826120f1 0x1f3c55c90310ada 0x41c40c881b0ffa)) (q (w 0x1f9425d85a10ab2 0x9845db40239012 0x8c1b3836d06b6 0x29434c801d0ea6) (w 0x41c20792e10bde 0x17845ee85a10ab2 0x2ca4829401d8bda 0x16842ac86131fb2)))) (q (q (q (w 0x98c43e90708047 0xd6c81b905b0916 0xdcc1b3836d085a 0x156408383c90796) (w 0x9e25d882b0b42 0x3e6471881bd060d 0xa630489dd141a 0x40c415580c9045d)) (q (w 0xee2d08bb88063 0x20040b88363202d 0x27fa01fc06d0fa2 0x16940d784bb222a) (w 0x200c71b40478326 0x2fec409846f13ba 0x1261e485a11d62 0xf5493a871d103d))) (q (q (w 0x5c2598b4708c6 0x21f4229817100b2 0x101c11d856d0f92 0x17842f68559020e) (w 0x123c1e485a11772 0x227498d81c28097 0x2a944f489dd10ae 0x1f243e387cd0fa2)) (q (w 0x11dc33f404f8d36 0x21e439388a70f5e 0x17bc04c8cf10882 0x1462ac810707a6) (w 0x1daa029c3dd03d9 0x31dc3b040578ab2 0x1ebc47e81db079a 0x17b42f0888516b6))))) (q (q (q (q (w 0x1d1c30982691fb2 0x17608385590242 0x445403282f51861 0x17a425d80471c8a) (w 0x18046c482810326 0x11e1e482270e8e 0x1e1420f84370615 0x3dc01c818e80bf)) (q (w 0x477c17e8aa513d2 0xfa47c6818b1042 0xf241ab812723de 0xb7c09a40398e8e) (w 0x27a411d8ac706da 0x36fa032c3c9154a 0x94c67b930f117e 0x1cbc41b887d11ee))) (q (q (w 0x5d424587c880cf 0xf241884069820e 0x5400b837080e7 0x1a4039816f1c8a) (w 0x12ec2ac81070792 0x562d08bb90bda 0x5e1ab8277223d 0x2e8c1c682cd18cd)) (q (w 0x1ce8cd8e1880d3 0x1de5b48a1d256d 0x22443ab931b08e1 0x71203ec8e51026) (w 0x13d445f8c090bd2 0x277424381490afe 0x238c1fc83f300fa 0x3fc203ec3570e8e)))) (q (q (q (w 0x9dc01640819fa6 0xb61ab84690d36 0x224c47782890365 0x16740158f191572) (w 0x2cac3b040838bca 0x11a434d8b30810f 0x3fdc00987a08113 0x34b423d81ad1826)) (q (w 0x2f2c3d7848313ba 0xd5c19688d3118e 0xbec19184608027 0x40745b68d991126) (w 0x2f8a047c3c90bca 0x42c1e489e903ee 0xe2204cc5e505ee 0x2f8c3ca83851086))) (q (q (w 0x3f4085813113d2 0x3f5495980731126 0xf242f2859d042a 0x3b140e8887c80e7) (w 0x15641ab88a31116 0x159c79b409d8b3e 0x469a053c9e90476 0x140c41540ad8d3a)) (q (w 0x21d447d911d1392 0x2c61e4883b11da 0x1ac29684b924f9 0x18446cf406b8d3a) (w 0x33dc18789c90a06 0x2a9452b89e921c6 0x20d441b89dd1586 0xf74438904b05a6))))))) (q (q (q (q (q (q (w 0x2ce1e4859f0ab2 0x2a461b8043017d 0x71c62683d905ce 0x1ebc45581f48087) (w 0x10c442888101ea 0x18ac02f40438156 0xe04093897680bf 0xf4c67340a9800a)) (q (w 0x2d600089988157 0x1b484d40b79f8a 0x180c21f894c8177 0x2624004892e817b) (w 0x16e02d8928817f 0x3162e183090525 0x16740848f6b19e1 0x3261e980b50ab2))) (q (q (w 0x24fa066c30901e5 0x952064c9a10192 0x46d454f862b0826 0x183c7f540cf822a) (w 0x1b0c73f894a81a7 0x309480d83dd0266 0x1ccc4ef8ac31fc6 0x2de05b898e81ab)) (q (w 0x20d456181db061d 0x33206bc837154a 0x3364c185bd0f1e 0x16c06ec5a119f1) (w 0x40d44d640e3816a 0x339c4bd40e592ea 0x59400f83d3193a 0x1e0406240e98852)))) (q (q (q (w 0x3a42a1892901ca 0x38c05b80c9016a 0x1e0467189b281cb 0x24b43d780c511e2) (w 0x25e464e85ef22b6 0x32400080e5133a 0x31605b80e307a6 0x2a055c0ab1359)) (q (w 0x24a42f7809325b2 0x1e0400089990156 0x16f4184831d0e8a 0x24b404992d88017) (w 0x17bc66b803b12ae 0x1e04005899d1366 0xc24062831d0e8a 0x32405b85bd0002))) (q (q (w 0x15d4215400b81c6 0xf4c36283cb069a 0x2b244a940ab8e66 0x1e040a08f1b1252) (w 0x23dc10380ab135a 0x17bc17b8c39113e 0x2d42a180dd0212 0x38c05b85bd065a)) (q (w 0x2e4d580c90016 0x9f4468839f1529 0x17843a983c307a2 0x2fec54d91490bda) (w 0x1ccc1ab81271ed2 0x1a5c23485a10ab2 0x2e005893e8157 0x18247f590d10161))))) (q (q (q (q (w 0x48f41f683e309ee 0xcb41e487330876 0x3b2a05bc59f0d32 0x4f40bf40c59f3e) (w 0x8c467d40c98462 0xf5c0928bb681bb 0x3fac3aa909d24ea 0x11143218481100e)) (q (w 0xce2071c5fb0b4a 0x4adc0718f8f0bd2 0x7bc46888970ba2 0x1f443d789e913ba) (w 0x214c4288b9310ae 0x1b444a80d910b6 0x47842d284690a52 0xa6206cc733000a))) (q (q (w 0x47aa071c38b02aa 0x1ccc04482eb08fa 0x246a044c06d0b4a 0x25f2072c92103fa) (w 0x30fa074c9230012 0x1dec1ab92871e52 0xe5c11a8413123e 0x17e430180e51236)) (q (w 0x24843c180051256 0x3ae1ab835481cb 0x3b63c78329057d 0x43047f588c72379) (w 0x183c561832507e6 0x2b463f83b90c12 0x1d1c36280fb1e82 0x2b623482770e66)))) (q (q (q (w 0x3ac8da80091295 0x246a078c357250e 0xe2079c94b0012 0x22cc03c86090446) (w 0xe609383c925ce 0x1e62a192351341 0x150c03c81971319 0x268418c897480f3)) (q (w 0x43ec034895281ef 0x26b44d089830f06 0x1ccc03c80f7063a 0x1e605a800b0a86) (w 0x418c51988a31d89 0x16a07bc55906ae 0x3644d0407980f2 0x1e405a8543131e))) (q (q (w 0x3dc5ca896c81b3 0x3f3407980091f2a 0x115c2fc860301ca 0x3fc405f8c5508aa) (w 0x168c91a85590bca 0x266407483810a52 0x403c80d91342 0x268a03cc00b000a)) (q (w 0x2a5c03c40d99dc2 0x23bc35c838481cb 0x26c43f8ab904ca 0x3db204dc5e50792) (w 0x1d6424086b90e3e 0x22044f488ab070a 0x115434b83c910fa 0x31542fd85291fe2)))))) (q (q (q (q (q (w 0x3c3a07cc5e50ab2 0x27a456187590e3e 0xdc251885310a2 0x26c78b80f91116) (w 0x12ec3f687f301ee 0x115c2fd85ff1f9a 0x17947f88c5508aa 0x11a429485a30ab2)) (q (w 0x263c39983c90d2e 0x44cc89a100f2 0x4adc05c409b8a86 0x3f341048013113a) (w 0x342c762808308aa 0x16741e48357009a 0x4e08580fd0a52 0x6946a6814f0019))) (q (q (w 0x244c0098977073a 0xf3c94280f512aa 0x24ac4c8859d05ee 0xf2400585e5197a) (w 0x3600280011332 0x20401b803d03a5 0x26dc44580fd0bf6 0x179407c82f718aa)) (q (w 0x266429485a30ab2 0x3400291e10002 0x22bc12588208027 0x228c23d80b91e02) (w 0xf241ab8277011a 0x42c07e85590e66 0xde2f2859d05ee 0xf630080bd1329)))) (q (q (q (w 0xf7420f923d1329 0xf4039894d10ee 0x4c491803712de 0x266404d91e1001a) (w 0x1e41e480e51342 0x4432006c0050002 0x224c29d401381c6 0x44452b8069034e)) (q (w 0x294201832912ee 0x142f289850632 0x9ec48b403d8b4a 0xba4482407992f6) (w 0x1e43c18069089e 0xc241948d211a76 0x295c4498a131306 0x29420185e521f6))) (q (q (w 0x2c01e87330632 0xf605a85a5001a 0xd1468386391a9d 0x241c3c18d430676) (w 0x3484002897b1292 0xcec1a2801280d3 0x111c3c18959122e 0x348403483970896)) (q (w 0x3b9c4c180051a76 0x295c07783bd1126 0x41c20185e503ce 0x169401e8319014a) (w 0x27f2009c0b50016 0x17b48b18f9d08de 0x7201ec7470ab2 0xc200ec0230e66))))) (q (q (q (q (w 0x9cc25d80318fd2 0x2f4c7ce80290dfe 0x20045068353119a 0x1adc1de83c30fa2) (w 0x21e443788750d72 0x742b58bd71672 0x1b14011907d004a 0x1a642ac87330e8e)) (q (w 0x4c4d04069a5c2 0xedc52a401380b6 0x206770801280f3 0xbc14881270091) (w 0x17842f6873302ca 0x8340e0402f8076 0x20604089a08107 0x1e652a815500f1))) (q (q (w 0x4c2f2859d05ed 0x26e00089a11332 0x254a052c0811251 0x2942e1828d0192) (w 0x34005809b01ea 0x1ce30180728137 0x44d089990136 0x26e006848f0026)) (q (w 0x1ccc2c091ad0af9 0xac5d58480814b 0x42f40ec8d051fd6 0x26dc05285fb0c8a) (w 0x20dc43e88c91a26 0x1a6403985590792 0x167417b810b01fa 0x6c68240738bca)))) (q (q (q (w 0x3c641c28503115a 0x15641e489e90496 0x1ca00dc7330b3a 0x3f4085801b006e) (w 0x150c04d869905ee 0x26844cc859d0bca 0x3424780130102 0x147c24f400d8002)) (q (w 0x17ec7e68fd300de 0x224c4da89b71e8e 0x16742ac885310fa 0x11aa009c7990f6a) (w 0x3b1445e80131e4e 0x15641ab88a31e2e 0x3f477083c90b3a 0x344d540138216))) (q (q (w 0x22e418a8820801b 0x5ac07b8c2d1e02 0x15641ab88a304ee 0x167417b810b0792) (w 0xf6c03882a48037 0x1fe43da85d71e02 0x1e843cc88371042 0xd5c45182770132)) (q (w 0xf242ce85590e66 0xde08580fd1dc2 0x272c20882b718dd 0x2284060897680df) (w 0xca4076806107ba 0x141c089850f1e 0x25d408380aa80e3 0x2d4005800d00e2)))))))) (q (q (q (q (q (q (q (w 0xc743c7806080e7 0x3403989830103 0x25ba039c05b0016 0x3b404083dd0182) (w 0x1ccc03980e912fa 0x3400580b500e2 0x7e00f898880e3 0x1c603880cd0019)) (q (w 0x1adc72280290975 0x21e443783c3007e 0x282459c8bd70186 0x395c296801100ee) (w 0xc6c489872f0e8e 0x32c64781a71362 0x93c3c78977072e 0x26444c2808500da))) (q (q (w 0x41c00291e10c82 0x14da008c5a10ab2 0x948c1403f8b42 0x16842ac8747097a) (w 0x2a7c7948e7e80e7 0xfc039897b1a42 0x46c09080550f1e 0x29340ee896d022a)) (q (w 0x156420780050002 0x41c03885a1001a 0x1c405a8011131e 0x241202ac00b001a) (w 0xc6c2058d211bea 0xe5c64781a7075a 0x439a03bc36f0f1e 0x26243c0862b083e)))) (q (q (q (w 0x1403b894b00e6 0x46c09090ff0b42 0x1b40ee803f022a 0x41c2d08559081e) (w 0x32c034899480e7 0x154039897d072e 0x41c05a85a10022 0x34320800b0342)) (q (w 0x33c05f401180e2 0x1e3c48f80ad002e 0x11a432080050012 0x3f2c25140558702) (w 0x331442885131f3e 0x1e040a080d50c56 0x3c40569103017e 0x190402a896d1242))) (q (q (w 0x24a202ac38108d2 0x3aa425140098012 0x3ffc07a80591412 0x214443780f301ba) (w 0x1f8400185f90c26 0xe04399859f08d2 0x68488185c108be 0x2fc3c081e28007)) (q (w 0x2449085c10006 0x3a42cf805508be 0x48f080111332 0x3400581a1000a) (w 0x17c478d400380e2 0x4c042fc86630cce 0x26144bb824f0f1e 0x262d085bd000a))))) (q (q (q (q (w 0x792008c10725c1 0x25ec01189491bce 0x16f4127878f006a 0x26004801112da) (w 0x102c4d6802312a5 0xe5c0658cc72482 0x762008c24f0f1e 0x2334139831f0062)) (q (w 0x3fac25d87d11002 0x21e443788750052 0x15ac1e183d10d6e 0x9400e8b3917ae) (w 0x41c2ac87470046 0x7c34c87330b42 0x241b785430022 0x190400581a102ca))) (q (q (w 0x34001848f00e2 0x4772001c05b016a 0x2c434b83671156 0x1b14012896f096a) (w 0x15641e490350e8e 0x168401740098e66 0x241c06289488023 0x20c3c081410886)) (q (w 0x444b7897b182e 0xf2432080050012 0xec2ed85a1020e 0x1c9c45592708013) (w 0x12d401383670162 0x17842f681070792 0x9436287330076 0x462d085590e8e)))) (q (q (q (w 0x20c00ec19f1359 0x242a180110b42 0xc006800b0a86 0x5144aa4009816a) (w 0x1cbc0638cdf12ee 0x4542cf892b0ab2 0x9241468142803f 0x8e48f89490b82)) (q (w 0x6b407e81b10139 0x221444087af119a 0xa340bf81150b06 0x228c49485c10492) (w 0x1ccc2ac83c906ae 0x9e2cf84690d2e 0x2c62014c2491251 0x5fc09f8adf00f6))) (q (q (w 0xc7401489290b82 0x242a1802712ea 0x2c0068003016a 0x442a14027931e) (w 0x20c1f089548023 0x176c2d080051362 0x472402440298076 0x17842f683c9024e)) (q (w 0xf844a4402f8076 0x176c2d0897b0106 0x1904014802f0076 0x1d143c089ac8063) (w 0x16f40088031063a 0x3d406f40318612 0xa340498977030a 0x1449582490066)))))) (q (q (q (q (q (w 0x40bc25b40498b7a 0x24c309931101a2 0x247c0118249051a 0x1cbc18485bd0792) (w 0x24a2011c049206a 0x2b8a011c0230066 0x55c07a895911c2 0x5fc6288035030a)) (q (w 0x24a4124828d0126 0x9c2de80310046 0xf24006800b016a 0x320c15540238006) (w 0x44441ce87fd00b2 0x13dc4aa89770162 0x167c00f812b018e 0x24ac4c885c10492))) (q (q (w 0xc196800d0016 0x1cbc002802323c2 0x7e00080091332 0x25bc49188771299) (w 0x40dc1ee83ef016e 0xcb41e4801f206a 0x244cc80230006 0xa9c67b401f8002)) (q (w 0x223444288d311e2 0x4b4831847b0172 0x167c00b8aab011a 0xd5c2ac832d08d2) (w 0xe9200bc3c9074e 0x42c27580b911e2 0x6b42ed907701fa 0x253404683e108f6)))) (q (q (q (w 0xe9c00b8a2f132a 0x478419683c90c82 0x7c2a18733000a 0x8c00480011332) (w 0x5e005800d0006 0x43406b843d0089 0x3740a2839d01ea 0x25644bd85c10492)) (q (w 0x247a013c3c9125e 0xc64a985c12022 0xf84333929f20ed 0x254c11b862b0062) (w 0x236a013c0270f02 0x12b40878b0d00ea 0x245c2e08249073a 0x130a018c92f12f6))) (q (q (w 0x17e43138cf70086 0x3e7c12684290cca 0xcc32a87788067 0x170448f89010166) (w 0x1ac0e485590e66 0x1e0423483c90b3e 0x479483b40338282 0x244412680af1f3e)) (q (w 0xc43c081410066 0x11a42cf802700d6 0x150c00b898f0792 0x40048999003e) (w 0xc011800d0016 0xc00880b48013 0x16f41f089ac8023 0x1e040578910802f))))) (q (q (q (q (w 0x17840b9801709b2 0x41c2d085db0bda 0x444cc80290076 0xf24005800102ca) (w 0x242de80030046 0xb247524011801a 0xd6c7ce910104c2 0xd9c3f8836d0e4e)) (q (w 0x1a6439787470796 0x40dc1f183ed0d8a 0x217a00bc3c9065a 0x1adc45380171f3a) (w 0x1f64548867b031a 0xd6c447905b08e6 0x1cbc1b387f10e4e 0xfb41f786c50d32))) (q (q (w 0xf2c196903707c6 0x27a483d40178792 0xf4892825f1722 0x1cbc3a38567004a) (w 0xf8c1f686990ab2 0x3f41e4832d206e 0x34c648401f8216 0x2834466905323da)) (q (w 0x5a012c8e511da 0xf8c0128ce3003e 0xf242a1903707da 0xd44d64017865a) (w 0x266400b89290492 0xc01180090022 0x3400581a10002 0xca403780ec8007)))) (q (q (q (w 0xc4d540098f1e 0x9dc58181ac8007 0x1814140400b86ae 0x33b41658020801b) (w 0xc7442e4011a2f6 0x11741ee91e8802f 0x14c83e401fa3be 0xef41e984510892)) (q (w 0x16840838c8b003e 0xc178832912ea 0x15c49f4021816a 0x840308e930d6a) (w 0xaa4002875f0e8e 0xca417880b50b42 0x40b2814b0b8a 0xc376816d091e))) (q (q (w 0x7c51989768043 0x168408383d30bde 0x8041ee89e28047 0x7c1de84510892) (w 0x24d200fc5a1020e 0x8c00f897b0012 0x1445080111842 0x195c07040098652)) (q (w 0x244d682f12142 0xbc424785c50042 0x1bb4000816d0296 0x2d400182a902ca) (w 0xc741b540099306 0x25b433a8a0d11aa 0x180404a886f022a 0x15ac9588b490632))))))) (q (q (q (q (q (q (w 0x26044c287470e5e 0x1e2c3c6898901b6 0x41c2d080090efe 0xc00280010ab2) (w 0x116c2594009816a 0x1c04584c3091a 0x107c03c91f3062e 0xc741548005064e)) (q (w 0x327401c802e800f 0xc376897301b2 0x22840048ee10b42 0x464a008c005016a) (w 0x4c3c167401f8792 0x1f2443e88f702ea 0x1684083855900ca 0xec2f085ed0e8e))) (q (q (w 0x25bc8568a8c8043 0x17e425f89068047 0x19401080670446 0x252449a82370046) (w 0x17b42f0801f12ee 0x4b9c635803b0bb6 0xc37680050e8e 0x3b842d081070ab2)) (q (w 0x4400480b50792 0x4524017807e8023 0x41c75881271036 0x22844ba80219dc2) (w 0x4405a8009000a 0x8e54b80088023 0x1f242198c2b02dd 0x1944c74025906e)))) (q (q (q (w 0x1d1c0118a87004a 0xf242d081070dda 0xc18e8009016a 0x1ccc74540258022) (w 0x40444d4846920ae 0x41c2ac8005135a 0x8c543898f0b42 0xc18e80b5004a)) (q (w 0x125c17740258022 0x153c04883371636 0x1400b8097013e 0x47e2013c2010552) (w 0x250448980670bf2 0x12fc48840298dda 0x222c67b85f920ae 0x14032887d0052))) (q (q (w 0x168408385590dda 0x1d1c11182190792 0xec2f085ed0bb6 0x943af8027016a) (w 0xc0b280090022 0x9c438a40298002 0x242c2a8833702f6 0x9c5438029129a)) (q (w 0x43af803b0bb6 0xc7405a8165000a 0x83400880030552 0x9e00480250446) (w 0x5c4d38007012d 0x83400e40078552 0x440128027000e 0xc0b280011dc2))))) (q (q (q (q (w 0xbac02340078012 0x1e2c011400988d2 0x1f1a003c003000e 0x84469c81030da6) (w 0x1bb400289770152 0x18042d280070006 0x13c0444011816a 0x1d1c0088469001a)) (q (w 0x169400288a1000e 0x2dda006c0b50c02 0x1e340f6807d06a2 0x26144bb80a91226) (w 0x18042d288a10dda 0xc00682250402 0x460038005016a 0x144c32387ab0e25))) (q (q (w 0x22044f488571aaa 0x191c3ac401790fa 0x1ebc42b88f11aaa 0xf5a00ec3671032) (w 0xc1c5db91371026 0x741e183d105aa 0x17442bf872902ce 0x1e3400b8425136a)) (q (w 0x25b46af86c30da2 0x1a6c5268469204a 0x83c11287470022 0x1c00186ed001a) (w 0x3605a86010b4a 0x340b6831912d9 0x3605a80030dda 0x34008c08512ed)))) (q (q (q (w 0x5e0038005016a 0x2b0c50484ed2131 0x1f1c5db8a5713ba 0x5d484d84570f92) (w 0x46c0928107007e 0x1a6c03685a703ba 0x7605a800708d2 0x28246aa85192131)) (q (w 0x21f44408a5710ae 0x8bc5f98cf70047 0x115c0288bb70fc6 0xfc02e840f0236) (w 0x742ac810703ba 0x169c00b869b08d2 0x1405a88a1000e 0x2a1c4c04017801a))) (q (q (w 0x5c0b6897d053a 0x59400186ed001a 0x1bb4020400d800e 0x14003800d0006) (w 0x765268974802f 0x5e00380b5002e 0x89c2d28601011d 0x3405a80030dda)) (q (w 0x7c4b74025800e 0x5c01289a1150e 0xc0068429053a 0x3600380b502ca) (w 0x2d4002831912ed 0x4400380b5003a 0x740038005016a 0x64008c007016a)))))) (q (q (q (q (q (w 0x8200bc0030dda 0x3400280b51142 0x5c0b2833f002e 0x2a1c010896e803b) (w 0x5b414e8017003a 0x14450800d0022 0x2d40b280030dda 0x483449f400d800e)) (q (w 0xe5c4a992b50e8e 0x169c00680030f1a 0x2d400389d30c02 0x1cbc11380088023) (w 0x94c44740098b4e 0x1ebc11d88fd025e 0x21f45ad883f1002 0x2d2200bc3c9110a))) (q (q (w 0x11a400880db020e 0x4632080b50a86 0x14008800901b1 0x21b2004c641016a) (w 0x14c41e183d10f3e 0x1b4436781e70992 0x1d1c5eb8a59044a 0x41c05085e5012a)) (q (w 0x1400089850ab2 0x2d430085a50ebe 0xc376800902da 0x24113808e8013) (w 0xc37685a50c02 0x12ea004c0b5000e 0x2774561924509da 0x1b405d81750f8e)))) (q (q (q (w 0x8ba008c4690d36 0x2fcc0288cf70046 0x484234869b0e5e 0x1e940088bb70fc6) (w 0x46c2ac840f08ae 0x41c01f845503ba 0x2d400480070a86 0x168400186ed0032)) (q (w 0x5c67b4011816a 0x1a6c2ac872f17e6 0x77401f840f0236 0x1b42ac81070a86) (w 0x4400380b50b4e 0x16f411b9146802f 0x26444a089551226 0x5c001800501b2))) (q (q (w 0x1d1c2ac8cdd18d6 0xf2459c85db02e6 0x1c05a81070022 0x1b3c2378086803b) (w 0x62200fc72f0c1e 0x33343d782d311e2 0x3c1308e3506da 0x97c35d400f8792)) (q (w 0x2d1c72283710096 0x1efc45b84bb0ab2 0xf2459c85e10bda 0x410c6df4021820e) (w 0x283408987fd0afa 0x17e4409881913ba 0x18c130800f06da 0x24f4487854f0042))))) (q (q (q (q (w 0x31ac39786ed12a2 0x1efc45b817319ba 0x15643a3801f0bda 0x41c1e48b390bc2) (w 0x3c3c58f72801f 0x544c782010d56 0x5c004800d0006 0xf2459c85e10bb6)) (q (w 0x7400f8007020e 0x2d42ac87470022 0x24fa004c0b50b42 0x1e341cb8953256a) (w 0x103c02881211306 0x1ccc34d846903ba 0x3400380030a86 0x6408380b50ab2))) (q (q (w 0x2d42d080030dda 0x462f78100801f 0xd6c816909f1d15 0x20543e4860b0e3a) (w 0x4841068fa12302 0x268c4a0805f12aa 0x3400180051362 0xf2408385590012)) (q (w 0x1b405a80111dc2 0x26b200ac007001e 0x17c49f40098012 0x3b8400680031342) (w 0x4840048953001e 0x1b4008801503ba 0x460078007016a 0x3b8400690111341)))) (q (q (q (w 0x1f22004c009001e 0x834710850918f2 0xf2408389530242 0x41c0048543081e) (w 0x1c05a80110ab2 0x1e05a85a1001e 0x1bb409440099252 0x237c171400d8006)) (q (w 0xfa457d802d0bb6 0x3e13b83c906ae 0x144d484690025 0x26642f280030dda) (w 0x179402d82f70002 0x1a6c00d4011800e 0x1405f89b108d2 0x39c2f280030dda))) (q (q (w 0x4e00080071332 0xe4a00ac00700b5 0x300c0d1837b0542 0x3f34322857b213e) (w 0x2084762804d0bf6 0x1e841e488371f76 0x2aac2f282f701fa 0x15641ab80111a16)) (q (w 0x5e0008999002a 0x2f7401587491b2d 0x5c324851f0922 0xbdc762804d08ca) (w 0x4468580150bca 0x44cc855906ae 0x7347e640179126 0xbdc762801716ea))))))))) (q (q (q (q (q (q (w 0x4468580150bca 0x44cc855906ae 0x235200bc87d10a6 0x17e42bd886f1a06) (w 0x126424a86490056 0xe4a00cc5e50ab2 0x3f4c601849f0546 0x17ec2ff8fcd0c8a)) (q (w 0x3eec00b801916ea 0x2084429887d1126 0x1bb418a8865106e 0x4c001877f009a) (w 0x3f43d08f170792 0xbdc76288b91556 0x4468580150bca 0x44cc855906ae))) (q (q (w 0x26dc36a901a8027 0x229c234869b1ba2 0xc54009882110fa 0xbdc76288b91182) (w 0x4468580150792 0xc376835701ce 0x44cc85e50ab2 0x11a45af89ac8023)) (q (w 0x400a89990a86 0x25d421f89528027 0x38b400889290026 0x542a1873308d2) (w 0x1c4cc85590bca 0xd3c49440118002 0x1c00180111342 0x450c7aa83b28027)))) (q (q (q (w 0x4b9200bc5c10f16 0x24fc3158ac91d72 0x3ac00789ad12a6 0x134001878b0a86) (w 0x17044cc855914a2 0x268400980150012 0x1d12007c0010022 0x144bb839d1f4a)) (q (w 0x170400780030f16 0x6600889a10012 0x92455f812b1289 0x6e00089a11332) (w 0x254c251812b2149 0x130c440861f10ae 0x17e4289854519ee 0x6c33186691eaa))) (q (q (w 0x11a439980150ab2 0x17bc00980190d36 0x1e2c2ed8c191332 0x268400485c10006) (w 0x108200dc0010022 0x2cb49228cf714ba 0x239447580fd13ba 0x338c16e82f7157e)) (q (w 0x15643a3812b003e 0x541e480030f16 0x444d080090b82 0x44cc84690e66) (w 0x26b400980190d36 0x187400b40138036 0x9242e0878b0cc6 0x5e1248c9320ee))))) (q (q (q (q (w 0x105c4a981d7127e 0x26640098975073a 0x3c00a80030f16 0x444d080090b82) (w 0x263c007c0190002 0x80405089ac8023 0x442e18093030a 0xbdc07a8009051a)) (q (w 0x4e00089990bca 0x4c00cd24d131d 0x240078003051a 0x338c5ac80a48027) (w 0x15644d68b010c02 0xbdc08580fd0792 0x400389990bca 0x1bb42a180370a86))) (q (q (w 0x4c17b800f0006 0x6e00089990bca 0x6600c839d12e9 0xbdc00d8543006e) (w 0x3c37680150026 0x2400189a10bca 0x3ca009c0011332 0x41dc5c68de70266)) (q (w 0x2af488190950bf2 0xd5c13b92d3126e 0xe048b8845f12da 0x1c4cc855901d2) (w 0x1bb4007816d0002 0xd3c2e0878b0c82 0x6e00980030012 0x26c48b8839d0081)))) (q (q (q (w 0x3c37680051322 0x24009834f0f16 0x449a00ec01b0006 0xd5c00580a31146) (w 0x4c0018009069e 0x1d1c00d8559003e 0x41ba00fc0011332 0x176c2f984c30fb6)) (q (w 0x24d4124909505e6 0xf242e0801f19f2 0x7400089990036 0x448b8839d0a96) (w 0x2400180130f16 0x12846f38958803b 0xbcc2f985f90986 0x251412490951cba))) (q (q (w 0x26642ac897b14a2 0x152c00d85c10002 0x1e2c0089171073a 0x7400480030026) (w 0x17043c580168023 0x64528893e802f 0x4c00d8011002e 0xc2ac800f0012)) (q (w 0x4542007c0011332 0x16744cc4011869e 0x3d4a009c00f0002 0x411e8e5d03f6) (w 0x1e2c007859b000a 0x6e001854b0d56 0x44cc91a1001d 0x29c47b8d94803b)))))) (q (q (q (q (w 0x396438a86b50d86 0x1d1c491831b0a96 0xc7448f859f200e 0x24bc00e878b0e8a) (w 0x1c4cc80051256 0x54007859b0002 0xc00880030552 0x1e00780011332)) (q (w 0x3c05185670015 0x26b40038015001a 0x51471582b28017 0x161ce8005047a) (w 0x2ac42ed8c191215 0x1d14002894d0fb6 0x163c5896f073a 0x1f6c49a85db2129))) (q (q (w 0x6c1ce894919ae 0x1c2cd8005150e 0x541e4859f0012 0x3c2ce89a10f16) (w 0x2c00180011332 0x25ec1ce8a86800b 0x26840058005132a 0xc004859f0b3a)) (q (w 0x1600780011332 0x4007859f1331 0x5744708952800f 0x26641e4898f2356) (w 0x4c4d08017002a 0xc00480050002 0x240038019000e 0x3000a)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h50 h64 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4001 u50 50) u114 114)
  have u81 := (R (R Z4002 u50 50) u114 114)
  have u26 := (R (R (R Z4042 u50 50) u90 90) u114 114)
  have u33 := (R (R Z4087 u50 50) u114 114)
  have u97 := (R (R Z4088 u50 50) u114 114)
  have u42 := (R (R (R Z4116 u50 50) u106 106) u114 114)
  have u53 := (R (R Z4142 u50 50) u114 114)
  have u117 := (R (R Z4143 u50 50) u114 114)
  have u62 := (R (R (R Z4146 u50 50) u114 114) u126 126)
  have good : Claims4 f s2351710 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3515,(R u1 Z3 1),(R u1 Z3 1)⟩,Z777,Z1577,Z2388⟩,⟨⟨Z178,Z3721,Z178,Z178⟩,(R Z957 u17 17),Z1801,Z2619⟩,⟨⟨(R u42 Z472 42),Z3895,(R u42 Z472 42),(R u42 Z472 42)⟩,(R u21 Z1142 21),(R u101 Z1986 101),(R Z2885 u64 64)⟩,⟨⟨Z615,Z4070,Z615,Z615⟩,Z1372,Z2193,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R u1 Z45 1),(R u1 Z45 1)⟩,Z793,Z1599,Z2413⟩,⟨⟨Z262,Z3773,Z262,Z262⟩,Z992,Z1842,(R u124 Z2678 124)⟩,⟨⟨Z519,Z3925,Z519,Z519⟩,Z1191,Z2023,(R u57 Z2924 57)⟩,⟨⟨Z671,(R (R Z4133 u50 50) u114 114),Z671,Z671⟩,(R u124 Z1438 124),(R u42 Z2227 42),Z3325⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R u1 Z104 1),(R u1 Z104 1)⟩,Z812,Z1642,Z2435⟩,⟨⟨Z353,Z3821,Z353,Z353⟩,Z1041,(R u101 Z1895 101),(R (R (R Z2804 u114 114) u117 117) u126 126)⟩,⟨⟨Z542,Z3954,Z542,Z542⟩,Z1219,Z2049,(R u124 Z3095 124)⟩,⟨Z720,(R u62 Z1504 62),(R u124 Z2268 124),Z3424⟩⟩,⟨⟨⟨Z151,Z3665,Z151,Z151⟩,(R u26 Z897 26),(R (R (R Z1763 u97 97) u106 106) u114 114),Z2483⟩,⟨⟨Z405,Z3866,Z405,Z405⟩,(R u21 Z1085 21),(R u101 Z1938 101),Z2849⟩,⟨⟨Z562,Z4024,Z562,Z562⟩,(R u26 Z1294 26),(R u57 Z2080 57),(R Z3232 u64 64)⟩,⟨Z756,Z1556,(R u62 (R u42 Z2335 42) 62),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R u65 Z21 65),(R u65 Z21 65)⟩,Z781,Z1584,Z2394⟩,⟨⟨Z182,Z3737,Z182,Z182⟩,Z969,(R Z1813 u97 97),Z2639⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z3903,(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,(R u85 Z1158 85),(R u101 Z1996 101),Z2893⟩,⟨⟨Z621,Z4078,Z621,Z621⟩,(R Z1388 u89 89),Z2203,Z3300⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3579,(R u65 Z66 65),(R u65 Z66 65)⟩,Z797,Z1606,Z2417⟩,⟨⟨Z287,Z3787,Z287,Z287⟩,(R Z1013 u28 28),Z1854,Z2683⟩,⟨⟨Z524,(R (R Z3932 u50 50) u114 114),Z524,Z524⟩,Z1197,Z2028,(R u57 Z2928 57)⟩,⟨⟨Z696,(R (R Z4141 u50 50) u114 114),Z696,Z696⟩,Z1447,(R u42 Z2234 42),Z3331⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R u65 Z118 65),(R u65 Z118 65)⟩,Z816,Z1654,(R Z2456 u64 64)⟩,⟨⟨Z371,Z3827,Z371,Z371⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1908 37),Z2813⟩,⟨⟨Z546,Z3965,Z546,Z546⟩,Z1224,Z2053,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z724,(R u62 (R u26 Z1513 26) 62),(R u37 Z2278 37),Z3433⟩⟩,⟨⟨⟨Z159,Z3680,Z159,Z159⟩,(R (R (R Z933 u81 81) u90 90) u114 114),Z1773,Z2487⟩,⟨⟨(R u1 Z421 1),Z3875,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1105 85),Z1957,(R Z2856 u117 117)⟩,⟨⟨Z570,Z4030,Z570,Z570⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R u42 Z2138 42) u58 58),(R Z3236 u64 64)⟩,⟨Z763,Z1560,(R u62 Z2343 62),Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3546,(R u1 Z36 1),(R u1 Z36 1)⟩,Z785,Z1588,Z2400⟩,⟨⟨Z186,Z3758,Z186,Z186⟩,Z980,Z1819,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z3910 u50 50) u114 114),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,(R u85 Z1168 85),Z2009,Z2908⟩,⟨⟨(R Z642 u5 5),Z4107,(R Z642 u5 5),(R Z642 u5 5)⟩,(R (R Z1393 u89 89) u123 123),(R Z2218 u105 105),Z3310⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3611,(R u65 Z70 65),(R u65 Z70 65)⟩,Z804,(R (R Z1628 u28 28) u64 64),Z2424⟩,⟨⟨(R Z298 u69 69),Z3794,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1023,Z1866,(R u124 Z2693 124)⟩,⟨⟨Z530,Z3940,Z530,Z530⟩,Z1202,Z2034,(R u57 Z3012 57)⟩,⟨⟨Z705,Z4153,Z705,Z705⟩,(R u21 Z1467 21),Z2254,Z3341⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3652,(R u65 Z128 65),(R u65 Z128 65)⟩,Z820,Z1658,(R Z2460 u64 64)⟩,⟨⟨Z392,Z3831,Z392,Z392⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1913 37),Z2824⟩,⟨⟨Z551,Z3972,Z551,Z551⟩,Z1228,Z2057,(R u62 Z3167 62)⟩,⟨Z731,(R u62 (R u26 Z1518 26) 62),Z2299,Z3439⟩⟩,⟨⟨⟨Z163,Z3708,Z163,Z163⟩,Z942,Z1784,Z2600⟩,⟨⟨(R u65 Z443 65),Z3879,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1110 85),(R u37 Z1961 37),Z2862⟩,⟨⟨(R Z589 u28 28),Z4055,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1353,(R (R u42 Z2143 42) u58 58),Z3247⟩,⟨Z768,Z1565,Z2359,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3568,(R u1 Z41 1),(R u1 Z41 1)⟩,Z789,Z1595,Z2406⟩,⟨⟨Z191,Z3762,Z191,Z191⟩,(R Z985 u81 81),Z1824,Z2654⟩,⟨⟨Z515,Z3918,Z515,Z515⟩,Z1180,Z2018,(R u57 Z2919 57)⟩,⟨⟨Z648,(R (R Z4125 u50 50) u114 114),Z648,Z648⟩,Z1428,(R (R Z2222 u105 105) u123 123),Z3319⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R u1 Z91 1),(R u1 Z91 1)⟩,Z808,(R (R Z1632 u28 28) u64 64),Z2428⟩,⟨⟨Z334,Z3813,Z334,Z334⟩,Z1037,Z1870,(R u62 Z2768 62)⟩,⟨⟨Z534,Z3949,Z534,Z534⟩,Z1215,Z2045,(R u124 (R u122 Z3090 122) 124)⟩,⟨Z716,(R u85 Z1487 85),Z2258,Z3372⟩⟩,⟨⟨⟨Z141,Z3658,Z141,Z141⟩,Z824,(R (R Z1735 u33 33) u50 50),Z2469⟩,⟨⟨Z401,Z3840,Z401,Z401⟩,(R u21 Z1080 21),(R u101 Z1934 101),Z2837⟩,⟨⟨Z557,Z3980,Z557,Z557⟩,(R u57 (R u26 Z1242 26) 57),(R u57 (R u42 Z2067 42) 57),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨Z740,(R (R Z1548 u90 90) u126 126),(R (R Z2325 u105 105) u125 125),Z3447⟩⟩,⟨⟨⟨Z174,Z3715,Z174,Z174⟩,Z946,Z1796,Z2613⟩,⟨⟨(R u42 Z463 42),Z3883,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u21 Z1130 21),(R u37 Z1972 37),Z2875⟩,⟨⟨Z598,Z4061,Z598,Z598⟩,(R Z1364 u28 28),Z2179,(R (R Z3260 u123 123) u125 125)⟩,⟨Z772,Z1571,Z2382,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R u1 Z5 1),(R u1 Z5 1)⟩,Z778,Z1580,Z2389⟩,⟨⟨Z179,Z3722,Z179,Z179⟩,(R Z959 u17 17),Z1808,Z2626⟩,⟨⟨(R u26 Z473 26),Z3896,(R u26 Z473 26),(R u26 Z473 26)⟩,(R u21 Z1144 21),(R u101 Z1987 101),Z2888⟩,⟨⟨Z616,(R (R Z4071 u50 50) u114 114),Z616,Z616⟩,Z1373,Z2194,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R u65 Z63 65),(R u65 Z63 65)⟩,Z794,Z1600,Z2414⟩,⟨⟨(R Z270 u5 5),Z3774,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1005,Z1843,Z2679⟩,⟨⟨Z520,Z3928,Z520,Z520⟩,Z1193,Z2024,(R u57 Z2925 57)⟩,⟨⟨Z677,Z4134,Z677,Z677⟩,(R u124 Z1439 124),Z2228,Z3326⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,Z813,Z1643,Z2439⟩,⟨⟨Z359,Z3823,Z359,Z359⟩,(R u21 Z1044 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2806⟩,⟨⟨Z543,Z3957,Z543,Z543⟩,Z1221,Z2050,(R u124 Z3097 124)⟩,⟨Z721,(R u62 (R u26 Z1507 26) 62),(R u124 Z2269 124),Z3427⟩⟩,⟨⟨⟨Z155,Z3666,Z155,Z155⟩,(R u26 Z900 26),Z1765,Z2484⟩,⟨⟨Z406,Z3868,Z406,Z406⟩,(R u21 Z1086 21),(R u101 Z1939 101),Z2850⟩,⟨⟨Z563,Z4025,Z563,Z563⟩,(R u26 Z1305 26),(R u42 Z2124 42),(R Z3233 u64 64)⟩,⟨Z757,Z1557,(R u42 Z2340 42),Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,Z782,Z1585,Z2395⟩,⟨⟨Z183,Z3752,Z183,Z183⟩,Z970,(R Z1814 u97 97),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u42 (R u26 Z479 26) 42),Z3906,(R u42 (R u26 Z479 26) 42),(R u42 (R u26 Z479 26) 42)⟩,(R u85 Z1159 85),(R u101 Z1997 101),Z2894⟩,⟨⟨Z622,Z4104,Z622,Z622⟩,(R (R Z1389 u89 89) u123 123),Z2205,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R u65 Z67 65),(R u65 Z67 65)⟩,Z798,Z1609,Z2418⟩,⟨⟨Z288,Z3789,Z288,Z288⟩,(R Z1014 u28 28),Z1859,(R u124 Z2690 124)⟩,⟨⟨Z525,Z3933,Z525,Z525⟩,Z1199,Z2029,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z697,(R (R Z4144 u50 50) u114 114),Z697,Z697⟩,(R u21 Z1449 21),(R u42 Z2236 42),Z3333⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3645,(R u65 Z125 65),(R u65 Z125 65)⟩,Z817,Z1655,Z2457⟩,⟨⟨Z378,Z3828,Z378,Z378⟩,(R u85 Z1060 85),(R u37 Z1910 37),Z2814⟩,⟨⟨Z547,Z3966,Z547,Z547⟩,Z1225,Z2054,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z725,(R u62 Z1515 62),(R u37 Z2287 37),Z3434⟩⟩,⟨⟨⟨Z160,Z3684,Z160,Z160⟩,(R (R (R Z934 u81 81) u90 90) u114 114),Z1774,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53)⟩,⟨⟨Z429,Z3876,Z429,Z429⟩,(R u85 Z1106 85),Z1958,(R Z2858 u117 117)⟩,⟨⟨(R Z586 u28 28),Z4033,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R u26 Z1313 26) u58 58),(R (R u42 Z2140 42) u58 58),Z3237⟩,⟨Z764,Z1561,(R u62 Z2345 62),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3563,(R u1 Z37 1),(R u1 Z37 1)⟩,Z786,Z1589,Z2401⟩,⟨⟨Z187,Z3759,Z187,Z187⟩,Z982,Z1820,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3911,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,(R u85 Z1169 85),Z2011,Z2909⟩,⟨⟨(R Z644 u5 5),Z4110,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1425,(R (R Z2219 u105 105) u123 123),(R Z3314 u126 126)⟩⟩,⟨⟨⟨Z87,Z3613,Z87,Z87⟩,Z805,(R (R Z1629 u28 28) u64 64),Z2425⟩,⟨⟨Z305,Z3795,Z305,Z305⟩,Z1025,Z1867,(R Z2696 u114 114)⟩,⟨⟨Z531,Z3943,Z531,Z531⟩,Z1203,Z2042,(R u57 Z3013 57)⟩,⟨⟨Z707,Z4164,Z707,Z707⟩,Z1470,(R u124 Z2255 124),Z3351⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3653,(R u65 Z129 65),(R u65 Z129 65)⟩,Z821,Z1712,(R Z2461 u64 64)⟩,⟨⟨Z395,Z3832,Z395,Z395⟩,Z1076,(R u37 Z1915 37),(R Z2829 u53 53)⟩,⟨⟨Z554,(R (R Z3973 u50 50) u114 114),Z554,Z554⟩,Z1230,Z2058,(R u62 Z3178 62)⟩,⟨Z734,(R u62 (R u26 Z1519 26) 62),(R u101 Z2304 101),Z3443⟩⟩,⟨⟨⟨Z164,Z3710,Z164,Z164⟩,Z943,Z1785,Z2604⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3880,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1111 85),(R u37 Z1969 37),Z2863⟩,⟨⟨(R Z590 u28 28),Z4056,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1358,Z2170,Z3257⟩,⟨Z769,Z1566,Z2370,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3569,(R u1 Z42 1),(R u1 Z42 1)⟩,Z790,Z1596,Z2409⟩,⟨⟨Z192,Z3763,Z192,Z192⟩,(R Z988 u81 81),Z1834,Z2657⟩,⟨⟨Z516,Z3919,Z516,Z516⟩,Z1182,Z2019,(R u57 Z2921 57)⟩,⟨⟨Z651,Z4126,Z651,Z651⟩,(R u124 Z1429 124),Z2223,Z3321⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,(R u1 Z92 1),(R u1 Z92 1)⟩,Z809,Z1637,Z2429⟩,⟨⟨Z335,Z3816,Z335,Z335⟩,Z1038,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2776 u50 50) u53 53)⟩,⟨⟨Z538,Z3951,Z538,Z538⟩,Z1216,Z2046,(R u124 (R u122 Z3091 122) 124)⟩,⟨Z717,(R (R Z1496 u89 89) u125 125),(R u124 Z2259 124),Z3375⟩⟩,⟨⟨⟨Z146,Z3660,Z146,Z146⟩,Z825,Z1751,Z2471⟩,⟨⟨Z402,Z3841,Z402,Z402⟩,(R u21 Z1081 21),(R u101 Z1935 101),Z2838⟩,⟨⟨Z558,Z4018,Z558,Z558⟩,(R u57 (R u26 Z1245 26) 57),(R u57 (R u42 Z2070 42) 57),(R u62 (R Z3183 u58 58) 62)⟩,⟨Z743,(R (R Z1551 u90 90) u126 126),Z2329,Z3454⟩⟩,⟨⟨⟨Z175,Z3716,Z175,Z175⟩,Z953,Z1797,Z2615⟩,⟨⟨(R u26 Z465 26),Z3884,(R u26 Z465 26),(R u26 Z465 26)⟩,(R u21 Z1131 21),(R u37 Z1974 37),(R Z2880 u64 64)⟩,⟨⟨Z612,Z4064,Z612,Z612⟩,(R Z1365 u28 28),Z2188,(R Z3261 u125 125)⟩,⟨Z773,Z1572,Z2383,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3519,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z779,Z1582,Z2390⟩,⟨⟨Z180,Z3724,Z180,Z180⟩,(R Z962 u17 17),Z1809,Z2627⟩,⟨⟨(R u42 Z474 42),Z3897,(R u42 Z474 42),(R u42 Z474 42)⟩,(R u85 Z1156 85),(R u101 Z1988 101),Z2889⟩,⟨⟨Z617,Z4072,Z617,Z617⟩,Z1375,Z2195,Z3298⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3577,(R u65 Z64 65),(R u65 Z64 65)⟩,Z795,Z1601,Z2415⟩,⟨⟨Z284,Z3784,Z284,Z284⟩,(R Z1010 u28 28),Z1844,(R u124 Z2681 124)⟩,⟨⟨Z521,Z3930,Z521,Z521⟩,Z1195,Z2025,(R u57 Z2926 57)⟩,⟨⟨Z684,Z4137,Z684,Z684⟩,(R u124 Z1440 124),Z2230,Z3327⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R u65 Z116 65),(R u65 Z116 65)⟩,Z814,Z1649,Z2444⟩,⟨⟨Z365,Z3825,Z365,Z365⟩,(R u21 Z1046 21),Z1905,Z2811⟩,⟨⟨Z544,Z3960,Z544,Z544⟩,Z1222,Z2051,(R u124 (R Z3103 u123 123) 124)⟩,⟨Z722,(R u26 Z1511 26),(R Z2271 u106 106),Z3428⟩⟩,⟨⟨⟨Z156,Z3668,Z156,Z156⟩,(R (R Z906 u17 17) u50 50),Z1770,Z2485⟩,⟨⟨(R u1 Z408 1),Z3873,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1103 85),(R u101 Z1940 101),Z2852⟩,⟨⟨Z565,(R (R Z4026 u50 50) u114 114),Z565,Z565⟩,(R (R (R u26 Z1310 26) u28 28) u58 58),(R u42 Z2126 42),(R Z3234 u64 64)⟩,⟨Z759,Z1558,(R u62 (R u42 Z2341 42) 62),Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3525,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z783,Z1586,Z2398⟩,⟨⟨Z184,Z3753,Z184,Z184⟩,Z971,(R Z1817 u97 97),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z486,Z3908,Z486,Z486⟩,(R u85 Z1166 85),(R u101 Z1998 101),Z2906⟩,⟨⟨(R Z639 u5 5),Z4105,(R Z639 u5 5),(R Z639 u5 5)⟩,(R (R Z1390 u89 89) u123 123),Z2214,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3608,(R u65 Z68 65),(R u65 Z68 65)⟩,Z799,Z1614,Z2420⟩,⟨⟨Z291,Z3791,Z291,Z291⟩,(R Z1015 u28 28),Z1862,(R u124 Z2691 124)⟩,⟨⟨Z528,Z3936,Z528,Z528⟩,Z1200,Z2030,(R u57 Z3010 57)⟩,⟨⟨Z698,(R (R Z4147 u50 50) u114 114),Z698,Z698⟩,(R u21 Z1456 21),(R u42 Z2238 42),Z3337⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R u65 Z126 65),(R u65 Z126 65)⟩,Z818,Z1656,(R Z2458 u64 64)⟩,⟨⟨Z382,Z3829,Z382,Z382⟩,(R u85 Z1062 85),(R u37 Z1911 37),Z2815⟩,⟨⟨Z548,Z3969,Z548,Z548⟩,Z1226,Z2055,(R u57 Z3117 57)⟩,⟨Z727,(R u62 Z1516 62),(R u37 Z2291 37),Z3436⟩⟩,⟨⟨⟨Z161,Z3689,Z161,Z161⟩,Z936,Z1775,Z2594⟩,⟨⟨(R u65 Z434 65),Z3877,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1107 85),(R u37 Z1959 37),Z2859⟩,⟨⟨Z587,Z4050,Z587,Z587⟩,(R (R (R u26 Z1314 26) u28 28) u58 58),(R (R u42 Z2141 42) u58 58),Z3245⟩,⟨Z765,Z1562,(R u62 (R u42 Z2346 42) 62),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3564,(R u1 Z38 1),(R u1 Z38 1)⟩,Z787,Z1591,Z2402⟩,⟨⟨Z188,Z3760,Z188,Z188⟩,(R Z983 u81 81),Z1821,Z2647⟩,⟨⟨Z512,Z3914,Z512,Z512⟩,(R u85 Z1170 85),Z2016,Z2910⟩,⟨⟨Z645,Z4113,Z645,Z645⟩,Z1426,(R (R Z2220 u105 105) u123 123),Z3317⟩⟩,⟨⟨⟨Z88,Z3614,Z88,Z88⟩,Z806,(R Z1630 u64 64),Z2426⟩,⟨⟨Z309,Z3800,Z309,Z309⟩,Z1032,Z1868,Z2753⟩,⟨⟨Z532,Z3945,Z532,Z532⟩,Z1205,Z2043,(R u57 Z3014 57)⟩,⟨Z708,(R u85 Z1475 85),Z2256,Z3352⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3654,(R u65 Z130 65),(R u65 Z130 65)⟩,Z822,(R u42 Z1723 42),Z2462⟩,⟨⟨Z396,Z3833,Z396,Z396⟩,(R u21 Z1077 21),(R u101 Z1932 101),(R Z2830 u53 53)⟩,⟨⟨Z555,Z3974,Z555,Z555⟩,Z1231,Z2060,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨Z736,Z1529,(R u101 Z2311 101),Z3445⟩⟩,⟨⟨⟨Z172,Z3712,Z172,Z172⟩,Z944,(R Z1787 u33 33),Z2606⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,(R u85 Z1112 85),(R u37 Z1970 37),Z2871⟩,⟨⟨(R Z591 u28 28),(R (R Z4057 u50 50) u114 114),(R Z591 u28 28),(R Z591 u28 28)⟩,(R Z1362 u28 28),Z2175,(R (R Z3258 u123 123) u125 125)⟩,⟨Z770,Z1569,(R (R Z2376 u106 106) u126 126),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3570,(R u1 Z43 1),(R u1 Z43 1)⟩,Z791,Z1597,Z2411⟩,⟨⟨Z193,Z3764,Z193,Z193⟩,Z989,Z1839,Z2666⟩,⟨⟨Z517,Z3922,Z517,Z517⟩,Z1187,Z2020,(R u57 Z2922 57)⟩,⟨⟨(R Z669 u69 69),Z4129,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u124 Z1430 124),(R u42 Z2224 42),Z3322⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,(R u1 Z102 1),(R u1 Z102 1)⟩,Z810,Z1638,Z2432⟩,⟨⟨(R Z349 u69 69),Z3817,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1039,(R u101 Z1889 101),Z2795⟩,⟨⟨Z539,Z3952,Z539,Z539⟩,Z1217,Z2047,(R u124 (R u122 Z3093 122) 124)⟩,⟨Z718,Z1500,(R u124 Z2266 124),Z3395⟩⟩,⟨⟨⟨Z149,Z3661,Z149,Z149⟩,Z883,(R (R (R Z1759 u97 97) u106 106) u114 114),Z2481⟩,⟨⟨Z403,Z3854,Z403,Z403⟩,(R u21 Z1082 21),(R u101 Z1936 101),Z2840⟩,⟨⟨Z559,Z4019,Z559,Z559⟩,(R u57 Z1248 57),(R u57 (R u42 Z2074 42) 57),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨Z751,Z1553,(R u42 Z2330 42),Z3456⟩⟩,⟨⟨⟨Z176,Z3718,Z176,Z176⟩,Z954,Z1799,Z2616⟩,⟨⟨(R u42 (R u26 Z469 26) 42),Z3885,(R u42 (R u26 Z469 26) 42),(R u42 (R u26 Z469 26) 42)⟩,(R u21 Z1133 21),Z1983,(R Z2881 u64 64)⟩,⟨⟨Z613,Z4067,Z613,Z613⟩,(R Z1366 u28 28),Z2191,(R (R Z3263 u123 123) u125 125)⟩,⟨Z774,Z1573,Z2385,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,Z780,Z1583,Z2392⟩,⟨⟨Z181,Z3735,Z181,Z181⟩,Z967,Z1811,Z2630⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z3902,(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,(R u85 Z1157 85),(R u101 Z1995 101),Z2892⟩,⟨⟨Z618,Z4075,Z618,Z618⟩,Z1384,Z2201,Z3299⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,(R u65 Z65 65),(R u65 Z65 65)⟩,Z796,Z1605,Z2416⟩,⟨⟨Z285,Z3786,Z285,Z285⟩,(R Z1011 u28 28),Z1853,(R u124 Z2682 124)⟩,⟨⟨Z522,Z3931,Z522,Z522⟩,Z1196,Z2026,(R u57 Z2927 57)⟩,⟨⟨Z694,Z4140,Z694,Z694⟩,(R Z1441 u90 90),Z2232,Z3328⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R u65 Z117 65),(R u65 Z117 65)⟩,Z815,Z1653,Z2450⟩,⟨⟨Z370,Z3826,Z370,Z370⟩,(R u21 Z1050 21),(R u37 Z1907 37),Z2812⟩,⟨⟨Z545,Z3963,Z545,Z545⟩,Z1223,Z2052,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z723,(R u26 Z1512 26),Z2276,Z3432⟩⟩,⟨⟨⟨Z158,Z3670,Z158,Z158⟩,Z921,Z1771,Z2486⟩,⟨⟨(R u1 Z411 1),Z3874,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R Z2855 u117 117)⟩,⟨⟨Z566,Z4027,Z566,Z566⟩,(R (R (R u26 Z1311 26) u28 28) u58 58),(R u42 Z2130 42),(R Z3235 u64 64)⟩,⟨Z760,Z1559,(R u42 Z2342 42),Z3473⟩⟩⟩,⟨⟨⟨⟨Z35,Z3545,Z35,Z35⟩,Z784,Z1587,Z2399⟩,⟨⟨Z185,Z3756,Z185,Z185⟩,Z972,Z1818,(R Z2643 u113 113)⟩,⟨⟨Z496,Z3909,Z496,Z496⟩,(R u85 Z1167 85),(R u101 Z2000 101),Z2907⟩,⟨⟨(R Z640 u5 5),(R (R Z4106 u50 50) u114 114),(R Z640 u5 5),(R Z640 u5 5)⟩,(R (R Z1391 u89 89) u123 123),(R (R Z2217 u105 105) u123 123),(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3610,(R u65 Z69 65),(R u65 Z69 65)⟩,Z801,(R Z1627 u28 28),Z2421⟩,⟨⟨Z293,Z3792,Z293,Z293⟩,Z1020,Z1865,Z2692⟩,⟨⟨Z529,Z3939,Z529,Z529⟩,Z1201,Z2031,(R u57 Z3011 57)⟩,⟨⟨Z699,Z4150,Z699,Z699⟩,(R u21 Z1461 21),Z2241,Z3339⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R u65 Z127 65),(R u65 Z127 65)⟩,Z819,Z1657,(R Z2459 u64 64)⟩,⟨⟨Z391,Z3830,Z391,Z391⟩,(R u85 Z1066 85),(R u37 Z1912 37),Z2823⟩,⟨⟨Z550,Z3971,Z550,Z550⟩,Z1227,Z2056,(R u57 Z3118 57)⟩,⟨Z730,(R u26 Z1517 26),(R u37 Z2296 37),Z3437⟩⟩,⟨⟨⟨Z162,Z3707,Z162,Z162⟩,Z941,Z1782,Z2598⟩,⟨⟨(R u65 Z437 65),Z3878,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1109 85),(R u37 Z1960 37),Z2860⟩,⟨⟨(R Z588 u28 28),Z4053,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1341,(R (R u42 Z2142 42) u58 58),Z3246⟩,⟨Z767,Z1563,(R u62 (R u42 Z2348 42) 62),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3566,(R u1 Z39 1),(R u1 Z39 1)⟩,Z788,Z1592,Z2404⟩,⟨⟨Z190,Z3761,Z190,Z190⟩,(R Z984 u81 81),Z1822,Z2653⟩,⟨⟨Z513,Z3917,Z513,Z513⟩,(R u85 Z1171 85),Z2017,Z2911⟩,⟨⟨Z647,Z4124,Z647,Z647⟩,(R u124 Z1427 124),(R Z2221 u123 123),Z3318⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R u1 Z90 1),(R u1 Z90 1)⟩,Z807,(R (R Z1631 u28 28) u64 64),Z2427⟩,⟨⟨Z331,Z3810,Z331,Z331⟩,Z1036,Z1869,(R u62 Z2767 62)⟩,⟨⟨Z533,Z3946,Z533,Z533⟩,Z1213,Z2044,(R u57 Z3015 57)⟩,⟨Z715,(R u85 Z1481 85),(R u124 Z2257 124),Z3357⟩⟩,⟨⟨⟨Z139,Z3656,Z139,Z139⟩,Z823,(R u42 Z1727 42),Z2468⟩,⟨⟨Z400,Z3835,Z400,Z400⟩,(R u21 Z1078 21),(R u101 Z1933 101),(R Z2832 u53 53)⟩,⟨⟨Z556,Z3977,Z556,Z556⟩,(R u57 (R u26 Z1239 26) 57),Z2061,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨Z737,Z1540,(R u101 Z2317 101),Z3446⟩⟩,⟨⟨⟨Z173,Z3713,Z173,Z173⟩,Z945,(R Z1788 u33 33),Z2607⟩,⟨⟨(R u26 Z462 26),Z3882,(R u26 Z462 26),(R u26 Z462 26)⟩,Z1128,(R u37 Z1971 37),Z2872⟩,⟨⟨Z597,Z4058,Z597,Z597⟩,(R Z1363 u28 28),Z2177,(R (R Z3259 u123 123) u125 125)⟩,⟨Z771,Z1570,(R (R Z2380 u106 106) u126 126),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3572,(R u1 Z44 1),(R u1 Z44 1)⟩,Z792,Z1598,Z2412⟩,⟨⟨Z261,Z3769,Z261,Z261⟩,Z990,Z1840,(R (R Z2671 u50 50) u60 60)⟩,⟨⟨Z518,Z3924,Z518,Z518⟩,Z1189,Z2022,(R u57 Z2923 57)⟩,⟨⟨(R Z670 u69 69),Z4132,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1437,(R u42 Z2225 42),Z3323⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3619,(R u1 Z103 1),(R u1 Z103 1)⟩,Z811,Z1641,Z2434⟩,⟨⟨(R Z352 u69 69),Z3820,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1040,(R u101 Z1891 101),(R (R (R Z2801 u114 114) u117 117) u126 126)⟩,⟨⟨Z541,(R (R Z3953 u50 50) u114 114),Z541,Z541⟩,Z1218,Z2048,(R u124 (R u122 Z3094 122) 124)⟩,⟨Z719,(R u26 Z1501 26),Z2267,Z3401⟩⟩,⟨⟨⟨Z150,Z3663,Z150,Z150⟩,(R u26 Z894 26),(R (R (R Z1762 u97 97) u106 106) u114 114),Z2482⟩,⟨⟨Z404,Z3861,Z404,Z404⟩,(R u21 Z1083 21),(R u101 Z1937 101),Z2841⟩,⟨⟨Z560,Z4022,Z560,Z560⟩,(R u57 Z1251 57),(R u57 Z2076 57),Z3211⟩,⟨Z754,Z1554,(R u62 Z2332 62),Z3458⟩⟩,⟨⟨⟨Z177,Z3719,Z177,Z177⟩,Z956,Z1800,Z2618⟩,⟨⟨(R u26 Z471 26),Z3886,(R u26 Z471 26),(R u26 Z471 26)⟩,(R u21 Z1140 21),(R u101 Z1985 101),(R Z2884 u64 64)⟩,⟨⟨Z614,Z4069,Z614,Z614⟩,Z1367,Z2192,(R u124 Z3295 124)⟩,⟨Z775,Z1574,Z2387,Z3514⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
