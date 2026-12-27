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
private def s2351010 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094058517) (lf 61029808365639) (lf 123155772080156)) (node (lf 6493974569610265067656) (lf 1581121) (lf 1007735) (lf 6493974569610265067656)) (node (lf 120407194837147) (lf 13893165199) (lf 3178765) (lf 120407194837147)) (node (lf 100616656707719) (lf 123709622395033) (lf 3408231) (lf 100616656707719))) (node (node (lf 1543577607) (lf 4362526761) (lf 62129453998121) (lf 1376296)) (node (lf 172037) (lf 1630279) (lf 2105561) (lf 172037)) (node (lf 34636831121431) (lf 123709085556937) (lf 3244331) (lf 34636831121431)) (node (lf 1433773) (lf 761933) (lf 3506547) (lf 1433773))) (node (node (lf 84122371432583) (lf 499757) (lf 15906472108) (lf 131954281152576)) (node (lf 100615582834835) (lf 1035945575865442438) (lf 14093884496544365527102) (lf 100615582834835)) (node (lf 53328528793625) (lf 1761367) (lf 3424585) (lf 53328528793625)) (node (lf 7449485359) (lf 69825364418591) (lf 3506559) (lf 7449485359))) (node (node (lf 42333143965709) (lf 106115691405471) (lf 1144046262788145326) (lf 139653010145376)) (node (lf 7896026202252887867526) (lf 1794255) (lf 17248952513) (lf 7896026202252887867526)) (node (lf 123708011454623) (lf 5973401673) (lf 3424599) (lf 123708011454623)) (node (lf 62126769446929) (lf 9371954918371161194702) (lf 92369177608216) (lf 62126769446929)))) (node (node (node (lf 1204357) (lf 4228309015) (lf 108203214755541699262988326) (lf 139648446742556)) (node (lf 7674638256168252833928) (lf 141300197744817) (lf 1007715) (lf 7674638256168252833928)) (node (lf 33537051025429) (lf 1712209) (lf 3408153) (lf 33537051025429)) (node (lf 819750800968704134) (lf 104576584825608357357961242) (lf 3178861) (lf 819750800968704134))) (node (node (lf 11208302727) (lf 335897) (lf 15638257833) (lf 109963377180726)) (node (lf 1237015) (lf 47833655336967) (lf 1007675) (lf 1237015)) (node (lf 122608365609119) (lf 132506252353737) (lf 3506485) (lf 122608365609119)) (node (lf 7315267629) (lf 123160135155916) (lf 3219847) (lf 7315267629))) (node (node (lf 84122371432581) (lf 106115557073053) (lf 62129856897071) (lf 1638472)) (node (lf 118208171548823) (lf 99135754527527676485877768) (lf 141304358756543) (lf 118208171548823)) (node (lf 53328528777233) (lf 103367511405016791359471638) (lf 3260747) (lf 53328528777233)) (node (lf 12819243183) (lf 123710025162959) (lf 86871082516496) (lf 12819243183))) (node (node (lf 95118293082253) (lf 140200686117047) (lf 62129856946257) (lf 131956831289446)) (node (lf 119307817394327) (lf 14832771277) (lf 3187075) (lf 119307817394327)) (node (lf 106113677893777) (lf 48934106505241) (lf 3391835) (lf 106113677893777)) (node (lf 132504104607919) (lf 12986944728738600452128) (lf 117657945423896) (lf 132504104607919)))) (node (node (node (lf 2483134469) (lf 93696104730988573316399126) (lf 131407143297191) (lf 117658348077086)) (node (lf 10403094675) (lf 1153027620231151776) (lf 811059) (lf 10403094675)) (node (lf 103914386186381) (lf 62128917192781) (lf 3293467) (lf 103914386186381)) (node (lf 2751782921) (lf 1810525) (lf 3342703) (lf 2751782921))) (node (node (lf 13355901063) (lf 12819325083) (lf 132506789159081) (lf 126456051843126)) (node (lf 47832447000599) (lf 12027736546106405347334) (lf 208915397443644) (lf 47832447000599)) (node (lf 7010483411371519295630) (lf 679955) (lf 3506497) (lf 7010483411371519295630)) (node (lf 12685025453) (lf 53332690001999) (lf 3441021) (lf 12685025453))) (node (node (lf 110512261111941) (lf 69823350956087) (lf 69826438291503) (lf 123159664394326)) (node (lf 100615985488019) (lf 119311039013001) (lf 1153061708313116862) (lf 100615985488019)) (node (lf 53330676293649) (lf 119311441649815) (lf 3375445) (lf 53330676293649)) (node (lf 16040452263) (lf 140202833862815) (lf 109960827043856) (lf 16040452263))) (node (node (lf 96217938927759) (lf 105015911309471) (lf 132507192107217) (lf 96217938927759)) (node (lf 972865490711134344) (lf 7449747535) (lf 3293443) (lf 972865490711134344)) (node (lf 8264866511433774596240) (lf 53332287234073) (lf 3408225) (lf 8264866511433774596240)) (node (lf 132504104607917) (lf 141302345490641) (lf 131951596797976) (lf 132504104607917)))) (node (node (node (lf 13221568645) (lf 12282282134) (lf 1908841) (lf 131951999451166)) (node (lf 172051) (lf 5167980613) (lf 8523800663) (lf 172051)) (node (lf 8117288054694580748428) (lf 62128917192721) (lf 3309861) (lf 8117288054694580748428)) (node (lf 1044928033423917192) (lf 794717) (lf 3457393) (lf 1044928033423917192))) (node (node (lf 40133852209159) (lf 4094124061) (lf 7584194637) (lf 117660629778496)) (node (lf 47832447049751) (lf 118210990497927) (lf 2089087) (lf 47832447049751)) (node (lf 1318945) (lf 1531274456747098132) (lf 3342661) (lf 1318945)) (node (lf 12684992653) (lf 53332689936415) (lf 3359103) (lf 12684992653))) (node (node (lf 110512261243017) (lf 69823216672815) (lf 140203907735727) (lf 139652339056726)) (node (lf 118208171532423) (lf 8560262142083443769480) (lf 17249067201) (lf 118208171532423)) (node (lf 88521357598865) (lf 122060287959190) (lf 3490133) (lf 88521357598865)) (node (lf 8781505959783715618958) (lf 140202699579599) (lf 131951059927056) (lf 8781505959783715618958))) (node (node (lf 1187857) (lf 140200551833775) (lf 8892402629997261095088) (lf 1187857)) (node (lf 10404224882845128286226) (lf 16040730831) (lf 3449251) (lf 10404224882845128286226)) (node (lf 1368103) (lf 14564384969) (lf 3514795) (lf 1368103)) (node (lf 8855234388183685070992) (lf 9445746396616225063072) (lf 100066027552796) (lf 8855234388183685070992))))) (node (node (node (node (lf 155653) (lf 499733) (lf 61029808365607) (lf 1277980)) (node (lf 7674566190327676371080) (lf 35738356260897) (lf 974947) (lf 7674566190327676371080)) (node (lf 120407060603027) (lf 16040845519) (lf 3326221) (lf 120407060603027)) (node (lf 127005875314855) (lf 15101272217) (lf 3424615) (lf 127005875314855))) (node (node (lf 2617434119) (lf 4362526745) (lf 16175145191) (lf 131952670539816)) (node (lf 86321931657363) (lf 47834058006599) (lf 17181769944) (lf 86321931657363)) (node (lf 52228882915351) (lf 132505178579145) (lf 3309867) (lf 52228882915351)) (node (lf 1532077) (lf 761885) (lf 3252619) (lf 1532077))) (node (node (lf 92919001325703) (lf 499741) (lf 1957999) (lf 139650862661696)) (node (lf 118207768879251) (lf 1646665) (lf 14093884494345342271550) (lf 118207768879251)) (node (lf 53328528793617) (lf 103367511432038939215151174) (lf 3457353) (lf 53328528793617)) (node (lf 7449468967) (lf 69825364353055) (lf 3539327) (lf 7449468967))) (node (node (lf 9887797121270329483268) (lf 140200686117051) (lf 1144045712428351662) (lf 1884262)) (node (lf 1253401) (lf 14631420108) (lf 17248821441) (lf 1253401)) (node (lf 88521223381137) (lf 5973401625) (lf 3473751) (lf 88521223381137)) (node (lf 106114751783081) (lf 1843297) (lf 100065759117336) (lf 106114751783081)))) (node (node (node (lf 1204359) (lf 3691307031) (lf 108203214782563847118569510) (lf 100066161770526)) (node (lf 1543675923) (lf 141300197744801) (lf 1007699) (lf 1543675923)) (node (lf 85837127663781805736280084) (lf 53331750412361) (lf 3473689) (lf 85837127663781805736280084)) (node (lf 1035923583082487942) (lf 14967087323) (lf 3309933) (lf 1035923583082487942))) (node (node (lf 13355786375) (lf 4228358203) (lf 128108608430249) (lf 117659958689846)) (node (lf 47830433718291) (lf 56629748359175) (lf 8523833435) (lf 47830433718291)) (node (lf 105014032031887) (lf 132505178546321) (lf 3506487) (lf 105014032031887)) (node (lf 3020201997) (lf 1826911) (lf 3375485) (lf 3020201997))) (node (node (lf 110510650499205) (lf 105565801365676) (lf 69826572574799) (lf 126457259802696)) (node (lf 100615582834823) (lf 99135754527527676485861384) (lf 140754603065566) (lf 100615582834823)) (node (lf 53330676293661) (lf 103367511432038939215052822) (lf 3293515) (lf 53330676293661)) (node (lf 16040468655) (lf 140202833862871) (lf 92368640737296) (lf 16040468655))) (node (node (lf 112710479126669) (lf 106115691307167) (lf 62129722695761) (lf 139653412798566)) (node (lf 720660063086346376) (lf 15906513101) (lf 3195139) (lf 720660063086346376)) (node (lf 123708011454621) (lf 6510288969) (lf 3440987) (lf 123708011454621)) (node (lf 106114751766697) (lf 12986944728738332016672) (lf 123155503644696) (lf 106114751766697)))) (node (node (node (lf 4630683653) (lf 104465886920854) (lf 130857454854342) (lf 123155906297886)) (node (lf 10403111059) (lf 1153027620231053472) (lf 679987) (lf 10403111059)) (node (lf 121506572181645) (lf 62128917192777) (lf 3440925) (lf 121506572181645)) (node (lf 128104447402121) (lf 6510321755) (lf 3375473) (lf 128104447402121))) (node (node (lf 13356032135) (lf 104466222637210) (lf 15638012073) (lf 131953610063926)) (node (lf 47830836371475) (lf 118211393167559) (lf 208915397312572) (lf 47830836371475)) (node (lf 8191075032088930599054) (lf 6107619411) (lf 3547567) (lf 8191075032088930599054)) (node (lf 11879686285) (lf 69825498701911) (lf 3473789) (lf 11879686285))) (node (node (lf 92919001391241) (lf 69823350956063) (lf 13503521126143398363182) (lf 1753174)) (node (lf 118208171532435) (lf 8560262142083443769540) (lf 140203706269886) (lf 118208171532435)) (node (lf 88521357631641) (lf 122609976533143) (lf 3391829) (lf 88521357631641)) (node (lf 12819226767) (lf 140202699612375) (lf 123154966773776) (lf 12819226767))) (node (node (lf 113810124972175) (lf 140200551866551) (lf 132507192074417) (lf 113810124972175)) (node (lf 972865490711117960) (lf 100949364644900102929432590) (lf 3326211) (lf 972865490711117960)) (node (lf 1315075283132653572) (lf 123709622509769) (lf 3440993) (lf 1315075283132653572)) (node (lf 106114751733905) (lf 141302345490593) (lf 139648178307096) (lf 106114751733905)))) (node (node (node (lf 11074117765) (lf 532535) (lf 62129454243913) (lf 139648580960286)) (node (lf 1946361877) (lf 4899512325) (lf 8523800631) (lf 1946361877)) (node (lf 8117414157133615939732) (lf 123709085573321) (lf 3227943) (lf 8117414157133615939732)) (node (lf 1044931881915957384) (lf 6510321693) (lf 3482023) (lf 1044931881915957384))) (node (node (lf 40133852209157) (lf 4362575901) (lf 7584194605) (lf 123158187999296)) (node (lf 47832446984199) (lf 127008023109831) (lf 14093884496544902529118) (lf 47832446984199)) (node (lf 18144022470673) (lf 1531272257321074708) (lf 3342663) (lf 18144022470673)) (node (lf 15906349229) (lf 69825498701855) (lf 3383707) (lf 15906349229))) (node (node (lf 7379454313395251101828) (lf 69823216672799) (lf 140203773452495) (lf 1835104)) (node (lf 118209782210711) (lf 8560262142083443753096) (lf 141304358904001) (lf 118209782210711)) (node (lf 106113677910169) (lf 118761685827734) (lf 3539285) (lf 106113677910169)) (node (lf 1450033) (lf 122609976598687) (lf 139647641436176) (lf 1450033))) (node (node (lf 97316511015053) (lf 140200551833759) (lf 9445818464107209818288) (lf 97316511015053)) (node (lf 10404369013426501148690) (lf 14027448463) (lf 3514795) (lf 10404369013426501148690)) (node (lf 56628540137479) (lf 119311441666201) (lf 3228003) (lf 56628540137479)) (node (lf 450611) (lf 23757373539) (lf 105563585773596) (lf 450611))))) (node (node (node (node (lf 141838207991812) (lf 1387141673934684180) (lf 108203214782563847118798918) (lf 126454307012636)) (node (lf 7674638256168252850316) (lf 4362592289) (lf 974931) (lf 7674638256168252850316)) (node (lf 981886983952621714) (lf 16040714383) (lf 3211543) (lf 981886983952621714)) (node (lf 127004935774343) (lf 14564270233) (lf 3457383) (lf 127004935774343))) (node (node (lf 4764917767) (lf 532521) (lf 132506789404873) (lf 139649252048936)) (node (lf 86321931657349) (lf 56630151028807) (lf 1040507) (lf 86321931657349)) (node (lf 88521357615255) (lf 114912724066449) (lf 3326251) (lf 88521357615255)) (node (lf 1532079) (lf 123709890977949) (lf 3449251) (lf 1532079))) (node (node (lf 110511187370119) (lf 4094009373) (lf 69826572574823) (lf 117661166649416)) (node (lf 87421443301511) (lf 99135754527527676485877828) (lf 115457101795695841518534718) (lf 87421443301511)) (node (lf 53330676293663) (lf 103366625961301253300994070) (lf 3162443) (lf 53330676293663)) (node (lf 7449600047) (lf 123710025195735) (lf 83572547584016) (lf 7449600047))) (node (node (lf 86321394720901) (lf 106115691372719) (lf 1974385) (lf 1966192)) (node (lf 18143619768341) (lf 7315497029) (lf 1157564758318907584) (lf 18143619768341)) (node (lf 106113677893785) (lf 53332287348809) (lf 3490135) (lf 106113677893785)) (node (lf 132503030849705) (lf 12986944728738600517712) (lf 105563317338136) (lf 132503030849705)))) (node (node (node (lf 9798992004) (lf 34638307680279) (lf 131407277777063) (lf 105563719991326)) (node (lf 1812111379) (lf 869299194305052832) (lf 1007667) (lf 1812111379)) (node (lf 85837127663780156267462668) (lf 62128917192783) (lf 3522841) (lf 85837127663780156267462668)) (node (lf 1035927981531652230) (lf 14967070875) (lf 3342701) (lf 1035927981531652230))) (node (node (lf 11208351879) (lf 12819341499) (lf 16175145161) (lf 123157516910646)) (node (lf 17044108140551) (lf 56630687948871) (lf 8523833403) (lf 17044108140551)) (node (lf 122606218076303) (lf 712787) (lf 3522871) (lf 122606218076303)) (node (lf 7315365933) (lf 53332690034775) (lf 3391869) (lf 7315365933))) (node (node (lf 92919001325701) (lf 103916332482716) (lf 69826572574767) (lf 131954818023496)) (node (lf 118207768879239) (lf 119310502125705) (lf 140754603065534) (lf 118207768879239)) (node (lf 53328528744465) (lf 122610110881991) (lf 3342667) (lf 53328528744465)) (node (lf 12819226791) (lf 123710025162911) (lf 100065222246416) (lf 12819226791))) (node (node (lf 43432789811215) (lf 140200686117039) (lf 13577312605488510992464) (lf 139654083887216)) (node (lf 972865490711134356) (lf 15906480325) (lf 3227907) (lf 972865490711134356)) (node (lf 106113677861009) (lf 6510288921) (lf 3318163) (lf 106113677861009)) (node (lf 132503030833321) (lf 12986944727638820388896) (lf 1245208) (lf 132503030833321)))) (node (node (node (lf 10000343173) (lf 12752183462) (lf 130857454854310) (lf 1294366)) (node (lf 84672462880915) (lf 1153027620096835744) (lf 13651140118577370775602) (lf 84672462880915)) (node (lf 121508719730829) (lf 53331750363153) (lf 3522845) (lf 121508719730829)) (node (lf 792726454291169416) (lf 6510321755) (lf 3408241) (lf 792726454291169416))) (node (node (lf 7305658333200028598407) (lf 1548349) (lf 1080992019110232232) (lf 139650191573046)) (node (lf 47832446984211) (lf 127007486189767) (lf 1711434935858593852) (lf 47832446984211)) (node (lf 8191210140627843104910) (lf 5839151123) (lf 3178821) (lf 8191210140627843104910)) (node (lf 12684992677) (lf 53332690001951) (lf 3506557) (lf 12684992677))) (node (node (lf 110511187435657) (lf 69823216705591) (lf 140203907735783) (lf 126458199326806)) (node (lf 118209782145171) (lf 8560226109437932765320) (lf 17249067249) (lf 118209782145171)) (node (lf 88521357631633) (lf 122060287959238) (lf 3424597) (lf 88521357631633)) (node (lf 16040583343) (lf 122610245099679) (lf 1179664) (lf 16040583343))) (node (node (lf 927837190414786694) (lf 140200551866527) (lf 141303419363537) (lf 927837190414786694)) (node (lf 32437673631771) (lf 14027448519) (lf 3350935) (lf 32437673631771)) (node (lf 95119098552453) (lf 15101272279) (lf 3473761) (lf 95119098552453)) (node (lf 132504104607913) (lf 9445746397716005191888) (lf 86871887822876) (lf 132504104607913)))) (node (node (node (lf 11074183301) (lf 450601) (lf 62129454243881) (lf 109962437656616)) (node (lf 204821) (lf 1459208065542299652) (lf 7986798679) (lf 204821)) (node (lf 8117414157133615890572) (lf 132505178595529) (lf 3309863) (lf 8117414157133615890572)) (node (lf 1044931881915941000) (lf 6510321741) (lf 3359091) (lf 1044931881915941000))) (node (node (lf 40134926016521) (lf 532541) (lf 1639371844329504812) (lf 1572928)) (node (lf 84022336846697872777953286) (lf 963883583378350214) (lf 14093884496544902529086) (lf 84022336846697872777953286)) (node (lf 35736342749213) (lf 1531274456344330260) (lf 3375433) (lf 35736342749213)) (node (lf 3288719399) (lf 69825364451415) (lf 3408255) (lf 3288719399))) (node (node (lf 1155085) (lf 69823216607263) (lf 140203773452463) (lf 126458870415456)) (node (lf 118209782145159) (lf 181425459019852) (lf 141304358772929) (lf 118209782145159)) (node (lf 123705863954585) (lf 1777753) (lf 3359063) (lf 123705863954585)) (node (lf 62126769446959) (lf 140202699579551) (lf 85772107743256) (lf 62126769446959))) (node (node (lf 97316510998665) (lf 140200551768223) (lf 9445818464106941382832) (lf 97316510998665)) (node (lf 87421711769747) (lf 14966972615) (lf 3547567) (lf 87421711769747)) (node (lf 10846928735012546469894) (lf 14564384921) (lf 3342691) (lf 10846928735012546469894)) (node (lf 3691405331) (lf 1892455) (lf 109961632350236) (lf 3691405331))))) (node (node (node (node (lf 1106053) (lf 1499191) (lf 108203214782563847118798886) (lf 131951865233436)) (node (lf 7674638256168252850312) (lf 11806208975238779502624) (lf 974899) (lf 7674638256168252850312)) (node (lf 1286173) (lf 8781650092566125265038) (lf 3227927) (lf 1286173)) (node (lf 127005875364007) (lf 1008925627905540248) (lf 3506535) (lf 127005875364007))) (node (node (lf 10134560903) (lf 532505) (lf 15638257865) (lf 105565330604086)) (node (lf 85771907383428) (lf 56630687899719) (lf 1007707) (lf 85771907383428)) (node (lf 122606352326807) (lf 132506252353741) (lf 3424565) (lf 122606352326807)) (node (lf 12483674284) (lf 123709890863261) (lf 3187075) (lf 12483674284))) (node (node (lf 110512261111943) (lf 106115557187741) (lf 62129856897103) (lf 123158724870216)) (node (lf 100615985504407) (lf 99135754527523827993837576) (lf 141304358887615) (lf 100615985504407)) (node (lf 53328528777241) (lf 103367511432038939215151126) (lf 3244363) (lf 53328528777241)) (node (lf 11879702695) (lf 123710025195679) (lf 85771570872336) (lf 11879702695))) (node (node (lf 95117487743109) (lf 106115691372703) (lf 62129856946281) (lf 2080894)) (node (lf 84628054144109948558278664) (lf 14027432133) (lf 3162371) (lf 84628054144109948558278664)) (node (lf 123705863938201) (lf 53332287348761) (lf 3539287) (lf 123705863938201)) (node (lf 106114751783057) (lf 12986944728738600517664) (lf 109961363914776) (lf 106114751783057)))) (node (node (node (lf 1089541) (lf 34638307581975) (lf 128108608413863) (lf 109961766567966)) (node (lf 10134659219) (lf 1153027620231151792) (lf 811091) (lf 10134659219)) (node (lf 85837127663781805736230924) (lf 53331750395977) (lf 3277083) (lf 85837127663781805736230924)) (node (lf 1384489) (lf 122060556427418) (lf 3285391) (lf 1384489))) (node (node (lf 11208417415) (lf 12685107355) (lf 16175145129) (lf 1490998)) (node (lf 47830836387863) (lf 56630687883271) (lf 208915397443676) (lf 47830836387863)) (node (lf 105014031999119) (lf 745555) (lf 3350935) (lf 105014031999119)) (node (lf 11879686309) (lf 69825498701915) (lf 3416479) (lf 11879686309))) (node (node (lf 110511187370117) (lf 1564735) (lf 69826438291535) (lf 139651399532616)) (node (lf 118209782161559) (lf 128106595147913) (lf 140754602934462) (lf 118209782161559)) (node (lf 53330676293657) (lf 122610110881943) (lf 3359055) (lf 53330676293657)) (node (lf 11745419407) (lf 123710025097375) (lf 105562780467216) (lf 11745419407))) (node (node (lf 87420906365063) (lf 140200686117023) (lf 13577312605488242360368) (lf 87420906365063)) (node (lf 972861642219094152) (lf 6376005711) (lf 3252619) (lf 972861642219094152)) (node (lf 123708011454617) (lf 5973286937) (lf 3375457) (lf 123708011454617)) (node (lf 106114751766673) (lf 123710025179297) (lf 126454038577176) (lf 106114751766673)))) (node (node (node (lf 11074084997) (lf 12752183446) (lf 127558852591782) (lf 126454441230366)) (node (lf 1220629) (lf 1613893) (lf 8523800679) (lf 1220629)) (node (lf 6936696433977169445004) (lf 62127843385361) (lf 3227941) (lf 6936696433977169445004)) (node (lf 1044931881915957412) (lf 761947) (lf 3441009) (lf 1044931881915957412))) (node (node (lf 1122313) (lf 499771) (lf 1941613) (lf 109964048269376)) (node (lf 47830836371463) (lf 127008023060679) (lf 208914457788476) (lf 47830836371463)) (node (lf 8191210140627843072142) (lf 1531274456747098180) (lf 3227973) (lf 8191210140627843072142)) (node (lf 15906218149) (lf 69825498701903) (lf 3539325) (lf 15906218149))) (node (node (lf 110512261177481) (lf 69823216705567) (lf 132507192058063) (lf 131955757547606)) (node (lf 100615985488007) (lf 8560262138234951729288) (lf 17249067233) (lf 100615985488007)) (node (lf 106113677910173) (lf 999917878962077846) (lf 3473749) (lf 106113677910173)) (node (lf 16040452239) (lf 140202699612319) (lf 126453501706256) (lf 16040452239))) (node (node (lf 927837191354310790) (lf 105015642808479) (lf 9445818464107210014896) (lf 927837191354310790)) (node (lf 50029859676187) (lf 14966989007) (lf 3416479) (lf 50029859676187)) (node (lf 11544076420) (lf 123709622509721) (lf 3490145) (lf 11544076420)) (node (lf 132504104607889) (lf 9445746397715736690848) (lf 92369446043676) (lf 132504104607889)))) (node (node (node (lf 13221666949) (lf 450585) (lf 57731273269289) (lf 117659019165736)) (node (lf 237589) (lf 13691822212) (lf 7986667575) (lf 237589)) (node (lf 1302559) (lf 132506252353743) (lf 3162411) (lf 1302559)) (node (lf 163831125229612) (lf 6510321693) (lf 3391859) (lf 163831125229612))) (node (node (lf 40134926082057) (lf 4362575901) (lf 132507057627309) (lf 126456722931776)) (node (lf 87421443301523) (lf 1035941177416278150) (lf 14093884496544902398014) (lf 87421443301523)) (node (lf 53328528793629) (lf 1531274456746983444) (lf 3408201) (lf 53328528793629)) (node (lf 4228259887) (lf 69825364418639) (lf 3441023) (lf 4228259887))) (node (node (lf 24740957921293) (lf 106115691405495) (lf 1080995317645164718) (lf 131956428636256)) (node (lf 7895918115861830975622) (lf 1695949) (lf 17248952545) (lf 7895918115861830975622)) (node (lf 106113677910161) (lf 6510288983) (lf 3408215) (lf 106113677910161)) (node (lf 62125695639569) (lf 140202699514015) (lf 86871619387416) (lf 62125695639569))) (node (node (lf 114908697043081) (lf 9371810785588751548590) (lf 9445818463007429755056) (lf 114908697043081)) (node (lf 102815008792731) (lf 16040714439) (lf 3383707) (lf 102815008792731)) (node (lf 100617059377319) (lf 15101272265) (lf 3359079) (lf 100617059377319)) (node (lf 417813) (lf 57731273482279) (lf 117658213859356) (lf 417813))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19be15383650685 0x19c615683b10685 0x12fa339c0490019 0x126c12d8675894a) (w 0x19e619683468cef 0x19ee257848b066d 0x98e131826d034d 0x19f6242848b097d)) (q (w 0x19fe022804f0019 0xd161a584850689 0x15721a5c3d906a9 0xeec33b46818b76) (w 0x1a162d785ac8d07 0x1a2625786878ae2 0x111425e468b87ce 0xcb41b083388d1b))) (q (q (w 0x1a4606483588d1f 0x16ac349c5bb0b71 0x12cc34bc4bf0d2b 0x129424c83c10d33) (w 0x2fc062800c8d37 0x12bc34285948d3b 0x574078459588da 0x98413581a68d3f)) (q (w 0x1a860ad80f084d7 0x1a8e1c283830c8d 0x1574352c5bb0aa1 0x5bc0ad86128d4f) (w 0x1aae13781308d53 0x16e4356c5bb0add 0x12521f5c3eb0d5f 0x133a2cec4ff0b3a)))) (q (q (q (w 0x1ace1ee86b184de 0x1ad62c2859b0ac5 0x60c35bc27b0425 0x1aee21984a28d73) (w 0x154a35ec27b042d 0x1b062b886bf8b5e 0xd0c356c6ad0ab9 0x1b160c184168d87)) (q (w 0x17a42f385e1056e 0x15da363c5e30bde 0x1af431346c98af2 0x10ac36346cb8c86) (w 0x17862f785e70bc2 0x1552363c2b706b5 0xf341ac46cd8b4a 0x1aae0ad86aa879b))) (q (q (w 0x17d2128c251097d 0x141405e46cf82ca 0x1b460a981308a0b 0x69a369c42d0945) (w 0x16ec2c946d583d6 0x148c2b6854a8b27 0x85a36bc19f05ba 0x9bc14946d9849e)) (q (w 0x13d429246db82b6 0x2e42fc4525833e 0xae615c835a8dbb 0x1b7e13381810425) (w 0xb62283c5a30a0d 0xfb2173c2d705ce 0x9cc0d346e18d82 0x1b96370833e8dc7))))) (q (q (q (q (w 0x672373c5790ab1 0x54c30946e983ea 0x16ec2bf46eb82ce 0x148e291819e8aff) (w 0x16e2376c39107f1 0xbfc23145938b26 0x40e081838e8ddf 0x32378c1f50525)) (q (w 0x11da379c0cd0186 0x1bd6218819d036e 0x32c37bc0c10019 0x10c40fa819a8df3) (w 0x1bf637c86348df7 0x194a37fc39f0965 0xdac3244701856e 0x1c161cc84b28e07))) (q (q (w 0x1c1e05280a30019 0x3ca380c7010e05 0x1be433f8709814a 0x28c33f470b8182) (w 0x19fe38580f101da 0xf82380c35f0e01 0x4c417e83e1871a 0x16942b0470b826e)) (q (w 0xd0c387c5bf0e1b 0x15cc2d285408e23 0x168c27645738592 0x1c5600285210e27) (w 0xb7400287130a8d 0x1a2634483e48e27 0x1c5e27b85ad0965 0xfb438cc6870965)))) (q (q (q (w 0x1c762d185468e37 0x126438fc3b30685 0x154c2d7853e8e43 0x1c9635784be8e47) (w 0x4dc099823104fd 0x13ce27a84f28463 0x13d62e086c907c9 0x16aa393c6830776)) (q (w 0x15e42b247298d02 0x19d2295c52b0e57 0x16fc1f384b30506 0x13fc27c856f0b56) (w 0x12641a1855d0ac2 0xa0e1cc84a5065a 0xce227fc23d0965 0xfb2396c39b013e))) (q (q (w 0x97c148472f8d0e 0x1cce36183e68e63 0x18aa39ac6c107cd 0xc4c1f6462b843e) (w 0x1ce619683388e6f 0xf9a39dc71907cd 0xd34265473d8d5a 0x13f4286434d8946)) (q (w 0x14361ea835889fb 0xa4c39fc24904d5 0x18ba3a0c157052a 0x1d160c18743843e) (w 0xce23a3c6cd0b61 0x15643a4c4b30916 0x14a427c84fb0b62 0x13b400244fb8a4e)))))) (q (q (q (q (q (w 0x155419c44ed89de 0xcb432944ef89f2 0xce4353871e89f3 0x17b2293c32d0932) (w 0x156631085298452 0x110238fc5ed0e8a 0xbae23b847d05d6 0x12ba2c8c5250b21)) (q (w 0x60c31042e585ca 0x1d2e11385ec8e8b 0x18f238ac715033d 0x1d3e333874d89b2) (w 0xce2290c521033d 0x18a23a8c4af0e8e 0xb7230ec61d0306 0x122c25945478a8e))) (q (q (w 0x154c2d683370ea7 0x166c2cc44f789ee 0x134a3aac5750b33 0x87c3134757839a) (w 0x166c2a14759844e 0x1742285c50b0a87 0x17ea3adc3130632 0x12fa0a7c14f028e)) (q (w 0x1afc284475d891a 0x13a427380048a13 0x13a613484cc89cf 0xa0a3afc4d90ccd) (w 0x142419c42838766 0x1d860af828c8a13 0x1cf61d9873d0e41 0x182a3b1c32d0e41)))) (q (q (q (w 0x9ec2694765815e 0x69c13a84d28ecf 0x187c11286388ed3 0x1dae02480828c3f) (w 0xcb41cd86e10e59 0x1c1c0a980ec8dc3 0x16ec2d587048edb 0x1d8c293855d0406)) (q (w 0xe641508667094a 0x6223b7c7010ca6 0x4c40e7807500a6 0x16bc2de84bf049e) (w 0x342d6849b0122 0x90c00a87050e9e 0x56c350860301da 0xcc250876d0502))) (q (q (w 0x1db610d863c8123 0x86c3a740918122 0xd641d58091094a 0x199a048c4a10192) (w 0x1c1c2e3474f894a 0x2a407880ed00a6 0x90c31081390286 0x14b438283e70422)) (q (w 0x16ec29985ab0ade 0x96c2dc85c3043a 0xcc0bc83bb0d06 0x185424d81fb0942) (w 0x2443a783990cce 0x1c7c380876f0576 0x8f40a2873a8123 0x246048862e8a5b))))) (q (q (q (q (w 0x19f407680970671 0x4a612783ab0252 0x155409483590c3d 0x16c42d785a50b7a) (w 0xe6414184b30b5a 0xa8431e8667047a 0x89431241298942 0x99c09484a50c86)) (q (w 0x114a094c0c7042e 0xbc423484538b22 0x12ec0d6823704ba 0x12bc25983e5097e) (w 0x16942d5856f0b7e 0xd142ae85610b76 0x194c1dd84a50932 0xe6406780a90542))) (q (q (w 0x90c09f873a84bb 0x3b40b2863c868b 0x14b41a286030e0e 0xeec25284a10732) (w 0x185433383fd04ba 0xcc04881830252 0x114a048c71f0e02 0x11a411b82f1038a)) (q (w 0xf9425d8675035a 0x15bc2df84af0966 0x15842dd85a50b56 0x129424c87630aba) (w 0x12c2094c3b30732 0xf9212ec43b0482 0x120436142f18d5a 0xed40a2852d07ce)))) (q (q (q (w 0x1c04150832d0c7a 0x194c1cc809109b2 0x12c6032876a88a7 0x4640d8822f0495) (w 0x3ca296c085023a 0x134a03ec07d0942 0x9ce0d2818904e6 0x92c08d80fd0c29)) (q (w 0x1f4043805304e6 0x12c4006852d00d2 0x17da03ec4d90e0e 0x1da2139c053044a) (w 0x21c04181c70366 0x1f4139c5f504e6 0x1732296c14b0272 0x164613d85618436))) (q (q (w 0x164409b80c70ac1 0xc041d4852d0b92 0xb7c17082fd05ea 0xf8c01982c3057a) (w 0x134a296c1510272 0x16407945618b22 0xe1433f4591870a 0x164411285ca8b5b)) (q (w 0xcc2e385d10e0e 0x5440a581390e3e 0x17d4383811a82a3 0x134c1eb838b071a) (w 0x92c043832505c6 0x6940e381cf039a 0x62208dc0550342 0xcc38385ad0b22))))))) (q (q (q (q (q (q (w 0xad408d86030313 0x46e38f84110066 0x3434e80fd0265 0xbf417a83010962) (w 0x46c15e860f0bfa 0x1044019852d02a2 0x1c7c04884d908a6 0xd220a8c14b0272)) (q (w 0x12cc24080f10152 0x16bc2d2855f0b62 0x46c39685530aaa 0xcb41cc87010542) (w 0x46e38f8055070a 0x1c7c08d81590c29 0x17d418986e08237 0x5640b186190c1e))) (q (q (w 0xc4c029862282c7 0x89402e861d0106 0x1694289810f0436 0x1cb404f86e10aaa) (w 0x17611e832d0732 0xbd417e803300f9 0x58c02e82730602 0xbf417a83010752)) (q (w 0x46c15e82df05c2 0x194c1f184110066 0x24426a84d908a6 0x54411e87010e3e) (w 0x17540f0828680bb 0x15e429884d3049e 0xe6418983ed0aee 0x86c112861c80fb)))) (q (q (q (w 0x8f4380841100fa 0xcc15e82fd0cca 0x20e10d863280fb 0x54c0c483ab0ead) (w 0x1cb424086070686 0x16d42a9855d0966 0x15bc2bc85af0b76 0xe6415085770ae2)) (q (w 0x9ec041411b865a 0x46c1f383ab09a6 0x46e11e83990c32 0xeac18c85610b91) (w 0xe642bb83e707da 0x86c0f085cc82c7 0x626127827b050e 0x62414381e10b91))) (q (q (w 0x1ccc1d584d3049e 0x14c42da84b30902 0x1f408d81630af2 0xa8411e815100ba) (w 0x194c19683990822 0x1c7c04884d508a6 0x14ac1a4405d8e02 0x18f203ec49f0422)) (q (w 0x17604884d900ba 0xd6208dc0c70d79 0x33c3174151819e 0x58e10d837d06b2) (w 0x132410d82170c5d 0x17431e816306a6 0x17638f809109b2 0xa841fe81290ca5))))) (q (q (q (q (w 0xbf4265866706fa 0x128c1be8385057a 0x1c04208840f0066 0x196a02ec05d0e3e) (w 0x132c17e82bd06fe 0x103c01984a3069a 0x246333805d0822 0x199c26b805d0cb5)) (q (w 0x54c2c840918122 0xf0412984be82c7 0x78606382168313 0x1a3c108c7470965) (w 0x92e121809f0746 0x9ce12d80b900f9 0xa1e20284890989 0xc061a4848f0809))) (q (q (w 0x98a192c3a30d1d 0xd36148829503de 0xce21c6c4450975 0x3dc36b43a98746) (w 0x164c23740f581ea 0x16fa229c4bb01ef 0x1c06f44b18b4a 0x6c40fc44c58012)) (q (w 0x7e614982910396 0xd6a269c3c506a9 0x1a9c19c452b81aa 0x9240d3452d8cf2) (w 0xf442674531848e 0x84610883388ac3 0xe9408245778746 0xa540d98117023a)))) (q (q (q (w 0x1424073410582d6 0x6ce365860c823b 0xd22284c4a50aed 0x2bc0d945938d6a) (w 0x26c28441b38152 0x172e0b582948b87 0x142e164850b01cd 0x17de01880330431)) (q (w 0x1b5a30ec2ff08c1 0x165a30fc44f08a2 0x7340c545978b4a 0x1896067835a8c47) (w 0x86410b85f70c45 0x29a311c0cf06b6 0xa407880ef02ce 0x7340c5800b000e))) (q (q (w 0xd2233fc219042e 0xa9c1b0868f0d4e 0x19da341c32d093a 0x161c20446778782) (w 0x12462b284910af2 0x138c25183830bd9 0xa5413285308d4f 0x14c439846c38526)) (q (w 0x1b0c0f881e9034e 0xd24248807c8d97 0x1d1c25a407d893a 0x12c625885828923) (w 0xd0c18483ab07ed 0xdc29f855f0592 0x2a42a980f10b5e 0xcb404f86830d1e)))))) (q (q (q (q (q (w 0x1a942dc43f786c2 0x114e2528452896b 0xa4414a81f104d5 0x16162cd85848b73) (w 0x1bb22cdc3a30d05 0x7fc164868f0612 0x168420484950322 0x15e429e85510b0e)) (q (w 0xd242ae85650b76 0xcb41538497094a 0x11cc149419186c2 0x6443338269099a) (w 0x188c33f86530152 0x10d40b784190c5e 0x64610e818f0586 0x62c0d3825f0429))) (q (q (w 0xfda0ffc1e903e2 0x7fc36186030746 0x19fc32980cb054e 0x644241862f0c46) (w 0x10d40b78419043a 0x63c1c184e30586 0x8a431e85ed0d4e 0x199421686488323)) (q (w 0x71c065818a83ff 0x1c221fbc215042e 0x874317404f809e 0x63c14983f70907) (w 0x1a6a1fbc4e302de 0x16b430182430746 0x9a433386530c2a 0x63c241862304ce)))) (q (q (q (w 0xfdc127838302de 0x6440ff8465086a 0x8a40c786a70bda 0x19d20c8c6630c7a) (w 0x8520ffc3ab049e 0xfde13484cd081a 0x129412585310c05 0x33c32486670ca6)) (q (w 0xa4410a8217030e 0x120c1fb842702de 0x61e27183830946 0x10360d381ef0d85) (w 0x33c1ad840f0431 0x15761258602881f 0x12943248653081a 0xa400a805a881b))) (q (q (w 0x159607880ed0432 0x4160d385310209 0x1294324855d0ca5 0x15e438381048af3) (w 0x10342b280c10196 0x99c0b7818f0cce 0xfdc213826504be 0x128c241840f030e)) (q (w 0x3b2082c38309c6 0x128a00ac0f1002a 0x103626f81878846 0x4160c881050c79) (w 0x9aa0c8c5970a81 0x103e148829503de 0x41611481050bd9 0x8ca2a0c25f034d))))) (q (q (q (q (w 0x1c3c33c456581fe 0x161e13482148af3 0x165e32b82a70c99 0x2e41e085790ced) (w 0x13cc0024579893e 0x43c02f80f489e7 0x1a0a02fc13b0216 0x2e430c40f58172)) (q (w 0x12640c445ad8c66 0xd0c091810a8cef 0x16bc2d2855f0a26 0x1a6a085c5530aaa) (w 0x9e4371412384a6 0x144e1d184b284f3 0xb222a9c1d10429 0xc5c222846f0322))) (q (q (w 0x5e412782128323 0x8fc1d181228aab 0x84c0e781368d4b 0x71c10941cf84ee) (w 0x62438783468dc7 0x62624c84a50782 0x170a376c4a50965 0x9ac1494701865a)) (q (w 0xd8433c470582c2 0x160e2d285828e1f 0x9322d2c09f0751 0xa4a126c1a1034a) (w 0x14b2371c2650dc6 0xc5c229452d865a 0xa9c1a1445383be 0x1b4e1bf86d28e3f)))) (q (q (q (w 0x14da082c2250209 0x14de14e82dd0e3a 0x1b7a369c4df0da5 0xd7c3b146df81ae) (w 0x19be24e866e8e3b 0x19c2398c4970d19 0x126c1284671893a 0x1d1e1bc82b884a3)) (q (w 0x149a37ac1ed0de9 0xd7c141452786be 0x6ce05881b28507 0x1c02370c35f0dc1) (w 0x57c207470186c6 0x4a61af8128881f 0xa1a1a2c39f0689 0x106c0c84287892e))) (q (q (w 0x13c627880048323 0x67a002c4eb0009 0x151416e419f8a3e 0x147e2a482dc89d7) (w 0xb722a2c54b05b9 0x153c17942dd8a9a 0x15262b4838885e7 0xfea1c4c56b0711)) (q (w 0x15f41fd454b8af6 0x15362cf849487f7 0xbca24ac5a10929 0x16bc2a442f38b76) (w 0x15362d7854c8a93 0x67a28ac5330a29 0x169c275419f8b4e 0x162d4800489d7)))))))) (q (q (q (q (q (q (q (w 0x146a28bc5a30a2d 0x168c2a5451b8b46 0x147e2c7851e8a67 0x13c2288c56d0a21) (w 0x15b42a244f18ada 0x140e29785028a8b 0x90c2d2810b0d05 0xe8c153832d013e)) (q (w 0x14be13c82168217 0x42a2a5c0cb0019 0xa4a085c361093a 0x7bc2a0454f84da) (w 0x150614a829103ce 0x1c4a2b4c3710e6d 0x69a2b5c331065e 0xb720f7c1ef03ce))) (q (q (w 0x252186c30d0622 0x57c2ea40d381a6 0x1abc1f3415f8c2a 0x15ee13382168adb) (w 0x15f631a826f0c15 0x15f413382690c35 0x1a4c33e83388afb 0xf9c2b8856f0d7e)) (q (w 0x167e03280888b1f 0x12e032804b0111 0x172212bc257097d 0xfb22d0c16902ae) (w 0x36415c45a38732 0xae625484b281b3 0x70425e42398472 0x9420441bf837e)))) (q (q (q (w 0x9a414740238046 0x16a625684bc8b4f 0x162e2a2858b0879 0x13022b9c57307d9) (w 0x133a260c4c30902 0x1332261c4db04c6 0x7c626d81f104c6 0xd5a291c2590a45)) (q (w 0x15b433a45af8542 0x16ee252873a8adb 0xebc2a2467d8776 0xebc2a34737876e) (w 0x36c35e474f876e 0x163e1cc858e8eaf 0x1d8e173829f05ad 0xb4a3b4c6c1067d))) (q (q (w 0xb4a00cc2d90032 0x1b0419c429f853e 0x75422f42d387ce 0xf9c35784ba8ed7) (w 0x1dc625284ba8edf 0x10523b9c09b0751 0x24625c84130122 0x165622284a50b29)) (q (w 0x14aa3bac2fd0581 0xafa295c623056e 0x3241e647778056 0x82c204437786ee) (w 0xf3634383e88417 0xfa61f386ad068d 0xd161dd84a50689 0x1de6052804901e5))))) (q (q (q (q (w 0x62a3bdc0710261 0x8541fb80cb03a2 0xfde27484a3042e 0x1ac23bec05d0431) (w 0x82425f46b189b2 0x127c3408693068e 0x12cc10183388413 0x129410485ab0aa2)) (q (w 0x8261af832d0732 0xafa281c50300c5 0x1dfe1ad835905fa 0x1040ac80c501e1) (w 0x111c15284048f03 0x1e1622284c08f07 0x1d56237875507d9 0x1e1e076802701e5))) (q (q (w 0x1e2639d848b07d1 0x1e2e27385350539 0x133a397c72f096d 0xa323c6c4d90756) (w 0x1364267478f8492 0x1c3e05c870e8f23 0x1052052c0a50019 0x1cca3c9c41300ba)) (q (w 0x126433a4795828a 0x154e0ea85528f2f 0x117a3ccc49d0cf1 0xc2423d479b8606) (w 0xd3c10b447b886e 0x1d021a7c269099e 0xf9a3cec24703de 0xe1c25147258e4a)))) (q (q (q (w 0x1ad635a84048f3f 0x14b21c6c4970719 0x1e7420747a18932 0x13440e58530881f) (w 0x1d040ab826f0522 0x1a042bf830089a3 0x1e760e3818a8603 0x12941d182430d31)) (q (w 0x1e8e02687088d33 0xcfa3d2c14707d9 0xfa204dc09b0736 0x1e9e05c83b5027e) (w 0xca6194837307e9 0xa7a031c50100c5 0xbf41ad429f8032 0xdb404d437386b2))) (q (q (w 0x14060a283e68137 0x9423d4c14107cd 0x138c2514251894a 0x7ec2a647ab8706) (w 0xd5401883588f5b 0x1ec6017835a8f5f 0x1dae265876b099d 0xb623d9c3b304a1)) (q (w 0xed41f347b580b2 0x1ede0c1819887cf 0x32c022c04501e1 0x1eee0c182188f73) (w 0x3c2312c02b0c49 0x1efe1c087bd80b2 0x1f06329849d0cc5 0x1b520e5c1cb08c1)))))) (q (q (q (q (q (w 0x4fc39a46d583c6 0x1b5a1cdc39b0e5a 0x39a39ac25504b2 0x70c0be47c3806e) (w 0x1dba0bec4050812 0x1f1e1cc87c5894a 0x13ca3c1c41b0f05 0xb8a3e4c0990142)) (q (w 0x1bfa18dc31b0642 0x12ca190c4a50486 0xc1422f46ff8482 0x8fc39d41d783ae) (w 0x60c10a4305873e 0x164e2c984088f97 0x37a2b9c3130ae5 0x3c206fc1810126))) (q (q (w 0x56c14841818c4a 0x12941d984ba8c4b 0x1ce61cc87388f9b 0xaf23e7c2690de1) (w 0xf9a3e8c41505fe 0x9a410b43e78282 0x108c22a80908fa7 0x1f5602680f288ab)) (q (w 0x11dc23f82f908c5 0x1dfe005877e8faf 0xc02104c3b30411 0x12643e64301893a) (w 0xb5c00f87628f9b 0x148430f8532803f 0x12ec0d681c50456 0x15242e084af0f2e)))) (q (q (q (w 0x157c39586850a9a 0x7f405a808d0cf2 0x148a046c32d0936 0x12bc3cb81ad0456) (w 0x157c39586850b82 0x12bc0d6852083fb 0x8ac12c859d0b56 0x153216bc49b041a)) (q (w 0xb5c25f85bd0402 0x7f41a182a707f6 0x2ec27684f109e6 0x42407c42d78936) (w 0x10f422585450712 0x8ac12c819f0b12 0x12bc3cb84bb035a 0x7f434285c10a22))) (q (q (w 0x19e42af872b0e1a 0xcb424d808d05ae 0xa6414d83610af2 0x13cc1fd859c811b) (w 0xaa415380b5041a 0x1a4c1a183470f2e 0xce207cc49b0d02 0x16ac2a884b3011a)) (q (w 0xcb41b0829b01f2 0x125429283fa811b 0x8341158259035a 0x1e5c25784b3054e) (w 0x1a4c2da8343068e 0xcdc2a886e70d02 0xcb41b0849b011a 0xcd40558348811b))))) (q (q (q (q (w 0x2ae24e82a706d2 0x101207cc27b099d 0x1c0534109854e 0xa9c1a4400b8016) (w 0xe5c19b40a7893a 0x6b6279878b05ba 0x1afc1d082e5066d 0xed432c41fd8d0a)) (q (w 0xecc30d420d8776 0x32106c20d0c22 0xc5432642d7817e 0x1ab433c42e58632) (w 0xda61cc835f07ca 0x161a1c4c26f0ac1 0xfac1c644958306 0x9c015835687d7))) (q (q (w 0x3de07b84c08a23 0x1d72158c53b0561 0x10a43314487890e 0x14ce11286208a47) (w 0x14ee1dd82530ce9 0x322a2c4290f25 0x16402685498efe 0x163a33ac37d0086)) (q (w 0x33c33a80ef012e 0x151432a85ef06fa 0x125c24c84c10886 0x5141dd853b044e) (w 0x1514318458f84a6 0x125c26084430b1e 0x94c1dd853b0936 0x109c3c945458a66)))) (q (q (q (w 0x125c2a286630e06 0x94c26084430a76 0xe64376453b8776 0x14ee29d85bd0d0a) (w 0x15160db81af08f1 0xe4e1d6839305a5 0x172a2c7c04301e1 0x5c0cb45cb8a62)) (q (w 0x19c04046758336 0xfea033c04903de 0x1c0e15382a90f92 0x151a002c0050a09) (w 0x1c4a282c3b1075a 0xe64280475d8532 0x1f6e1d987968fb3 0x23625283b30119))) (q (q (w 0x1f76078808f01e5 0x102a346c4a50d19 0x10ec36b45af8b5e 0x1f8626c84cc8fbf) (w 0xac23f1c2a70589 0x2d41a342b189e6 0x1f96082862089e7 0x1a7a3f3c0cf01e1)) (q (w 0x1fa602c8381018e 0x1fae2538397095d 0x1ec22b0c27b0ac1 0x112436b40338066) (w 0x85c26483588f63 0x5f4278851c8993 0x19bc247810889e3 0x1f342df870d0b06))))))) (q (q (q (q (q (q (w 0xf9228ec4970766 0xc4c1b287ed8766 0x125c388838c8fdf 0x123c2c181088e23) (w 0x125c1c687110b7e 0x3c22c1c2a7088a 0x113c25d47f18082 0x67c2c4444f876e)) (q (w 0x12ee252838c833f 0x11b623781a908d9 0x7f22c4c2670525 0x122420347f3865a) (w 0x1fd6222838d080f 0xf923fbc0bb09d9 0xdec3de47f98626 0x1ff605084ec8ff7))) (q (q (w 0xb8a3c5c78b066d 0x184a1d2c3a5074e 0x4c21d3c15702d6 0xa8c38947ff81fe) (w 0x9940d342a38536 0x12b412b426584be 0x1c0c255859c84af 0x26419682990546)) (q (w 0x1c0e03780348957 0x8ae256822b097d 0x12b61d083970a8d 0x18d433681650d95) (w 0x62a389c5f30c12 0x5742fa402d805a 0x200e13484ce9003 0x1802045c08b0009)))) (q (q (q (w 0x181a402c16502de 0x17d2403c64102ae 0xe9e1d3860102c2 0xa4414a81eb04c5) (w 0x202e04f88049013 0x203630a84d10c05 0x203e13186d50525 0x1b52367c15b0d9d)) (q (w 0x97e14a829104be 0x37a13ec27d034d 0x69c1198215024a 0x8c0be40df8a5e) (w 0x49611e84b68047 0xd220bec0530ba1 0x75c09b42338552 0x14be04e85f083af))) (q (q (w 0x204604e809f0bb9 0x8ca409c09d0bd9 0x200430048158176 0x92440746eb8dd6) (w 0x137626e8809048e 0x200636781530c19 0x8ca407c0ff034d 0x9c40d34233816e)) (q (w 0x7ac3c7481784ee 0x78c0f580de8f1f 0x22a06fc269051e 0xbfc265408b8142) (w 0x206605180ec8997 0x6cc40dc57d042d 0x3aa0d9c0af0152 0x9aa062c043018a))))) (q (q (q (q (w 0x1896312829503d6 0x1d7240ec3810f71 0x1bac075475d8536 0x12b2375c097013e) (w 0xcdc04c80a109da 0xfec2a6481f8676 0x19d40bb819687f7 0x208618e84628a9b)) (q (w 0x97c36181e30a61 0x1242411c16504bf 0x12462d283a30486 0x3b2412c38301d9) (w 0x105a413c0c702ba 0x105a3e8c4290fa2 0x1aea414c7d10bee 0x59c412482b86fe))) (q (q (w 0x5ac271825e904b 0x129411f857684bf 0x12c6258840a847f 0xb1a2bbc3850f79) (w 0xfa2163c543006e 0xfa23dec3b5028a 0x1d72416c0a90272 0x5a4146482f816a)) (q (w 0x20ce26f84a29063 0x1a541284835885e 0x2361cc808c84a3 0x246214845d0121) (w 0x117600680bf0c29 0x20de39983b50c29 0x1854062845d01d9 0x117602187d0818b)))) (q (q (q (w 0x29c16283ad105d 0x2054153866f0ce2 0x1e9a162c32d093e 0x1a4c39847a7893e) (w 0x2056222851c8e63 0x1f6157817b00f9 0x20be31f84d90cd5 0x1f7a41cc14107d1)) (q (w 0x6d414a47df8872 0x5da0b0c1610e0a 0x66c0d787d1000e 0xed441c483b8332) (w 0x20f61c188349073 0x20a241fc3850d75 0x116417548298306 0x20ea124c5310492))) (q (q (w 0x1e1c37b42eb88ba 0xe0c0b387a3104a 0x25c04f88130c06 0x1bde021800c88bb) (w 0x31406380a30d3e 0x3160b387a30c2a 0xcec1a182a30c91 0xe5c35f870d0f7e)) (q (w 0x16f42df80a90742 0x48c1e080b3016e 0x59c06286770312 0x180c25284990706) (w 0x1d2c062c32d047e 0x135c333845d047a 0x62610d862e8247 0x1f7400641238246)))))) (q (q (q (q (q (w 0x59c3d187b90547 0x1fa430a86a50c06 0x192410d80590c5e 0xd7426b86670bda) (w 0x48e091836106c6 0x1f42085c13d0215 0x205c10b413d8306 0x1efe240873a8cef)) (q (w 0x19e23dec7bd028a 0x199a394c6ed0e52 0xecc39447d1811a 0x20ee33387298732) (w 0x210624c849f0c69 0xe6430a83b50f79 0x8f419680c70cb6 0x58c2fc47bd8152))) (q (q (w 0x1ef40c441638c52 0x20ec32d47bd8246 0x1eec335483b847a 0x13ba421c499093a) (w 0x1bb401285b10116 0x8f419682830a76 0x196c333808b8732 0x38c10388431076)) (q (w 0x20ee10d863489df 0x1ca437682510115 0x38c11e883b0766 0x13bc32d88410732) (w 0x1922128c7bd0246 0xed428044ef8866 0x1e561da87948a03 0x198c15386bd0c2a)))) (q (q (q (w 0x20da41dc32d0f76 0x7c09c86bd0542 0xe1402c80ef01e2 0xcb441d84ef0c92) (w 0x1f02277c65b0732 0x1b2428086150d72 0x13bc24084b30b6a 0x8f41a0865b0732)) (q (w 0x48c3de82510312 0x8f4045872884a3 0x946128874a8117 0x63213cc2790429) (w 0x6740cc84ef838e 0x1a042a182c48d73 0x196a162c5510aae 0x48c128854386be))) (q (q (w 0x3405185fa8247 0x18dc00a80430496 0x1fa40ae869f104e 0x97439a84bc84a3) (w 0xef42d587f30b82 0xc042af872b077e 0x11140538583054e 0x12f212ec4a5065a)) (q (w 0x15fc349840b041e 0x2d43ae833b0aa2 0xa9c12e83bf077a 0x129419684450b06) (w 0x1bac1638556841f 0x2ec3ae820f103e 0x9741df83bd016a 0x127c1968583054e))))) (q (q (q (q (w 0x11ba107c579094a 0x48c31e42c783b6 0xcee32d84e30603 0x19da1dec2430b85) (w 0x12a205c2670f1e 0x67c21e404b83e6 0x19f4090869a833f 0xc4c178866e8d37)) (q (w 0x167e0f9859e85e3 0xc2402686070bb2 0x3404f81390286 0x14b41f483690c32) (w 0x2a406380cb0182 0x176234fc399065a 0x164407582e500a6 0xfa41b480970272))) (q (q (w 0x14e1cc832d0a5a 0x193429084510a39 0x25c050859109da 0x149c2bb859689db) (w 0x8dc120816509da 0x2cc05b869b0c0e 0x14c2bd8619068a 0xecc34f87bb0cd2)) (q (w 0x13641a085f10cda 0x1712029c39909c2 0xc4c18c85e70096 0xda440881390612) (w 0x17cc1d9852d07d2 0x1b7c06380d1001a 0x12e0548399065a 0x342e8804d0b3d)))) (q (q (q (w 0x32c06085910bfa 0x1f3423484ae8167 0x2cc2f984ed894a 0xc4c18c86850b82) (w 0x157c39581390612 0xfa41b48097013e 0x12c106852d0cf2 0xe6419683410152)) (q (w 0xed41d9881a8097 0x16440be40b3840e 0xe342f740eb81d6 0x3ac2f987bb094a) (w 0x4e418983190b82 0xfa41b480970e56 0xcb4059852d0cf2 0x12aa0bec39909b2))) (q (q (w 0x1c84119869b0402 0x185c417868f066e 0x15bc3dd86bf0d02 0xc4c17883e50ae2) (w 0xac2119c399065a 0x1cf43e383eb0896 0x183c1728143016e 0xe64196859101d6)) (q (w 0xa2c10b43eb894a 0x16441f5864e8517 0x25c04c80a10516 0x1d42145c4e109b2) (w 0xcb425287cd08d2 0xe143da44ab8732 0xc24255864f0866 0x15c41a183e50542))))))))) (q (q (q (q (q (q (q (q (w 0x154435f86810d26 0x15ec119828b0672 0xc0426c8123065a 0x6b2119c33b0732) (w 0x1fcc19c80990142 0xab42de80250d7e 0x17bc1c685830e22 0x8cc2f987bb094a)) (q (w 0x14c025817d0166 0xe6418084d9065a 0x824336404b8676 0xecc33340538c66) (w 0x1704276864e8167 0x4e418985910d0a 0xda404b855f0e56 0x2cc296867907d2))) (q (q (w 0x5f60548399065a 0x8262f182090be5 0x1384025805302fa 0x5f619d830109b2) (w 0x3aa059c4d90165 0x25c09c83130632 0xcb429683e906d2 0x23431742338732)) (q (w 0x10e435f878a8517 0xb941f286890ae2 0xe6404b80a101d6 0x12ac1f240eb8aee) (w 0x154435f86930ae2 0xda61cc832d0672 0x56c0b180bb01d5 0x27c04c8097065a)))) (q (q (q (w 0x59436e86ce81d7 0x27c05080eb07d6 0xa2c1b480970132 0x2cc3338233094a) (w 0xcec18084e109b2 0x12c029817d0412 0xc0427084d90676 0x14e24486b48097)) (q (w 0x2a4058840b0c65 0xc8429688070c0e 0x16d433686190766 0x2741cc83390dce) (w 0xecc1b440b3865a 0x53418c83ec81d7 0x2cc075866682c7 0xce435f857107ce))) (q (q (w 0x2ce04e832d0732 0xc0426c84e10096 0x852025c33b0246 0x50430d417d8512) (w 0x17cc068809d023a 0xdc01386fd001a 0x2a40be819b0cea 0x136431a88430306)) (q (w 0x20bc1cc84290c7a 0x12c24c849d093e 0x12e091832d0676 0x18f408ec4e30cb5) (w 0x12e091804b06be 0xf92091c15b0b11 0x11ea0bec3390d82 0x1f3425783e50886))))) (q (q (q (q (w 0x18f2104c4a50766 0xe0c2f68233844e 0x12942ae4289906a 0xc060c4863c8517) (w 0x31219dc83d0bd9 0x8f42f6866708ba 0xe0c0638250818b 0x31432185e5094a)) (q (w 0xda621484a284a3 0x128c2c184290c7d 0x18dc25283830782 0x190c2f2860d0c82) (w 0x20ac1448251018a 0x1f742a540c58096 0x30410c425181e2 0x9440218193001a))) (q (q (w 0x42c30181670f46 0xe0c25186150a46 0x3c40c982188513 0x20ac14486488327) (w 0x18f402585610bda 0x127c31840c5818a 0x3141804289893a 0x10a441440c5844e)) (q (w 0x316062863c8603 0x1e52045c4990115 0x198c3e08615054e 0x199c32483010236) (w 0x17b41cc808b107e 0x81c19683410cb6 0x8cc062863d0096 0x31641f86488117)))) (q (q (q (w 0x22c0c443e78bda 0x5bc0c9408b8c7a 0x15920c9c7ab0706 0x7ac36a826b048e) (w 0x5ac26e42478e82 0x102e298880887d7 0x11ee0b285310529 0xa4a205c1650815)) (q (w 0x12ae205826d03c6 0x14c405488110a59 0x200c06f82170756 0x37e1a087cf04d2) (w 0x200c274817f0f35 0x1e6c3c844dd8b0e 0x7ac0f182630fc2 0x154c18f846289db))) (q (q (w 0x66a28ec47708fe 0x14860c186c5059a 0x12e414084990165 0xcee19d865a8167) (w 0x16942a5c8230c05 0xed4337855f0d7e 0x192418086150cc6 0xd042f6883f0246)) (q (w 0x2340624123865a 0x7d4091862f0bda 0x59412488088ac3 0x2e4341809f0c06) (w 0x199c33186db0c2a 0xe1c1cc81f50c5e 0x10bc25183410586 0x9261f1804b0116)))))) (q (q (q (q (q (w 0xf9a2c4c4550ccd 0x48c2b085890492 0x22c02581f50676 0x148c054859a8493) (w 0x97c3d581930c06 0x196c2f683e708ba 0x974054820e8327 0x148c31785ed0cca)) (q (w 0x1a9c32d420f8932 0x64c124820f04bb 0x1852107c04b0116 0xe2404f83a301ea) (w 0x196c33383eb0c06 0x9740c985230c5e 0x22c02583e7041e 0x148c40a866481eb))) (q (q (w 0xe1c2a5862e8327 0x23412581930946 0x12941f183410586 0x924045804b07ce) (w 0x13b4091419381ea 0x2032091c3410602 0xb141d583b50b4a 0xc4c1cc832d05e2)) (q (w 0x166416386da841f 0x1cb43d385570c2a 0x244221840b0c06 0x83c29186630f26) (w 0x199c18981230c5e 0x924045832d0cca 0x64c16185ed0732 0x12c1f3804b01ea)))) (q (q (q (w 0x97c1de860281eb 0x22c32d8743065a 0x20ac324412381ea 0x18a2107c65b0327) (w 0x29a124c62d1056 0x18bc18086630366 0x16942a8821f0d02 0x196c33383eb0c06)) (q (w 0xb0c140832d0682 0x22c0258123041e 0x7d4104412381ea 0x15c42a886930166) (w 0xce437385b50d7e 0x2ce196809d0732 0x13a43e0855301bd 0x199c317849509ba))) (q (q (w 0x48c1cc80b3043e 0x12c1a080f501c6 0x594255408b8116 0xd8402583e68167) (w 0x672025c08b06c6 0x14c1a1408b80ae 0x126422282a70e22 0x37e23981f080a7)) (q (w 0x175430a840f0c05 0x48e114862081eb 0xf92084c49d0211 0x18402f41b38ae2) (w 0x5fc2a6405f821e 0x7c613a827c80c3 0x1ee400686fd1031 0x3c2104c635009e))))) (q (q (q (q (w 0xb5c076420f818e 0x1c7a13ac04f0f0e 0x111c3d8427d893a 0x31c0eb8766858b) (w 0x41c40041d784f6 0xb5e24b868c858f 0x189219dc497089d 0x10ac290434382b6)) (q (w 0xef60fa84ec8713 0xe4a03ec0bb00f9 0x125c3fa43938666 0x102e20d858287d7) (w 0x14a178c36505e1 0xd9c41c40538836 0x6b62b581ac881f 0xe4a033c16d00cd))) (q (q (w 0x2bc207439386be 0x10ae1c284a2881f 0x107e210841f0cd1 0xac622584450561) (w 0x10861b1835f0bd5 0x112e1af83610c8d 0x9e2227c09f0c09 0xbdc04342798306)) (q (w 0x1b1222ec073026e 0x4f6214813d0062 0x65c33a81b702ed 0x12560e481a688e7) (w 0x3440b81750f6d 0x69a255c0d701a2 0x203c09a44dd836a 0x76617c82f703b2)))) (q (q (q (w 0x13ca274c0b10ec9 0x440b94335866a 0x4c41f0813689db 0x18821f0c07108ba) (w 0x1074325445d843a 0x1f8220ec41f0c9a 0x51c2f7441f88be 0x484002445f8c0a)) (q (w 0x17740a485c4800b 0x102c24580528243 0x2d605a87f680a7 0x102e18e832305c5) (w 0x2ae15380ab09e1 0x2aa278c1f30ec1 0x179a055c6810afe 0xa3a279c36506ce))) (q (q (w 0xdf41ad45218a62 0x93c1d584c08a47 0x15ea260c21306b2 0x109c209454b81b6) (w 0xe7c121873a8aa7 0x5fc0fa85208aaf 0xc8c23185448a43 0xafa2a2c1a105be)) (q (w 0xd661ac835b07b6 0x115c1a885f70579 0xaf620a84170432 0x115e24d83c10e1d) (w 0x9fa2b0c7af057d 0x106c3f1427f83aa 0x37406a800c8ad7 0x14e1d9805281ab))))))) (q (q (q (q (q (q (w 0x103206ec77d0a45 0x138436545238706 0x14ee11e853a8b07 0x19fa2c1c1650b05) (w 0x1f7a2c4c383107a 0x14a2cdc4a9094e 0x14c4148405386ca 0x1eda2d2c16b0b3f)) (q (w 0x10bc37445c58852 0x10ae216842a8ba3 0x2643fe45dd89aa 0x10ae270842a8c4b) (w 0x16a233fc76907c9 0x9643ef425584aa 0xa6421c867a84b3 0x19ee271882a8b53))) (q (q (w 0x12ca344c37506a9 0xe842d44397872e 0x104c0e884608743 0xf143d745a9882e) (w 0xcdc391856a8d1b 0xa7a2b5c32d06c2 0x84214fc427056a 0x13ec102848d0926)) (q (w 0x8461af8500840b 0xec01c849d0155 0x6bc0db87d68157 0x79c29842b58342) (w 0x1c429884f0891b 0x6c0ba808104d6 0xd5200bc1f3002e 0x45a00dc4130606)))) (q (q (q (w 0x12da040c08f0126 0x1f52049c2450876 0x137c1fa4175803a 0xcc35c4245863e) (w 0x28c04a40338332 0xf840e387028607 0x16ea0e3c06f0e16 0xdb42d1431f8766)) (q (w 0xb7c17c829e87c3 0x133214fc5530b52 0x148c2c441f983f2 0x104e051882485f3) (w 0x11f40dd81d5034d 0x200a249c22d08fe 0xd7c3d044cd89b2 0xcb416944f18766))) (q (q (w 0x1c641f244fb8732 0x153c23d45018732 0xde435d447b82ca 0x1a2c24582d28a47) (w 0x61e27081868a9f 0x14c22a6c1a10a99 0x55c0f4c5b903d2 0x15940f745538e82)) (q (w 0x1b0c24685408b13 0x15061bd8150891b 0x1a421a5c2f50695 0x6bc13c45a386fa) (w 0xedc18583e4835f 0xe64196840e84f3 0x5b40fb80888617 0x103e1dd87a88113))))) (q (q (q (q (w 0xfae3c2855507d5 0x155a03bc1d300ed 0x75423041d3894a 0x118606486a083ab) (w 0x6c611681b10929 0xdcc1ad82cf0eed 0x7bc13087fe859f 0x52c182426182aa)) (q (w 0xe141be82ea860b 0x7143b842eb8852 0xe0c10744958f2e 0x3fc09a455582ba) (w 0x168e1ea85a28aaf 0xcd2033c1a300cd 0x126c12a41a3893e 0x6e15d801a84ab))) (q (q (w 0x60215dc1b10925 0x68403040cb8196 0x6061af84fa80c3 0x2aa0ecc2fb03b1) (w 0x4ec02f403f807e 0x1641c082d880bf 0x4ee0fa81968157 0x16fc072870d068d)) (q (w 0x1264222838d0ede 0x22a072c3670766 0x15841aa408b83e6 0x38425587ca866b) (w 0x15ea004c009098a 0xe2415e40e1818e 0xad40bb43818306 0x7d42c3813b0cea)))) (q (q (q (w 0xabc05d85928277 0x9a40fc40bb893e 0xf5e1eb84ce83f3 0x71a107c385041d) (w 0x6340ca41c787be 0xcbc198875c832b 0x112249c33f0672 0x1252022c0cd06f6)) (q (w 0x50c1f644958766 0xb1408441438632 0x1f74018800c8957 0x3ba262c0f1009e) (w 0x5da267c591105a 0x122c38b44fb803a 0xccc39945618ae2 0xfc2b74333875a))) (q (q (w 0xb7421e87ea807f 0x11243aa443d8b1a 0x15ee1cf87a48893 0x7e221ec5250879) (w 0xa40c64525891a 0xee01d82ca8053 0xb2e32c820d0ad9 0x69c17181c70019)) (q (w 0x4dc07f810101fa 0x1a434e81550da2 0x1ecc33340ff80d6 0x205c0f8863d0c5e) (w 0xf3c17141c784d6 0xf5417143cf878e 0x1fc18343d587b6 0x764043402b8056)))))) (q (q (q (q (q (w 0x9e0068027005e 0x127c05888130a59 0xbe071839906be 0x14c203dc07b04c1) (w 0xa340aa81110ef6 0x55429680a900f6 0xe6403488170756 0x194c1e7865b06be)) (q (w 0x3d203dc06b07aa 0x1264333807f89b2 0x47c083881300f6 0xbc31780e300f2) (w 0xf3c32d83d50ca6 0xbe11983ab00d6 0x3fc07e80410019 0xf541e781550262))) (q (q (w 0xbc2f6869d00d6 0xc0c006407980ca 0x17b434e806f025a 0x13fa017c065005e) (w 0x1a140f88667094a 0xbc03c81c70b7a 0xf3c32d839900d2 0x1ee03583d50ca6)) (q (w 0x1e403d826b0c79 0xb8a017c069005e 0x40407e81ef004e 0x55409a8557026e) (w 0x9ac017806500d6 0x14c42b2402780d2 0x9ac0138071034e 0x4542b2402780d2)))) (q (q (q (w 0xb8c0d3800d0206 0x1a4039807100de 0x1e6017806500d6 0x17b406b82230c5d) (w 0x4dc07e869d001a 0x1940aa8079026a 0x1e6013863d005e 0x1ee34e82230bd9)) (q (w 0xac04382f5006a 0x69c13f81cd0392 0x7c440b862f0c7a 0x69403d82308057) (w 0x205c317863d0056 0x88c31e402b83e2 0x205c3178027006b 0x1a742f6806900f2))) (q (q (w 0xac17181010266 0xbc032806b02aa 0xae0348079004e 0x3407e807b0265) (w 0xbc03281550056 0x205c31780270c7a 0xe3a013c06900f2 0xb8c00680950226)) (q (w 0x4bc039806f0256 0x1940178079004e 0x99c3a1402780d6 0x28c2f682270c7a) (w 0x1b5c0ee858a8057 0x1a4c3ed8652805f 0x93c37685ab01a6 0x199c13d818880cb))))) (q (q (q (q (w 0xe9431e865b00ca 0x46411a85310722 0x1cc038802b022e 0x19607e802702aa) (w 0x21417482f705c5 0x45c08c81b10716 0x55403281330056 0xd2015c0fd004e)) (q (w 0x2042f6862f0e7e 0x554015869d01a2 0x784317402b804e 0xac11385ed0436) (w 0xe2c17482e2806b 0x21404782f70232 0x1c40f381350262 0x55401a863d0a62))) (q (q (w 0xd601580fd004e 0x17b4113828d0c79 0x17b4113863d0b12 0xac01a81170146) (w 0x9e013815501fa 0x1d4435f84690365 0x1c6a015c3990672 0x1afc121872d0916)) (q (w 0xd61cc83ed0ae2 0x19613484d907ed 0x1992034c1e90e81 0x1d8a035c6490856) (w 0xe6419c406f898a 0x17440e684dc80e3 0x8b415d82d10df6 0x7d435d8293052a)))) (q (q (q (w 0x15f2039c42d09c2 0x48a03cc3b5043e 0x17b4324866500e6 0x87c2f6407380d6) (w 0xecc04e818080f7 0x4e4315821f0492 0x2161d981808103 0xad427e87c30ba1)) (q (w 0x14843cc82650ace 0xe9c30080af0782 0x4e404e80850cba 0x19ec270813b0972) (w 0x138421686bb06ba 0x148412782ca810f 0x17fc1cc849702ae 0x4e404386510caa))) (q (q (w 0x1aec1ae85230cf6 0x1384216813b0972 0x11fc4108476810f 0x11c437a8440811f) (w 0x5c204ac32305a2 0xad4147808b04ce 0x118c16f84410376 0x41c047809508fa)) (q (w 0x138435d867b010e 0x10b40fa80610972 0x148c0fa80810712 0x1742040c4e10d76) (w 0x1e003804702ee 0x48c039806b0101 0x2bc07340818c92 0xa3c2e8857d006e)))))))) (q (q (q (q (q (q (q (w 0xb7c22081bb056a 0x23c04a847d08c6 0x87c31a80610702 0x27439c855b09fa) (w 0x7d433d86590cc2 0x148c21686bb06ba 0x49c0b8403789c2 0x9a44018531042e)) (q (w 0x15c023818d0b4e 0xbb416a40478cf6 0x130c22080070eea 0x74402385d1036e) (w 0x7d404a847308fa 0x138435d8523085a 0xf5c0b8400788aa 0x98c147840b0a62))) (q (q (w 0x1e429640478656 0x27410f82490732 0x9bc32984e90512 0x11c0da85a7051e) (w 0x11dc16884590ba2 0xdc22a800708fe 0x148c35d835d0102 0x10b4091867b03ea)) (q (w 0x1cc09c806b0c92 0x9438a400789c2 0x1c941208237038a 0x1f1c1f480990142) (w 0x126439e84a5063e 0xe6419683b3010a 0x1ac00385ec806f 0x11e197861e800f)))) (q (q (q (w 0x32030c0070cc9 0x1143fd80150a56 0x62039c0cf06f6 0xca203cc425056e) (w 0x13e40be4081878a 0x178a042c3990626 0x1c8c19f4087844e 0xd9c04e8738811f)) (q (w 0x28e34987cc812b 0xb340e581af0b89 0x1b1420a838905fe 0x752057c1830852) (w 0x2bc17f86bb098e 0x10a410a86c5082a 0x131c25140af8306 0xbfc09e81d506a2))) (q (q (w 0x85436284150f76 0x2be05781830852 0x18ba058c3ab0d61 0x1ac430540af815e) (w 0xeac1d983b50c6a 0x39e05787e481a7 0xed433686b10c31 0x18ba07ac3ab0766)) (q (w 0x17b207ec5ed01ba 0x3f631780fd019e 0x3f407fc0af0245 0x19e401282b081fb) (w 0xecc24c871d0f9a 0x1364292410186be 0x1e1c06086728207 0x32088c0ed01e6))))) (q (q (q (q (w 0x14cc31e4027804e 0x15c208ac0af0227 0x8043f787c907f6 0x2141cc85010552) (w 0xd94189832d0252 0x129432984990766 0xe6c301411787fa 0x7e419683b5091a)) (q (w 0x1f4c06380e90c2a 0x45c33384d900ca 0x4542f6865306ca 0x18bc05780ff0c92) (w 0x44a074c0fd0cca 0x3fe2ac838500ca 0x2742a8802b0145 0xecc196835f012a))) (q (q (w 0xe1414f402b894a 0x4a4150802b0bda 0xff432980ff0cce 0x199407e80e9084e) (w 0x39c32d80af0c5e 0x1540ac820e8147 0xdd409e87e4815f 0x28c317840d0da6)) (q (w 0x1eec3f240e78cb6 0x39e317865b01ce 0x7b42e2800902ed 0x1eec01882b7059a) (w 0xbac20b8381057a 0x108c31781830946 0x12d43e640098146 0x27432186390e72)))) (q (q (q (w 0x17b41ae8031844e 0x11943cf82c300c2 0x1e4c221845507c6 0x28c21184a301ce) (w 0x1a4c3e6865281d3 0x8f41cc86ed0b56 0x3fe31e866701fb 0xa2c30883450bfd)) (q (w 0x1c07085830cce 0x128c1ae80e901fe 0x110c22a862f08ca 0x28c21180e70f26) (w 0xc61b68030800f 0x108c251837d0ab1 0x1e00380a30012 0x372004c3010c5d))) (q (q (w 0x138431e40dd819e 0x39a070c0a3000e 0x1d2c329862f01ba 0xd0400440dd81c2) (w 0x26070853301ba 0x38206ec0d50d8d 0x1e4c06e844301fa 0x2400384a101ce)) (q (w 0x37605184230c5e 0x8642f480c70c21 0xa8402e853b0252 0xff406e80790032) (w 0x128400480e10c5e 0x108c073879308ea 0x35202ec0070146 0x17401886c700f2)))))) (q (q (q (q (q (w 0x12843c9844308ea 0x18bc07384230012 0x28c00384d509c2 0x28c00384d50cce) (w 0xcb41af8070800f 0x17624484b28013 0x180a03cc21f000d 0x2c430a40a38166)) (q (w 0x27c3d38649010a 0xda41ae8341000e 0x180c1cc832d09b2 0x17b426c883f0166) (w 0x1d411786aa810b 0xd0c36d81f30daa 0x27c29680a90b5a 0x2cc1cc81850c0e))) (q (q (w 0x2142f880f505d6 0x1e4c048835d08b6 0x81c26c836908aa 0x1d6003849f0852) (w 0x68c19b80130201 0x16c434086930d9a 0x3ac19683990b56 0x4e04683b306be)) (q (w 0x119c3f686af0f99 0x4c257804b08d6 0x1d41af8667094a 0x4e3298399000e) (w 0x4c03a84550cad 0x199c046865280eb 0x1c009806100ea 0x4c214825c8027)))) (q (q (q (w 0x1d610d86408027 0x18f4042c21b000d 0x1532009c0130123 0x2c630e81cb0822) (w 0x17b41be81870c79 0x16a206ec0850026 0x1e4c06e874d0162 0xdf400d80850946)) (q (w 0x4e00984290bda 0x10a4009825d0121 0x6e06480148027 0x1e009845d000d) (w 0x1762009c31b0031 0x96425e401985ca 0x126c2da85c1095e 0x1a4c3738255094a))) (q (q (w 0x1e400340858aa2 0x55c2708068800f 0x1e626b819280d3 0x2461aa84cb0669) (w 0x90c28940b18796 0x199c070c4a501bb 0x16411385ee81cf 0x89c03985e081d3)) (q (w 0xbf419e82c1065a 0xb6c16c82970bee 0xfcc1d1809f01d2 0x18fc31886bb07e2) (w 0x1a4c36686670976 0x63c07385ab0b62 0x19241bf867b0866 0x39e00380790756))))) (q (q (q (q (w 0xf1c00687750025 0x186406880d701b6 0x1a641278253042e 0x18cc320866d092e) (w 0x1e400380e70cd2 0xdfc33d84330756 0x1db2009c6030c92 0x4c32480e78cf6)) (q (w 0x16426280aa8027 0x20ac1f883f30bda 0x1924219837f044e 0x97c31b40ab8026) (w 0x19ec31e40e98c52 0x4c05580e901eb 0x1924369864901ce 0x59c02782508027))) (q (q (w 0x54432986a50c06 0xdfc31787e90c2a 0x1924009821b00b2 0x131400f85908027) (w 0x4e00985ec803f 0x199c00980f50c91 0x192433d823300f2 0x93c09c87248027)) (q (w 0x1e606782170aee 0xdb419680e501d5 0x1d0a055c4a50732 0x12ec1dd86150a96) (w 0x1c33180ab0ca6 0x39603080130cb6 0x3640458017004d 0x180c30a815f0baa)))) (q (q (q (w 0x1b24190840f02c6 0x3942de85c10d0a 0xdb41cc80ab0ca6 0x4c003865b0cc6) (w 0x5e31e843300c2 0xcc09c817500dd 0xd1403c87c70c06 0x10cc23086150776)) (q (w 0x125c1cc84a500b2 0x133a013c0070cc6 0xcb41d980eb012e 0xe6402c80270ca6) (w 0x1c3318445092e 0x180c0b2801e804f 0x12ec2de86850642 0x194c23086150776))) (q (q (w 0x198c02c802706be 0x18421980070bda 0x4c32d80170c7a 0xd7c1cc8336802f) (w 0x10d4251401f865a 0xce06f8027800e 0x12ea037c0a905f1 0x1364268407989ea)) (q (w 0x37e26c834c8117 0x32402480550a91 0x396003878108c2 0xbca073c48b0edd) (w 0xf2412240e9854a 0x3f61ca833281eb 0x3fe25d86950641 0x40622681bf08dd))))))) (q (q (q (q (q (q (w 0x44e2ad85b70e91 0xe8c0898515021d 0x1de0978076822b 0x167a08bc00b0f0d) (w 0x34400641198dc6 0x47e1d1860281a3 0x48e1b1832d0ee5 0xc82093c481080d)) (q (w 0xc12095c39f079a 0x184320412d8916 0x138421784a2825f 0x73c01681368263) (w 0x17e2016c0c70426 0x11143e241338486 0x31c08c41358766 0x4de1dd82568233))) (q (q (w 0xdd4269868d057d 0x6fc0de81268277 0xb8409d4127892e 0x1894249413b800e) (w 0x5562538396827b 0xb4a0acc1490069 0x67431040e781ce 0x18841d5845282bf)) (q (w 0x10402185110ba6 0x33402280f10c8e 0x663ad80188083 0x1fc20b8c0150ded) (w 0x50c2e6417582da 0x185a0bbc62d0c16 0x19820a1c5d70286 0x10c310417d89b2)))) (q (q (q (w 0x60e00386628087 0x13643d583830065 0x188403284828067 0x31626c80c480cb) (w 0x1920c2c45d0c5d 0x61e0628649070a 0x1f4c2a380b501a5 0xec41d686830152)) (q (w 0x15f403e875c831b 0x63404c8791049e 0xeb41d882990536 0xbc42b583ab076a) (w 0x12e4196841b0626 0xe640c383610306 0x636137861480fb 0x1544340878d04f9))) (q (q (w 0x60c196809f0752 0x19920c9c18706c2 0x1b3c22e84d90de2 0x67603e818d0326) (w 0x1a0c04f80a308b9 0x60c26c819d0172 0x28a0cec399030e 0x160c30140a389b2)) (q (w 0x34a0d1c62f0cca 0x1a0413e83ab099a 0x68c04f83a90aa2 0x60c196807d033a) (w 0x64a03ec18706c2 0x133431780b9031a 0x1544340827d0756 0x27c1d183a90d06))))) (q (q (q (q (w 0x61c1b08183065a 0x2e4051845c8173 0x1c1de803281a7 0x160c41181028067) (w 0x201426c862d0c02 0xa4c13485f88207 0x34c081803308f6 0xb0c03e80b9100a)) (q (w 0x642019c4d9030e 0x208c013403d807a 0xe0c301862f0b06 0x34060841280fb) (w 0x18bc1c1804f103a 0x201432d807d0c06 0x8342be811880fb 0xd0402982f1076a))) (q (q (w 0x3ac10185008173 0x2e433584a50766 0xd7c019832d000e 0x18d205cc3130732) (w 0x1c05c863100a6 0x12540cf40b98066 0x170409b84af0dfe 0x1cac305868503fa)) (q (w 0x18cc33785530abe 0xe641af832d0c62 0x34e1d984a50932 0x6433786ad0fd9) (w 0x34c2c1848d0cd2 0x1c05c87130766 0xd7c019832d01c6 0x1e205cc07d0732)))) (q (q (q (w 0x11941d9848d0032 0x1ac325864f0c52 0xd7c01980070172 0x180c0b2807d0732) (w 0x1a042b781768173 0x15400686790182 0x3cc3c380a90d3a 0xecc075809701da)) (q (w 0x180c104804f0932 0xe641af83e30066 0x2e4161806b070a 0x127409a405580fa) (w 0x594302860901a7 0xb0c03580550272 0x1f41af83990172 0x34a02ac033000e))) (q (q (w 0xe64304860706be 0x4e40b288050c0a 0x14e414e801e80fb 0x16f418887c90d7e) (w 0x1c441c68079055e 0x12941cc832d00a6 0xd7c07580a10766 0x192c1c28110803f)) (q (w 0x1c18c83130bae 0x12fc01280048173 0x15bc3408693068e 0x4a401b80b90fda) (w 0x264050801f0c62 0x12941d980eb012e 0xcb400380e30932 0x822002c39906be)))))) (q (q (q (q (w 0x15f40164025870a 0xeac1da820d0096 0x9432782f10836 0xa04002882f0c6a) (w 0x138403e832d0682 0x180c003803300aa 0x8ac21e40058732 0x12cc37f8279092a)) (q (w 0x1a140fe856f0b82 0x1c842af86810e56 0xa9c24c84a50766 0x14035866d0cd2) (w 0xcb4003835f0732 0x196c02a84e10066 0x1e72002c05509c6 0x474149821507ce))) (q (q (w 0x45c3178361000e 0xb5c1e0824f0d52 0xd7408380e30976 0x27c19682430a12) (w 0x129406e85ab0d26 0x199c0038663000a 0x1bc34140258066 0x1984335866d0c6a)) (q (w 0x1294125402d800e 0xcc012806b005a 0x9600283a3013e 0x1b9c2da83210ccd) (w 0xcb4002872d0066 0x199a002c02506be 0x9d200fc033003e 0x185c04b844f070a)))) (w 0x15e407581390c96 0x7c3358037011a 0xd7c0028033000e 0x3f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,106113140449334),(3,231),(4,186923486994452),(5,10470203527),(9,15100878920),(10,972865490711134341),(11,7969898756284883730496),(12,1080973871396167761),(13,7969961801734012739717),(15,869278848306126935),(17,59488916131983744046680402108340305943),(19,1153053460499333288),(20,1035927981531652233),(21,572019281593294873),(23,269898132273188613892830797868),(24,9371909865325208543257),(25,140200685805655),(26,436897547735531549),(27,572010484896292896),(29,812120101089506725772176596997),(30,2576145825245727450618361171746833),(31,7159948112750666827519010422333449),(32,2497977501926697433791089107497923303468499040),(33,84121834545192),(34,968384431541919879),(35,38387490413865236269842476),(37,11342250071),(39,7969898751339095335045),(41,4685981958111478079561),(46,208913853808700),(47,5760432131980570209328342092644369),(48,12952928328),(49,14315015698960621871108),(50,1148536665188663449),(51,7121222419309793493125),(52,132504104460445),(53,106113140654152),(56,1531277205526167572),(57,968384433085481113),(58,131954281152567),(59,927846536733384838),(60,314470925933356883129806815312),(61,1245239),(63,1148524009865052176),(64,77380144799410672321093833),(65,131953610063937),(66,844313494356861719158444376119),(67,100065759207478),(68,72845455346594921403482248),(69,1148539963723473053),(71,1481734860845907988),(72,77380661330763833635692744),(73,1711429986982141981),(74,186923486994457),(77,1531277204183556121),(81,1148524019194208284),(82,707149264137109638),(83,103366958002694580072947734),(85,4685981958111478079513),(87,905324141086974097),(88,77380661330765482903134408),(89,9445881489758484668569),(90,1787976884513071108),(93,2109625644049796111800782263992327),(98,1148524019194208328),(101,7969961814378463568007),(104,824246153117745284),(106,118209782145156),(108,972895730502197383),(111,1148524020469334161),(112,25502408733),(114,7969961819875954598033),(115,2576158206762072624727727477620756),(116,1022571721710216170903888797710),(117,4685981954812339216404),(122,8892344074404938571983),(123,314470926191642825358326612016),(124,1153061707239055519),(126,35666890756857810748227616),(127,4685981958111478136861),(128,7748791630851748451635522590867503),(130,1843241),(132,108202919607636519910301769),(133,3800421132488285610013),(137,1945605622465003540),(138,3246897190544655679500),(139,972865490912485511),(141,140200014766233),(143,1278045),(144,5756068777312087449624),(145,186922815430681),(146,208914457788481),(147,945894393560854487196821233711),(149,4685909895568496525341),(150,3579091737048708030493),(151,131948912115776),(152,132505648242857),(153,100066027610166),(157,123709756727496),(158,119998431797101617549484038),(161,7139977680661342310189806297776216),(167,864776896871931929),(168,999917878961954969),(170,25502113852),(172,436897547735506961),(175,1044931881580167208),(176,9445746381770133381279),(177,106389641527147773028409361),(184,65288229979346952348909705),(186,7969862718693315846279),(190,1157548262489571424),(192,436900846740176916),(193,102),(194,1491112),(196,1491009),(202,569507430690105025281710424198),(207,4132561606655657492524),(214,841825825960124497427244826628),(233,4685909895569033396253),(235,631421964071222991588758380697),(255,1720497666020860022),(258,414379548256534548),(261,886400735277397600362400505879),(264,12986944727638753157151),(281,1572889),(284,208913383776285),(287,4685869356573773766676),(290,8892344075504718643407),(291,1153027618821628061),(293,67076048363549),(294,12685009052),(302,127556301619224),(305,140200686117036),(306,106115691372716),(309,106115691282591),(313,2576083923407838528698169916964895),(316,106390158035981836896297033),(318,103366958029716727928602697),(321,572010484829044801),(323,7748766872050519959116362566647870),(324,126456051982423),(337,7969714099904673005700),(348,208913383784507),(354,34156250045217882449068076),(355,725165861937610782),(359,8597218685024631701641),(361,29319919527920164615225364),(363,1720444884228038718),(366,224306412503116),(371,8560262140434176327816),(376,279805582297442758076450619465),(389,531478088182390809),(390,1837530776884428881),(400,208915732897821),(402,1531271706960961556),(410,8486502191785355886792),(413,14093884496543895789647),(418,572010484895834141),(421,1148536666665394383),(423,9445881502955711504567),(428,69521204589664901790875782),(441,118761685901462),(443,123709487833241),(457,436899197472735252),(464,14021056782020878377033),(478,1148544361770131625),(496,1585320400517333017),(501,7748766888976957276835357435682910),(526,1080990367828746281),(527,77077876473529167418736814),(528,123155503587415),(548,18777455066105684417001626940752650272),(549,123158724812887),(555,12618144951403664564255),(558,1376311),(559,8486204919017993150497),(560,7969961819875954598024),(566,13577312605488242360365),(573,9445881489758954430617),(579,1720444882952634419),(582,9445602261083425579153),(584,549498534073352221),(585,102762089264512695468720134),(597,487303126885849985666127102890798314111020),(598,26575872078),(600,115759001155155279460483110),(605,1720444884228038750),(608,945851479941213921694813511790),(612,9482774990553374711958),(614,140202632290487),(627,213856219611140),(628,819741999438700567),(629,213861052039244),(630,1315075283132653581),(631,1035927981732978822),(632,4685909894469454577684),(633,900803494868099159),(635,1878051628054511676),(637,11544076437),(641,15089778950056423038980),(642,1783478785128718412),(643,3252503),(645,17281748995341499459303909360840900616),(646,986407080079646870),(648,999917878961578119),(650,3547421),(651,3252517),(653,3252519),(654,5192925804921273141655916256878768),(655,220458121805900),(659,4685909894469454970900),(660,1245225),(663,131951596797973),(664,106115557081245),(667,3320765255824928448516),(669,69825498456095),(672,999917328266616985),(673,15033114711),(674,628946386297930151885490462885),(675,217709342736460),(677,118210453495967),(679,32644576221334235783626772),(682,1013410532143865992),(686,85770094960713),(688,194069976997948),(692,106389641527147772021833753),(693,34155954847771458196283460),(697,2292169806060655839924442538180616),(700,572005537026596895),(701,12986944725439259844633),(702,869299739899117598),(703,3383655),(706,3481959),(709,4132561614353581309996),(711,7969754636150751019143),(714,38387564223371075929210960),(715,8855401035659521876039),(716,3481969),(717,554004883889045550),(718,15237560108916392214578),(720,869283249304879120),(721,120410952949913),(722,9445746381771072979101),(727,59487456041162078251922754660907933734),(737,4685869356573438222361),(741,9445746381770133455005),(750,140203907424409),(763,13356163207),(785,8486475169635688054937),(786,26642391046),(824,103366958043227526810714191),(827,100616857968790),(830,38386973855494324206436383),(831,29319919527920164481302548),(832,3383639),(833,3800443658183540654100),(834,3416445),(835,3121505),(836,123709958054086),(841,3383679),(843,14056991008397483294782),(844,572022030170832925),(849,119307280056392),(850,572004985794191389),(852,869283249036984350),(855,3137889),(857,1153061706769375391),(859,1148518521434792086),(862,140200014766230),(863,3416405),(865,9445602261084499345565),(870,3449173),(875,3320765255823988736044),(876,12282150975),(880,436896997979717661),(882,29319845722925072281501716),(883,3514709),(886,208915732856892),(887,1144045712428294318),(889,118207768879236),(892,100615582834820),(896,572004985458630681),(898,9445746381770133438623),(899,86321931657350),(900,7969714102104837128325),(904,2576168111189302633407583976308806),(909,36875816580976039080460320),(915,38386973855494325548802079),(917,3514711),(919,32644576212324836968988704),(920,15237582629114559127614),(921,2393564522011669832017055712854048),(922,38386715538020300621275180),(923,1824027674583752780),(928,1153027619291390109),(929,1490969),(930,127005875298344),(931,118210990096519),(933,1245249),(935,1783495277937418316),(937,208913383972924),(938,2292184663456931934276724996833312),(939,140202162446495),(940,12886392857),(942,3320765254175459262470),(943,17248559230),(945,8560262138234951237764),(949,9445881515601102094542),(951,2576168112700718175857000131002400),(956,7969714102104837202053),(959,8486475169636828758163),(961,108203214796074095909396553),(964,2393564522011669832017054236147734),(966,140200686108767),(968,140202632290494),(970,2393564521407059343750802237300767),(977,7969754636151019479173),(982,15385134061506068627511),(991,35969122225274466014298144),(996,27447697414),(998,1720444884026662999),(1000,1143967637505122359),(1001,140200686051478),(1004,12986944728738331893791),(1006,972865490711109768),(1007,4169455102501000265774),(1011,7969961814378463568008),(1020,106389641527148872808988745),(1025,1153061707239137463),(1026,869283249036984348),(1029,869283249036984341),(1032,10470227989),(1033,1245205),(1035,105015642783903),(1047,1157551556527964224),(1048,7121298999746992775313),(1049,132506722246872),(1055,140750978621593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2351010,get4 s2351010 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2351010 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xcc00f87d100d5 0xcc333401f800a 0x142bc8614804b 0x91c2ae402d804a) (w 0x138c01284a5005a 0x100c1ff8286805b 0x1cac3d685850b82 0x96c139855f0ac6)) (q (w 0x7ec19684570782 0x197a019c2a7093e 0x1974034804b0836 0x92c300404b800e) (w 0x197401986130096 0x7c0028007005a 0x191a016c025094a 0xb43518013002e))) (q (q (w 0x1174012801f0502 0x5c225401f800a 0xd741b0845d0026 0xa040028025003e) (w 0x4e00b8648800b 0x193a00fc75f107d 0x1174009801f018a 0x14329837d0502)) (q (w 0x30c16787dc8027 0x4c039862e803f 0x32012c0050ca6 0x33c065877f002a) (w 0x1c0128629005b 0x4c002865306fa 0x193c1dd812a804b 0x183c06780190fa6)))) (q (q (q (w 0x119431486470bfa 0x5c311401980d6 0x641be80070502 0x5bc0b2815b02da) (w 0x194c00980250272 0x33c3e98667000a 0x4c31780050ca6 0x17540ac86028027)) (q (w 0xdf4003802c802f 0x136405180268033 0x5c0838667004b 0x194c1be84650626) (w 0x4c1b582c3000a 0xdf40988064802f 0x199c33280050ca6 0x11ec3014017802e))) (q (q (w 0x181a016c4d903ee 0x136401680270166 0xb0c002865306fa 0x32016c6670026) (w 0x1c3bf801502ea 0x1bca019c16d06fa 0x9430480330ef2 0x194c1be802d08ca)) (q (w 0x5b400982c3000a 0x4fc30a4025802e 0x3241b58313006a 0x9341de8194805b) (w 0x19b426c80df004e 0x124079801d005a 0xcc06780c3001a 0x45c00982c3000e))))) (q (q (q (q (w 0x5c0b68025020e 0x76002865306fa 0x19c04482fb00ed 0x6e400680150092) (w 0x934116801f034e 0x7dc25182950526 0x41c08b801d09c2 0x1c00b816d004a)) (q (w 0x5e002865306fa 0x196a00ec4e302f9 0xdf400386670162 0x5c00e80130586) (w 0x61200bc0050ca6 0xdf400381310c46 0x5c200ec0050ca6 0x56c06484610efe))) (q (q (w 0x1dfa00fc37d000e 0x961be80070186 0x1992024c0cd0b1d 0x1e4331404b803a) (w 0xe641b58017000e 0x156009804b0626 0x118400a851100b5 0x77c01e401582b6)) (q (w 0xa8400a86170b92 0xb0c1be800706ae 0x117430540158c42 0xdf40a880150192) (w 0x7e00f8614802b 0xb437987790be9 0x540b6803301ca 0xdf402a83ab003e)))) (q (q (q (w 0x12c16180050ca6 0x56009836b002e 0x181431881650031 0xeec1a2872700f2) (w 0xdac1cc8313002a 0xb0c0028653000e 0x5602580170026 0x343d186990c05)) (q (w 0x97412d84350092 0x1c07180190c5e 0xb0c012801d06fa 0x540c184970026) (w 0xb600b80050ca6 0x1a1401680e11009 0x12c00b84bb0b7a 0x32016c0150306))) (q (q (w 0x188402486030f46 0x16f4342821d01c2 0x64317825b05ae 0xb0c012801706fa) (w 0x194c0c1804b0026 0x40402f4019800a 0x16cc28a86930b32 0x38418b85b70b56)) (q (w 0x202c2e982430746 0x640b7816d100a 0x106c252802d0786 0x60c24b80130096) (w 0x3200cc017002a 0x138c02086130036 0x64354801f004e 0x60c20d8445092e)))))) (q (q (q (q (q (w 0x74012804b002a 0xdf400982c3002e 0x12da002c0050ca6 0x1882009c243073e) (w 0x51c38d40158332 0xe742ca4017873e 0x5142fa40198872 0xf64171401b8296)) (q (w 0x10c4310401d87a6 0x9e003882e803f 0x1232016c0070ed5 0x5ec05d403382d2) (w 0x1060e08126807b 0x1882017c1a9005d 0x7ac3104049885e 0x1560f686208097))) (q (q (w 0x188202dc1e30c41 0x7d4310405f83e6 0x19e219862080cb 0x1882034c1e50c41) (w 0x164310405780ae 0x136026862080b3 0x1882035c17f0c41 0x65c310405180a2)) (q (w 0x1ce0cd862080df 0x1d8a03bc18f0315 0xe0c419407d870a 0x1ac29840898092) (w 0x99c109828d00d7 0x1431f408d81b6 0x69a051c0070bde 0x49202ac05500d2)))) (q (q (q (w 0x10e414e40698732 0x16400f82d88167 0x2e61ba80f4803f 0x11e205dc2690525) (w 0x17dc15f405580aa 0xdcc00380cf06b6 0x135425140c3819e 0x5e42d740c58092)) (q (w 0x1a4c1f584c10756 0x1da065c4450afe 0x10c3834077839a 0x52069c0ed01e2) (w 0x12c200ac15f09de 0x37620d82d7088a 0x3203ec05900f9 0x3e2006c043009a))) (q (q (w 0x111c074404387ba 0x5741e881d6809b 0x3963c1875c81bf 0x5542a38439096d) (w 0x1d4c03840e9895a 0x1c61cc86bf0d0a 0x1ca076c05f1061 0x17c02b80ed00d6)) (q (w 0xa4c02d85a480af 0xc9c171406b82d6 0x3cc05f800c80e7 0x3b611b82b8817f) (w 0x183205dc4db0175 0x6e00d85fb027e 0x3c207ac7450d6d 0x179a07cc1530192))))) (q (q (q (q (w 0xb9a080c5ef0836 0x132406a835300a2 0x741bc80670946 0x10fc3778054803b) (w 0x9dc13888170646 0xdcc286821705c6 0x12400380db06b6 0x20409d405186f2)) (q (w 0x1ce039805589be 0xf2c1fa834b0059 0xe6432d402d89ae 0x35610f86328103) (w 0xa8a016c3750059 0x11602c804f008a 0x3c407980cd0149 0x59c0228025001a))) (q (q (w 0x2041ba82250e96 0xfd41228072808b 0xdd426b83cb005a 0x116022811e805b) (w 0x128a027c3990c75 0x128a039c4e10092 0x3361bc80a580ce 0xea046c1570119)) (q (w 0xbd419a403b8536 0xdd4003868907ea 0x1b0c0ed80f681e3 0x3ce332862f088a) (w 0x3de361804b04c9 0x60c333821f01e5 0xfe412783090bda 0xeac08f816b00d6)))) (q (q (q (w 0x334251841901e2 0x204016837509c6 0x414022863d0722 0x5ac08f402d8102) (w 0x154171832707f2 0x137c1ba83910172 0x11431e8081005a 0x156002863c805b)) (q (w 0x19da016c045005a 0x11604680db0096 0xc542758063021d 0xebc1db8515061e) (w 0x12940e985b70e36 0x162a031c2430642 0xcfc257832f0532 0x20635f86850672))) (q (q (w 0x10143c182ab0925 0xea046c57f0d9a 0x121a01dc29b011e 0x44031408f8db2) (w 0x18e08a82050356 0x13205cc26b0521 0x13618983b900da 0x1b619d86af04f1)) (q (w 0xdec18e82b3003d 0x3b41d086d6803f 0x39a06dc6bf0d0a 0x50422284970776) (w 0x17b433186150cca 0x55c02580b881e3 0x204c07840b98e82 0xeec0a080e681e3))))))) (q (q (q (q (q (q (w 0x5e121801681e7 0x40e22f80350c09 0x1664020846d01b5 0xedc1d7857f0d26) (w 0x1d542b8856f0aea 0x1114189856901ce 0x17e2020c41b092e 0x8d41468267043e)) (q (w 0x10ec28c8173040a 0x642ca805f0e6e 0x5342fa85c700f2 0x10409c814f028e) (w 0x125c22280f30076 0x1c18981030836 0x26a01dc02d0bda 0xc4436680110a6e))) (q (q (w 0x81408a82ef075e 0x90c3b780170b62 0x125c2528321028e 0x179c32585fd088a) (w 0xee003802d0076 0x181c0a3824300c5 0xec2f8864100c2 0xee016835d1022)) (q (w 0x3c431780450c79 0x18e1ae8007043e 0x4f4155817b01b9 0x1142f180850e6a) (w 0xebc3a7843b0bbe 0x642ca806d0776 0x111424b84a500f2 0x18c2f285ef0202)))) (q (q (q (w 0x1924003835d0626 0x15c412080808033 0x352031c3e10e36 0x2060a08619008a) (w 0xb4c11b8241008d 0x18641dd867d01e6 0xc3c10f8633008a 0x1294036808100c6)) (q (w 0x1904030852f092e 0xec00c85f10cd2 0x1d2c1ae8007005a 0x16c4247808c8033) (w 0x90c07085c30b56 0x106c24b8445013a 0x2b401c850a8077 0x6432d40398556))) (q (q (w 0x51c01a401986ea 0xcc401c80e4806b 0x186c242848f065e 0x1afc2bf80450672) (w 0x1b942b8856f0c6a 0x106c04e8569043e 0xd430482270c86 0x6433340478626)) (q (w 0x13424940198a52 0xcc35f80390baa 0x180c2b8856f0c2a 0x106c01a85690086) (w 0x136418986630c5e 0xb431e821f000e 0x1d5c3064035844e 0x51c0a6807f0eb2))))) (q (q (q (q (w 0x6411380350282 0x17b404e866506ba 0x661ba865b0c92 0x2741b88041008d) (w 0x180c0228742806b 0xd40a08615028e 0x17b401681830cca 0xe201ac5ed0466)) (q (w 0x18543c1875d0282 0x123c19783310cc6 0x1c33f8339090a 0x15bc2bf85710d7e) (w 0x2741b8831307ca 0x128c04884190756 0x1c01684d90d66 0x198a01ac0350032))) (q (q (w 0xd411940398836 0x192429485ed0cca 0x5ac07b806a806b 0x180c1b7803a8083) (w 0x199c10f862f0082 0x8cc00384e30cc6 0xd401685ed0cb6 0x135c058403b8cca)) (q (w 0xec003865b0087 0x6632480350032 0x4142f5403b8452 0x6600c80350076) (w 0x25c1f680710ae1 0x33c3f380ef0272 0x86c317823d06d6 0x9400683130c7a)))) (q (q (q (w 0x196c332837d000a 0x32a01ac019005a 0x125c31785ab019e 0x198c333821b0dda) (w 0x199401c863d047a 0x10c1be8005000e 0xdf4003802d006a 0x15201ac6490032)) (q (w 0x1403a4039844a 0xd401c80188077 0x17b41b680f08033 0x199c003862f0a96) (w 0x1394066403580f6 0x10c01a865a8087 0x18f427180cc806b 0x64016874b006a))) (q (q (w 0x18f426c80cc806b 0x14a43a58019006a 0x94c39885aa806b 0x199c30a84a50dda) (w 0x10e11e80070cc6 0x12fc1d585410105 0x1bb412985ab0d26 0x19b430c8497094a)) (q (w 0x18f411e80430cd2 0x1400384e506ee 0x742a04045819a 0x740c48054803b) (w 0xd402a8225008a 0x67a00cc02d0032 0x8dc1208451061e 0xd62a5862e803b)))))) (q (q (q (q (q (w 0x18c33e801d0a9d 0x5041dd80f300da 0x185424b84a5013a 0xd7401a85ed0cce) (w 0x18f4232807300c2 0xb400c807b0306 0x1cc1ba865a803b 0x7600c801d0c7a)) (q (w 0xa6037802902bd 0x1cc03d834f0c5d 0x6400e863d09aa 0x3ba00ec74b0a52) (w 0x32407c83590016 0x14ec10d860a8017 0x30c0058667006b 0x941be8007001a))) (q (q (w 0x2e02a822500aa 0x2c012c0890cb5 0xe4062400b8072 0x152005c37d0016) (w 0x14430b40398436 0x1c33586310a76 0x542a284fa808b 0x168c06c80ef05c6)) (q (w 0x16400380350192 0x561be842d003e 0x33c10b81ff0a81 0x1bb42d58693002a) (w 0xe411e8045092e 0x5633380550016 0x1d1c10b80770431 0x15200fc007019e)))) (q (q (q (w 0x18bc00a80358442 0x940058015003e 0x7c3178035002b 0x2c2ee800b002a) (w 0x2e0168019003a 0x5615683bf0e21 0x1fe200cc32d0921 0x761cf83210d0e)) (q (w 0x1d0405c805b0a61 0x963df8788803f 0xc4c1f2856105e1 0xe7c0968732805b) (w 0x14d405940358296 0x1a1427b84e700d2 0x15c404c80a1016e 0x5143ec8181004a))) (q (q (w 0x9611e839906be 0xe606380f501bd 0x116121839f0e35 0x181430480530bf9) (w 0x7432240478c0e 0x7632b86590bfe 0x190431f80530c6d 0x19b4016864e809b)) (q (w 0x90c1cf81d30cd6 0x1c005801d008e 0x1914189804480a3 0xecc25286570bfe) (w 0x14200ec659003a 0x16e005801d0766 0xdc42f440638cce 0x18c036c4f30c8a))))) (q (q (q (q (w 0x90c38040638016 0x10e4017844880df 0x1cbc1d884a90b36 0x1441cf80fd008a) (w 0xa9c189841b0476 0x19b43278643093a 0x1c023805b0cd6 0x51c00e40518896)) (q (w 0x7603685ff0bd2 0xfe2b98489007d 0x17c42f380530be5 0x11c031814708be) (w 0x196c003800b003a 0x1360268642803b 0x11c026814b00a1 0x7400286530cb6))) (q (q (w 0x194a00ec0070016 0x86c05140478016 0x14618986e0809b 0x82a02dc78d0059) (w 0x1c434184890b02 0xa9c1b2809f0496 0x13420d839f0486 0x11c1448051028e)) (q (w 0xec2f8404d800e 0x5a01dc04d043e 0xd940a3857b007e 0xe7c20d82a70626) (w 0x1664162846e802f 0x12a421d8439005e 0xfb4022872f0aea 0x178c00286270296)))) (q (q (q (w 0xb41d683b1002e 0x4cc189841b073e 0xd9401d86330c62 0x133200bc007008e) (w 0x9a402d402d8756 0x117c2f28243073e 0x1c02881470296 0x5c00e866506ca)) (q (w 0x144023402f808e 0xec08d801a8077 0xbc0028017003a 0xed408d86188077) (w 0x165c320849d006a 0xbc002803b0cd2 0x2c00b804706ca 0x1924301801d000e))) (q (q (w 0x142f940178cb6 0x14313401d8c86 0x1542f6402f8bc6 0x179405785ce806b) (w 0xecc07f401b8036 0x440d585028077 0x81418c8311061a 0x27c3708393022a)) (q (w 0x461cf824306be 0x20a01fc2c3025e 0x11c00b803f0022 0xc28780fa807f) (w 0x13b40b9851f021a 0x24c11c85170872 0x19c407481550026 0x1454373855f0b6a)))))))) (q (q (q (q (q (q (w 0x44c0048071040a 0x90c196835f013e 0xba009c0a3073e 0x4fc0978013043a) (w 0xb0c01f81470296 0x1992009c047002e 0x107a008c0470022 0x177c14983df03ce)) (q (w 0x136413487910242 0xec00e801b000a 0x52409f812f0146 0x4409c81470296) (w 0xb0c00380470026 0x4632d8603002e 0x198c333802d04f9 0x1a04324832d000e))) (q (q (w 0xd8c09187010aa2 0x1d0c023863d0486 0x5e1138013806a 0x1e0c09281c30fbd) (w 0x15fc2da81090812 0x1b9c24484a70952 0xe8c192824b0aa2 0x1274153841b013e)) (q (w 0x192400586530306 0x86c009401b8026 0x186401c866c805b 0xd8404f810b047e) (w 0x8940038669065a 0x19342f8802d0c66 0x4c00b86530036 0x292009c0110016)))) (q (q (q (w 0x41431e837f09c6 0x62400bc0110026 0xb603786668037 0xe8c02c85550085) (w 0x2c329802d0bda 0xdfc03384a309ae 0x17c402c8554805b 0x19b435282270c32)) (q (w 0x128c26b802d0cae 0xdfc00580670036 0x41400b80110026 0x34a008c6030022) (w 0x177a009c153017e 0x18da00bc5e50116 0x5a00dc5e7000a 0x1aa00bc3ab076a))) (q (q (w 0x142ef402d89c6 0x14c32d402f8c1a 0x2ac32340398306 0x185201cc1830072) (w 0x18f426c830b003e 0x127401c86670cb6 0xe602380110306 0xf4342820300b9)) (q (w 0x1a0c1a486250abe 0x127419682a7016a 0xe601c80348077 0x75c313403d8452) (w 0xbc00282c70076 0xeac1da80170a0a 0x7417882990536 0x14c19683990ad6))))) (q (q (q (q (w 0x6c051831306ca 0x107401e865b0ca6 0x44003800b0072 0x16d421d8068800b) (w 0x2410286e702e6 0x12aa00bc399047a 0x12cc076843b0912 0x158c342858500d2)) (q (w 0xa6420d823d0abe 0xbc41d683130ad6 0x8a00dc399065a 0x1a142bf84b30912) (w 0x84164853f0a7a 0x5c3e4801b014e 0xb7428b851b0076 0xa6c1d683b10a0a))) (q (q (w 0xe642b582f10532 0xa9c1898365065a 0x192424e823d0836 0x2c329865b000a) (w 0x1600282250306 0x7c01985710285 0x25431880270d7e 0xe6431f821f0056)) (q (w 0x176a00dc367000e 0x172200ec63500ae 0x136400f829300be 0x19c2be85a1003a) (w 0x1afc2b881630c7a 0xac04a83990616 0x4400d849d043e 0x8a40238367000a)))) (q (q (q (w 0x1afc0d6401b8cb6 0x1c442de8311055e 0x1f3404c80a100f2 0x111407583b3002a) (w 0xe641af832d094a 0x6e00d8034802b 0x6a00ec0d10d79 0x35c00e401f844e)) (q (w 0x17cc04385df0d7a 0xa8403e801f0036 0xc00080bd0692 0x141c28b8017001e) (w 0x16d4338821101d2 0x86c373855f0ae2 0xcb411e800900e2 0x19c24e839906be))) (q (q (w 0x194c00d8183002a 0xb0c00f800b0cb6 0x7c2f64001800a 0xe1400986148007) (w 0x4400080970006 0xed40124001800a 0x2c32d86530002 0x89400282c30036)) (q (w 0x172a000c6650036 0xe131826d0096 0x1d0c31e84e30081 0x1601a80110002) (w 0x1600281050001 0x59c2f64009844e 0x1be40068708801f 0x17b41c180d30182)))))) (q (q (q (q (w 0x2410d862f001e 0x4140088001000a 0xc01640018002 0x684014400389c6) (w 0x180a002c1610e0a 0x10428e84370032 0x1c25c84a50e86 0x19402383630092)) (q (w 0x2c0718073070e 0x423280610586 0x87c34186308013 0x17e2006c09d0746) (w 0x3410f86350006 0xe003800509d2 0x19440183ef0175 0xe1c00480030cce))) (q (q (w 0x18403980650586 0x12407184650016 0xe31e80470002 0x1004349808f0b39) (w 0xc42a880a90c4e 0x13c4293821f0766 0x18fc25284990672 0x1384321804f0c76)) (q (w 0xd8c00184d509be 0x1c005832d013a 0x8a411380470002 0xd2002c5ed0007) (w 0xd2003c0030436 0xa0c33340098006 0x243298183054e 0x46c30a400d8016)))) (q (q (q (w 0x1c2f6800d0c5e 0x60c24e82a70f2a 0x194c19683990012 0x17b2003c00b0006) (w 0x4003865b0112 0x1c32d81050006 0x1e2ee86488007 0xdc37682850d2d)) (q (w 0x8f41cc84a50766 0x1c333800b0ca6 0x194c0008183093a 0x2400280030016) (w 0x41404440038cb6 0xe0018001000a 0xa002c0890a85 0x20cc00586530842))) (q (w 0x4024800306ba 0x2c3298001000a 0x482250006 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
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
  have good : Claims4 f s2351010 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u26 Z1294 26),Z2606,Z3952⟩,⟨Z400,Z1606,(R u57 Z2919 57),Z400⟩,⟨Z648,(R u101 Z1997 101),Z3372,Z648⟩,⟨Z970,Z2267,Z3786,Z970⟩⟩,⟨⟨(R u1 Z90 1),(R u28 Z1399 28),Z2666,(R (R Z4026 u50 50) u114 114)⟩,⟨(R u42 (R u26 Z479 26) 42),Z1765,(R u124 (R u122 Z3090 122) 124),(R u42 (R u26 Z479 26) 42)⟩,⟨Z730,Z2048,Z3521,Z730⟩,⟨(R u85 Z1060 85),(R u62 (R u42 Z2346 42) 62),Z3840,(R u85 Z1060 85)⟩⟩,⟨⟨Z172,(R u62 (R u26 Z1518 26) 62),(R (R (R Z2804 u114 114) u117 117) u126 126),Z4075⟩,⟨Z541,(R Z1817 u97 97),(R Z3235 u64 64),Z541⟩,⟨Z784,Z2170,Z3654,Z784⟩,⟨(R u21 Z1133 21),Z2401,Z3885,(R u21 Z1133 21)⟩⟩,⟨⟨Z262,Z1582,(R Z2856 u117 117),Z4140⟩,⟨Z562,(R u101 Z1895 101),(R u124 Z3308 124),Z562⟩,⟨Z813,(R u42 Z2225 42),Z3719,Z813⟩,⟨Z1202,Z2429,Z3922,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u28 Z1347 28),Z2618,Z3960⟩,⟨Z405,Z1641,(R u57 Z2923 57),Z405⟩,⟨Z677,Z2011,Z3433,Z677⟩,⟨(R Z983 u81 81),Z2299,Z3810,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z117 65),(R u28 (R u26 Z1408 26) 28),(R u124 Z2682 124),Z4053⟩,⟨Z512,Z1774,(R u62 (R u57 Z3112 57) 62),Z512⟩,⟨Z760,Z2054,Z3569,Z760⟩,⟨(R u21 Z1080 21),(R (R Z2376 u106 106) u126 126),Z3868,(R u21 Z1080 21)⟩⟩,⟨⟨Z178,Z1540,Z2813,(R (R Z4106 u50 50) u114 114)⟩,⟨Z545,Z1843,Z3247,Z545⟩,⟨Z792,Z2194,Z3666,Z792⟩,⟨(R u85 Z1157 85),Z2413,Z3897,(R u85 Z1157 85)⟩⟩,⟨⟨Z287,Z1586,Z2862,Z4150⟩,⟨Z598,(R u101 Z1933 101),Z3318,Z598⟩,⟨Z817,Z2232,Z3735,Z817⟩,⟨Z1217,(R Z2459 u64 64),Z3930,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1367,Z2639,Z3971⟩,⟨(R u65 Z437 65),(R Z1655 u92 92),(R u57 Z2927 57),(R u65 Z437 65)⟩,⟨Z705,Z2025,Z3447,Z705⟩,⟨(R u28 Z997 28),Z2329,Z3825,(R u28 Z997 28)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1487 85),Z2692,Z4058⟩,⟨Z522,(R Z1788 u33 33),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z522⟩,⟨Z771,(R u57 (R u42 Z2074 42) 57),Z3618,Z771⟩,⟨(R u85 Z1104 85),Z2387,Z3876,(R u85 Z1104 85)⟩⟩,⟨⟨Z183,Z1560,Z2824,Z4124⟩,⟨Z550,Z1862,(R Z3261 u125 125),Z550⟩,⟨Z797,Z2205,Z3707,Z797⟩,⟨(R u85 Z1168 85),Z2418,Z3906,(R u85 Z1168 85)⟩⟩,⟨⟨Z334,Z1591,Z2888,Z334⟩,⟨(R Z616 u92 92),(R u37 Z1961 37),Z3325,(R Z616 u92 92)⟩,⟨Z825,Z2241,Z3759,Z825⟩,⟨Z1223,Z2469,Z3936,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2647,Z3977⟩,⟨(R u42 (R u26 Z469 26) 42),(R u42 Z1723 42),(R u57 Z3011 57),(R u42 (R u26 Z469 26) 42)⟩,⟨Z719,Z2031,Z3495,Z719⟩,⟨(R Z1039 u92 92),(R u62 (R u42 Z2341 42) 62),Z3829,(R Z1039 u92 92)⟩⟩,⟨⟨Z150,(R u62 Z1510 62),(R u62 Z2767 62),Z4069⟩,⟨Z531,Z1800,Z3211,Z531⟩,⟨Z777,(R (R u42 Z2140 42) u58 58),Z3641,Z777⟩,⟨(R u85 Z1110 85),Z2391,Z3880,(R u85 Z1110 85)⟩⟩,⟨⟨Z187,Z1571,Z2841,Z4132⟩,⟨Z556,Z1869,(R u124 Z3297 124),Z556⟩,⟨Z808,(R (R Z2219 u105 105) u123 123),Z3713,Z808⟩,⟨Z1180,Z2425,Z3914,Z1180⟩⟩,⟨⟨Z353,Z1597,Z2908,Z353⟩,⟨(R Z639 u5 5),(R u101 Z1987 101),Z3333,(R Z639 u5 5)⟩,⟨Z936,(R u124 Z2257 124),Z3763,Z936⟩,⟨Z1231,Z2487,Z3945,Z1231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u28 (R u26 Z1300 26) 28),Z2607,(R (R Z3953 u50 50) u114 114)⟩,⟨Z401,Z1609,(R u57 Z2920 57),Z401⟩,⟨Z651,(R u101 Z1998 101),Z3380,Z651⟩,⟨Z971,(R u124 Z2268 124),Z3787,Z971⟩⟩,⟨⟨(R u1 Z102 1),(R u28 Z1400 28),(R u124 Z2678 124),Z4030⟩,⟨Z486,Z1770,(R u124 (R (R Z3103 u92 92) u123 123) 124),Z486⟩,⟨Z737,Z2049,Z3524,Z737⟩,⟨(R u85 Z1062 85),(R u62 (R u42 Z2348 42) 62),Z3854,(R u85 Z1062 85)⟩⟩,⟨⟨Z175,(R u62 (R u26 Z1519 26) 62),Z2806,Z4078⟩,⟨Z542,Z1818,(R Z3236 u64 64),Z542⟩,⟨Z786,Z2191,Z3656,Z786⟩,⟨(R u21 Z1142 21),Z2402,Z3886,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1583,(R Z2858 u117 117),(R (R Z4141 u50 50) u114 114)⟩,⟨Z565,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u124 Z3309 124),Z565⟩,⟨Z814,(R u42 Z2227 42),Z3721,Z814⟩,⟨Z1213,Z2435,Z3924,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u28 Z1349 28),Z2619,Z3965⟩,⟨(R u1 Z408 1),Z1642,(R u57 Z2924 57),(R u1 Z408 1)⟩,⟨Z694,Z2016,Z3436,Z694⟩,⟨(R Z985 u81 81),(R u101 Z2304 101),Z3816,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1449 21),Z2683,Z4055⟩,⟨Z516,Z1775,(R u57 Z3117 57),Z516⟩,⟨Z764,Z2056,Z3578,Z764⟩,⟨(R u21 Z1082 21),Z2382,Z3873,(R u21 Z1082 21)⟩⟩,⟨⟨Z180,(R (R Z1548 u90 90) u126 126),Z2814,Z4107⟩,⟨Z546,Z1844,(R (R Z3258 u123 123) u125 125),Z546⟩,⟨Z793,Z2195,Z3668,Z793⟩,⟨(R u85 Z1159 85),Z2414,Z3900,(R u85 Z1159 85)⟩⟩,⟨⟨Z288,Z1587,Z2871,Z4153⟩,⟨(R Z612 u92 92),(R u101 Z1934 101),Z3319,(R Z612 u92 92)⟩,⟨Z819,(R u42 Z2234 42),Z3737,Z819⟩,⟨Z1219,(R Z2460 u64 64),Z3931,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1388 u89 89) u92 92),(R (R Z2641 u113 113) u123 123),Z3972⟩,⟨(R u65 Z443 65),(R Z1657 u92 92),(R u57 Z2928 57),(R u65 Z443 65)⟩,⟨Z715,Z2028,Z3454,Z715⟩,⟨Z1025,(R u42 Z2330 42),Z3826,Z1025⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1496 u89 89) u125 125),(R u124 Z2693 124),Z4061⟩,⟨Z525,Z1796,(R (R u62 (R Z3181 u58 58) 62) u64 64),Z525⟩,⟨Z772,(R u57 Z2076 57),Z3620,Z772⟩,⟨(R u85 Z1105 85),Z2388,Z3877,(R u85 Z1105 85)⟩⟩,⟨⟨Z184,Z1563,(R Z2829 u53 53),(R (R Z4125 u50 50) u114 114)⟩,⟨Z551,Z1865,(R (R Z3263 u123 123) u125 125),Z551⟩,⟨Z804,Z2214,Z3708,Z804⟩,⟨(R u85 Z1169 85),Z2420,Z3909,(R u85 Z1169 85)⟩⟩,⟨⟨Z335,Z1592,Z2892,Z335⟩,⟨(R Z617 u92 92),Z1983,Z3327,(R Z617 u92 92)⟩,⟨(R (R Z906 u17 17) u50 50),Z2254,Z3760,(R (R Z906 u17 17) u50 50)⟩,⟨Z1225,Z2471,Z3939,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u28 (R u26 Z1395 26) 28),Z2653,Z3980⟩,⟨(R u42 Z472 42),(R u42 Z1727 42),(R u57 Z3012 57),(R u42 Z472 42)⟩,⟨Z720,Z2042,Z3501,Z720⟩,⟨(R Z1040 u92 92),(R u42 Z2342 42),Z3830,(R Z1040 u92 92)⟩⟩,⟨⟨Z156,(R u26 Z1512 26),(R u62 Z2768 62),Z4070⟩,⟨Z532,Z1808,(R Z3232 u64 64),Z532⟩,⟨Z779,(R (R u42 Z2141 42) u58 58),Z3651,Z779⟩,⟨(R u85 Z1111 85),Z2392,Z3881,(R u85 Z1111 85)⟩⟩,⟨⟨Z190,Z1572,Z2849,(R (R Z4133 u50 50) u114 114)⟩,⟨Z557,Z1870,Z3299,Z557⟩,⟨Z809,(R (R Z2220 u105 105) u123 123),Z3715,Z809⟩,⟨Z1182,Z2426,Z3917,Z1182⟩⟩,⟨⟨Z382,Z1598,Z2909,Z382⟩,⟨(R Z644 u5 5),(R u101 Z1988 101),Z3337,(R Z644 u5 5)⟩,⟨Z956,Z2258,Z3769,Z956⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3946,(R u57 (R u26 Z1239 26) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R u26 Z1313 26) u58 58),Z2615,Z3954⟩,⟨Z403,(R u28 Z1612 28),(R u57 Z2921 57),Z403⟩,⟨(R Z670 u69 69),(R u101 Z2000 101),Z3424,(R Z670 u69 69)⟩,⟨Z972,(R u124 Z2269 124),Z3789,Z972⟩⟩,⟨⟨(R u1 Z103 1),(R u28 (R u26 Z1405 26) 28),Z2679,Z4033⟩,⟨Z496,Z1771,(R u62 (R u57 Z3106 57) 62),Z496⟩,⟨Z751,Z2050,Z3525,Z751⟩,⟨(R u85 Z1066 85),Z2359,Z3861,(R u85 Z1066 85)⟩⟩,⟨⟨Z176,(R u62 Z1520 62),Z2811,Z4104⟩,⟨Z543,Z1839,Z3237,Z543⟩,⟨Z787,Z2192,Z3661,Z787⟩,⟨(R u21 Z1144 21),Z2409,Z3895,(R u21 Z1144 21)⟩⟩,⟨⟨Z284,Z1584,Z2859,(R (R Z4144 u50 50) u114 114)⟩,⟨Z566,(R u37 Z1911 37),(R Z3314 u126 126),Z566⟩,⟨Z815,Z2228,Z3722,Z815⟩,⟨Z1215,(R Z2456 u64 64),Z3925,Z1215⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1353,Z2627,Z3966⟩,⟨(R u1 Z411 1),(R Z1653 u92 92),(R u57 Z2925 57),(R u1 Z411 1)⟩,⟨Z696,Z2019,Z3439,Z696⟩,⟨(R Z988 u81 81),(R u101 Z2317 101),Z3817,(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1475 85),(R u124 Z2690 124),Z4056⟩,⟨Z517,Z1782,(R u57 Z3118 57),Z517⟩,⟨Z765,(R u57 (R u42 Z2067 42) 57),Z3579,Z765⟩,⟨(R u21 Z1085 21),Z2383,Z3874,(R u21 Z1085 21)⟩⟩,⟨⟨Z181,(R (R Z1551 u90 90) u126 126),Z2815,Z4110⟩,⟨Z547,Z1853,(R (R Z3259 u123 123) u125 125),Z547⟩,⟨Z795,Z2201,Z3670,Z795⟩,⟨(R u85 Z1166 85),Z2415,Z3902,(R u85 Z1166 85)⟩⟩,⟨⟨Z309,Z1588,(R Z2880 u64 64),Z4164⟩,⟨(R Z614 u92 92),(R u101 Z1937 101),Z3321,(R Z614 u92 92)⟩,⟨Z820,(R u42 Z2236 42),Z3756,Z820⟩,⟨Z1221,(R Z2461 u64 64),(R (R Z3932 u50 50) u114 114),Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2642 u113 113) u123 123),(R (R Z3973 u50 50) u114 114)⟩,⟨(R (R Z455 u89 89) u105 105),(R Z1658 u92 92),(R (R u57 Z2929 57) u58 58),(R (R Z455 u89 89) u105 105)⟩,⟨Z717,Z2029,Z3458,Z717⟩,⟨(R Z1036 u92 92),(R u62 Z2332 62),Z3827,(R Z1036 u92 92)⟩⟩,⟨⟨Z139,Z1500,(R Z2696 u114 114),Z4064⟩,⟨Z528,Z1797,(R u62 (R Z3183 u58 58) 62),Z528⟩,⟨Z774,(R u57 Z2080 57),Z3632,Z774⟩,⟨(R u85 Z1107 85),Z2389,Z3878,(R u85 Z1107 85)⟩⟩,⟨⟨Z185,Z1566,Z2837,Z4126⟩,⟨Z554,Z1867,(R u124 Z3295 124),Z554⟩,⟨Z805,(R (R Z2217 u105 105) u123 123),Z3710,Z805⟩,⟨(R u85 Z1170 85),Z2421,(R (R Z3910 u50 50) u114 114),(R u85 Z1170 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1595,Z2893,(R Z349 u69 69)⟩,⟨Z621,(R u101 Z1985 101),Z3328,Z621⟩,⟨Z921,(R u124 Z2255 124),Z3761,Z921⟩,⟨Z1226,Z2482,Z3940,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u28 (R u26 Z1396 26) 28),Z2654,Z4022⟩,⟨(R u42 (R u26 Z475 26) 42),(R (R Z1735 u33 33) u50 50),(R u57 Z3013 57),(R u42 (R u26 Z475 26) 42)⟩,⟨Z723,Z2043,Z3505,Z723⟩,⟨(R Z1041 u92 92),(R u62 Z2343 62),Z3833,(R Z1041 u92 92)⟩⟩,⟨⟨Z160,(R u62 (R u26 Z1513 26) 62),(R (R Z2776 u50 50) u53 53),(R (R Z4071 u50 50) u114 114)⟩,⟨Z533,(R Z1813 u97 97),(R Z3233 u64 64),Z533⟩,⟨Z780,(R (R u42 Z2142 42) u58 58),Z3652,Z780⟩,⟨(R u21 Z1130 21),Z2394,Z3882,(R u21 Z1130 21)⟩⟩,⟨⟨Z247,Z1573,Z2850,Z4134⟩,⟨Z558,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3300,Z558⟩,⟨Z810,Z2223,Z3716,Z810⟩,⟨Z1191,Z2427,Z3918,Z1191⟩⟩,⟨⟨Z391,Z1599,Z2910,Z391⟩,⟨Z645,(R u101 Z1995 101),Z3339,Z645⟩,⟨(R Z957 u17 17),(R u124 Z2259 124),Z3774,(R Z957 u17 17)⟩,⟨(R u57 Z1251 57),Z2594,Z3949,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1341,Z2616,Z3957⟩,⟨Z404,(R Z1630 u64 64),(R u57 Z2922 57),Z404⟩,⟨Z671,Z2009,Z3425,Z671⟩,⟨Z980,(R Z2271 u106 106),Z3791,Z980⟩⟩,⟨⟨(R u65 Z116 65),(R u28 (R u26 Z1406 26) 28),(R u124 Z2681 124),Z4050⟩,⟨(R (R Z510 u90 90) u106 106),Z1773,(R u62 (R u57 Z3111 57) 62),(R (R Z510 u90 90) u106 106)⟩,⟨Z757,Z2051,Z3566,Z757⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2370,Z3866,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z177,Z1529,Z2812,Z4105⟩,⟨Z544,Z1842,Z3246,Z544⟩,⟨Z790,Z2193,Z3665,Z790⟩,⟨(R u85 Z1156 85),Z2412,Z3896,(R u85 Z1156 85)⟩⟩,⟨⟨Z285,Z1585,Z2860,(R (R Z4147 u50 50) u114 114)⟩,⟨Z587,(R u101 Z1932 101),Z3317,Z587⟩,⟨Z816,Z2230,Z3724,Z816⟩,⟨Z1216,(R Z2458 u64 64),Z3928,Z1216⟩⟩⟩,⟨⟨⟨Z35,Z1358,Z2630,Z3969⟩,⟨(R u65 Z434 65),(R Z1654 u92 92),(R u57 Z2926 57),(R u65 Z434 65)⟩,⟨Z697,Z2022,Z3446,Z697⟩,⟨Z989,(R (R Z2325 u105 105) u125 125),Z3823,Z989⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1481 85),(R u124 Z2691 124),(R (R Z4057 u50 50) u114 114)⟩,⟨Z519,Z1785,(R (R u62 (R Z3179 u58 58) 62) u64 64),Z519⟩,⟨Z767,(R u57 (R u42 Z2070 42) 57),Z3613,Z767⟩,⟨(R u85 Z1103 85),Z2385,Z3875,(R u85 Z1103 85)⟩⟩,⟨⟨Z182,Z1553,Z2823,Z4113⟩,⟨Z548,Z1854,(R (R Z3260 u123 123) u125 125),Z548⟩,⟨Z796,Z2203,Z3680,Z796⟩,⟨(R u85 Z1167 85),Z2417,Z3903,(R u85 Z1167 85)⟩⟩,⟨⟨Z331,Z1589,(R Z2884 u64 64),Z331⟩,⟨(R Z615 u92 92),(R u37 Z1960 37),Z3322,(R Z615 u92 92)⟩,⟨Z822,(R u42 Z2238 42),Z3758,Z822⟩,⟨Z1222,Z2468,Z3933,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z2644 u113 113) u123 123),Z3974⟩,⟨Z459,Z1712,(R u57 Z3010 57),Z459⟩,⟨Z718,Z2030,Z3491,Z718⟩,⟨(R Z1037 u92 92),(R u62 (R u42 Z2335 42) 62),Z3828,(R Z1037 u92 92)⟩⟩,⟨⟨Z141,(R u62 (R u26 Z1507 26) 62),Z2753,Z4067⟩,⟨Z530,Z1799,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z530⟩,⟨Z775,(R (R u42 Z2138 42) u58 58),Z3635,Z775⟩,⟨(R u85 Z1109 85),Z2390,Z3879,(R u85 Z1109 85)⟩⟩,⟨⟨Z186,Z1569,Z2838,Z4129⟩,⟨Z555,Z1868,(R u124 Z3296 124),Z555⟩,⟨Z806,(R Z2218 u105 105),Z3712,Z806⟩,⟨(R u85 Z1171 85),Z2424,Z3911,(R u85 Z1171 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1596,Z2907,(R Z352 u69 69)⟩,⟨Z622,(R u101 Z1986 101),Z3331,Z622⟩,⟨(R (R (R Z934 u81 81) u90 90) u114 114),Z2256,Z3762,(R (R (R Z934 u81 81) u90 90) u114 114)⟩,⟨Z1228,Z2486,Z3943,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u28 (R u26 Z1397 26) 28),Z2657,Z4024⟩,⟨(R u42 (R u26 Z478 26) 42),(R (R (R Z1763 u97 97) u106 106) u114 114),(R u57 Z3015 57),(R u42 (R u26 Z478 26) 42)⟩,⟨Z724,Z2045,Z3517,Z724⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u62 Z2345 62),Z3835,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z161,(R u62 Z1516 62),Z2795,Z4072⟩,⟨Z539,(R Z1814 u97 97),(R Z3234 u64 64),Z539⟩,⟨Z781,(R (R u42 Z2143 42) u58 58),Z3653,Z781⟩,⟨(R u21 Z1131 21),Z2399,Z3883,(R u21 Z1131 21)⟩⟩,⟨⟨Z261,Z1580,(R Z2855 u117 117),Z4137⟩,⟨Z560,(R u101 Z1889 101),(R u124 Z3307 124),Z560⟩,⟨Z811,(R u42 Z2224 42),Z3718,Z811⟩,⟨Z1201,Z2428,Z3919,Z1201⟩⟩,⟨⟨Z392,Z1601,Z2911,Z392⟩,⟨Z647,(R u101 Z1996 101),Z3341,Z647⟩,⟨Z967,(R u124 Z2266 124),Z3784,Z967⟩,⟨(R u28 (R u26 Z1291 26) 28),Z2598,Z3951,(R u28 (R u26 Z1291 26) 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
