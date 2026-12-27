import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2675971 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 86871619387416) (lf 286725) (lf 286725)) (lf 106113677861009) (lf 869298094524989600) (lf 136905372803303)) (node (node (lf 110510650499205) (lf 12215148598) (lf 110510650499205) (lf 110510650499205)) (lf 101716705222793) (lf 7315496973) (lf 2072825)) (node (node (lf 117110136283269) (lf 12214362166) (lf 117110136283269) (lf 117110136283269)) (lf 106114751766697) (lf 122609976533143) (lf 3416479)) (node (node (lf 1269787) (lf 1736811) (lf 1269787) (lf 1269787)) (lf 35738221977645) (lf 53332690001951) (lf 3539277))) (node (node (node (lf 1409359877) (lf 16107372568) (lf 1409359877) (lf 1409359877)) (lf 29139809902597) (lf 8412670172896167502018) (lf 876643)) (node (node (lf 112710479093893) (lf 15302156388) (lf 112710479093893) (lf 112710479093893)) (lf 1925307) (lf 14966989007) (lf 8523800663)) (node (node (lf 30238650327059) (lf 14228652096) (lf 30238650327059) (lf 30238650327059)) (lf 33538661720085) (lf 123709622509769) (lf 3522845)) (node (node (lf 85837127663781805736230924) (lf 126458870415456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100905906333) (lf 140202699612319) (lf 3408231))) (node (node (node (lf 13221798021) (lf 123155772080156) (lf 13221798021) (lf 13221798021)) (lf 30239724216359) (lf 7896134315035445444742) (lf 1957999)) (node (node (lf 7674638247921714299016) (lf 100066832859176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906349229) (lf 132505178579145) (lf 8389369917)) (node (node (lf 118208171532435) (lf 15033172035) (lf 118208171532435) (lf 118208171532435)) (lf 855785096552431766) (lf 8265118743802991411352) (lf 3326251)) (node (node (lf 105014031999119) (lf 138553901154406) (lf 105014031999119) (lf 105014031999119)) (lf 106115691372719) (lf 1013431976714698912) (lf 3375481))) (node (node (node (lf 13355901063) (lf 13423067166) (lf 13355901063) (lf 13355901063)) (lf 6715398561535624495238) (lf 8560262138234951729288) (lf 1085498367919587536)) (node (node (lf 29139004497941) (lf 105565196386356) (lf 29139004497941) (lf 29139004497941)) (lf 12819226767) (lf 119311307415701) (lf 8523817025)) (node (node (lf 10330573011789929414664) (lf 17047249022) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 136902151184537) (lf 121510733455517) (lf 3408193)) (node (lf 53328528777241) (lf 4362575905) (lf 108203214782563847118569510) (lf 86871082516496)))) (node (node (node (node (lf 1106053) (lf 98966247473176) (lf 1106053) (lf 1106053)) (lf 7084274890716363292816) (lf 680003) (lf 128108608430249)) (node (node (lf 110511187435657) (lf 1597475) (lf 110511187435657) (lf 110511187435657)) (lf 8560081976655523119240) (lf 15906513101) (lf 2072805)) (node (node (lf 7822230220957683957892) (lf 117659958689846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132504104607917) (lf 118761685827734) (lf 3178761)) (node (node (lf 87421711769747) (lf 16913170556) (lf 87421711769747) (lf 87421711769747)) (lf 68723570810925) (lf 69825364418591) (lf 3539287))) (node (node (node (lf 2483200005) (lf 86871887822876) (lf 2483200005) (lf 2483200005)) (lf 55528894275589) (lf 56630687948871) (lf 68726792429645)) (node (node (lf 918828892453707908) (lf 1925155) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094042157) (lf 13893165199) (lf 7986667575)) (node (node (lf 47832446984199) (lf 126456722931776) (lf 47832446984199) (lf 47832446984199)) (lf 11363464594523139899412) (lf 119311441666201) (lf 3227943)) (node (node (lf 8117414157133615939724) (lf 136354475212896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738356244535) (lf 140202699514015) (lf 3309933))) (node (node (node (lf 2617319431) (lf 16107405340) (lf 2617319431) (lf 2617319431)) (lf 56627600613383) (lf 128106595147973) (lf 140203907735783)) (node (node (lf 1204243) (lf 13423149096) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 132505178579089) (lf 8523833407)) (node (node (lf 118209782210711) (lf 15435874371) (lf 118209782210711) (lf 118209782210711)) (lf 104465886920854) (lf 1794139) (lf 3391797)) (node (node (lf 8191210140627843072142) (lf 16644923512) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 140200686117039) (lf 1876069) (lf 3506553))) (node (node (node (lf 22541129293831) (lf 125354929586206) (lf 22541129293831) (lf 22541129293831)) (lf 22542605918217) (lf 1695949) (lf 1085498367650955440)) (node (node (lf 86321931657363) (lf 14228553780) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 14295802005) (lf 8389402689)) (node (node (lf 84122774184073) (lf 15302459492) (lf 84122774184073) (lf 84122774184073)) (lf 9150418326558640242840) (lf 123709890928797) (lf 3178821)) (node (lf 106113677910173) (lf 106115691389105) (lf 130857454854342) (lf 9664225296)))) (node (node (node (node (lf 1204359) (lf 13087473688) (lf 1204359) (lf 1204359)) (lf 319523) (lf 1613893) (lf 136905372803273)) (node (node (lf 7379382255801213173892) (lf 1638563) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 368675) (lf 13758931085) (lf 1876149)) (node (node (lf 30238247673875) (lf 15772074038) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607889) (lf 66526963769431) (lf 3277077)) (node (node (lf 120409073885339) (lf 126458199326806) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472891) (lf 123710025162959) (lf 3408225))) (node (node (node (lf 10000343173) (lf 98966515908636) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 118211393167559) (lf 132507057823949)) (node (node (lf 113811198828687) (lf 1966243) (lf 113811198828687) (lf 113811198828687)) (lf 7315234829) (lf 8781650092566125265038) (lf 136904768684216)) (node (node (lf 118207768879251) (lf 138551351017536) (lf 118207768879251) (lf 118207768879251)) (lf 1499191) (lf 123709622493337) (lf 3457321)) (node (node (lf 52231030448159) (lf 15772450916) (lf 52231030448159) (lf 52231030448159)) (lf 69823216705591) (lf 6510288977) (lf 3285391))) (node (node (node (lf 4765048839) (lf 10603487262) (lf 4765048839) (lf 4765048839)) (lf 100617059377319) (lf 119310502125705) (lf 140203907735727)) (node (node (lf 10134659219) (lf 125355600674856) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 132506252353681) (lf 17114710206)) (node (node (lf 7896026205551489900690) (lf 1925315) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 136902151184567) (lf 122060556427418) (lf 3522869)) (node (node (lf 35736342749213) (lf 17047576702) (lf 35736342749213) (lf 35736342749213)) (lf 140200551866527) (lf 130307766132933) (lf 3391869))) (node (node (node (lf 22541666164741) (lf 136350046027806) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331913224) (lf 1695939) (lf 974931)) (node (node (lf 117110136283283) (lf 126455917625396) (lf 117110136283283) (lf 117110136283283)) (lf 26941055115281) (lf 47834326425623) (lf 3187075)) (node (node (lf 88520954912905) (lf 1966280) (lf 88520954912905) (lf 88520954912905)) (lf 4094124083) (lf 139103053717709) (lf 3293509)) (node (lf 106113677910161) (lf 106115557171361) (lf 1071984270166769830) (lf 117657408552976)))) (node (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (lf 1368227) (lf 112713432342661) (lf 9150666052579048063144)) (node (node (lf 9887797121270329483268) (lf 14362632278) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1417379) (lf 8707854109071898083468) (lf 8121147495)) (node (node (lf 47830836387863) (lf 139650191573046) (lf 47830836387863) (lf 47830836387863)) (lf 3557187603) (lf 1549291054346977304) (lf 3473689)) (node (node (lf 981886983818403986) (lf 136353804124246) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472885) (lf 123710025097375) (lf 3391845))) (node (node (node (lf 11074117765) (lf 13087506460) (lf 11074117765) (lf 11074117765)) (lf 8412490009117514285188) (lf 118210990497927) (lf 132507057627309)) (node (node (lf 927837191354310790) (lf 16912769148) (lf 927837191354310790) (lf 927837191354310790)) (lf 12684992677) (lf 132505178595529) (lf 8389615725)) (node (node (lf 100615582834823) (lf 1736771) (lf 100615582834823) (lf 100615582834823)) (lf 11437512780695877238806) (lf 136904298930377) (lf 3195179)) (node (node (lf 86441664369572614550765582) (lf 139653278580836) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 96114251527134608856825886) (lf 123710025179297) (lf 3391859))) (node (node (node (lf 13355786375) (lf 100066161770526) (lf 13355786375) (lf 13355786375)) (lf 127005875314855) (lf 119311039013001) (lf 132507192107241)) (node (node (lf 1220629) (lf 136350717116456) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 6107619411) (lf 8523849849)) (node (node (lf 48929945329673) (lf 16644595832) (lf 48929945329673) (lf 48929945329673)) (lf 106115288703145) (lf 123709890978005) (lf 3506487)) (node (node (lf 53328528793625) (lf 138555109113976) (lf 53328528793625) (lf 53328528793625)) (lf 7084410014100092207262) (lf 57731273252903) (lf 3539327))) (node (node (node (lf 92919001325703) (lf 11275624488) (lf 92919001325703) (lf 92919001325703)) (lf 101716168335497) (lf 1925339) (lf 811091)) (node (node (lf 117108257235077) (lf 136351522422836) (lf 117108257235077) (lf 117108257235077)) (lf 97318524493969) (lf 103367511432038939215052822) (lf 3260675)) (node (node (lf 7969822190145161576596) (lf 14363033686) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104466222637210) (lf 9298167940976811278492) (lf 3162443)) (node (lf 123705863938201) (lf 869299194305118384) (lf 66527500754985) (lf 136349106503696))))) (node (node (node (node (node (lf 286727) (lf 10200834072) (lf 286727) (lf 286727)) (lf 123705863905425) (lf 1597507) (lf 132506789404873)) (node (node (lf 92919001325701) (lf 12885426211) (lf 92919001325701) (lf 92919001325701)) (lf 128105521160329) (lf 100344827939109294114897932) (lf 2040037)) (node (node (lf 6641530511650192507012) (lf 13087719478) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 97318390276241) (lf 122060287959238) (lf 3514795)) (node (node (lf 17044376608787) (lf 1925332) (lf 17044376608787) (lf 17044376608787)) (lf 35738221977629) (lf 69825498701855) (lf 3359063))) (node (node (node (lf 2483101701) (lf 136349643374616) (lf 2483101701) (lf 2483101701)) (lf 55528894308389) (lf 8412634141899923931268) (lf 1941739)) (node (node (lf 112711552966797) (lf 15435874339) (lf 112711552966797) (lf 112711552966797)) (lf 1053944579064430754) (lf 16040730831) (lf 8523800631)) (node (node (lf 47832446984211) (lf 117660629778496) (lf 47832446984211) (lf 47832446984211)) (lf 1387141674136125476) (lf 136904298930391) (lf 3490079)) (node (node (lf 6936696433977169445004) (lf 15033262176) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 7084401006900703232156) (lf 140202699579599) (lf 3457383))) (node (node (node (lf 7231862348606289805445) (lf 125354795368476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628003282983) (lf 8486430125394151096454) (lf 69826438291535)) (node (node (lf 7674638256168252850316) (lf 105564391079976) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218125) (lf 114912724066449) (lf 14020088513050138345532)) (node (node (lf 118209782145171) (lf 15033983072) (lf 118209782145171) (lf 118209782145171)) (lf 104465954168998) (lf 9150593986187843240088) (lf 3178801)) (node (node (lf 122606218043535) (lf 139653412798566) (lf 122606218043535) (lf 122606218043535)) (lf 106115691372703) (lf 1013431976446263456) (lf 3408249))) (node (node (node (lf 13356032135) (lf 14228373534) (lf 13356032135) (lf 13356032135)) (lf 8486285992611741450374) (lf 8560262142083443769480) (lf 1085498367919587504)) (node (node (lf 29138736029701) (lf 12080144436) (lf 29138736029701) (lf 29138736029701)) (lf 16040583343) (lf 14832804037) (lf 8523620417)) (node (node (lf 10330573015638421454856) (lf 1736904) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 136901614182553) (lf 139103053766813) (lf 3440961)) (node (lf 53328528777233) (lf 11806208975238779502624) (lf 131407277777095) (lf 10939924496)))) (node (node (node (node (lf 1204357) (lf 100065759117336) (lf 1204357) (lf 1204357)) (lf 8264866511433774596240) (lf 811075) (lf 132506789388489)) (node (node (lf 110512261177481) (lf 1335363) (lf 110512261177481) (lf 110512261177481)) (lf 8560118005452542083208) (lf 14027432077) (lf 2072789)) (node (node (lf 7822230220957885309060) (lf 123157516910646) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 132503030833297) (lf 999917878962077846) (lf 3178765)) (node (node (lf 102815008792731) (lf 17047388286) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810909) (lf 123710025195735) (lf 3178841))) (node (node (node (lf 4630683653) (lf 10469269532) (lf 4630683653) (lf 4630683653)) (lf 88255274378863047984037892) (lf 56630687883271) (lf 68726792429613)) (node (node (lf 17043571204103) (lf 1335403) (lf 17043571204103) (lf 17043571204103)) (lf 7315267629) (lf 16040845519) (lf 2039929)) (node (node (lf 84023517438318590189256710) (lf 15772155968) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1387141674136010772) (lf 136903762043033) (lf 3309863)) (node (node (lf 8117414155484147122316) (lf 138553498501216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738356211759) (lf 8265145767599913156766) (lf 3342701))) (node (node (node (lf 4764803079) (lf 136349911810076) (lf 4764803079) (lf 4764803079)) (lf 56628540203047) (lf 110514274869385) (lf 132507192058063)) (node (node (lf 1543675923) (lf 14228455464) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 132506252353737) (lf 115457101795695841518534718)) (node (node (lf 118209782145159) (lf 15436636262) (lf 118209782145159) (lf 118209782145159)) (lf 106115288719541) (lf 14967087323) (lf 3424565)) (node (node (lf 1318945) (lf 16912449643) (lf 1318945) (lf 1318945)) (lf 140200686117023) (lf 13134568226422340206660) (lf 3539321))) (node (node (node (lf 22541666164743) (lf 126454441230366) (lf 22541666164743) (lf 22541666164743)) (lf 10920940892388331929636) (lf 1679555) (lf 1085497268139327664)) (node (node (lf 99516071190675) (lf 117659824472116) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622121) (lf 990910679573102740) (lf 8120967233)) (node (node (lf 88520954929289) (lf 15436677222) (lf 88520954929289) (lf 88520954929289)) (lf 9150449853405299277976) (lf 139103322218701) (lf 3195205)) (node (lf 123705863954589) (lf 106115691389089) (lf 130857454854310) (lf 13087408144)))) (node (node (node (node (lf 1335431) (lf 13423018008) (lf 1335431) (lf 1335431)) (lf 417827) (lf 1459208065340948484) (lf 136905372803241)) (node (node (lf 1155085) (lf 1736739) (lf 1155085) (lf 1155085)) (lf 385059) (lf 15906611405) (lf 1745077)) (node (node (lf 47830433718291) (lf 16107618358) (lf 47830433718291) (lf 47830433718291)) (lf 7084346957107568115856) (lf 53332287348761) (lf 3277079)) (node (node (lf 837756402579759250) (lf 14362173526) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021021) (lf 140202833862871) (lf 3514795))) (node (node (node (lf 11074084997) (lf 100066027552796) (lf 11074084997) (lf 11074084997)) (lf 125905424130181) (lf 127007486189767) (lf 132507057823917)) (node (node (lf 783713206245908614) (lf 16643981347) (lf 783713206245908614) (lf 783713206245908614)) (lf 11879686309) (lf 1712209) (lf 8523849851)) (node (node (lf 87421443301511) (lf 139650862661696) (lf 87421443301511) (lf 87421443301511)) (lf 11437260579116744491030) (lf 136903762026697) (lf 3506473)) (node (node (lf 17044242358287) (lf 16107995236) (lf 17044242358287) (lf 17044242358287)) (lf 34638307647519) (lf 106389051217826615441096736) (lf 3342703))) (node (node (node (lf 9597689991) (lf 10940039198) (lf 9597689991) (lf 9597689991)) (lf 96218610196615) (lf 128106595147913) (lf 140203773452495)) (node (node (lf 10403094675) (lf 126455112319016) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 8265082710607389065360) (lf 17114579134)) (node (node (lf 7896026205551489900678) (lf 1966147) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107875993) (lf 1810525) (lf 3359031)) (node (node (lf 53328528793629) (lf 16644964472) (lf 53328528793629) (lf 53328528793629)) (lf 140200551833775) (lf 130307497435301) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 138549069316126) (lf 22541666230281) (lf 22541666230281)) (lf 92919941079177) (lf 1794255) (lf 974899)) (node (node (lf 99516339658901) (lf 12080472116) (lf 99516339658901) (lf 99516339658901)) (lf 35737416572945) (lf 103366625961301253300994070) (lf 3195139)) (node (node (lf 101715631349909) (lf 16644636792) (lf 101715631349909) (lf 101715631349909)) (lf 12819341499) (lf 121510330736797) (lf 3342661)) (node (lf 123705863954577) (lf 106115557105825) (lf 1908841) (lf 123154966773776)))) (node (node (node (node (lf 873787397950718084) (lf 125354526933016) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 125908377215173) (lf 9150634525732254580904)) (node (node (lf 112709673787525) (lf 15033172003) (lf 112709673787525) (lf 112709673787525)) (lf 1532077) (lf 6375989319) (lf 8121147479)) (node (node (lf 30238247673863) (lf 12885450816) (lf 30238247673863) (lf 30238247673863)) (lf 3691405331) (lf 123709622509781) (lf 3490073)) (node (node (lf 981886983952621714) (lf 138552827412566) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557073053) (lf 140202833862815) (lf 3457381))) (node (node (node (lf 13221601413) (lf 13423050780) (lf 13221601413) (lf 13221601413)) (lf 8412526037914533249156) (lf 127007083520135) (lf 9298240007368016167084)) (node (node (lf 9346855575561) (lf 17046683683) (lf 9346855575561) (lf 9346855575561)) (lf 11611185293) (lf 132506252353743) (lf 8389615677)) (node (node (lf 118207768879239) (lf 1736899) (lf 118207768879239) (lf 118207768879239)) (lf 11437512784544503480342) (lf 123709622395033) (lf 3244331)) (node (node (lf 88521357615255) (lf 15772467302) (lf 88521357615255) (lf 88521357615255)) (lf 106115691405495) (lf 1013431976714764496) (lf 3506547))) (node (node (node (lf 10134610055) (lf 105563719991326) (lf 10134610055) (lf 10134610055)) (lf 127004935774343) (lf 8560262142083443769540) (lf 132507192107217)) (node (node (lf 29138736029715) (lf 138549740404776) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 5839151123) (lf 8523849825)) (node (node (lf 10330320810210796666888) (lf 16912449603) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115288703129) (lf 139103322218715) (lf 3522871)) (node (node (lf 53328528793617) (lf 139654620758136) (lf 53328528793617) (lf 53328528793617)) (lf 9371810785588751483038) (lf 108203214782563847118798918) (lf 3211649))) (node (node (node (lf 110511187370119) (lf 12080021539) (lf 110511187370119) (lf 110511187370119)) (lf 101716168319113) (lf 1053962173398220994) (lf 811059)) (node (node (lf 117110136316053) (lf 138550545711156) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849705) (lf 103367511432038389123694614) (lf 3293443)) (node (node (lf 7969822186296669536392) (lf 15034122336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1548349) (lf 9298154428528259072156) (lf 3244363)) (node (lf 106113677893777) (lf 869299194305118368) (lf 66527500738601) (lf 138548129792016))))) (node (node (node (node (node (lf 286739) (lf 10939990040) (lf 286739) (lf 286739)) (lf 123708011454617) (lf 565315) (lf 132506789404841)) (node (node (lf 110511187370117) (lf 12886237248) (lf 110511187370117) (lf 110511187370117)) (lf 6789194545579406164104) (lf 14027432133) (lf 2040021)) (node (node (lf 7822122132367603810436) (lf 13423263798) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030833321) (lf 999917878962077846) (lf 3547567)) (node (node (lf 32437673631771) (lf 1966292) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311925) (lf 52232909938719) (lf 3408215))) (node (node (node (lf 4630585349) (lf 138548666662936) (lf 4630585349) (lf 4630585349)) (lf 55528088969221) (lf 8412670172895966150788) (lf 1958123)) (node (node (lf 918820095555379332) (lf 15436374118) (lf 918820095555379332) (lf 918820095555379332)) (lf 1417261) (lf 14966972615) (lf 7986798679)) (node (node (lf 30238650327047) (lf 123158187999296) (lf 30238650327047) (lf 30238650327047)) (lf 1387141674136125460) (lf 123709622509721) (lf 3309861)) (node (node (lf 8117288054694580748428) (lf 15772418144) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9298010295745849426076) (lf 122609976598687) (lf 3539303))) (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (lf 30239321546759) (lf 8486466154191170060422) (lf 69826438291503)) (node (node (lf 7674638256168252850312) (lf 11274838056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8707709976289488437388) (lf 132506252353741) (lf 139104060407996)) (node (node (lf 100615985488007) (lf 15301640259) (lf 100615985488007) (lf 100615985488007)) (lf 104465954168982) (lf 9150562459341049888920) (lf 3211569)) (node (node (lf 7010483411371519295630) (lf 1966315) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 140200686117047) (lf 1013430876934635680) (lf 3449251))) (node (node (node (lf 1122313) (lf 117658348077086) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 8560262142083443753096) (lf 8892402629997261095088)) (node (node (lf 29139004465157) (lf 13087703092) (lf 29139004465157) (lf 29139004465157)) (lf 16040452239) (lf 121510330671253) (lf 8389599329)) (node (node (lf 10330573015638421438472) (lf 14362935382) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 7084382990303170461848) (lf 123709890928845) (lf 3522881)) (node (lf 53328528744465) (lf 106115691421873) (lf 128108608413863) (lf 98965710602256)))) (node (node (node (node (lf 1335429) (lf 105563317338136) (lf 1335429) (lf 1335429)) (lf 1335331) (lf 1614019) (lf 132506789388457)) (node (node (lf 110512261243017) (lf 1597603) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123400) (lf 14832738501) (lf 2072757)) (node (node (lf 1237015) (lf 125356540198966) (lf 1237015) (lf 1237015)) (lf 132504104607913) (lf 122060220711062) (lf 3244301)) (node (node (lf 120407194837147) (lf 123159664394326) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187765) (lf 140202833862875) (lf 3318163))) (node (node (node (lf 4630814725) (lf 10940022812) (lf 4630814725) (lf 4630814725)) (lf 99517413531813) (lf 12027664488512300269574) (lf 13429788191944845393964)) (node (node (lf 25840603766799) (lf 1925283) (lf 25840603766799) (lf 25840603766799)) (lf 4094009381) (lf 14966972559) (lf 8121032793)) (node (node (lf 87421443301523) (lf 16107700288) (lf 87421443301523) (lf 87421443301523)) (lf 101716973625493) (lf 123709622493385) (lf 3375401)) (node (node (lf 8117414157133615890572) (lf 139653010145376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738356211743) (lf 9371950412022486253726) (lf 3211631))) (node (node (node (lf 2617434119) (lf 138548935098396) (lf 2617434119) (lf 2617434119)) (lf 56628540137479) (lf 119311039013063) (lf 132507192058031)) (node (node (lf 5570207763) (lf 117659019165736) (lf 5570207763) (lf 5570207763)) (lf 4228243495) (lf 123709085524113) (lf 140203773386943)) (node (node (lf 6715326495144419672198) (lf 1925187) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288719529) (lf 14832853147) (lf 3473717)) (node (node (lf 18144022470681) (lf 16913358972) (lf 18144022470681) (lf 18144022470681)) (lf 105015911309471) (lf 13134568226422340206628) (lf 3187075))) (node (node (node (lf 13745036271621) (lf 15771877406) (lf 13745036271621) (lf 13745036271621)) (lf 10920940888539839889416) (lf 1794253) (lf 1007735)) (node (node (lf 117108257235091) (lf 123157382692916) (lf 117108257235091) (lf 117108257235091)) (lf 26941189333009) (lf 1761367) (lf 1729451534465105984)) (node (node (lf 101715631349911) (lf 1638507) (lf 101715631349911) (lf 101715631349911)) (lf 1531963) (lf 123709890863261) (lf 3227973)) (node (lf 106113677910169) (lf 106115691323553) (lf 1071984270166769830) (lf 13422952464)))) (node (node (node (node (lf 1597575) (lf 14228324376) (lf 1597575) (lf 1597575)) (lf 811043) (lf 117111747322053) (lf 132506789159081)) (node (node (lf 15944059559941) (lf 1736867) (lf 15944059559941) (lf 15944059559941)) (lf 10994736881380318609442) (lf 14832738445) (lf 1135043460841767092)) (node (node (lf 17044108140551) (lf 136351656640566) (lf 17044108140551) (lf 17044108140551)) (lf 3691421747) (lf 66526426882073) (lf 3375385)) (node (node (lf 981871590655615122) (lf 15772336214) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557138605) (lf 123710025162911) (lf 3539297))) (node (node (node (lf 13221568645) (lf 105563585773596) (lf 13221568645) (lf 13221568645)) (lf 6641602578041397330052) (lf 113812943986823) (lf 139104396091597)) (node (node (lf 927828394321764486) (lf 16644333688) (lf 927828394321764486) (lf 927828394321764486)) (lf 12685025453) (lf 53331750395921) (lf 8255135803)) (node (node (lf 100615985504407) (lf 1638467) (lf 100615985504407) (lf 100615985504407)) (lf 11437512784544503578662) (lf 119311307448473) (lf 3522857)) (node (node (lf 86440483642843358226989070) (lf 136354743648356) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 69823216672815) (lf 123710025212121) (lf 3482023))) (node (node (node (lf 10134560903) (lf 92369580261406) (lf 10134560903) (lf 10134560903)) (lf 127005338443943) (lf 114912455598217) (lf 8855513644349823500462)) (node (node (lf 10403111059) (lf 15771959336) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 8855378520966094717072) (lf 140203706269886)) (node (node (lf 7896026205551422750854) (lf 1966275) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297257) (lf 68725987057741) (lf 3408183)) (node (node (lf 18144022437905) (lf 16913399932) (lf 18144022437905) (lf 18144022437905)) (lf 140200551833759) (lf 1062977070777794724) (lf 3359103))) (node (node (node (lf 9740061023700435124228) (lf 139648580960286) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 101716705222823) (lf 1925327) (lf 1007699)) (node (node (lf 117108525703317) (lf 15772057652) (lf 117108525703317) (lf 117108525703317)) (lf 11215908654132681342992) (lf 103367511432038939215151126) (lf 3227907)) (node (node (lf 6789122479188201341064) (lf 16913072252) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685107355) (lf 139103053717661) (lf 3162439)) (node (lf 123708011454623) (lf 106115288670369) (lf 66527500755045) (lf 125353990062096)))) (node (node (node (node (lf 1089541) (lf 126454038577176) (lf 1089541) (lf 1089541)) (lf 29140078370853) (lf 117111478853765) (lf 893035)) (node (node (lf 95118293082253) (lf 15033720928) (lf 95118293082253) (lf 95118293082253)) (lf 1433763) (lf 7449731143) (lf 8121147447)) (node (node (lf 47830433718279) (lf 13087801408) (lf 47830433718279) (lf 47830433718279)) (lf 3959840787) (lf 119311441764553) (lf 3522841)) (node (node (lf 1286173) (lf 139652339056726) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 140202699612375) (lf 3539301))) (node (node (node (lf 11074183301) (lf 14228357148) (lf 11074183301) (lf 11074183301)) (lf 8412526040113556504708) (lf 127008023109831) (lf 8855504637150434525356)) (node (node (lf 82209907429036952849072136) (lf 17046986878) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218149) (lf 123709085573265) (lf 8389501021)) (node (node (lf 118209782161559) (lf 14362001475) (lf 118209782161559) (lf 118209782161559)) (lf 105015777091751) (lf 136904298930329) (lf 3260715)) (node (node (lf 122606352326807) (lf 16108011622) (lf 122606352326807) (lf 122606352326807)) (lf 106115691405471) (lf 8302034753247350751392) (lf 3539315))) (node (node (node (lf 11208351879) (lf 10603749406) (lf 11208351879) (lf 11208351879)) (lf 127005875364007) (lf 7969930299079227113608) (lf 132507192074417)) (node (node (lf 29139004465171) (lf 139649252048936) (lf 29139004465171) (lf 29139004465171)) (lf 11745419407) (lf 6107586579) (lf 8523849793)) (node (node (lf 84628054144109948558278664) (lf 16913031292) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 106115288604825) (lf 123709890977949) (lf 3277119)) (node (node (lf 18143888220177) (lf 139654889193596) (lf 18143888220177) (lf 18143888220177)) (lf 9371806279240076607646) (lf 108203214782563847118798886) (lf 3342721))) (node (node (node (lf 110512261111943) (lf 12080930868) (lf 110512261111943) (lf 110512261111943)) (lf 128105521160357) (lf 1679437) (lf 679987)) (node (node (lf 117108525670533) (lf 139650057355316) (lf 117108525670533) (lf 117108525670533)) (lf 106114751783057) (lf 122610110881991) (lf 3326211)) (node (node (lf 7969822190145161576584) (lf 15302557796) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064504349) (lf 1826911) (lf 3293515)) (node (lf 123705863938193) (lf 869299194305052832) (lf 132506789404901) (lf 139647641436176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 92369177608216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454609) (lf 581699) (lf 136904835915977)) (node (node (lf 110512261111941) (lf 548899) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034123428) (lf 14832771277) (lf 2039989)) (node (node (lf 7822230220957885309074) (lf 14228570166) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 106114751766673) (lf 122060287959190) (lf 3383707)) (node (node (lf 50029859676187) (lf 16644735096) (lf 50029859676187) (lf 50029859676187)) (lf 33538661785629) (lf 52232641437727) (lf 3490135))) (node (node (node (lf 4630618117) (lf 139648178307096) (lf 4630618117) (lf 4630618117)) (lf 55528894341157) (lf 1630279) (lf 1941613)) (node (node (lf 918828891648401540) (lf 876579) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288703013) (lf 16040714439) (lf 7986798647)) (node (node (lf 47832447049751) (lf 125357211287616) (lf 47832447049751) (lf 47832447049751)) (lf 1387137825643986964) (lf 136903762043081) (lf 3211559)) (node (node (lf 8117414157133615939732) (lf 16107962464) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 140202699579551) (lf 3178861))) (node (node (node (lf 1543577607) (lf 15771861020) (lf 1543577607) (lf 1543577607)) (lf 56628540153895) (lf 8486466157489704943750) (lf 13503584176538449985582)) (node (node (lf 7674638256168252833928) (lf 13087604776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 123709085556881) (lf 2089087)) (node (node (lf 118208171532423) (lf 15302418532) (lf 118208171532423) (lf 118208171532423)) (lf 101167352037526) (lf 9150593986187708924056) (lf 3375413)) (node (node (lf 8191210140627843104918) (lf 16643981419) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691307167) (lf 6913040483) (lf 3473785))) (node (node (node (lf 13745036271623) (lf 123155906297886) (lf 13745036271623) (lf 13745036271623)) (lf 1384489) (lf 12175328519692063703106) (lf 1085498367919390896)) (node (node (lf 10182728842672787832836) (lf 13423247412) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8781505959783715618958) (lf 14832803989) (lf 8389599297)) (node (node (lf 88520954929301) (lf 15034024032) (lf 88520954929301) (lf 88520954929301)) (lf 9150449853405433594008) (lf 139103322218709) (lf 3547567)) (node (lf 53330676293657) (lf 106115691421857) (lf 131407143297191) (lf 100065222246416)))) (node (node (node (node (lf 1597573) (lf 10201096216) (lf 1597573) (lf 1597573)) (lf 303139) (lf 1630403) (lf 136904835899593)) (node (node (lf 6198790635083801870468) (lf 1638435) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034107016) (lf 15906480325) (lf 1876181)) (node (node (lf 17044108140563) (lf 126456051843126) (lf 17044108140563) (lf 17044108140563)) (lf 132503030800529) (lf 1777753) (lf 3457297)) (node (node (lf 120407060603027) (lf 125358687682646) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187741) (lf 123710025195679) (lf 3375457))) (node (node (node (lf 9463472261) (lf 92369446043676) (lf 9463472261) (lf 9463472261)) (lf 95119098552453) (lf 12027736546106338197510) (lf 139104396091621)) (node (node (lf 87420906365063) (lf 1966115) (lf 87420906365063) (lf 87420906365063)) (lf 7315365933) (lf 16040714383) (lf 1693419988264484952)) (node (node (lf 100615582834835) (lf 136352327729216) (lf 100615582834835) (lf 100615582834835)) (lf 846777897163456660) (lf 136904298930389) (lf 3408169)) (node (node (lf 1302559) (lf 126459138850916) (lf 1302559) (lf 1302559)) (lf 34638576148511) (lf 1843297) (lf 3244399))) (node (node (node (lf 4764917767) (lf 139648446742556) (lf 4764917767) (lf 4764917767)) (lf 88859811084653856798556166) (lf 114912455614601) (lf 140203907735759)) (node (node (lf 1812127763) (lf 123156577386536) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 132505178546321) (lf 17114710238)) (node (node (lf 7895918115861830975622) (lf 1597547) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288719513) (lf 14967070875) (lf 3506485)) (node (node (lf 18144022470673) (lf 17046683755) (lf 18144022470673) (lf 18144022470673)) (lf 140200551866551) (lf 13134550210374361710628) (lf 3219847))) (node (node (node (lf 22541129293829) (lf 16107421726) (lf 22541129293829) (lf 22541129293829)) (lf 10920940892388331929608) (lf 1925325) (lf 974947)) (node (node (lf 117108525670547) (lf 125356405981236) (lf 117108525670547) (lf 117108525670547)) (lf 35737416605737) (lf 48934106488855) (lf 3162371)) (node (node (lf 119307817394327) (lf 1925320) (lf 119307817394327) (lf 119307817394327)) (lf 4228358203) (lf 139103322218653) (lf 3260741)) (node (lf 123705863954585) (lf 106115557171377) (lf 127558852591782) (lf 14228258832)))) (node (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (lf 1351843) (lf 125907840344261) (lf 136904835670185)) (node (node (lf 24740957921293) (lf 14362001443) (lf 24740957921293) (lf 24740957921293)) (lf 1433773) (lf 15906480269) (lf 8523817079)) (node (node (lf 30238650343447) (lf 138550679928886) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 66526963769369) (lf 3408153)) (node (node (lf 981886983952629915) (lf 16107880534) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557138589) (lf 140202833862863) (lf 3375461))) (node (node (node (lf 10000375941) (lf 10469531676) (lf 10000375941) (lf 10000375941)) (lf 8412526040113757855906) (lf 127008023060679) (lf 139104396091565)) (node (node (lf 927837190414786694) (lf 16912449571) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906250925) (lf 123709085573321) (lf 2072701)) (node (node (lf 118208171548823) (lf 1638595) (lf 118208171548823) (lf 118208171548823)) (lf 11437512784544503578646) (lf 136903762026649) (lf 3162411)) (node (node (lf 86441664369572614550798358) (lf 138553766936676) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216672799) (lf 123710025212065) (lf 3359091))) (node (node (node (lf 11208302727) (lf 98966650126366) (lf 11208302727) (lf 11208302727)) (lf 100616656707719) (lf 119310502109321) (lf 9372022478413690945710)) (node (node (lf 84672462880915) (lf 16107503656) (lf 84672462880915) (lf 84672462880915)) (lf 11879702671) (lf 8855446076609906966672) (lf 140203706269886)) (node (node (lf 1253401) (lf 16643981379) (lf 1253401) (lf 1253401)) (lf 136901614297241) (lf 68725987057693) (lf 3473719)) (node (node (lf 35736342749209) (lf 17047617662) (lf 35736342749209) (lf 35736342749209)) (lf 140200551768223) (lf 1892455) (lf 3383707))) (node (node (node (lf 92918464454791) (lf 11274616867) (lf 92918464454791) (lf 92918464454791)) (lf 97318121824393) (lf 1794243) (lf 1007667)) (node (node (lf 99516071190661) (lf 16107601972) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783081) (lf 103367511405016791359471638) (lf 3252619)) (node (node (lf 7969714099905612644488) (lf 17047289982) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819325083) (lf 139103053652125) (lf 3227975)) (node (lf 106113677893785) (lf 7121298999747529801888) (lf 57731273498665) (lf 16107307024)))) (node (node (node (node (lf 872488965) (lf 15771828248) (lf 872488965) (lf 872488965)) (lf 55528357437477) (lf 117111747289221) (lf 909419)) (node (node (lf 112710479126669) (lf 15301640227) (lf 112710479126669) (lf 112710479126669)) (lf 1532079) (lf 14027448519) (lf 8523800679)) (node (node (lf 47832447000599) (lf 13423345728) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 119311441764505) (lf 3490077)) (node (node (lf 85837127663781805736280084) (lf 125359358771296) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139101174472861) (lf 122610245099679) (lf 3359079))) (node (node (node (lf 13221666949) (lf 117658213859356) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 127008023044231) (lf 9298226494919463764140)) (node (node (lf 7674566190327676371080) (lf 98967321215016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12684992653) (lf 123709085556937) (lf 8389500989)) (node (node (lf 100615985488019) (lf 14362894422) (lf 100615985488019) (lf 100615985488019)) (lf 105015777091735) (lf 136903761928345) (lf 3309867)) (node (node (lf 122606218076311) (lf 136354877866086) (lf 122606218076311) (lf 122606218076311)) (lf 140200686117051) (lf 1013431976714764448) (lf 3252619))) (node (node (node (lf 11208417415) (lf 13087522846) (lf 11208417415) (lf 11208417415)) (lf 127005875298439) (lf 8560226109437932765320) (lf 132507191877809)) (node (node (lf 15944596496389) (lf 100067638165556) (lf 15944596496389) (lf 15944596496389)) (lf 16040452263) (lf 121510599237829) (lf 8523817057)) (node (node (lf 10330573015638421454868) (lf 17046683715) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 136902151184553) (lf 139103053766869) (lf 3375425)) (node (lf 35736342732825) (lf 1581121) (lf 108203214755541699262988326) (lf 85771570872336))) (node (node (node (lf 92918464454789) (lf 12214255651) (lf 92918464454789) (lf 92918464454789)) (lf 128104447385737) (lf 7315497029) (lf 13651140118577370775602)) (node (node (lf 117110136348821) (lf 105565330604086) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607919) (lf 122610110881943) (lf 3350935)) (node (node (lf 7969822190145161560200) (lf 15436775526) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723570860085) (lf 69825498701911) (lf 3342667)) (node (lf 123708011454621) (lf 869299194036617376) (lf 128108608659657) (lf 85772107743256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x277e4bc851112f5 0x27861df83c90545 0x1e624f1c60908bd 0x19c427947998fa6) (w 0x1c1c3c184f389f2 0x124405344f98e2a 0x1a443498424814f 0x160428984f28ce3)) (q (w 0x279e2d1850293cb 0xce23c1c7d70f05 0x1d4a4f4c5df0cf6 0x27b638a89eb8fae) (w 0x27be18a815f066e 0x66a3e8c7d30fa1 0x27c60d281ad06ea 0x27ce339867d09e9))) (q (q (w 0x27d62cb858d08f5 0x49c4fbc315066d 0x27ee09b850693f3 0x13da3eac7d70fa9) (w 0x10c428249fd824e 0x38419249ff8b22 0x279608c89e49403 0x280e49783631185)) (q (w 0x26ac49881f510e5 0x281e0f7817c940b 0xf1e1de83c70545 0x176a504c1ed02f9) (w 0x14fc4b14a0b8b8e 0x261a507c537141b 0x284650789730a6a 0x208c40985331029)))) (q (q (q (w 0x14f44b34a139422 0x14ec4b94a158a7e 0x206250aca151352 0x285441188130a72) (w 0x21c40fa892e942b 0x1f4c3b04a179352 0x28661b08a028ec3 0x280c50c835d11b1)) (q (w 0x286626585ba9407 0x19fa50dc3cb0389 0x25ea3dbc7070f6e 0x258a50ec9670a6a) (w 0x287650e853b0a62 0x141a3a5c7c50e95 0x23ac42b88fd0b4e 0x149429d89648f8b))) (q (q (w 0x28861e586d2943f 0xcd4511c9eb0e8d 0x289e32486d0944b 0x185c3584a29878a) (w 0x28ae1ea83448c2f 0x1d861f187610e91 0x208a516c4370a11 0x280c403880d06be)) (q (w 0x286e0f68a1a945f 0x28c64bb853b1359 0x169c285c4390a15 0x142e2c9850a9467) (w 0x1d7a51ac5f5133d 0x1d2c1954a3793d6 0x1ac23a5c3e30ec6 0xc0415147638c22))))) (q (q (q (q (w 0x260c4f0898a9473 0x10542754a3b912a 0x28fe1868400947b 0x1712520c7530669) (w 0xc541934a438996 0x258c07d88e6948b 0x23e407d8986948f 0x1c0e381871e9493)) (q (w 0x1a0438fc68b130d 0x293634588e89497 0x293e47e80fb1315 0x2612528c68d1499) (w 0x1df2529c8f701f6 0xa54233873f0f1a 0x295e21c801a94ab 0x29660f683cb07fd))) (q (q (w 0x1d0614a86ff0e81 0x1f0a512ca251489 0x289252dc7490fa6 0x173a512c3150d3a) (w 0x1a844ed4a5d8cf6 0x27ee2d389fa94bf 0x3ce07980f511d1 0x2986230848508c5)) (q (w 0x1d22531c2b30545 0x256400d4a658fa6 0x18d43624959916a 0x1e4c3a745778aee) (w 0x14a429f899894cf 0x25cc295896494d3 0x10e42844a6994d2 0x29b6128834094d7)))) (q (q (q (w 0x2382537c3cf0545 0x295a538c8ed040a 0x8144914a57881e 0xc341474a73931a) (w 0x7e40fb892494eb 0x85c10c828a94ef 0x29ee31386c494f3 0x71253ec7d70f3d)) (q (w 0x15ac2dd4a7f81a6 0x1cfe39f82949503 0x2a0e0f7859b0b85 0x195a542c54d0b7d) (w 0x123c3304a87894e 0x2a2e12c83469513 0x12942a5848d08f5 0x1542546c5c30b8a))) (q (q (w 0x8b41474a8f831e 0xc341ff4a918602 0x18dc182866a9527 0xcdc3808754952b) (w 0x1a7452283150e92 0x214c42f801a8e03 0x2a5e2ab81a090bf 0x2a6610c83471101)) (q (w 0x185414782bd0cc5 0x4e4097801a9537 0x1854186828c953b 0x258454e8918953f) (w 0x2a862b98a3c953b 0x258a551c68512f1 0x1ba44904aa58d0a 0x13ec3828788954f)))))) (q (q (q (q (q (w 0x1efc37a4aa98eb6 0xc8a555c0070e76 0xc5419a4aad862a 0xe4c1d082a2955f) (w 0x2ac611185ce8727 0x1e1a37ec6ff0df9 0x1e1e3ac86ff8f26 0xfea559c22304d5)) (q (w 0x18e423d4ab58776 0x103c3348663093e 0x2ae631c8660956f 0x2aee33482b70cc1) (w 0x2af635884fd0d9d 0x27e255fc78709e5 0x18fc33149f98d52 0xa6c3428683130a))) (q (q (w 0xb6c1af827507b2 0x198455d863e9583 0x1a0c22689851587 0x11e456086b10d0a) (w 0x12942d5844108da 0xb6c130840f0d9e 0xa8a560c0630432 0x1a144c18985156e)) (q (w 0xa8c55c847a956f 0x1a142268983130a 0x110455b82750d62 0xf4436784a50b42) (w 0x103c16d82611582 0x1adc03182190b5e 0x9d41304ab789da 0x2adc368427585a6)))) (q (q (q (w 0xa8c2268aba956f 0x1a144c18541130a 0x1b4419e83cf0d62 0x16bc2768ab704ba) (w 0x9762f385e50432 0x2a9a2a0cabd1545 0xb6c19e826106be 0x18c10c86850da2)) (q (w 0x179c2f2825d0a82 0x13cc3c3833884bb 0x6aa2a0c11f062a 0x1c1438e478781b2) (w 0x2a9e36d898a8e3b 0x97612e8ab78d0a 0x10041ff839b078d 0x1bd40034ab983d2))) (q (q (w 0x1c1c52046f58dee 0xb6c16983f88def 0x2b0626986609483 0x198c33484890c7d) (w 0x2b1e0398162958b 0x1d6a39ac7050e69 0x1c143a8475b8e0a 0x1d4655582948e0b)) (q (w 0x119a39dc73b0529 0xe34151477b8ef6 0x16840c685509557 0x1d243e987169593) (w 0x2b2e3cc872e8e93 0x1bbe37886ef000d 0x1c64378c7b50e61 0x2b361e286d08e63))))) (q (q (q (q (w 0xcea567c11b02c5 0x9d2568c6a9075a 0x19cc19942758432 0xd4448443338676) (w 0x46442c433b9246 0x1b8e371898a95a7 0x150256ac3150671 0x19f419c45418d52)) (q (w 0x9744c44ad789ee 0x2b66071816484bb 0xce212ec68104b9 0x1c1e08b87070ea6) (w 0x299e38d8a670649 0x626077818901ad 0x1cb212ec68504b9 0x1a144c44adb8fae))) (q (q (w 0x2aba56fc68115bb 0xb7405b4ae1875a 0x2aae1ca8aaa95c7 0x28363428a0d0d61) (w 0x18c10c826106c6 0x2832572c25d0bca 0x97612e85e506ae 0x2b9416d86d1156d)) (q (w 0x9762f38adf04ba 0x98414b8ac513ad 0xd8c13a86810d06 0x274429e86b106ae) (w 0x1102506c219135a 0x2af429f86cf094a 0x98255bc40f0d62 0xb6c55b835706c6)))) (q (q (q (w 0x18c10c8a0d0da2 0x2ade29c897a941b 0xb6c3684adf8882 0x2b96031821904c2) (w 0x2b44573ca230649 0xc5408f838515a3 0x2ba6483892110c6 0xc541c2812715a1)) (q (w 0x2ba44058a2f1002 0x3644748989132e 0x119420c801b01ae 0xddc56289f5097e) (w 0x1a04341829b0542 0x14e42cd815307b2 0x99c3558219047e 0x129422086850da2))) (q (q (w 0x9541af82790d9e 0x179413a8ae50d0e 0x25ec031840f0bce 0x25ea12ac25d0d0a) (w 0x95434286cf0b26 0x1b4212ac25d0bce 0x9562f38255067a 0x1a1436784a515bd)) (q (w 0x103c12a86b1157a 0x9742f385e500c6 0x9d6342898a84ab 0x179c12e8a0d04aa) (w 0x104427542558bca 0x1d4c3eb87968543 0x1d4e33d85cc8883 0x122433147d7864e))))))) (q (q (q (q (q (q (w 0xb7405c49f58cd2 0x5c009814e85bb 0x13dc33c85da941b 0x100418389e08bb7) (w 0x133422e4abd87f6 0x1184265861895a3 0xf6a56fc52108ba 0x53a1edc2970536)) (q (w 0x23a2572c00b0012 0x241a574c6850d0e 0x1644281452f8a5e 0x2bb634288e895d7) (w 0x1422577c58b0a05 0x50c4ac4af18286 0x1004159832e95e7 0x2bde2c986d295eb))) (q (q (w 0x1cc3f64af9878a 0x2bf608c886295f7 0xe3e1c7839b0545 0x1daa57fc59b0da5) (w 0x7fc200476b8f9e 0x18403183469603 0x190c3228a549607 0x2c1633c85de8c8b)) (q (w 0xffa583c05702f9 0xf041c74b0985fe 0x2ad2585c3ff0802 0xc2417f82a3071e) (w 0x1a1440a4ab59616 0x2c3e25f85c4961b 0x18444e24b118ad6 0xc241e34b1392de)))) (q (q (q (w 0x1e8a58ac3fb0802 0x12ec2e147a38f6a 0x2c662ca85c2962f 0x170a58dc13d1531) (w 0x171258ec4bb0b22 0x15742df4b1f8ada 0x2b6c3cf4b218b16 0x258c30889848f3f)) (q (w 0xb4c09c826295b7 0x2c8e1a183450432 0x60c05580ad0ea1 0x73c0db81b9030a) (w 0x14242f28346964b 0x1e6e3da879a8bcb 0x2c9e0be803102f1 0xa8a594c2d307fd))) (q (q (w 0x10041dd83c10612 0x2c1427b4b2b87f6 0x2cb61dd82a2960b 0xd0a597c18b06f1) (w 0x146c2834b31878a 0x2cd604784629667 0x25aa59bc18b034d 0x1b644c44b398bf2)) (q (w 0x2cf606c832e9677 0x17ba531c2d514c5 0xf741fb4b3f80b2 0x122624485c49683) (w 0x2d0e30584cb0cd1 0x141237ec6fd000d 0xbfc5554b458b16 0xf045948342968f))))) (q (q (q (q (w 0x2d262fd89b29653 0x10041ff83c11555 0x2d3634989829697 0x1ac25a7c6931309) (w 0x19241314b5195b6 0x2d4e36883430ca2 0xd0a537c3d314dd 0xf4c3688b5585be)) (q (w 0x2d5e2e385dc87a7 0x141a5acc43b08c5 0x240aa4b5b8b26 0x1d9c3b24b5d8016) (w 0x2d7e16983408ecb 0x177a5b0ca6f0689 0xf141a24b638b8e 0x132c301846296cb))) (q (q (w 0x54c008815096cf 0x7d41e383fe82a3 0x44004810482a7 0x2c6e1988b1a820b) (w 0xa8a5b4c6931129 0xe925b5c39d0722 0x1b425b6c297053e 0xffa16ccb6b05b2)) (q (w 0x1d8a5afc3c116be 0x1a6c52f4b6f8a72 0x2d9e21d8b6694bf 0x1b4a5b8c6e712e9) (w 0x19dc19b8b73874e 0x2dd637389d48cef 0x2dde4398127122d 0x2d1e5a58b471655)))) (q (q (q (w 0x2d2e1ca83090801 0x2de615183d10da5 0xb72053c03b014d 0x17457142dd80ba) (w 0x195e312865680bb 0x1952223c40f088d 0x103c22146558c4a 0x108620684208887)) (q (w 0x19c2212c40d0849 0x10342114671881a 0x27fe29089fe8847 0x992130c21904c1) (w 0x86413142658432 0x1116207844484c7 0x18ea31ec6230c79 0x188c31f463b8c46))) (q (q (w 0x8e610b82388c7f 0x8ea11ac2170469 0x85c11e423b842e 0x8de10b8236847b) (w 0x2d92543c625150d 0x85c5314ae38696 0x18b630e862c94c7 0x10b2127c211049d)) (q (w 0x101c217442d880e 0x191e30f8646885f 0x8aa209c4050825 0x1484285422b841e) (w 0x28ce0a38a328a17 0x2a72548c3591521 0xc1454d4a9d917a 0x2a362068a8c9537)))))) (q (q (q (q (q (w 0x19da322c61f0c89 0x1bec003466d8cda 0x1bce37980068cef 0xa52003c6f9000d) (w 0x1ce414a46f98e6e 0xa5639e82948df7 0x119a39bc77908cd 0x1dfc23347398efa)) (q (w 0x120e3c0848288cf 0x19fa39ec7b90cfd 0x1eec33f47798f7a 0x1cf63e9873c8cff) (w 0x1c6a387c7b50e1d 0x1e4c391471b8f26 0x1c863b387208e47 0x1be23b3c7cd0ee9))) (q (q (w 0x1f3439b46f98f9a 0x1bce3e786f28e6f 0x1ca237dc7cf0df5 0x1efc3b647298f7e) (w 0x1dd63df87768edb 0x1a3b7c7b10edd 0x1ec414a40078f62 0x1dc63c68770852b)) (q (w 0x1ce233bc78d0ced 0x254400d47398f1a 0x11c6238801a8eef 0x6a206c40d0035) (w 0x253c00d477d9112 0x100e201801a8eff 0x6a207c40f0035 0x11dc00d446b88d6)))) (q (q (q (w 0x1e06463801a88ef 0x6a3c6c9470035 0x24ec00d4793926e 0x1ed648e801a8f63) (w 0x6a3dcc95d0035 0x255400d47bb92c2 0x1efe49f801a8f7b 0x6a3e6c9030035)) (q (w 0x204400d47cf9296 0x20464a1801a8fa7 0x6a444c8e50035 0x20e400d47eb8fd6) (w 0x6600c847a8037 0x11ea41cc88d08f5 0x5423d400f801e 0x11ee4568838802b))) (q (q (w 0x1df23bbc8ad0eed 0x22ac3bf477d841a 0x100e44584028eff 0x1e323c0c8790f01) (w 0x22443c9478d9142 0x1ec644a87b08f27 0x1ee23dac8850f69 0x22f43dd47b99172)) (q (w 0x1ef645887bc8f77 0x1f323dfc8990f7d 0x22943e747cd9102 0x1f4e40287d28f9f) (w 0x2222408c89d1021 0x1f8c3f5483990fa 0x6e416801a8fc7 0x1f5a16cc3e505b1))))) (q (q (q (q (w 0x28dc1f147d78446 0xc8a3f5c3ad13f2 0x2d9a416c22314ba 0xe14426488980f6) (w 0xc5c3a8488d8706 0x106c23248ab8632 0x20b2456c4cb0c16 0x2562416ca650f32)) (q (w 0x272400780150032 0x4e4097840c918f 0x4e4097895891cb 0x247612c85ee9207) (w 0x24de31884c50cc1 0x24ee2c685970029 0xc9249fc3b713f1 0x1854231494394b6))) (q (q (w 0x11fc52a49478996 0x17342e7861d0556 0x253e32486629297 0x161439c49518c0a) (w 0x103c23047398b0e 0x2556097813911ca 0x257637386e113b9 0x16ea4b0c5f51379)) (q (w 0x29762cb8a378976 0xa2c1a183cf14c5 0xf3e12c8605051a 0x1faa531c4110b95) (w 0x2b9c4fc47eb8706 0x2df61d68b7b862a 0x2dfe3a6879b0b99 0xb645c0c3c907fd)))) (q (q (q (w 0xc1c59642d996d6 0xc1e20083fb05fa 0xbf4596c3c107fd 0xfea17ec30716d6) (w 0x9243a842d985b2 0x44437a42438486 0x37e06f81649707 0x9aa5c2c24716ad)) (q (w 0xd125c3c211041e 0x2e2e0a48b898786 0x21625c6c5a70da5 0x21d25c7c9190796) (w 0x2e3e5c783c3078a 0xcda5c8c59d118d 0x169c5104b938cfa 0x8e61598238972b))) (q (q (w 0x58a5cbc4910151 0x91c2ef4b99822e 0x2e7621a845c9737 0x231a5cfc43113cd) (w 0x1ed25d0c5a50b3e 0x2e8e00780150032 0x1eea5d2c2450671 0x2e9e4e8800f002a)) (q (w 0xd125d4c3cb07f9 0x173444f4bab8696 0x2e0a5d6c20f042a 0x45c19b4b838236) (w 0x1f563ea8714975f 0xdbc1dc82950eb9 0xee61d383fc852b 0x1246248803b0845)))))))) (q (q (q (q (q (q (q (w 0x14123aec14714d5 0x152c2bc45a58b4a 0x2bce0a58af294d7 0x1b4a5d8c6410ccd) (w 0x7a45d44bb387aa 0xbd437c8742976b 0x2ede21b85028e87 0x1dca5dcc2ab0c59)) (q (w 0xac5ddc4130dfa 0x14742834bbd880a 0x2f0632486ce977f 0x1b4a310c6210b99) (w 0xb2419a4bc3878a 0x2f1e0f88ba8978b 0x2d5a027c04f0bbd 0x1f1a163c2cb058e))) (q (q (w 0x1abc2e682cb8f36 0x104a5e4c6990b8e 0x1340274bcb8ee6 0x2f3638e87ca809f) (w 0x21ca5e7c6af02c6 0x19a25e8c9dd0b4e 0x1d1417a4bd38c92 0x1d161e283f885eb)) (q (w 0x1eaa5eac637078d 0x2f5e30e8bb90e82 0x1b525ecc6931311 0x1a345ec4bdb8c92) (w 0x180c21b85e897bb 0x171c0274bdf8c92 0x133c22f4be18d32 0x2d8e34c8b6297c7)))) (q (q (q (w 0x1032310c61d0c41 0x1b945ee4be58082 0x2b3e0358ace97cf 0x9c25f4c02904d9) (w 0x28b2112c22500e2 0x1a645ab4beb8a3a 0x2fbe349898a97db 0x17c25f8c1010f71)) (q (w 0x85c5f245f18c92 0x2e8e4958ba297cb 0x2fce37586e51261 0x28864398bd11441) (w 0xc443f34bd193ba 0x45c19c47e79226 0x2fde32786ce97eb 0x103a5fcc7a30f8d))) (q (q (w 0x2f543354bfb8032 0x543df4bd587fa 0x26564ca8019001e 0x25ca5fec0b90181) (w 0x19242f44bff8c06 0x10e40a585089803 0x301620a845c9807 0x167402a88c70982)) (q (w 0x10e45cf85030a12 0x302653786d2980f 0x302e1a4823f04d9 0x6e2606c693130d) (w 0x1a9c5c241b98e46 0x30464f086d2981f 0x1b42609c79f04dd 0x9b260ac30913c2))))) (q (q (q (q (w 0x171c12385cf1596 0x2ec63138bb09597 0x305e18881f107f9 0xc4426781f117a9) (w 0x2e1424e85de83e3 0x91c35385c70bee 0x1d6c5b98332970b 0x180c32489f497ab)) (q (w 0x303260cc649182a 0x14745db4be797ce 0x306e3d085de981b 0x3076301843708c5) (w 0x307e25c84c1118d 0x2f92610c6db13b1 0x1d6c3d24c23802a 0x1b4a613c335184b))) (q (q (w 0x27b41994c2987ae 0x1bdc3964c2b82c6 0x274400c8ba68def 0x91c60985de974f) (w 0x304e2fb85c70d4e 0x1d64616c71b02b5 0x1cc63988162985f 0xa8a343c68717cd)) (q (w 0x1c525f3c30905fe 0x1e442d947078e0e 0x30c618884008f23 0x2fee218843917f5) (w 0x1ef25cdc6a71735 0x30ce4e28019002a 0x118261ac41908c9 0x98261bca61084a)))) (q (q (q (w 0x30e62f785e905be 0x116a609c2e91825 0x116a61dc463006a 0xb8c32a4c3d884a) (w 0x117261fc6d30d9e 0x130c22e4c4180aa 0x1412261c0810832 0x2b0a621c4390296)) (q (w 0x19443684c458c9e 0x19441eb86d0988f 0x312608b886487af 0xcda625c51712e5) (w 0xce2626c117075a 0x1cec33b8b83049a 0x1eb43234b838e7e 0x31461288342989f))) (q (q (w 0x17a2629c59d0a05 0x2e0a62ac6490c06 0x9542f54b838d4e 0x110a12ac6c70bd2) (w 0x66a2f1c5e3094e 0x14cc3b14c5781aa 0x31401780a898b3 0x12dc2e1402f8186)) (q (w 0x2e262dc5990153 0x111a62ec4ad00b6 0x3dc0bf4c5f894a 0xe5457a4c61810a) (w 0xf1416c4af593c2 0x2dac5f38b2c85b3 0x5e2631cb2b0722 0x192460a4c65827a)))))) (q (q (q (q (q (w 0x31a602c844298cf 0x19aa59fc057167d 0x4f42834c6b8c62 0xb7c2f3826298db) (w 0x4f42844c6f80c6 0x141c252844298e3 0x4cc0be4c738a12 0x2d2c4f083fa98eb)) (q (w 0x5e402a817e98ef 0x17a412e85ea98f3 0x2d561718b5484bb 0x31740a780550181) (w 0x31ee0de84ff0416 0x98a63ec0c10415 0x29f42ed4c7f80be 0xb4c13145db8f06))) (q (q (w 0x1b12641c3411903 0x132c3354c858ace 0xbf610382fc990f 0x1644644c4b70b75) (w 0x323626585c29917 0x47c27b4c8f8a42 0x28fe1ac8a3e9923 0x2e6603981d51731)) (q (w 0xc440c587e910ba 0x1fa64a6888b17ce 0x57a649c9eb0f81 0x3840af4c958e3a) (w 0x79e0f3815e992f 0x24e264cc0d30805 0x194436a4c9b8d0a 0x257c4a983c9193b)))) (q (q (q (w 0x3e464c4c9f8dbe 0x328631b8c109933 0x256c651c68b1271 0x329e3498938994b) (w 0x24d2654c6e51949 0x14c449c4cab8a6a 0x8142a6854f0b7e 0x326c4ab8ca91282)) (q (w 0x32be2968934995b 0x2d6c0fa80d50299 0x15342a7851b0b7e 0x1d6c336873c9963) (w 0x145464887890f0a 0x101c658893d023e 0x1a742a7840b0812 0x203c65388e3062a))) (q (q (w 0x1b644af8901195a 0x19b649c8c9b12ae 0x32b626585210b75 0x3292658cc911279) (w 0x1074275466d8cda 0x32843624cb381fa 0x257c4ad895316d6 0x250436f86e5193e)) (q (w 0x153c4a6888b0cda 0x19b664d89570a9a 0x255a64fc4d10b81 0x101c4fe4ca18dce) (w 0x1b9c65249fd8812 0x255c3368cb59236 0x10cc2f4466d9936 0x32e62fd85ce996f))))) (q (q (q (q (w 0x256a65dc51f13f5 0x27c265ec68b0dce 0x100c0ca800f0142 0x12dc2de49f1929a) (w 0x32844ad4cbf8b22 0x27c2650c9390d16 0x29742cd84c50032 0x27c64a685bf0b8a)) (q (w 0x330632785970da9 0x330e00c800f0805 0xb2c2e74cc58976 0x32ac0bc42cb8d5e) (w 0x3326345895a998f 0x5e410289410dca 0x24e2665c0d51956 0x21449a4cab9956))) (q (q (w 0x5540f68ccd82fe 0x652667c4ed0806 0x333a668c1f703da 0x332c6688cc71956) (w 0x19b465a89391932 0x24f428f8ccc9957 0x332c2018cd11956 0x19b465a89391932)) (q (w 0x10141118cb89933 0x1a3c49c4cab8816 0xc8c35d8cc89973 0x1e743cb87050f6e) (w 0x32e44a282231956 0xc5434e840b0812 0x240449c869311c6 0x32d464c835d118a)))) (q (q (q (w 0x32d61cf86c49933 0x24e265cc4c51989 0x18541434c85990a 0x257a662c30d06b2) (w 0x1b9436c894115fe 0x41c1bb868b12b6 0x331e0698199032a 0x3f666380fd1271)) (q (w 0x331e32785a90da9 0x19b406980fd0805 0x532069cca71932 0x303451680d5037e) (w 0x17d449a89490a3a 0x32bc4f840fd9932 0x257c0dfc1ff0ad2 0x1b9436c89531282))) (q (q (w 0x3f465849499992 0x1e6c35c85cb0d5a 0x1d1c3a687830f6e 0x1a2c4ad838b064a) (w 0x101c4a4883701c2 0x19b420584050812 0xc5464c880f0d3a 0x251465388e31202)) (q (w 0x30ec61e40d381a6 0x34e069893881fb 0x1b944a4c68912b5 0x1434647844293e3) (w 0x19240cb8c5703fe 0x1b4c36783cb0c9e 0x164c608829b0b26 0x27c44a0894d1116))))))) (q (q (q (q (q (q (w 0x321261ec66d01a6 0x24dc00c462f8c5e 0xda405882e50c1a 0x54c2ca81f50392) (w 0x6640cb80d5078e 0xe7c1ce8b6b17ce 0x1b644ad862f06ea 0x25344458c3d12be)) (q (w 0x25046538c990d56 0x254c33680d313e2 0x3840df88368163 0x250449c832501b2) (w 0x252437286bb12a6 0x1cf419b86c912be 0x1e243c2875b0e0a 0x24f428a8c91023e))) (q (q (w 0x102c20484070162 0x3264407869d0cda 0x329c4718901062a 0x1b9c48d40b181a6) (w 0x328c4ad80b101a7 0x65e382879c8163 0x66628384a50a11 0x6fe3db87470649)) (q (w 0x27e20e4c315175d 0x1a144ab462f8eb6 0x32e2058c9390162 0xd84358466d929a) (w 0x27e43548aa88d77 0x217449e83ad024e 0x1024203859b0b26 0x47c27d46c98afa)))) (q (q (q (w 0x1e1664d895689f7 0x13ee204840709f5 0x21744a4c3b70391 0x1d6c27d893d0b2a) (w 0xc5433f87790dfe 0x1acc351840b0812 0x7fc2e0440b8afa 0x7ce0f985c289f7)) (q (w 0x19fe28180610a0d 0x14224f8c7230eb1 0x14225d7c05f0a4e 0x12ec4a94c3d80be) (w 0x1a0c59f8c36990b 0x24303843b0d0a 0x128426280149933 0x32be2df85c50a9e))) (q (q (w 0x30fa542c54f1509 0xc541924cb18996 0x326c65489569973 0x333632786d49997) (w 0x27c60db89f1066d 0x16fa244c4890d89 0x326c6504ccf840a 0xe9c1ba83fa9943)) (q (w 0x43409983370326 0x254a668c01102fa 0x23146558945115a 0x27ac3cd8cd106ba) (w 0xe2c19287470e9a 0x3d44718837062a 0x81434e80d901f6 0x251649a853b00f6))))) (q (q (q (q (w 0x17142df84bf1275 0x2a140ca85691957 0x5dc09986d912be 0x814008894d128a) (w 0x24e449a853b00f6 0x153450c8952928b 0x15946574a198a9e 0x316c4a98939002a)) (q (w 0x28640ca81f5129a 0x2504650891b0022 0x32ba668c0b11996 0x316c4a980150ada) (w 0x1fa44624caf929a 0x254c3c4830d0e3a 0x101c28a8c9107fa 0xddc1ba869d0812))) (q (q (w 0x102c65388e286ef 0x10e4285850512be 0x32bc0cd8377127a 0x251440780111432) (w 0x12fc2de437783fe 0x238c00a895f0816 0x15a43498cbf1956 0x323a205c1ff129a)) (q (w 0x102c49c450b8b26 0x203c0a88a8512b6 0x33441bb81ff128a 0x328c4ad8ca11236) (w 0x326c4ab8ccb1282 0x32ba0a8c0b11202 0x33440ff8151031a 0x332c4a08ca11236)))) (q (q (q (w 0x24e2058c9350162 0x2c40a8c9350a5a 0x1702058cccb1282 0x5433643778b36) (w 0x19b62c985ba8817 0x27f440781ef10b9 0x1fa620484071922 0x1aba462c5fb0d5d)) (q (w 0x81406949458d3a 0x27f600a8cc281a7 0x102e25d894d0815 0x1a744624a19890e) (w 0x256c36c895e918b 0x27f64a689fc9943 0x246a58fc4c5163d 0x3282651c1ff197a))) (q (q (w 0x102c2df868b0b1a 0x254c6518b1f0b8a 0x2c7e49c81510ad2 0x3322650c58d0aa1) (w 0x32ae4af8ca38db2 0x32be49c80b11942 0x203c3c480e11929 0x217410287e9024e)) (q (w 0x164c2cd891b127a 0x17142dd81cb0d92 0x257c52e89fd098a 0x54434e8caf1946) (w 0x24e44808ca711c6 0x2b9a3f4cb1f106e 0x203c42e81c901c2 0x1b5406981f5074e)))))) (q (q (q (q (q (w 0x257c2cb864f0b86 0x1b9c36c838b1236 0x159450c895b13fa 0x1a743f485670ab2) (w 0x238c480831502a2 0x2c7c41b8939194e 0x128425186d48fd3 0x1fa63f48952906f)) (q (w 0x1b3a50cca1912a5 0x34c4074b1f8b22 0x165c2e1893d0a2a 0x1b644af864f163e) (w 0x15944ad89fd12a6 0x34e49c85670ab2 0x34c49c85591431 0x34c64285ba81a7))) (q (q (w 0x49c554893e9433 0x21744af893d127f 0x15f42cc85970b22 0x1a7420484071432) (w 0x101c49f4a1991c6 0x27f2204c69d0812 0x34c0f7858f161e 0x24040a88ca71432)) (q (w 0x1fa428a880f126a 0x27f41028b0e927f 0x257c364858d1236 0x203c49f885d0812) (w 0x238c0698515126a 0x54465387e91432 0x32aa204c57d1202 0x1026204893d0b26)))) (q (q (q (w 0x254c2628ca10815 0x1a2c4ad86d912be 0x34c05884090b76 0x2c649c81510fd2) (w 0x1e12069c2050b85 0x166c0f940b18162 0x7ce1c2832282a3 0x10dc61c8baf0bdd)) (q (w 0x12e433444098c0e 0x2c465489408817 0x116a058cc9b12ae 0x99c30d46c98836) (w 0x1fa603d81768f0b 0x311a42ec4430a05 0x132c23249018792 0x319c1868b22926b))) (q (q (w 0x1b644af83c507fe 0x25344458c6312b6 0x1ec0be488b8162 0x1aba4a6c139127f) (w 0x222c4a949fd8f86 0x222e0588205069e 0x246a4a9c3c50681 0x1bac36f895f078a)) (q (w 0x2342324a198162 0x1b9c445891a9553 0x326c4ab8ccb1282 0xfc0bd488b994a) (w 0x1646384035806a 0x27f63cc89fc9237 0x8d258fc59717ed 0x20422e4baf8576))))) (q (q (q (q (w 0x30ec24784248103 0x12ec6224c8588b6 0x27cc19c4c4588d2 0x3c00c87b0992b) (w 0x1ec264dc983002a 0x69207bc0eb01ee 0x28e20d2c56d013e 0x1642234a3985ee)) (q (w 0x328e22d8465094e 0xfe01f84e50849 0x3c00a80190fa5 0x12fc00a481f903e) (w 0x29bc3684ca5896e 0x32a64f98336994f 0x1e0c4f5811f0d52 0x27140078c329957))) (q (q (w 0x32be0e68c969867 0xd0402d81350169 0xa1265ec05d069e 0xc9265fc03d0062) (w 0x14d40bf48ab9156 0x84c0f94cc3811a 0x2f3435741f3841e 0x1a144494cc982be)) (q (w 0x33461e08c509997 0x22ca669c60b115d 0x223a66acccb0db2 0x13642164cd399a6) (w 0x17742ef86430e6e 0x1da430187671146 0x173c3148413115e 0x1cf453e889f175a)))) (q (q (q (w 0x1f0c3e08cd30f32 0xc00082130422 0x229c4438215041e 0xe35986970be6) (w 0x224a321c6e71105 0x1b9444d47378d26 0x221e5e681648e7b 0x226c63386491685)) (q (w 0x3c3be48a79176 0x2f362cb893b0032 0xce2669c91b02f9 0x84466bc6af1926) (w 0x643be4cd98426 0x224a3bec00f002a 0x47c19c4cdb8d16 0x337e0f683fa99bb))) (q (q (w 0x228a66cc11f19b1 0x15f436a4ce18bf2 0xffa672c64119c7 0x145466c4ce7840a) (w 0x33a63248ac499b3 0x2d2c55589e11611 0xe2c4154b0998ee 0x84c06c80f50652)) (q (w 0xca639b887b041e 0x173c2e686290825 0x85610a820f0002 0x17ec63bc6851165) (w 0x21dc1ae8cc299d7 0x1c443b7821519d6 0x20ac0fb832701ce 0x84c1c2838b1106))))))))) (q (q (q (q (q (q (q (q (w 0x21ec10780050002 0xca40ab87990e6e 0xc8c447889314ca 0x83c109868f113e) (w 0x224c532873710f6 0x161e28a928003 0x39e39b81f310f5 0x21dc1fc82e9170d)) (q (w 0x22ec1e288af0c2a 0x1abc3e580030e6a 0xdec07388830be6 0x83c39b887b0646) (w 0x227a001c21314ca 0x1dac10a81f38d1e 0x2eb210ac7991126 0xc8c3cc868f0d7e))) (q (q (w 0x21ec107821314ca 0x2a7a194c8930e6e 0x21dc12c891d08a2 0x227c2fa85fb1146) (w 0x2472228c4eb0d1e 0x21dc12c8a9f0896 0x227c2fa85fb1146 0x1cf2228c4510836)) (q (w 0x220c19484510ad2 0x38441580d901ce 0x83c1098a65064e 0x223c001873710f6) (w 0x224c34288b30a2a 0xe45780011006 0xbd20f9c5fb03e5 0x2e1c1498291042a)))) (q (q (q (w 0x1f2c39a826d00e6 0x22cc0f985150d5e 0x83c108889306a2 0x220c001834d10ee) (w 0x2994000880301ce 0x85666c8c768007 0x1ac2148c1f318ed 0x1712149c53306be)) (q (w 0x132c296856903fe 0x1b9444d88af05eb 0xa4443b82931166 0x20ac10a85f3111e) (w 0xc43f832701c2 0x440180e71106 0x1cdc43d820f0426 0x102a000ca651126))) (q (q (w 0x8bc14740038c9e 0x227c45388ae81cf 0x1b9436c888f1146 0x145435785f90bf6) (w 0xd341a888771166 0x31da10ac8a9041a 0x854148c8830dce 0x85600087c31126)) (q (w 0x84410a8cdd10fd 0x85600087550426 0x2a0a148c2911125 0x226c44782938996) (w 0x1b64372850f1176 0x22cc45781f30d5e 0xa441ae836110ee 0x21fc19c812710a2))))) (q (q (q (q (w 0x1d5444982130422 0x85440180010f86 0xd3c32188b283e7 0x85440181f306ae) (w 0x17d420d889e83e7 0x17cc32488a31946 0x319c67088768427 0x22ec1098669061a)) (q (w 0x83437388830db2 0x17cc44984ed1152 0x223c372889b0996 0x1b9444d888f0a5a) (w 0x15645e6420d9126 0x132c2e285c30aca 0x220c401888f040a 0x1b9c28785151176))) (q (q (w 0x1b94357889b0db2 0x1f0c44988a9041a 0x223a000c8af0002 0x445981f318b2) (w 0x952000c8af1126 0x14ec52141f38c92 0x1f2c3828322841b 0x8561bd8a7a8427)) (q (w 0x95624b82c30c79 0x4148ccdb116d 0xa8606c82a08003 0x2daa194c35d19bd) (w 0x12842e2440b8ca2 0x18f61028ccf08a3 0x190e265852d0b89 0x22bc0f9c60103e5)))) (q (q (q (w 0x1a8445d86a51146 0x6000869b1166 0x1c461ae808302fd 0x195a3b5c8a90ef9) (w 0x1dbe331866b0946 0x19aa189c2b50625 0x12223bec635098a 0x13442e144898ad6)) (q (w 0xe7c2bb48518406 0x332c37388b290ef 0x1a3c24848938522 0xa42248c1ad09d6) (w 0x1924221489f99aa 0x1dac629867f0d9e 0x323c2e18b1d098a 0x226c2c982050a4a))) (q (q (w 0xa4466588b30dca 0x227c45d88931106 0x223a3b5c001112e 0x444b8593191e) (w 0xa4439e889f1176 0x1cf2447cccb1166 0x22ec14886d30b26 0x22cc0008897113e)) (q (w 0x7fc39e40019996 0x21fc51280e11056 0x83c10883a7078a 0x1cdc43d8ccb1166) (w 0x1dac401888f0002 0x220c44f88bb0522 0x203a000c8af1126 0x70c62e420f9116)))))) (q (q (q (q (q (w 0xfe246803e8387 0x22b207bc0fb01ed 0x14ec44442118a5a 0x1cde2fa8b628523) (w 0x2f8239ec5f517d9 0xc445e3476b8bea 0x6960fe81a49007 0x2f220e8c1d10fd5)) (q (w 0x1aa464847eb8bea 0x20ae2908c8a901f 0x2d1a43dc4751889 0x1474603487f8696) (w 0x176e35285da9107 0x3252444c5f71595 0x16e463d488b8d52 0x41c005810a911f))) (q (q (w 0x42e2fb8c0e820f 0x223a449c46f1831 0x17ec4d7488f82de 0x34428448978bf2) (w 0x227e2e38ab09137 0x2322451c0191845 0x2bec40948a79672 0x17d44fe889e9153)) (q (w 0x9540d648ad8d32 0x1b3a457c6c504ab 0x1aba459c6530b2e 0x13c3a848b79286) (w 0xc8c164836f0196 0x2abc19c826b064e 0xc543ad87350e0a 0x1d4600082470d4e)))) (q (q (q (w 0x1d4413582a90645 0x91c18a87350e0a 0xb4437b826a8553 0x91c35385f7058e) (w 0x32c33b46f78216 0x173c19c802b009e 0x29943cc89eb064e 0x2c418a872f0e5a)) (q (w 0x88c35385c70662 0x13e00082470bee 0x1c141548021064d 0x32e19880b1062a) (w 0x94154c47f0825 0x1e742e785cd0ea3 0x1dc4027826d0196 0x171c12385f70e7e))) (q (q (w 0x187c11183150dee 0x1de2027c0010216 0x104a26ec6b509ba 0x1ad623f877b0eda) (w 0x13c35a84dd1775 0x173c2e6847f0556 0xcc405880cb0f3a 0x9ac085861f170a)) (q (w 0x17dc2ef826d0096 0x42e386a7048e 0x187e114832689bb 0x1ad6124806b04d9) (w 0x1bde31b830b0cd5 0x1b123b6c68b1241 0x1e0c4454779891e 0x65c2e7488b93d6))))) (q (q (q (q (w 0x132c2a248bb864e 0xcd248ec5bf0b82 0x26fa1b7c36f06e2 0x275a1b8c69b0d4a) (w 0x27f64ea89438db2 0x290e265852d0b75 0x1eea549c11309e9 0x2372558c13b0262)) (q (w 0x324c19b4acb8bf6 0x42257dc1170d5e 0xce25a3c0110012 0x5e25b1c1230636) (w 0x1f02075c13101d6 0x145408f88c51116 0x14c4102817e970f 0x2eee18689c4975b))) (q (q (w 0x2f1e1ff8a399472 0x26725e4c6d913a1 0x21d22c1c5830b02 0x160e2c188650afe) (w 0x24625e6c6d912ed 0x21d25f0c6970d3a 0x1a744844bed8db2 0x1aa44cc4c078d36)) (q (w 0x2752603cc07122a 0x78c4144c0f8dca 0x76c3ef41e38fc2 0x25920edc1e303a6) (w 0x11442df41e38a22 0x13142b685c088a3 0x12dc2cb85c09833 0x31163cc87d69847)))) (q (q (q (w 0x317602a80590a09 0x20263bc43715dd 0x161427a4081883a 0x75c0b14c7b8232) (w 0x45924c918232 0x19160008644964b 0x252a121c0010485 0x4377494b8002)) (q (w 0x1e00080068ddf 0x1bf2379c0010de5 0x437a46fd8002 0x19de00086768deb) (w 0x1d0239fc0010e7d 0x439d47418002 0x1be600086f88e77 0x295237dc0010df5))) (q (q (w 0x43a14a558002 0x2ef60008bbc8e87 0xa525ebc00117ad 0x45c142958002) (w 0x600088aa9707 0x19aa455c54b0b55 0x1a144654c958966 0x19dc395824e9997)) (q (w 0x263c11188cc8e57 0xaf4159866499ab 0x1d4377870899b3 0x8ac33b872480eb) (w 0x3c00a88108457 0x1982384c9a50032 0x119a392c6350982 0xe3c5804cdb8dfa))))))) (q (q (q (q (q (q (w 0x33760fd83fc9603 0x29f419c867b0bb9 0x337e3e587c10eb6 0x2002670cc930d5d) (w 0xf141e5880b13f2 0x50c2834ceb874e 0x1de6246877899db 0x1b42677c223064d)) (q (w 0xcc143440b8816 0x7744144cf1851a 0x1a644e14cf383aa 0x38441e4cf58d2e) (w 0xb0c16081ac99ef 0xc94014822a99f3 0xadc1fe422b8646 0xd6c6304cfb8582))) (q (q (w 0xa5c14f83a298c3 0x33f61aa83448747 0x13aa36bca6f0dad 0x33fe20e80f90a6a) (w 0x1074275803108b9 0x1aa408f83369a03 0x1a144c14d03862a 0x271418688d49a0b)) (q (w 0x189426586609a0f 0x1b943844d098c46 0x11e423a846f1a17 0x1a2c4e68d051392) (w 0x180c6844d0d9306 0x343668689c512de 0x17a2687c5fd0bd5 0x10ba688c5eb00c6)))) (q (q (q (w 0x260a217c77b0eea 0x27341c5884701ea 0x29944d883250d12 0xcd451287550446) (w 0x36434c8315048e 0x25344b7433598f2 0x341c1d383351222 0x34344dd83ed07d2)) (q (w 0x260a19acb4d11ea 0x1dd6097817901da 0x1dee0be80d102fd 0x1d5c378826f00ca) (w 0x1dd44888247155e 0x1ddc5dd88d50bf2 0xe9c1748699066a 0x34344dd83ed07d2))) (q (q (w 0x272219acb4d11ea 0xcd619a87759a0a 0x3e40bf808512dd 0xfa41f683351306) (w 0x1dde1238aae866b 0x1a2c2988d0b1399 0x211e23c847508de 0x11bc31283111581)) (q (w 0x260a46ac62308ea 0x26c619a8847908e 0x14fc29e88d51389 0x17e4683453d866a) (w 0x14f44d889c891ab 0x26c658989c88a7b 0xcd629e8335108e 0x14f612381170665))))) (q (q (q (q (w 0xe9c0e48b4d11e9 0x244468689bb0d32 0x207c1e5886d078a 0x11bc23a8479066a) (w 0x25bc28589c4908f 0x145c28a89a5132a 0x211c4f587c10d5e 0x11e419a881f07da)) (q (w 0x26ec34c846f08ea 0x142e5e485f31a1a 0x2734423c68b1305 0x341a285c50b11eb) (w 0x1abc3e5875b0a7a 0xf2c1e2886d1222 0x11e419a881f074e 0x26ec34c846f08ea))) (q (q (w 0x211c4e68bc91a1a 0x25bc68489c4908f 0x211c28b886d934a 0x34344dd850b11aa) (w 0x11d423c8335103e 0x58a19ac77508de 0xcd4368446f83aa 0x91c5c343358c4a)) (q (w 0x9be123826e88eb 0x23d223cc0db1779 0xcd619a89d10db2 0xc8c1d882af009d) (w 0x299434f83150eee 0x17343968a7d13d6 0x171c111872f0f32 0x31fc1a2450b8bee)))) (q (q (q (w 0xcd43ba472d8686 0x2eac63f8342866b 0x235607c8bac908f 0x1c6c6574911810a) (w 0x9aa4e8c74f1377 0x3e40bf4a258a16 0x2c4e10385c49583 0x203a5a6c11f1115)) (q (w 0x13d25c3c3390cfa 0x3b40bc4bbb8246 0x2c1e02f8b069793 0x5ea632c34f18c9) (w 0x203a63fc13101da 0x1d6c08f8b939726 0x341e3e087830f96 0x1732503c135140d))) (q (q (w 0x21b2156c2ad055e 0x1dd419a892b0dd6 0x91c1118a248eeb 0xc64121486d8bee) (w 0x19fc42e4a25862e 0x10ac0948b0490bb 0x34261ea8afe960b 0x24ac34586e71399)) (q (w 0x1dd44d88983066a 0x1dd609e8340866b 0x1eca495c0631879 0x2d5a3a0c6470e82) (w 0xc8a3cfcab30f3e 0x88c19147b39446 0x1ece11187b29307 0x2e0a4b7c4cb12dd)))))) (q (q (q (q (q (w 0xd2c42349b181b6 0x30f618b8322939b 0x342e2ca851b0b79 0xbbc1384d0d8ad2) (w 0x4fc0c442ef843e 0x92421587368313 0x1cec12286f48493 0x44c08e86fc9a27)) (q (w 0x345e1a683fe9a2b 0x47c0258049170d 0x345e1e18d16970f 0x18944e2896f0ccd) (w 0x32d219ac3350c46 0x112c2ea46238ade 0x1344333462588a6 0xcd619a89a492df))) (q (q (w 0x338a4d2c0890189 0x4a437a49c5874e 0x2c161268b0499c7 0x346616682d10bb9) (w 0x23d268dc0f902f5 0x34144e483350dca 0x171c065826c866b 0x46466440cb8446)) (q (w 0x13da47ac69b03ae 0x13de68a86fd0856 0x31425480af088d 0x132c2a140af88be) (w 0x22ba254c46108be 0x27260ff856f123a 0x34160f481ff10cd 0x345611183830655)))) (q (q (q (w 0xcaa4e4c39f1391 0x116a68ec381044e 0x34863018d1f8996 0x254a691c4bf1865) (w 0x1a344124953869e 0xd3c5b24d259012 0xf0410c82a296cb 0xcd41a283470776)) (q (w 0x2fa60108be89a4f 0x1cea2f8c6030be1 0xabc31642ed85da 0xabe11187d70656) (w 0x18b637086d91261 0x832600c5fd1801 0xd3c0bc4d2983f2 0x246451882051a57))) (q (q (w 0x28c64138933135a 0xcd41e2888514dd 0xbc41764d2d8692 0xbc61bf8c3c85db) (w 0xcba61ec39f07f9 0x14ec6464d2f86b6 0x34ce2b78d289a63 0x249a01cc039175d)) (q (w 0x343a5d7c90d1786 0x91c2f04d0f8c92 0x34d61a78b308bc3 0x1ee269bc1391021) (w 0x941364d398272 0x34ee5b186fd005a 0x23f44788d0f11ed 0x2bd41fd4d3d91de))))) (q (q (q (q (w 0x2bd619a835b040a 0xa8a4f0c33513c1 0xcd454642a3866a 0xf1e19a83c6951b) (w 0x2b1255cc3351571 0xcd41c94ac5866a 0x2aae19a8aaa8727 0x2b0a1c7c335071d)) (q (w 0xcd45854ac3866a 0x2c5619a8b149617 0x29ba43fc33510fd 0xcd45954a6f866a) (w 0x54e19a81529657 0x2de25b5c33516d5 0xcd45b04b79866a 0xf3e19a83ce96c3))) (q (q (w 0xc1a007c335001d 0xcd455e4307866a 0x5619a8014957b 0x24ea00cc3350031) (w 0xcd40f8493b866a 0x305619a8c1483e3 0x2f9a608c3351821 0xcd45844be7866a)) (q (w 0x319e19a8c669613 0xb62631c33518c5 0xcd455a42d9866a 0x2fee19a8bfa956b) (w 0xbf2604c3351811 0xcd465342fd866a 0x329619a8ca4994f 0x33a2451c3351145)))) (q (q (q (w 0xcd45804ce9866a 0x1b5e19a86d69603 0x34da19ac3350815 0x343c452440b825e) (w 0x86445088bd1162 0x86c174826a9a6f 0xf14594872c9a7f 0x350600788389653)) (q (w 0x1f326a1c3ab0e7d 0x643e64d359a6a 0x643dc4d45801e 0x6400a87ce9a8f) (w 0x182422d4d49801e 0x345e1868d169a97 0x35361868b4b02a5 0xffc200839513c1))) (q (q (w 0x2aac4f083fa9a9f 0x353e6a782f70602 0x354604686151269 0x341442081f51051) (w 0x6400a8d409053 0x100418089e09aa7 0x18bc3e54d5587f6 0x4c10c8d349aaf)) (q (w 0x28aa69ac017001a 0x643c04a2b826a 0x27845e34781801e 0x35566aa839d0722) (w 0x10041fd83bb1471 0x2dac51c8b2c9ab3 0x1732596cd590722 0x546a34d5b8b8e)))))))) (q (q (q (q (q (q (q (w 0x2344a34d47801e 0x14ec6a84d5d8a76 0x357e2e385ce9aa3 0x321a6b0c6410da9) (w 0x327c3f64d638c2a 0x8645068346993f 0xbec18282a2941b 0x359608c8cae85f7)) (q (w 0x332216ccd3505b1 0x1a6c6b3c119039a 0x8140fc88349ad3 0x35b625386ce9ad7) (w 0x111a6b7c447094a 0x19a22f3c0630bce 0x5400d4d718ca2 0x19a26b9c00f0032))) (q (q (w 0x245a6bac4cb0c2a 0x185426b4d399a72 0xc8a26bc46108ba 0x1e021c0c381044e) (w 0x546a24781802a 0x35de1dd82a29a8b 0xd0a6bcc2cd049d 0x328c6ba4d7b84b2)) (q (w 0xf1a6bec30d0c2a 0xc0619484010602 0xa12194c3c11aed 0x8f2129c25300f2) (w 0x35de142828d0c1a 0x1fa26bfc53b1299 0x12ec2e047e98a76 0x360e1bd88b69b03)))) (q (q (q (w 0xff24e4c6891391 0xbdc1c74d8597ce 0x256217bcd591616 0x185a585c145027e) (w 0x106422e4d878a72 0x33445554d89897e 0x362e223845e99a3 0x3636096813312b1)) (q (w 0x231a6c7c55d118d 0x36462cb858d0ada 0x36026c9c599118d 0x16844634d958b32) (w 0x366603c87ba9b2f 0x32fa6cdc06304c9 0xae42004cbf84ca 0x2de26cec1f502a6))) (q (q (w 0x7fc17b4c299852 0x363e2b68d8e85ef 0x367e31884170ba9 0x36862c68597118d) (w 0xbea2d4c5a91b2d 0x194456243d187a2 0x368e1c7839b1b2f 0x36962ad856b1aa5)) (q (w 0x1184232849f088d 0x4cc09687ba9b4f 0x36a63a4815e825b 0x2c0c2074dab8656) (w 0x36be16982649b5b 0x35426d8c003088d 0x36ce2658d5d151a 0x17126dac4bb118d))))) (q (q (q (q (w 0x13043354db7898a 0xbde1a682f69b73 0x32326ddc58d118d 0x75c0af4c8d8a72) (w 0x1a94354890e9b7b 0x7dc1c78400921f 0x32563138c949b7f 0x370610b8219050d)) (q (w 0x336e215842919b5 0x370e0f5859b1919 0xbe618182f90545 0xc0e2ad856b118d) (w 0x26a44b98a151621 0x350e1d48d429b8b 0xe741c883c7178d 0xfe2180c1ed0602))) (q (q (w 0xd3418686370652 0x371e38a815e978f 0x13726dec1191b79 0x1e743cb873514fa) (w 0xc542e382230b9a 0x372e32e8c149b93 0x373636884ab0da5 0xaba563c1e5158d)) (q (w 0x1cb2157ca650f32 0xcaa6e7c3431482 0x8543eb4dd18e0a 0x192c2f647d78656) (w 0x3756212845e9ba7 0x242a6ebc63713c1 0x1d240b0452f8a5e 0x376e0fa88549bb3)))) (q (q (q (w 0x5d26eec64b0cd1 0x375c331417580f6 0x375e6338649144e 0x235a6efc07b12b1) (w 0x28e41464b499692 0x2b2c4dc4a3994f2 0x23bc2fd88be94f3 0xca409783449597)) (q (w 0x378e1e28dce9bc3 0x37960f6813516bd 0x211a6ebc6031bad 0xf4e1a583c507a6) (w 0x6400780150f25 0xee60e583b8908f 0x374a6f3c7490655 0x12e46ee4dd38866))) (q (q (w 0x18063008bfe9bbb 0x32da5ffc0851bbd 0x19446534cb78c96 0x356a1d0c3930742) (w 0xe9c3a54d5b8bee 0x37a64f589f89bbf 0x16fa6f5c06b02c5 0x8741914dbb9b76)) (q (w 0xee01d8b96843b 0x14325cbc52118ed 0x182c6cf4c778b3a 0x374e3018dd29b3f) (w 0x2d8a44fc5f7113d 0x147c63f4b638d52 0x34360f58d0c98ff 0x2f5a65bc603196d)))))) (q (q (q (q (q (w 0x136463d4bd78556 0x9be2fc826e98f7 0x17823bbc6a70eed 0xd6466845e18d4e) (w 0x35661a68d5899a3 0x2ad26a7c3591a9d 0xcc416c4ded83fe 0x367610b8d9c85b3)) (q (w 0x2cb2180c35d0601 0x14ec6d94b2d869a 0x378600b8de09b67 0x2c12683c6a91a0d) (w 0x101c2174b058d52 0x23d628a88f4885f 0x3532594c34b1651 0x101c66d4d4d86b2))) (q (q (w 0x1e7e2fb879e880f 0x35a25c3c6a9170d 0x17dc6e44cdb81c2 0x137611184dc9ad3) (w 0x1227bc6a509ed 0xd3c16c4005869a 0x37261a78de085b3 0x336a6a6c1f51a99)) (q (w 0xe7c6d14cdb8a2a 0x14fe29f86b09b47 0x19826f0c1ef18b5 0x356c20886271946) (w 0x29f437884dc9bdf 0xccc61285e09be3 0x364e2c78d929be7 0x193c00183d10da9)))) (q (q (q (w 0x111c0308b6087a3 0x132c6ae83cf152a 0xc9a1e7cb1f011a 0xb4c1304df58442) (w 0xb4e3018dd31bba 0xb4a6e9c34f18c5 0xfc22e42d38522 0x11446dd403f82fe)) (q (w 0x37de2cb80a89b77 0x25cc6e28dbb0606 0x18541e743039352 0x36ee320810a879f) (w 0x163449d80191a81 0x17d44694d418b2e 0x270a468c89711a2 0x270a469c8dd0bf2))) (q (q (w 0x23c26e2c9b90bea 0x26826fcc8ef0bea 0x17d440e4a35946a 0x17d44524dfb9036) (w 0x17d44b548a19142 0x17aa4b4c9691bfb 0x37fe10c88bd0c92 0xd0a4b0c9611365)) (q (w 0x163461949b394de 0x380e34287b09c03 0x340098e05916a 0x1e643eb4e07802e) (w 0xc9a3ebc22314ca 0x44e18c81131b52 0x227cc4f902bd 0x668e832b0452))))) (q (q (q (q (w 0x3732622ca651889 0x19343344d1d878a 0x7c60f8831116d6 0x13aa61ec3111879) (w 0x180c0f84dcd807a 0x20f20f8c9850fde 0x30f64c287ef187a 0x326a704c5fb1889)) (q (w 0x312705c55b0ad6 0x1cc3f04e0d8942 0x8f242ac11910aa 0x33c61438cf1057a) (w 0x383e2af8571118d 0x19aa708c2d50545 0x20f2709c30d178e 0x24722b7c5670ade))) (q (q (w 0xa8a48ecc9b0b1e 0xe1c39f4e158572 0x13342324e1786fa 0x386e07789589c33) (w 0x22ba70ec51512e5 0x15142f48cb70bfe 0x326c22884a50956 0x69c0d6854f092e)) (q (w 0x15bc0ff86231392 0x239a2a2c83d073e 0x4746f545ff9486 0x27261d08576915f) (w 0x16aa569c11f15a5 0x354a2d5c46908da 0x2eea2b8c55f0ae2 0x9045574bbb89b6)))) (q (q (q (w 0x3e440843b5876a 0x128c00a4cb781da 0x4a45d244a3890a 0x20b4150832a974b) (w 0x37407286768543 0x6360c68c9a9bd7 0x69a6f5cdeb1c2d 0x20f46ca8877031a)) (q (w 0x260406c8deb0ade 0xc544c1418d86f6 0x1ece3d989f89b2b 0x18dc1944e17936a) (w 0x187a70fc3f90cd6 0xc645de4e2181ca 0x3b43de4e238656 0x389e123888a9c4b))) (q (q (w 0x1e8c67780e509b9 0x1d543ab8a650de2 0x1bc469d4e29862a 0x39430f88bb0e9a) (w 0x38a45d28b630de6 0xc5411185f70b8e 0x1d2465c4d3b848e 0x91c66b474982be)) (q (w 0x2d266bc3150bf2 0x86c36a84ad04a6 0x2dac191865105ce 0x8fc1d383f906f6) (w 0x1f043ad888b13f2 0xc3409383150f96 0x2d61ae8d550402 0xc3414386151121))))))) (q (q (q (q (q (q (w 0x94e10c821706ba 0xb9e31382230fd5 0x3556186835d07f1 0x384715ca6702bd) (w 0x38b618a811f03c2 0x29943c189f30649 0x32bc717c7170e2a 0x38be717815e9c63)) (q (w 0x389a6abcd571289 0x26ec3ac4e27824e 0x22c24ddc1271a06 0x47c66b425384a6) (w 0x49c55f89f89c67 0x389c3e04abf876e 0xc341ac83f89c6b 0x1d6c3c18ca89c6f))) (q (q (w 0x1a6c35787cb0f82 0x1aba71cc5fb1953 0x47c5634cdf99be 0xa5c14d83dc9c77) (w 0xe744f0833487bb 0x49c08f8800866b 0xa5c14d83d89003 0x38f61db89ba87b3)) (q (w 0x1cd43828be919dd 0x88c6b48d5b0f3a 0x35a612383150bee 0x38fe38a878313e5) (w 0x1cec3a1806f0de9 0x2e941da82ab0762 0x35a4557826d16c6 0x142c43685f71c52)))) (q (q (q (w 0x2c418a86a9048e 0x33ba037c2230662 0x36a607081e11b52 0x592720c7051305) (w 0xe0c07081659bce 0x371e4458dc69bcf 0xe0c0708a6703cd 0x14cc30b41e7862a)) (q (w 0x65e0cb832a94cf 0x32a2721c58d1781 0x32a60938589076e 0x3026b3c5151acd) (w 0x12e470f403b8076 0x331a722c30d0c2a 0xee46644cc78796 0x1f2c3ad811f1a06))) (q (q (w 0xee634d85150d5e 0x32e2723c64311cd 0x14544094e4981c2 0x39362c686d49c97) (w 0x19da55fc589157d 0x393e06d80e3170e 0x1cfa728c1191c5d 0x58c1d583a91c9e)) (q (w 0x47c68183811992 0x1c1438e875b062a 0x1abc3e087830f96 0x8142e243a98d36) (w 0x14c431e43ab8a62 0x38ce28a8e328c7b 0x341c2ed83a71ac1 0x32222edc11f0f82))))) (q (q (q (q (w 0x165c7004c898a5a 0x358606881029a0f 0x380629684bf0b75 0x379a573cae71a05) (w 0x1aea6f3c1df0446 0x195c33345378a6e 0x28ec513897e8d77 0x262c31386370fd6)) (q (w 0x1d161a687449c9f 0x29141918ba50319 0x24e411183b5062a 0x374a0c6c1f50d36) (w 0x3640b04dd3840a 0x13b466d81190a8a 0x1a6c35787cb0e3a 0x15163458815130e))) (q (q (w 0xdec1cf8cf70655 0x218c0fa83c307fa 0x88c13882e90a8a 0x1f2c38287351196) (w 0x20544c3869b0d5e 0x63443145458d16 0x1c143ad88cb1952 0x63634d86af0f96)) (q (w 0x394e18683350e89 0x2e4a3d9c3150f65 0x17b44f58783084e 0x30ac0b1823f0e2a) (w 0x13ca5c9c11f0d52 0x1f042ed87830afa 0x1a2c4b145db823e 0x1cd412380ca9cab)))) (q (q (q (w 0x395e34688e88197 0x1f2c3e08a7d0196 0x25f42fd8981118a 0x39546eb897f1196) (w 0x2b1a72cc68b112a 0x8fc3f78349021a 0x29f44558b571006 0x1f2c3e086c50e3a)) (q (w 0xd3c3578e4f102a 0x23a46f186410446 0xf141e983350da2 0x39644838d1d1786) (w 0x262c4c28dd712fe 0x1a6c28886df0bf6 0x25ec72a889509da 0x292c345897d1196))) (q (q (w 0xaa46ad43d38d12 0x1bbc3cd8769113e 0x1c419581130e9a 0x20f46f380e100d6) (w 0x225449c837b0742 0x292a154c2230d16 0xf4c6f1c9210dd6 0x2d21e9c68b12f6)) (q (w 0x25ec18088630b02 0x394c483868d11d2 0x1c14345889507a6 0x33dc45b40b58f96) (w 0x30da180c37b073e 0x19414484d70082 0x20f40b1887703f6 0xee41fe80e10396)))))) (q (q (q (q (q (w 0x109c1d3823f0602 0x47c2ed8d030672 0x1c7405a88150a86 0x17d44a287cb0eb6) (w 0x241c001897f062a 0x18541868dd711d2 0x262c4c2868d1ca6 0x261c34d85110dbe)) (q (w 0x25ec72a889509da 0x1a04345897d07a6 0x1a2c4bd8de30d12 0x20f469d88e8816b) (w 0x145440a8d330d1a 0x25f446589391cb2 0x375c4bf8a4b0d36 0x1f6c34588951caa))) (q (q (w 0xf7c36386ed0fba 0xc0605a85af0d6e 0x163436286351935 0x34745e183351c16) (w 0x1a2c44a8301120e 0xb4c4bf4301816a 0x20f4106806f1c16 0x145440a8d33040a)) (q (w 0x2d472a8981031a 0xcc4180898b07be 0x1a2c465897d0bf6 0x892037ca4b14a2) (w 0xdec1fe84f705d2 0xf0c33e83190f56 0x33bc157832b03ea 0x20f466d80e110c6)))) (q (q (q (w 0x1fac313847f0c46 0x17ec49c86b7113e 0x2d434089870a2a 0x1a2c46582230f32) (w 0xca46b28c3c831b 0x7c410386f710c6 0x180c2a280730fde 0x1f0c265818d12fe)) (q (w 0x1f2c38287350e3a 0x145435787c10f06 0x1a8444a8dd3102a 0x261c2fd83011316) (w 0x2d403789070d02 0x1a2c465897d1caa 0x1a2c4c2868914a2 0xe0c1d687b280df))) (q (q (w 0x34cc541883d10c6 0x262c46585af143a 0x24844c284cb0dc2 0x2d472a868b00de) (w 0xf8472087ca831b 0x205428a83a9118a 0x260449c8315031a 0x232c2fd806f1242)) (q (w 0x1a2c4be8e570d16 0x5b41a4418d9496 0x1b343cf872d047e 0xe8c18986670c82) (w 0x326c17986350d8a 0x16ec101858d0fde 0x16bc50e8d33041a 0x1a3426589211196))))) (q (q (q (q (w 0x175c58f8e0b14a2 0x1fac1548a7a83e3 0x7c440a851503ae 0x3424431869b1caa) (w 0x29441118b1f1c16 0x24844c286e11316 0x2d40c6890700de 0x7c6345897d1196)) (q (w 0x289c3248abb14dd 0x132c0f8897f0c06 0x2254370898b130a 0x1bc49080b51caa) (w 0x292c345818d120e 0x1634369406f8d12 0x28ec3be80031936 0x132c54a86c7061a))) (q (q (w 0x1634007418d8c2a 0x287421285bb14ba 0x7c626585af1aa2 0x75c611891d10c5) (w 0x205428a83a90396 0x260449c84ed03e2 0x218a0f8c6ab12fa 0x2bfc41e82a983a2)) (q (w 0xba417d839306e6 0x1c943be86c50ca2 0x185444a81f10c6a 0x2d4037818d1242) (w 0xaa20f8c68b1caa 0x165c00183d105d2 0x22540f88e0b0ade 0x1bc0c689210c2a)))) (q (q (q (w 0x6363458e55016a 0x336c40a8353079d 0x18d436283a1107a 0x218c705858d1936) (w 0x34245378b1f0da6 0x2254276818d120e 0x2d42658a950d16 0x6360378e550c2a)) (q (w 0x19242c687251935 0x29420f8c8b31782 0x7c44bf85f5031a 0x1bc05a8e550c2a) (w 0x1a2c4c2868b12fa 0x7c61028db2831b 0x92c33b83b10e7d 0x1ec448380c91a06))) (q (q (w 0x33c403e8087069a 0x8fc213842b0952 0x172c39e8a0b0822 0x8a43ad879914fa) (w 0x1f2c3e187c1044e 0x13b418f86af0fd6 0x1a6c35589811272 0x14543138615061a)) (q (w 0x25f42fa85c7102a 0x218c65489068193 0xd641cc8d4d1c3e 0x22542fa80c911d2) (w 0x185464384cb12fa 0x14541868d750c82 0x24844c281f1102a 0x1bc0c6898b0dc2)))))))))) (q (q (q (q (q (w 0x3263458e55016a 0x29a154c1f51239 0xb740d489e3018a 0x7fc580819104f2) (w 0x38f4213883d0bde 0x241c1548863157e 0x326c5b582a3178e 0x377432688e91c16)) (q (w 0x1454064897f0d1a 0x1df454a81f1102a 0x132c30a8c871aea 0x1b844908985061a) (w 0x13b4355818d1316 0x2d472a868b112a 0x298c49a406f80de 0x35d433082810c4e))) (q (q (w 0x132c2e38a0b0c82 0x1a240378a4a814f 0x2d61d38ce480df 0x32a064c51112cd) (w 0x356a0c6c2230c42 0x180c6ee41918c4e 0xa0620a870884f3 0xaa61e581ed07f9)) (q (w 0x1172169c34f1bc9 0x388c41642fb8112 0x37a180c2231306 0x1c456c40df80e2) (w 0xe865de8cee8627 0x38921d1c0f509d5 0x48c67143a981f2 0x38c06d86fc8247)))) (q (q (q (w 0x222c2ec84f28763 0x17d449343b98f06 0xeec1a143cf9252 0x14d41d143d19472) (w 0xf4e6ed88c28747 0xf86232805908b5 0x3322254ca4f104d 0x3b46cc44d781c2)) (q (w 0x150e593817d09ef 0x151625c84c1001d 0x47608e842b09e5 0x58a215c4db1525) (w 0xde22ecc119039a 0x37ac4c145db8776 0x1484281462199de 0x18242f746a18b26))) (q (q (w 0xcfc36946ed886e 0x148c2c986b10def 0x1df62c98c0c8e4b 0x140a3d9c0851a35) (w 0x221c35747db8a36 0x221e1a88b888fbb 0x2f9a48ec3510d61 0x344a4f1c3f906f2)) (q (w 0x120404c4a398482 0x120636d89888133 0x293e1358a250645 0x17ac2f4806304c1) (w 0x2526351894894c7 0x2c540a9838d17cd 0x132c4c2438d9696 0x1a2c2ad85bb1caa))))) (q (q (q (q (w 0x29ee08b8cc88ab7 0x2612549c67f0885 0x1bc4bc4a958d16 0x17d4344897c957f) (w 0x25e4290896295b3 0x25925c4c55b00de 0x2e24037852d0a36 0xd345364b898ab6)) (q (w 0x308e296896494db 0x1b1261ec58b1711 0x2afa654c637073a 0x30f661e8abf8d16) (w 0x3942671c58d1785 0x1a2c4bc4ce581c2 0x346e6e989849a27 0x258a68ec6b717b9))) (q (q (w 0x1f1c357850f145a 0x17ec34b826d0de2 0x23a44c580730446 0x1fbc465898712fa) (w 0x143c3574d3b902a 0x1bc413187c71256 0xa5c11f826d1a76 0x1cc2fd8d27068e)) (q (w 0x232c11188150fde 0x1f1e4c5869712fa 0x38441e8ded1309 0x1cce399871b02b6) (w 0x382c69dc4310a05 0x143c36289630b6e 0xf9c19484d70c6e 0x37b46318343107a)))) (q (q (q (w 0x1ccc1368985047e 0x4340a4886303aa 0x88c4c586970f8e 0x25f42fd8af900e6) (w 0x25e440a87ef1196 0x1a043458a4b14a2 0x1cce17e8d1d00de 0x26123e3c68b1129)) (q (w 0x2c441f886c50c6a 0x143c4b1882b1936 0x326c2c88d809a9b 0x7fc0d68255092e) (w 0x38441e839f0c46 0x1abc3e187d701b2 0x9564be85fb1a9a 0x104c64781cb01bd))) (q (q (w 0xabc3d4877112c6 0x173c23f898501c2 0x1e647048cef0cf6 0x1f2c3e1871d0e0a) (w 0x3842fd82230d5e 0x34ec4b142af8b22 0x382c2c882af0a1e 0x262c34b82550ade)) (q (w 0x25f4474898715f2 0x1a2c4bc88151196 0x1f1c35b873306a2 0x1a2461e806f1a3a) (w 0x1084722898484ab 0x225461e87791936 0x2af869a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51177428023221085793878941840464576518),(1,9408924972659309617328),(2,9408924951217222000800),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(23,515044718053547161499015979150),(26,7969880750134456926341),(28,98967322140813),(29,515042602433362833698198765704),(31,37887480827245477927309364557297950856),(39,886396201694690895436865437737),(46,113260906021007),(55,2072663),(58,19948751844240868136501252),(64,65289853509024612403519621),(76,9887945740058032709636),(83,267919925215191409733354246167202346800037535083700294),(84,8302034751047723458720),(87,315820256148460409418912161102249963167880),(88,1491011),(90,140195182403647),(100,1008916275814670423),(101,8783169755489673232327282944024617),(105,8302034751047790502041),(111,84628054184646193965113349),(115,70124486732196270763475077),(117,65289927187903518518485139),(121,86321931657268),(123,99516071190662),(126,574473094970082798742581878982),(130,954848893111279751),(131,954862087519273109),(133,13208364209366676987945),(137,217903743006320565560457461779),(142,103366958029716727928135687),(145,14647106643980540108804),(150,9371662145907978174590),(168,9408852906269245431953),(169,68009198625294442967613599),(178,217895582757038166813528195080),(186,60755311558114304230326407),(196,959367336615452819),(198,8783169831047536958241606363160617),(200,13135149190224514719780),(203,1607818055877165076),(204,118761685901462),(210,8301958157414907936913),(220,129660762420795607546511374),(223,302093036513242585241462652948),(225,122607224676495),(228,93696104730988573517668377),(232,26296534901074886576562205),(237,711654512695975969),(241,963880279541031001),(243,240186966387719751873025220630),(248,8892344063958034227353),(249,140204444623079),(262,8892344074403931488409),(263,548888),(264,8892362091552025682056),(265,1697890048424689700),(266,139102985756733),(270,11363464594523139973161),(274,89464348029139843910148101),(277,51177306242105847302383458256748167174),(282,810742502202318980),(283,1026919682631073957),(284,1026918033095172228),(285,1026919682362613892),(286,1026919682631049348),(289,2150190453584585897409895756611588),(292,108203325431501441642864647),(295,10847144907794660253702),(297,106114214813849),(298,9335065917328345858200),(302,1121527164670107745),(304,819750800968704134),(305,1035923583082487942),(306,1035927981531652230),(311,89464975227449398050234376),(314,17047691390),(316,1085494517682479280),(320,67707889638215354966122592),(328,8892371098750474723463),(329,77077913344504814795743385),(330,311992928795602618697247981598),(336,567642167764628043597491691458048284762148),(337,102266259734690),(340,9408708775685859303577),(342,13134550210374361653293),(343,5132014198391686410789394585149609),(355,108203214755541699464142895),(357,299617156656118342862168948772),(361,869295345141801113),(364,9408978994412750373017),(366,113260906135695),(371,71633319388158909175210025),(374,14610298719827592028177),(375,89464348029149190027550728),(376,1387177408666705956),(378,8892344070555641061533),(379,8301904128514037399709),(380,837766848812695697),(381,65289669010057028514816145),(382,76472859994754360032903313),(384,8458527407222744255625150104674310),(385,631425893744192491542287220760),(387,58337607600940520094040209),(393,84628054238694337497210885),(404,869299743725289634),(409,1396149973036613654),(410,9408979020801700765858),(413,9187442420738211446838),(439,11437512783995016241190),(440,136354877857879),(443,9408852908468268695711),(448,11363649248705133297709),(454,596755108134178589692453453983),(455,869298643609600157),(457,1139514621251829917),(464,6247232244784786599469680049668102),(465,8117526769666905841817),(468,1080981018826154118),(469,8302025742199268319385),(472,15089733919008555704326),(474,93696437024583479422476329),(476,1022570210552941657016003649558),(483,869299742987010207),(487,8486529200182671515712),(488,70124818809623892112752776),(489,8301791526421677801502),(491,140203907211423),(492,864796144030818462),(493,1144019871287582878),(494,1144019320927789214),(496,8560262142083443753095),(513,80273342496835),(515,262474421489161483201370275844),(516,9187518998432269648040),(517,8264965587876461969504),(518,887298196832829572),(519,896305396087570564),(521,178125984538628),(529,1026932878649892996),(530,1026937276964839556),(533,103367511432038939214684179),(534,1468220762757849094),(535,32040297760945562395926534),(544,2924855),(545,1035941177416278150),(546,1035945575462789254),(547,1035945575865442438),(552,1013430876934627488),(563,15053020595190753755202),(565,923326993851793540),(567,84628054139606348930883592),(568,932334193106534532),(570,299612623073582792313586130969),(571,986377388634980484),(572,2804215876716876439558),(573,119860593524899),(576,138552693219425),(577,130567973429475023482552332),(580,9335065929974206136480),(584,544758907139040309621623595156),(593,1076480171736342663),(596,1143996227424518168),(609,7969916788280344584325),(619,2454463747326441646688199405412374),(622,7261835529744121302002566739337220),(633,12617996333166656798742),(635,628937921492556288231935606910),(636,232759326963731751916120752148),(637,8302034753246813757597),(645,89767428043307229095829545),(663,1121515616441466934),(667,1121523864859844761),(670,93695551328666361425813529),(671,1121523864054464665),(672,232759326963731764562383650841),(673,42207370394063541284501873796156924030),(674,1085487370991116421),(685,1139534415682822360),(695,139103322218524),(696,9335047913926496256052),(699,1139543210634739869),(705,1144031963700273247),(722,7969961827575153287318),(724,9408956492908697215096),(725,1008928926440464542),(748,84628054391811227068342280),(749,869298094726373530),(752,108202919607636518030991401),(753,1076488417469587590),(754,70428452361209932601024662),(755,1076477972511776935),(760,9408924972109151125670),(767,72846082666534654925242420),(768,132506789404792),(779,1121515067961442473),(783,11363649242107861958661),(784,51177428023221085351112044226535464966),(785,1139540463197888669),(786,8707894637619850805385),(790,138551351042169),(791,15975272215088604815391),(797,1135039063399366828),(798,8302025742199201210521),(799,1135037413527748780),(801,8892344074404737130656),(802,314470321470415540720478142508),(803,1648386740299874350),(810,1080995317645164718),(811,1144045712428351662),(822,9408852908468806017232),(824,112163407962244),(827,1823994134176776196),(831,122060287959175),(835,1482849),(848,1148541614467653830),(858,89464348038143194538647559),(861,628946386445504106124769886382),(868,70126147119328882568274118),(875,9408911456361258516642),(881,139652204601409),(886,1040449724912836774),(887,1751936540138848260),(888,3481897),(889,1769950938648330244),(890,1787965337157812228),(891,1148539963186798743),(892,1751958533056086060),(893,1769972931565568044),(894,1842008532686258180),(895,3514711),(896,36572293687334791498874900),(897,3514653),(898,3547445),(899,84931392507254564823752729),(900,1008926177124515936),(903,3481873),(904,65289115463598735545761925),(909,3514649),(910,3547417),(911,16980574328),(912,3547421),(913,3514655),(914,77078208523940140282208407),(916,3252519),(917,252559716987521837668862312452),(918,8486358059002946240680),(920,10957762314144546209800),(922,3547433),(923,13208413748962578186278),(924,122407650373614628820762655),(925,1783483730447679532),(926,13208413752811003355174),(927,1819512527466643500),(928,38085258972469627871150124),(929,32038895664264827462058000),(930,9408708775686329204905),(932,217895582830901704302031716372),(933,160950945671151468505186172948),(936,178128199131145),(937,13134568226422339821604),(941,3547447),(942,972895730502197383),(944,11400380605617169367072),(945,1121528812863561912),(946,3547457),(947,3187015),(949,13208413748962577801223),(950,16980115520),(951,76775681939149551442460846),(954,7932955736791659626649),(955,11437445230550093045801),(956,139101979844796),(957,7969822190145161552008),(958,9408879932815282184393),(959,80273342496875),(960,981897982156013608),(961,3383639),(962,9150634525732254580777),(963,8117414155484147056661),(966,1026900988382969956),(968,125731864331660682236395552),(969,109960961769604),(972,3416421),(973,3481957),(975,292187098531873319065309487142),(977,3481959),(984,116558031536260),(985,65289853477490066143232133),(986,864771401797632064),(987,15237560108916392214578),(988,1134987379439861884),(989,1143994578694602878),(990,131951194325124),(991,963850593599782998),(994,65288635762665729982627870),(995,2072739),(998,819735405523927094),(999,1035908187637710950),(1000,3416445),(1001,684627416702812184),(1002,3137817),(1003,1032518465439133596883513319444),(1005,1013431976379195590),(1006,299617156656059759778901164040),(1009,657604719426961424),(1011,869294795519344656),(1012,68009493665100585403318407),(1013,4464598511229095051300),(1024,711652309847171095),(1025,9408924951217557463185),(1031,103366404595866019574505497),(1032,1008886589873487968),(1039,981897982155882520),(1044,869283245211238428),(1045,1013430876867518665),(1046,126034354072493372836585513),(1051,140201759989950),(1052,810728206269186100),(1059,119860593524936),(1064,8892344075504449691793),(1066,50780714243507894331039753),(1070,8486502191785355886792),(1071,711649014467035166),(1078,38387195256937462955900969),(1083,1139543210634780829),(1085,77078319244940828349309135),(1087,8892199938873548357792),(1089,631424382328659081766752018552),(1091,1121502422369558678),(1092,31133566403654604560826376),(1093,124825059259460919339827222),(1094,1134992872366907445),(1095,37056632180424777868648959363538632844),(1097,77077913371520365246292130),(1099,1035953266741813289),(1101,972895730300788883),(1103,13134545706772720951337),(1104,1035953269560516713),(1105,981897982156251301),(1107,1035937876733272169),(1108,900803498021822473),(1109,8265145769249180598430),(1110,36573806527533662142373929),(1111,84628054391816724827807751),(1113,140203236532431),(1115,299617156656059775173943246868),(1117,257522057164172478927826354196),(1122,13872496534515737878569),(1123,1117012568181407864),(1128,1035953269896061033),(1129,9371981909726180876393),(1130,68009936535594184767242373),(1138,7268841412844082880644),(1146,36573843357958767911313428),(1152,140203907358895),(1153,9150409303414520447096),(1159,126456051982423),(1160,68009936571627931669045381),(1165,7969961814377993674887),(1166,1121523865061171383),(1173,118761685573767),(1178,72846340934460285912645768),(1179,8892402627798036652237),(1181,1148541615004549255),(1183,65289410679057909309161607),(1185,139654083879033),(1186,1693419987324829751),(1187,72846082639502610793832584),(1188,11437553313092724842521),(1189,484579372508127609298420768501293839138852),(1190,65289410679070554162667655),(1191,9408924974860010840240),(1192,9408924974859943280809),(1193,9408708772936409096342),(1194,4706053878899433496267874852995204),(1196,1116972980930379896),(1198,139654889152577),(1200,1080990369707925609),(1204,1035953272043544681),(1207,8892402629996791070865),(1217,11363649245956354228265),(1226,981902380337037398),(1234,62871559003799853940744334),(1240,28317776302989068642130713966038496449290116964356),(1241,9408668240540165521570),(1245,217903743338447538825424248857),(1250,140203705229375),(1252,77078356138414129341022365),(1254,69520355926838176094994600),(1256,93392766430894901254365206),(1263,1008923978503233625),(1264,1148524020670759074),(1265,72844901930781155305734298),(1266,12618009843414641926169),(1267,1148536666665377990),(1268,7261870196598804012851693875413014),(1269,3383607),(1270,2547993),(1271,2393542229418190921537392270819348),(1272,2393557084698662332589892580884502),(1273,12617996333166656643094),(1274,1085498367650930864),(1275,11437512784544503603222),(1276,11437373172956055117855),(1277,1148536666664984729),(1278,139654890127481),(1279,1013428127551529110),(1280,11363464594523139842073),(1281,833250051756654632),(1282,9297884160865784561694),(1283,68010047175525681025196168),(1284,65289115531152180200521864),(1285,108203214782563847118823494),(1286,7896035226495378243736),(1287,16711884953),(1288,14563876984),(1289,14563606552),(1290,119305065463832),(1291,9150310206077084893214),(1292,105011481419843),(1293,77076142159802075190575246),(1294,14563876960),(1295,123709622001750),(1296,77078319127825790715002910),(1297,2548021),(1298,2150190453584401461496005454520324),(1299,140203907670206),(1300,1148550411634352311),(1301,1148519072331456665),(1302,1040450275608436886),(1303,833231906056503320),(1304,628918880136012480394736091160),(1305,9408812373322373521543),(1306,8486529217774857560160),(1307,8892344075504718643407),(1308,2150098843603716459575852614696964),(1309,954869236693827710),(1310,8117540287063462060180),(1311,8892199941622327484576),(1312,869298094524981415),(1313,8892344075504718618825),(1314,1387138925356941332),(1315,109961431654452),(1316,1116976830227611700),(1317,2072696),(1318,16980017204),(1319,28137207173206269335320608128061972279811473965060),(1320,2072628),(1321,131951664209972),(1322,262470492037476332793191841836),(1323,7933005284632488460420),(1324,9408708773486836048025),(1325,3088693),(1326,9408924968811891458255),(1327,139654620700759),(1328,8560262140434176327816),(1329,8781695141205104771240),(1330,3416373),(1331,1121513418694000809),(1332,119307280253014),(1333,9298167942076524232860),(1334,7121298996998146695318),(1335,1148522920622260386),(1336,6641553030194527731764),(1337,7895931627206777421888),(1338,72846340790327503502999688),(1339,725165861937872960),(1340,9371972902526926135401),(1341,2454463747326441655695398794371092),(1342,3383655),(1343,57429880105953286979477646),(1344,9335065933273479381197),(1345,9408852906269245431961),(1346,1013430327178428571),(1347,1144045712428294318),(1348,8892402627796627202245),(1349,1040432681274646678),(1350,8302007725051375820960),(1351,999920078253432979),(1352,8560158544446727987336),(1353,69521425955105635424600263),(1354,2072816),(1355,703187724824897537175839735820),(1356,101166009729078),(1357,72846562187285185305059464),(1358,9371635123209427206198),(1359,72845197092194933510815880),(1360,7969952819276588228756),(1361,16711860310),(1362,2040008),(1363,139652204830817),(1364,70125667467947571225632921),(1365,869298644079460514),(1366,1387141674270367780),(1367,11437512784544503603238),(1368,9371914347487110922366),(1369,89464348029142593159110694),(1370,72844901903756807286030493),(1371,1121515618455593056),(1372,7121271971551219277981),(1373,1085498367650955437),(1374,77076142290422957662797969),(1375,2072790),(1376,65289853400915678338285701),(1377,76171219038349435975893196),(1378,76171219038349435975631020),(1379,84628386437713650757320721),(1380,1148538865956675741),(1381,8412526037911579992116),(1382,140203706032311),(1383,84628054247701536751951879),(1384,68010047252095123510665352),(1385,819741999438700567),(1386,11437512780696078565398),(1387,6937351642939786918200585111257110),(1388,1139527262078312551),(1389,16712016084),(1390,16913473660),(1391,41210733388109899868707539066578862216),(1392,93696104744499372399837215),(1393,1148524020133961878),(1394,963857191877664901),(1395,215420307399717210549720915988),(1396,2039860),(1397,1013428677844263110),(1398,16711581748),(1399,1013430327178879174),(1400,972895730301067411),(1401,9150553435095270719608),(1402,631417429234187251788138356884),(1403,140202833797310),(1404,1148541614467588279),(1405,2454463747326441687233241844801561),(1406,954849988259815447),(1407,140202833592479),(1408,68009198625294443101831325),(1409,109413756493959),(1410,886468435123296014099766763527),(1411,7969822193993922060423),(1412,77077913200372033191690400),(1413,9150409306713055330424),(1414,16711352344),(1415,8302025743848334500000),(1416,9335065929974206242976),(1417,8302025743848535761041),(1418,72844901921771755551326367),(1419,8892344075504450134176),(1420,8302007728900270194847),(1421,968375087236669593),(1422,8892344072205848141984),(1423,140203907621071),(1424,8302021240249377882269),(1425,69520245219352135804977305),(1426,389300641935207681905832873525591345864708),(1427,7969822190145161576581),(1428,77077507372001861825790112),(1429,72844901921771756960628896),(1430,9334921796641772290208),(1431,855787295844065437),(1432,1148524020201087142),(1433,1013431976379195542),(1434,38551993393280761245843148327401603204),(1435,66497856896837421320347796),(1436,1035937873579024425),(1437,138552693219449),(1438,846777897163456533),(1439,127558852092039),(1440,42206903836746260348224330628091609246),(1441,8892402626148500578480),(1442,8302021240249378193558),(1443,954862087519248519),(1444,1080989266169765993),(1445,8892199939423304261792),(1446,124825059259460919339827225),(1447,1966261),(1448,136903694909624),(1449,631422264826767232563984744582),(1450,131403989049519),(1451,108203214782563847118823462),(1452,70126220906302428157116551),(1453,1148541614534877334),(1454,963870386419851397),(1455,7121271975400382398614),(1456,9408668240540165488790),(1457,1396163716931960851),(1458,1148524020133732502),(1459,72846304040972138493051015),(1460,1482915),(1461,1139516821281816738),(1462,1135011022027219100),(1463,1121528813467541688),(1464,138551887863873),(1465,17114579007),(1466,138554572218433),(1467,9297978755151536250903),(1468,9408839372378203242655),(1469,26296424243129542303277076),(1470,26296534923593984560586772),(1471,11400574283493642354724),(1472,9408708773486836179104),(1473,3456759802610970293228846808983953707041439748),(1474,13208332683068297371689),(1475,846844681869239042170750574599),(1476,139103322226907),(1477,968380035106267295),(1478,140202162503839),(1479,869299739899117598),(1480,77078171589914098054824056),(1481,39549238965584192134316546891953938440),(1482,140202162528415),(1483,1040455223679312073),(1484,84628054247701536684843025),(1485,108202698242201285109932073),(1486,65289669037080275546341511),(1487,1148536666665377993),(1488,9150589481488032718968),(1489,981897982156210240),(1490,93696104843578564000686087),(1491,1144034165945630846),(1492,9408708775685859311775),(1493,869299193969549462),(1494,68009936535594184767340680),(1495,9408866420359413891126),(1496,1085481871217647725),(1497,140202632208543),(1498,9408708775685859303581),(1499,1040453574210543817),(1500,1639378441399271473),(1501,103367511432038939214929939),(1502,342311506240749574),(1503,999917329072070806),(1504,140203907670238),(1505,140202632290487),(1506,93696104699460627078701094),(1507,626470506403660189539518193826),(1508,65289853400915678338400403),(1509,224305472905220),(1510,139651399524473),(1511,299617156656059759778901180424),(1512,9298127393180827484190),(1513,9408924972660920287408),(1514,15976028907786933157910),(1515,4575283464424686755886),(1516,16912916604),(1517,1148550411634589886),(1518,1482876),(1519,1148550411634532553),(1520,139650191532151),(1521,72846340826363998915141768),(1522,108312969494662),(1523,1085473625552068770),(1524,10920940888539839766533),(1525,1040449725718405270),(1526,1144001175160299550),(1527,17047134334),(1528,76170185763930494244798588),(1529,138551350992993),(1530,93696104699460626340372505),(1531,140203907596495),(1532,3088743),(1533,65894390187793823386845316),(1534,4219251282054889266484086431613062),(1535,9150490368207477612664),(1536,1148550411634647238),(1537,972895730502393991),(1538,65289853509026811628535944),(1539,136353804632183),(1540,1148539963052490914),(1541,732917933985560745725237952520),(1542,1040453574143418569),(1543,138554572218465),(1544,1148539963723579554),(1545,53498768002128574111096840),(1546,9408924975956904779938),(1547,8892199942722308792465),(1548,8892344075503711551645),(1549,125732639139953822296227878),(1550,72846304000439192561197192),(1551,9150670547930928717944),(1552,1135043454063018081),(1553,1013429227533017174),(1554,2941239),(1555,13245293703768039637030),(1556,1148539962314211487),(1557,217896187293743957622208512008),(1558,15827450544176243048456),(1559,11474018942780788867080),(1560,8892199941622528737425),(1561,131956026753228),(1562,70125667467949770584162437),(1563,574473094970082794893887996036),(1564,8560329690579020873862),(1565,8560262142083443769477),(1566,16980386011),(1567,1148549861811667150),(1568,65289669010057028514799751),(1569,8191327264457543311495),(1570,126034501659974902867107860),(1571,140203907334319),(1572,7895918079571503816727),(1573,1117002665260949529),(1574,93696104744499372198453273),(1575,1765480330611507246),(1576,855785096552505513),(1577,1148538315999994054),(1578,1148550411634417862),(1579,981886983952621719),(1580,1121528812662235320),(1581,8302007724501753921695),(1582,999917878961578119),(1583,1035950524204638342),(1584,65289410719601851297374341),(1585,76473450290564718738555040),(1586,65289927228437014676447380),(1587,9408924972108614082722),(1588,1035941177416278153),(1589,8892375604549595537584),(1590,999917878961954969),(1591,131404995559591),(1592,972895730301067417),(1593,8486475169636828758150),(1594,65288783381672462371586183),(1595,1148538315932745878),(1596,7969822190145161560199),(1597,103367511418528140332621849),(1598,37222603058978762911321896711393214600),(1599,7933059319581075726472),(1600,1035925232349929606),(1601,569509848836932696514374058118),(1602,586853704731496090487578239174),(1603,8892393620598513279152),(1604,8302034753247149416649),(1605,8302025743849005637833),(1606,9187564039927510933664),(1607,8892344075504382976160),(1608,84628054391829918900232200),(1609,3088695),(1610,1085495065357164625),(1611,84628054238689389493559318),(1612,1121523315305422983),(1613,119860996194508),(1614,1148550411030347951),(1615,72846082666534654052663312),(1616,1148541614803345562),(1617,591805464962424588981524570308),(1618,1013429776953188487),(1619,1148548759145513122),(1620,1139543211641413805),(1621,124825059259460919809728537),(1622,8892344075504718635209),(1623,84628054238688839737745430),(1624,77077507516138492257747145),(1625,8117540287063193264261),(1626,1139540462862344349),(1627,8265100695865148883040),(1628,1387141674270367764),(1629,1148536116774953113),(1630,62266801009150399167463567),(1631,4665409825786960047547857780129925),(1632,1148550411231813822),(1633,64382716314351885700243604),(1634,72845197092193284243374244),(1635,1148550410023739551),(1636,299617156656059759778901180436),(1637,16711483432),(1638,1148550411030487230),(1639,8302034753247350628505),(1640,7121294493398921978018),(1641,534855083523314630902685024391),(1642,8412679160296561352741),(1643,299617156619166284277745000470),(1644,8892402627796626940069),(1645,36573843357952170841579545),(1646,7121298999746992775313),(1647,2454463749140420897131271312162838),(1648,1400686012485402712),(1649,1148541614736023735),(1650,1906764406486521671394828080095257),(1651,8301904132363334844569),(1652,631425591254555267487008948396),(1653,767599900499239686596781842456),(1654,999917878961954963),(1655,11363649242107862130708),(1656,586853704731351957705168593062),(1657,711654505246302225),(1658,139653412757623),(1659,954848886466486293),(1660,8744747577974843482260),(1661,1067459227310989472),(1662,1121500773102198934),(1663,990909029500002437),(1664,66498890031625530464845957),(1665,11437373172956055117849),(1666,869283249305419806),(1667,1148549861476131020),(1668,140202833535135),(1669,68010194889106355112902815),(1670,8302003224201131188381),(1671,1148550411634647206),(1672,130857454854279),(1673,16980295766),(1674,93091014645392451370721300),(1675,8892199938872743035039),(1676,108203214755541699262930991),(1677,76472860080327700755267737),(1679,72846340934460285912662212),(1680,72846304040972138493558980),(1681,8855450585157538005193),(1682,83571205636120),(1683,869295895434592406),(1684,8892344074403931463833),(1685,65289115526649130328965268),(1686,9408663730892821413952),(1687,7121289988698641997972),(1688,8892344075503443116185),(1689,9335137992515777699993),(1690,1148524018791555126),(1691,89618654216292),(1692,76167972019532010070442038),(1693,999917878962151625),(1694,6641575533349660557364),(1695,10921269719486788083750),(1696,9408852910117267865652),(1697,14905446628856175190060),(1698,981897982156128310),(1699,1135026966690889852),(1700,1035947774888738918),(1701,69823436013043914066395305),(1703,9408708771837098868896),(1705,981897982156111924),(1706,8892199942722308874393),(1707,299612924825390811113144623135),(1708,7121289989798489243808),(1709,13134568225872583925796),(1710,8892344063958369771673),(1711,13134550211474074664996),(1712,6641530511650326749316),(1713,8892393616748611764393),(1714,84628054391823321830498329),(1715,299617156656055255629786456084),(1716,3984960646211910934569),(1717,1013398437112578076),(1718,140202632405191),(1719,1148544363179597958),(1720,9408924972659376521391),(1721,981897982155915292),(1722,8892402623947866505385),(1723,4888516330822665503396764843049092),(1724,10847144917140509089798),(1725,1040435979876753577),(1726,40047658884367738124248332023035863209),(1727,68009493773203469805756551),(1728,8892344075504718569632),(1729,467977909209817110583173333012),(1730,72844901930781155439952032),(1731,1121520015763767465),(1732,68010047270111171421732997),(1733,4706088545150464936051577227116678),(1734,9150301217023463555192),(1735,9150598491985956544632),(1736,77078171598925696362324088),(1737,9150598493085333971064),(1738,11363649245956488470569),(1739,631425591254555265834251837612),(1741,1035937327917416615),(1742,8301904129064263000223),(1743,1085493418036633764),(1744,9408956494009484279928),(1745,5172611206156221633643797888123037),(1746,9335065932723052249140),(1747,574473699433001609407595872390),(1748,2048763556934763688188181169250326),(1749,217895582757038166813528211476),(1750,7342632904284024488068),(1751,1035927981732978822),(1752,5172611206156295515202283514495110),(1754,74962293160180313788874872),(1755,8892344074404938490016),(1756,8892393620597171101872),(1757,13208945173718607781929),(1758,84628054391829918900232212),(1759,58337459990954185596313753),(1760,1044936280432255139),(1761,77078208564472535988822173),(1762,9371981942711529709673),(1763,1906764406486337136400096171311124),(1764,869295344940425363),(1765,9408924973208125710498),(1766,8117540287062857785477),(1767,69520355926840925075464360),(1768,1950091627557322772),(1769,76473450434684854616735897),(1770,4706083592785844875715963922743428),(1772,11400484168065083408392),(1774,8892375605649040023728),(1775,472912742265432008751646507028),(1776,8302007724501753913497),(1779,250090486701993780275893706760),(1780,15237402452140222750751),(1781,262463237855265752723526688774),(1782,72846082535910472508784797),(1783,32521098986229269059160628604480400799472944488484),(1784,8621046651157975999391358970568708),(1785,2231322579062277784231813463719958),(1786,11363433067675876753413),(1787,9408852906269178667168),(1788,8486529193585601749044),(1789,8486529178192438960152),(1790,1035937873579024485),(1791,1085495069048594558),(1792,8302034753247149400265),(1793,136898996650116),(1794,734167012603887736),(1795,1335416),(1796,126034981293335217824931860),(1797,1139534415615656142),(1798,67405252188283597323616392),(1799,9335169515514951745656),(1800,860289795288826018),(1801,5132046386948180423032405717491874),(1802,851282595832701090),(1803,337597993417555398603645537157751930953759),(1804,70125999545369695016329352),(1805,74961259836229473207877752),(1806,1117002664724062233),(1808,11363649242107862032389),(1811,1022569605757963434224976732191),(1812,93997782959210404992327709),(1813,217895582757101217208311398420),(1814,240186967199399010215504617497),(1815,1906764406486521671394827677384724),(1816,15620214017937585532061926932732887060),(1817,299617156619161780678117629977),(1818,933437922929416054432239788063),(1819,8892199942722308972713),(1820,2454421654342791547861161648398358),(1821,693275741697957409080779939857),(1822,314463369556499307610327195673),(1823,10367493556174091345942),(1825,1148550411634614491),(1827,72846082657523605165047860),(1828,11363464595622852796441),(1829,900803496478711895),(1830,1148548761964470462),(1832,1906764406486521671394828080062484),(1834,2072776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675971,get4 s2675971 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675971 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1174621808708e1 0x164467684b70862 0x1b145e389848843 0x258c29084211c16) (w 0xabe3448895055e 0xabc1f38c5116d5 0x25e41a68895165a 0x95603782550d16)) (q (w 0x19cc3378b7f19dd 0xabe70487c30d5e 0x34ea210c6971339 0x1f82337c5910a42) (w 0x332467987df195e 0x19ce35787cb0e3a 0x1a5e29085910151 0x3482237c07308dd))) (q (q (w 0x30cc6a4840d17f6 0x148400a8019001e 0x1dc658d88988e67 0x1ea612a88951a35) (w 0x1a2c64d47e18ace 0x2c443f08451165b 0x9541028c3d0a76 0x2d7c09e85ac8fc3)) (q (w 0x13542448b6b05a6 0x30f42df84510b8a 0x374c3f0820505b2 0xb6612a834f05fa) (w 0x14c416c806f0ee1 0xb6612a834f0f52 0x1f8416c856712c5 0xbf66498aae85b3)))) (q (q (q (w 0x156a244cce10665 0x159c4c244d58b16 0x13545888b2c8ee3 0x81472a86970a4a) (w 0x148426a8b2c8f53 0x182c3b847e188e2 0x317422e8463084a 0x5464585910ace)) (q (w 0x13545fd87e1194a 0x7d40a644258a42 0x4c23d869713fe 0x13543d482d9084a) (w 0x1f5c3aa44258a42 0x20f44be80e11292 0x23a4465890710c6 0x8f4142898b102a))) (q (q (w 0xe741f8839907e6 0x11742f98779082e 0xb6402a805f14c2 0x12fc345856b0f52) (w 0x148458881ff03ea 0x148421c85090872 0x3c212868b0f62 0x38461744258032)) (q (w 0x241c431856f1292 0x30822b7c56711d2 0x1584564477180de 0x194c21e85e88ef3) (w 0x52c0a1840c8bd3 0x1f861c58e488faf 0x2b260b1802102bd 0x312596c517130d))))) (q (q (q (q (w 0x18c6874b5f840e 0xe2410e4b7f9802 0x2f1e2078502843b 0x2d42600c1f31309) (w 0x262261ec357141e 0x7d468b4c438dba 0x2b9e18a8ae698bb 0x17ba645c61314e9)) (q (w 0x324e44c84370432 0x32962d1859d1aa5 0x14fa68bc06f11d5 0xc346e0453f8c22) (w 0x5c36e87b49a37 0x170a68ec013001a 0x164c3674d3b8a4a 0x3400b87929a93))) (q (q (w 0x180c4584d4d8026 0x366637387b49aa3 0x36ce009800d002e 0x22e40378d511925) (w 0x324e6a688a51b66 0x1ed4373868b1171 0x4c00b800d0f62 0x16742d1847a9a9b)) (q (w 0x35366a68e069aa3 0x22826d9c5f90d5d 0x22726e0c5d70d1e 0x1bc45c4dd38dca) (w 0x1ef430887929baf 0x14dc009800d002e 0x5c3d888051a9a 0x21e229bc013001a)))) (q (q (q (w 0x1a3c3c6818d04a6 0x2014009800d002e 0x1f0c3cc8dc11a9a 0x1abc3e08a7d0f96) (w 0x343d886a71b82 0x14dc4ac8013002e 0x94e0098017001a 0x22e26e0c68b0f61)) (q (w 0x110a6edc7c70db2 0x19543674de3893e 0x164c4488c8f0d2e 0x3534402829d040a) (w 0x5c6ed87bb1ba6 0x22e42eb8013001a 0x12dc23d429d8f8e 0x16fc2e185590aca))) (q (q (w 0x376e2b28b0e9ba7 0x374c2cb858d08f6 0x379636c88bc9ba7 0x227444882051ba6) (w 0xa7444c85110f62 0x3400b87c71172 0x143c6a688050026 0x14dc45a425384a6)) (q (w 0x34d46f2425384a6 0x2c6c44c806f1172 0x4c3e68d4d069e 0x25640068017100a) (w 0x4c00b800d0a6e 0x2da443e425384a6 0x374a129c253053b 0x164c69d4537840a)))))) (q (q (q (q (q (w 0x20161a78b1a8f8f 0x29943cc87530c3d 0x37c43a642298452 0x361a30fc3150e8e) (w 0x15a4275475386be 0x2da62c98b329637 0x378c69ac1f51631 0x34ee2838503029a)) (q (w 0x16fa6c3c4870b7d 0x378e2c58dd38ab2 0x37962b2855908f5 0x34ec25383c50da9) (w 0x53269dc5930886 0x53a6f8cb951786 0x38265b08c090b36 0x19fa58dc5311635))) (q (q (w 0x162c33f4e1f8b22 0x2c4e2688b129c47 0x2cc2712c117158d 0x39061a58ae300be) (w 0x171c68c82c707c5 0x1f0453e87cb0eca 0x17142c68d228ecb 0x326a722c5bf08a2)) (q (w 0x15a42ae898b1bee 0x22ea6fbc5390ada 0x9c2724c919062a 0xaf43b747318e62) (w 0x276a3b7c2970566 0x7d462d4e4f84ea 0x39561238ad49ca7 0x5e26e6c0411b99)))) (q (q (q (w 0x4b6096817d09ee 0x4b407c803302fd 0xae45a0412d83de 0x275a27bc2970536) (w 0xc7c20d823d0ede 0x51c3dd4b418082 0x133c70941478282 0xe2c20089dd0416)) (q (w 0xc340ce88bd06f6 0x349a709c34d0c2a 0x32bc0868beb0ede 0x384c195874f0e36) (w 0x3840ab821b069a 0x27423b7c61510ea 0x27460708a45022e 0x1dbc4ce85831ca1))) (q (q (w 0x21d407081571c26 0x274448c89770b5e 0x21d410d851713ae 0x32bc0868d268edf) (w 0xd0c12c86569c27 0x26744bb866f1aea 0xfe45b68e130a2a 0x67418f88bd0652)) (q (w 0xc340ab8255069a 0xaf46b18976833b 0x1c6c43a830d033a 0x27741c5832b0e9e) (w 0x1dbc4d6815704aa 0x6764eb821b01c2 0x132c49a8c1d1681 0x56c03289d70c2a))))) (q (q (q (q (w 0x145438d899d12ee 0x45c4e8874f0a1e 0x26b40ce8919148a 0x38410d88750ede) (w 0x956347898a833b 0x3a3b7c51d12ed 0x27725a0c5730ac2 0x395e3458e138dca)) (q (w 0x3a21ec43d15d5 0x2bae6e685650ab2 0x2bac72cc6930475 0x395c4d6851b087a) (w 0xaf433289d69cb7 0x127c253861b0566 0x1a4c281866f046e 0x146c72c8aeb0b22))) (q (q (w 0x26b230dce5b0d56 0x186e30d86659cae 0x395e4c58e571c9d 0x9544c5861b1c9d) (w 0x39662c585068c37 0x1eea72dc4310a11 0x152c2834e5d81ae 0x10e42a78e5c9cbf)) (q (w 0x396c45185090a0e 0x396e4bb8041082a 0x26b4427851713a1 0x315c33781ab1cbb) (w 0x1f5c48c821b1146 0x21d45588827117a 0x1eea62bc041028e 0x398606a854f0cfe)))) (q (q (q (w 0x15440d5858b1cb9 0xae415d8c571cc2 0x138c47e823d0536 0x105443a821b0d26) (w 0x2464558882712ee 0x1040a388bd0fae 0xaee70989ac8357 0xb2a0d5c1ab1cb5)) (q (w 0xb2e4e18cf50b8e 0xb2a0d5c76f0355 0x162c5fd42cb9b8a 0x145c4bb89ad082a) (w 0xd4c1a34c57917a 0x177c11f8c57104e 0x1042848507084e 0x262c30d81ab09c2))) (q (q (w 0x173c3cb8a7d19ea 0x104410d89c30b8e 0x1e5e72782551372 0x10e44ff8b451145) (w 0x1eec4bb89ad082a 0x23f425480f10a2e 0x9540d584e10082 0x3922254c98b1c9e)) (q (w 0x86c4e187970b8e 0x6ac06c84111372 0x12a44c58e4f04aa 0x1eec07688268953) (w 0x141c284843f18ae 0x3714254443f89c2 0xb2c4dc443f887e 0x95421f81aa8597))))))) (q (q (q (q (q (q (w 0x10fe72780411316 0x10fc1658beb12ed 0x393c12a84110436 0x171c45d42cb9316) (w 0x1ca45fa824f0bea 0x1d1c152873b13d6 0xc5411e83af0766 0x86c18f8701148a)) (q (w 0x26b44a389d6849f 0x364664851712ee 0x17b221fc1ab09c2 0x371414684630cbe) (w 0x10fc2f9897713ae 0x3fc196884f039a 0x17c02a824f11fa 0x21d43dd804500c2))) (q (q (w 0x34448c8be1104e 0x4343eb8ab1028e 0x6ac06c84e10596 0x273c45e84110082) (w 0x9544dc8e4f1316 0x1bb2020c61b04ce 0x147421b846104e6 0x51e2f989771b8a)) (q (w 0x43406c8e5f09d5 0x145c0f28bcf0fba 0x13045f08ba7135a 0x116c57884b90996) (w 0xa5c5438cd88357 0x93c349823c849f 0x1eec0d58437089e 0x22c03e88270ffa)))) (q (q (q (w 0x51c0328033011a 0x24d433241478c2a 0x186c0208615028e 0x275c4c58e4f04aa) (w 0x51e2b28db68083 0x2c740a38de3174d 0x1dbc02089768357 0x150c69540419316)) (q (w 0x95637289ac849f 0x9ce070838b0655 0x25da0cdc54d0335 0x8444bb42cb85ea) (w 0x213c0e5819c865b 0x317417b83ff033b 0x10fe45e834d061a 0x8dc11a80330659))) (q (q (w 0x22f415c8329087e 0x2cfc047423791fa 0x305c53c82110066 0x2e3c4bb85f311a6) (w 0x1f0c6b286af10ea 0x9cc3a78a650e36 0x1bc4ee869b0436 0xcb6198851502ae)) (q (w 0x23f419682cb109d 0xbdc0ce8d588597 0x26b411b82cb18ba 0x277445e86e513fa) (w 0x1a4c4ce88fd00de 0x6760208e4f1316 0x2baa11bc47f1779 0x377437289ad0a5a))))) (q (q (q (q (w 0xb2e186806f13ba 0xaf43728d631359 0x371418682cb047a 0x1bc4ee897713ae) (w 0x274443a42cb8be6 0xbd413d884f02a6 0x1b944d689770422 0x277410d88bd061a)) (q (w 0x275c118851500de 0x13ca0a9c8fd0596 0x2e1c0288bcf0362 0xdfc14a8b830e56) (w 0xb3406d80e30712 0x340c19c8a45155a 0x1f043ad87050f06 0xc540a986af0f96))) (q (q (w 0x273c1338bef11fa 0x277434d821b12be 0xf7c28a898b00de 0x2464020899d023e) (w 0x28e2028ce4f033a 0x87406d80e306fe 0x1c1419c8a45155a 0x29e20a9c3150eb6)) (q (w 0x54c3e586af0d1e 0x86c4af89cf11fa 0x145403789dd0d36 0x6c634988dd023e) (w 0x2672108c49b085d 0x67448c80510362 0x14672780411316 0x1da437c831d0ddd)))) (q (q (q (w 0x14b42de419d8826 0xa564ae89328363 0x1044ce806f00a2 0x1bc4ae40519c9e) (w 0xb2e7278041133a 0x93a17bc03d0e21 0x93e1ae8919153a 0x8141ae8cc312ed)) (q (w 0xd746bb89fc863b 0xcb418689d6865b 0x14c410282f70462 0xace15984f6865b) (w 0x2c1c07d832d0479 0xc7407687bb00f2 0xbdc12783310566 0x1bc2988205025a))) (q (q (w 0x393c020899d1316 0x209c165893306ba 0x1bc4ee825500a2 0x4b67278041133a) (w 0x1044ce806f0575 0x1a4c47e424f9c9e 0x8ea159c98b04ab 0xbde18f82bb8d1e)) (q (w 0x2d742cc8b1713f9 0x2bac0bb8bad069e 0x267403782f70066 0xaea17bc2050a62) (w 0xacc18f82f7007a 0xb2c499812d049e 0x393c0208051104e 0x2e745d3403d9316)))))) (q (q (q (q (q (w 0x132c106855909ca 0x275c0a3897700f6 0x262c29880ed0f76 0x38a419c4041840a) (w 0x4b618a824700a3 0x142127c10d153a 0x28c418a8247024e 0x2b0c30189c3049e)) (q (w 0x2e9c6f084ab10ea 0x132c1068d310ab2 0x275c4dc814712ee 0x14c40ab85af0d1e) (w 0xf7c037869b11ba 0xbd44eb4051840a 0x93c028884e849f 0x954020898b12ee))) (q (q (w 0x10603782951316 0x1464c5868b12b9 0x275a127c34f19a5 0x14449982050356) (w 0x262c2988041133a 0x14621b8d208083 0x6c20d5c0f51635 0xeb44fc41b18ad2)) (q (w 0xace3928b5a84ab 0x19aa15dc6391b71 0x15e2165c6310c1a 0x1b2217bc46908e6) (w 0x10c4007431d8c1e 0x15646a9432d97f6 0x10fe17280b8885f 0x126e09d81311071)))) (q (q (q (w 0xa8a254c4b911ed 0x2408144e185c6 0x150e0fd8c3089ef 0x2c746d28db71aa5) (w 0x13146a9457989aa 0x17142c5860f8976 0xb04270461b8b7e 0x13861b9866b0cd2)) (q (w 0x2cca32fc6d911f5 0x51c21746658292 0x10be28d861b163a 0x186e33082ff0cad) (w 0x36fa364c38f07f9 0x185a376c1f71702 0x45c3e246f98a4e 0x2ba447c4711821a))) (q (q (w 0x186e30d866a8e4b 0x2b12134c2690b9d 0x19361c7839b0c9a 0x7a458a82ff071d) (w 0x181c35847299572 0x1304635472b8a72 0x23b4538842e8e77 0x2e5c20a8d52885f)) (q (w 0x37e23b7c43d00a2 0x239c28d876f0d1e 0x1e5e37288fa8edf 0x1f1665286df11f9) (w 0x10dc6068d4b082a 0x20e667f849a8ffb 0x30343fe84c10f89 0x239c47b8df91596))))) (q (q (q (q (w 0x147447347c58d1e 0x1dbc47b47c58f8a 0x314a3b7c7c511da 0x12bc21f47c59526) (w 0x11543478422887f 0x239a242c4eb090a 0x15c447444a98952 0x14a463644a98952)) (q (w 0x12dc5cb8d52895f 0x354c25b88e68ae3 0x1ff647484870ab2 0x1ff447684a90f2d) (w 0x185455444a98e4a 0x54626681508ffb 0x228e20c80a10931 0x1b3a45ec31119b9))) (q (q (w 0x251e32788d38b46 0x5be286816f0a05 0x16fa4afca4d11f5 0xd1a53cc5c30952) (w 0xc444b74a938286 0x23ec36c872492df 0x1ff447b4a9d949a 0x2aa6526865e8ffb)) (q (w 0x29e2558c68b0cbd 0x23f45ad859302d6 0x1e5a0b5c51f1562 0x5ac4764797949a) (w 0x1a1447c416b8f2e 0x29e20b5c16b0f2f 0x2f543d24ab18b26 0x177e34e82470bbe)))) (q (q (q (w 0x171c2ef87fd117d 0x109c280843711e2 0x12a447788fd08ba 0x20e4347841d1552) (w 0x237c3cb876f11ce 0x147c086849b027a 0x1b8447e416b82d6 0x23dc476842f16b6)) (q (w 0x23ea0b5c51f02d6 0x1c940b586e50d16 0x10be2b28d5282d7 0x13da24dc6451415) (w 0x2aa447c44a98022 0xe3c0d344f78d0a 0x12fc2b88cb08bbf 0x1f6c2dd849f11ce))) (q (q (w 0x13dc47e851b0b26 0xf2c1e2814c893f 0xb8617080b88ae3 0x2934322c6e711f5) (w 0x156421747fd91f2 0x145c476849f085f 0x143c5cf816b1012 0x239c3cb84f711fa)) (q (w 0x29f43b5800082d7 0x1d9407084d70e0a 0x205441e87cb0f82 0x72c1bd83930d5e) (w 0x1704362850f0a4a 0x294426286350b76 0x1a2456c8c9b12fa 0x164c70582e31712)))))))) (q (q (q (q (q (q (q (w 0x25e457b89471a92 0x262c4bd898500de 0x1b9c37086eb1312 0x1a6449c8981112a) (w 0xb8e28b8afa8003 0xad61b982b51c21 0x31a21c9c5930a05 0x6660cc850908a6)) (q (w 0x62c1a4805d0389 0x108652f842080bb 0x23ac40b80e1107d 0x1d9607088e689ef) (w 0x1262209c0250825 0x1bd23b5c41f0136 0x2592087c10f022a 0x45670e89991c96))) (q (q (w 0x1e5e4e98b751259 0x11c201cc0390931 0x1e02238c0ed01f2 0x1eca41cc5590aca) (w 0x130423247b38a6a 0x12456b48ef882a 0x1f2c3ad86a90096 0x1bd2024c7c10f06)) (q (w 0x2242025c0df115e 0x22c412988a517be 0x15c45ad889c81bf 0x5c06f81570a2e) (w 0x21e206fc50f0026 0x27dc29e887d198a 0x45c4588219042e 0x15c645288a119c2)))) (q (q (q (w 0x228645886031bfd 0x1b1c3c9868f0ae2 0x1a74009800d002e 0x7dc2b984908ae3) (w 0xe2c283801b1aa2 0x22e406c810d06f6 0x147c5228337155a 0x88c3ad87050d16)) (q (w 0x355c43c87cb0f7e 0xc542f986050d5e 0x34dc43e8dff1142 0x1f4c1298693114a) (w 0xe9c3638a3b0ae2 0x22c4009800d002e 0x220434e83cb10a6 0x1f4a248c3c513c2))) (q (q (w 0x28ec3c9889d0a6e 0x37c44c85110a2a 0x3400984910a1e 0x37e36389e1002e) (w 0x12462ac8565118d 0x108229bcc931c0d 0x3244b944218d56 0x26615880988ae3)) (q (w 0x1992158cd1b1161 0x16342ad46658b2a 0x214e1e08a6c8ab7 0x380208ac1570229) (w 0x1aa45dd48818aca 0x1f1e10287c6915f 0x1cea526c35f1915 0x14cc18e473b8c16))))) (q (q (q (q (w 0x1462908050863b 0x2e92299c6a91c65 0x1a646d94a6d8d52 0x138615a84e09553) (w 0x38ea127c139049d 0xc5426e4ab98a26 0xc0e50a830289bb 0x1cca50ac6a719ad)) (q (w 0x1a6c6b3473388f6 0x44e06d8112958b 0x371a565c6a719bd 0x17dc0c64ad7823e) (w 0x32e2fb80ca831b 0xc020cec4050339 0x34ec222430194ca 0x29e30a80a6880b))) (q (q (w 0x2e2222c0ef1479 0x2fe06380bf05ae 0xb5e4e085f5136d 0xa1a56cc4cb17a5) (w 0x367a575c30d069a 0x34c201cc6310072 0x152c1064afb840a 0x13ea583c20515f6)) (q (w 0xc40f4b1b8aba 0x17ec46d4b45904e 0x2a245614b5d936e 0x2dd66338bd29513) (w 0x13ec1fe83c70b59 0x18e423681ff0c9a 0x232a1e3c66b0926 0x1f3227dc97f0bf2)))) (q (q (q (w 0x26825c0c40f18e2 0x12625c3c99f113e 0x1732051c0a30c72 0x195436b4b89854e) (w 0xd0a14fc29b053e 0x9aa32ac34b0652 0xe2c500426b978a 0x4c409d88108daf)) (q (w 0x12f426388469403 0x9401088ba897b 0x142c556826d0c3e 0x88c2e38315048e) (w 0x203c10884f4898f 0x2c62108c11f0d52 0xd22407c5951b0e 0x2ef413448bb8296))) (q (q (w 0x19f433c80cd0672 0x336035811f0422 0x374a020c041104d 0x30b43a742118b1e) (w 0xace29182b284d3 0x2c0c1a385e504c5 0x123407e458f8a02 0x38c26e40fd88b6)) (q (w 0x1bc43aa8a6519de 0xce42f2c7570f46 0x2c0e54689348cfb 0x142469382970b1d) (w 0x2c662b48cb28b1f 0x1f043ad8a7d13d1 0x17e41238aa90f96 0x1a3c4c449e98d32)))))) (q (q (q (q (q (w 0x2e760f287fa971f 0x1e7a5d2c1e109ad 0x39a5d6c2470d4e 0xd741ff40e7810e) (w 0x8cc1474bbb861a 0x289c31980de8467 0x1fea4a8c30d12a2 0x192412e4bc59572)) (q (w 0x16862d086d284bb 0x111a5eac12f1a71 0x2f5448b4bef8c06 0x11e023804897ab) (w 0x1265568deb1489 0x1ee25aecb8f16b9 0x18fa5c7c13b0262 0x174633386690ba2))) (q (q (w 0x24fe09d8529127d 0xf4201fc60b007d 0x125c31f43d184b2 0x1b943924bfb8586) (w 0x350453c472592be 0xf141b4495f828e 0x13aa55ec3fd157a 0x2d54396441f883e)) (q (w 0x305e0438c3496ab 0x30b6234864f1585 0x190a618c71d08dd 0x2a7447e4c3583ea) (w 0x23e468b864498af 0x28a4470464595da 0x191662b88f70c8a 0x315c47b8bdf11cd)))) (q (q (q (w 0x1c9447646458c8a 0x1ff657687fc8e4b 0x23b60a485a7177d 0x101a0b5c16b11d5) (w 0x279408c842b1592 0x8ca62bc58103b2 0x1a3c4744233810e 0x2bb447c86451bf2)) (q (w 0x354c2178b0e98bb 0x29e62968a790b2e 0x257c21785b51999 0x23f41e288f711d2) (w 0x23e416c88fb0db2 0x16d63fe88e115da 0x1b54327842f11d1 0x23f41e285b50b6e))) (q (q (w 0xb6447d88f70db2 0x2bb447c87fd11c2 0x23a42ff88f68b6b 0x18546514b0f8b6a) (w 0x354c36888e7082a 0x127c58785970b72 0x183c1e2864511d2 0x23dc36c88fd19c6)) (q (w 0x2bb447c82d911f6 0x183e3fe88e10b6a 0x23ac28a8119179d 0x22fc03988e9093e) (w 0x202442b87e50c1e 0x72c10281f5040e 0x317432288f10d32 0x2bb447c87fd11c2))))) (q (q (q (q (w 0x29e447345b58b6a 0x23f467185b511d2 0x23e416c88fb0db2 0x1c943fe88e115da) (w 0x1c94298895e8b6b 0x14942bc460f91d2 0x23aa2bcc7251a2e 0x237c2be85931956)) (q (w 0x2382322c7250b6a 0x5ac47447e58ffa 0x5ae57688f90a2a 0x3324418866f0ec9) (w 0x1c440e581ff085e 0x1dbc28d8ab1093e 0x23e4392869d09da 0x5ac2da88df15da))) (q (q (w 0x2c7c217449f91fa 0x3224473442f8e4a 0x1c92388c7250b2e 0x33469e45ff8bfe) (w 0x11f439384071af2 0x354c379823f09b2 0x22bc44584f309ea 0x17fc2be858d0c8a)) (q (w 0x33245e78ac9008e 0x1c4439288e311e6 0x127c475811f085e 0x1f2c38e875b0fca) (w 0x1f043c187c30f32 0x1a7447e816b0d5e 0x2bb447c85b511be 0x11c0e58e46808f)))) (q (q (q (w 0x11e47e842f0e4a 0x37e4066cca3126d 0x16346a98893082a 0x239c265852d1486) (w 0x10bc38880470be6 0x23f424f872510fa 0x23a457688f90fca 0x15e432f4047953a)) (q (w 0x183c47e8aed11f2 0x16bc3f283df14e2 0x11e02388090e4a 0x5ae2cd81eb0361) (w 0x23da0f5c473187d 0x11ec1964047808e 0x1d6c39a826a885f 0x13144cb42418482))) (q (q (w 0x9ae2e2863d132a 0x265c24fc597162d 0x266c4ca86d9133a 0x9ae13585670aca) (w 0x1b642bcc68b1335 0x15645428ca1133a 0x78c4b1898d04d6 0x2c1c4cb41e38a1e)) (q (w 0x1b942bc426b84d6 0x78c287826b131a 0x9ae1ad8b0883c7 0xffc60a865d1945) (w 0x25e22bcc3c5069e 0x165c64d41e383c6 0x156c4b18b111a62 0x26744cd898d0d16))))))) (q (q (q (q (q (q (w 0x265c37086e70dd6 0x78e28781e31246 0x265436c85971339 0x170c2b385591336) (w 0x143c26581470c86 0x145c4c686ab022a 0x265c0f1881712f2 0x156e327899483c7)) (q (w 0x25922dac26b008d 0x26c22ffc8991126 0x32e418a8d19075e 0x2424113837b0392) (w 0xc34002804707fa 0x24f44c988991a9e 0x183e2fa85c70d32 0x2e1416883af0e81))) (q (q (w 0x21fc484810b0a7a 0x233466a821f008e 0x287c01688170c1e 0x1c143cc8a7d0b96) (w 0x1f2c3e187c10eb6 0x18e44f086af0fd6 0x1b1c4c988990c4e 0x263c2fa85c70d32)) (q (w 0x19044b787f0805b 0x242408b810b08de 0x287c023881710fe 0x263c44c87eb19aa) (w 0x1f0453e87cb0e3a 0x1fc210fc8cd1552 0x9ac4b788171732 0x63408580470c82)))) (q (q (q (w 0x1fc20c6c71d1132 0x27c52786f505da 0x205c27b80e30d6a 0xc6418b832b0932) (w 0x260c66a8411143e 0x242443f8047115a 0x87c35f862b031a 0x1cd4382879914fa)) (q (w 0x2aa43e587c30f82 0x24f44c98899119a 0x2644016898f0bea 0x17042cd88650bfe) (w 0x1b9c49184c50b8a 0x78c4cb8d131336 0x1c143f0883e813f 0xff43e58817071e))) (q (q (w 0x194436689451776 0x1402386671212 0xb404f8d4f061a 0x21942ff89910bea) (w 0x13142e085c50b36 0x248c4cb81e31132 0x263c689899b0dce 0x27e2cb8d80805b)) (q (w 0x17040c6c4cb12c9 0xb404f89950b1a 0x308c2e1402d932e 0x15942ac89950b2e) (w 0x25e44cb802d031a 0x1b541df8be6805b 0x27e2cb864f0006 0x6366cf8d3f0e75))))) (q (q (q (q (w 0xe9c1e5853d10c9 0x19242fe8a6283c7 0xd3c59183fe843f 0x172e2c68cce84d7) (w 0x2aac02345ff8ab2 0xb434789788c1f 0xbf617e8944805b 0x1b9431ecd131335)) (q (w 0x2592016c02d131a 0x266c4bc85670c86 0x267436f86d9131a 0x11a016c997005a) (w 0x29943f086458d26 0x25e408b815f0e2e 0x132c3018b748cbb 0x1cc61781e28cbf))) (q (q (w 0x26520f1c3c51212 0x1b3431c8a430ab2 0x23346ba8d630c9e 0x45432f899103c6) (w 0x1fc44cb86ab0cba 0x22644f083ed040e 0xf144848979022e 0x7d443286d9133a)) (q (w 0x205c4c681ff107e 0x266c1ef86e514e6 0x197601681cb1a26 0x25e432e869309ed) (w 0x26340ff83df14e6 0xb4689899b0dca 0x1b542ac855a8cbb 0x26522adca431102)))) (q (q (q (w 0x16dc2cb84eb082a 0x45437ac55b0b1a 0x14b437a41158a1e 0x267406c897912ca) (w 0x263432e89970db2 0xb4689899b0dca 0x1c4634880468deb 0x1c5c4c78a650fc2)) (q (w 0x72c664815f0bea 0x45c34c81ff107e 0x26340fa88650dea 0xf7c3728a73102e) (w 0x1c96689899b005a 0x313a393c4cb1af9 0x263c37d85dd170a 0xebc1d9867b054e))) (q (q (w 0x2fd4137826d031a 0x27ac53e86f10a7a 0x91c0ad87150e32 0x105439388cd00e6) (w 0x156c2c68597132a 0x1c9428786ad12f2 0x264c08b86f512ca 0x265c36c899d0396)) (q (w 0x21941ef8a73102e 0x263410387f103ea 0xb4689899b0dca 0x9be34c85d70cba) (w 0x390407882971c11 0x23a153c34b139a 0x12a4223845d1a02 0x265420a8727054e)))))) (q (q (q (q (q (w 0x4542ad85b70b2e 0x1aac44c850f12f2 0x29cc40b820703fe 0x175c32e802d07be) (w 0x2674137890919c6 0x1b944c684cb0db2 0x456689899b132e 0x1f740868ae309ed)) (q (w 0x233403985f9179e 0x1c9a153c699102e 0x2654604848f0b72 0x18543a280030582) (w 0x454153830d1ac6 0xf7c53981cb1132 0x81c3f881ff132e 0x242467185d7005a))) (q (q (w 0x263436c899d04de 0x2594689899b0dca 0x264432f8964805b 0x26744c68997005a) (w 0x344c4cd86d90dca 0x1b9c31e402d9132 0xc92016c02d1246 0x45618a83830ec2)) (q (w 0x2622137c399008d 0x2fc2153c06f0dca 0x387c00a40f181e2 0x14545e743999c46) (w 0x177628d8de28ab7 0x107a31ec5a31721 0x1a145a8441f8aca 0x31d21b0ca0f06c2)))) (q (q (q (w 0x1a144c2465d80f6 0x341c0548c328cf7 0x10dc1a88c388153 0x1d4c3038c990e56) (w 0x16740f546078a72 0x1be61af86f88deb 0x385237dc0730e85 0x116454f8a4d05b6)) (q (w 0xffc200837309c2 0xd7c18682b10c2e 0x38b441e47198c22 0x1b6c4c4839f120e) (w 0xdec19489791476 0x1cae1e5898a8e4b 0x78a3a0c58110c5 0x24244c884f7022e))) (q (q (w 0x1d043f888cd10ca 0xc7c2c181f3078a 0x339441e41e383b6 0x76c0f1897910c6) (w 0xe6c1ce84810e56 0xdec27084cf0e4a 0x1c6430883ff0802 0x78e3b1852718b2)) (q (w 0x218c3f78e251195 0x160c4838cab0e2a 0xeec1df83bd12f2 0x2eb4483439d874e) (w 0x1cb44bf8641077b 0x1a0c0f986d112fa 0x262436d898b1196 0xc441ce83fb0722))))) (q (q (q (q (w 0x78c17482ff17ce 0x1d8c2938c590e32 0x25fa0f1cc59112a 0x91c33e4391848e) (w 0x1b6c0378988873b 0x27b455c43bf92f2 0xc4412387ef0672 0x47c12e83fd12fe)) (q (w 0x2743f743fb8d52 0x60456380d90346 0x27c438d815f107a 0x1d640ec85811376) (w 0x27841e58d0310c6 0x225430883fb074e 0x47c18a87191196 0x133c6b843fb8d52))) (q (q (w 0x2b1c41e87ef071e 0x1d64532871b0dae 0x25fc12383390eaa 0x26241fd83ef04ba) (w 0x1aa41df898b0d02 0x232c4838315023e 0x1c64308889512f2 0x16ca1fdc1e306a2)) (q (w 0x1a141fd4481896a 0xfee1b08ae90cf6 0xaac1da836f0df5 0x1794263826d0c3a) (w 0x17dc6b4886d0a16 0x91c18a869f0446 0x241c1ef897d06df 0xef617483bc876b)))) (q (q (q (w 0x91c35387071c49 0x24343fa8869062a 0x326a1dec311077a 0x19041de866b0982) (w 0x1b4c368859d0b4e 0x18445cf86830d0a 0x17943bb43bd8a4e 0xe9c4be8907062a)) (q (w 0x1a0c3428351077a 0x25f46b4890689c3 0xed44c584e10c4e 0x78c1a886830d0a) (w 0xd44204868512fe 0x1a14465871903c6 0x2ba41b0871907f6 0xfbc32641e38cf6))) (q (q (w 0x78e0f18aa4876b 0x91c2f28bf510c5 0x25fc4bc8b950d4e 0xc540f986851196) (w 0x25fc204897887df 0xdbc72b43fb8d0a 0x24741fd83df07de 0x144c3088ccb0a1e)) (q (w 0x1026341897c87df 0x1a1448344e18d0a 0x1c6448e84e107de 0x78c2878aa50c22) (w 0x1cb20f1c67b15d2 0x78c58644e196da 0x124c30d41e386c2 0x317c02c893489ef))))))))) (q (q (q (q (q (q (q (q (w 0x262a02cc4cb151a 0x3f4646805903e6 0x184426585c50d06 0x142c2c9898a8a17) (w 0x258c55b897b191a 0x142e33d81e30d0a 0xd4462c8b6f12f5 0x181c27b8d448b07)) (q (w 0x152c26586110d2e 0x159448344f7991a 0xc74561461d8b8a 0x1940ea89070ade) (w 0x2b4c33484630fce 0x316c25584a510b2 0x13dc19d861d1a8a 0x32345b785c50a96))) (q (q (w 0xf7c485852f0996 0x184428586c7063e 0x78c1b08b0d0b06 0x2b0a18ecae90cf6) (w 0x184464d84ab0d06 0x14e426585c50a96 0x1aac3428a4b191a 0x77413486d68677)) (q (w 0xc443f7883d01c2 0x2b7449a866b00ca 0x15942b6848d0926 0x184408f833b1622) (w 0x14e426585c5062a 0x13de0ea815a8677 0x10ba19dc33b1545 0x1a1407e861b0926)))) (q (q (q (w 0xcec34b86830c0e 0x132c64685c50a96 0x3f630886c70a72 0x3f419dc68512f5) (w 0x19ec0f18b0d063a 0x2a94285836115d2 0x78e111827281fb 0x2b9a18ec2db04c9)) (q (w 0x3841c5850b876e 0x7fc0fa883d10c6 0x14be4bd89071316 0x3f429783bf1315) (w 0x197c12e897a877f 0x184444a897f1316 0x25ec55c87ee84bb 0x1b5c41e81ff03f6))) (q (q (w 0x14be18a87150e8e 0x91c12e86c7077d 0x1aa429789eb0672 0x26244bc8315023e) (w 0x241c07e8aa50d02 0x189c1de898a84bb 0xf7c1f78d6906de 0x149c3b183eb12fa)) (q (w 0x219a1dec4ed07f6 0x2fd464383bf972a 0xdbc2f286271316 0xc5430883df1ad2) (w 0x2fd21b7c6a7048e 0x210c43486d71446 0xdbc4cf81ff03ea 0xef41fd82470d4e))))) (q (q (q (q (w 0x149c3b183f509da 0x9744838989062a 0x1a0c07e8aa50d02 0x221c431425d9196) (w 0x21d21b7c10d0232 0x15fc2c081e91786 0x9cc4f9883d0afa 0x1c54532878319de)) (q (w 0x88c0e5815f0e2e 0xf145148dce877b 0x27cc4c1837b154e 0x1c5c38a8a650f06) (w 0x218c3f78581158e 0x38441e81e903f6 0x25e44bd836f077a 0x149c4c488cb12fa))) (q (q (w 0xd4448e8b6f0a1e 0x2a94340861104ba 0x976342868301fa 0x299c3a986db12f5) (w 0x2a6c31f435186be 0xdbe26084590cb6 0x2403e823d1499 0xd443408988877b)) (q (w 0x2a9412e835f14ce 0xd7c533898a86a3 0x33f40de820a87df 0x1d141e28bc3071e) (w 0x1d4c045807d04ca 0x317c247845e837b 0xaf4608863f077a 0x19a416f81bd149a)))) (q (q (q (w 0xac4186836f19e2 0x1a0c30b86f90c22 0x82a0dec35f03e6 0xfe42a2838f0b42) (w 0xdbe26789e1047a 0x1b420385550b65 0x30ac2a081130f1e 0x241c3f78581169a)) (q (w 0x218c4c0897b12fe 0x15244bc83a715a6 0xfe413283cb002a 0x86c1b782b90e8a) (w 0x194454f8a4d047e 0x12cc26784c108b2 0xc0de866b0cc6 0x26241f7868303e6))) (q (q (w 0x185c28783510d02 0xc3453382b10df2 0x184412e875306be 0x3f40e58361154a) (w 0x1b61b08b0d063e 0x2ba207ec06f1049 0x6f633d806d80da 0x7ce18a86a70739)) (q (w 0x274c12eca9513f9 0x2e7c61942b1837a 0x26142c986f51102 0x145c4cb89a706a3) (w 0xcb21afc50f0a2a 0x164c35086f51102 0x295a1b7c8b1134e 0xdba1cec59d151e)))))) (q (q (q (q (q (w 0xef654a8985181e 0xfbe2e184cd0fed 0xee40e581dd0afa 0xe2c3a388b70e92) (w 0xc5434e80e10fc2 0x15a472243fb823e 0x14b41fd884903fe 0x265c60789a7130a)) (q (w 0x2a544ea835f077a 0x274c4b889bd0562 0x88c0a942b1837a 0x2a5460741538d3a) (w 0x1a821afc1bd13a6 0xef60378997086e 0xfee2c98c0d1309 0x11660ff85690b7d))) (q (q (w 0x325c0e581dd07dd 0x21243f0874f0e36 0x21221f7c52d08b2 0x72c0ff87490716) (w 0x159427585c501b2 0xfbc68384bf082a 0x47c28a89850a5a 0xef44ea83fb132e)) (q (w 0x6f44e9835f134e 0x274c12e82b112e2 0x1674283425d837a 0x12fc37a8c328563) (w 0x10c44fe89a70f8e 0xef64d387a9086e 0x333a1f7c06f13f9 0x341c05483fb8ab2)))) (q (q (q (w 0x265c4c283ef1bb6 0x269c29d8205077a 0xfbe29d83fa877b 0x1bc1fdc6d913a9) (w 0x275c1f7858b132e 0x261429d85590b96 0x376c05443ef9042 0x159c1fd40a9934e)) (q (w 0x14be102853b08a2 0x1174275807b0751 0x30cc25f8565082a 0x261405489d70a5e) (w 0x81429d83bd07de 0x974410835f134e 0x9764b881bd13a6 0x3ec1dec5651479))) (q (q (w 0x2d3c02343ef8a76 0x328212ec25d0a5f 0x16bc0548a850ab2 0x10d422d40a993fa) (w 0xa8c06f8378886b 0xd7e1af89a68a83 0x14d44a683a91a55 0x71c25681c48753)) (q (w 0x1abc3478b48838b 0x15261a58046838f 0x359443781f50151 0x1c744c2852d0a2a) (w 0x2a22b7c0470f96 0xb642b7884903fe 0x15be4c2852d1226 0x160e031805708b9))))) (q (q (q (q (w 0x26145a7856f038d 0x99c4e9869b0a2a 0x50c5b489fc838f 0x10dc30c84648adf) (w 0x159420f8d010062 0x179620e8521097e 0x30cc5cb836f13f9 0x99c4e985af0bca)) (q (w 0x300c2b787bd0d1e 0x148416c89d30cde 0x52c0a187bc86df 0x265c1b789848adf) (w 0x250a0e3c913038e 0xdbe16c89d515f2 0xd12303c3c513f9 0x185e16c8607069a))) (q (q (w 0x15a40d38c51071d 0x191230cc34d03fe 0x1864424861d99b6 0x3546bd868f12c2) (w 0x26141a688b101a2 0xb641b789970c0e 0xd0a30cc8d70c2e 0xd3430c87bd04ae)) (q (w 0x181e46b82d90c0e 0x21bc0a2813f0f79 0x181e46b86170c0e 0xb644c2852d0151) (w 0x18241e840a983ea 0x258466d43d1869a 0x14b458c868f1092 0x265c5a78985008e)))) (q (q (q (w 0x2a443783d106de 0x71c46b8607010e 0x1ef2054c91313a6 0x26141d48911025e) (w 0x71e102834f1afe 0xd7c0e380a91041 0x6f44b8825d1226 0x305c073863e8153)) (q (w 0xc3430a8c870466 0x39e26582d9069a 0x209a0e3c5931811 0x262a119c8250db2) (w 0xdbe5ec825d8db2 0xc420f8dcf09c2 0x3c61d8d890c06 0x132c2c8858b0a02))) (q (q (w 0x71c194852101ce 0xb640068ded1a4e 0x181e249863e8753 0x321c333860316a9) (w 0x30ea30bc4cb07e6 0x19a230cc603086e 0x1936265866f0cae 0x164441587db0af5)) (q (w 0x2a1c23484730cfb 0x164425846978cae 0xdbc34a44b18862 0x3c2c585bb0ab2) (w 0x1a5c33386390962 0xca41e283c10166 0x2cac6e7820707da 0x346f68d350012))))))) (q (q (q (q (q (q (w 0x39c265861905b2 0x1a5c333436f8a42 0xca41e083e50582 0x1cb21f2c4cb05b2) (w 0x185c1ff46f585fe 0x181c1d48cac8c2f 0x185a1d4c2d90582 0x185e6f683e50dea)) (q (w 0x185c1d4869109c1 0x346f682d91b9e 0x39c265861915f2 0x182c1b743a98a42) (w 0xf041f28be70c9a 0x37b457c83a90776 0x132c2908619001a 0x3c249866686df))) (q (q (w 0x27fc72c85c50cae 0xcfc1e083e907d6 0xcfe26585210c32 0x12c400785590d29) (w 0x124c67d82070166 0x34d400482d90c0e 0x262a059c34b0a42 0xde415143a99676)) (q (w 0xfc400781950c72 0x20ac2e2858b03fe 0x2c32c80b3195a 0xdbc19f8d35001a) (w 0x2ce26585210c16 0x1a5c32b81ff1639 0xb6432680b30cce 0x2ce26585210c32)))) (q (q (q (w 0x2c742e2856d001d 0xea21f2c1ff1642 0x15641d443e99102 0xb642db83e9001e) (w 0x31143d0873687d3 0x270c46e89b907e3 0xfc44db44b191a2 0x1b6446d89c107e3)) (q (w 0xd24313823f0962 0x140406c80370932 0xea4680841f084e 0x138646884190a42) (w 0x1404258823f0691 0x138465644b1884e 0x132c29086190e76 0x26e40708c4489c3))) (q (q (w 0x16de413884f11ba 0x32b42c584e1001d 0xff402380e707d2 0x132c29083e516da) (w 0xcfc1a582d90166 0x10c433e40b386de 0xea219fc46908e6 0x17142c5800f0aca)) (q (w 0xdbc05983f50b86 0x132c29083e5067e 0x33dc02340b385b2 0x2ce57c80b286df) (w 0xf9634d86991321 0xf21f4c3090575 0x117c223865f0db2 0x3401984690996))))) (q (q (q (q (w 0x25f2270c4190012 0x13846cf88cb0bf6 0x88c6e846178be6 0x232c4be87cb0716) (w 0x1a6c28a86af107a 0x367a30cc31f06de 0x25e430c860b09c2 0x180c1da44e18c2e)) (q (w 0x1fac06c897f035a 0x232c4be8223055e 0x7fc26585c50a1e 0x16b40c58be6855f) (w 0xed432f83c70352 0x189c15785f311a2 0x28460c88a30072 0xd3427081ff0ada))) (q (q (w 0x11b4234800d0996 0xb6405989890832 0xf446c54039863e 0x11a40048615010e) (w 0x37b427040a18832 0x132c050800d0072 0xe616c80b31312 0x21449a8bef1b11)) (q (w 0x106423480090a76 0x218c23787ee8143 0x25e20d4cafd1196 0x2b8c12e43c78a2a) (w 0x11c43f81f515ca 0xb644c488150072 0xe605980a1001a 0x34042d68893088d)))) (q (q (q (w 0x14b44408565186a 0x132c234846d0072 0xe60598009001a 0xf146718cc1001d) (w 0xc4301893487a3 0x156468084eb088e 0x14b400484cb001e 0x10cc69044e1883a)) (q (w 0xfb41fa8c828867 0x193636c88728c2f 0x19cc3e181190b6e 0x26722dbc5150d5e) (w 0x8ca339c99b0db2 0x40402386730b6e 0x18fc15e804301b2 0x17cc229862717f6))) (q (q (w 0x185c33486671686 0x170c0fa820715ca 0x132c62f84a715f6 0x2c641e884210012) (w 0x138421980e705b2 0x28c2021c52d083a 0x1f7a080c8250db2 0x4642ec816319e6)) (q (w 0x10cc32688748867 0x145435787cb0e3a 0xf7c572810100ca 0xc421085af0662) (w 0x21472982d9005a 0x30ec040845d0be6 0x2c6420e84e10086 0x10e1e884cb0a5a)))))) (q (q (q (q (q (w 0x2062e1854b0b89 0xb644c483d104b9 0x6f405980390086 0xb641d440398152) (w 0x2ce3058c868087 0xf146718cc11935 0x359402341018086 0x2ca442f871d07a3)) (q (w 0x2aa410381510f96 0x1f3c0ab8515011e 0x207c102826a8843 0x1c9c22e87810842) (w 0x35cc32f840d081e 0x330423d80150032 0x9ae26583c519c6 0x351c210c6d9174d))) (q (q (w 0x14b417a826b05b2 0x14542ec8bec8867 0x138636c884e88a7 0x13822dbc87f008d) (w 0x1abc3e5871d08a6 0x2132229c69b0a2a 0x114c349887307a2 0x19435787cb0e3a)) (q (w 0xb6422d845d0be6 0x1a6c17a852d0996 0x316c25284e30a2a 0x14b426586430b86) (w 0x57c42a87dc87a3 0x145435787cb0e3a 0x11bc41744538d36 0x38441487df0232)))) (q (q (q (w 0x1c742298693008e 0x17cc30a86af0f96 0x12960e585150d36 0x15e02b80550681) (w 0x1a3c561864b11a1 0x1a4c02380e108a6 0x72c27084cb05b2 0xbd40fa8207094a)) (q (w 0x138c52144538b5e 0x9e42558ca30bb3 0x1294229830d1aea 0xbd413584cb0b5e) (w 0x81c0fa84330a5a 0x336c20d82d688a7 0x35d413c80471946 0x132c18686150d26))) (q (q (w 0x106e17a884d0a5a 0x1a4c5ae8cdb008d 0x114c502884d0836 0xb642d783df07a2) (w 0x10cc29682f504d6 0x1b6441243d18202 0x114e16c82050837 0xd3c6bf84711a55)) (q (w 0x1b6441288b917aa 0xb64198804108a6 0x106c5a240418a5a 0x104186861503e2) (w 0x9ac16c843307a2 0x106080852d05ea 0xaf432b825915d5 0x35d46b1863f052e))))) (q (q (q (q (w 0x7c616c830d0c2a 0x97e12f8c6f1669 0x13e407084e11099 0x35c08682330a2a) (w 0x23c023893509d2 0x109c21d869308ee 0xbd431f82990bde 0x153c2be80810396)) (q (w 0xb64561825f1486 0x2c4c239868f03e2 0x132c2968b070ab2 0x176c5068be683e3) (w 0x7c464383f307ea 0x20458382f504d6 0x153c61a84cb0a5a 0x18fa0f8c5591486))) (q (q (w 0x7c432b861b052e 0x9ac26582d91586 0x1a3c239852d05ea 0x7c4252823283e3) (w 0x15640408c351626 0x16bc1358041160e 0xbd429684cb05b2 0xe4054802d0202)) (q (w 0x1f5c207845a8083 0xcb2080c14b0286 0x14840a18af11cb2 0x388c4ff801483e3) (w 0x1eea12fc5210296 0x1ee42c9826b8db2 0x148416c81f1178e 0x162c656425f84be)))) (q (q (q (w 0x19bc23d8de507a3 0x10412f889507e7 0x40a020c0390152 0x159420a84eb0d26) (w 0x5c402889505ea 0x1b64258425f8a42 0xd2463786670c4e 0x24d42c7861707d6)) (q (w 0x364068804715e2 0x1a4c347846b011e 0x300c2c98b1309d6 0x22042b28ddb082a) (w 0x175c12f85210996 0x106e2908c0287eb 0xf045f386390d75 0xeee23483bb0652))) (q (q (w 0x175c46883f111b5 0x1a5427580d907ea 0x199c22486270926 0x3204637873b13ea) (w 0x8fc578842705b2 0xd3c5d580470692 0x14845ad83bb068a 0x106c23581430996)) (q (w 0xd141a6825f0bae 0x11ac0a18b5b0776 0x148426585d70836 0x40469343c184be) (w 0x132c1a6861507d2 0x1b644e141018a42 0x180c4e08b5b07e3 0x27021fac52105b2)))))))) (q (q (q (q (q (q (w 0xfa40e382d907e2 0x1484516825f07ea 0x52c0a1846a838f 0x71e12f83c1038e) (w 0x10a12fc52d0779 0x97c4bf83bd8cbe 0x14b41d443c181a2 0xfc616c865f16ce)) (q (w 0xfc44bf852d1809 0xf04235806100aa 0x39040a743c18996 0x8140688d610b5a) (w 0x15946ed825f186a 0x11a429682f51102 0x11bc3f843f188da 0xf1c0d48865119a))) (q (q (w 0xfd61888b5e8353 0x1c6c3e484fb0d5d 0xf1c34c85d70352 0x6a41a68a9e8353) (w 0x16c02a881507ea 0x132c09c814500be 0x14021441b821a 0x112630c89788867)) (q (w 0x21fc39d804711a2 0x6a41038311034a 0x6962eb82d91312 0x32142dc8c1104b9) (w 0xb2c2198d6307d2 0x20540d2830d0c2a 0x4bc09f80d501a2 0x175c20d846b088e)))) (q (q (q (w 0x43423484cb0782 0x225416c83f11312 0x2d8432b41a587e2 0x2a2c4298d7507d2) (w 0x11a41a6830d0c2a 0x189c5fd82ae8783 0xff41c786510cce 0x11240ff856d1bda)) (q (w 0x132c1e28ae3008e 0x1cec44a82d91312 0x1e7a157c73b11a2 0xd24466898f047e) (w 0x8d43208afd1b3e 0xc441848c150352 0xf944bf82af05d2 0x10c5718047078a))) (q (q (w 0x224c0d288950782 0x15e2021c8950086 0x8342d6848d1126 0x2054102853b15f6) (w 0x11b423484cb0086 0xc246e44043912a 0xd3c4a683ff08d6 0x6a60fa83c30a76)) (q (w 0x9721dec8950779 0x97616c8989055e 0x367c468805d0891 0xc441848be7046a) (w 0x6a440a83bd04ba 0xf0c0fa887f008e 0x262444a83c10086 0x10e0d2846905b2))))) (q (q (q (q (w 0xd2413182df1599 0x12a400b83c11126 0x16b41e28ae30206 0x376c12f8c35040a) (w 0x14b417a88810aca 0x11b40e381a50086 0x6f401c804108d2 0x22a45e740398152)) (q (w 0x10640988c9114e 0xc3416589690c39 0x392c41d81190082 0x8140ff82071026) (w 0x106262869b0396 0xc4455e80e31b05 0x10ac27987ed080e 0x1e0c2378c7b13e6))) (q (q (w 0x2aa43e587c10e3a 0x1408c88c9114e 0x11c2be85ad1026 0x21fc2e0850f0a62) (w 0x22444b58041028e 0x11a44b2869b12da 0x1594262846d08fa 0x28a44bb400590c2)) (q (w 0x1416c89750db2 0x17042cd8bcc800b 0xb644ba800503ea 0x2a401c8565098a) (w 0xf145e64005837a 0x338c66088468083 0xb644ba8041179a 0x1601c80a9000a)))) (q (q (q (w 0x2c740a385dd108d 0x338c5e640418a36 0x10e16c8975108e 0x33b43ed84051799) (w 0xe640218591087a 0x81428d82d912ea 0x164c5e640418082 0x10426285650b76)) (q (w 0x25d405480050a36 0xe44b182d90072 0xe63728974800b 0xbfc5f3838f166d) (w 0x1b644d5404183d2 0x69600286df0087 0xfe471b8c671901 0x6a46688b528353))) (q (q (w 0x26b41e28e411662 0x2f620e3c34b113a 0x2a40d281c70dca 0x11c3468047000a) (w 0x71e28b8814834b 0x263211ac68b12f5 0x11fc23c425d80de 0xc7c1b78daa855f)) (q (w 0x1fac3a88d5e8597 0xd2e61e881485bf 0x8ae19280db0455 0xa821dec6dd1315) (w 0x24b2150c22314ca 0x1a1c02343c18152 0x66e0cd81a287e3 0x18fa0d1c4cb1605)))))) (q (q (q (q (w 0x1ba456e44058582 0x17b425184628837 0xa433b443388c2 0xc941c08d430252) (w 0x2abc19c8b630646 0xcc4058875b0e0a 0x2482014c6a9062a 0x29b431041298d0a)) (q (w 0x2c43ad87050482 0xc9611183150662 0xc9209bc1370b49 0x2cfc5ac43258d52) (w 0x10f610d8aac8703 0x3122224cc0104e9 0x17c2194453823e 0x194c469443380aa))) (q (q (w 0x11de0fa880e88e3 0x11e636e86db1249 0x1a0456e86dd0891 0x11260de86851242) (w 0x128e0708dd90dad 0xe2c252c1cd0e91 0xc7c1b7883d10c6 0x140c6b6885c86df)) (q (w 0x5060a085068963 0x11a274c41d1b4d 0x1b446b4397872e 0x1a2c37288da89f3) (w 0x13ee46584f911b2 0x11162b9851d0889 0x147c5cf8b4119fd 0x1474659856e8af3)))) (q (q (q (w 0x2f9c5da456f977e 0x17142cb88388b1f 0x1a7453d45a58b86 0x1e042c685be8bbb) (w 0x51c2d284bb1072 0x2374102853b1196 0x13ec46788d71192 0x232c29685a48c2f)) (q (w 0xcfc41c45a58996 0x11a30cc593195a 0x177415e861d967a 0xf9c1f586671aae) (w 0x17cc1d389e107da 0x132c04f8cc10c9e 0x234204fc5150396 0x97c06c8ac50d1e))) (q (w 0x20e4521858d0f02 0x1a2c30c88cd013e 0xf4c0ff882f1196 0x230430b88070b4a) (w 0x235c464865f000a 0x21e446e84fb119e 0x27e27c88d907be 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,116556353560641),(1,9408924972659309617328),(2,123708011634809),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(20,8782545832198088765692615363829798),(22,14362288214),(23,515044718053547161499015979150),(26,7969880750134456926341),(28,138551887863905),(29,515042602433362833698198765704),(30,17047003262),(31,328070919960109289829040995808194529009800),(32,596753596976872535763031662740),(33,1135030259923492960),(35,1474612),(36,6247244621162348395399592877989894),(37,65968618583419216146528560072083316754),(39,886396201694690895436865437737),(40,8892371098751414640836),(43,855785096552194183),(44,40047699461569066235614544853124833440),(46,4178646852091206847815849136537744),(54,16712081601),(55,2072663),(58,19948751844240868136501252),(64,1013430327178821792),(76,1207024624592855044),(79,106114147401768),(80,72846082630497610763542661),(81,72845898136035275568423069),(83,32705068995993881876390953231106127709510927425606),(84,1966273),(87,315820256148460409418912161102249963167880),(88,1491011),(89,8892393618949245837488),(90,140195182403647),(95,515045321926098099812703469702),(100,1008916275814670423),(101,1072164276793168497290850508841),(102,328070753989183694726931544290161109573828),(105,8302034751047790502041),(111,1148524020670759033),(115,596755108982805384875237253253),(117,65289927187903518518485139),(120,9298118379386046562428),(121,86321931657268),(123,99516071190662),(126,83571205922840),(128,40047557447557594054501756750290763908),(130,954848893111279751),(131,954862087519273109),(133,13208364209366676987945),(135,14647012049144898576388),(137,26599578003701240913141779),(138,160950945486684027767822196756),(142,103366958029716727928135687),(145,14647106643980540108804),(148,16711680064),(150,292184982837694851586086641686),(155,7969961827575153287321),(160,999917878961758355),(163,8892344072205713907872),(168,9408852906268775669905),(169,589389831148933593887071727187271079895062),(178,217895582757038166813528195080),(181,77077322994646862515134621),(183,999917328065110169),(186,60755311558114304230326407),(196,959367336615452819),(198,732933349487109038338541428774),(200,13135149190224514719780),(203,1607818055877165076),(204,8597218685024631701641),(205,4482878044082744748514611005898892),(206,262466260464953687277568049156),(209,596757224935098662196595654792),(210,106115153993780),(212,42374030904260959578774035894094807174),(213,1013427027301343385),(216,68010268667072701447536797),(220,129660762420795607546511374),(222,2040001),(223,302093036513242585241462652948),(225,122607224676495),(226,7637807818416556556438),(227,954846692007223385),(228,93696104730988573517668377),(232,26296534901074886576562205),(237,711654512695975969),(241,93091900251237576014536729),(243,240186966387719751873025220630),(245,1148549861811667163),(248,68010010372119423368839315),(249,31133566345106709893292054),(262,8892344074403931488409),(263,548888),(264,8302021240249243664543),(265,1697890048424689700),(266,139102985756733),(270,11363757328498919055401),(271,77077913371533558110601384),(274,89464348029139843910148101),(276,126034501659974902866935813),(277,51177306242105847302383458256748224518),(281,1144052854018744344),(282,16980377696),(283,490930293943975942),(284,1026918033095172228),(285,1026919682362613892),(286,1026919682631049348),(288,1072091741169988442425332670500),(289,2150190453584585897409895756611588),(292,108203325431501441642864647),(295,65289927228437014676447367),(297,10939588632),(298,11437373174605322559519),(302,139103255052384),(303,1013427027905683604),(304,819750800968704134),(305,1035923583082487942),(306,1035927981531652230),(308,11400231966485950660616),(309,9371603588666186768505),(311,139101174472756),(313,11363757328497979400217),(314,17047691390),(316,1085494517682479280),(320,67707889638215354966122592),(328,8892371098750474723463),(329,77077913344504814795743385),(330,1144052856703139961),(334,1335348),(335,631421964071223004234954236066),(336,8458309563629885174702225714749481),(337,102266259734690),(339,116556353511511),(340,9408708775685859303577),(342,13134550210374361653293),(343,4021700985581706846214),(344,1148538315999994006),(345,9408961001457536655543),(346,105016045478050),(349,8892375591354986004653),(355,108203214755541699464142895),(357,4300257099864993048043846396747798),(361,869295345141801113),(363,9298194966416557285481),(364,139103321989303),(366,113260906135695),(367,7221340040619295027379513074155529),(368,927846537203146886),(369,2454463747326773728626568616730649),(371,71633319388158909175210025),(374,14610298719827592028177),(375,89464348029149190027550728),(376,1387177408666705956),(378,8892344070555641061533),(379,1135030266232430748),(380,837766848812695697),(381,65289669010057028514816145),(382,299617156656059776273589116966),(384,1032473428561901739074327486470),(385,77078356169914583492591640),(387,58337607600940520094040209),(393,84628054238694337497210885),(398,1035932929870848134),(402,8782545833105299738314094001070109),(404,869299743725289634),(406,8043748802220925706402),(409,1396149973036613654),(410,9408979020801700765858),(413,16711942240),(415,9298172441277165543580),(421,136903426236440),(424,77077876473539614322909385),(431,16107962561),(432,16711688345),(439,4300262072179287357379657932677142),(440,136354877857879),(443,9408852908468268695711),(448,8560329700476370624647),(454,596755108134178589692453453983),(455,869298643609600157),(456,1035944466219081767),(457,1148541614534877382),(459,106115556941876),(460,1013428677844238471),(462,5172559208745083154613084496306308),(464,6247232244784786599469680049668102),(465,8117526769666905841817),(468,139654889898105),(469,8302025742199268319385),(472,15089733919008555704326),(474,41875570502413332156125882330327040157),(476,1022570210552941657016003649558),(477,5152328795947369237694983225925794),(478,139652204830785),(479,9408848402118855098398),(480,1966144),(483,963886876610732057),(487,8486529200182671515712),(488,8892344074405139898569),(491,140203907211423),(492,864796144030818462),(493,1144019871287582878),(494,1144019320927789214),(496,8560262142083443753095),(498,126458199482487),(500,8892375591354986143917),(503,8301994212603360354457),(504,794676),(505,72846082635005608639144099),(506,72846082603469412171366536),(509,138554572267641),(513,80273342496835),(514,1135037413527748797),(515,262474421489161483201370275844),(516,16711843940),(517,8264965587876461969504),(518,887298196832829572),(519,896305396087570564),(521,178125984538633),(525,138555176001601),(527,8302007727800557142149),(528,9371927887426607882361),(529,1026932878649892996),(530,5152358504997523792227912499404993),(533,103367511432038939214684179),(534,1468220762757849094),(535,8043748803320638677191),(537,574474001738252496559116836999),(538,70125667467950870096281735),(542,1387199398966386741),(543,131402243891334),(544,2924855),(545,1035941177416278150),(546,7933059331129169125523),(547,1035945575865442438),(548,2040039),(552,1013430876934627488),(553,963857185367072791),(556,8302034751048126046365),(563,15053020595190753755202),(565,923326993851793540),(567,84628054184645643940839441),(568,140203236450511),(570,299612623073582792313586130969),(571,8302007728900069138591),(572,123158188253309),(573,119860593524899),(576,871539107576435633693263134737),(577,130567973429475023482552332),(578,66498890031626076663390340),(580,299617156656059776273588994070),(584,9150598491986426708088),(589,3992006273587599942546798654649728043707744300),(591,9408924968811622949024),(593,309511608144956658305802092552),(594,1785000614550746757140843417747476),(596,810733705035423879),(599,999917328266616985),(600,9408875427566454497480),(606,1013429776953180305),(609,7969916788280344584325),(611,314468205850280745918492221481),(618,1139534415481471191),(619,2454463747326441646688199405412374),(622,886454532439467932373360123908),(624,1144000075648671772),(628,4706088545755149238312969694134405),(633,12617996333166656798742),(635,84625951183758698876117000),(636,136902151045160),(645,314463066328920223972717699092),(663,1966132),(665,36573806464465124410597401),(667,12886237286),(670,93695551328666361425813529),(671,1121528811856789657),(672,631407757643099838675059687545),(673,8892199941622528712849),(674,1085487370991116421),(676,106115288719412),(685,299617156656055256179273809928),(695,594278322357506927334341927069),(696,1117015866312695895),(699,1139543210634739869),(700,77076954059761537080565893),(705,7969930299079092658311),(711,631422264937465713053616300189),(720,140202430939295),(724,9408956492908697215096),(725,1008928926440464542),(730,77077913200359937154424884),(731,8892199938872273272884),(741,77077323026178108227592345),(744,623994626362050479928582209708),(748,8892344075504248758469),(749,869298094726373530),(750,299612924825246679430783508500),(751,544751954376560335575319789716),(752,108202919607636518030991401),(753,1076488417469587590),(754,41210936212205936385465825583246409861),(755,1076477972511776935),(756,1148545463832207567),(760,9408924972109151125670),(767,77077323021672859131453593),(768,132506789404792),(771,1135037413527888044),(775,869298643609600052),(781,628946386445513125418786996417),(782,846777896021688341),(783,93393320049403090404974596),(785,1139540463197888669),(786,8707894637619850805385),(790,138551351042169),(791,15975272215088604815391),(797,1135039063399366828),(798,9408956492909435781240),(799,1135037413527748780),(801,8892344074404737130656),(802,1744948),(803,1648386740299874350),(810,7121267470701042122914),(811,1144045712428351662),(814,65289410679057909711839367),(815,77077913371531360362569890),(818,1013428127954034847),(822,9408852908468806017232),(823,123709488226505),(824,112163407962244),(827,1823994134176776196),(829,2040048),(831,122060287959175),(848,1148541614467653830),(858,89464348038143194538647559),(868,58337681351883070110957725),(875,11363757328498918924313),(881,139652204601409),(886,77076142272404161106780313),(887,1751936540138848260),(888,3481897),(889,1769950938648330244),(891,1148539963186798743),(894,1842008532686258180),(895,3514711),(896,36572293687334791498874900),(897,3514653),(898,3547445),(900,1008926177124515936),(903,3481873),(904,1876020),(909,3514649),(910,3547417),(911,16980574328),(912,3547421),(913,3514655),(916,8892199939422029078685),(920,2109588490735310581555671108599816),(921,68010121102126211715899494),(922,3547433),(923,13208413748962578186278),(924,122407650373614628820762655),(925,1085493418036633776),(926,13208413752811003355174),(927,1819512527466643500),(929,32038895664264827462058000),(932,217895582830901704302031716372),(933,160950945671151468505186172948),(941,3547447),(942,972895730502197383),(947,3187015),(949,71334740884036637108084869),(950,16980115520),(952,1116962534630105175),(954,7932955736791659626649),(955,11437445230550093045801),(956,1148538315798208669),(957,7969822190145161552008),(958,9408879932815282184393),(959,80273342496875),(960,981897982156013608),(961,3383639),(962,9150634525732254580777),(963,8117414155484147056661),(966,1026900988382969956),(968,125731864331660682236395552),(969,109960961769604),(971,138555110064320),(972,3416421),(973,3481957),(977,3481959),(980,1139534415212847257),(984,116558031536260),(985,7859218300090709098629),(986,864771401797632064),(987,15237560108916392214578),(988,1134987379439861884),(989,1143994578694602878),(990,131951194325124),(991,963850593599782998),(994,631418941461512557183219908808),(998,819735405523927094),(999,1035908187637710950),(1000,3416445),(1001,684627416702812184),(1002,3137817),(1008,11363757329598631878681),(1009,657604719426961424),(1012,68009493665100585403318407),(1013,4464598511229095051300),(1024,711652309847171095),(1025,9408924951217557463185),(1026,968380035038994585),(1032,1008886589873487968),(1044,869283245211238428),(1045,1013430876867518665),(1046,126034354072493372836585513),(1051,140201759989950),(1059,119860593524936),(1064,8892344075504449691793),(1071,711649014467035166),(1083,1139543210634780829),(1085,77078319244940828349309135),(1088,1013431976244912329),(1089,631424382328659081766752018552),(1092,31133566403654604560826376),(1093,124825059259460919339827222),(1094,1134992872366907445),(1095,37056632180424777868648959363538632844),(1097,77077913371520365246292130),(1099,1035953266741813289),(1101,972895730300788883),(1103,13134545706772720951337),(1104,127007083225214),(1109,8265145769249180598430),(1110,36573806527533662142373929),(1111,12617996333166656675859),(1113,140203236532431),(1117,968378385771577479),(1118,8892199942722308776081),(1122,13872496534515737878569),(1123,1117012568181407864),(1130,68009936535594184767242373),(1138,7268841412844082880644),(1142,9408807868623234719903),(1143,72846340893926240267346056),(1146,36573843357958767911313428),(1152,140203907358895),(1153,9150409303414520447096),(1159,126456051982423),(1165,7969961814377993674887),(1173,118761685573767),(1178,72846340934460285912645768),(1179,8892402627798036652237),(1181,1148541615004549255),(1183,7933005276386017091719),(1186,1693419987324829751),(1187,140203907539151),(1188,11437553313092724842521),(1189,484579372508127609298420768501293839138852),(1191,9408924974860010840240),(1192,77077913371533558848757881),(1193,9408708772936409096342),(1194,4706053878899433496267874852995204),(1196,1116972980930379896),(1198,139654889152577),(1204,1035953272043544681),(1207,8892402629996791210129),(1217,11363649245956354228265),(1234,62871559003799853940744334),(1241,9408668240540165521570),(1250,140203705229375),(1252,77078356138414129341022365),(1256,26598397412080523434762265),(1263,1008923978503233625),(1264,1148524020670759074),(1265,72844901930781155305734298),(1266,12618009843414641926169),(1267,1148536666665377990),(1268,36573806468976970509393942),(1269,3383607),(1271,2393542229418190921537392270819348),(1272,2393557084698662332589892580884502),(1273,12617996333166656643094),(1274,1085498367650930864),(1275,11437512784544503603222),(1276,11437373172956055117855),(1277,1148536666664984729),(1278,139654890127481),(1279,1013428127551529110),(1280,8265109703064537825376),(1281,833250051756654632),(1283,68010047175525681025196168),(1284,65289115531152180200521864),(1285,108203214782563847118823494),(1288,14563876984),(1289,14563606552),(1290,36573806468968724037967894),(1291,9150310206077084893214),(1292,105011481419843),(1293,77076142159802075190575246),(1294,14563876960),(1296,77078319127825790715002910),(1297,2548021),(1298,2150190453584401461496005454520324),(1299,140203907670206),(1300,1148550411634352311),(1301,1148519072331456665),(1302,1040450275608436886),(1303,833231906056503320),(1305,9408812373322373521543),(1306,8486529217774857560160),(1307,8892344075504718643407),(1308,2150098843603716459575852614696964),(1309,954869236693827710),(1311,8892199941622327484576),(1312,869298094524981415),(1313,8892344075504718618825),(1314,1387138925356941332),(1315,109961431654452),(1316,1116976830227611700),(1317,2072696),(1320,2072628),(1321,131951664209972),(1322,262470492037476332793191841836),(1323,7933005284632488460420),(1324,9408708773486836048025),(1325,3088693),(1326,9408924968811891458255),(1327,139654620700759),(1328,8560262140434176327816),(1329,8781695141205104771240),(1330,3416373),(1332,119307280253014),(1333,9298167942076524232860),(1335,1148522920622260386),(1338,72846340790327503502999688),(1339,725165861937872960),(1342,3383655),(1343,57429880105953286979477646),(1344,9335065933273479381197),(1345,9408852906269245431961),(1348,76171219038349435975893189),(1350,8302007725051375820960),(1352,8560158544446727987336),(1353,968375087236694163),(1355,703187724824897537175839735820),(1356,101166009729078),(1360,7969952819276588228756),(1361,16711860310),(1362,2040008),(1364,1693419987257720873),(1366,1387141674270367780),(1367,11437512784544503603238),(1369,89464348029142593159110694),(1370,72844901903756807286030493),(1373,1085498367650955437),(1375,2072790),(1376,65289853400915678338285701),(1377,76171219038349435975893196),(1378,36573843357940076079423508),(1380,10330573015638421454853),(1381,299614738804488115303301300246),(1382,140203706032311),(1383,84628054247701536751951879),(1384,68010047252095123510665352),(1385,819741999438700567),(1386,11437512780696078565398),(1387,232759326963664201220714864660),(1388,77077913376038260135502000),(1389,16712016084),(1390,16913473660),(1391,41210733388109899868707539066578862216),(1392,93696104744499372399837215),(1395,26296424243129542303227924),(1396,2039860),(1399,1013430327178879174),(1401,9150553435095270719608),(1402,631417429234187251788138356884),(1403,140202833797310),(1404,1148541614467588279),(1405,8892344075503443386521),(1407,140202833592479),(1408,68009198625294443101831325),(1410,886468435123296014099766763527),(1411,8892344073854175944857),(1412,77077913200372033191690400),(1413,9150409306713055330424),(1414,16711352344),(1417,8892344074404938391697),(1418,72844901921771755551326367),(1420,8302007727800288780421),(1421,8302034752697057943709),(1426,389300641935207681905832873525591345864708),(1427,7969822190145161576581),(1430,1117009262330716185),(1431,855787295844065437),(1433,1013431976379195542),(1436,1035937873579024425),(1440,995412629462950021),(1442,4888635184552265334518496598409240),(1443,954862087519248519),(1445,8892199939423304261792),(1446,124825059259460919339827225),(1451,108203214782563847118823462),(1453,1148541614534877334),(1456,9408668240540165488790),(1458,1148524020133732502),(1460,1148541614467752086),(1461,1139516821281816738),(1462,1135011022027219100),(1463,1121528813467541688),(1464,138551887863873),(1465,17114579007),(1467,9297978755151536250903),(1468,9408839372378203242655),(1469,26296424243129542303277076),(1470,26296534923593984560586772),(1471,1148550411634647175),(1472,534855082711522775972787028022),(1473,3456759802610970293228846808983953707041439748),(1474,13208332683068297371689),(1475,881482829618542753614930550825),(1476,107598382910851810972803117),(1477,968380035106267295),(1478,140202162503839),(1479,9298127371192272715900),(1481,39549238965584192134316546891953938440),(1482,140202162528415),(1483,1040455223679312073),(1485,108202698242201285109932073),(1486,9297807599672186118169),(1487,1148536666665377993),(1488,9150589481488032718968),(1489,981897982156210240),(1490,2454463747326773845719058007400470),(1492,9408708775685859311775),(1494,33249260523575288963399721),(1495,9408866420359413891126),(1496,1085481871217647725),(1497,140202632208543),(1498,9408708775685859303581),(1499,1040453574210543817),(1500,1639378441399271473),(1502,342311506240749574),(1503,999917329072070806),(1504,140203907670238),(1505,140202632290487),(1506,5679698654328172285917706078986265),(1507,67103352950414751847989380),(1508,65289853400915678338400403),(1509,224305472905220),(1510,139651399524473),(1511,299617156656059759778901180424),(1512,9298127393180827484190),(1513,9408924972660920287408),(1515,4575283464424686755886),(1516,16912916604),(1517,1148550411634589886),(1518,1482876),(1519,1148550411634532553),(1520,139650191532151),(1521,72846340826363998915141768),(1522,108312969494662),(1523,1085473625552068770),(1524,10920940888539839766533),(1525,1040449725718405270),(1529,138551350992993),(1530,93696104699460626340372505),(1531,140203907596495),(1532,3088743),(1533,138554371768461),(1534,4219251282054889266484086431613062),(1535,9150490368207477612664),(1537,972895730502393991),(1538,65289853509026811628535944),(1539,136353804632183),(1540,1148539963052490914),(1541,732917933985560745725237952520),(1542,1040453574143418569),(1544,1148539963723579554),(1545,53498768002128574111096840),(1546,9408924975956904779938),(1548,8892344075503711551645),(1549,125732639139953822296227878),(1550,72846304000439192561197192),(1551,9150670547930928717944),(1552,1135043454063018081),(1554,2941239),(1555,13245293703768039637030),(1556,1148539962314211487),(1558,77078319244940828349169871),(1560,130869466784905209873350673),(1562,72846082657523606574604447),(1563,574473094970082794893887996036),(1565,8560262142083443769477),(1566,136903426236569),(1568,65289669010057028514799751),(1569,138552693219393),(1571,140203907334319),(1573,1117002665260949529),(1574,93696104744499372198453273),(1577,1148538315999994054),(1578,1148550411634417862),(1579,3813808564807951136572150871303575201181327385),(1581,8302007724501753921695),(1583,1035950524204638342),(1584,65289410719601851297374341),(1585,76473450290564718738555040),(1586,65289927228437014676447380),(1587,9408924972108614082722),(1593,8486475169636828758150),(1595,1148538315932745878),(1596,7969822190145161560199),(1597,103367511418528140332621849),(1598,37222603058978762911321896711393214600),(1599,7933059319581075726472),(1602,586853704731496090487578239174),(1603,8892393620598513279152),(1606,9187564039927510933664),(1607,8892344075504382976160),(1608,84628054391829918900232200),(1610,1085495065357164625),(1613,119860996194508),(1614,1148550411030347951),(1615,72846082666534654052663312),(1616,1148541614803345562),(1617,591805464962424588981524570308),(1619,1148548759145513122),(1620,1139543211641413805),(1622,8892344075504718635209),(1623,84628054238688839737745430),(1625,8117540287063193264261),(1626,1139540462862344349),(1627,8265100695865148883040),(1628,1387141674270367764),(1629,1148536116774953113),(1630,62266801009150399167463567),(1631,4665409825786960047547857780129925),(1632,1148550411231813822),(1635,1148550410023739551),(1636,299617156656059759778901180436),(1637,16711483432),(1645,36573843357952170841579545),(1649,1148541614736023735),(1651,8301904132363334844569),(1652,631425591254555267487008948396),(1653,767599900499239686596781842456),(1654,999917878961954963),(1655,11363649242107862130708),(1656,586853704731351957705168593062),(1659,954848886466486293),(1660,8744747577974843482260),(1663,990909029500002437),(1664,66498890031625530464845957),(1665,11437373172956055117849),(1666,869283249305419806),(1668,140202833535135),(1669,68010194889106355112902815),(1670,8302003224201131188381),(1671,1148550411634647206),(1672,130857454854279),(1674,93091014645392451370721300),(1678,105564056051837),(1679,72846340934460285912662212),(1681,8855450585157538005193),(1682,83571205636120),(1683,869295895434592406),(1684,8892344074403931463833),(1685,65289115526649130328965268),(1686,9408663730892821413952),(1687,7121289988698641997972),(1688,8892344075503443116185),(1689,9335137992515777699993),(1690,8302007728900270465183),(1692,76167972019532010070442038),(1699,1135026966690889852),(1702,1573027),(1703,9408708771837098868896),(1706,8892199942722308874393),(1707,299612924825390811113144623135),(1709,13134568225872583925796),(1710,8892344063958369771673),(1711,13134550211474074664996),(1712,6641530511650326749316),(1713,8892393616748611764393),(1714,84628054391823321830498329),(1716,3984960646211910934569),(1717,1013398437112578076),(1719,1148544363179597958),(1730,72844901930781155439952032),(1734,9150301217023463555192),(1735,9150598491985956544632),(1736,77078171598925696362324088),(1737,9150598493085333971064),(1738,11363649245956488470569),(1739,631425591254555265834251837612),(1740,7084207323526202368121),(1741,1035937327917416615),(1742,8301904129064263000223),(1744,9408956494009484279928),(1745,5172611206156221633643797888123037),(1747,574473699433001609407595872390),(1748,2048763556934763688188181169250326),(1750,7342632904284024488068),(1751,1035927981732978822),(1752,5172611206156295515202283514495110),(1754,74962293160180313788874872),(1756,8892393620597171101872),(1757,13208945173718607781929),(1758,84628054391829918900232212),(1760,139098019905668),(1761,77078208564472535988822173),(1765,9408924973208125710498),(1766,990910679572848773),(1767,69520355926840925075464360),(1770,4706083592785844875715963922743428),(1771,10939760727),(1773,8302007727800557576352),(1775,472912742265432008751646507028),(1778,1013431426489106595),(1779,250090486701993780275893706760),(1780,15237402452140222750751),(1782,72846082535910472508784797),(1783,32521098986229269059160628604480400799472944488484),(1784,631416523351501782113957593222),(1785,2231322579062277784231813463719958),(1786,11363433067675876753413),(1787,75263934301249864729862270),(1789,8486529178192438960152),(1790,1035937873579024485),(1793,136898996650116),(1794,734167012603887736),(1798,67405252188283597323616392),(1799,9335169515514951745656),(1801,1144052852273913953),(1803,337597993417555398603645537157751930953759),(1804,70125999545369695016329352),(1805,74961259836229473207877752),(1806,1117002664724062233),(1808,11363649242107862032389),(1809,1013430327178879111),(1811,1022569605757963434224976732191),(1812,93997782959210404992327709),(1813,217895582757101217208311398420),(1815,1906764406486521671394827677384724),(1816,15620214017937585532061926932732887060),(1818,933437922929416054432239788063),(1820,2454421654342791547861161648398358),(1822,314463369556499307610327195673),(1823,10367493556174091345942),(1824,1148524020133961863),(1825,1148550411634614491),(1829,900803496478711895),(1830,1148548761964470462),(1832,1906764406486521671394828080062484),(1834,93696104915636158239940630),(1836,1013430327178879126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675971 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c34586d911b5 0xf4e27c88d91196 0x1f8209bc431026d 0x2b621f3c1c91446) (w 0x3fc02344318c06 0x13ee2c88a3681ff 0x2a022c8c68b1195 0x164c4a38781098a)) (q (w 0x236c46e84d511ae 0x332c46c86e70dc2 0x16941e988c28b4b 0xf4c28d88ca87a7) (w 0x27e04f88c287a7 0x23322d2c6e70db2 0x169446d806f07a6 0x27a1e9cccb11b2))) (q (q (w 0xf4c46786eb0dbe 0x164437488da813f 0x27c46c84f91186 0x30a204fc3d3119e) (w 0x16743e243d38b4e 0x3e420f44f988e6 0xf542d0441f8a62 0xd6e1ad804687ab)) (q (w 0x2d6a2c8c10d13e5 0x8b402345a581a2 0xe561ca8046845b 0x11a07dc0fb008d) (w 0xc7c081432f865e 0x185e33880468207 0x1a52084c31f0211 0xd640234619863e)))) (q (q (q (w 0xe9618f83a486b3 0xda21b5c31f06d5 0xc7c1b24369863e 0xd9e18f836686cb) (w 0x8f211dc31f0475 0x2a44023423d863e 0x192e5a580468c43 0x11a326c31f16d9)) (q (w 0x2c24023465397ba 0x19ce51f80468ce3 0x11a07bc0f7008d 0xc7c5a340eb81d6) (w 0x41e18f81068cfb 0x11a343cc61008d 0x353c023468d95ea 0x1a4e18f8cf08d23))) (q (q (w 0x35821c6c38d008d 0x34bc0234695863e 0x1aa672080468d2f 0x11a18fc31f0951) (w 0x2f6402344a98caa 0x3c607880468cab 0x11a0d4c1a9008d 0xb44cc404787de)) (q (w 0x261c224897e87df 0x323c1f586d28d77 0x248237ac59312c6 0x261c37a86f98dce) (w 0x7060e082e08deb 0x132c106803f08c5 0xecc39f403f840a 0x19dc389812b075e))))) (q (q (q (q (w 0x38c6fa4007800e 0x91c613810a8257 0x1c7c4ec42e18d4e 0x12de25b8d228cef) (w 0x323c25b8b9703d5 0x24ba0f5c5930b86 0x144c62b46fb9b7a 0x173c22083368e0f)) (q (w 0x386a220c223062a 0x81434345cf9966 0x1c4e28e8b9e8d0f 0x276238cc6e913b1) (w 0x162c521472580de 0x1cae2c98a428e4f 0x26dc34286d91369 0x1cac34789b90d16))) (q (q (w 0x32cc077846a8e5b 0x1d1614b8bfc8e83 0x179431d820905f2 0x164c39585bd053e) (w 0x10dc24c86d91266 0x107c6808031006e 0x12fc33786650d1e 0x24c420a8685125e)) (q (w 0x97c44287410d16 0x24ca20fc5211806 0x107c23585a50db2 0x300c49788851262) (w 0x1484342825f0d16 0x8fc1508c1a883f 0xeec46c83490bee 0x171c34f80a90202)))) (q (q (q (w 0xe2c00289b5137e 0x191434284bf0d1e 0x34400b800b15f2 0x148444d8437084e) (w 0x144ec410184be 0x1a1434581010b4b 0x40400289da8203 0x212a080caf90d0a)) (q (w 0x1a142228101000a 0x256458c884a8203 0x1a142908c03000a 0x1a1457c89da8d3f) (w 0x2bbc25b4751800a 0x16923a9c5211a02 0x302a2d2c2d90d0a 0xa84007872f0776))) (q (q (w 0x162c28080730446 0x16ec3fc88d90be6 0x132c58980e7126a 0x1b1c33784370152) (w 0x1a3c4da88b50ea2 0x19141c58cff1046 0x13ac01885a50d3e 0x300c0028959083a)) (q (w 0x1d4a073c6850a42 0x25640738d010996 0x1a142908c03000a 0x5c08081f081cf) (w 0x1b744ec40e781ce 0x25741ddc9db0203 0x164c345841f0d0a 0x148400b8ced03e2)))))) (q (q (q (q (q (w 0xadc5fe41f181ce 0x16f431d8209052e 0x1b844ee85930e56 0x33fc01880370932) (w 0x1a3c45c87b90e82 0x7c43378c030cca 0x105412f868b097e 0x1696073841f0a42)) (q (w 0x1dac17c87450c75 0x82414f8031006e 0x16f445887bd0bca 0x1df4395856f095e) (w 0x300c332868f0b26 0x7c4073866f0a42 0x1a1412f868b097e 0x107c37385a4853f))) (q (q (w 0x1a1414f83bb01ce 0xa7e073868b083e 0x16ec26682090b7d 0x2c6467f800f0b16) (w 0x39c33785210cca 0xfcc20640e7853e 0x1b6434587b8853f 0x1cac3dd868512b2)) (q (w 0x148460180e70f7a 0x1c9c4de40e783e2 0x1b644e041f1972e 0x1cac1a842f98d16) (w 0xbe629082f91386 0x7c641581f10e65 0xbe634282f9137d 0x34422e80550f79)))) (q (q (q (w 0x1445f584370ea6 0x12fc20a825f05f2 0x1422028c52103e2 0x32fa0f8c4391882) (w 0x7d414b82b706ce 0x53424c8d0b0c76 0x1ef467f80370bca 0x175c073868f01a2)) (q (w 0x1a1412f868b00a2 0x12fc20a81f10c8a 0xfec4e940378a42 0x1a2c01b8b6913ae) (w 0x1e8c24d40378d0a 0x1d5c1138187030a 0x45c0e6870113e2 0x209442683b71292))) (q (q (w 0x17d434c86d910e6 0x8fc3494187862a 0xc345fa80a70c36 0x27ac53e879b0c2a) (w 0x24cc3a3874d11ba 0x45c37387e103e6 0x27744138875109e 0x1a642eb8315030e)) (q (w 0x1b6448c40a78bea 0x2c40538187922e 0x3b4129840e814f 0x1ee217cc15719fe) (w 0x32cc07787bb0db2 0x10540f8825f0d16 0xdc3958521097e 0x3b4129846a86a3))))) (q (q (q (q (w 0x1a521f9c15719fe 0x22021fdc5091a02 0xfec21380a70b2a 0x11f423480e70d1e) (w 0x1cac06c86450d16 0x7c41f980370e5a 0x97c29084bf082a 0x24ba053c35100a2)) (q (w 0x252436e8871186a 0xc5436b874713d6 0x276c48a85cf1096 0x39c05389d91046) (w 0x1cac32286850d16 0x10540f883f3006e 0x14412f8521097e 0xdc2be8880806f))) (q (q (w 0x6ec2a8800e806f 0xdc3378b330d2a 0x3440a640a78b7e 0x396421785088377) (w 0x14843378399029a 0xd4601b80e703e3 0x3444ff8e590031 0x19121f9c0370a42)) (q (w 0xfcc1a88595014e 0x5a456f40a78a42 0x10342848d5d0d0a 0x14841cc82f90f7a) (w 0x33fc01b85d70d1e 0x1440ab825301da 0x1ef42658d0c80a3 0x32cc077839903e2)))) (q (q (q (w 0x39c2908051014e 0xa7c3de4051806e 0x1441cc84eb083a 0x1542028c521006e) (w 0x642c5850701aa 0x148401b866f00a2 0x1462168b9a806f 0x15942ac866f0031)) (q (w 0xc346b140a7806e 0x5a6612853c81cf 0x351c20786a10841 0x124400a8de5001e) (w 0x159405386850cde 0xde01b85670ab2 0x29e29084cb1a69 0x30da0f8c2ab1711))) (q (q (w 0xdb45eb429f8872 0x38a43bb8d690592 0x29444be8bad0546 0x25fc41e86410ca2) (w 0xcd42bb86d10d12 0x261444a8989144e 0x25ec64d86e508fa 0x28ec2c9859d0b46)) (q (w 0xa8e4c588951822 0x140a155c59d0d9d 0x2e8a164c62508ae 0x247a17cc5650ab2) (w 0x24821a8c921006e 0x66c0d6436d806e 0xce20cdc29b0736 0x11420d6c245024a))))))) (q (q (q (q (q (q (w 0x91623484730af6 0xfe2178c2f11295 0x9444f439985fe 0xad4331402584da) (w 0xac26e42b58da2 0xae18a8cef113e 0xbf21f9caa31331 0xb3e34e82cf05a2)) (q (w 0xfee1a78d551b9d 0x173452282af1abd 0x2662157c5c70bea 0x265c491802d00da) (w 0xfbe0de83ee883f 0x276a1c6c1f50719 0x10b64ec84218db6 0x26b2217c6e71249))) (q (q (w 0x2f0c48544518dba 0xa56316829488af 0x26a2234c6d91359 0x12e421a446b8842) (w 0x13041f04435802a 0x11a44d54435886a 0x126436f8e128933 0x2b4c22989088933)) (q (w 0x126e5ce882488a7 0x1d22257c1d510cd 0x97402144bf823e 0x14f63b889da8087) (w 0x276a2b7c7711331 0x1bc4cc45778dba 0xe2c07084be8b17 0x31ec383459583c2)))) (q (q (q (w 0x388c22145a58a26 0x1124239852315de 0x2abc02689f688e7 0x16f619689e6809b) (w 0x29122f2c70d0131 0x262a30dc94514b6 0x3c5e34625806e 0x2a0400c847b002a)) (q (w 0x132c3128593128e 0xf7c1e0852109aa 0x1a2c4c54625957e 0xdc3d488148c5b) (w 0x18d41e0463b957e 0x1354212466587be 0x252443144258a42 0x19bc21244d593d6))) (q (q (w 0x199631286c70cca 0x33dc65c84d50e8d 0x15ac362837b04de 0x188c337842508ee) (w 0x1b1c01b85210cca 0xfba212c63b0c4a 0x27a212c42500de 0x10944b1447786ba)) (q (w 0x1bf45e544258d16 0x15ae1d789f889ab 0x27ba311c2011349 0x1a8c0ec8117076e) (w 0x175c3478dfa8c4b 0xd7453a463b902a 0x199637c898886bb 0x19be071807102c9))))) (q (q (q (q (w 0x2f0a349c2030419 0x151422e469f9156 0xa3e147809e8d43 0x258a351c64512f5) (w 0xfbc35185250d0e 0x94c3e746f98c8a 0x164c2da80df17b6 0x192c574895902ae)) (q (w 0xd6c10280eb0f7a 0x19544ac826b0a4a 0x8143d4852501d6 0x19144bd835b15d2) (w 0x258a075c6f907de 0x1a8c1ad8205127e 0x3ae1f7864501d6 0x3aa135c2531149))) (q (q (w 0x652075c6530dca 0x2e6a1f7c5a70b3a 0x19144c34525984a 0x261a075c0eb0c97) (w 0x295c28446a38d1e 0x4ec45a897314d2 0x2ba407546f992b2 0x192e574864a81d7)) (q (w 0x2612099c13302e9 0x1b9432a41758b6a 0x1a5c10b868d12f6 0x134a346ca510c8a) (w 0x199c2d584a18942 0x1a3432544d38d9e 0x192e32289628b57 0xf436d86d91351)))) (q (q (q (w 0x19522d5c6970b56 0x1b407585ab00de 0x1a1c11c45ab8a5e 0x19cc32587110a76) (w 0x14bc2d582050802 0x16b211cc35b0d2e 0x19142da852f848a 0x3ac2768155002e)) (q (w 0x14ec102839704de 0xe320aacb0715f6 0x2a41ad8155053a 0x81463c823902f2) (w 0x556325853b06b6 0x311a0bcc8a104d5 0xe5e1ca860f13c2 0x2b2a14ec29d0472))) (q (q (w 0x5541af45ab848e 0x1b94234429d853a 0x55414e826f0caa 0x1a3c4bd44698472) (w 0x1954234846a8b6b 0xa740aa823904de 0x1b60aa835f00da 0x1b40ab834b130d)) (q (w 0x5540d2806c82ab 0x16dc4c2406d8c8a 0x8140ab825301f6 0x2c1c297415580da) (w 0xe345238a1d15f6 0x13b41ad86c714a6 0x16bc0ab825301e6 0x5544838425040a)))))) (q (q (q (q (q (w 0x3ce03680fb01d6 0x3ec07981751315 0x8140ab825300da 0x5560f6865c81e7) (w 0x29240bac2a712f5 0x1b407d80eb06c2 0x291c03640f381e6 0x1e603c809e8473)) (q (w 0x294c11c829102e9 0x3ac07b86bb12fe 0x1b6079806d01f6 0x199a075ca571209) (w 0x20145c040f38c66 0x36b407540f78f9a 0x3dc009813b0a12 0x2f344ba40eb98fe))) (q (q (w 0x81401c896681ef 0x1a2c2848a570df2 0x4c63f84ed06c2 0x27a07dc13b02fa) (w 0x2f5c55941758516 0x9be24386668473 0x82a145c5a31781 0xa461ff8345027a)) (q (w 0xa2c384889312cd 0xa2e44e86490556 0x206403281cb1725 0x227403686210d22) (w 0x11244d480df074e 0x210214ec3c51216 0xf9c0ea8ad70f0e 0x9744d5898d0d36)))) (q (q (q (w 0xd2e046835c854f 0x17c411f82a71032 0x1d6437f84f3084e 0x38e404f829d13ee) (w 0x219c09383a70d36 0x2fec1e2890b131a 0xaf42e4825d080a 0x26a406f86490cc6)) (q (w 0x2f4c26787f30892 0xf2c455857d0c06 0x1c245e0854f0516 0x259c4498c6704f2) (w 0xd2c531429d913a 0xaf414e85151032 0x19244b386030cc6 0x26a406f889d18ce))) (q (q (w 0xa2c4c683c90892 0x254410f428b878a 0xf241e2828b133e 0x192436884491352) (w 0xa2e093888a843f 0x1dd214ec5b51469 0x2e1402842a7869e 0x6e43ac40518b8e)) (q (w 0x6e62c089f9024e 0xff21a5c3090589 0x133425e435b93c2 0x21c40eb882286bb) (w 0x212c0ef882286bf 0x172c10883dc871b 0xf762ac8531040a 0x8da17dc4cf05f5))))) (q (q (q (q (w 0x22b430d81110236 0x145c1118d69142a 0x1ec2088c5fb07e2 0x54c30b411b806e) (w 0x10543c688c50f96 0x1dfc28a88950d1e 0x47c206809f0806 0x2ba20a9c7bf0f26)) (q (w 0x22d40de8b6f06ca 0x10343de879302a6 0x1f320a9c1570662 0x1e4a11bc2d9084a) (w 0x7d41bb411b8236 0x100e20a879286ef 0x2244347863f01cd 0x1f4c69687cd02a6))) (q (q (w 0x1ef41bb83ab029e 0x46c20682190532 0x8dc3dc83df0806 0x170c1f685d081cf) (w 0x37942cb8cc10c9e 0x103414c80e709be 0x39e11b87bd0806 0x244186860d0511)) (q (w 0x9ac3e6815702a6 0x11ec2118e4319c6 0x39c25d84cb09a2 0x46c206821917ca) (w 0x8dc3dc87bd0806 0x6f436c89588123 0x8dc3dc80910f76 0x11ea048c40d1a3a)))) (q (q (q (w 0x138c5218a5d0b1a 0x14b4201840d0f7a 0x1eec0488dd681cf 0x46c3df842301ce) (w 0x1ec4347840d0806 0x39e6e088b88123 0x24440886e5081a 0x1ee2048c40d1c0a)) (q (w 0x185404f414f9b82 0x16e02d81c082a7 0x2a8a0e0c4cb096d 0x5c073423780de) (w 0xa660368d2481cf 0x4da1d5c6df0ee1 0x1a744fb41378a52 0xa4e29d829287db))) (q (q (w 0x376a1fac4d107e9 0x14840f544038a5a 0x103634e8ad483d7 0x1321ccc3c90731) (w 0x145c5d2404d8d3a 0xbf634e82fc8847 0x1721f3c69d07cd 0x17dc263405d879a)) (q (w 0x11a634d855a879b 0x6a2171c69d05c5 0x1a942d241a98432 0x1e107800688d7) (w 0x83e1988a9916c1 0xcc63588363013d 0x27a1b1c613013d 0x8bc04f4305860a)))))))) (q (q (q (q (q (q (q (w 0x8b6116809e845f 0x27a186c30d013d 0x181404f447b8c1a 0x12f6304809e896f) (w 0x27a1aac355013d 0xd6404f434d869a 0xc3e187809e86b3 0x27a13bc277013d)) (q (w 0x23404f408b8116 0x20e041809e811b 0x27a03fc07f013d 0x1f404f407780ee) (w 0xd4e1a9809e80fb 0x27a141c283013d 0x94404f427d84fa 0x96e12d809e84a3))) (q (q (w 0x27a12cc259013d 0x21c04f42318462 0x9fe13f809e810f 0x27a13dc27b013d) (w 0xa1c04f425784ae 0xa16142809e850f 0x27a146c28d013d 0x99c130409f8512)) (q (w 0x98e133826284c3 0x23a11dc2670475 0x99c1b5408f84ce 0xda613383688513) (w 0xa32133c26706c9 0x22c5f14365861a 0x54c230436b82a6 0x12dc14344c7811a)))) (q (q (q (w 0x94c29b826b08ee 0x85e0ab82170432 0xfea10cc6e5029d 0x11dc3764253878a) (w 0x20421fdc30d04d7 0xc3410b44cd8432 0x14d426342179a9a 0x85c2078793098f)) (q (w 0x2042207c0910f7a 0x1e4c01b84df8dca 0x53a271c7bf029e 0x91c206452f9b32) (w 0x197c42f87cf024e 0x1b643dd81791506 0x1458381c10f9a 0x1ef40a785310f26))) (q (q (w 0x103c29784e302ae 0xb6c130417993d6 0x53c0bc84de89c7 0x6c1c58aac82f3) (w 0x204400281ab0f9a 0x88c0bc87470dca 0x103c297868f0f1a 0x1ec4322814f0122)) (q (w 0x5e4701895882f3 0x6ae01b879282f3 0x866701821912b1 0x1ec410c81ab1021) (w 0x1ef417a87928357 0x217c08c8e308433 0x145436c87bb0b36 0x3842be81ab0f7e))))) (q (q (q (q (w 0x53c1c581790fa6 0x86400d81bd12b2 0x170c1ae87e28433 0x1f3425f81cb03ba) (w 0x145436c87bb1786 0x3841c5855912b2 0x40c00d84eb037a 0x2440a7821908b2)) (q (w 0x6ac3df81790fa6 0x1b9c34289588037 0x6e00d87b5029e 0xc34048c34d07fd) (w 0x6c29687928207 0x256210cc4cd0037 0x1ba43da8219037a 0x1ec400d8811029e))) (q (q (w 0x111c2968d1e8037 0x19143d8414f90f6 0x2d4199435d8036 0x91c0858475016b) (w 0x2fe439e410b823e 0x103e34c89b70d5e 0xa3a22cc52d15a1 0x1954111830d02a6)) (q (w 0x86c4c4868f136e 0x245c11f828a88eb 0xc340a9834d013e 0x88c2a48916899b) (w 0x86c23a84cd0216 0x1bf43b98bf305be 0x194010811d0856 0x7642c08bcf1992)))) (q (q (q (w 0x1d6c4db811912b6 0x1e0c3e187990f96 0x145435787c114fa 0x25d434785d705ae) (w 0xc9a010c6a51312 0x8e07181610046 0x5861828231013d 0xcc13d8a930355)) (q (w 0x6ae1a683648067 0x5d216fc2bd129d 0xd721b2c353011a 0x1a04498447584ae) (w 0xd641fc44cd837a 0x2429a84e889bf 0x2340a9846289d3 0x13ee29184fa8a5f))) (q (q (w 0x18c4186847b0cd5 0x19341314537898a 0x31c02980c28ab7 0x16960768d2a80a7) (w 0xd722dac08311a9 0x5f63bd817d0272 0xd722d2c12f0b49 0xd7202bc17d00ae)) (q (w 0x3194593824f01d2 0x3a609e834f03ee 0x3ea127c0ef06b9 0x1a2c24c45b780f2) (w 0x89426a45cb92f6 0x93c27542258bf6 0xc9a127c51d1806 0x13aa193c0db0632)))))) (q (q (q (q (q (w 0x1c24408854b01a2 0x130425c807d010e 0x1c2226ac45b08c2 0x1b644d6871318a6) (w 0x13aa2e8c437082a 0x23c38480310a96 0x130425c84cf00aa 0x174422d846109aa)) (q (w 0x180c5f58bb7086e 0x23e08b81f28063 0x300c3ae890b10ce 0x1b9c56689248973) (w 0x282c48586410932 0xe2c15087a11736 0x3bc44d8841084e 0x139c32284b91022))) (q (q (w 0xc44d085c70d32 0x143c28a898d1356 0x25ec347899f02ae 0x242018c51712ce) (w 0x24941868091878a 0x22c10580ef8dce 0x169c19684c108ca 0x1a2c4d5889d0562)) (q (w 0x55c28a898d0a1e 0x145c485896712f6 0x344676889b0932 0x1a2c2758811049e) (w 0x25ec28a898d0a1e 0x34628b890b12ce 0x2982127cb411965 0x314c38489a702a6)))) (q (q (q (w 0x22744088a5700fa 0x14544c68713049e 0x143c28b897b12ce 0x17ec01889a68973) (w 0x111434784b9133e 0x2634389824f1542 0x143c4bd89670a2a 0x15841ce40318d6e)) (q (w 0xe76389824f18a6 0xc4222c68b1355 0x259c389839d0e12 0x227428a897b131a) (w 0x1c4c38440318a1e 0x29da25cc89d073a 0x139e03081770dce 0x17464d3821f1249))) (q (q (w 0x139c22385f18dce 0x12e412e89ab0896 0x2a8438485610746 0x24042ef44e781ea) (w 0x269c373892514ee 0x2dca0c7c89d031e 0x69c48584410a9e 0xe3c08688e508ee)) (q (w 0x24040bb8c790b8e 0x269c4928a771342 0x104444e86e70be2 0x69e12d85ee82ef) (w 0x1ec34d8177133d 0x15841d1818f1022 0x9744d586450e12 0x3d455084b9131a))))) (q (q (q (q (w 0x28d20bbc24f0d1e 0x5dc2f985fb034e 0x267c273818f1022 0x12e412e89ab0d1e) (w 0x2a843848561049e 0x11dc0bf417781ea 0x234373892514ee 0x63e12e89ab01ea)) (q (w 0x2ad20d3c21f134d 0x288c6ca424f869e 0x91c09386bf081a 0x219c127890b1ad2) (w 0x17c44d089a7198e 0x63c373892514ee 0x2634347899f113a 0x2a8425c825d1356))) (q (q (w 0x26aa0bbc17701ea 0x12e412e818f8dce 0x1b449280f51542 0xc440c850f02ee) (w 0x19041d38df28063 0x17e412382ab0da6 0x43409e89a11216 0xac42ce8427086e)) (q (w 0xc44bd43a398a6 0x1e8c015403192ce 0x1d5c53287990de2 0x168c28244418eaa) (w 0xac444e832d0e12 0xc419d89a8865b 0xce42778b9a8063 0x91c35289eb14fa)))) (q (q (q (w 0x139e37384448973 0x1742222c38b0889 0x11244d4868b031e 0x10d4223845a831f) (w 0x13be38484150982 0x222448588e512a5 0x1044328806504c6 0x116c5448c3b08c6)) (q (w 0x14164d0899f113a 0xc94485895516c9 0x107422a8b870f3a 0x17dc4d1889d0822) (w 0xc96347899f1342 0xe9c4858e2907d9 0x35c3698bc3021a 0x2142a6854b1022))) (q (q (w 0x14141928da709d6 0x24941118cb7088e 0x26344d384ef0dce 0x1a3c4cf89ab1342) (w 0x365425c8746864b 0x11562fb85c7062a 0xa8432087a10e79 0x254c2a586d1047e)) (q (w 0x2403d89551786 0x17dc44e84ef064a 0x24941e289a70716 0x267c4d589a10dce) (w 0x20dc616407b8d1e 0x115448583c500f6 0x267c37389a7124a 0x63c4d0898d0d1e))))))) (q (q (q (q (q (q (w 0x26ac1c5850f12ce 0x26a412e80311082 0x304c335407b8d0a 0x13ac5b284931216) (w 0x32dc21380650a02 0x10d428284651822 0x269c49284c107d2 0x1a2c20a89ab0dce)) (q (w 0x1ec38983a30e12 0x63c4d086851352 0x259c347899f0446 0x14203dc50f113a) (w 0x38a40d6874714fa 0x3aa028c3151b2a 0x4f41a781990f66 0x1e2c3b380511216))) (q (q (w 0x1b9c3c289250a32 0x17cc0ab850f0b92 0x268434c84ed0d56 0x3ae347899e80a3) (w 0x2104222807b00a2 0x26ac65d88670062 0x14634589ab0be2 0x63e67f840b16c9)) (q (w 0x29640c782f70d3d 0x1154485834f1b96 0x17c449289a71342 0x1a3c1c5899f0dce) (w 0x263412e80c91356 0xc4420889d00a2 0x1a144d4405180f6 0x146322805100f7)))) (q (q (q (w 0x25ea064c4870d89 0x96c2f6405180a2 0x139c03d418f8876 0x96e1b183308333) (w 0x254a17bc19912f5 0x2aba09cc13904ae 0x19044858b57184a 0xfe433183a7078a)) (q (w 0x8f411f82b9057a 0x28d4274828d051e 0x87c18681531342 0x1a3c046899f134e) (w 0x26344ef85710d36 0x26a4028847700da 0xc9617b892506c2 0x9941f4813b0659))) (q (q (w 0x26a41e280df0792 0x992198c21f06c2 0x1c241488a610872 0x8043268c110b3a) (w 0xfe41ff83350572 0xc146828f0662 0x1b444e808d02a6 0x11dc1868a59043e)) (q (w 0xcc649582648523 0xc4287829112cd 0xc9417b892500a2 0xf9c4334051934e) (w 0x26ac48583a70796 0x16743458bc30da6 0x269c0a988ef0e12 0x26a440c88410c8a))))) (q (q (q (q (w 0x259c38989250d0a 0x344249832c85ef 0x1c140ad8cb9021a 0x190450587a50e3a) (w 0x112c227866b0cd2 0x1f40438065084e 0x54c04587f303ba 0x1a644b3868f133e)) (q (w 0xc4420844501c2 0x34602888190a1e 0x1424281828109a9 0xa060a9871318a6) (w 0x28d414080d10c89 0x87c186868f1342 0x26a44b3850f134e 0xc428782f70d0a))) (q (q (w 0x90a068c92500a2 0x56c0138185019e 0x1af40e681a1033e 0x1a2c47689ab10ce) (w 0x357c0f882471216 0x1c0c138826d1ab6 0x1d3c378879b0e36 0x88c2e3832b0e9a)) (q (w 0x1a3c4d08897133e 0x38422289a7043e 0x6f44d489a31282 0x7c63228065124a) (w 0x1e6c5058bb11ab5 0xcac3a3874d14fa 0x13044cf8dcb0446 0x22744d3868f11de)))) (q (q (q (w 0x268421386990bf2 0x7c41968a2d0a12 0x6f44d4844501c2 0x7cc22b4281924a) (w 0x14044d0868f133e 0xa040868925086e 0x301426089a68503 0x19141408c530e12)) (q (w 0x259c420871303e2 0x2064018850f01a2 0x7ca018c19900a2 0x145403d40d1823e) (w 0x14440c8031131a 0x36ec0a9403192f6 0x172a028c66b0cce 0x24940de89a90062))) (q (q (w 0x66631c866680f7 0xd3c004891b01f5 0x2423b85b681f7 0xa06292877683e3) (w 0x26aa0becac102f9 0xc44d684790d02 0x26a217bc07b07be 0xc44d682f70dc2)) (q (w 0xb6c131403180f6 0x1ee0a18a93068a 0x50e1478daf02e9 0xcec4d484ed0085) (w 0x96425b828c8087 0x10c0d389ac82eb 0x25ec39e80ea834f 0x259a16dc33b1352)))))) (q (q (q (q (q (w 0x13a44aa42f782a6 0x14d44d3817b02a6 0x32dc23b889d011a 0x2d944d641398272) (w 0xac07543258086 0x25ec08683251216 0x1e643e587050e6a 0x2aa43e08a7d0f86)) (q (w 0x69c4d0803100da 0x1b42015c33b1352 0x1f0453e82db0c82 0x242c02189ad078a) (w 0x1f2c3ad802b1caa 0x69c4d080311552 0xcec4d4869b00da 0xb6c11f834285b7))) (q (q (w 0x3954485834f078a 0x2aa43e5875b0056 0xcec4d4869b0062 0x26840368043135a) (w 0xa744d4402b834e 0x84a16dc1a70676 0xc544a2838b0436 0x54c4858841051e)) (q (w 0x269c09c8177061a 0x23416d897b143a 0x9744d5803112ce 0x26b419d89a909da) (w 0x11dc0d3806d0086 0x4bc5b2402b8056 0x26ac015842e8087 0x13b419d89a904ba)))) (q (q (q (w 0x4be12b83468057 0x4e631582270b99 0x1f442e683210d85 0x5de33c86750f32) (w 0x18d433082b50191 0x2f04324859d0e12 0x9744d38471113a 0x3262f985f11356)) (q (w 0x69e23284fd08bd 0x3262e580c90539 0x1d0a109c10d0691 0x28e4559826d00d2) (w 0xe1c1be804901ba 0x36541118cef0482 0xc543828e210e6a 0xc3423b828480d3))) (q (q (w 0xce472a8083047e 0x1b418a810d1402 0xa440f88c7281bb 0x267c1c78d950483) (w 0x227428f868f1202 0x25ec036837b043e 0x1c14191821b01ba 0xc544a287cb0eb6)) (q (w 0x87c4d086990062 0xa3a06ec06d06f6 0x4f45b2425d85ee 0x37606e890b0523) (w 0xd3414ec22301d5 0xad61e2832b068a 0xb6e4208901071d 0x25ec17bc2b501c2))))) (q (q (q (q (w 0xb6a190c37b113a 0x4340a48867195e 0x1f2c38e87050642 0x1a64018889d0d5e) (w 0x37440c821f1342 0x22741cb4149834a 0xc843f082da8643 0x242c35787cb0e0a)) (q (w 0x227406e88190292 0x268434c89ab0062 0x10f404f40dd843e 0x1945c181530712) (w 0x2f3c1d7896701b6 0xff40e58d050bba 0xe9c186823f059a 0x27dc50a840d0046))) (q (q (w 0x1d6c34c89a31282 0x1c1436b88410e3a 0xc5401889450f96 0xb3608b83be8293) (w 0xb6e10f89a10292 0x1c1108be90c35 0xc541238777043a 0x1f2c38287350eb6)) (q (w 0x1e0908125128a 0x268c5ca886707f6 0x87c4d08031113a 0x902090c81909da) (w 0x147c65d8867000e 0x268c086812112f6 0xc4276821f1342 0x11dc1fc40079032)))) (q (q (q (w 0xfb472a83a7061a 0x1d6c16d8819000e 0x1a6401889450f96 0x1772003c21f1342) (w 0x72c433822d0c3a 0x137c33883cb01be 0xc444e830d06b2 0x1bca090c06d1032)) (q (w 0x1eb40e58ac9159e 0xe9c60a864707fa 0x190424e82d10636 0x27a42d583390666) (w 0x1abc3e5871d0eb6 0x48416682470d32 0x2504003806d1032 0x87c4d08031113a))) (q (q (w 0x1aa40d48342800f 0x98a092c3c50a92 0xc244d98d2700be 0xf141fc8399061a) (w 0x88645e87f28353 0x90610f890104c5 0xd22109c21309ad 0x43423742cd878a)) (q (w 0x22f43f982cd10ce 0x1c741098841172a 0x268434c86af0f96 0xd3412088190062) (w 0x87c12981250352 0x12ba109c3c5113a 0xc4418487f307a6 0x90644e81cb07fa))))))))) (q (q (q (q (q (q (q (q (w 0x9b2166c3c51175 0x25ec166823f053a 0x6a41a6873500e6 0x1a6409286af0f96) (w 0x94c40c80311342 0x25ea14ec89d043e 0x1c141c580e1056a 0x268434c86af0f96)) (q (w 0x1fca166c031043e 0xb3442088bd053a 0x49412082130296 0x242c1e282531032) (w 0x87c4d580dd000e 0x331c02e858e800f 0x2f3c08c88671052 0x210445e87f300e6))) (q (q (w 0x268434c8031059a 0xac40c8125078a 0x227410f81a9069a 0x219c597884081bb) (w 0x2f9c3f981d503ba 0x22740e583fd0622 0x1cc110414b878a 0x43426b8bcf1082)) (q (w 0x6a41a6814b01ba 0xc444e83c5024a 0x206410f89a10d32 0x2d444540dd8056) (w 0x1f0412385ab0eb6 0x52435781210f96 0xc406e890b023e 0x206410f89a10d32)))) (q (q (q (w 0x365c30740b58056 0x368c42087e1072a 0x267c085830d02a6 0x1c1453e89670d1e) (w 0x1abc3e587c10eb6 0x268434c8031113a 0xac40c897b043e 0x12a206ec9ab016a)) (q (w 0x42e1ca860f04a2 0x194191821b04b9 0x15f4086846913e6 0xc3444e8c1116c2) (w 0x1e0c3e58705069a 0x268434c86af0f82 0xac40c8031043e 0x135c08682b48243))) (q (q (w 0x4841cd884101c2 0x42c35787cb0e0a 0xc444e80ef0396 0x25ec10f89a10d32) (w 0x2d41bd802b1032 0x1c4c680dd1216 0x3244d389ab0db2 0x259a077c2350932)) (q (w 0xf544cf87090e76 0x9cc4338223198e 0xc241cd884119b6 0x2aa43e58705016a) (w 0x2064018821f1342 0x260c075410b8056 0xbda075c03113e6 0x30442be80eb021a))))) (q (q (q (q (w 0xdec4bd889d0216 0x1e0c3e58705016a 0x87c4d08aa90f82 0x263401588190062) (w 0x37448580ef034a 0x126436c8007131a 0x269c06482351356 0x1b9c11a89aa800f)) (q (w 0x39a003c007124a 0x31da015c00d0026 0x13e422185470262 0x3261a681a8816b) (w 0x1b34258816f0a8d 0xd6a06ec3f90802 0xa0c1a580c10416 0x178c06e847704fa))) (q (q (w 0x199c335864902a6 0xa8c48340dd861a 0x289c06a82631a5a 0x8ec1a580df0a82) (w 0x1b14243849501ba 0x1a2c31a887714a2 0xcd41ae86890d56 0x2e5448080b90056)) (q (w 0x241a06ac9470eda 0x434073c97f0b56 0x188c0e3810701ae 0x225c1a580a5099e) (w 0x31da06bc3090476 0x2052075c2b1089a 0x20f4431890713a2 0x86c0758131038e)))) (q (q (q (w 0x19ac26780a50696 0x153405a80d702a6 0xc2431b85630abe 0x2f0c3208a511952) (w 0x16741558bc11822 0xcd405c80d50032 0xd743b68b951202 0xac34489470d56)) (q (w 0x11dc117828e814b 0x37c405acc11061a 0x17cc44b8087079e 0xfb44f587c1128a) (w 0x43400586d3074e 0x106404286a081ab 0x13fc007814d01af 0x3542ce85a70a02))) (q (q (w 0x361206ac00b128e 0xfbc4f1837902da 0x2484369833510ee 0x16740a6800f0d16) (w 0xcdc1d386d3171a 0x25a435787cb0eb6 0x2c4a3802b01aa 0x35608683150d3a)) (q (w 0x3c34580d712c5 0x143c4a3859d0a02 0x3044184805081af 0x24844bf897d0a8a) (w 0x3c345863512c6 0x282c4be40eb928e 0x314c213868b12fe 0xfb43ab87a301d6)))))) (q (q (q (q (q (w 0x1b4c36783a70c82 0x532075c50f0d3a 0x1ab407585a701ae 0xac375810d01aa) (w 0x2c037802d0dca 0x54c04381a681ab 0x76467b85dc81af 0x24a4435881d10ee)) (q (w 0x125406e40eb838e 0xcd443b86c5090e 0x206a06ec6350d16 0x1374123886917ea) (w 0x248448080b901ba 0x1d6c39a8a7d01d6 0x1aac35787cb0f82 0xc5434e8689128e))) (q (q (w 0x35a075c68b038e 0x225c4b485450832 0x16742d3800f01d6 0x7600e8689128e) (w 0x3044075c22f013d 0x25a41e7830d010e 0x3aa077c5f3112e 0x21c0a98c11061a)) (q (w 0xabc10d8142820f 0x249c494880d06ce 0x1c143cc804d020e 0x1abc3e587c30eb6) (w 0x54c0438bbf038e 0x136077869d0d56 0xbf2083c4430a19 0x2efc02681c70722)))) (q (q (q (w 0xe9c18e80ef020e 0x1a244a3801d0da6 0x1364a38106803b 0x13602685290a0d) (w 0x1b343338dcb1241 0x21dc034883c81df 0x1e94490898112fa 0x17844bf41078d3a)) (q (w 0x3bc3688641020e 0x1a842328897084e 0x14a42a2841901ae 0x3c31a868b010a) (w 0x37206bc9470b3a 0x2e64a389010172 0x13434580d712c5 0xac34480d5003a))) (q (q (w 0x1b94037802d014a 0x2c400386df0dd6 0x743458906803b 0x16745e1876c803b) (w 0x14042618784809b 0xd24335820b111e 0x121c24a8be71b0a 0x65436285db04c6)) (q (w 0x2f0c1e282530172 0x1db45ca8901066a 0x13400786351392 0x1a244a386ab003a) (w 0xb4052800b0056 0x1b7c37586e500de 0x1b12005ca51000e 0x1db419a8c6704de))))) (q (q (q (q (w 0xaac007801d8c6a 0x1b7c052800b0c92 0xac037802d128e 0x2e00386eb0dca) (w 0x1924155801d0029 0x54c4b1401d928e 0xd2c184823b0cd6 0x65424384950a82)) (q (w 0x18d452888770d8a 0x2e54344846d0d16 0xa12026c3351202 0x1e423b80490436) (w 0x8fc12588150e0a 0x1abc17e82e30f96 0x20f434e83150bea 0x25fc4c0897d10c6))) (q (q (w 0x2e5400e8045120e 0x143c18483a71786 0x158c3698a510cfe 0x16746088ca90abe) (w 0x2ebc12382fc80f3 0xb82052c897135e 0x294483897f062a 0x32a4287855f00f2)) (q (w 0x19041d38a1914a2 0x1b4c5e18c110cfe 0x13400a859d0556 0x740048011128e) (w 0x1bc01686890016 0x1c37586e50056 0x1f0453e80ca8017 0x2c3b6401d8f96)))) (q (q (q (w 0x37a005c0070dd6 0x18cc6ea404d845a 0x167463b8c1100aa 0x440048a57002a) (w 0x5202ac65b0cb2 0x1e632488930556 0x27044db82e70ccd 0x1e439d84c102a6)) (q (w 0xaac00a89f50056 0x11dc157882480f3 0x29604f828d0436 0x191c20f81230f5d) (w 0x1904167849d00f2 0x8fc207840d0e6e 0x1e6453e8e21014a 0x1f0c3e0875b0e0a))) (q (q (w 0x256c18a89450f96 0x54c001807d008a 0x1e64db85f5061a 0x1f40a982570355) (w 0x20940f8802c8173 0x1b9428785170a22 0x8fc5fa40cb97e6 0x20945da80a510e6)) (q (w 0x368c3ad87050f32 0x21343e587c304d6 0xac2fa8079128a 0x1f40a9830d008a) (w 0x245c18a869d136e 0x19240c740798172 0x1e432a407d82a6 0x25d4347807d1382))))))) (q (q (q (q (q (q (w 0x1bac5f989890196 0x344203cc6e50dbe 0x2ddc71c407d8c92 0x2961d383c5122e) (w 0x1f603e860312e9 0x272c462801d0ca9 0x1bbc18b812a8197 0x2ee416387a717ae)) (q (w 0x209406ac327044a 0x1cd43828a7d16ca 0x1fac23e87cb0f82 0x88c45680151552) (w 0x245c35483d5028a 0x1a64022895b0196 0x1a3c4db40d78bf2 0x107c28880d701bb))) (q (q (w 0x1b7c4398bd1198e 0x1b944c48bf30dd6 0x3744c440d780f2 0x142452b897481df) (w 0xac412851f0276 0x2ee2083c0090022 0xc9c37e82250f56 0x1cd4382847f0626)) (q (w 0x88c3e587eb0e3a 0xfc40ec88ad1552 0x1144ad81070a2e 0x34e45b240459312) (w 0x8406580fd122e 0x3bc022841f0a22 0x1e403e89c101ae 0x1b9437580110012)))) (q (q (q (w 0x116003800b17e6 0x1c145b285911305 0x2aa43e087830f96 0x245c129837b01ba) (w 0x1f042eb85811c4e 0x254a03cc5111552 0x1f609a82d304c6 0x1f448b80cb01b9)) (q (w 0x14442eb807910e6 0xaa42be80a480f3 0x198c16086d11782 0x1a3c30189b719d2) (w 0x25d40158c670c92 0x3f414c80791382 0x1faa03cc5111312 0x88c456847d01aa))) (q (q (w 0x331c1ea81a51a8e 0x32c1248873122e 0x1c1439a895b0042 0x1abc3e08a7d0f96) (w 0x26dc2fd85110d36 0x245a010c9890d1e 0x2b0c51484cf178a 0x270432488930c06)) (q (w 0x1abc3e5871d0042 0x25d434789b70bf6 0x107c34d851100f2 0x1145f9802b0dd6) (w 0x1c372800b1312 0x224c1558d468043 0x67203cc02b0c92 0xc4c1568cef058e))))) (q (q (q (q (w 0x7641808bbd044a 0x29f443986b5064e 0x1c7439a87050f32 0x1f0c3e0847f11da) (w 0x22b43f589170f96 0xfc411181111552 0x25d44c489cb12b6 0x26dc2e386990bf6)) (q (w 0x74148891680fb 0x1f414c88251552 0x1c4c4db80791382 0x26244e589750d1e) (w 0x1f61e58bda803b 0xebc1d987350471 0x11f45cd82810f4a 0xac42848d47084e))) (q (q (w 0x2966b482470b8e 0x10342bc8e291099 0x91c052810d171e 0x29665d88730e26) (w 0x94c15380e90ab5 0x27040528917078a 0x1a3c38989b700f2 0x1ab414c882512ea)) (q (w 0x8400e850f0a2e 0x2c5f986e51312 0xa1a00ec045000e 0x137c13280df045a) (w 0xc341ac860f0192 0x108c08683448043 0x296128834280f3 0xb5a064c1530071)))) (q (q (q (w 0x213403c80cb8d1e 0x2944e0838f0d32 0xf141a68a290352 0x288401640798056) (w 0x1b9436f811f022e 0x1a3c6d140a597e6 0x72c3a480e1109a 0xac1fc83ff06f6)) (q (w 0xa3c16f831c81ab 0x1c6c0b18065051a 0x27dc439875903b2 0x3541d380df0796) (w 0x245c34e8517061a 0x9e400c40d580f2 0x25d416b819b0ac2 0x27d431982c319f2))) (q (q (w 0x58416b40d78cc6 0x19406b864904ca 0xb8c38d884d02c6 0x21cc3ac80d901c2) (w 0xf241f589f713de 0xc341d380df0796 0x245c18a869d0a2e 0xabc4db40d780f2)) (q (w 0x1e6404f821b0d1e 0x1f0c032824d0e0a 0x1abc5e78acb0f96 0x19244e082650196) (w 0x145c18686410ca2 0x1b4403c89170d3a 0x19444fa40d781ae 0x1de44018d47071e)))))) (q (q (q (q (q (w 0x7644268873198e 0x35406b81e10936 0x32403c8917014a 0x26240ab830d0056) (w 0x2c5f98045003a 0xcba03cc0070dca 0x1361ac84df009a 0x1c37280790ca5)) (q (w 0x296326839880f3 0x54c13f8c7f09a5 0xfe452c86cd0cc6 0x11dc18684010402) (w 0x147c5c7850681ab 0x2ac532804881af 0x27e40dc8755015a 0xd7406a80d7083e))) (q (q (w 0x256c10d82bd045e 0x296443981d31396 0xe9c015826b109a 0x100410087fb01be) (w 0xc341fc83c5122e 0x2f04065404988ee 0x245c43985111aae 0xa1425b831c8157)) (q (w 0xb406b8083016a 0xc3423b8a590156 0xf141d386e50056 0x122c333408397e6) (w 0x1282055c639058a 0x3561478669011a 0x35406bc15312e9 0x12404186cd0156)))) (q (q (q (w 0x10041fc820101be 0x11dc14c80450dd6 0x741868079104a 0x2c00386e517e6) (w 0xa3c0468038808b 0x2fcc23b830d0192 0x1c00580388093 0x23bc53580b48073)) (q (w 0x14d4046823d1b9a 0xae406b80390d1e 0x209413580450092 0xa64015801d061a) (w 0x1c5f986e500f2 0x1b9400589890016 0x1a43e5400b800e 0x126200ec5fb118a))) (q (q (w 0x1c36f800b0c5a 0xe60a98db88017 0x1c375800b0781 0x2f04000897e800f) (w 0x1bc01680070b26 0x6370898b130a 0x248421282d9120d 0x634580070002)) (q (w 0x11ec31983050cd5 0x11600086648017 0x1c022803712e9 0x1b9c48f40498002) (w 0x11400380370092 0x1a60008b708093 0x2fdc6a34079923e 0xa5452188810ab2))))) (q (q (q (q (w 0x1e5c03c86e7000e 0x20e02280010d56 0x88c1798ddf0681 0x2df40a98583122e) (w 0x22343fd88ef06ba 0x59c0b8817301da 0x195434980a11a52 0x3640e588f5104a)) (q (w 0x159412f8403082a 0x165c2c688731a8e 0x32c4db80830b36 0x12401682950dce) (w 0x1a3c00384cb0a5a 0x114355879700f2 0x2fdc17c40838002 0x11414a80831486))) (q (q (w 0x4355879700f2 0x10d40a740ab800e 0xa8205ac68f0a5a 0x2aa43f587c30d7e) (w 0x36b447f40c98446 0x3b41c5845d08aa 0x2846b5817102e6 0xb40648515101a)) (q (w 0x221449884cb0a5a 0x1a3c49383cf1252 0x54c12f82f90c86 0x20c5d18415016a) (w 0x124055858d0b2e 0x1e5c03c8295008a 0x2d600380010d56 0x3fc4068ac51069)))) (q (q (q (w 0x97c06c80b5008e 0x165c2c6885b1746 0x20c1e780ab0b36 0x12401680790d1e) (w 0x414a8007008a 0x3c408a884c808b 0xe0406c87410396 0x14b42b2825f0806)) (q (w 0x165c48b89891a8e 0x289c3678ca7074e 0x180c2188abb05d2 0x1b9c01580690996) (w 0x1e5c32480071c86 0x414a80450d56 0x11e2fe89368057 0x11942f5826104ed))) (q (q (w 0x1a3c2968a890702 0x289c65382d51242 0x132c30184311576 0x1924015888500f2) (w 0x1aac3cb8295008a 0x2a4015c001000e 0x11dc1028400808b 0x1a623b8ce68093)) (q (w 0x3c00c80150035 0x20e0ff8c1880f3 0x193c33480f30f09 0x146c25840a98976) (w 0x2ae4b180070b26 0xe941ee849f00f1 0x124034814706e6 0x11dc10282170dda)))))))) (q (q (q (q (q (q (w 0x126186853100da 0x20ec034c1ff0d91 0x204c4ba88910fc2 0x1c14015830d0002) (w 0x1e42c68c9d0f96 0x2d600380451982 0x25d440987e11075 0xac00080070106)) (q (w 0x8c2034083808a 0x13d426c896d1026 0x20c2be88af09e6 0x1e0c3e587050e3a) (w 0xc5472586af0f82 0xddc400896b08fa 0x241405a8565098a 0xb472583e50d5e))) (q (q (w 0x1144b180490156 0x8e00380010056 0x1d240e581dd193d 0x392c31d811f01c2) (w 0x1a441d896b0716 0x1e42ac858d193a 0x25a444889050a6e 0xc3466080230196)) (q (w 0x258c02480ab005a 0x1c000802b008a 0x33ac68189048047 0xf9435787cb0eb6) (w 0xe9c055802d1c96 0x2b439f40838056 0x120c0db81b50e72 0xdfc35f86c103aa)))) (q (q (q (w 0x8ac4b688610fda 0x6d403380bb0c76 0x21843f681d502c6 0x32840c0896b0c76) (w 0x299438d87230ab2 0x1d643ad80790822 0x12ec26885d50eaa 0x2c31983ed0966)) (q (w 0xc5440085370462 0x241406589691bfa 0xf2c15280830be6 0x2c401183a701be) (w 0x1144b180491c96 0xb400380010056 0x1e2005c64b0156 0x14c410281470bfe))) (q (q (w 0x204c299896a8047 0xac0228cc10046 0xb44b18905000e 0x8a024c00b0156) (w 0x37c04183090152 0xac00386ab0092 0x2c59c8963008a 0x211c3208e4c8047)) (q (w 0x1c0228cc10b56 0x392c59c896b023e 0x126015806d1026 0x1b54357857d1c69) (w 0x47c2d588610c82 0x1594262837712d6 0x11448288130092 0x2ce400383e512c6))))) (q (q (q (q (w 0x8c0368e4b0016 0x126055802d0056 0x1702033c2470911 0x25aa03cc5590b1a) (w 0xf2c482880100ce 0x1b47258049074e 0xf940058b390046 0x2e01580ab005a)) (q (w 0x6400a800f06b9 0x2f4c4fa84bb001f 0x192472184b7061a 0x662628198802b) (w 0x3a011c53101a5 0x37c18480191166 0x2c7218649144e 0x2e022802b000e))) (q (q (w 0x5c00680130035 0x1c002800a8033 0x41d4400b8056 0x2c00080f68037) (w 0x21cc1db87768017 0x1264ee89c1122e 0x3a033c0010465 0x51c2df84bb0ab2)) (q (w 0x20e29882050046 0x3a054c001030d 0x1032055c2110b32 0x1944f5809f047e) (w 0xc543f084a30e8e 0xac0028006815b 0x14ec02c852e816b 0x132c698865f02a6)))) (q (q (q (w 0x7ac0158985102a 0x70202cc0070016 0x8c05dc5bf0ab2 0x16d43bd82191276) (w 0x14b4015808d08ee 0x8e00580070806 0x54c18680791689 0x100c01188210996)) (q (w 0x1b1c00c802b00b2 0x25f2011c00b000e 0x1d5c71486f1031a 0x49c2b6840d107a) (w 0x218c64d82470bf2 0xa4c583859712fe 0x20541068d310cbe 0x640158985120e))) (q (q (w 0x2c0f580b5005a 0x3a011c0070046 0x132c03c85c30b2e 0x8c2968403008a) (w 0x326a011c00b000e 0xd6c36683e91636 0xc015838f00d2 0x261426586690ca2)) (q (w 0x2ba02cc00b000e 0x77430387ef0ba6 0xddc6ce827b057a 0xdbc1c580ad097e) (w 0x47c02c883d19ee 0xc340028c87120e 0x2624265865f02a6 0x640158001130a)))))) (w 0x7ac01680230a2a 0x2cc00b000e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072697),(1,9408924972659309617328),(2,123708011634809),(3,1835129),(5,1638521),(7,14631420108),(10,9408924972110761697320),(12,1335349),(13,17047388281),(14,164716273852857552299214642905240991768605),(16,347128061958818792125663133050634053779496),(17,1148505874030305304),(18,59156649663194098976360092661241380869),(20,8782545832198088765692615363829798),(21,1572985),(22,14362288214),(23,515044718053547161499015979150),(24,15033172057),(25,64986515060305552884154408),(26,7969880750134456926341),(27,123709488275657),(28,8892393605753495486504),(29,515042602433362833698198765704),(30,17047003262),(31,4888617852787141735421440280436872),(32,596753596976872535763031662740),(33,1148524020133732499),(34,1966201),(35,8892402627248280838349),(36,6288175926842787762340842975961129),(37,65968618583419216146528560072083316754),(38,631407757643108832677422596136),(39,886396201694690895436865437737),(40,7261699396540531673183690857160759),(41,7674638256168252833927),(42,2843673084729860072753307483906438500072046727),(43,534847527736942039470343078020),(44,9408794328681924698152),(45,113262516691087),(46,510087820219872651512143593616),(51,139648178266136),(54,12953264180),(55,2072663),(58,19948751844240868136501252),(59,79723788034088),(61,69521167556555819269013545),(62,9408924972110560370847),(63,79723788017704),(64,1013430327178821792),(65,8892344075504248692889),(67,110510113595432),(69,110510650499112),(70,110511187370024),(71,31133566345106709893341209),(72,9408708772937080242216),(76,1207024624592855044),(79,8560081975006121230376),(80,72846082630497610763542661),(81,72845898136035275568423069),(82,631425591254379601259461312565),(83,8892344071655152689311),(84,139650191532086),(85,68010305574074396729147551),(86,2587126029067574139495741293155989289584238614),(88,1491011),(89,8892393618949245837488),(92,8892235973168259457064),(93,68010268680586249645924512),(95,515045321926098099812703469702),(102,328070753989183694726931544290161109573828),(104,31133566489222998286213145),(115,4665479150427130598729029706391574),(117,70124191570776442023223336),(121,8892402626147359522989),(125,65289927318514506325500039),(128,1135043454063018049),(129,8892199942721973256232),(130,954848893111279751),(132,7822122130718134927413),(135,14647012049144898576388),(137,26599578003701240913141779),(141,1013428123457339524),(142,103366958029716727928135687),(148,16711680064),(150,292184982837694851586086641686),(151,828762946817548328),(153,60755311558117602966536327),(155,968387732828315801),(156,107599010100150317097590829),(160,999917878961758355),(163,8892344072205713907872),(168,9408852906268775669905),(169,132506789158952),(170,65289410719603500497707143),(178,217895582757038166813528195080),(180,108504892618945568815964185),(181,77077322994646862515134621),(186,72846303856306410151280680),(187,8458074322377402419131193340895253),(188,84122438516868),(190,65289853400928323191906440),(196,959367336615452819),(200,13135149190224514719780),(203,1607818055877165076),(209,596757224935098662196595654792),(212,631422266302547293607248191650),(213,72846340790326953545629736),(214,93696104699460626541699079),(216,68010268667072701447536797),(221,6715326495144419696774),(222,2040001),(223,302093036513242585241462652948),(225,122607224676495),(226,7637807818416556556438),(228,93696104730988573517668377),(232,26296534901074886576562205),(237,711654512695975969),(241,93091900251237576014536729),(243,240186966387719751873025220630),(245,1148541614467653792),(249,31133566345106709893292054),(262,8892344074403931488409),(263,1148519072331563158),(264,8302021240249243664543),(266,139102985756733),(270,11363757328498919055401),(276,126034501659974902866935813),(279,95118829854760),(280,125905692565544),(283,16980582614),(286,1026915284114505781),(289,2150190453584585897409895756611588),(290,76170628643448888942133404),(295,72844901899241662652326041),(296,100617059360808),(298,11437373174605322559519),(299,100616522227752),(300,127005875298344),(301,1121528812863168552),(303,1013427027905683604),(306,1035927981531652230),(307,7084382990301290471465),(308,11400231966485950660616),(309,77076142236367667170844712),(313,11363757328497979400217),(314,17047691390),(316,1085494517682479280),(323,8560118009300832780328),(324,9150449853403419287593),(325,124825059259460919339827231),(326,8560118009300832550952),(327,8560118009300698333224),(328,1148536115432972441),(329,9408924968810615922841),(335,4706083593995028985776417889378436),(337,532378297082370994418030665769),(341,140203706245335),(345,9408961001457536655543),(349,8892375591354986004653),(356,584376917737195180433704517769),(357,4300257099864993048043846396747798),(364,139103321989303),(366,113260906135695),(374,14610298719827592028177),(375,89464348029149190027550728),(376,32521845915531629119176253086813916266607652749348),(378,8892344070555641061533),(381,72845750530553640209555601),(384,1032473428561901739074327486470),(385,77078356169914583492591640),(386,132503030833192),(387,58337607600940520094040209),(390,132504104607784),(391,132503030603816),(399,702645114753835061),(404,869299743725289634),(407,846777896022474804),(408,8486475169635620995239),(409,1396149973036613654),(410,9408979020801700765858),(415,9298172441277165543580),(422,106115288719400),(424,123709488103488),(425,101717107744808),(426,136901614297128),(428,106115287646248),(430,9798992004),(431,9150296712871999447073),(432,16711688345),(433,136905372803112),(434,70125113953016125653721128),(436,9150418326556760252457),(437,8892235975917911023656),(438,1013428127148802112),(439,4300262072179287357379657932677142),(440,136354877857879),(454,9150287705672744706081),(455,869298643609600157),(457,1148541614534877382),(458,106115557072948),(462,631415616694129672019758039197),(464,6247232244784786599469680049668102),(469,136347965464663),(472,15089733919008555704326),(474,41875570502413332156125882330327040157),(476,1022570210552941657016003649558),(477,1144052860461187137),(478,139652204830785),(483,963886876610732057),(486,38387195256940211869229097),(488,8892344074405139898569),(489,1148536114023514271),(491,140203907211423),(492,864796144030818462),(493,1144019871287582878),(496,8560262142083443753095),(500,8892375591354986143917),(505,14362280022),(506,8892344059556766269576),(513,1013427027905683616),(514,1135037413527748797),(516,16711843940),(521,178125984538633),(525,138555176001601),(528,1144050653183541345),(530,139103321989175),(533,103367511432038939214684179),(534,1144052860461187169),(537,574474001738252496559116836999),(543,131402243891334),(544,11474338740137988890665),(547,1035945575865442438),(548,2040039),(552,1144037459043811393),(553,963870386418819095),(554,255046176753645897292802596905),(556,68009936571630681253355656),(563,15053020595190753755202),(565,6937277362911205783907758458003481),(567,84628054184645643940839441),(569,1121520016971981000),(570,824250550828695592),(571,106115288473640),(576,871539107576435633693263134737),(578,66498890031626076663390340),(584,9150598491986426708088),(594,1785000614550746757140843417747476),(603,132506789404712),(606,128108608430120),(607,217903743264660562530653118484),(611,72845639850089197952245800),(614,16711123008),(619,2454463747326441646688199405412374),(624,1144000075648671772),(625,860287595594170409),(628,574473699359210129510244614277),(635,84625951183758698876117000),(637,9187564039927376830671),(645,314463066328920223972717699092),(663,72845750562080487002808360),(665,36573806464465124410597401),(670,1144050652847808599),(671,1121528811856789657),(673,8892199941622528712849),(693,11437373171306787676191),(695,1117010363855863905),(699,1144050653183541313),(705,7969930299079092658311),(709,139104865665144),(714,309514329519489523862856769561),(720,140202430939295),(722,65289853441460719838240915),(724,9408956492908697215096),(734,631415314462674765064131125410),(743,5030582340612753309935096401281144),(748,8892344075504248758469),(754,1783485376896278532),(755,1076477972511776935),(756,1148545463832207567),(768,132506789404792),(775,869298643609600052),(780,1135043460841766965),(783,93393320049403090404974596),(786,314466089676486928673389355028),(791,15975272215088604815391),(798,9408956492909435781240),(799,1135037413527748780),(802,1744948),(806,1135011021691519029),(811,1144045712428351662),(814,65289410679057909711839367),(815,77077913371531360362569890),(822,9408852908468806017232),(823,217895582757060687011158106117),(827,16644014200),(829,2040048),(830,954848892909838389),(841,8892344074403931431057),(842,5756068781163868618805),(849,16644874360),(858,89464348038143194538647559),(875,11363757328498918924313),(881,139652204601409),(886,77076142272404161106780313),(887,1751936540138848260),(888,3481897),(890,631424382328704118863275958397),(891,1148539963186798743),(893,5679688765314820223766069048975380),(894,1842008532686258180),(897,3514653),(898,3547445),(903,3481873),(905,1148536116775346377),(908,1135043453593067585),(909,3514649),(910,3547417),(911,16980574328),(912,3547421),(913,3514655),(914,136347764326487),(916,8892199939422029078685),(920,2109588490735310581555671108599816),(922,3547433),(923,13208413748962578186278),(925,1085493418036633776),(928,4462664967283202742408972254486662),(932,217895582830901704302031716372),(933,160950945671151468505186172948),(941,3547447),(955,11437445230550093045801),(961,3383639),(963,8117414155484147056661),(968,125731864331660682236395552),(972,3416421),(973,3481957),(985,7859218300090709098629),(987,15237560108916392214578),(1000,3416445),(1002,3137817),(1012,68009493665100585403318407),(1024,711652309847171095),(1046,126034354072493372836585513),(1064,8892344075504449691793),(1085,77078319244940828349309135),(1089,631424382328659081766752018552),(1095,37056632180424777868648959363538632844),(1097,77077913371520365246292130),(1099,1035953266741813289),(1103,13134545706772720951337),(1109,8265145769249180598430),(1118,8892199942722308776081),(1123,1117012568181407864),(1142,9408807868623234719903),(1143,72846340893926240267346056),(1153,9150409303414520447096),(1159,126456051982423),(1178,72846340934460285912645768),(1196,1116972980930379896),(1207,8892402629996791210129),(1217,11363649245956354228265),(1250,140203705229375),(1256,26598397412080523434762265),(1266,12618009843414641926169),(1269,3383607),(1271,2393542229418190921537392270819348),(1273,12617996333166656643094),(1274,1085498367650930864),(1276,11437373172956055117855),(1277,1148536666664984729),(1278,139654890127481),(1281,833250051756654632),(1283,68010047175525681025196168),(1284,65289115531152180200521864),(1288,14563876984),(1289,14563606552),(1291,9150310206077084893214),(1293,77076142159802075190575246),(1298,2150190453584401461496005454520324),(1299,140203907670206),(1300,1148550411634352311),(1301,1148519072331456665),(1303,833231906056503320),(1305,9408812373322373521543),(1312,869298094524981415),(1313,8892344075504718618825),(1317,2072696),(1322,262470492037476332793191841836),(1324,9408708773486836048025),(1327,139654620700759),(1330,3416373),(1335,1148522920622260386),(1342,3383655),(1343,57429880105953286979477646),(1345,9408852906269245431961),(1348,76171219038349435975893189),(1350,8302007725051375820960),(1355,703187724824897537175839735820),(1360,7969952819276588228756),(1361,16711860310),(1362,2040008),(1364,1693419987257720873),(1366,1387141674270367780),(1373,1085498367650955437),(1377,76171219038349435975893196),(1380,10330573015638421454853),(1389,16712016084),(1390,16913473660),(1392,93696104744499372399837215),(1395,26296424243129542303227924),(1396,2039860),(1401,9150553435095270719608),(1403,140202833797310),(1405,8892344075503443386521),(1407,140202833592479),(1408,68009198625294443101831325),(1410,886468435123296014099766763527),(1411,8892344073854175944857),(1413,9150409306713055330424),(1414,16711352344),(1417,8892344074404938391697),(1418,72844901921771755551326367),(1426,389300641935207681905832873525591345864708),(1427,7969822190145161576581),(1430,1117009262330716185),(1446,124825059259460919339827225),(1453,1148541614534877334),(1456,9408668240540165488790),(1458,1148524020133732502),(1461,1139516821281816738),(1468,9408839372378203242655),(1469,26296424243129542303277076),(1470,26296534923593984560586772),(1471,1148550411634647175),(1473,3456759802610970293228846808983953707041439748),(1477,968380035106267295),(1481,39549238965584192134316546891953938440),(1485,108202698242201285109932073),(1487,1148536666665377993),(1488,9150589481488032718968),(1492,9408708775685859311775),(1494,33249260523575288963399721),(1497,140202632208543),(1503,999917329072070806),(1504,140203907670238),(1505,140202632290487),(1508,65289853400915678338400403),(1513,9408924972660920287408),(1517,1148550411634589886),(1519,1148550411634532553),(1520,139650191532151),(1523,1085473625552068770),(1525,1040449725718405270),(1530,93696104699460626340372505),(1531,140203907596495),(1533,138554371768461),(1535,9150490368207477612664),(1539,136353804632183),(1540,1148539963052490914),(1542,1040453574143418569),(1544,1148539963723579554),(1550,72846304000439192561197192),(1551,9150670547930928717944),(1552,1135043454063018081),(1554,2941239),(1560,130869466784905209873350673),(1562,72846082657523606574604447),(1566,136903426236569),(1569,138552693219393),(1571,140203907334319),(1573,1117002665260949529),(1574,93696104744499372198453273),(1578,1148550411634417862),(1581,8302007724501753921695),(1583,1035950524204638342),(1585,76473450290564718738555040),(1587,9408924972108614082722),(1597,103367511418528140332621849),(1598,37222603058978762911321896711393214600),(1602,586853704731496090487578239174),(1603,8892393620598513279152),(1606,9187564039927510933664),(1608,84628054391829918900232200),(1610,1085495065357164625),(1617,591805464962424588981524570308),(1620,1139543211641413805),(1622,8892344075504718635209),(1626,1139540462862344349),(1628,1387141674270367764),(1629,1148536116774953113),(1630,62266801009150399167463567),(1632,1148550411231813822),(1635,1148550410023739551),(1645,36573843357952170841579545),(1649,1148541614736023735),(1652,631425591254555267487008948396),(1659,954848886466486293),(1660,8744747577974843482260),(1663,990909029500002437),(1665,11437373172956055117849),(1668,140202833535135),(1671,1148550411634647206),(1674,93091014645392451370721300),(1684,8892344074403931463833),(1685,65289115526649130328965268),(1688,8892344075503443116185),(1689,9335137992515777699993),(1709,13134568225872583925796),(1714,84628054391823321830498329),(1716,3984960646211910934569),(1719,1148544363179597958),(1734,9150301217023463555192),(1735,9150598491985956544632),(1736,77078171598925696362324088),(1737,9150598493085333971064),(1738,11363649245956488470569),(1741,1035937327917416615),(1744,9408956494009484279928),(1745,5172611206156221633643797888123037),(1748,2048763556934763688188181169250326),(1752,5172611206156295515202283514495110),(1754,74962293160180313788874872),(1761,77078208564472535988822173),(1765,9408924973208125710498),(1779,250090486701993780275893706760),(1780,15237402452140222750751),(1782,72846082535910472508784797),(1783,32521098986229269059160628604480400799472944488484),(1787,75263934301249864729862270),(1793,136898996650116),(1798,67405252188283597323616392),(1799,9335169515514951745656),(1803,337597993417555398603645537157751930953759),(1804,70125999545369695016329352),(1806,1117002664724062233),(1811,1022569605757963434224976732191),(1812,93997782959210404992327709),(1813,217895582757101217208311398420),(1815,1906764406486521671394827677384724),(1822,314463369556499307610327195673),(1823,10367493556174091345942),(1825,1148550411634614491),(1832,1906764406486521671394828080062484),(1834,93696104915636158239940630),(1836,1013430327178879126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2675971 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1a629680bb0b85 0x1a42cb858d001d 0x14cc48340798806 0x197c00280af92fe) (w 0x8c03c898500b2 0xac00381eb005a 0x3a011c0190016 0x100c03480810956)) (q (w 0xc34334801b0a5a 0x27f4265802b02a6 0x16600580070002 0x26da05ac0230035) (w 0x213402489c11c52 0xe2c22a801c8093 0x13844e789b91386 0x2b0c30180490db2))) (q (q (w 0x204055800f0956 0x1a417a868f005a 0x2d401b852d0806 0x2c45f080a900b2) (w 0x8c4fe84cb000a 0xac1ef8001000e 0xfac143401d8016 0xaf402a8af704ca)) (q (w 0x197c2c98c1107d2 0x19440018c870032 0x54c265830d0cd2 0x114c28a836e8047) (w 0x8c0168989102a 0x40228005120e 0x8140fa81ff0016 0x8e003802b003a)))) (q (q (q (w 0x3c2ac858d1485 0xc3348ca3082a 0x132c32f8153061a 0x8c01b852d008a) (w 0x64005802b000e 0x1c00289068047 0x81440a40498056 0x16600e80070056)) (q (w 0x218c4bf808f12f9 0x18cc30c408f8c16 0x12402c808f190e 0x7d42c98c110612) (w 0x8c00580190cbe 0xac003801d0d56 0x2052024c0450002 0x14024802d015e))) (q (q (w 0x6400580450cbe 0x1c015801d040a 0x336c41940498046 0x206a02cc80b10b2) (w 0x23e3ff881d025a 0x145429984d71089 0x225c02c8801011e 0x197c347869b000a)) (q (w 0x12401b8045005a 0x72c00c800b0046 0x7410281f503fe 0x6c00cc0070056) (w 0x21cc71e884c8047 0xc34056404993ba 0x213c22989fd02a6 0x145402486d9007a))))) (q (q (q (q (w 0x140548037005a 0x7d410280670016 0xac003801d03fe 0x88c01180190002) (w 0x21d442789b913a2 0xb428a80490db2 0x2a401180370d1e 0x81400c8067000a)) (q (w 0x1c00e81ff03ea 0x66005802b0002 0x2c0402681050041 0x19a432888950c1e) (w 0x132c0a9830d002a 0x2c0038359008a 0x56015801900da 0xac00c806d1029))) (q (q (w 0x860008988803b 0xfe439b83a702d1 0x372c1ca8393084e 0x14842c980191822) (w 0x91c00580070056 0x1bd44bf897d112a 0x29c355860b10c6 0x1140028bdf120e)) (q (w 0xac00a80070016 0xcba00ec021003a 0x15415e8e590376 0xfa455d8c870af6) (w 0xa8c37a8309072a 0x241c010801d112a 0x29c33681ff067e 0x4355852103d6)))) (q (q (q (w 0x54363801900da 0x1c02280050996 0xcca000c02b0016 0x19043ad8b4d138a) (w 0x2aa407387cb0f82 0x197c4bf82470bf2 0x22541e38907023e 0x14000802d102a)) (q (w 0x2c0038015008a 0x6c015801900da 0x400c86448003 0x2ac25585ac8003) (w 0x51c2e180811586 0xadc15e828e800b 0xd1c1178474800f 0x562b6800e8017))) (q (q (w 0x5c00680130235 0x2d84005828e8033 0x15742de800e8017 0x32b429080190ada) (w 0xb242ea40198b26 0x30441188633051e 0xc39d800f0b3a 0x3a00dc153061a)) (q (w 0xf2c1e985a10576 0x4f4005401d8006 0x2e1a6808d0086 0x14ec10281a3007d) (w 0x860a9808d08ee 0x192415585e9001d 0xc3432484b713ea 0xae59380568047)))))) (q (q (q (q (q (w 0xb66878b7f09c5 0x2ca01ec3150439 0x11c007403f8c66 0xd72021c6491c86) (w 0x3600b800d0026 0x23ba009c0f902f1 0x1a5200bc153011a 0x21c24384850e82)) (q (w 0x2fac230845b0866 0x3420a851d086e 0x11e1cf88bc808b 0x231a024c25116d5) (w 0x2e7c1ce85cf1542 0x136006851d1106 0x292c38c405592e6 0x166525841b00af))) (q (q (w 0x19e1118197113d 0x1b635886f70a0d 0x23e374868b13b1 0xef2053c3d108e5) (w 0x29c00784c50cda 0x1a144bd852309f6 0x154c3408add0cf6 0xdc4b940a780b2)) (q (w 0x1644d480a9930e 0x8541e64059814e 0x6f409440a79ad2 0x274c056c0590157) (w 0x2c6056871e815f 0x2c44ec86db1351 0x12b470640b3815a 0xdfc1d98a54816b)))) (q (q (q (w 0x119c1d8874913de 0xe243a440bb822e 0x45c23380bb0762 0x155c02a884a8177) (w 0x26a405889d9130e 0x2cc4ed80af0aa6 0xb6448a4055815a 0xd346f640ad884a)) (q (w 0xdc4c340af801a 0x6f405480548163 0x15602c805506a2 0x12f45d0859f0089) (w 0xe44b94045981a 0xf4c2d088c70c72 0x45c43883cb198e 0xe2c36d8e2b13b6))) (q (q (w 0x784186871f13b2 0x3418a884b01c2 0x2e0c04b80748073 0xebc0c1815b003e) (w 0x68408b824b049a 0x21c45fa81c9033e 0x744f5871b0e06 0x1b5c4ed87470e9e)) (q (w 0x1a2c4ec838b0db6 0xe46258b2d02a6 0x271c02a83150d4e 0x3840f0830d12ae) (w 0xfe200ec00d1096 0x341a683410092 0xe61a68b8a803f 0x70c264809b0181))))) (q (q (q (q (w 0x2bcc03f8bc30c7a 0xf14052820b068a 0xe436d89db0122 0x1c7c4ec834d061a) (w 0x26a44df801d122a 0x261a00ec9d31046 0xe600e8973008a 0xa1c10580770065)) (q (w 0xd3412c817518c6 0xce00684b7061a 0x2454312868b1659 0x26a401c88710066) (w 0x276c411884b01c2 0x30844e9801d0046 0x26a400e802313b6 0x1584007401d93a6))) (q (q (w 0x21c07540238ae6 0xe742b9800e8067 0x3428e804d0e26 0x276c4b98987001f) (w 0x744e989a90db6 0x24ba00ec71f13b2 0x7600e89a900ae 0x1dcc44f847d0825)) (q (w 0x2efc37e89bf0c7a 0x133c08680cf183a 0x1c0c3fc815f033e 0x1cc035879b0e36) (w 0x19bc3a6874f00ca 0x26d4111827302ca 0x255c02a868f0a3a 0x276c4c3838b01c2)))) (q (q (q (w 0x25cc38f89d90db6 0x26a40f089d3003a 0x26fa01cc8231096 0x231c184863900a2) (w 0xf4c5ed8915183e 0xf2c47685a70b42 0x116006868f136a 0x43c0d982ed0179)) (q (w 0x614039809502b6 0x9b401382428093 0x171c2fb80670272 0x56c0868beb137e) (w 0x26d41118957138e 0x2646ad40278d1e 0x307437789bf0e16 0x9c032807100d6))) (q (q (w 0x60c02487f9099e 0x6840228871030a 0x1e6c38d8703033e 0x2e7c53e870f0de2) (w 0x276c3a3874d0e9e 0x27641c586db04e6 0x271c02a892f1496 0x3840f089d312ae)) (q (w 0x88c2d8850f1096 0x312c596868f136a 0x7441189a90072 0x208c01c8b2d011e) (w 0x3c216401d9352 0x3e4d489870d16 0x764b9801d13a6 0xe2c07082691971))))))) (q (q (q (q (q (q (w 0xe6006838e804f 0x29ba022c00d1629 0x345b54049801a 0x1460068b78809b) (w 0x224a02ac00d060d 0x346084059801a 0x1de0068be680d7 0xca203fc00d18cd)) (q (w 0x346d1408f801a 0x25e00686ec812b 0x1ca204cc00d1811 0x34020409b801a) (w 0x2ce006865e8083 0xf4a05ec00d0769 0x3400540c1801a 0x6e006801a8017))) (q (q (w 0x9aa064c00d0351 0x3412740cb801a 0x360068334819f 0x9a069c07309ed) (w 0x10fc4b74027822e 0xafc16080530186 0x1541ff83c3011e 0x72029c4d1040e)) (q (w 0x1b6c33b401d8152 0x2904198405593b6 0x220c14f400d801a 0x3405282650012) (w 0xa3402a801b0016 0x28bc0a9830d011a 0x25cc29489d302ae 0x21c2005c92f003a)))) (q (q (q (w 0x1ddc70783b7026e 0x1a3c4da8e29014e 0x24544b9884b003a 0x2c4df89db130e) (w 0x1a8c4da400d9352 0x27641c583cd0037 0x26fc4258915001a 0x364ed89a90016)) (q (w 0x3ec3d9807b12b1 0x261c1a7813d0a52 0x24bc00e8973001a 0x13a006c9a90016) (w 0x6b418083af0f42 0xe2c314862b0eee 0x27646b48e290bee 0x32ec34589b510e2))) (q (q (w 0xc54425801d0d1e 0xa4448a89870d4e 0x74497800b001a 0x26a402b89bf1352) (w 0x315402a89a88017 0x25cc4e9800b086e 0x25cc00789730162 0x241a005c0a913a6)) (q (w 0x22c70c400d987a 0x7633d800a801f 0x2a02ac6db1265 0x1ba44c4407b954a) (w 0x24cc36d84cc814f 0x2492054c00b037a 0x6f405480b186da 0x1b8a054c00b00f6))))) (q (q (q (q (w 0xdc22840c38d0a 0x2b741de868115ba 0x1a0405480c3006f 0xca054c00b00f6) (w 0xcc41338e03060a 0x28cc1eb806d0282 0x6f422480c10b4e 0xce29386110d62)) (q (w 0x1a0405380ab0015 0x3a036c00b0d0a 0xf64045830f0076 0x1b4c104826700b6) (w 0x164c0f582b316b6 0x1ac40de80190996 0xcc2938b9f0c22 0x1a14036897a8033))) (q (q (w 0x7403d80a90032 0x1ba44e040198016 0x26dc2208ae08067 0x1ba4353824710e6) (w 0x13341b080548077 0xd8405840558186 0x16c340803680b7 0x245a01bcaa500aa)) (q (w 0xce019803b0dd2 0x25ec0f5816d16b5 0xd5c4fd89210066 0x14fc341825b0d0a) (w 0xd845528681006e 0x112400e80190a56 0x384252400b8016 0x2c39289988033)))) (q (q (q (w 0x7e186801e803b 0xce0f4803907ed 0x1dc0c581c500b9 0xde0f483c30622) (w 0x144c48a85950e49 0x108201dc00b1332 0x27644e983fd012a 0x1541e5842080ab)) (q (w 0x212c34581e913b2 0x54c411868f0076 0x274c497830d12e6 0xec0f989b48077) (w 0x245408f89870d1e 0x26fc00589991046 0x14b403c80048077 0x164c384cb0d1e))) (q (q (w 0x2b400589d302a6 0x299436b884a80ab 0x39541b487550136 0x285c05689d900aa) (w 0x274c4df803b1352 0x301c4b981af125e 0x208c48a811f062a 0x108201dc00b1332)) (q (w 0x276404d80bd1752 0x1a3c300830d03d2 0x165442589d3130e 0x144c03789d9122a) (w 0x15600589991046 0x212c02a83690135 0x208c48a85130b2a 0x266403789d913a6)))))) (q (q (q (q (q (w 0x285c00240558016 0x1bc30080551352 0x274c00589990076 0x164b981af125e) (w 0xee12880870355 0xf0c00f804d1616 0x223a00fc153125e 0x83c028845b027e)) (q (w 0x19ac1f48415092e 0x16842238c1f118e 0x193436d89db198e 0x40c1fc801f13b2) (w 0xc340a983c30016 0x274c49780b9069a 0xd7200fc00512e6 0x7c0c480330076))) (q (q (w 0xd3418681530786 0x25cc49789d30172 0x2a5a00fc987000a 0x1cc6ad804b0bca) (w 0x19bc3cd871b0e06 0xe2c3a6874f02ca 0x78408980e104e6 0x255c00e85130446)) (q (w 0x26fc411800b1332 0x2c2b74033803e 0xdc08687308077 0xc443fc81e500e6) (w 0x311c4ed403785d2 0xdc1fe803b0072 0x266441185130786 0x26d411185f70016)))) (q (q (q (w 0x212c4e981e90d1e 0x24bc34789b50066 0x261c00f89bf000a 0xce514853c803f) (w 0x1400f800b1332 0x1242002c9d3125e 0x261c61a852d18b6 0x25cc00289a9142e)) (q (w 0x1649789d3035e 0x2e0c31480e30451 0x92c09c84290176 0x27945828c7b0856) (w 0x29f414583b90ad6 0x1c543cc89eb0f06 0x76428981190e2e 0x7e2e383150b02))) (q (q (w 0x1d40bb84b50f21 0x2c1427a85550c52 0x1e0c53e83b908d6 0x36c56481630b02) (w 0x464289801f02be 0x120403a403783b2 0x1604235811d0aaa 0x144c08c8ac902c6)) (q (w 0x89c556404b83b2 0x340c1d98b830712 0x12c3c4875b0ad6 0x36c01b87470f1e) (w 0x7400f815f1592 0xc544c3868f136a 0x144c08c89c712ae 0x14438882303b2))))) (q (q (q (q (w 0x2c4cc8371137e 0xfe41e289da803f 0x32542d940378756 0x12e1c585570d86) (w 0xeac01b809513b5 0x19d4025884b009b 0x1f443c1879509ea 0x46438b87150e3a)) (q (w 0x160441181d90a26 0xdc4186815310e2 0x19dc497834d1332 0x144b9801f122a) (w 0x8f2025c00b13a6 0x82c15c836b083a 0xdc0328091051e 0x38436d815d13b6))) (q (q (w 0x76428981191096 0x54c4cc88711046 0x19dc497834d061a 0x1a3c00580050b5e) (w 0x109c02689d312e6 0x54c438882313ca 0x24bc1a68999061a 0x2c002801f122a)) (q (w 0x274c4b9868f0096 0x6ac16e8c7c806f 0xc04880930966 0x276c0d085b300ca) (w 0x1b6c1c5855702ba 0x144c08c884b01c2 0x21c42c0882303b2 0x24bc18681531332)))) (q (q (q (w 0x142d789730cee 0x1e3c026800b13a6 0xdc3c487830e42 0xc340a9868f0096) (w 0x2454497834d1332 0x2c4e98973003e 0x1e1c4f7401f930e 0x289c5e083a70a9e)) (q (w 0x231c33180230586 0x19240018ce9012a 0x276c425868f00b2 0x301c36d8595130e) (w 0x7642898119122a 0x54c00288711046 0x274c497830d12e6 0x266400f806f13b2))) (q (q (w 0x28a421040378016 0x7c03789d9006e 0x2c4cc892f13a6 0x36a471f8d64803f) (w 0xde2c085130232 0x11c3ce8c310ff1 0x32a4313808f1ab6 0xe82023c575196a)) (q (w 0x356c08e89f30c52 0x29943cc8783113e 0x12e11187170e2a 0x22f433382e50071) (w 0x2745fd808f0622 0xc440fd80c7018a 0x11bc03287f9099e 0x11c4ec804b02c6)))))))) (q (q (q (q (q (q (q (w 0x245408980371096 0x1a3c4da81f30446 0x24bc4e989bf130e 0x208c0ec85130232) (w 0x266400288710b02 0xde00f89730016 0x1fe41d380731725 0x192404a854307f2)) (q (w 0x276c425868f00fe 0xda436d8595130e 0x764289892f122a 0x7c00288711046) (w 0x1bc4ec89d30c02 0xcc0058999006e 0x266449789d3006e 0xe2c00c401f8016))) (q (q (w 0xce17a89868033 0x274c00c80379096 0x266400288710232 0x2b44ec88230016) (w 0x25cc497801f1352 0x5743ea86ca8033 0x1c1fc8065074e 0x328c20a863f080a)) (q (w 0x16244c3868f0a5a 0x2b44ec81190d66 0xd34005899906e2 0x54c3348641190e) (w 0x38418689730996 0x274c057884b039a 0x26a44978019122a 0x208c0028871003e)))) (q (q (q (w 0x1ac2dc845a8073 0x111c46382c1091e 0x338c00180910192 0x2e4643803913b6) (w 0x2c0a9830d069a 0x26a44b984cb125e 0x6448a89d3003e 0x29940f189b48033)) (q (w 0x35944c387170d1e 0x21c4411800b1332 0x26a405689d9000a 0xdc00c892f003e) (w 0x24bc00f89a913a6 0xe2c717401992e6 0xe608c80e1039a 0x162405689d91046))) (q (q (w 0x1443880b313b6 0x25cc00c800b1332 0x274c497801f1352 0x26a44e9892f006e) (w 0x118a00cc973003e 0x9c032809f1b36 0x1762013c1cd122a 0xfe41e286570956)) (q (w 0xa5c15e8027069a 0x328c20a863f080a 0x2b44ec800510e2 0xbd4425868f0a1e) (w 0xc343348c87130e 0x24bc00f89a90996 0x6470e89d302a6 0x9e411800b1332))))) (q (q (q (q (w 0x24541a68259050d 0x11b431f82bd0a16 0x276c2488a430b5a 0x321c01380b304f2) (w 0x144388153061a 0x212c1c580e10d1e 0x38744e9898705ea 0x208c00589990032)) (q (w 0x7c4d480ad13b2 0x12b42484027925e 0x81c5898069006f 0x34c03287f907ea) (w 0x9cc3a7871b02b6 0x3840e680270446 0x1a3c17a89b51096 0x642878e1d130e))) (q (q (w 0x7c4d480ad13b2 0x24bc00288710232 0x274c411800b1332 0x261c2b38a42800b) (w 0x15fc4d481010033 0x25cc4e9800b1332 0x79a00fc0050afa 0x21c45d98915023e)) (q (w 0x644d485130b02 0x274c411800b1332 0x212c2be8973000a 0x21ea013c01f13b6) (w 0x26d42488de702a6 0x274c4c3868f1486 0x11e4118973000a 0x1c04f833d0da5)))) (q (q (q (w 0x54c1828c87057a 0x1bec438404d8132 0x1d3c296871b02a2 0xfc4da8d15130e) (w 0x13403987f90616 0x245404c804700ca 0xf7c0058999097e 0x384002838312e6)) (q (w 0x199a01fc9d31046 0x1d34174879b0322 0x88c68a874b137e 0x11e1d3860302a6) (w 0x193c660887b136a 0x16ec4c384910d1e 0x26a4265803f0a1e 0x276c01389d90dd2))) (q (q (w 0xe341c180e1003e 0x208c00289d31096 0x1200fc57d12e6 0x15a4521402780ae) (w 0x9c4d48987009b 0x25cc4e9857d003e 0x146005858a803f 0x1441dd40558e32)) (q (w 0x166c01f4057800a 0x266401c887100ae 0x212c00f88230016 0x9c4d48005071a) (w 0x3a01cc05113b2 0x11c43d400f82a6 0xe0c1c6864f1982 0x132c42580e1000a)))))) (q (q (q (q (q (w 0x261c34789b500a2 0x274c02b89731046 0x317a01fc0271352 0x19423284590c06) (w 0x34543a7871b02b6 0x97c08c800f063e 0x36844388209082a 0xfc2488a430b36)) (q (w 0x1a3c4da805700f2 0x132c01c850f130e 0xe3407080271352 0x274c00589991096) (w 0x25cc411800507be 0x132c0b58986801f 0x21c41af8e508073 0x274c00589990072))) (q (q (w 0x3c00f89731046 0x26a4002801d070a 0xd0a00fc057004e 0xf842c181530512) (w 0x28c2e789150092 0x21c420a825f16fa 0x15a4026816b1b42 0x15c00f850f130e)) (q (w 0xe1401389a90996 0x274c0058999003a 0x3c4b9800507be 0x97c6d0804c800b) (w 0x261c02b80271352 0x25cc007800501b2 0x3e46c6400593a6 0x3e0f68a0902fe)))) (q (q (q (w 0x3a00fc30d0195 0x198a013c9871422 0xc343248ce9000e 0x131c27285508073) (w 0x17c031819302f6 0xf1436682650022 0x1c15c866307f2 0xe4274823d0536)) (q (w 0x14d43478017118e 0x234147828d0016 0x2940a9830d0006 0x10844c38005003e) (w 0x274c4b9808d004e 0x1adc49780051406 0x1f44ed4007803a 0x6a01cc57d0afe))) (q (q (w 0x1d54532803f9b2a 0x141a789151caa 0x26641b889bf008f 0x2eb400d40498016) (w 0x28ac52c891505d2 0xe44df80050092 0x21c41e586d50c82 0x15fc4ed857d0b02)) (q (w 0x2f6a01cc00b1332 0x1261e580590b52 0x26647138747007d 0x301c023403f8016) (w 0x11e0058005069e 0x13672a8e290035 0x13448a8135041d 0x26c52c884b0612))))) (q (q (q (q (w 0x1244df8371008e 0xeac4ed8973000a 0x385a023c00b1332 0x26fc51383a7005a) (w 0xd3c48a8315007e 0xb6002800b1332 0x22ac67f890316c9 0x261c36886d30c9e)) (q (w 0x13600283c50016 0x26641d589db0b5e 0x26fc01f89150016 0x25cc01c804710e2) (w 0xe9c3178794807f 0x76c2ab8a270b66 0x245425984cf1096 0x1fc5148bd3012e))) (q (q (w 0x21c4016803f0c02 0xe41d589db008e 0x25cc002800b1332 0x1b6c51389da805b) (w 0x26fc4f58337074e 0xc546ca84550e8e 0x141a78915180e 0xb44c3868f136a)) (q (w 0x256201cc00b1332 0x5540428d8d1792 0x2662007c1ed001e 0x245201fc00b0a7a) (w 0x26644df8455009a 0x3c34789b50016 0x11e002850f130e 0xfe43a383a71bd1)))) (q (q (q (w 0x198c48a82c11b2a 0x192403f8a2919d2 0x21c401f80470c02 0x1a3c4da8039001e) (w 0x25cc016850f130e 0x7435b800713a6 0x16bc002800b1332 0x2e44e94007925e)) (q (w 0x3b40938959122a 0x9c3d9817b10e2 0x2c4cc89871422 0x25cc002808d021a) (w 0x1c49780051406 0x1edc2788b9a801f 0x17dc3a386b914fa 0xc546ca8d690b8e))) (q (q (w 0x276c02489bf0036 0x19dc4b989d30076 0x2454603812710e2 0x140058999069e) (w 0x3e0078007125e 0x197409985350211 0x286c05b80110012 0xc4403b82ff06ea)) (q (w 0x2964663809b008a 0x2d9448a400983da 0x274c0048871024e 0x4340078973007e) (w 0x140058999000e 0x309472a4007925e 0x2ffc0be4009809e 0x3e1a785350b4a))))))) (q (q (q (q (q (q (w 0x2ea466380230081 0xc0118cf88023 0x192403f8ce90cc6 0x49c00489bf0c02) (w 0x3d44da801110e2 0x245400f89990d1e 0x140fb80cf180e 0x212c01f89870016)) (q (w 0x1adc1c5837f0712 0xdec4b989d3003a 0xd1a001c92f000e 0x4a003c35304b2) (w 0x154001400981da 0x274c01089728007 0x24bc00189a9000a 0x51c1088db48023))) (q (q (w 0x15dc0f785311506 0x274c008868b13b2 0x261c00280031352 0x27c25385e68027) (w 0x1bc174821b1512 0x29941c181d1155a 0x15da00dc2550eaa 0x34cc0d889d91b42)) (q (w 0x5c00d884b03f2 0x132c232852f0d1e 0x14ec4e98153011a 0xc4d4800512e6) (w 0x2454008801310e2 0x464c3800b1332 0xd941a083db0479 0x261c347800904ae)))) (q (q (q (w 0xd40bd8021140e 0x14ec49a801106a6 0xc4d48005011a 0x264e9897302a6) (w 0x83c09783051b61 0xd4c00580070012 0x132c29781530022 0x144b9853b13a6)) (q (w 0x261a003c0031352 0x24d40038903083a 0x25cc29d808d02a6 0x26a4002801113a6) (w 0xdc01740078006 0xc442688b1301e6 0x1b2c4da87f90c82 0x1f646ca803d164a))) (q (q (w 0x1d6c0728a650e46 0x27e45bd87550eb2 0x364c4388127076e 0x20c359838b0afa) (w 0x814056814713b2 0x2c4cc89c712ae 0xc4d48531000e 0x402004c84b000a)) (q (w 0x46004892f0d16 0x4e1a7831100a5 0x14c40a38da110a1 0x29fc01540178406) (w 0xd3c1e18d2b197a 0x244c3401b826a 0x266452f86dd125e 0x2c4e9871f13b2))))) (q (q (q (q (w 0x1b74497401d93b6 0x34c42cc801b003f 0x1c7c4ec801d122a 0x144b9853b03de) (w 0x274c4ed80031352 0x64080892e8037 0x2448a401995f6 0x2c1c2d68245001e)) (q (w 0x276436e892f040a 0x14ec00d801900a2 0xc4d4800512e6 0x2c4cc8a5f13b6) (w 0xcc497400993a6 0x2469989d90dba 0xc4d4800513a6 0x261a004c9db12e6))) (q (q (w 0x297c4ed89150022 0x3e4e9800b1332 0x1c7c4ec8013003d 0x2400789db13a6) (w 0x3e00280031352 0x83418880b51b1d 0x22436e892f1a62 0x274c38f89d912e6)) (q (w 0xc4d480090406 0x264ed800f000a 0x814007c079130d 0x266448a81d1125e) (w 0xc4d480050016 0x1242008c00912e6 0x261c26585bb17ee 0x25cc29d89d30012)))) (q (q (q (w 0x4e00189a9000a 0x5cc3a583a70689 0x97c4c3401981b2 0xe0c0e782230032) (w 0x4c6d080a11206 0x24bc17980110016 0xa4c4388007040a 0x26a44b9800913a6)) (q (w 0x1e002884b0006 0x182c20b80430199 0x36842cb8007136a 0x1429d800b0026) (w 0x244e989730996 0x2400780031352 0x1e00189a912e6 0xbec33e80610fd1))) (q (q (w 0x368424a848d017e 0x1a4c4288303048a 0x1fe40448203002e 0x132c29d8157000e) (w 0x274c00289730526 0x1e00189a90012 0x7e46948d911a61 0x25cc00489d3000e)) (q (w 0xe00280031352 0x1a1400140058cf6 0x260068814800f 0x360058aa30005) (w 0x2622007c0ab0005 0xc0058007046e 0x1c053897a8023 0x4e00780110d6e)))))) (q (q (q (q (q (w 0x8da00bc5130061 0x35ba00cc0030016 0x118c00dc09f00c6 0xf8c10d806505d2) (w 0x1c6c3af8aad1922 0x1d543ac89eb14ca 0x370c4318c4d075a 0x1b743a4898b19ee)) (q (w 0x112448783630016 0xe14006811f062a 0x132c0018539001e 0x4c008800712c6) (w 0x37dc41e401d800a 0x72c0ef85c50dba 0x258c29c84cb003a 0x3c0028011000e))) (q (q (w 0x218a00ec0130006 0x2b9c5be83a715fe 0x328c225801a803f 0xba46438669190a) (w 0x1d7c55683e30436 0xeb43aa89eb14ca 0x33dc6e18863189a 0x1b744c58683003e)) (q (w 0x112448783630016 0xe1428783150006 0x258c265800f0022 0x4c006801d000e) (w 0x166400a4011800a 0x1714040883d10c6 0x72c0ef81d7191a 0x1c4b184cb0022)))) (q (q (q (w 0x14001801d0a1e 0x241a008c013001e 0x25ea008c011000e 0x26244b185390dd2) (w 0xd5435886810d0a 0xc00283630022 0x1a144bf4011801e 0x5600180138892)) (q (w 0xc00680d10811 0x241c00380150022 0x12c0b14015800e 0x310a00dc2230226) (w 0x3c00380030d02 0xbbc5128982803b 0x29a00fc7350e0a 0x6600780070032))) (q (q (w 0xbac532879905e1 0x1cc438b85870b0a 0x17dc1118c910036 0x6e0eb81190b8e) (w 0x118c3f781fd1519 0x6c0328073126a 0x218c08c81d70596 0x88c4c48d09070a)) (q (w 0x14e426584090d02 0x24e456d896312f6 0x4c00c80071316 0x54008800d000a) (w 0x66007801d0006 0x136c18c86b9037d 0x1c420987690dde 0x1ad46ad815b0c52))))) (q (q (q (q (w 0x1d3c378879b0e36 0x1a94033832b0e9a 0x171c2fb822303ae 0x2a94001401b870a) (w 0x1e646f7882c8043 0x17dc11184cb0892 0xe1400880130812 0x2c00b86851312)) (q (w 0x143c01086110d02 0xc002800d0032 0x1e740c84023801e 0x9b4174801f190e) (w 0x564011872f04e2 0xe1408c801b01c6 0x262443182230bee 0x1a044c089390812))) (q (q (w 0x342401086110d0a 0x6400b801304ea 0x4400a801d001e 0x360028003001a) (w 0x14001825b1619 0x92002c00d1426 0x1d3430f879d0de2 0x17dc1c28aad0052)) (q (w 0x1a044be89890446 0x260400482470d06 0x14003892112fe 0xfcc0018449037a) (w 0xe000800b001a 0xc322400595d2 0x28001130e 0x0)))) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h64 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675971 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3919,(R u1 Z6 1),(R u1 Z6 1)⟩,Z820,(R Z1658 u128 128),Z2678⟩,⟨⟨Z180,Z3986,Z180,Z180⟩,Z1032,(R u37 Z1915 37),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z505,Z4051,Z505,Z505⟩,Z1219,Z2214,Z3331⟩,⟨⟨Z618,(R Z4118 u42 42),Z618,Z618⟩,Z1511,Z2389,Z3679⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3936 u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,Z897,Z1759,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z291,Z4002,Z291,Z291⟩,(R u85 Z1073 85),(R u101 Z1986 101),(R u57 Z3011 57)⟩,⟨⟨Z524,(R Z4068 u42 42),Z524,Z524⟩,Z1305,Z2254,Z3458⟩,⟨⟨Z697,Z4134,Z697,Z697⟩,Z1546,Z2424,Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3952,(R u65 Z71 65),(R u65 Z71 65)⟩,Z941,Z1813,Z2806⟩,⟨⟨Z402,Z4018,Z402,Z402⟩,(R u85 Z1111 85),Z2049,(R u64 Z3174 64)⟩,⟨⟨Z551,Z4085,Z551,Z551⟩,(R Z1388 u89 89),Z2271,Z3525⟩,⟨⟨Z767,Z4152,Z767,Z767⟩,Z1584,(R Z2485 u128 128),Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3969 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,Z983,Z1868,(R Z2906 u128 128)⟩,⟨⟨Z471,Z4035,Z471,Z471⟩,(R u85 Z1169 85),Z2158,(R u64 Z3271 64)⟩,⟨⟨(R Z589 u28 28),Z4102,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1439,Z2362,Z3615⟩,⟨Z790,(R u64 Z1622 64),Z2619,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3923,(R u65 Z19 65),(R u65 Z19 65)⟩,Z824,(R u37 (R u1 Z1677 1) 37),Z2683⟩,⟨⟨Z185,Z3990,Z185,Z185⟩,Z1038,(R u101 Z1934 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z510,Z4055,Z510,Z510⟩,Z1223,(R (R Z2220 u105 105) u123 123),Z3351⟩,⟨⟨Z645,(R Z4122 u42 42),Z645,Z645⟩,Z1518,Z2401,Z3724⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3940,(R u1 Z43 1),(R u1 Z43 1)⟩,Z903,Z1782,Z2770⟩,⟨⟨(R Z298 u69 69),Z4006,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1078 21),(R u101 Z1997 101),(R u57 Z3015 57)⟩,⟨⟨Z532,Z4072,Z532,Z532⟩,(R Z1313 u58 58),Z2258,Z3501⟩,⟨⟨Z721,Z4138,Z721,Z721⟩,Z1554,Z2428,Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3957 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,Z946,Z1847,Z2837⟩,⟨⟨Z406,(R Z4022 u36 36),Z406,Z406⟩,(R u21 Z1131 21),Z2053,(R u64 Z3215 64)⟩,⟨⟨Z557,Z4089,Z557,Z557⟩,(R (R Z1393 u89 89) u123 123),Z2276,Z3564⟩,⟨⟨Z775,Z4157,Z775,Z775⟩,Z1588,Z2541,Z3863⟩⟩,⟨⟨⟨Z147,Z3973,Z147,Z147⟩,Z992,(R u101 Z1889 101),(R Z2910 u128 128)⟩,⟨⟨Z486,(R Z4039 u42 42),Z486,Z486⟩,Z1182,(R u122 Z2163 122),(R u64 Z3280 64)⟩,⟨⟨Z593,(R Z4106 u36 36),Z593,Z593⟩,Z1444,Z2368,Z3632⟩,⟨Z806,Z1637,(R (R Z2641 u113 113) u123 123),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3927,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z842 1) 21),Z1712,Z2690⟩,⟨⟨Z189,(R Z3994 u36 36),Z189,Z189⟩,(R u21 Z1045 21),(R u101 Z1938 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z515,Z4060,Z515,Z515⟩,Z1228,Z2229,Z3417⟩,⟨⟨Z654,Z4126,Z654,Z654⟩,Z1530,Z2413,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3944,(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,Z1796,Z2791⟩,⟨⟨Z346,(R Z4010 u56 56),Z346,Z346⟩,(R u21 Z1086 21),Z2009,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z542,Z4077,Z542,Z542⟩,Z1341,Z2262,Z3512⟩,⟨⟨Z734,Z4143,Z734,Z734⟩,Z1566,(R u64 Z2452 64),Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3961,(R u1 Z104 1),(R u1 Z104 1)⟩,Z967,Z1853,Z2841⟩,⟨⟨(R u65 Z434 65),Z4026,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1144 21),Z2057,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z561,Z4094,Z561,Z561⟩,Z1427,(R (R Z2325 u105 105) u125 125),Z3570⟩,⟨⟨Z780,Z4161,Z780,Z780⟩,Z1595,Z2579,Z3874⟩⟩,⟨⟨⟨Z155,Z3978,Z155,Z155⟩,(R Z1015 u28 28),(R u101 Z1894 101),(R u57 Z2921 57)⟩,⟨⟨Z495,Z4043,Z495,Z495⟩,Z1194,Z2185,Z3318⟩,⟨⟨Z602,(R (R Z4110 u36 36) u56 56),Z602,Z602⟩,(R u21 Z1452 21),Z2372,Z3639⟩,⟨Z811,Z1644,(R Z2645 u123 123),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3931,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 (R u65 Z868 65) 85),Z1751,Z2695⟩,⟨⟨(R Z270 u5 5),Z3998,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1061 85),Z1957,(R u57 Z3001 57)⟩,⟨⟨Z519,Z4064,Z519,Z519⟩,(R u57 Z1245 57),(R (R Z2245 u36 36) u42 42),Z3436⟩,⟨⟨(R Z669 u69 69),Z4130,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1539,Z2417,Z3776⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3948,(R u65 Z67 65),(R u65 Z67 65)⟩,Z932,Z1800,Z2795⟩,⟨⟨(R Z352 u69 69),Z4014,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1107 85),Z2043,(R u64 Z3160 64)⟩,⟨⟨Z546,(R Z4081 u42 42),Z546,Z546⟩,(R Z1365 u28 28),Z2266,Z3519⟩,⟨⟨Z749,Z4147,Z749,Z749⟩,Z1577,Z2468,Z3835⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3965,(R u65 Z118 65),(R u65 Z118 65)⟩,Z971,Z1862,Z2886⟩,⟨⟨Z459,Z4031,Z459,Z459⟩,(R u85 Z1159 85),(R u57 Z2076 57),(R u64 Z3265 64)⟩,⟨⟨Z580,Z4098,Z580,Z580⟩,Z1431,Z2356,Z3578⟩,⟨⟨Z784,Z4165,Z784,Z784⟩,Z1600,Z2604,Z3886⟩⟩,⟨⟨⟨Z175,Z3982,Z175,Z175⟩,Z1023,(R u101 Z1901 101),(R u57 Z2926 57)⟩,⟨⟨Z500,Z4047,Z500,Z500⟩,Z1214,Z2195,Z3323⟩,⟨⟨Z614,(R Z4114 u42 42),Z614,Z614⟩,(R (R Z1496 u89 89) u125 125),Z2379,Z3661⟩,⟨Z816,(R Z1654 u128 128),Z2656,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3920,(R u1 Z10 1),(R u1 Z10 1)⟩,Z821,Z1659,Z2679⟩,⟨⟨Z181,Z3987,Z181,Z181⟩,Z1035,Z1931,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z506,Z4052,Z506,Z506⟩,Z1220,(R (R Z2217 u105 105) u123 123),Z3337⟩,⟨⟨Z619,(R Z4119 u42 42),Z619,Z619⟩,Z1512,Z2392,Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3937,(R u1 Z38 1),(R u1 Z38 1)⟩,Z898,Z1761,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z293,Z4003,Z293,Z293⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),(R u57 Z3012 57)⟩,⟨⟨Z528,Z4069,Z528,Z528⟩,(R (R Z1310 u28 28) u58 58),Z2255,Z3465⟩,⟨⟨Z718,Z4135,Z718,Z718⟩,Z1547,Z2425,Z3789⟩⟩,⟨⟨⟨Z87,Z3953,Z87,Z87⟩,Z943,Z1814,Z2823⟩,⟨⟨Z403,Z4019,Z403,Z403⟩,(R u85 Z1112 85),Z2050,(R Z3183 u58 58)⟩,⟨⟨Z554,Z4086,Z554,Z554⟩,(R (R Z1389 u89 89) u123 123),Z2272,Z3545⟩,⟨⟨Z768,Z4153,Z768,Z768⟩,Z1585,(R Z2486 u128 128),Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3970 u42 42),(R u65 Z130 65),(R u65 Z130 65)⟩,Z985,Z1869,(R Z2907 u128 128)⟩,⟨⟨Z473,Z4036,Z473,Z473⟩,(R u85 Z1170 85),(R u122 Z2160 122),(R u64 Z3274 64)⟩,⟨⟨(R Z590 u28 28),(R (R Z4103 u36 36) u42 42),(R Z590 u28 28),(R Z590 u28 28)⟩,Z1440,Z2365,Z3616⟩,⟨Z792,(R Z1627 u28 28),Z2626,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3924,(R u65 Z21 65),(R u65 Z21 65)⟩,Z825,(R u37 (R u1 Z1678 1) 37),Z2685⟩,⟨⟨Z186,Z3991,Z186,Z186⟩,Z1039,(R u101 Z1935 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z511,Z4056,Z511,Z511⟩,Z1224,(R Z2221 u123 123),Z3372⟩,⟨⟨Z647,(R Z4123 u42 42),Z647,Z647⟩,Z1519,Z2409,Z3725⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3941,(R u1 Z44 1),(R u1 Z44 1)⟩,Z906,Z1785,Z2771⟩,⟨⟨Z305,Z4007,Z305,Z305⟩,(R u21 Z1080 21),(R u101 Z1998 101),Z3052⟩,⟨⟨Z534,Z4074,Z534,Z534⟩,(R (R Z1314 u28 28) u58 58),Z2259,Z3505⟩,⟨⟨Z722,Z4139,Z722,Z722⟩,Z1558,Z2430,Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3958,(R u1 Z92 1),(R u1 Z92 1)⟩,Z954,Z1848,Z2838⟩,⟨⟨(R u1 Z408 1),(R Z4023 u42 42),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1133 21),Z2054,Z3237⟩,⟨⟨Z558,Z4090,Z558,Z558⟩,Z1421,(R u101 Z2304 101),Z3566⟩,⟨⟨Z777,Z4158,Z777,Z777⟩,Z1589,(R Z2562 u58 58),Z3864⟩⟩,⟨⟨⟨Z149,Z3974,Z149,Z149⟩,(R Z1011 u28 28),(R u101 Z1890 101),(R Z2911 u128 128)⟩,⟨⟨Z488,Z4040,Z488,Z488⟩,Z1187,(R Z2165 u105 105),(R u64 Z3283 64)⟩,⟨⟨Z596,(R Z4107 u36 36),Z596,Z596⟩,Z1446,Z2369,Z3633⟩,⟨Z807,Z1638,(R (R Z2642 u113 113) u123 123),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3928 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R u1 Z847 1) 21),(R (R Z1734 u36 36) u42 42),Z2691⟩,⟨⟨Z247,(R Z3995 u42 42),Z247,Z247⟩,(R u21 Z1049 21),(R u101 Z1939 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z516,(R Z4061 u56 56),Z516,Z516⟩,Z1229,Z2230,Z3427⟩,⟨⟨(R Z665 u69 69),Z4127,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1536,Z2414,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3945,(R u65 Z64 65),(R u65 Z64 65)⟩,Z925,Z1797,Z2792⟩,⟨⟨(R Z347 u69 69),Z4011,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1103 85),Z2011,(R u57 Z3106 57)⟩,⟨⟨Z543,Z4078,Z543,Z543⟩,(R Z1362 u28 28),Z2263,Z3514⟩,⟨⟨Z735,(R Z4144 u56 56),Z735,Z735⟩,Z1570,Z2457,Z3825⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3962,(R u65 Z115 65),(R u65 Z115 65)⟩,Z968,Z1854,Z2849⟩,⟨⟨(R u65 Z437 65),Z4027,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1156 85),Z2059,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z563,(R Z4095 u56 56),Z563,Z563⟩,Z1428,Z2329,Z3572⟩,⟨⟨Z781,(R Z4162 u56 56),Z781,Z781⟩,Z1597,Z2586,Z3875⟩⟩,⟨⟨⟨Z158,Z3979,Z158,Z158⟩,Z1018,(R u101 Z1895 101),(R u57 Z2922 57)⟩,⟨⟨Z497,Z4044,Z497,Z497⟩,Z1199,Z2192,Z3319⟩,⟨⟨Z603,(R Z4111 u36 36),Z603,Z603⟩,(R u85 Z1475 85),Z2373,Z3641⟩,⟨Z812,Z1646,Z2647,Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3932,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z883,Z1752,Z2697⟩,⟨⟨Z286,Z3999,Z286,Z286⟩,(R u85 Z1062 85),(R u37 Z1969 37),(R u57 Z3002 57)⟩,⟨⟨Z520,Z4065,Z520,Z520⟩,(R u57 Z1251 57),Z2250,Z3437⟩,⟨⟨(R Z670 u69 69),Z4131,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1540,Z2418,Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3949 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,Z933,Z1801,Z2801⟩,⟨⟨Z354,Z4015,Z354,Z354⟩,(R u85 Z1108 85),Z2045,(R u64 Z3162 64)⟩,⟨⟨Z547,(R Z4082 u42 42),Z547,Z547⟩,(R Z1366 u28 28),Z2267,Z3521⟩,⟨⟨Z751,Z4149,Z751,Z751⟩,Z1580,(R Z2482 u128 128),Z3840⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3966,(R u65 Z125 65),(R u65 Z125 65)⟩,Z972,Z1865,Z2888⟩,⟨⟨Z462,Z4032,Z462,Z462⟩,(R u85 Z1166 85),(R u57 Z2080 57),(R u64 Z3267 64)⟩,⟨⟨(R Z586 u28 28),Z4099,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1432,Z2358,Z3579⟩,⟨⟨Z786,Z4166,Z786,Z786⟩,Z1603,Z2615,Z3888⟩⟩,⟨⟨⟨Z176,Z3983,Z176,Z176⟩,Z1029,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57)⟩,⟨⟨Z501,Z4048,Z501,Z501⟩,Z1215,Z2196,Z3325⟩,⟨⟨Z615,(R Z4115 u42 42),Z615,Z615⟩,Z1500,Z2380,Z3665⟩,⟨Z817,(R Z1655 u128 128),Z2662,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3921,(R u1 Z15 1),(R u1 Z15 1)⟩,Z822,(R u37 (R u1 Z1666 1) 37),Z2680⟩,⟨⟨Z182,Z3988,Z182,Z182⟩,Z1036,(R u101 Z1932 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z507,(R Z4053 u36 36),Z507,Z507⟩,Z1221,(R Z2218 u105 105),Z3339⟩,⟨⟨Z621,(R (R Z4120 u42 42) u56 56),Z621,Z621⟩,Z1513,Z2395,Z3718⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3938,(R u1 Z39 1),(R u1 Z39 1)⟩,Z899,Z1763,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z295 u69 69),Z4004,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1076,(R u101 Z1995 101),(R u57 Z3013 57)⟩,⟨⟨Z529,Z4070,Z529,Z529⟩,(R (R Z1311 u28 28) u58 58),Z2256,Z3495⟩,⟨⟨Z719,Z4136,Z719,Z719⟩,Z1551,Z2426,Z3792⟩⟩,⟨⟨⟨Z88,Z3954,Z88,Z88⟩,Z944,Z1815,Z2824⟩,⟨⟨Z404,Z4020,Z404,Z404⟩,Z1128,Z2051,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z555,Z4087,Z555,Z555⟩,(R (R Z1390 u89 89) u123 123),Z2273,Z3546⟩,⟨⟨Z771,(R Z4155 u56 56),Z771,Z771⟩,Z1586,(R Z2487 u128 128),Z3861⟩⟩,⟨⟨⟨Z141,Z3971,Z141,Z141⟩,Z988,Z1870,Z2908⟩,⟨⟨Z476,Z4037,Z476,Z476⟩,(R u85 Z1171 85),Z2161,(R u64 Z3276 64)⟩,⟨⟨(R Z591 u28 28),(R Z4104 u36 36),(R Z591 u28 28),(R Z591 u28 28)⟩,Z1441,Z2366,Z3619⟩,⟨Z795,Z1634,Z2630,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3925,(R u65 Z22 65),(R u65 Z22 65)⟩,Z830,(R u101 (R u65 Z1692 65) 101),Z2686⟩,⟨⟨Z187,Z3992,Z187,Z187⟩,Z1040,(R u101 Z1936 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z512,Z4057,Z512,Z512⟩,Z1226,(R (R Z2222 u105 105) u123 123),Z3375⟩,⟨⟨Z648,Z4124,Z648,Z648⟩,Z1527,Z2411,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3942,(R u1 Z45 1),(R u1 Z45 1)⟩,Z920,(R Z1787 u36 36),(R Z2777 u56 56)⟩,⟨⟨Z308,Z4008,Z308,Z308⟩,(R u21 Z1081 21),(R u101 Z1999 101),(R u64 Z3069 64)⟩,⟨⟨Z539,(R Z4075 u56 56),Z539,Z539⟩,Z1328,Z2260,Z3508⟩,⟨⟨Z723,Z4140,Z723,Z723⟩,Z1559,Z2434,Z3820⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3959,(R u1 Z102 1),(R u1 Z102 1)⟩,Z956,Z1849,Z2839⟩,⟨⟨(R u1 Z415 1),Z4024,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1140 21),Z2055,Z3257⟩,⟨⟨Z559,Z4092,Z559,Z559⟩,Z1425,(R u101 Z2311 101),Z3568⟩,⟨⟨Z778,Z4159,Z778,Z778⟩,Z1591,(R Z2563 u58 58),Z3866⟩⟩,⟨⟨⟨Z152,Z3976,Z152,Z152⟩,(R Z1013 u28 28),(R u101 Z1891 101),(R u57 Z2919 57)⟩,⟨⟨Z489,Z4041,Z489,Z489⟩,Z1188,Z2170,(R u64 (R Z3288 u56 56) 64)⟩,⟨⟨Z597,(R Z4108 u36 36),Z597,Z597⟩,Z1447,Z2370,Z3635⟩,⟨Z809,Z1640,(R Z2643 u113 113),(R Z3906 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3929 u42 42),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R u1 Z849 1) 21),Z1749,Z2692⟩,⟨⟨Z258,(R Z3996 u42 42),Z258,Z258⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1940 101),(R u122 Z2998 122)⟩,⟨⟨Z517,Z4062,Z517,Z517⟩,(R u57 Z1239 57),Z2233,Z3432⟩,⟨⟨(R Z666 u69 69),Z4128,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1537,Z2415,Z3764⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3946,(R u65 Z65 65),(R u65 Z65 65)⟩,Z930,Z1798,Z2793⟩,⟨⟨(R Z348 u69 69),Z4012,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1104 85),Z2026,(R u57 Z3124 57)⟩,⟨⟨Z544,(R Z4079 u36 36),Z544,Z544⟩,(R Z1363 u28 28),Z2264,Z3515⟩,⟨⟨Z745,Z4145,Z745,Z745⟩,Z1571,Z2462,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3963,(R u65 Z116 65),(R u65 Z116 65)⟩,Z969,Z1857,Z2855⟩,⟨⟨(R u65 Z443 65),Z4029,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1157 85),Z2060,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z564,(R Z4096 u56 56),Z564,Z564⟩,Z1429,Z2343,Z3574⟩,⟨⟨Z782,(R Z4163 u56 56),Z782,Z782⟩,Z1598,(R Z2590 u113 113),Z3880⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3980,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1020,(R u101 Z1896 101),(R u57 Z2924 57)⟩,⟨⟨Z498,Z4045,Z498,Z498⟩,(R Z1206 u56 56),Z2193,Z3321⟩,⟨⟨Z612,(R Z4112 u36 36),Z612,Z612⟩,(R u85 Z1481 85),Z2374,Z3642⟩,⟨Z813,Z1649,Z2649,Z3910⟩⟩⟩,⟨⟨⟨⟨Z35,Z3933,Z35,Z35⟩,Z894,Z1753,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z287,Z4000,Z287,Z287⟩,(R u85 Z1065 85),(R u37 Z1970 37),(R u57 Z3003 57)⟩,⟨⟨Z521,Z4066,Z521,Z521⟩,(R u57 Z1254 57),Z2251,Z3439⟩,⟨⟨Z671,Z4132,Z671,Z671⟩,Z1541,Z2420,Z3783⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3950 u42 42),(R u65 Z69 65),(R u65 Z69 65)⟩,Z934,Z1808,Z2802⟩,⟨⟨Z378,Z4016,Z378,Z378⟩,(R u85 Z1109 85),Z2046,(R u64 Z3172 64)⟩,⟨⟨Z548,Z4083,Z548,Z548⟩,Z1372,Z2268,Z3522⟩,⟨⟨Z757,(R Z4150 u56 56),Z757,Z757⟩,Z1582,Z2483,Z3841⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3967,(R u65 Z126 65),(R u65 Z126 65)⟩,Z980,Z1866,Z2892⟩,⟨⟨Z465,Z4033,Z465,Z465⟩,(R u85 Z1167 85),(R u57 Z2083 57),(R u64 Z3268 64)⟩,⟨⟨Z587,Z4100,Z587,Z587⟩,Z1437,Z2359,Z3610⟩,⟨⟨Z788,Z4167,Z788,Z788⟩,Z1605,Z2616,Z3892⟩⟩,⟨⟨⟨Z177,Z3984,Z177,Z177⟩,Z1030,Z1905,(R u57 Z2928 57)⟩,⟨⟨Z503,Z4049,Z503,Z503⟩,Z1216,Z2201,Z3327⟩,⟨⟨Z616,(R Z4116 u42 42),Z616,Z616⟩,Z1506,Z2382,Z3668⟩,⟨Z818,(R Z1656 u128 128),Z2674,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3922,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z823,(R u37 (R u1 Z1672 1) 37),Z2681⟩,⟨⟨Z183,Z3989,Z183,Z183⟩,Z1037,(R u101 Z1933 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z508,(R Z4054 u42 42),Z508,Z508⟩,Z1222,(R (R Z2219 u105 105) u123 123),Z3341⟩,⟨⟨Z622,(R Z4121 u42 42),Z622,Z622⟩,Z1517,Z2400,Z3722⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3939,(R u1 Z42 1),(R u1 Z42 1)⟩,Z901,Z1765,Z2753⟩,⟨⟨(R Z296 u69 69),Z4005,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1077 21),(R u101 Z1996 101),(R u57 Z3014 57)⟩,⟨⟨Z531,Z4071,Z531,Z531⟩,(R (R Z1312 u28 28) u58 58),Z2257,Z3500⟩,⟨⟨Z720,(R Z4137 u56 56),Z720,Z720⟩,Z1553,Z2427,Z3810⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3956,(R u1 Z90 1),(R u1 Z90 1)⟩,Z945,Z1817,(R Z2830 u56 56)⟩,⟨⟨Z405,Z4021,Z405,Z405⟩,(R u21 Z1130 21),Z2052,Z3211⟩,⟨⟨Z556,Z4088,Z556,Z556⟩,(R (R Z1391 u89 89) u123 123),Z2275,Z3563⟩,⟨⟨Z773,Z4156,Z773,Z773⟩,Z1587,(R u57 Z2490 57),Z3862⟩⟩,⟨⟨⟨Z146,Z3972,Z146,Z146⟩,Z989,(R u37 (R Z1888 u5 5) 37),(R Z2909 u128 128)⟩,⟨⟨(R Z481 u42 42),(R Z4038 u36 36),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1180,(R u122 Z2162 122),(R u64 Z3277 64)⟩,⟨⟨Z592,(R Z4105 u36 36),Z592,Z592⟩,Z1443,Z2367,Z3620⟩,⟨Z796,Z1635,Z2639,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3926,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),Z2687⟩,⟨⟨Z188,(R Z3993 u36 36),Z188,Z188⟩,Z1041,(R u101 Z1937 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z513,Z4058,Z513,Z513⟩,Z1227,Z2223,Z3395⟩,⟨⟨Z651,Z4125,Z651,Z651⟩,Z1529,Z2412,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3943,(R u65 Z62 65),(R u65 Z62 65)⟩,Z921,(R Z1788 u36 36),Z2790⟩,⟨⟨Z331,(R Z4009 u56 56),Z331,Z331⟩,(R u21 Z1085 21),(R u101 Z2000 101),(R (R Z3076 u28 28) u58 58)⟩,⟨⟨Z541,Z4076,Z541,Z541⟩,(R Z1335 u89 89),Z2261,Z3509⟩,⟨⟨Z724,Z4141,Z724,Z724⟩,Z1565,Z2435,Z3821⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3960,(R u1 Z103 1),(R u1 Z103 1)⟩,Z959,Z1851,Z2840⟩,⟨⟨(R u1 Z417 1),Z4025,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1142 21),Z2056,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z560,Z4093,Z560,Z560⟩,Z1426,(R u101 Z2317 101),Z3569⟩,⟨⟨Z779,Z4160,Z779,Z779⟩,Z1592,(R Z2565 u58 58),Z3868⟩⟩,⟨⟨⟨Z153,(R Z3977 u56 56),Z153,Z153⟩,(R Z1014 u28 28),(R u101 Z1892 101),(R u57 Z2920 57)⟩,⟨⟨Z492,Z4042,Z492,Z492⟩,Z1193,Z2179,Z3317⟩,⟨⟨Z598,(R Z4109 u36 36),Z598,Z598⟩,(R u21 Z1449 21),Z2371,Z3637⟩,⟨Z810,Z1643,(R (R Z2644 u113 113) u123 123),(R Z3907 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3930,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z862 65) 85),Z1750,Z2693⟩,⟨⟨Z261,Z3997,Z261,Z261⟩,(R u85 Z1060 85),(R u101 Z1941 101),(R u57 Z3000 57)⟩,⟨⟨Z518,Z4063,Z518,Z518⟩,(R u57 Z1242 57),Z2242,Z3433⟩,⟨⟨(R Z668 u69 69),(R Z4129 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1538,Z2416,Z3775⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3947,(R u65 Z66 65),(R u65 Z66 65)⟩,Z931,Z1799,Z2794⟩,⟨⟨(R Z349 u69 69),Z4013,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1106 85),Z2042,Z3158⟩,⟨⟨Z545,(R Z4080 u36 36),Z545,Z545⟩,(R Z1364 u28 28),Z2265,Z3517⟩,⟨⟨Z747,Z4146,Z747,Z747⟩,Z1572,Z2465,Z3833⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3964,(R u65 Z117 65),(R u65 Z117 65)⟩,Z970,Z1859,Z2858⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z4030 u56 56),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1158 85),Z2061,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z565,Z4097,Z565,Z565⟩,Z1430,Z2345,Z3577⟩,⟨⟨Z783,(R Z4164 u56 56),Z783,Z783⟩,Z1599,Z2594,Z3881⟩⟩,⟨⟨⟨Z173,Z3981,Z173,Z173⟩,Z1021,(R u101 Z1898 101),(R u57 Z2925 57)⟩,⟨⟨Z499,(R Z4046 u56 56),Z499,Z499⟩,Z1213,Z2194,Z3322⟩,⟨⟨Z613,(R Z4113 u36 36),Z613,Z613⟩,(R u85 Z1487 85),Z2375,Z3645⟩,⟨Z815,Z1653,Z2651,(R Z3914 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3935,(R u1 Z36 1),(R u1 Z36 1)⟩,Z896,Z1756,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z288,Z4001,Z288,Z288⟩,(R u85 Z1066 85),(R u101 Z1985 101),(R u57 Z3010 57)⟩,⟨⟨Z522,(R Z4067 u36 36),Z522,Z522⟩,Z1288,Z2253,Z3456⟩,⟨⟨Z694,Z4133,Z694,Z694⟩,Z1542,Z2421,Z3784⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3951,(R u65 Z70 65),(R u65 Z70 65)⟩,Z936,Z1811,Z2804⟩,⟨⟨Z401,Z4017,Z401,Z401⟩,(R u85 Z1110 85),Z2048,(R u64 Z3173 64)⟩,⟨⟨Z550,Z4084,Z550,Z550⟩,Z1373,Z2269,Z3524⟩,⟨⟨Z763,Z4151,Z763,Z763⟩,Z1583,(R Z2484 u128 128),Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3968,(R u65 Z128 65),(R u65 Z128 65)⟩,Z982,Z1867,Z2895⟩,⟨⟨Z470,Z4034,Z470,Z470⟩,(R u85 Z1168 85),Z2154,(R u64 Z3270 64)⟩,⟨⟨(R Z588 u28 28),Z4101,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1438,Z2361,Z3614⟩,⟨Z789,Z1606,Z2618,Z3896⟩⟩,⟨⟨⟨Z179,Z3985,Z179,Z179⟩,Z1031,(R u37 Z1911 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z504,Z4050,Z504,Z504⟩,Z1217,Z2203,Z3328⟩,⟨⟨Z617,(R Z4117 u42 42),Z617,Z617⟩,Z1507,Z2388,Z3670⟩,⟨Z819,(R Z1657 u128 128),Z2676,Z3918⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
