import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2728370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227961) (lf 57349) (lf 57349)) (node (lf 55528357404677) (lf 1925187) (lf 55528357404677) (lf 55528357404677)) (lf 125907840344261) (lf 131407277777123)) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 12685025453) (lf 16912449643) (lf 12685025453) (lf 12685025453)) (lf 14832738445) (lf 69826438291503)) (node (node (lf 118207768879251) (lf 136349911810076) (lf 118207768879251) (lf 118207768879251)) (lf 105015642742935) (lf 12618104422856248672278) (lf 7852564533)) (node (node (lf 122606352326811) (lf 123156577386536) (lf 122606352326811) (lf 122606352326811)) (lf 7084401006900703232156) (lf 9298167940976811278492) (lf 140204310388927))) (node (node (node (lf 4630683653) (lf 3293515) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 1966280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12027736546106338197510) (lf 132506789404901)) (node (node (lf 927837191354310790) (lf 100065222246416) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040468655) (lf 13893165199) (lf 132507192107241)) (node (node (lf 10330320810210796666888) (lf 16107421726) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8120623129) (lf 15101239497) (lf 17114783959)) (node (node (lf 53328528793629) (lf 123157382692916) (lf 53328528793629) (lf 53328528793629)) (lf 96111964126363120197550110) (lf 140202833862871) (lf 70926889590849))) (node (node (node (lf 10134560903) (lf 3490145) (lf 10134560903) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 126458199326806) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13490512009) (lf 136905372803241)) (node (node (lf 14161207443) (lf 100065759117336) (lf 14161207443) (lf 14161207443)) (lf 106114751766697) (lf 114912724066449) (lf 9445818464107210014896)) (node (node (lf 837756402579759250) (lf 1638435) (lf 837756402579759250) (lf 837756402579759250)) (lf 16845873339) (lf 104576584825608357357961242) (lf 8523833403)) (node (node (lf 88521357631641) (lf 125356540198966) (lf 88521357631641) (lf 88521357631641)) (lf 140200551768223) (lf 12986944728738600452128) (lf 141304224686273))) (node (node (node (lf 110511187370119) (lf 3342703) (lf 110511187370119) (lf 110511187370119)) (node (lf 1433773) (lf 15301697636) (lf 1433773) (lf 1433773)) (lf 1925339) (lf 68726792233005)) (node (node (lf 117110136316053) (lf 86871887822876) (lf 117110136316053) (lf 117110136316053)) (lf 12550856883) (lf 14295916691) (lf 2056439)) (node (node (lf 103914386137229) (lf 1966115) (lf 103914386137229) (lf 103914386137229)) (lf 106115557187765) (lf 139103322218715) (lf 141304224653501)) (node (node (lf 123708011454609) (lf 12885778496) (lf 123708011454609) (lf 123708011454609)) (lf 1153027620231151792) (lf 107598678076773038304280612) (lf 3277077)))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 16643981379) (lf 95119098552453) (lf 95119098552453)) (lf 125907571875973) (lf 131407143297191)) (node (node (lf 918828892453732493) (lf 3383707) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15906218149) (lf 16644964472) (lf 15906218149) (lf 15906218149)) (lf 5436465223) (lf 132507192058063)) (node (node (lf 118209782161559) (lf 98966650126366) (lf 118209782161559) (lf 118209782161559)) (lf 1107989974220161174) (lf 14430036119) (lf 8121147479)) (node (node (lf 105014166282383) (lf 15771959336) (lf 105014166282383) (lf 105014166282383)) (lf 9298010295745849426076) (lf 53332690001999) (lf 9445881521099733975230))) (node (node (node (lf 13221568645) (lf 3293521) (lf 13221568645) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 14363033686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 127007083520135) (lf 136905372803303)) (node (node (lf 114910844559501) (lf 14228258832) (lf 114910844559501) (lf 114910844559501)) (lf 12819226767) (lf 8781650092566125265038) (lf 141303419363561)) (node (node (lf 10268876937) (lf 11274616867) (lf 10268876937) (lf 10268876937)) (lf 3557105689) (lf 14295834777) (lf 16577650871)) (node (node (lf 35736342749201) (lf 15772057652) (lf 35736342749201) (lf 35736342749201)) (lf 106115691372719) (lf 140202699612375) (lf 141304359002353))) (node (node (node (lf 11208351879) (lf 3391845) (lf 11208351879) (lf 11208351879)) (node (lf 92919941079177) (lf 136353804124246) (lf 92919941079177) (lf 92919941079177)) (lf 15638077641) (lf 8855486620552901755048)) (node (node (lf 29139004497941) (lf 13423018008) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607917) (lf 132506252353737) (lf 9445818463007429755056)) (node (node (lf 981886983952621714) (lf 14362001443) (lf 981886983952621714) (lf 981886983952621714)) (lf 9224227824150620029082) (lf 16846151899) (lf 17114816731)) (node (node (lf 88521357598865) (lf 16107618358) (lf 88521357598865) (lf 88521357598865)) (lf 1581121) (lf 15101321437) (lf 141303419248833))) (node (node (node (lf 110510650499205) (lf 3252619) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433763) (lf 138553766936676) (lf 1433763) (lf 1433763)) (lf 7315529805) (lf 132507057823949)) (node (node (lf 117110136283269) (lf 100066027552796) (lf 117110136283269) (lf 117110136283269)) (lf 4094074931) (lf 14832804051) (lf 2056419)) (node (node (lf 8117414157133615939732) (lf 16912449571) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021045) (lf 139103053766813) (lf 1153060609606910140)) (node (node (lf 8265006124671624741008) (lf 138551351017536) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1153027620096835744) (lf 130307766132901) (lf 3522845)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 125905424130181) (lf 17047249022) (lf 125905424130181) (lf 125905424130181)) (lf 125908377182341) (lf 9076843046387410583718)) (node (node (lf 87420906365063) (lf 3539327) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707709976289488437388) (lf 139654620758136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6375989319) (lf 132507191861423)) (node (node (lf 118209782210711) (lf 13087522846) (lf 118209782210711) (lf 118209782210711)) (lf 3691421737) (lf 16711868629) (lf 8523800631)) (node (node (lf 7010483411371519295630) (lf 139649252048936) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 69823350956087) (lf 69825498701855) (lf 2105473))) (node (node (node (lf 13221666949) (lf 3473751) (lf 13221666949) (lf 13221666949)) (node (lf 100616656707719) (lf 1736811) (lf 100616656707719) (lf 100616656707719)) (lf 8486466157489772093634) (lf 136904835915945)) (node (node (lf 7674638256168252850316) (lf 16107307024) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416605713) (lf 1513254010252525584) (lf 132507191877809)) (node (node (lf 87421711769747) (lf 12214255651) (lf 87421711769747) (lf 87421711769747)) (lf 8120705065) (lf 16711950489) (lf 8658034793)) (node (node (lf 53328528777241) (lf 139650057355316) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117039) (lf 140202699579551) (lf 141304358969569))) (node (node (node (lf 13356032135) (lf 3424615) (lf 13356032135) (lf 13356032135)) (node (lf 128104447385737) (lf 126458870415456) (lf 128104447385737) (lf 128104447385737)) (lf 1695949) (lf 1007723)) (node (node (lf 117108257235091) (lf 125354526933016) (lf 117108257235091) (lf 117108257235091)) (lf 132503030800529) (lf 8855446076609906966728) (lf 1007735)) (node (node (lf 85837127663781805736230924) (lf 15301640227) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723839311925) (lf 1810525) (lf 2072701)) (node (node (lf 123708011454623) (lf 12885450816) (lf 123708011454623) (lf 123708011454623)) (lf 141300197744829) (lf 141302345474257) (lf 9482761497348356702400))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (node (lf 1925307) (lf 16108011622) (lf 1925307) (lf 1925307)) (lf 7315496973) (lf 132507057627309)) (node (node (lf 47830433718291) (lf 14228357148) (lf 47830433718291) (lf 47830433718291)) (lf 103366241173668) (lf 14832804037) (lf 1859763)) (node (node (lf 1302559) (lf 98967321215016) (lf 1302559) (lf 1302559)) (lf 139101174472885) (lf 139103322218701) (lf 2089087)) (node (node (lf 417827) (lf 1736771) (lf 417827) (lf 417827)) (lf 680003) (lf 1044961022799544484) (lf 3162411)))) (node (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 15302459492) (lf 125906229436549) (lf 125906229436549)) (lf 1630279) (lf 66527500755045)) (node (node (lf 113811198713999) (lf 9663963152) (lf 113811198713999) (lf 113811198713999)) (lf 7449600047) (lf 14966989007) (lf 140203773255855)) (node (node (lf 7896026205551489900678) (lf 123155906297886) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4362526745) (lf 15101255833) (lf 17114800375)) (node (node (lf 1318945) (lf 13087703092) (lf 1318945) (lf 1318945)) (lf 69823216705567) (lf 69825364418591) (lf 70927023808609))) (node (node (node (lf 4764852231) (lf 3318163) (lf 4764852231) (lf 4764852231)) (node (lf 127005875364007) (lf 16913170556) (lf 127005875364007) (lf 127005875364007)) (lf 8486466157489704943750) (lf 132506789388457)) (node (node (lf 10403094675) (lf 10200834072) (lf 10403094675) (lf 10403094675)) (lf 132503030849705) (lf 132506252353743) (lf 132507057660081)) (node (node (lf 120407060603027) (lf 548899) (lf 120407060603027) (lf 120407060603027)) (lf 4228358203) (lf 1117015867253227672) (lf 8523849851)) (node (node (lf 35736342700049) (lf 13423263798) (lf 35736342700049) (lf 35736342700049)) (lf 140200551866527) (lf 9371954918371161194654) (lf 141304358772929))) (node (node (node (lf 22541666230281) (lf 3309933) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044928033423917192) (lf 136354475212896) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1695939) (lf 2056427)) (node (node (lf 99516339658901) (lf 16107372568) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 6107619411) (lf 1007699)) (node (node (lf 121508719730843) (lf 876579) (lf 121508719730843) (lf 121508719730843)) (lf 68723570810925) (lf 68725987057741) (lf 114852675792889672121417788)) (node (node (lf 123705863938193) (lf 117660629778496) (lf 123705863938193) (lf 123705863938193)) (lf 106115557105825) (lf 15504023779) (lf 3547567))) (node (node (node (lf 7379454317793297612932) (lf 3187075) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4094009381) (lf 1966187) (lf 4094009381) (lf 4094009381)) (lf 14832738501) (lf 9298240007368015970476)) (node (node (lf 47832447000599) (lf 126454307012636) (lf 47832447000599) (lf 47832447000599)) (lf 103366241058964) (lf 990909030104334484) (lf 8121131109)) (node (node (lf 86441664369572614550798350) (lf 13087604776) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 103915996946589) (lf 139103053717661) (lf 115457138711704186097745982)) (node (node (lf 1466531) (lf 15033172035) (lf 1466531) (lf 1466531)) (lf 1728707) (lf 61029942616135) (lf 3326251))))) (node (node (node (node (node (lf 286725) (lf 3178813) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 1597547) (lf 55528894275589) (lf 55528894275589)) (lf 112713432342661) (lf 131407277777095)) (node (node (lf 95118293049477) (lf 3441021) (lf 95118293049477) (lf 95118293049477)) (node (lf 15906250925) (lf 16913358972) (lf 15906250925) (lf 15906250925)) (lf 15906480269) (lf 13503516619794991923246)) (node (node (lf 87421443301511) (lf 139648446742556) (lf 87421443301511) (lf 87421443301511)) (lf 135801968320663) (lf 12618104419007622332438) (lf 2023543)) (node (node (lf 88521357582479) (lf 125355600674856) (lf 88521357582479) (lf 88521357582479)) (lf 9298023808194401697964) (lf 1826911) (lf 140203773386943))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 16644636792) (lf 1368103) (lf 1368103)) (lf 127007486189767) (lf 136904835916005)) (node (node (lf 1187857) (lf 105562780467216) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 16040845519) (lf 141303419363565)) (node (node (lf 10268893333) (lf 136350046027806) (lf 10268893333) (lf 10268893333)) (lf 4362510377) (lf 16711950549) (lf 17114783927)) (node (node (lf 18144022437905) (lf 125356405981236) (lf 18144022437905) (lf 18144022437905)) (lf 106115691405495) (lf 140202833862863) (lf 70926889394241))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 14362173526) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 128106595147913) (lf 132506789159081)) (node (node (lf 7748434236364146507923) (lf 105563317338136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318390276241) (lf 132506252353741) (lf 8892402629997261095088)) (node (node (lf 981871590655615122) (lf 1638563) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819325083) (lf 14967087323) (lf 17114833147)) (node (node (lf 88521357631633) (lf 126456051843126) (lf 88521357631633) (lf 88521357631633)) (lf 7084410014100092207262) (lf 12987084341976450695200) (lf 141304224555201))) (node (node (node (lf 110512261111943) (lf 3482023) (lf 110512261111943) (lf 110512261111943)) (node (lf 1417379) (lf 15772450916) (lf 1417379) (lf 1417379)) (lf 1053962173398220994) (lf 13429720636300764741676)) (node (node (lf 99516339626117) (lf 10940022812) (lf 99516339626117) (lf 99516339626117)) (lf 12282388627) (lf 14698602707) (lf 2023651)) (node (node (lf 121508719730829) (lf 1966243) (lf 121508719730829) (lf 121508719730829)) (lf 106115557187741) (lf 123709890977949) (lf 141304224522429)) (node (node (lf 7084274890716363292816) (lf 15772155968) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1153027620231151776) (lf 107598678058756990325784612) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 16644595832) (lf 125905692598437) (lf 125905692598437)) (lf 125908377247941) (lf 9076870068535266394310)) (node (node (lf 918828892453707908) (lf 3408255) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12684992653) (lf 16913399932) (lf 12684992653) (lf 12684992653)) (lf 6376005711) (lf 132507192058031)) (node (node (lf 100615985488019) (lf 100066161770526) (lf 100615985488019) (lf 100615985488019)) (lf 1107986125593821334) (lf 9076798001593970114710) (lf 8121147447)) (node (node (lf 87421577519247) (lf 16107503656) (lf 87421577519247) (lf 87421577519247)) (lf 9298023808193998979228) (lf 69825498701911) (lf 9445881521099197104318))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (node (lf 100617059377319) (lf 15034122336) (lf 100617059377319) (lf 100617059377319)) (lf 127008023109831) (lf 132506789404873)) (node (node (lf 6493974569610265067656) (lf 123154966773776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040583343) (lf 1712209) (lf 132507192074417)) (node (node (lf 10805780617) (lf 11275624488) (lf 10805780617) (lf 10805780617)) (lf 8120606761) (lf 16711852185) (lf 9372063017957162926262)) (node (node (lf 53328528793617) (lf 16107601972) (lf 53328528793617) (lf 53328528793617)) (lf 106115691372703) (lf 140202699612319) (lf 141304359002337))) (node (node (node (lf 13355835527) (lf 3424613) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402149) (lf 138552827412566) (lf 128104447402149) (lf 128104447402149)) (lf 14027399305) (lf 9150634525732254580904)) (node (node (lf 29138736029701) (lf 14228324376) (lf 29138736029701) (lf 29138736029701)) (lf 132503030833297) (lf 123709085524113) (lf 974965)) (node (node (lf 1286173) (lf 14362632278) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 14967070875) (lf 17114816699)) (node (node (lf 106113677910169) (lf 136351656640566) (lf 106113677910169) (lf 106113677910169)) (lf 96718788228421268288176160) (lf 15101321377) (lf 9482770506747171700960))) (node (node (node (lf 92919001325701) (lf 3375481) (lf 92919001325701) (lf 92919001325701)) (node (lf 1532079) (lf 139653278580836) (lf 1532079) (lf 1532079)) (lf 6241755205) (lf 132507057823917)) (node (node (lf 6641530511650192507012) (lf 105563585773596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 93091568025196665124454420) (lf 14295916693) (lf 2056403)) (node (node (lf 8117414157133615939724) (lf 16912769148) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021021) (lf 123709890928845) (lf 1153060609606779068)) (node (node (lf 1335331) (lf 139650862661696) (lf 1335331) (lf 1335331)) (lf 1597507) (lf 130307497435301) (lf 3522847)))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 1736904) (lf 99517413499013) (lf 99517413499013)) (lf 7822338331541218279556) (lf 9076870068535266164902)) (node (node (lf 113809185431687) (lf 83572547584016) (lf 113809185431687) (lf 113809185431687)) (node (lf 1433647) (lf 139654889193596) (lf 1433647) (lf 1433647)) (lf 7449731143) (lf 140203773452495)) (node (node (lf 118209782145159) (lf 13423067166) (lf 118209782145159) (lf 118209782145159)) (lf 3691421721) (lf 14430150809) (lf 7986798679)) (node (node (lf 8191210140627843104918) (lf 100067638165556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823350956079) (lf 69825364451415) (lf 70927023841401))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (node (lf 127005875314855) (lf 1925332) (lf 127005875314855) (lf 127005875314855)) (lf 7896134315035445444742) (lf 128108608430249)) (node (node (lf 7674638256168252850312) (lf 136349106503696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11215908654132681343016) (lf 123709085573321) (lf 132507057856721)) (node (node (lf 102815008792731) (lf 12215148598) (lf 102815008792731) (lf 102815008792731)) (lf 8120705049) (lf 16711753881) (lf 13872528070710259515496)) (node (node (lf 35736342732817) (lf 105565330604086) (lf 35736342732817) (lf 35736342732817)) (lf 140200686117023) (lf 140202699514015) (lf 141304358969537))) (node (node (node (lf 7305658333200028598407) (lf 3457383) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 792726454291169416) (lf 15033262176) (lf 792726454291169416) (lf 792726454291169416)) (lf 1679555) (lf 1941739)) (node (node (lf 99516339626131) (lf 126454038577176) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607889) (lf 8265082710607389065360) (lf 974931)) (node (node (lf 88521223397525) (lf 15302156388) (lf 88521223397525) (lf 88521223397525)) (lf 35738221912093) (lf 68725987057755) (lf 114852675792889672658419804)) (node (node (lf 88521223381137) (lf 13087801408) (lf 88521223381137) (lf 88521223381137)) (lf 106115691323553) (lf 17248821457) (lf 3326211))) (node (node (node (lf 110512261177481) (lf 3473785) (lf 110512261177481) (lf 110512261177481)) (node (lf 1053944579064430754) (lf 136354877866086) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 14027432133) (lf 139104127590573)) (node (node (lf 30238650343447) (lf 117658213859356) (lf 30238650343447) (lf 30238650343447)) (lf 103366241173652) (lf 14832803989) (lf 1728691)) (node (node (lf 34636831121431) (lf 100066832859176) (lf 34636831121431) (lf 34636831121431)) (lf 106115557073053) (lf 123709890863261) (lf 115457138711704186634747998)) (node (node (lf 811043) (lf 1736899) (lf 811043) (lf 811043)) (lf 811075) (lf 1062975421309026468) (lf 3195179)))) (node (node (node (node (lf 873787397950718084) (lf 3195211) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 15436677222) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 56630687948871) (lf 57731273498665)) (node (node (lf 113811198697607) (lf 10939924496) (lf 113811198697607) (lf 113811198697607)) (lf 11879702695) (lf 16040730831) (lf 8855513644349823500462)) (node (node (lf 7896026205551422750854) (lf 125354929586206) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8120705079) (lf 16711868617) (lf 16712130791)) (node (node (lf 18144022470681) (lf 13423247412) (lf 18144022470681) (lf 18144022470681)) (lf 69823216672815) (lf 69825364353055) (lf 70927023808577))) (node (node (node (lf 2617434119) (lf 3375457) (lf 2617434119) (lf 2617434119)) (node (lf 127005338427527) (lf 17047388286) (lf 127005338427527) (lf 127005338427527)) (lf 110514274869385) (lf 136904835899561)) (node (node (lf 14161191059) (lf 10939990040) (lf 14161191059) (lf 14161191059)) (lf 106114751783057) (lf 123709085573265) (lf 141303419314385)) (node (node (lf 102815008776339) (lf 1597475) (lf 102815008776339) (lf 102815008776339)) (lf 12819341499) (lf 1117010369560772760) (lf 8389615707)) (node (node (lf 53328528744465) (lf 14228570166) (lf 53328528744465) (lf 53328528744465)) (lf 105015642808479) (lf 9371954918370892693662) (lf 141304224751857))) (node (node (node (lf 92918464454791) (lf 3211631) (lf 92918464454791) (lf 92918464454791)) (node (lf 1044931881915957384) (lf 138553498501216) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1794255) (lf 1941613)) (node (node (lf 117108525703317) (lf 136349643374616) (lf 117108525703317) (lf 117108525703317)) (lf 12282405043) (lf 5839151123) (lf 811091)) (node (node (lf 103914654638229) (lf 1925155) (lf 103914654638229) (lf 103914654638229)) (lf 68723570810909) (lf 68725987057693) (lf 114852565098911132447113276)) (node (node (lf 123708011454621) (lf 123158187999296) (lf 123708011454621) (lf 123708011454621)) (lf 141300197728433) (lf 8634112179769926238370) (lf 3383707))) (node (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 7315234853) (lf 1966315) (lf 7315234853) (lf 7315234853)) (lf 15906480325) (lf 9298226494919463764140)) (node (node (lf 47832447049751) (lf 10469859356) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 1761367) (lf 8121131061)) (node (node (lf 86441664369572614550765582) (lf 13423149096) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100905971885) (lf 139103053652125) (lf 115457138711701987074490430)) (node (node (lf 1859747) (lf 15033983072) (lf 1859747) (lf 1859747)) (lf 1859779) (lf 108203214782563847118798918) (lf 3211569))))) (node (node (node (node (node (lf 286727) (lf 3211583) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 1966147) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 125908377215173) (lf 128108608413863)) (node (node (lf 112711552966797) (lf 3506557) (lf 112711552966797) (lf 112711552966797)) (node (lf 12684992677) (lf 17046683755) (lf 12684992677) (lf 12684992677)) (lf 8707854109071898083468) (lf 13503584176538449985582)) (node (node (lf 100615985504407) (lf 10940039198) (lf 100615985504407) (lf 100615985504407)) (lf 855784546461073558) (lf 12618104422856248573974) (lf 8523817079)) (node (node (lf 105014166282391) (lf 126455112319016) (lf 105014166282391) (lf 105014166282391)) (lf 9298023808194401697948) (lf 53332690034775) (lf 9445881521099734106334))) (node (node (node (lf 10000343173) (lf 3178833) (lf 10000343173) (lf 10000343173)) (node (lf 56628540153895) (lf 16913072252) (lf 56628540153895) (lf 56628540153895)) (lf 113812943986823) (lf 128108608659657)) (node (node (lf 44531361898505) (lf 13087408144) (lf 44531361898505) (lf 44531361898505)) (lf 11745419407) (lf 14966972559) (lf 132507192107217)) (node (node (lf 10805780631) (lf 138549069316126) (lf 10805780631) (lf 10805780631)) (lf 4362510361) (lf 15101239449) (lf 16577781975)) (node (node (lf 35736342749209) (lf 126455917625396) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405471) (lf 123710025097375) (lf 70926620958785))) (node (node (node (lf 13355786375) (lf 3539297) (lf 13355786375) (lf 13355786375)) (node (lf 1384489) (lf 15772336214) (lf 1384489) (lf 1384489)) (lf 15638012101) (lf 136904835670185)) (node (node (lf 1220629) (lf 10201096216) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 123709085556881) (lf 9445818464107209818288)) (node (node (lf 981886983952629915) (lf 1736739) (lf 981886983952629915) (lf 981886983952629915)) (lf 16845889723) (lf 16846135515) (lf 16980599003)) (node (node (lf 106113677910173) (lf 12214689846) (lf 106113677910173) (lf 106113677910173)) (lf 9371810785588751483038) (lf 12987084341976450596896) (lf 141303956250849))) (node (node (node (lf 84122371432581) (lf 3359091) (lf 84122371432581) (lf 84122371432581)) (node (lf 1532077) (lf 16107995236) (lf 1532077) (lf 1532077)) (lf 5436448837) (lf 13429788191944845393964)) (node (node (lf 117108525670533) (lf 92369446043676) (lf 117108525670533) (lf 117108525670533)) (lf 12550824083) (lf 14430134419) (lf 2023635)) (node (node (lf 6936696433977169445004) (lf 16643981347) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139101174472891) (lf 139103053766869) (lf 139104127525053)) (node (node (lf 8264866511433774596240) (lf 16107700288) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9445602264933595480224) (lf 107598678076773038304034852) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 99517145063557) (lf 16913031292) (lf 99517145063557) (lf 99517145063557)) (lf 117111747289221) (lf 9076870068535266394278)) (node (node (lf 25840603766799) (lf 3441023) (lf 25840603766799) (lf 25840603766799)) (node (lf 15906349229) (lf 17047617662) (lf 15906349229) (lf 15906349229)) (lf 7449747535) (lf 140203907735759)) (node (node (lf 118209782145171) (lf 105563719991326) (lf 118209782145171) (lf 118209782145171)) (lf 1107989974220062870) (lf 15101255893) (lf 8523800679)) (node (node (lf 122606218076311) (lf 136350717116456) (lf 122606218076311) (lf 122606218076311)) (lf 1564735) (lf 53332690001951) (lf 9445881518900173848766))) (node (node (node (lf 13221601413) (lf 3408215) (lf 13221601413) (lf 13221601413)) (node (lf 96218610196615) (lf 15302557796) (lf 96218610196615) (lf 96218610196615)) (lf 127007486173319) (lf 132506789404841)) (node (node (lf 7674566190327676371080) (lf 126453501706256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452239) (lf 53331750412305) (lf 141303419363537)) (node (node (lf 720660063086346376) (lf 12080021539) (lf 720660063086346376) (lf 720660063086346376)) (lf 8120606745) (lf 16711950537) (lf 2039929)) (node (node (lf 53330676293663) (lf 136351522422836) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117047) (lf 140202699579599) (lf 141304359002305))) (node (node (node (lf 11208417415) (lf 3457381) (lf 11208417415) (lf 11208417415)) (node (lf 97318121808009) (lf 139652339056726) (lf 97318121808009) (lf 97318121808009)) (lf 8560226109437932765320) (lf 893035)) (node (node (lf 10182836931262867980292) (lf 117657945423896) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 106114751733905) (lf 132505178546321) (lf 1007733)) (node (node (lf 33537319477275) (lf 15033172003) (lf 33537319477275) (lf 33537319477275)) (lf 68723570860085) (lf 16846119067) (lf 16846119099)) (node (node (lf 106113677910161) (lf 138550679928886) (lf 106113677910161) (lf 106113677910161)) (lf 106115691421873) (lf 17248821469) (lf 9482770506747171569856))) (node (node (node (lf 110512261111941) (lf 3408249) (lf 110512261111941) (lf 110512261111941)) (node (lf 1925295) (lf 15435915366) (lf 1925295) (lf 1925295)) (lf 7315497029) (lf 139104396091597)) (node (node (lf 7822122132367603810436) (lf 13087506460) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103915996995749) (lf 121510330785941) (lf 2056371)) (node (node (lf 8117414155484147122316) (lf 17046683683) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557138605) (lf 139103322218709) (lf 1139548160517701820)) (node (node (lf 303139) (lf 1638467) (lf 303139) (lf 303139)) (lf 565315) (lf 1062977070778040516) (lf 3227941)))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 14362935382) (lf 125906229502117) (lf 125906229502117)) (lf 8412634141899923931268) (lf 9076870067985174806694)) (node (node (lf 96217938927759) (lf 85771570872336) (lf 96217938927759) (lf 96217938927759)) (lf 4228243495) (lf 7449862223) (lf 140203773452463)) (node (node (lf 7895918115861830975622) (lf 14228373534) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8120623157) (lf 15101255881) (lf 7986798647)) (node (node (lf 8191210140627843104910) (lf 105565196386356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 69823350956063) (lf 52232909938719) (lf 70927023841377))) (node (node (node (lf 7231862348606289805445) (lf 3539287) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127004935774343) (lf 1966292) (lf 127004935774343) (lf 127004935774343)) (lf 8486430125394151096454) (lf 136905372803301)) (node (node (lf 7674638256168252833928) (lf 85772107743256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 132505178595529) (lf 141303419347153)) (node (node (lf 120407194837147) (lf 12885426211) (lf 120407194837147) (lf 120407194837147)) (lf 8120508441) (lf 1117015867253227720) (lf 140754200477928)) (node (node (lf 53328528777233) (lf 12214362166) (lf 53328528777233) (lf 53328528777233)) (lf 105015911309471) (lf 9371954918371161194702) (lf 141304358904033))) (node (node (node (lf 1122313) (lf 3539303) (lf 1122313) (lf 1122313)) (node (lf 1044931881915957412) (lf 15772418144) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1794253) (lf 1958123)) (node (node (lf 117108525670547) (lf 10201423896) (lf 117108525670547) (lf 117108525670547)) (lf 8855301943827497320616) (lf 8855378520966094717072) (lf 974899)) (node (node (lf 121506840682651) (lf 15435874339) (lf 121506840682651) (lf 121506840682651)) (lf 68723839311917) (lf 53332555816989) (lf 114852675792889672658419772)) (node (node (lf 106113677893785) (lf 13423345728) (lf 106113677893785) (lf 106113677893785)) (lf 141300197744817) (lf 9445746397716005126304) (lf 3350935))) (node (node (node (lf 110512261243017) (lf 3506553) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 138553901154406) (lf 1417261) (lf 1417261)) (lf 14832771277) (lf 130307497500845)) (node (node (lf 47830836387863) (lf 123155772080156) (lf 47830836387863) (lf 47830836387863)) (lf 99517749035156) (lf 14295802005) (lf 1126035161941164210)) (node (node (lf 34636696870927) (lf 105564391079976) (lf 34636696870927) (lf 34636696870927)) (lf 139101174472877) (lf 139103053717709) (lf 115457138711704186634747966)) (node (node (lf 1351843) (lf 14362001475) (lf 1351843) (lf 1351843)) (lf 1614019) (lf 1062977070777794724) (lf 3244331)))) (node (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 1638507) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 56630687883271) (lf 66527500754985)) (node (node (lf 927828394321764486) (lf 92368640737296) (lf 927828394321764486) (lf 927828394321764486)) (lf 12819243183) (lf 14966972615) (lf 9372026984762365821102)) (node (node (lf 1253401) (lf 126454441230366) (lf 1253401) (lf 1253401)) (lf 3691323417) (lf 14430052505) (lf 16712130743)) (node (node (lf 18144022470673) (lf 14228553780) (lf 18144022470673) (lf 18144022470673)) (lf 69823216672799) (lf 140202833862875) (lf 70927023611969))) (node (node (node (lf 4764917767) (lf 3408225) (lf 4764917767) (lf 4764917767)) (node (lf 127005875298439) (lf 123159664394326) (lf 127005875298439) (lf 127005875298439)) (lf 14027399367) (lf 128108474212521)) (node (node (lf 10403111059) (lf 92369177608216) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 132505178595473) (lf 141303419314353)) (node (node (lf 120407194820755) (lf 1335363) (lf 120407194820755) (lf 120407194820755)) (lf 12685107379) (lf 1117015867253129368) (lf 8389615675)) (node (node (lf 53330676293657) (lf 117659958689846) (lf 53330676293657) (lf 53330676293657)) (lf 140200551833775) (lf 1843297) (lf 141304224751809))) (node (node (node (lf 110510650499207) (lf 3285391) (lf 110510650499207) (lf 110510650499207)) (node (lf 1044931881915941000) (lf 139653010145376) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1925327) (lf 68726792429645)) (node (node (lf 99516071190661) (lf 138548666662936) (lf 99516071190661) (lf 99516071190661)) (lf 12550840499) (lf 14430150867) (lf 679987)) (node (node (lf 121506840682645) (lf 1335403) (lf 121506840682645) (lf 121506840682645)) (lf 68723570745373) (lf 68725718491165) (lf 114852675792886373586534460)) (node (node (lf 106113677861009) (lf 125357211287616) (lf 106113677861009) (lf 106113677861009)) (lf 141300197728417) (lf 1876069) (lf 3522833))) (node (node (node (lf 86321394720901) (lf 3375485) (lf 86321394720901) (lf 86321394720901)) (node (lf 7315365933) (lf 16643981419) (lf 7315365933) (lf 7315365933)) (lf 13758931085) (lf 1957999)) (node (node (lf 87421443301523) (lf 15771861020) (lf 87421443301523) (lf 87421443301523)) (lf 3691307031) (lf 12618104422856248672326) (lf 8389566565)) (node (node (lf 88521357615255) (lf 14228455464) (lf 88521357615255) (lf 88521357615255)) (lf 139100905971869) (lf 9298167940976811344076) (lf 141304358887615)) (node (node (lf 1351717) (lf 15301640259) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 108203214782563847118798886) (lf 3391797))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309887) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 1966275) (lf 99517413531813) (lf 99517413531813)) (lf 117111478853765) (lf 127008828350631)) (node (node (lf 918828891648401540) (lf 3359103) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11611185293) (lf 17047576702) (lf 11611185293) (lf 11611185293)) (lf 1695823) (lf 140203907735783)) (node (node (lf 100615582834823) (lf 92369580261406) (lf 100615582834823) (lf 100615582834823)) (lf 1107989974220161190) (lf 14967038103) (lf 8121147495)) (node (node (lf 122606352326807) (lf 11275165736) (lf 122606352326807) (lf 122606352326807)) (lf 9298023808194401632412) (lf 69825498701915) (lf 9445881521099734106302))) (node (node (node (lf 11074084997) (lf 3211601) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 17047289982) (lf 56628540203047) (lf 56628540203047)) (lf 127008023060679) (lf 128108608659625)) (node (node (lf 82209907429036952849072140) (lf 13422952464) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16040452263) (lf 16040714383) (lf 132507192107185)) (node (node (lf 10268893321) (lf 139648580960286) (lf 10268893321) (lf 10268893321)) (lf 8120705077) (lf 16711852233) (lf 16577781943)) (node (node (lf 53328528793625) (lf 12080472116) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117051) (lf 140202833862815) (lf 141304359002361))) (node (node (node (lf 10134610055) (lf 3375461) (lf 10134610055) (lf 10134610055)) (node (lf 97318121824421) (lf 16107880534) (lf 97318121824421) (lf 97318121824421)) (lf 13490495625) (lf 9150666052579048063176)) (node (node (lf 15944596496389) (lf 13087473688) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766673) (lf 132505178579089) (lf 9445818464106941382832)) (node (node (lf 981886983818403986) (lf 1736867) (lf 981886983818403986) (lf 981886983818403986)) (lf 16845856923) (lf 14832853147) (lf 16980598971)) (node (node (lf 123705863954589) (lf 15772074038) (lf 123705863954589) (lf 123705863954589)) (lf 9371806279240076607646) (lf 12987084341976316379168) (lf 141303956250817))) (node (node (node (lf 92918464454789) (lf 3391859) (lf 92918464454789) (lf 92918464454789)) (node (lf 1925293) (lf 136354743648356) (lf 1925293) (lf 1925293)) (lf 6241787981) (lf 139104396091621)) (node (node (lf 117110136348821) (lf 98966515908636) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 14698569875) (lf 2023603)) (node (node (lf 8117288054694580748428) (lf 16644333688) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103916399665309) (lf 121510733455517) (lf 1153060609606910172)) (node (node (lf 8265006124671624773776) (lf 136352327729216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1153027620231053472) (lf 130307497681061) (lf 3522841)))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 17046683715) (lf 125906229469349) (lf 125906229469349)) (lf 125907840311429) (lf 8781695141208057757862)) (node (node (lf 43432789811215) (lf 3506559) (lf 43432789811215) (lf 43432789811215)) (node (lf 15906218125) (lf 138555109113976) (lf 15906218125) (lf 15906218125)) (lf 5436465167) (lf 140203907735727)) (node (node (lf 100615985488007) (lf 10603749406) (lf 100615985488007) (lf 100615985488007)) (lf 9076653868811560468630) (lf 14430150857) (lf 8523800663)) (node (node (lf 105014031999119) (lf 138549740404776) (lf 105014031999119) (lf 105014031999119)) (lf 69823350956091) (lf 69825498701903) (lf 9408965512754617893054))) (node (node (node (lf 11074183301) (lf 3424599) (lf 11074183301) (lf 11074183301)) (node (lf 127005338443943) (lf 15436775526) (lf 127005338443943) (lf 127005338443943)) (lf 127008023044231) (lf 136904835915977)) (node (node (lf 7674638247921714299016) (lf 15771762704) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8781505959783715618958) (lf 53331750395921) (lf 141303419363505)) (node (node (lf 1269787) (lf 12080930868) (lf 1269787) (lf 1269787)) (lf 4362412057) (lf 15101141145) (lf 8121131113)) (node (node (lf 35736342732825) (lf 138550545711156) (lf 35736342732825) (lf 35736342732825)) (lf 106115691307167) (lf 122609976598687) (lf 141304358969585))) (node (node (node (lf 13355901063) (lf 3359079) (lf 13355901063) (lf 13355901063)) (node (lf 128104984289445) (lf 125359358771296) (lf 128104984289445) (lf 128104984289445)) (lf 12175328519692063703106) (lf 909419)) (node (node (lf 99516071190675) (lf 123155503644696) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607913) (lf 132506252353681) (lf 958547)) (node (node (lf 85837127537679366701088780) (lf 15033720928) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 68723570860061) (lf 9224371956933029675162) (lf 9372081034554964132026)) (node (node (lf 123705863954577) (lf 139650191573046) (lf 123705863954577) (lf 123705863954577)) (lf 106115691421857) (lf 15101304993) (lf 9482770504547611443392))) (node (node (node (lf 92919001391241) (lf 3424633) (lf 92919001391241) (lf 92919001391241)) (node (lf 1532067) (lf 15772467302) (lf 1532067) (lf 1532067)) (lf 7315628109) (lf 139104396091565)) (node (node (lf 1237015) (lf 13423050780) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 117112149942421) (lf 1859795)) (node (node (lf 8117414157133615890572) (lf 17046986878) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557138589) (lf 123709890928797) (lf 1153060608667254972)) (node (node (lf 319523) (lf 1638595) (lf 319523) (lf 319523)) (lf 581699) (lf 1062977070778040484) (lf 3227943)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 15034024032) (lf 125905692565637) (lf 125905692565637)) (lf 8412670172895966150788) (lf 1908841)) (node (node (lf 113810124972175) (lf 86871082516496) (lf 113810124972175) (lf 113810124972175)) (lf 7449468967) (lf 14027448519) (lf 131407143362735)) (node (node (lf 7896026205551489900690) (lf 117658348077086) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 4362526761) (lf 16711950551) (lf 7986667575)) (node (node (lf 8191210140627843072142) (lf 12080144436) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 69823216705591) (lf 69825364418639) (lf 70927023841345))) (node (node (node (lf 4764803079) (lf 3440987) (lf 4764803079) (lf 4764803079)) (node (lf 100617059360903) (lf 16644735096) (lf 100617059360903) (lf 100617059360903)) (lf 8486466154191170060422) (lf 132506789388489)) (node (node (lf 10134659219) (lf 86871619387416) (lf 10134659219) (lf 10134659219)) (lf 97318524493969) (lf 114912858284177) (lf 141303419347121)) (node (node (lf 102814874558611) (lf 12886237248) (lf 102814874558611) (lf 102814874558611)) (lf 11511056562061215858712) (lf 1008923978503880856) (lf 2056315)) (node (node (lf 53330676293661) (lf 13087719478) (lf 53330676293661) (lf 53330676293661)) (lf 140200551866551) (lf 8265145767599913156766) (lf 141304358904001))) (node (node (node (lf 13745036271621) (lf 3178861) (lf 13745036271621) (lf 13745036271621)) (node (lf 8560081976655523119240) (lf 16107962464) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1925325) (lf 1925347)) (node (node (lf 117110136283283) (lf 15771828248) (lf 117110136283283) (lf 117110136283283)) (lf 8855234388183685070992) (lf 1728595) (lf 1007715)) (node (node (lf 103914386186389) (lf 15436374118) (lf 103914386186389) (lf 103914386186389)) (lf 68723839311901) (lf 68725718605853) (lf 114852675792889672658288700)) (node (node (lf 106113677893777) (lf 14228652096) (lf 106113677893777) (lf 106113677893777)) (lf 141300197744801) (lf 6913040483) (lf 3416479))) (node (node (node (lf 7379382255801213173892) (lf 3539321) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315267629) (lf 139653412798566) (lf 7315267629) (lf 7315267629)) (lf 15906513101) (lf 8855504637150434525356)) (node (node (lf 47830433718279) (lf 125354795368476) (lf 47830433718279) (lf 47830433718279)) (lf 846776247694688404) (lf 121510330671253) (lf 8389599349)) (node (node (lf 86441664369572614550798358) (lf 11274838056) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139101174472861) (lf 121510330736797) (lf 115457138711704186634616894)) (node (node (lf 1368227) (lf 14362894422) (lf 1368227) (lf 1368227)) (lf 1630403) (lf 1892455) (lf 3309867)))) (node (node (node (node (lf 2483200005) (lf 3260747) (lf 2483200005) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 1925320) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12027664488512300269574) (lf 66527500738601)) (node (node (lf 927837190414786694) (lf 98965710602256) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702671) (lf 16040714439) (lf 9372022478413690945710)) (node (node (lf 2214797335) (lf 10604077086) (lf 2214797335) (lf 2214797335)) (lf 8120623145) (lf 16711868569) (lf 17114783975)) (node (node (lf 35736342749213) (lf 117659824472116) (lf 35736342749213) (lf 35736342749213)) (lf 69823216607263) (lf 123710025195679) (lf 70926889590881))) (node (node (node (lf 4765048839) (lf 3440993) (lf 4765048839) (lf 4765048839)) (node (lf 6715398561535624495238) (lf 125358687682646) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 114912455614601) (lf 136905372803273)) (node (node (lf 12013723795) (lf 98966247473176) (lf 12013723795) (lf 12013723795)) (lf 132503030849681) (lf 132505178579145) (lf 9445818464107210014928)) (node (node (lf 120409073901723) (lf 1597603) (lf 120409073901723) (lf 120409073901723)) (lf 12685107355) (lf 1117015867118911640) (lf 8523833435)) (node (node (lf 53330676293649) (lf 123157516910646) (lf 53330676293649) (lf 53330676293649)) (lf 140200551833759) (lf 12987084341976450695248) (lf 141304224686305))) (node (node (node (lf 92919001325703) (lf 3309935) (lf 92919001325703) (lf 92919001325703)) (node (lf 10994736881380318609442) (lf 126459138850916) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 1794243) (lf 68726792429613)) (node (node (lf 117108257235077) (lf 139648178307096) (lf 117108257235077) (lf 117108257235077)) (lf 12148170899) (lf 14698586323) (lf 111830139851395718072385586)) (node (node (lf 121508719763613) (lf 1925283) (lf 121508719763613) (lf 121508719763613)) (lf 95507501207548606221221916) (lf 123709890978005) (lf 139105067180221)) (node (node (lf 123708011454617) (lf 126456722931776) (lf 123708011454617) (lf 123708011454617)) (lf 869299194305052832) (lf 107598678076773038304280644) (lf 3227925))) (node (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686309) (lf 16644923512) (lf 11879686309) (lf 11879686309)) (lf 15906611405) (lf 69826438291535)) (node (node (lf 100615582834835) (lf 16107405340) (lf 100615582834835) (lf 100615582834835)) (lf 93696104730988573316399126) (lf 12617996332616565440534) (lf 8389566517)) (node (node (lf 105014166282395) (lf 117659019165736) (lf 105014166282395) (lf 105014166282395)) (lf 139100905906333) (lf 8265136760400524181660) (lf 140204578824383)) (node (node (lf 55528894341157) (lf 15435874371) (lf 55528894341157) (lf 55528894341157)) (lf 1459208065340948484) (lf 108203214755541699262988326) (lf 3522871))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13f2268c44909a1 0xc3254ac41b0b12 0xbe2182c3050dce 0xc36071821306f2) (w 0xbe254bc2db0611 0x1dda54cc0e3041a 0x1c441ce8a9b8e72 0xe9c1d88272953b)) (q (w 0x1b4c36c8776874f 0x21264408848953f 0x13fe28286d309fd 0x13fa043c47d010d) (w 0xdbc17945058b1a 0x2a86444882a8da7 0x2a762c887951539 0x20f4551c88110fd))) (q (q (w 0x2a9e2e18753154b 0x1832554c65d0ab2 0x2ba555c6e70de2 0x2ab6231808b0126) (w 0x1e143c587230785 0x5bc19f8148955f 0x1b742804ab182ce 0x1d0c3b346d58daa)) (q (w 0x2ace44488868dbb 0x1d5c3bb8ab590fa 0x2ade39c870f0b32 0x2ae609880d302c9) (w 0x268a282c0f50a09 0x2aee4d589af0cce 0x28d451c86671459 0x2afe3708766957b)))) (q (q (q (w 0xe961d283af04e5 0x2672560c5d70bf5 0x26b4561c99b0a4e 0x2b1e29389d6958b) (w 0x2b2e4f38ac993aa 0x14ac566c5331425 0x288c2948a36959f 0x232a569cacf15a3)) (q (w 0x2b5e4648ad58a4e 0x2b6e5698ad991b6 0x2b762998531142d 0x2b7452c852f1445) (w 0x232429688ce95bb 0x267256ecadd11b6 0x2b864cd8adf8a52 0x2b8e443888910d5))) (q (q (w 0x2b963a187ad0ed5 0x2462573c87b1035 0x1daa574c1df0396 0xdc45724aeb8e86) (w 0x2bbe444883a95db 0x219436f4af1910e 0x1e942e248658fb6 0x2bd63cd877695e7)) (q (w 0x285c57bc5291455 0x14bc2928a1295f3 0x285257ccaf915f7 0x146628c8afd8a5e) (w 0x20c642988631061 0x214e39183bf0611 0x2bfe4ea852913ad 0x2102577caef1055))))) (q (q (q (q (w 0x1b643b948419086 0x2c0e3a187689603 0x81c1078a6304e5 0x14a44dd4b0583ea) (w 0xe443bb4b079372 0x2c263d58aea8723 0x9ca585c619149d 0x3844784b0d840e)) (q (w 0xb041394b0f91ce 0x28cc1d38a3a9623 0xb3c1f44b13928e 0x284c070899a962b) (w 0x26b40708a36962f 0x2c6e333876e9633 0x28d258ec6ed0ed1 0x208258fc9ab01c2))) (q (q (w 0x97c22787f71072 0x195434782729643 0x2c961b283751647 0xbca593c2310615) (w 0x2cae06b8b2985be 0xf82596c0d70035 0x81c17c4b2f859e 0x2cce1b8876a9663)) (q (w 0x2cd60e583b307cd 0x1fe612f87d50ff1 0xeb459bc7230611 0x2cee11883049673) (w 0xe9c1f04b3d8756 0x14a59fc371040e 0xdf43b54b418462 0x2d163878a909687)))) (q (q (q (w 0x26725a3c74704e5 0x2c3c5a4c0d901b6 0x2d2e16d82f2961f 0x1ff25a6c27f04e5) (w 0x282c00d47fd9102 0x19b43b74a0b92ce 0x14cc524457b8af6 0x147c50a4b4f8a3a)) (q (w 0x6a5a7cb4f1446 0xdf41794b5185c6 0x2d56115830496a7 0x1cd25abc3b704e5) (w 0x275a5acc7190f4e 0x27625adca2b03be 0x9725aeca3d03be 0x7dc12c4b5f859e))) (q (q (w 0x21c44374b6183ea 0xb3c3e083e896c7 0x213e444884e96cb 0xc2a444c73f0eed) (w 0xc2a5b3c6e50de6 0x1fdc12f4b698e46 0x18cc11a825a8fef 0x2db624f869e96d7)) (q (w 0x1c9c2148b510615 0x4e42a74b518466 0x81c12e413989ce 0xb3c1f34b6f8582) (w 0x19bc16286c896e3 0x2dd654f850096e7 0x20ec3ed882b110e 0x244400d47db8b8a)))))) (q (q (q (q (q (w 0x1ca4185482b920a 0x244616d8b52910f 0xc145b3817f0185 0x162c3ed417f85c6) (w 0x190c167825a8fb7 0x7541bb83e896a7 0x2de6438888296ef 0x2882596c0e91659)) (q (w 0x156c3ab4b7b8f76 0x2ad655a875496fb 0x275c5bfc7c71469 0xa8c14d83de9703) (w 0x2e163dd8a349707 0x17c22a5c54b0b69 0x1d3437a4b87880a 0x2e260d688b68e9b))) (q (q (w 0x1a0c2278ae710b5 0x20be438882e95cf 0x1d0c3c24b8b911a 0x17c41448678971b) (w 0xdec1394b8f8bda 0x21fc3ab4b9186d2 0x2a943ab47d78fae 0x2a9658682f490ff)) (q (w 0xbd2586c411171d 0x149c4644b8f85b6 0x1c3c2c584fc9727 0x2e5e033825c972b) (w 0x9ca5ccc2dd04e5 0x1dda5cdc36b06fe 0x16442e28b9d95e2 0x1f543e94b9f872a)))) (q (q (q (w 0x1f5616f80c28fa7 0xbcc1da828504e5 0x2e8616d8a9705ea 0x16fa5d1c2e10de9) (w 0x2a742c8888f1082 0x20ce4218832974b 0x1dda421c0d31651 0x22da594c38d0e6e)) (q (w 0xb841394ba78216 0x2eae3a286f49753 0x118a5d6c3a307c5 0x1b1c36084970ce2) (w 0x21fc2e14baf87ee 0x2ec657785c290ff 0x25ea5d9c74b04e5 0x149c5134bb58a4e))) (q (q (w 0x1f9a5dcca3b176f 0xdcc1d247e78fb2 0x2eee0e283e907ce 0xca44dd823312f9) (w 0x1c6c39a4bbd8626 0xf825e0c605177f 0x1afa5e1c2a30536 0x11dc33d4bc589a6)) (q (w 0x64a5e3c6c10d8e 0xd2c3ab4bc98266 0x2f36271874c9797 0xc225e7c65b0d85) (w 0x2f460fb82391752 0x1ffa5e9c2db05e1 0xb7c00d47d98fb2 0x2f561798a990fff))))) (q (q (q (q (w 0x1d4a5ebc22f04e5 0x8545e94bd98cb6 0x1fd63fa825e97b7 0x2f764bd82331371) (w 0x9ca40ec81d089d 0xc744dc4bdf86c2 0x9ca5f1c97b17c3 0x2f545f2c37906ce)) (q (w 0xbcc10687fe97ab 0xd0455247ff85f2 0x153a552c6590dda 0x2f9e3a485ab026a) (w 0xbca5f4c02f05e5 0xc644c94beb850a 0xc4c4ca4bed864a 0x17ba5f6cbed1366))) (q (q (w 0x6c44754bef8ce6 0xeac1ef4bf1837a 0x2fd60d885c297e7 0x13fa5fbc3ad0f0d) (w 0xe3454b4bf981de 0x2ece32c8bb297f7 0x8fa5fec24707bd 0x25ca5eac1f717aa)) (q (w 0x25d25ffc9b3065e 0x2ffe5ff8319063a 0x2e52600c2e10691 0x1e1a601c58b1762) (w 0x3d44854c058e86 0x302606488fe980f 0x2f02605c5111429 0x149c5104b85970a)))) (q (q (q (w 0x2f045c287bb181b 0x13e4014801a970b 0xbd412e86f305be 0x2cb43ff82070502) (w 0x834270801a981f 0x2e6459682f50dea 0x11745ea8581181e 0x149c219845108b6)) (q (w 0x8bc3ff8aa50a22 0x181c302871b0466 0xfdc0fb8051165a 0x2e142de8bb50c0b) (w 0x1ffe20885f08c0f 0x181411c852717c5 0x2e6656b8b850b7a 0xd845eac32f1595))) (q (q (w 0x149c219845d04e6 0x2e3c17982850a22 0x181c5cc823f05b6 0xfdc3968b2d0c0a) (w 0x2b5c02881f70b7a 0xcbc56b423f970a 0x8cc18c89ba8c0b 0x2b5c11f860512fa)) (q (w 0x8fe11f8bc11702 0x8fc4ce8bbd15ad 0x181e09881688c0b 0x2cb627f8aef0b89) (w 0x26425c0c2cb0161 0x1bd25c2c97f0b16 0x30a5ccc4e105c6 0x2f8e06a8bbd8262))))))) (q (q (q (q (q (q (w 0x266a607c3b90f1d 0x25d211fc423047e 0x2f72608c9b30466 0x8fc19483130846) (w 0x1444219423f95ae 0x144302823f07ee 0x2b211fc6050a4e 0x68443f460580ca)) (q (w 0x304e37f835b17bb 0x8fa60ac52b1465 0xa94055423f959e 0x181603e8604982f) (w 0x27a607c74b181d 0xdb45ef409f854a 0xe1a60cc2f317bf 0x3ec48a4c1b850a))) (q (q (w 0xe14132838a983b 0x17c423d85ee870b 0x29743e28a8c8717 0x295a60fcbc1047e) (w 0x2f0460f87af0f62 0xe543bb47b1847e 0x11dc3604bc18b32 0xa940504c1f8d8e)) (q (w 0x5c00981149843 0xf8c15d8bde9847 0x19cc1d34c2587ce 0x1d0c1b8876907c6) (w 0x1bb413f82f0984f 0x2f4a614c2830ed2 0x2ca5f4c2db17d2 0x14845114c2b812a)))) (q (q (q (w 0x30be51b8335185b 0xf12438c8711119 0x1842618c26104ca 0x30ce38d86230bb2) (w 0x30d600580090229 0xbcc16f82db022d 0x308c10f821d050a 0x1fc0b74c37986a)) (q (w 0x30ee29189ba9873 0x282a425cb791095 0x9fc17c4c3d821a 0xcd46174c3f87d2) (w 0x31066168a36985f 0x14b4621c5231425 0xdc45418bde988b 0x312607a8914988f))) (q (q (w 0x312e1b1837304e5 0xbc2617cc45185d 0x313613282dd043a 0xc2a627c1db07d1) (w 0x1a72628c04f00a2 0x1a045904c53893e 0x148451b4c558cfe 0x31662ec860c98af)) (q (w 0xf9a62dc547028d 0x16f456e4c5d857a 0xfa41d48c4a98bf 0x312c5d64c6187ce) (w 0x318416482bd04e6 0x287c31f8a7a975b 0x2146438885098c7 0xf8c1f482c90749))))) (q (q (q (q (w 0x284c31f8a3490e3 0xa6c083824098cb 0x319e183830903ee 0x306a426c8631099) (w 0x218e17a82f30676 0xf9a60dc04f0c29 0x2f7c1d28c698536 0xb1c1d24c6b86da)) (q (w 0xaba636c3e307d2 0x31ac1d282bb012a 0x31ae636836d17be 0x9ca637c6ed05e5) (w 0xfa41d183a90592 0x8e41834c7187c6 0x1d5c5bc886e98e7 0x1bdc39c87930e66))) (q (q (w 0x2de629088c890df 0x2a844354c759196 0x31e620288c898ef 0x1402571cae30e65) (w 0x9ca63bc73318ee 0x4cc1a44c7b8746 0x1c8c1d6830698fb 0x1e4c5718a9a98ff)) (q (w 0x2dc1794c818e0a 0x32161fe85e29907 0x321e012802705f1 0x322639380b7152d) (w 0x26ea617cc2f18e9 0x323658c8c8b863e 0x26ea647c61d1435 0x199c3b44c918a4a)))) (q (q (q (w 0x32563c98a389927 0x325e53f831f138d 0x18425a6c29d1699 0xdb461f4c99808a) (w 0xbe416e8b4c987f 0x30aa64dc3e905e6 0x1ba43c34c9d87b6 0xbc264fc71f0c2a)) (q (w 0x1bc417a4ca18de2 0x329615087869947 0x329e31b84c90d8d 0x1a654c4830115) (w 0x1c7c30640078fa6 0x32ae15e8bde8fa7 0xc2a656c61f14c9 0xea45ef4caf847a))) (q (q (w 0x28ca658c3e907ce 0x2540cb4cb381c2 0x32de3878bc0996b 0x2d5a1e2c33b0789) (w 0x9ac1c34b57877a 0x32ee10c82f49973 0x1e1c65ec2a7060d 0x32fe3918743077a)) (q (w 0xb6c54b82a30615 0x1b843a382731983 0x33162eb85fc9987 0x2a5a663c72718e5) (w 0x33041e24cc98e4e 0x2fac17a43c5952e 0x2c004811a97d7 0x279c18f89b29997)))))) (q (q (q (q (q (w 0xcc418b89ca999b 0x202c4044ccd999a 0x333e5ab8a969013 0xb525c5cb8b0a01) (w 0x2e841e24cd184fe 0x2e8616d82f31982 0x1dba667c723199d 0x1c8c54b4cd38512)) (q (w 0x2bec6174cd5875a 0xb6c65f8b90985f 0x33665d9878699af 0x336e02180490155) (w 0x337646d831d1395 0x45e08c8011022d 0x466008800901d9 0x251a66fc04d060d))) (q (q (w 0x7e4670c2f501c2 0xd941394ce383ea 0x1bdc6404ce586ea 0x98413583889903) (w 0x33941508c0499cf 0x33ae1d5830499d3 0x2a6a3f5c80b0fd5 0xc7c4c94ab5956a)) (q (w 0xc444e54ced935a 0x26b2676cced0656 0x236a677c8bf066a 0x33bc678c32b0652) (w 0x33ce29188ca99df 0x2f025a2c7091689 0x1e845124bc18e72 0x1e243478bb299eb)))) (q (q (q (w 0x4144294cf78f1a 0x32ac6384cf985b6 0xb241f44cab9962 0xee43c44cb186da) (w 0x1da267dcbb304e6 0xbcc64d86ed0ca6 0x1e3264dc37107c6 0x2a6a3c5c78b0dc2)) (q (w 0xa1c10e478d8b32 0xb40434cfd8056 0x30860248c20810f 0x33f204fc049013d) (w 0x19643a74cfd83ea 0x1a7e32a869e8e9f 0x1a6a21cc3f70871 0xfdc218469b8caa))) (q (q (w 0x10d61fb84348863 0x10ca2edc3fb0bb5 0xfd420b443387ee 0x104e1fa8412882f) (w 0x90a20ac3f50829 0x7dc120424383ee 0x10de1fb84368483 0x19da34ec6550d39)) (q (w 0x194c33c46778ca6 0x19ee329867a8cf3 0x86a10ec1f50439 0x7d410f421b83ea) (w 0x8860fa8220843f 0x2a5a5b6c65516d9 0x1c7439a4cff8e3a 0x2d360fa8b4c9a03))))) (q (q (q (q (w 0x1b4a629c65518a5 0x193433246d381b2 0x198e32686628ccb 0x8a2681c6e705e5) (w 0xfbc20f422983de 0x10861f78420883f 0x1a12102c1ed0409 0xfb41ff46858c9e)) (q (w 0x1a0e327868287ff 0x2daa59ec10f1679 0x74c3024b6b80c6 0x2a563898a948c0b) (w 0xe4257ac70515e9 0x42c0bf43918e22 0x2f063878bc082ff 0x21ba614c37b1851))) (q (q (w 0x1c3c3c6486f8e0a 0x2f463938bd08f1b 0x2e92133c267175d 0x9bc6264ba58f2a) (w 0x31360e68c6c975f 0x2d42554c6fd1551 0x1c243ed4b5187ee 0x2e7e3ce8b9e8fb7)) (q (w 0x33a2609c55b1825 0x193c62a4c6d87b6 0x31ae0e68c6a98ab 0x2ab259fc1f5167d) (w 0x1fc412f4aad802a 0x97e3f9825e8fe3 0x113a3f9c819089d 0x207c22748199036)))) (q (q (q (w 0x207e410844e9037 0x1502227c823089d 0x219c36f4541906e 0x202c3f446df9102) (w 0x1f7640587dc8fd3 0x1fc2405c8791025 0x21e43f947f190f2 0x97e43d825e8fe7)) (q (w 0x1f7a409c87b1031 0x21a43f647df90d2 0x1fbe43487ee8fdb 0x203a400c8691001) (w 0x21a440a480f90d2 0x206642e881a902b 0x207a40dc8391051 0x116400d481f9072))) (q (q (w 0xfe61fc801a88b3 0x6a1fac3f50035 0x280c00d48219276 0xfae1f5801a9047) (w 0x6a1fbc3f70035 0x114c00d43fb87f6 0x117e22f801a88a7 0x6a414c9790035)) (q (w 0x27cc00d483793de 0x21764e9801a9073 0x6a433ca0d0035 0x281c00d48699422) (w 0x21ee4fb801a90f3 0x6a440c9b70035 0x27ec00d48c7918e 0x25e64cc801a9277)))))))) (q (q (q (q (q (q (q (w 0x6a452c8a50035 0x64231401b91da 0x23b649f84628033 0x118a007c00f08c5) (w 0x257c4764015802a 0x176e0fd85da88c7 0x208a410c1eb1041 0x24f41f5482392ba)) (q (w 0xfee0fd83fa87d7 0x20da414c92b1051 0x251c41c48379286 0x217649b885c91db) (w 0x21a2433c96b10cd 0x258c43c486992de 0x21ee4a5887a90f3 0x231a440c9331101))) (q (q (w 0x253c49d48c79176 0x24fe49789789277 0x6a44dc89b1149 0x1e5c5e0401b91c6) (w 0x257e5e88304914b 0x2e7a3edc7990fb5 0xf346364979835a 0x26de3d68c269333)) (q (w 0x21724e9c0091559 0x28624f7c10701fe 0x9c10e49f38c3e 0x282a4fbc2f517d6) (w 0x29fc00780150032 0x280e42485e093f7 0x281e08380ff07e9 0x283608380ff1415)))) (q (q (q (w 0x8cc508c7270c21 0x16742d18014955b 0x2f06146876a973f 0x9fc1104bd18cee) (w 0x8d43198b6b04b2 0x2fac1c382f2984f 0xbd2636c6ed0e96 0x2cda674c20f05be)) (q (w 0x1be45164d0596ae 0x9dc2368b209a0f 0x11b62f085e30c9a 0x342618d83271325) (w 0x2e343c482ab0785 0x83417a43c38e86 0x29c2686c2db1a17 0x8c41fc4d0f8c32))) (q (q (w 0x2f443b34b6796ce 0x1bdc37c8a6897a3 0x1be437d89a29a23 0xc1c1db8b4c9a27) (w 0x18b4555825b04b2 0x345611987230d0e 0x345e343862d1555 0x346608380ff127d)) (q (w 0x1a1c68dc2330c19 0x347e1d883e69a3b 0x31ea690cce51332 0xfa41f182bb058e) (w 0x34961d483e69a47 0x349e6918ce50576 0xf8a694c3fd09f1 0xbc1784d219a42))))) (q (q (q (q (w 0x2ebe5d782dd1a57 0xf8c614829d04e6 0x5ba696cc9b07d2 0x19da697c2f919fa) (w 0x1dac178847f0512 0x34c637086e70ed2 0x1dbc3b58283168d 0x34ce3a18788968f)) (q (w 0x872696c3711a59 0xbc4179802f0512 0x34d63b7876b0dda 0x2ebe16e8baf05e5) (w 0xb1e16382bb04e5 0x222269bc38d07bd 0x34c47648898b0e 0x34ee1128cc49a73))) (q (q (w 0xc2269ec2dd18f9 0x1ca416d81110756 0x35062c385c29a7f 0x1daa6a1c7211a65) (w 0x25c0584d458e8e 0x16c41d98d429a8f 0x15546a04d498f5a 0x352e13f821c9a83)) (q (w 0xfae06b80e907d5 0x27ea6a6c47f0ed5 0x2c0c3b5847f0aca 0x6442e4d4f8e86) (w 0x21a26a8c00f002a 0x354e543800f002a 0xf926aac7ad1a65 0x12dc05a4d578766)))) (q (q (q (w 0x12de03e8069001e 0x3566048807f0155 0x25426adc3990eed 0x35760f681f30bc2) (w 0x10526afc80306bd 0x5bc27c847d005a 0x1cf43ab4d6181ce 0x44c61e4d63869e)) (q (w 0x35963d68b02987b 0x19926b3c66f074d 0x9dc32687f310ae 0x355e3db8d5684ef) (w 0x209625887f31049 0x841ff80071021 0x1ea45c6481187da 0x35ae1df8d329ad3))) (q (q (w 0xeb41f0836d19ed 0xf42ff4d6d8f6e 0x21364268872807b 0x125624884950bf5) (w 0xf2439c3711695 0x1a1c363403b8076 0x35be2eb85de807b 0xf826b8c37117a5)) (q (w 0x1f044e44d73875a 0xe926bac9cd1366 0x1bb43b54d778cde 0x11bc13b4d7985ee) (w 0x1944327877284ef 0xe3c3a08af488df 0x1ea43d689e48ca3 0x27ac3e08a8c9af7)))))) (q (q (q (q (q (w 0x1edc5494d7d9af6 0x35f66be8a8b13d2 0x11326bfc6870f15 0x12343b94d81899a) (w 0xfd26c1c58f0b8a 0x8e41874d858066 0x3626337821c9b0f 0x1e243c786870fa1)) (q (w 0x362e3948a968fa3 0x311a6c6c0e910cd 0x3612623c37112d6 0x278c6a84d8583ea) (w 0x17960fe85e49aa3 0x363e3d2879f13d1 0x36464e482d31141 0x2c0a6c9c68d1719))) (q (q (w 0x365e1bd8d958cde 0x366604b84bd0161 0x12f4344842b0951 0x2baa2d7c5af012e) (w 0xb241f24aeb8f52 0x1edc1d981c519ee 0x207c42c86629b37 0x218643086829b3b)) (q (w 0x35de1f28d770d91 0x367e34582390c19 0x33da6d0c7a91b2d 0x1c8c1d68d6d0592) (w 0x5443d4d6d8f6e 0x368e5228019001e 0xf826d2c3a907c1 0x1ba43c74da78756)))) (q (q (q (w 0x365c5ab87889b53 0x1de26d5c7430f52 0x2acc3bcc77b0da2 0x36b63a3876c8ef7) (w 0x33da69dc7151a75 0x33626d7c7b7074e 0x1edc16482bd074e 0xdbc0738b4a99b3)) (q (w 0x1d4c42585de9b63 0x119637e865d08ca 0xb4c26681cd1aed 0x1a9c3b4484b8f82) (w 0x12d425f89fa9aef 0x36d61a08bae9b67 0x33ea6dbc7470ed1 0x365c6a18b8d0556))) (q (q (w 0x2f4c5f4821c9b73 0x36f634586129b77 0x9cc5c8866f0ed1 0x9de13b85c29b7f) (w 0x1e546e0c73910fd 0x30c46dd4dc38b22 0x36121e2ccff078a 0x3c20a4dc5802a)) (q (w 0x21563ec88549b8f 0x20726e4c3c119ed 0x354a6e5c58f0b0e 0x20ea6a9ca870032) (w 0x1e9c581477b8ef6 0x373e1448bd29b9b 0x2b26e8c5750029 0x2f7a0c2c18f030a))))) (q (q (q (q (w 0x31346358c250556 0x156c2e1418f839a 0xb2415e8272989b 0x7e40fa82f098d7) (w 0x365e6cb83a69ba7 0x3b26eac6ed05e9 0x31ac1f04dd782ba 0x21fc39b87869bb3)) (q (w 0x39c074801a9bb7 0x24540c788a89bbb 0x374a6efc9471466 0x2c26f0c8e306de) (w 0x5443c4de3857e 0x37726f2ca7b0032 0x195c2ed4ddd81ae 0x34ae69582f28bb7))) (q (q (w 0x1a6a6f3cab30ee9 0x35346e64de98556 0x37b642085c29bd7 0x2bc62e18af10ee5) (w 0x5ba6f7c7390ee5 0x1a3c3c34df18102 0x19b42ba86dc9be7 0x2fac61b8d049beb)) (q (w 0x2c261bc2db171e 0x1e1a6fbc2bf012a 0x36ea6fcc68f0782 0xeec6394dbb99ae) (w 0x39c5f282f298e7 0x36ec6e787689bf7 0x36ee3d3874319ae 0x373e67e86f305ed)))) (q (q (q (w 0x4526fec4f705ed 0x376a61bcc3701ae 0x2f7c6d7868f0b06 0x376e1f0834b06da) (w 0xbc26eccbaf1bb1 0x1b9c3b48d2b1b12 0x11ec20a4d898dc2 0x125624a85c49bff)) (q (w 0x17ea01fc03f083d 0x1254700c48d0912 0x24403e885c892b 0x2172701c0b3016a) (w 0x2c2033c05b00ce 0xc1a702c0b30046 0x156c4774e078456 0x81613d82049c13))) (q (q (w 0x1cca13dc62d1a39 0x20fc3688d1d96c6 0x1832705c5c310fe 0x1c643b8860b0f62) (w 0x38361a887548f63 0x21fa707c0bd0291 0x210443a4e118b1a 0x3856202821c9c27)) (q (w 0x2c405980230115 0x129402380a08047 0x386624e84389c2f 0x30fe3dc8c3f074d) (w 0x1d9a70dc7231809 0x199c3b34e1d8f7e 0xeb43918d209c3f 0x33946358d249a43))))))) (q (q (q (q (q (q (w 0x32ba710cc7106ca 0x1a1c66c4caf8e4e 0x10c64c4e238e3e 0x389633486c89933) (w 0x13fc36d82fd0bfd 0xbf6550884f09fa 0x389e4bd863f1315 0x1402714c6d90a01)) (q (w 0x25ea577c5c315de 0xd6c7054e2b8c7e 0x262a716c6fb0ab6 0x1a9c6b24e2f8f82) (w 0x30143478ce507c2 0x164439c8c128d4f 0x1ce43eb888a9c63 0x1f5e2ad835b1536))) (q (q (w 0x3482719c6d910fd 0x1eb46024e358f5a 0x38863e08e209c6f 0x365c6b286671bb1) (w 0x26444c7898b06e2 0x32c41d383e29c73 0x36266c48d309c77 0x38f643f86d915dd)) (q (w 0x2cd270ac4071c29 0x328c2f84e3f8f6e 0x1e7c71c89749c83 0x26243c887a50f32) (w 0x2fac10e4e399256 0x1c9c1204e4385ea 0x14a44be4e45854a 0x392626f84f89c8f)))) (q (q (q (w 0x392e39986cd0eed 0x16343998e130b7d 0x8542f74e4d8e12 0x18a439a4e4f8cd6) (w 0x8fc3064e518e36 0x2a84280423f8c16 0x395631a87349ca7 0xa6c0554e578f5e)) (q (w 0x1c3c54d4e59812a 0x391e723897a9cb7 0x263472ecbb512f9 0x397e72388bd0666) (w 0x384265ec2ab1979 0x1c4c57786cf0db2 0x434085897f120e 0x2ed44c64e1181de))) (q (q (w 0x3a406b8828976b 0x398e11e8c329cc3 0xb6c38e8cdf19fd 0x399e3dd8e549ccb) (w 0x25e441d86d91ca5 0x14da4bcc70f0b8a 0x18fc0c38507186e 0x262c72b8cab1ada)) (q (w 0x2a5c4c68e651a02 0x391c49589891c72 0x1c8c1d687910b7a 0x45402080ae986f) (w 0x61c28381e51c2e 0x38e671587349c2f 0x25c4196898d0e46 0x394e4c58e47117a))))) (q (q (q (q (w 0x397c4ba8c370f22 0x39a605781e4986f 0xdd41bb89990116 0x11542a184d115ca) (w 0x30d42db80470082 0x13460c38507022a 0xa8414182c705ad 0x24ac4c48e3707c2)) (q (w 0x39ae6cb86a685af 0x263438c8e270e69 0x1e4461b89730642 0x25ca61bce47117a) (w 0xcb419089711b62 0x2ed4713ce47117a 0x25d42ad897d11ca 0x1341204bb59cbe))) (q (q (w 0x2634713897c9cdb 0x39be72f89751cba 0x37664c4892b1bb1 0xc844c687191c71) (w 0x25d46ec83ad12e6 0x391c45e85dd1cbe 0x1edc4c54dd99316 0x185c399898c9c73)) (q (w 0x1a3c6ed8bc70e32 0xec4368898b057a 0xd2c5ef836d0eae 0x1d4449589891bb2) (w 0x20f455186fd0bba 0x170c71c883f16c6 0x22f473788e50362 0x25d461b8bb51c8e)))) (q (q (q (w 0x394c4b94bb59cbe 0x38e45da89710626 0x397c4ba8e47117a 0x1c6472b898a976b) (w 0x23926eccbb51306 0x376e2ad897d1c4e 0x20a411c8e111309 0x32ec0d8834b17be)) (q (w 0x389c73088e51696 0x25cc16d892b1312 0x22f419689710642 0x25d46ed804d1c8e) (w 0xb6c63f897d1cbe 0xc844b8897319aa 0x260c6ec898d065a 0x25d472388bd176a))) (q (q (w 0x2b925dacc371cbe 0x134261bc3770af2 0x25cc1828cbf05c6 0x1a9c18982a70d32) (w 0x25c41f38e371a66 0x33941b88999074e 0x22f4495898906ea 0x1eb438c87351c8e)) (q (w 0x262c6b386a689a3 0x262438c84d11b9a 0x263c3d685bd1256 0x134672f8975176a) (w 0x2dc0ae85430285 0x1a9c16b81870692 0x34844398d651a66 0xeb43918cd505b6)))))) (q (q (q (q (q (w 0x25c44b9837115da 0x13444c6832d0642 0x2ed44c787ad0e86 0x391c45e892b1312) (w 0x20a216bce5f12ea 0xc2418380b7009a 0x26665ce85c289a3 0x1dbc3b485510e6e)) (q (w 0x241c13981a70512 0xe341d583a90746 0x262a5dac92b1312 0x13443708d891926) (w 0x26443cc8705176a 0x25d46b8887305ae 0x25cc16d8d2b1cbe 0x22f419689710642))) (q (q (w 0x397c4ba8e2f1c8e 0x223c0d38dec89a3 0xe341d58a9b120e 0x2274169898a976b) (w 0x170c0cc81bb07be 0x376c5da888f1082 0xc844b984d1131e 0xb5c4c887050f32)) (q (w 0x391c45e8e5f12ea 0x227416987ca9a43 0x6640dd83e307be 0x263c6ed8bb50b7a) (w 0x1e64190897309a2 0xb5c4c8898d0e0a 0x391c45e8e5f12ea 0x198c30c86829acf)))) (q (q (q (w 0x2eba256c4af095a 0x5d40a744af8bba 0x11c45a580a7018a 0x227425684af0cc6) (w 0x24ac4c482d318d6 0xc844b9832d12e2 0x262c14c8e47117a 0x794266897a814f)) (q (w 0xacc05383df0d86 0x185c0b8814b1316 0x215c39983a106be 0x1fec402885b1006) (w 0x1fc43f487dd16c6 0xce4422883f04be 0x21fc2e1865b04fa 0xa6433e8d67154e))) (q (q (w 0x2ed46908a9b0ee6 0x263c39c86f71bb6 0x16f44c3892909a2 0x1c141968e5f12ea) (w 0x25cc16b89910f32 0x391c45e898d0642 0x376c0d8887e814f 0x263c47287390dee)) (q (w 0x29c1a5837106de 0x2634196879912e2 0x397c4ba8e47117a 0x29e72e82d71322) (w 0x53e38d86230e69 0x17ea0bac51112f9 0x399a159c4ff1062 0x2ba16bc667157e))))) (q (q (q (q (w 0xd7e154821d190e 0x26343d78e2b1a01 0x22f45ff89750666 0x32f45d944719c8e) (w 0x12b65ab878b0f12 0x2e12238c4711315 0xccc4c6847102ea 0x29c72388bd12ea)) (q (w 0x164469f890682eb 0x262a238c991170a 0x25c44b984711ada 0x39744c6832d0642) (w 0x24ac053858302ea 0x25ea053ce47117a 0x29c4c0897d0a42 0x5d61d18b4c814f))) (q (q (w 0x2f4a257c29b0481 0x15b43b7417582ea 0x1f7626486c889a3 0x349a3fdc8510ee9) (w 0xde45ed480383c2 0x21460718cba9063 0x6360c3818d02cd 0x1614495c4d915dd)) (q (w 0x369463d49758aa6 0xe740bb4abf87c2 0x2a742c888910fd6 0xbcc16f8d8482ef) (w 0x27c25c2c4f905f2 0x2cca5dac9ed0a4e 0x1a3c3c54c7b8f7a 0x349e15681969a43)))) (q (q (q (w 0x359e4f8852913d9 0x37662c681a115dd 0x26d46b383211189 0x17524dacbb51412) (w 0x108c3054bb5899e 0x37b610782f89bb7 0x384638f86870f09 0x1a34713c5a30f15)) (q (w 0x213642685e29c57 0x1dba717c2890435 0xddc3b54e3986ee 0x213642687329c8f) (w 0x394e34685b30f15 0x19cc3a183750ed1 0x397e20285f49cbb 0x4b2730c7431bf1))) (q (q (w 0x1e220e4c1c900de 0xe421a3c3470686 0x17ba1c8c7390f2e 0x104c2f847978cce) (w 0x19d633a821a9cdf 0x37a63c28de90f11 0x1b1a738c4050bd9 0x162c1c84e7385a2)) (q (w 0x39d602f825a8723 0x170a73bc3a507bd 0x5a273cc5510332 0xb3c3644e7b86de) (w 0x36de3338db69cfb 0x19e273fc29d0d89 0x17642f84e81851e 0x3a1616683e89d07))))))))) (q (q (q (q (q (q (q (q (w 0x3a1e2ce87490a9d 0x3a2624c849b0f15 0x3a2e3a1837d1925 0x1b02746c4b50d8d) (w 0x1ea47304e8f8936 0x36e63d48db89cc3 0x170a748c6910d81 0x3a243624e938b1a)) (q (w 0x3a5e11a82589d2b 0x33a274ccd671189 0x38bc2f64ce9819e 0x962717c6ef0be2) (w 0x1ea43b34e9b8466 0x1cd274ec7430cce 0xeb41824e9f8f76 0x27fc11989769d43))) (q (q (w 0x3a8e4da86190c3e 0x3a962b687ab0db9 0xbd2753c2330615 0x3844394ea981c2) (w 0x3ab63148e9e9d57 0x364a281c50313e9 0xefc1874d938b46 0xccc4624eaf8e46)) (q (w 0x83c5c74eb19ace 0x3ad619a89769d67 0x17c275bc32d132d 0x18c12c44f589ea) (w 0x3acc10783eb0462 0x26d431e832d132e 0x27b475a8d67118a 0x3ad64f88d67118a)))) (q (q (q (w 0x1be41f983ed1099 0xfac1d48c1887db 0x2d4c3938063060e 0x3a8c4ff89ed12ee) (w 0x280449e86190c3e 0x140a1f9c9b505b6 0x8dc18280ef0226 0xbd45ef83eb0752)) (q (w 0x21ac0fe8aa117a6 0x28141f9873307da 0x280449e83ef05b6 0x27f437c89b507e2) (w 0x274475a8eb713e2 0xfae6b388c51d62 0x1e1c28386ed166d 0x1c0c3db86870f16))) (q (q (w 0x1c1c4ff870913ea 0x1c1450789b5075a 0x9621f5ca0507d6 0x27421f6c63300da) (w 0x359c46283eb0666 0x3c00c88ec87d7 0x34f21f8ca33002a 0x2ecc5f283f38772)) (q (w 0x140e16582bf04e6 0x213606780dd11d9 0x23162b9808102cd 0x24f610782dd05e1) (w 0x96a4bbc2b51621 0xc1a4e8c22f0572 0x13dc20b49fd8e4e 0x1c9c5d144f78062))))) (q (q (q (q (w 0x1a1c38f861293ff 0x2816019821a9403 0x17ec2ff82970451 0xa5e2ec8aac8453) (w 0x2c4616d80e705e9 0x2cde0df81ad112d 0x36b25c4c1bd1711 0x231a5d1c2731736)) (q (w 0x235c00780150032 0x138406b87d49a7b 0x359e5ab8e1a8fab 0x1d9c146833b04e5) (w 0x3c6f24dad8ed6 0x1e942e14de594f6 0x11c082809c9c37 0x2df204fc09f060a))) (q (q (w 0x14d25bec73906b6 0xa5a751c12d00e2 0xddc3b442978c4e 0x129c34d4eb18dd2) (w 0x149c4a2469b855a 0x24a475989509d6b 0x1b0a75bc61d0c32 0x250275cc41508e6)) (q (w 0xd5c43f4ebb8a4e 0x3ad44a04ebd8ab6 0x3afe06e8cba9d6b 0x2512760c0d71289) (w 0xea47034ec381c2 0x3b1e31b89609d8b 0x3b2627c855110dd 0x3b2e07082f30696)))) (q (q (q (w 0x107a763cec71281 0x17fc33f87f309b2 0x18ac40589550bfa 0x19741ff8961101a) (w 0x213c4a88d5d0bc6 0x21ac76388490dbe 0xc0f881ef10da 0x24e40f981ed000a)) (q (w 0x1c1437b861712b2 0x1bdc30b87330e72 0x3ad44b287930e0a 0x160748d0a8007) (w 0x25020f8c113164d 0x2d5c18340038006 0x7ac17a8beb0496 0x92e39182db12b6))) (q (q (w 0x31fc20fc3331269 0x35c45c88210462 0x259416d824b01c2 0x1976001896d1d6a) (w 0x38436fc3351171 0x337a405ceb512ca 0x202c5f58ccf16ae 0x1c8c16d895b03d6)) (q (w 0x2fac763821c9017 0x202c41080d705ea 0x24a4001896d05b6 0x24d232ec9450cba) (w 0x14a436f480b8662 0x92c4948eb512ca 0x25b44a2865d01d2 0x2502001c9410006)))))) (q (q (q (q (q (w 0x202a125c9610c86 0x3ad44b289451d56 0x92c494800312d2 0x92c49483351172) (w 0x3432001ceb512ca 0x3fc410424b81ba 0x162c2e2465d820e 0x664255894d0f32)) (q (w 0x1d4096844d0a5e 0x17fc1fe89410832 0x212442788410bc6 0x7bc436886b10ea) (w 0x1c0c00181f303da 0x1ca44a4872312da 0x1be439389551d6e 0x25947618eb312a2))) (q (q (w 0x21cc4b441ed9d6a 0x1ccc3cd8793126a 0x3adc4a886f903da 0x3ad44b28ec31d66) (w 0x2554391896d0e06 0x37468541ed8e4e 0xb6c0f6865d8cba 0x1b7e002894483db)) (q (w 0x251232ec2db0cb9 0x2e82405c2db1d52 0x81c66782730746 0x33044ad81eb1016) (w 0x202e0f6865d152e 0x202c06780dd1041 0x7b432e830b0462 0x1b7c41041ed85b6)))) (q (q (q (w 0xc2c1188ec10cbb 0x9412c46df85b6 0x5d420f480b841a 0x10412c825b05de) (w 0x256c180880b1042 0x22e40018eb512ca 0x19720bac0b703da 0x2dc0ba8307009a)) (q (w 0x25820bac2db0dbe 0x96c1998935059e 0xc0c40588210082 0x22e40ba8003016e) (w 0x197675a896503da 0x25342c581bb0b89 0x12ac26684c91132 0x19f44b082cf0d86))) (q (q (w 0x35742fe865b1282 0x21d4424884f1082 0x7bc399886d10d6 0x254430c86f903e6) (w 0x25841678abe83df 0x81c10781ef0f22 0x25944ad81eb05de 0x7b445c80031d6a)) (q (w 0x2524391896d0e06 0x5d439389550e52 0x7ce1d48b5482eb 0x7ac0ba82f117be) (w 0x5d632e82db12b6 0x107a32ec29d04a9 0x22e475a896502ea 0xccc45c417583da))))) (q (q (q (q (w 0x107e75a896503da 0x1b7e11880bd0229 0xa74410820d04a9 0x8ac6608307021a) (w 0xb6c39481f10006 0x256c0f58c18901b 0x107c49a817505b6 0x25b43c981ee83d7)) (q (w 0x31fc4a4870312aa 0x8ac406830713fa 0x21cc4b481eb0752 0x5d4759841f126a) (w 0x259416d81ed1172 0x24a2001c0031d6a 0x3ad44b28003066a 0x250429489448007))) (q (q (w 0xc0f5c8b902eb 0x7b611c8c588007 0x1da20f7cb010a01 0xf8a20fc5710cee) (w 0x1c7c602480d8396 0x81c12a48218d0e 0x24a600484149133 0x190449ac7af0e69)) (q (w 0x250623d84129273 0x252639c858b0ee5 0x1e224a6c7b30e69 0x8bc6de49518e3e) (w 0x25660e58e7692ab 0x24c24adc3611279 0x3ad44b280030642 0x2f7c1d38c5c8007)))) (q (q (q (w 0x7aa498ce3b1962 0xeb45b840038006 0x183424f843283d7 0x41c02f812c92c3) (w 0x25b620284f892d3 0x259255fc9611559 0x24b44a28ebb065a 0xe0ba88b90006)) (q (w 0x3a320bac1a71d25 0x82412e48b98d1a 0x251634387b0925b 0x259609680750a69) (w 0x3392580c6eb09f1 0xadc6154b278d1e 0x7b639381ec96e3 0x251260cc2830ced))) (q (q (w 0xddc2bd49458c52 0x30ae2418e808af7 0x397227bc47909ed 0x1ea44104c598f5a) (w 0x2136070884c9043 0x15ea4a6c7191299 0x1c6c11f457b8f82 0x9ee38f827a847f)) (q (w 0xb5a62ec72718e5 0x1ca40f842d78f76 0x31ce3d48e8a83e3 0x23124e8c62d13a1) (w 0x18b44aa48c583b2 0x31b63a18c6c92ab 0x37aa685c7951c61 0x1bfc5be4d5d8e86))))))) (q (q (q (q (q (q (w 0x25263ca894896fb 0x309a59fc7ad167d 0x1c8c6d54c278012 0x119623384649b57) (w 0x365a498c7b71261 0x1f0c4014d978f6e 0x36f63cf8e2c9007 0x1f5a17ec71505f9)) (q (w 0x70c70147158f2a 0x12b639184ac8faf 0x1f420f7c70f03dd 0x1bdc70547d18e3e) (w 0x25e62c589789bd7 0x1a9a701c7b71cd5 0x172c70b46a78f5a 0x16e422d85ba9c17))) (q (q (w 0x183c37186128b73 0x183e19880a68b77 0x34ea309c7191cad 0x1e9c6ae461b8c36) (w 0x2df63ca8b7c9a77 0x309a4a4c70f1291 0x1bfc38a4c2780c6 0x35763908db88e2b)) (q (w 0x25e26dcc79f1bd5 0x1c741e249798f3a 0x37ae0928e0a878b 0x297e30e861f14bd) (w 0x382e4c680631415 0x5ae23c847d02d5 0x375a23ec2071ae1 0x37126ebc0090022)))) (q (q (q (w 0x31bc5a14dc58032 0x2d0e2bc80e706fa 0xffa70bcc8f12f5 0x2ed21ffc81d101e) (w 0xb2c364480f8f6a 0x190474f4bb58cde 0x216640d88589c5b 0x2752718c47b0edd)) (q (w 0x19046804e3b8a4e 0x35ae3918d6a9caf 0x9c4fb805f07f1 0x29ca72ec1f50de6) (w 0x2342735c7090e26 0xc7c19a89c11d56 0x1d0c3d689509cef 0x3a0639186f492a3))) (q (q (w 0xdec3b74e8b8e86 0x3c42804e8d8cde 0x17c118825881e3 0x3ade5a98a269d6b) (w 0x171a75dc61f1321 0x28ea760c7331c26 0x142a761ca270a52 0x285a763c72109c6)) (q (w 0x12040444ecd8a52 0x370a044c4f1006a 0x244c37e8ecf8ab6 0x28944778a271432) (w 0xa9c769c7871da3 0x3b5450f8bde9dab 0x94c04484f90822 0x72c1e783d907ba))))) (q (q (q (q (w 0x1ac006819903ba 0xdb41a586ed0dce 0x83417c836f06e2 0x14379852901c2) (w 0x3b5e1678a7a9dab 0x3b6e1f38ed992ee 0x21bc43f858b1491 0x23bc37e855b0e72)) (q (w 0x6d443788b29dbb 0x28644778edd0ab6 0x90c6fb8a27144a 0x1e443e5862d0d76) (w 0x16ac6f246bb8c2e 0x1e3c3db8edd8b66 0xf6c129825d0d76 0x834004800d1db6))) (q (q (w 0x332c1b783710696 0x3b7e2ad886e8d77 0x23f453f8a870c2e 0xf341d2825d1506) (w 0x94a770c34b0766 0x19545ef8977054e 0xd420686ba9dc7 0xb7477186ed0dce)) (q (w 0x1416d8ccb1dc2 0xbe41b6837106de 0x652206c00d041a 0x150c2a38bdf054a) (w 0x13e4240858108c2 0xf6c129840d005a 0x3b8416e86f31db6 0xdbc00282db1996)))) (q (q (q (w 0x83417c836d06e2 0x18e461543db801a 0x10443ff85f3006a 0x3b541ed812c806b) (w 0x144c29580351d9a 0xbe465183710a52 0xd6070806b041a 0xfd41edc58109f1)) (q (w 0x191a206c45308be 0x18541298259059e 0x3b8c206804d009e 0x1b9c0fc86f305be) (w 0xd841b882f51946 0x105427c46bb86de 0x1d3c22a85451857 0xd841b886591262))) (q (q (w 0x1cac50f89309997 0x1cae3168ccb0dea 0x332e2c8858d1499 0x332c48b858b124d) (w 0x2a2c6408a269997 0x3b866658ed59512 0x1c7c3e583e7071a 0x1a543e583e69dcb)) (q (w 0x1bd430a8aa50556 0x93c39586471dca 0xbb40fa83710c2e 0x1cae50f8976849f) (w 0x3b82552c1f506c2 0x1804157838d074e 0x195c2ed8bdf13a2 0x2a9473a8617049e)))))) (q (q (q (q (q (w 0x41c0268047009e 0xdc41b685130206 0x49c35d81f5024a 0x38401a85290a56) (w 0x24c40d08ed0849f 0xd2c50f88ef1226 0x36e2300c36f06e2 0x7d43004aa58ab6)) (q (w 0x93c20680fd1442 0x7d4092836f06e2 0x14a429581270d76 0x2882127c0e1006a) (w 0x13841fc81030c02 0x38435d81f5049e 0x4942958529006a 0x1cac129424f824e))) (q (q (w 0x7e4379840d009a 0x93c674820f05ea 0x14a401a80e1024e 0x93e1b7836106e2) (w 0x311c47e8aa514fd 0x332c116861717be 0xf743c3825304ba 0x6640e583cf07b2)) (q (w 0x103402f812d1dc6 0x1b9c37681f90de6 0x384674820f05ea 0xd2c2958513006a) (w 0x93c1b7836106e2 0x194c26986c48c03 0x191c5ef845708ba 0x94c12e8235045a)))) (q (q (q (w 0x3b8c0ee83d907ba 0xb7c206805f025a 0x38417a81f90de6 0xdc42958529006a) (w 0x287a35dc36f06c2 0xd2c769472b8a52 0x10c247ec36f06e2 0xab40298603093e)) (q (w 0xfe41168e7511fa 0x14a301c6e50dd6 0x23f615686910862 0x16dc22a85431855) (w 0x2a943c58ed0954b 0x191c47e82af0136 0x8b41b783710696 0x26c4e88a208137))) (q (q (w 0x180c206822d1cea 0xdc429585130a52 0x1cac4bb8bdf06de 0x1aec0fa8361006a) (w 0xf3c0e581990c02 0x384127812d07ba 0x11542a38c2a8137 0x180e27087d5028a)) (q (w 0x38409681cb0136 0xdbc1b08529006a 0x103204dc601049e 0x39760fa80e11cba) (w 0x26f21edc41507b5 0x349a768c7090e16 0x28843db86c30b6a 0xf9c23f84751a4f))))) (q (q (q (q (w 0x11cc6934ed388a2 0x114476984f908f6 0x4f41d283e707b6 0x397427087d50c06) (w 0x26c095825100be 0x7d43958bdf12ee 0xdbc12786010d76 0x3841b6837106c2)) (q (w 0x26e2898529006a 0xb7c2948e75106d 0x4f615a80e105e6 0xb7c294822d106d) (w 0x1e3a127c0e105e6 0x160c66586018d2a 0x246c07d8aee8c07 0x1b3c37c89c1147e))) (q (q (w 0x170c41f8b630e66 0x29224bbca890d77 0x349e76889cb0e2e 0x25dc66583a70c05) (w 0x306a301c26d1a4e 0x4b41ef811b0556 0x2a9430087ca8237 0x105423d84510eda)) (q (w 0xf5c301855109f2 0x191c4ac811b0332 0x93c09e861704a2 0x14a401a826d056a) (w 0x374c6f6852b0a26 0x1bc437686e71696 0x81c17982df0de6 0x1e44070809b05f2)))) (q (q (q (w 0x46c50f82728237 0xbcc16e8dd30a52 0x38404d82f9040e 0x2ccc2b28dd08237) (w 0x18541fb842d1daa 0x332c12d86170c8e 0xe3415583a70256 0xad41f083e912b2)) (q (w 0x144c294826d1786 0x1b9c6e98ded0a56 0xbcc16f86f10dda 0x4f607082f9040e) (w 0x46c09e8a7b04e5 0xbcc16e8dd3006a 0x38404d82f9040e 0x3b0c6408a248237))) (q (q (w 0x2e9209ec3df071a 0x26e448986c30956 0x3b0c5128c810c2e 0x19ec27c855115a6) (w 0x1bcc6f68529082a 0x2d2c17c820705e6 0x1edc66587c101c2 0xb3c1ef838d0a26)) (q (w 0x185c09e8ad2849f 0xaac12784531cea 0x374c29483df1706 0xb3c07082f305be) (w 0x144c3db8ccb0f82 0x1aec7048a24827b 0x8b473a861715a6 0x4f40cc81d5081a)))))))) (q (q (q (q (q (q (q (w 0x1e443e087b71996 0x1bcc6f68529006a 0x14ac5a58d2705be 0xbcc16e82730a26) (w 0x46c167872b12b2 0x374c07082f9040e 0x116c1ed413d8136 0x1034029843108a2)) (q (w 0x1aec3cc8a26849f 0x2ccc2a88ad31996 0x96c4e88617049e 0x49409583a70552) (w 0xf845e1819903aa 0x9cc4ac813d162a 0x349c08d82cf0e56 0x1bcc16f82dd040e))) (q (q (w 0x374c5a582f90dda 0x38404d8ded05e6 0x14ac2898529006a 0x16641ce8b74806b) (w 0xd4766409b81f6 0x8ac0928304806b 0x1e7c545411b8752 0x225c0da88e0827b)) (q (w 0x6840d58894849f 0x1e9c5c6424f849e 0x130c2b985d487b7 0x10b61198c7e881b) (w 0x180e39f85930ee5 0x191e07a859903dd 0x165607a85950a01 0x3a40bc8170841)))) (q (q (q (w 0x13e24bbc4c50976 0x119c2e14aa58dde 0xc62a44678b8a 0x11b6001846c9707) (w 0x1fda003c003000d 0xc3fc47f78006 0x1fd600187f48ff3 0x97a3f8c0030fe1)) (q (w 0xc590425f8006 0xe00188109643 0x1b22408c5430b6d 0xac42584ba58956) (w 0xac64098b21104e 0x17c413c23104b5 0xc941938ada9837 0x23642958a3498ab))) (q (q (w 0x39763dd8e569ba3 0x270a73ac6431445 0x29a766c9c10c32 0x1c7474f43238646) (w 0x2a22769c8c111ba 0x2aac1854ed58c5a 0x8cc313860c9dc3 0x1a7c3614ee38bb2)) (q (w 0xc2c11582729dcb 0x3b9e37086ed0e8e 0x3ba6144827f0d85 0x24ea1edc71907b5) (w 0x295400c800f002a 0x19b425f86be9dd7 0x3bbe003844e9ddb 0x313a626c1b71899))))) (q (q (q (q (w 0x2cbc45e4c4f9896 0x150c2518d3c9de3 0x2bb423f8daf1c6e 0x22ec6cb83711aca) (w 0x9146c48da111ae 0x22ec46b8d971de2 0x1eb464983710f5a 0x3472778c3710e86)) (q (w 0x3bc446c4d1d8d9e 0x3bce0d088b69de3 0x6060b6818102dd 0x15fa23cc4791c61) (w 0x38c63b4876f0e8a 0x231a593cb271c6d 0x18cc5b5825b00da 0x96c01382549deb))) (q (q (w 0x3be637687669def 0x29da677ccef014d 0x5ba77dc7050e0e 0x2f5a77ec28f051a) (w 0x3bfe2dd8bd783ee 0x222210bc2170be9 0x8ac5d44f018e1e 0x1e3a5d4c3051a0a)) (q (w 0x1c9c7534f0396ae 0x3c1607484f89d4f 0x3c1e37486f10691 0x3c265198527143d) (w 0x3c2e53d82cf1311 0x132435f4f0d8c3e 0x3b8a787c6530caa 0x18947384f118e4e)))) (q (q (q (w 0x396a738c6570ca6 0xeb41d58a871996 0x271a789c4fb071a 0x21ac5598f13062a) (w 0x3c4e37d87090e66 0x3c4c6d1850f143d 0x3bac5198f0914fe 0x3c56230845708ba)) (q (w 0x3c5e32986590ed1 0x115c775879f1e29 0x3c2453f846108ba 0xf541e68f171506) (w 0x3c6602284329e2b 0x29ec50f862b1e1d 0x287a787c3d51e2a 0x3c3c7868a631ce2))) (q (q (w 0x39c67848a7f1466 0x346a786c62b14f5 0x3845a54d1b8e4e 0x29fc19a8c9711ae) (w 0x39c44d482cf1312 0x39c653d8f09079a 0x108640e88150841 0x34aa738ce711465)) (q (w 0x1cac5194f0f8dce 0xd464b89888e57 0x32cc5a58a330a4a 0x1e5454d4c97879a) (w 0x325e60a8c969967 0x3c4a78ac32b1311 0x2a0c5228eeb0f3e 0x115c78b85130a4a)))))) (q (q (q (q (q (w 0x2f12789c46108ba 0x117422b865505a6 0x3c4c5194bc58ca6 0x26a41e683d51e27) (w 0x2f1453d4f17992e 0x2f161ea85330a62 0x29fc78b861d1e15 0x2f167388a6f178a)) (q (w 0x29fa738c6171e25 0xf341ea8e7118c6 0xf365e28c971352 0x26225e2c3351a79) (w 0xf3469e8c63866a 0x3b5c22b845d08c2 0x325e19089c6879b 0xf34738cf0914fd))) (q (q (w 0x3c2e1208306879b 0x3c4e1838e6d0611 0x1c7473282db1e15 0xc7460a88d69e17) (w 0x9b478589c71312 0xc1a1e6c5f7079a 0x305616d8a971cda 0x117422b872b1789)) (q (w 0xf3453f898908c2 0xf3478a89a8879b 0x29521e6ced71ce2 0x287c317823f0a5a) (w 0xf3453786570caa 0x39b638f8786978b 0x1c9c306823318c5 0x195432b8bc514fe)))) (q (q (q (w 0x29fc64b83cd14de 0x11742308d3d178a 0x1c40b445788ae 0x1ce43c9875288bb) (w 0x29bc7868a1e88c3 0x2fe21e6c457079a 0x17b222bc30f0832 0x38da40bc5ef140a)) (q (w 0x1cac1e64a058e3e 0x2f1661780a6879b 0x17ba64bc56f0ba9 0x9c41368a63160a) (w 0x346a136c6570ca6 0xc12138c6570caa 0xccc46b4657820a 0x2c1664284f894c7))) (q (q (w 0x1782642c2db060d 0x2c8213cc27904fa 0x1b9c1784d1b8532 0x287c2948a629c6f) (w 0x39c451983cd13c6 0x39c639c8754879b 0x16fa76bc5531705 0x1c8c5fb4f0b8b16)) (q (w 0x29fa32cc6550cb2 0x271c5fbcf090642 0x318a32cc7b70cb2 0x19543608f0d8c86) (w 0x3c2453f83cd0ca6 0x86a78aca7b143e 0x3c5446b4f17805e 0x28cc2878a449e2b))))) (q (q (q (q (w 0x22bc0dd85c50b16 0x318a457c4ab099a 0x9c67848a7f04e2 0x1c143998e13115d) (w 0x22be7848a7f0dee 0x187430c826d1311 0x1b0c7848a7f115e 0x9b63298655079a)) (q (w 0x29bc136832d1351 0x287c7848a7f04e2 0x19645438bf7138e 0x2a0c3e48a550f22) (w 0x9b653d89e30f82 0x8162f182050bbd 0x9c62c7867f0ee5 0x3c541368f0d143d))) (q (q (w 0x29ec46b8f0914fe 0xb8c0858be284db 0x298c13643cd89c2 0x1d52136cf0914fe) (w 0x10ca2efc73d069a 0x156c5fa4653809e 0xe4c1c787f68cab 0x19661d583e68727)) (q (w 0x10ee221843b0be9 0x17f2136c72b04d9 0x104a14ac2950532 0x1ac12944138052) (w 0x1cae1718bbc8887 0x65c02482a50481 0x169c0e38eaf077e 0x128404884388e7b)))) (q (q (q (w 0x203a3fbc44d0166 0x1ed43c548af8b4e 0x197c3aa48d7877e 0x26263c98dee8eab) (w 0x21cc6b8802f01d9 0x25461d989509353 0xc2c393872314ed 0x366c1b98cf6938f)) (q (w 0x287e67c891893c7 0x28ce4dc8cf91225 0x26fa488c0d91221 0x1f0c1f44a1f943e) (w 0x3bc446f4a4586e2 0x330a52ac8bf11ba 0x8f43084a6384da 0xea40fb827294df))) (q (q (w 0x9b4184830b0746 0x35e432d85e494f7 0x374c64d45e58ede 0x23044df81df0f86) (w 0x291253fc87306e2 0x1d046ad4a8383be 0x2ef63458614950f 0x2f8e45f88731181)) (q (w 0x1d063a083390eed 0x26ca5fac723061d 0x24da5fbc8e906ee 0x1c8c6028d67075a) (w 0x24dc5ab4c6384da 0x2fd4661c26d075a 0x199c31b85f49ab7 0x26c443989ce9af3))))))) (q (q (q (q (q (q (w 0x1241204d9b9526 0x1bb4347868717ea 0x65c39187890f16 0x2482709c105077e) (w 0x1f044ed4ef19ad6 0xeb46aa4f098f7e 0x7dc1834d558e46 0x35ac4864f0d83f2)) (q (w 0xeb43c44f159366 0x41c49d4f1b8e46 0x39160248e449e3b 0x3c6a50fca1f119d) (w 0x26c44c989950e86 0x3c8637485ec9e3f 0x26c44ca87ad1e3d 0x3c8e31085ec9e3f))) (q (q (w 0x9b40ef8c3f07c5 0x3c8e2ec8f22987f 0x268c4d28abb1356 0xe9e13683a69e4b) (w 0x274a139c26d04e5 0x9b41d249d384da 0x2cfe1368b3e874b 0x257a586c26d1619)) (q (w 0x9b45dd495f84da 0x2f1e1368bc69777 0x2f925cdc26d1735 0x9b45ef4be584da) (w 0x312e1368c4a97bf 0x31824dbc26d136d 0x9b44384c6184da 0x32ae1368caa90e3)))) (q (q (q (w 0x2d5a5a6c26d1699 0x9b46384b5784da 0x33961368ce498e3 0x33ea5c8c26d1721) (w 0x9b45d04cfb84da 0x335e1368cd69743 0x3092667c26d199d 0x9b46824c2584da)) (q (w 0x34561368d149a0b 0x34b2007c26d001d 0x9b46914d2d84da 0x2d1e1368b469a47) (w 0x52163c26d058d 0x9b400c401584da 0x2e7e1368b9e8033 0x36aa425c26d1095))) (q (q (w 0x9b46ae4dab84da 0x33661368cd89abb 0x12da6dfc26d1b7d 0x9b46d744b784da) (w 0x371e1368dc69b5f 0x380a6fdc26d1bf5 0x9b43534e0384da 0x63e136818e8d4f)) (q (w 0x36ea635c26d18d5 0x9b44984dbb84da 0x365e1368d969263 0x3882711c26d1c45) (w 0x9b471a4e2184da 0x2eb61368bac9c6b 0x200a256c26d0959 0x9b46d6480384da))))) (q (q (q (q (w 0x359e1368d669b5b 0x2e8a281c26d0a05 0x9b44bb4ba384da 0x2566136895892ef) (w 0x313a6e2c26d1b89 0x9b47814c4f84da 0x3bfe1368efe9e07 0x2c9a5ebc26d17ad)) (q (w 0x9b45d44b2784da 0x9b61368ee69753 0x26544d889511349 0x3fc78e49519212) (w 0x233c0e888b69dcf 0x1f246554ae995d2 0x268450f8a5c9e4f 0x3ca6007893e943f))) (q (q (w 0xc141848e45032d 0x391616d81050756 0x240a795c10f0609 0x3cb647488e119f2) (w 0x357a797cc7f1101 0x374c69647f18fe2 0x3c7c4d74d5f86e2 0x3c00c88809e3f)) (q (w 0x3cce00c88669e63 0x3cd64f281c511fd 0x1962216c2db0859 0x1edc52b4f37859e) (w 0x18b45004f398f72 0x83c31c8e409403 0x3cee1158bde9c83 0x3ca600c80151e51)))) (q (q (q (w 0xf8c1f482c1074d 0x82c33585ee9e7b 0x7d417a4f3f8c72 0x18e412a4f4183f2) (w 0x82c33585f49e87 0x7dc7974f458c72 0x5c0fc800d0026 0xe9476c83de9e5f)) (q (w 0x2cfc16e8ed89e8f 0xdc46e982f905e6 0x3d261b28ed8967f 0x24240e58b351e7a) (w 0x2cba7a5c7ad125e 0x644144f4d9b2e 0xe9c76d4f4f801e 0x1eb479e837506ca))) (q (q (w 0x374c3d68f4c9e7b 0x1d1c20f4f4d86e2 0x30a476c8b4712b6 0xdc45228b15056a) (w 0xf8c1d18ed8883f 0x3b646924a4587d2 0x3496522836519ca 0x34827a8cdf919f5)) (q (w 0x3d565c88f538782 0x36847a886e705e6 0x84412c4f518e86 0x3d6666b8b4a9eaf) (w 0x3d6e37382dd0785 0x11fc33b8e6119f5 0x1dac3738f5b040e 0x37b417982f91606)))))) (q (q (q (q (q (w 0x1b7a6f6cf590e86 0xb841a4830702fa 0x5f63918ba904e6 0x2d201dc03b0451) (w 0xd443ae4229899a 0x39863138e828dbf 0x3a0e00780151e65 0x2252799c68f1721)) (q (w 0x199c2fa4f598372 0x1ea47a84f5d8c72 0x3d7e2eb85e29ea3 0x180638f83c10c01) (w 0x20aa3eec6430fb9 0x23027b0c017001a 0x3d961998f638636 0x2bae3d48f5515d5))) (q (q (w 0x3d56168864304b5 0x333a730c20f1cc1 0x253c103820d1dce 0x381e5ab8e069dcf) (w 0x3d9e0fb8c230615 0xef45ab8be51661 0x3da61188b689663 0x9ca59dc1071675)) (q (w 0x38d27b5c2b9058a 0x4cc1394f6d9e5e 0x2e6c0b7816900fe 0x3dc61078bd29edf) (w 0x3dce1dd83b504e5 0x230a32ccf490cb1 0xb040be4f4994aa 0x5f61d683e1056a)))) (q (q (q (w 0x34cc60284a30b6d 0x2ea65ab8ba89eeb 0x1da436482a11721 0x3bb633684bf1dda) (w 0x3dde2d585b31aa1 0x3c00c80150035 0x26847598a4e9ef3 0x7dc5b489329ef7)) (q (w 0x38c4634b6983f2 0x3da27bec8b501a6 0xb8c49f4f6985b6 0x3b9c1bd82f09eff) (w 0x3e064a782db199e 0x92c17a80b71e39 0x92e16d8ee71f02 0x3b9e26486430d8d))) (q (q (w 0x3a9a78ecce507c1 0xb143604f8185c6 0x3d3a7c1c62d0d0e 0x547984f4f802a) (w 0x3e161d182729e63 0x2ab27c3c2db1d4d 0x18cc7c4cea70de2 0x230c5f188dc9f17)) (q (w 0x3e3e11989fc9f1b 0x107a099c1331e8d 0x8ac139441f8f86 0x3d1e1d28ceb0692) (w 0x3e460fa8d7112d5 0xc14087810b10b9 0x2d2c5c8822b0776 0x3caa7c9c9371a1a))))) (q (q (q (q (w 0x19645224f2b8462 0xdc46378b328cb3 0x1540cc812098df 0x3e5e1a482729f2b) (w 0xc1442e822b0172 0x81c7b9826d1e56 0xb6c49b8bd31a56 0x3dcc5aa40b99f26)) (q (w 0x2e605c837b1722 0x9b63e181d10cb1 0x256c31e8ed904b9 0x40c0964659841e) (w 0xb041d24f9980be 0x203640683e91f37 0x3e127cec23116a5 0x18e41104f858752))) (q (q (w 0x33027cfc25304b6 0x43c49d4fa18e4e 0x42c4634fa38216 0x3e9e03588369f4b) (w 0x2d5232bcf730cad 0xa741294fa98776 0x3dec4df4fab9722 0xa5c6298ee29ef7)) (q (w 0x12e42ea4ee38e4e 0x1f245d64fad8f7e 0x3dcc5e482729f5f 0x3e263168f889793) (w 0x387c31c86671e41 0x7dc6758f609e43 0x3c844684f618026 0x9527d8c8dd11b2)))) (q (q (q (w 0x3e2a7d9cef70442 0x3e2e77b8b5196a2 0x1ccc1968799119d 0x3ede25585c49f6b) (w 0xf927dcc4b50d3d 0xad46254fbb98d6 0x24ba7deca4518c2 0x282a7dfc1f5171e)) (q (w 0x18427e0c10f0216 0xa045ab496192c2 0x3f0e391830704a6 0x2e827e2c1a11b85) (w 0x3f1e16d8beb14f6 0xa643f8c27d0fe1 0x3f2e7628bde9f93 0x395a7d5c2ef1f55))) (q (q (w 0x2e444314fcd8f8a 0xb6c7e54fcf85e6 0x3f4678c825a9f97 0x11327e9c631177d) (w 0x82c5f74fd58872 0x3d560398f549faf 0x3f6607e81031415 0x27ea7edc68b0c19)) (q (w 0xfca7eec4bb098a 0x96a1f9c2731766 0x27ea7efc2b9045a 0x16947d64fe18b4a) (w 0x1d1433689fa9fc7 0x1a443624fe58ede 0x2e443b282b91fcf 0x3fae2d589fa9fd3)))))))))) (q (q (q (q (q (q (w 0x35627f6c0431415 0x1efc70f4d5980b6 0x199c31c85ee9fdf 0x2fbe5f782729fe3) (w 0x107a74bc6331d2d 0x32845f7441f83be 0x97414d8b91127a 0x2f9417c493d84b2)) (q (w 0x2d8449e4bef81b2 0xc44a0493d841e 0xbd44a0c5f10bde 0x3a5a7f9c6e30dce) (w 0x11044aa4e9780c6 0x81c1394ff593a2 0x3fde17982f905ba 0xb0c6ac4ff997ca))) (q (q (w 0x3fee0d38aee9ab3 0x1ef463d86e10e69 0x3fee2c68ffa98f7 0x9cc4fd86911dcd) (w 0x1d1c3a2866d1ed6 0x2dcc4b3876b0ede 0x3ff63df86430992 0x33ea7ffc68d13f5)) (q (w 0x76c7de4dc99b92 0x40061188a0a9f7b 0xfea7c8cf91126d 0x24f47f8806b00be) (w 0x33a61078ce90c72 0x400e33484010be9 0x14da7f5c5b31fd5 0x1c6449c46458c8a)))) (q (q (q (w 0x10e40398d809273 0x15fc1d2845b03ca 0x11fc3378dd709ee 0x374c6818c9302ba) (w 0xdc41f483e10ed2 0xb3c63d85370dc2 0x3f4c3208e2d1592 0xdcc3478bc689ef)) (q (w 0x2f5c7ed4dd79896 0x3dac7e8500584e6 0x3e241708aab093e 0x21e27c4c2331d4e) (w 0x106c15940fd81fa 0x17c2159c70f0b2e 0x6fc25845978dc6 0x1b46368887e9fa3))) (q (q (w 0xfda3fdc7fb1989 0xa6c1214cc598a2 0x42c0878866a00f 0x8cc55589fca013) (w 0x40363138e9aa017 0x282a69bc34b1a6d 0xeec187500f85c6 0x404e25f86c8a023)) (q (w 0x20da80ac63b1a01 0x270a80bc0ff020e 0xfa280cc7130e2e 0x2e9280dc1d51896) (w 0x7dc12a4ba58cb6 0x110412d501d83ea 0x3bba80fc233155a 0x306a777c41d0836))))) (q (q (q (q (w 0x2ca60dcb3b07aa 0xb345f95021812e 0x1a541e08c04a047 0xe9476d50258e3e) (w 0x72c406837506ca 0x3b6e15a8b46901b 0x19bc813cf8507c1 0x1d0c0be5029859e)) (q (w 0x1cc3fb502b9a4a 0x16ac2d98f30a05b 0x40c65cd876aa05f 0x40ce0fa8ff112c5) (w 0x7145dd8f9b07c5 0x19163228d009777 0xe9a7cdc29d168d 0x1aac66c503598b2))) (q (q (w 0x1e1c2518d328d57 0xca405344a38e86 0x40e605b830aa06f 0x348c1f38365058d) (w 0x3622163c3ab039a 0x3c4a81dc7bd06e2 0x16ea81ec3071786 0x19bc1d3503f8d12)) (q (w 0x2dc60398b70a083 0xe9261dcc3b137d 0x410e3b483e10cde 0x411641090411605) (w 0x27ea823c6890d8d 0x18409650498a86 0x413603a8b6ea097 0x102620482190be1)))) (q (q (q (w 0x10046e284b50d91 0x17bc2f6874518d6 0x260430f8a4e9b8b 0x414619580a6a09f) (w 0x27f2656ccad1315 0x3b6412d505385c2 0x1ba46e2505596c2 0x37163338c931b6e)) (q (w 0x281275dcebb14d5 0x1d45b04a058d2a 0x1a543064b619286 0x416630f88d0a0af) (w 0x416e4d1861f12e1 0x3f5c76c8bd704a9 0x41762ec895b041e 0x1a9a82fcb611175))) (q (q (w 0x2342353c3ad0e46 0x22ec46488d91b8a 0x244c6e2891aa0c3 0x11f47c289fca0c7) (w 0x2812832c2db0466 0x28166728375074e 0x30526e2c6371b89 0xb6c39183ad197e)) (q (w 0x41a623e8f84a0cf 0x295c50b8dc5149d 0x3eee1d28fbaa0d7 0x3bdc836c04100ed) (w 0x3c00a8836a0df 0x3b6c1f250718032 0x41ce1d58f0c9db7 0x24227d9c22b1f65)))))) (q (q (q (q (q (w 0x36dc635507584da 0x108e211903ea0ef 0x415a7c1c66f1f05 0x2f5e38f827317ae) (w 0x1daa81fc4b5208d 0x19bc13950478ad2 0x1d1c6cf876f20af 0x9ca83cc76b0dd2)) (q (w 0xa04360507b8772 0x1c9c770507d8cde 0x376e3448dda9dc3 0x354a83fc29b0d81) (w 0x1a4435f4d538cda 0x41fe153907ea103 0x2d5c34690490f11 0x1dac337866d1ace))) (q (q (w 0x1ea43a189671606 0x6bc47a50498e46 0x1d1c6cf8272a107 0x1a545cd50858dd2) (w 0x1a546b350879ace 0xdfe1bf9086a113 0x2d4056829f05a9 0x160c2c68ef0853f)) (q (w 0x3b7676e8d6a9de3 0x421e3b386e9102d 0xe02845c1d90165 0x8e4808508d8676) (w 0x423e0e9812ca023 0x404234ac69503d9 0x16a476350118e4e 0x424616d80049d8f)))) (q (q (q (w 0x400a75fc2db1d7d 0x18ac21150038c6e 0xe23580028847 0x180a235c7ab1b25) (w 0x1c144c446038e1e 0x118637b84609313 0x40ca457c1cf115d 0x1c9c6cf4d9383f6)) (q (w 0x376e3158dda9b3f 0x16526aec5b11ab9 0x1c8c781459589b2 0x31363d18c4c9e07) (w 0x1172792c7511e49 0x1c34138445d87de 0x3d9e0fc8f6684e3 0x3eba1f9cbe507e5))) (q (q (w 0x1edc0f54faf83b6 0x3db617d8f6c83d7 0x1b7a706c6ff1c19 0x3d047fc46df8dfe) (w 0x40ce3d98d009ff3 0x25e27fbcdd31fed 0x1c3c04d4979835a 0x10861f784208137)) (q (w 0x3e4a3dcc7b9187d 0xb6c7ad4c3f90e6 0x3e4e319901e9eb7 0x40a21f7c3ef1ddd) (w 0x189c82e4eef8f82 0x2e867a08ba0a03f 0x22263bc70918ed 0x1a2c47e408989e6))))) (q (q (q (w 0x278e1d989e291fb 0x4ca7dac6fb1f69 0x3d047e74133838a 0x40a63d6902a9f9f) (w 0x375a7c4c62d1f11 0x5f45224dd78f6e 0x1aee76886ba82fb 0x111c2228fdf0ced)) (q (w 0xb74139847b082a 0x24144821d1ba6 0x1bcc27c85eb170a 0x15e417986ed0eda) (w 0xdf61be80e705f2 0x391220ac1c31ab1 0xa9c47e45eb8396 0x23f63db89e28cef))) (w 0x3fea4f1c7051f69 0xb8581ea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,418872699906048006),(2,959366238378991749),(3,1842008532686258180),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,515044718053547161499015979150),(26,8265100717857529208985),(29,59488916131983744046680402108340305943),(30,77380661380308928101482672),(31,1468220762757849127),(51,7084310912915574169664),(67,108313439240333),(68,547233879010451197975512285317),(77,115465033922674080648454175),(79,7600914342913118437519),(83,1376296),(92,5131925054013992933205591578558528),(120,103367511432038389123325971),(126,8855153311844110745732),(139,963870386419859607),(140,954848893111279751),(141,7121267467402305872025),(153,477901681024119832446497955995),(156,9224371956933029240979),(158,1135039056150732897),(167,140754200355045),(181,7564052382712339865754),(186,106390194929469984247898137),(187,314474552489265612859512143894),(190,42540468498600943404209442386947096728),(191,6752256017037196951699),(192,67405731857672160349945996),(194,62871189992352237745176712),(198,67405731727066671241920652),(199,9445602259984048185489),(228,6235715653377287422097),(245,9408924951217222000800),(246,8781695141208258961583),(247,945889557894546081319138025494),(248,968374537145360519),(249,869295345141883030),(258,59156568563266547544185103954687098884),(267,8707908163811694452869),(269,810742502202318980),(270,1026915284316102788),(271,1026919682362613892),(272,1026919682631049348),(276,72845197015620544095158408),(287,9187550532977523703905),(288,1035923583082487942),(289,1035927981531652230),(293,631425892858600168764686409824),(295,711654512695975969),(303,1769972931565568044),(307,633898146676441616215547707565),(310,76472859994753809337565343),(312,115457138711704185628008527),(313,102266259734690),(315,479138842787902606311688772553748024533024),(316,107598678058756990325727277),(317,9408924972110828724393),(330,108203214755541699262930991),(331,1040457421293019305),(335,4868293345967529398097962876371080),(344,17614096561584327188230061121174118446),(345,314470019275912684101796749334),(355,77380587377132908483698833),(363,1139547611097506012),(382,124825428261900238379860023),(386,104465886920854),(390,99517413433477),(401,11274821685),(419,9445881518899099820187),(431,2542568099300901199494519804879232591740412044),(446,139102516584605),(447,633902378470208070085325897885),(450,1135012671898681500),(453,1044961022799618212),(456,115457101809195093984813111),(457,14905541226988472623148),(466,869299742987010207),(467,1148524020670759074),(481,5192928284428498061084938158391454),(482,5152348602382944499075917903282326),(486,959367336615452819),(493,1148557009912447198),(501,8590925891),(502,8523301078498788278405),(503,262474421489161483201370275844),(504,119860996194508),(505,77075699505508196780597405),(506,887298196832829572),(507,896305396087570564),(508,950348591616016516),(509,124804368744580),(511,32039854985043497856811012),(516,8560320698774204096645),(518,77380144799411770892746909),(521,954875284611965065),(522,6383334645262242160775),(523,1026937276964839556),(527,76472859994752709825937561),(528,32040297760945562395926534),(529,1085494517682479270),(534,9408879915220948394153),(536,1035945575865450695),(537,963883583378350214),(538,1035941177416278150),(539,1035945575462789254),(540,1035945575865442438),(541,8707894637619850805385),(545,6494015113553259995269),(551,15053020595190753755202),(553,923326993851793540),(555,6937193211099269804917620864696407),(556,932334193106534532),(558,3763487110841554223108),(559,986377388634980484),(560,14020097521899533074524),(561,119860593524899),(562,316950433490394291414177030221),(563,12987084341976450572320),(565,9408979023553701355727),(566,3969690553638714945877731433676775144420655140),(567,14093889002893308944478),(568,628931877380093160382171701288),(572,1153060606586691772),(574,9334921796642577686697),(586,59490092536503787906557269290613596192),(593,9445881522749001294014),(598,77380661294713593589498018),(599,1035925232349929606),(603,539803519761609985081052635269),(616,9445872506202488479932),(634,8560320698775009263765),(635,348491185613324430666919729509198581661760),(639,1540282755446259734),(641,631422264494694302494345109649),(642,12618009843414641926169),(652,15100747862),(672,126941712488478997090025498),(677,9371954918370892693659),(701,1139543210634780829),(714,12618104421206980812825),(715,1112516666678870180),(727,8892371093253319286929),(732,1144037465621446814),(733,1071984270166769830),(749,15436906723),(751,114852675792886373586264117),(754,484604630923275869447128457227154668429380),(757,67102504256082619969822873),(768,9408965504507206557855),(769,14093889002892771942487),(770,7674552683927042113669),(771,66497856775239681491239059),(775,11275280449),(777,140204444623077),(781,13208364209366676987945),(802,633900564011490943317128323224),(803,945889557894546081318667804697),(808,14093884495993535733819),(809,963883583378350231),(810,106390195055573523063087129),(811,6752283041383941660825),(812,69218419633349396719222920),(814,8560149533948669903012),(817,1639370194458083372),(818,1639378441399271468),(826,71637304344289428509073540),(827,596759340149382546285063635079),(828,1135039063399170220),(829,1135037413527748780),(833,1648378493358686254),(834,1648386740299874350),(842,9408884439714383716527),(845,131957436235919),(846,1144046262788145326),(847,1144045712428351662),(851,9408979020801700716706),(853,77078097884012491241300130),(861,310373079172572900785306824303568136929312),(872,2596457950247058374395138585100320),(873,869294245831483545),(874,1540282755446104086),(878,1153061709319864540),(879,114852675792881974466060341),(906,314474553264218049226603929629),(917,63475357754257671850197139),(926,5172583969358076896419974768468118),(928,115457138711701986000478267),(934,9076816018191502762162),(935,1144052860663316666),(938,940873120095352198417305010221),(956,14093889002892771967038),(957,13023977846617617973310),(965,1153061708313116862),(966,115457138711705833821421599),(971,9335137996365948010660),(984,9408961004756541432034),(988,631417429234187251788138356884),(1000,5172638446277990141194655717916862),(1001,9408911461862038323366),(1002,959366236768223379),(1003,4219216619733235869011128433573952),(1004,3547447),(1005,314473343563590139808772784150),(1006,77380144848953015792959657),(1007,3252501),(1011,3547417),(1012,3547421),(1013,3547423),(1014,3252517),(1015,3252519),(1016,269902967459890680502558244892),(1017,14352044320389790793794),(1018,1783483730447679532),(1019,315820256148460409418912161102249963167880),(1020,1842030525603495980),(1021,21270224100671354684668300110414200870),(1022,3416373),(1023,8560320698775009263749),(1024,3252537),(1025,9335065917328345809041),(1028,3547457),(1029,8560104494653659848837),(1030,77380587377125211902304409),(1031,77077913344508114605703313),(1032,8265145769249180598430),(1033,14499618272979467206722),(1034,3252551),(1035,71335183677961894102401192),(1036,14794766178158820032578),(1037,3318097),(1038,14610298737421724516418),(1039,14942340130748496445506),(1040,1148557009375518910),(1041,80273342496875),(1042,32039854998555396720312336),(1043,8560113505701406507143),(1044,756685010740740136),(1045,711649014467035166),(1047,3449175),(1048,1031424932129906845),(1049,3514711),(1051,109960961769604),(1052,954852191243387012),(1056,3514721),(1057,103366241001619),(1060,3416421),(1061,5132046386947922168615372374401169),(1062,99516071190662),(1063,3383655),(1064,1031423832416821381),(1065,1148518522240098454),(1066,2941239),(1068,2990417),(1070,864771401797632064),(1072,1837529677708247086),(1073,76169411045732989051043988),(1074,124826092412252981700476978),(1075,1134987379439861884),(1076,1143994578694602878),(1079,4686036011203080978492),(1080,77380144655277888233537695),(1081,1139516820879220884),(1084,131951194325124),(1085,963850593599782998),(1087,2596457951153752739106110466129952),(1088,819735405523927094),(1091,968374537145335958),(1092,115457138711701986202050622),(1100,8560104498502420471974),(1101,657604719426961424),(1106,14093884498192089227295),(1111,9408924968811890991249),(1116,77380661380308926490812592),(1122,8301958157414907936913),(1123,684627416702812184),(1131,77077913403056559163367583),(1142,116558031536260),(1150,631423777865780788651822932125),(1160,1139511323186667673),(1172,1026932878649892999),(1173,2596440612436604691931938576138262),(1174,8560081978854747472005),(1176,9408924951217087725728),(1178,1148554810687889640),(1180,140204444623017),(1181,1008886589873487968),(1182,9335097462316812542088),(1183,810728206269186100),(1184,70126147164364328548991125),(1186,1148554810352263394),(1188,14093884498193632993367),(1190,140204444549313),(1192,626464761902786407186028724254),(1194,9076883578782177681577),(1196,58337607564905675761115289),(1197,1031430430090764457),(1199,1040435979809554582),(1200,609136625549358436973267959942),(1202,5030592243528567645568295047970964),(1204,6752269527285920596103),(1206,8449599694789079015572),(1210,316950433342788808128812285974),(1211,1013429776952729733),(1212,38386973832971928358608918),(1220,14093884498194371297374),(1228,2596462902913983667603504900849696),(1236,626461740068109465145184551058),(1242,1491011),(1243,77078356084364336608592032),(1251,6752310062980900307046),(1256,1085494515534733448),(1257,4422080338314117699579800034803847),(1265,113647291869737134771208245),(1271,7084373967159050666048),(1273,1026930674324283433),(1275,8412530547011919970441),(1277,1117012568181407864),(1278,1040435979809603750),(1279,9224412492627606724791),(1280,9408924972108949561510),(1281,126034796825896133218549796),(1282,9408979015304142626978),(1283,7268841412844082880644),(1285,1116972980930379896),(1286,9150409303414520447096),(1288,8560329705973257527462),(1295,67704494910301063121977368),(1305,9408740297033415835678),(1314,77378373745326065670439072),(1322,7121127828872801714200),(1327,1035953266741813289),(1329,76473819180408546650243222),(1335,74357498236005667501957255),(1341,9076667379610442629270),(1343,76471679349070650044497944),(1345,9335065917328211706009),(1347,115457138711701986000461855),(1354,12618036870511105556559),(1355,1107989974220185750),(1356,846776247090651269),(1357,115457138711705835902058558),(1358,14093884498192760234015),(1359,14093889002891698135102),(1360,3383639),(1361,3416445),(1362,1022438075987951764),(1363,2596457951153752788647355769126944),(1364,316950433490380778416003194912),(1365,1071984270166614182),(1366,8560329705973257527465),(1367,5192928283521508548468786924470430),(1368,544759509646406076895413289100),(1369,3383679),(1370,21270224108100204141402147512174231612),(1371,2596462903820604222816333502840863),(1372,56826191963905616159858828),(1373,1067452076055625780),(1374,130306355986532),(1375,40878466961410820634091620507504132230),(1376,108203214782563847118823494),(1377,16711581748),(1378,12080578612),(1379,136902688112704),(1380,16711680064),(1381,12885884992),(1382,16711843993),(1383,2039961),(1384,16644251768),(1385,1253496),(1386,136902687784984),(1387,16711352344),(1388,10201530392),(1389,983064),(1390,8053850136),(1391,110512999440436),(1392,12080848948),(1393,14130782487742193238120),(1394,1148557007965921468),(1395,274854729019115366590001463342),(1396,869283245211238424),(1397,631425893485965129097560735903),(1398,1148557007965921461),(1399,2596440612436604691929739217338390),(1400,2596462902913983726151949458571296),(1401,106389936675054051356319776),(1402,115457101795697489711996990),(1403,123158792446048),(1404,1253472),(1405,1843353),(1406,123709420675158),(1407,12886155328),(1408,1130524467044843668),(1409,1153061709319864508),(1410,59155108469967490513573168272642949156),(1411,12215066678),(1412,1148557008301686972),(1413,8412724170455587283040),(1414,623994323909329235074650570885),(1415,84122639171612),(1416,959367338091905181),(1417,954869236693827710),(1418,9445818439364976648352),(1419,109961431654452),(1420,1116976830227611700),(1421,9445872508951536042172),(1422,1153060608666992819),(1423,131951664209972),(1424,262470492037476332793191841836),(1425,9408924976506190790818),(1426,77078356138432821710004386),(1427,631425893670518123384773517474),(1428,115461676898979994475085918),(1429,117110606307475),(1430,316941969976562748141802356758),(1431,9445818439365111021737),(1432,631407152995754114171500994708),(1433,9445872513898734166197),(1434,9445881489758954447001),(1435,711647912471830561),(1436,1148524020133937302),(1437,855784545856987271),(1438,869295344739147911),(1439,9408978994412616229012),(1440,59848580340445931772117127),(1441,1153060607123431581),(1442,139654620700759),(1443,77380587498732848208527522),(1444,86321931657268),(1445,103366375415956),(1446,105015844151461),(1447,10268639318),(1448,69822882498114117493244036),(1449,8892235973167320187016),(1450,855784546259771542),(1451,1148522920622260386),(1452,140204713124072),(1453,954851641957023808),(1454,7895931627206777421888),(1455,8892375584755768656008),(1456,127554691555481),(1457,3449209),(1458,9335137974922719338656),(1459,63777589254200074196631684),(1460,140198672515126),(1461,1040442026653720711),(1462,1144045712428294318),(1463,8560158544446727987336),(1464,62871558999301202585575569),(1465,77380587593332631719485609),(1466,7748727258272121534195175724138518),(1467,9445872482559699689625),(1468,123709353558040),(1469,141304224751816),(1470,14020097521897922011165),(1471,141303956013249),(1472,72845455256526777146785932),(1473,314470321470415540720478142508),(1474,316948316947818711234459721753),(1475,8560320698775009566884),(1476,711652310518341665),(1477,14130737436900431904790),(1478,9445881522749001547998),(1479,100617461989524),(1480,1139514621721690274),(1481,136903493091352),(1482,12618144956902162448454),(1483,8560081976655388745861),(1484,9224480046622218576019),(1485,1139514621251829917),(1486,106692426519498125117997118),(1487,1148541615004549255),(1488,76775866208404963610247316),(1489,76473265944715673285705885),(1490,9445818460804647592017),(1491,6752192961144049352728),(1492,9408663730893022838934),(1493,9335160511064878760114),(1494,77380144655275139454468253),(1495,1026924081684324520),(1496,12655042948649678766112),(1497,1148555905367113890),(1498,77380587593332631719485585),(1499,139654688579710),(1500,17047691390),(1501,77378373745318368619258013),(1502,74357830277398994273820838),(1503,140754200363239),(1504,9445872513899875238061),(1505,1153027620096827559),(1506,1843368),(1507,633901471333153050184327233708),(1508,4503148070659668846165739286274198),(1509,114854926309179113775988828),(1510,9076816018191838306482),(1511,8892402627796626964589),(1512,77380587633869427754893516),(1513,103366375415972),(1514,105561169666073),(1515,631419546256495266526410383522),(1516,114856697196610189892943964),(1517,1031427681043259565),(1518,21270183535851542438757256938536558621),(1519,869298644079460514),(1520,109963376926745),(1521,76471679218466258032164888),(1522,851279847053607069),(1523,9408830389920510238877),(1524,103366375415941),(1525,99517749108884),(1526,105565331554329),(1527,6678505071188846551193),(1528,864776896871931929),(1529,7121289989798958989471),(1530,9408695262138332397718),(1531,9334903781686459678748),(1532,1540314091997552710),(1533,1107986125795016767),(1534,58337681405923517195919520),(1535,105565331456025),(1536,9224227824150620070042),(1537,316951037030912844150103130144),(1538,9445881522749001547966),(1539,6715326459403781218327),(1540,1080949676032860181),(1541,136903493484630),(1542,16712073429),(1543,9408947493956987871391),(1544,8523260544995784310824),(1545,316950433490362762365474431005),(1546,74357424264358147300638888),(1547,53199193175658590463164552),(1548,1080994217999302833),(1549,77682044068785470445920391),(1550,954849988260061207),(1551,9445818464106941358256),(1552,113260906135695),(1553,963859941059395735),(1554,77378373754332164943773841),(1555,8523422693281852891271),(1556,1153060604975915181),(1557,564567156693471053444235296900),(1558,136354543083640),(1559,1843241),(1560,1144019871287582878),(1561,1121523316177813670),(1562,963857191877664901),(1563,1148557007496159389),(1564,66497856833787026402869393),(1565,136901412257846),(1566,9150553435095270719608),(1567,76471310414200724954185792),(1568,16644841592),(1569,16711950536),(1570,2040033),(1571,869298644079460476),(1572,954849988259815447),(1573,869298643609600157),(1574,12987070831177568362525),(1575,77379554359460933263442077),(1576,1107994922022486151),(1577,1144046262788087982),(1578,532533),(1579,136354542985336),(1580,1148557008569901229),(1581,995397782700515474),(1582,1040432131183337631),(1583,15100477464),(1584,77378373722804218773110941),(1585,77380661434355418943291456),(1586,16712016084),(1587,609136019573621941037767655577),(1588,9445602264932722991264),(1589,1085473625552068770),(1590,9408969986663605567636),(1591,9445872497404247711892),(1592,77380144655277889642840224),(1593,9408979020804116619421),(1594,15100739608),(1595,316949224343213744051458818070),(1596,1031441425877893144),(1597,9335174025162362724533),(1598,75564874335441879278280861),(1599,1148524020133937318),(1600,4686036011203080994878),(1601,846776247694581907),(1602,1107989974220185766),(1603,103366240837765),(1604,8523251546600475107475),(1605,116560447348777),(1606,74961223055333516502269993),(1607,1035937873579024425),(1608,123707273191478),(1609,9445872513900143747260),(1610,1135023662987993209),(1611,77379554490085665703985309),(1612,9076843046387410083975),(1613,77380587377131808972079252),(1614,5213094309532466471032427897823368),(1615,77380661366797577248817318),(1616,124807187701924),(1617,124806717800596),(1618,77380661420849018577494191),(1619,77380144857962415681773744),(1620,1067447680156934276),(1621,77380144655275140729553056),(1622,1080989266169765993),(1623,1040432131183132807),(1624,9445818439364506919072),(1625,115457101809206639528230974),(1626,67102393539577835217404049),(1627,115457138711704184554004511),(1628,9298023808193663434908),(1629,1031423832416747653),(1630,1108016912255041711),(1631,9445881522744773197999),(1632,1107986125795221654),(1633,1148522920622260288),(1634,74356280534697629862477956),(1635,1040435979809603759),(1636,1040435979809628310),(1637,1144031963700273247),(1638,136352328237097),(1639,9408663735841026490518),(1640,8855301943827497287845),(1641,9445872497403912102053),(1642,1148524020133961878),(1643,77380661434328480908484770),(1644,77078097884015240020369570),(1645,6494006103054195196039),(1646,1116992773347541033),(1647,9076653868811560345735),(1648,815249400096120985),(1649,12148039833),(1650,1139516821281816738),(1651,1135011022027219100),(1652,9335137994713458876569),(1653,869295344537821334),(1654,136351657132073),(1655,136351522816152),(1656,136349642825769),(1657,136904298397720),(1658,1135017065918177345),(1659,633902378211998707192077582498),(1660,1148518522441425049),(1661,633902378211913112409670434975),(1662,125355601207437),(1663,1121500773102297238),(1664,140754200363191),(1665,135802303979668),(1666,9408663734191759048854),(1667,125358553636981),(1668,100067638714433),(1669,4686035998005518393373),(1670,824258248953725061),(1671,1080990362527146085),(1672,138553766912117),(1673,125356406153333),(1674,9408924972107942928520),(1675,9408924972107674493094),(1676,6752319063033396625460),(1677,2251609936497372893390938420232236),(1678,15532735037344119062611),(1679,9445881489758954578080),(1680,9445881516150320775343),(1681,77378373745326065200660625),(1682,77380587377132908953485472),(1683,136353804632183),(1684,990909030103941189),(1685,103366241173637),(1686,633901773084789917900367741088),(1687,564567155771003225575670390932),(1688,77380587620358628872519861),(1689,9445881522749001416894),(1690,77380587534779238151790760),(1691,869291495843684413),(1692,7822234725107067043972),(1693,1148557009912176828),(1694,981897982155882520),(1695,968380035039142047),(1696,106390195064580722116526109),(1697,9445881522747390746814),(1698,1153060607593251003),(1699,62871780364728738858016908),(1700,1148557007630377119),(1701,1026918033095172228),(1702,9445872513899875115196),(1703,633902378470284644474674446456),(1704,981897982156210240),(1705,76776124683528066582560894),(1706,1148557008100139191),(1707,77077913200374231879385247),(1709,77075773310498890396647488),(1710,77078356138419626764943519),(1711,77380587534764394274947232),(1712,4624934147632914851794182187778205),(1713,114852675792886372512522269),(1714,1148557009039663292),(1715,77380661434355418943291554),(1716,9408979023553701462238),(1717,9445881522747390484639),(1718,77077913330981370322133154),(1719,107598678076773038438522948),(1720,1139516820879220900),(1721,9445881489759759950000),(1722,1157525168114368566),(1723,77380587633869978248642737),(1724,9335137994714801275044),(1725,141304359002176),(1726,141295700901952),(1727,9445881516150925017278),(1728,72846340826363998915141768),(1729,7748752017072907259828267026866208),(1730,108312969494662),(1731,74357461157846294518423702),(1732,77380587620352029118341288),(1733,968378385771700374),(1734,76170185763930494244798588),(1735,1135012667871666273),(1736,869294795519344656),(1737,139103590228131),(1738,9445881522748665594029),(1739,77078356138407532808282274),(1740,72845418376549429549342860),(1741,76773910655343426886090804),(1742,269902968788186869195566759980),(1743,8892375605650314944687),(1744,1148557009375109293),(1745,981902380337037398),(1746,9445602263833748308143),(1747,9445602263833748308127),(1748,9408947493957323702462),(1749,77078356138423475190014114),(1750,77380587633858430155210914),(1751,77078097884006443927306402),(1752,959372835784401053),(1753,9150670547930928717944),(1754,1130528863346401448),(1755,9445872508951535780027),(1756,309521583664748079435978604576),(1757,631425893781140035533712720034),(1758,309521583664748079433361129501),(1759,633901773896662832675353378978),(1760,2596462903820604245338181943656480),(1761,314474553190431071832119705631),(1762,633901773564567404400195633314),(1763,8412697195593711812805),(1764,633902378211998707190869541023),(1765,119688342092277903713206338),(1766,1148557009912430780),(1767,68916557090809215412502669),(1768,16712073240),(1769,12617949347),(1770,138000857333908),(1771,42374254129621538715431222002570248349),(1772,2596440612436530882432694040633366),(1773,9076883578784056991945),(1774,959366236432547868),(1775,9445687834975312003088),(1776,106115020120092),(1777,72845455265533976401526924),(1778,131956026753228),(1779,124826313813717562738720830),(1780,633902378359595187678180262094),(1781,4523492377869821477881241731743884),(1782,42540468506031001454667464047760523412),(1783,115457138711705835902189662),(1784,66498484090639526938181777),(1785,77380661420849022000152751),(1786,9445881522748665798861),(1787,72845455265533977341075596),(1788,77380661420849022000029855),(1789,7859128224801036189853),(1790,66801010733996155004666020),(1791,1067478469435760772),(1792,108203214755541699263078479),(1793,77078356160951919358419106),(1794,7674638256168252850309),(1795,631423775725760307822977163426),(1796,900805695770468445),(1797,74960817064825511073480744),(1798,114852675792889672121196597),(1799,981886983952621719),(1800,9445881521099398504670),(1801,5192928280800834982871931223793817),(1802,7859218307238809895077),(1803,1035937876733272169),(1804,1035950524204638342),(1805,106389936675054052161626144),(1806,9335178533710866424028),(1807,9445872513900143747292),(1808,9335137974922383736992),(1809,9408924972108614082722),(1810,77380144830940816776732848),(1811,9445881514501254799550),(1812,12618126954048994861078),(1813,9445881516150522241214),(1814,1139547611433148585),(1815,70126147096801536703266948),(1816,633901773380077451713015414940),(1817,2596457949339663019897466743390240),(1818,9408978994412750389408),(1819,135802303979684),(1820,9445872506202152771741),(1821,136903493419072),(1822,174245343444566197243692767159547836235798),(1823,9408924951216752156825),(1824,8892362075606959333524),(1825,8412530547011919970436),(1827,9445872513898734166173),(1828,990912328840544404),(1829,7748811438194792953577863027343422),(1830,2596448045819607004783098634829855),(1831,8892375604550803300525),(1832,140754200436967),(1833,9445881516149314142367),(1834,1153058410315260133),(1835,1153058409979240617),(1836,52896666541324006669254792),(1837,115457138711705834291388478),(1838,1139547611097129129),(1839,8707908163812835532964),(1840,1040457421158785193),(1841,9187519006128649724039),(1842,1121500773102297223),(1843,1139547611433148645),(1844,37222603058978762911321896711393214600),(1845,136354877857879),(1846,9445881521099197178046),(1847,574473397570472581674774593668),(1848,114852675801898521180602428),(1849,77380144857964063808102545),(1850,1117025214376779896),(1851,626466576509302722604189909033),(1852,12987503211928449982558),(1853,66498041337256560517398676),(1854,77380144848956864553558185),(1855,77380144857966262831538351),(1856,9408965501757622247602),(1857,1135026966690889852),(1858,9445602263832808652945),(1859,9408852908469007302810),(1860,1153061706366836926),(1861,9408979012556504359090),(1862,9445872508950931742893),(1863,77380144848956864620781744),(1864,77380144848956864486310063),(1865,106390194929469984247906335),(1866,633902378027517763353822347440),(1867,1040442026183917703),(1868,548888),(1869,8560329682331811217544),(1870,1148557009375502556),(1871,1139547611433148648),(1872,1148524020133838998),(1873,5030592243528567605032049909596305),(1874,1148557009039925461),(1875,1040432131183288470),(1876,959366238378950809),(1877,9335011874132817518745),(1878,1139547611433148647),(1879,9408663734191356371094),(1880,9445872506202622533789),(1881,1031424932129874068),(1882,8560113501852780404871),(1883,76775681745460128553959550),(1884,4888650045273936086626141507813508),(1885,9371972902526926135401),(1886,2596457951153752739106108653961245),(1887,1031424932129742981),(1888,2596448046424512667976128757628960),(1889,17046904958),(1890,9076667379610442653865),(1891,1148538315932745878),(1892,4320673239637131629404750017790012),(1893,35394955179117357827789532444312412264),(1894,8486529194685113376822),(1895,314474553190431054238054604829),(1897,75264524646572878884945944),(1898,1117020816196051064),(1899,21104030009139818081447655068085469228),(1900,869296994543542434),(1901,5192923322692747408753946417971360),(1902,77380661434356519864295583),(1903,38388007003775639711350813),(1904,8781695141205171814550),(1905,76775645023141753464930473),(1906,5152328797761643523430703074508974),(1907,77380144857960215047700649),(1908,8892402627796626940069),(1909,1008926177124515936),(1910,5192923331761462132455273691259042),(1911,626470506403660189539518193826),(1912,633902378470248599177665437783),(1913,5829855727764107403288),(1914,571989053166296435671879008280),(1915,1044931881915957381),(1916,1153060608667254963),(1917,139653412757623),(1918,8744747577974843482260),(1919,71939646596761015184359593),(1920,115457138711690440927273022),(1921,77078245444448234050519202),(1922,8117526774614708363397),(1923,1022421581635739802),(1924,1157564208629153856),(1925,106390195064580722184085584),(1926,135252682399907),(1927,135802303979653),(1928,1071983720276615337),(1929,74357424264358147099312296),(1930,633902378470167539329960165406),(1931,810742502202318997),(1932,963883583378350217),(1933,9445881521098123124919),(1934,77380587377136757714043042),(1935,67102024384000181699788852),(1936,77380587593330983257538729),(1937,1085497268072390852),(1938,9334935305786890158132),(1939,72846082535909922618753184),(1940,981897982156111924),(1941,855784545857036423),(1942,54709649410832983379918876),(1943,140200685887542),(1944,981897982156128310),(1945,77078356138432821441503394),(1946,1080952431925788700),(1947,77380144655275139924230303),(1948,141304358510688),(1949,58337644489923968843964578),(1950,9408978994411810865312),(1951,1085493419445690537),(1952,12148039828),(1953,8892362064611037724836),(1954,1085493417432424617),(1955,340314438359882919903246314669556295221398),(1956,5608377720134768689176),(1957,631425891714888518797667762206),(1958,9408979020801700700329),(1959,981897982156013608),(1960,631425893485965107655808901268),(1961,9445881516150320652447),(1962,1085478022457639057),(1963,8560320667435773526149),(1964,5756032705080064180249),(1965,633902378470167539337812926622),(1966,9335137994714465509540),(1967,107598678058758090038738980),(1968,869295344336420894),(1969,819738703185846296),(1970,100065759666241),(1971,9076761955201610662040),(1972,9408663735840825065607),(1973,1085469776657326242),(1974,1148557006153900192),(1975,5131994375935408803559223275454609),(1976,1031427681043259561),(1977,860288145685758111),(1978,5192928284428498070106432943407262),(1979,9408843892471847182400),(1980,981897982155915292),(1981,67706081564503874487107636),(1982,6678405983748827086872),(1983,6752319077325906935860),(1984,1040432130579153043),(1985,77380661434357071431966889),(1986,869299743725289634),(1987,1040432131384615062),(1988,596756922297743321426036015254),(1989,4706091017100612120735313709777046),(1990,45944641940083268456448024),(1991,1040435979809603753),(1992,824258248550875200),(1993,8523413686082799534249),(1994,10330901836135579959316),(1995,619027450555899340452879679642),(1996,6235720160275651002503),(1997,77380587498734498214191266),(1998,72845197092194383754756231),(1999,596741507091464576815783280772),(2000,1040432131384664214),(2001,8264965591174996852832),(2002,55314222996614889862103064),(2003,7379458821943284801670),(2004,824254950418931862),(2005,5131922579947303091869184766943368),(2006,76473450434700800018735264),(2007,8892344059559316570269),(2008,633891798266078374155336319000),(2009,574473093752453557095543177385),(2011,12987449150588899278880),(2012,76775681952659249403863214),(2013,5192893603971370791764669741924511),(2014,77379554359464781218594973),(2015,100616253898804),(2016,9150409306713055330424),(2017,5172482445580949881309593787973768),(2018,314474553190431071832119697437),(2019,76775866167871466177216660),(2020,2251617368972795316747496375877660),(2021,74356059200793093166407842),(2022,1121528813467394217),(2023,58035486812987758201766036),(2024,101553347880813606199631905),(2025,140754200354985),(2026,4706088545150464936051577227116678),(2027,9335097462319832473769),(2028,9150301217023463555192),(2029,74357830281905344559308966),(2030,9150598490336890331256),(2031,8892375574860163776647),(2032,74961702855362755492569208),(2033,76473450434699699634307231),(2034,5192923332063951882316606237802616),(2035,77380144848943670346776751),(2036,42540427911500931567403969048862859426),(2037,9408956492908697215096),(2038,9150337241971252297848),(2039,9335178533710396661980),(2040,9335137994716478775460),(2041,74659729681894429093699748),(2042,9076883578782379008169),(2043,846776247426293908),(2044,815247201408360596),(2046,5132063720829440823392013173203064),(2047,77078171670992086292332664),(2048,74960153085638142573183096),(2049,1085493418036633764),(2050,4990069519723467428909853051265186),(2051,1035927981732978822),(2052,9297983259302731743356),(2053,8781695141205641715881),(2054,8523427186985137373320),(2055,9150409317707030757496),(2056,8523220018653901873302),(2057,77380144848956864352297136),(2058,1153058409173934249),(2059,900820541056934020),(2060,126456051982423),(2061,77378373691277921869865113),(2062,127555161366691),(2063,76473081517817778801025186),(2064,62871780364728738858016904),(2065,58337607596429223751049361),(2066,9445881522747994398879),(2067,77378373745326066140283042),(2068,5172640911275706999898107370815640),(2070,315820256148460409418912161107197832716433),(2071,9408843892471176093750),(2072,77380587633858429014261917),(2073,1148554809747972279),(2074,9408979014204631015586),(2075,11274723353),(2076,9076622340864584360083),(2077,76473745681688467896443048),(2078,5192905994554511962466671706652840),(2079,77380144830941916221218992),(2080,77078356138431722198392994),(2081,5192923331761461956805540697096351),(2082,633902378470253129172015087778),(2083,9445872513898667016349),(2084,77078356169959118277632120),(2085,7416311777694326096007),(2086,70125113998060368868745369),(2087,8412724196295184293984),(2088,11275280437),(2089,1040435980078080166),(2090,8560158547195238596744),(2091,9335137999111840972962),(2092,8412399911282416099352),(2093,8412526037911579992116),(2095,127554691555352),(2096,633901773232363874337260601368),(2097,42540427911504255559920003829935669278),(2098,76473081355682694657548450),(2099,633902378470203568684721938600),(2100,76471679394125893476884642),(2101,633901772937215969158578864224),(2102,7379382259649973657732),(2103,4706014257261873500687430625394825),(2104,119860593524936),(2105,1107991623487479967),(2106,5132006761078974153860047088025630),(2107,633901773564567400001813487778),(2108,42540427923886377474907663915743109282),(2109,9408699760789754757279),(2110,77380587593335931865112749),(2111,9445818463007429484711),(2112,77380144848956864553672879),(2113,8264843959344669401113),(2114,5132071149981424160061995609325730),(2115,5192923327529889708908190853595304),(2116,633902378470208066786254225570),(2117,68009751991577410062631048),(2118,7084410015749225414812),(2119,5792966772361092276360),(2120,959367338091946117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728370,get4 s2728370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37b26acc3771bad 0x1c6c7564dd7967e 0x391631f8e9e9bdb 0x3efc5b481231ecd) (w 0x19cc6e6412385f6 0x48c6dd8cd716ae 0x1e9c65f8f13077e 0x48e16d871d05ce)) (q (w 0x1db2339c3b91b7d 0x1d1c82b4cbf9722 0x2e6c66bc76b0ede 0x12d434886c69d5b) (w 0x3ed6212844c9da3 0x26aa7f8c20f1fe1 0x40ae4d28ffb9bda 0x30663b48c1907d1))) (q (q (w 0x1db27f0c59f1fc1 0x127c32950578dd2 0x194e78882971f12 0x298a82ecef71f81) (w 0xb6c64982f1042a 0x3dcc65a8bc8a127 0x41247998d66996b 0x3cce6d087a912ce)) (q (w 0x208284ac5a715d5 0x1ea43a190250ce6 0x35366a68b028ce7 0x22d284bc1350325) (w 0x2eba84cc1b7037a 0x150c3c5509b86d2 0x3bb4360857f053a 0x31cc70f86670c6e)))) (q (q (q (w 0x1d0c6498b910d1e 0x1a4c3d8457f8f52 0x17523d8c5d90c46 0x13345b845d5838e) (w 0x3dac115825a96e3 0x31ce5a583691722 0x25ea776cb911fed 0x187c48d49f393e6)) (q (w 0x18644c2509d920e 0x29424c2ca5f1306 0x234a52fc9810c3a 0x22f284fc8bd0c3a) (w 0x2d5c4105059a0b2 0x187453b50a19b42 0x1bc418450a39322 0x3e0c5ab50a58dc6))) (q (q (w 0x9ea7c1c7a91042 0x29da7c1cf8303f6 0x2692853ca6b0c32 0x2942854c9a30c32) (w 0xe343bc4b0b9616 0x16ec378867d061e 0x140420c80ef0c22 0x1c9c5508ab3172a)) (q (w 0xccc45f4b958b16 0x42b62fc84fca157 0x242a857c10f10d1 0x234a339c9330ce6) (w 0x3bb2858c8d10c32 0x9ca859c07513a2 0x255a6a2cb911a8a 0x286a4a9c9530c32))))) (q (q (q (q (w 0x42de50c90b58c32 0x1f4a85cc0191055 0x7dc0fd896f0d0e 0x274478c8efe8fa7) (w 0x2d8285dc26b0d16 0x3c1fd50bd8c2e 0x299285fc0150032 0x1ba43b54d0f9a1e)) (q (w 0x1bc41708bd6a183 0x2f5e1198b5713fa 0x42aa771c2ab1dc5 0x197418350ab864e) (w 0x1d843b28d450456 0x17c42fa859703f6 0x3dc41bd82db041e 0x2d6483e90488cbb))) (q (q (w 0x1ea4410868716ae 0x28dc2968a2aa0fb 0x29c19788bea187 0x15d47a750c58646) (w 0x1ef45df50c78aca 0x18bc29389d7177f 0x2efc4ea462fa18a 0x43261d684a2977f)) (q (w 0x160c2c5858d12a1 0x2efc3148a2092a3 0x2682317d0c50c5e 0x237a5dfc99d0a46) (w 0x43162c1858b1aaa 0x224c1bb81b51169 0x22ec1d582c707c6 0xddc69142c78332)))) (q (q (q (w 0x6840d588b51126 0x22ec0cc82c7116e 0x348e2bc8e38858f 0x1b1a71cca0515c9) (w 0x1f0454450cb8d16 0x18be3178ceea19b 0x433e1f282bb168d 0x2f063a18bc10db9)) (q (w 0x43460fc81f70615 0x346a869c7a911b1 0x3940b74d1b8926 0x25dc05650d580fa) (w 0x65a86bc1350316 0x16962d290d9812e 0x15862b0857107e1 0x15c62ec8625170d))) (q (q (w 0x25c0cb84990165 0xf8c7cd83e8a1b7 0x18c63188d009f37 0x95477b82890441) (w 0x15942ba89faa1bb 0xa7614e8272a1bf 0x2a84559867d03dd 0x171420c883b0b76)) (q (w 0x2792870c58b165a 0x26b2871c9e71cba 0x17dc87183252056 0x3cc2871c62f2057) (w 0x26e2872c5650aea 0x272c873c9bb0a4e 0x1c9c55f50e3a1c6 0xc944f34abf8466)))))) (q (q (q (q (q (w 0x18c63de8630a1d3 0x3b6477b86330a79 0x33ac1838fc105c2 0x259c11987270756) (w 0xb3c77786c8a1d7 0x43842558a8921db 0x8cc27d90291522 0x2afa877c63112ce)) (q (w 0x3ecc039805b0bb2 0x33941ec81e520aa 0x43bc1bb837506ca 0x29644b382331a4a) (w 0x433427d863121d6 0x3d40d38ed50c62 0x13ec52c90eb1246 0x3ecc67250cd8c62))) (q (q (w 0x41e4167865306ea 0x1f0c2b687270a42 0x2ab465e8c528ca7 0x1dac86086ed0c1a) (w 0x403a83cc2330e4e 0x2d541838ef70082 0x33941e783d920aa 0x1c9c329907906ca)) (q (w 0x34942b68e390466 0x3b5431889670f86 0x13ec3188a37219a 0x3b563de8fd28c63) (w 0x18bc87186311396 0x3f4e19389d68c63 0x403e2b285751ef1 0x4336855832d1329)))) (q (q (q (w 0x438e2ec82110ffd 0x115a866d0cd0c61 0xe3433e85bb1556 0x2e5436c8a9f0ee6) (w 0x2acc55087270b16 0xfec1fb8aac88af 0x3b8e7718f10972b 0x435a788c28504e5)) (q (w 0x150286bc07d038e 0x15062c984d90e7e 0x26aa39fd0731ecd 0x41ce3168f67865a) (w 0x27f477b80411efd 0xf3c1ec905516aa 0x38e483c836519ca 0xcb44ce856d0ca6))) (q (q (w 0x8cc27d87c31a4a 0x1cfc5029028a0f3 0x3e545a950eb8e4e 0x3e564d5899b1c42) (w 0xc144fe804f1efd 0xa5c7eb90e31f0a 0x3e2a7bfc2330bb2 0x266c7ca82cf01de)) (q (w 0x115c3f182331356 0x43ac19689a11362 0x433439f907320f2 0x18bc27d87270466) (w 0x264a7c5c6310e12 0x18c63188f8b065a 0x32de65b85991c51 0x38a631890ab1185))))) (q (q (q (q (w 0xe3430a86f113f9 0x7bc54f84190cfa 0x2a84559850109fe 0x2dcc7c24f8b8e4e) (w 0x438417184ab060e 0x1f0416782c71dea 0x18cc29088cf11b2 0x1c9c46588bb1192)) (q (w 0x13ec87588df0466 0x3b6477a88c8858f 0xc1418583a305c6 0x22ec71482c701de) (w 0x18c446082330e4e 0x397446c4e298c5e 0x18c44608e2911b6 0x35449f462f8c5e))) (q (q (w 0x38a6190862e8c63 0x18ba303c0d50c0d 0xc644f34f958626 0x41e62938a16a0e7) (w 0x3fec4d650cd9456 0x266a714cf951c52 0xc5446d4f958a4e 0x18be71488bf0c5e)) (q (w 0x18ba871c0732041 0x40c2317ce2915ae 0x641fa4ad78af2 0x10442058463002a) (w 0x641fc84f89c53 0x118c00a800f1b8e 0x40c619690e89b8f 0x43a6387823308ad)))) (q (q (q (w 0x42c5ca50eb8c5a 0x43c60278304a1df 0x3bf40438f85219d 0x2a22043c37702de) (w 0x21c0ed853d1bb6 0x1d1427c847913f6 0x348c860876b0dd6 0x240439383770af2)) (q (w 0xcb44e58967146e 0x18bc06480c509f6 0xcb45444087a062 0x40c404387c108f3) (w 0x266a77ec9ab010f 0x42ac4ca50cf8a42 0x43d604389ad21e7 0x25442cc90751341))) (q (q (w 0x3eda4a8c3c9125e 0x437487586c91076 0x194c7bf81991342 0x18b416789511a4a) (w 0x26742fb84fb0466 0x3bf467787c1125e 0x21e043899321ea 0x21a329c62b1335)) (q (w 0xc844d649518626 0x2fb2043c08712a2 0x21c76a872d2056 0x430c5094951a06e) (w 0x2dd63878b7497db 0x21a76ad04707e1 0x2b5a043c9511ff6 0x2b5a4a8c743204a))))))) (q (q (q (q (q (q (w 0x1d0c2bc8bc12112 0x4e609c801895af 0x28da6e3c59d1b8d 0x3e46034efd865a) (w 0x3dfe61b9030980f 0x24027dbc55102e9 0x21c1968a911efe 0x3dfe77e862f0192)) (q (w 0x3dfc0438ded1519 0x30244b18ad69ff7 0x18a43e9907c95af 0x2b5e3d3872d15ae) (w 0xf6e34985b307b5 0x1e9c604896312a1 0x36b44a8900e8d27 0x1a4c31488210fa6))) (q (q (w 0x1d0c064902507b6 0x11542db46938f4e 0x1e9c0a7495188a2 0x30246f68bd09813) (w 0x1dac1b583c312a2 0x1a4c4778579186e 0x1d0c3d3852715ae 0x21c27d85231ff6)) (q (w 0x3dfc38d862f0192 0x2e6c69d8ed486d7 0x1d0c4a3902507b6 0x1cb45f643c38f4e) (w 0x2d5c3378a3487b7 0x37343b585691eea 0x13ec1ed85bd06fe 0x1e9c3a189470e36)))) (q (q (q (w 0x18bc06488f10786 0xdac7bf80871476 0xf0e18989ba86ff 0x3ca21b5c36b06fe) (w 0x16ac2d9837f8aea 0x20847088df91b5a 0x1c7c3a1892f0f52 0x21c4d8899d1356)) (q (w 0x14846e3456986d6 0x38442358fef0cda 0x3a942b687ab1356 0x1d0c4ce862f018a) (w 0xdac04389b10e3e 0x1e9e1b589aa8d27 0x26b44978e3921e5 0x1eae043836b1362))) (q (q (w 0x5ec282803908b9 0x31c24387eb1542 0x16dc422883b09b6 0x15940ba8b8511ce) (w 0xe343d585510af2 0x1e9c3d488211c22 0x1a4c4d081a70b1a 0x1c242b4890901ea)) (q (w 0x18bc2fb84fb135a 0xdac4d88743133a 0x15941bf4087810e 0x26747ca808686ff) (w 0xa4056408786d6 0x1364280402d805a 0x117604388d886d7 0x3bc77b8b511f11))))) (q (q (q (q (w 0x8cc46182c7059e 0x13ec67790ab0c5a 0xb1e04388db1176 0xb1c2b4c3151181) (w 0x21c45f88db08ba 0x11763968ada858f 0x3e02163c087058e 0x244056462f81fe)) (q (w 0x1e9e3fc88608d27 0x1dbc3a3866f1f75 0xc544dd47ab8ed6 0x1b243378f848ff3) (w 0x1c8c864486187c2 0x2e6e10e82f695af 0x2a325e8c3151391 0x23625f6ca890f32))) (q (q (w 0xeb45934c09865a 0x30de4b387232092 0x411269dc3131395 0x190c4644a05940a) (w 0x359482083e09b8f 0x95432189429b9b 0x37b60fb81f5059e 0x16ac5728b250f15)) (q (w 0x394c6fa8f4f218e 0xb3c6e64b258766 0x1a3c6b388c09b9b 0x37341ba8ce5065a) (w 0x24cc6118d5a9bf3 0x356e13181f903ee 0x13ec6ad8df920a1 0x1d9474a85b69ab7)))) (q (q (q (w 0x40ba2dbc78b0aca 0x33945938f530e46 0x12742194df98766 0x7ec3e986150c56) (w 0x2d4a24ec01303ee 0xc4c46d4e3980ea 0x3a964b3880d1d2b 0x288a76ac2e719dd)) (q (w 0x39d45b94f4f896a 0xf8486f8f851e9e 0x259c1678eef0ede 0x3e0669d88da9eff) (w 0x1eae2bc81c50f55 0x3eee37286f3060d 0x3fee32184b521d9 0x273a807c32d11bd))) (q (q (w 0x20348075025862a 0x1e744f3502b92de 0x1e644f5502f9522 0x2b6a817d02f0f4a) (w 0x30de61b89cb0626 0x8ac0f2807304b5 0x30de61b8a88a083 0x30241e483151ab5)) (q (w 0x2ea418a8b069ab7 0x41161ba8f3d024a 0x4114823cded12c5 0xc5479750459ab6) (w 0x356c2948a211b9a 0x38426add051208a 0x1dc45028687093a 0x37e224ec71f0e86)))))) (q (q (q (q (q (w 0xc547984a05862a 0x2814572817d0aca 0x37d43a184fb101a 0x40720bec3b31ca6) (w 0x16ac36e878b0d42 0xb3c0be84630aca 0xecc6fa8e5320a2 0x1a862948a2082fb)) (q (w 0x30dc6ad817d1812 0x14a45134a058f22 0x28143cc900f186f 0xb9c5698cee9b9b) (w 0x46e08d8d249bf3 0x34941158f5503c9 0xddc67283131396 0x403e46d89670b7a))) (q (q (w 0x14f48078f7f1a75 0x13ec6fc8ad311b6 0x1b6c5824df98b7a 0x152c0cb4b0589ae) (w 0x152e04a90db0322 0x8ac321905d19d5 0x31ac18989cb1daa 0x236c4b3836519ca)) (q (w 0x3a947bf89caa01f 0x2b4c29e900f1daa 0x28145f68dcd1bf2 0x28162de879109f6) (w 0x1e9457f832d1185 0x40c456d4dcd940a 0x28165028dcd1bf3 0x2b846e6c321117d)))) (q (q (q (w 0x2c9c3918ea59326 0xdc41ba892f074e 0x403e6818ae09eff 0x35943378f4d1735) (w 0x41161908f489737 0x1d441d38f75201e 0x16f46b2866f09f6 0x345cd892ea01f)) (q (w 0x324c8078b9b83f2 0x340c4c9500f8e86 0xe9c7ba8723201e 0x1594279866f1736) (w 0x3dfc5728d651926 0x2e6e27d87430b7a 0x27247bfc31f1315 0x26ac4398b3f201f))) (q (q (w 0xc8456b89c8967f 0x379459f80e111b2 0x26ac57685650aea 0x1e9450287911736) (w 0x1b845de4b3f8f32 0x2ccc74690c11a8a 0xc8446f4bbd86e2 0x2642824c5bd006a)) (q (w 0x26c4824905d863e 0x41d619a8990a093 0x237c16983e120d2 0x273c6558eab03ca) (w 0x25bc5a183712092 0x1e4459f89b117da 0x2cfe3cc8a050b7a 0x41f657f83211185))))) (q (q (q (q (w 0x3dd434785651a89 0x26cc3918cc31ace 0x279449b8da120fa 0x13ec59f8995205e) (w 0x1e9450285bd0f22 0x9cc2d58f52967f 0xdd41b2892f1e52 0x3dd61d98e5306e2)) (q (w 0x2c9418f90671101 0x118c00c800f1e9a 0x2b942b280151e52 0x37d424e8e531eea) (w 0x34c224ec3b309f6 0x3dfa592c3710bba 0x299462c827312b6 0x27243c58699164a))) (q (q (w 0x379476e85b30946 0x258c57685650aea 0x12761d9849d1356 0x17ca592c20705e1) (w 0x1bb45924dfd9bfa 0xb3c5979043074a 0x25bc82e8edd86e2 0x8727bac49d1362)) (q (w 0x3a4614cc2920ee 0x273c6cd8d711b4e 0x25bc1b88edd1eea 0x1d4424e89b117da) (w 0x2cfc3cc8a050f22 0xee61dc8e529b37 0x3d4c2b28dbf1aa2 0x1d0c6fa8f7715d6)))) (q (q (q (w 0x265481789e5126e 0x1e443d28b3f1b36 0x36242514b3f940a 0xdc46a78c931b13) (w 0x1e444b38d971e9a 0xc5c4c64d9b8e86 0x279c4d68f331396 0x13e42948dfe9eeb)) (q (w 0x236a7bfc0e1000a 0x1b747bf905d8632 0x16dc37286e71d3a 0x3ccc4e584fb180a) (w 0x2e4434783691ed6 0x37fa2dbc967135a 0x3dfc29482ed0886 0x3f7a176c0e109f2))) (q (q (w 0x14505805f1cea 0x1b7417686f309c2 0x259c1b48f6b1722 0x3fa2176c9ad19d2) (w 0x110e4b390df1e9e 0x1b7624c8e750d8d 0x272c22182ed20b9 0x3dd42db82a31e66)) (q (w 0x26b45c885bd13ce 0xae436e42ed92ce 0x259c0708ff71bae 0x41744d68d4f0d1a) (w 0xbb44d68f331396 0x26b46cd89e71eea 0x2a2459f8791140a 0x14a451142ed967e)))))))) (q (q (q (q (q (q (q (w 0x2bc02e864a8887 0x437c25e809310c2 0x3e147468215050e 0x79450582d307c2) (w 0x35c465580d701d2 0x17dc18e89cb10e6 0x26341b88b4312ce 0x1a24362409391b6)) (q (w 0x3e1486f866f097a 0x8f462883e1177a 0x3a40f28a0b05a6 0xb6c655872701ae) (w 0x29cc18e89cb10e6 0x263422188db0126 0xdc45a189670b7a 0x437c7f28b328127))) (q (q (w 0x16c4e945b786e2 0x1bce02289d28dbb 0xb7c10684a91416 0xbe413082ab0552) (w 0x116c2288ff705e6 0x98413283c6977b 0x282c02d89d3078f 0x12f45de80d701d2)) (q (w 0x41a42db845108b6 0xb3c58a8b2f03ca 0x16e41b88093006a 0x13ec1768bed205e) (w 0x26b45a189670b7a 0x16e3c88a05167e 0x3d4c86f83b904e5 0x37d46d08feb15d6)))) (q (q (q (w 0x2cfc4d68a8912ce 0x24e02d8791140a 0xbb60e580e11935 0xb6c6d38d2b1851) (w 0xee61b88edd1ae2 0x3b744c682ed19ba 0x16c0498bed205e 0x281459f8967135a)) (q (w 0xe9c593405b8f22 0x137c37a409386ea 0xbb60fc81fb08c6 0x126433782810d89) (w 0x230419489728b6f 0xc4618880a692e7 0x25ca4e9c3131371 0x23224b9c71d0622))) (q (q (w 0x14ac4b990371c8a 0x391a4b9c05b1f2a 0x274c22e4a058af2 0x17b259fc5271cae) (w 0xb5e33382d709e2 0x1e442938b3f1335 0x38a24b9c05b12e6 0x2cfe70f8f210e8a)) (q (w 0x25cc5decc0d00b5 0x30162b28d3c92e7 0x380a5c9c52b1725 0x2ffc38c83711ba6) (w 0x255a5ffc2fb1726 0x26e24a2c1fb128a 0x48e27d85f70246 0x48c4a28dbb1371))))) (q (q (q (q (w 0x48e293861317fe 0x25cc0918bb700b5 0x792091cbbd00b6 0x36fc33786b306be) (w 0x1bb467e87692086 0x13cc1f082f305f2 0x426c69a873518d6 0x14ac5a18d2d2076)) (q (w 0xb5a1afc3711ba6 0xb5e31a8e670dc6 0x30341afcac906be 0x16c2de81230f3a) (w 0xbca091c79112e6 0x18d61b88c7b09e6 0x18d4513879d1591 0x190449c8e2d0dce))) (q (q (w 0x16c09189730a4e 0xcac4c0405b977a 0x237a091c9a114b2 0x285a31ac32d0a4a) (w 0x1ace34886c5096a 0x48e5e2805b0245 0x199c8438637142d 0x1acc775494586ea)) (q (w 0x31ac4a285650aea 0x199c4a7836519ca 0x1ace2ee894f20d6 0x17ce2f98f1709f1) (w 0xd946728c6b1fcd 0x359c2db8b8c86cb 0x38422dbc68d0e46 0x1e6c4ea49458b3a)))) (q (q (q (w 0x15946c48eea92e7 0x253c1b88aed1b2e 0xcc44ed4bb79bea 0x29644c08bb7177b) (w 0x35c4695821c976f 0x29fa5ffc37105b6 0xcd418f88cf01c2 0x2edc52e879b13b6)) (q (w 0x260452c81230f22 0x3841794a7f80b6 0x253c1b8906a9853 0x16cc7a94d2d8bba) (w 0x29fc6968bbc9a9f 0x48c02d8a591302 0x2ba47f141238f22 0x34a42f24a7f916e))) (q (q (w 0x179659986eb06e2 0x289a091cbc50245 0x1b3c5824ae98a42 0x2ef63218ed0960b) (w 0x233a66bcce519ad 0x268457c8d29865a 0x1b7449d4d8994b2 0x35c0748eeb097a)) (q (w 0x31bc3a281e50cda 0x3b745998b150ede 0x36245a18371006a 0xb3c4a78cd704c2) (w 0xb3c5de8a168dbb 0x2ef62ba85651dd6 0xc544df8ffb142d 0x253c5de8ce5129e)))))) (q (q (q (q (q (w 0x26842ba85651dd6 0x36261d98e52977b 0x366e3c8805b1779 0x41a46ddc321137d) (w 0xdc401a8b2f119e 0x48c3c886dd1b36 0x366e02d8a59129e 0x375e4ed83271341)) (q (w 0x375c125831b137d 0x233a125ca5d13b6 0x92c52c89db0666 0x48c6cd89db0f36) (w 0x3baa125c05b14b2 0x2cfc6cdc5650aea 0x3dac74882729baf 0x199c37487471fae))) (q (q (w 0x3a446724dff8c72 0xc4c7984e2d859e 0x1e2c2ce8d3d1e52 0x24c34783b10e46) (w 0x14946fa8f4d1612 0x354a723c56d19ae 0xdc459984d10e8a 0x15b472386351362)) (q (w 0x289c1d88e268c6b 0xb3c31a86911dce 0x18d63c8856d19ae 0x354e18a85251b99) (w 0x3736292832d1181 0x190c61a906d1f3d 0x3e147d9822b16aa 0x984167826d1006)))) (q (q (q (w 0x354c6e6899284db 0x14942b68cd704da 0x48c125879109f6 0x34f41908f309007) (w 0x13446d287450cda 0xb3c40183711666 0x1e442b68cd70a4a 0x26e2268c1230496)) (q (w 0x3b9c27d826d1aa6 0x1e442b68cd70d22 0x1782401c525059e 0x16642eb82fd108e) (w 0x234453f88d30df2 0x14c20c89b90642 0xbc422c81fd04a2 0x1bb415480d701d2))) (q (q (w 0x36946378bc3022e 0xdc476e8b33165e 0x196c30b862d1006 0x1a4436286c71dce) (w 0x335c31a84d10972 0x15b402d879109f6 0x92c2928123059e 0x22ec196892e80a7)) (q (w 0xdc417841178a4a 0x45c128c1f503f2 0x26b2029c24b00a6 0x335c13689cb1d2a) (w 0x13ec29289670ada 0xdc47fe8a22822f 0x48c3c88053022e 0x22fa029c24b0ada))))) (q (q (q (q (w 0x34ca08bc3150a4a 0x1c8c5ab8d3d0b3a 0x237c4608df51782 0x45e08b85250ada) (w 0xbf619683331329 0x30aa08bc791022e 0x1b9474381570a42 0x2c2417684630702)) (q (w 0x9bc4b787431bea 0x1e4408b8263001a 0x35c61541178ada 0x137c74381410016) (w 0x2d0c6fa909520e2 0x15b47468d4504d6 0xccc46f4141944e 0x3b9c34789eb0a4a))) (q (q (w 0x3a346a282b90282 0x14844a141418ada 0x45e3c881170282 0x27520a0c2fd1185) (w 0x45c3cd81578a42 0x10dc49484f8822f 0xaa484684a902b6 0x1c7c3c58fad1b5a)) (q (w 0x1a345e085a30dca 0x15b43a18b0908d6 0x13ec51384b908a2 0x2abc0e38fac85db) (w 0x2c2434685a30702 0x9a4137896f0e86 0x98e2b682ed04c6 0xbb625486f3086d)))) (q (q (q (w 0x1e2c7d681e30552 0x116c22885a3212a 0x3a346a286910972 0x1a44363862d144e) (w 0x12e427d8d450572 0x10dc25441e39d1a 0x1c7c5578fad0312 0x11ac34685a30f16)) (q (w 0x9a4137896f0e86 0x2d0c29281e30026 0x12e42b684fb04c6 0x1e4408b89730a42) (w 0x48c1258a230a42 0x14e125852100a6 0x116c228809905d9 0x6266ff8b3e822f))) (q (q (w 0x15b40298d931c3e 0x14e3c881230496 0x48e029805b14ad 0x3d9a0f1c5211441) (w 0x78c091424b85ce 0x1bb4178405380a6 0x48e1b88b33041e 0x23620f1c32d1361)) (q (w 0x2dc07542638642 0x9a61158ce481d7 0x14c293805b142d 0x9be34f86c480b7) (w 0x16a176c46307f1 0x3882029c0530a46 0x167467b405b83be 0x19b414683f116ae))))))) (q (q (q (q (q (q (w 0x1d0c4a3876b1c3a 0xe06391846b0ac2 0xc844ce841f1195 0x35ca20fc947062a) (w 0x118e39182cf0126 0x96a235ce8d1a89 0x14c50944d185a2 0x14c18f897c8c6b)) (q (w 0x1bcc35389ba8de7 0x251c3cc8a3b146a 0x1cd2353c0531456 0x1c7472246f3a076) (w 0x200c18889ba9007 0x28d463286f3133a 0x18d43c886a7146e 0x1b8c59346a780a6))) (q (q (w 0x18dc2bf8dc5102e 0x28d455e8c59206a 0x1e443a887991476 0x15fe2ee8a2b128e) (w 0xdc44dd83111339 0x251c3c88dc51006 0x28d431a8053146e 0x18d4353857f00a6)) (q (w 0x31945ac431180a6 0x1e943ce8a371476 0x28ac188857f93ae 0x1fe44ce431180a6) (w 0x28ec51a8f4d08c6 0x251c3c88a370f32 0x118e02983111456 0x28d427b83131339)))) (q (q (q (w 0x14cc32288cb1376 0x18d43c884fb08c6 0x15fc1e4831100a6 0x2f14188c0531456) (w 0x13de15e8ce488c7 0x22e4347856119ad 0x190c4a382cf1dce 0x191618d89ba8aff)) (q (w 0x1e442bf89d70702 0x14c23183110c6a 0x232a1c0c053146a 0x107c4dd457f865a) (w 0x15fc4ce837110c2 0xb3c32184c9128e 0x1e6c4eb8a350a5e 0xc4423183811476))) (q (q (w 0xe0602987910c6a 0x28da20fc32d1339 0x18d402983810a5a 0x2edc4d040538622) (w 0xe0624e8b9a8623 0x1cb41e490510622 0x41ea188c9d50ee2 0xc42231ce531a9e)) (q (w 0xddc3d543118c1e 0x18d60ee8e20893b 0x23a41f28b291409 0x364445081dd17ee) (w 0x249c7db8a5487cb 0x2ffc1dc8eab1d1a 0x21d44209049139e 0x25bc75d89b10e66))))) (q (q (q (q (w 0x1c24029875113d6 0x179473c8d5e8d4f 0xc7c4bd45e581c2 0x5d40d088b48de7) (w 0x3a342a887ab8b86 0x27545ff8b430bca 0x14c4dc899b1226 0x21d4420886d1092)) (q (w 0x1bcc053861f0e66 0x414437c86a70b16 0xc4602987090622 0x2752401c1b111d1) (w 0x250c4dc899b0772 0x285c82886f30622 0x4082188ca190c1e 0x356a1dcc2d300e2))) (q (q (w 0xe044ca417d82fa 0x1bce37c90510d4e 0x211e173838120f9 0x128c347881108d5) (w 0x36ac5ab8c631eee 0x24dc42389b30e46 0x1a9c6fa8da10702 0x1be427d86f305ce)) (q (w 0xf940d0890a8947 0x23821f2c1991c42 0x439466b46a78362 0x24242f288b68de7) (w 0xaf41d783e690c3 0x17940e5892f19ae 0x21845a186a69253 0xee444f46a79212)))) (q (q (q (w 0x239c79484ab036a 0x15e42b285750b7e 0x6642f289290aa2 0x22ec0d888e28773) (w 0x179449783e490c3 0x22d21f2c6a70356 0xf947c688bf01ce 0x1d4435381a1034e)) (q (w 0x33bc1b88d3487cb 0x17962e185510a52 0xf946af83b9117d 0x230a1dcc5e50332) (w 0xcd418f83b90a52 0x2104251858b20a2 0x21ac43a88491566 0x29c30f873310da))) (q (q (w 0x1c2439680530df2 0x5f41c043118622 0x414473b89a28773 0xc46188898313ba) (w 0x233c4d08eab137d 0x276c19a9051063e 0x3a4a188c3111302 0x101c78243e5835a)) (q (w 0x1796315903e8947 0x276a188c60f0621 0x16dc4d946a78c1e 0x211c58189371aa2) (w 0x9ca1c0c2e70702 0x41dc6b88da5042a 0x41241b889cf1b6e 0xb9c1c089eb12de)))))) (q (q (q (q (q (w 0xa2c01143818cce 0xd9479440238162 0x205a145c371125e 0x2c6c374837506e2) (w 0x29ea2dbc6671c3e 0x33b44978411140e 0xdd41b885f319de 0x3afc4f745f3814e)) (q (w 0x33344618e8d14c6 0x1bac2f98937132a 0x2c6c77c86e10dd2 0x17ce05386671c3e) (w 0xdc479484b51335 0xa2e82886670516 0x2e721c0c3811361 0x6641f085c3071a))) (q (q (w 0x33b44978e2118d6 0x409c4604817814e 0x374c614821518d6 0xe042c588171bfa) (w 0x2c0c37486ed0e6e 0x14c1458c931b6e 0x154418f86670e12 0xcd42f985750aca)) (q (w 0xa2e3969051014e 0xa2c1c0caff1185 0x183c18880a7066a 0xc4469686b28517) (w 0xafc13943118516 0xa2c18886a6857f 0x22d40da88928517 0x17ce29488ee8623)))) (q (q (q (w 0xb52353c0970329 0x14a445b46b38502 0x7741f348179226 0x2fdc45a8f850576) (w 0x5c40d081a7049e 0x24a6672837506ee 0x27224b9c10519d5 0x260e4d588d91d56)) (q (w 0x41440538335063e 0xa2c4f2828b13df 0x4147e34a058c1e 0x373c0b74a0781c2) (w 0x3f442df4a7f9ac2 0xa643414aaf9c36 0x155470d46838ee6 0xcd41c04abd8b0a))) (q (q (w 0x16f450287c1014e 0x183c6bd4b038c1e 0x2c244f787ce9613 0x2c0c2de8a050e5a) (w 0x1b8466f8a628f9f 0x1a2c66b49ef85b6 0x170c25585510d8e 0x5f2502c7c10b8a)) (q (w 0x2c0e61b817d8f82 0x2c2648181a1124d 0x1de2593cce507bd 0x34944854b29873e) (w 0x6641e48929101a 0x24a4742824e9253 0x2c9a494c199101a 0x152e166806f0a96))))) (q (q (q (q (w 0x31ca519ca331335 0x14a44894b2781c2 0x2e6e29489b896b3 0x229c47780db0391) (w 0x2e765cd81050a52 0x229c477806f211d 0x244c08281c8976f 0x14a40e4c9b9114e)) (q (w 0x30ae3e08e7c97ff 0xb3c5bb87c11251 0x30ac57f49298f82 0x20da5bbc6390cce) (w 0x181c4a181330106 0x14a47cc816f02d2 0x2d642f980db06ee 0x4ce2bc85f28107))) (q (q (w 0x3447b0854b1135 0xeac0828b3d01be 0x47427d881717fe 0x6d45838aff1eda) (w 0x152e0cc85bd0342 0x26e4453807d202d 0xddc2948bb702de 0x20c0d585f301b6)) (q (w 0x66457f854b0266 0x26ac3e0880c8107 0x4ce01a8909125e 0x3ca22a5c03513b9) (w 0x15942ba8ec10df6 0x12ac24d8b3f0aa2 0x1f041678c2b0d82 0x2b8240bc6670c72)))) (q (q (q (w 0x2ffe57f8bb7806a 0xc5462cc7cf0b7a 0xd44ea4c638636 0xc6c5ff4c6f9336) (w 0x335a5ffc5bd062a 0x37b45cd87c10236 0x154463187cf0d42 0x1ccc43a88410b86)) (q (w 0x316402987090df6 0x14a450c411b95fe 0x11b41e54c598df2 0xe342eb8495150e) (w 0x7f450d8a271226 0x333c32b8305157a 0xd2c80b8ea91d4e 0x984149822b11de))) (q (q (w 0xdf45a5909105b6 0x266c58b89b91dda 0x47474c8a191286 0x213c08d832718c6) (w 0x212443b88091566 0x1ccc43a884110da 0x14c38487cf18b2 0x337e0778c7688db)) (q (w 0x1cca236c52908d9 0x14c236886b18b2 0x3acc4dc446d8e12 0x11b4294899b162e) (w 0x1f3c631811b064e 0x6fc5ce89128237 0x14a404181ad036e 0x20e3e7811b17fe))))))))) (q (q (q (q (q (q (q (q (w 0x1d446be89631019 0xd47a589b08237 0x46e08d89e488db 0x160c3d4817d1e29) (w 0x35544864b9d8b1a 0x3cbc4064c599216 0x16345ac4ceb8f5a 0x2c0c57f4b598106)) (q (w 0x20c2c58b590236 0x3d4408d4b598f9e 0x265449b890d01c2 0x1f3c2de8b5908da) (w 0x20c2c6858b0b06 0xdf4477446d8636 0x11b461b4b599336 0x2bfa236c0830b16))) (q (q (w 0x11b41938c5919d6 0x1f3c04185830b1a 0x31642948a3298b3 0x30dc23680830b1a) (w 0x4112041c0830b16 0x1dc40418751062a 0x11b417d8f6488db 0x1f0476e446d8106)) (q (w 0x140468e888c9467 0x316607d87090136 0x20cc435888f1c95 0x22dc1c68c591542) (w 0x14c3e08a33165e 0x23641b888bb0e12 0x237c2c58315117e 0x11b404187cf1186)))) (q (q (q (w 0x3394425446d8642 0x190c24e831116e2 0x127645d81990f82 0x1d444f58d7d2055) (w 0x3d94236484b8f9e 0x2362236c08305f6 0x1d443b88f4902fa 0x2dcc7d9417d9186)) (q (w 0x1f04167864319ae 0x232446c8b73902e 0x17142e184ab0aa2 0xb9c4f188751082) (w 0x22ec2de870900a6 0x5f446f88c3218a 0x20c23688c10f9e 0x23245a9898282fb))) (q (q (w 0x231c11883050082 0x2f8c834909101ae 0x1f3c46188bb117e 0x260e041846d1182) (w 0x5f40cc8e2111b1 0x230445d88c31306 0x11320bec46d0106 0x5f24c1c63d080a)) (q (w 0x18f449e4be3864e 0x135c66f8b66927b 0x176c37c8b991d16 0x22ec3e7805311a2) (w 0x20c46087230e86 0x381c5c84b6788da 0x316639182db06f6 0x81c1198b5713f9))))) (q (q (q (q (w 0x31647b88bd316ce 0xb6c3e790911176 0x2d9e23680831182 0x8c477680d7118d) (w 0x424445d830516aa 0x22dc7958fa499bf 0x14c66f80ef196e 0x337e5598aa12122)) (q (w 0xac45c183530795 0x202442085c508ce 0x1a04399887710ea 0x2a7c3bc86cd152a) (w 0x337c1c68af51e02 0x14c5508ab30ca2 0x5f446a8e990e12 0x23043e7837d116a))) (q (q (w 0x22fc5b388df08da 0x3d72158c08317c6 0x23441a9c20f18f2 0xac443587330df2) (w 0x2f8c45f870900a6 0xac604188d90f9e 0x1b343678b8b15e9 0x21ac077838d0e66)) (q (w 0x43ac7c3823313fa 0x14c46c82b111a6 0xb6c3e7817d0e12 0x2d9c46f846d1182) (w 0xac60418be3117e 0x163445b90d31ad5 0x237c23688c10b06 0xac604182b10b16)))) (q (q (q (w 0xdf404190ab02f9 0x5f415881b7116a 0xac6196817d8106 0x12ac2a88b731335) (w 0x21d442085c50b86 0x14c40b8d130e66 0x11b44c987cf0e12 0xac44ca89ab125e)) (q (w 0x18c03688788563 0x5f419982b08ca3 0x35ec77889c88563 0x332a3bcc46d173a) (w 0x1d4478f87791096 0x162c2c1846d09f6 0xac60be83330562 0x1de64d98f4d1391))) (q (q (w 0x1dac27685db1d15 0x3e4462c82f31ee2 0x1d446bd877905b6 0x1f3c19984ed8e86) (w 0x17dc158817d08da 0x3cc47aa8116902f 0x1d145e182ab0cda 0x2ccc66b8e8d0ede)) (q (w 0xdc459782cf1266 0x3cc46ff8c928e8b 0x15442b285750d76 0xe343ed84ab0e8a) (w 0x2cbc2dc8c0703ca 0xdc45198b151686 0x273c4d989c91aea 0x14c27d87511266)))))) (q (q (q (q (q (w 0x11b404187cf0b7a 0x2cba3a2c2b102fa 0x212e1b890690f82 0x3bc07a80b91219) (w 0x48205cc7511f22 0x96c1f78055018e 0x1f9c550864309fe 0x21dc43589d509b6)) (q (w 0x31e384873318ee 0x1be44ee820f1e85 0x2e447b5822b018e 0x212c05c805306d2) (w 0x1db254ac7511f22 0x3dac5a387470d6e 0x1be411880c70572 0x3dc406b89dd10ba))) (q (q (w 0x350405c8a951696 0x5f442589eb11d6 0xdf43a88f912122 0x154423387cf0562) (w 0x280a063c0530b86 0x1ccc3b6886d0cb6 0x21e437c85d713de 0x3dc406b81fd14ca)) (q (w 0x21cc23e90691ae2 0x154406389e506e2 0x424438480530b86 0x17dc3a28f910f9e) (w 0x2992063c2b10ea2 0x2e41b8884b1ee2 0x1ccc36786f90a02 0x20ec41f8aa116c6)))) (q (q (q (w 0x1d443a28f91018e 0x5f43e7870900a6 0x31e40b85f70562 0x27844e2884b14f1) (w 0x11b43e780c712ba 0x31e0be83330562 0x30fc59e80d710d1 0x332c4e789eb2122)) (q (w 0x18f45c3474589da 0x162c1998744902f 0x11b415885f7018e 0x31e0be84fb0f9e) (w 0x27224f7c10b215d 0xccc4d946738ce6 0xb3c3168a049407 0x1ccc43a88411392))) (q (q (w 0x14c80f89c10df2 0x24cc15887cf0e12 0x280c063846d1386 0x273a501c17d08da) (w 0x280c2c5858d0ce6 0x31c158846d1386 0x40a485089e48ce7 0x1d447c88c5909da)) (q (w 0x280e4258a7089db 0x3e4407780b91f0e 0x280c4ef40b98ea2 0x1dda501c7511f22) (w 0x1ccc36686cf1716 0x27ac1c68f8b10d6 0x280c119906513fa 0x14c27d84ed0172))))) (q (q (q (q (w 0x5f423680830e12 0x3e4416d87cf018e 0x27f205cc2b10ea2 0x277c60882071986) (w 0x91462c902917a6 0x13b63a88f9105b6 0x19cc0be83330171 0x13b483289ea8173)) (q (w 0xccc3a887451f22 0x13ec33980b90b16 0x5f423680830f9e 0x3b6a05cc0c70562) (w 0x220420a83a51aea 0x22842bc90d50c0e 0x26cc4748bf71216 0x11b43e787511266))) (q (q (w 0x69c0d881bd0332 0x31e0be80b90376 0x6644308e2111fd 0x248481188b08563) (w 0x664158837716ca 0x6645b889d48563 0x105435a8ba288db 0x35442e80670fae)) (q (w 0x11b47b78ead01ca 0x228c4f2857905a2 0xac449b88eb121a 0x6f40cc80830f9e) (w 0x2e40dd81a70362 0xee2033c0c702fa 0x46c6ad40838ee2 0x35ec04188d91356)))) (q (q (q (w 0x2a3205cc7cf0ee2 0x31e46f89b11606 0x1f6c85484ab16ed 0x1f3c1ce80fb062a) (w 0x2d4a08dc0670bee 0x339403a817da0fe 0x246c83189130cce 0x1f3c4068b070236)) (q (w 0x1f0403386190c2e 0x3ec425f8c048237 0x199c2028c2b1c5a 0x46c85888c920c2) (w 0x18642fb87510f82 0x1f3c033861720be 0x26aa05cc0b9018e 0x2e41c040c797a2))) (q (q (w 0x1eb404140b9818e 0x14c16388d28107 0xac604180c68237 0xee64e183151349) (w 0x4ca236d0251361 0x16f4029809b062a 0x274437941338f9e 0x4cc4dc8075207e)) (q (w 0x20ec5508ab308da 0x203466583b9140a 0x13ec16787c1203a 0x46c033861700a6) (w 0x2e415880c70f9e 0x31e18a8c6e8173 0x2e44ca83151365 0x2cfc2b28f288173))))))) (q (q (q (q (q (q (w 0x37146158e2d097e 0x24bc8548abb1336 0x1f0430c86170ea2 0x14c04387cf065a) (w 0x2e47b38067023a 0x46c19089c28237 0x2e408e8053010e 0x2e668480b905fa)) (q (w 0x1dc43bc87a9108d 0x152c468411b8f9e 0x230c1b88ca08267 0x4cc674820f1fe2) (w 0xac667483528267 0x4cc158831b1381 0x19c30c87cf0b7a 0x26e41b88dc48267))) (q (q (w 0x24cc4d98ecd1aea 0x19c2fb87510642 0xccc09942b18266 0x277a1a9c0b90562) (w 0x23221dcc8d3006a 0x2d84859446d98de 0x26c46044ed81c2 0x281441d8aa11566)) (q (w 0x28cc167858b116e 0x13b445d88c31e92 0x14c3a883b908da 0x19c30b87cf0b7a) (w 0x26e1a980b905ce 0x20ec5508ab316e9 0x162c6038a05071a 0xdc451982cf165e)))) (q (q (q (w 0x26cc6ba89cf1386 0x46c04d83211266 0x185c3e780530ea2 0x26e1a980b900ce) (w 0x13b44dc411b8636 0x1f3c08d88c11386 0xd4c05c80670c2e 0x279204dc09b0666)) (q (w 0x1f3c19088d9006a 0x26c05c89c90b7a 0x2e418d89c88173 0x18644ee409b8136) (w 0xc5485440b993be 0x31c464411b80ce 0x93a063c7cf0b7a 0x1f046158d23099a))) (q (q (w 0x31c29488c3093a 0x46c33380670c2e 0x1f0469140c78f9e 0x22521a9c9d511de) (w 0x1f046158d23099a 0xb44266902c8a97 0x10142a5890d1146 0x6c40d381bb06a6)) (q (w 0x13ec08d8667018e 0x66403386170f9e 0xac419083b8818f 0x26c3e785bd018e) (w 0x23046918802818f 0x35d47668b070cce 0x19c3a880c71366 0x2ffc16340c78136))))) (q (q (q (q (w 0x46e06387cf00a6 0x230c24e8ef31169 0xb9c1be846d09da 0x46c158c6170b7a) (w 0x31c3e780670136 0x24cc49489b28237 0x14c15882c70236 0x31c04d80670f9e)) (q (w 0x26cc519890a8237 0x21c0d383211266 0x14c063811b023a 0x42c2063c09b0f9e) (w 0x31a08dd0b70a52 0x33a446942b19a12 0x1f3c08d82b10266 0x26c06381bd00ce))) (q (q (w 0x185c2768b588237 0x46c1588f6305ce 0x1f3c06381bd036e 0x272204dc09b00ce) (w 0x2724131809b18c6 0x14a446c409b8136 0x1a7c36040c79442 0x8ac6728eef1ff6)) (q (w 0x2d4c16787c10106 0x42dc4a980b900ea 0x26c3e780670c2e 0x2cfc2ba84d28107) (w 0x30ac31a86c10936 0x364c33382cf0f82 0x16f4041852913aa 0x26c03386170f9e)))) (q (q (q (w 0x212c19690a88107 0x1f3c4a980b92162 0x46e041809b00ce 0x3712099c72d0a79) (w 0x1f047c2830704d2 0x42b430142699b26 0x9a40a042b189b2 0x19742f686e30de2)) (q (w 0x199c09984051e8a 0x16f427d80830236 0x26c03386170f9e 0x3bdc16789d48107) (w 0x185c7c48107172a 0x14a485e862f0466 0x11ac15c90ca8237 0x2e642238aa48267))) (q (q (w 0x2dac12d811501ae 0x5067c382330e4e 0x50415c86b7197d 0x212c7c18c31210a) (w 0x1c9c11982db060e 0x50408790ee8283 0x12ac2e185510266 0x43a4870883b13aa)) (q (w 0x27ac07781b10b16 0x212c7c388eb1186 0xb1c848837d1f22 0x14c27d87510236) (w 0x3e0c11980670c2e 0x20e3e7809b0106 0x19c04183272151 0x185c3e78075164e)))))) (q (q (q (q (q (w 0x19c4a990b70136 0x46c19990b08237 0x266a08dc08300ce 0x42aa099c083064e) (w 0x4ce04181330a52 0x2e447b5822b04a9 0x4cc1078f7106d2 0x185c3e7811b1b26)) (q (w 0x2e5208dc09b00ce 0x185c31790bd020e 0x42143578d768283 0x16ec12d8c731f56) (w 0x43c02780411862 0x3e1c7c18727172a 0x9a611982db13fa 0x9a406b8ff51dd9))) (q (q (w 0x22ea134d0910e4e 0x50429e82690666 0x13ec09990911f0e 0x19c30b85bd0e5a) (w 0x26c08d80830792 0x19747b340838f9e 0x343c51080c7080a 0x26c03386170f9e)) (q (w 0xe8c82940c78106 0x279403a811ba0aa 0x2884119861711b2 0x21c83289e48267) (w 0x1f3c0298133023a 0x19c4b180c70136 0x20c35040678106 0x21c19988d8810f)))) (q (q (q (w 0xa2a033c08300ce 0x183c0338f09178a 0x21e18f89be8107 0x20c04dc06714ad) (w 0x31e26f8be68107 0x20a099c10f061d 0x2ef436e4083978a 0x276c01a872d1e12)) (q (w 0x19c4678a5700ce 0x149446441418106 0x5060a082698a42 0xa2e4a7884b1b75) (w 0x276c145832d1341 0xa2e03381410106 0x264a1a9c251125d 0x212c4dc437d84da))) (q (q (w 0x47427d832106fa 0x504196835319ae 0x3c24145856d0106 0x2754145852100ce) (w 0x26c0a0c28b0a42 0x26e0a08a210a42 0x19c467806715f1 0xa2e07488c68283)) (q (w 0x3a0a0c2690281 0x502134c4b5097e 0x13fa04dc09b0666 0x3c207bc0f7083a) (w 0x6247f740f189b6 0x1efc0c4cd930ada 0x48e3e1812286fb 0xb3c6158e8f1bad))))) (q (q (q (q (w 0x276c31c86671e12 0x19e199806714ae 0x92e033837d0495 0x92c0ab8123219d) (w 0x26c0a080670ada 0x19e0a083330106 0x20e5c88cd31a89 0x26e204dc23d0265)) (q (w 0x1c9c64241238642 0x14ac51141338466 0x1eec3e089e68283 0x506033814082af) (w 0x2322125c0671445 0x266c0a080a70652 0x19c2918a228283 0x25ec197835e86fb))) (q (q (w 0x19c511852b1192 0x288c5bd81411442 0x22520a0c37d00ce 0x94a1afc1b7037e) (w 0x8345f782b7182e 0x1bc0e9800d00fa 0x182c133827283a7 0x1ba43a4874b1b3e)) (q (w 0x1edc3438e231cda 0x312c1f04267875a 0x8347e182f8856f 0x28c21bec2db0466) (w 0x144c51843b98a22 0x11b619689a6883b 0x28c224dc33313c1 0x3a465d449d8a1a)))) (q (q (q (w 0x11b466a849a89db 0x14518449b950a 0x208c16d8335130e 0x11b4521810d0226) (w 0x29f224dc9c50936 0x290c24d83b98772 0x126e521841d11aa 0x1ca453c8e451439)) (q (w 0x294c2918a308a97 0x152e2a58a810f2a 0x29f43cc849d14a5 0x1274521454b8a96) (w 0x91e12383e0893b 0x8cc0868ef71045 0x29e453682cf1d4e 0x2d8c39986170c32))) (q (q (w 0x298423786f9111a 0x3f2c48f8f710b22 0x261c4f081f11a7e 0x257438283350666) (w 0x290c1dc82db0e52 0x294c521854b11aa 0x152c23688d48a97 0x290c24d841d093a)) (q (w 0xee652183b9138a 0x156c20ec35b10fd 0xb3c15b446d8362 0x1f1c39a42b78456) (w 0x122c36d84fc8937 0x1f2479b449d9c02 0x142462884328a97 0x1834308830b0d12)))))))) (q (q (q (q (q (q (w 0xe6c11387fa8c07 0x1b9c63e42278e22 0xd84635439b8dc2 0x18d61518c688c0f) (w 0x27622b4c32d0ad1 0x267232ec9d700ce 0x14c16346738afe 0x28a42908a14858f)) (q (w 0x19ce03386728d43 0x1b7619983211365 0x1bce0dc81a5112d 0x1bcc48681a31145) (w 0x1d16028830e8347 0x1de633783750edd 0x1efe466832d1491 0x23b23e7c0671425))) (q (q (w 0x34009894b00ce 0x16c51a47d7802e 0x2efc03389ac80b7 0x34945e247db933a) (w 0x148c4b347fb8f86 0x335a401c94700ce 0x15b43e1884b04da 0x148c0338c2c84db)) (q (w 0x11f46988a7a901b 0x2f1416d83711096 0x1f0c43989a9016e 0x203440187fb03b6) (w 0x211e2968a129047 0x16f441187db1dfa 0x28da3edc80d1196 0x19ce4068673108e)))) (q (q (q (w 0xdc405b90931469 0x1f6c33988731352 0x200c3fd81db101a 0x62452346738f86) (w 0x2f14339850d0f86 0x252c1368a468313 0x14340c48673178a 0x145c20f8a368313)) (q (w 0x26a40868a7a84db 0x3ef413682db08fa 0x28a44a388cb0e52 0x1f0c3398bc50312) (w 0x6244a3805a8313 0x292430f8a3e80b7 0x149402d426d92fe 0x1e54547405b8312))) (q (q (w 0x1b343ae418980a6 0x159c063441f8eb2 0x10de2848436818f 0x11f626682cb0169) (w 0xe92339c73315b5 0x6d46de46cd86ea 0x86465187fe8eb3 0x56419f83868ebb)) (q (w 0x1f0e0828cc882b3 0xd2c1ab8b0f05e5 0x1f1c65547db85ce 0x200e31185f08ff7) (w 0x8e44af82ab1dc1 0xb84635480d84c2 0x211e78983e71047 0x152a430c0b70229))))) (q (q (q (q (w 0x11cc772454b83a2 0x1ac5ca447388a2 0x18bc11982591d6a 0x24360338a2a912b) (w 0x3fda494c64116bd 0x19ec361495397be 0x7dc0fd861092bf 0x267c033899c930f)) (q (w 0x3b61b780ec9353 0x20da4e8c2cf2039 0x4c501c8ed0a4e 0x28164b38017001a) (w 0x7ec0fb801312c1 0xc9c754892e92c3 0x20da521c1f503f2 0x2986009800d002e))) (q (q (w 0x3400b8a4311d9 0x2d843074a438026 0x5c521885c94db 0x183a521c013001a) (w 0x298453689570c66 0x4c006801710ba 0x7d40fc8ea892af 0x281452188ba94c3)) (q (w 0x1d0c3d48c929487 0x2a562488b2094db 0x7ec0fa8637170d 0x2aee2948836953f) (w 0x2bd645d85331285 0x282c521904720a1 0x4c00b800d15ea 0x2c0e671892e95eb)))) (q (q (q (w 0x7e457a8ce1125d 0xe2a0fcc8bb03ea 0x17ea1c5c1fb03ea 0x24da01fc5fd007e) (w 0xccc19685fb86a6 0xc1c1238bd295eb 0xfa123c2db1f96 0x2d341f4403f902a)) (q (w 0x3f2c7b8481587c6 0x2c9e03f8164960f 0x15442ad8ddd09f1 0x2d0e16d8e80967f) (w 0xcec13083b1070d 0x2d661188252968f 0xb6c66a804d18fd 0x374035837c96c3))) (q (q (w 0x3e1c317810710f6 0x1c143838a4d1482 0x41c7b4437d9296 0x2ea407f887a96cb) (w 0x81c848894b16ca 0x21ea5b2c2db1d52 0x79a5b3c0ff020e 0x24442188497022e)) (q (w 0xaa41558a4b1682 0x14a41398b4d1902 0xe3419d85b91996 0x17c59d89690cae) (w 0xbcc51e894b0462 0x293416d8ea9040e 0x3e1c520861916ca 0x3acc51f909116ce)))))) (q (q (q (q (q (w 0x222413b411781c2 0x21041e585e1092a 0x2024424884f1566 0x21dc436886b10ea) (w 0x1be43d287331902 0x245c0d686190bae 0x2d547d4838d1996 0x21ec3ea833f04e6)) (q (w 0x2d9c7c38a41022e 0x28fc1a58b65149a 0x3acc17981fd040e 0x28a40708ea92122) (w 0xf244fa894b147a 0xc9c4cf837d05b6 0xccc466831b137a 0x146446641178c1e))) (q (q (w 0x1a4a08bc1170666 0x187c399405d80ba 0x9de2958a3a83cf 0x3952154cbb91521) (w 0x17b21bec71d0f8e 0x143c51d43cb8cd2 0x26c410789908863 0x289a24ac32d066a)) (q (w 0x159c00744318862 0xc7c4e745198aee 0x20263cf8ec08caf 0x21ee595823110d1) (w 0xb6c4b78fcb060e 0x2cee6658db89113 0x2cec52e85cf1e4d 0x25bc27c8551151a)))) (q (q (q (w 0xd2c52680671526 0x2ba452e45cf9656 0x212443687330f3e 0x2dc2e783fd0bc6) (w 0x19c54986f70e12 0x175c85389ef149a 0x1b94535813314ee 0x173e4b78f851112)) (q (w 0x21a40208eb71519 0x66c44483030b9e 0x3e144f78903124e 0x26c4103820d1b62) (w 0xcd424a832d1322 0x28420cdc1fd12de 0x2f40b244958bb2 0x151c0a445cf816e))) (q (q (w 0x28ec218819a8293 0x2f7c43d419b8552 0x8347c28b55060a 0x66c0f19075040e) (w 0x66e1548a3b12de 0xaa40cd8321139d 0x66c19989ea8337 0x3b0c46f419b8552)) (q (w 0x31ac3e5419b8336 0xaa62ec880283c7 0x404a218c2cf04a9 0x18e436448038ce2) (w 0x116c2c0487b8cd2 0x162c6e0488988a2 0x11d479449918f2a 0x282535c5430932))))) (q (q (q (q (w 0x12d44d54ae9855a 0x2d9615582729683 0x3b825b3c4bd1e51 0x1426284880d18a6) (w 0x203625c84c31e51 0x2d925b9c34b2079 0xcec36486c7051a 0x1afc15e869e96cb)) (q (w 0x2dee1668b9696ef 0x3ca434788031765 0x1d2463588b90d8e 0xf825c5c92f0e96) (w 0x347c80d48239046 0x2ddc3644b9783aa 0x2e761a5899096ef 0x192a5d1c68b178d))) (q (q (w 0x38925dec6c90d0e 0x339483b4bbf897e 0x19a47914bd1857a 0x2f9e35c825c97c7) (w 0x13e25fbc50f1335 0x118410d8551005e 0x17c44d7865b0cd6 0x17dc2ee8f251e46)) (q (w 0x2ba25ffc6210bb2 0x13244d54ae9894e 0x6fc4ca4c059336 0x305e5a0899a980f) (w 0x2672615c2112151 0x266a1bfcc1706fe 0x11d42af8f290966 0x26c260bc99d0967)))) (q (w 0x22fa616c27b21d2 0x30b47524c3195c2 0x227c0da85c71076 0x1e7c2a8856711ce) (w 0xc2d9342 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,418872699906048006),(2,959366238378991749),(3,1842008532686258180),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,515044718533180521813973803150),(22,7674732831760427630725),(26,8265100717857529208985),(29,59488916131983744046680402108340305943),(30,77380661380308928101482672),(31,8053003013385211921342655961415758),(41,16979599447),(45,139103321989303),(46,62871558931741709610090631),(51,139102516093015),(65,77380587498728999716429986),(67,1008906380210077737),(68,547233879010451197975512285317),(73,77078356160951919358484642),(77,74357461157846294518292615),(79,7600914342913118437519),(83,1376296),(92,8486529200182671515712),(99,1148538315798208669),(117,6641530511650326749316),(118,524944914301482137382556942468),(120,12618104422856248205331),(123,12618036868861837647879),(126,8855153311844110745732),(139,117655865049153),(140,954848893111279751),(141,70126220802705890685010056),(145,109963377582105),(153,1040435979809628329),(156,75566055071188231870718099),(158,1135039056150732897),(160,1139527817136242775),(164,995397782834733202),(167,140754200355045),(171,1157564208629350464),(172,9298154414233064145051),(181,7564052382712339865754),(186,106390194929469984247898137),(187,314474552489265612859512143894),(190,5192893616968946733665959965696136),(191,6752256017037196951699),(192,67405731857672160349945996),(194,62871189992352237745176712),(196,9150166094738910617687),(198,67405731727066671241920652),(199,9445602259984048185489),(205,17047003262),(209,864777999537676313),(228,60452526669360483036020752),(233,6678482549341814923397),(241,5213208217849913501828722166472866),(243,113643749955258445950918697),(245,9408924951217222000800),(246,8781695141208258961583),(247,945889557894546081319138025494),(248,968374537145360519),(249,869295345141883030),(252,1335320),(258,59156568563266547544185103954687098884),(267,8707908163811694452869),(269,810742502202318980),(270,1026915284316102788),(271,1026919682362613892),(272,1026919682631049348),(275,2596462902913688551228471345864751),(276,72845197015620544095158408),(287,9187550532977523703905),(288,1035923583082487942),(289,1035927981531652230),(291,633899656173319997441145381026),(293,1139547059462406231),(295,711654512695975969),(296,139101174407331),(303,1769972931565568044),(305,131951596871735),(307,631423777865825845540898136226),(308,1085487370991116421),(310,9150611998933997396054),(311,5192925804921273132636621099106478),(312,115457138711704185628008527),(313,102266259734690),(315,139654688088190),(316,107598678058756990325727277),(317,9408924972110828724393),(325,64381978300462753186365464),(330,108203214755541699262930991),(331,1040457421293019305),(334,860289795288826018),(335,4868293345967529398097962876371080),(340,1121523316177797284),(344,63477573699765219608176427926284886103),(345,314470019275912684101796749334),(347,5192893603971444565228516766138525),(351,8892168410377017901201),(355,1139537711398584407),(363,1139547611097506005),(374,65894242622850078675615876),(382,105565196853273),(386,104465886920854),(390,99517413433477),(392,5756068777312087449624),(401,11274821685),(419,9445881518899099820187),(425,139101174259764),(431,702640713217089569),(434,5192923329041194462796328870584482),(437,12618104422856517148694),(446,1121528813735911607),(447,1139532215786831924),(448,12885426200),(450,1135012671898681500),(453,127558718431395),(456,115457101809195093984813111),(457,14905541226988472623148),(461,9113547359708362563741),(466,869299742987010207),(467,1148524020670759074),(476,7181353014),(481,116560446791705),(482,5152348602382944499075917903282326),(483,1144019320927789214),(485,8892375604550803497156),(486,959367336615452819),(493,16711843936),(498,106390194929469984248176671),(501,8590925891),(502,8523301078498788278405),(503,262474421489161483201370275844),(504,119860996194508),(505,77075699505508196780597405),(506,887298196832829572),(507,896305396087570564),(508,950348591616016516),(509,124804368744580),(511,32039854985043497856811012),(516,8560320698774204096645),(518,77380144799411770892746909),(521,954875284611965065),(522,6383334645262242160775),(523,1026937276964839556),(526,21270183535851542438757256938066804765),(527,14020102025498287898684),(528,32040297760945562395926534),(529,1085494517682479270),(534,9408879915220948394153),(536,8892375584755768672420),(537,963883583378350214),(538,1035941177416278150),(539,1035937878813892742),(540,1035945575865442438),(541,8707894637619850805385),(545,136353737285752),(551,15053020595190753755202),(553,923326993851793540),(555,68626101373407941757186014588191907927),(556,932334193106534532),(558,2039832),(559,986377388634980484),(560,14020097521899533074524),(561,77380661380295180246335647),(562,316950433490394291414177030221),(563,12987084341976450572320),(565,77380587593326032837787810),(566,2596457951153752739106107848630297),(567,14093889002893308944478),(568,628931877380093160382171701288),(569,5152328797761643523429053203087534),(572,136355548405785),(574,72845197002109745213046920),(586,8560329707622524969126),(589,1121531563320606913),(590,7261949424761318277198635013365830),(593,8117526774615043907717),(598,77380661294713593589498018),(599,1035925232349929606),(601,8302030245798962692148),(603,539803519761609985081052635269),(616,8892375571561427640456),(630,1031441424804364421),(634,8560320698775009263765),(635,9335137974922786513058),(639,1540282755446259734),(641,631422264494694302494345109649),(642,12618009843414641926169),(644,628946084066479757325248159910),(652,995412629462950021),(672,15495837029652341907482),(677,8892344059559316627615),(688,1139534415615656142),(692,100065759666229),(696,1040457422299799716),(701,1139543210634780829),(703,116558434082869),(714,12618104421206980812825),(715,1112516666678870180),(722,68009715161141307633746065),(727,8892371093253319286929),(731,633901773564580930594052513960),(732,1144037465621446814),(733,1071984270166769830),(743,6936696433976968110220),(746,77379554490089513994674333),(749,15436906723),(751,114852675792886373586264117),(754,9445818460256972906672),(757,67102504256082619969822873),(761,117108458594332),(765,139099160182836),(768,9408965504507206557855),(769,4990069519723467428917550370930854),(770,7674552683927042113669),(771,8892199942172083364002),(775,11275280449),(777,140204444623077),(781,13208364209366676987945),(791,1040432130579177619),(792,64381941429492603098791988),(794,1153027619224346784),(802,116560447348801),(803,945889557894546081318667804697),(808,1080974422830104713),(809,1085495618804547636),(810,106390195055573523063087129),(811,1144014369366941737),(812,69218419633349396719222920),(814,1139528366354800704),(817,1639370194458083372),(818,1639378441399271468),(825,13872528069060857757720),(826,71637304344289428509073540),(827,596759340149382546285063635079),(828,1135039063399170220),(829,1135037413527748780),(833,63478060477595707395899101495392059455),(834,1648386740299874350),(841,62870046294216368882516103),(842,9408884439714383716527),(845,131957436235919),(846,1144046262788145326),(847,1144045712428351662),(848,15101247574),(851,67103020796430335752749201),(853,77078097884012491241300130),(857,8855301950424768430248),(861,310373079172572900785306824303568136929312),(870,9334921801041160978591),(872,2596457950247058374395138585100320),(873,869294245831483545),(874,1540282755446104086),(878,105565331071001),(879,114852675792881974466060341),(889,711647910324084761),(906,314474553264218049226603929629),(917,63475357754257671850197139),(926,5172583969358076896419974768468118),(927,9076761960700511019160),(928,115457138711701986000478267),(930,74356280566225577106915463),(934,9076816018191502762162),(935,1144052860663316666),(938,940873120095352198417305010221),(940,309521583664748079433361104913),(942,8560320691626036068485),(956,9445872508950931841197),(957,13023977846617617973310),(965,1153061708313116862),(966,115457138711705833821421599),(971,9335137996365948010660),(979,33551602663459632861003820),(981,7139794463721548976614826339655711),(984,1148554809681158351),(988,631417429234187251788138356884),(991,1117010365533306933),(993,8523251546600475189401),(999,139101643677783),(1000,5172638446277990141194655717916862),(1001,1085495069048594558),(1002,959366236768223379),(1003,139102583545977),(1004,3547447),(1005,6678523079537558298685),(1006,77380144848953015792959657),(1007,3252501),(1011,3547417),(1012,3547421),(1013,3547423),(1014,3252517),(1015,3252519),(1016,269902967459890680502558244892),(1017,14352044320389790793794),(1018,1783483730447679532),(1019,315820256148460409418912161102249963167880),(1020,116560447348789),(1021,75264524470949539673817248),(1022,3416373),(1023,8560320698775009263749),(1024,3252537),(1025,77380144830927622167199917),(1028,2535600817613557656704287003770912),(1029,8560104494653659848837),(1030,8892344073304956895284),(1031,77077913344508114605703313),(1032,8265145769249180598430),(1033,14499618272979467206722),(1034,9445602263833949544608),(1035,8449626716386238996644),(1036,14794766178158820032578),(1037,3318097),(1038,14610298737421724516418),(1039,14942340130748496445506),(1040,1148557009375518910),(1041,633898145016045481903590367394),(1042,32039854998555396720312336),(1043,8560113505701406507143),(1044,756685010740740136),(1045,711649014467035166),(1047,3449175),(1048,1031424932129906845),(1049,3514711),(1051,109960961769604),(1052,954852191243387012),(1056,3514721),(1057,103366241001619),(1059,348490022376541597985392620583243331420320),(1060,3416421),(1061,76473450290564168848580770),(1062,99516071190662),(1063,3383655),(1064,1031423832416821381),(1065,1148518522240098454),(1066,2941239),(1068,2990417),(1070,864771401797632064),(1072,7895918115861831000198),(1073,76169411045732989051043988),(1074,124826092412252981700476978),(1075,1134987379439861884),(1076,1143994578694602878),(1079,4686036011203080978492),(1080,77380144655277888233537695),(1081,1139516820879220884),(1084,131951194325124),(1085,77380144817418472820965545),(1087,2596457951153752739106110466129952),(1088,819735405523927094),(1091,968374537145335958),(1092,1135030266232430748),(1098,70126220757662197494333593),(1100,8560104498502420471974),(1101,657604719426961424),(1106,14093884498192089227295),(1111,9408924968811890991249),(1116,77380661380308926490812592),(1122,8301958157414907936913),(1123,684627416702812184),(1131,77077913403056559163367583),(1142,116558031536260),(1150,631423777865780788651822932125),(1158,1139533859148005463),(1160,1139511323186667673),(1172,9187564022331767816328),(1173,2596440612436604691931938576138262),(1174,8560081978854747472005),(1176,9408924951217087725728),(1178,1148554810687889640),(1180,140204444623017),(1181,1008886589873487968),(1182,9335083936124767641736),(1183,810728206269186100),(1184,70126147164364328548991125),(1186,77380661420846272550281435),(1188,14093884498193632993367),(1190,140204444549313),(1192,1008928926440464542),(1193,7121258459653295325332),(1194,9076883578782177681577),(1195,864780748921446502),(1196,58337607564905675761115289),(1197,1031430430090764457),(1199,5111763979158803083382923770331308),(1200,9076843046386605293731),(1202,5030592243528567645568295047970964),(1204,6752269527285920596103),(1206,8449599694789079015572),(1209,869295344537821337),(1210,316950433342788808128812285974),(1211,1013429776952729733),(1212,38386973832971928358608918),(1217,69218862422772157221511304),(1218,1035953269896061033),(1219,1108013067185733795),(1220,14093884498194371297374),(1224,314474553190431071833931874336),(1228,2596462902913983667603504900849696),(1236,1139528365549494324),(1242,1491011),(1243,77078356084364336608592032),(1251,6752310062980900307046),(1256,1085495066498506915),(1257,109963377025049),(1265,113647291869737134771208245),(1271,9371770235597569949822),(1273,1026930677478531177),(1275,8412530547011919970441),(1277,1117012568181407864),(1278,1040435979809603750),(1279,9224412492627606724791),(1280,9408924972108949561510),(1281,136898996650116),(1282,1335416),(1283,628947896754016712991752577177),(1285,1116972980930379896),(1286,9150409303414520447096),(1288,8560329705973257527462),(1295,67704494910301063121977368),(1305,76473450290563068531589279),(1313,12886237208),(1314,77378373745326065670439072),(1322,7121127828872801714200),(1327,8486511172590022500448),(1328,117110136397977),(1329,76473819180408546650243222),(1333,1004424226965717044),(1334,1148557009375502524),(1335,74357498236005667501957255),(1341,9076667379610442629270),(1343,37887460537405815708595513796095877268),(1345,9335065917328211706009),(1347,115457138711701986000461855),(1354,2150170653798176453410861072367660),(1355,1107989974220185750),(1356,846776247090651269),(1357,115457138711705835902058558),(1358,14093884498192760234015),(1359,1085493418573504675),(1360,3383639),(1361,3416445),(1362,1022438075987951764),(1363,2596457951153752788647355769126944),(1364,316950433490380778416003194912),(1365,1071984270166614182),(1366,8560329705973257527465),(1367,58492847021112349011222389082873757761),(1368,544759509646406076895413289100),(1369,3383679),(1370,21270224108100204141402147512174231612),(1371,2596462903820604222816333502840863),(1372,56826191963905616159858828),(1373,959350843068432516),(1374,871546361242029281760380190749),(1375,574474002033391393988452622470),(1376,108203214782563847118823494),(1377,16711581748),(1378,12080578612),(1379,136902688112704),(1380,16711680064),(1381,12885884992),(1382,16711843993),(1383,2039961),(1384,16644251768),(1385,1253496),(1386,136902687784984),(1387,9445881522746383933623),(1388,10201530392),(1389,983064),(1390,8053850136),(1391,110512999440436),(1392,12080848948),(1393,14130782487742193238120),(1394,1148557007965921468),(1395,274854729019115366590001463342),(1396,131402243891334),(1397,631425893485965129097560735903),(1398,1148557007965921461),(1399,2596440612436604691929739217338390),(1400,2596462902913983726151949458571296),(1401,106389936675054051356319776),(1402,139099160649753),(1403,123158792446048),(1404,1253472),(1405,1843353),(1406,123709420675158),(1407,12886155328),(1408,1130524467044843668),(1409,10939998260),(1410,881479806750249125659288428580),(1411,74357387384380798763606178),(1412,9371657643955940237345),(1413,8486529217774857560160),(1414,623994323909329235074650570885),(1415,84122639171612),(1416,959367338091905181),(1417,954869236693827710),(1418,9445818439364976648352),(1419,109961431654452),(1420,1116976830227611700),(1421,9445872508951536042172),(1422,1153060608666992819),(1423,131951664209972),(1424,262470492037476332793191841836),(1425,9408924976506190790818),(1426,846776247694762153),(1427,56825896815999337094086801),(1428,115457138711697587953852447),(1429,117110606307475),(1430,316941969976562748141802356758),(1431,9445818439365111021737),(1432,631407152995754114171500994708),(1433,9445872513898734166197),(1434,9445881489758954447001),(1435,711647912471830561),(1436,1148524020133937302),(1437,42207329693053096232790216436955447328),(1438,869295344739147911),(1439,527425932573040667241065750621),(1440,941366135064264756),(1441,9408965501757622247605),(1442,139654620700759),(1443,9408974489714014150812),(1444,86321931657268),(1445,103366375415956),(1446,105015844151461),(1447,10268639318),(1448,69822882498114117493244036),(1449,8892235973167320187016),(1450,855784546259771542),(1451,1148522920622260386),(1452,6752301057431852613767),(1453,954851641957023808),(1454,7895931627206777421888),(1455,8892375584755768656008),(1456,1148524020133961863),(1457,3449209),(1458,633898146454972586095898132642),(1459,72845824353562029527801908),(1460,140198672515126),(1461,1040442026653720711),(1462,1144045712428294318),(1463,8560158544446727987336),(1464,72845197011121893276901521),(1465,5192905994554511962463922591957053),(1466,945889557894546072522575036438),(1467,5192925804921273141655915116216513),(1468,123709353558040),(1469,8560158537849054044293),(1470,14020097521897922011165),(1471,141303956013249),(1472,72845455256526777146785932),(1473,314470321470415540720478142508),(1474,316948316947818711234459721753),(1475,8560320698775009566884),(1476,711652310518341665),(1477,42540468501084985170998721322782457908),(1478,9445881522749001547998),(1479,100617461989524),(1480,1139514621721690274),(1481,16711852056),(1482,574474000446768720772995268740),(1483,77380661164105355031191705),(1484,9224480046622218576019),(1485,117110203424822),(1486,467979722856854997704817434656),(1487,1148541615004549255),(1488,76775866208404963610247316),(1489,5192920853160968421677524556570796),(1490,9445818460804647592017),(1491,6752192961144049352728),(1492,9408663730893022838934),(1493,9335160511064878760114),(1494,77380144655275139454468253),(1495,1026924081684324520),(1496,12655042948649678766112),(1497,1148555905367113890),(1498,77380587593332631719485585),(1499,8265100717856723771444),(1500,17047691390),(1501,77378373745318368619258013),(1502,348491517900040971826519837403558551355560),(1503,77380144830940816575373488),(1504,1153061709319733421),(1505,1153027620096827559),(1506,1843368),(1507,633901471333153050184327233708),(1508,4503148070659668846165739286274198),(1509,114854926309179113775988828),(1510,9076816018191838306482),(1511,8892402627796626964589),(1512,77380587593330981445443746),(1513,103366375415972),(1514,105561169666073),(1515,77077581330114941900103842),(1516,114856697196610189892943964),(1517,1031427681043259565),(1518,21270183535851542438757256938536558621),(1519,869298644079460514),(1520,109963376926745),(1521,1085494519158907076),(1522,851279847053607069),(1523,72846525433422369961312392),(1524,103366375415941),(1525,99517749108884),(1526,1144050660901134433),(1527,6678505071188846551193),(1528,864776896871931929),(1529,7121289989798958989471),(1530,9408695262138332397718),(1531,118211795648564),(1532,1540314091997552710),(1533,1107986125795016767),(1534,58337681405923517195919520),(1535,4237469658308633759085179800585448030102036532),(1536,9224227824150620070042),(1537,316951037030912844150103130144),(1538,123709085351988),(1539,7084360425567198388241),(1540,131951596871733),(1541,136903493484630),(1542,16712073429),(1543,9408947493956987871391),(1544,8523260544995784310824),(1545,316950433490362762365474431005),(1546,74357424264358147300638888),(1547,1013431426220458036),(1548,5192923331761425220952177470046368),(1549,77682044068785470445920391),(1550,954849988260061207),(1551,9445818464106941358256),(1552,113260906135695),(1553,963859941059395735),(1554,77378373754332164943773841),(1555,8523422693281852891271),(1556,959370086871089305),(1557,569506825968900248744447778868),(1558,12103674474562811916548115739216300941298550357763104541638708),(1559,1843241),(1560,12080021528),(1561,1121523316177813670),(1562,963857191877664901),(1563,139652272169086),(1564,66497856833787026402869393),(1565,136901412257846),(1566,9150553435095270719608),(1568,16644841592),(1569,16711950536),(1570,2040033),(1571,869298644079460476),(1572,954849988259815447),(1573,869298643609600157),(1574,12987070831177568362525),(1575,77379554359460933263442077),(1576,1107994922022486151),(1577,1144046262788087982),(1578,532533),(1579,136354542985336),(1581,995397782700515474),(1582,1040432131183337631),(1583,15100477464),(1584,77378373722804218773110941),(1586,16712016084),(1587,609136019573621941037767655577),(1589,1085473625552068770),(1590,9408969986663605567636),(1592,77380144655277889642840224),(1594,15100739608),(1595,316949224343213744051458818070),(1597,9335174025162362724533),(1598,75564874335441879278280861),(1599,1148524020133937318),(1600,4686036011203080994878),(1601,846776247694581907),(1603,103366240837765),(1604,8523251546600475107475),(1605,116560447348777),(1606,74961223055333516502269993),(1607,1035937873579024425),(1608,123707273191478),(1610,1135023662987993209),(1611,77379554490085665703985309),(1612,9076843046387410083975),(1613,77380587377131808972079252),(1614,5213094309532466471032427897823368),(1615,77380661366797577248817318),(1616,124807187701924),(1617,124806717800596),(1618,77380661420849018577494191),(1619,77380144857962415681773744),(1620,1067447680156934276),(1621,77380144655275140729553056),(1622,1080989266169765993),(1623,1040432131183132807),(1624,9445818439364506919072),(1625,115457101809206639528230974),(1626,4503148070054836992469201363058833),(1627,7748727258272121534191325956792342),(1628,9298023808193663434908),(1629,1031423832416747653),(1630,1108016912255041711),(1632,1107986125795221654),(1633,1148522920622260288),(1634,74356280534697629862477956),(1635,1040435979809603759),(1636,1040435979809628310),(1637,1144031963700273247),(1638,136352328237097),(1639,9408663735841026490518),(1640,8855301943827497287845),(1642,1148524020133961878),(1643,77380587593326033643094178),(1644,77078097884015240020369570),(1645,6494006103054195196039),(1646,1116992773347541033),(1650,1139516821281816738),(1651,1135011022027219100),(1652,9335137994713458876569),(1654,136351657132073),(1655,136351522816152),(1656,136349642825769),(1657,136904298397720),(1658,1135017065918177345),(1659,633902378211998707192077582498),(1660,1148518522441425049),(1661,633902378211913112409670434975),(1662,125355601207437),(1663,1121500773102297238),(1664,140754200363191),(1665,135802303979668),(1666,9408663734191759048854),(1667,125358553636981),(1668,100067638714433),(1669,4686035998005518393373),(1670,824258248953725061),(1671,1080990369707925609),(1672,138553766912117),(1674,9408924972107942928520),(1675,9408924972107674493094),(1676,6752319063033396625460),(1677,2251609936497299083896645445173292),(1680,9445881516150320775343),(1682,77380587377132908953485472),(1683,136353804632183),(1684,1008889887535661109),(1685,103366241173637),(1687,564567155771003225575670390932),(1690,77380587534779238151790760),(1691,869291495843684413),(1692,7822234725107067043972),(1693,1116992771199508505),(1694,981897982155882520),(1695,968380035039142047),(1697,9445881522747390746814),(1698,77380587498728999716487330),(1699,62871780364728738858016908),(1700,1148557007630377119),(1701,1026918033095172228),(1702,9445881522749269713084),(1704,981897982156210240),(1706,1148557008100139191),(1707,77077913200374231879385247),(1708,5172611206156221633643797888123037),(1710,77078356138419626764943519),(1713,114852675792886372512522269),(1714,1148557009039663292),(1715,77380661434355418943291554),(1716,9408979023553701462238),(1717,9445881522747390484639),(1718,77077913330981370322133154),(1719,107598678076773038438522948),(1720,1139516820879220900),(1721,9445881489759759950000),(1724,9335137994714801275044),(1726,141295700901952),(1727,9445881516150925017278),(1728,72846340826363998915141768),(1729,7748752017072907259828267026866208),(1730,108312969494662),(1731,74357461157846294518423702),(1732,9445881516149314166943),(1733,968378385771700374),(1734,76170185763930494244798588),(1735,1135012667871666273),(1738,9445881522748665594029),(1739,77078356138407532808282274),(1740,72845418376549429549342860),(1741,9335061429123894853728),(1742,269902968788186869195566759980),(1743,8892375605650314944687),(1744,1148557009375109293),(1745,981902380337037398),(1746,9445602263833748308143),(1747,9445602263833748308127),(1748,9408947493957323702462),(1750,77380587633858430155210914),(1751,77078097884006443927306402),(1752,959372835784401053),(1753,9150670547930928717944),(1754,1130528863346401448),(1756,309521583664748079435978604576),(1757,1008906380210077721),(1758,309521583664748079433361129501),(1759,633901773896662832675353378978),(1761,314474553190431071832119705631),(1762,633901773564567404400195633314),(1763,1085495614643568664),(1764,633902378211998707190869541023),(1765,119688342092277903713206338),(1768,16712073240),(1769,12617949347),(1770,138000857333908),(1772,2596440612436530882432694040633366),(1773,9076883578784056991945),(1774,959366236432547868),(1775,9445687834975312003088),(1776,106115020120092),(1777,72845455265533976401526924),(1778,131956026753228),(1779,124826313813717562738720830),(1780,633902378359595187678180262094),(1781,4523492377869821477881241731743884),(1783,115457138711705835902189662),(1784,66498484090639526938181777),(1785,77380661420849022000152751),(1786,9445881522748665798861),(1787,72845455265533977341075596),(1788,136352327729205),(1789,7859128224801036189853),(1793,77078356160951919358419106),(1794,7674638256168252850309),(1796,900805695770468445),(1797,74960817064825511073480744),(1798,114852675792889672121196597),(1799,981886983952621719),(1800,9445881521099398504670),(1801,5192928280800834982871931223793817),(1802,7859218307238809895077),(1803,1035937876733272169),(1804,1035950524204638342),(1808,9335137974922383736992),(1809,9408924972108614082722),(1812,1031444175731146949),(1813,9445881516150522241214),(1815,70126147096801536703266948),(1816,633901773380077451713015414940),(1817,2596457949339663019897466743390240),(1818,9408978994412750389408),(1819,135802303979684),(1820,8892235973167320187033),(1821,136903493419072),(1822,174245343444566197243692767159547836235798),(1823,9408924951216752156825),(1824,8892362075606959333524),(1825,8412530547011919970436),(1828,990912328840544404),(1830,2596448045819607004783098634829855),(1831,8892375604550803300525),(1832,140754200436967),(1834,1153058410315260133),(1835,1153058409979240617),(1836,52896666541324006669254792),(1837,115457138711705834291388478),(1838,1139547611097129129),(1839,8707908163812835532964),(1840,1040457421158785193),(1841,9187519006128649724039),(1842,1121500773102297223),(1844,37222603058978762911321896711393214600),(1845,136354877857879),(1847,574473397570472581674774593668),(1848,114852675801898521180602428),(1849,77380144857964063808102545),(1853,66498041337256560517398676),(1855,77380144857966262831538351),(1857,1135026966690889852),(1859,9408852908469007302810),(1860,1153061706366836926),(1866,1116976278525108277),(1867,1040442026183917703),(1868,548888),(1869,8560329682331811217544),(1870,1148557009375502556),(1871,1139547611433148648),(1872,1148524020133838998),(1873,5030592243528567605032049909596305),(1874,100067638714420),(1875,1040432131183288470),(1876,959366238378950809),(1877,9335011874132817518745),(1878,77380587593326032367927453),(1879,9408663734191356371094),(1880,9445872506202622533789),(1881,1031424932129874068),(1884,4888650045273936086626141507813508),(1886,2596457951153752739106108653961245),(1887,1031424932129742981),(1888,2596448046424512667976128757628960),(1890,9076667379610442653865),(1891,1148538315932745878),(1892,4320673239637131629404750017790012),(1893,35394955179117357827789532444312412264),(1894,8486529194685113376822),(1895,314474553190431054238054604829),(1896,77380144830928721678827695),(1897,75264524646572878884945944),(1898,136350717378613),(1899,21104030009139818081447655068085469228),(1900,869296994543542434),(1903,38388007003775639711350813),(1904,8781695141205171814550),(1905,76775645023141754001875113),(1907,77380144857960215047700649),(1908,8892402627796626940069),(1909,1008926177124515936),(1910,9334867748498441519252),(1914,571989053166296435671879008280),(1915,1044931881915957381),(1917,139653412757623),(1919,71939646596761015184359593),(1921,77078245444448234050519202),(1923,1022421581635739802),(1925,106390195064580722184085584),(1926,135252682399907),(1927,135802303979653),(1928,851282595832701090),(1929,74357424264358147099312296),(1932,963883583378350217),(1933,9445881521098123124919),(1934,77380587377136757714043042),(1936,77380587593330983257538729),(1937,1085497268072390852),(1939,72846082535909922618753184),(1940,981897982156111924),(1941,855784545857036423),(1942,54709649410832983379918876),(1945,77078356169959117942071416),(1946,1080952431925788700),(1948,141304358510688),(1949,58337644489923968843964578),(1950,9408978994411810865312),(1951,1085493419445690537),(1952,12148039828),(1954,1085493417432424617),(1955,340314438359882919903246314669556295221398),(1958,9408979020801700700329),(1962,1085478022457639057),(1963,8560320667435773526149),(1964,5756032705080064180249),(1965,633902378470167539337812926622),(1967,107598678058758090038738980),(1970,100065759666241),(1976,1031427681043259561),(1977,860288145685758111),(1980,981897982155915292),(1981,67706081564503874487107636),(1982,6678405983748827086872),(1984,1116992773347541045),(1986,869299743725289634),(1987,1040432131384615062),(1988,596756922297743321426036015254),(1990,45944641940083268456448024),(1991,1040435979809603753),(1993,8523413686082799534249),(1995,619027450555899340452879679642),(1996,6235720160275651002503),(1997,77380587498735597725696160),(1998,72845197092194383754756231),(2000,1040432131384664214),(2001,8264965591174996852832),(2003,7379458821943284801670),(2004,824254950418931862),(2007,8892344059559316570269),(2009,574473093752453557095543177385),(2010,70125372315538792245166215),(2012,76775681952659249403863214),(2013,116011228913830),(2015,100616253898804),(2016,9150409306713055330424),(2018,314474553190431071832119697437),(2019,76775866167871466177216660),(2020,2251617368972795316747496375877660),(2021,74356059200793093166407842),(2022,1121528813467394217),(2023,58035486812987758201766036),(2025,116561118437429),(2026,4706088545150464936051577227116678),(2028,9150301217023463555192),(2029,74357830281905344559308966),(2030,9150598490336890331256),(2031,8892375574860163776647),(2032,9150598493085333971064),(2037,9408956492908697215096),(2038,9150337241971252297848),(2041,74659729681894429093699748),(2044,815247201408360596),(2047,77078171670992086292332664),(2048,74960153085638142573183096),(2049,1085493418036633764),(2050,4990069519723467428909853051265186),(2051,1035927981732978822),(2052,9297983259302731743356),(2053,8781695141205641715881),(2054,8523427186985137373320),(2055,131953610522745),(2056,8523220018653901873302),(2058,1153058409173934249),(2059,900820541056934020),(2060,126456051982423),(2062,127555161366691),(2072,136352327180313),(2073,1148554809747972279),(2075,11274723353),(2076,9076622340864584360083),(2078,5192905994554511962466671706652840),(2080,315819258963730341326010331354719684100248),(2083,12953395363),(2085,7416311777694326096007),(2086,70125113998060368868745369),(2087,8412724196295184293984),(2088,11275280437),(2090,8560158547195238596744),(2091,1139540463332327612),(2092,8412471985919958523928),(2093,8412526037911579992116),(2103,4706014257261873500687430625394825),(2105,1116998268757663769),(2106,1144006672785547289),(2108,136904231788640),(2112,77380144848956864553672879),(2113,8264843959344669401113),(2117,68009751991577410062631048),(2120,959367338091946117),(2123,67103463518288104782012566),(2124,702645111263600673),(2126,8412471989218493407262),(2127,8486258962214796730392),(2129,9371981909726180876393),(2130,124807321936022),(2132,8486529193585601749044),(2133,98966248038465),(2136,8486529178192438960152),(2138,1035937873579024485),(2139,1035953272043544681),(2140,65894058146376852752597022),(2141,4888635188481643205678709427503273),(2143,124809201172684),(2150,16711942240),(2151,123709353787444),(2152,135252212474006),(2155,557121078272726585324201902213),(2156,67103020796430335752716433),(2158,71637415128336662732808358),(2159,9335169515514951745656),(2160,38552297525415787204962147683482730518),(2161,515045625670267095502954946705),(2163,16711598134),(2164,8377209640308586653792294803349591),(2166,42540427911504256113344858334688518306),(2168,896320791733649543),(2169,864790094703173684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264c87482671361 0x2b8445f82fd0642 0x185c4978c2d0dc6 0x227c0da85c71076) (w 0x239c4cd89ab099a 0x1e7c25585510ace 0x305c4d0837f135e 0x30b64ce8bf7133e)) (q (w 0x1c9c1338bff1361 0x183c6768405132a 0x2a8c616897120b6 0x227c0da85c7107a) (w 0x12ac49789ab099a 0x1e7c30b872d0aa2 0x305c4d0837f135e 0x159c47384df1336))) (q (q (w 0x1c8c6d74bff933a 0x2cb407790a4985b 0x252432d85f90bda 0x30b44d8858b08c2) (w 0x3d1430b892f1f0a 0x20f4551861d12e2 0x1e7c2e3883b1566 0x267c4d084051d4a)) (q (w 0x2b848554b2d97ee 0x6d45968995187f 0x42a44d584cd113e 0x159c4738bff134a) (w 0x26bc53585510956 0x267460b89a106fe 0x2d047944b2d9336 0x2cb623a899b165a)))) (q (q (q (w 0x22fa5a0c7b71c21 0x159c47381b10a26 0x227c0dd88be97ff 0x2ffc79485af0a26) (w 0x21042df85911212 0x1c143998ec110ea 0x1bdc23a85510956 0x26843cf89ab165a)) (q (w 0x26741bf89af180a 0x33bc316860a8b5f 0x22fc17e8b410dd2 0x1cb453584970a26) (w 0x26c4343899d0e4a 0x3452392c9ab0b5e 0x183c8558d0900de 0x134c2a28b41132a))) (q (q (w 0x16bc4d887251e52 0x11d4535899d0a1e 0x26522d7cc051356 0x15144738b41036e) (w 0x301c44f47258ace 0x3ca42c084bd11fa 0x162c4d8871f0e4a 0x242443a88410b7e)) (q (w 0x39344ce87331d82 0x24bc2d7899f0e12 0x11d453585510956 0x1e7c4d58b2d0dee) (w 0xdfc4d78c051342 0x12ce25989a0897b 0x227c4d081bb1011 0x22fc4d584cd0992))))) (q (q (q (q (w 0x1bdc2a884ab0a3a 0x1c1c596837f135e 0x16be4cd84bd134a 0x227c47380c716cd) (w 0x39340df81b71212 0x11d42a884ab1d82 0x12f44d287070dee 0x2cb42d7899f133a)) (q (w 0xdfc4d787a11356 0x20262af880c8e4b 0x1edc3c586b107cd 0x66448489950766) (w 0x1e7c7608e4d0e4a 0x12ac4d588091342 0x26bc37b8a6b0aa2 0x12f44d2870706fe))) (q (q (w 0x2cb42d7899f133a 0x210478584b28d63 0x26c43c9873310ea 0x16bc4cf899d0d62) (w 0x2cb425e89a50e0e 0x12ac1bf89af0dee 0x19ac791437f8aa2 0x96c13f8bd68967)) (q (w 0x43a41198e9b1362 0x2fdc4ce44bd925e 0x26b4358c9a90b5f 0x1f045e847259586) (w 0x26b428789a89013 0x8a406c99d1586 0x8e15d81cd012a 0x39ca15dc7211ad1)))) (q (q (q (w 0x26b2535c4cd0c86 0xaea596cac30c1e 0x1dda15dc68d0b5a 0x3f244c445ad8d06) (w 0xce45518ab30ea6 0x3204437886d10d6 0x1a0e38287390e66 0xe34190900b1325)) (q (w 0x2acc4c48a9b0cfa 0x26aa5b3c7051076 0x1edc34f4bd196a6 0x36ba5ffc6c30d92) (w 0x4341854c058e42 0x268a603c72905c6 0x7c4d1c96d0bc6 0x24fc09080d50006))) (q (q (w 0x3dc1f7801d00ae 0x26741188233134a 0x266c2a884ff134e 0x33401089a28007) (w 0x7f449f812101aa 0x95477b805500c6 0x190c3ef800316a6 0x12242a8899b103a)) (q (w 0x13fc2e285c308ce 0x1f9c4248aa11082 0x267426b86db09b6 0x21dc436886b10ea) (w 0x269c4cb873318ee 0x52c5628709059e 0x3d44978faf1342 0x3e3c1eb86c88007)))))) (q (q (q (q (q (w 0x3544b690a921ba 0x18c49f82e309c2 0x170c25585511336 0x26840cc8ac50b8a) (w 0x3bdc12d892f1f5e 0x7a200fc617059e 0x43a431789b1075a 0x25b40bf90a91f1e)) (q (w 0x185c17184e101aa 0x862de8bf7133e 0x1b412c84bd1855 0x267c30b8021127e) (w 0x43ca010c99b17ee 0x26ac0318b530a52 0x260a010c0211336 0x26c20bfc063084a))) (q (q (w 0xb3c36186470d1a 0x26944d5865b0bf2 0x106436c8495154e 0x2424282858d170a) (w 0x66437b82fd038a 0x10963cf87090c2e 0x109445f85291335 0x266a212cbf7133e)) (q (w 0x109485489ab0846 0xdfc2bb85671e52 0x2a8455980210aa2 0x3d5a010c79f1076) (w 0x844ce437f80da 0x35427c402182ea 0x2674212c40509c2 0x301c4cf80210aa2)))) (q (q (q (w 0x26bc30b837f127e 0x7c4ce4021901a 0x99c4d8859116ce 0x24bc85489ab0e4e) (w 0x76c4d081c51212 0x18c5e8401f8c2e 0x2684051801f0042 0x26bc0e2890903b6)) (q (w 0x196c553401f901a 0x10144b685ed0aa2 0x164453d80b7133a 0x26c437086eb0e6e) (w 0x4dc3db83491e0e 0x3e1413982e3056e 0x26bc108820b127e 0x8ac6258231101a))) (q (q (w 0x3e147cb4021925e 0x205c7a281550dd2 0x101427080d512da 0x24fc4ce82e31896) (w 0xb3c010825d00da 0x8ac11990a91356 0x664497801f0462 0x76c4d081c51212)) (q (w 0x1cc44cd801f8c2e 0xbf43968cef0e5e 0x8645f83211326 0x1e7c4ba80031355) (w 0x163407a89af0dee 0x4de4cf89a90e12 0x5560ee82d30169 0x1b0a15bc0e50c61))))) (q (q (q (q (w 0x6c4341437f8c72 0x21d442085c3037a 0x1e6438286f70e66 0x2c841aa83a0892b) (w 0x1ddc6f782990e82 0xd5640f88070e72 0xf7a25ec55b0929 0x37dc62546319896)) (q (w 0x24bc15b80810302 0x1bdc7384181839a 0x191e3a48de8839b 0x37d2375c7b71afd) (w 0xaac5c6472f8f52 0x1cc63a187891b5a 0x2c8c78147418f52 0x1e5437f841c8fbf))) (q (q (w 0xa7220ec7390ab6 0x158439843438686 0x28a415d85a10e42 0x28ec5158a3500a6) (w 0x1e843cd87a51472 0x25922b0c791128e 0x122424e48078396 0x41c07f88ec893b)) (q (w 0x341c30c8732902f 0xa0414e4877945a 0x1c1c43b42818676 0x176260805c853b) (w 0x257a260c1b71d79 0x255485d8451092e 0x8fc3788dfb0572 0x1c6c29386410a22)))) (q (q (q (w 0x19cc30c8ada892f 0x2d8c38786fd0f2a 0x1bc2684673911a 0x13f436d803a89a3) (w 0xee4278aa109fe 0x10a6393842914dd 0xc3a273c4e70e99 0x1c9c11c81ed0556)) (q (w 0x1b6e19d8b4a83db 0x2ec36d80c11991 0xd146448b4a8177 0x1c9c05d86f50682) (w 0xbc205dc2db0bb2 0x9cc10a85ef051a 0x5c16d85d90472 0xb6c81c46db8176))) (q (q (w 0xbda3a6c7270db6 0x21de10a85ef051a 0x1d3443b8cbd04e5 0x5c05d86db0c1a) (w 0x2ee16d85d90e4e 0x86420489411975 0x250421483f48db7 0x85443b85f10062)) (q (w 0x1d3605d82db0bb2 0x1c9c11e8c511421 0x2ec47682db0bb2 0x1b6e16d85d90db6) (w 0x257e4b18a9f12c1 0x137c71483cb0029 0x13c18783450dea 0x9cc16d86090866))))))) (q (q (q (q (q (q (w 0x257c2ec8d9f1c9e 0xd1634487270db6 0xf2e2f887ff07e9 0x18261e58219106d) (w 0x2ec1a28611047a 0x1c9c36d895f0bb2 0xfdc10c83ca868b 0x1764306860b047a)) (q (w 0x1c9c36d895f0176 0xf2c10c88788c1b 0x21dc27785f08797 0x1dfc5ab86f5042a) (w 0x13c0f6830f18a6 0x17641e5823d1422 0x1b6c4af80bb05b6 0x231a0f6c60d0e4e))) (q (q (w 0x34045058529066a 0x2e542f688290d46 0xd142148409080a 0x1b6c4af860d03da) (w 0x7b605d85d90e4e 0x2ec30443458a1e 0xd144a183450bb2 0x1c9c2178a6e868b)) (q (w 0xda434486788797 0x103c17b85ef001e 0x17641fa80311b0a 0x17c410c88ec86d3) (w 0x1d341398bcd06d2 0x184430589870472 0xd1405d82db0e4e 0xda62ec81ed0796)))) (q (q (q (w 0x8e47ed875f0cf1 0x2f3427182730dea 0x250420782f7001e 0xfdc10c85f10bde) (w 0x2ec16d87270e9a 0x109c2ec83cb068a 0x2ee0f683690856 0x340fa838b1cdd)) (q (w 0xd141b484270176 0x2ee2ec81ed0796 0x422a0f6c4e31755 0x18845104345898a) (w 0x22d205dc0bb0c4a 0x116c34e436986ae 0x1c9c04d438b8e9e 0x2a2419a88d88137))) (q (q (w 0x3e145ef8bda8797 0x236c30788c28813 0x109e0338a14881f 0x32ba215c1a511c1) (w 0x34145d0442f820e 0x21e2271c2db17d6 0x2462277c0d301c6 0x17b2304c8ab0352)) (q (w 0x19d4154460d9c52 0x188c2ec8e290c1a 0x18961708b4c8c1b 0x281a145c0d70515) (w 0x1014259467599f2 0x1a2619c87f08967 0x24ba351c1cb07bd 0xc844638a61062a))))) (q (q (q (q (w 0x3400b87711626 0xeb41d389330026 0x7660ec880e8db7 0x1d3672d82991bdd) (w 0x28123afc7d312c5 0x2a7c4b1477f92ae 0x1fc63d68ad68fa7 0x366a3ffc7b71b11)) (q (w 0x27444b1456d8ada 0x10de0278436901f 0xa2a15bc0e7056d 0xdb4592428b81c2) (w 0x73e0e785a49053 0x212a2d2c1cb1f31 0x7d4041425184a2 0x1d76074875c8107))) (q (q (w 0x177a425c7a91b29 0x18dc5df45df8dfe 0x7363c981cc90ef 0x1022268c64109a1) (w 0x1f046e244098752 0x25063e08cd69267 0x2d92133c72304cd 0x1be40f349578502)) (q (w 0x1936326868883cf 0x3f1a344c64f0f4d 0x19fc15947a79e82 0x257e0e18cb48567) (w 0xd924c3c2611f65 0x1f042db43658f82 0x11ce23d84728b6f 0x130224ec7130939)))) (q (q (q (w 0x3d0427144c18f46 0x264e3e090ec89c7 0x1eaa4d1c70f196d 0x1bfc23647ab8b1a) (w 0x115e387845688db 0xac24e8c0e714fd 0x1c9c30142b18e26 0xd5623783548c07)) (q (w 0x11be48e86191235 0x281653a861914d1 0xe8c7c28ed91131 0x226640782330266) (w 0x3e3a503c2e31f1d 0x10045f14a619f0a 0x1ed43a4894494df 0x158c2cf85d4928b))) (q (q (w 0x29fe5ab8cf68bab 0x34f2158c5930561 0x438a2c9c8df1172 0x1c8c53f4a9f85a2) (w 0x1c9c4aa8ff894ff 0x4c4007887892ab 0x156c55b4ac5826a 0x98465c4ab78f2a)) (q (w 0x126e320849a95af 0x2bba242c6710909 0xc1a591c1bd01f2 0x12343444b259f0a) (w 0x26242df8b830532 0xbe2344c79f1902 0x20402e4b6581ba 0x2e362958a1280bb)))))) (q (q (q (q (q (w 0x28ba5d5c4cf1bc5 0x124c4c44bbf80ce 0x122c4c444918922 0x2a942f8448b891a) (w 0x9ca208c2110822 0x42945aa848d9e7e 0x1bc4170848c8be3 0xc2417085f0891b)) (q (w 0x2f362ad8bdc9313 0x36c461488f90696 0x1ce437b8a2f05b6 0x162c5df879914ea) (w 0x2f465288cd514ee 0x2f6e09a85630a9d 0x83c4ad8ed904a9 0x2f8e71c8a2497bb))) (q (q (w 0x26bc5fbc63917b9 0x305e4b586fb1a22 0x21043d585511609 0x21d451c836f1092) (w 0x1ccc63b8b4b10da 0x29a45028925016e 0x2f740fe900910ce 0x18c71c82551dee)) (q (w 0x162c512864316a6 0x4cc59287291496 0x305c167896b05b6 0x1c143c8830501de) (w 0x1f2452d83c91afa 0x26ba492c2db1052 0x2f8c46e8925065a 0x2a2c7aa8a24924b)))) (q (q (q (w 0x29a62948a24940b 0x180a496c06d1259 0x3c62301c2331f26 0x415424f8f930a12) (w 0xb845558aad1db2 0x127e11990330de2 0x1e22284c21104b9 0xaba3c4c7490b56)) (q (w 0x188411d85bb0096 0xf63db803c8477 0x16ee46e8335131d 0x28e2310c56712d9) (w 0xb6c443498f94d2 0x1b2c2c58500910f 0x2ec5204aad8d9e 0xcac30e826d133e))) (q (q (w 0x46a136c72d048a 0x120c33d411b8466 0x190c5e24b05851e 0x197c13c81cc97c7) (w 0x1a0a13ccaa31092 0x15042e1886f029a 0x21d44208b630aa6 0x162c3a6414d8b16)) (q (w 0x1d3665e8f128a83 0x266215fc2cb057d 0xb2e1ca81ad0b22 0x15f6228845b0af9) (w 0x16b21f6c20907d9 0x162c3c987390e0a 0x2afc036893e982f 0x3e3c795811b0de2))))) (q (q (q (q (w 0x13ec3998cef0c2e 0x26b416389af0dee 0x217c60b4abf9586 0x2acc4208d83103e) (w 0xf3455f886b10ea 0x17dc4cb89a71212 0x26b43c987390e0a 0x239c2ac85531586)) (q (w 0xb1c4d7899d0ab6 0x207c42f85ac982f 0x21d455988411b06 0x4522d6c58b10d6) (w 0x1bc417183051932 0x185c7c782330236 0x5c42d6873319de 0x1c9c2fb838d182e))) (q (q (w 0x1ce437b84fb0e0a 0x26b419989950f26 0x154c4d389971586 0x47416389af0ab2) (w 0x123c01c84208b5b 0xe607a817b0a0a 0xe448483ab182d 0x1fac41788410b8a)) (q (w 0x1ddc448888d111e 0x17dc2a985590b5a 0x162c3c987390e0a 0xb1c4d78333132a) (w 0x269c56189ad023a 0x185c5b38cee8073 0x269c01c84950b86 0x47416389af0f26)))) (q (q (q (w 0xe62c58ac3135a 0x2b0c55f8a0719dd 0x19343ab448f8756 0x1e4c39c86f708c2) (w 0x124408f84fe8b5b 0x16b42a9855915ce 0x2acc4a485411cb6 0x21b44358aa31542)) (q (w 0x6c40d38909091e 0x162c19989950072 0x1c142fb8997134e 0x47416389af0f26) (w 0xe64d88ac3135a 0x2e0208fd0cf1339 0x47c4d0448f80fe 0x267a01cc0390923))) (q (q (w 0x30c401c881f8b5e 0x189c10588948073 0x271c68b89aa90bf 0x8cc01c85f70ee2) (w 0x1dc0148216912b 0x403416182830876 0x2f5c105885f04aa 0x8cc14b8627009e)) (q (w 0xb8c63f82fc80ef 0xfb468c893f117e 0x266c3198c2717ae 0x26b4497889500ee) (w 0x2cb411980391586 0x26543298266842f 0xe449789ab042e 0x9cc5d989fe8073)))))))) (q (q (q (q (q (q (q (w 0xb0e335837e842f 0xbf65618c3f1359 0x15642df84690ea5 0x8ac24380a086ff) (w 0x3d5441280b30462 0x28625580a300e6 0xadc08a84e112d9 0x17c41158b530082)) (q (w 0x3e141ef83631896 0xc85484051e8a 0x24bc16780a1113e 0xbf44ca8997134e) (w 0xe445f899b02e2 0x13ec4d489af0dee 0x33bc4d58ac3135a 0x1c1c4ce897508ce))) (q (q (w 0x3d40d385c50aa2 0x239c2c68039134a 0x2b8445f81750ab6 0x26b427d89a9135e) (w 0x7c09b40039586 0x239c00181d7113e 0x69c0ba855b1336 0x265457088bf19de)) (q (w 0x26a44d786f705fa 0xe56189ad09f6 0x2b0c4d6802103c9 0x1cc4c1401f913e) (w 0x7ac4d84021899a 0x17e40108949003e 0x22fc282899d0832 0x1874854897115be)))) (q (q (q (w 0x2d8c4d587331336 0x20ec41f8aa11566 0x26a44d786f70006 0xe44d2870709f6) (w 0x26b42de82fd132a 0x3c6a001c1711586 0x207a00fc7b71716 0x7c4d840038006)) (q (w 0x160c2d7899f0b16 0x6642e384ab0b86 0x20344d7855b1356 0xc48481c511ce) (w 0x21d442082fd132a 0x7c3218cee803f 0x24240e58ac31356 0x266c17e89950006))) (q (q (w 0x24fc59e8cee803f 0x2b0c17e8995003a 0x2b7c4ce88e7079a 0x266c40689af0ab6) (w 0x17602e81808143 0x9c44d881eb19dd 0xfbc22784fd0db2 0x3dc07880a1000e)) (q (w 0x26943838997134e 0x26b417e89950072 0x21ac5598aa11586 0x22fc2a98559003e) (w 0x26bc001890915be 0x23f2003c99b101a 0x160c2c589b10e46 0x24bc2ad88e7000e))))) (q (q (q (q (w 0xc48482fd132a 0x1e4cd880d135e 0xb2439b8bcb1aad 0x1c8c3db8daf1e36) (w 0x24bc2c1858b1362 0xc48482fd132a 0x1bdc00f886d1546 0x26b44cd880d135e)) (q (w 0x22fa050c0071586 0x23f470988e70362 0x24bc39187b703d6 0x53207bc2fd132a) (w 0xdfc3ab83550562 0x265c4d3848b0e72 0xe44d2870705f6 0x21b4551800305fa))) (q (q (w 0x1bdc4358ab31542 0x16fc4cd880d135e 0x2b0c4d688751082 0x227c2bb805c826f) (w 0x22fc0d881bb11ce 0x1e24794899d15c2 0x1c8c3db87ff01ee 0x16fc25581371362)) (q (w 0xeac00380a10b86 0xbf44ca80031212 0x266c00f88751082 0x2c2003c9ab103e) (w 0x4444c4401f8102 0xc2202ec3ab0e52 0x1422050c1f3091a 0x2b7c45f40f780da)))) (q (q (q (w 0x239c2ad887f0362 0x4ec7a3834b1896 0xc2437085f11e7e 0xb8c08590a503e6) (w 0x267c2c580f7127e 0x26ac39c82cf00ba 0x185c4cd83ab125e 0x18744b88b3d2152)) (q (w 0x1c944d786f70e66 0xe44d280070e0e 0xc4848ac3135a 0x3ca202ec2fd132a) (w 0x1edc3ff878910ee 0x26ac16789b10e46 0x1874854897100ba 0x26bc37b87331336))) (q (q (w 0x24241d580070e4a 0xe44d287070006 0xbf44ca8ac3135a 0x1ac44d740038922) (w 0xc08f89a10f3e 0xbfa001cac3135a 0x22343ec882f0daa 0xc75240079122)) (q (w 0x32a2001cac3135a 0x10c1214039851e 0x47e22d864680bb 0xf9a09bcc9d17bd) (w 0x4ee3e383e30c0e 0xdc44048baf18d5 0x2c6c69a4175859e 0xa3e01a8a288303)))))) (q (q (q (q (q (w 0xade58a82b183be 0xac431a8e391429 0xac64a582b717be 0xa3e15887c9051d) (w 0xa158c3650ed1 0xc544de42b79262 0xd565ef800285fb 0x25fc18f8e351379)) (q (w 0xcb400143ed9296 0x292c79e83ec8877 0x28f43d2879f13b2 0x28f21f6c94b0d42) (w 0xfb452687990d42 0x113e19088cc87db 0x16c4de83ed03be 0x124619688cc88b7))) (q (q (w 0x25043478d6705f9 0xc3c8894b1782 0x28f43cc8a4d15da 0x1d9459742fd88b6) (w 0x368c3a18e890562 0xbf451485750aca 0x116c51e8799149a 0x25fa158c94b0f22)) (q (w 0xe9a158c2b1063e 0x252c15883cf1096 0x28f43cc8a4d07da 0x15d451442b188b6) (w 0x1fc46aa85431b46 0x293417e82b1137a 0x291c22d8a3d0f32 0xf245ae844e8563)))) (q (q (q (w 0xfb41588a4b0f3e 0xa342e58a7e85fb 0x2f1416787dd1ae6 0x26f41f68a471296) (w 0x1e4c526879105fa 0xac4525879f147a 0x45c4ec42fd942a 0xdc400142fd85fa)) (q (w 0x14c3cf8a3887db 0x263c19088dc889f 0x2cac6c6445b80ce 0x13f64b58bdf12a6) (w 0x24941f3852103c9 0x263c5028db1059e 0x20a47c283052012 0x2a2c848896b05b6))) (q (q (w 0x2894033845b139a 0x8c427e450980ce 0x142422d89cd0456 0x35c6c6445b80ce) (w 0x16be4c785ba8a13 0x2a3c2ddc5271449 0x85417c46078b5e 0x189e1d783a517be)) (q (w 0x13d665084f505f1 0xdc464d84f31f35 0x23c42ad8a388c8f 0x1a8634388d68ca7) (w 0x138a358c0671459 0x1e8c59147258dca 0x109c51147538e2e 0xfae1f58a08884f))))) (q (q (q (q (w 0x27f475380771dc5 0x31b400140778466 0x1da616d8ea88ecb 0x28d23ecc6731cb5) (w 0x146c293873f0ff6 0x250c3fd473f8e3a 0x1cfe567873f1442 0x156c47780e71cf5)) (q (w 0x5dc4cc812f0aa2 0x28940d387390f2a 0x14443238a171996 0x1c441c68a130a46) (w 0x244c0798931144e 0x1f1c658813b074a 0xc744bd40f39192 0x3ce07989b882ef))) (q (q (w 0xc741b78b1512f9 0x1e544cc855b11e2 0x28e448a81a70e72 0xfa2323ca2b1996) (w 0x28ea3f8c37102ea 0xe941c689310c8e 0x1cd43818cb10276 0x2b6c4dd87c70fe2)) (q (w 0x14b428d85270c7e 0x3b2079c72d01e6 0x250c6e98f410a4e 0x3b60798017001a) (w 0x2884079c5271469 0xc39f80ed0277 0x158c6f240ed959e 0xa8c78845638ae6)))) (q (q (q (w 0x255c2258b531252 0x203c1f383e90676 0x191e31f87c7059e 0x1cfe39c87951569) (w 0x24523fdc58b1451 0x191c81b48098b1a 0x2036076813b0c8f 0xeb44898d0b144d)) (q (w 0x339c51288470756 0x395c7108e5111de 0xb9c38e8bad18e2 0x4ec4e989430f8e) (w 0x284a406c0ed101a 0x203422e481f9816 0x191c3968adc901b 0x3b6076813b101a))) (q (q (w 0x20340768c43142d 0xc4c72b89b881db 0x1b02323d0370f8e 0xf0a360c6c91f72) (w 0x20363e385271cae 0x1b24360844b02f9 0x203481b417d859e 0x2bba323c45d0c8e)) (q (w 0x194c406c9910d9e 0x28e43ca834b06de 0xc744be48258b16 0x1bf4516820f108f) (w 0x5ec05285c49097 0x1f9c3f588410242 0xe7454e8891111e 0x7140eb89151152))))))) (q (q (q (q (q (q (w 0x211a052c7950332 0x156c553865b02fa 0x31442580a511e2 0x162c41282f305e2) (w 0x26ec51580f90f2a 0x14b40cc845d0e72 0x39446809019129a 0x28e431f87350dce)) (q (w 0x149c51d87c70a4e 0x2662052c63f129a 0x5ee2c58aef0db2 0x3e451d8a2b071a) (w 0x26ec02983e10aa2 0xd4c1b881751666 0x1cd480c86e1014a 0x149c296894d1a02))) (q (q (w 0x11743e38e510c7e 0x31ea052c1990006 0x5ec2a881810c82 0x5d402983e1071a) (w 0x5da31fc7c706e2 0xdbc0738d030936 0xd2c597897a82ef 0x1b3c1c6887f063a)) (q (w 0x23bc2ad8aef1332 0x289439c879502ee 0x250c0cc80f90c7e 0x1f1c7288a1b0e26) (w 0x5de2918a170b16 0x266443f838d16e5 0x1ce43ca855b0dfa 0x23bc50c8141144a)))) (q (q (q (w 0xb6c6d8837d1cae 0x162c0bb89b90e3a 0x1c4c0cc8523142e 0x284c3e38e511436) (w 0x35c721414188ba 0x33545b08c35022a 0x184c4bd8be105b6 0x289c49c8c430a6e)) (q (w 0x2940a084fb08ba 0x191c0018acf01da 0x61c54b8be082ef 0xecc1f0836d1b5e) (w 0x24e4355897b02ee 0x5045138719129a 0x11743e380a51286 0x29607686470006))) (q (q (w 0x207c28d85271451 0x4ec052c0a501db 0x5de2cf8bda8283 0x3f21d9c0671469) (w 0xbe410688070b4a 0x5041318a8881fb 0x98e5108a350a52 0x306224dc4bd1515)) (q (w 0x35944db874308fe 0x4f45f6837115ca 0xd2209ec9630f22 0x11fe13986db1766) (w 0x28d22cfc0750cb1 0xf2c4c545a58a52 0x191e79d8bdc8c7f 0x258c31f8f710c7a))))) (q (q (q (q (w 0x2f7c1ec90408d57 0x2cac51a484786de 0x340c0a983489097 0xb3459281e50dc2) (w 0x96c82a8b6f07a6 0x211c16d884b0ca2 0x2dec0f2415392c6 0x21e2166c20d1532)) (q (w 0x54c11882cd1096 0x54e0b88963108e 0xc1a4d0911469 0x23fa1e9c2631392) (w 0x2a2c51a84bd1b62 0x291c6658a8d0766 0xb6c53c81f116c2 0xf4c43c46518006))) (q (q (w 0xc0a986170ca2 0x5c451085a511b2 0x2a2413189c914ae 0x156c59d43d38282) (w 0x2a2c47f87290e46 0xd2c1b8836f1f96 0x54c30b83d31096 0xc2d2817112c6)) (q (w 0x98c4e48a570332 0x18fc0a08a891442 0x54e51081410b4a 0x2a240a985a51811) (w 0x11e20a9ca210282 0x169446c43d38282 0x343a1e9ca2107a6 0x194630b8cad1132)))) (q (q (q (w 0xecc2c686551515 0x212c2878a469097 0x212e6d888ff11b2 0x2a34538842d1315) (w 0x1ccc38287070796 0x212c51a43cb9512 0x19441e588751082 0x2a243558a650df2)) (q (w 0x98c4e48a210282 0xf4c001813d0b4a 0x28840a08a8902a6 0x169431f413d94ae) (w 0x162c328849a82a7 0x2f7c5238f710766 0x29e44b180031a7e 0x27245448a8d065a))) (q (q (w 0xf2e49083c91e6a 0x7cc1e58cd50875 0x38da1e5ca891392 0xc54b8bdf17fa) (w 0x54c0f983cb08f2 0xeac52b8963060a 0x272449085a511b2 0x10ec1a4863e82a7)) (q (w 0x42c43c8a8911b2 0x27242d28153021e 0x12940c841539242 0x4f40a943498326) (w 0x4f61318a210282 0x28d20a9c6330235 0x98e510813d0a42 0x29021e5c8232079)))))) (q (q (q (q (q (w 0x200a1e9c7090e0e 0x54c7ea442d8592 0x1144004864300da 0x14542648bc50806) (w 0x24b407b867a8807 0x16c16786430fba 0x98c2018bc50f92 0x10c02083048807)) (q (w 0x4846248a2888f3 0x1e4c3ba88910fce 0x31451d838d0e72 0xbe46b98b2f00aa) (w 0xb3c144828d16de 0x1f2402d8a390a96 0xf4c4078f270332 0xc0c2f8428d9132))) (q (q (w 0x19ec583895b17ba 0xcb4001828d1f0a 0x1f7433e85211196 0x190c297880f1dce) (w 0x1f2402d8bc5059e 0x203a146c51504c6 0x19c4137449b8c86 0xe8c7c283a918d6)) (q (w 0x434229426f88a2 0x10b45308bc4894b 0xb8c2908a2f0c56 0x54c5e2454b8f92) (w 0x54c2908a2e82a7 0x54e2a584530082 0x11ec2168a7f16ed 0xa222c451088a)))) (q (q (q (w 0x2f8c226447b9ada 0x13243e485cb088a 0x152e655843a888b 0x13c02088cb088a) (w 0x11162fb87c9020e 0xa722a5c7c90a95 0x1e4c0e6888316c6 0xf84616834b1476)) (q (w 0x10b432d8f850b96 0x190c43d854b0fba 0x3fc4658bc5059e 0x1f240a9844508a6) (w 0x16c2908a390992 0x1a7a0a9c521128e 0x7cc773842d1752 0x1f24167864316a2))) (q (q (w 0x54c4a38bc508a2 0x98c201828d0a42 0xa3613c8b2082a7 0xc201c32d1191) (w 0x46c119906e888b 0x250c7c48bc488a7 0x2f7c7c28b2e8a97 0xcb400182db1052)) (q (w 0xa322d2c94303e6 0xe64436855d0aae 0x1ccc437828d8566 0x286485b85d71902) (w 0x289c3c9859917ee 0x2f7c39183030526 0x3e141f082470696 0x27b44a182db1052))))) (q (q (q (q (w 0x286c38486f7143a 0x2f142d2843b059e 0x3d402d8a250f92 0x18b422942479192) (w 0x91c5e2854b059e 0x7440f088ef1226 0x74650a81df03b6 0xf9c21882851f09)) (q (w 0xb3c3168a450466 0x744655844483b7 0x54c4a182630f92 0x3f2c21d41d195f6) (w 0x74628681d083c3 0x3e9a0a9c1531426 0x18bc316811b1836 0xa0edc94303b6))) (q (q (w 0x76c8284247a0a2 0x156c7e2443b84c6 0x23bc489834b088b 0xb6c6d886751852) (w 0x54c50b843b0006 0x289437b87271426 0x289c13189431c42 0x91a21dc2630f6e)) (q (w 0x98c0ed843b1956 0x144c21341db9286 0x91c6858a24848f 0x75447781cb1226) (w 0x160c30b87588877 0x20843758267144a 0x250c21d8a27075a 0x77445381d511de)))) (q (q (q (w 0x2f7c1e78cc688a7 0xa2a5c2db1852 0x5040ed854b08a6 0x54c50b894304c6) (w 0x91c51241db9426 0xeb451385910e2a 0x72c4898a17071a 0x282123c1d511de)) (q (w 0x385c85b8dd901de 0x16346098dbd0db2 0x286c3838943142a 0x109c512855b0f3e) (w 0x10ec51387230a26 0x286c3838a17048e 0x23bc0e589130332 0x192c5e3424783aa))) (q (q (w 0xc243a690171d7e 0x1c8c59d442785b6 0xf642ad84270e52 0x28941a583dd079e) (w 0x3aac6148e1717d6 0xc58b82db006a 0x72c0ea88ef048e 0x91e5098a170332)) (q (w 0x289c477834b1dbd 0x24c46d88c291c2e 0x285c00182db006a 0x250c7108a251426) (w 0x140426d83ee806b 0x7450a8ccb09fe 0x3bc80b8109020a 0x414401a43cf943a))))))))) (q (q (q (q (q (q (q (q (w 0x54c0ed8141048e 0x1edc1f3442784c6 0x7cc625443b875a 0x154c55088ef079e) (w 0x21bc43585590ab6 0x1bdc38389430e66 0xf3e1a58a270f3e 0xd8c20890170be1)) (q (w 0x15442ad88ef01b6 0x37c04544119286 0x27c0e4806f02aa 0x23bc1a48191036a) (w 0x17c44898c4b067e 0x3bc0b9866903e6 0x12ac27f86c30586 0x396c785867d0bf2))) (q (q (w 0x2a8455988411292 0x1d5c4c8887d110a 0xf3c30b90b70822 0xd2c2898a150b16) (w 0x1bdc50d82fb07be 0x289c39c82cf0f3e 0x250c7108a2503d6 0x36742ef8b20813f)) (q (w 0x121c2a9808d811a 0x4bc09c85c302f2 0x229c06184f10356 0x11cc180807f106e) (w 0x10c4148825d0052 0x3d1433586e90dde 0x16e42468f3f0416 0x144c30b90b7216a)))) (q (q (q (w 0x21044b4837f0e66 0xdcc3f58aa316c6 0x222c446888f01b6 0x1c543bb88ef1122) (w 0xea413a89130b22 0x27c1c68f850756 0xb3c0f58a270e72 0x1bdc3cf8035084e)) (q (w 0x1c1c1238e21144a 0x50450981db1436 0x28744f6894304c6 0xa01ac153142e) (w 0x23bc196809f9b62 0x1ce44cc855b1426 0x244c2c881a7071a 0x289c3cc87050756))) (q (q (w 0x36fc0014139875a 0x15444cc832d0e6e 0x1f0433783750ede 0x1c143cc8139144a) (w 0x244c51381a70b22 0x3e141d583ad0752 0x4e64a1838d0746 0x25ec0e4c2510005)) (q (w 0x76e4648335065a 0x1f0412883710301 0x27cc2ec8d9e8303 0x100a0f5c6171c2e) (w 0x36c45094247806a 0x2f7c0f58db88587 0xb4c1f0834b1f96 0x33542c1818703ca))))) (q (q (q (q (w 0x1c8c3db89311ada 0x12547b890b683d7 0x1bdc4c8858b0696 0x164425e43498006) (w 0x34fc5838913216e 0x4cc1a48a150e52 0x7ac513833512f6 0xb0c47781b10ab6)) (q (w 0x76c51282470006 0x285c01a88c90272 0x54c1318943143a 0x1b0c26681e4806b) (w 0x29c0b882cf07be 0x185c40283350742 0xe3414c849504be 0xd2c1ae834f0cb6))) (q (q (w 0x2a9c4cc867d0c9e 0x1c141e48af110fe 0x1ce437b811d0f32 0x3dc209cc1b10296) (w 0x213c01f41db8c8e 0xd3c4358b831b96 0x21bc399846506ba 0x28fc2eb86191d82)) (q (w 0x1e6438289f51482 0x161c2c587390dee 0xb341ef403f8b1e 0x34fc6c5810d1056) (w 0x379a0f5c2db03e2 0xd3c435838d1706 0x175c0f5846506ba 0x246c760886f0e66)))) (q (q (q (w 0x784237890f123a 0x76c01f87291a7e 0xb3c321849b1132 0x1bdc08e87990e0a) (w 0x161c2c881b10e72 0xfe17d858b0772 0x11a425888590cc5 0x91e19a847083c3)) (q (w 0xbec1318139007e 0x1dc4001803502a6 0x4e63b88246807f 0x34fc5f9836f11e5) (w 0x2dbc220850a848f 0x20ac7c284e5021a 0x7c41b78a9903d6 0xb6c66588e10e52))) (q (q (w 0x71447941eb8b06 0x126c0f58d3f048e 0x162c09c82cf0c86 0xd40a982630b22) (w 0x2fca09cc11d0ee2 0x12520f5c36f038a 0x23e447d88f70c32 0x266414c864c848f)) (q (w 0x69c6e18af1154e 0x247c34142c38e72 0x76c12381eb08de 0xb3c321849b1132) (w 0x1e6437b82c30006 0x2472166c3c90e0a 0x125484e861d0176 0xd260018907123e)))))) (q (q (q (q (q (w 0xaf4635839b1829 0xdce1d5836f03d6 0x239430e88fb0d05 0x2ec6f0837311f2) (w 0xdd637b80030792 0x91c341895d06e5 0xd241ba8003130a 0xf2438286f70586)) (q (w 0x36d463e42478f32 0xeac16d81eb18d6 0x23dc30f84948737 0x2f7c1cd88fb11ca) (w 0x91c3938c5d1e1a 0xb341a483ab06ea 0xf2401f81390586 0xc16d803504c6))) (q (q (w 0xfe37b87990e0a 0x156c09cc33511c9 0x251c1cd4247807e 0x98c1238db106de) (w 0x42c0f942478006 0x146ee801b12a6 0x126c59e81eb11e2 0x4e20f5c2db059e)) (q (w 0x91c05d8de106e6 0xc01f855b03d6 0x25f209cc263006a 0x2c820f5cf71066a) (w 0x320413c8399073e 0xa7430c82b310da 0x190c44c8a2f0bae 0x7ac516833512fa)))) (q (q (q (w 0x28c437b879901ea 0x3202123c59113e2 0x23b430c810d17f6 0x226454c81f1145e) (w 0xcd4516897d0c86 0x28a4394836f05b6 0x164412381eb1b62 0x7ae6d8836f122a)) (q (w 0x1b9427081150f4d 0x38541158b52848f 0x2f7c1238b3f088e 0x37745f582f305ea) (w 0xb0e2ad850f05b6 0x2394166c0631f39 0x238c47882c3066a 0x156c2a9813903d6))) (q (q (w 0xd4131803f0ab2 0xfe08e87710006 0x292c51c845b0c0d 0x3b1427e8a388273) (w 0x4e439482db03e2 0x7ac3038a3883d7 0x237201fc003007e 0x226485841eb931e)) (q (w 0x22da161c61720b2 0x232a1a4c8cd1a7e 0xdce00188b51b62 0xd262c8858b0691) (w 0x2acc420837f0d11 0x21ac43a814d1546 0x1ccc1ae834f10da 0x1bdc3cc870510de))))) (q (q (q (q (w 0x232a0a6c55b0e72 0xd3e0a688cd0a1e 0x18dc05d81db213e 0x235445d8e990792) (w 0xe66001834906e6 0xd241cc82c3069d 0xc1e488d506e6 0x84c5b242c39d32)) (q (w 0x9b430e8bd08693 0x200440283370742 0x2d8c3fa825f0e66 0x193c14c827d1992) (w 0x21fc1c68339107e 0x26642e18af1154e 0x1c1400182fb0792 0x9b639c86f70f32))) (q (q (w 0xc2ad86d311e1 0x3a8c369824e866f 0x23da1a7c19905b6 0xdce84e861f0342) (w 0xe666408d3710dd 0x2ba42538caf0d3d 0xe6430b86c3055a 0x13340aa80b30072)) (q (w 0x364094824f05a6 0x9b40cc834f01ba 0xb6c6658529066e 0xc161851d0ee2) (w 0x1c409b86a281b3 0x4a60e582d3099a 0x18741ba81b51159 0x2f7c0f980a7130a)))) (q (q (q (w 0xeac18281f70f32 0x187445641378006 0x8741ba81b5113a 0x38dc78782c9059e) (w 0x2a5c3cc813707be 0x78209bc0030756 0xdd413e848b036a 0x2ebc23085bf0bba)) (q (w 0x31ac5518ab31082 0x21ac43a834b059e 0x1ccc437839910da 0x1e643828263026e) (w 0xeac18281f70dee 0x14a419b41378006 0x1f0c09b826c82ab 0x5540e58cab0252))) (q (q (w 0x3641d5830503ee 0xb6c13182c30a3a 0x5040a980350006 0x162c14785ea8253) (w 0x50406c81290b06 0xd400182c30a3a 0xf7a06cc26302a6 0x8ac1808bdf024a)) (q (w 0x4a616790471c72 0x209209bc55b11e1 0x23ca0aac7050a52 0xdbc1a58917179a) (w 0x3afc1b980a683c3 0x14a409b881710de 0xd2c1b781e102aa 0x3bc39c86f70f32))))))) (q (q (q (q (q (q (w 0x5563b881051996 0x30a440b80dd1695 0x364094815505b6 0xfc0f582c30a3a) (w 0xfe001803504c6 0x260206cc6432099 0x2cac7e58129866a 0x253c592804d1276)) (q (w 0xffc2f1415585b6 0x155c2eb88490566 0x7f4528886d0aba 0x293c66381e710de) (w 0x2f7c4c0904f05ea 0x1407484ed0696 0x23d40aa801d1a56 0x1c1427d85391b62))) (q (q (w 0x1e4c37b8a5313f2 0x253c7c280ef119e 0x143c515415585b6 0x24ea0aac155147a) (w 0x24b403182f9016e 0xb243218b6f040e 0xb6c64141e186da 0x10248278c8083fb)) (q (w 0x28f41838599071a 0x246449d8113009a 0x34ac4a782db1f46 0x5541b681e103fa) (w 0x2d4c094415585b6 0x7f449d81e18082 0x25b20fec3031e1e 0x297c721886f0aa2)))) (q (q (q (w 0x1ccc1468c8084db 0x211c58585d70732 0x9b432181db1ef6 0x16640f0893b016e) (w 0xb6c17d8fa31232 0x1bdc52989f90e0a 0xd846358a5101de 0x28ac4a78bdf0526)) (q (w 0xd2c001836f11ea 0x3b220edc8cf0f26 0x1420380e914be 0x7f41a58a2b03b6) (w 0x1ca43938303147a 0xc16d81550dca 0x7cc0944005919e 0x4a20aac94f17be))) (q (q (w 0x28ac595893b059a 0x140aa8d2b02aa 0xfc52d8af7119e 0xd40a982630282) (w 0x12ba002c00305b6 0xfe1f08b2f1c46 0x2544034810d1275 0x18dc582867b015e)) (q (w 0x4a626686c70d8a 0xa94094812503c9 0xdb45ef83d90d1e 0x31fc0c3803f06de) (w 0x24c46b68cd516c2 0x253c52e83ad1e72 0x1a4252412985b6 0x2c1433d80af12a2))))) (q (q (q (q (w 0x133436386c50c6e 0x33540c3812503ca 0xdbc3db89311ada 0x8dc1b08c6b06da) (w 0x7dc5ef82a7054a 0x204c330825e815f 0x17fc249868510b6 0x358c36b873b0bfa)) (q (w 0x2a8c427841f0eae 0x1ccc2ad886d10d6 0x29dc77d86f70f3e 0x283c8518a931206) (w 0x331c11580af150a 0x7dc5ef8f850526 0xd2c09482db0446 0x10c2057c36d06de))) (q (q (w 0x237c83a8643041a 0xb6c63f810513de 0x37640d08e3282ab 0x29340aa8ccb124e) (w 0xc14381872901de 0x2c9437b879f0ab6 0x25bc54989031f0a 0xdbc1b680af18fe)) (q (w 0x2be09482db0696 0xd4057819b17a5 0xfa094c26302a6 0x1edc5b08c7f1e1a) (w 0x2bc0948723075a 0xd40a98263000a 0x9ba002c00305b6 0xeb425f88030c56)))) (q (q (q (w 0xfc2798e30807f 0xf840ae821d0cde 0x5d40c08d2b1266 0xdc46b888730fe2) (w 0x141a987c104a2 0x54c131800305b6 0x14c1584005806a 0x2be8288004807f)) (q (w 0x10fc5088eb103c9 0x133408d823300ea 0x190c69289930d82 0x3e14635866f015e) (w 0x98c3e0803502a6 0x46e1d483ab0746 0x46a094c49b20a1 0x98c1d4812919ca))) (q (q (w 0x2ba08dc005006a 0x98c3e0811b165e 0x5765df8a4082ab 0x2720edc90d1479) (w 0xc3c0c18047099a 0x179437882af0d8e 0x1c9c6cf868b0472 0xaf41f0409d8c56)) (q (w 0x274333817c8307 0x2bc3218d25130e 0xd40aa8ce5057a 0x98c3e0800505ce) (w 0xd413181290236 0x156476b4035800a 0x97c40283a0813b 0x1f1c3d9869c815f)))))) (q (q (q (q (q (w 0x17bc20586788237 0x86c31185d90552 0x407424686028253 0x188c6cf90150d5e) (w 0x43c473141558bb2 0x139c00c417d847a 0x554191800283c3 0x2ec2ec8623047e)) (q (w 0x1ec4306801882ab 0x1c6c5cc838b0e92 0x4a413282610bb2 0x55451041298176) (w 0x7f634a821683e7 0x439c0aa80f303e5 0x439c1be89d501e7 0x3cc873837d158e))) (q (q (w 0x7ce2d5909682ab 0x3ce079815513c9 0x398c586812908b1 0x176408d8c5308a2) (w 0x1ecc3de89630c46 0x5f4219411b829e 0x8e434b82ab1866 0x28d428885270236)) (q (w 0x55431185d9047e 0x1da08dc0f321ce 0x46c4b18623093e 0x1de873815501e6) (w 0x3ce1ed852320f1 0x2ec427f407780ee 0x4a61de8cc68237 0x331a0a7cbe505e5)))) (q (q (q (w 0x98c4f241558752 0x22dc0e288b482fb 0x17142e3858d0ab6 0x6d420e42178332) (w 0x8fe0a48164847b 0x5ba128c6fd1459 0x1a2c24b425f97ca 0x9be728813a84db)) (q (w 0x138c7218c5d1869 0x9f616d80e71bf6 0x4ec13787c713ad 0x9bc3e389d50a4e) (w 0x1444509428d8276 0x9bc3dd8a24851f 0xc9422e42a98276 0x81c13642ad851a))) (q (q (w 0x14dc13e8b111bf6 0x1eec07985bd00ee 0xb6c4b0826f0f8e 0x4ec314871b21ce) (w 0x1bf426088ef159e 0x13ec14680771432 0x1ce440f80f30b16 0x9b615680030552)) (q (w 0x1b2c3678aef1451 0x1fec2ad81b70982 0xa343c880f301de 0x9b42938a390e72) (w 0x9f609d826f0f76 0x1fec26086cb1331 0x156c13e8a97071a 0x1e44079871b036e))))) (q (q (q (q (w 0x149c51c8739051a 0x9bc3dd826d21ce 0x38c69c427d8276 0x138c65782a991e2) (w 0x1c6c13e82db0f8e 0x149c09d826f0a36 0x53a158c26d21ce 0xb6c7328cc70552)) (q (w 0x4820a7c8f1128e 0x1f840008037019a 0x13fc24488190842 0x22343f1882f01e2) (w 0xc0472d845721c2 0x2aa44ba814f071a 0x28b42c5870f037a 0x28a422e8a3113e2))) (q (q (w 0x1ce413e82b101de 0xb9c28d85271472 0x3cc31480770bee 0x9bc3dd879121ce) (w 0x6136828d0276 0x2ee400082ad0005 0x609d826f0f5e 0xde16f80d705ed)) (q (w 0x13d203bc58506d5 0x1f1c46c40cd841e 0x4ee2958a2a81e7 0x16441ce81a11331) (w 0xbcc001414f8e22 0x9be39c82ca84db 0x65213ec31913ad 0x2c9a146c0950782)))) (q (q (q (w 0x4d430083f317ca 0x1fc1f942ad8e92 0xbb2158c28d02ca 0x6bc47f42b3801e) (w 0x59c03e84d48587 0x29a165c009158a 0x5415942cd863a 0x16142aa892a8567)) (q (w 0xbce18c8aca85db 0x50422e80010e5a 0xc0e3bd85c28003 0x27520f0c2e503c1) (w 0x6bc7ac42e58282 0x29ac5b8869e8647 0xcde0cc81bb1146 0x25c359856302dd))) (q (q (w 0xa401680b5012a 0xa603e81c30062 0xa016c2bf1c09 0xd043a7403186de) (w 0x8541b682f0812f 0x1b1439b8bd8816b 0x2cfc00141c38f0a 0xd066958002857f)) (q (w 0x2b9a1a7c5b321b1 0xd4e27f80770bf2 0xdae1f384f707c5 0xdbe0598e0500f1) (w 0xa1b8c67d179d 0x39fc3c3437381ce 0x16c46e443758d1e 0xe6e67f80028717)))))))) (q (q (q (q (q (q (w 0xa137c70d04dd 0x2fa400142df85be 0x39e073825e873f 0x97e54080671461) (w 0x26ea1d0c7c10ef1 0x3e141d28b75183a 0x2acc5508947071a 0x38e41178eec8753)) (q (w 0x2dac4658003109a 0xa740ae8321062a 0x13ec167894700a6 0xc844658ce91426) (w 0xfc21e0c3150006 0xde400143cf881a 0x84e109800286f3 0xa103c2070005))) (q (q (w 0xbd400142f185e2 0xc36186800285eb 0xa1ecca970005 0xdb4001436186c2) (w 0x386070800286db 0xa17bc2f70005 0x2ae400142f985f2 0xfc654c800287b7)) (q (w 0xa071c0e30005 0x33c00140d381a6 0x35e06b8002819f 0xa06ec0dd0005) (w 0x83400140e981d2 0xb6e16d8002841b 0xa1c4c2e70711 0xd9c00142dd85ba)))) (q (q (q (w 0x83e107800286cf 0xa10ac2150005 0xb9c10d42198432 0x87e173821e8437) (w 0xe12110c2e70441 0xb9c1c1438585ce 0xbbe17780028707 0xa1bdc37b0005)) (q (w 0x2f9400143ff97a6 0x102e5c780028807 0xa208ccd50005 0x33e40014421990e) (w 0x10ce5f58002884f 0xa21fc8630005 0x2e8400144519722 0x116e667800288a7))) (q (q (w 0xa232ccc10005 0x309400144699976 0x11c6651800288df 0xa243c2e719cd) (w 0x27dc0014489975e 0x124e43980028917 0xa24acd710005 0x357400144979b42)) (q (w 0x127e5a580028937 0xa252cc470005 0x37ec00144b19a7e 0x13966ee800289ab) (w 0xa273cddf0005 0x63c00144f19c06 0x13de7328002831f 0xa1e2c3c50005))))) (q (q (q (q (w 0x365c00144fd9a5e 0x14de41880028a17 0xa29cc8510005 0x202c001454b909a) (w 0x155e76580028aab 0x38ba2aec7d50005 0x3acc001458585ce 0x140e28180028b0f)) (q (w 0xa2c7d0910005 0x3afc00145a5982a 0x16fe53180028b63 0xa2e5ca830005) (w 0x1ee400145dd9222 0x17963d380028bc7 0xa2f5ccc90005 0x2bac00145ef9eb6))) (q (q (w 0x17fe7e580028bfb 0xa301c6590005 0x3e1c001460d9efa 0x18a673080028c47) (w 0xa317cfa10005 0xfcc001463f9c82 0x191e7e7800287e7 0xa325c8430005)) (q (w 0x2cc400146519ee2 0x198679680028cb3 0xa331cd030005 0x3d0400146719e9a) (w 0x1a165f780028d07 0xa344cff30005 0x30a4001468b9e66 0x1a5e17390aa8d2b)))) (q (q (q (w 0xa34ecd450005 0xb9c86e469f9052 0x4ce09980028d47 0xa355c93d0005) (w 0x20c00146af9466 0x1ace4e880028107 0xa235c46b0005 0x1f6c00141d383a6)) (q (w 0x1b2e3ae80028d83 0x3aa163c2e7058d 0x2d0c00140eb85ce 0x1b4e595800285cf) (w 0xa36bcb610005 0x255400144098812 0x138e27180028dd7 0xa33ac6750005))) (q (q (w 0xa2c00147039c9e 0x13be27780028517 0xa276c4ed0005 0x221c00140bb8176) (w 0x1c6e6ea80028e23 0xa39bcb650005 0x1da4001473b9a1a 0x3f607e80028e9f)) (q (w 0xa3acc7f10005 0x1c9400141398272 0x189e31380028e4b 0xa27ac4f50005) (w 0xd240014037806e 0x128e25180028693 0xa284c5090005 0x5d400142a98552)))))) (q (q (q (q (w 0x6060c0800282eb 0xa066c0cd0005 0x167c00140d981b2 0x91e12380028b3f) (w 0xa3aecbf70005 0xac400142ad855a 0x2d605a80028563 0x28ba001c0e70005)) (q (w 0x2922073ca370002 0x3c85c476988ba 0x2b8c6f74779802a 0x24523bdc7930e0a) (w 0x30e41f947a780ce 0x196409947af8806 0xb741b382f68f63 0x8e01183548f73))) (q (q (w 0xac6158828d0805 0x1eee2a1847513f5 0x1a2c3dec3191395 0x38f43678b848d17) (w 0x1a2c54783570f46 0xd5e0d7832501ea 0x1a2e36786d90981 0x140407782db10a5)) (q (w 0x272c626883b1542 0x1d4e192868b0ea6 0x17f424b846321bd 0x3fac6b589cb0626) (w 0x2a3c51b872f0f52 0x259c1ab89230ea6 0x3f044d1892286af 0x118e5598aa101de)))) (q (q (q (w 0x17f61908f651185 0xf3a0e3c1c70819 0xf3e3da85d50b4e 0x28ec58987ad07c1) (w 0x3641f0886b0752 0x284c51a87c10782 0xfb40e589150b1a 0x28dc2e58a2b00a6)) (q (w 0x28dc19088cb159a 0x7243ac81411376 0x251c51a82cf0f82 0x232c28e81c99452) (w 0x28b40f38321014e 0xfb44a38a131266 0x154404143a98e16 0x9742c885c31786))) (q (q (w 0x2d6c71c89151476 0x19c4321819900ea 0x5d43ac88cb0d5e 0x251c190831f014e) (w 0x21043e083ed0792 0x1e3a041c3a910ea 0xada0bac78507ae 0x16a43c243a983ba)) (w 0xbd21e0c7210e92 0x40d8dce 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,544757999005658408721193205812),(2,106115153993780),(3,948297736872659655246911684630),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,62871706577752443885592718),(16,72846230199944401588134033),(17,4219246335433220278669468278857780),(20,39881403930750900836600231248417398917),(22,596749969941091719748711989381),(24,106115556941876),(26,1144053406526529657),(27,959370085729984564),(28,130302598029444),(29,68627358603005040672876070596180885544),(30,77077913376038258994585776),(31,1139528366421975161),(41,16979599447),(45,139103321989303),(46,1035927981531652233),(51,139102516093015),(59,12618104424505784590358),(65,5132046380903293070509238399721524),(67,1008906380210077737),(68,547233879010451197975512285317),(70,284361451966139990237968532103827833379166192817807375),(73,77078356160951919358484642),(75,1144052860663316669),(77,8523251546600273862791),(78,2576175538225075449395465035399212),(79,959372835784204340),(80,4990069518815370949518043190149270),(82,16712081601),(83,1376296),(87,262462633466165444101101944862),(90,1031430429486719028),(92,8486529200182671515712),(93,127008962437172),(99,1148538315798208669),(102,8560320691626506002484),(103,84122639949876),(105,86321663205428),(107,117107988783156),(108,72845197092188886196756532),(110,84122639835188),(112,117108257234996),(113,86321663090740),(115,14228062310),(116,117107988668468),(117,5756068781163868618805),(118,2039894),(120,12618104422856248205331),(121,1157562006385131544),(123,8560320685028630929541),(126,2765619112912766213053094068743463612017967156),(139,117655865049153),(140,954848893111279751),(141,316941969976585269988229906454),(143,77380661402831324217852123),(145,109963377582105),(148,1148544910854865071),(153,1040435979809529908),(155,954848891298914397),(156,9298122889581065871412),(157,136904231297120),(158,16107962561),(160,2040001),(164,995397782834733202),(166,1416267481396878667904937543216394284772524061),(167,316951037953272568580684374045),(169,123708011634809),(170,1040437629077045423),(171,1157564208629350464),(172,9298154414233064145051),(174,1139537163924217958),(181,7564052382712339865754),(186,77078245480485829779923105),(187,9224385467181551575197),(189,2596462901704283062215931483914262),(190,1966144),(191,69218862422775455957721223),(192,9335137989766461972532),(193,9445818439365111021743),(194,62871189992352237745176712),(196,9150166094738910617687),(198,67405731727066671241920652),(199,9445602249538486280244),(205,17047003262),(209,864777999537676313),(225,34713518729123249135977291286494552387241823338588),(227,77380144799411770892738717),(228,9335016388178476343348),(230,14020097521899533074492),(231,8301967182756440096913),(232,1013427027100229753),(233,6235706646177697013812),(236,77077913344508114605678737),(237,1139533865389334624),(240,9076816011044274528403),(241,5213208217849913501828722166472866),(243,13872528070710259392553),(245,16912449560),(246,9335160511064878801074),(247,945889557894546081319138025494),(248,968374537145360519),(249,77077101530108795473338518),(252,1335320),(254,5172588922933320084013672874475682),(258,59156568563266547544185103954687098884),(259,95119098552372),(262,92919806599220),(263,125905424130100),(265,95118829854772),(266,125905692565556),(267,58489946718252439734126623053209796632),(268,125905155432500),(269,774711505958502453),(270,1026915284316102788),(271,1026913085091250229),(272,1026915284114505781),(275,2596462902913688551228471345864751),(276,72845197015620544095158408),(285,596759038545247553771170816135),(286,38388006895683748143276049),(287,4482878044082744748514611005898892),(288,1035923583082487942),(289,1035927981531652230),(291,42207329829252494746943250963306168372),(293,1139547059462406231),(295,711654512695975969),(296,125358553669749),(303,68177841971287),(305,1966273),(307,77077913376038257987870882),(308,1085487370991116421),(310,103366039601204),(311,316951038063980057371968282655),(312,115457138711704185628008527),(313,102266259734690),(315,139654688088190),(316,8458079279276121550873565743300653),(317,9408924972110828724393),(318,116561117896729),(320,105016045478050),(325,959348643239198744),(326,77077212143019243320066193),(327,16711868616),(330,108203214755541699262930991),(331,1040457421293019305),(334,13872978480701446758503),(335,4868293345967529398097962876371080),(340,954845043611828252),(342,347126400220972720893749396340695752646708),(344,42373645461717139747662525823989194804),(345,981900731069595794),(347,9408924951215812640820),(349,1148557009375387855),(351,527425932572828993108897931316),(353,1080949676838232089),(355,1139537709519003701),(357,326707630253518710233325391745822972084357),(358,11274739737),(363,1139547611097506005),(365,12282388532),(366,12550823988),(367,12013690932),(370,16711745600),(371,9408965501757622247476),(374,316948316947814207631476891670),(375,103914923008052),(376,103366039732276),(377,105561169780761),(378,97867541938228),(379,846774597487591476),(380,103365100077108),(382,117656402206806),(385,316951037510550711913650044960),(386,104465886920854),(390,95118292983860),(392,5756068777312087449624),(401,702640711069343769),(411,23386858720005081275735515752432148002042584244249),(416,103366039478324),(417,860284847150874779),(418,68009641311112967805321352),(419,9445881518899099820187),(420,846771847970201652),(423,77076658808251026444042385),(425,31240913393017748497103138983756540964687900426262),(426,869298643609600052),(427,2843682612966067575857757809928964257089822745),(431,702640713217089569),(432,106115557187636),(434,626470506366834265832541364386),(435,103916399468596),(436,5756068766864579731480),(437,77380587593311190034694304),(438,106115557072948),(439,4219236426774196490002951008534662),(440,8892375593002575192173),(441,117108525670452),(442,633902378359595188228338614447),(444,103915459944500),(445,139100905906228),(446,1121528813735911607),(447,7708187197865530132002978174582861),(448,12885426200),(449,9298023808194401632309),(450,1135012671898484789),(452,9298010295745312423989),(453,633902378211998703342578843807),(456,115457101809195093984813111),(457,14905541226988472623148),(460,3914940856760319666274954059169884),(461,1121500773102043188),(463,103366375022644),(464,1139543211641413805),(466,869299742987010207),(467,1148524020670759074),(468,77077913200359936684597300),(473,139104328032343),(476,7181353014),(480,1153061708313092311),(481,116560446791705),(482,5152348602382944499068770406547508),(483,1144019320927789214),(485,42540285934636425535326250379173494946),(486,959367336615452819),(487,5172611204040011221071177312362653),(489,126458199482487),(492,1107989974219931700),(493,56825417196149820548546612),(498,106390194929469984248176671),(501,16644046915),(502,139101174472756),(503,262474421489161483201370275844),(504,846769649215381556),(505,77075441242078467832651828),(506,887298196832829572),(507,896305396087570564),(508,950348591616016516),(509,124804368744580),(511,103366375276596),(513,851275997957562420),(516,8449478085502699847732),(517,100616321007668),(518,135800693096500),(519,1116998271979683864),(520,1148524020133707828),(521,954875284611965065),(522,6383334645262242160775),(523,1026937276964839556),(526,38388006895683748143300637),(527,14020102025498287898684),(528,103363288014900),(529,1085494517682479270),(530,8449599694788474675347),(531,1148518520964980788),(532,8560329705973458854023),(533,5829873724570430832665),(534,77380144830927622167339181),(535,1040432131183157383),(536,8892375584755768672420),(537,97868145918004),(538,1035941177416278150),(539,126457260597399),(540,1035945575865442438),(541,9408924951217222058144),(543,76169411045731338307141684),(545,136353737285752),(546,38388006981253790800535581),(551,954834047623503959),(552,1139514621251829812),(553,76775866208404961529856052),(555,8377209640308586640281495921238103),(556,932334193106534532),(557,9408663730892552978484),(558,2039832),(559,986377388634980484),(560,14020097521899533074524),(561,68626425773109683751580777308383535169),(562,1107986125392363572),(563,12987084341976450572320),(564,1031422181135917108),(565,77380587593326032367927348),(566,316950433490362762365474414617),(567,77378373754321719448969268),(568,124805576818740),(569,628946386297930151885222052014),(572,104465886683271),(573,77077913330981370321977396),(574,72845197002109745213046920),(575,5172492350612421461391375986802809),(578,72845898136035275568423052),(579,1135011021691519029),(580,1026924081684217908),(581,8412517030714137452596),(582,72846230064824316528500898),(583,72845455256526777952116878),(584,963853891261874229),(585,1139516820878950452),(586,1139516820879081524),(587,1148557009375043636),(589,77078356138419625489850420),(590,108211478896886720404004943),(591,103366375145524),(593,8117526774615043514420),(594,869298643609288756),(598,77380661294713593589498018),(599,1035925232349929606),(600,968380035038961716),(601,8892371100950303678637),(603,539803519761609985081052635269),(606,21104030033899525819792412863057076249),(608,37783433390982036237852701),(616,9187564009137426866321),(618,7859114711802325475380),(625,9076662876008936013876),(626,959348643239198748),(627,9445687834966654959632),(630,1031441424602669108),(631,1080950232232017972),(632,77078356160951919358263348),(634,8560320691626505961524),(635,1121500773101920308),(638,564567155770944674382266662964),(639,1540282755446259734),(641,631422264347052794260856381492),(642,12618009843414641926169),(644,9298118361792853803060),(645,77078356138407532808126516),(652,995412629462950021),(667,1031424931592904756),(668,1031422181739896884),(672,945824880326294207709865238575),(677,84122639843380),(682,8560050449807722979380),(683,35394955179116450210970523096861966388),(686,959351393092788276),(688,116556890579009),(689,1080987620459790493),(692,100065759666229),(694,1139532216055480416),(696,1040457422299799716),(701,1139543210634780829),(702,1135030266232471759),(703,116558434082869),(706,70126147096801535897665589),(707,1031424931324395572),(711,959367337286344756),(713,42540184500301860198256344425569435672),(714,12618104421206980812825),(715,1112516666678870180),(719,69218419633342799179620404),(722,74357424264358146830827572),(726,63140905975324750946952262498361131036),(727,138549740404857),(728,1031424930250530868),(731,76473450466229845700911272),(732,1144037465621446814),(733,138555176951932),(735,76473819180403598176731188),(743,6936696433976968110220),(749,15436906723),(750,1139511321576022068),(751,14020102025498287628341),(753,631417429234187241342173872180),(754,9372053975568166846516),(757,1040435979809374260),(759,633902378470167539337678536756),(760,596756316949326748178606997654),(761,117108458594332),(765,139099160182836),(766,864791194214801463),(767,74356059200793092361044020),(768,9408965504507206557855),(769,69218419633342799179481140),(770,7674552683927042113669),(771,138552760664188),(772,8264852992934283845665),(774,5608481308422950846488),(775,11275280449),(777,140204444623077),(781,13208364209366676987945),(784,69219083806223987876536468),(785,1040432130579152948),(786,860288146155643045),(787,69218124476426572079988788),(788,1040457421158686772),(791,1040432130981806132),(792,58337681351883070110957725),(794,1153027619224346784),(799,8892362075606153855028),(802,116560447348801),(803,58035486799474759088373812),(805,103364630306868),(806,32945590051500394952376348),(808,1031427681043161140),(809,1135023664799686749),(810,106390195055573523063087129),(811,1144014369366941737),(812,631407152995700067127346233396),(814,1139528366354800704),(816,47153752236140336288874524),(817,135802303709236),(818,1639378441399271468),(825,948300458099523999769880616984),(826,74356797043522897435631668),(827,596759340149382546285063635079),(828,1135039063399170220),(829,1135037413527748780),(833,10939957300),(834,6420205617060791918644),(836,74659729681894429093560372),(837,4612122919273859915805),(841,62870046294216368882516103),(842,959370086669557812),(843,83571004416053),(845,131957436235919),(846,77380587498725151291490356),(847,869292596228595764),(848,77077913371531361771774111),(849,71637415128334463239766069),(851,67103020796430335752749201),(853,9335083936123962064948),(856,1139536058171293783),(857,4624934147632545862858515942711348),(861,310373079172572900785306824303568136929312),(864,6567730009707427373108),(869,1044961021926613044),(870,9334921801041160978591),(872,2596457950247058374395138585100320),(873,117110606028852),(874,1540282755446104086),(875,1148524020133584948),(877,1148524020670759033),(878,105565331071001),(879,114852675792881974466060341),(885,596756921707370942176278249524),(889,711647910324084761),(897,8892375604550803234868),(904,968374536339898420),(906,314474553264218049226603929629),(909,137999716352052),(914,7785390790849267400756),(917,63475357754257671850197139),(919,1148557009375371469),(920,77380661434359819607441570),(923,846766900167876660),(925,824251650474549300),(926,5172583969358076896419974768468118),(927,2576175540341175298608779342889020),(928,77078356160951921304895650),(930,74356280566225577106915463),(934,74357756485899307592335528),(935,959367336950964276),(938,940873120095352198417305010221),(940,77380587593311188155629620),(942,72846230109854814707138612),(943,127558852305022),(946,9408969986661927780404),(948,117655797940248),(956,981897982155931678),(957,38388007003782237653893214),(959,105564056264806),(964,9445881518898898518175),(965,1153061708313116862),(966,115457138711705833821421599),(971,9335137996365948010660),(979,1139497575264215070),(981,871556941372259396559292784671),(983,42373604926609097886983108837594243124),(984,631419242253896213419093295156),(988,842263300809064500),(989,9150589484786903531640),(990,1116992771199606809),(991,1117010365533306933),(999,139101643677783),(1000,5172638446277990141194655717916862),(1001,125908377215139),(1003,139102583545977),(1004,21270224108094461116484103427498426392),(1007,631424986791600399434116333730),(1011,3547417),(1012,3547421),(1013,3547423),(1014,3252517),(1015,3252519),(1017,14352044320389790793794),(1019,315820256148460409418912161102249963167880),(1020,116560447348789),(1022,3416373),(1023,1148550410023739551),(1027,41210611658986027037979724266419175572),(1028,954849988931477591),(1030,174245675893546962458379827600043261820950),(1031,127556302217379),(1032,8265145769249180598430),(1034,9445602263833949544608),(1035,954863736585379972),(1037,3318097),(1038,14610298737421724516418),(1043,8560113505701406507143),(1045,711649014467035166),(1047,3449175),(1049,3514711),(1051,109960961769604),(1052,954852191243387012),(1056,3514721),(1060,3416421),(1063,3383655),(1065,1148518522240098454),(1066,2941239),(1070,864771401797632064),(1072,7895918115861831000198),(1074,124826092412252981700476978),(1075,1134987379439861884),(1076,1143994578694602878),(1079,4686036011203080978492),(1080,77380144655277888233537695),(1083,9445818459157327061168),(1084,131951194325124),(1087,2596457951153752739106110466129952),(1088,819735405523927094),(1092,1135030266232430748),(1101,657604719426961424),(1106,14093884498192089227295),(1111,9408924968811890991249),(1116,77380661380308926490812592),(1122,8301958157414907936913),(1123,684627416702812184),(1142,116558031536260),(1174,8560194570494967881861),(1177,76473450452703651844030626),(1178,1148554810687889640),(1181,1008886589873487968),(1186,1148550411634614491),(1188,14093884498193632993367),(1190,140204444549313),(1192,1008928926440464542),(1195,77380144830929270763659426),(1196,58337607564905675761115289),(1199,549700692145365843257385468049),(1202,5030592243528567645568295047970964),(1206,8449599694789079015572),(1209,869295344537821337),(1210,316950433342788808128812285974),(1211,1013429776952729733),(1212,38386973832971928358608918),(1218,1035953269896061033),(1220,609139345558503446962976866454),(1223,16912687228),(1224,314474553190431071833931874336),(1228,2596462902913983667603504900849696),(1242,1491011),(1251,6752310062980900307046),(1265,113647291869737134771208245),(1273,1026930677478531177),(1277,1117012568181407864),(1278,1040435979809603750),(1280,9408924972108949561510),(1281,136898996650116),(1285,1116972980930379896),(1286,9150409303414520447096),(1295,67704494910301063121977368),(1313,12886237208),(1322,7121127828872801714200),(1332,138552760541308),(1334,1148557009375502524),(1335,1085494519158907081),(1341,9076667379610442629270),(1343,77380661380303427321823394),(1347,115457138711701986000461855),(1354,2150170653798176453410861072367660),(1357,115457138711705835902058558),(1358,14093884498192760234015),(1359,596749970716030616178789703825),(1360,3383639),(1361,3416445),(1362,1022438075987951764),(1363,2596457951153752788647355769126944),(1364,316950433490380778416003194912),(1365,1071984270166614182),(1366,12618144967897949855766),(1367,58492847021112349011222389082873757761),(1368,544759509646406076895413289100),(1369,3383679),(1371,2576175539736011317931827882352669),(1373,959350843068432516),(1374,871546361242029281760380190749),(1376,108203214782563847118823494),(1380,16711680064),(1381,12885884992),(1383,2039961),(1384,16644251768),(1385,1253496),(1386,136902687784984),(1387,1135012671898640540),(1388,10201530392),(1389,983064),(1394,1148557007965921468),(1399,2596440612436604691929739217338390),(1400,2596462902913983726151949458571296),(1401,106389936675054051356319776),(1402,139099160649753),(1404,1253472),(1405,1843353),(1406,123709420675158),(1407,12886155328),(1408,1130524467044843668),(1409,10939998260),(1412,9371657643955940237345),(1415,84122639171612),(1419,109961431654452),(1420,1116976830227611700),(1422,1153060608666992819),(1423,131951664209972),(1424,262470492037476332793191841836),(1426,74356059173768746019111074),(1428,115457138711697587953852447),(1431,9445818439365111021737),(1434,9445881489758954447001),(1435,711647912471830561),(1436,1148524020133937302),(1440,9408965510005369061569),(1442,139654620700759),(1443,9408974489714014150812),(1444,86321931657268),(1446,105015844151461),(1447,10268639318),(1448,69822882498114117493244036),(1449,8892235973167320187016),(1450,855784546259771542),(1451,1148522920622260386),(1452,6752301057431852613767),(1455,8892375584755768656008),(1457,3449209),(1460,140198672515126),(1462,1144045712428294318),(1468,123709353558040),(1470,14020097521897922011165),(1471,141303956013249),(1473,314470321470415540720478142508),(1475,8560320698775009566884),(1476,711652310518341665),(1478,16711745689),(1481,16711852056),(1482,574474000446768720772995268740),(1483,77380661164105355031191705),(1484,9224480046622218576019),(1485,117110203424822),(1486,467979722856854997704817434656),(1487,1148541615004549255),(1489,5192920853160968421677524556570796),(1490,9445818460804647592017),(1491,6752192961144049352728),(1493,72846082454832482526281868),(1498,77380587593332631719485585),(1499,8265100717856723771444),(1500,17047691390),(1501,77378373745318368619258013),(1502,348491517900040971826519837403558551355560),(1507,633901471333153050184327233708),(1508,4503148070659668846165739286274198),(1511,8892402627796626964589),(1514,105561169666073),(1523,72846525433422369961312392),(1528,864776896871931929),(1530,9408695262138332397718),(1532,1540314091997552710),(1535,4888645092304779248445423617441966),(1536,9224227824150620070042),(1537,316951037030912844150103130144),(1538,77077913330993465621053602),(1539,118209782268051),(1542,16712073429),(1543,9408947493956987871391),(1544,8523260544995784310824),(1551,9445818464106941358256),(1552,113260906135695),(1553,963859941059395735),(1558,77077913330981370322059426),(1559,1843241),(1562,963857191877664901),(1563,139652272169086),(1565,136901412257846),(1566,9150553435095270719608),(1568,16644841592),(1570,2040033),(1573,869298643609600157),(1575,77379554359460933263442077),(1578,532533),(1579,136354542985336),(1581,995397782700515474),(1583,15100477464),(1584,77378373722804218773110941),(1586,16712016084),(1587,609136019573621941037767655577),(1589,1085473625552068770),(1594,15100739608),(1595,316949224343213744051458818070),(1599,1148524020133937318),(1600,4686036011203080994878),(1605,116560447348777),(1606,74961223055333516502269993),(1607,1035937873579024425),(1608,123707273191478),(1610,1135023662987993209),(1611,77379554490085665703985309),(1615,77380661366797577248817318),(1618,77380661420849018577494191),(1619,77380144857962415681773744),(1625,115457101809206639528230974),(1630,1108016912255041711),(1633,1148522920622260288),(1634,74356280534697629862477956),(1637,1144031963700273247),(1638,136352328237097),(1640,8855301943827497287845),(1644,77078097884015240020369570),(1645,6494006103054195196039),(1646,1116992773347541033),(1650,1139516821281816738),(1656,136349642825769),(1657,136904298397720),(1658,1135017065918177345),(1661,633902378211913112409670434975),(1662,125355601207437),(1664,140754200363191),(1666,9408663734191759048854),(1669,4686035998005518393373),(1677,2251609936497299083896645445173292),(1680,9445881516150320775343),(1683,136353804632183),(1684,1008889887535661109),(1693,1116992771199508505),(1694,981897982155882520),(1697,9445881522747390746814),(1699,62871780364728738858016908),(1700,1148557007630377119),(1701,1026918033095172228),(1702,9445881522749269713084),(1704,981897982156210240),(1708,5172611206156221633643797888123037),(1719,107598678076773038438522948),(1724,9335137994714801275044),(1728,72846340826363998915141768),(1730,108312969494662),(1731,74357461157846294518423702),(1735,1135012667871666273),(1740,72845418376549429549342860),(1746,9445602263833748308143),(1747,9445602263833748308127),(1748,9408947493957323702462),(1751,77078097884006443927306402),(1753,9150670547930928717944),(1757,1008906380210077721),(1758,309521583664748079433361129501),(1763,1085495614643568664),(1768,16712073240),(1773,9076883578784056991945),(1781,4523492377869821477881241731743884),(1783,115457138711705835902189662),(1784,66498484090639526938181777),(1785,77380661420849022000152751),(1787,72845455265533977341075596),(1788,136352327729205),(1794,7674638256168252850309),(1796,900805695770468445),(1797,74960817064825511073480744),(1798,114852675792889672121196597),(1799,981886983952621719),(1804,1035950524204638342),(1808,9335137974922383736992),(1809,9408924972108614082722),(1813,9445881516150522241214),(1820,8892235973167320187033),(1821,136903493419072),(1822,174245343444566197243692767159547836235798),(1823,9408924951216752156825),(1828,990912328840544404),(1834,1153058410315260133),(1835,1153058409979240617),(1836,52896666541324006669254792),(1837,115457138711705834291388478),(1838,1139547611097129129),(1839,8707908163812835532964),(1844,37222603058978762911321896711393214600),(1845,136354877857879),(1857,1135026966690889852),(1859,9408852908469007302810),(1860,1153061706366836926),(1866,1116976278525108277),(1867,1040442026183917703),(1868,548888),(1870,1148557009375502556),(1871,1139547611433148648),(1872,1148524020133838998),(1873,5030592243528567605032049909596305),(1875,1040432131183288470),(1878,77380587593326032367927453),(1879,9408663734191356371094),(1884,4888650045273936086626141507813508),(1888,2596448046424512667976128757628960),(1890,9076667379610442653865),(1891,1148538315932745878),(1894,8486529194685113376822),(1895,314474553190431054238054604829),(1896,77380144830928721678827695),(1897,75264524646572878884945944),(1898,136350717378613),(1900,869296994543542434),(1904,8781695141205171814550),(1908,8892402627796626940069),(1909,1008926177124515936),(1914,571989053166296435671879008280),(1919,71939646596761015184359593),(1921,77078245444448234050519202),(1925,106390195064580722184085584),(1926,135252682399907),(1929,74357424264358147099312296),(1933,9445881521098123124919),(1934,77380587377136757714043042),(1936,77380587593330983257538729),(1937,1085497268072390852),(1941,855784545857036423),(1954,1085493417432424617),(1967,107598678058758090038738980),(1970,100065759666241),(1977,860288145685758111),(1980,981897982155915292),(1984,1116992773347541045),(1986,869299743725289634),(1990,45944641940083268456448024),(2001,8264965591174996852832),(2004,824254950418931862),(2010,70125372315538792245166215),(2013,116011228913830),(2015,100616253898804),(2016,9150409306713055330424),(2022,1121528813467394217),(2025,116561118437429),(2028,9150301217023463555192),(2030,9150598490336890331256),(2031,8892375574860163776647),(2032,9150598493085333971064),(2037,9408956492908697215096),(2038,9150337241971252297848),(2047,77078171670992086292332664),(2048,74960153085638142573183096),(2049,1085493418036633764),(2050,4990069519723467428909853051265186),(2051,1035927981732978822),(2055,131953610522745),(2056,8523220018653901873302),(2059,900820541056934020),(2072,136352327180313),(2075,11274723353),(2085,7416311777694326096007),(2087,8412724196295184293984),(2088,11275280437),(2091,1139540463332327612),(2092,8412471985919958523928),(2105,1116998268757663769),(2112,77380144848956864553672879),(2113,8264843959344669401113),(2124,702645111263600673),(2126,8412471989218493407262),(2127,8486258962214796730392),(2130,124807321936022),(2136,8486529178192438960152),(2138,1035937873579024485),(2139,1035953272043544681),(2143,124809201172684),(2150,16711942240),(2152,135252212474006),(2155,557121078272726585324201902213),(2159,9335169515514951745656),(2164,8377209640308586653792294803349591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728370 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdba11fc23f02dd 0x18dc2f6436f899e 0x60a200c4010cd2 0x1b3443841838f6e) (w 0x9b21b5c7c106d6 0x2cbc1e545cb85be 0x233419a897e8797 0x272c3918a908bab)) (q (w 0x19c618a89cc8cd3 0x3e1407b80eb0141 0x230c7a282cf0143 0x1f4c1938ed50ad2) (w 0x1cb431b8529080a 0x14a43e980a08d5f 0xb3c2028f450c6e 0x1b362948d288143))) (q (q (w 0x1b9e81b8f451a09 0x16141fc84b502fd 0x10143e984e10566 0xcd4053417f8c6e) (w 0x1c2e37b8ec08b0b 0x26f23a9ccdd1319 0xc7c460478f863e 0x29723d4c585117a)) (q (w 0x2a4a3d6ca5b0f26 0x1eb63d687990f3e 0x66c4f383a70f15 0x248a3e1c1890f46) (w 0x337407a89e71b4e 0x21143f38121065e 0x236c02c87c30b8e 0x22cc4c68a490362)))) (q (q (q (w 0x240446d8a8f14b2 0x6641f48bf08fab 0x181e3cf86068fb7 0xcd446e909f0e15) (w 0x181e1e98607014e 0xc4426f83730c41 0x3b542c285291a7a 0x149c28785290c0e)) (q (w 0x14a42938ed48c0f 0x3a0c1fc82be8c43 0x12fc13480150032 0x161445a4269896a) (w 0xfe42ad85ae87f3 0x18841348e4906e6 0x10143e986070aa2 0x12fc26684ab0a52))) (q (q (w 0x19c2ea4269896a 0x9a6287852904d2 0x1a9430587270f51 0x101413485d91e46) (w 0x9a621e86370a52 0x101431482970ad1 0xa5e134843d0a52 0x332c4798bbb13b1)) (q (w 0x234a1fcc7710b16 0x2acc3b9832d013a 0x16be39c879f1076 0xfa446183370345) (w 0xfe42d785c50332 0xf4c25a84cd0956 0x177c35a86b90ee2 0x1ce43cf8e0d08c2))))) (q (q (q (q (w 0x7341ac834b16fa 0xa5c29487d30cb6 0x149c3cf83eb0a1e 0xf9a0d1c269041e) (w 0x23044618f85042e 0xcb418a8327119a 0x1ad40d188851082 0x12ac29487d30d72)) (q (w 0x1e7c28784051e8a 0xd4a0d1c269041e 0x9c453d855901de 0x3c2c2c589490a82) (w 0x235446988c11186 0xcb418a8327119a 0x2acc5b1884113c6 0x21f444188851542))) (q (q (w 0x73639c879f07a6 0x117c1d28f2b1181 0x6ac06a88b7062a 0x162c2b385c5154a) (w 0x233444988c3116a 0x162c0df8af284e3 0xcb4466889304e2 0x29ea138cb7d0f3e)) (q (w 0x162c4a485f917f2 0x233446985691186 0x2d8c4f1832d064e 0x20ec41f8aa11566) (w 0x73437886e304e2 0x17b437186f1217e 0x18dc29487d30346 0x133425585210a1e)))) (q (q (q (w 0x10147a284b5097e 0x149c3cf83eb052e 0x68e1348211041e 0x7363db86db165d) (w 0x9c6134832d041d 0x1347ef848d060d 0x2d5c4c480b708be 0xa5e18a88c10e46)) (q (w 0x15a434b8c2d1185 0x34f414b896d0a86 0x18dc29487d304e2 0x3d1422584b5097e) (w 0x9a4108820f080a 0x17d20d1c1a30336 0x112c31b81a317ce 0x27a20d1c40504d2))) (q (q (w 0x237419683330c06 0x68c134844b0fa6 0x1efc35541a38a52 0x149c29481a300ce) (w 0x68e28782690896 0x9a627084df0565 0xcb4199860313b5 0x14a42c288ce84e3)) (q (w 0x12fc25a82690346 0x68c46782710a42 0x12fc25a844b04d2 0x68e29085290fa6) (w 0x276a138c5210d99 0xccc06689bf0bfe 0x9c410785970642 0x233c31b84050fa6)))))) (q (q (q (q (q (w 0x3ed2138c5290a42 0x21da14bc45900c6 0xc3a159c2cf0f6e 0xcde22680430082) (w 0x17d21a9c04f0e89 0x16121f5c66b042a 0x148429488cf04e2 0xbec29487a884e3)) (q (w 0x180c031828a87f3 0x15a419085fd0c7e 0xbec29484050fa6 0xdcc55243f987f2) (w 0x117e3718da888b3 0x30020bfc4df02fd 0x151c61687df070a 0x2d5c3a485670a86))) (q (q (w 0x1236294869688c3 0x11843db82b30b25 0x18dc29487d30ee2 0x137e16784051e8a) (w 0x1ce45788371154d 0x9243fb831086e3 0xc1445b83630b2e 0x3bc0b989890be2)) (q (w 0x252446985f909fe 0x2a8455990e91cb6 0xe641a5875710fa 0x1ce41b8819907be) (w 0x137c7c288df0b16 0x1e7c24688c3059e 0x2304384806711ba 0x18dc29487d3119a)))) (q (q (q (w 0xfe413881a30a1e 0x10147a286fb0aa2 0x2db42264173865a 0x1b2435f824d0572) (w 0x1df4789424d8f9a 0x14a40b98ed486c7 0x18fc3d441738a4e 0x5cc2798529080a)) (q (w 0x137e2c2840e891b 0x12342a0c0050b0e 0x5cc27985270a52 0x12362c1845e82e7) (w 0x150629385290a81 0x35c1aa822d07f5 0x18fc066875d170e 0x161436e86cb041e))) (q (q (w 0x230431b84050fa6 0x14a42b483f90a52 0x262405b88c6819b 0xfe6828832d1e56) (w 0x16ac2a7813f0fbd 0xefc1fc413f8e92 0x1f4c29480cd0e46 0x3864346845e87f3)) (q (w 0x2e1c226800f08bf 0xbc01285712006 0x1f4c09f83f90012 0x68c2878637080a) (w 0x3341df84eb02e6 0x3ba41b186c8827f 0x17b42fa86f104fe 0x9847a284b30cd6))))) (q (q (q (q (w 0x1c8c0d18637080a 0x4fe09f8363819a 0x113219bc353066d 0x8ac03182af0096) (w 0x9cc10d868f0572 0xcdc37882e1170e 0x1c8c0d18637080a 0x3343e9836316ae)) (q (w 0x1c8c4c4821a8097 0x3343e9836316ae 0x143c09f804b10c2 0x117c21c42af8a52) (w 0x117e3db8df287f3 0x218415790a5170d 0x143c31b85290096 0x1f4c1b18b57027e))) (q (q (w 0xfe4226404b819a 0x240178025170e 0x143c31b84050096 0x1f4c1b18b570346) (w 0x17640fe4025819a 0x18dc3e98363004a 0x2e52012c4eb019a 0x376c802842903c2)) (q (w 0xcb4463404b8e4e 0x237420e88b4827f 0x664056831083c3 0x10e4250832d03c2) (w 0x7f6248858b0882 0x3dcc127832d03c1 0x11340108249060a 0x124401c858b03fa)))) (q (q (q (w 0x68c29480b701aa 0x940cd86670a1e 0x19ac10d804b04e2 0x2e1c01784050bda) (w 0x1f4c31b80cd0802 0x2e1c0178529027e 0x2d4c46140218c6e 0x18c19685290d2e)) (q (w 0x19ac10d80210462 0x10145c385ed005e 0x2a6a010c0cd0c6e 0xa5c5ff40399996) (w 0x9341678ec501aa 0x233403390510d5e 0x1f4c01785e7065a 0x149c31b8529080a))) (q (q (w 0x9406681a30a42 0x176437886e30a1e 0x8c41fd40258042 0x1abc46180d50862) (w 0x33431b90510d2e 0x14a401280210dc6 0x9407286ae804b 0x8619680210dc6)) (q (w 0x10040bf82111da9 0x84552896d170e 0x149c31b8529080a 0x3342a0802182e6) (w 0x17b41779056804b 0x18dc20286671af2 0xbe012802102e6 0x2d5c7b980390335))))))) (q (q (q (q (q (q (w 0x83c26f4039871a 0x33401080050a52 0x194426f404b8a4e 0xcdc5ab87cd12ae) (w 0x12c2cb8b8707f6 0x9406b80e9005e 0x841f5800505b6 0x10143e981a3019a)) (q (w 0x148429386370a52 0x1f344ab84f48043 0x1f4c19b8b571f0a 0x165c3a883eb0a42) (w 0x2e1c3788527080a 0x382c30140258c6e 0x14a43e98cdd059a 0x8429389cb15b6))) (q (q (w 0x12e0318602805f 0xbcc0048011005d 0x8456d80251396 0xf9449140258a4e) (w 0x22142ae88411f82 0xd2c552841f02b2 0x1d44505803701ae 0xbe3d186ef057e)) (q (w 0x102c3658fc110c1 0xbd2066c40907b2 0x56637880e581ae 0x940ac86cb1415) (w 0x18dc5c385270042 0x128c28c8088804b 0x6242c5880c8113 0x2a943dd87851522)))) (q (q (q (w 0x282c01b80d70696 0xde37786e9057e 0x279c025831d1319 0x272c07c80370632) (w 0x15c473585970fa6 0x1ad4352850f1492 0x2b6c45981bb0bea 0x1484293802114b2)) (q (w 0x133425a844b0112 0xfac5c386ef004a 0x102a01bc4050c6e 0xf62025c121018a) (w 0x396c1c6804b01de 0x211441d87e71566 0x1640dd858b0b8a 0x2d5c3c3404b95b6))) (q (q (w 0x2d64025898c80b3 0xbc565404b8312 0x164548804b019a 0x1ad44598089006e) (w 0x12d422586b90d4a 0x196c01284ab099a 0x2e1c2fa86e90dde 0x296429487d30b2e)) (q (w 0x149c0108a490a42 0x101431b83eb0a1e 0x2ab41a58e3c804b 0x151c2ae80ef093e) (w 0xafc50580d7154a 0x39ac0128219080a 0x12fc25a82691b66 0x6ec2e2883b1542))))) (q (q (q (q (w 0x12ac0c484cd1166 0x148452c858b15b6 0x149c05d850f1492 0x8dc592402f8042) (w 0xbc5ea82db0b4a 0x171441d8ab30072 0xfac3e981890b16 0x2ec73584050c6e)) (q (w 0x6ec255850f1492 0x1334459852114b2 0x149c012820f131a 0xbe371802115b6) (w 0x29fa01bc56708b1 0x279a01ccf030d5a 0x3fac1ab81e5056e 0x24042ad80390b06))) (q (q (w 0x1ba40178a91006e 0x296456d85290fa6 0x101431b83eb0a42 0x143c52480bb1cd6) (w 0x846d984bf099a 0x369c5ea402f8a4e 0x1f542a482e70b72 0xdcc17789010ab6)) (q (w 0x2b6c4c68751018a 0xd2c24f403794b2 0x171c41e8aa3083e 0x25b42a887bb0f86) (w 0x1ae435286b5006e 0x6ec01785ed0cb6 0x12d46d988b304d2 0x1f4c25584cd097e)))) (q (q (q (w 0x148452c8adb0a52 0x143c29380211492 0x83c202863707d6 0xcbc56d402f804a) (w 0x84012820f131a 0x1b4c7f640378a4e 0x10641a58305089a 0x2bbc601841f01de)) (q (w 0x2a9c41e86cf1546 0x62439c858b0caa 0x1b1a01cc55b0362 0x1c8c3db874d19b2) (w 0x102448080391522 0x196c01b89e7013e 0x18dc20287d30bda 0x83c2908a5915b6))) (q (q (w 0x39ac16d80250432 0x143c0108a490176 0x1b0a01bc02f0a4e 0x10242d2874d057a) (w 0x179c5ea82db0176 0x1f4c01780370dc6 0x83c4c6863715b6 0xbe0108527004a)) (q (w 0xbc012820f0ea5 0x9629485270042 0xbe4b682ef0ed9 0x9b43b1908108a1) (w 0xbc27990df096a 0x17b437486f10dde 0x9454786671af2 0x8431b84050fa6)))))) (q (q (q (q (q (w 0x24cc81840258a4e 0xbc1b29030805f 0x1f4c33390df096a 0x94293802115b6) (w 0x1e1c159874c805f 0x30b43db88111fd6 0xc4c19d8a911396 0x22241c283891322)) (q (w 0x292452c814b0362 0xd2c54786ff0aa2 0xaf434886c2806f 0x36cc4fd90311896) (w 0xdc48085670aee 0x1b8c37885d90bce 0x148456d86370fa6 0x149c010802f0a1e))) (q (q (w 0x248a01bc285004a 0x6ec0d388b31a8e 0x3b443db8a911322 0x36cc4fd8c4b057a) (w 0x15442b3815f02c6 0x19a437a40398696 0x6c419e89910626 0x37e401c89010712)) (q (w 0x18dc3e980370802 0x29242908a5915b6 0x1bfc27485510a1e 0x149c010802f151e) (w 0xde142834b004a 0x10042c080390705 0x1ba42a280970e96 0x18dc3e98285006e)))) (q (q (q (w 0x29242908a5915b6 0xbc54786ff0a1e 0xde01285270042 0x150c4c88daf1521) (w 0xe448085810362 0xd2c547855114b2 0x1a3424685c28073 0x22144fd8a911082)) (q (w 0x1b7c2b3833b1322 0xe141c187a3037a 0x196c33580391596 0x165c8018b870bea) (w 0x10143e9834b006e 0x148452c8adb0c6e 0x1bfc2a8850f1492 0x149c010802f151e))) (q (q (w 0x150c7ff4037804a 0xe9c3db8daf0f0e 0xb4c1d283de8073 0x6ec0d388b31246) (w 0x1ce42c58aa70332 0x279c01c8a910312 0x1ba432d866b064a 0x165c8018b870bea)) (q (w 0x2b6c31b84050fa6 0x143c524852114b2 0xbc54786ff0aa2 0xdc01285270042) (w 0xb4c25b821a806f 0x69c4598923153e 0x27ec6d981990376 0x12e1678ed48073))))) (q (q (q (q (w 0x240437f803906e2 0x162c0c4873908da 0x2c445940399b66 0xdc425381990376) (w 0xe413f8ee9050e 0x159c2bb8db313f6 0x1ce42c5846d1202 0x15445488b450312)) (q (w 0x3c6c69d40398dfe 0x1b2445c86e90f76 0x1014335827f0bda 0x2a3c01b80390f6e) (w 0x143c5248025005e 0x8456d852114b2 0x22629486370a4e 0x3b5204bc4611a75))) (q (q (w 0x22e2058c5810566 0x2c42bb89fb0096 0xe43db8089012e 0x2b6c31b85290fa6) (w 0x143c524852114b2 0x840178a8f004a 0x2b6c81880370a4e 0xbe01285270042)) (q (w 0x25b4552840104d1 0x37e201bc02f080a 0xe601285270042 0x12e2db87c11e41) (w 0xcf437389911521 0x24041c480eb0ab6 0xf9c1a5819902b6 0xc4c4e58f8507c2)))) (q (q (q (w 0x1f4c43b817f12da 0x148452c8adb0a52 0x2a3c37f850f1492 0x8431b802f0096) (w 0x10147a280250a4e 0x22601c82cf0422 0x9145058e0b104d 0x11b448084251a76)) (q (w 0x1edc54887390b16 0x84416780890f22 0x29242908a5915b6 0x12c54780250a1e) (w 0x101431b802f0072 0x14a476a85270042 0x3b52025c0250a4e 0x22629380250a52))) (q (q (w 0xc1c07b84252001 0x149c3e98f850142 0x1bc42cb80250042 0x19ac0178b87154a) (w 0x18dc202804b0bea 0xe469d8089059e 0x149c010802515b6 0x7ba012ca890043)) (q (w 0xbe5598aa10b16 0x38aa01cc58b0299 0x1f46cc404b8f6a 0x164454340898a06) (w 0x2862bb8df0812f 0x232c033814111b5 0xc8428a852f119a 0x2c40a08a368163)))))))) (q (q (q (q (q (q (q (w 0x31651180b18a42 0x312066c0b11425 0x143450a40c58282 0x2c406280cd00ce) (w 0x282c24c86048163 0x65c09a81310b6a 0xd0450540c58322 0x259c7d484030c96)) (q (w 0x1cea066cf2b05b6 0x3360668fc101c6 0x1d9427085db05cd 0x8c414588c70b0e) (w 0x1c8c16d8133060e 0x10418540eb8b1e 0x81c162823116b2 0x3ac21f8b570516))) (q (q (w 0x3ae39182db1176 0x138c07bc28b1195 0xc9c39482db03e2 0x230c7b2872d09be) (w 0x5662c788ca826b 0xa04182415b918e 0x232c145823104aa 0x19442c3820f0c72)) (q (w 0x57e1938f651176 0xc141408dc704a9 0x22ec14582ef0462 0xc9c39684df1196) (w 0x32020b1c8c31eca 0xe347b988b70b32 0x19c46e88bb02e7 0x232c7b282db0866)))) (q (q (q (w 0x15720bfc8c3064e 0x8c413988c7067e 0x237c0bf830516aa 0x58c27184330e46) (w 0x42c446581591176 0x1cb426f8ea702be 0x4d44668f6505b6 0xc120acc8c3064e)) (q (w 0x341411888df02e6 0xffc13682070516 0x232c03388dd02b2 0x4d4466815f2162) (w 0x1cb426f88bb1d4e 0x230c7b2832705b6 0x5665bc88ce826b 0x22dc46f8395156e))) (q (q (w 0x237408788b501d6 0x3d94033828b06e6 0x230c193872d09be 0xdcc1b486f9026a) (w 0x19c46e88c3064e 0xb6c465826d02bf 0x137c7b2865111a2 0x58e46183270e5a)) (q (w 0x45c0f8810d02b5 0xb6c39684df02c6 0x4d44618f65064e 0x301c0f888c682b7) (w 0x1144033822b022e 0xc9c2c782db1176 0x43446341639eca 0x1964183417383e2))))) (q (q (q (q (w 0x42c20bfc2db0e46 0x13fc39984190dd6 0x16644468b63105e 0x22ec0bf88df114a) (w 0x1c243d088d10df2 0xe548588c808323 0x10fc46f81330b32 0x58c46e80eb81d6)) (q (w 0x5cc466815f02b6 0x42c45b82db11a2 0xc9c465858f118e 0x230c7b2872d09be) (w 0x8ac0c84197826a 0x42c45b819709aa 0x237407788bb118e 0x23340af815b02c6))) (q (q (w 0xb6c09a858f02e6 0x3d9439684df064e 0x64646888cb1186 0x185c2cc83951901) (w 0x13540bf8fdf11be 0x3ac11882db1176 0x6440878041116e 0x23740b988cd02be)) (q (w 0x2344465858f02c6 0xc9c16d872d09be 0x56c09a88c31eca 0x8c4020825881d7) (w 0x161c107863901ee 0x137c7b2813501d6 0x3ae46183270e5a 0x19c46540f791b2)))) (q (q (q (w 0xeb401a8ada826b 0x57e16d869e82b7 0x12ac11986a30d91 0x85c30b88d92162) (w 0x2a6c44788411902 0x1c5445a8c610f26 0x3bd20b1c8bb0e0a 0x42c411988c9180e)) (q (w 0x57c0b188cd1902 0x22ec7c283a31db2 0x22dc0e888cf0b22 0x56c46e838d0756) (w 0x29a0afc3ad11be 0x22345b1815f03ce 0x74446785911536 0xe3446d87050f26))) (q (q (w 0xeac45b83ad11be 0x57e468815b11ba 0x1c3433985991965 0x148c46988cd119e) (w 0xe340af80010a22 0xeac45b83ad11be 0x57e468815b11ba 0x3bd421882870b9d)) (q (w 0x24b411988b516a2 0x185c82c90b10e2a 0x16f43e58733000a 0x232446e86fd1176) (w 0x237c387879111b6 0x744467416391a2 0x2d8c07988db02c6 0x237c2cc878d111a)))))) (q (q (q (q (q (w 0x2322079c79111ba 0x5ce46681638a1e 0xf441ea83d701e6 0x57c1c688bb1f0a) (w 0xeb41d588b702b6 0x236401088c881e7 0x29a079c8cb01e6 0x3cc07b415b8ca2)) (q (w 0x28e43d089d682bf 0x166c04781788323 0x29c002878e811f 0x2d3c4ec8a29176e) (w 0x28f20cbc3c90b7a 0x29a0cbc19715fa 0xc417c41a384ba 0x74618f80a68377))) (q (q (w 0x9b20f0c71b0f0d 0x83c05341ef8de2 0x7f628e8a1283e3 0xbd2107c5131425) (w 0x8de067821b85be 0x65a124c36d0691 0x1c1c517424d8a3a 0x1e7c41f8b630e66)) (q (w 0xa245de425d8dee 0xb2417c81c3042a 0x83a0e1c7b706da 0x1d620cbc197049a) (w 0x86439b420f8f82 0x93612e85c28433 0xfa41f182dd1699 0x9a606785ca84bb)))) (q (q (q (w 0x2a22138c85505fd 0x9fe0e5896706d6 0x29cc30a86a90c21 0x4b433980450086) (w 0x3f645058a670eee 0xf7c1248215071a 0x20543e58c6b12b2 0x259c369869505ba)) (q (w 0x198c17c81cb023a 0x162c5a285bd03de 0x2a3c39c81970312 0x14d2022ca9104fe) (w 0x282c022812d00c2 0x13ec0e58a591fb2 0x40c8254061832e 0x13ec47685350207))) (q (q (w 0xa5e2c58c8084ff 0x66c29489f315f2 0x65c16f806104fe 0xf7c1c682150492) (w 0x7d44ac82070396 0x1a54033898f05f2 0x65c0e58d4b04fe 0xb3c4ac406185f2)) (q (w 0x13ec5db820701fa 0x3f617c81f5032e 0x31ac3e580670a69 0x9b44ac83e305ba) (w 0x72c03082150c4e 0xbe40fa819709f6 0x1adc2f6427f81fa 0xfd44ac83e30d7a))))) (q (q (q (q (w 0x40c10a862710f2 0x7bc0e5827f00c2 0x9a417c81f501fa 0x12246358a3480c3) (w 0x12240f141038a52 0xf8c081853500ce 0x92410c83a512b2 0x65c27d81cb00c2)) (q (w 0x18617c81f501fa 0x18452c8045146d 0x7d415b8a88808b 0x18602281cb05f2) (w 0x73207ec6ed04d9 0x1aec30f80a7040e 0x72c48a80050b1a 0x13ec51a82b70332))) (q (q (w 0x28b43cf819703ea 0x40e515898f0ca6 0xe9c1398ca507c1 0x8541038648839b) (w 0x25343d98533039a 0x78e16e81f50002 0x186a0f7c695146d 0x1a1c539822504e2)) (q (w 0x14a426942258cfa 0x5d436289510932 0x29c51b822502eb 0xa24103838d14ce) (w 0x3ec0e683e1042a 0xadc1d487b718d6 0x248c5448d271396 0x198c0cb84fb00c2)))) (q (q (q (w 0xbe40fa85e301fa 0x9b416d82dd05b2 0x18405281e280c3 0xbe407e866304da) (w 0x78e18f89c080c3 0x3b0425585290385 0x1cb437b81030332 0x261463583e10f06)) (q (w 0x79c4368aa30d0e 0x85410380a703c6 0x3f416e87b7039a 0x9b416d82b703aa) (w 0x1e7c0cb87090bc6 0x198c278898f00c2 0x23a20e1c2f903ea 0x70c0f1c55b063e))) (q (q (w 0x1edc0e68207014e 0xadc0ea80fd05ba 0xb6c33184f1131e 0xbe40fa806104da) (w 0x73410380a7010e 0x198c07e82dd0f6e 0x178c030826d05b6 0x40c0ba82f903ea)) (q (w 0x72c0e682150512 0xea43db8c6b03aa 0x65c27d84f1056e 0x7d42f180fd0cc6) (w 0x18413682dd05f2 0x40e5db8a34810f 0xbe40fa85e3010e 0x18413682db201e))))))) (q (q (q (q (q (q (w 0x20245154061810e 0x5d657d813c810f 0x28d20e1c6951425 0xc7c51141cd8a4a) (w 0xc7c52c41e79372 0x79c0534225937e 0x9b43e3825c8493 0x2edc24f824884bb)) (q (w 0x65c27d825d0a6a 0x28da124c17505f2 0x494124425d9916 0x27cc70486ba84d3) (w 0x24042ad814e84e3 0x1e5439c89cb1246 0x8ec647814c829f 0x2a9c1c6864f0c9a))) (q (q (w 0x1ce44cc8af110fe 0x78c14986f70f2a 0x85441b82730cee 0x1e540a782710432) (w 0x2edc05382251996 0xf240cd82690a6a 0x66427d811d1d32 0x2d1412481cb03aa)) (q (w 0xb7c16d819700c2 0xbe40fa82dd18d6 0x3ec0bd414d82ea 0x1f3c4e58a591246) (w 0x1dac1f08551071a 0x263c3e080530336 0xb7416d8c6b029a 0x5d417c81f501fa)))) (q (q (q (w 0x2d1412481cb0332 0x4ac0e1819700c2 0x1e544cc412b8492 0x5320e1c739029b) (w 0x53639c8ccb0ca6 0x4ae0ba80a50255 0x8940538bb71455 0xe7407d800683c7)) (q (w 0x88c48a89bb153a 0x2d1471c8bb7000f 0x78c0cb84fb1996 0x5d40958533008a) (w 0x14a412e404580c2 0x4ac2998045014e 0x11603082f90336 0x11416d800503dd))) (q (q (w 0x742022c12b0a66 0x20c4dd4061976e 0x14c2498529146e 0x4ac2998045131e) (w 0x9b2022c175032e 0x77c3e4881505ba 0x11617c8175008a 0x167c01b825d014d)) (q (w 0x307c3638e8909a6 0xe9c1d4868f178e 0x1141f6836d06aa 0x7e4635894d15f6) (w 0xde0228361023a 0x2544744844909a5 0x17a420681e08107 0x254404186c50cf6))))) (q (q (q (q (w 0xe9c1d4868f1a42 0xdb40cb84fb06aa 0xdc57d804507da 0x1141b08c6b166a) (w 0x67445540379606 0x20e127891911ea 0x78a01bc03702e9 0x532095ca2b0a56)) (q (w 0x28ec27381a10e2e 0x14d20a6c8f11376 0x13ec71c8bb709a2 0x13ec0a64175832e) (w 0x14ac29481e6829b 0xe340ba80a7029a 0x11bc31a813d0256 0x65c5818355031e))) (q (q (w 0x1141f6898f0062 0x774051803715f6 0xf9c15e813c8147 0x72c5818355074a) (w 0x4ae57d804506da 0x156c09b806111d1 0x1bdc018834b1322 0x1860cb83ed131e)) (q (w 0x249c2ad80fb1c79 0x332c03089cf1206 0xc41a5819709f6 0xfb43d6898f0dee) (w 0x4ac041803703c6 0x1140188afb0146 0x1860cb84fb1a4e 0x2964041c14f1521)))) (q (q (q (w 0xfb44c7803100c2 0x4ac01b8afb008a 0xde57d813d014a 0xdc0f187c70279) (w 0x40a051cafb00c3 0x403c01b87b715f6 0x1ecc54480370f6e 0x20a052c0370f6e)) (q (w 0x263c018813d0f8e 0xdc57d804507da 0x242a041c0a50146 0x1bdc18f88e9088a) (w 0x1c0ba40fb8cae 0x3bc71e8b09049e 0x29c5db8965026e 0x1c2437b87cb01f6))) (q (q (w 0x29466580830e5a 0xd2c0cb84fb0146 0x2bec1f6898f0062 0x11401b83dd0f22) (w 0x17e477f8a2e800f 0xbc27f867d0832 0x1d5c30b887d1542 0x201c09b80ef10de)) (q (w 0xc41a584fb176e 0x1e4457d836106da 0x162c39c8007006e 0xfb44c786f70e5a) (w 0x8a017c197008a 0x3c2c53788a10956 0x23a44e18841036a 0x22144dc86831382)))))) (q (q (q (q (q (w 0x1d5c30e861f063e 0xc41a5899110de 0x4da011c6f70e72 0x29c011855b0be6) (w 0xc439687cb005e 0x1e4457d83ed131e 0x1dc40038045006e 0x2dfc01b4007832e)) (q (w 0x1e0038ad10a56 0xdc51d87b71469 0x1c61b4023800e 0x2bec03080a50046) (w 0x2c62003cad3000a 0x32345678007000a 0x1c07080a7159e 0x18640d0824c8047))) (q (q (w 0x21c227898f0ca6 0x28ac0e48a2d122a 0x65c27d8b19161e 0x2bec2fb80e11692) (w 0xbbc4ac8acf0b3e 0x1c03a864316be 0x364167811d03f2 0x8e01183c902fa)) (q (w 0x8c017cb17000d 0xde11a8e388047 0x10ba022c05f014d 0xdc0e8405f85b6) (w 0x17c4dd8b1f005e 0x3842a580e7145e 0x107a003c023000e 0x29a011c35b0ab6)))) (q (q (q (w 0x1e7c512402f84b2 0x15d42b28014806f 0x20e5a980a680c3 0x233a043c4750d89) (w 0x296400380a38642 0xc541d689bf0002 0x452c83ad137e 0xf47448eea814b)) (q (w 0x1d244a78e23183e 0x1a1c38f80a50f0e 0x18ac50b40a58f6e 0xb2414840a5814a) (w 0xc1c115840281b3 0x2aa07dc2db1e1a 0xa94415807d00ca 0x319c183810701fe))) (q (q (w 0x138c2018b5701f6 0x225c5a4826d0866 0xb6c17d84270cc2 0x40e52187230ee2) (w 0x8ac14d848b0155 0x14e403e83f3012a 0x42c30688c7061a 0xb6c4298307021e)) (q (w 0x632095c3bf0e46 0x426209ec5b30a32 0x40c5c488930256 0x6640db81ad037e) (w 0x232a081c3c91486 0x7a095c10302b2 0x174c08f401f898a 0x2e7c25d84cf002a))))) (q (q (q (q (w 0x3c0a08fc3450166 0x2e7c13082a10a9a 0x131400181671562 0xdcc2b780110152) (w 0x3c0c3a480148153 0x76416a82a10952 0x2b403f8081173e 0x1c8c2b7811f0152)) (q (w 0x1fc2e7823e8153 0x20aa08fc26506f2 0x23c20a6c8e103a6 0x24520a7c58f03a6) (w 0x40c57c41598a4a 0xefc1ec41038256 0x69439188e10257 0x24820b3c103035e))) (q (q (w 0x1de20bac78b0f6a 0x5d42ce85a3003e 0x12bc1de82a5054e 0x7e16d873d0482) (w 0x15cc0bac0031229 0x6642ce85a30ef2 0x24145ab807f077a 0x13ba0c6c6f3034a)) (q (w 0x24520b7c16f03b2 0x6340b7818f8ade 0x2fd45ab837900fe 0x24143798199003e) (w 0x69416d81670e7a 0x63c0ba401f8206 0x24145ab83bd00fe 0x24520b7c2db0e7a)))) (q (q (q (w 0x10c02480a98152 0x7c0b7830f06a6 0xb6c39e86f3120a 0x69439181990792) (w 0x20aa00fc1670206 0x1964118830d01a6 0x214c868830b08b6 0xb6c0b3801f07b2)) (q (w 0x7e08181a50e46 0x1c8c00f812b1231 0x7e08181a5037a 0x2540558069142d) (w 0x1f408784af0482 0x1c8c16d83071f46 0x3ec1f84069877e 0x24647d183bf00d2))) (q (q (w 0x1a639188f51156 0x8ac1f9820707fd 0xb6c07d8f0d060e 0xf3a07dc3bf0e46) (w 0x12c45784cf0ade 0x4ae1df889b10f2 0x12c0e38789001d 0x22c2025c5a70f6a)) (q (w 0xa940ca848b21ae 0x12c1838f130a72 0x42c07d812b01c6 0xb6c2d383bf021e) (w 0x6bc00f80690e46 0x40c0dc81bd034a 0x148448a404b8332 0x26434c84a9086e))))))))) (q (q (q (q (q (q (q (q (w 0x1de420185a30976 0x30446281691d0e 0x24144158861017a 0x1040544099986a) (w 0x241404c8047009e 0x1354115817e808f 0x63c023891506e6 0x11e48283c905b6)) (q (w 0x1bcc023850d1229 0x6bc00f80690096 0x4740dc81bd034a 0xb52023c1990206) (w 0x1a6c4788e050b1e 0x33ec60787b50ba2 0x169c471872304e6 0x3de40a386a68097))) (q (q (w 0x994478856b0abe 0x9ac62d828c8133 0x30627282a88153 0x169c05480990095) (w 0x23fa025c01b077e 0x43c085804b115e 0x1a4023832311c2 0x6f40d281af003e)) (q (w 0x6641e481030372 0x169c35082c2803f 0x169c35088d9003e 0x1802025c01f008f) (w 0x28d42b780031602 0xab403e89770052 0x13bc4b185a71162 0xefc09982db0136)))) (q (q (q (w 0x6e41e485a70d42 0x1a8443c804b11b2 0x169c1df809b0216 0x7c0cc82db020a) (w 0xc0d289208007 0x17341a3402991b2 0x13f40b282730b92 0x1a14201830d0056)) (q (w 0x10bc5a4812910f2 0x66416d89630052 0xa600f80bb0e46 0x3f4707826500b1) (w 0x1a142018cfd02ca 0xb6c3bf8b490252 0x12e05d85f70e46 0x15cc04284c30909))) (q (q (w 0xde47078b9f02d6 0x1ba45ab83b70f0a 0x1340278615193e 0x1ed40258c23022a) (w 0xf240148687128a 0xc00f87230332 0x33142aa873a8053 0x9ec500862d03f6)) (q (w 0x12e119872305b6 0x2d241038e970a75 0x19645ab84d509de 0x4cc094804b12c6) (w 0x7c00082db0052 0x173c67e82f88053 0x2ec16d81290806 0xa400b80b70f62))))) (q (q (q (q (w 0x22da014c01f0332 0x22d2025c1af033e 0x23c2026c04b0856 0xa4026819f0a4a) (w 0x564026404f8006 0xa60018029009e 0x13f421085d1053d 0x4a425684030f6a)) (q (w 0x1f43d880bb05b6 0x1834449804f823e 0x6940d48a43118e 0x168400f81990792) (w 0x1340258113021a 0x12e00180290212 0x20ac37980e3009d 0x13402588b7120a))) (q (q (w 0x4242d0810d0226 0x6641e480030052 0x6944674003803e 0x444014cb891232) (w 0x131c775404b8212 0x1d2c0c58089005a 0x4f43e882b114ae 0x76c0718a2b018e)) (q (w 0x253c52c8fa300fa 0xf240dc81bd1156 0xefc02580010332 0x103c00f80030052) (w 0xf2401483bf0266 0xb6001801f0002 0x5943e883b70291 0x13f42be8cfd1022)))) (q (q (q (w 0x100c26a868501fa 0x17745a481290f62 0xb4213877f01fe 0x40cc83c905b6) (w 0x12c00f80bb0bee 0x6b4470402d8006 0x67c47a404b836e 0x474213804b143e)) (q (w 0xb4001877105f6 0x426484188ce8097 0xc016804b009f 0x134023804e8007) (w 0x84c17b402d803e 0x100c277813110f2 0x7dc35081931792 0x26c8088eaf0b4e))) (q (q (w 0x2484023c2db077e 0x7c0d281990006 0x6346c384028097 0x15bc2908c970d66) (w 0x12c3da84cf122a 0xb6c0d286f3120a 0x11c31180bb0e46 0x11e0cc801f0006)) (q (w 0x232c2b785210d65 0x57c18782390806 0xb6c0238a4311b6 0x439181990792) (w 0x7c00186230176 0x15dc4654047805a 0x224c1a787af1a7a 0x52c467860d037e)))))) (q (q (q (q (q (w 0x12e014819903e6 0x24ec07180a11455 0xd3c03f8eeb07b6 0x12c0dc81bd1156) (w 0x7cc0fb83f30806 0xefc04d90111d5e 0xb6c01680470052 0xb600f80030332)) (q (w 0x11e3918b4909c5 0x33c00d819f1055 0x10bc02384e301ba 0x7c001802d084e) (w 0xe1e482db0e46 0xb6c23c84331ee5 0x6b409d8a588037 0x1174491401f95f6))) (q (q (w 0x7e082811d003e 0xb649d81ad1055 0x263a023cb370c11 0x16641ca904f1902) (w 0x297451e814f03b6 0x424001819f035a 0xb4023801f0b62 0x2bec082810701fe)) (q (w 0x1d3c6c285568097 0x427463b891509ae 0x1e9c37c814d131e 0x246c3ce81b71996) (w 0x12c4938919122e 0xb42d88047003e 0x424082810701fe 0x2bec00182db01de)))) (q (q (q (w 0x22ac0d988f4803f 0x1034232868506be 0x3740968065004e 0xf2408e8a430332) (w 0x24ea016c01f15f6 0x4b4392801b0e56 0x12e08e8a431692 0x285a026c71d0bc9)) (q (w 0x22ac02cc12d00e2 0xb402588f50366 0x2bec1e48199003e 0x12c0708a2a8097) (w 0x2c3a025cafb1232 0x1c44774065836e 0x66409681b706be 0x1a600f804b00ca))) (q (q (w 0x6fc453806f0c1d 0x7c0cc8529025a 0x312038c04b00ca 0x22cc00d83bb012a) (w 0x144c26a80711246 0xf2408e8a4305b6 0x66409681bf15f6 0x7c0258065009a)) (q (w 0x114a038c0690006 0x2160268ea30e52 0x11c00d872b1135 0x1c940348071010a) (w 0x12c0df8065025a 0x47452180030332 0xb400f8afb0792 0x23d45a480588037))))) (q (q (q (q (w 0x5c40cf81ad008e 0x66457d801f0036 0x108486b81648037 0x10c349401f80fa) (w 0x11e19980f6805b 0x22aa025c01b0792 0x233a02cc893037a 0x336a032c1b9037e)) (q (w 0x1fc49d83ff169a 0xed407180d30806 0x13418584651ee6 0x253c52c871d0736) (w 0x352c1ff406985b6 0x14dc03f841519b6 0x3dcc071860d0806 0xe6c026830b08ca))) (q (q (w 0x6f452188db0e3a 0x6641e482db00d2 0xa4025814b0006 0x1a600d806500b2) (w 0x100c0138e59060d 0x9b417a807d1ee6 0x231c38e80278866 0xb6c52188db0c1a)) (q (w 0x38c01340718296 0x253c52c8fa30e3a 0x43c0858071037a 0xa4032805900d2) (w 0x6c0cc83c905b6 0x158c16540278096 0x2eac25d84c50996 0x254071807d1c0a)))) (q (q (q (w 0x21e4296836e8053 0x8ac14d80291f82 0xa604a810b021e 0x11a403e848b0159) (w 0x3f047ee80cd01c6 0x3eec370871d02ee 0xeec04a8029060e 0x38c00f402985b6)) (q (w 0xb6c26a84031072 0x61200fc10b021e 0x58472b8f1300f2 0x1f14000871d07fe) (w 0x259c7df84cf0a5a 0x7c00681f512c6 0x7e16d810f0052 0xa649181a511b5))) (q (q (w 0xa40d2852d1225 0x12c0cc8027003e 0x12c0138c5f0036 0x6c67988da803f) (w 0x229a014c0270096 0xa40dc88b30a5a 0x7e013804b003e 0x22cc02683731151)) (q (w 0x7c02580030372 0x166025801b15b2 0x1fc2658f731225 0x8c466880ab0166) (w 0xf2443c80430092 0xffc06980e30332 0x33f401640498806 0x3f3472a8241078a))))))) (q (q (q (q (q (q (w 0xffc02484cf0f8a 0x434418584650806 0x438e839b009a 0xc0cc83c905b6) (w 0x69402c801f004e 0x20434940038052 0x3dcc4af84791fc2 0x133c4b38091091e)) (q (w 0x37dc04089fa805b 0x1b84372824102ee 0x17ac18281cf019a 0x12601684cf07b2) (w 0x100c186864b1415 0xb402483bb1ee6 0xc4918a8912ce 0x7c02c8029034a))) (q (q (w 0xe0cc804b004e 0x311448081af11b5 0x6c001804f0096 0x6e3a18d4c8007) (w 0x7e4de80671375 0x9e0a085851415 0x29c49b832f1485 0x146c57a8a0a8053)) (q (w 0xb65218867106e 0x259c72e83191101 0x24dc014802d0fae 0xa643388791486) (w 0x17ea016c641101d 0x7e408e83c9027e 0xa443c802d1416 0x9c0fc402d90ce)))) (q (q (q (w 0x29a013c029005a 0x5c01340298c86 0xb60038a54804f 0x1c92024c7990311) (w 0xec40c1404b800e 0x13e1d8845e809b 0xe2a02cc2db1649 0x1bdc3bd40658e42)) (q (w 0x1c61a886c080d3 0x9e203cc681044d 0x1e8c137407d8df2 0x20619684bc80ff) (w 0xea042c70f02f5 0x1374123403b8e26 0xbec5b48d048113 0x25632080a68123))) (q (q (w 0x29a04cc2c1014d 0x824053409b858a 0x2a610380a68143 0x29a055c2b5014d) (w 0x18ec05340ad859e 0x2de31c80a68167 0x29a062c63d014d 0x18cc05340c78c5a)) (q (w 0x3ee16880a6819b 0x29a07ec2b9014d 0x1cc053406f80de 0x1d603a80a680e7) (w 0x29a035c06b014d 0x834053406380c6 0x45611580a68207 0x29a08fc22d014d))))) (q (q (q (q (w 0x8d40534129845e 0x4c611980a68257 0x29a099c20b014d 0x1b4053413b8422) (w 0x4f611880a680db 0x29a09fc255014d 0x96c053414784a6 0x29e12b80a68293)) (q (w 0x87a0a6c2450439 0x2b40a4414f848a 0x2174002888082b3 0x586199832d0642) (w 0x59601480731b01 0x18c20b3c7230335 0xf2a0b4c1d51f0a 0xb6c34a416f875a))) (q (q (w 0x5d655d88ec82e3 0x1a1c3af83f70c15 0x5de43483fb10f2 0x5da0bdc1310609) (w 0xf9a0bbc879018e 0x1c6449a417f815a 0x5de38f81768307 0x217404a87c71a01)) (q (w 0xc941948a0b1102 0x231c43c832d0626 0x280c505418582ea 0x5d446381610313) (w 0x5de0bb886882c3 0xcb4199813913d1 0x2b401481a28317 0x63e03a8148831b)))) (q (q (q (w 0x3e120c9c075005d 0x28601789fd0142 0x9ca0cac13d02c1 0x31fa0cbc09b01fa) (w 0xdcc0dd419d8262 0x4d609a88dc833f 0x69608380ff02c1 0x3a820d4c1030e9d)) (q (w 0x2820d6c107027a 0x2ac110827305c2 0x4c40a4802f0132 0x40c17c4099819a) (w 0x401c01740a181ba 0x18940a440cd8346 0x9ca06ec3050616 0x2d5c1708305022a))) (q (q (w 0x26c0d141af9a0a 0x41c07f81888367 0xc5400389da8313 0x7c420541b58636) (w 0x6d60da89be8373 0x5220ddc06f0259 0x2ce20dfc131018e 0x5820e3c0ff05c6)) (q (w 0x433452c41c98aba 0x73e57c88cf0666 0xba0e8c0951d3d 0x4f403180dd81ba) (w 0x76604a818283a7 0x7761838281027d 0x2b046f782951529 0x1c342eb8b830eea)))))) (q (q (q (q (q (w 0x7fc2f041df8e72 0x3baa0f0c6ff0cbe 0x24c01a41e38b52 0x79e0ed8729129e) (w 0x7be15d856d15c9 0x26fc0ed81e7006a 0x79e1908a571456 0x1dc40dac0350369)) (q (w 0x28aa0f9c1e7119e 0x295c0f98a5d03de 0x1c8404941ef83b6 0x253c0ed81b50127) (w 0x295c0f388cf03de 0x253c391816e836b 0x2be44678dbb014a 0x28e57c80a2814b))) (q (q (w 0xdb41aa811500b1 0x233c4a7832d00b3 0x26fc39180a515f2 0x1eb43c88a570146) (w 0xcd446740a5836a 0x2960528af9036b 0x1d9c228847506e9 0x79e3a1866d0036)) (q (w 0x1cbc2b681e30e61 0x28ac39082bb129e 0x1e6c52e8a5b03b6 0x295c05289db0f42) (w 0x15944eb40a58f22 0x29b40498e9d03b7 0x7be39789d683c7 0xaec0f181f39aa2)))) (q (q (q (w 0x9a0f1ca6d0126 0x3b1a013c00d0026 0x7d621a853f0202 0x7ce15d81db03e5) (w 0x7bc6a885a90e81 0x9c15d872103e6 0x76e0ed874083e7 0x7cc01380930035)) (q (w 0x7de21e8ec68037 0x1b240fb81010afd 0x15940fa832b0052 0x142c1d082c90cde) (w 0x16a46a18b41180a 0x5840f9801b0032 0x9c15d87430e5a 0x40639789ba8037))) (q (q (w 0x30141d085651375 0x26cc080800f0b52 0x6c01382bb062a 0x1e943cf805305fa) (w 0x76a080c791014a 0x1c843a185a91e36 0x76c0f7800e83b7 0x5ba0edc0270576)) (q (w 0x1c8408081db0126 0x14c17e801b004e 0x1e4405287a50f3e 0x7b460285ee8203) (w 0x125c0f3800f0b52 0x1c842ed81010936 0x6c01381e30576 0x1e943cf805305fa))))) (q (q (q (q (w 0x1dba080c791014a 0x7bc0498e23010e 0x1a1c1e0800f0cda 0xbf415d801b0202) (w 0x1e943cf802700a6 0x284a00dc791014a 0xb240a786c90052 0x11d4240847f01b2)) (q (w 0x15ec3b78b1d0286 0x1154397866d03ce 0x1d0c0278d4903c6 0x1fe2043c0930e42) (w 0x350c28587431e36 0x16a460283a10aca 0x4415d8087002a 0x14c17e801b0012))) (q (q (w 0x2943d2879f004e 0x16a400a40118f22 0x1c8439780610e62 0x6c00889d70576) (w 0x1e943c8805305fa 0x46052879f004e 0x56200dc0a90db5 0x1860318029027a)) (q (w 0x143c09c40878ce2 0x2a40d14087810e 0x24e08f804304e6 0x363c51c80871449) (w 0xcac36b40878f3e 0x1e7c6c7831f139a 0xcac0164087810e 0x2940088086805b)))) (q (q (q (w 0x1e6419a802c810f 0x2940088d8f0f3e 0x366054813e805b 0x5bc1f082430db6) (w 0xbe2080c0ad06aa 0x7220a1c3e10036 0x1c6c0a281030a0e 0x194602804f0b52)) (q (w 0xd84018836d094a 0x142409c87210286 0x9c3c88a39065a 0xb405680870f3e) (w 0x9e05280111b1e 0xda016c125035d 0x237429480a50022 0x44052879f004e))) (q (q (w 0x2943cf80111472 0xfc28e8a268023 0x443d289eb0f5a 0x1daa013c0a50f32) (w 0xbe417886ed09e6 0x66c51d832d07da 0x1e443d289eb0f5a 0x1e64008802711be)) (q (w 0x2943d2817d014a 0x2c402d89ba8023 0x1434008856113ae 0x9e008805305fa) (w 0x9c67a40378322 0x148401b403f93aa 0x98c01bc011007e 0x13e049813e807f)))))))) (q (q (q (q (q (w 0x14944dc83211191 0x582029ca130022 0x3e00c8015001e 0x2b401e8c1f0972) (w 0x563438945018e 0x5c00680130309 0x440a980528033 0x325451d403d806e)) (q (w 0x54c0084027804e 0x32444604053806e 0x14e18a80530022 0x14c01b81530785) (w 0xf400885210022 0x1e0408c810080a7 0xd5462783e10286 0x54363868f128e))) (q (q (w 0xfc2648029015a 0x1c01e80110f22 0x232a00ac03700a6 0x30bc00a4037800e) (w 0x4429080270022 0x1ac0c24011807a 0xa240d14015808a 0xb8c00a40278506)) (q (w 0xfe05483fe807b 0x11607f80cf09c5 0x1c42029c32d01ed 0xfa02dc13d0226) (w 0x1ac0b0403f86f6 0x1ee407e804f0346 0x8dc05b8b490d0a 0x205c0d7404f83e2)))) (q (q (q (w 0x21e05481b280cb 0x2af2049c3211375 0x40c03240a5836e 0x51a032c9470152) (w 0x332058c3010502 0x275a028c02f00a2 0x152c17a40cd8c8a 0xb6c03281af020e)) (q (w 0x3f4c03a8087019a 0x284c51a8029128e 0x98c032c9d7008e 0x4fc0318242819b) (w 0x2b4014804d0346 0x68c142802c809b 0xeb41f3802900ea 0xcb446580ad0f6e))) (q (q (w 0x643fc872302de 0x19406687b71426 0xf8400d804c8033 0x6e00287b7015a) (w 0x3c26685ab03c9 0x2f1c60f86c7194e 0xd545a3868f1a42 0x1c3db88b9056e)) (q (w 0xb61b6803107da 0x6401480ad0036 0x251c5098065019a 0x6e57c88ce8033) (w 0xedc00a8197037d 0x2aac77089fd01fe 0x13634380c70262 0x196031806d02ed))))) (q (q (w 0x31c07e81290291 0x99c0268052819b 0x6451a80c7128e 0xc6c4eb404d8ff2) (w 0x2d5c0cb80d8819f 0xb6c09889fd076e 0x28d432280d9818e 0x4064a38019009a)) (q (w 0x275c00383211195 0x28d406c89bb0202 0x1364a38019009a 0x1b6426d837f07dd) (w 0x1dc28084ff003a 0x1de51880ef102e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,100609676443681),(2,106115153993780),(3,12953264180),(7,14631420108),(8,1056889),(10,689131016530862120),(12,1148544363044741160),(13,15033171992),(15,1139528365683712054),(16,132506520821961),(17,114852675792881974801506333),(18,1117018615965098104),(19,1067480666646577192),(20,132506789158952),(22,5172611206155225509463817572335668),(23,1044926384022028328),(24,106115556941876),(26,1144053406526529657),(27,116561184981016),(28,172884214037704915515739414656665107464221),(29,8377363106487111451337596602859560),(30,6752314559432829083688),(31,1139511322648936488),(34,9076662876009137332276),(35,105563317805121),(36,1116963634611494999),(37,7785350241959946649652),(38,140201960611880),(39,72846229970236628315570216),(40,70126183936238790938525736),(41,105563317805109),(44,74356059200793091890380840),(45,968374534258720808),(46,1035927981531652233),(47,1040432129505288244),(48,8892235973168259457064),(49,110510113611816),(50,8523301065852458090536),(51,139102516093015),(52,4686036011203483730014),(53,84121834528808),(54,110510113595432),(55,84122371432488),(56,801724854700613693),(57,110510650499112),(58,110511187370024),(59,2329656651029199015403429079327669859943474557207502897239),(60,316951037953304099828477124655),(62,1032480380771010924905849700397),(63,38388006922706997792481311),(64,2576175541247500710423878523133977),(65,8892235973167118614568),(66,316951037030912844148760641558),(67,8892375573758436868136),(68,5152259465561849064334689456668724),(70,284361451966139990237968532103827833379166192817807375),(71,708140088780875086135868735505),(72,1148518522240204950),(73,116560447348761),(74,136905372803112),(75,115457138711701986201788447),(76,4685801179857093704432538341515304),(77,132503030833192),(78,2576175538225075449395465035399212),(79,959372835784204340),(80,846760851511083048),(81,123153423269943),(82,106389936675052402558640157),(83,8560081975006121230376),(84,95118829191208),(85,106114751782952),(86,132504104607784),(87,262462633466165444101101944862),(88,472950223504239066627131375656),(89,136904835899432),(90,1031430429486719028),(91,132506789388328),(92,8486529200182671515712),(93,127008962437172),(96,81922609283100),(98,128108474212392),(99,132506789404712),(102,1085494515534463016),(103,116561118437431),(105,86321663205428),(107,117107988783156),(108,77077913371508267999985704),(110,74357498019799896817729576),(112,117108257234996),(113,86321663090740),(114,959364588171845684),(115,14228062310),(116,117107988668468),(117,1085473073514094616),(118,2039894),(120,12618104422856248205331),(121,869299743725125656),(123,105563317805080),(125,132503030603816),(126,132503030849576),(129,90718635196456),(138,100617059360808),(139,117655865049153),(141,316941969976585269988229906454),(143,96218475716648),(145,109963377582105),(149,127004801294376),(152,127005875298344),(153,125905692565544),(154,684615321202122776),(155,954848891298914397),(156,9298122889581065871412),(157,125905155432488),(158,100616522227752),(159,1044931881714614312),(160,2040001),(163,792724804889280552),(164,1044931881714384936),(166,1026915284114505769),(169,123708011634809),(170,1040437629077045423),(171,1157564208629350464),(172,8892375584755567099944),(173,1031427681042202664),(174,1139537163924217958),(175,860288144343244824),(176,9798992004),(177,118211795419160),(178,8892235975917911023656),(179,135801968304254),(180,477900170014441790245602304153),(181,7564052382712339865754),(183,5192928282312693445347946916143266),(184,959370087005102132),(185,117108189610008),(186,84122438516868),(189,1040435979809374248),(190,1966144),(191,9445818439365110792232),(192,9335137989766461972532),(193,140204444623080),(196,824242854582845560),(197,1135024762164027417),(198,8892235973166984396840),(199,8560194570494497988648),(201,8560194564996805632040),(202,824250550828695592),(203,1085469776657268776),(205,17047003262),(206,9408879915220948369448),(207,959372834509135924),(209,1044931881580167208),(210,100615582834820),(212,7859137218253643218984),(214,9408708772935536533544),(215,9408663730892552978472),(218,1008889887535661097),(220,1031424929914322984),(221,5903647236803349585960),(223,8892371075659052679208),(225,314474553264218049228617269280),(227,1148524020133732499),(230,16107970713),(231,15033172033),(232,1139547611433148456),(233,74357498100874035959226408),(236,140204444622888),(238,4990047223805036627592787354992680),(239,285879038762283172226437646647798217747787434057744428),(240,107599010100150317097590829),(245,16912449560),(248,125905154768936),(254,14430142617),(258,59156568563266547544185103954687098884),(263,9335137974920974434356),(267,58489946718252439734126623053209796632),(269,90169886793780),(272,1026915284114505781),(276,72845197015620544095158408),(286,38388006895683748143276049),(293,1139547059462406231),(296,125358553669749),(303,68177841971287),(305,1966273),(307,77077913376038257987870882),(310,103366039601204),(313,102266259734690),(315,139654688088190),(318,116561117896729),(320,105016045478050),(325,959348643239198744),(327,16711868616),(331,38388007003775639711572030),(334,13872978480701446758503),(347,9408924951215812640820),(351,527425932572828993108897931316),(355,1139537709519003701),(363,1139547611097506005),(365,12282388532),(366,12550823988),(367,12013690932),(370,16711745600),(374,316948316947814207631476891670),(376,103366039732276),(378,97867541938228),(380,103365100077108),(385,316951037510550711913650044960),(386,104465886920854),(392,5756068777312087449624),(416,103366039478324),(417,860284847150874779),(426,869298643609600052),(435,103916399468596),(441,117108525670452),(446,1121528813735911607),(447,7708187197865530132002978174582861),(448,12885426200),(456,115457101809195093984813111),(457,14905541226988472623148),(460,3914940856760319666274954059169884),(461,1121500773102043188),(463,103366375022644),(466,869299742987010207),(467,1148524020670759074),(473,139104328032343),(476,7181353014),(483,1144019320927789214),(486,959367336615452819),(489,126458199482487),(502,139101174472756),(503,262474421489161483201370275844),(511,103366375276596),(512,1085493419445952713),(513,851275997957562420),(516,8449478085502699847732),(520,1148524020133707828),(521,954875284611965065),(523,1026937276964839556),(526,38388006895683748143300637),(529,1085494517682479270),(534,77380144830927622167339181),(537,97868145918004),(541,9408924951217222058144),(543,76169411045731338307141684),(545,136353737285752),(552,1139514621251829812),(555,8377209640308586640281495921238103),(558,2039832),(561,68626425773109683751580777308383535169),(563,12987084341976450572320),(565,77380587593326032367927348),(566,316950433490362762365474414617),(568,124805576818740),(569,628946386297930151885222052014),(572,104465886683271),(573,77077913330981370321977396),(574,72845197002109745213046920),(579,1135011021691519029),(585,1139516820878950452),(586,1139516820879081524),(590,108211478896886720404004943),(600,968380035038961716),(608,37783433390982036237852701),(618,7859114711802325475380),(625,9076662876008936013876),(630,1031441424602669108),(635,1121500773101920308),(642,12618009843414641926169),(677,84122639843380),(686,959351393092788276),(692,100065759666229),(696,1040457422299799716),(714,12618104421206980812825),(715,1112516666678870180),(726,63140905975324750946952262498361131036),(728,1031424930250530868),(733,138555176951932),(735,76473819180403598176731188),(749,15436906723),(750,1139511321576022068),(754,9372053975568166846516),(777,140204444623077),(791,1040432130981806132),(802,116560447348801),(803,58035486799474759088373812),(805,103364630306868),(810,106390195055573523063087129),(814,1139528366354800704),(818,1639378441399271468),(825,948300458099523999769880616984),(826,74356797043522897435631668),(828,1135039063399170220),(836,74659729681894429093560372),(837,4612122919273859915805),(846,77380587498725151291490356),(856,1139536058171293783),(869,1044961021926613044),(872,2596457950247058374395138585100320),(873,117110606028852),(874,1540282755446104086),(875,1148524020133584948),(877,1148524020670759033),(878,105565331071001),(897,8892375604550803234868),(927,2576175540341175298608779342889020),(935,959367336950964276),(938,940873120095352198417305010221),(946,9408969986661927780404),(948,117655797940248),(964,9445881518898898518175),(966,115457138711705833821421599),(971,9335137996365948010660),(981,871556941372259396559292784671),(990,1116992771199606809),(999,139101643677783),(1004,21270224108094461116484103427498426392),(1005,77378189223827284806606873),(1011,3547417),(1012,3547421),(1013,3547423),(1014,3252517),(1015,3252519),(1017,14352044320389790793794),(1022,3416373),(1023,1148550410023739551),(1035,954863736585379972),(1037,3318097),(1038,14610298737421724516418),(1049,3514711),(1056,3514721),(1060,3416421),(1063,3383655),(1074,124826092412252981700476978),(1079,4686036011203080978492),(1116,77380661380308926490812592),(1123,684627416702812184),(1188,14093884498193632993367),(1209,869295344537821337),(1210,316950433342788808128812285974),(1212,38386973832971928358608918),(1223,16912687228),(1224,314474553190431071833931874336),(1242,1491011),(1251,6752310062980900307046),(1277,1117012568181407864),(1278,1040435979809603750),(1286,9150409303414520447096),(1332,138552760541308),(1360,3383639),(1361,3416445),(1364,316950433490380778416003194912),(1367,58492847021112349011222389082873757761),(1368,544759509646406076895413289100),(1369,3383679),(1380,16711680064),(1383,2039961),(1385,1253496),(1386,136902687784984),(1387,1135012671898640540),(1389,983064),(1399,2596440612436604691929739217338390),(1400,2596462902913983726151949458571296),(1401,106389936675054051356319776),(1404,1253472),(1407,12886155328),(1420,1116976830227611700),(1422,1153060608666992819),(1424,262470492037476332793191841836),(1428,115457138711697587953852447),(1451,1148522920622260386),(1470,14020097521897922011165),(1473,314470321470415540720478142508),(1478,16711745689),(1481,16711852056),(1483,77380661164105355031191705),(1484,9224480046622218576019),(1485,117110203424822),(1486,467979722856854997704817434656),(1489,5192920853160968421677524556570796),(1490,9445818460804647592017),(1491,6752192961144049352728),(1498,77380587593332631719485585),(1500,17047691390),(1507,633901471333153050184327233708),(1511,8892402627796626964589),(1535,4888645092304779248445423617441966),(1542,16712073429),(1544,8523260544995784310824),(1552,113260906135695),(1559,1843241),(1562,963857191877664901),(1565,136901412257846),(1566,9150553435095270719608),(1568,16644841592),(1573,869298643609600157),(1578,532533),(1579,136354542985336),(1586,16712016084),(1594,15100739608),(1600,4686036011203080994878),(1630,1108016912255041711),(1633,1148522920622260288),(1634,74356280534697629862477956),(1638,136352328237097),(1650,1139516821281816738),(1656,136349642825769),(1661,633902378211913112409670434975),(1664,140754200363191),(1669,4686035998005518393373),(1677,2251609936497299083896645445173292),(1708,5172611206156221633643797888123037),(1719,107598678076773038438522948),(1746,9445602263833748308143),(1753,9150670547930928717944),(1758,309521583664748079433361129501),(1768,16712073240),(1781,4523492377869821477881241731743884),(1797,74960817064825511073480744),(1808,9335137974922383736992),(1821,136903493419072),(1822,174245343444566197243692767159547836235798),(1823,9408924951216752156825),(1828,990912328840544404),(1837,115457138711705834291388478),(1839,8707908163812835532964),(1844,37222603058978762911321896711393214600),(1845,136354877857879),(1866,1116976278525108277),(1868,548888),(1878,77380587593326032367927453),(1884,4888650045273936086626141507813508),(1894,8486529194685113376822),(1895,314474553190431054238054604829),(1897,75264524646572878884945944),(1934,77380587377136757714043042),(1967,107598678058758090038738980),(1970,100065759666241),(1977,860288145685758111),(1984,1116992773347541045),(1986,869299743725289634),(1990,45944641940083268456448024),(2016,9150409306713055330424),(2025,116561118437429),(2059,900820541056934020),(2105,1116998268757663769),(2130,124807321936022),(2136,8486529178192438960152),(2138,1035937873579024485),(2139,1035953272043544681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728370 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3334080c0071181 0x40608089b2820f 0x4664ee800711a1 0xda094c3310099) (w 0x4a44eb832b066a 0x144c4644037809a 0x340098160809b 0x4ec0d1400d802e)) (q (w 0x5e03680c50027 0x13601b850f0099 0x5d2094c31b1371 0x1b7407b40df81be) (w 0x516196804c8287 0x53e026833313a9 0x5140a780050245 0x13601b850f009a))) (q (q (w 0x33920a2c1330345 0x134513414f822a 0x5d60ea83de809b 0x5de5c18b291641) (w 0x288a057c299015d 0x1cd20c2ca370a1e 0xa3c0c241918166 0x9cc17083088367)) (q (w 0x288a0dbc00d1ee6 0x4ec0534025804a 0x7260558da4814f 0x34182814f07c1) (w 0x4547c28f1c829f 0x13340398159176a 0x76e00680ad0052 0x3e2bb8567001d)))) (q (q (q (w 0x9ca0f1c00d074d 0x341d241e7801a 0x7be006840283db 0x312a0f9c00d06a9) (w 0x345ab41f5801a 0x7e60068ce483ef 0x33ea0fdc00d08a1 0x3423d41ff801a)) (q (w 0x82600684d4840f 0x3882105c00d056d 0x342df420d801a 0x84e0068f848423) (w 0x356210ac00d1ee5 0x347564219801a 0x87e006869c843b 0x99a111c00d08d5))) (q (q (w 0x345cb4225801a 0x8ae0068408844f 0xa02116c00d0ce9 0x341a1422f801a) (w 0x8ce0068cc48463 0x5ba107c00d041d 0x34027416f801a 0xb6006802c809f)) (q (w 0x2c20b4c00d02d1 0x3404c40b1801a 0x65e00681968133 0x77202cc00d00b1) (w 0x340d741dd801a 0x3600680d8835f 0x89a06cc0c50289 0xc940be41458f6e))))) (q (q (q (q (w 0x11cc209422791b2 0x19ac09981a30bea 0x68a04dc2610136 0x61202ec13f00ba) (w 0x6140a089d70a4e 0x6cc56a83250366 0x4ce0c2851f030a 0x67417180650131)) (q (w 0x55c0a740658ee2 0x7d41ef414f815a 0x1b40ac419d838a 0x7e47e081b3822a) (w 0xa44f383ab029e 0x7fc0858dea829f 0x2ffc2168483035e 0x1c8c3c48db313f6))) (q (q (w 0x156c4c88a910ffe 0xd2c0a78a8f090e 0x4cc524817f07c2 0x279c05680290756) (w 0x24040108a670e02 0x2a3c2c5841c8217 0x42c3db87c11522 0x279c54489010362)) (q (w 0x292446d8f811446 0x6cc0b0410b8266 0xeac08583cd033a 0x2a2403080ad0052) (w 0x28dc7c08a2313ce 0x1b47e0410b99e2 0xeac056817b037e 0x288c7c0810b19e2)))) (q (q (q (w 0x2962085ca8913ce 0x42e511810b18ae 0xddc2bc81c90439 0x76c0f2414f82ae) (w 0x28dc0ab814f041a 0x2a420a7c9e7151e 0x1240abc3e1075a 0x1e445d2417f8f22)) (q (w 0x156c236875b0b82 0x55a0d7c6ff06b6 0x19f417589490696 0x12ac1f786c70406) (w 0x292453e85c508ce 0x2a420abc6ff0266 0x6ce024817f0432 0xbac04b835902ed))) (q (q (w 0x28240ab87b71522 0xfbc101841b0dfe 0x292453e858d08ce 0x119c1f780cb0266) (w 0x1b640d789010366 0x1b542ca80f10a02 0x2a8455988450a0a 0x1f8c3f387fd1546)) (q (w 0x69c07a8a7d0fca 0xa4491858d11b6 0x29247358a73015a 0x3a544e5814f13ce) (w 0x2a2408585bd1446 0x8820abca670266 0x7941428165080e 0x5fc02a843b0346)))))) (q (q (q (q (q (w 0x107423681211522 0x69c07a89010192 0x2924491858d11b6 0x53c4f380ad0052) (w 0x84099810b0b7a 0x11f20b2ca891446 0x22cc11081d7050e 0x48402a80570346)) (q (w 0x2aa41f7801d0196 0x106436c81650366 0x14142ca80f10a02 0x236c0d380f514fa) (w 0x2b401489230b1a 0x279c5248e6b14e6 0x16f474a89cb029e 0x55c53381330216))) (q (q (w 0x765448a230042 0x12ac0ac8c211cd1 0x15445c843b00f6 0x2a440a885c10f22) (w 0xd6c2ad86550242 0x3d448080c9083a 0x248c2c688db034e 0x279c05680291492)) (q (w 0x42c2de8a23029e 0x1d5202ac1331512 0x252404b8b8306b2 0x5ba02bc6ff0e72) (w 0x2a443db87230432 0x6cc4ba846700ae 0x2a8c41d888f00aa 0x20b455088330fd2)))) (q (q (q (w 0x299c0ab801d106a 0x69c07a8a090042 0xa4491858d11b6 0x29247358a73015a) (w 0x3a544e5814f13ce 0x2a2408585bd1446 0x5b200eca370266 0x7d410980bd050e)) (q (w 0x27f418580d5001e 0xb8c51b890102aa 0x2a440368e0b1a16 0x8940df8423027e) (w 0x2a3c7c087270262 0xa4056801d058e 0x4cc52489e71512 0x33c4511810b1246))) (q (q (w 0x3c6208a58801f 0x28dc22188db064a 0x760568144801f 0x4b202ac6d11c79) (w 0xf406e407b802a 0x1c9c06381310616 0x25e06880de807b 0x4140e083cd00f5)) (q (w 0x2dc053407b81b6 0x2f607f8014814f 0x582064cacf1195 0x2302036c06d00c6) (w 0x50456440cb9736 0x2342007c325001e 0x2b6a068c8c90042 0x57453a400f801e))))) (q (q (q (q (w 0x37608a830681ab 0x115a06fc0371475 0x277c4ed8c11018e 0x7c4e640f185f6) (w 0x3fe32e89e8803f 0x2852085c25f0771 0x4540a441218f9e 0xeac1e6819d00da)) (q (w 0x516196800e8267 0x397a026c04d1429 0x12742e2414f818a 0x54c4dc41518b12) (w 0x5140b1415593aa 0x51446681451196 0x576098845682af 0x22d4364865b0045))) (q (q (w 0x5bc10b82190956 0x1b405f83068047 0x2640bd87270262 0x14c0a988ce8133) (w 0x2fe00781450ad2 0x14c46480992161 0x3c0a2856902be 0x26401088ca8133)) (q (w 0x237a04cc1451192 0x15a4029806502ba 0x44399886b0052 0x8405f87090df6) (w 0x55c00780991196 0x22da032c1451192 0x22d42a980570266 0x1ce45be886f06fe)))) (q (q (q (w 0xa42b48e990b16 0x4d402980ad1192 0x21b455188cb01a2 0x21d4420886b1566) (w 0x1bec00880990e66 0x55c00780bf0e12 0x4ce0a2806511a6 0x1c8c3db80230875)) (q (w 0x14c05680290ad2 0x23244658021026a 0x21044368aa3028a 0x4404c873310ea) (w 0x3c05f87090df6 0x77a011c06502ae 0xba41a6886509b2 0x162c39c813306fe))) (q (q (w 0x175c0f0802311be 0x2acc420806511a6 0x3444248aa3109e 0x232c436886b10ea) (w 0x1bec00880990e66 0x4d438488d51d32 0x55c00780bf028a 0x8e007832b044e)) (q (w 0x26ec029c315001d 0x266290815480cb 0x8c2948c5513a9 0x34602989b8817f) (w 0x34401e80bd037d 0x288405f8023015a 0x3a05ec0230a52 0x51605e81339fa6))))))) (q (q (q (q (q (q (w 0xf40ac806b102d 0x26ec0988a35018e 0x8c0a28053017a 0x8a029ca1b007b) (w 0x16346de40bd8a52 0x10ec0cc88ef1226 0x3c011801d1c7e 0x34457c8a27015a)) (q (w 0x765108023017e 0x71c00a801302c1 0x288451380ad035a 0x34400e8617216e) (w 0x8c05f803d001e 0x2f40078067144a 0x8c294800f009a 0x8c29480d08027))) (q (q (w 0xc1408a81f4803b 0x29c80b404d82ea 0x15c1828a19024e 0x244c0fa8553022a) (w 0x75403d81750732 0x21045be837f11de 0x21ac43a8aa31566 0xa5c399838d10da)) (q (w 0x1ce408e8e990022 0x162c37d8263015a 0x14e007802300a6 0x8f404b81bb114d) (w 0x25cc0e588ef027a 0x15e011810500f6 0x2a8c0bc808f0119 0x222c2ac85530fd6)))) (q (q (q (w 0x1e340e182751122 0x6ac026838d0426 0xb8c06188a7025e 0x54037812709c2) (w 0x287408e8e990022 0x14c85a8263015a 0x342c47780db007a 0x3c2c580571226)) (q (w 0x4ec80b40158046 0x75400a812d0346 0x244c68588ef01b6 0x14c30b90b700ae) (w 0x8c01e8263015a 0x2be4294858b001e 0x3c01e83d3017e 0x29a4011801d0026))) (q (q (w 0x2854007802300ce 0x28ea009c0230a52 0x3c01e80130032 0x760098064802b) (w 0x28ba029c0130265 0x23c202bc013007a 0x21045be8077009a 0x21ac43a8aa31542)) (q (w 0xa5c399838d10da 0x4c01e83d30022 0x1bec2c58263015a 0x540078023003a) (w 0x22a2026c05300ae 0x8f404581990452 0x42944788401083a 0x36440b821302d2))))) (q (q (q (q (w 0x13430c8a2d002e 0x1d40148159022a 0x98c05680131426 0x3c011801d0b16) (w 0x2be40298057002a 0xd451c40158046 0x6400e8053002a 0x56007803d0026)) (q (w 0x4e00a80131451 0x4c011851303f9 0x1792007c00f0656 0x4844c740138212) (w 0x5656985130a52 0x5e51280211515 0x58200cc21b02c1 0x16c0dc84ed01ae))) (q (q (w 0x764dc800f05b6 0x1014062859703b9 0x3c0ad82db03e2 0xd600a81628047) (w 0xcd4190850f0039 0x125400f401d806a 0xcd4190865d03e2 0x19c00e88cd022e)) (q (w 0x940078015002e 0x7618c89b8802b 0x5c00a82d71819 0x13c3818386802b) (w 0x230a00bc00f016e 0x288a01ac8db0636 0xb7400b89e50636 0x7c423882f905ea)))) (q (q (q (w 0x3840038529199a 0x3c17d80150ea2 0x10c1458018802f 0x2b4365813f0346) (w 0x236400781f1016e 0x5c46d831f0286 0xb7c072401785f6 0xf6007819e8033)) (q (w 0x10e23b80510899 0x9200cc00f0031 0x8a00bc0170642 0x6e4464828b027a) (w 0x3c0f880cb0e9e 0x285439484e2809b 0x1c29485b1202e 0x3c065817301c2))) (q (q (w 0x1ca40708012809f 0x5c0274013801e 0x1465d388c6809f 0x14e007800715fd) (w 0x24436b87ab00a1 0xe443a88df1082 0x187445a87330ab6 0x3dc469809f016a)) (q (w 0x6c276805311aa 0xcc461780bb05b6 0x1340278709020e 0x1bdc00880171d32) (w 0x11e2008c00f002a 0x4f409f802f045e 0x9c02186788037 0x3140a7857100da)))))) (q (q (q (q (q (w 0x543a88021080a 0x26e400781f10032 0x2ac0a34015866a 0x7c411581f308f2) (w 0x2754007813d02b6 0x13b40b0813d0046 0xccc00b801505b6 0x4419a81f10032)) (q (w 0x2e4c008c025001e 0x4401082e4802b 0x6c0b0401782fa 0x13b40f8815b0032) (w 0x44059800f05b6 0x149c00e80148043 0x4429382e50022 0x84197845c802b))) (q (q (w 0x4600b8011002a 0x1c4ea4015946a 0x14c4654017801e 0x275a011c0110043) (w 0x1c4ec40258022 0x1912013c00f119a 0x8c0088a370022 0x10e08e8f648047)) (q (w 0x444dd83210045 0x322011c011146e 0x9f2026c0230022 0x444dd81410022) (w 0xbc2011c04d0046 0x3c17a404d801e 0x146007826c809f 0xdca029c00f05f1)))) (q (q (q (w 0x3c06b4057801e 0x1be00780e880cb 0xb7203bc00f05b5 0x3c1b3407b801e) (w 0x23600783ec8117 0xffa047c00f1631 0x3c1cd4091801e 0x29e00781ee812f)) (q (w 0x7ca055c00f073d 0x3c20840b3801e 0x2f60078432816b 0x7ea05fc00f087d) (w 0x3c3b240c3801e 0x32e0078492818b 0x822068c00f040d 0x3c27b40d7801e))) (q (q (w 0x36e007820a81b3 0x1572072c00f0681 0x3c10840e9801e 0x42600785dc820b) (w 0x3e32093c00f0bc9 0x3c317412d801e 0x4ce0078646825f 0x192a09dc00f0d11)) (q (w 0x3c10f4145801e 0x53e0078222828f 0x1b4a0aac00f057d 0x3c36b4157801e) (w 0x57600784e282b3 0x8120b2c00f0459 0x3c1454169801e 0x2ee00780ba82db))))) (q (q (q (q (w 0x1d3a0b7c00f0b59 0x3c1074173801e 0x4e6007813882eb 0x12a002c00f0009) (w 0x3c060404b801e 0x5de00781808183 0xe2044c00f0111 0x3c04f4039801e)) (q (w 0x34e00780d2813f 0x12c20bcc00f0a95 0x3c070417b801e 0xc6007803081c3) (w 0x7c2071c00f01c5 0x3c003417f801e 0x17e007805e800f 0xa081c00f0205))) (q (q (w 0x3c0544003801e 0x56e007815a8153 0x5c20c0c00f0371 0x3c0504171801e) (w 0xb6007802c8143 0xfa022c00f0089 0x3c043403f801e 0x16e007805a810f)) (q (w 0x6a202cc00f00b1 0x3c08c4199801e 0x40600781008233 0x32083c00f020d) (w 0xc8451b400d801e 0x38e0718160801f 0x443e2813b0321 0x4ee29680b702fe)))) (q (q (q (w 0x79a0c8c03100a1 0x2e34511419d80f6 0x37c51b419f9192 0x5e405b801a81bf) (w 0x5fc0088a351196 0x68e011818102b6 0x30c371811503b9 0x28d451c80b70f2e)) (q (w 0x56c0bf80770022 0x4440db41a78046 0x28ec09b807f122a 0x146c3098a2b0136) (w 0x1ca41998a370a2e 0x2b5c05d8011145e 0x2dc00d80c10296 0x8c0ad818102fe))) (q (q (w 0x25a03fc7510792 0x1a2c1c68aef01de 0x28ec09b858b0386 0x4ec30987911456) (w 0x1c4c1998a371a02 0x3040a5807f1452 0x28d451780b70036 0x6040bf80bb0022)) (q (w 0x69c011800302b6 0x45409f401b8346 0x275c05b80ad0166 0x56c0bf8011146a) (w 0xcc400dc01b0046 0x1fe22e8011146e 0x1fa04bc333146d 0x232a00dc01b065e)))))))) (q (q (q (q (q (q (q (w 0x144eb407f800e 0x28dc00d80230022 0x6c01240118022 0x6c1be80148037) (w 0x2302008c0230022 0x1da200ac513006a 0x544de89d90636 0x6e3228a36802b)) (q (w 0x279a00ac01513ae 0x1ef2011c9b30642 0x24c51b40258086 0x5401280228087) (w 0x8e0088a18802b 0x24e0ab80e502c1 0x26e3b88013008d 0x2de032806f02c1))) (q (q (w 0x26e04d81fd008d 0x2ee0378103009d 0x30f40b0806502b9 0x236c197805b0176) (w 0x1ca404d8a370026 0x26e3b8801500ee 0x45409e80c30125 0x1dc01f8215060a)) (q (w 0x26c08b8a4881cb 0x194086815c8137 0x1dc02d80bb02c2 0xcd446140658e52) (w 0x279c4ec801300ca 0x1dc400a809b13ae 0x5600381628027 0x23405687c107c1)))) (q (q (q (w 0x14e081805280cb 0x55c0b6809b82c2 0x18c08f808281df 0x16c02c8092821b) (w 0x232a02dc0770e52 0x48a00ac007002a 0x17202dc05b0a1e 0x1761d781ed0152)) (q (w 0x14e0b0806f00a5 0x26ea037c1570135 0x16c190809b800a 0x64200ac013002a) (w 0x55c029405b80ae 0x4b41a58ece80a7 0x684089816d0126 0x27c45b8309116a))) (q (q (w 0x1dc394817b01e6 0x46437c831f0202 0x1c1e483351196 0x24e00880150026) (w 0x24c00980070369 0x4ac0414015802a 0xa402e408380c6 0x13202ec0ad00ca)) (q (w 0x7b4054866f163a 0x24e04687c100ca 0x9a069c0d301c5 0x4c1e480150642) (w 0x9c00289bc804f 0x79a009c013002a 0x1bc054807b021a 0x15c01e803100b6))))) (q (q (q (q (w 0x4c0c28a48802b 0x51c2a883028027 0x52436382a30cfa 0xa403984cd078e) (w 0x1f04056877103b6 0x9e032838d0126 0x2772009c0ed0025 0xc60088a670636)) (q (w 0xf600980670885 0x236a02dc0cf146d 0x7ac02d8067007a 0x19cc1c8403d8026) (w 0x2740b7405b8026 0x21b41cb8aa300fa 0x320401c806900f2 0x27844f380b90e66))) (q (q (w 0x4c024858b0e1e 0x175c2fb82fb136a 0x19600886fd0e72 0xc6018803d00b6) (w 0x27744f3806501fd 0x4c27d80310632 0x67406b40318022 0xf606380cd010e)) (q (w 0xc6c02dc52913a9 0x33c073406595a6 0xc6018803500ca 0xc6018832120e5) (w 0x3d7c6b782010cc9 0x106422683fd02d2 0x1fb43f788570076 0x1d440e87f30956)))) (q (q (q (w 0x2942338af30052 0x213c42081510242 0x21ac43a88491542 0x186414e85d710da) (w 0xc1d9810b0b16 0x42447886b10df2 0x4427d8067003e 0x13c0818816806b)) (q (w 0x4c439381790616 0x1dc01a80d500be 0x4d400f865d00ce 0xd60f58e9909f6) (w 0x12401a8ad311b5 0x63a01ac0310026 0x45407e803b8052 0x270403b80d71432))) (q (q (w 0x206c55740658022 0x21041bf8393013a 0x193c33f8aa300fa 0x1a44368875071e) (w 0x18642eb87331902 0x1bdc39c858b0e1e 0x23440328a2c80df 0x3a640378a6511ee)) (q (w 0x1ce437b858b0982 0x1140b040658022 0x11602f87270332 0x270c01e80751371) (w 0x405c0978a1a807b 0x35c08a80fd0076 0xee01e80770332 0x1dc09880bf13f9)))))) (q (q (q (q (q (w 0x272201ec8e911f2 0xf401d8a71008a 0x162c260875101c2 0x64a01dc7390dee) (w 0xc2c40b8a130206 0x28bc0988727018e 0xec51a89bb00ee 0x1dc0af83068077)) (q (w 0x234c46081310e4e 0xee1c080650076 0x454182838d0fb1 0x3a40ca403d8b16) (w 0x35c099833f060a 0x2f40c4803d03ce 0x1dc070819902e2 0x299c46d8049146e))) (q (q (w 0xba01ec0111396 0xc2c506810300d6 0x29cc0988727018e 0x236c4e58077007a) (w 0x12401a803b1512 0x62a017c0310026 0x275a01ac4fb00ce 0x52201ac0350666)) (q (w 0x14c3b680630d6e 0xee01480c3029e 0x1b1c031876100a5 0x3f415581490d86) (w 0xc1451180290076 0xf601f8105146e 0x45409e80c300a5 0x12ac2a8803c808b)))) (q (q (q (w 0xe3407a8979010a 0x12407283051246 0x28dc02289e7037a 0x1d1c01d403d8026) (w 0x111c27c403b83ce 0x18c03680b709c2 0xa401d80fd0292 0x20ec2e185511446)) (q (w 0x1242c5803d08c6 0x2ec01f89e7037a 0x4c51b804500ee 0xd45448a8f1396) (w 0xd6009802f0062 0x35c05e80fd178d 0xa4475867d00ae 0x18644ea808100d2))) (q (q (w 0x277403b87510b16 0x2e8a01dc01113c2 0x15c06b80bd01fa 0x31c41d865511d6) (w 0x162c01d89df01e2 0x4403b87510026 0x1b7419989e513ae 0x1f34009802f0092)) (q (w 0xee3b880350ea2 0x18c372844702a9 0xa45e38149197a 0x45403b80bd0ea2) (w 0x264429e801101fa 0x15c06b80510696 0x28dc03b801309f6 0x1bf40de84c11202))))) (q (q (q (q (w 0x299c54489e71396 0x1d4439c87cd0076 0xc4017811d006a 0x44009858b0ee2) (w 0x72018c45d005f 0xbec564801d8a4e 0x2b6a018c02f0062 0x1cb401889d70632)) (q (w 0x14ac7694031805e 0xd60648dd1012a 0x744564871d0039 0xc401a8c0d0b76) (w 0x1c740e8401d805e 0x7451c8a351376 0x26e200ec02f0062 0x196c75c40358e3a))) (q (q (w 0x10439f808902aa 0xc1c0a4838d0776 0x26e40938115197a 0x14407e834b1322) (w 0x1c3c3b880bb01ae 0x8c37e8057023a 0x26e201dc0110b16 0x25401a803b00ee)) (q (w 0x23ba01ac527037a 0xd401186fd0982 0x2e4c39c858b0a4e 0xbc60680131c76) (w 0x2f3a011c031003a 0x29c39f8197197a 0xd603b834b0116 0x3ec11881e902d5)))) (q (q (q (w 0x43c2268149082e 0x8cc06c813d03a6 0x51405480c100da 0xd4055809100a2) (w 0x223c42085c50956 0x4c2c5870f1cb6 0x1dc04a82510f2a 0xd600888f10e3a)) (q (w 0x34c08a80a700a1 0xd41c680d9060e 0x284c38e807711e2 0x162c26081bd1376) (w 0x32408e82510e72 0x28d44eb80110026 0xbc00e80310046 0x8e22188da803b))) (q (q (w 0xbe00981eb00ce 0xcbc4f3806713d1 0xbe00e8013005e 0xc651b833113ad) (w 0x2ac2017c01d005e 0x1b940258165024a 0xac2a881551c92 0x264400580090066)) (q (w 0x5cc05e8071029a 0xc5c4e580770006 0x1bf404784c11202 0x162c1988a6711b6) (w 0xe00887390026 0x74001805b1185 0xcd44f34003805e 0xc400e8003065e))))))) (q (q (q (q (q (q (w 0x2f40a64003803a 0xcbc5c980028013 0x2e0018ac9003a 0x7419780030192) (w 0x236a001c00b13ae 0x9c0f2400b826a 0x4c2c5805d02ea 0x4e4547401d800e)) (q (w 0x20c0ed801c804f 0x24c02987db03ca 0x9c04687c102ea 0x12427d8015015a) (w 0x7600980070016 0x2e003831d0015 0x32a00fc01f1395 0x14547817709e6))) (q (q (w 0x98c00e800b003e 0x2e009800309f6 0x4c005824b1449 0x33403983108017) (w 0x3bc1a580b31322 0x156c01c90b10106 0x23541e48015116a 0x232400886f7000e)) (q (w 0x26d400388db11b2 0xd7468d401d85f6 0x70c578811b0672 0x156c17680551552) (w 0x1ce42c5870f0362 0x5429e401f8dfa 0x299c00f8a891202 0x7407c832114fa)))) (q (q (q (w 0x1c27d82fb136a 0xc00580130092 0x14080401d8022 0x9e00383c911b6) (w 0x3b341a5808300a5 0x6c42ad80391322 0x144da89c511d2 0x98c00a83c90dee)) (q (w 0x2e74029402b8022 0x1bf403081b10ab6 0xac53389cb1202 0x440138263002a) (w 0x1c27d801d0a7a 0x5600580130006 0x76003831f11b5 0x5418e80150006))) (q (q (w 0x9c19a80148057 0x2ba00ac0030056 0x70c07a833906ba 0x156c00f899115e2) (w 0x1bf404f89010362 0x282453e8a671396 0x1ce40158027002a 0xf242c5870f0016)) (q (w 0x4400980490006 0x3c04d8a368017 0x504001800b00fe 0x73c4ed40038006) (w 0x28c52c400b8006 0x144df400f8006 0x2c0018a59001e 0x236a001c00b0282))))) (q (q (q (q (w 0x264001400b81d6 0x4e2908002801f 0x2402740159446 0x148400d40098022) (w 0x4a40cf401b8006 0x30ea00dc01b004a 0x14b429888c90632 0x6e00185bd0036)) (q (w 0x7e1e485250015 0xc00f83330029 0x2c2978002803f 0x25c00f8a130792) (w 0x254680400b803e 0x30bc00d800b0f8a 0x5c63a400b8006 0x5e01080130006))) (q (q (w 0x5419080131371 0x5c021800b002e 0x2c00740138016 0x3e009801505f6) (w 0x275c51b81530005 0x3e0058013001e 0x2c007852d05c9 0x734001400b8006)) (q (w 0x2a241e480470016 0x148c005817d0016 0xe0058a350006 0x14a005c1030161) (w 0x2e6c06f400f80b2 0xc18d83c9008e 0x4c29488da8027 0x4c511800301be)))) (q (q (q (w 0x3145cc4015804a 0x35c0b6801782c2 0x1c8c1838115027a 0x1dc05d815f11be) (w 0x59c0ae401b8006 0x6c0708173034a 0x6e00180770176 0x17dc2ed83c901be)) (q (w 0x7e0018011002a 0x1c8c03b83bd01b9 0x1c8c05b80168043 0x7e199801e802f) (w 0x7dc05480b10121 0x4f418583070082 0x1dc05d80d7002e 0x37c00bc0210e46))) (q (q (w 0x176c00a801f1522 0x4400183c90bee 0x39c0098022802b 0x4e0128013002a) (w 0x176c53b801b006d 0x28200dc0110006 0x57c0d2806b0016 0x6c09889c713fa)) (q (w 0x54199800300ee 0x2c2005c0130792 0x6402681610082 0x34544401b80ee) (w 0x4c0058a9114e6 0x9dc005c003002a 0x3032006c00311be 0x2c006801383b2)))))) (q (q (q (q (w 0x2c00681d9146a 0x3418c89ce801b 0x2c009800d8006 0x2c00681d9146a) (w 0xc5dc800a801b 0x76400b8a348027 0x42ed83c90026 0x6008800d0016)) (q (w 0x64036818d1519 0xc00089eb0336 0x2e00180df144e 0x360a1800115fd) (w 0xf8403180870db5 0xa401680ef0027 0x2b43db80071192 0xb40098052802b))) (q (q (w 0x48c05687b70052 0x37c005800d002a 0x36001800102fa 0xf84031808703c5) (w 0x2b4014802d00a6 0x344f38a230f6e 0x37c005800102fa 0x2a400d400d8006)) (q (w 0x4c44fe830b1986 0x1dc05d87230002 0x5c0ac800e8027 0x3439180130bb6) (w 0xc008800b01be 0x27ac0ec89e48017 0x600180010016 0x600081410015)))) (q (q (q (w 0x41c000801d199a 0x2005c45d0002 0x2b6c0038aff0662 0x236c00280f6800f) (w 0x1622e800b000e 0x2003c001063a 0x149c548400b866a 0xc51380050016)) (q (w 0x419a80048017 0x149c00389ca801b 0xcbc0024007801a 0x143c61a400f8002) (w 0x36c05b81870012 0x279c05a815901a2 0x403b817d0a4e 0x474003800d001e))) (q (w 0xb92003c00b000a 0x345118005065e 0x60a000c001000e 0x37c51d8a3518ca) (w 0x30002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  intro h28 h36 h42 h56 h108 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3583,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z902,Z4092,Z902,Z902⟩,Z1750,Z2621⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,⟨(R u85 Z1104 85),Z4158,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 Z1940 101),Z2824⟩,⟨⟨Z542,Z3958,Z542,Z542⟩,Z1384,(R Z2193 u44 44),(R u57 Z2955 57)⟩,⟨⟨Z754,Z4025,Z754,Z754⟩,Z1547,Z2379,Z3255⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z934,(R (R Z4110 u36 36) u56 56),Z934,Z934⟩,(R Z1788 u36 36),Z2674⟩,⟨⟨(R Z352 u69 69),Z3902,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1159 85),(R u101 Z1997 101),Z2886⟩,⟨⟨(R Z587 u44 44),(R Z3977 u56 56),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u28 Z1404 28),(R u108 Z2260 108),(R u121 Z3037 121)⟩,⟨⟨Z781,Z4041,Z781,Z781⟩,Z1574,Z2414,Z3277⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z985,Z4126,Z985,Z985⟩,(R u108 Z1853 108),Z2691⟩,⟨⟨(R u65 Z447 65),Z3924,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1219,Z2050,Z2907⟩,⟨⟨(R Z665 u69 69),(R Z3993 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1482 85),Z2299,(R u57 Z3118 57)⟩,⟨⟨Z804,Z4057,Z804,Z804⟩,Z1599,(R Z2457 u44 44),Z3305⟩⟩,⟨⟨⟨Z176,Z3825,Z176,Z176⟩,⟨(R u85 Z1060 85),Z4142,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 Z1901 101),Z2773⟩,⟨⟨Z501,Z3940,Z501,Z501⟩,(R u121 Z1274 121),(R u121 Z2100 121),(R u121 Z2935 121)⟩,⟨⟨Z714,(R Z4009 u56 56),Z714,Z714⟩,Z1527,Z2358,Z3199⟩,⟨⟨Z823,Z4073,Z823,Z823⟩,(R Z1654 u92 92),Z2563,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,Z4097,Z921,Z921⟩,Z1754,Z2639⟩,⟨⟨(R Z297 u69 69),Z3881,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1109 85),(R Z4162 u56 56),(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u37 Z1959 37),Z2838⟩,⟨⟨Z548,Z3964,Z548,Z548⟩,(R Z1390 u92 92),(R u108 Z2205 108),(R u57 Z3002 57)⟩,⟨⟨Z758,Z4029,Z758,Z758⟩,Z1551,Z2387,Z3260⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z957,(R Z4114 u42 42),Z957,Z957⟩,Z1801,Z2678⟩,⟨⟨Z395,(R Z3907 u42 42),Z395,Z395⟩,(R u85 Z1169 85),Z2009,Z2890⟩,⟨⟨(R u108 Z606 108),Z3981,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u28 Z1408 28),(R u108 Z2264 108),(R u121 Z3041 121)⟩,⟨⟨Z785,Z4045,Z785,Z785⟩,Z1584,Z2420,Z3292⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3776,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1018,Z4130,Z1018,Z1018⟩,(R u108 Z1861 108),Z2696⟩,⟨⟨Z471,(R Z3928 u36 36),Z471,Z471⟩,Z1223,Z2054,Z2911⟩,⟨⟨(R Z670 u69 69),Z3997,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1496,(R u101 Z2316 101),(R u121 Z3143 121)⟩,⟨⟨Z808,(R Z4061 u56 56),Z808,Z808⟩,Z1606,(R u108 Z2462 108),Z3310⟩⟩,⟨⟨⟨Z180,Z3854,Z180,Z180⟩,⟨(R u85 Z1065 85),Z4146,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u37 Z1908 37),Z2791⟩,⟨⟨Z505,Z3945,Z505,Z505⟩,(R u28 Z1289 28),(R u108 Z2144 108),(R u121 Z2939 121)⟩,⟨⟨Z720,Z4013,Z720,Z720⟩,Z1533,Z2365,(R Z3206 u122 122)⟩,⟨⟨Z828,Z4077,Z828,Z828⟩,(R Z1658 u92 92),Z2580,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z925,Z4102,Z925,Z925⟩,Z1758,Z2644⟩,⟨⟨Z331,Z3886,Z331,Z331⟩,⟨Z1128,Z4166,Z1128,Z1128⟩,(R u37 Z1969 37),Z2842⟩,⟨⟨Z557,Z3968,Z557,Z557⟩,(R u28 Z1396 28),(R u108 Z2252 108),(R u57 Z3012 57)⟩,⟨⟨Z771,Z4033,Z771,Z771⟩,Z1560,Z2392,Z3264⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z970,(R Z4118 u42 42),Z970,Z970⟩,Z1812,Z2682⟩,⟨⟨Z403,(R Z3914 u56 56),Z403,Z403⟩,Z1196,(R (R Z2034 u36 36) u56 56),Z2895⟩,⟨⟨Z645,Z3985,Z645,Z645⟩,(R u28 Z1412 28),(R u108 Z2268 108),(R u28 Z3070 28)⟩,⟨⟨Z790,Z4049,Z790,Z790⟩,Z1588,Z2427,Z3296⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3787,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1031,Z4134,Z1031,Z1031⟩,(R u101 Z1889 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z489,Z3932,Z489,Z489⟩,Z1227,Z2058,(R u57 Z2919 57)⟩,⟨⟨Z697,Z4001,Z697,Z697⟩,Z1513,Z2329,Z3158⟩,⟨⟨Z813,Z4065,Z813,Z813⟩,Z1636,Z2475,Z3316⟩⟩,⟨⟨⟨Z185,Z3861,Z185,Z185⟩,⟨(R u85 Z1073 85),(R Z4150 u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u37 Z1915 37),Z2795⟩,⟨⟨Z516,(R Z3950 u42 42),Z516,Z516⟩,(R (R Z1336 u92 92) u122 122),(R u108 Z2154 108),(R u121 Z2943 121)⟩,⟨⟨Z724,Z4017,Z724,Z724⟩,Z1539,Z2369,Z3211⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4081 u42 42),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2591 u122 122),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,(R Z4106 u36 36),Z929,Z929⟩,Z1765,Z2649⟩,⟨⟨Z336,Z3898,Z336,Z336⟩,(R u21 Z1144 21),(R u101 Z1986 101),Z2852⟩,⟨⟨Z563,Z3972,Z563,Z563⟩,(R u28 Z1400 28),(R u108 Z2256 108),(R u121 Z3026 121)⟩,⟨⟨Z777,Z4037,Z777,Z777⟩,Z1569,Z2401,Z3270⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z980,(R Z4122 u42 42),Z980,Z980⟩,Z1817,Z2686⟩,⟨⟨(R u65 Z437 65),Z3920,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1215,Z2045,Z2901⟩,⟨⟨Z651,Z3989,Z651,Z651⟩,(R u21 Z1449 21),(R u108 Z2272 108),(R u57 Z3106 57)⟩,⟨⟨Z794,(R Z4053 u36 36),Z794,Z794⟩,Z1595,Z2431,Z3300⟩⟩,⟨⟨⟨Z158,Z3816,Z158,Z158⟩,⟨(R Z1039 u92 92),Z4138,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u101 Z1894 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z497,(R Z3936 u56 56),Z497,Z497⟩,Z1235,(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨Z707,Z4005,Z707,Z707⟩,Z1518,Z2343,Z3182⟩,⟨⟨Z818,Z4069,Z818,Z818⟩,Z1646,(R u121 Z2516 121),Z3339⟩⟩,⟨⟨⟨Z191,Z3866,Z191,Z191⟩,⟨(R u21 Z1081 21),(R Z4154 u56 56),(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1936 101),Z2803⟩,⟨⟨Z522,Z3954,Z522,Z522⟩,(R (R Z1340 u92 92) u122 122),(R Z2168 u122 122),(R u57 Z2948 57)⟩,⟨⟨Z748,Z4021,Z748,Z748⟩,Z1543,Z2374,Z3235⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4085,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u101 (R u65 Z1703 65) 101),Z2600,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3598,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z903,Z4093,Z903,Z903⟩,Z1751,Z2626⟩,⟨⟨Z290,Z3876,Z290,Z290⟩,⟨(R u85 Z1106 85),Z4159,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1941 101),(R Z2829 u56 56)⟩,⟨⟨Z543,Z3960,Z543,Z543⟩,Z1387,(R Z2194 u44 44),Z2999⟩,⟨⟨Z755,Z4026,Z755,Z755⟩,Z1548,Z2382,Z3257⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,(R Z4111 u36 36),Z936,Z936⟩,Z1797,Z2675⟩,⟨⟨Z353,Z3903,Z353,Z353⟩,(R u85 Z1166 85),(R u101 Z1998 101),Z2887⟩,⟨⟨(R u108 Z595 108),Z3978,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u28 Z1405 28),(R u108 Z2261 108),(R u121 Z3038 121)⟩,⟨⟨Z782,Z4042,Z782,Z782⟩,Z1580,Z2416,Z3280⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z988,Z4127,Z988,Z988⟩,Z1854,Z2692⟩,⟨⟨Z455,Z3925,Z455,Z455⟩,Z1220,Z2051,Z2908⟩,⟨⟨(R Z666 u69 69),(R Z3994 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1487 85),(R u101 Z2304 101),(R u121 Z3132 121)⟩,⟨⟨Z805,Z4058,Z805,Z805⟩,Z1600,(R Z2458 u44 44),Z3306⟩⟩,⟨⟨⟨Z177,Z3830,Z177,Z177⟩,⟨(R u85 Z1061 85),Z4143,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u101 (R Z1904 u69 69) 101),(R Z2776 u56 56)⟩,⟨⟨Z502,Z3942,Z502,Z502⟩,(R u121 Z1277 121),(R u121 Z2102 121),(R u121 Z2936 121)⟩,⟨⟨Z717,(R Z4010 u56 56),Z717,Z717⟩,Z1529,Z2359,Z3200⟩,⟨⟨Z824,Z4074,Z824,Z824⟩,(R Z1655 u92 92),Z2565,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,Z4098,Z922,Z922⟩,Z1755,Z2641⟩,⟨⟨(R Z298 u69 69),Z3882,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1110 85),(R Z4163 u56 56),(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u37 Z1960 37),Z2839⟩,⟨⟨Z550,Z3965,Z550,Z550⟩,(R Z1391 u92 92),Z2222,(R u57 Z3003 57)⟩,⟨⟨Z761,(R Z4030 u56 56),Z761,Z761⟩,Z1552,Z2388,Z3261⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z967,(R Z4115 u42 42),Z967,Z967⟩,Z1808,Z2679⟩,⟨⟨Z400,Z3909,Z400,Z400⟩,(R u85 Z1170 85),Z2011,Z2892⟩,⟨⟨(R u108 Z609 108),Z3982,(R u108 Z609 108),(R u108 Z609 108)⟩,(R u28 Z1409 28),(R u108 Z2265 108),Z3050⟩,⟨⟨Z786,(R Z4046 u56 56),Z786,Z786⟩,Z1585,Z2424,Z3293⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3778,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1019,Z4131,Z1019,Z1019⟩,(R u108 Z1862 108),Z2697⟩,⟨⟨Z473,(R Z3929 u42 42),Z473,Z473⟩,Z1224,Z2055,(R u57 Z2914 57)⟩,⟨⟨Z671,Z3998,Z671,Z671⟩,Z1500,(R u101 Z2317 101),(R u121 Z3144 121)⟩,⟨⟨Z809,Z4062,Z809,Z809⟩,Z1630,(R u108 Z2468 108),Z3311⟩⟩,⟨⟨⟨Z181,Z3858,Z181,Z181⟩,⟨(R u85 Z1066 85),Z4147,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 Z1910 37),Z2792⟩,⟨⟨Z506,Z3946,Z506,Z506⟩,Z1313,(R u108 Z2147 108),(R u121 Z2940 121)⟩,⟨⟨Z721,Z4014,Z721,Z721⟩,Z1536,Z2366,(R Z3207 u122 122)⟩,⟨⟨Z830,Z4078,Z830,Z830⟩,Z1659,Z2586,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R (R Z4103 u36 36) u42 42),Z926,Z926⟩,Z1760,Z2645⟩,⟨⟨Z333,Z3895,Z333,Z333⟩,⟨Z1129,Z4167,Z1129,Z1129⟩,(R u37 Z1970 37),Z2849⟩,⟨⟨Z558,(R Z3969 u36 36),Z558,Z558⟩,(R u28 Z1397 28),(R u108 Z2253 108),(R u57 Z3013 57)⟩,⟨⟨Z773,Z4034,Z773,Z773⟩,Z1562,Z2394,Z3265⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z971,(R Z4119 u42 42),Z971,Z971⟩,Z1813,Z2683⟩,⟨⟨Z404,Z3915,Z404,Z404⟩,(R Z1204 u56 56),Z2042,Z2897⟩,⟨⟨Z647,Z3986,Z647,Z647⟩,(R u28 Z1413 28),(R u108 Z2269 108),(R Z3073 u44 44)⟩,⟨⟨Z791,Z4050,Z791,Z791⟩,Z1589,Z2428,Z3297⟩⟩,⟨⟨⟨Z139,Z3789,Z139,Z139⟩,⟨(R Z1036 u92 92),Z4135,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u101 Z1890 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z491,Z3933,Z491,Z491⟩,Z1228,Z2059,(R u57 Z2921 57)⟩,⟨⟨Z698,Z4002,Z698,Z698⟩,Z1514,Z2332,Z3179⟩,⟨⟨Z814,Z4066,Z814,Z814⟩,Z1640,(R u108 Z2478 108),Z3327⟩⟩,⟨⟨⟨Z186,Z3862,Z186,Z186⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4151,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1932 101),Z2797⟩,⟨⟨Z518,Z3951,Z518,Z518⟩,(R (R Z1337 u92 92) u122 122),(R u108 Z2156 108),(R u121 Z2944 121)⟩,⟨⟨Z730,Z4018,Z730,Z730⟩,Z1540,Z2370,Z3232⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4082 u42 42),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2592 u122 122),Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3663,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z930,(R Z4107 u36 36),Z930,Z930⟩,Z1782,Z2651⟩,⟨⟨Z345,Z3899,Z345,Z345⟩,(R u85 Z1156 85),(R u101 Z1987 101),Z2855⟩,⟨⟨Z564,Z3973,Z564,Z564⟩,(R u28 Z1401 28),(R u108 Z2257 108),(R u121 Z3027 121)⟩,⟨⟨Z778,(R Z4038 u36 36),Z778,Z778⟩,Z1571,Z2402,Z3271⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z981,(R Z4123 u42 42),Z981,Z981⟩,Z1848,Z2688⟩,⟨⟨(R u65 Z441 65),Z3921,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1216,Z2046,Z2902⟩,⟨⟨Z656,Z3990,Z656,Z656⟩,(R u85 Z1475 85),(R u108 Z2273 108),(R u57 Z3111 57)⟩,⟨⟨Z795,(R Z4054 u42 42),Z795,Z795⟩,Z1596,Z2433,Z3301⟩⟩,⟨⟨⟨Z173,Z3820,Z173,Z173⟩,⟨(R Z1040 u92 92),Z4139,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u101 Z1895 101),Z2753⟩,⟨⟨Z498,Z3937,Z498,Z498⟩,(R u121 Z1265 121),(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨Z709,Z4006,Z709,Z709⟩,Z1519,Z2345,Z3183⟩,⟨⟨Z819,Z4070,Z819,Z819⟩,Z1647,Z2537,Z3341⟩⟩,⟨⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R u21 Z1083 21),(R Z4155 u56 56),(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1937 101),Z2804⟩,⟨⟨Z531,Z3955,Z531,Z531⟩,Z1341,Z2170,(R u57 Z2950 57)⟩,⟨⟨Z749,(R Z4022 u36 36),Z749,Z749⟩,Z1544,Z2375,Z3236⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4086,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 (R u65 Z1704 65) 101),Z2615,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3608,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z904,(R Z4095 u56 56),Z904,Z904⟩,Z1752,Z2630⟩,⟨⟨Z293,Z3878,Z293,Z293⟩,⟨(R u85 Z1107 85),Z4160,(R u85 Z1107 85),(R u85 Z1107 85)⟩,Z1957,(R Z2830 u56 56)⟩,⟨⟨Z544,Z3962,Z544,Z544⟩,(R Z1388 u92 92),(R Z2195 u44 44),(R u57 Z3000 57)⟩,⟨⟨Z756,Z4027,Z756,Z756⟩,Z1549,Z2383,Z3258⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z945,(R Z4112 u36 36),Z945,Z945⟩,Z1798,Z2676⟩,⟨⟨Z360,Z3905,Z360,Z360⟩,(R u85 Z1167 85),(R u101 Z1999 101),Z2888⟩,⟨⟨(R u108 Z598 108),Z3979,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u28 Z1406 28),(R u108 Z2262 108),(R u121 Z3039 121)⟩,⟨⟨Z783,Z4043,Z783,Z783⟩,Z1582,Z2417,Z3283⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z989,Z4128,Z989,Z989⟩,(R u108 Z1858 108),Z2693⟩,⟨⟨Z459,Z3926,Z459,Z459⟩,Z1221,Z2052,Z2909⟩,⟨⟨(R Z668 u69 69),(R Z3995 u42 42),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1488 85),(R u101 Z2310 101),(R u121 Z3137 121)⟩,⟨⟨Z806,Z4059,Z806,Z806⟩,Z1603,(R Z2460 u44 44),Z3307⟩⟩,⟨⟨⟨Z178,Z3833,Z178,Z178⟩,⟨(R u85 Z1062 85),(R Z4144 u56 56),(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1906 37),(R Z2777 u56 56)⟩,⟨⟨Z503,Z3943,Z503,Z503⟩,(R u121 Z1280 121),(R u121 Z2106 121),(R u121 Z2937 121)⟩,⟨⟨Z718,Z4011,Z718,Z718⟩,Z1530,Z2361,Z3204⟩,⟨⟨Z825,(R Z4075 u56 56),Z825,Z825⟩,Z1656,Z2567,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z923,Z4100,Z923,Z923⟩,Z1756,Z2642⟩,⟨⟨Z308,Z3883,Z308,Z308⟩,⟨(R u85 Z1111 85),(R Z4164 u56 56),(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u37 Z1961 37),Z2840⟩,⟨⟨Z554,Z3966,Z554,Z554⟩,(R Z1392 u92 92),(R u108 Z2250 108),(R u57 Z3010 57)⟩,⟨⟨Z763,Z4031,Z763,Z763⟩,Z1553,Z2389,Z3262⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z968,(R Z4116 u42 42),Z968,Z968⟩,Z1810,Z2680⟩,⟨⟨Z401,Z3911,Z401,Z401⟩,(R u85 Z1171 85),Z2020,Z2893⟩,⟨⟨(R Z612 u92 92),Z3983,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u28 Z1410 28),(R u108 Z2266 108),Z3052⟩,⟨⟨Z787,Z4047,Z787,Z787⟩,Z1586,Z2425,Z3294⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3780,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1027,Z4132,Z1027,Z1027⟩,Z1867,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z484 u42 42),Z3930,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1225,Z2056,(R u57 Z2915 57)⟩,⟨⟨Z674,Z3999,Z674,Z674⟩,Z1507,(R u101 Z2322 101),(R u121 Z3150 121)⟩,⟨⟨Z811,Z4063,Z811,Z811⟩,Z1634,(R u108 Z2473 108),Z3313⟩⟩,⟨⟨⟨Z183,Z3859,Z183,Z183⟩,⟨(R u85 Z1068 85),Z4148,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u37 Z1911 37),Z2793⟩,⟨⟨Z507,Z3948,Z507,Z507⟩,Z1319,Z2150,(R u121 Z2941 121)⟩,⟨⟨Z722,Z4015,Z722,Z722⟩,Z1537,Z2367,(R Z3209 u122 122)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4079 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2588 u122 122),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z927,(R Z4104 u36 36),Z927,Z927⟩,Z1761,Z2646⟩,⟨⟨Z334,Z3896,Z334,Z334⟩,(R u21 Z1140 21),(R u37 Z1972 37),Z2850⟩,⟨⟨Z560,(R Z3970 u42 42),Z560,Z560⟩,(R u28 Z1398 28),(R u108 Z2254 108),(R u57 Z3014 57)⟩,⟨⟨Z774,Z4035,Z774,Z774⟩,Z1563,Z2395,Z3267⟩⟩,⟨⟨⟨Z87,Z3724,Z87,Z87⟩,⟨Z972,(R (R Z4120 u42 42) u56 56),Z972,Z972⟩,Z1814,Z2684⟩,⟨⟨Z405,Z3918,Z405,Z405⟩,Z1213,Z2043,Z2899⟩,⟨⟨Z648,Z3987,Z648,Z648⟩,(R u28 Z1414 28),(R u108 Z2270 108),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z792,Z4051,Z792,Z792⟩,Z1591,Z2429,Z3298⟩⟩,⟨⟨⟨Z141,Z3792,Z141,Z141⟩,⟨(R Z1037 u92 92),Z4136,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u101 Z1891 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z492,Z3934,Z492,Z492⟩,Z1230,Z2060,(R u57 Z2922 57)⟩,⟨⟨Z701,Z4003,Z701,Z701⟩,Z1515,Z2333,Z3180⟩,⟨⟨Z815,(R Z4067 u36 36),Z815,Z815⟩,Z1641,Z2485,Z3328⟩⟩,⟨⟨⟨Z187,Z3863,Z187,Z187⟩,⟨Z1076,Z4152,Z1076,Z1076⟩,(R u101 Z1933 101),Z2798⟩,⟨⟨Z519,Z3952,Z519,Z519⟩,(R (R Z1338 u92 92) u122 122),(R u108 Z2158 108),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z738,Z4019,Z738,Z738⟩,Z1541,Z2372,Z3233⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4083,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2593 u122 122),Z3521⟩⟩⟩,⟨⟨⟨⟨Z35,Z3665,Z35,Z35⟩,⟨Z932,(R Z4108 u36 36),Z932,Z932⟩,Z1785,Z2656⟩,⟨⟨(R Z348 u69 69),Z3900,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1157 85),(R u101 Z1995 101),Z2856⟩,⟨⟨Z565,Z3974,Z565,Z565⟩,(R u28 Z1402 28),(R u108 Z2258 108),(R u121 Z3029 121)⟩,⟨⟨Z779,(R Z4039 u42 42),Z779,Z779⟩,Z1572,Z2411,Z3274⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z982,Z4124,Z982,Z982⟩,(R u108 Z1849 108),Z2689⟩,⟨⟨(R u65 Z443 65),Z3922,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1217,Z2047,Z2903⟩,⟨⟨Z657,Z3991,Z657,Z657⟩,(R u85 Z1478 85),(R u108 Z2274 108),(R u57 Z3112 57)⟩,⟨⟨Z796,Z4055,Z796,Z796⟩,Z1597,Z2435,Z3303⟩⟩,⟨⟨⟨Z174,Z3823,Z174,Z174⟩,⟨(R Z1041 u92 92),Z4140,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u101 Z1896 101),Z2770⟩,⟨⟨Z499,Z3938,Z499,Z499⟩,(R u121 Z1268 121),(R u121 Z2093 121),(R u57 Z2928 57)⟩,⟨⟨Z710,Z4007,Z710,Z710⟩,Z1520,Z2349,Z3184⟩,⟨⟨Z820,Z4071,Z820,Z820⟩,Z1648,Z2541,Z3399⟩⟩,⟨⟨⟨Z284,Z3873,Z284,Z284⟩,⟨(R u21 Z1085 21),Z4156,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1938 101),Z2806⟩,⟨⟨Z539,Z3956,Z539,Z539⟩,(R u28 Z1349 28),(R Z2191 u44 44),(R u57 Z2951 57)⟩,⟨⟨Z751,(R Z4023 u42 42),Z751,Z751⟩,Z1545,Z2376,Z3246⟩,⟨⟨Z883,Z4087,Z883,Z883⟩,Z1712,Z2616,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3611,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z920,(R Z4096 u56 56),Z920,Z920⟩,Z1753,Z2636⟩,⟨⟨(R Z296 u69 69),Z3880,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1108 85),Z4161,(R u85 Z1108 85),(R u85 Z1108 85)⟩,Z1958,Z2837⟩,⟨⟨Z546,Z3963,Z546,Z546⟩,(R Z1389 u92 92),(R u108 Z2203 108),(R u57 Z3001 57)⟩,⟨⟨Z757,Z4028,Z757,Z757⟩,Z1550,Z2385,Z3259⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z954,(R Z4113 u36 36),Z954,Z954⟩,Z1799,Z2677⟩,⟨⟨Z377,(R Z3906 u36 36),Z377,Z377⟩,(R u85 Z1168 85),(R u101 Z2000 101),Z2889⟩,⟨⟨(R u108 Z600 108),Z3980,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u28 Z1407 28),(R u108 Z2263 108),(R u121 Z3040 121)⟩,⟨⟨Z784,Z4044,Z784,Z784⟩,Z1583,Z2418,Z3291⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3775,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1016,(R Z4129 u56 56),Z1016,Z1016⟩,(R u108 Z1859 108),Z2694⟩,⟨⟨Z470,Z3927,Z470,Z470⟩,Z1222,Z2053,Z2910⟩,⟨⟨(R Z669 u69 69),(R Z3996 u42 42),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1493 85),(R u101 Z2311 101),(R u121 Z3138 121)⟩,⟨⟨Z807,Z4060,Z807,Z807⟩,Z1605,(R Z2461 u44 44),Z3308⟩⟩,⟨⟨⟨Z179,Z3835,Z179,Z179⟩,⟨(R u85 Z1064 85),Z4145,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u37 Z1907 37),Z2790⟩,⟨⟨Z504,Z3944,Z504,Z504⟩,Z1288,(R u121 Z2109 121),(R u121 Z2938 121)⟩,⟨⟨Z719,Z4012,Z719,Z719⟩,Z1532,Z2362,(R Z3205 u122 122)⟩,⟨⟨Z827,Z4076,Z827,Z827⟩,(R Z1657 u92 92),Z2574,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,Z4101,Z924,Z924⟩,Z1757,Z2643⟩,⟨⟨Z309,Z3885,Z309,Z309⟩,⟨(R u85 Z1112 85),Z4165,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u37 Z1962 37),Z2841⟩,⟨⟨Z555,Z3967,Z555,Z555⟩,Z1393,(R u108 Z2251 108),(R u57 Z3011 57)⟩,⟨⟨Z767,Z4032,Z767,Z767⟩,Z1557,Z2390,Z3263⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,(R Z4117 u42 42),Z969,Z969⟩,Z1811,Z2681⟩,⟨⟨Z402,Z3913,Z402,Z402⟩,Z1180,Z2026,Z2894⟩,⟨⟨Z618,Z3984,Z618,Z618⟩,(R u28 Z1411 28),(R u108 Z2267 108),(R u28 Z3067 28)⟩,⟨⟨Z789,Z4048,Z789,Z789⟩,Z1587,Z2426,Z3295⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3784,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1028,Z4133,Z1028,Z1028⟩,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z488,Z3931,Z488,Z488⟩,Z1226,Z2057,(R u57 Z2917 57)⟩,⟨⟨Z693,Z4000,Z693,Z693⟩,Z1510,Z2325,Z3155⟩,⟨⟨Z812,Z4064,Z812,Z812⟩,Z1635,(R u108 Z2474 108),Z3315⟩⟩,⟨⟨⟨Z184,Z3860,Z184,Z184⟩,⟨(R u85 Z1069 85),Z4149,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 Z1913 37),Z2794⟩,⟨⟨Z512,(R Z3949 u36 36),Z512,Z512⟩,Z1331,Z2152,(R u121 Z2942 121)⟩,⟨⟨Z723,Z4016,Z723,Z723⟩,Z1538,Z2368,(R Z3210 u122 122)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4080 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2589 u122 122),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,(R Z4105 u36 36),Z928,Z928⟩,Z1763,Z2647⟩,⟨⟨Z335,Z3897,Z335,Z335⟩,(R u21 Z1142 21),(R u101 Z1985 101),Z2851⟩,⟨⟨Z561,Z3971,Z561,Z561⟩,(R u28 Z1399 28),(R u108 Z2255 108),(R u57 Z3015 57)⟩,⟨⟨Z775,Z4036,Z775,Z775⟩,Z1566,Z2399,Z3268⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3737,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,(R Z4121 u42 42),Z979,Z979⟩,Z1815,Z2685⟩,⟨⟨(R u65 Z434 65),Z3919,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1214,Z2044,Z2900⟩,⟨⟨Z650,Z3988,Z650,Z650⟩,(R u28 Z1415 28),(R u108 Z2271 108),Z3105⟩,⟨⟨Z793,Z4052,Z793,Z793⟩,Z1592,Z2430,Z3299⟩⟩,⟨⟨⟨Z152,Z3810,Z152,Z152⟩,⟨Z1038,(R Z4137 u56 56),Z1038,Z1038⟩,(R u101 Z1892 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z495,Z3935,Z495,Z495⟩,Z1231,Z2064,(R u57 Z2923 57)⟩,⟨⟨Z703,Z4004,Z703,Z703⟩,Z1516,Z2339,Z3181⟩,⟨⟨Z817,(R Z4068 u42 42),Z817,Z817⟩,Z1642,(R u57 Z2490 57),Z3331⟩⟩,⟨⟨⟨Z189,Z3864,Z189,Z189⟩,⟨(R u21 Z1080 21),Z4153,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1934 101),Z2802⟩,⟨⟨Z521,Z3953,Z521,Z521⟩,(R Z1339 u122 122),Z2161,(R u57 Z2947 57)⟩,⟨⟨Z747,Z4020,Z747,Z747⟩,Z1542,Z2373,Z3234⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4084,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 (R u65 Z1698 65) 101),Z2594,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3666,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z933,(R Z4109 u36 36),Z933,Z933⟩,(R Z1787 u36 36),Z2662⟩,⟨⟨(R Z349 u69 69),Z3901,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1158 85),(R u101 Z1996 101),Z2858⟩,⟨⟨(R u28 Z571 28),Z3975,(R u28 Z571 28),(R u28 Z571 28)⟩,(R u28 Z1403 28),(R u108 Z2259 108),(R u121 Z3036 121)⟩,⟨⟨Z780,Z4040,Z780,Z780⟩,Z1573,Z2412,Z3276⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z983,Z4125,Z983,Z983⟩,Z1851,Z2690⟩,⟨⟨(R u65 Z446 65),Z3923,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1218,Z2049,Z2906⟩,⟨⟨Z660,Z3992,Z660,Z660⟩,(R u85 Z1481 85),(R u108 Z2275 108),(R u57 Z3117 57)⟩,⟨⟨Z797,Z4056,Z797,Z797⟩,Z1598,(R Z2456 u44 44),Z3304⟩⟩,⟨⟨⟨Z175,Z3824,Z175,Z175⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4141,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1898 101),Z2771⟩,⟨⟨Z500,Z3939,Z500,Z500⟩,(R u121 Z1271 121),(R u121 Z2096 121),(R u57 Z2929 57)⟩,⟨⟨Z713,Z4008,Z713,Z713⟩,Z1521,Z2356,Z3193⟩,⟨⟨Z822,Z4072,Z822,Z822⟩,(R Z1653 u92 92),Z2562,Z3415⟩⟩,⟨⟨⟨Z287,Z3874,Z287,Z287⟩,⟨(R u85 Z1103 85),Z4157,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u101 Z1939 101),Z2823⟩,⟨⟨Z541,(R Z3957 u56 56),Z541,Z541⟩,Z1367,(R Z2192 u44 44),(R u57 Z2953 57)⟩,⟨⟨Z753,Z4024,Z753,Z753⟩,Z1546,Z2377,Z3252⟩,⟨⟨Z901,Z4089,Z901,Z901⟩,(R (R Z1734 u36 36) u42 42),Z2618,Z3579⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
