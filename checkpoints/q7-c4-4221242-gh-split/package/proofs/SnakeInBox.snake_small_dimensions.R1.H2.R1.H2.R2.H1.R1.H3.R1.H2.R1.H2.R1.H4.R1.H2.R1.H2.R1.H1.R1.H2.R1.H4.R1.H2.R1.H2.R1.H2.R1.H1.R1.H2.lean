import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2076022 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 68727060930605) (lf 141838207991812) (lf 141838207991812)) (node (lf 105014166282391) (lf 2105537) (lf 105014166282391) (lf 105014166282391)) (lf 279253416822489110) (lf 15503777927)) (node (node (lf 13355786375) (lf 9445818464107210014928) (lf 13355786375) (lf 13355786375)) (node (lf 56628540137479) (lf 1179664) (lf 56628540137479) (lf 56628540137479)) (lf 12416622761) (lf 8707854109071898083468)) (node (node (lf 3556941843) (lf 1126034062429536434) (lf 3556941843) (lf 3556941843)) (node (lf 15906250925) (lf 105565330604086) (lf 15906250925) (lf 15906250925)) (lf 139101174472891) (lf 1622166)) (node (node (lf 10671546503) (lf 9445872513899808129212) (lf 10671546503) (lf 10671546503)) (lf 132504104607919) (lf 12819292319) (lf 4353927054535982596134))) (node (node (node (lf 9798992004) (lf 131957301805228) (lf 9798992004) (lf 9798992004)) (node (lf 35736342749201) (lf 3227907) (lf 35736342749201) (lf 35736342749201)) (lf 531458844581478422) (lf 114362498449544)) (node (node (lf 11342520455) (lf 974899) (lf 11342520455) (lf 11342520455)) (node (lf 1384489) (lf 105563585773596) (lf 1384489) (lf 1384489)) (lf 12819325083) (lf 1712335)) (node (node (lf 12147925139) (lf 7986798647) (lf 12147925139) (lf 12147925139)) (node (lf 15906218125) (lf 1572928) (lf 15906218125) (lf 15906218125)) (lf 139101174472877) (lf 16980353243)) (node (node (lf 101165808402580) (lf 17181917374) (lf 101165808402580) (lf 101165808402580)) (lf 3959873587) (lf 576496490592469024) (lf 1071984270166999238))) (node (node (node (lf 11074084997) (lf 16175194319) (lf 11074084997) (lf 11074084997)) (node (lf 1319069) (lf 3244331) (lf 1319069) (lf 1319069)) (lf 828762948696850582) (lf 127557309071496)) (node (node (lf 1122437) (lf 2056437) (lf 1122437) (lf 1122437)) (node (lf 8560118005452542083208) (lf 138548935098396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738221977645) (lf 16174948557)) (node (node (lf 1237015) (lf 2056411) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 1884262) (lf 12819226791) (lf 12819226791)) (lf 35738356211743) (lf 14832738461)) (node (node (lf 837756402579759250) (lf 8658067521) (lf 837756402579759250) (lf 837756402579759250)) (lf 1482805) (lf 13758931077) (lf 7584161895))) (node (node (node (lf 4764803079) (lf 1974385) (lf 4764803079) (lf 4764803079)) (node (lf 95119098552453) (lf 85771570872336) (lf 95119098552453) (lf 95119098552453)) (lf 106115288719529) (lf 14027432133)) (node (node (lf 112710479093893) (lf 2056403) (lf 112710479093893) (lf 112710479093893)) (node (lf 1532077) (lf 131951999451166) (lf 1532077) (lf 1532077)) (lf 68723839311901) (lf 1728659)) (node (node (lf 1302679) (lf 576529479028670524) (lf 1302679) (lf 1302679)) (node (lf 62126769446957) (lf 138553901154406) (lf 62126769446957) (lf 62126769446957)) (lf 12953575599) (lf 14765654176)) (node (node (lf 8117288054694580748428) (lf 2105597) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9002857885867424759956) (lf 15503843527) (lf 132506789404841)))) (node (node (node (node (lf 1106053) (lf 139104396091597) (lf 1106053) (lf 1106053)) (node (lf 855771900802154638) (lf 17249050865) (lf 855771900802154638) (lf 855771900802154638)) (lf 531458844581576742) (lf 14027382981)) (node (node (lf 11208417415) (lf 9445818464107209818288) (lf 11208417415) (lf 11208417415)) (node (lf 819750800968704134) (lf 138548129792016) (lf 819750800968704134) (lf 819750800968704134)) (lf 864792845495992488) (lf 14027448519)) (node (node (lf 3557007381) (lf 16980549813) (lf 3557007381) (lf 3557007381)) (node (lf 12684992677) (lf 1490998) (lf 12684992677) (lf 12684992677)) (lf 139100906021045) (lf 14094483606)) (node (node (lf 12282159239) (lf 9445872510601273245884) (lf 12282159239) (lf 12282159239)) (lf 132504104607917) (lf 7084410014100092207262) (lf 4353900032388126785574))) (node (node (node (lf 1089541) (lf 138554371571884) (lf 1089541) (lf 1089541)) (node (lf 35736342732817) (lf 3252619) (lf 35736342732817) (lf 35736342732817)) (lf 105015642742935) (lf 1044949476048404616)) (node (node (lf 1122439) (lf 1007715) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 1277980) (lf 26940786663461) (lf 26940786663461)) (lf 35738222026805) (lf 16174948559)) (node (node (lf 10537312389) (lf 8389615675) (lf 10537312389) (lf 10537312389)) (node (lf 4228243495) (lf 126456722931776) (lf 4228243495) (lf 4228243495)) (lf 139100905971885) (lf 14832853149)) (node (node (lf 101165137297544) (lf 17181819070) (lf 101165137297544) (lf 101165137297544)) (lf 3691405331) (lf 576496490458251296) (lf 1071984270166999206))) (node (node (node (lf 13221568645) (lf 16175194287) (lf 13221568645) (lf 13221568645)) (node (lf 1319057) (lf 3309867) (lf 1319057) (lf 1319057)) (lf 855785096552431766) (lf 1794253)) (node (node (lf 11342520453) (lf 2007251) (lf 11342520453) (lf 11342520453)) (node (lf 8560118009301034107016) (lf 105563719991326) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738221977629) (lf 1974481)) (node (node (lf 30238650327059) (lf 2056379) (lf 30238650327059) (lf 30238650327059)) (node (lf 16040452263) (lf 1966192) (lf 16040452263) (lf 16040452263)) (lf 34638307647519) (lf 139103053652125)) (node (node (lf 981886983952621714) (lf 70926889525313) (lf 981886983952621714) (lf 981886983952621714)) (lf 32988906012708) (lf 13691822212) (lf 7047274537))) (node (node (node (lf 2617434119) (lf 62129856946225) (lf 2617434119) (lf 2617434119)) (node (lf 30239724216359) (lf 86871082516496) (lf 30239724216359) (lf 30239724216359)) (lf 12953526455) (lf 14832771277)) (node (node (lf 10403094675) (lf 2056371) (lf 10403094675) (lf 10403094675)) (node (lf 12483674284) (lf 138549069316126) (lf 12483674284) (lf 12483674284)) (lf 68723570810925) (lf 761877)) (node (node (lf 1237127) (lf 9445872513900345131228) (lf 1237127) (lf 1237127)) (node (lf 35737416572945) (lf 138554572243056) (lf 35737416572945) (lf 35737416572945)) (lf 12819325111) (lf 17181671584)) (node (node (lf 8117414157133615890572) (lf 17249050817) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9002839869819446395028) (lf 1892551) (lf 15638257833)))) (node (node (node (node (lf 1204357) (lf 139104396091565) (lf 1204357) (lf 1204357)) (node (lf 1318945) (lf 17249050817) (lf 1318945) (lf 1318945)) (lf 531458844581576726) (lf 14027382921)) (node (node (lf 13355901063) (lf 9445818464106941382832) (lf 13355901063) (lf 13355901063)) (node (lf 1035923583082487942) (lf 86871887822876) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 12819341499) (lf 16040730831)) (node (node (lf 3556941829) (lf 974951) (lf 3556941829) (lf 3556941829)) (node (lf 15906218149) (lf 131953610063926) (lf 15906218149) (lf 15906218149)) (lf 139100906021021) (lf 1126020867820241050)) (node (node (lf 12416458903) (lf 17181917422) (lf 12416458903) (lf 12416458903)) (lf 132504104607913) (lf 576496490592567344) (lf 4353927054535982366758))) (node (node (node (lf 2483200005) (lf 1957999) (lf 2483200005) (lf 2483200005)) (node (lf 1319071) (lf 3293443) (lf 1319071) (lf 1319071)) (lf 855785096552530086) (lf 127556637982856)) (node (node (lf 9731907717) (lf 1007667) (lf 9731907717) (lf 9731907717)) (node (lf 468400752277372936) (lf 126454307012636) (lf 468400752277372936) (lf 468400752277372936)) (lf 68723839311931) (lf 1712333)) (node (node (lf 12147990677) (lf 2072827) (lf 12147990677) (lf 12147990677)) (node (lf 11879702695) (lf 131954281152576) (lf 11879702695) (lf 11879702695)) (lf 139100905906333) (lf 139103053766813)) (node (node (lf 101165808402568) (lf 16779165886) (lf 101165808402568) (lf 101165808402568)) (lf 12282405043) (lf 106115691389089) (lf 1071983720075411622))) (node (node (node (lf 13221798021) (lf 16040911055) (lf 13221798021) (lf 13221798021)) (node (lf 1581217) (lf 3318163) (lf 1581217) (lf 1581217)) (lf 855784546461073558) (lf 1794255)) (node (node (lf 1187977) (lf 2007219) (lf 1187977) (lf 1187977)) (node (lf 163831125229612) (lf 1294366) (lf 163831125229612) (lf 163831125229612)) (lf 68723839311925) (lf 16174948497)) (node (node (lf 30238650327047) (lf 576529479968325724) (lf 30238650327047) (lf 30238650327047)) (node (lf 16040583343) (lf 2064508) (lf 16040583343) (lf 16040583343)) (lf 12953575611) (lf 1135028616763637916)) (node (node (lf 88521223397525) (lf 8657969217) (lf 88521223397525) (lf 88521223397525)) (lf 32988906012692) (lf 1630279) (lf 7584161833))) (node (node (node (lf 4764917767) (lf 132507192107241) (lf 4764917767) (lf 4764917767)) (node (lf 30239321546759) (lf 100065222246416) (lf 30239321546759) (lf 30239321546759)) (lf 12416639145) (lf 15906513101)) (node (node (lf 10403111059) (lf 1859795) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 1376296) (lf 7315234853) (lf 7315234853)) (lf 68723570810909) (lf 1720518)) (node (node (lf 1499287) (lf 9445872513900345131196) (lf 1499287) (lf 1499287)) (lf 62126769446953) (lf 12819325087) (lf 17181573280)) (node (node (lf 1302559) (lf 2105585) (lf 1302559) (lf 1302559)) (lf 9002857885867424645268) (lf 1630343) (lf 16175145129)))) (node (node (node (node (lf 1204359) (lf 132507057627309) (lf 1204359) (lf 1204359)) (node (lf 35736342749213) (lf 17248952513) (lf 35736342749213) (lf 35736342749213)) (lf 531454995955236886) (lf 127557309087940)) (node (node (lf 13356032135) (lf 9445818463007429755056) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981531652230) (lf 100066027552796) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12685107355) (lf 16040714383)) (node (node (lf 10537312403) (lf 974903) (lf 10537312403) (lf 10537312403)) (node (lf 15906349229) (lf 138550679928886) (lf 15906349229) (lf 15906349229)) (lf 106115557138605) (lf 8389369885)) (node (node (lf 87970997764232) (lf 140754267521214) (lf 87970997764232) (lf 87970997764232)) (lf 3691421747) (lf 576496490592567328) (lf 131407143297191))) (node (node (node (lf 10000343173) (lf 16175194343) (lf 10000343173) (lf 10000343173)) (node (lf 10805813393) (lf 3309861) (lf 10805813393) (lf 10805813393)) (lf 855785096552530070) (lf 127557309087880)) (node (node (lf 11342520453) (lf 811059) (lf 11342520453) (lf 11342520453)) (node (lf 8560118009301034123428) (lf 131951865233436) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 68723570860061) (lf 16174948557)) (node (node (lf 12147925125) (lf 16980599003) (lf 12147925125) (lf 12147925125)) (node (lf 12819243183) (lf 138551351017536) (lf 12819243183) (lf 12819243183)) (lf 1564735) (lf 16980353229)) (node (node (lf 101165808386184) (lf 2105473) (lf 101165808386184) (lf 101165808386184)) (lf 12550840499) (lf 9445602263833815416992) (lf 1908841))) (node (node (node (lf 7231862348606289805445) (lf 1080995317645164718) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1315075283132653572) (lf 3252619) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 12416639157) (lf 14631420108)) (node (node (lf 1384585) (lf 2056419) (lf 1384585) (lf 1384585)) (node (lf 1433773) (lf 126454441230366) (lf 1433773) (lf 1433773)) (lf 68723839311917) (lf 1794259)) (node (node (lf 1237139) (lf 576529479968194620) (lf 1237139) (lf 1237139)) (node (lf 16040452239) (lf 131956831289446) (lf 16040452239) (lf 16040452239)) (lf 12953575607) (lf 17181671632)) (node (node (lf 103914654638235) (lf 17249050865) (lf 103914654638235) (lf 103914654638235)) (lf 6936804533563976614036) (lf 1695943) (lf 16175145191))) (node (node (node (lf 10134560903) (lf 132507192107217) (lf 10134560903) (lf 10134560903)) (node (lf 56628540153895) (lf 105562780467216) (lf 56628540153895) (lf 56628540153895)) (lf 12953526453) (lf 15906611405)) (node (node (lf 1220629) (lf 1728691) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 1474612) (lf 11879686309) (lf 11879686309)) (lf 68723570745373) (lf 1720470)) (node (node (lf 12282159251) (lf 9445872513900345000124) (lf 12282159251) (lf 12282159251)) (lf 62126769446929) (lf 12819292335) (lf 1884387)) (node (node (lf 88521357615255) (lf 17248952513) (lf 88521357615255) (lf 88521357615255)) (lf 1499191) (lf 15503843527) (lf 1941613)))))
set_option maxRecDepth 65536 in
private def p2076022 : Prog := (q (q (q (q (q (q (q (q (w 0xb76043815102cd 0x3de07b823501f9 0x3f60aa81590175 0x556131823104c1) (w 0x8d60f1822f020d 0x1c2130c23904c9 0x1ca01dc0750076 0x1ce03c807b024e)) (q (w 0x6fa03ac0e70209 0x5dc0e0407980b2 0x98e14081da80f7 0x70216fc24d04b9) (w 0x5f400442e182fa 0xb960a7810e85c7 0x6360c68199031d 0x2ea0ccc20302a9))) (q (q (w 0x93c0e2415b82b6 0xa4e14980b485cf 0x992174c04b00dd 0xa5c14442eb849a) (w 0x2ea14bc0010522 0x40a0a1c1430296 0x53405d42ed81ce 0x3041104145828a)) (q (w 0x94c05d40c1844a 0xa2c14480008443 0xa2614b80b484a7 0x40a05ac2910169) (w 0x30c07c428b845e 0x3e612682668187 0x40608482290201 0x42607a822d04ad)))) (q (q (q (w 0xbb2114c04301e9 0x36c0b5429182a2 0xbbe0db81bc852f 0x2fe0b780bf01ed) (w 0x44207bc15704d1 0xba2088c025004e 0x3c034416f8062 0x444004400f80da)) (q (w 0x3de14080f68223 0x34408580230145 0x42e0af815a81a3 0x3ea0adc0d30219) (w 0x88413340c38186 0x5240a080ba82bf 0xa6c09c82968283 0xa5e15d8271054a))) (q (q (w 0x9ac13482130441 0xbc6128819685d3 0xbce16c81390559 0x88405d815d04d1) (w 0x18603082e082bb 0x614a828d0001 0xa3609981350561 0x31e10480c704bd)) (q (w 0x43a14ac0e701e9 0x3540b142f58216 0xbde12682eb04d2 0x37e13a80df02d1) (w 0xb72063c0c704b5 0xbe613882dd8272 0x5aa17dc24d04d1 0x67c10442fd81ba))))) (q (q (q (q (w 0xc0604f81e285ff 0x95a0cfc19f04bd 0x4be097824b8496 0xbea147c001051d) (w 0x17c004430382c2 0x4b4125405f80c6 0x6c00e81e280c7 0x760a781028037)) (q (w 0x22096c20f0449 0x8441754015802a 0x52c10282de83c7 0x42c134414b8486) (w 0x92e12682770296 0xc1613f80fd05d1 0x38c07080fd02bd 0x3540ae40e184fe))) (q (q (w 0x52e0a582fb05d6 0x65a07dc23b01f5 0x924180415d82ee 0xc060b8819082bf) (w 0x4e0c78013030d 0xbac0c3c0d5042d 0x144080430785f6 0xc2e0dc80088613)) (q (w 0x22186c0a1020d 0x51c05f430f8056 0x38205fc28101fa 0x1740df40e1841e) (w 0x9ee13d80f8828f 0xb6025802d00dd 0x56a188c157021d 0x8c052415b81aa)))) (q (q (q (w 0xc560d982268627 0x41218bc1b303b9 0x75a18cc0e7048e 0x5e40f4431b8366) (w 0x83c1324179842a 0x1ce01c8072863b 0x5a218fc21104d5 0x940df432181b6)) (q (w 0x61c1344323837a 0x6b40ec418784ca 0x33e067822283b3 0x892132c27305f9) (w 0x9dc0a541ab8356 0xc960db81be8297 0x642193c24d01ed 0xac03641918366))) (q (q (w 0x44e0ab81128057 0xc2a194c12502a9 0x6060e081bf0302 0xb9e0e481b705cd) (w 0x6a60d481ad032d 0x70207cc10b01f1 0x2f412c430b80ba 0x35c0d38216817b)) (q (w 0x4ec05e80f281af 0x4ee0438166817b 0x8e40e141398272 0x6ae10881aa834f) (w 0x50204cc0990165 0xdc03341418426 0x24c0da81dc8423 0x85e0f982d0836b)))))) (q (q (q (q (q (w 0x782195c27905d5 0x73c0cb428b8516 0x6dc0e1432d8392 0x15c0248068865f) (w 0x7c01081c08663 0xcce0bd82ee8043 0x65a04bc28f012d 0x7820e6c1d3039a)) (q (w 0x9ea0e9c107045e 0x8403341418282 0x46c087402180b6 0x25a13dc23f00ba) (w 0x3607980f5001a 0x25e0e380430211 0xbb207ac1330451 0x27c0564109813e))) (q (q (w 0x434189810e815b 0x1b602e806c821b 0x11e02580470011 0x702047c08f00ce) (w 0x3c0c0410f80b2 0x94a007c08d00b2 0x592114c0b5013a 0x3640b2428f81ba)) (q (w 0x2ac07940d9826e 0xc62055c16505da 0x9e417d40f382a2 0x72c0e88196826f) (w 0x44e08d81128397 0xa6a176c11b0621 0x65a14dc08d0126 0x8b412a42fb8362)))) (q (q (q (w 0x47e08f82be845b 0x79212ac08d0549 0x55c16141e5813e 0x42e08582e88623) (w 0x962077c0ef05ed 0x4c414942e9826a 0x834135412b8256 0x95604882548263)) (q (w 0xa4e04a80910551 0xa6604880930531 0x6260d681710311 0x9b20d6c2150655) (w 0x29a041c08301ae 0x6bc11340d7819a 0x2860508288835f 0xb420b9c1730315))) (q (q (w 0x3e20c5c2d303e2 0x3e60a2814d0426 0x31a000c0010255 0x3d2095c25b033a) (w 0x9e40f140f581ce 0x53613e81b4828b 0x422056c1f30159 0x9240f241098492)) (q (w 0x36613980d8836b 0x3ba07cc27701f1 0x4f404b40ef81da 0x67e0cf82de812f) (w 0xad20f1c0430559 0x27c08341e58606 0x3f40a041f181ce 0x2e40b141418292))))) (q (q (q (q (w 0x4cc09d40b7816e 0x4ee11c81bc8267 0x8a20a4c2330379 0x17408a42278136) (w 0xa2613c83068453 0xf4093807700e1 0xec00b407180fe 0x2405c80c9018a)) (q (w 0xc8c1048183030a 0x1fc0388155037a 0x6cc0954017807a 0x5c192403b83ae) (w 0x64c0638233038a 0x76c0eb81b3049e 0x9c08a40178392 0x6f411e81ec804f))) (q (q (w 0x7740d2832a807b 0x73c04a8285032e 0xa1404a81db0392 0x36100800c80e3) (w 0x59203bc2610379 0x76203fc13504e6 0x84409140b983a2 0xa040ee406980d2)) (q (w 0x32604a8262818f 0x5aa093c279002d 0x1fa095c0db0112 0x80412c407f81ba) (w 0x224190413f827e 0x4b613e812c82cb 0x1ca0b5c207035d 0x19a039c19303a2)))) (q (q (q (w 0x3a411341838096 0x6940d1807681d3 0x6e00d830c80ef 0xe60b880390341) (w 0xea0c2c251030d 0x12c039403b849a 0xbf2002c091000a 0x30c17a404b810e)) (q (w 0x254063407381da 0x30e12481d2810f 0xc5a00dc2490035 0xc72063c287012a) (w 0x4b20c3c27d04a2 0x3340f5419381c2 0x22066c2370442 0x22c19041a180b6))) (q (q (w 0x68e13880968117 0xa320d2c07703b9 0xc40c141af8122 0x7cc04f82348307) (w 0x2e40ae41c5848a 0x266019809883a3 0x3b402780490221 0x3b611880fa8093)) (q (w 0x6fa07dc05b0055 0x74e02b81118372 0x4320b2c15102c9 0xcc180410d82b6) (w 0x5f401a808e8067 0x5fc18540358382 0x70c0f3826c811f 0x54404480de82b7))))))) (q (q (q (q (q (q (w 0x37e0ca81848113 0x10e021813d0529 0x4f60d981f70325 0x1ce119811700e5) (w 0x282074c0eb01d1 0x91c03a81070196 0xc3c033407581ce 0xb8400440678306)) (q (w 0x82a02fc05f0222 0x7f418a80330132 0xa1c193811901ca 0x5ec00940338366) (w 0x8ec086401383ee 0xa1c0ab80f704d6 0x46c0d980130066 0xce071816a8027))) (q (q (w 0x4e02f801305a5 0x17e08280e90201 0x60204cc0e70155 0x15c0c040a18342) (w 0x85417540578142 0x2ae0bb810e8143 0x32e10980cf04cd 0x1da026c04d057d)) (q (w 0xe203bc0870502 0x72c00481970352 0xe603d82e1064a 0xafa027c04f057d) (w 0x48415f407b8486 0x38e08b82be819f 0xafa074c0f10245 0x92c15f40f78286)))) (q (q (q (w 0x4360a582be820b 0xafa05fc0bf057d 0x3bc15f41118662 0x1a6078806881df) (w 0xafa076c0ed057d 0x1cc15f40498092 0x6a419980de80e7 0x9b2078c1dd062e)) (q (w 0x8540fd803d01a2 0x8f411c81c102f2 0x57201ec17b037a 0x57a068c1c9039e) (w 0x1ca081c103045e 0x40a039c14700ba 0x6d2081c09f0492 0x40e081814f0262))) (q (q (w 0x15604e8055020d 0x21e043819b0191 0xc7a012c025004d 0x6a40eb402784fa) (w 0x66204ec279024e 0xbfc12f40c9839e 0x9c409c411784ba 0x2ce05982bc8233)) (q (w 0x3b414080bf04d1 0x13c04a806f0022 0x4440044011823e 0x46008811f012a) (w 0x4402d80950055 0x1741614011823e 0x13c018806a8057 0x1ae04f80c2809f))))) (q (q (q (q (w 0xaf2014c0290579 0x6340cb40b18162 0x30e14180c8817f 0xaf2064c24d033d) (w 0x38c02440ed83fa 0x38e12482348093 0xaf2072c0e50579 0x7ec15e411183f2)) (q (w 0xde01b82bc8237 0xaf2017c02f0579 0x33c15e411d823a 0x2be05782bc819f) (w 0x292051c0a90145 0x2a407440a58152 0xbb411d815a8153 0xc2a074c27b0226))) (q (q (w 0x442089c26d03ce 0x8dc0f481ed0146 0xa52051c31d041e 0x3b40c74111826a) (w 0xbbc05f411f806e 0x6dc0cb40bf807a 0x9b2055c0790156 0x57c106822f003a)) (q (w 0x7604f8249036a 0xb8a000c0530001 0x35c05840538372 0x66c06540b18166) (w 0x80c064825b01ee 0x902059c07b049a 0x65c0db80ef03be 0x6dc0a340b38166)))) (q (q (q (w 0xcbc00f81728193 0x1c00182e3032e 0xb4a001c21f043a 0x49408b400784ea) (w 0xa2a00fc163016e 0xcb418d40b7813e 0x1e003826f028a 0xb22024c04900e5)) (q (w 0xca2003c00700e2 0x75c0cb82f7033a 0x1c403c8147002e 0xcb401d8233026e) (w 0xc2c00f40178142 0xcb406a824d00ee 0x70404081490656 0x3c409b809d01a2))) (q (q (w 0x9c400382d4803f 0x19405840078592 0x5c40ea80c9064a 0x5f41718191002a) (w 0x6cc076811f006e 0x33200ac09103a6 0x196107812d0182 0x1dc06f8087032d)) (q (w 0x9c178826880e3 0x14413081c280e7 0x2dc0808175041a 0x70a03bc09f0206) (w 0x98405181ed0046 0x8e18e8237041e 0x65c0d882070445 0x3c2011c02302fe)))))) (q (q (q (q (q (w 0x5b4057408184de 0x3140018073014e 0xc5409e83050066 0x39411282130356) (w 0x202001c0ed0366 0x22003c007012a 0xa6014802f805e 0x2ca019c2e502cd)) (q (w 0x51403d8277021a 0x4740364073849a 0x20604882c300db 0x244010802f00dd) (w 0xca017c0cf009a 0x51c036823f010a 0xa4003811d00ba 0x514196402983a6))) (q (q (w 0x552037c03b0067 0x9f40a28205065a 0x2ec09482e6813b 0x30c04e8213032e) (w 0x27609b832b028a 0xea050c10505a9 0x9f4037403b865a 0x2760a0809c80df)) (q (w 0x1a2051c20d04d9 0x11e0308059008e 0x42a030c05101e5 0x5140e68155040a) (w 0x7a053c0f904ee 0x14401a401f84f2 0x54404483190546 0xb6c04880470576)))) (q (q (q (w 0x3fc14a8111051a 0x18415d4035803e 0xac4048804700d2 0x1b2030c01f01fe) (w 0x182034c029035e 0xb1c01a80f5007e 0xd600f803700d2 0xa9a01fc0370101)) (q (w 0xfe01f80618346 0xc6403a8151056d 0x24401c804700a2 0x6c006403983a6) (w 0x7fc01c81e3055e 0x95c03182e90456 0x10402281bb017a 0xfc07382950346))) (q (q (w 0x1c01a81350052 0x540ee400d8316 0x9f418d80330366 0x36164800d002b) (w 0x43c03c804f00a5 0x124185401b80b2 0xa62019c2c30053 0xad201ac08905f2)) (q (w 0x6c01782ab05ba 0xcc00381d3019e 0x3410c801f05aa 0x1cc00f40398592) (w 0xa4162403f801a 0xb741574041802a 0x33c00d802f0572 0xb54003801503a6))))) (q (q (q (q (w 0x36006803f0082 0xe400680150599 0x561408070801b 0xc078401b801a) (w 0x6c13f82190026 0x9e400b4003801a 0x46c01b80be801b 0xbea001c00302f6)) (q (w 0xc7411b806502f2 0xad200bc18704fa 0x6b401d401b80b2 0x9a2017c27900f6) (w 0x53c0288175034e 0xde08481f10206 0x70411c81750039 0x34c052401d837e))) (q (q (w 0x96012826d022a 0xe60f880510039 0xa2201dc01f058d 0xa3201fc279034a) (w 0x5a4042803f03a2 0xb3a020c0dd051e 0x940a78041003e 0x17411c823f036e)) (q (w 0x1c01d81470616 0x5bc004403b8006 0x106054806101f6 0x17411c823f0049) (w 0x21402081470616 0x4d403f8265029e 0x6dc0ae402583a6 0x10605c81470616)))) (q (q (q (w 0x9416082a90526 0xc003803b012e 0xe41684015802a 0xc0fa8015048e) (w 0x24402082c4802b 0xb6c04b82af0072 0xb5c12281f3003e 0x560018007002a)) (q (w 0x9602e815701d1 0x26c18c80010131 0x154003829102a2 0x12a000c24701ce) (w 0x65c00282b1051a 0x1740128325059e 0x3c2012c07d011e 0x9201cc281012a))) (q (q (w 0x41634025800e 0x9600582cf004a 0x2a4153802d0539 0xee0898228805b) (w 0xb40a38239047e 0xbf4095814f010a 0x4d4003809700fe 0xaa2016c003004a)) (q (w 0xc940cb8097000a 0xb4160808f00ba 0xc012807d000e 0xa4c0b782a8805b) (w 0x3fc05480970002 0xc0038025005a 0x25c15240018016 0x65c01d8161000a)))))))) (q (q (q (q (q (w 0x51c1928239047e 0x96003808f00ba 0x68c12a816f0549 0x94054800f0566) (w 0x15c01c800105aa 0xb4c0018015001a 0x2140a780828003 0x28a006c2fd051e)) (q (w 0x27c080806b029e 0x5600882c8801f 0x65a012c0010065 0xfa016c333007a) (w 0x5d409d402f805e 0xb22007c1c5001e 0xce14f800702ca 0xe604f83090039))) (q (q (w 0x91c0a880d900bd 0x78411c80a28077 0x5d40a7822f037a 0x27c0718101020e) (w 0x19c028803b0596 0x24005824703ea 0x1401681d30042 0x4402680210012)) (q (w 0x1f4001802503a6 0x16000802f05aa 0x3e00e8051001d 0xf40188189032d) (w 0x8602b817b0666 0x54408c80390559 0x86c00c80ac805b 0x2c05a81e104a6)))) (q (q (q (w 0x54c11780eb045a 0x40407181070012 0x4bc09f805100b6 0xaa404f801d038e) (w 0x7d4123802d0596 0xb540028021000e 0x40088003005e 0xca002c02503a6)) (q (w 0x7c16a8093006a 0x40088003000a 0x16400e4005804a 0x2e405582b48013) (w 0x8e4006400b800a 0x740df82f3056e 0xb2c00482b2801b 0x2400d800c8013))) (q (q (w 0x8400381f50022 0x4001802f0016 0x4da004c005004a 0xacc0458297029e) (w 0x23414d809104aa 0x1400480850126 0xc00080070022 0x7cc007400185a6)) (q (w 0x2600882c0800b 0x9a411c802b037d 0x2e0a7800104fa 0x8641638013059d) (w 0x21c164400d8002 0x9f41348251032e 0x14168400f804e 0x9f4135820f0006))))) (q (q (q (q (w 0x160a7800b0002 0xb0a005c017042d 0xc44164401383ca 0x413e80f08033) (w 0x1c0028169010a 0x7604e82c88037 0x22006c001001a 0x6c00740098052)) (q (w 0xa4c078400f8002 0x6c00c401f84fa 0x83c168400f801e 0xc123807704d6) (w 0x7a00cc00104fa 0xb2c00882d90086 0xb22008c001003a 0x564011401d8036))) (q (q (w 0x61c00e80fd01c2 0x1dc00c8011041e 0x6c00780ff048e 0x14000800304fa) (w 0x5c0018217000b 0x16000800503de 0x3e16a80a70555 0xc123803705a1)) (q (w 0x4413b82d48023 0x53c09940118002 0xb5400781370026 0x4161827d000e) (w 0x3c0508000801f 0xcac16a400f8586 0x3c0064013841e 0x1bc008807a801b)))) (q (q (w 0x4c16a800d0002 0x7bc005400d8002 0x2e0018001001a 0x36c000814d0541) (w 0x7a002c0050006 0x2c0038009012e 0x52003c001000a 0xb2a004c27d006e)) (w 0x1c1238009018e 0x85c00080050006 0x30042 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2076022 : (runProg 5 (evenMask 217) (s2076022,get4 s2076022 0) p2076022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h44 h50 h63 h106 h114 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4001 u50 50) u114 114)
  have u81 := (R (R Z4002 u50 50) u114 114)
  have u33 := (R (R Z4087 u50 50) u114 114)
  have u97 := (R (R Z4088 u50 50) u114 114)
  have u42 := (R (R (R Z4116 u50 50) u106 106) u114 114)
  have u53 := (R (R Z4142 u50 50) u114 114)
  have u117 := (R (R Z4143 u50 50) u114 114)
  have u60 := (R (R (R Z4145 u50 50) u114 114) u124 124)
  have u127 := (R (R (R Z4147 u50 50) u63 63) u114 114)
  have u43 := (R u60 (R u44 (R u42 Z2226 42) 44) 60)
  have u48 := (R u60 (R u44 (R u42 Z2235 42) 44) 60)
  have u36 := (R u60 (R u44 (R u42 Z2237 42) 44) 60)
  have u12 := (R u60 (R u44 (R u42 Z2239 42) 44) 60)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u179 := (R Z3784 u205 205)
  have u76 := (R (R (R Z3932 u12 12) u50 50) u114 114)
  have u100 := (R (R (R Z4106 u36 36) u50 50) u114 114)
  have u107 := (R (R (R Z4125 u43 43) u50 50) u114 114)
  have u112 := (R (R (R Z4133 u48 48) u50 50) u114 114)
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u123 := (R u127 (R u121 (R u107 Z3037 107) 121) 127)
  have good : Claims4 f s2076022 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2768,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z756,(R u127 (R u112 Z3300 112) 127),Z756,Z756⟩,(R (R Z1362 u28 28) u155 155),(R u107 Z1811 107)⟩,⟨⟨(R u65 Z118 65),Z2906,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z956,(R (R Z3910 u50 50) u114 114),Z956,Z956⟩,(R u76 Z1434 76),Z1957⟩,⟨⟨(R u42 Z469 42),(R (R u121 Z2945 121) u123 123),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨(R u85 Z1106 85),Z4050,(R u85 Z1106 85),(R u85 Z1106 85)⟩,Z1530,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123)⟩,⟨⟨(R u107 Z556 107),Z3208,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1217,(R u127 Z1598 127),(R Z2616 u179 179)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z2802 u114 114) u117 117),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z785,Z3321,Z785,Z785⟩,(R (R Z1366 u28 28) u155 155),(R (R u100 Z1866 100) u108 108)⟩,⟨⟨(R u76 Z175 76),(R u57 Z2922 57),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z989,Z3946,Z989,Z989⟩,(R u85 Z1487 85),(R u112 (R u100 Z2042 100) 112)⟩,⟨⟨(R u76 Z488 76),(R u57 Z3014 57),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u85 Z1112 85),(R (R Z4071 u50 50) u114 114),(R u85 Z1112 85),(R u85 Z1112 85)⟩,Z1541,(R u112 Z2358 112)⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R u127 (R (R Z3260 u111 111) u123 123) 127),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,(R u57 Z1248 57),(R (R Z1631 u28 28) u160 160),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z2840 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u112 (R u76 Z816 76) 112),Z3521,(R u112 (R u76 Z816 76) 112),(R u112 (R u76 Z816 76) 112)⟩,(R Z1391 u123 123),(R (R u100 Z1870 100) u108 108)⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u121 Z2931 121),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1039,Z3959,Z1039,Z1039⟩,Z1511,(R u112 Z2051 112)⟩,⟨⟨Z512,(R u127 (R u121 Z3143 121) 127),Z512,Z512⟩,⟨(R u85 Z1166 85),(R (R Z4141 u50 50) u114 114),(R u85 Z1166 85),(R u85 Z1166 85)⟩,Z1559,(R u112 Z2370 112)⟩,⟨⟨(R Z665 u69 69),(R u60 Z3277 60),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1288,(R u100 Z1751 100),(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2859,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z921,Z3896,Z921,Z921⟩,Z1425,(R u101 Z1932 101)⟩,⟨⟨Z291,(R u121 Z2940 121),Z291,Z291⟩,⟨(R u85 Z1062 85),Z3977,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1516,(R u121 (R u107 Z2106 107) 121)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z3184 u58 58) u190 190),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1197,Z4152,Z1197,Z1197⟩,(R u127 Z1588 127),(R u112 (R (R Z2483 u108 108) u111 111) 112)⟩,⟨⟨Z719,(R u127 (R u112 Z3293 112) 127),Z719,Z719⟩,Z1337,(R u100 Z1797 100),Z2680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2793,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z775 u111 111),(R u112 Z3304 112),(R Z775 u111 111),(R Z775 u111 111)⟩,(R (R Z1363 u28 28) u155 155),(R u100 Z1845 100)⟩,⟨⟨(R u65 Z128 65),Z2909,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z983 u81 81),Z3916,(R Z983 u81 81),(R Z983 u81 81)⟩,(R Z1442 u124 124),(R u101 Z1985 101)⟩,⟨⟨(R u42 Z478 42),(R u121 Z2979 121),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u85 Z1107 85),(R (R Z4057 u50 50) u114 114),(R u85 Z1107 85),(R u85 Z1107 85)⟩,Z1533,(R (R (R u107 Z2222 107) u111 111) u123 123)⟩,⟨⟨(R u107 Z558 107),Z3210,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1223,Z1600,(R Z2618 u179 179)⟩⟩,⟨⟨⟨Z35,(R (R Z2804 u114 114) u117 117),Z35,Z35⟩,⟨Z791,Z3322,Z791,Z791⟩,Z1384,(R u100 Z1867 100)⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u57 Z2923 57),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z990,(R (R Z3953 u50 50) u114 114),Z990,Z990⟩,Z1501,(R u100 Z2043 100)⟩,⟨⟨(R u76 Z496 76),(R u57 Z3112 57),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u21 Z1140 21),Z4072,(R u21 Z1140 21),(R u21 Z1140 21)⟩,Z1544,(R u112 Z2359 112)⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R u127 (R (R Z3262 u111 111) u123 123) 127),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,(R u57 Z1251 57),(R (R Z1632 u28 28) u160 160),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z2841 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u112 (R u76 Z821 76) 112),Z3524,(R u112 (R u76 Z821 76) 112),(R u112 (R u76 Z821 76) 112)⟩,(R Z1392 u123 123),(R u101 Z1891 101)⟩,⟨⟨(R u100 Z183 100),(R u121 Z2933 121),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1041,Z3966,Z1041,Z1041⟩,Z1512,(R u112 (R u100 Z2054 100) 112)⟩,⟨⟨Z524,(R u127 (R u121 Z3144 121) 127),Z524,Z524⟩,⟨(R u85 Z1168 85),(R (R Z4144 u50 50) u114 114),(R u85 Z1168 85),(R u85 Z1168 85)⟩,Z1570,Z2375⟩,⟨⟨(R Z670 u69 69),Z3279,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1763 u97 97) u106 106) u114 114),(R u60 Z2656 60)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2863,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z941,Z3897,Z941,Z941⟩,(R u76 Z1426 76),(R u101 Z1933 101)⟩,⟨⟨(R u65 Z437 65),(R u121 Z2941 121),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3979,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,Z1518,(R u44 (R u42 Z2130 42) 44)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z3205,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1199,Z4163,Z1199,Z1199⟩,(R u127 Z1592 127),(R u112 (R (R Z2484 u108 108) u111 111) 112)⟩,⟨⟨Z723,(R u127 Z3294 127),Z723,Z723⟩,Z1338,(R u107 (R u100 Z1799 100) 107),(R u100 Z2683 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z777,(R u112 Z3306 112),Z777,Z777⟩,(R (R Z1364 u28 28) u155 155),(R u100 Z1851 100)⟩,⟨⟨(R u65 Z129 65),Z2910,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z985 u81 81),Z3940,(R Z985 u81 81),(R Z985 u81 81)⟩,(R u85 Z1475 85),(R u101 Z1987 101)⟩,⟨⟨(R u42 Z479 42),(R u60 (R u57 Z3001 57) 60),(R u42 Z479 42),(R u42 Z479 42)⟩,⟨(R u85 Z1109 85),Z4061,(R u85 Z1109 85),(R u85 Z1109 85)⟩,Z1536,(R Z2325 u111 111)⟩,⟨⟨(R u76 Z597 76),(R u127 (R (R Z3258 u111 111) u123 123) 127),(R u76 Z597 76),(R u76 Z597 76)⟩,Z1226,(R (R Z1628 u28 28) u160 160),(R Z2619 u179 179)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2806,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u112 (R u76 Z810 76) 112),Z3325,(R u112 (R u76 Z810 76) 112),(R u112 (R u76 Z810 76) 112)⟩,(R Z1389 u123 123),(R (R u100 Z1868 100) u108 108)⟩,⟨⟨(R u76 Z178 76),(R u57 Z2925 57),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1014 u28 28) u148 148),Z3954,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,Z1504,(R u112 (R u100 Z2048 100) 112)⟩,⟨⟨(R u76 Z497 76),(R u127 (R u121 Z3132 121) 127),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u85 Z1156 85),Z4075,(R u85 Z1156 85),(R u85 Z1156 85)⟩,Z1546,Z2365⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R u127 (R (R Z3263 u111 111) u123 123) 127),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,(R u121 Z1265 121),Z1638,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 Z2849 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u112 (R u76 Z822 76) 112),Z3756,(R u112 (R u76 Z822 76) 112),(R u112 (R u76 Z822 76) 112)⟩,(R Z1393 u123 123),(R u101 Z1895 101)⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u121 Z2934 121),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z3973 u50 50) u114 114),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,Z1513,(R u112 Z2057 112)⟩,⟨⟨Z529,(R (R Z3179 u58 58) u190 190),Z529,Z529⟩,⟨(R u85 Z1170 85),(R (R Z4146 u50 50) u114 114),(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u127 Z1583 127),(R Z2380 u106 106)⟩,⟨⟨Z698,(R u60 Z3282 60),Z698,Z698⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z1765,(R u60 Z2665 60)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2886,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z944,Z3902,Z944,Z944⟩,(R u76 Z1428 76),(R u101 Z1934 101)⟩,⟨⟨(R u65 Z443 65),(R u121 Z2942 121),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1083 21),(R (R Z4026 u50 50) u114 114),(R u21 Z1083 21),(R u21 Z1083 21)⟩,Z1519,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z3206,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,Z1200,(R u127 Z1595 127),(R u112 (R (R Z2486 u108 108) u111 111) 112)⟩,⟨⟨Z724,(R u127 (R u112 Z3298 112) 127),Z724,Z724⟩,Z1340,(R u107 (R u100 Z1800 100) 107),(R u100 Z2692 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2795,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z780,(R u112 Z3310 112),Z780,Z780⟩,(R (R Z1365 u28 28) u155 155),(R (R u100 Z1865 100) u108 108)⟩,⟨⟨(R u65 Z130 65),Z2911,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z988 u81 81),Z3945,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u85 Z1481 85),(R u101 Z2000 101)⟩,⟨⟨(R u76 Z486 76),(R u60 (R u57 Z3003 57) 60),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u85 Z1111 85),Z4063,(R u85 Z1111 85),(R u85 Z1111 85)⟩,Z1537,(R u42 Z2348 42)⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R u127 (R Z3259 u123 123) 127),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R u57 Z1239 57),(R (R Z1629 u28 28) u160 160),Z2639⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z2837 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u76 Z814 76),Z3495,(R u76 Z814 76),(R u76 Z814 76)⟩,(R Z1390 u123 123),(R (R u100 Z1869 100) u108 108)⟩,⟨⟨(R u76 Z181 76),(R u57 Z2927 57),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1037,Z3957,Z1037,Z1037⟩,Z1510,(R u100 Z2049 100)⟩,⟨⟨(R u76 Z499 76),(R u121 Z3137 121),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u85 Z1157 85),Z4077,(R u85 Z1157 85),(R u85 Z1157 85)⟩,Z1553,(R u112 Z2369 112)⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3264,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,(R u121 Z1268 121),Z1658,Z2647⟩⟩,⟨⟨⟨Z87,(R Z2855 u117 117),Z87,Z87⟩,⟨(R (R Z906 u17 17) u50 50),Z3854,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R u76 Z1423 76),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u121 Z2939 121),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u85 Z1060 85),Z3974,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1515,(R u121 (R u107 Z2102 107) 121)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z3181 u58 58) u190 190),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u85 Z1171 85),Z4150,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u127 Z1586 127),(R u112 (R (R Z2482 u108 108) u111 111) 112)⟩,⟨⟨Z700,(R u127 Z3292 127),Z700,Z700⟩,Z1335,(R u107 (R u100 Z1796 100) 107),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2888,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z945,Z3903,Z945,Z945⟩,(R u76 Z1432 76),(R u101 Z1939 101)⟩,⟨⟨Z459,(R u121 Z2944 121),Z459,Z459⟩,⟨(R u85 Z1103 85),(R (R Z4042 u50 50) u114 114),(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z1520,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123)⟩,⟨⟨(R u107 Z554 107),Z3207,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1202,(R u127 Z1597 127),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117)⟩,⟨⟨Z751,(R u127 Z3299 127),Z751,Z751⟩,Z1341,(R u107 Z1808 107),Z2753⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076022 ok2076022)
