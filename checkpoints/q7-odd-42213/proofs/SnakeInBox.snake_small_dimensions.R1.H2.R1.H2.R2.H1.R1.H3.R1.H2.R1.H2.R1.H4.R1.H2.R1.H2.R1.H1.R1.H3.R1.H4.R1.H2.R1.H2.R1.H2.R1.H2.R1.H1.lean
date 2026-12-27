import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2657717 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 93694038668630720082395158) (lf 139103053766813) (lf 3318163)) (node (lf 46731190509573) (lf 4228309039) (lf 66527500738633) (lf 16644243576)) (node (lf 12953297041) (lf 99135754527527676485861384) (lf 2072825) (lf 13087719478)) (node (lf 1433773) (lf 12544200349672429731908) (lf 3383707) (lf 126459138850916))) (node (node (lf 78582687194285503361908741) (lf 66524816023607) (lf 6376054815) (lf 3244397)) (node (lf 47830836371463) (lf 869299194305118384) (lf 136904835899561) (lf 11275624488)) (node (lf 29139809902597) (lf 1695939) (lf 7986798679) (lf 123158187999296)) (node (lf 15906218125) (lf 122060287959190) (lf 3506473) (lf 138555109113976))) (node (node (lf 11208302727) (lf 106115288604825) (lf 106993846205060452603936802) (lf 3416479)) (node (lf 10268893321) (lf 117111478853765) (lf 139104396091597) (lf 15302156388)) (node (lf 56628540203047) (lf 1695823) (lf 16980353213) (lf 16107724912)) (node (lf 16040452263) (lf 123709622509769) (lf 3506487) (lf 16040452263))) (node (node (lf 42333143965709) (lf 35738221977629) (lf 130857454854310) (lf 1335448)) (node (lf 10478164998020038557708) (lf 118210990497927) (lf 132507057856721) (lf 125355600674856)) (node (lf 89464347826477860678582308) (lf 132505178595529) (lf 8389533761) (lf 15772319828)) (node (lf 132504104607917) (lf 14967087323) (lf 3162443) (lf 132504104607917)))) (node (node (node (lf 1597573) (lf 93696104730989123407757334) (lf 139103322218653) (lf 3342691)) (node (lf 117108257235091) (lf 106115691372719) (lf 66527500509225) (lf 105563585773596)) (node (lf 15100747921) (lf 119311039013061) (lf 2072805) (lf 123157516910646)) (node (lf 1925295) (lf 12544200348022960848916) (lf 3375389) (lf 138553766936676))) (node (node (lf 13221568645) (lf 66524279119913) (lf 122610245099679) (lf 3359091)) (node (lf 100615582834835) (lf 811075) (lf 136904835670185) (lf 12215148598)) (node (lf 55528894275589) (lf 1925339) (lf 13872496543862660726840) (lf 15772155968)) (node (lf 4228259887) (lf 53332287348821) (lf 3309867) (lf 4228259887))) (node (node (lf 13356032135) (lf 4228358203) (lf 13134568226422340206660) (lf 3383707)) (node (lf 17044376608787) (lf 8412670172895966150788) (lf 9298226494919463764140) (lf 16107044899)) (node (lf 100617059377319) (lf 14027448519) (lf 1024121) (lf 16913031292)) (node (lf 62125695688745) (lf 119311441666201) (lf 3408193) (lf 62125695688745))) (node (node (lf 43432789811215) (lf 68723570810909) (lf 1908841) (lf 12886147136)) (node (lf 10551960982613777399830) (lf 7896134315035445444742) (lf 1085498367919390896) (lf 138549740404776)) (node (lf 89464347826477860678565896) (lf 132506252353741) (lf 8120967233) (lf 123159664394326)) (node (lf 3691421747) (lf 68725718605909) (lf 3375445) (lf 3691421747)))) (node (node (node (lf 1335443) (lf 104465954168998) (lf 8265136760400524181660) (lf 3457381)) (node (lf 7822230220957885309074) (lf 1581121) (lf 136905372803303) (lf 138548935098396)) (node (lf 303139) (lf 8560262142083443769480) (lf 1745077) (lf 131953610063926)) (node (lf 7315267629) (lf 52232775720983) (lf 3359007) (lf 138553901154406))) (node (node (lf 13221798021) (lf 106115288719513) (lf 1843297) (lf 3375481)) (node (lf 100615582834823) (lf 46734412161093) (lf 909419) (lf 13422362659)) (node (lf 8412526040113757855906) (lf 7315497029) (lf 8389615707) (lf 14362894422)) (node (lf 7449468967) (lf 66526426882121) (lf 3391797) (lf 7449468967))) (node (node (lf 22541129293829) (lf 12685107355) (lf 1892455) (lf 13087408144)) (node (lf 120409073885339) (lf 56630687899719) (lf 110620845065368920025317422) (lf 16912449571)) (node (lf 127005875364007) (lf 1712209) (lf 991345) (lf 125357748158536)) (node (lf 62126769446953) (lf 136903762026697) (lf 3227973) (lf 62126769446953))) (node (node (lf 10403094675) (lf 139101174472861) (lf 57731273498665) (lf 14228324436)) (node (lf 10671595673) (lf 57729259987013) (lf 974899) (lf 123157382692916)) (node (lf 128105521160359) (lf 8855378520966094717072) (lf 3227907) (lf 138552827412566)) (node (lf 1482805) (lf 68725987057749) (lf 3490133) (lf 1482805)))) (node (node (node (lf 4630585349) (lf 1515577) (lf 6510338079) (lf 3408231)) (node (lf 30238650327059) (lf 12953575601) (lf 136904835915945) (lf 131951999451166)) (node (lf 1351843) (lf 1695949) (lf 8121147447) (lf 13087801408)) (node (lf 11879686309) (lf 103367511432038389123694614) (lf 3309863) (lf 16912449643))) (node (node (lf 2617434119) (lf 136901614297241) (lf 15101305049) (lf 3506553)) (node (lf 118209782145159) (lf 55531042021381) (lf 1941613) (lf 14362632278)) (node (lf 30239724216359) (lf 14832738501) (lf 8255135803) (lf 15302418532)) (node (lf 11879702695) (lf 66526963769417) (lf 3522869) (lf 11879702695))) (node (node (lf 7379454317793767399558) (lf 35738222026805) (lf 108203214755541699262988326) (lf 138548129792016)) (node (lf 981886983952629915) (lf 98531217785703672605851654) (lf 1076488969238724782) (lf 105564391079976)) (node (lf 1384489) (lf 62128917192777) (lf 925761) (lf 136352864600136)) (node (lf 132503030849705) (lf 136904298930329) (lf 3375433) (lf 132503030849705))) (node (node (lf 29139004465171) (lf 35738356211743) (lf 57731273269289) (lf 15436284006)) (node (lf 15100797081) (lf 99135754527527676485877828) (lf 811091) (lf 136351522422836)) (node (lf 8560118009301034123400) (lf 6107619411) (lf 3350935) (lf 15772418144)) (node (lf 11363446580124630417428) (lf 68725718556701) (lf 3473751) (lf 11363446580124630417428))))) (node (node (node (node (lf 1106053) (lf 93696104730989123407855654) (lf 123709890928845) (lf 3375457)) (node (lf 46732801187861) (lf 4228309023) (lf 66527500738601) (lf 16912679036)) (node (lf 15100780689) (lf 114912455614661) (lf 2040037) (lf 109963377180726)) (node (lf 1417379) (lf 102762089264516544363790356) (lf 3522835) (lf 15772450916))) (node (node (lf 9463472261) (lf 66524279136297) (lf 123710025195735) (lf 3342701)) (node (lf 47832447049751) (lf 565315) (lf 136905372803273) (lf 12080021539)) (node (lf 55528894308389) (lf 1794255) (lf 7986798647) (lf 125357211287616)) (node (lf 8707709976289488437388) (lf 118761685827734) (lf 3522857) (lf 8707709976289488437388))) (node (node (lf 13355786375) (lf 136902151184553) (lf 1876069) (lf 3441021)) (node (lf 12416393367) (lf 125907571875973) (lf 139104396091565) (lf 15435874339)) (node (lf 56628540137479) (lf 5436465223) (lf 139104060407996) (lf 16643981379)) (node (lf 16040583343) (lf 136904298930391) (lf 3522871) (lf 16040583343))) (node (node (lf 918828892453732493) (lf 68723839311925) (lf 1071984270166769830) (lf 11275534376)) (node (lf 10537361557) (lf 127007083520135) (lf 132507057660081) (lf 15771959336)) (node (lf 89464347790445215167578120) (lf 132506252353743) (lf 8389402689) (lf 131955623329876)) (node (lf 132504104607913) (lf 122060556427418) (lf 3244363) (lf 132504104607913)))) (node (node (node (lf 1204359) (lf 101717107859607) (lf 139103053717709) (lf 3375461)) (node (lf 117108525670547) (lf 106115691372703) (lf 132506789404901) (lf 123155772080156)) (node (lf 15101075609) (lf 8560262142083443769540) (lf 2072789) (lf 125356540198966)) (node (lf 1532067) (lf 12544200349672429617172) (lf 3440925) (lf 15772467302))) (node (node (lf 11074117765) (lf 66524816023593) (lf 122609976598687) (lf 3391859)) (node (lf 118207768879251) (lf 1614019) (lf 9150666052579048063144) (lf 12885426211)) (node (lf 88255274378863047984037892) (lf 1053962173398220994) (lf 16712016089) (lf 131954281152576)) (node (lf 7449485359) (lf 48934106603593) (lf 3457327) (lf 7449485359))) (node (node (lf 1122313) (lf 8254890043) (lf 13134568226422340206628) (lf 3539327)) (node (lf 32437673631771) (lf 1630279) (lf 1957999) (lf 16107462768)) (node (lf 100616656707719) (lf 16040730831) (lf 1024113) (lf 116561655005256)) (node (lf 35737416605737) (lf 136903762043033) (lf 3440961) (lf 35737416605737))) (node (node (lf 1543675923) (lf 139101174472891) (lf 62129454243941) (lf 1245251)) (node (lf 10551960982613777399822) (lf 8486430125394151096454) (lf 1085498367650955440) (lf 105565196386356)) (node (lf 128104447402149) (lf 132506252353737) (lf 3162371) (lf 15772336214)) (node (lf 3959857203) (lf 51133398294557) (lf 3391829) (lf 3959857203)))) (node (node (node (lf 1597587) (lf 104465954168982) (lf 1826911) (lf 3506533)) (node (lf 7822230220957683957892) (lf 4362575921) (lf 132506789404873) (lf 105563719991326)) (node (lf 319523) (lf 8560262142083443753096) (lf 991351) (lf 136351656640566)) (node (lf 4094009381) (lf 103367511432038939215151174) (lf 3522847) (lf 16108052592))) (node (node (lf 7231862348606289805445) (lf 136902151184567) (lf 12986944728738600517712) (lf 3408249)) (node (lf 118207768879239) (lf 55531042054213) (lf 876643) (lf 13423108168)) (node (lf 8412526037914533249156) (lf 7315628109) (lf 8389615675) (lf 15033172035)) (node (lf 4228243471) (lf 53332287332425) (lf 3424565) (lf 4228243471))) (node (node (lf 40134926016521) (lf 12819325083) (lf 61029808365639) (lf 123154966773776)) (node (lf 120409073868947) (lf 47833655336967) (lf 132507192058063) (lf 16912769148)) (node (lf 6715398561535624495238) (lf 53331750412361) (lf 991329) (lf 126457259802696)) (node (lf 62125695639569) (lf 119311307448473) (lf 3293509) (lf 62125695639569))) (node (node (lf 10403111059) (lf 7084401006900703232156) (lf 66528037642343) (lf 14362542166)) (node (lf 12953313437) (lf 40136939708425) (lf 1007715) (lf 125356405981236)) (node (lf 6789194545579406164104) (lf 5839167571) (lf 3252619) (lf 125359358771296)) (node (lf 29140480991253) (lf 53332555767837) (lf 3539285) (lf 29140480991253)))) (node (node (node (lf 2483200005) (lf 35737953558581) (lf 6376087639) (lf 3457383)) (node (lf 47830836371475) (lf 12953559225) (lf 128108608430249) (lf 136350046027806)) (node (lf 1368227) (lf 1679555) (lf 974951) (lf 109964048269376)) (node (lf 12685025453) (lf 119311441649815) (lf 3375401) (lf 16913358972))) (node (node (lf 4764917767) (lf 106115288703129) (lf 15101305041) (lf 3539321)) (node (lf 6715326495144419672198) (lf 97926090784102505085681668) (lf 68727060930661) (lf 15033172003)) (node (lf 30239321546759) (lf 15906480325) (lf 2072701) (lf 15435874371)) (node (lf 12819243183) (lf 123709622509781) (lf 3359031) (lf 12819243183))) (node (node (lf 7379454317793767399556) (lf 33539064504349) (lf 128108608413863) (lf 10470227996)) (node (lf 1286173) (lf 118211393167559) (lf 1974385) (lf 11274838056)) (node (lf 22542605918217) (lf 53331750363153) (lf 794689) (lf 138551887888456)) (node (lf 132504104607919) (lf 136903761928345) (lf 3408201) (lf 132504104607919))) (node (node (lf 46731190509587) (lf 4362592311) (lf 66528037642341) (lf 1245291)) (node (lf 15101075615) (lf 99135754491495030974873608) (lf 811059) (lf 138550545711156)) (node (lf 8560118009301034107016) (lf 6107586579) (lf 3514795) (lf 131956428636256)) (node (lf 11363464594523139899412) (lf 123709890978005) (lf 3490135) (lf 11363464594523139899412))))) (node (node (node (node (lf 1204357) (lf 93696104730989123407855638) (lf 139103322218709) (lf 3408225)) (node (lf 46732801122309) (lf 4228243487) (lf 57731139051561) (lf 86871887822876)) (node (lf 15101075613) (lf 114912455614601) (lf 2040021) (lf 116560447045686)) (node (lf 1532077) (lf 12544200349672429731860) (lf 3178773) (lf 131956697071716))) (node (node (lf 10000343173) (lf 35737953542185) (lf 123710025162959) (lf 3342703)) (node (lf 47832446984199) (lf 581699) (lf 136905372803241) (lf 12080930868)) (node (lf 55528088969221) (lf 1925327) (lf 7986667575) (lf 126456722931776)) (node (lf 1433647) (lf 122060220711062) (lf 3162411) (lf 1433647))) (node (node (lf 11208417415) (lf 136902151184537) (lf 59930162520101) (lf 3473789)) (node (lf 14563877015) (lf 8412670172896167502018) (lf 132507057627309) (lf 15436374118)) (node (lf 88858040197222780681601030) (lf 7449747535) (lf 1007679) (lf 16644595832)) (node (lf 1450033) (lf 123709622509721) (lf 3391803) (lf 1450033))) (node (node (lf 17043571204103) (lf 33538661785629) (lf 127558852591782) (lf 12080840756)) (node (lf 12684861595) (lf 127008023109831) (lf 1085498367919587536) (lf 131952670539816)) (node (lf 89464347826474012186542088) (lf 123709085556937) (lf 8121098337) (lf 136353669906516)) (node (lf 132504104607889) (lf 1810525) (lf 3293515) (lf 132504104607889)))) (node (node (node (lf 1335431) (lf 105015642742935) (lf 121510330736797) (lf 3391845)) (node (lf 117108257235077) (lf 864796144299262110) (lf 136904835916005) (lf 131951865233436)) (node (lf 15101075601) (lf 7969930299079227113608) (lf 2072757) (lf 126456051843126)) (node (lf 1053944579064430754) (lf 990910679573102740) (lf 3490077) (lf 131956831289446))) (node (node (lf 11074183301) (lf 106115288719541) (lf 1008928926708908190) (lf 3539315)) (node (lf 100615985504407) (lf 1630403) (lf 1925227) (lf 12886237248)) (node (lf 95119098552453) (lf 1679437) (lf 136904768684216) (lf 136352327729216)) (node (lf 4228243495) (lf 66526426882133) (lf 3178801) (lf 4228243495))) (node (node (lf 22541129293831) (lf 94905178124558541550665754) (lf 13134550210374361710628) (lf 10201726992)) (node (lf 50029859676187) (lf 47834058006599) (lf 7584211047) (lf 16643981347)) (node (lf 127005875314855) (lf 14966972615) (lf 1024097) (lf 117661166649416)) (node (lf 62125695672361) (lf 123709622493385) (lf 3547567) (lf 62125695672361))) (node (node (lf 82814444134824463330082835) (lf 139101174472885) (lf 66527500755045) (lf 1597592)) (node (lf 10551960982613777367054) (lf 8486466157489704943750) (lf 1085497268139327664) (lf 12080144436)) (node (lf 101716705222823) (lf 123709085524113) (lf 3187075) (lf 131955757547606)) (node (lf 3557187603) (lf 68725718605853) (lf 3424597) (lf 3557187603)))) (node (node (node (lf 873787397950718084) (lf 101167352037526) (lf 6510338135) (lf 3539301)) (node (lf 7822230220957885309060) (lf 11806208975238779568176) (lf 132506789404841) (lf 123155906297886)) (node (lf 417827) (lf 745551) (lf 8121147495) (lf 138550679928886)) (node (lf 7315234853) (lf 103367511432038939215151126) (lf 3178789) (lf 16643981419))) (node (node (lf 1543577607) (lf 101717107875993) (lf 15101321437) (lf 3449251)) (node (lf 118209782161559) (lf 46734143692805) (lf 1941739) (lf 14227767331)) (node (lf 8412526040113556504708) (lf 14027432133) (lf 1007707) (lf 15033983072)) (node (lf 7449600047) (lf 66526963769429) (lf 3473717) (lf 7449600047))) (node (node (lf 110511187370117) (lf 104466222637210) (lf 108203214782563847118798918) (lf 15771762704)) (node (lf 837756402579759250) (lf 56630687948871) (lf 132507192058031) (lf 98967321215016)) (node (lf 8486285992611741450374) (lf 53331750395977) (lf 991297) (lf 15772221512)) (node (lf 91882494649641645491191824) (lf 136904298930377) (lf 3342661) (lf 91882494649641645491191824))) (node (node (lf 84672462880915) (lf 1564735) (lf 66527500755017) (lf 15033630816)) (node (lf 15100797085) (lf 57729796874311) (lf 1007699) (lf 15772057652)) (node (lf 8560118009301034123428) (lf 6107603027) (lf 3293443) (lf 126458870415456)) (node (lf 11363464596172608782372) (lf 68725718556749) (lf 3359063) (lf 11363464596172608782372)))) (node (node (node (lf 4630683653) (lf 31339772813353) (lf 52232909938719) (lf 3539303)) (node (lf 47832446984211) (lf 12953559217) (lf 136905372803301) (lf 138549069316126)) (node (lf 1351717) (lf 1794253) (lf 974935) (lf 116561118134336)) (node (lf 15906218149) (lf 122060287959238) (lf 3408169) (lf 136355548954736))) (node (node (lf 4765048839) (lf 136902151184565) (lf 1013431976714764496) (lf 3187075)) (node (lf 10268893333) (lf 97926681079912863791333380) (lf 110016824881924623630434348) (lf 15033720928)) (node (lf 56628540153895) (lf 14832738445) (lf 68727732019293) (lf 15436636262)) (node (lf 16040468655) (lf 119311441764553) (lf 3408183) (lf 16040468655))) (node (node (lf 15944059559941) (lf 68723570860085) (lf 131407143297191) (lf 10604445726)) (node (lf 33537051025429) (lf 127007486189767) (lf 62129856946225) (lf 109962437656616)) (node (lf 31338833174537) (lf 62128917192721) (lf 8389599329) (lf 117661971955796)) (node (lf 106114751766697) (lf 8255152219) (lf 3457353) (lf 106114751766697))) (node (node (lf 46732801122323) (lf 4362592287) (lf 62129454227529) (lf 1925272)) (node (lf 12953297049) (lf 99135754527523827993837576) (lf 679987) (lf 105565330604086)) (node (lf 483375) (lf 1744981) (lf 3522821) (lf 136354475212896)) (node (lf 11363464596172608667668) (lf 139103322218715) (lf 3539287) (lf 11363464596172608667668))))) (node (node (node (node (lf 1335429) (lf 93696104703966975552176150) (lf 139103322218701) (lf 3514795)) (node (lf 10182981046450943836164) (lf 106115691405495) (lf 66528037642313) (lf 10469269532)) (node (lf 12953264273) (lf 119310502125705) (lf 2039989) (lf 117659958689846)) (node (lf 1532079) (lf 12544182333624451366932) (lf 3211543) (lf 136354743648356))) (node (node (lf 11074084997) (lf 66524816023605) (lf 123710025162911) (lf 3482023)) (node (lf 10256632915856606773254) (lf 680003) (lf 132506789159081) (lf 12214255651)) (node (lf 55528894341157) (lf 1794243) (lf 2039929) (lf 12885778496)) (node (lf 3288719399) (lf 1777753) (lf 3244331) (lf 3288719399))) (node (node (lf 13355901063) (lf 136901614182553) (lf 55531981545509) (lf 3359103)) (node (lf 7969822186296669536392) (lf 8412634141899923931268) (lf 8855504637150434525356) (lf 1925283)) (node (lf 88859811120685952352403462) (lf 7449731143) (lf 14093861976347205419070) (lf 16912449603)) (node (lf 35737416622121) (lf 136903762043081) (lf 3375425) (lf 35737416622121))) (node (node (lf 25840603766799) (lf 68723570810925) (lf 130857387475110) (lf 12215058486)) (node (lf 1302559) (lf 127008023044231) (lf 1085498367919587504) (lf 136350717116456)) (node (lf 89464347826477860678582280) (lf 132505178579145) (lf 8121098305) (lf 138552693194836)) (node (lf 7084346957107568115856) (lf 53332555817045) (lf 3342667) (lf 7084346957107568115856)))) (node (node (node (lf 1597575) (lf 855785096552431766) (lf 139103053652125) (lf 3424613)) (node (lf 6641530511650192507012) (lf 860289795624386718) (lf 128108608659625) (lf 136349911810076)) (node (lf 864778000343957648) (lf 8560262138234951729288) (lf 1876181) (lf 15772074038)) (node (lf 4094042157) (lf 1761367) (lf 3522845) (lf 136354877866086))) (node (node (lf 13221666949) (lf 106115288719529) (lf 1004422578034032798) (lf 3252619)) (node (lf 118208171548823) (lf 1613893) (lf 893035) (lf 1597603)) (node (lf 125905424130181) (lf 6241755205) (lf 1024123) (lf 138551351017536)) (node (lf 3154436111) (lf 66526963769431) (lf 3375413) (lf 3154436111))) (node (node (lf 40134925950983) (lf 12819341499) (lf 13134568226422339960868) (lf 10939924496)) (node (lf 120407060603027) (lf 56630151028807) (lf 7449927727) (lf 16644333688)) (node (lf 127004935774343) (lf 16040714439) (lf 1024065) (lf 123158724870216)) (node (lf 35737416572945) (lf 136904298930389) (lf 3178821) (lf 35737416572945))) (node (node (lf 10134659219) (lf 139101174472877) (lf 57731273498697) (lf 13423018056)) (node (lf 10671579287) (lf 1646665) (lf 974947) (lf 109963242962996)) (node (lf 128104984289447) (lf 132506252353681) (lf 3195139) (lf 136353804124246)) (node (lf 3959873587) (lf 53332555767885) (lf 3473749) (lf 3959873587)))) (node (node (node (lf 1409359877) (lf 104465886920854) (lf 53332690001951) (lf 3359079)) (node (lf 1237015) (lf 12953575613) (lf 136904835915977) (lf 15771877406)) (node (lf 811043) (lf 12175328519692063703106) (lf 8121147479) (lf 12885450816)) (node (lf 7315365933) (lf 103367511405016791359471638) (lf 3211559) (lf 16644923512))) (node (node (lf 4764803079) (lf 136901614297257) (lf 15101321425) (lf 3473785)) (node (lf 118209782145171) (lf 55531042086981) (lf 1958123) (lf 14362001443)) (node (lf 1368103) (lf 15906513101) (lf 1007675) (lf 15301640259)) (node (lf 91277957943850287122137102) (lf 66526426865737) (lf 3506485) (lf 91277957943850287122137102))) (node (node (lf 110512261243017) (lf 1548349) (lf 108203214782563847118798886) (lf 136349106503696)) (node (lf 981871590655615122) (lf 56630687883271) (lf 1080995317913600174) (lf 100066832859176)) (node (lf 8486322024707295297670) (lf 53331750395921) (lf 925793) (lf 131954818023496)) (node (lf 106114751783081) (lf 123709622395033) (lf 3342663) (lf 106114751783081))) (node (node (lf 1220629) (lf 35738356211759) (lf 66527500754985) (lf 15302066276)) (node (lf 12953313433) (lf 57729796874309) (lf 1007667) (lf 131953475846196)) (node (lf 8560118005452542083208) (lf 5704933395) (lf 3326211) (lf 15033262176)) (node (lf 11363464596172608782356) (lf 51132995575837) (lf 3408215) (lf 11363464596172608782356)))) (node (node (node (lf 4630814725) (lf 66524279136309) (lf 6376054863) (lf 3178861)) (node (lf 30238650327047) (lf 12953526449) (lf 132506789388489) (lf 11274616867)) (node (lf 29140078370853) (lf 1925325) (lf 974903) (lf 117660629778496)) (node (lf 15906349229) (lf 999917878962077846) (lf 3457321) (lf 138554572243056))) (node (node (lf 10134560903) (lf 101716973658265) (lf 6913040483) (lf 3219847)) (node (lf 84122774184073) (lf 117111747322053) (lf 139104396091621) (lf 15301640227)) (node (lf 56627600613383) (lf 15906480269) (lf 14020088513050138345532) (lf 16107044931)) (node (lf 12819226791) (lf 119311441764505) (lf 3473719) (lf 12819226791))) (node (node (lf 24740957921293) (lf 35738221977645) (lf 130857454854342) (lf 1245219)) (node (lf 10478164998020038606868) (lf 127008023060679) (lf 132507192107217) (lf 123156577386536)) (node (lf 31339370061861) (lf 123709085573321) (lf 8389533793) (lf 123159530176596)) (node (lf 132503030833321) (lf 104576584825608357357961242) (lf 3490121) (lf 132503030833321))) (node (node (lf 29139004465157) (lf 4228341815) (lf 62129454227497) (lf 16107372656)) (node (lf 15100780697) (lf 99135754527527676485877768) (lf 13651140118577370775602) (lf 12214362166)) (node (lf 10994736881380318609442) (lf 51132995510293) (lf 3547567) (lf 138553498501216)) (node (lf 1499191) (lf 139103053766869) (lf 3359067) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3638684730e21 0x18323d1c3730729 0x19242fa47a58c82 0x1ea632485ba8f4f) (w 0x5fc14081390405 0x15cc2ca85a70256 0x42b585710ada 0x1c406a412b8a3e)) (q (w 0x7a4102407181c6 0xe122cac0a301c7 0x191a3d5c3730756 0xb6c1cf46478c92) (w 0x91c36c47ad884a 0x12fc37947af8e5a 0x1e82379c6f70df6 0x1ece28387b18a1a))) (q (q (w 0x1dfc39780fb0d39 0x8fc11d86d88f6b 0xf6c1ec874e847f 0x1df41eb87588f6f) (w 0xf5433a47b98f6e 0x1ee63dc86810cde 0x1eee2fa86490bd1 0xe0e1b983930706)) (q (w 0x162e2d986350b15 0x1eba3dec6410b91 0x1f0629687bf848a 0x1ebc3df82410dcd) (w 0x42c07b86948f5f 0x180e32486028f7f 0xe4c3e1c7bb070d 0x1f1e1b983ad0f8b)))) (q (q (q (w 0x18a62c0862909fd 0x1da22d9c6350b65 0x1d323e4c74f0792 0x1d363e483c507ae) (w 0x1a4a3e4c7bf0e41 0x1f2408587cb81f2 0x1f363d485ae8f93 0x12a429647cf8406)) (q (w 0x1f4e27c844c8fa3 0x18142f5c6410bd5 0x1b6411a86fc8fab 0x8c412086d68faf) (w 0x8bc33446d78fae 0x1f5e36b86670cc6 0x180e21986030be9 0x7ea3ecc21f03f1))) (q (q (w 0x11922c5c0e10b16 0x1ef42d847db829a 0xb7c1d147bd852a 0x19a412186808fbb) (w 0x17b23d7c7af0cc6 0x109c1d045ed8c6a 0x1f563ea84328fbf 0x1f8638d83d70e41)) (q (w 0x1dca3e3c5170f8d 0x161c05347e388da 0x161e3d485c6814f 0xa542e585b303f9) (w 0x172e251852c8b8f 0x80a0eec1dd0319 0xe320d9c1b3035e 0x16ec10147e5857e))))) (q (q (q (q (w 0x1f660f487d88b77 0x1f9e28385010df5 0x16323f4c4bf0a85 0x142c3b2457b8af6) (w 0x90436a458d8a02 0x179211fc23f0dd6 0x5fc18b85a90c02 0x143428086f88bcb)) (q (w 0x1fb60a582148fd7 0x523f7c54d0f41 0x13dc0fd47f185c2 0x87c3e787d889ef) (w 0x16c432086328f9f 0x7a428c87ce8fe7 0x1fd627d844c8f9f 0xcd618783350621))) (q (q (w 0x523fbc6410b61 0x1c4a3a2c6cf0e8a 0x150a3fcc235048e 0x103e20787fb8982) (w 0x1ff62f886070b6d 0x20061c387ff83f2 0x200e30886270bdd 0x83a402c44d070e)) (q (w 0x13f41c448078292 0x181c2f8480983f6 0x203608586ea9017 0xab43f8480f8de2) (w 0x2046085871c8fe3 0x42c38f48138ebe 0x3fc07e8720902b 0x3fc0788694902f)))) (q (q (q (w 0x46408d817681e3 0x206e25c85429033 0x182c30bc6490c2d 0x207e2a8877a903b) (w 0x10f2410c5510e55 0x15643ce4823880e 0x209e27e8386904b 0x1c822d4c5a902fd)) (q (w 0x53410a48298aaa 0x33e06783e29057 0x20b626181df09d9 0x1aa2417c5550cd1) (w 0x139a418c11b042a 0x20ce253817b033a 0x20d625381e302f1 0x1c7a2d9c5b30c85))) (q (q (w 0x14043b882450ac6 0x116c16f86730a5a 0xecc3b34837874e 0xecc33848398eb6) (w 0x158c38e483b8cde 0xecc2b1871a907b 0x20e441d8245107a 0x20dc29685010a0a)) (q (w 0x1d9a2b1c3a708b6 0x14b41228501107a 0x167241bc671074e 0x7d40b085b10c82) (w 0x16c609181d108fe 0x158c1d4845b106d 0x10541c945638a0a 0x20e63178570906f)))))) (q (q (q (q (q (w 0x178a41dc0010b4e 0x20e618b80011072 0x20da41ec1e903e9 0x7a4101483f8a3a) (w 0x210e28f821b1083 0x15da422c1230899 0x181c2fd45778af2 0x211e09181608af3)) (q (w 0x9ec421484988fe 0xfcc04183849087 0x14042a686829097 0x48c242844c909b) (w 0x1c8c159871a909f 0xdcc292839290a3 0x1656292859490a7 0x6e60dc816d02a5))) (q (q (w 0xe0242ac6070bbd 0x17b432148578566 0x15cc2b880008bdb 0x15ce2c085ba8ae3) (w 0x14741c287bb106d 0x13f41c2458186e6 0xd4427245bb83f2 0x13ac19b84c8906f)) (q (w 0xacc38144c989ce 0x15fc2d148598e16 0x170e2bf85c28b47 0x5fa2bfc57f0b71) (w 0x169c0bf45b99076 0x20ee27d82028b4f 0xbe22f1c5e3062d 0x216e1ac82b308fa)))) (q (q (q (w 0x16720e8c1d11091 0x189c2ee48498f4a 0x15b42b5800090bb 0x1f9c09187888ad7) (w 0x189c2cf456d8a06 0x20fe1b9883e90bf 0x6e2430c55b0e5d 0x13c410041b98236)) (q (w 0x153437442018412 0x13c62a687668413 0x218e091848502c9 0x219637e814d0db1) (w 0x1e7a2c0c3f30b01 0x113c1ac84b909ca 0x19242ec860b05f2 0xacc242883f0bea))) (q (q (w 0x1d6c37487890ada 0x140428187670ee2 0x1606041858086b3 0xf2c174834906b1) (w 0x12415682cb0a5a 0x5342b1845d08b6 0x14b21acc84d0472 0x213411c85d987b6)) (q (w 0xd66282835908b6 0x177c421885b0e05 0x168431386070b7e 0x1cba0e8c1d10b3e) (w 0x212c421869101fa 0x192430385e90b82 0xdcc41f85f50bf6 0x158c16581370ee2))))) (q (q (q (q (w 0xd6438a87e7109a 0x177e28085050ece 0x60426481d10f3d 0x6e40a986e90e5e) (w 0x14b410c8247048a 0x4dc2ef82df0796 0x116c02482cb0236 0x1f9c426856308ba)) (q (w 0x140c3c4879b06b2 0x153428085050ece 0xd663e681f683a3 0x182a2b1c2af0719) (w 0x13ec22545df8c92 0xcdc27345fb83f2 0x152c38a433789d6 0x216e1fc87aa8f9b))) (q (q (w 0x1792433c3f90709 0x12aa434c0cb019a 0xf04186830f06d6 0x6040c2828c8957) (w 0x21ae211839c851b 0xe8a436c0b70745 0x1eec1c2486f808a 0x21441c348718f46)) (q (w 0x11c024821490e7 0x21de1a784d690eb 0x84c43a81bf02a9 0x21e605a83a3042a) (w 0x10406380ff0125 0x6fc0aa800b0006 0xe5a43dc2150426 0xb441d587ab0f76)))) (q (q (q (w 0x14fa3d5c3730a42 0x189c32185b509ee 0x112c30786110c6a 0x1c6c251872b0976) (w 0x20c13483f90f56 0x1a2227bc43f08d2 0x25c27b860f81fe 0x1bf443c871f10f6)) (q (w 0x1c74375821d0246 0x1414283872f0e46 0x8640ac85010a06 0x19a41ec87250d5a) (w 0x18d61ec852c89ef 0x19a41ec84f70a59 0x57422c44f78432 0x19042ed861905fa))) (q (q (w 0x10fc159884f0c1a 0x140c28386770cca 0x19c423c82d10a42 0xf0c1e787b90ce6) (w 0x10c429683a707b2 0x11520aec5270432 0x128c33f44cd899a 0x112c15984bb0cde)) (q (w 0x2022306c469089a 0x190e041826907f2 0x190c3d5c1050cb5 0x2026251866f0566) (w 0x202443dc54b0cfd 0x184431385ef0b6a 0x199421f81230c1a 0x141c34186770ce2))))))) (q (q (q (q (q (q (w 0x57428085030a0a 0x183606683de82bb 0xe242f6c5ed0a7d 0x1d5425187929013) (w 0x200e401844890fb 0x37c2ff86490b11 0xde61bc80cd0c1a 0x20c22c4c6270c35)) (q (w 0x186e43c860d816a 0x57627b810b02b9 0x14043f3821d0e29 0x19e03388689063) (w 0x57443cc10b0cf1 0xb2c233415d89ee 0x21fe2a5875689ef 0x190a440c54b0f25))) (q (q (w 0x852321c5ef0b6a 0x116e05a83a308b6 0x183a441c54b0f09 0x113c30886270c86) (w 0x1bac09182b30976 0x1c8c38d872f0e3a 0x125c28085050a0e 0xf642968469091a)) (q (w 0x22163138610891b 0x1caa443c4910a59 0x8641ec8887091a 0x21ea246c15d0216) (w 0x222628086830922 0xbf409b82cb08c9 0x189c2cf85dd02c6 0x196c326864300a6)))) (q (q (q (w 0x12141598105021a 0x222429683a70f72 0x1a0c33b86710246 0x10c428085030a0a) (w 0x86428386650a4e 0x13ec2db81fa82c7 0x18442f8884f0c0e 0xfe404186270702)) (q (w 0x167e09182b30c86 0x57424681630cd1 0x58e2a4868282bb 0x58a2eec7a70c61) (w 0xeec1d045f18a1a 0x18462a486808c0f 0x1a0a444c5510cfd 0x177c2fa488b8c22))) (q (q (w 0xb441598397089a 0x15243c845df887e 0x1e5c111870e8beb 0x223e0218464911b) (w 0x21a22bbc5770001 0x21a606f80e100be 0x1e6a180c0530601 0x153c39648918a92)) (q (w 0x70410848938216 0x225e44987b2912b 0x143444cc5490e5d 0x227621f84569137) (w 0x225c115810b1135 0x226e25f8820912f 0x116244bc507112d 0x1484168889f887e))))) (q (q (q (q (w 0x19340e9867e9143 0x17c644b85f083a7 0x17c444b85070d01 0x225e2a786828be3) (w 0x1832451c3ab0f45 0x8ac406460d83fe 0x632115c5f10452 0x219a406c26f04d6)) (q (w 0xdcc43848678106 0x2296284878690e3 0x1cb2453c2d10725 0x1be411288a98216) (w 0x1f9a115c22b0be2 0x17c437588ab8a9e 0x22b4112848c915b 0x167a115c22b0216))) (q (q (w 0x17342c9448d84d2 0x8a410e87128b27 0x22b608586fc8b3f 0x22be33282290d01) (w 0x1992458c3d50b95 0x19da459c5f10456 0x14042818683091a 0x196c458866f0756)) (q (w 0x574086810503a6 0x19a4282867106e6 0x8642f888af044a 0x213a45ac22b1166) (w 0xacc21f8643110a 0x22c4443866f0cf2 0x43408281d30cb6 0x140428186830cee)))) (q (q (q (w 0x19c445a86730786 0x19a40ae815f0a0a 0x8ac45788b3044a 0x1c520aec5f10432) (w 0x1e220afc69d0146 0x13620e9c75b0566 0xab4176422b896e 0xbae15682ea85db)) (q (w 0xb12174c2ad05d1 0xaac16442c58556 0xb1e15582c68593 0x54a26cc3c10f59) (w 0x46c0ab41538236 0x55608d815482af 0x131a26bc4b709ad 0x46409944c7896a))) (q (q (w 0x4d608c81348267 0x15b2098c1190261 0x12dc43b456d8a02 0x12f625784bc8be3) (w 0x51a0a2c1130289 0xa8c15e41478226 0xb6615282d8857b 0x134215dc2a30575)) (q (w 0x12cc22044d18962 0x1eb61d4883e8883 0x1f0241fc46f1141 0x77c41947c18a4e) (w 0x16c611285b09067 0x186a1bcc41d06f1 0x14842ef441d83fe 0x4ae088812a8bbf)))))) (q (q (q (q (q (w 0x22bac5750001 0x15f401040018ade 0x1b62c1806c8043 0x6da0bfc5a502fd) (w 0x171412641b78b56 0x15be2f08316849b 0xf7a18bc5e7062d 0x182422043df8bfe)) (q (w 0x15f631584fe8883 0x164227fc62d09fd 0x19241ef45838c92 0x936320824c87bf) (w 0x6da2bec6410af9 0x17342c741b78c4e 0x862e680208b1f 0x5fa036c5cd00d9))) (q (q (w 0x18f42b7417f8c7a 0x631f80008adf 0x174a2c8c62f0ba1 0x18042ba45a58c02) (w 0xc8619080148aeb 0x52155c2ab0029 0xc6c00a42ad855a 0xc9e19380148637)) (q (w 0x522d5c7390029 0x1d2400a45c58e32 0x17463a080148b9b 0x522e9c7310029) (w 0x1cf400a45e18e02 0x17fe33680148bcf 0x52300c7350029 0x4c19540158ca2)))) (q (q (q (w 0x1826357832a8027 0xcaa004c0090655 0x1b1c304400f801e 0x110608b84408657) (w 0x17122d5c6c10b55 0x1b4c2e645c58d5a 0x174636585d08b9b 0x17822e9c6b90ba5)) (q (w 0x1b142f345e18d52 0x17fe33085fe8bcf 0x52300c6bd0c01 0xea42c040158c9e) (w 0x177e23785de8b03 0xa522fdc1230bf5 0x161e13c85950b0e 0x7d2304c123089d))) (q (q (w 0x1a4230dc1230fea 0x1d42313c26104c6 0x186a315c4890906 0x1d1230dc7f70f4a) (w 0x1e5c004800f0026 0x2c405482aa8c5b 0x18f62e182048c5f 0x18fe141821f0b29)) (q (w 0x19061b584a70621 0x12bc0c883310bc9 0xc3a2f2c44b089a 0x2a4058862f055a) (w 0x145c1d687a28153 0x19261b1843c8c5f 0x1a4074806701d9 0x86c2c3406781da))))) (q (q (q (q (w 0xd642ca458784c2 0x9e613c821b03d2 0x20e21acc5cf0575 0x7da2cac37706ea) (w 0x193e3fb85eb104e 0x2272328c13702c1 0x4440b0466d827a 0xf9440d46a98226)) (q (w 0x1ae609e84588d5f 0x2400780130b89 0x133621f84cc8d83 0x1afa116c22d0425) (w 0x1b1608881170896 0x1cdc3a384bb0891 0xe7a363c2a30552 0x187c25e442b8856))) (q (q (w 0x16b22b7c4af0ade 0xe720eac1d502fe 0x64425e45ad85be 0x12ce259844a8d97) (w 0x1162380c1a90405 0x69c44e47198076 0xe438c47318356 0x1cd621f84488e33)) (q (w 0xcce1978333089d 0x1c6239bc2df08bd 0x227a39cc515087e 0x12bc259473d8a2a) (w 0x12ce01882aa895f 0x5923a0c151042d 0x3c2d5401b8036 0x1f722d5c0090026)))) (q (q (q (w 0x145444e4749877a 0x46608c84b28feb 0x12ce10b80490749 0xab2360c7290d81) (w 0x72c2d448278026 0x54423041c7838e 0x3c2e9415189aa 0x72e3b580130012)) (q (w 0x174e17080b90745 0x1cb241cc3750701 0x19b243bc5530ab6 0x21240b2489f8a46) (w 0x212621f813d089a 0x11623d8c54d0f61 0x10fc238866d068e 0x11621a3c13d0a46))) (q (q (w 0xb7c188466d8c32 0x18762e1861c9143 0x6322b9c5730b35 0x1e7a0edc1e103b6) (w 0x22ce2ab88af8a9a 0x209e16d82e1104d 0x174245ac5230d71 0x22de3c98013001e)) (q (w 0xcd619a82c9061d 0x119422f81c102a5 0xc44014830a9173 0x22ee2a6872e8623) (w 0xc3245ec2c90615 0x2e41cf48bf807e 0x50410148c185c2 0x115213bc52304ee)))))))) (q (q (q (q (q (q (q (w 0x8421a2c3450686 0xf442e548c38292 0x23162aa86e687a3 0x1b9c113810b0db1) (w 0x231e28686d50a02 0x1ba2464c5010dcd 0x1b6446388cb8a9e 0x13e440448c78216)) (q (w 0x13d429f44f389e6 0x221440586450712 0xe2227ac4490c26 0x2bc3ef46459016) (w 0x10444747df878a 0x223e2a986e69013 0x10610a8041018d 0x1b7a466c0b50741))) (q (q (w 0x822467c8c70aa6 0x233c37382098a02 0xe8a463c8c70dbe 0x82436f48cf816a) (w 0x234e1a682ea91a3 0x173e2b585cf0579 0x228a104c209111d 0x744230488f8f4e)) (q (w 0x70c44a41d188be 0x228e0228154912b 0x21c20cac1950add 0xdac27648d58a3a) (w 0x2366401838691af 0xe2a463c8c70cc5 0x10f246dc3b30566 0x80a46ec42506be)))) (q (q (q (w 0x18c246fc113022a 0x9ec10248e18f52 0x42c2a7871691c7 0x1d1a472c5010e8e) (w 0x239439985010a9a 0x239e2a6873291cb 0x1cca3fec7fd03ed 0x10f2474c5530216)) (q (w 0x1c5a475c36b0782 0x3e406b48ed8aaa 0x14bc31448ef81fe 0x20c0fb48f18bd2) (w 0x23a647488ec91e7 0x1ae615482a50d71 0x19aa45ec3111179 0x18f42fe48ed91d2))) (q (q (w 0x23d62bf86148c7b 0x23de47685010e85 0x23e61d0834d0745 0x239e47b88e70e8d) (w 0x1d1a47dc1e90c51 0x91429648fd8a9e 0x23dc47e48ff87b2 0x1bb447d860a91fb)) (q (w 0xa9c28385030d8e 0x186435c46c78552 0x12942be873b0db6 0x1bb439f81e9110e) (w 0x147c29785070d8e 0x1c5c12288ff08d2 0xaa415383d911fa 0x1d1c47687430dfe))))) (q (q (q (q (w 0x15f2153c8e711ee 0xa9c33546b983d2 0xe7402383a0854f 0x1141e383a28d8f) (w 0x140c40483348db7 0xc24b82e30a0a 0x88c2418528866b 0xeb429442238a32)) (q (w 0x1bfe21183e28ddb 0x1192266c46b0999 0x125c16f88b90db6 0x1c5e175839c8db7) (w 0x5da189c36b0625 0x2c4020473b829a 0x2c631985288083 0x1f420f9c1f30af9))) (q (q (w 0xf84216473f87b6 0x239447487428e8f 0xa401780c691cb 0x10e02188ce805f) (w 0x14b2216c31d0859 0x1e9405848e7892e 0xeac3b348e98452 0xb22476c75b0ee2)) (q (w 0x23de18583110676 0x7720dec1bd09ad 0x56c17e41d783ae 0x5120adc83f05a2) (w 0x51622a84590362 0x77603e80850aed 0x2400780130bfd 0xff437f44d78cfa)))) (q (q (q (w 0x1e4c00488b68dff 0xac0118172916f 0xae24787da8047 0x1e9c103803d072d) (w 0x29431d86310b86 0x210e42186aa814b 0x1b422efc3730bbd 0xb4422c48fb8a9e)) (q (w 0x23f608b81130a42 0x1fb222dc45b0839 0x152436647ed8172 0x1132481c5071203) (w 0x45c08889058566 0x24262a986cc920f 0x240e481850d0da1 0x14a2485c5550d99))) (q (q (w 0x154c35d490d8a26 0x244628286b4921f 0x45c08a83730af9 0x152c36449138a5e) (w 0x1ad42828900922b 0x11841a782e8922f 0x1b1425d86c89233 0x11a425084a50d7e)) (q (w 0x24762af86ba9237 0x1afc35888f110ad 0x454296850307b6 0xea41f88373022e) (w 0x23fc4214117922e 0x1a8c089854d0d76 0x207448343db9206 0x1ac435f86c3107e)))))) (q (q (q (q (q (w 0x44c251849d0922 0x42c355484388d2 0xf6c42186c90ac2 0x210c364891d122e) (w 0xf6e480891707b6 0x16f2478c21f0a51 0xf6e48b83db1226 0xf6c3538239022d)) (q (w 0x152436688ff0d76 0x1b0c30b88fc9203 0x12a424c860b0d62 0x245247ec4691236) (w 0x1b3448b89011086 0x16c435f49018a92 0x23f428186c90d3e 0x454089852d1086))) (q (q (w 0x44e48186a304c6 0x157c3648843022d 0x245c08983d90d76 0x1a9c2a486cd0472) (w 0x197c48086ab07b6 0x45e28486be8227 0x120c08b42638da2 0xf6e07e8686822f)) (q (w 0x7e414980830d56 0x168c2bf86a903ea 0x8a408b86ed0c76 0x45408986d10222) (w 0x45e32f89030d46 0x1b12149c0fd0d55 0x1aec28484091036 0x1a1c07e86ab0ad2)))) (q (q (q (w 0x7d40fc82570106 0x18ec319857f0f4a 0x1b4408881150dda 0x16c648186a30226) (w 0x3f435d884b0d0d 0x1a8c11386ab0216 0x212c1ed46c59206 0x1aea1edc9030d46)) (q (w 0xc4a1edc3db0216 0x1204358805707ae 0x11a41c382af04c6 0x20c07f868684c7) (w 0x15a436486bb04c6 0x16c41ed86ab0ace 0x44c08b869f0d8a 0xdcc48186a3075a))) (q (q (w 0x95c40d41178cbe 0x45e08b86cc84c7 0x20c34385550525 0x44408a81f90cbe) (w 0xa82149c9030d46 0x42c48743db84ae 0xa4c11386ab0cbe 0x17cc2bf89030d46)) (q (w 0xf6a08bc6cd022e 0x1aa40fa8275038a 0x170c2d1857f11be 0x1a8c10e8111022a) (w 0x140408b41119206 0x1ad208ac1130da2 0x44c36881150a16 0x45603b85628227))))) (q (q (q (q (w 0x44a08bc5350af9 0x121448341138a3a 0xf6e28088fa8527 0x158e29683cb0cbd) (w 0x44c35b84a50486 0x1ada2b4c3db0d56 0x197a2b1c1130ac6 0x1aac2b185b1848a)) (q (w 0x16c4355456387b6 0x148c08845b187b6 0x197c1e5841c8223 0x18542d881110d4e) (w 0x1afc35886c30526 0x11a424e84a30922 0x1aac08986b70ac6 0x24442b4869f07b6))) (q (q (w 0x44628086d1122a 0x44448441139216 0xa4e05587dc8223 0x139c276834b0455) (w 0x44e08986aa8697 0x13b2088c1110d75 0x1f721edc4c106d2 0x42c08945638792)) (q (w 0x19aa088c65f0222 0xaa4220411391ca 0xa4e1e482928553 0x1fd2220c46d0e79) (w 0x11b439c456988da 0x197e28b86ec8b63 0x177a335c3c111b9 0x145c43845df8756)))) (q (q (q (w 0x29629280a48d0f 0x16a34fc4711091 0x25202cc0590006 0x227a02dc091000a) (w 0x146c266409188e2 0x13361d68686812b 0xc5a343c06f0745 0x21121f3c3e707de)) (q (w 0x11b447483ef887e 0x7cc1c345158a2a 0x193e32786328d47 0x92403587190b71) (w 0x5840fc81f50352 0x168c2bf8841040e 0x4f429181e90b86 0x63c0fa42498222))) (q (q (w 0x168c2bf824902c2 0x5820c7c13d03d2 0x11c439881b50ae6 0x6d6048813d0a46) (w 0x7438c806b0ae9 0x1ea40fc844d040e 0x16742cd87f70f4a 0x10fc0ff82a703d2)) (q (w 0x4f423881230a46 0x5c0fc401d8222 0xa9c0f4857f031e 0xddc27f406b83fe) (w 0x1b2c2ba82bb0a62 0x64179833109ba 0x1854226844b0bca 0x5940b0803700d6))))))) (q (q (q (q (q (q (w 0x5fc2d2861f003a 0xd1c0ff82a70b52 0x148c09e847108b2 0x48c0f481b5087e) (w 0x5fe08880910962 0x63e29c837b09fd 0x14cc15d859509fd 0xcc42f1856f0b22)) (q (w 0xdd41ac42078222 0x14e40c784ff0ad6 0x13740c8817f040e 0x113422582f30662) (w 0x7fc153806b0c2a 0x58404884b1068e 0x11c422c8165006e 0x44421f8523027a))) (q (q (w 0x63e09481f88123 0x1a22103c1110b9d 0x56c22642498812 0x17bc30b885d110a) (w 0xeac1b988570bd2 0xcec2a142bb887e 0xe1c0ee83e6868f 0x11321acc11110ae)) (q (w 0x115a1bdc1f911ea 0x6a60d581a91076 0xf9e28b85210f1d 0x115621f82d108a9) (w 0x16aa22bc5530ee5 0xf3421e44598f06 0x238410244b186d6 0x2c001809289bb)))) (q (q (q (w 0x148416883968127 0x18bc2ee865e89ff 0x14ce2a4877c8a63 0x20aa29cc5490efd) (w 0x4c00a4573846a 0x5632a800f0012 0x21aa2c8c7a50bf5 0x28c100459585be)) (q (w 0x175c16c42018506 0x1696088886885b3 0x22b5c1110ad5 0x4442bb40018222) (w 0x15c608885708aef 0x16a22bac1110ae9 0x44403345a98222 0x169e08885a680cf))) (q (q (w 0x7520e3c111038d 0x4440ee41d58222 0x7761a884ec8223 0x11822d5c5750b51) (w 0x12f2247c14d091e 0x10fc1f7844b0662 0x140c3c443318246 0x15642ad877a8b73)) (q (w 0x2400786008b9f 0xc5a2ebc7790026 0xb3417c45dd8aee 0x1114279435386a6) (w 0x17a42bf862903f6 0x13b21c4c3890be6 0x19d4279c36b097e 0x15442a986830cfe))))) (q (q (q (q (w 0xce41a345e58a92 0xd1e09181f88673 0x5d230fc51911e1 0xe4a353c179004e) (w 0x144c20f82cd0762 0x29e00080a68d53 0x61e0c0818704e5 0x23ca355c1a100c5)) (q (w 0xac42ee46b184c2 0x2341e9838c8d6b 0x9418646b78582 0x1e6a012c2c1071a) (w 0x17ac2dd46bb8a96 0x243431d86330afe 0x78c37145bb8246 0xdac27246bf8f26))) (q (q (w 0x1afa361c4b5096e 0x1e4a244c489090e 0x5a235fc1e30aa2 0x12422f46c58246) (w 0x852364c4b708c2 0x57437146cb816a 0xfe425d84f48d9b 0x14043cd44f584d2)) (q (w 0x1bb628488908da3 0x1aea38cc13d1081 0x84438746bb8a02 0x1e5a398c137027a) (w 0x1bb63c185030dda 0x135a39cc10b0cf9 0xca42a987790216 0x16a239ec31f064a)))) (q (q (q (w 0x740da819704ba 0x1e9430b81f50896 0x5842ce859b0fee 0x4f40f4879b0246) (w 0x8f438785010dea 0x12b40e282190466 0x1b8c3768471087e 0x9fc0cb817e803b)) (q (w 0x146c0f4871903ea 0x166c30b87a90fee 0x48c2ce87a50896 0x84a0bfc471087e) (w 0x1c3c0dac2111146 0x114414c818902fe 0x1b8c39e8797003a 0x1cc40b0423d8dda))) (q (q (w 0xa640e28123047a 0x7437186ed08e2 0x141c37a873d0f2e 0x55211ec73d0f2e) (w 0x2d410783a30092 0x87433e870f0796 0x1bd2107c6e30312 0x7411e820f0a0e)) (q (w 0xc7c0e5873d0f2e 0x114414c8329064a 0x83e2a6879a803b 0x8b611688a30421) (w 0x170c10080f70d2d 0x4f4111863b0cfa 0xeb428887608447 0x1e5c00e86ed0446)))))) (q (q (q (q (q (w 0x1b8c3878507111a 0x114414c8189045a 0xa640c481b4803b 0x5fc0b041b588a2) (w 0x6d4387813d043a 0x71400e86f50246 0x7637186ed08e2 0x6d6387823109ad)) (q (w 0xca4192831f02fe 0x4f40da42238432 0x714091822302c2 0x11c41948325063e) (w 0x1bb400e82190dc6 0x1bd411d84d6836b 0xc9418f801d036a 0x6d635f801d8652))) (q (q (w 0x1e6c0da85010f2d 0x740f187930a96 0x14b411981b8803b 0xcd424b8461036b) (w 0x88e00e878b096e 0x1244116c6bb0f25 0x12b600e878b047b 0x6d22cdc4911101)) (q (w 0x74417487790786 0x12b4230845f0d92 0x743c58325096e 0x1de41ea8222836b) (w 0x12dc0da849703a2 0x118a0dac01d0f16 0xb62111c1370596 0x154c3cb42d98aee)))) (q (q (q (w 0xc9419484d688c7 0x7442eb44ad863e 0x78c36641d191fe 0x15442a987930ef2) (w 0x1b0c3bc459d8a52 0x1d542a885530f26 0x145c2ce84690912 0x74611e81d08d2f)) (q (w 0x12dc34b823d8f2e 0x1e2c1948325063e 0x1d5234bc4ad003a 0x167423484890e6e) (w 0xca434b81cb0a26 0x743c5831f064a 0xc7c25b823d096e 0x743c58329064a))) (q (q (w 0x12dc0e841cb895a 0x7461948325063e 0x1b1211ec50d0f35 0x122c3aa845900a6) (w 0xc9418f84690926 0x88c17f44598652 0x1d54244805302ce 0x116427286c306a2)) (q (w 0x1b8c0ae823d0dea 0x1de40f281e3002a 0x15242a885530f26 0x12dc0e281d10f2e) (w 0x12d41948325063e 0x168c256801d0f16 0x72c31c88550c76 0x72e0ae88c6802b))))) (q (q (q (q (w 0xebc0e8c5050f2d 0x1dac0f2c7390ef2 0x1de424b88fe8447 0x1d841d683a90f2e) (w 0x743c584ad0446 0x5419282e90ed6 0x14141dc87968447 0x1d54256810b0ef2)) (q (w 0x743c5822305be 0x221c116423d802a 0x1d841db8797048a 0x1d5400a83a7047a) (w 0x1e2c256822305be 0xeac00a4223803a 0xb8c3aa82e70ed6 0x8f600e878b0446))) (q (q (w 0x1d8400a83b103a1 0xb8c3b58755047a 0x743c5822305ce 0x2d4022815283a3) (w 0x119c22f83a302de 0x12dc1d381e50ed6 0x743c584ad0312 0x1de200ec01503a2)) (q (w 0x6d43cb83b50216 0x12b400e8761002a 0x762aa8728802b 0x2240634045802a) (w 0x743cb41898156 0x1e5c2a786d0803b 0x5600a8729008a 0xfba022c6c70e2d)))) (q (q (q (w 0x12443741b58566 0x79623c82ba83a3 0x12dc00a84e70459 0x4740ba4223896a) (w 0x1404107423d8896 0x1e6c2cd8222841f 0x233c3b542bb8a02 0xb2c168870f0cfa)) (q (w 0x14c42a82fb0d3e 0xfbc09186550c26 0xacc371835106de 0x1e4c43e84a509d2) (w 0x11a400a84b5096e 0xaec3c5854b0446 0x1d84283852b0dea 0x88c10787790a0a))) (q (q (w 0x8b200ac5010f36 0x88c00a8783093a 0x72c2a68778802b 0x1b441118015094a) (w 0x7d200ac6bb0f26 0x5423140538246 0x88e0f581f4841f 0x49609282b90899)) (q (w 0x8b62d3813b0ae1 0xe3215dc82b05d5 0x5400e40298052 0x5610787790e72) (w 0x59200ec08d018d 0x1ae091843f00d6 0xe92107c2b30fa5 0x2142b842bb8576))))))))) (q (q (q (q (q (q (q (q (w 0xbee15b838085c7 0x5940b481a7028d 0xf601e8164828f 0x1c420d3c89b0a85) (w 0x143439742ff8aa2 0x641798206863f 0x59e0d8816685e7 0x6c6091826103f9)) (q (w 0x1baa192c5550dd5 0x15242aa831f863e 0x124c1b5830a8653 0x19942868682875f) (w 0x42c286877e8763 0x152414883b1101e 0x1fa444443b18652 0x81c00f8164876b))) (q (q (w 0x116617982d1027a 0x118e15a82cd0bb9 0xec2125c24b0c51 0x1fa43bd43b18aa6) (w 0x46c0c644678aa2 0x84c10a82870512 0xfdc2ee4489802a 0x6a040c08107d6)) (q (w 0x3f4348401b802e 0x12d60f883b0895b 0x14d42a3855109a1 0x155444c4315862a) (w 0x58c0858538896f 0x14ae284887289a3 0x6440b4459b86e6 0x48c2fd83310096)))) (q (q (q (w 0xebc15e830d0e4a 0x166c17783d706d6 0x168c2aa85510e56 0xb2c3d2863b0afe) (w 0xe1c19782af0a76 0x175431985eb070a 0xe4c01d85770c46 0xeb432f86310f4e)) (q (w 0x44c29883730a2e 0x15540d387228097 0x7e40fb812304ae 0x18ec2bf804b03da) (w 0xdcc1d6838507ca 0x12e32f86330bd6 0x118c0be827f0629 0x189410384590256))) (q (q (w 0x1f642bb8123023e 0x168c2e181e9013a 0xec323863b0afe 0x145c31887a70726) (w 0xe141c3832f0a62 0x18cc2f58373075a 0x12c414412b8cbe 0x1c8c12b81a68097)) (q (w 0x48415c855503fa 0xe141c383e50096 0x18cc2f5863b0afe 0x12e32f8373075a) (w 0x20c0b4c8170d11 0x20bc194804b0aaa 0x5f640786648097 0x17ec0fe81970979))))) (q (q (q (q (w 0xfac32d41918246 0xaf43f4846304e2 0x154433f81910cee 0x44c2bb85d50c46) (w 0xec3d2863b0afe 0x145c31887a70726 0xf9433d853b0a62 0xeb41c28387065e)) (q (w 0x197c31985eb06e6 0x69e2848676832f 0x9fe0f681f90246 0x7f433b82570769) (w 0x9fc0cb81210572 0xf941c3863b0afe 0x17ac1b983ad070a 0x4aa0cbc65f0c66))) (q (q (w 0x1eaa095c7d90242 0x59a0cbc1970106 0x169c14285470356 0xf7408f862903d6) (w 0xb4423181470552 0x15440c8820705e6 0x1e9431d857f0b46 0xe141c3832f0c8e)) (q (w 0x188c2b886330bd6 0xec00085970aee 0x197c31887a70726 0x14c41b98517075a) (w 0xe4c01d8113014e 0xeb432f86310f4e 0x629883730a2e 0xec4025810b032d)))) (q (q (q (w 0x7e40f68000814f 0x18ec2bf81230572 0x18cc2f58373070e 0x119a0a3c3ad0cbe) (w 0x7b40fb816784ae 0x18ec2bf81210002 0xdcc1d6838507ca 0x1dcc32f86330bd6)) (q (w 0x629d8777028e 0x1dcc000816703f9 0x14ec31d857f028e 0xeb41c283e50eee) (w 0x197c31985eb06e6 0x18ec2bf81130256 0x1a2a000c7770cbe 0x19d40008083102e))) (q (q (w 0x12c14883b1014e 0x426884b68003 0x57411486f08003 0x62a984b50002) (w 0x12e0e681c90b4d 0x29e1fa83e90bc5 0x88a090c2490e41 0x1f841d7412b84ba)) (q (w 0x19a4395871b0e4a 0x6bc07541478e42 0xb4c23140eb835a 0x3e434241678562) (w 0xde01b803c832f 0xe5c01c803502c9 0x14243b94035806e 0xc5c19982fa806f)))))) (q (q (q (q (q (w 0x1dcc0858722807b 0x10843da85090cee 0x15c431041ab882a 0xccc15c81ed0322) (w 0x48c1c2838703f2 0x106c20f803c8323 0x12bc01a81910222 0x145c2aa81ab0246)) (q (w 0x408983ad06e6 0x17ac31d857f0b46 0x18c43d386330f4a 0xf62a882290cbe) (w 0xf20b4c1690cd1 0x13c17e403d8a92 0x1ec040419185a6 0x63600a818c8103))) (q (q (w 0x20320d5c0150991 0x5400441ad802a 0x3e00a800e8013 0x76a009c0150025) (w 0x5441341af802a 0x5600a81d68393 0x19720e6c1ef0495 0x75e3df867501f6)) (q (w 0x76e07e810b0d15 0x105421081d7063d 0x62a4803d0002 0x201ec081070d) (w 0x4c2e640018aaa 0x4c00785e68103 0x433141eb8012 0x1b6064806c83df)))) (q (q (q (w 0x2960f4821f0149 0xc4a064c7bb09fd 0x76a111c057094e 0x92e40782498106) (w 0x20212ec43f0895 0x1902040c009001e 0x88a13fc3d700ae 0x10fc226422387ae)) (q (w 0x196c0418664850b 0x3c40cb868a8563 0x65e25388d681e3 0x183a15ec4bb089d) (w 0x10fc0a242f38216 0xdac25384ea828b 0xb340b3803c85f7 0xf61f583ad06e6))) (q (q (w 0x7d2036c1ed00d9 0x1c920b3c25f024e 0xa1c0c641ed9056 0x19dc15c85dc84bf) (w 0xbf608282b0859b 0x97a189c4210f7d 0x154c390425f8512 0xc5e2a9880e862b)) (q (w 0x1ad218fc5530de1 0x16c40a24329856a 0x45a0a2c6770cf2 0x1efc34941178552) (w 0x15bc13281fa8553 0x15fc402844f09f6 0xe1c2f788850be6 0xcce07d87248663))))) (q (q (q (q (w 0x108420a85550f91 0x19d407a865c872f 0x19a21dac1f10562 0x108420a855503ae) (w 0x20ac1994397872e 0x20c078433385a2 0xfa607d866887bb 0x19d2154c5550551)) (q (w 0x2142d5441b87d2 0x20c179441f80fa 0x1c92226c5550762 0xb4408585550ae6) (w 0x9fc3954459812e 0x1164231c10b0e36 0xb2c3d3862f08b3 0x11341c387c70bd2))) (q (q (w 0xeb41b985550aa2 0x119c22b444d872e 0x52408e81ad0662 0x15c253883502f6) (w 0x1dd416882d50e9e 0x1e9c31780971056 0x1f1c1fb83eb0bd2 0x78c12581db070e)) (q (w 0x1c843bd86bd0efe 0x11342aa85510aa6 0x7c41d68373046a 0xf942a483970762) (w 0x1554456444d8226 0x154c3844467889a 0x11362268467095f 0x119e15881050cd1)))) (q (q (q (w 0x4a419844b583e2 0x129c2b885e50cee 0xfdc1f5866f0bc6 0x196c04d82d105aa) (w 0x4140f1865d0cf2 0x19a433f83e91056 0x197c04b803b0432 0xa943d386330c5e)) (q (w 0xe1c3e385e90bd6 0xdcc2aa8551096a 0x15241cb83b1075a 0x154c33a8667089a) (w 0x2b41994129889a 0xbcc01e806d0552 0xdfc151837305a6 0x1b62aa82350862))) (q (q (w 0x118a056c55505e5 0x17f42fb85eb00da 0x15541d685170f46 0xb2c22c82cb0aa2) (w 0x12da036c5510aaa 0xbbc08585550a56 0x1c6c111872a854b 0x17ac152810b0553)) (q (w 0x154403683930bee 0xeb428b83730aaa 0xdfc15783970762 0xb54166406d8252) (w 0x235c33c809b097e 0x78c41584a70cba 0x1a0c33f866f0836 0xec04b84310546))))))) (q (q (q (q (q (q (w 0x69c34142a5845e 0x19e2169c2b3059b 0xcc609b814d0ad2 0xcc4353813502e9) (w 0xbec221882d0996 0x16240f184a706d6 0x19fc3378669059a 0x1e8c10c85f90d06)) (q (w 0x7c41d685170a62 0x162441581448667 0x15d41c985990bf2 0xae404d80a1054a) (w 0xb3432e83eb0886 0x145c1b9841b0f56 0xcbc1518001075a 0x19a411780970862))) (q (q (w 0x154416983b10666 0x1524094806d0aaa 0x6740c6406d872e 0x6b41508543050e) (w 0x129c41a817b0292 0x115c159874f00ae 0x1c843bd81e30a12 0x15442a986bd0efe)) (q (w 0xf942a482350aaa 0x19d2050c06d0252 0x1b405081458aa6 0xbbc284885880db) (w 0x152403687150252 0xabc11182fe8143 0x1b405087030252 0x1b4333806d095e)))) (q (q (q (w 0x8d408581ec80db 0x28416884628143 0x25c16582270aa2 0x18cc31783930cbe) (w 0xdcc2f485eb0f4e 0xe5c1d883ad0a2e 0xe1404180ac8143 0xeb41d8806d0142)) (q (w 0xd8411540a186e6 0x6344168833015b 0x5240d682a1050e 0x1d3c02b84a702f2) (w 0xe4c415877505a2 0x13342f480970f4e 0x1dfc0f1824b070a 0x154c390877b0d7a))) (q (q (w 0x8d405085550aa2 0x7c41d6851706e6 0x1b42a483970762 0xcc421f823c8143) (w 0x235c26586770972 0x19bc25382fb0bca 0xe4c415867905a2 0x25c3d38617110a)) (q (w 0xe1426685e90bde 0x19fc33a81e3096a 0x15442a986690fae 0xe5c00080a10aaa) (w 0x145c1d683b100da 0x42c384406d86e6 0x15542a986fd0143 0x1b7a036c06d0cce))))) (q (q (q (q (w 0x154c36c81298216 0x403681ef0aaa 0xca42bb81168003 0x19d2036c2b50566) (w 0x81a08bc0f108ce 0x7e4197801f088e 0x20c08b41ed870e 0xe1c07883b4822f)) (q (w 0x1aa4168803d00da 0xdcc05281e90a2e 0x18cc2f581ff054e 0x154c31d85c30c7e) (w 0x187c31887a710a6 0xe5c298809d075a 0xf600083b1043e 0x51a036c1f1022d))) (q (q (w 0x169c420814103ae 0x15f40e685710a8a 0x7b4157801f0326 0x1b41c381f903ee) (w 0x7fc15381e906e6 0x145c01e82cb0bd6 0x15fc3198373014a 0x155431d85c30c7e)) (q (w 0x1e9c42985530aa2 0x2741d6861f0c62 0xec410f83970a62 0x1b41c2401f8002) (w 0x18fc2aa8553003e 0x18ec31985c30bd6 0xdcc1d880010c3e 0x42c33d4001875a)))) (q (q (q (w 0x17b200fc5530eee 0xf643383f904d2 0x42aa801f0e4d 0x126448c84648003) (w 0x1b61ea87d0803f 0x17c204ec54f0f41 0x7640bd40a58386 0x3e434040f1894e)) (q (w 0xdcc0648856822f 0xd3418e842e8193 0x9fc1b5843d0592 0x101c16441478446) (w 0x14b20a3c223028e 0x14bc3414193894a 0x19fc04a86190afa 0x20da04ac43f0a3a))) (q (q (w 0xb4422a82f90996 0x7c0018134839b 0x7b60bb81790332 0x224a0f7c8030701) (w 0x1a043be87b30002 0xf640c942078002 0x81e2838206844f 0x81c28380010f61)) (q (w 0x73425c81ee840f 0x17a430b82b3087e 0xdcc42b85ef10ba 0x7be0858680839b) (w 0x1e3211ec3e10821 0x1d6a125c7910a96 0x152c3bd42a590fe 0x1992164c77f056b)))))) (q (q (q (q (q (w 0x437c84a511fe 0x152c37886eb0dee 0x81c37d854d0a9e 0x410386f90a02) (w 0x17dc2f586a2840f 0xeac1b984ff0bbe 0x6f2166c43f0566 0x7a0dec17905ba)) (q (w 0x3fc347401f829a 0x1d4a16ec08305a7 0xab2197c4990952 0x404e433190ea) (w 0x32429e84488667 0x1e9421f82b3059a 0xb361b984ff0bee 0xcce00083330e59))) (q (q (w 0xe4c168882b0f1d 0xec600081ee872f 0x195c425835b0fa9 0xed607e81070d1e) (w 0x41d8854d0ef9 0xfde085877c8763 0xec4199441b8d02 0x13b2199c0010f42)) (q (w 0x153c33443b186ce 0x89e1238226885f 0x1a0a223c333085e 0x1ac2226c333044e) (w 0x111c22644558fee 0x153c2a5872a888f 0x116624c852c889b 0x2362231c4470899)))) (q (q (q (w 0x20240f643dd87ba 0x126411b814d003e 0x15643cf41ed8a06 0x111e22384630e5e) (w 0x118e2a7854d0e41 0x91c39f4467888e 0x12be2ad877e8953 0x111e233872f088e)) (q (w 0x732233c8790ee9 0x13d433f84b5894a 0x414158865b07f2 0xacc21f81f10216) (w 0x13d425a877a8993 0x19d40ed808307f2 0x12d621f82b30992 0x1f4429684a510fd))) (q (q (w 0x119a264c2430f72 0x132417784b503da 0x12d60f88001071e 0x7b429682ef0f71) (w 0x12d429084670932 0x90c0f88001071e 0x19e4113824a88cf 0x9a41c4424b8eea)) (q (w 0xac432d838987f2 0xdcc297810503e2 0x23fc33381e90566 0xa4440b44b58932) (w 0x13241c4868a8993 0xdcc29783898492 0x19d438481e90566 0x199a25ac467096a))))) (q (q (q (q (w 0x12d4292870911fe 0x92e233824b0932 0x92c3dc832f0a59 0x252125c2430002) (w 0x196a04ac2d106e6 0x734079832f87f2 0x28c32e8095094a 0x119c085866703d2)) (q (w 0x2561258521059a 0xe22079c2b307b9 0x1dec25281cd0a7a 0x7a405180f30976) (w 0xb3404a86750e12 0x148423383730566 0xa9204ac24b087e 0x3ce3e8852d094a))) (q (q (w 0x1ee419984470486 0x111c1038001012a 0x5e204ac54d0666 0x7360a687db060e) (w 0x140c3b982270ced 0x92e04a83330a9a 0x19da152c4a11105 0xb22166c77311fe)) (q (w 0x92c152887b11fe 0x15341998447012a 0xb442c084ac812b 0x7c41c781ed0f22) (w 0x57a0f6c4a90eb6 0x20c1f9887101ee 0x105428e80fd0d22 0x1a0c085877f03da)))) (q (q (q (w 0x2541998447040e 0x57e2ab879e812b 0x7b616b82d50bb9 0x564000854f0f5d) (w 0xeac1d3833301e6 0x12a434140f3812a 0xccc04a80f311da 0x16f204ac38f06fa)) (q (w 0xabc3e240f388aa 0x18f43d1424b8596 0x3e4210869a854b 0x1a0416e820685af) (w 0x18b216ec0010efa 0x1a02183c3fd080e 0x1054000877d05ae 0x7a410d88e285af))) (q (q (w 0xe2611188248667 0xe1c15782b30eb2 0x14743d185f70bd6 0x1cea1eec00106e6) (w 0xb741ee44478936 0x43be82d70d02 0x43be86811152 0x17a43d3839687bb)) (q (w 0x14741b982b3070e 0xb2c13f8824872f 0xe1c2f487a70726 0x1156000851d06e6) (w 0x1d6422a82af0711 0x404b8235072e 0x45e08b877c8713 0xe2438980a30d36)))))))) (q (q (q (q (q (q (q (w 0x43be82d70d02 0x1df445482dd07ba 0x1e7216ec0010d02 0x3f434743898aae) (w 0x17dc2f5884b07bb 0x11561b9851d0f46 0x1a04103855b0e5a 0x119e16e82d70002)) (q (w 0x1474265889d0f1d 0x129c2758137029a 0xd743ce81e3106a 0x1d64219805706a2) (w 0x17ac1da86170c0a 0x212c1f986570bd2 0x1c4c07e868f020e 0x1a6a1aec00106e6))) (q (q (w 0x1ebc1ae80a301ee 0xb74233855b0e5a 0x1a04103815905ae 0x404a88a50002) (w 0x1a6c051845485af 0x130c12f82a085bb 0x20aa1aec22f03c6 0x140404a4467846e)) (q (w 0x185c048409585ae 0xdec2d782b90943 0x48c21f817f03f2 0x20020fcc21d03d2) (w 0x1822256c1230566 0xf941bf85430972 0xc061ad830086ff 0x12d6248849d0f01)))) (q (q (q (w 0x7b429a80cd07bd 0x168c25043df8136 0x48c22586150c16 0x212a225c1e9087e) (w 0x2012250c0830ffe 0xacc25684c989f6 0xa8c19444ad8246 0x108414182a48547)) (q (w 0x1e9425c85fa854b 0x17f42fb85430afe 0xdcc46a839507ca 0x15fc0fe43298a3a) (w 0xca43d182570bfa 0x17ea194c1230a3a 0x1c0a266c1fd04c6 0xf72268c70907aa))) (q (q (w 0x7a410c83730942 0x8c4389823b0df2 0xa9211dc12307ee 0x14401042a58146) (w 0x195c16c82b900ba 0x26c21981070686 0x17ac438803b0c0a 0x212c1f985810be6)) (q (w 0x3f434d868f0106 0x1054091837301ee 0x1a0408980218a3a 0x140400082d70dce) (w 0xed201dc0010fd6 0xdcc07e868f07e6 0xfcc3474051882a 0xd0e000805085b3))))) (q (q (q (q (w 0xec1a1850d0df1 0xee28080010d02 0x1494152c1e90549 0x1a0401d83f68687) (w 0x445285010002 0x8ec3c3403b8a02 0x1ebc28086810a12 0x1a0407b82dc8477)) (q (w 0x5e216ec4150a02 0x1b9c0f18057029a 0x44c16e87130042 0x1e3c340803b08d2) (w 0x229411d85010eb2 0xfdc28083890a02 0x7ba010c5010d02 0x11f4452423b8a02))) (q (q (w 0x8ec3be42dd8f3a 0x84280868100a2 0x120c0d340218fd6 0x87c15240518cc6) (w 0x6b41ae8667054b 0x75c46b82fb09aa 0x145c0f185530cea 0x145c15243b58cc2)) (q (w 0x11a41da8888854b 0x8433c866f00a2 0x42c3b940518076 0xed42418128876b) (w 0x8402885530a12 0xa9438441298076 0x30441543dd83ae 0xf721fbc14d02f2)))) (q (q (q (w 0x78c08583f70aa6 0x4bc05443dd8482 0x1dcc415873b018a 0x1dec152847b0e12) (w 0x15c40c810b03ae 0x1d3a054c24108d2 0x154c05480c58216 0x84028812907ba)) (q (w 0x5e2054c03b08d2 0x1dd2094c819002a 0x84054810b0aa6 0x15c40c405180a2) (w 0xc5c33240a98d66 0x14602880210a1a 0x142433b810b08ad 0xec0288481025f))) (q (q (w 0xf7c34d40218042 0x235415c82b701ee 0x16041f988050bd2 0x3f434780831096) (w 0xdcc091841b082a 0xb5c37386810226 0x1e1c3f5843f0f2a 0x494048403b8a12)) (q (w 0x16fc3d2885f0b12 0x7a4091843f0b7a 0x49623888a480a3 0x1c4c219835d03b9) (w 0x11542f580a30c0a 0x1a6c20b83731096 0x1a3c1f986cf01ee 0x106c3f581e301fa)))))) (q (q (q (q (q (w 0x11ac45241dd8d02 0x49437381dd0f3a 0x1404010803b08d2 0x4236812e8077) (w 0x169201dc0210076 0x10cc32b869b06ae 0x163c302810701ee 0x16042f985eb05aa)) (q (w 0x106c20a83f31096 0x20c340811306e6 0x95c01081a50f2a 0x9c434786cf035a) (w 0x140401d826d0df2 0x19dc00a85e4824b 0x11a4330866f0cc6 0x704273412f8002))) (q (q (w 0x13cc36f41dd8252 0x1dca16ac6dd0dc2 0x70417d84e7097e 0xb5406280570252) (w 0x423481af0aa6 0x524152870c8383 0x15c07b81290d32 0x6b40e087570dca)) (q (w 0x706000846904d6 0x4bc0e080a90d41 0xec13584510536 0x11b4239847708d2) (w 0x2a601081250002 0x38607080610b49 0x15c0d6801503b9 0x1b5411f86f70de6)))) (q (q (q (w 0x2a437786650d4a 0xec136826b0a76 0x11b4239847708d2 0xee01081250002) (w 0xec09284750001 0x1abc2fd40218042 0x1fdc2f587a5070a 0x84414381288077)) (q (w 0x142409187868153 0x4a624284ac824b 0x120c097c5090e45 0x154c07c87208383) (w 0x1bac15286930cd2 0x77601085010e5a 0x4d401882a90629 0x53439d817903be))) (q (q (w 0x11a4221846d0e4a 0x1cac38d80570002 0x1bf433486d9025e 0x40e081dd0fae) (w 0x77e01085010e5a 0x53401581bd091d 0x11ec23987230e4a 0x1bf43eb81df09b6)) (q (w 0x11a4334805703ba 0x1cb400081c10db2 0xae010871b0a02 0x40158481025d) (w 0x143401085010e5a 0x195a010c55b0003 0xae2e381cf0212 0x4be28080ff0d01))))) (q (q (q (q (w 0xabc1c982cb075d 0x202c34d83870842 0x16dc3dc81170f4e 0x20c13081fd0b5e) (w 0x843be812f0d1e 0x48c000822506e6 0x14043ac851d0fd6 0x1c62097c5010f0e)) (q (w 0x11c412e405180a2 0xfac29a8378837b 0xca41c9809b03da 0x1a6c347842104c2) (w 0xadc340811701fe 0xec40285f70572 0x8943a1879506e6 0x10fc23881230002))) (q (q (w 0xb4c340403b8efa 0x1df401d809b8106 0x73c2e3403b8042 0x1a6c084827d0cae) (w 0x41128681022e 0x843be82570246 0x4bc3c783e70076 0x26c28086f90f0e)) (q (w 0x140437c80210efa 0xd6201dc8c90a12 0x215440583530322 0x4be159848506e6) (w 0xd5409b84f705f1 0x188c0e384bd108e 0x134c01a81110aea 0x17bc31687a710ba)))) (q (q (q (w 0x150c42b84010bd2 0x136c29d840f06fe 0x20c347807d010a 0x13bc2d083730252) (w 0x113c25c81b50f1e 0x96412b8167090a 0x184c42784fb03ea 0x4bc2db82250566)) (q (w 0x409187950e86 0xd407f877c806b 0x4a404186810d1e 0xd6000822506e6) (w 0x44628080210ef9 0x1be437380351149 0x7e201ac03b0a02 0x1484453403b88e2))) (q (q (w 0x4be12782728253 0x7d20b3c1e90d61 0xd4412411f823e 0x1aaa01ac5010002) (w 0xf042ca4191867e 0x71e1df88cc8383 0x6220eec47107dd 0x147c1994189877e)) (q (w 0x6d624281b483bf 0x3220f6c5230e31 0x8740bf40c98756 0x73624d81cc82ff) (w 0x112a0d4c1410351 0x11bc0ad41f588e2 0x246091809082b7 0x7b20a3c3d7028d))))))) (q (q (q (q (q (q (w 0xacc0f241ed843a 0x6a629181a883cb 0xe1a048c21d0121 0x91c31a41f98566) (w 0x185c42f8090847f 0x976280868084b3 0x9ae12e80f90221 0xdcc13f824b0445)) (q (w 0x17a404b888e8497 0x14741b981f9072e 0x1d64125882484db 0x1c4c3fc811104da) (w 0x108428e803504ba 0x4280826b0d36 0x44610d8342806b 0x1a6c08880351149))) (q (q (w 0x140437c800104d6 0x48c01540358a1a 0x984284827d0f0e 0x3fc08b868f0d36) (w 0x1df40e586e70d02 0x140401a83a90df2 0x1df434088a90a1a 0xae28080350752)) (q (w 0x23bc21e854104a9 0x8340c68323069a 0x111c0bb80f105da 0xc40028003005e) (w 0xdac1118147105a 0x209402b84a70c82 0x98413c87130ff2 0x3fc085868f0e5a)))) (q (q (q (w 0xdf41c781170d36 0xea43be83a70d9e 0x1a041d587590056 0x110c28086f9006a) (w 0xae2868501114a 0x14043be83a90041 0x1bac04186888043 0xac04d86f8805f)) (q (w 0x8628685010042 0x2015c62b0db9 0x601083ad0aaa 0x18ac01584810dc1) (w 0xc63f187748057 0xd633b846d0cf1 0x26e240846d0ea5 0x26c3a884750f01))) (q (q (w 0x3c607f80928137 0x48c3fb87a50999 0x45e3fb85908223 0x1d8a0a3c5010ec9) (w 0x120c08b41778a0a 0x7c02387da822f 0x102c316401f8932 0x6ec0c6404787fe)) (q (w 0x78c1ae84ec8377 0x96c13285a88447 0x15ac2c280868497 0x4e442040878226) (w 0x234300426b8502 0x4540fe426d8112 0x1fc2ba41158c36 0x14a139c24b00f2))))) (q (q (q (q (w 0x1fc0c7427983d2 0xa962a98388831f 0x16241a3807f0121 0x16f42df87f710be) (w 0xa3a03fc21d03d2 0x13a2147c181030a 0x231a154c4c30336 0x28c32e42af843a)) (q (w 0x15fc00d8346856f 0x7d40de86150b46 0x4f40f484710246 0x7d640f877c837b) (w 0x23a15cc5551041 0x173c390408f80de 0xb5611584e885a7 0x43af85530b19))) (q (q (w 0x142c33842d78a16 0xb5c085800105db 0xb5c2aa871c85af 0x140428580010eca) (w 0x168c09e806a85af 0xd841b3800880d7 0xc5605a856285f7 0xacc1bd84fd1009)) (q (w 0x7218bc123090a 0x2254274401d80aa 0x150c14d81ad053a 0x134c22f429b8982) (w 0xcce2a6875e8653 0x4e4116433f8ece 0x29c1f68086845b 0x21e08985710bc6)))) (q (q (q (w 0x1d7a053c0cb0499 0x21d4174424d8ab6 0x119410a84d30736 0x1240a942e988c2) (w 0x14fa0a9c46108be 0x20c1fc81f70b66 0x1ff4433434384d2 0x11fc227434d8106)) (q (w 0x94407280d486a7 0xca128c0ef00e6 0x6140d0819d00e2 0x131c1818305055a) (w 0x150c284839d0d8e 0x1c603980ef04a2 0xc0e37f81a18742 0x1c7c1aac5670ed9))) (q (q (w 0x3bc1d0867286af 0xff407c82d707c6 0x60c0d0835486b3 0xf8c0728543098e) (w 0xdac2848001063a 0xa4421e836d021e 0x3520c1c35907fa 0x1cc038836d8316)) (q (w 0xc7437f80718742 0x3fc21e836b06b2 0x60c1aa837987fa 0xff421e836b0002) (w 0x42a8876c8307 0xdfe10f866686ab 0x1c621e836b00e1 0x1c408286ad0341)))))) (q (q (q (w 0xc740c183550dfe 0xff421e836b06b2 0x1bac14187ce80e3 0x1554349802f0dfa) (w 0x11840198137023a 0x64427084df064e 0x3542a1818b0a1a 0x94405a80bd0182)) (q (w 0x1141d086c700e6 0x3fc08583590dfe 0x4241b88509058a 0xc741fe8323087a) (w 0x1c7a017c07106fa 0x42c01780bd8aaa 0x46c0c6402f8002 0x2ec175846102a2))) (q (w 0x137c1d0839d0d8e 0x3942a184c309c2 0x10f419186ff01a2 0x3061fe80cf06b2) (w 0x43c06080010ce5 0xdbc017807106b2 0x67c3fd087a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,869296994543542434),(13,89464347826474012186419205),(14,65289853477490066143232133),(15,75264155630653003640676503),(16,139096274690133),(17,6789194545579405975685),(18,66498890031625530464845957),(20,8117540287059636330629),(21,1026930677478531177),(23,626465670147096517792993583189),(24,8486529217774857560160),(26,1035953268822319209),(27,139103254118496),(29,31133566480215799031472148),(30,309521886043736398337828888605),(32,7969822202789545279623),(33,7969961814377993674887),(34,8486502191785355886792),(35,9335169515514951745656),(37,14610330271413866733609),(40,19608222563472465505014597166687494185),(41,93091014622876103306788905),(44,900812294652559497),(45,954862087519273109),(51,389300641935232441916208542080267184160785),(53,71951726636971403119225102427339792425),(54,1121520015763767465),(56,626465670147096517796214808661),(63,93997782959210404992327709),(64,1135026966690889852),(67,2535563671855190644012429787316228),(71,6641530511650326749316),(72,7261835529744121302002566739337220),(73,954862087519248519),(74,761165517536550997),(77,1035953272043544681),(78,138555109081153),(80,869294793909076022),(82,131957435982015),(83,1032478867289171909012273487901),(84,70124818809623892112752776),(86,8892407130296810021038),(88,15348236069759424856120),(94,117660630065238),(96,42041723984552565675211605207946600600),(98,900826038614622280),(100,31133566511758590756855830),(103,5132046384833076864649852607209557),(112,386578382959305066761281567924922548912145),(113,93696104730989123407880214),(117,10551960974367977103386),(120,8301989695256616149127),(121,93997118714294714619019293),(136,8458391268877382425671391185805332),(137,67),(138,4650124638327832933150651936424333198844305444),(139,1032478566755002106071914717204),(140,108312969494662),(143,93089501971846011145265193),(144,9335047902374241239068),(146,9335169459978875772965),(148,103366958029716727928602697),(149,11363757331797856657444),(151,7084410015749225414812),(152,1026919682631073957),(153,1026919682362613892),(154,1026919682631049348),(162,15033630841),(163,139102448975956),(169,8781695141205104771240),(170,1035923583082487942),(171,1035927981531652230),(173,59489605696771159777096836939048624165),(174,15099961385),(175,138554572243041),(177,16912679033),(179,93090424349583742872231965),(180,105559559241756),(187,136905304703060),(190,98962489475124),(191,10957829906074121445417),(195,864795044384989340),(196,7933059319581075726472),(198,102266259734690),(199,93091014604860055328366597),(201,1121528812863422633),(202,307042983687519092713074475045),(203,8892393616748611764393),(211,16979787876),(212,886458763716739079472035536943),(213,76171219038349435975631020),(214,1139516821281816738),(215,1085473625552068770),(216,762601591975068479025706147860),(217,93696104703966975552249871),(218,107598198429891477224464425),(219,128452426897000134244352014),(220,833265998501306502),(221,860289795288826018),(222,32644797613768524266119209),(224,1040455223679312073),(227,999917329071923353),(228,65894390187793823386845316),(229,15100870713),(230,69823472874997517238272169),(232,118761685573767),(233,9298185943824139460677),(234,277330607695589446404865884176),(235,12952797214),(237,106113140523036),(238,13134545706772720951337),(239,1396151622304178198),(242,31133566511758590756855849),(245,1035947774888738918),(246,11437445230550093045801),(247,136354542919800),(249,1032478869355378394698168442901),(250,136355549806688),(252,102762421305909871135760404),(256,11437373169657520111647),(259,761165517469425716),(260,11275083816),(263,107598235323379625314820132),(273,5132046386948180423032405717491874),(275,1121528813467279513),(277,131407076245678),(278,2150098843603716459575852614696964),(285,139103321989240),(286,8265145769249046364316),(287,1121523865664954521),(292,7121132315977137430549),(293,14905446626656480772125),(294,123159530078273),(296,12684845207),(300,8621046651157975999391358970568708),(302,16979787896),(303,869299743725289634),(305,139102985756733),(309,93696104703966975753576489),(310,8265100695865148883040),(313,262463237855265752723526688774),(315,93695551342177711003418671),(316,93091014622876103441031209),(319,8892344063958369771673),(322,13134550211474074664996),(326,105565935476894),(327,105015575683230),(329,1040449724912705683),(333,626470505776538454374324035746),(337,262470492295739760873408970758),(338,16644964449),(339,1491011),(340,9335137999663073304749),(341,887298196832829572),(342,896305396087570564),(343,92362802389045),(344,810733705034899477),(346,131956428742752),(347,711652309847171095),(348,16107700345),(349,4503227308494622784180330819666054),(350,107599010140684363212816420),(354,1026937276964864197),(355,1026932878649892996),(356,138554573062240),(358,9187523509178185056352),(361,131956429291616),(362,72846488530926476014780590),(363,2072663),(364,9150287688079015387221),(366,9335169525954070257737),(369,119989023840511190087385094),(372,596757225156464094129975386278),(373,1035941177416278150),(374,16979787860),(377,123705326305308),(381,1085487370991116421),(382,8301904126863628476437),(383,131953610137654),(384,812120101421584147895967621137),(385,2821370976075408549471776741519892666157441186),(387,9335169517714511872120),(392,8560262142083443769477),(393,869278847165259863),(394,1040449724912951449),(395,2048766032816022954160487756275732),(397,923326993851793540),(399,123157382897716),(400,932334193106534532),(402,105565196853300),(403,986377388634980484),(404,1085495069048955078),(405,119860593524899),(407,702645113142878293),(408,7342632904284024488068),(409,123159530414164),(410,1121523315305422983),(411,1085498367650930864),(412,139101979844796),(415,138553499222100),(417,309521886043722871594081992733),(418,108203214755541699263078479),(419,93091014604860055328464916),(421,8892393620598848618670),(422,2535519103596072233007514510573597),(425,107598567396306944564469796),(427,1080981571198984278),(428,9335065933273680773279),(430,626470506403660189539518193826),(438,734173611150237842),(444,626465670147096517797154988185),(445,2109620692288900960889202582781972),(447,819738703185780789),(449,2393557093766823631470802110021652),(471,72846304040972138493558980),(472,8892393620597171101872),(474,1026926828181028960),(488,1121528812662235320),(493,9335137996365679403184),(500,123705729679424),(525,136352394838112),(526,69521204589656107308613785),(527,2150145887743171664255145149112326),(533,7969961827575153287318),(534,1008928925903593630),(535,12886147197),(544,13208413748962578186278),(550,16107700349),(556,1121523315305283753),(557,70427898954367079189643417),(561,15033958525),(563,1121523313090568342),(580,869295895434592406),(582,2535551290943898797158613677056029),(596,136902687924377),(597,41210733388109899868707539066578862216),(599,138553498501185),(600,8892344075504718618825),(601,8191322747112812363911),(602,1121528814003601508),(603,16913006713),(611,1080994217999302828),(612,2109620689267213718252972486721556),(616,9187455929888497270838),(619,119860593524888),(620,1013428127551529110),(622,113945612209534162084184086),(632,138552692973652),(639,103366958002694580072947734),(650,36573806527533662142373929),(665,136354475253856),(668,138553498476640),(689,1040449724912705686),(694,136897519493157),(696,1787965337157812228),(698,1823994134176776196),(700,3514711),(701,3514653),(703,3547445),(705,3383583),(707,26296534901074886576562205),(708,3481959),(709,227799103071384261606796066828),(710,16979525716),(713,3547423),(719,1116992766971650089),(721,3547433),(723,1783483730447679532),(724,1819512527466643500),(726,1040453574210543817),(732,138555176222820),(733,20106683056937328827901918032605552660),(737,3547447),(738,864771401797632064),(739,160950945671164982053652693012),(741,1121528812863561912),(742,1134987379439861884),(744,1080944183911415920),(745,972895730502393991),(747,1008926177124515936),(748,1121523864054464665),(752,819735405523927094),(757,3416405),(762,138553901129830),(767,83572682702980),(768,1008886589873487968),(769,12654903335411828588624),(771,1013431976379195542),(772,107598382910851808959569961),(774,968375087236669593),(776,16644243581),(779,3383655),(782,2941239),(783,13872496536165005320245),(787,1134992872366907445),(788,15237560108916392214578),(790,1117012568181407864),(794,1121523865665077401),(801,128150748948012475185659933),(802,15827720793143261036564),(804,8892344075504718643407),(807,933433389125461019410175533076),(808,89466672332408328712167460),(821,1013430876867518665),(822,125732639139953822296227878),(835,972895730300788883),(856,93090424349583742737989661),(859,990909029500002437),(860,126035018231857714196570165),(864,981897982156210240),(867,122060287959175),(869,968375087236694169),(875,833250047998476328),(877,9187518998432269648040),(895,1139534415481462938),(896,767558489734897463724165423142),(922,13134568226422474448964),(923,1071984270166909129),(928,1040435979809579158),(930,1116972980930379896),(931,1008928926910234782),(932,1040449725718405270),(934,977365238222078024),(978,3416421),(979,3383639),(980,3383607),(981,123708011380764),(982,1540284404713824326),(983,101712879157288),(985,12147720312),(987,1121515614495309896),(988,119305065463880),(990,11400380605617169432624),(991,106113140523038),(992,9187523502578430640168),(993,12654862798066708676628),(996,84119082500126),(997,1013415479542808606),(998,138550679838774),(999,36572293687334791633207316),(1004,11363739315200122454036),(1005,1044962120432017577),(1006,1040450275608436886),(1007,123709487833241),(1010,8117540287063462060180),(1011,16711122996),(1013,16979525684),(1014,968375087236718727),(1015,138555109081185),(1016,7933005284632488460420),(1017,3088693),(1019,3416373),(1021,1139543211641512124),(1024,1785062519713513823478733091405844),(1027,7010591510958125162646),(1031,810732052009189428),(1032,1013426474659250240),(1033,954847240085209152),(1034,1013427574170894400),(1035,86321931223104),(1037,139102986403949),(1038,2941285),(1039,131956428709984),(1041,9335065933273479381197),(1042,136355548954689),(1044,123158188204128),(1047,12886147193),(1048,1121496371095347241),(1052,12544200351321898524740),(1054,11363464596172743024676),(1055,13208332683068834390054),(1056,93696104730989123407880230),(1059,732891939054749636707565772838),(1062,16711352417),(1063,107598124629397786098835497),(1064,8412616123095850721344),(1066,3514697),(1067,102762421323925919114084425),(1069,102763306745121808962527252),(1070,3481929),(1071,3481897),(1072,138551351017569),(1073,732891031327367257607480066056),(1074,8523260544995784310824),(1077,1013430327178879174),(1078,972895730301067411),(1083,16644571233),(1090,3481957),(1091,1121528813870317752),(1092,16107372665),(1093,16913465496),(1099,16912678977),(1104,70126220906306276918108296),(1106,139104864895076),(1109,16710639668),(1111,138554572144737),(1112,1121528813467541688),(1113,16913399905),(1114,108202698242201285109932073),(1115,1080983771162443888),(1116,8560329690579020873862),(1117,138551350796352),(1118,574473094970082798742581878982),(1119,65289669010057028514799751),(1120,8191327264457543311495),(1121,855785096552505513),(1122,136350716665896),(1125,138549739921448),(1126,999917878961954969),(1127,972895730301067417),(1128,136904231419944),(1129,1035950523265114246),(1130,28413151358217949831938068),(1131,8892393620598513279152),(1133,102762421346446116274118676),(1136,3088695),(1139,1121523315305423032),(1141,8892344075504718635209),(1145,93090424327065744601137181),(1146,2924853),(1147,586853704731496090487578239174),(1148,118761685901462),(1151,1121523865665151129),(1154,107598235323386772274618404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2657717,get4 s2657717 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2657717 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176a068c3b70cdd 0x12e40e58663022e 0xb2c2a1835d05f2 0x1b1c03982510176) (w 0x120415983a1073a 0x19cc33b86650dfe 0x10f41a8866f0cc2 0x1c4068800106b2)) (q (w 0x41428682b10a12 0xbe01783fd019e 0x137c150820b08c1 0x150c14384e309c2) (w 0x1cc12880bb01aa 0x1bfc02283a10d8e 0x4141ac843d0646 0x41ab40cf87fa))) (q (q (w 0x61428484c681cb 0x1cc12880d50a86 0x40c07286ff0742 0x1c40178371021a) (w 0xff421e831d0646 0x33c087402f86b2 0x61428484c706de 0x1cc12880d50a86)) (q (w 0xff421e831d0742 0xdc2038c6ff06b2 0xc8c03881030182 0x1c61fe843d063a) (w 0x1c4060c5010edd 0x1dba067c02f0002 0xdac28086cf0606 0xff421e831d019e)))) (q (q (q (w 0x1dba067c02f0002 0xbc000850106f2 0x3cc0ef40e5819e 0x3ce38981e90436) (w 0x221c3f5872d0d1e 0xe8404b80b50186 0x3941b880c1008a 0x33c08580ff0212)) (q (w 0xc741918001005e 0x1632017c3fd087a 0x42c285871d0aaa 0x1d72022c02f00e2) (w 0xbc022850b05ae 0x10c42b38812808b 0x142c2c6836b0ec6 0xbc1fe843d008a))) (q (q (w 0xbe017850b0ce2 0xa5c0d68251100d 0x35403982ba808b 0x14243f684c7030a) (w 0x8bc022854306ba 0x1c6008836c808b 0xcc19380b90965 0x18c28482c50262)) (q (w 0xc7406a818504a6 0x1d040c6403380e2 0x2224340406384be 0x18c13785430986) (w 0x1cc06983a505d6 0x11402c80330016 0x434082805b00e2 0x143418e832301f6))))) (q (q (q (q (w 0xf141e186ff07fa 0x108c01783c10776 0x130c13785428017 0xa5c46181ac8067) (w 0x19cc0008670808b 0x2c031c50b00b3 0x842c6400b8216 0xb6c1ce40218ede)) (q (w 0x1d414380d880e3 0x1cd203ac0b70426 0xa7412a40c18566 0x1fb200ac299002a) (w 0xd7444440cf845e 0x198411780230346 0xd3c2744023825a 0x10e421d84d7073e))) (q (q (w 0xd742a18407086a 0x16c03a80d7002a 0xfa4176837d0a1a 0x1eac06d8291045e) (w 0x83444486610016 0x1a04150825f0046 0x17fc06b80150a02 0x16c03a8661019e)) (q (w 0xfa4176837d0a1a 0x8bc3d580db0522 0x8bc33080450016 0xf04038401580c6) (w 0x16ec33b4023884a 0x72c33282b10cc6 0xbb4286802b01a2 0x10241f2825d002a)))) (q (q (q (w 0x144c08880b0808b 0xac433186770cca 0xac17680d10396 0x54022850d04ba) (w 0x15443ab4015820a 0x5628480148057 0x7ac15581c9075d 0x3c0098009116e)) (q (w 0xa6c44440458782 0x198400a840706ca 0x8c26b405b84ba 0x2c031801500b6) (w 0x2384420400b8216 0x187c1db802a802b 0x1094172839c8057 0xbe211802e80b7))) (q (q (w 0x7a410f84dd0055 0x1c616b87ee8057 0x1d605c80b70555 0x1712058c267023d) (w 0x15542e240cf8a9e 0x35628084f081a7 0x221a06bc5010ecd 0x153c3b340d987b2)) (q (w 0x35c19988110a02 0x554078804081af 0x89c1098215037e 0x1d7a020c23907b2) (w 0x35c33840d581aa 0x3961e1819281b7 0x33a078c4a30bb1 0x33e00680070022)))))) (q (q (q (q (q (w 0x1b3c06785010da5 0x3400380d2819f 0xe8a067c0cf0022 0xefc05a81c711a6) (w 0xd1416782f88207 0x43e03e82e2821b 0x1af2088c5530d79 0x1404369810b0a9a)) (q (w 0x44208bc661019e 0x1d1433080cf0216 0x340088007022e 0x33e12280f0800f) (w 0x38a08bc2310c19 0x9642da40e3843e 0x1b208dc1e90b5e 0xfec195406d8486))) (q (q (w 0x206c224411f8806 0x95c1c584f907ca 0x15443a2412d83f2 0x14042a585cc8263) (w 0x109436341318262 0x60e21186c682a3 0xd320c2c2d70f41 0x83c1c0418b84d2)) (q (w 0xca20c8c5eb0f4a 0x6741a541a185ca 0xe820ccc1810332 0x108c1d0419d8852) (w 0x82e16f83ae83bf 0xec2106c5011149 0x2ac1d1420f898a 0x72416d800884a3)))) (q (q (q (w 0x10c4455880e8393 0x6360e1818c84a7 0x11620e1c2530cc9 0x67c0c642538486) (w 0x63612784ed09d6 0x70c378854d0fcd 0x118402481b8833f 0xf54473404988be)) (q (w 0x70e28782c68373 0x10b212ac119061d 0xf6c0e442598632 0x68624581a084cf) (w 0x85214bc2e70745 0x2340144299816e 0x67c18f86f88053 0xa4c16f8254811b))) (q (q (w 0x66c0dd42558792 0x12dc3d0419b849e 0x93e2a686748377 0x62a098c1310ba1) (w 0xf4c00e429b86e6 0xfec201862c803b 0x8628080208577 0x82a0dec21d0379)) (q (w 0x874135420b8782 0x6c611281b084d7 0x2420c6c19b0319 0xcac022409183d2) (w 0x6461598190808b 0x1aa028c52300a1 0x1464015406b88e2 0x66e04587e48057))))) (q (q (q (q (w 0x58c000810b096d 0x2409842c58002 0xab446785e0858f 0x5863808160859f) (w 0x33403480650545 0x17ac07480ed0702 0x17f42fb874f0b26 0x23541ca80cf00f6)) (q (w 0x194c14180a30592 0xfe41b98777020e 0x42c34580010efe 0x75c210851d01fa) (w 0x2ac059860080cb 0x1ee1db852880d3 0x10611c80d90081 0x46c00c801706f5))) (q (q (w 0x4f40bf883d02ca 0x5e091843f03d2 0x1ba200cc5510f19 0x1e7c14a8227039e) (w 0x1ac43fb85590b92 0x7a4313821b0cb2 0x9ec34187e70212 0x1a0a066c7150d22)) (q (w 0x336066872f0216 0x3a61b987c309fd 0x1e7c08585590e5d 0x46e34184a501db) (w 0x1ba408d823f0d05 0xdcc1d581f88237 0x217c328821083f3 0x171c2da871504ea)))) (q (q (q (w 0x73c31381b10b0e 0x1a4432c872f0106 0x57407f81090216 0x9d627c86448363) (w 0x1e22076c49101d9 0x1f9c281856d0362 0x3b43c841b18ee2 0x1e2438a828300a2)) (q (w 0x5643f3850308b6 0x3e434e811b02ba 0x14b423485050ece 0x1d9c23481b107b2) (w 0xf6408d85050a5a 0x332076c0f90d3a 0x1d9c076823901fe 0x162404840cd8a0a))) (q (q (w 0x336066868281db 0x1dfa0d8c4c91001 0xb8e06682958aae 0x7360a681cd05d1) (w 0xb1606682c50f41 0x1e8416285530efd 0xba62a987a085cf 0x1e7a176c2c5095d)) (q (w 0x140c067878908fe 0xc0e24285b885f3 0x1a0a14ac2c50529 0x1cbc181875b05f2) (w 0xbe637482e705da 0x196214ac2950f3d 0x17bc42e8301020e 0x74c34883f310ae))))))) (q (q (q (q (q (q (w 0xdcc06780fd0eb6 0x1ba4162877f0752 0xa54281878905f2 0xbb4341872f05ce) (w 0x1dfc1d48094852b 0x10ca176c295058a 0x1e9c30287ad05ea 0x10541d485e90bd6)) (q (w 0xbdc30187ac85eb 0xdcc17a838105e2 0x2182178c4150752 0xbc41f9869101fa) (w 0x12a4162877f0eb6 0x1a0c14a82e705da 0x20f413987d8852b 0x141c1744273843e))) (q (q (w 0x42c28381ba858b 0xa8a0ddc2c50efe 0xe2c1c2837506ee 0x2a60a680a88547) (w 0x67e0cf83250df1 0x10c40cf829102f9 0xcac0e4408d811a 0x170c2d1816082fb)) (q (w 0x154c3b441398272 0x5600a861e82c3 0x19ca0cfc50d0119 0x7da0b0c1610216) (w 0x20c0f482610f7a 0x2f60b080bc83ef 0x5460c18151001d 0xa5214bc0b3052d)))) (q (q (q (w 0x153406242c58a9a 0x232062c5010eb6 0x15343bd42e78a0e 0x14043cf82e98216) (w 0x1d9a062c0c5019e 0x1534067c771052a 0xb7c11988b885db 0x1b424b83350372)) (q (w 0x1404457406d87aa 0x141433842f18ef6 0x64e121819285eb 0xd0a121c1bf02ad) (w 0x15343b442f78972 0x13b405684e685f3 0xc0e28080ce815b 0x1ee433980590589))) (q (q (w 0xf442e58671078e 0x196a162c66f0a4e 0x93c08288d705ee 0x141434186710a5e) (w 0xa7c33381e90a02 0x128c16282190466 0x86617380c50cde 0x6da14fc0c50cfe)) (q (w 0x6cc26781410352 0xa7c15241418502 0x6a4085877a8353 0x100c3f241a98cfe) (w 0x6de085867e8367 0xa0624982df0621 0xb16005810b02c5 0x202107c1e1041d))))) (q (q (q (q (w 0x152434840818a92 0x1d4156830a85ef 0x72203ac0b9016e 0xf0405b886d03be) (w 0x47c21188ea8173 0xb5208fc0230656 0x97c14481af098a 0x122216ac319050e)) (q (w 0x8bc253820f00ea 0x6ca03ac3c106d6 0x154c3a741b3879a 0x154c29c420f858a) (w 0xf2418a841c8617 0xb5c3b486750462 0xc7e16b8160863b 0x83c16285530639))) (q (q (w 0x5341828464863b 0x129c11180ad0152 0x6bc261831d045e 0xa1c0d4820f04be) (w 0xa2408881ad0512 0xb140a240a9858a 0x44616b8768815b 0x8c410980b5063d)) (q (w 0x83e285875e835f 0x2a416281af0289 0x6be2a786fc8153 0x1c82111c0cd0efd) (w 0x294230422f8a9e 0x8dc24c82110fb6 0x157c38a40a5829a 0x140405287090e22)))) (q (q (q (w 0x1c1c23e8094850f 0xf3c1e184d10e0a 0x1c2c1d382870862 0x94c05287110a06) (w 0x14042b0811a812b 0x25437e828702b2 0x1c5204ac0a50e22 0x14043e640a58a02)) (q (w 0x8cc334411b8e22 0x221432142878472 0x332144c1230c12 0xc762a583058a02) (w 0xc961ec823908b5 0xc9447f854f0e55 0x123407f868c864b 0xc943b683730756))) (q (q (w 0x1e1404687570cfe 0xc963728501019a 0xc9433f82390371 0x1fdc08a41b98ec6) (w 0x14140dc41158246 0x254281831d0a0e 0xbc617881b98236 0x13e40d843258aae)) (q (w 0xa240ed41b1862e 0x12ec23f82b30513 0x1dcc36f85610e42 0x1d3c3db88e6862f) (w 0x19d4283808d062e 0xca6280877e862f 0x14143af4317862e 0x140c17883170657)))))) (q (q (q (q (q (w 0x25604a81b9064a 0x25411985590e41 0x46c0dc82f1064a 0x1da41b9848c812b) (w 0x19d407e83cb0d16 0xe9c11185050ebe 0x8cc44382190a02 0x153c111411b89b6)) (q (w 0xca210cc2d70373 0x25408d87210a9e 0x46e28187730e12 0x732178c5010371) (w 0xbc4390888703c6 0x124408d86df046e 0x46e1738709012a 0x7361198239085d))) (q (q (w 0x22142db8275109d 0x9a4041864303fa 0x3320fec3f90246 0x30c06c41af835e) (w 0x30e08d80950cce 0x73628081cd0199 0x123432d8105085d 0x198c11bc6770f72)) (q (w 0x36c2938373074e 0x3341e1801f0ce6 0x140406c88871162 0x30c283808d039a) (w 0x46c04a85050a06 0x19cc1b98236803f 0xf0c06d83a70a4e 0x2342828041110e)))) (q (q (q (w 0x7c06685030a0e 0x198c08d80950a02 0x141400f804108ce 0x7e04a811b0a0e) (w 0x7e00f81cd0235 0x199c47f8501035d 0x254248811b003e 0x106052801f8a9a)) (q (w 0x1404282801f019d 0x30e1e5852c814b 0x29400f86830472 0x25424880410a02) (w 0x121409181b0803f 0xf0c12940418566 0xd1c47a82bc812b 0x8fc12640a58246))) (q (q (w 0x36e24c82f50a0a 0x36c38e88ff01a9 0x1f0206ac6710932 0x141406a40db8796) (w 0xdf428082ec81ab 0x23fc3b4411b81aa 0x19400f41af8ce6 0x35414f83ab00cb)) (q (w 0x18a422281fa8363 0xf42f985e90afe 0xac432d81f904d2 0x41404683ab06e6) (w 0x140c04682cd03d2 0xa7c0d886750a0e 0x7c28f849901aa 0x1404067854b0a5e))))) (q (q (q (q (w 0x46c0d780d506fa 0x126411f403d8932 0xf4117803d085e 0x46e2808222807b) (w 0xdf4181854d007a 0x140444b403d81aa 0x35412380c281ab 0x1a0a061c03d0932)) (q (w 0x19a42808095049e 0xf406d80c3007a 0xf60ac80c30932 0x91444388ff0569) (w 0x141c144808c812b 0x1d3c3bd82b30976 0x7fc36d87730dbe 0x9144438503003e))) (q (q (w 0xf404a84690216 0x13c087804a812b 0x4ac1168863108e 0x18542d1857f0162) (w 0x2941a9807d010a 0x7a40ff82a70976 0x12e24281230566 0xacc027c1fd0f55)) (q (w 0x2343378677014b 0x574283806d0a06 0xf404a86630cea 0x2561e1867480db) (w 0x12a036c06d0796 0x19433a404b855e 0x1961d3806d0ed2 0x125c046804b0e9d)))) (q (q (q (w 0x1dcc3bd852d0a0e 0x9140328503110e 0x7c33a87770dbe 0x13c3d7404b807a) (w 0x72c1488527048a 0x13e14f82b3007a 0xb9c0278887036d 0x102027c04b0a96)) (q (w 0x72c283808d05fa 0xf6401e8663074e 0x12c293804f0f72 0x1e1412280d8809f) (w 0x13c2a585030cee 0x23fc17a404b8096 0x152c0bb404f8656 0x46c025804f0922))) (q (q (w 0x1404341842f0097 0x196282871c809f 0x9ec14187cb0e41 0x1b6027804b003e) (w 0x107a061c04b045d 0x30c08d40d58276 0x36e28f801e8187 0x1240a981810355)) (q (w 0x2c409580d48093 0x15fc1358841068e 0x7a40ff82a70b86 0xe440c540b18246) (w 0x25c1d0871f06e6 0x14c2d787a9040a 0x151c20982f304d2 0x12426580b10c96)))))))) (q (q (q (q (q (q (q (w 0x124406c85050e3a 0x7fc221854b0e56 0x14ec39383d900da 0x1b6406d801f03d2) (w 0x30c01e81cb05e2 0x1c8a00fc04b009e 0x12c178801f0a06 0x1cba00fc2e70a5e)) (q (w 0xbc400f803d8a02 0x1444046401f8096 0x12e28088ba8093 0x6442ed404f803e) (w 0x2bc21540538602 0x2c62a6801e80db 0x14041e5888702be 0x33a061c245003e))) (q (q (w 0x13c06185010a0a 0x156c00f884d0162 0x8643b4401f803e 0x3c163404f8e42) (w 0x30e2a582228163 0xa8a058c0130161 0xd9405840cf8bd6 0x151c265845e81ab)) (q (w 0x442d829481b3 0x149c14887ae81b7 0x46e0858662821f 0xef40cd412b91a2) (w 0xb6c036413b881a 0x54e212864880db 0x4ac36c85011195 0x57e1b488228257)))) (q (q (q (w 0x1b62095c12b1189 0x1b7a08dc12b0236 0x4ca08dc11b0412 0x7c409a412b83e2) (w 0x4d63d9808c8267 0x61a049c1f10125 0x7c4158417783e2 0x4be0f8812e830f)) (q (w 0x232047c1f1011d 0x7a4479408d8376 0x3561af80d48317 0x1cb20c8c3c11141) (w 0x142c39785050a92 0x4dc08a866c8337 0x1b9c0e5821708e2 0x152c0d4807505aa))) (q (q (w 0x1e1c3c7843f0a36 0x143c17782690a92 0x14024850506ca 0xb7c165806f0022) (w 0x1d60d983c10d0e 0x1d408ac2c50f41 0x1a3a03ac5050a16 0x142c09d807505ee)) (q (w 0x21ac06a40758a0a 0x452012c3c1004a 0x3562a4800b0a0a 0x3543a286b70d01) (w 0x35628283c10ba6 0x35400880750171 0x14142aa809c8023 0x46008850b0336))))) (q (q (q (q (w 0x2c203ac11f0555 0x62022c04509b6 0x108c282878f0962 0x142c2fa40198382) (w 0x19ac00c80448163 0x1414058878e8033 0xc3401f8130808b 0x1d2416f802500de)) (q (w 0xafc0d980450416 0x661e0801906ca 0x9617088bf0745 0x1adc04480070559) (w 0x224003831a808b 0x142c0b140b18d6e 0xd9415f80250162 0x141434081b30782))) (q (q (w 0xd9415f80250162 0x22012c1b30782 0x181c04780ef07c6 0xe8a047c0250046) (w 0x54405d81df02fa 0x44058c3c10046 0x77c00940b9804a 0x941e0806f09b2)) (q (w 0x109c047804880df 0x12aa024c06f0172 0xe8c13f8505017e 0x54402281310556) (w 0x94228850f0782 0x6400380890d6e 0x22c07a80b08033 0x9400880190092)))) (q (q (q (w 0xb0403a81308023 0x940088151071a 0x1cc1f140118782 0x4400984230742) (w 0x461e080250046 0x1caa00cc1e3032d 0x20415d40258352 0xfec20185050046)) (q (w 0x722008c011080a 0x16a011c3fd080e 0x153440940458782 0x12633885010ece) (w 0xa5202dc0370efd 0x1574384406f8002 0x1dc42a7881480e7 0xa1203ac76f0a02))) (q (q (w 0x1d417c4081910a 0x1f02044c0210ee2 0x22e1488159094a 0x1df2047c5eb11b5) (w 0x1fbc3be40b1854a 0x1c6038876e8173 0xc2a05dc1110615 0xf1446640bf897e)) (q (w 0x21ac0c182ea81ab 0x153c03740ef8786 0x7c19180ee81eb 0x210401c80e281df) (w 0x45620387fa8073 0x47e30f87f30fb1 0x403a800102c1 0x418f858c8003)))))) (q (q (q (q (q (w 0x154412e400180c6 0xa4417780250216 0x18e1bf819e804b 0x640f1826711ed) (w 0xf040178011094e 0x67a00cc50906d6 0x18c00c811b00a2 0x14243408677006a)) (q (w 0x7fc22880250a02 0xa0c00886710cc2 0x10c4000810b03ae 0x235c14e83388033) (w 0x2224249820b0982 0x7c022868109ae 0xf0401780190cf2 0xaa000c0010216))) (q (q (w 0xe7c24380970506 0x10f41b183490cfe 0x19bc02c8671084a 0x4218810b03ae) (w 0xacc0d340198a16 0x38c2de85eb0716 0xedc28c80970506 0x9632e866f0ce2)) (q (w 0x18cc015c143019d 0xa0c23a807b002a 0x941cf82e50cf2 0x61c1db80fb0cba) (w 0x19ec02c8671084a 0x142c1a080010cde 0x10241f2821f0a32 0x90408d40198032)))) (q (q (q (w 0x660858018804b 0x196c0c3812d0315 0x1e940d381050566 0x18ec319857f0bd6) (w 0x19bc10f851900f6 0x42c33880358002 0x662858019074e 0x19dc33c81a10cfd)) (q (w 0x642408475090e 0x4085866f00b2 0x66085825d0a16 0x116000810b0cdd) (w 0x114240810b034d 0x18b400f81ea80b3 0x18c077868080c7 0x11402c810b08de))) (q (q (w 0x78c1ed80010032 0x834242811b08d2 0xb7200cc059008a 0x16402280190a02) (w 0x6402c80208033 0x86211862c8033 0x1d2a022c3b70ce1 0xd2022c04501a2)) (q (w 0x114338823b0032 0x142c085823b0002 0x2042f74001833e 0x6646d82b308de) (w 0x51201ac1ad0a85 0x222c022c25d0016 0x140c34040598a0a 0xb441c14063815a))))) (q (q (q (q (w 0x3941d386730842 0x7c33c851b0326 0x46c0e581fc80eb 0xfe4159818700ea) (w 0xa7c08282e70cb6 0x19c4119854b0cfe 0x18c12786110cee 0x1974022868300b2)) (q (w 0x124c39b40458516 0x18e23780c080b3 0x1d618c83230821 0x23203dc2e70a65) (w 0x46a03dc07b033e 0x42c03d408182f6 0x2361e4839c80f7 0x4d2056c55300f5))) (q (q (w 0x1ee056807b0a9a 0x14a056c61d1169 0x14e24283b30566 0x312060c3130251) (w 0x15340ed40cf8a96 0xeac1b980c081a3 0x12d4246811a8183 0x1dd43c688ff044e)) (q (w 0x36c2f487a70182 0x7c2a580c50756 0x34403d808306e6 0x48c02940c18a9a) (w 0x21430b809080a7 0x6d401d817f0c16 0xabc0fe81da8123 0xf2c045811b00f6)))) (q (q (q (w 0xacc29380c10112 0x22c20e80a1019e 0x2241e58245003e 0x140c1da85270182) (w 0x2862a582e90a9a 0x306050850105c5 0x1854305861700d5 0x1e240ee88310e2a)) (q (w 0x140c0e9811b083a 0x3143cf82ef0116 0x14043c887990182 0x28403780890796) (w 0x914293801f00f6 0xb3a035c50501ae 0x1c4a045c5e1022e 0xe8c198871500e6))) (q (q (w 0x34059810b0a16 0x1ce0c4806b0116 0x48c08d81e302e5 0x159408f879f023a) (w 0x15743ad87890772 0x42c04d853900f6 0x7441d187f10172 0x624035850b0a1e)) (q (w 0x42c14b800d00e6 0x3605980c700ee 0xc2039c28303ad 0x7840d140778a12) (w 0x26e04b83a28117 0x34c00580010bc1 0x2ce253811a8143 0x17342a980a10c01))))))) (q (q (q (q (q (q (w 0x284280862c8143 0xc8418d85cd064e 0xf2403640a1800e 0x2e6124807a80db) (w 0x9e2060c51901c5 0x86c0b340c5843a 0xe628c8038819f 0x3a2028c21d00a1)) (q (w 0x146400a40d18756 0x34e1198666802b 0x7da00bc471002d 0x146c0a040d78436) (w 0x38e2a480a081b7 0x14b4072c2470235 0x18c29e81f281d3 0x81c21f85210192))) (q (q (w 0x162442e815b0236 0x1e9414280d10bf2 0xdcc1d584ff0bee 0x326159806f08de) (w 0x46a068c4a50235 0x125408d40ef83c6 0x4a60ec811a822f 0x46a096c16d0235)) (q (w 0x15c08d413182de 0x4ee11a811a80af 0x46a0a0c1710235 0x53c08d41438292) (w 0x5260a6811a828b 0x46a0a6c16b0235 0x5d408d414b8296 0x46e0bc811a829f)))) (q (q (q (w 0x4aa0a8c15902a9 0x5640f3412b82b2 0xf2402b830e82ab 0x20fc40e890482b3) (w 0xa0c060415b887e 0x394068863482c3 0x17142a780a081cb 0x17fc071874500d6)) (q (w 0x38e1b581908143 0xf209dc13b0d95 0x1ac392403d853e 0x21da0b3c01f0cf2) (w 0x1094010416b8522 0x2d40b087088043 0x144c06c4161812e 0xd206cc49305be))) (q (q (w 0x1c8402c84d509be 0x1dfc01ac6bd0aaa 0xa0c32580d90a5e 0x1c242e184130e8e) (w 0xe8c05a8161073a 0xf24073828106c2 0x158a02cc81f05be 0xe8a02cc05900d2)) (q (w 0x16a034c0690792 0x142c185405b8a92 0x43c29640d98ebe 0x43e054830a81cf) (w 0x1c8433a806b03e9 0x1df4177810e82db 0x1c840b684db00d6 0x10c006410f8cea))))) (q (q (q (q (w 0x70a006c2310006 0x9643a3838d0052 0x3413680c701ee 0xedc3af81c711f2) (w 0x2d4118810f0e9e 0x19d4035877d074e 0xedc06c40298e42 0x1c8433a806b0efa)) (q (w 0xc03440438e9e 0x1a633a804305c2 0xc44057819d05f5 0xb7c24986950142) (w 0x1ec1d380590526 0x1c8433a806b0efa 0x166034804302da 0x14401280ef0101))) (q (q (w 0x1dcc01887bf0506 0xb0416181190ebe 0xe9c0028055061e 0x19d4035877d00f6) (w 0xa4384816d0e42 0x1643ba80690086 0x141288600800b 0x160348675074e)) (q (w 0x1f3c2df801b01d9 0x5fc3df828303da 0x127c09e87730246 0x87c0b684690166) (w 0x1df403d80290e12 0x10c390867500d6 0x7b200dc0590eea 0x18742204055815a)))) (q (q (q (w 0x3bc08d81370406 0x11b421f8055004a 0x16c03d81e9043e 0xa4384816d0a26) (w 0x1c8433a806b0efa 0x1416580590eea 0x10fc02d40698036 0x1a402b847700aa)) (q (w 0x1df403d80290e12 0x10c390867500d6 0x1416580590eea 0xa0c3e440058036) (w 0x19d40148709000a 0x19d4035877d0176 0x6e2aa80058e42 0x6e00d83290ef9))) (q (q (w 0x6a014c0d101d1 0x16002829108c6 0xa6410981bf02a1 0x1ac027401b816e) (w 0x4340434043871e 0x1c82027c61710aa 0x156110821f00f6 0x10c3be838f0175)) (q (w 0x16616b830a8087 0xbbc45e874d0ce9 0xc416f830b0a16 0xcec02c80bd017e) (w 0x1c84077846909da 0x120c02d40598aaa 0xb7c0ac867480d3 0x44425f8031010f)))))) (q (q (q (q (q (w 0x3bc27680590616 0x11a42aa872100d2 0x44404380768063 0x16603484690616) (w 0x4442d683e10069 0xc2c1b083670bae 0x164184830b00ee 0x120402d40318062)) (q (w 0xc640f80310e9e 0x9c3af83bf018d 0x8a40958041005a 0x662013c443000a) (w 0x97c10a8149029a 0x1af401380ef0542 0x44405a823100f6 0xe92013c4db0152))) (q (q (w 0x40c03a823d05d6 0xcf410a814b0292 0x97c01984c30116 0x2d411880ef0542) (w 0xb41148040805b 0x205c03d8005004e 0x136c05482ef0522 0x444285875f0172)) (q (w 0x19d2013c0370d7a 0x1340ea402d81fa 0x1e4116884702ca 0x4e4132825b04e6) (w 0x168c0628123068e 0xd60f4857f031e 0x3ac1df84130741 0x9cc04180dd0ebe)))) (q (q (q (w 0x1ddc399811f107a 0x5842bf859300aa 0x1430f863b0b86 0x169c29b80a6806f) (w 0x45c3ba80db0496 0xdc08e8127029e 0x4dc04c85710aea 0x1cc00a80390182)) (q (w 0xd4077802503ae 0x1dcc016868b031e 0x170c2bf86170a12 0x18ec31986310c6e) (w 0x1c2402a81e90c3e 0x1ddc3998513004e 0x207c26d8031000a 0x19d403d81110522))) (q (q (w 0x15fc0c5820e804b 0x1402a861f0c76 0x9c4345825700f6 0x8c405a8488800b) (w 0x9bc0028709004f 0xc433a80250222 0x652002c8290616 0x10fc0318285021a)) (q (w 0xa8407b828e804b 0x2cc1d8402d84de 0x162a980048063 0x2400780130141) (w 0x3e20383fd0013 0x215401283eb1071 0x18e42f587a50c2e 0xe72009c6330c62))))) (q (q (q (q (w 0x9621282e5078a 0xc427281290455 0x55427440318166 0x1c1201ac22b0552) (w 0xde38e80010016 0xae4000800b05fd 0x4c409d4039800a 0x8ac37e84e509d2)) (q (w 0x130400981770c3e 0x1b04196811506d2 0x44c28984db0a76 0xbcc218881708ea) (w 0x145401c83c5005e 0xb5c05e810b0e4a 0x142aa8037076e 0x1c8c4288153033e))) (q (q (w 0xf14085871b0a12 0x155401b82d7017a 0x20bc009c039000a 0x2e0058666809b) (w 0x4c02680558002 0xac00a4013800a 0x87c30f82830c66 0x1bf200ac475076e)) (q (w 0xf94041801501aa 0x48439384250682 0x3e434980370862 0x1416b80bd001e) (w 0x1c94009819f0aaa 0x155433485550e36 0x4085800a8027 0x2e00280130003)))) (q (q (q (w 0x4e10f864f0c3d 0x63443286d70421 0x10200ac6fd022e 0x1204009801502ba) (w 0x20c284872310a2 0x1c6c1db800b000e 0x95c1b482f3006e 0x15540a986c1022a)) (q (w 0xb5c05e83c5005e 0x19a40cf8039000a 0x4e00280010aaa 0x942aa80550cd1) (w 0x2f40058013001e 0xd2005c00505ae 0xdac07f810902ee 0x4541b580310cd2))) (q (q (w 0xbc33586c10982 0x1416b80bd0782 0x4e2aa80390016 0xfc2e280ab0cd1) (w 0xb7c07182810746 0x561e0836b0926 0x155400a8013033d 0x1416b80bd0016)) (q (w 0x4e00280010072 0x19a400284250119 0x2c00780070046 0x142aa82d7017a) (w 0x142c00280010026 0x58a003c4b70003 0x14003810b0002 0x19d402187688003))))))))) (q (q (q (q (q (q (w 0x4b41158336800b 0x85c10981430282 0x2e2ad82f0800f 0x1df407f800f8d02) (w 0x4ba009c00b0ab6 0x54c0044015851a 0x171a004c15f005e 0x8e32b81cf024a)) (q (w 0x1c4c27481c501ad 0x1c4a003c0070456 0x71422e80d70276 0x1c08b84ed09ca) (w 0x3ca003c4c10746 0x8a015c097016a 0xac00382250106 0x9f40bb80150b1a))) (q (q (w 0x42421b869b022a 0x2421284270042 0xf1434782610522 0xf94004c825000f) (w 0x2c3be800f0026 0x3e005809d0ab6 0x7c06980910cf1 0x1404282833e8027)) (q (w 0x1c841f8872e802b 0x8e06880e68043 0x5434183f10ce9 0x8438e40158a02) (w 0x6f413180168043 0x5600a8680802f 0x1404066832f0ce1 0x5434081050a0a)))) (q (q (q (w 0x163200ac00f0cd2 0x543d080fd05b2 0x15343be800f0e5a 0x1cb400a810b0efa) (w 0x1404010402f801e 0x54017806b0a0a 0xfe40324021801e 0x1ac3448501019a)) (q (w 0xbc0108431102e 0xd1a007c00f002a 0x1cb200ac1e9043a 0x1014004402183de) (w 0x2c441280208013 0x1e1c04786048043 0x20c1d985090866 0x195c20c835b0b1a))) (q (q (w 0x3c07b81070d36 0x1cb4340877d0d1e 0x42c3ac877d0fde 0x156c017c6810e5a) (w 0x27400486808063 0x195c070869a8013 0xc1c1a0810901f2 0x1d0c3ca800f000e)) (q (w 0x1a0434782610042 0x1ea42bd8277013a 0x20c06785af0b6e 0x7a434780090eca) (w 0xc43be802f0436 0xc43be40098f1e 0x1c47c83068063 0xf1405a802f0042))))) (q (q (q (q (w 0x1a0400487130062 0x1a004c02f013a 0x941834035860e 0xc40178021000e) (w 0xba003c0090d02 0x1e00387a10a9e 0x24c2d481a502ad 0x26406580c70aea)) (q (w 0x19c06f8097013e 0x18402e85830af6 0x162c2d785b700be 0x90a004c1e903f6) (w 0x142415081330006 0x20c32b800904ae 0x1634083802d06fa 0x1c4c141854d0f42))) (q (q (w 0x46c3ca8743001e 0x2cc0778081023a 0x1a6c20c868f0042 0x1c1e4805701ee) (w 0x66424440038d02 0x3bc0408003016a 0x1c02b80210166 0xe39687af0d02)) (q (w 0x11c141806d0d35 0x1e1c03f801703da 0x1c34786810a1e 0x2292004c59f0e26) (w 0x243b280830076 0xc389878f0d1e 0x263be87ef0efa 0x3400e801b0e89)))) (q (q (q (w 0x3611880b50792 0x1d1a00bc181004d 0x54401988c100ea 0x2d41e480170912) (w 0x1b2a00bc0f70462 0x3401080170462 0x1cb43be80030012 0x1df43f78681000e)) (q (w 0x952001c77d02d6 0x15c040811b028a 0x2624987af01de 0x361e480af0fb9) (w 0x16bc3d4809b0409 0x14240418787002a 0x15343d0850b0eca 0x167c0f4851f0506))) (q (q (w 0x1a6c1e4868f0e26 0x243be82df001a 0x8400380030e5a 0x1df418a855b0d02) (w 0xe34080070006 0xd4010400983de 0x1a3c340802b09b2 0x1c00180110eca)) (q (w 0xe004872d013a 0x5ac396868101fa 0x1a0400180ff0efa 0x22cc003c5010007) (w 0x2400380c28013 0xb4a003c67f0006 0xc003806b0012 0x88c035844c8013)))))) (q (q (q (q (q (w 0xc00485010862 0x21340014007800e 0x19a404a80228013 0x2600180070012) (w 0x643268101030d 0x19dc091867100a6 0x3c282850302ce 0x1c26d829f0012)) (q (w 0x294066400d8006 0x19dc338850102ba 0xa7c24e85050cea 0x4c33b400f89b6) (w 0x19c41e185030a5a 0x3400785050cea 0x1c26d8003053e 0xa004c6690012))) (q (q (w 0xf2004c0090016 0xa2005c4db0a9a 0x1ac025400d8796 0x7f4179400f8ab6) (w 0x214439185010e5e 0x1c8438e850302ba 0x1414178806b0e36 0x2a006c00d001e)) (q (w 0x2e2ad800d05de 0x1bf4349828300a1 0x1c8c11c87df08e2 0x140c45880e50e3a) (w 0x7c39287210022 0x3400582f100d6 0xe00180070012 0x6143b7400780e2)))) (q (q (q (w 0x106a004c54f0006 0x1e004872d000e 0x22cc16440098a02 0x1ac393400b8012) (w 0x1ac397400d8cf6 0x1ac391400f8d06 0xc1400540118cee 0xc740034013800e)) (q (w 0x5e0448672802b 0x19fa005c0150015 0x1c005872b00d6 0x2c2a780128017) (w 0x19bc035871a8017 0x1a4c035865c8027 0x662828006802b 0x6e200dc29f08c5))) (q (q (w 0x3a004c0070012 0x3e003854d0a02 0x51c0dc401d8ab6 0x1c00e80190092) (w 0x8628180068033 0x84a011c0fb056d 0x25c0118667008a 0x19a401086770192)) (q (w 0x19e400c80170f5e 0xc00e800501ca 0x3d4003801f0016 0x7e00180170032) (w 0x182c309813f009d 0xfd403e808502b6 0xacc09181b5087e 0x8400881e50082))))) (q (q (q (q (w 0x340b3852108f2 0x5c00c806f000e 0x74002801f02ba 0x3d400b400d8006) (w 0x3600c800d0006 0x136c006829f085d 0x6403780070016 0x6a008c003002e)) (q (w 0x2c00384db001a 0x64001801700de 0x7a414d81688037 0x4c07882870dfa) (w 0xc00b801900de 0x10c426d800d053e 0x1c00880e502ba 0x1bc2a7801b0016))) (q (q (w 0x3600180170032 0xeac008c5050091 0x2c26d8669053e 0x1c0068003002e) (w 0x641d380288033 0x6e003800b001a 0x151a008c011000d 0x15e4325839908a6)) (q (w 0x16f42e085c30d72 0x108405182830402 0x1bf409e80f9002a 0x14bc00988b1050e) (w 0x4403783730756 0x6c007800502ba 0x59c290800d0016 0x640358003002e)))) (q (q (w 0x400e8009000e 0x4d2002c2e70007 0xc03d40078006 0x2600286808007) (w 0x1e000854f000d 0x2400180050e59 0x70002 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h63 h64 h80 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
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
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2657717 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1362,Z2365,Z3756⟩,⟨Z477,(R u63 Z1571 63),Z2661,(R Z3937 u12 12)⟩,⟨(R u80 Z817 80),Z1844,(R u122 (R u121 Z2973 121) 122),Z4052⟩,⟨(R u85 Z1060 85),(R Z2138 u58 58),Z3341,Z4141⟩⟩,⟨⟨Z61,Z1401,(R u63 Z2401 63),Z3813⟩,⟨Z530,(R Z1654 u128 128),Z2688,Z3982⟩,⟨Z897,(R u101 Z1894 101),(R u57 Z3013 57),Z4070⟩,⟨(R u85 Z1112 85),(R (R Z2219 u105 105) u123 123),Z3514,Z4165⟩⟩,⟨⟨(R u65 Z117 65),Z1437,Z2511,Z3875⟩,⟨(R u80 Z596 80),Z1753,Z2793,Z4002⟩,⟨Z954,Z1958,(R u122 Z3203 122),Z4096⟩,⟨(R u85 Z1168 85),Z2254,Z3578,(R u85 Z1168 85)⟩⟩,⟨⟨Z262,Z1512,(R (R Z2642 u113 113) u123 123),(R Z3921 u12 12)⟩,⟨(R Z697 u16 16),Z1800,Z2897,Z4026⟩,⟨Z1011,Z2043,(R u64 Z3279 64),Z4119⟩,⟨Z1223,(R u101 Z2304 101),Z3661,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1366,Z2371,Z3774⟩,⟨Z489,Z1584,Z2667,Z3946⟩,⟨(R u80 Z821 80),Z1855,(R u122 (R u121 Z2977 121) 122),Z4056⟩,⟨(R u85 Z1068 85),(R Z2142 u58 58),Z3451,Z4146⟩⟩,⟨⟨(R u65 Z65 65),Z1409,Z2421,Z3833⟩,⟨Z541,(R u37 (R u1 Z1678 1) 37),Z2693,Z3986⟩,⟨Z903,(R u101 Z1901 101),(R Z3076 u58 58),Z4074⟩,⟨(R u21 Z1131 21),Z2224,Z3524,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1449 21),(R Z2562 u58 58),Z3881⟩,⟨Z619,Z1763,Z2804,Z4009⟩,⟨Z967,(R u101 Z1985 101),(R u64 (R u63 Z3265 63) 64),Z4100⟩,⟨Z1189,Z2258,Z3615,Z1189⟩⟩,⟨⟨Z309,Z1519,Z2647,(R Z3925 u12 12)⟩,⟨(R Z747 u16 16),Z1813,(R Z2909 u128 128),Z4032⟩,⟨Z1015,Z2051,(R u64 Z3283 64),Z4124⟩,⟨(R u57 Z1239 57),Z2335,Z3707,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1389 u89 89) u123 123),Z2377,Z3780⟩,⟨Z508,Z1606,Z2678,Z3959⟩,⟨(R u21 (R u1 Z836 1) 21),Z1869,(R u122 (R u121 Z2982 121) 122),Z4061⟩,⟨(R u21 Z1080 21),Z2177,Z3460,Z4152⟩⟩,⟨⟨(R u65 Z71 65),Z1426,Z2435,Z3858⟩,⟨Z546,Z1723,(R u37 (R u21 Z2716 21) 37),Z3993⟩,⟨Z931,(R u37 Z1911 37),(R u57 Z3111 57),Z4084⟩,⟨(R u21 Z1142 21),Z2231,Z3564,(R u21 Z1142 21)⟩⟩,⟨⟨Z153,(R u85 Z1481 85),Z2594,Z3905⟩,⟨Z654,Z1773,Z2829,Z4013⟩,⟨Z980,Z2011,(R u64 (R u63 Z3269 63) 64),Z4106⟩,⟨Z1200,Z2263,Z3635,Z1200⟩⟩,⟨⟨(R u65 Z437 65),Z1542,Z2651,(R Z3929 u12 12)⟩,⟨(R u80 Z804 80),Z1821,(R u57 Z2922 57),Z4041⟩,⟨Z1024,Z2060,Z3321,Z4131⟩,⟨Z1288,Z2341,Z3713,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1394,(R u63 Z2392 63),Z3786⟩,⟨Z524,(R u80 Z1640 80),Z2682,Z3977⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),(R u57 Z3003 57),Z4066⟩,⟨(R u85 Z1103 85),Z2196,Z3505,Z4158⟩⟩,⟨⟨(R u1 Z102 1),Z1430,(R u80 Z2474 80),Z3863⟩,⟨Z558,Z1732,Z2753,Z3998⟩,⟨Z941,(R u101 Z1936 101),(R u57 Z3124 57),Z4088⟩,⟨(R u85 Z1156 85),Z2240,Z3570,(R u85 Z1156 85)⟩⟩,⟨⟨Z192,Z1501,Z2618,Z3916⟩,⟨(R Z668 u69 69),Z1788,(R Z2858 u127 127),Z4019⟩,⟨Z989,Z2028,(R u64 (R u63 Z3273 63) 64),Z4111⟩,⟨Z1215,Z2268,Z3652,Z1215⟩⟩,⟨⟨Z465,Z1559,Z2657,(R Z3933 u12 12)⟩,⟨(R u80 Z810 80),Z1839,(R u57 Z2926 57),Z4047⟩,⟨Z1040,(R u57 Z2076 57),Z3328,Z4136⟩,⟨(R Z1312 u58 58),Z2348,Z3721,(R Z1312 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1363,Z2366,Z3758⟩,⟨Z478,(R u63 Z1572 63),Z2662,(R Z3938 u12 12)⟩,⟨(R u80 Z818 80),Z1845,(R u122 (R u121 Z2974 121) 122),Z4053⟩,⟨(R u85 Z1061 85),Z2139,Z3410,Z4143⟩⟩,⟨⟨(R u65 Z62 65),Z1403,Z2409,Z3817⟩,⟨Z531,(R u37 (R u1 Z1666 1) 37),Z2690,Z3983⟩,⟨Z898,(R u101 Z1895 101),(R u57 Z3014 57),Z4071⟩,⟨Z1128,(R (R Z2220 u105 105) u123 123),Z3515,Z1128⟩⟩,⟨⟨(R u65 Z118 65),Z1438,Z2541,Z3876⟩,⟨(R u80 Z597 80),Z1754,Z2794,Z4003⟩,⟨Z956,(R u37 Z1959 37),(R (R Z3208 u125 125) u128 128),Z4097⟩,⟨(R u85 Z1170 85),Z2255,Z3579,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z297 u69 69),Z1513,(R Z2643 u113 113),(R Z3922 u12 12)⟩,⟨(R u80 Z698 80),Z1801,Z2901,Z4029⟩,⟨Z1012,Z2045,(R u64 Z3280 64),Z4120⟩,⟨Z1226,(R (R Z2325 u105 105) u125 125),Z3665,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1375,Z2372,Z3775⟩,⟨Z492,Z1585,Z2674,Z3952⟩,⟨(R u80 Z822 80),Z1865,(R u122 (R u121 Z2978 121) 122),Z4057⟩,⟨(R u85 Z1069 85),(R Z2143 u58 58),Z3454,Z4149⟩⟩,⟨⟨(R u65 Z67 65),Z1412,Z2426,Z3835⟩,⟨Z542,(R u101 (R u65 Z1692 65) 101),Z2695,Z3987⟩,⟨Z906,(R u101 (R Z1904 u69 69) 101),(R u122 Z3092 122),Z4075⟩,⟨(R u21 Z1133 21),Z2225,Z3540,(R u21 Z1133 21)⟩⟩,⟨⟨Z141,(R u21 Z1456 21),(R Z2563 u58 58),Z3886⟩,⟨Z621,Z1765,Z2806,Z4010⟩,⟨Z970,(R u101 Z1987 101),(R u64 (R u63 Z3266 63) 64),Z4103⟩,⟨Z1193,Z2259,Z3616,Z1193⟩⟩,⟨⟨(R u1 Z408 1),Z1530,Z2648,(R Z3926 u12 12)⟩,⟨(R Z748 u16 16),Z1814,(R Z2910 u128 128),Z4035⟩,⟨Z1019,Z2054,Z3317,Z4128⟩,⟨(R u57 Z1242 57),Z2336,Z3708,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1390 u89 89) u123 123),Z2382,Z3782⟩,⟨Z510,(R u64 Z1621 64),Z2679,Z3966⟩,⟨(R u21 (R u1 Z842 1) 21),Z1870,(R u63 (R u57 Z3000 57) 63),Z4062⟩,⟨(R u21 Z1081 21),Z2191,Z3467,Z4155⟩⟩,⟨⟨Z87,Z1427,(R Z2457 u16 16),Z3859⟩,⟨Z547,Z1726,(R u37 (R u21 Z2719 21) 37),Z3994⟩,⟨Z933,(R u37 Z1913 37),(R u57 Z3112 57),Z4085⟩,⟨(R u21 Z1143 21),Z2234,Z3566,(R u21 Z1143 21)⟩⟩,⟨⟨Z160,(R u85 Z1487 85),Z2606,Z3909⟩,⟨Z663,Z1774,Z2838,Z4014⟩,⟨Z983,Z2016,(R u64 (R u63 Z3270 63) 64),Z4107⟩,⟨Z1201,Z2264,Z3639,Z1201⟩⟩,⟨⟨(R u65 Z443 65),Z1547,Z2652,(R Z3930 u12 12)⟩,⟨(R u80 Z806 80),Z1822,(R u57 Z2923 57),Z4042⟩,⟨Z1036,(R u57 Z2067 57),Z3322,Z4133⟩,⟨Z1296,Z2342,Z3715,Z1296⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1395,(R u63 Z2394 63),Z3789⟩,⟨Z525,(R u80 Z1644 80),Z2683,Z3978⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),(R u63 (R u57 Z3010 57) 63),Z4067⟩,⟨(R u85 Z1104 85),Z2205,Z3508,Z4159⟩⟩,⟨⟨(R u1 Z103 1),Z1432,(R u80 Z2476 80),Z3864⟩,⟨Z559,Z1734,Z2764,Z3999⟩,⟨Z944,(R u101 Z1937 101),Z3158,Z4089⟩,⟨(R u85 Z1157 85),Z2250,Z3572,(R u85 Z1157 85)⟩⟩,⟨⟨Z193,Z1506,Z2630,(R Z3918 u12 12)⟩,⟨Z671,Z1796,Z2859,Z4020⟩,⟨Z992,Z2029,(R u64 (R u63 Z3274 63) 64),Z4112⟩,⟨Z1217,Z2269,Z3653,Z1217⟩⟩,⟨⟨Z466,(R u63 Z1560 63),Z2658,(R Z3934 u12 12)⟩,⟨(R u80 Z813 80),Z1841,(R u57 Z2927 57),Z4048⟩,⟨Z1041,(R u57 Z2083 57),Z3337,Z4137⟩,⟨(R Z1313 u58 58),Z2356,Z3722,(R Z1313 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1364,Z2367,Z3759⟩,⟨Z479,(R u63 Z1573 63),Z2663,Z3940⟩,⟨(R u80 Z819 80),Z1851,(R u122 (R u121 Z2975 121) 122),Z4054⟩,⟨(R u85 Z1062 85),(R Z2140 u58 58),Z3412,Z4144⟩⟩,⟨⟨(R u65 Z63 65),Z1405,Z2413,Z3825⟩,⟨Z532,(R u37 (R u1 Z1672 1) 37),Z2691,Z3984⟩,⟨Z899,(R u101 Z1896 101),(R u57 Z3015 57),Z4072⟩,⟨Z1129,(R (R Z2222 u105 105) u123 123),Z3517,Z1129⟩⟩,⟨⟨(R u65 Z128 65),Z1439,Z2548,Z3877⟩,⟨(R u80 Z598 80),Z1759,Z2795,Z4004⟩,⟨Z957,(R u37 Z1961 37),(R u64 (R u63 Z3215 63) 64),Z4098⟩,⟨Z1182,Z2256,Z3591,Z1182⟩⟩,⟨⟨Z305,Z1517,(R (R Z2644 u113 113) u123 123),(R Z3923 u12 12)⟩,⟨(R u80 Z700 80),Z1808,(R Z2906 u128 128),Z4030⟩,⟨Z1013,Z2048,(R u64 Z3281 64),Z4121⟩,⟨Z1228,Z2329,Z3668,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1384,Z2373,Z3776⟩,⟨Z500,(R Z1603 u127 127),Z2675,Z3957⟩,⟨(R u80 Z823 80),Z1866,(R u122 (R u121 Z2979 121) 122),Z4058⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2165 u105 105),Z3456,Z4150⟩⟩,⟨⟨(R u65 Z69 65),Z1421,(R Z2432 u127 127),Z3841⟩,⟨Z544,(R u101 (R u65 Z1698 65) 101),Z2700,Z3988⟩,⟨Z921,Z1905,(R (R Z3103 u123 123) u128 128),Z4076⟩,⟨(R u21 Z1140 21),Z2226,Z3545,(R u21 Z1140 21)⟩⟩,⟨⟨Z147,Z1470,(R Z2565 u58 58),(R Z3895 u12 12)⟩,⟨Z622,Z1770,(R u63 Z2811 63),Z4011⟩,⟨Z971,(R u101 Z1995 101),(R u64 (R u63 Z3267 63) 64),Z4104⟩,⟨Z1195,Z2260,Z3620,Z1195⟩⟩,⟨⟨Z429,Z1539,Z2649,(R Z3927 u12 12)⟩,⟨(R Z749 u16 16),Z1817,(R Z2911 u128 128),Z4036⟩,⟨Z1020,Z2055,Z3318,Z4129⟩,⟨(R u57 Z1245 57),Z2339,Z3710,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1391 u89 89) u123 123),(R u63 Z2388 63),Z3783⟩,⟨Z511,(R Z1627 u16 16),Z2680,Z3972⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1879 37),(R u57 Z3001 57),Z4063⟩,⟨(R u21 Z1083 21),Z2193,Z3488,Z4156⟩⟩,⟨⟨(R u1 Z90 1),Z1428,(R u80 Z2465 80),Z3861⟩,⟨Z548,Z1727,(R u101 (R u85 Z2736 85) 101),Z3995⟩,⟨Z934,(R u101 Z1932 101),(R u63 (R u57 Z3117 57) 63),Z4086⟩,⟨(R u21 Z1144 21),Z2235,Z3568,(R u21 Z1144 21)⟩⟩,⟨⟨Z182,(R (R Z1496 u89 89) u125 125),Z2615,Z3913⟩,⟨(R Z665 u69 69),Z1782,Z2839,Z4017⟩,⟨Z985,Z2022,(R u64 (R u63 Z3271 63) 64),Z4109⟩,⟨Z1206,Z2266,Z3641,Z1206⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z1553,Z2655,(R Z3931 u12 12)⟩,⟨(R u80 Z807 80),Z1824,(R u57 Z2924 57),Z4045⟩,⟨Z1037,(R u57 Z2070 57),Z3325,Z4134⟩,⟨(R Z1310 u58 58),Z2346,Z3716,(R Z1310 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1396,Z2395,Z3792⟩,⟨Z528,(R u80 Z1646 80),Z2684,Z3979⟩,⟨Z883,(R u101 Z1891 101),(R u63 (R u57 Z3011 57) 63),Z4068⟩,⟨(R u85 Z1109 85),(R (R Z2217 u105 105) u123 123),Z3509,Z4162⟩⟩,⟨⟨(R u1 Z104 1),Z1433,(R Z2482 u128 128),Z3866⟩,⟨(R u80 Z592 80),Z1735,Z2777,Z4000⟩,⟨Z945,(R u101 Z1940 101),Z3166,Z4090⟩,⟨(R u85 Z1159 85),Z2251,Z3574,(R u85 Z1159 85)⟩⟩,⟨⟨Z258,Z1507,Z2639,(R Z3919 u12 12)⟩,⟨Z677,Z1797,Z2863,Z4022⟩,⟨Z997,Z2031,(R u64 Z3276 64),Z4114⟩,⟨Z1219,(R u37 Z2284 37),Z3656,Z1219⟩⟩,⟨⟨Z469,(R u63 Z1563 63),Z2659,(R Z3935 u12 12)⟩,⟨(R u80 Z815 80),Z1842,(R u57 Z2928 57),Z4050⟩,⟨(R u21 Z1050 21),Z2117,Z3338,Z4138⟩,⟨(R Z1314 u58 58),Z2358,Z3724,(R Z1314 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1365,Z2369,Z3763⟩,⟨(R Z481 u12 12),Z1580,Z2664,Z3941⟩,⟨(R u80 Z820 80),Z1853,(R u122 (R u121 Z2976 121) 122),Z4055⟩,⟨(R u85 Z1066 85),(R Z2141 u58 58),Z3424,Z4145⟩⟩,⟨⟨(R u65 Z64 65),Z1407,Z2415,Z3830⟩,⟨(R Z533 u12 12),(R u37 (R u1 Z1677 1) 37),Z2692,Z3985⟩,⟨Z901,(R u101 Z1898 101),Z3052,Z4073⟩,⟨(R u21 Z1130 21),Z2223,Z3521,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1440,Z2551,Z3880⟩,⟨Z615,Z1761,Z2802,Z4008⟩,⟨Z962,(R u37 Z1970 37),(R u63 Z3237 63),Z4099⟩,⟨Z1187,Z2257,Z3614,Z1187⟩⟩,⟨⟨Z308,Z1518,(R (R Z2646 u113 113) u123 123),(R Z3924 u12 12)⟩,⟨Z724,Z1811,(R Z2907 u128 128),Z4031⟩,⟨Z1014,Z2049,(R u64 Z3282 64),Z4122⟩,⟨Z1229,Z2330,Z3670,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1388 u89 89),Z2375,Z3778⟩,⟨Z506,(R Z1605 u127 127),Z2677,Z3958⟩,⟨(R u80 Z824 80),Z1868,(R u122 (R u121 Z2980 121) 122),Z4060⟩,⟨(R u21 Z1078 21),Z2170,Z3458,Z4151⟩⟩,⟨⟨(R u65 Z70 65),Z1425,(R Z2434 u127 127),Z3854⟩,⟨Z545,Z1712,(R u37 (R u21 Z2710 21) 37),Z3992⟩,⟨Z925,(R u37 Z1910 37),(R u63 (R u57 Z3106 57) 63),Z4077⟩,⟨(R u21 Z1141 21),Z2229,Z3563,(R u21 Z1141 21)⟩⟩,⟨⟨Z151,(R u85 Z1475 85),(R Z2567 u58 58),Z3899⟩,⟨Z651,Z1771,(R u63 Z2824 63),Z4012⟩,⟨Z972,(R u101 Z1996 101),(R u64 (R u63 Z3268 63) 64),Z4105⟩,⟨Z1199,Z2261,Z3632,Z1199⟩⟩,⟨⟨(R u65 Z434 65),Z1541,Z2650,(R Z3928 u12 12)⟩,⟨(R u80 Z751 80),Z1818,(R u57 Z2920 57),Z4038⟩,⟨Z1022,Z2057,Z3319,Z4130⟩,⟨(R u57 Z1248 57),Z2340,Z3712,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1393 u89 89) u123 123),Z2389,Z3784⟩,⟨Z512,(R u80 Z1635 80),Z2681,Z3976⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z3002 57),Z4065⟩,⟨(R u21 Z1085 21),Z2194,Z3500,Z4157⟩⟩,⟨⟨(R u1 Z92 1),Z1429,(R u80 Z2470 80),Z3862⟩,⟨Z554,Z1729,(R u101 (R u85 Z2742 85) 101),Z3997⟩,⟨Z936,(R u101 Z1934 101),(R u63 (R u57 Z3118 57) 63),Z4087⟩,⟨Z1154,Z2237,Z3569,Z1154⟩⟩,⟨⟨Z187,Z1500,Z2616,Z3915⟩,⟨(R Z666 u69 69),Z1785,(R Z2856 u127 127),Z4018⟩,⟨Z988,Z2026,(R u64 (R u63 Z3272 63) 64),Z4110⟩,⟨Z1213,Z2267,Z3651,Z1213⟩⟩,⟨⟨Z459,Z1558,Z2656,(R Z3932 u12 12)⟩,⟨(R u80 Z809 80),Z1830,(R u57 Z2925 57),Z4046⟩,⟨Z1039,(R u57 Z2074 57),Z3327,Z4135⟩,⟨(R Z1311 u58 58),Z2347,Z3718,(R Z1311 u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1398,(R u63 Z2399 63),Z3810⟩,⟨Z529,(R u80 Z1649 80),Z2685,Z3981⟩,⟨Z894,(R u101 Z1892 101),(R u63 (R u57 Z3012 57) 63),Z4069⟩,⟨(R u85 Z1111 85),(R Z2218 u105 105),Z3512,Z4163⟩⟩,⟨⟨(R u65 Z116 65),Z1434,(R u57 Z2490 57),Z3868⟩,⟨Z593,Z1749,Z2790,Z4001⟩,⟨Z946,(R u101 Z1941 101),(R Z3183 u58 58),Z4095⟩,⟨(R u85 Z1166 85),Z2253,Z3577,(R u85 Z1166 85)⟩⟩,⟨⟨Z261,Z1511,(R (R Z2641 u113 113) u123 123),(R Z3920 u12 12)⟩,⟨(R Z694 u16 16),Z1799,Z2888,Z4025⟩,⟨Z1000,Z2042,(R u64 Z3278 64),Z4115⟩,⟨Z1221,Z2299,Z3658,Z1221⟩⟩,⟨⟨Z476,(R u63 Z1566 63),Z2660,(R Z3936 u12 12)⟩,⟨(R u80 Z816 80),Z1843,(R (R u57 Z2929 57) u58 58),Z4051⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2135,Z3339,Z4139⟩,⟨Z1341,Z2361,Z3733,Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
