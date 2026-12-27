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
private def s2687892 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 56628540137479) (lf 15301640227) (lf 56628540137479) (lf 56628540137479)) (lf 1614019) (lf 105181121531399715726917660)) (node (node (lf 110512261111941) (lf 3473717) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315234829) (lf 126456722931776) (lf 7315234829) (lf 7315234829)) (lf 119310502125765) (lf 1062977070777794724)) (node (node (lf 5838659603) (lf 3514795) (lf 5838659603) (lf 5838659603)) (node (lf 11363446580124630417428) (lf 15772450916) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14966972615) (lf 876643)) (node (node (lf 14832345229) (lf 123154966773776) (lf 14832345229) (lf 14832345229)) (lf 35738221977629) (lf 122609976533143) (lf 2072757))) (node (node (node (lf 2483101701) (lf 3375377) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 13087604776) (lf 31338833174565) (lf 31338833174565)) (lf 117111478853765) (lf 1826911)) (node (node (lf 43432789811215) (lf 3440961) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449468967) (lf 15435874371) (lf 7449468967) (lf 7449468967)) (lf 647245) (lf 62129454243941)) (node (node (lf 100615985488007) (lf 3539303) (lf 100615985488007) (lf 100615985488007)) (node (lf 104465954168982) (lf 138555109113976) (lf 104465954168982) (lf 104465954168982)) (lf 101553901283135817486237712) (lf 139104396091565)) (node (node (lf 8191210140077751713934) (lf 109961632350236) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139101174472877) (lf 8120901719) (lf 8121147497))) (node (node (node (lf 13221666949) (lf 3490077) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289447) (lf 109963242962996) (lf 128104984289447) (lf 128104984289447)) (lf 56630687883271) (lf 123710025162959)) (node (node (lf 3422740499) (lf 3490121) (lf 3422740499) (lf 3422740499)) (node (lf 35737416622097) (lf 126457259802696) (lf 35737416622097) (lf 35737416622097)) (lf 1053962173398220994) (lf 66528037642313)) (node (node (lf 10330573028832359645192) (lf 3408249) (lf 10330573028832359645192) (lf 10330573028832359645192)) (lf 8120639541) (lf 132506252353681) (lf 1080995317913796814)) (node (node (lf 811043) (lf 10603749406) (lf 811043) (lf 811043)) (lf 4228341815) (lf 123709622493385) (lf 8389501021))) (node (node (node (lf 1122313) (lf 3506473) (lf 1122313) (lf 1122313)) (node (lf 1433773) (lf 117659958689846) (lf 1433773) (lf 1433773)) (lf 1646665) (lf 6913040483)) (node (node (lf 5704687637) (lf 3473749) (lf 5704687637) (lf 5704687637)) (node (lf 132504104607913) (lf 125358687682646) (lf 132504104607913) (lf 132504104607913)) (lf 13758931085) (lf 132506789388457)) (node (node (lf 120409073868947) (lf 3441023) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 12544200348022960848916) (lf 974947)) (node (node (lf 125905692598437) (lf 12080930868) (lf 125905692598437) (lf 125905692598437)) (lf 1581121) (lf 14832853147) (lf 1024097)))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 1335403) (lf 100617059377319) (lf 100617059377319)) (lf 55530505183301) (lf 123709890977949)) (node (node (lf 900812294115631238) (lf 3408183) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12684992677) (lf 136352327729216) (lf 12684992677) (lf 12684992677)) (lf 119310502125705) (lf 108203214782563847118798886)) (node (node (lf 3691175943) (lf 3342691) (lf 3691175943) (lf 3691175943)) (node (lf 846777897163456660) (lf 15772467302) (lf 846777897163456660) (lf 846777897163456660)) (lf 8781650092566125265038) (lf 1941613)) (node (node (lf 34636696870935) (lf 131951059927056) (lf 34636696870935) (lf 34636696870935)) (lf 68723570810909) (lf 118761685827734) (lf 1135043460841767092))) (node (node (node (lf 2483200005) (lf 3277079) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061861) (lf 123156577386536) (lf 31339370061861) (lf 31339370061861)) (lf 7822338331541218279556) (lf 53332690001951)) (node (node (lf 927837191354310790) (lf 3178821) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 91277957943850287122137102) (lf 1597547) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 745551) (lf 66528037642343)) (node (node (lf 819742003734659206) (lf 3342701) (lf 819742003734659206) (lf 819742003734659206)) (lf 35737953558581) (lf 132506252353743) (lf 139104127393965)) (node (node (lf 12953313425) (lf 125354795368476) (lf 12953313425) (lf 12953313425)) (lf 139100905906333) (lf 66526426865737) (lf 16712016057))) (node (node (node (lf 2617319431) (lf 3440927) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289417) (lf 125356405981236) (lf 128104984289417) (lf 128104984289417)) (lf 118211393167559) (lf 122609976598687)) (node (node (lf 10403111059) (lf 3244363) (lf 10403111059) (lf 10403111059)) (node (lf 35737416572945) (lf 136352864600136) (lf 35737416572945) (lf 35737416572945)) (lf 7315529805) (lf 132506789404901)) (node (node (lf 17044376608787) (lf 3539321) (lf 17044376608787) (lf 17044376608787)) (lf 94300641436780481776877608) (lf 6107603027) (lf 62129856946225)) (node (node (lf 29140078370853) (lf 117658348077086) (lf 29140078370853) (lf 29140078370853)) (lf 4228309023) (lf 1008925627905638600) (lf 14020088513050138345532))) (node (node (node (lf 1140924421) (lf 3244331) (lf 1140924421) (lf 1140924421)) (node (lf 1433763) (lf 12214689846) (lf 1433763) (lf 1433763)) (lf 57729259986953) (lf 59930162520133)) (node (node (lf 46732801122309) (lf 3408215) (lf 46732801122309) (lf 46732801122309)) (node (lf 8855234388183685070992) (lf 131955757547606) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8707854109071898083468) (lf 136905372803273)) (node (node (lf 981886983952621714) (lf 85771570872336) (lf 981886983952621714) (lf 981886983952621714)) (lf 3959840795) (lf 990910679573102740) (lf 1007699)) (node (node (lf 99517413499013) (lf 12886237248) (lf 99517413499013) (lf 99517413499013)) (lf 12953575609) (lf 53332555817045) (lf 991297)))) (node (node (node (node (lf 1335431) (lf 3391749) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 16643981347) (lf 127005875314855) (lf 127005875314855)) (lf 55531042086981) (lf 123709890928797)) (node (node (lf 24740957921293) (lf 3522871) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488437388) (lf 14227767363) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 128106595131529) (lf 128108608413863)) (node (node (lf 47832446984211) (lf 3457381) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730989123407855638) (lf 16107044971) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 53331750412305) (lf 68726792429645)) (node (node (lf 10551960982613777399830) (lf 10469269532) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 106115557187741) (lf 48934106603593) (lf 8121147447))) (node (node (node (lf 9463472261) (lf 3473689) (lf 9463472261) (lf 9463472261)) (node (lf 57728186064937) (lf 15771959336) (lf 57728186064937) (lf 57728186064937)) (lf 1630279) (lf 52232909938719)) (node (node (lf 10035389090457605750792) (lf 3342661) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12819226791) (lf 16643981379) (lf 12819226791) (lf 12819226791)) (lf 1679555) (lf 66527500754985)) (node (node (lf 963870386419851398) (lf 3482023) (lf 963870386419851398) (lf 963870386419851398)) (lf 4362543159) (lf 132505178579145) (lf 7584211047)) (node (node (lf 15100780689) (lf 136349911810076) (lf 15100780689) (lf 15100780689)) (lf 35738356244535) (lf 8120967257) (lf 8389615707))) (node (node (node (lf 4764917767) (lf 3227941) (lf 4764917767) (lf 4764917767)) (node (lf 8560081976655523119240) (lf 131953475846196) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007083520135) (lf 12986944728738600517712)) (node (node (lf 3556941843) (lf 3440975) (lf 3556941843) (lf 3556941843)) (node (lf 106114751783081) (lf 125358553464916) (lf 106114751783081) (lf 106114751783081)) (lf 5167947789) (lf 136905372803303)) (node (node (lf 10404369013426501148690) (lf 3391869) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 136902151184567) (lf 6107586579) (lf 132507057856721)) (node (node (lf 55528088969221) (lf 10604077086) (lf 55528088969221) (lf 55528088969221)) (lf 106115691372719) (lf 6376104027) (lf 1007711))) (node (node (node (lf 2751602697) (lf 3408175) (lf 2751602697) (lf 2751602697)) (node (lf 1053944579064430754) (lf 138550679928886) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 57729796874249) (lf 57731139018789)) (node (node (lf 117108525670533) (lf 3539287) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959873587) (lf 126458870415456) (lf 3959873587) (lf 3959873587)) (lf 7449747535) (lf 9150666052579048063176)) (node (node (lf 10478164980977407000588) (lf 98965710602256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12819325083) (lf 103367511432038939215151174) (lf 679987)) (node (node (lf 8412526040113556504708) (lf 13422362659) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12953559217) (lf 53332555767885) (lf 8389599329)))) (node (node (node (node (lf 873787397950718084) (lf 3547567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 98967321215016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 117111747322053) (lf 121510330736797)) (node (node (lf 918828892453707908) (lf 3309885) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719375) (lf 15033172035) (lf 3288719375) (lf 3288719375)) (lf 8560226109437932765320) (lf 1071984270166769830)) (node (node (lf 84023517546408279781031942) (lf 3408231) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 16912449643) (lf 101717107859607) (lf 101717107859607)) (lf 53331750363153) (lf 139104396091621)) (node (node (lf 10671579287) (lf 100066027552796) (lf 10671579287) (lf 10671579287)) (lf 106115557138605) (lf 66526963769431) (lf 7986798679))) (node (node (node (lf 10000375941) (lf 3277083) (lf 10000375941) (lf 10000375941)) (node (lf 89464347826474012186542088) (lf 100067638165556) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56630687899719) (lf 6376054815)) (node (node (lf 7674638247921714299016) (lf 3375433) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1450033) (lf 116561655005256) (lf 1450033) (lf 1450033)) (lf 1794255) (lf 62129454227497)) (node (node (lf 3825377289) (lf 3506547) (lf 3825377289) (lf 3825377289)) (lf 35737953542185) (lf 132505178579089) (lf 110620845065368920025317422)) (node (node (lf 123155906789520) (lf 92369580261406) (lf 123155906789520) (lf 123155906789520)) (lf 4362592311) (lf 136903762043093) (lf 8389615709))) (node (node (node (lf 13355786375) (lf 3309863) (lf 13355786375) (lf 13355786375)) (node (lf 483373) (lf 12214362166) (lf 483373) (lf 483373)) (lf 7896134315035445444742) (lf 15101305049)) (node (node (lf 3557007381) (lf 3293521) (lf 3557007381) (lf 3557007381)) (node (lf 132503030833321) (lf 131955623329876) (lf 132503030833321) (lf 132503030833321)) (lf 14832771277) (lf 136904835915945)) (node (node (lf 120407060603027) (lf 3539325) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280873) (lf 51132995510293) (lf 8892402629997261095088)) (node (node (lf 88255274378863047984037892) (lf 138549069316126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 864796144299327646) (lf 6376087579) (lf 7449862207))) (node (node (node (lf 92918464454791) (lf 3309875) (lf 92918464454791) (lf 92918464454791)) (node (lf 4094009381) (lf 116561118134336) (lf 4094009381) (lf 4094009381)) (lf 99135754527523827993837576) (lf 13134550210374361710628)) (node (node (lf 954862087519248516) (lf 3342685) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 29140480991253) (lf 136354475212896) (lf 29140480991253) (lf 29140480991253)) (lf 100949364644900102929432590) (lf 9150666052578913616040)) (node (node (lf 12684861595) (lf 13087408144) (lf 12684861595) (lf 12684861595)) (lf 33539064504349) (lf 103367511432038939215052822) (lf 2040021)) (node (node (lf 30239321546759) (lf 14362001443) (lf 30239321546759) (lf 30239321546759)) (lf 565315) (lf 68725987057693) (lf 8389402689))))) (node (node (node (node (node (lf 155655) (lf 3195139) (lf 155655) (lf 155655)) (node (lf 88858040197222780681601030) (lf 15302156388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1630403) (lf 105181121517887267174711324)) (node (node (lf 110512261177481) (lf 3506485) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686309) (lf 12885778496) (lf 11879686309) (lf 11879686309)) (lf 128106595147973) (lf 1892455)) (node (node (lf 2080563207) (lf 3539297) (lf 2080563207) (lf 2080563207)) (node (lf 11363464594523139899412) (lf 131956697071716) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040714439) (lf 1007723)) (node (node (lf 8117414155484147122316) (lf 125353990062096) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723839311925) (lf 122060287959238) (lf 1876181))) (node (node (node (lf 4630585349) (lf 3440913) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 109962437656616) (lf 22542605918217) (lf 22542605918217)) (lf 125908377247941) (lf 6510338139)) (node (node (lf 43433863667727) (lf 3506497) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228243471) (lf 15436636262) (lf 4228243471) (lf 4228243471)) (lf 630851) (lf 66527500755045)) (node (node (lf 118208171532423) (lf 3178861) (lf 118208171532423) (lf 118208171532423)) (lf 101167352037526) (lf 101553901350691461298487312) (lf 132507057627309)) (node (node (lf 10671595665) (lf 116558702215196) (lf 10671595665) (lf 10671595665)) (lf 139101174472861) (lf 53332287332425) (lf 8121032761))) (node (node (node (lf 13221798021) (lf 3522845) (lf 13221798021) (lf 13221798021)) (node (lf 101716168335497) (lf 116560312827956) (lf 101716168335497) (lf 101716168335497)) (lf 98530627489893313900199942) (lf 123710025162911)) (node (node (lf 82814444134824463330082835) (lf 3539273) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416605737) (lf 13422649416) (lf 35737416605737) (lf 35737416605737)) (lf 1679437) (lf 66528037642281)) (node (node (lf 1261056277933637640) (lf 3449251) (lf 1261056277933637640) (lf 1261056277933637640)) (lf 4362543145) (lf 8265082710607389065360) (lf 1080995317913600174)) (node (node (lf 1351843) (lf 13087522846) (lf 1351843) (lf 1351843)) (lf 4228341791) (lf 136904298930389) (lf 8389500989))) (node (node (node (lf 1140924423) (lf 3522857) (lf 1140924423) (lf 1140924423)) (node (lf 1417379) (lf 123157516910646) (lf 1417379) (lf 1417379)) (lf 44535120453701) (lf 106993846205060452603936802)) (node (node (lf 29139004465157) (lf 3490133) (lf 29139004465157) (lf 29139004465157)) (node (lf 132503030800529) (lf 126458199326806) (lf 132503030800529) (lf 132503030800529)) (lf 15906611405) (lf 136904835899593)) (node (node (lf 837756402579759250) (lf 3473791) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228358203) (lf 12544200349672429617172) (lf 974931)) (node (node (lf 99517145063557) (lf 12214255651) (lf 99517145063557) (lf 99517145063557)) (lf 11806208975238779568176) (lf 14967070875) (lf 1024065)))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 1925283) (lf 96218610196615) (lf 96218610196615)) (lf 55531042054213) (lf 139103053766813)) (node (node (lf 900812294115631236) (lf 3424567) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 15906218149) (lf 138551351017536) (lf 15906218149) (lf 15906218149)) (lf 128106595147913) (lf 108203214755541699262988326)) (node (node (lf 5838659591) (lf 3375461) (lf 5838659591) (lf 5838659591)) (node (lf 1499191) (lf 131956831289446) (lf 1499191) (lf 1499191)) (lf 1712209) (lf 68727060930661)) (node (node (lf 52228882915351) (lf 136349106503696) (lf 52228882915351) (lf 52228882915351)) (lf 68723570745373) (lf 122060220711062) (lf 991351))) (node (node (node (lf 4630683653) (lf 3375385) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 125355600674856) (lf 26940786647049) (lf 26940786647049)) (lf 8412634141899923931268) (lf 6510338127)) (node (node (lf 26939175837705) (lf 3227973) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879702695) (lf 1925315) (lf 11879702695) (lf 11879702695)) (lf 876635) (lf 62129454243913)) (node (node (lf 963857191810515078) (lf 3211631) (lf 963857191810515078) (lf 963857191810515078)) (lf 31339772813353) (lf 123709085573265) (lf 8855504637150434525356)) (node (node (lf 15100797073) (lf 126454307012636) (lf 15100797073) (lf 15100797073)) (lf 7084401006900703232156) (lf 5973385289) (lf 16711884985))) (node (node (node (lf 4764803079) (lf 3490079) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160329) (lf 126455917625396) (lf 128105521160329) (lf 128105521160329)) (lf 127007486189767) (lf 1008928926708908190)) (node (node (lf 84672462880915) (lf 3260747) (lf 84672462880915) (lf 84672462880915)) (node (lf 62126769446953) (lf 138551887888456) (lf 62126769446953) (lf 62126769446953)) (lf 5436448781) (lf 136904835916005)) (node (node (lf 32437673631771) (lf 3187075) (lf 32437673631771) (lf 32437673631771)) (lf 106115288719541) (lf 5704933395) (lf 132507192107241)) (node (node (lf 55528357437477) (lf 123155906297886) (lf 55528357437477) (lf 55528357437477)) (lf 4228243487) (lf 1117015867454570708) (lf 16980484317))) (node (node (node (lf 40133315338245) (lf 3260715) (lf 40133315338245) (lf 40133315338245)) (node (lf 1532079) (lf 15772074038) (lf 1532079) (lf 1532079)) (lf 48933703852101) (lf 59930162520101)) (node (node (lf 99516339626131) (lf 3424599) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 136353804124246) (lf 3691421747) (lf 3691421747)) (lf 1695823) (lf 136905372803241)) (node (node (lf 1286173) (lf 86871082516496) (lf 1286173) (lf 1286173)) (lf 8254873627) (lf 1761367) (lf 1007667)) (node (node (lf 8412526040113757855906) (lf 548899) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 12953575601) (lf 68725718605909) (lf 925793)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 127004935774343) (lf 16644333688) (lf 127004935774343) (lf 127004935774343)) (lf 55531042021381) (lf 139103322218701)) (node (node (lf 42333143965709) (lf 3309881) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 14228676692) (lf 1433647) (lf 1433647)) (lf 119311039013001) (lf 131407143297191)) (node (node (lf 47830836371463) (lf 3506533) (lf 47830836371463) (lf 47830836371463)) (node (lf 93696104703966975552176150) (lf 16108052592) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 53331750395977) (lf 68726792429613)) (node (node (lf 10551960982613777399822) (lf 10940022812) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 139101174472891) (lf 66526426882133) (lf 974951))) (node (node (node (lf 10000343173) (lf 3490073) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 131952670539816) (lf 57727649128457) (lf 57727649128457)) (lf 47834058006599) (lf 6376087583)) (node (node (lf 10035389090457605734408) (lf 3211591) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16040452263) (lf 16644595832) (lf 16040452263) (lf 16040452263)) (lf 1794253) (lf 57731273269289)) (node (node (lf 1543675913) (lf 3359091) (lf 1543675913) (lf 1543675913)) (lf 3825655849) (lf 114912724066449) (lf 7449927759)) (node (node (lf 15101075613) (lf 138548935098396) (lf 15101075613) (lf 15101075613)) (lf 4362592315) (lf 8120901705) (lf 8389615675))) (node (node (node (lf 4765048839) (lf 3309861) (lf 4765048839) (lf 4765048839)) (node (lf 8560118005452542083208) (lf 136351522422836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127008023109831) (lf 15101321437)) (node (node (lf 5704425491) (lf 3539279) (lf 5704425491) (lf 5704425491)) (node (lf 132503030849705) (lf 126458065109076) (lf 132503030849705) (lf 132503030849705)) (lf 7315628109) (lf 132506789404873)) (node (node (lf 87421711769747) (lf 3416479) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297257) (lf 1744981) (lf 132507057660081)) (node (node (lf 55528894341157) (lf 15771877406) (lf 55528894341157) (lf 55528894341157)) (lf 106115691372703) (lf 8255152219) (lf 909407))) (node (node (node (lf 4899086345) (lf 3457327) (lf 4899086345) (lf 4899086345)) (node (lf 1417261) (lf 12885450816) (lf 1417261) (lf 1417261)) (lf 99135754527527676485877828) (lf 59930162274341)) (node (node (lf 117110136283269) (lf 3359067) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691405331) (lf 15033262176) (lf 3691405331) (lf 3691405331)) (lf 6375989319) (lf 9150666052579048063144)) (node (node (lf 10478164998020038606868) (lf 100065222246416) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 104466222637210) (lf 103366625961301253300994070) (lf 13651140118577370775602)) (node (node (lf 1368103) (lf 13423108168) (lf 1368103) (lf 1368103)) (lf 12953526449) (lf 68725987057749) (lf 8389599297)))) (node (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 100066832859176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 125907840344261) (lf 139103053652125)) (node (node (lf 1171471) (lf 3350935) (lf 1171471) (lf 1171471)) (node (lf 7449485359) (lf 15033983072) (lf 7449485359) (lf 7449485359)) (lf 8560262138234951729288) (lf 127558852591782)) (node (node (lf 100615985488019) (lf 3424615) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 16913358972) (lf 105015642742935) (lf 105015642742935)) (lf 62127843385361) (lf 132507057823949)) (node (node (lf 14966579355) (lf 105563585773596) (lf 14966579355) (lf 14966579355)) (lf 106115557138589) (lf 6510288983) (lf 7986798647))) (node (node (node (lf 11074117765) (lf 3375389) (lf 11074117765) (lf 11074117765)) (node (lf 89464347826477860678582280) (lf 105565196386356) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 47833655336967) (lf 6375989279)) (node (node (lf 1204243) (lf 3408201) (lf 1204243) (lf 1204243)) (node (lf 35737416622121) (lf 117661166649416) (lf 35737416622121) (lf 35737416622121)) (lf 1925327) (lf 66527500738633)) (node (node (lf 1261038683465875464) (lf 3539315) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 4362543157) (lf 132506252353737) (lf 132507192058063)) (node (node (lf 303139) (lf 98966650126366) (lf 303139) (lf 303139)) (lf 4362592303) (lf 123709622509769) (lf 8389615677))) (node (node (node (lf 11208417415) (lf 3375401) (lf 11208417415) (lf 11208417415)) (node (lf 483375) (lf 13087719478) (lf 483375) (lf 483375)) (lf 8486430125394151096454) (lf 15101305041)) (node (node (lf 5704491029) (lf 3375445) (lf 5704491029) (lf 5704491029)) (node (lf 132504104607917) (lf 136353669906516) (lf 132504104607917) (lf 132504104607917)) (lf 15906513101) (lf 128108608430249)) (node (node (lf 120409073885339) (lf 3359103) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184553) (lf 12544200349672429731908) (lf 1085498367919390896)) (node (node (lf 88255274414894044026257412) (lf 11274616867) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 864796144299262110) (lf 8255135771) (lf 14093861976347205419070))) (node (node (node (lf 110512261111943) (lf 3375413) (lf 110512261111943) (lf 110512261111943)) (node (lf 3020201997) (lf 117660629778496) (lf 3020201997) (lf 3020201997)) (lf 99135754527527676485877768) (lf 13134568224772871192612)) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (node (lf 33538930286629) (lf 138553498501216) (lf 33538930286629) (lf 33538930286629)) (lf 14027448519) (lf 1925227)) (node (node (lf 14832345243) (lf 109960827043856) (lf 14832345243) (lf 14832345243)) (lf 68723570860085) (lf 103367511432038389123694614) (lf 2039989)) (node (node (lf 56628540153895) (lf 14362632278) (lf 56628540153895) (lf 56628540153895)) (lf 581699) (lf 68725718556749) (lf 8121098305))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227907) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 15435874339) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1613893) (lf 123709890978005)) (node (node (lf 756683911430455428) (lf 3522869) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12685025453) (lf 15772155968) (lf 12685025453) (lf 12685025453)) (lf 128107132035271) (lf 57731273252903)) (node (node (lf 3691241495) (lf 3228003) (lf 3691241495) (lf 3691241495)) (node (lf 11363464596172608667668) (lf 136354743648356) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040845519) (lf 1941739)) (node (node (lf 1302559) (lf 126453501706256) (lf 1302559) (lf 1302559)) (lf 33538661785629) (lf 999917878962077846) (lf 1876149))) (node (node (node (lf 2483134469) (lf 3457297) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061863) (lf 116559507521576) (lf 31339370061863) (lf 31339370061863)) (lf 117111747289221) (lf 53332690001999)) (node (node (lf 783713206245908614) (lf 3522881) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7449600047) (lf 876611) (lf 7449600047) (lf 7449600047)) (lf 745549) (lf 57731273498697)) (node (node (lf 118209782210711) (lf 3244397) (lf 118209782210711) (lf 118209782210711)) (lf 104465886920854) (lf 123709085573321) (lf 139104127590605)) (node (node (lf 12953313437) (lf 117658213859356) (lf 12953313437) (lf 12953313437)) (lf 103915996946589) (lf 66526963769429) (lf 13872496543862660726840))) (node (node (node (lf 7231862348606289805445) (lf 3359007) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168319113) (lf 117659824472116) (lf 101716168319113) (lf 101716168319113)) (lf 98531217785703672605851654) (lf 123710025097375)) (node (node (lf 10134659219) (lf 3162443) (lf 10134659219) (lf 10134659219)) (node (lf 26941055115281) (lf 15772221512) (lf 26941055115281) (lf 26941055115281)) (lf 5436448837) (lf 62129453998121)) (node (node (lf 1261056277933621256) (lf 3473785) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 8120705081) (lf 8855378520966094717072) (lf 1076488969238724782)) (node (node (lf 1368227) (lf 109961766567966) (lf 1368227) (lf 1368227)) (lf 34638307647519) (lf 136903762026697) (lf 8389369917))) (node (node (node (lf 2751537159) (lf 3162411) (lf 2751537159) (lf 2751537159)) (node (lf 1532077) (lf 125356540198966) (lf 1532077) (lf 1532077)) (lf 48933166964805) (lf 1876069)) (node (node (lf 46731190509573) (lf 3539285) (lf 46731190509573) (lf 46731190509573)) (node (lf 132504104607889) (lf 14362173526) (lf 132504104607889) (lf 132504104607889)) (lf 14832738445) (lf 136904835899561)) (node (node (lf 981871590655615122) (lf 3506559) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124083) (lf 14832804037) (lf 974899)) (node (node (lf 125906229469349) (lf 12215148598) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421873) (lf 122060556427418) (lf 991345)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 16107044899) (lf 127005338443943) (lf 127005338443943)) (lf 46734143692805) (lf 123709890928845)) (node (node (lf 1155085) (lf 3473719) (lf 1155085) (lf 1155085)) (node (lf 15906349229) (lf 13422362691) (lf 15906349229) (lf 15906349229)) (lf 114912455598217) (lf 108203214782563297027211302)) (node (node (lf 5838921751) (lf 3391845) (lf 5838921751) (lf 5838921751)) (node (lf 93694038668630720082395158) (lf 136354877866086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 53331750412361) (lf 62129722662989)) (node (node (lf 34636696870927) (lf 138548129792016) (lf 34636696870927) (lf 34636696870927)) (lf 95509714830349899919622172) (lf 1777753) (lf 8121147495))) (node (node (node (lf 4630814725) (lf 3408153) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 126455112319016) (lf 57727112224777) (lf 57727112224777)) (lf 8412670170696942895236) (lf 6510338079)) (node (node (lf 44531361882121) (lf 3260741) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819243183) (lf 16107044931) (lf 12819243183) (lf 12819243183)) (lf 12175328519692063703106) (lf 62129454243881)) (node (node (lf 963870386419851410) (lf 3244399) (lf 963870386419851410) (lf 963870386419851410)) (lf 3825655861) (lf 132505178595473) (lf 9298226494919463764140)) (node (node (lf 15101075615) (lf 10469859356) (lf 15101075615) (lf 15101075615)) (lf 9298010295745849426076) (lf 8120901717) (lf 136904768684216))) (node (node (node (lf 4764852231) (lf 3522847) (lf 4764852231) (lf 4764852231)) (node (lf 6789194545579406164104) (lf 12080472116) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127008023060679) (lf 1004422578034032798)) (node (node (lf 1220629) (lf 3293515) (lf 1220629) (lf 1220629)) (node (lf 62125695639569) (lf 117661971955796) (lf 62125695639569) (lf 62125695639569)) (lf 6241755205) (lf 128108608659657)) (node (node (lf 50029859676187) (lf 3219847) (lf 50029859676187) (lf 50029859676187)) (lf 101717107974313) (lf 6107619411) (lf 132507192107217)) (node (node (lf 29139809902597) (lf 125354929586206) (lf 29139809902597) (lf 29139809902597)) (lf 106115691405495) (lf 1117015867454554312) (lf 16980484285))) (node (node (node (lf 2751537157) (lf 3309867) (lf 2751537157) (lf 2751537157)) (node (lf 1925295) (lf 131953610063926) (lf 1925295) (lf 1925295)) (lf 44535120437257) (lf 55531981545509)) (node (node (lf 117108525670547) (lf 3473751) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 138552827412566) (lf 3959857203) (lf 3959857203)) (lf 5436465223) (lf 132506789159081)) (node (node (lf 51131384569883) (lf 10939924496) (lf 51131384569883) (lf 51131384569883)) (lf 12819341499) (lf 65427317907527) (lf 811091)) (node (node (lf 8412490009117514285188) (lf 1335363) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557171377) (lf 51133398294557) (lf 925761)))) (node (node (node (node (lf 1335443) (lf 3457285) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 16912449571) (lf 127005875364007) (lf 127005875364007)) (lf 97926090784102505085681668) (lf 123709890863261)) (node (node (lf 9887797121270329483268) (lf 3326265) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3288719399) (lf 14362001475) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443769540) (lf 130857454854342)) (node (node (lf 47832447049751) (lf 3539301) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 16643981419) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 44535388905489) (lf 110016382146554406048989228)) (node (node (lf 10551960982613777367054) (lf 92369446043676) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 103916399665309) (lf 5973401685) (lf 974935))) (node (node (node (lf 11074084997) (lf 3522841) (lf 11074084997) (lf 11074084997)) (node (lf 89464347826477860678582308) (lf 136350717116456) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630151028807) (lf 6376054863)) (node (node (lf 11879456905) (lf 3227975) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 16912449603) (lf 16040583343) (lf 16040583343)) (lf 1925325) (lf 66528037642341)) (node (node (lf 3825393673) (lf 3391859) (lf 3825393673) (lf 3825393673)) (lf 66524279136297) (lf 132506252353741) (lf 7449927727)) (node (node (lf 15101075601) (lf 10603487262) (lf 15101075601) (lf 15101075601)) (lf 35738356211759) (lf 123709622509781) (lf 8255135803))) (node (node (node (lf 10134560903) (lf 3211559) (lf 10134560903) (lf 10134560903)) (node (lf 8560118009301034123400) (lf 138550545711156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 118211393151111) (lf 15101321433)) (node (node (lf 46732801122323) (lf 3178833) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607919) (lf 14227955796) (lf 132504104607919) (lf 132504104607919)) (lf 7315496973) (lf 132506789404841)) (node (node (lf 120407194837147) (lf 3441021) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703145) (lf 51133264076883) (lf 1085498367919587536)) (node (node (lf 55528894275589) (lf 131951999451166) (lf 55528894275589) (lf 55528894275589)) (lf 105015911309471) (lf 6241869851) (lf 909375))) (node (node (node (lf 40134926016521) (lf 3178801) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094042157) (lf 13087801408) (lf 4094042157) (lf 4094042157)) (lf 99135164195684672269221896) (lf 13134568226422340206660)) (node (node (lf 810733704834072708) (lf 3178845) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 92484965266054652776169490) (lf 15772418144) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 7449731143) (lf 8855486620552901755048)) (node (node (lf 10478164998020038557708) (lf 105562780467216) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1548349) (lf 103367511432038939215151126) (lf 2072825)) (node (node (lf 30239724216359) (lf 14227767331) (lf 30239724216359) (lf 30239724216359)) (lf 869299194305118384) (lf 53332555767837) (lf 8389533793)))) (node (node (node (node (lf 872488965) (lf 3178765) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 105564391079976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 112713432342661) (lf 8265136760400524181660)) (node (node (lf 17043571204103) (lf 3375425) (lf 17043571204103) (lf 17043571204103)) (node (lf 4228243495) (lf 15301640259) (lf 4228243495) (lf 4228243495)) (lf 8560262142083443769480) (lf 130857387475110)) (node (node (lf 118208171532435) (lf 3457383) (lf 118208171532435) (lf 118208171532435)) (node (lf 855785096552431766) (lf 136355548954736) (lf 855785096552431766) (lf 855785096552431766)) (lf 62128917192721) (lf 132507057823917)) (node (node (lf 10671546511) (lf 10469531676) (lf 10671546511) (lf 10671546511)) (lf 139101174472885) (lf 66526426882121) (lf 7986667575))) (node (node (node (lf 13221601413) (lf 3391773) (lf 13221601413) (lf 13221601413)) (node (lf 89464347826477860678565896) (lf 12080144436) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56629748359175) (lf 123710025195735)) (node (node (lf 1543675923) (lf 3424585) (lf 1543675923) (lf 1543675923)) (node (lf 26941189333009) (lf 123158724870216) (lf 26941189333009) (lf 26941189333009)) (lf 1794243) (lf 66527500738601)) (node (node (lf 1261056275651919880) (lf 3252619) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 3825639465) (lf 123709085524113) (lf 132507192058031)) (node (node (lf 319523) (lf 100066161770526) (lf 319523) (lf 319523)) (lf 4362592287) (lf 136904298930391) (lf 68727732019293))) (node (node (node (lf 13355901063) (lf 3408169) (lf 13355901063) (lf 13355901063)) (node (lf 876603) (lf 109963377180726) (lf 876603) (lf 876603)) (lf 8486466154191170060422) (lf 15101272273)) (node (node (lf 3556941829) (lf 3391829) (lf 3556941829) (lf 3556941829)) (node (lf 132503030833297) (lf 138552693194836) (lf 132503030833297) (lf 132503030833297)) (lf 14832738501) (lf 136905372803301)) (node (node (lf 102815008776339) (lf 3383707) (lf 102815008776339) (lf 102815008776339)) (lf 864792845495992488) (lf 12544200349672429731860) (lf 1085498367650955440)) (node (node (lf 99517413531813) (lf 11275624488) (lf 99517413531813) (lf 99517413531813)) (lf 864796144030826654) (lf 104576584825608357357961242) (lf 1024121))) (node (node (node (lf 92918464454789) (lf 3391797) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315234853) (lf 123158187999296) (lf 7315234853) (lf 7315234853)) (lf 99135754527527676485861384) (lf 13134568226422339960868)) (node (node (lf 2080563219) (lf 3408225) (lf 2080563219) (lf 2080563219)) (node (lf 11363464596172608782372) (lf 126459138850916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966989007) (lf 893035)) (node (node (lf 14832345237) (lf 116557896908816) (lf 14832345237) (lf 14832345237)) (lf 68723570860061) (lf 122610110881943) (lf 2072805)) (node (node (lf 56627600613383) (lf 15033172003) (lf 56627600613383) (lf 56627600613383)) (lf 680003) (lf 51132995575837) (lf 8120967233))))) (node (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 15436374118) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 46734412161093) (lf 139103322218715)) (node (node (lf 900799099506311300) (lf 3359031) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15906250925) (lf 131954281152576) (lf 15906250925) (lf 15906250925)) (lf 114912455614601) (lf 108203214782563847118798918)) (node (node (lf 5838725143) (lf 3309923) (lf 5838725143) (lf 5838725143)) (node (lf 103915996881045) (lf 138553766936676) (lf 103915996881045) (lf 103915996881045)) (lf 16040714383) (lf 1958123)) (node (node (lf 17044242358287) (lf 15771762704) (lf 17044242358287) (lf 17044242358287)) (lf 68723570810925) (lf 122060287959190) (lf 1745077))) (node (node (node (lf 4630618117) (lf 3522835) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 117659019165736) (lf 57727112241161) (lf 57727112241161)) (lf 8412670172896167502018) (lf 6510338135)) (node (node (lf 927837190414786694) (lf 3547567) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 7449468943) (lf 1925187) (lf 7449468943) (lf 7449468943)) (lf 647235) (lf 57731273498665)) (node (node (lf 118209782145159) (lf 3309933) (lf 118209782145159) (lf 118209782145159)) (lf 1515577) (lf 132505178595529) (lf 139104127590573)) (node (node (lf 15100797085) (lf 123155772080156) (lf 15100797085) (lf 15100797085)) (lf 139100905971869) (lf 6510288981) (lf 16712016089))) (node (node (node (lf 1543577607) (lf 3408159) (lf 1543577607) (lf 1543577607)) (node (lf 101716705222793) (lf 123157382692916) (lf 101716705222793) (lf 101716705222793)) (lf 98531217821735768159698950) (lf 122610245099679)) (node (node (lf 10403094675) (lf 3195211) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672361) (lf 131954818023496) (lf 62125695672361) (lf 62125695672361)) (lf 6241787981) (lf 66527500509225)) (node (node (lf 1269787) (lf 3506553) (lf 1269787) (lf 1269787)) (lf 8120639529) (lf 5839167571) (lf 1974385)) (node (node (lf 1351717) (lf 116558836432926) (lf 1351717) (lf 1351717)) (lf 4228309039) (lf 136904298930377) (lf 68726792364093))) (node (node (node (lf 4899020807) (lf 3195179) (lf 4899020807) (lf 4899020807)) (node (lf 1925293) (lf 126456051843126) (lf 1925293) (lf 1925293)) (lf 40136939708425) (lf 57731139264549)) (node (node (lf 46732801187861) (lf 3359063) (lf 46732801187861) (lf 46732801187861)) (node (lf 7084346957107568115856) (lf 15772336214) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15906480269) (lf 128108474212521)) (node (node (lf 981886983952629915) (lf 3539327) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228341787) (lf 14295802005) (lf 1007715)) (node (node (lf 125905424130181) (lf 12885426211) (lf 125905424130181) (lf 125905424130181)) (lf 12953575613) (lf 1810525) (lf 991329)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 100616656707719) (lf 16107462768) (lf 100616656707719) (lf 100616656707719)) (lf 55530236715013) (lf 139103322218709)) (node (node (lf 15944059559941) (lf 3506487) (lf 15944059559941) (lf 15944059559941)) (node (lf 15906218125) (lf 13423370312) (lf 15906218125) (lf 15906218125)) (lf 119310502109321) (lf 131407277777063)) (node (node (lf 47830836371475) (lf 3424613) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730989123407855654) (lf 138553901154406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 44535523123217) (lf 62129722662957)) (node (node (lf 10551960965571011592206) (lf 86871887822876) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 106115557187765) (lf 53332287348821) (lf 8121147479))) (node (node (node (lf 78582687194285503361908741) (lf 3424537) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 31339370061833) (lf 11275165736) (lf 31339370061833) (lf 31339370061833)) (lf 8412670172895966150788) (lf 6376087639)) (node (node (lf 44533509398541) (lf 3293509) (lf 44533509398541) (lf 44533509398541)) (node (lf 16040468655) (lf 16107724912) (lf 16040468655) (lf 16040468655)) (lf 1695949) (lf 66527500755017)) (node (node (lf 963870385950048390) (lf 3285391) (lf 963870385950048390) (lf 963870385950048390)) (lf 66524279136309) (lf 123709085556937) (lf 1957999)) (node (node (lf 12953297041) (lf 131951865233436) (lf 12953297041) (lf 12953297041)) (lf 1564735) (lf 6510288969) (lf 1024123))) (node (node (node (lf 2617434119) (lf 3178789) (lf 2617434119) (lf 2617434119)) (node (lf 8560118009301034123428) (lf 15772057652) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 118210990497927) (lf 1843297)) (node (node (lf 1946329107) (lf 3342667) (lf 1946329107) (lf 1946329107)) (node (lf 91882494649641645491191824) (lf 123159530176596) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 7315497029) (lf 128108608659625)) (node (node (lf 10404369013426366930962) (lf 3375485) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115288719529) (lf 5839151123) (lf 132507192107185)) (node (node (lf 55528894308389) (lf 126454441230366) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405471) (lf 1794139) (lf 139104060407996))) (node (node (node (lf 4899020805) (lf 3326251) (lf 4899020805) (lf 4899020805)) (node (lf 1532067) (lf 136351656640566) (lf 1532067) (lf 1532067)) (lf 57729259970569) (lf 59930430971941)) (node (node (lf 99516339626117) (lf 3490135) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187603) (lf 125359358771296) (lf 3557187603) (lf 3557187603)) (lf 6376005711) (lf 136904835670185)) (node (node (lf 10478020865789331144716) (lf 92368640737296) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 12685107355) (lf 52232641372183) (lf 811059)) (node (node (lf 8412526037914533249156) (lf 1597603) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12953559225) (lf 68725718605853) (lf 794689)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 127005875298439) (lf 16912769148) (lf 127005875298439) (lf 127005875298439)) (lf 97926681079912863791333380) (lf 139103322218653)) (node (node (lf 918828892453732493) (lf 3277117) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228259887) (lf 14362894422) (lf 4228259887) (lf 4228259887)) (lf 7969930299079227113608) (lf 130857454854310)) (node (node (lf 47832446984199) (lf 3359079) (lf 47832446984199) (lf 47832446984199)) (node (lf 105015777091735) (lf 16644923512) (lf 105015777091735) (lf 105015777091735)) (lf 62128917192777) (lf 110016824881924623630434348)) (node (node (lf 86441664369572064459407374) (lf 98966515908636) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 139100906021021) (lf 53332287348809) (lf 974903))) (node (node (node (lf 13221568645) (lf 3244315) (lf 13221568645) (lf 13221568645)) (node (lf 89464347790445215167578120) (lf 138549740404776) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 43435608825863) (lf 52232641437727)) (node (node (lf 14026940553) (lf 3342663) (lf 14026940553) (lf 14026940553)) (node (lf 16040452239) (lf 16913031292) (lf 16040452239) (lf 16040452239)) (lf 1695939) (lf 62129454227529)) (node (node (lf 5972877321) (lf 3424627) (lf 5972877321) (lf 5972877321)) (lf 8120639543) (lf 123709085556881) (lf 7449731119)) (node (node (lf 105563720745104) (lf 10940039198) (lf 105563720745104) (lf 105563720745104)) (lf 35738356211743) (lf 119311441764553) (lf 2072701))) (node (node (node (lf 11208302727) (lf 3227943) (lf 11208302727) (lf 11208302727)) (node (lf 8560118009301034107016) (lf 105565330604086) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023044231) (lf 15101321425)) (node (node (lf 1946329093) (lf 3244369) (lf 1946329093) (lf 1946329093)) (node (lf 106114751766697) (lf 15772319828) (lf 106114751766697) (lf 106114751766697)) (lf 14027432133) (lf 136904835915977)) (node (node (lf 102814874558611) (lf 3506557) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184565) (lf 51132995625029) (lf 1085498367919587504)) (node (node (lf 88253503491431971867082756) (lf 136350046027806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105015642808479) (lf 6376087635) (lf 778303))) (node (node (node (lf 4899282953) (lf 3277107) (lf 4899282953) (lf 4899282953)) (node (lf 7315267629) (lf 109964048269376) (lf 7315267629) (lf 7315267629)) (lf 99135754491495030974873608) (lf 13134568226422340206628)) (node (node (lf 954862087519248530) (lf 3277149) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482805) (lf 131956428636256) (lf 1482805) (lf 1482805)) (lf 7449862223) (lf 9150634525732254580904)) (node (node (lf 10537361557) (lf 9664225296) (lf 10537361557) (lf 10537361557)) (lf 35738222026805) (lf 103367511405016791359471638) (lf 2040037)) (node (node (lf 56628003282983) (lf 14228414548) (lf 56628003282983) (lf 56628003282983)) (lf 1597507) (lf 68725987057741) (lf 8389533761)))) (node (node (node (node (lf 1409359877) (lf 3244301) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 11274838056) (lf 1384489) (lf 1384489)) (lf 125908377215173) (lf 9298154428528259072156)) (node (node (lf 25840603766799) (lf 3408193) (lf 25840603766799) (lf 25840603766799)) (node (lf 3154436111) (lf 15302418532) (lf 3154436111) (lf 3154436111)) (lf 8560262142083443753096) (lf 1908841)) (node (node (lf 118209782145171) (lf 3506535) (lf 118209782145171) (lf 118209782145171)) (node (lf 104465954168998) (lf 138554572243056) (lf 104465954168998) (lf 104465954168998)) (lf 101553901350691461298487368) (lf 139104396091597)) (node (node (lf 14966579351) (lf 13087506460) (lf 14966579351) (lf 14966579351)) (lf 106115557073053) (lf 5973401673) (lf 2039929))) (node (node (node (lf 11074183301) (lf 3440925) (lf 11074183301) (lf 11074183301)) (node (lf 101716705222823) (lf 13087703092) (lf 101716705222823) (lf 101716705222823)) (lf 56630687948871) (lf 123710025195679)) (node (node (lf 1812127763) (lf 3457353) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688745) (lf 125357748158536) (lf 62125695688745) (lf 62125695688745)) (lf 1925339) (lf 57731139051561)) (node (node (lf 1261056277933637652) (lf 3375481) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 66524279119913) (lf 132505178546321) (lf 132507191861423)) (node (node (lf 417827) (lf 105563719991326) (lf 417827) (lf 417827)) (lf 34638576148511) (lf 136903762043081) (lf 68727732019261))) (node (node (node (lf 13356032135) (lf 3457321) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380318609442) (lf 116560447045686) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 8486466157489704943750) (lf 1013431976714764496)) (node (node (lf 5704425477) (lf 3424597) (lf 5704425477) (lf 5704425477)) (node (lf 106114751733905) (lf 123159664394326) (lf 106114751733905) (lf 106114751733905)) (lf 15906480325) (lf 132506789388489)) (node (node (lf 120409073901723) (lf 3408255) (lf 120409073901723) (lf 120409073901723)) (lf 1116998273120764072) (lf 12544182333624451366932) (lf 1085497268139327664)) (node (node (lf 95119098552453) (lf 12080021539) (lf 95119098552453) (lf 95119098552453)) (lf 860289795624386718) (lf 14967087323) (lf 1024113))) (node (node (node (lf 110510650499205) (lf 3424565) (lf 110510650499205) (lf 110510650499205)) (node (lf 7315365933) (lf 125357211287616) (lf 7315365933) (lf 7315365933)) (lf 114912455614661) (lf 130307497435301)) (node (node (lf 3691175955) (lf 3490145) (lf 3691175955) (lf 3691175955)) (node (lf 11363464596172608782356) (lf 15301697636) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040730831) (lf 909419)) (node (node (lf 12684861581) (lf 117657408552976) (lf 12684861581) (lf 12684861581)) (lf 35738221977645) (lf 119311441649815) (lf 2072789)) (node (node (lf 56628540203047) (lf 15033720928) (lf 56628540203047) (lf 56628540203047)) (lf 811075) (lf 68725718556701) (lf 3162371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16665668599159d 0x16642d2859315bd 0x7a41d283088b33 0x151c2ba43a581de) (w 0x2c8e4a9890c8b4b 0x15ce2bc87630ae5 0x15e6415881b11ce 0x18a42cd8b258286)) (q (w 0x2ca607082fe964f 0x25744734b2b85d6 0x11e42b988b9165b 0xc4a597c4390d66) (w 0x221a598c68b0ede 0x2cd64158b3392ba 0x2cde175813f0622 0x254c4a84b3981c2))) (q (q (w 0xf1c0fa830e9677 0x213c43481d904be 0x1ffc4028801100e 0x4fa59ec797000a) (w 0x58a59fc10d0b2a 0x20aa063c177018e 0x2d062ba8177965a 0x2d0e3b287710ae9)) (q (w 0x2d1608a82eb0621 0x2d1e2a385910ab9 0x15da4adc95d12b5 0x151c3ce8591022a) (w 0x190422485849693 0x2d3606d813a9697 0x1f6a5a7c0d905fd 0x1e045904b518ed2)))) (q (q (q (w 0x27625aac77b16a7 0x2d665458b57835a 0x19843434b5b95f6 0x29dc2e28a7896bb) (w 0x254c41e4b5f9512 0x239c4ae88da907b 0x275c0d68a8896c3 0x20fa5b2caf916c7)) (q (w 0x157a5b3c87f1286 0x164c2b88b6996c2 0x24cc3b94b6b8a8e 0x250c43f49339036) (w 0x247449888ec90ff 0x2dbe599887a96db 0x19e25b8c6ef0f59 0x254c46e4b738eda))) (q (q (w 0x29dc3738a7e96eb 0xcbc18046e7943a 0x5d45b3830296ef 0x2dee108869a96f3) (w 0x113434d4b7d889a 0x23fe48088fe96ff 0xdae2ed836b02a1 0x237a2edc44d0b11)) (q (w 0x158441f88df9286 0x190c2c34b8182ea 0x2dae3c78b6a9707 0x2bba5c2c35916e1) (w 0x21fc1824b878d46 0x1eb2450c3e31142 0x17543284b898dd2 0xb5c13845d58bb2))))) (q (q (q (q (w 0xa8c14f830e9717 0xa8e20c8568853f 0x2dda443c887061d 0x1dd452a4b7785d6) (w 0x1c643e74b8d8ef6 0x205e40b8840971f 0x1dd4420c77f15b5 0x1e043bf8a429723)) (q (w 0x2e560f282569727 0x12b443688fb1199 0x1dd45294b9784be 0x83c1914b998f02) (w 0x2e763f08b209737 0x2e7e564877b1481 0x21ba5d0c2e107e9 0x2502437c25f101e))) (q (q (w 0xc725d1c87d12a6 0x19e25d2c3d3041e 0x135c24e4ba78ede 0x254c43e4ba98936) (w 0x284c55980189757 0x2ebe38f87ce975b 0x24044414bb18c36 0xc045dac8e31767)) (q (w 0x23825dcc55f176f 0x157c5ddc9111262 0x82418e4bbd8cf2 0x2f0648088e2977f) (w 0x94a5e1c2e104ad 0x1f3a5e2c1c3038a 0x2dd44a04bc78e12 0x2f2e4ae89169793)))) (q (q (q (w 0x2bda5e6c68b1216 0x1f945434bcf8fca 0x2f143768a0e97a3 0x220c40b816e97a7) (w 0x2f56309865e82df 0x157a5ebc7ed1639 0x21b412f4bd98ee2 0x2f763f48a7c97b7)) (q (w 0x1d125efc63d0981 0x137c3aa4be18a06 0x2f96108832297c7 0x1a1a0acc1590bc9) (w 0x1984398881b122e 0xb5c0ee825697cf 0x1c8416c875e97d3 0xc44409888897d7))) (q (q (w 0x2ddc19782eb10fa 0x270c00c4bed8f22 0x17e40ba49c3936e 0x71419189e497df) (w 0x95c145875697e3 0xb8412a4bf38dda 0xee418a4bf58dda 0x21fc4aa4bf78f2e)) (q (w 0x2fee4a1895497f3 0x2b325fec7791571 0x2ff42268bff8ef2 0xc3a5fec5af0b4e) (w 0x254c42e4c018772 0x2ff2602c87d1807 0x20644784bfd8b36 0x15c2603c8910af6)))))) (q (q (q (q (q (w 0x1dc417f4c098c4e 0x25844a188ea9817 0x222e4a1888a91d7 0x21a4606c93d1009) (w 0x30344644c0f800a 0xbf2606c4ad000a 0x24f44644c1185d6 0x30563ca8c089827)) (q (w 0x305e46e89531175 0xbac1874c1988e6 0x30763cb83291837 0xea61cb83a904e1) (w 0x203260fc1cf0cf1 0x252c462480d901e 0x19d2407c4ad103a 0x24342ad8c218eda))) (q (q (w 0x23ba611c81311ba 0x309644788ef9202 0x3072613c1cf0469 0x39c2ae4c1d8772) (w 0x1afc33c4c298bea 0x102c53b4c2b839e 0x1e742b84c2d94fe 0x29943858a6c985f)) (q (w 0x30be2a38c2e9863 0x1d52619c5470ab9 0x15ca61ac75d050e 0x1e745a24c37984a) (w 0x1d5461a872c968b 0xaac11f8218986b 0x30e66128312847f 0x2302593c107164d)))) (q (q (q (w 0x30f64308c3b9202 0x156a41ac8191069 0x36c4cb4c3f8816 0x310e46f89549883) (w 0x201e40388050009 0x512443c81b110d 0x2d846044c45905a 0x311e2a387950aba)) (q (w 0xfd2601cc0311b9 0x1572624c2b10556 0x31361808c4b8ee2 0x1cb2627c50b0ea9) (w 0x31463ab875d09b6 0x2b1a629c6bf08f1 0x314a62acabf0e16 0x102c5244c5380ee))) (q (q (w 0x102c52e4c579482 0x20644314c5994ca 0x224640c889090c7 0xc0262dc20d04e1) (w 0x3176070832d05d6 0x97a40cc8191109 0x21a412f4c0f981e 0x31863b7830e98bf)) (q (w 0x318e511821114b9 0x2c0a632c07708f1 0x23242564c678d7e 0xe3e1c782709193) (w 0x21f4634c9531059 0x22ea636c14518d7 0x2f641804c6f9646 0x21f643e88dd18e3))))) (q (q (q (q (w 0x2172639c0db1341 0xcc451c4c759646 0xcb451d4c778676 0xc0263bcc7714ae) (w 0xf2459c4c7981c2 0x22fa63dc797020a 0x31fe4188c7d9262 0x512620c0e11881)) (q (w 0x305c2af4c8198fe 0x204c46e85629907 0x1dc039896e9027 0x1e5c0828314990b) (w 0x32265ba882c990f 0x1ffe40087ff0009 0x73c0a28c6910f9 0x2e3458380e10816))) (q (q (w 0x28dc400c0770eee 0x11345658bfd0422 0x1c8c0d4854290fb 0xb843ab875d18a2) (w 0x200463d8a3713b2 0x2b2c3278777171a 0x1a4443e8a711636 0x114c2268bfd0d26)) (q (w 0x150e58f87ef1516 0xcf45388211146d 0x150c5c68801865a 0xf2464345438fd6) (w 0x2e340e78b0690fb 0x1dd42a14c698eee 0x2cb443d45438fc2 0x43462e85771917)))) (q (q (q (w 0x217a646c5470f3a 0x32464188c8f9262 0x30265fe84311811 0x26cc4c681a313b1) (w 0x4fc6148071020e 0x206c41588db028a 0x28dc3ca8c0911ce 0x10c46468a710422)) (q (w 0x68e070854717fa 0x2cfc40dc1770aed 0x30262a3879d021a 0xbac646cc390aed) (w 0x2a2a649c79d021a 0x31a40d14c958fde 0x324c5388211146e 0x2bb42a38b8d1002))) (q (q (w 0x150c5fe81f30862 0x150e40c8c788347 0x1574400cc89027d 0x325e644855c97fb) (w 0x32660dd81bf18f1 0x68a64dc1090285 0x250c41741a38fc2 0x8fe0e2823e993b)) (q (w 0xc3618a87650619 0xc5653d835114c1 0x68a64fc1071379 0x31ac18041a38eea) (w 0x328e17583129943 0x28da652c94b109d 0x1f8456e4ca78fc2 0x32ae06e81449953))))))) (q (q (q (q (q (q (w 0x32b60e786bf0471 0x68e3ba81a31951 0x2ece4198bb305fd 0x289a657c0771959) (w 0x30f46564cb18c4e 0x287261ec07718a6 0x68a659ca570422 0x257442d41a38ef2)) (q (w 0x32363ce8c8c996b 0xe3a65bc3891335 0x1654522438f8732 0x2dbc17f4cb99486) (w 0x32f659a813e9977 0x15a261ec40b1879 0x218c11a4cbf880a 0x330e4ae890a9983))) (q (q (w 0x3316180876f0ced 0x229c4a18885121e 0x1d5a442c95912aa 0x302226dc75d09b6) (w 0x1dc11d4c098b2a 0x1f7c5384cc78d8a 0x332e3bd8a389993 0x1f7c5284ccd867a)) (q (w 0x2e343d686e9199f 0xc9c2e3877b19a3 0x160c5224cd3867a 0x314c3ed84390c42) (w 0x1e4c45d895f19ab 0x22e44b08cd499af 0x245c48d895d1286 0x243433c82210d12)))) (q (q (q (w 0x1acc19e8cd712a6 0xa4266ac7930cc2 0x4f40468c41073e 0x24c441188310166) (w 0x25c445e88bf1286 0x1d6c285854108fa 0x19d433c8709038e 0x2f7a059c2db0b56)) (q (w 0x1d6c2c186410e46 0x11f421c850b148a 0x24344a988bb18a6 0xb6c66a872f0166) (w 0x28fc10f87a70dea 0x16ac03b8a4f18ae 0x2e7c35987791486 0x1ddc5248661068e))) (q (q (w 0x2e343d7877b1496 0x18e459740b3867a 0x2cc3d685bd148a 0xf442d589bb04e2) (w 0x3ec1d783d3079a 0x293c51d8a4b00ee 0xc7c4f08a4318ae 0x1de43bd8b9f0646)) (q (w 0xd1c19e83270eee 0x88434540b399a6 0x2404489891f0cf2 0x292423c86611182) (w 0x1bd652086b318ae 0x208e00a80110255 0x167c21c86390ae5 0x15dc3b68686917b))))) (q (q (q (q (w 0x2f7e06d8998965f 0x334e06d85ff168d 0x332a66ac1770279 0x2ce199833d0166) (w 0x157266bc3d3063d 0x336e06d8cd98bfe 0x2d5466ec1b31362 0x15d4473895d11b6)) (q (w 0x1e642a385950c72 0x2a2466b89d7020e 0x2c7429d875a99af 0x52c0a68b9699bf) (w 0x338e3ef8b2099c3 0x125c24d853b0de5 0x14ec3ef8b1c99cb 0x33a63c38ada99cf))) (q (q (w 0x294c586832719ae 0xd1c0598a6f067a 0x16ec6724cd78666 0x33ae644813c99cb) (w 0x16ac676c40b0ac6 0x17fc6728ac900ee 0xcc0208b0515b6 0x2d543c28787019a)) (q (w 0xe940f489b10612 0xf445d6838f04e2 0x3ec093811f079a 0x335c5758323063e) (w 0x284c5448a5314de 0xc9c10f80b3162e 0x2ce1998347067a 0x335e16d874b0521)))) (q (q (q (w 0x1d0c2dd8525092d 0x1a6c34e8cd70df2 0x1e1401c80330082 0x47c5d681e90612) (w 0x9c41c78323024e 0xf345098b1707a2 0x23ac3ed4cd7863e 0x1cbc2ca88eb8b4a)) (q (w 0x1e1c34e87af15b6 0x2bac31c879516aa 0xebc1e989d719ae 0x29bc191831f01f6) (w 0x335e10f8a8914a6 0x33be130826507b5 0x4aa678c6cb0d35 0x23aa679c009000e))) (q (q (w 0x32e452187af0e5e 0x1de43bd8b8d0d3a 0x1e542b580fb067a 0xc7c51c48eb8c72) (w 0x23ac1d78cf58ef6 0x23ae199833d064e 0x11f267bc77b1375 0xf4c51c4cf9982e)) (q (w 0x33dc3bd8cf51476 0xccc19e832711d6 0x1dec1918a3891d7 0x36c675855e99ef) (w 0xc9c4758cf699d7 0x243a475c333067a 0x19042c14bfb97f6 0xf4436887a70e86)))))) (q (q (q (q (q (w 0x1a745278a3b148a 0x332c3bd8cf50d36 0xc9c0598cd711d6 0x2ce1998347067a) (w 0x1dec475c6d1199d 0x6cc1d64ccb971a 0x335e130826b1892 0x1eb402d8ccb0436)) (q (w 0x28ec52285bd0b12 0x71410f87750ef6 0x332e059833d064e 0x97c0ed8ca510c9) (w 0x158c0a5827b0816 0x23740ba8173046e 0x24044a9883f10c2 0x20bc419882d1286))) (q (q (w 0x1dc35985ab027a 0x329631e8582905f 0x125c292852f0982 0x47c2c44cf78b76) (w 0x33f602d858899f7 0x2dce2058b730abd 0x16c67fc11f1759 0x162c32a85889a03)) (q (w 0x26c2680cd011a07 0x157c06d8d058366 0x2434683c6790eda 0x2174498895311c2) (w 0x16ac205823710be 0x33dc56480770d7e 0xc240e38043006a 0x338242fcab3162e)))) (q (q (q (w 0x5d40b9827b0e66 0x246442182370d12 0x25644a988a710ba 0x1d6c38487c912a2) (w 0x125467286f300c2 0x1e4c67384c3083a 0x18f432084c10f5e 0x20bc5cf85bb0b06)) (q (w 0x49433086a713ae 0x17fc1908b0d01f6 0xaac158821501b6 0xe3c4d882930566) (w 0x7cc10f83750736 0x2acc58b8b15038a 0x2c145aa8a111562 0x6c3c38adb0f0a))) (q (q (w 0x1d7a13dca531a02 0x4f2347c75b0d1e 0x9c41e6832101f6 0x86c347882f85b6) (w 0x1c243858b1d1892 0x20ba347cb17038a 0xc6c681482f962e 0x1f7c58e882f07ea)) (q (w 0x19d43308b0d042a 0x244c23e850b0d1e 0x254c480882d1176 0x102c2b188dd11c6) (w 0x2b2403b86bf0b56 0x1044d88cf70bfe 0x217c06680ef0066 0x2b6c680800704f6))))) (q (q (q (q (w 0x2d543c28787160a 0x2acc5448a5315d6 0xc9c10f8ccb162e 0x7140f98347067a) (w 0x236c66e427b8166 0x1694347c8e712ba 0x1e1c56d85470b2a 0x20be31c879516aa)) (q (w 0x217e1e989d7020e 0x238e1a3833d14a6 0x1e140f6828307e9 0x33cc09580c50612) (w 0x7b602d81c5035a 0x1694665c63916c9 0x1e6446e895311d2 0x36c2ff8b0d0aba))) (q (q (w 0xe3c59089b1042a 0x16540f6839d0736 0x15ac0e2864f0a8e 0xc8407d8a89162e) (w 0x337610f8ce903db 0x339e2d28b610ab9 0x2a2452988e319b9 0x2cc1a3833d064e)) (q (w 0x1c44bd40b384f6 0x41c4ec48e380ee 0x257446d855c99bb 0x169462088e70bfe) (w 0x1de45218cb90a8e 0x9c2684c9970ad6 0x26ea1c8c391073e 0x6cc6844d0b835a)))) (q (q (q (w 0x41c31c8795171a 0x4f2686c3d31376 0x151c6208c97992e 0x2e345218cb90bfe) (w 0x25c408380710ef2 0x6b40da89971376 0x15ac19e877b0366 0x3446616855e9a1f)) (q (w 0x343c689c77b1475 0x2ce19e827b0166 0xccc1a38ccd14dd 0x4f2059c0b304f7) (w 0x333623d8c7f98fe 0x26c407580ef1759 0x345606685630bfe 0xc8a683c1c71a0d))) (q (q (w 0xc2268bc05d00be 0x2c5c1e8838f1a0e 0x71c1844d199426 0x7cc10a8237071e) (w 0x238468a8d19063e 0x240449888611226 0x16ac23c88c1117e 0x2c1456d86bf0816)) (q (w 0x10c45aa87850f0e 0x345c3bd8a13162e 0x1e1c30f423780ee 0xe741cd857f0cbe) (w 0x86c1e88c490642 0x187c32f4d199a2e 0x2e643c38d1b8366 0x284c68c83230afe)))))))) (q (q (q (q (q (q (q (w 0x12bc25c850109f6 0x87c11b845b08ba 0x118468b877b0806 0x11762818742846f) (w 0x8da68ccc6f08f1 0xc9c13d8347067a 0x1a2c1108676846f 0x254c4a18919121e)) (q (w 0x1a9c330895112aa 0x1f4c0a4819092a3 0x24644028687000a 0x21a44a9893d108e) (w 0x7f433b825f121a 0x19843c9822103ee 0x1cd45cb42218d4e 0x27c05848058e66))) (q (q (w 0x2354436851f04be 0x2314466894b11f6 0x20143ed863b095a 0x242c4b086750822) (w 0x246c4ae89431042 0xdf4110868b122e 0x1c42e789510f92 0x1c24391898b0982)) (q (w 0xb6c29d82910172 0x17fc35387df163a 0xc244d880390066 0x198400d81e9074a) (w 0x2c345d680a90f26 0x2bac226811f0892 0x1ebc5828adb105e 0x9cc5aa87850f0e)))) (q (q (q (w 0x3ec4eb8271071e 0xebc1e983cd07a2 0x10c4327831f0646 0x284c58b8b150806) (w 0x2b2468b8a111562 0xc9c13d877b046e 0x1c2466f4221868e 0xdf63d787c90fbe)) (q (w 0xaac1be83751891 0x17fc682451f8566 0x1e1c56d851f0b9f 0x1a2c48b895d129e) (w 0x86c3c986610d4e 0x1dec509821f161a 0x147e0f98347064e 0x275c083868f0aed))) (q (q (w 0x7b42a3859507a6 0x11345758ce90f2a 0x1e14582468f8862 0x10c410f868f0a3e) (w 0x1dec11b8ac91a2e 0x8841a3832704f6 0x8861a38b550166 0x1bd211bc5c719a1)) (q (w 0x1ddc3bc8a430b56 0x290403b834714a6 0x292c3c98237067a 0x294c0598431064e) (w 0x8de1a3833d0442 0x29142de88eb0f59 0x147e5c68cf51a1a 0x2914347c5bd0f59))))) (q (q (q (q (w 0x2cc1938d0f0d22 0xd1c19e822114a6 0x294c11b851f046e 0xcf4193827b0442) (w 0x2a22059c333068e 0xcf41a380b31a26 0x8860f986888167 0x16445a38b610aed)) (q (w 0x8de2a387990872 0x1a1a13dc7310fb5 0x1f7c50b451f8e62 0x21a662187c89043) (w 0x1044388886d8ac2 0x23ae4a1890e91ab 0x72c3e48bfb0ced 0x1ba4589490d8e26))) (q (q (w 0x24044894951958a 0x2eee5dd86749887 0x2472668c14d02e5 0xe2c486491d9262) (w 0x245e65a8916921b 0x303a65ac09f19c1 0x52c0a4809d013e 0x2c3a04ec191032a)) (q (w 0x333c5c64cdf8eea 0x34363ef8ac699eb 0x2762687c7df15b1 0x2c4a689caed0c72) (w 0x2ed42b04d1d8fbe 0x162434883229a3f 0x7cc07d83228d23 0x244649889109a43)))) (q (q (q (w 0x1a6a691c6d10f59 0x349e0f98d258862 0x161a694cb2d127d 0x113410d4d2b8b6a) (w 0xd41844d2d9a2e 0x21424e4d2f8066 0x2f265e4855c9a63 0x34ce56c873115a5)) (q (w 0x2b7269ac7dd15d9 0x330c4734d378fba 0x10e420585770cf2 0x1f7456548e78cc2) (w 0x34e63ee8b0e9987 0x1a6a69dc7dd14e1 0x146c23e4d3d80b2 0x1b7c29d875c9a7f))) (q (q (w 0x26627380989a83 0x3382406c80d0009 0xe2c0b981750122 0x644050809f19c2) (w 0x27e41f8849032a 0xe2e36186bd1605 0x2c6a6a1c2170645 0x1f8c5444d458fba)) (q (w 0x3526159831e9a8f 0xac619082b10645 0x2a2a6a5c5290eb9 0x353e3c08d4d8fba) (w 0x2f426a8c6610d11 0x229c4524d538e32 0x3556330868a914b 0x2a226abc7990872)))))) (q (q (q (q (q (w 0x19da6acc3470ef6 0x1d6c4a18709121e 0x1bdc1be853b12aa 0x19842ff8b1d18a2) (w 0x1e1c5828adb0fbe 0x8541598b0d0f0a 0x26c41c783d1063e 0x8a43bd8b171642)) (q (w 0xe6c1ce83750462 0xae41a38d590732 0xdf610f83270166 0x243e4be82cd15b1) (w 0x275a0f6c1ed063d 0x3ec0f683d3105e 0x14ec369849c83db 0x87c0f68ce8905f))) (q (q (w 0x356e15c83f483db 0x1e4c3308bcd0ced 0x33dc218844d161a 0x20ca5e6cab3162e) (w 0x4f433e8cf79886 0x2f3456485ab0816 0x10401c82910e12 0x7a44d8830901b6)) (q (w 0x34bc5828adb074a 0x47c00c87850f0e 0xae40f68aeb024e 0xf441388ab301f6) (w 0x1dec58b8d5b079a 0x8a4117832706fa 0xd1c05982250462 0xac41c740419ab2)))) (q (q (q (w 0x167c56441ed962e 0xdf642f8d5a844b 0xc8c2dd8d2d0b11 0x20cc62186788cfb) (w 0x217e675813d0eda 0x24c448988e11a0d 0x11e446088bf1202 0x16ac0f48d010862)) (q (w 0x7a63c28b050816 0x345c23c8c171a29 0x7a41848d030862 0x2d543c28b050816) (w 0x2c5c1e682710b56 0xf4433e8ac90646 0x2bac674821f1ab6 0x35643bd81ed06fa))) (q (q (w 0x8c411783270082 0x29ba020c3470166 0x3c09641e98666 0x1dec0f4412d8262) (w 0x1692020c3470082 0x119c2af41318b22 0x7b64a1891a83d3 0x3362020c3430081)) (q (w 0x285a1bec5930a8e 0x22fe3c0867d8fba 0x10445f877b1425 0x22fe3ee8a548083) (w 0x23061d0839304e1 0xeb248dc0e719b1 0xc82559c26104d6 0x151c6734bcd87a6))))) (q (q (q (q (w 0x339e3be8b049887 0xc72674c4390ae1 0x1f8c5c64ceb87a6 0x229c4264d019476) (w 0x341e3bc8a42909b 0x345619e834714a5 0x2e32696c5c71711 0x23746968a4119a6)) (q (w 0x4f4528882d12a6 0x265c6208107059a 0x6d40d989bb12e2 0x2cc1178327035a) (w 0x165402083431476 0x10468a87791486 0x1bd4218858891bb 0x16ac42f879301f6))) (q (q (w 0x348c5208c571496 0x31041668a511a5a 0x6d40d98971132e 0x2cc1188229045e) (w 0xd0c51d87791486 0x10452485bd064e 0x345446e8a450eee 0x20ba020c33d0082)) (q (w 0x304c45540b388a2 0x2c7a114c417095a 0x2c1a117c9af19b2 0x1d12118cacb0816) (w 0x1c1c3a046f58e0e 0x117e201845e8e83 0x116222dc40308b5 0x100421344598806)))) (q (q (q (w 0x10be200842e884f 0x10aa214c4010851 0x1004216442b8802 0x1d162dd8b4a885b) (w 0x87210cc1c50431 0x71410d421d838a 0x1d0e38387428437 0x1cb2395c7050e55)) (q (w 0x70c0f7472d8e0a 0x7c60e181f083df 0x2f820f5c1c303d5 0x1dd4634482f8e0e) (w 0x1176383845c90bf 0x1c5238bc6fd0e2d 0x6f410147158dfa 0x81e0de82068407))) (q (q (w 0xbd2102c1bd0409 0xfe420b42f5837e 0x110e1fd8442882f 0x1112223c3fb088d) (w 0x6ec0eb444587f6 0x10561fc841483af 0x198a39cc6ff0e71 0x6ec0ec46638e02)) (q (w 0x76e0dd81da83b3 0x2e9246ec32d1655 0xd545f44b2b8242 0x2e963528d569697) (w 0x22f25f0c7971801 0xb645f948bd820e 0x2fce2c78c4697d3 0x324a600c32d18f5))))))) (q (q (q (q (q (q (w 0x17ec46a4c13865a 0x2ce61968b3891ab 0x201261ec5ab1879 0x1dec68448058dfe) (w 0x239e3cc88e6988f 0x1259ec1bb1679 0x200c002480b9016 0x1640480049007)) (q (w 0xba404c811005d 0x209c061402f902a 0x2046432825e8187 0x97a40ac86704bd) (w 0x21cc154425f90d6 0xaa643882a8904f 0xbd2432c87705e9 0x231425642f590f2))) (q (q (w 0x21ae46384ac90cf 0x12b2438c8cb0959 0x233c2564873919a 0x21de46984f8895b) (w 0x177227cc8d109f1 0x241433145dd91e6 0x2316484866290f3 0x1dca331c9070cc5)) (q (w 0x24dc3b948c7926a 0x233649d87729197 0x21123b9c9390ee5 0x25742ee484592ba) (w 0x20264a988088bbb 0x2092463c953118d 0x24c401748259262 0x209e4988826805f)))) (q (q (q (w 0x20ca465c9431195 0x240442548339202 0x210e45388429097 0x2042061c8a70185) (w 0x252c43348119296 0x200e4a6880290cf 0x21aa40ac94d1029 0x24f4428486b929a)) (q (w 0x215e49e885690a3 0x22d2453c93d1155 0x24f443c48ab927a 0x22b649788ac90f3) (w 0x97a002c92f0009 0x24bc438425f925e 0x22be47d88ae90e3 0x202a45ac8fb11b1))) (q (q (w 0x23ec439480b91f6 0x225644d889490e7 0x6244dcaab0031 0x100400c44b7896e) (w 0x233e55480188803 0x621fbc3f70031 0x12c400c44038806 0x12f625e80188963)) (q (w 0x62468ca210031 0x2a3c00c48d3953e 0x23ce549801891b3 0x6247dca750031) (w 0x2abc00c4901956e 0x241e54b8018920b 0x62484ca5b0031 0x2a6c00c492f9546))))) (q (q (q (q (w 0x24d651f80189263 0x6249bc9790031 0x5c2604019933e 0x24e64f784c0802f) (w 0x1302006c00d0981 0x282c49c40138026 0x226e505889a8983 0xfda467ca09119d)) (q (w 0xd3c59543f793da 0x23160e088c49273 0x21e2331c1c10cc5 0x277446848798382) (w 0x234e50188d291a3 0x23ca46cc9f311b1 0x27a447d48f393ee 0x240650b890091f7))) (q (q (w 0x241a482ca0f1209 0x2794484490793f6 0x24be503892e9213 0x24d2498c9ff1261) (w 0x25b449b493593c2 0x664c98018926f 0x2e3249dc33d1879 0x1a94473493d988e)) (q (w 0x250e0e78cc491cf 0x252e0e78ba705f9 0x25361c083831365 0x254e36386bd157d) (w 0x257617782ed181d 0x252e5d58b231295 0x3400980171759 0x2c8c33b496d962e)))) (q (q (q (w 0xedc08a831092f3 0x27be4488310933f 0x1272505cba305fd 0x2ae2510c53b0dda) (w 0x2e5a51fc5930b3a 0x19e437e8277099e 0x10ec4034a5b8cee 0x29d62ba85730a9e)) (q (w 0x18de31b863110e5 0x2a3e52886b51491 0x2a4e53286b514d9 0x2a5e4e686bb1389) (w 0x2a6e35a86c1157d 0x2a7e53286bb14b9 0x2a8e56886bb1571 0x2aa63c785930b49))) (q (q (w 0x2aae56886b515b1 0x2abe35186b51615 0x292255bc5290cbd 0x2b2a595ca410d76) (w 0x2e025d3cb070d76 0x65261ec413011e 0x6540508191196a 0x22044888676988f)) (q (w 0x2b6a63dc76718d3 0x22a420a4c938b4e 0x152c2a48c0c996b 0x336606d8562998b) (w 0x158a640cc8108f9 0x355e0a28d099912 0xbfa6acc5f501b6 0x356e5d58b7517b2)))))) (q (q (q (q (q (w 0x35760fb81fd181d 0x5126afc0ff100d 0x7ec6a840d781ae 0x54c08e80ca9ac3) (w 0x6a44c1415381d6 0x144144d63939a 0x4945e641198232 0x29bc4eb834b1053)) (q (w 0x359e64789449acb 0x35a636186b91609 0x4fa6b5c5e7178d 0xc426b6c0d301fa) (w 0x2ccc2ae87710ec6 0x4fc416882b16ea 0x7ec3454d6f820a 0x1924323896c9ae3))) (q (q (w 0x1cc43c986869ae7 0x10c42268b0d0cc2 0x4c00b88fa9aeb 0x102c23e4d77801a) (w 0x7e41894d7980ee 0x147e330851e9af7 0x50a6bec34b0641 0x28026bfc0650206)) (q (w 0x36060dd81c10cee 0x50a6afc1091abd 0x4141884d8380ee 0x361e4ad882a9b0b) (w 0x19d26c4c84d0321 0xffc54e8ab50e16 0x49c67f4d8b87f2 0xff41fc855a99ff)))) (q (q (q (w 0x363e06d899a9b1b 0x1bf443389230e2d 0xb3c40888749b23 0x21d62268582859f) (w 0x22c26c9c2770e2d 0xfe40158415101a 0xfec1fc8c529163 0x365e38086769b2b)) (q (w 0x3666093811f1201 0x366e0de81bb0471 0x367638884111845 0x35426cfc0510d15) (w 0x5126d0c29b052a 0x25126d1c06d01be 0x19843d286771222 0x10446624da58f1a))) (q (q (w 0x369e6c6855d0ac6 0x26ca27bc4f70d0d 0x367a6d4c39d0736 0x20d44a4404f809e) (w 0x36ae3d281431b3f 0x14826d6c6610ce9 0x180a290c4a9094a 0x201c47b80d3019e)) (q (w 0x24a2067c8c910e2 0x180e37e8d9310de 0x36a61a58da90611 0x2b726d7c4d30ce9) (w 0x24946c94db18f0e 0x36d622686949b67 0x36de3c68661009d 0x35526dcc53f0931))))) (q (q (q (q (w 0x1dc23d4d558f1a 0x365e37e8d969b77 0x5126dec0430801 0x146423e4dbf80ee) (w 0x370e10a83249b83 0x8e264dc0651935 0x4c46940298052 0x176a6e2c00d002e)) (q (w 0x1e346a84dc78b6e 0x372e3c08db09b93 0x37360a28c910479 0x162a6dec1c31b79) (w 0x35da6e7c32500be 0x13246114d77950a 0x1fc45454c23898a 0x1c0433a47f18ffa))) (q (q (w 0x4141894dd18dfa 0x1e9448e89449ba7 0x375e00b84029bab 0x376643989270e29) (w 0x2f6a6edc8ab1191 0x1a5a15dc2bb0586 0x241a6eec73d042a 0x2b9c00b800d0026)) (q (w 0x377e1e883f495cf 0x16226f0ccff0b0d 0x37962278de3824e 0x8e26f3c1fd0d15) (w 0x156a6f4c32503e6 0x1fbc5444deb8a92 0x1e6c6b04ded8fce 0x19dc3b387c89bdf)))) (q (q (q (w 0x37ce0fd82389be3 0x37d63f387e116a9 0x2d4a6fbc1f30d35 0x13d43454b538fc2) (w 0x1e6c33086a71ac2 0x16dc43a4d6183f6 0x37ee48c868a9bf3 0x4140a18b3510f9)) (q (w 0x37fe226849c9bfb 0x14c44b64e018da6 0x18b44ec4e038a4e 0x33de67b81449c0b) (w 0x35fc6b68da3100d 0x381e44889209aff 0x188e31586231191 0x19e2443c88710b5))) (q (q (w 0x6ec0e08d9b18ea 0x366e419813a98eb 0x1b146334e09911e 0x382e64e813a98cf) (w 0x9c2706c0db1add 0x1942707c2db05aa 0x1f845834e118c46 0x3ec218858a9c27)) (q (w 0x385e3f08b1e9c2b 0x4145384e198fd6 0x11242278dd69c37 0x38763cd8d709baf) (w 0x2c4c00b80131209 0x388620e849e9c3f 0x388e5d4842f0935 0x1a6c34a82b30431))))))))) (q (q (q (q (q (q (q (q (w 0x127401b84949c4b 0x38a621784949c4f 0x125a715c055092d 0x38b603f841d0a66) (w 0x38be22781270b09 0x2b9a718c8351241 0x10c424e4e3389d6 0x37060398dc09c6b)) (q (w 0x38de20487110ce9 0x38e62d885af1591 0x94271dcd8d1521 0x14c2214e3d838e) (w 0x80610083129c7f 0x2f6c62f880b1abe 0x13c427686869c83 0xfe42398a8c9c87))) (q (q (w 0x82418f4e4587f6 0x104c06f85629c8f 0x39063cd8e409c93 0x392e3ba87df146d) (w 0x9ac1ee4e4d9466 0x1dd451b43d987b2 0x393e3f28a3287bb 0x28da728c6391885)) (q (w 0x39563c08e538fba 0x287272bc7e91469 0x1dd451a4e598fc6 0x39763f18a369cb7) (w 0x1d9e3b3876d10d9 0x1da44898bc10ac1 0x21b63b387c90cea 0x28ca72fc7110f91)))) (q (q (q (w 0x1dec50c4e618fbe 0x399620584789cc7 0x1d7a69ec0571a79 0x1f9c51a4e678e36) (w 0x32c66588a289cd3 0x39ae51586b51465 0x17c15986930435 0x39be3ba8ca69cdb)) (q (w 0x203c04a4e719452 0x161c280845a9ce7 0x22a420b4e758b12 0x39bc7344e778ffe) (w 0x4c659681309cd3 0x39be34a81a30d2d 0x23426a4c2b51a91 0x169273cc11b0242))) (q (q (w 0x142c3ad4e7b8f32 0x102c66c4e7d8e12 0x39fe02d821a99b3 0x3642740c1f30639) (w 0x42c4064e8384fa 0x23242568a750202 0x1eb43bc85c89d0b 0x15cc5b686869d0f)) (q (w 0x214642888c89d13 0x2892745cb6d0d15 0x1e546214e8d8ef2 0x1dec72a8a349d1f) (w 0x3a460398d3e9cab 0xc9c730cd2d1cc1 0x2cba749ce691452 0x4f2597cb2d1796))))) (q (q (q (q (w 0x25bc4ca807301b6 0x39a451481b50366 0x20ac31c81309d2b 0x28a40d68e951372) (w 0x394274ac7951cd2 0xaac10d4e51820e 0x11ea74cc31d1d2f 0x183c3e74e9b9172)) (q (w 0x3a7e29d875e9d3b 0x20143ab86d11459 0x5340a5872f0e12 0x5cc3ed87c909aa) (w 0x256c4ab8e0f02ea 0x236c5e08a331086 0xe2466c87df11ca 0x287c4ed8a310bfe))) (q (q (w 0x16ac3d780e113ba 0x3a8e0d989949d43 0x28a43bc8a251d42 0xebc1a08a351cd2) (w 0x9c413983d31372 0x286c1e88a31079a 0x277472a8a19065a 0x3a847308a229d43)) (q (w 0xd0451a8e691452 0x398672a8a19064e 0x28d473087771455 0xf7472a8a190682) (w 0x395450c8341146a 0xd047258a349cc3 0x346a725ce551432 0x116c25784b90a52)))) (q (q (q (w 0x3a4c7258a330da2 0x28dc2c38583024e 0x289c2de87ad0eea 0x1de473086210c72) (w 0xd0451a8e691452 0x286c1e989b9064e 0x346e72a8a19065a 0x102c725cbbb0abd)) (q (w 0x28dc3858a230b56 0x28cc515869f0dae 0x348c3bb87ad0eea 0x1e4c5138a2d0b7a) (w 0x346c3b087630f2a 0x28a43bc8a2501c2 0xc9c1a08a351cd2 0x86a68dce551432))) (q (q (w 0x1f7c51986d119ae 0x1eb4190831f00b6 0x286c7348a29064e 0x28641a08a35065a) (w 0x335e3db8d1b1caa 0x4d623c81350aed 0x346c19080fb1d29 0x289c2e38a230b1a)) (q (w 0x286c3bc8a250b7a 0x28d47348a29065a 0xc9c72a8a190682 0x31f409a4cd799ae) (w 0x157c46d88e1165a 0x335c1ee41358a8e 0x395450c8341146a 0x28d419d8e6299af)))))) (q (q (q (q (q (w 0x335e66b8a1d068a 0x157a66cc5ab19b1 0x102c2b14d1b9842 0x197a2d1c5a31cab) (w 0x1572730c6410a4a 0x15da2ebc5d10bae 0x1cc4bb4e63821a 0x142c2a084751d27)) (q (w 0x50a74ac3f907f6 0x2ad2749c1b11d26 0x2ccc49f4ea18f5e 0x3a9e17582fe9d4b) (w 0x2ccc754c3b90621 0x3a9c550887b0f36 0x29641758327089a 0x178c2c380fb0b06))) (q (q (w 0x3ab63bc8a909d57 0x220c419813f0b56 0x3647558a8d05fe 0x4a40aa899d0702) (w 0x3ec52c82eb064e 0x161c06485e30b0e 0x3562755c5e30f56 0x2a3454c8a9100ee)) (q (w 0x16342df85bd0b72 0x564064899d0b0e 0x3abe2f085e307f2 0x161c758c1990251) (w 0xd6c50f8eaf0f56 0xc9c2f18eab14e6 0x3abe3bd8a3c9d57 0x1ddc54e4eab9d56)))) (q (q (q (w 0x20c463e8c531d67 0x5544e081050286 0x163452c83f907f6 0x3ad62df8a8d00ee) (w 0x1dc75a8d591339 0x16e45468a991522 0xfe42c685bf0b7a 0x169c684813e9d6b)) (q (w 0x3ac275bc0db0bea 0x3ac62f185870192 0x2ad275cc7e314e5 0x3aee54c87750fc2) (w 0x3aea75aceb51d61 0x25da75aceb50082 0x20d409e80730352 0x36c2fa856311ca))) (q (q (w 0x3240948155133a 0x3aba75dc3f901f6 0x25da75eca59065a 0x184039825505be) (w 0x50c64e88489d7f 0x4141e4862d0322 0x35644ce81551382 0x116c36c81a31d7e)) (q (w 0x2a645488ebb0b16 0x16fc2de85b9151a 0x51c52c83f90b1a 0x287c75585e30972) (w 0x2a62424cebd1d6a 0x21247584eab8fc2 0x3ad63f78a729093 0x16f475848499092))))) (q (q (q (q (w 0x116a424c8491532 0x3632758c6ef0db2 0x1dd455a4ebb8be6 0x2dd4760cebb1d7b) (w 0x2702761ce6311d2 0x3644cf899d02aa 0x267e198879d05d6 0x4fa762c0d9027d)) (q (w 0x1dc50f4ec78662 0x3b2619383590286 0xcb409f80e11d59 0x23c441a877b147a) (w 0xfec546859f1cc6 0x2a54086879d07fa 0x1e043fb8ab49d97 0x27041db8b39147a))) (q (q (w 0x302406d899d02aa 0x2ab43bc8a910b2a 0x4343ce83fb0a76 0x17842e3865f0662) (w 0x2dc450f41558bc6 0x36c60483270666 0x6cc3bc899d1522 0xfec2e3815514e6)) (q (w 0x36c2fa856282ab 0x1de47608a909d9b 0x166c73188e916ea 0xfec76581551532) (w 0x55654a879d07fa 0x1bac5508d71143d 0x11cc28b8aad0da2 0xffc1fc83fb0d3e)))) (q (q (q (w 0x29ca760c91d18fa 0x55452c4ecb8ff2 0x165473141559092 0x21263ce83fd07f6) (w 0xbfa6c6c5ff1b19 0x1f7455a4ecf976a 0x1f743c08ab49da3 0x5543ee8ab09da7)) (q (w 0x14ec2dd865e9dab 0x1aec5568a8d1daf 0x2a543be8a9d0d6a 0x2cb44a088490f4a) (w 0x3842af88db16ea 0x1e441fc83fd0b5a 0x398c54a4ed9866e 0x3b643bf8a909db7))) (q (q (w 0x17842f18ed5156a 0x2ac452c8ed3147a 0x10842b44ed582aa 0x1f9c54c40f181e2) (w 0x5545588ed51dbb 0x2a7435d867482ab 0xffc1fc87090e32 0x3b7e3f48a729dab)) (q (w 0x1a52770c53b1519 0x1af433c4ee38896 0x15ec6c488f09dcb 0x362631c83fd07f6) (w 0x3b9e00b800d07ed 0x347c17f4ee98a52 0x3bae3be8a9c9a3f 0x236c776c7af1265))))))) (q (q (q (q (q (q (w 0x3bc607382fe9ddf 0x11e2779c7851539 0x3bd61fc83fb0d8e 0xffc1fc81cf1dc9) (w 0x3bde2268e249dcb 0x1f3a77cc60f1da1 0xf244e04efb8746 0xffc1fd8d709dfb)) (q (w 0x3bfe3be8ab49ae3 0x3ba2780c77f1da1 0x1e1c5484ee98a6a 0x38a2782c5ad1e07) (w 0x16ec38f8e299c4e 0x3b74783ce9f0a76 0x2a3455082e1089a 0x1aec3518ab5155a))) (q (q (w 0x2a5450f869f0d6a 0x212477287a50f76 0x24cc488894111ba 0x23845ba8819165a) (w 0x3842af88e511b6 0x2a747808a910b5a 0x1e441ff83f907fa 0x28f452c82eb066e)) (q (w 0x1f7477f47bb9da6 0x1f9455647bb8f76 0x3b76776887a9da7 0x23c274ace951dc1) (w 0x1eec76f49ef93de 0xffc1fc8c1e8f77 0x391428b8aac9dc3 0x2a7437186dd151a)))) (q (q (q (w 0x238463e89111dc2 0x1a7c1fc83fd0ab6 0x330666089148dc7 0xc04772c8191229) (w 0x3bfe3ba8ab09ddb 0x14042c44f098f76 0x2d9c0b94f0b8b0e 0x21ec17f4f0d85fe)) (q (w 0x16f45c14f0f9266 0x3c4619683109707 0x347a789c2eb020a 0x347e1fc83fd01ce) (w 0x3b3278ac85d0479 0x3647864ecd8b4e 0x2ad2786c2eb0712 0x35c2755cf091d56))) (q (q (w 0x24ca78bc79b0d66 0x2a9c7744f1985d6 0x3c6e63e84789dd3 0x242a78ec7e31569) (w 0x1ddc6c58a3d1e32 0x3c661ff83fd0ef6 0x2a5278fc7df1559 0x314c4e0859f0c86)) (q (w 0x247c4488c3b10fa 0x1046b881fb1242 0x1b745468a1f153a 0xfe41fd86e90dd6) (w 0xbac4634f218f2e 0x29cc1ab8a3d1e47 0xffc1fe89190fc6 0x3ae2792c7af0f2e))))) (q (q (q (q (w 0x3c946b88a1f06b6 0x19543d64f258f2e 0x1dca790cf211e4a 0x28f461782eb11de) (w 0x16f43bd8a91152a 0xfec69187790b1a 0x287a792c3ff07fa 0x29cc485835b1dc2)) (q (w 0x2a7417587e31266 0x3c943bd8777147a 0xff43108f211542 0x3c863d7879707fe) (w 0x11e44ce81391d25 0x2dd463e8cd30abe 0x23c447488ed106a 0x2a54548810d1cc6))) (q (q (w 0xfec2c685bd0b86 0x3aba09cc3f907fa 0x287c4ce80411e1a 0x197c375817b0bce) (w 0x34b454681390f5a 0xd5c75c4cd3828e 0x179c4ce8f0d147a 0xc9c0a3865f02f6)) (q (w 0x171c09c8a8c9d27 0x3ba47908cd31d26 0xf246c441398f2e 0x36262268a9499a7) (w 0x55475581391e3d 0x1eec5588f09156a 0x4342bd413994b2 0x3ae63ef8ab48af7)))) (q (q (q (w 0xfec2c685bd1db5 0xfec2bd4edb87fa 0xf24789457b87fa 0x2a5432189c11e1b) (w 0x233447788910af6 0xffc1fe82eb0ee6 0x3c4e31087af0f2e 0xbac3b94f1f9d5e)) (q (w 0x1ebc3cb83ff07fa 0x3a4e7748e929e4b 0x3c9e4778f251d5d 0x287c55686b91d65) (w 0x29cc3d6835b1d26 0x3c7c7938edb0fc6 0x29643cb81390d3e 0x2ad43dd8ab102aa))) (q (q (w 0x2da209cceab1e12 0x2a54548884901c2 0xff42c685bd0b86 0x73c776415587f2) (w 0x1742c34e939dc2 0x3b6e2de8eab8b06 0x3b6c7908eb91559 0x296409c8ab50d3e)) (q (w 0x1b8c6fa8a3c9db7 0x2a6475685f30b4e 0x242a371cab51db6 0x2a845568d8b17ce) (w 0x1b9436c86eb153a 0x1a7c1fd86e3143e 0x37d454c46e38eea 0x3847494be78b7a)))))) (q (q (q (q (q (w 0x2f9c51e833305d6 0x11542c24be7953a 0x184c0b280130246 0x223a091c00f0c2e) (w 0x1a9c74944559096 0x1ddc5488a9d01c2 0x28f41758e938ef2 0xc9c1ad8357143e)) (q (w 0x1efc33a4ead8f5a 0x237417586a51266 0x20644888a3d153a 0x236c470877b0eee) (w 0x2a445468ebb11ca 0x16f42dc85bf1532 0x1f8c5398ead0b1a 0x3af41ff83f907fa))) (q (q (w 0x1622756c6e314b2 0x3aca76dc05b0b7e 0x287c76d8a8d0d7e 0x115c34d84570426) (w 0x2a443bb8be69d67 0x84c50f85890b72 0x115c759869b00b6 0x29643718ead1542)) (q (w 0x1b8e52c87970272 0x163c6178b611d75 0x1de43ba8a91156a 0x3a8478c4be787f6) (w 0x30be3d6869f0eea 0x388a750c7751d71 0x11443bc87771a7a 0x2702756c0070dae)))) (q (q (q (w 0x36345a4899d034e 0x3c9454c8bc111de 0x2a4455a87e10b22 0x1dec3bc8775147a) (w 0x29641fd8ead151a 0x2d263718a950272 0x2ad43f081551531 0x5563bd8775147a)) (q (w 0xff46c6c0e10abd 0x31bc6c54eb387f2 0xfec54e86b708e6 0x5545a44c6f87f2) (w 0x3acc757415594b2 0x3ae64748b751693 0x334a75dc0730285 0x270408a879d028e))) (q (q (w 0x6b45394cd3952a 0x2a646698ebd0fc6 0x304a669ca590dc6 0x28f450f859b03f6) (w 0xff41fd835706b6 0x3bb63d68eb51dc3 0xff41fd859b1cc5 0xfec60a4f098f3a)) (q (w 0x23bc7844f1987fa 0x1bbc50f8d71123e 0x2a543ce8eed0d3e 0x5545508a590dc6) (w 0x3b0c5484eed99a6 0xfec776858d0b8a 0x1b8c54a879d07fa 0x3052761ccd314b2))))) (q (q (q (q (w 0xfec78b891f11de 0x3c62776c59707fa 0xb8c3ae4f098b2e 0x145c3978977155a) (w 0x11cc343850b0a32 0x3c661ff83f907f6 0x954193810d0285 0x1d74397868d03e6)) (q (w 0x14644bb82e300f2 0xffc1fd850b08e2 0x1aac55688f1106a 0x31f448e8ec11e32) (w 0x1e742cb8f0911da 0x9547708eca88e3 0x1c643468ab503e6 0xfec3ae875f0e5e))) (q (q (w 0x3ad2346c79d07fe 0x3ad63558aad05c2 0x7cc0f28c131479 0xfec1ad8ebf04ae) (w 0x2e52609c06107fa 0x3b1c4cf8a3d1d92 0x14b40098c1314e6 0x43403989770a72)) (q (w 0x11d40308eb50d1a 0x1aac54e8aad08e2 0x24747608f190d4a 0x23b4448883518fa) (w 0x3bb450f8f0911e2 0xfec7618a8d0b2e 0x1e7409c83f9154e 0x2a8452c86e3152a)))) (q (q (q (w 0x2ac20aaccd302aa 0x2122238c1550fce 0xfe41fe80db16d2 0x14b635d8eea88eb) (w 0x2a444ce859308e9 0x29640aa8ab10efe 0x1fa40d98a728a73 0x55455885390b2f)) (q (w 0x59229cc4711532 0x28f2346c5e30c86 0x1dfc54887811db2 0x48a371c00f0d1a) (w 0x1a3437185e10cb2 0x3b7c0078aa70366 0x5545588539152a 0x11c454c8a590272))) (q (q (w 0x64422a83108247 0x39143608aac8273 0x1156546850b1d2a 0x55455881231da1) (w 0x11d42cb899c8247 0x16ec2e08a951522 0x26720aac58d14b2 0xff42af80db0366)) (q (w 0x1d7a238ca9107f2 0x2ab450f8ed505c2 0x1e9434f86c10d8e 0x24444a0845588aa) (w 0x2a344708b7518fa 0x31f449f845488eb 0x23a44768b2d1646 0x11c42da8a951cc6)))))))) (q (q (q (q (q (q (q (w 0x1e441fe83fb08ea 0x2a3452c83370b1a 0x3b443f48a7302aa 0x11560098ee882ab) (w 0x25045ba84711dbd 0x1dc77a44718aa6 0x37546b84475951a 0x398a29cc791066a)) (q (w 0x94a2cbc3fd07f6 0x19e43d281c7064e 0x23a45968b23127e 0x113c02f8a950b2e) (w 0x14e450f86ed1442 0xfe40598aa10d46 0x197a059c79107fe 0x3b7a346c45f0a02))) (q (q (w 0x38f433d46e385c2 0x3a7c3ae87090d26 0x1bb429d83ff07f2 0x2cc51086e30d1a) (w 0x165c4748b230ad6 0x1e92346c7910a76 0x287c4cfc3350d7a 0x165c596893f0d1a)) (q (w 0x5c6de45978f22 0x3a7c31e825709be 0x1e94371865f064e 0x11243768791154e) (w 0x2a8429c8a1f1442 0x9c2346c53b1c02 0xb64169881106c2 0xa840eb8759109e)))) (q (q (q (w 0x1a2c384827d0e5e 0x2f2c33c86750d0e 0x1a344a0893f1646 0x1a8c29c8a1f0dda) (w 0x165c54a8e011542 0x2a9c4f683fb0166 0xfe40008aa513d6 0x14ec17b879107fe)) (q (w 0x137c371875e8167 0xdc29d8787085e 0x2a7478280b30922 0x124652c81550f0a) (w 0x398c07d85db1529 0x24fc41a8b2d0286 0x14e43d28aa11292 0x124450f83350d7a))) (q (q (w 0xff41fd80b300c2 0x3c143c28a9d0f22 0x3622059ca5902aa 0x1b4c59684951cc6) (w 0x14e43d28aa1127e 0xfec50f83350d7a 0x124629d879107fa 0x113454a810d1649)) (q (w 0x197c35186211542 0x1e1c54884710f4a 0x127c24a8061066e 0x14ec05984910dda) (w 0x55452c879107f6 0x2ce7828785153a 0x11c63c883370f49 0x214c45a80730a45))))) (q (q (q (q (w 0x124632784a3094e 0x9f4248847503ad 0x19e433a8e4508f2 0x25044a38b231876) (w 0x2cc54686bb08e2 0xfec3c28a9d1e0a 0x29641ff83f90002 0x38ea000c74705ee)) (q (w 0x1e944a08b751df2 0x2ce2f38791066e 0xf7c13287810e59 0x138c39e838f07ea) (w 0xb841aa875f0eba 0x196c55389ed035a 0x1af45508a1f1dbe 0x1994059869f0d46))) (q (q (w 0x67798a590002 0x1152059c0131dcd 0x3c720ebc529154e 0x1e444cf44558c1e) (w 0x2ce55380b288e3 0x3b4c78185ad0001 0x11d62c987a48003 0x512248c63d0bc9)) (q (w 0x129e70084a380c2 0x239441a8e63152a 0xfe41fe83fb0abe 0x2a84548832f0f22) (w 0x14ec3be8a9d0d46 0x25043d2852d151a 0x157c46d8b75165a 0x1e441fc83fd01c2)))) (q (q (q (w 0x45488a3d065e 0x157a000ca5902aa 0x476841559d9e 0x18f432080b28003) (w 0x3c040008ed28a47 0x26741c48d1e8003 0x184c30a8ab50a5b 0x16b454845398bce)) (q (w 0x3af2000c0011e02 0x3bfa2cbca730fc6 0x3c4c52c468d8002 0x14e454846e3956a) (w 0x1b8c32f45398c1a 0xbac196868d0a72 0x45588eaf14b2 0x1a360d9835c8a73))) (q (q (w 0x14b228fc6a10a3d 0x2ac2296c5e70c12 0x3aba371c0011d42 0x3bf43ed48b59856) (w 0x14b432f86210c7e 0x1e5c3d788cb12c2 0xbac397873b0166 0x28f45488ab5186a)) (q (w 0x1dec3bc87750eee 0x2a9c69186d1064e 0x2d12465c3ff07fa 0x27041e48115180e) (w 0xff41fd863f133f 0x19144cf49eb8c42 0xff41fd89eb0166 0x19162918a950c42)))))) (q (q (q (q (q (w 0x15ec478889117ed 0x287c53981fb021a 0x191451e835906ae 0x1e6c3108523152a) (w 0x414704457b864e 0x3640388dd30c8b 0x6b44ce89771382 0xd7434681fb036a)) (q (w 0xbac193879b143e 0x2ad2346ca59147a 0x206417f87750706 0x2a44070856111ca) (w 0x1a341ad8a7308aa 0x455883f907fa 0x28f417585e7064e 0x15ec32f877b14b2))) (q (q (w 0x1b8c55688cb1542 0x29640008ab10a72 0x246459188b488ab 0x2a3454e8a1f1e2e) (w 0x1eb469686dd0dd6 0x2ab44658aa108aa 0x29641ff83f90dc6 0x115629c80011562)) (q (w 0x7cc5508cf11b15 0x2c8c5e5823b1e2e 0x230c45d88b910c6 0x1b14166807508ee) (w 0x13ec5568a8d12ee 0x2cc0eb85250a56 0x10428583f907f6 0xbac296452b8f6e)))) (q (q (q (w 0x179451e8a910a5b 0x2964295877b0ef2 0x11540008ab10246 0x45588ebd0082) (w 0x1e744f58eae8a57 0x148c27e8a950166 0x2ac452c80410a56 0x28f227ec4550002)) (q (w 0x1e74193835913d6 0x30bc3758aac8a57 0x2a543ce852b0f5a 0x14b455a45238a46) (w 0xc9c51e85e51522 0x1eb43bd87790eea 0x2ac40918a590dd6 0x3a8455641238002))) (q (q (w 0x455885230246 0x48e27e8a1f14b2 0x1ddc54885ab18dd 0x2ab454687790eea) (w 0x48c05981d70a4a 0x115428580011562 0x2a843cd8c2e8167 0x165a091c7ad0db2)) (q (w 0x2ac452c812306b6 0x2cc29a8aad0002 0x1dd46c5412388aa 0x11dc45d8b230eee) (w 0x48c50f86c500ea 0x455883f907f6 0x2ab42978a8d0a16 0x2cc29b89770a6a))))) (q (q (q (q (w 0x3ae473140b388aa 0x170c54a8a910f3a 0x2ac4059858d0b7a 0x29641fe83fb0002) (w 0x43f58a988003 0x48e3138be68167 0x11347128edb0d35 0x1fe454c41d78dae)) (q (w 0x11563ba8ab50002 0x287c0eb8e931541 0xc9c22a8a7306b6 0x2cc55686e90f5a) (w 0x1dec51e82eb0b7e 0x48c52c445594b2 0x115454a80011532 0x36547758ab48247))) (q (q (w 0x23845e08c7d1e4a 0x1de45488eaf1d66 0x454c85af14b2 0x51222ac123151a) (w 0x296419684fd81c2 0x2a445a488e5106a 0x48c54685af0ef2 0x148e75780011532)) (q (w 0xd6c0f98be114e5 0x31740e3825704a2 0x1dec51e82eb065a 0x184039897705c6) (w 0x239444888190a46 0x1bac3bc8a911692 0x2a342d78455143e 0x29640598aad0246)))) (q (q (q (w 0x2ac2000c0011532 0x1a02000c0010f76 0x87c37b40b3838e 0x115622d85828247) (w 0x94a291c53b093d 0x25043d2452b8422 0xbe617c88c68a5b 0x1eb229bc5df0c95)) (q (w 0x2c8c29645398dae 0x5741b9452d867e 0xe6e1cd899c82bb 0x2b7203fc07f092d) (w 0x15865658aed0b22 0x125471384df085d 0x165e0708b3e8af7 0x23ca346cb430625))) (q (q (w 0x2b5c009800d002e 0x1b8e15787428d8b 0x1d5a3ddc2d11715 0x1f3c1d4873d05a6) (w 0x140c02c845e916b 0x11e245cc495093e 0x232e5d284390446 0x25de1e083c7172d)) (q (w 0x4f21d3c3a71335 0xa84101499d80c2 0x2dc24cfc6870d16 0x3a440649c186a6) (w 0x181c24840d581aa 0x27ae1a087a48923 0x1e7451ecb430621 0x29665968b33021a))))))) (q (q (q (q (q (q (w 0x2a36589800d1c3d 0xee01d80310499 0x2dea4aec95d05fd 0x14c2bb4aa18d9e) (w 0x24fc4488b2d0626 0x1e92552c1171292 0x2d2609f8aa79b3e 0x15ca473c54711cd)) (q (w 0x2db621c8ba516da 0x2c9a5c5c7e31429 0x1a2a593c0770872 0x7040de87990872) (w 0x2e6e0938b9a972b 0x1dec5f0c7dd1421 0x2fde205867897cf 0x2d22603c1c10376))) (q (q (w 0x1f9c5084c1381b6 0x2f9c3c08a14985f 0x31be3c587a497cf 0x95a669cd9f0289) (w 0x1c40a24cf180c2 0x35c675283129a3f 0x27d26c4c10d0625 0x17cc6194d8b8ef2)) (q (w 0x36563ef8a0c9867 0x367e4fa877917c1 0x375634b850308b1 0x28046c0870b1419) (w 0x360634f86e50dd6 0x362270fc1df04ad 0x277c0df81bd065a 0xcbc3d24d8997ce)))) (q (q (q (w 0x28145e58b949c77 0x1bbc36c890b13e2 0x36225cac69f1b02 0x277c0dd8c5d16de) (w 0x32626c0cd9f17ce 0x7040df833d1dba 0x19ea6c4cbe713be 0x24cc48883030f7e)) (q (w 0x239446d88e11032 0x7040dd81bf0abe 0x1eb23dfcbe713be 0x3bbc2ae4e3d8b8e) (w 0x27c471e89fd0be6 0x2e541a987bf0816 0x1ddc5008d8913b6 0x3842a381c1037e))) (q (q (w 0x367c2ca8be713be 0x15723dfcd8113c6 0x220c4998bc10f72 0x28441a08c9910f6) (w 0x151c07085950f7e 0x277c0e081bf1b3e 0x6b44da47b997ce 0x1fa42d289e7020e)) (q (w 0x2cb43f389fd0fa2 0x151c0e081bf1266 0xdd45e347bf8b26 0x1efe3df8a10936b) (w 0x32645f3834113bd 0x2f9c4ef87bf10f6 0x1ee450a87751422 0x2e563bf89f48f7f))))) (q (q (q (q (w 0x1ee63dc8a150f7e 0x32fa3dfc4311829 0x1e543dc4c15819a 0x301e35f8c068f73) (w 0x19ea5c5c7751715 0x206448883030f86 0x3842d188e511c2 0x27f44f885f30816)) (q (w 0x16f42df8a151402 0x1eb43ba89f50eee 0x6fc375835b0ef2 0x2f9c4ef81c10376) (w 0x2e2c4f387b913f2 0xcf403b8c748f87 0x28044f8840b0d7e 0x27e43d687770b7e))) (q (q (w 0x277c3e189db0f72 0x36fc4f849f597ce 0x1ee44fc858d0b7e 0x38419387c313b6) (w 0x278c62e88831066 0x2e2c4f381bb06a2 0x126a63acbe713be 0x1a2c20280610862)) (q (w 0x1a9c3cd86790472 0x301c4f881d7140a 0x244463a87771402 0x21ec4408bcb191e) (w 0xc9c1a889e318ba 0x7040dd81bd13ea 0x2e2c4f387b913f2 0x2f9c4ef87c313b6)))) (q (q (q (w 0x277c19e8c98837b 0x301c48a881917ce 0x1b743748a0113e2 0x362c3e189db037a) (w 0x6f63ba8a151b2a 0x13fc37a41c1985e 0x276e3ab875f0f87 0x1fa44fe81b313cd)) (q (w 0x278e0de8a110fce 0x279e38f85350ebd 0x6f450885ad1729 0x16ec29d84a693eb) (w 0x1aec35189f1140a 0x1ee44fc877d1402 0x7044fe88831066 0xc045d5894113d6))) (q (q (w 0x1f9450681bb037e 0x264406c878b13ea 0x2f9c4ef834113c6 0x27aa0ddc1bd1422) (w 0xe8c5d841bf8f16 0x6ee0dd8a148383 0x6ee0dd81bd17c1 0x21e20dec3ff0cc5)) (q (w 0xffc46244a787fe 0x1ee63518d548cc7 0x36da43cc6a31b91 0x1e3c23a48c58d46) (w 0x26463678b7c88eb 0x36924efc5a71ab1 0xccc64d49e38d46 0x27d62d78dc093e3)))))) (q (q (q (q (w 0x39824fcc79d1cc5 0xcb42cb49fd8b76 0x239e2c888e68b2f 0x2cba500c6bf1af1) (w 0x1e745524a058f32 0x3960728c3c941b 0x22d2346c79d0d19 0x167c09a48b58daa)) (q (w 0x224003808a826b 0x3dc00480f88113 0x3de3538dee8117 0x280207cc7930a3d) (w 0x17ec6ce451f8b56 0x131e2638c229403 0x284635886bd15f9 0x12b250ac0c50b11))) (q (q (w 0x307a552c5e90be2 0x1a8c2968b2f8cc2 0xbe42af452d8f1a 0xd046ad894096fb) (w 0xd045054b8b93d6 0x13c6074a0b93d6 0xbf414b8363017a 0x306c18982350602)) (q (w 0xbac44888631032 0x2e560dd81fb0f36 0x2e5411a827505f9 0x7ec17588631032) (w 0xa944438234972b 0x7ec3cd86a71b42 0x2f4405488781ee 0x19e4189802b009e)))) (w 0x2eac5918b330602 0x4175885d10b6 0x73c3cd86610616 0x2f60dd81fb0d4e))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(2,14794586003383372529668),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,732891937394475107831146151941),(23,128450877253388956818538501),(29,6789194545579405975685),(32,15099961385),(39,108203214755541699262603271),(63,65289669010057028514750597),(68,109962438246537),(69,116560313417877),(76,1067447680156934276),(78,3189150858733221330172583010611119795462086660),(79,314292731255246468189317730161955249549109068986220561),(89,1062977070777794597),(94,8215262344313597444535217314766889),(97,130869245464505973024653331),(99,102265185853589),(103,168797668150216573936684183447023231483908),(106,123615801299355078483943430),(107,10330573028832829308933),(114,250091696365813772688004620293),(120,8117540287063193264261),(123,13208364209366676987945),(124,1612350795918647366),(140,1744450650320982405170890815881220),(145,9150634525732254580777),(150,117659959279767),(152,124825944730198057176080406),(154,2393581851056341321034930112110612),(156,2393557084698699248605933741490198),(169,968373436358566035),(170,1785062519713513841494781069770772),(172,999920078253432979),(174,855787295844065427),(183,11400358069474808725516),(187,2810137),(209,1121523314164293729),(221,35),(222,222108194734179),(223,1693419987324829749),(224,1139543210634780829),(235,9187518998432269648040),(236,10773348923201055662084),(237,10773348927599370608644),(244,841825826218405936610255470601),(245,1026919682631073957),(246,3449191),(247,1026919682362613892),(248,1026919682631049348),(256,767558491468895913001336619015),(257,10846928735012546469894),(258,10847144907794660253702),(259,10847144912193109417990),(268,819750800968704134),(269,1035923583082487942),(270,1035927981531652230),(272,108205022599515166275854434),(274,1117002666804453463),(276,2150183033198643116711202311913476),(279,6896643259562672841280904940371988),(280,9298185943824139460677),(283,31133234447846165530722324),(287,833265998501306502),(303,14794766160564486242338),(317,115456917310237956664705086),(335,93696104703966975552249871),(337,8117540287063462060180),(340,125732343802867218601263118),(344,101167352111254),(349,122105418783587037975224354),(359,2271892338242268744948661323317264),(378,14905230450026009223186),(380,1032478869355378394698168442901),(390,11437260579666835849238),(394,9187442420738211446838),(437,1270082716897075218),(446,102763306898245296610058260),(453,1080989263015518249),(455,8633945525140149616802),(456,8633945525139679756445),(461,869298644078583836),(466,828761848849604741),(467,9334917296341484306460),(468,9335106447525364908189),(492,105565935550622),(494,136900472963112),(507,80273342496835),(512,887298196832829572),(513,896305396087570564),(522,11953868503918762827780),(523,11953940561512800755716),(531,1026937276964864197),(532,954875284611965060),(533,1026932878649892996),(534,1026937276696404100),(535,1026937276964839556),(545,12027664488512367419398),(546,12027736546106405347334),(547,12027736550504854511622),(554,69521425955105635424600198),(556,963883583378350214),(557,1035941177416278150),(558,131957435981998),(559,1035945575865442438),(568,13872496534515737878569),(570,13872496536164938457144),(584,1139534415481462938),(593,1261083218116280340),(595,218259904036963),(598,15053020595190753755202),(600,923326993851793540),(603,932334193106534532),(606,986377388634980484),(608,119860593524899),(611,126034354072504369630814285),(621,1085498367650930864),(635,886400735277397600364078424134),(636,126941269766614630185615374),(638,10330573044777560219656),(655,12101519022650443767849),(656,12396716470724299653136),(657,72846340934460285912645768),(661,70126220762173494038659208),(662,36573806527533662142373929),(667,1008928926910234782),(668,1121523315305423032),(673,15975263204590680948772),(688,9298122900031526633561),(697,12617996333166656798742),(700,10367493556174091501590),(701,586853704731496090487578239174),(715,1261055730124251189),(716,1008923978503233625),(721,102762421346446116274118676),(722,103367511432038939215175702),(743,74961702720203633743077461),(746,12986944727089064575003),(747,12544213862120780636180),(749,1040450275608436886),(750,124826092304153396034289690),(769,2515296122367639808584604935618594),(785,14610298741271156064322),(795,122407650373614628820762655),(802,11474127045665124155400),(817,224307217989731),(830,16912769145),(838,6937351635686232000505113481625622),(839,1121523865665331384),(840,70428452361209932601024662),(866,981901280825409620),(881,131957436039345),(883,8597047484457519939624),(890,131407076245678),(906,13429734148748914294828),(907,13429788193594314162220),(917,1080994217999302828),(918,1135037413527748780),(924,13503521126143398363182),(928,131957436235982),(929,131957436039342),(930,1013428127551529110),(947,309517654471344368206515503124),(953,15790962431127678763058),(988,13208413748962578186278),(989,8633945523490613698722),(991,12618469216075400274002),(993,131407076270254),(1016,138551350992993),(1023,14351864145614343290884),(1024,1535775855203237908),(1025,14499438098204019703812),(1026,274853821881965740856030101538),(1027,14647012050793696116740),(1028,126033025614159698469126149),(1029,14942159955973048942596),(1030,15089733908562725355524),(1031,9924825742699498405954),(1032,14352044302795457003554),(1033,15384998937023700566036),(1034,14499618255385133416482),(1035,3514653),(1036,3547445),(1037,84931392655893696445202454),(1040,16912769137),(1041,117658684211351),(1042,3481873),(1043,128452426897000134244352014),(1044,968380035106267295),(1047,131407076188334),(1049,3514649),(1050,3547417),(1054,3416349),(1056,139104864895060),(1057,3547421),(1058,3383583),(1060,1540278907021320247),(1061,3514655),(1062,3547423),(1064,10810269458237556883522),(1067,3252519),(1071,136897519493157),(1073,3547433),(1074,14757656497436332810258),(1075,14352044320389790793794),(1076,12581242475300793319484),(1077,14499618272979467206722),(1078,63140865368410444705342629295335899156),(1079,15089914065743839068194),(1080,14794766178158820032578),(1081,14942340130748496445506),(1082,1040453574210543817),(1083,130568047225458517709733902),(1084,13208413752811003355174),(1086,1396146674501730335),(1087,3449141),(1090,943342954769967026144683524116),(1091,7261357684282834028440857761620004),(1093,3449143),(1096,3547447),(1098,3350841),(1101,129202415255684),(1104,160950945671164982053652693012),(1106,3547457),(1107,3252549),(1109,3252551),(1110,3285317),(1111,3318085),(1112,207996898847158477818943389702),(1114,5132046388158065644493244875423901),(1116,591805464962424588981524570308),(1118,1540287703248609311),(1119,138550545686580),(1120,9335106449725394895010),(1122,13208413748962577801223),(1123,15385134061506068627506),(1124,14610298737421724516418),(1125,487338849888236706186831970438570788069413),(1126,15938536383717355175986),(1127,80273342496875),(1128,756685010740740136),(1129,1026900988382969956),(1130,309521885785468468857410125844),(1132,900800198816596040),(1134,1387155418501275701),(1135,3449173),(1137,109960826789897),(1139,31133566489239492302766102),(1141,3449189),(1143,3514711),(1145,954843394345042004),(1149,864771401797632064),(1151,3514721),(1152,1134987379439861884),(1154,1080944183911415920),(1155,963850593599782998),(1156,819735405523927094),(1158,2535603289261842429467073706270749),(1159,8855391997672062066729),(1160,3481957),(1163,2941225),(1165,102763306749625409194074141),(1166,3481959),(1175,1035908187637710950),(1176,1008886589873487968),(1177,15237560108916392214578),(1178,810728206269186100),(1179,657604719426961424),(1180,869295344739147911),(1181,30528513220563176547229734),(1182,75261388186638102420684822),(1185,7221300422609028972431230869250068),(1189,1032473428561865710277509947433),(1190,1134992872366907445),(1192,1121525515468800072),(1193,1026930674324283433),(1197,3383679),(1198,3434459051264638490172088500874360307222364164),(1206,1117012568181407864),(1211,2150158270771006118244576951369762),(1212,15385071003414905503780),(1224,8523427204579471057065),(1230,1261083218116001812),(1231,59488916131983744046680402108340305926),(1242,139102985756733),(1248,1121515067961434281),(1249,711649014467035166),(1261,8892393620598848618670),(1263,3579051193655133184008),(1265,36573991003988746660413476),(1267,9335137996365679403184),(1269,13872496543862660726837),(1271,103669742742809814099181590),(1272,1261056277866684423),(1274,12101532540045925842961),(1276,12617969311018801217591),(1278,1013430876867518665),(1280,126035128849273411341033549),(1282,1022571721747150195846537592854),(1285,299617156656059775173943246868),(1286,933433389199311043900706537479),(1288,1035953266741813289),(1290,972895730300788883),(1296,72846082639502610793832584),(1310,56830784658964547859598668365763633174),(1311,954873080286224471),(1324,124825059259460919809736759),(1325,3969674219586581375372662935562599130225475618),(1338,540425225560827177691266369660657860788228),(1350,1080983771162443888),(1351,8855464075059792781364),(1353,8855464076159304409142),(1355,8412616104406569263134),(1357,1026930674324349033),(1359,8412616117600708796470),(1360,1040457421293019305),(1361,8412670170691841892436),(1362,123314344747336099095494722),(1363,10367615169857845919800),(1364,12618117933655130808342),(1365,8855464092651978825812),(1367,1080990362527146085),(1369,1135011022027219100),(1371,8892344075504718643407),(1395,981902380337037398),(1425,3416421),(1426,28413003779752412733161480),(1427,31133418915280304415776799),(1428,11363577188362517651506),(1429,8412616116501197168692),(1430,3383639),(1431,107598235332395619655786537),(1432,59489240650537402473281076778280206358),(1433,3383607),(1434,2547993),(1435,292180447927029763677280714772),(1436,35666558688428590413291542),(1437,3416445),(1438,28317776298905680239081928889019472716925268705284),(1439,10330568541177932865556),(1440,84931392682915844300881942),(1441,12617996333166656643094),(1442,93694961032856553415680031),(1443,12544200349122673844244),(1444,36574359943366671505473556),(1445,8560158544446727987336),(1446,10330559518033947312136),(1447,11363464596172608782365),(1448,14093843957549575594046),(1449,136351589531745),(1450,12147720312),(1451,1135030814108516382),(1452,1135030809477513246),(1453,1134975282261262366),(1454,108203214782563847118823494),(1455,8006751685094735937600),(1456,2810197),(1457,1117016410699595806),(1458,1116958684728524830),(1459,2531613),(1460,12654862798066708676628),(1461,36573474423088291454156820),(1462,255046176938117856474140295190),(1463,2548021),(1464,1121515067961442473),(1465,7221379649562506678158902086107156),(1466,3416405),(1467,11363739315200122454036),(1468,227799103071384261606796066828),(1469,1044962120432017577),(1470,567647482688692371098211988829132670017573),(1471,1044962121573015718),(1472,227806659927749087301724176396),(1473,1121520016703086742),(1474,1121515067961417897),(1475,8412724170455587283040),(1476,1121528812863561912),(1477,2454463747326441790823180771172372),(1478,16711122996),(1479,1139543212245614780),(1480,16979525716),(1481,16979230772),(1482,39555880037955102833183513466938091224204889587716),(1483,2150158270771006118241827568320546),(1484,16979525684),(1485,968375087236718727),(1486,138555109081185),(1487,109959216431156),(1488,8892199942722308997289),(1489,3088693),(1490,13208332683068834390054),(1491,9298185943824139755625),(1492,8560262140434176327816),(1493,3416373),(1494,1116972980930379896),(1495,1139543211641512124),(1496,1139543210634739869),(1497,10367340416192292995092),(1498,2793781),(1499,12580931688989460824084),(1500,1785062519713513823478733091405844),(1501,12581165904211053658180),(1502,2109620692289638961272484285153300),(1503,7010591510958125162646),(1504,3514709),(1505,72846340790327503502999688),(1506,1044936279962443912),(1507,139102986403949),(1508,13909259411126936551444),(1509,3383655),(1510,869295895434485910),(1511,131956428709984),(1512,131954281226304),(1513,7416419872882348327024),(1514,9335065933273479381197),(1515,136355548954689),(1516,12544182333623511703572),(1517,14905446625006743552034),(1518,123158188204128),(1519,819740899793092629),(1521,8892402627796627202245),(1522,1040432681274646678),(1524,72846562187285185305059464),(1525,9335137996364538290345),(1526,36572293687334791498874900),(1527,85838345315539249942134796),(1528,101166009729078),(1529,3579082729299831734292),(1530,72845197092194933510815880),(1531,107598235323386772274618404),(1532,3121461),(1533,3121509),(1534,27808540860944495960834068),(1535,136903559659604),(1536,396363500144205855),(1537,2793769),(1538,2531625),(1540,3210116313280453992468),(1541,11363568181163262910484),(1542,2150158270771006118228631549427716),(1544,11363464596172743024676),(1545,299617156656059788918039748630),(1546,990910679572062229),(1547,2793801),(1548,103064763441275221303672900),(1549,93696104730989123407880230),(1550,1396151622304178214),(1552,13134568226422340083780),(1554,2810167),(1555,732891939054749636707565772838),(1556,102762273731957281459183645),(1557,107598124629397786098835497),(1558,8412616123095850721344),(1560,8855464076159572877366),(1561,102763306790159455443656724),(1562,623994626362167588914137268428),(1563,11474298200596664598550),(1564,103669742715787666243502102),(1565,3514697),(1567,102762421323925919114084425),(1568,98966516178965),(1569,292182262422707962826025254932),(1570,1873545827256008712),(1571,3189150858733424164177580376735060671508693009),(1572,869298094524981415),(1573,12544200349672429477908),(1574,6896781864114308599321605406228500),(1575,1085498367919587409),(1576,623994626362167588914137006252),(1577,99135643847059385736527913),(1578,8855464086055177527368),(1579,8412616116498780954676),(1580,8412616117598292582454),(1581,70730683680981960566825122),(1582,1387155418165714980),(1583,14610298719827390726178),(1584,93696104897625608222597158),(1585,8523296573793340145704),(1586,99135754527523827993837609),(1587,1080989261941514281),(1588,11400574283493642354724),(1589,2531609),(1590,1391660667127365640),(1591,1693419987324829752),(1592,6896781862905272022681340308914196),(1593,900805693085909013),(1595,105565331554361),(1596,11363577186163293044772),(1597,11400641839687277518884),(1598,3481929),(1599,1481732657393074184),(1600,257518127491198470974341283848),(1601,12138353964002841231380),(1602,92368641007625),(1603,11437260579666835849247),(1604,2793753),(1605,2810165),(1606,1785067471473744751977227037753366),(1607,3481897),(1608,2433305),(1609,1117009263874285657),(1610,138551351017569),(1611,27808540860944493679116296),(1614,3449113),(1615,819741999438938135),(1616,10367322400144314630164),(1617,93696104703966975753502742),(1618,1013430327178879174),(1619,138549740183592),(1620,138552692973652),(1621,10330573028834439921669),(1622,732891031327367257607480066056),(1623,89464237222579010938413094),(1624,1008923975550230568),(1625,8523260544995784310824),(1626,14315051745353585434628),(1627,7084252354570109820981),(1628,963886880570155060),(1629,11474145060614866092052),(1630,1400667866382123028),(1632,107900466575600955592851492),(1633,138551887863880),(1634,2150145892881844370974053398265860),(1635,89464679944436779632107558),(1636,138550679838774),(1637,9150125545298156249152),(1638,257518127491198472071571210248),(1639,131953475952692),(1640,85837127803408787481796628),(1641,1697905441788559368),(1642,1544783052176261128),(1643,11274756136),(1644,12544240884268099248157),(1645,12544348968460132958237),(1646,1134993975838171159),(1647,136904633712742),(1648,17613853160286055090968586459025743899),(1649,138555109081201),(1650,41210733388109899868707539066578862216),(1651,139104864895076),(1652,846786653983331405525146026057),(1653,7121271975399778410646),(1654,250091696476507755075499884552),(1655,105565935476894),(1656,8560118009301034106889),(1657,117658348609669),(1658,136905305260084),(1659,1607833449241149448),(1660,103064763441275221303656456),(1661,972895730301067411),(1662,972895730300936327),(1663,9150553435095270719608),(1664,136902084034612),(1665,123709488152726),(1666,1117016415599001628),(1667,136901277941812),(1668,10367484548974702526484),(1669,1013416031110463518),(1670,131954818129992),(1671,131955623436372),(1672,6896583826352857004366684597256212),(1673,1135024764445753439),(1674,136351521906729),(1675,109413756493959),(1676,107900466719729889510457352),(1677,7221379650771543236786418746949652),(1678,16108052605),(1679,10330573028833634713617),(1680,101167350997015),(1681,1121528813870317752),(1682,127558852329543),(1683,127558851551271),(1684,3088727),(1685,1013431976379195542),(1686,1121528813467541688),(1687,846777897163235461),(1688,4706053881015717925517961905356932),(1689,1080990368634101844),(1690,138552827387990),(1691,138552693170260),(1692,138553901129830),(1693,138550679904310),(1694,127558852092039),(1695,812122821762932697843544236040),(1696,8892402626148500578480),(1697,1040432681274491015),(1698,16913358969),(1699,136352327770232),(1700,131403989049519),(1701,8892402627797768069296),(1702,138551350992960),(1703,105565263962176),(1704,108203214782563847118823462),(1705,9335119980315687198784),(1707,27808540860936799379423240),(1709,1032468592268291441402105470996),(1710,17614360195764927671581866039235985412),(1711,14647012062339642089476),(1712,13208332683068297371689),(1713,1026926824623685648),(1714,74961333785352945877303326),(1715,3088681),(1716,1117018059497611305),(1717,139100838273117),(1718,10330573044777560039443),(1719,227807566732767238920819957780),(1720,113945612182512014228504598),(1721,9150589481488032718968),(1722,7261716721353962852075719434764389),(1723,981897982156210240),(1725,767558489734897463723628347399),(1726,869299193969549462),(1727,8052809885671217246543739221196831),(1729,10330573038180490354710),(1730,93696104730989123407855647),(1731,3137817),(1734,12544182333624451366965),(1735,864776896066879509),(1736,307042983687519092713074475052),(1737,13429788193594314162225),(1739,1603340298196131876),(1740,9298127387684947132540),(1741,1932075027944079368),(1745,10330573044777560121349),(1747,462801633332171637981056993653843742998532),(1748,58337423119978537816129564),(1749,36574359943366671505473544),(1750,13134568226422474448964),(1751,107598235323386772811522116),(1752,138550612820052),(1753,14610379814311725465649),(1754,1071984270166909129),(1756,72846340826363998915141768),(1757,99135754527527676485877801),(1758,108312969494662),(1759,10330573038180490354708),(1761,1040435979809579158),(1762,8634103167071704154212),(1763,1040449725718405270),(1765,12147720276),(1766,257518126605642150600849391624),(1767,8191322747112812363911),(1768,1603340298196131908),(1769,93696104703966975552176159),(1770,70126220897290830721892486),(1771,579421832775745762476176982148),(1772,2271899778577775274351287710793772),(1773,12064648055249806393410),(1774,1085495069048758447),(1775,7121289990349184696495),(1776,74961592143371465166717048),(1777,972895730301067399),(1778,972895730502393991),(1779,886400735277397600362400391175),(1780,6004063715209713628989395980025864),(1781,12544200351321898524740),(1782,16644571233),(1784,7708197100478522779962659396091940),(1785,732891939128536614101445804040),(1786,1482849),(1787,127558852591655),(1788,1040453574143418569),(1789,125732639139953822296227878),(1790,3246879188791133986824),(1791,70126220906306276918108296),(1792,72846304000439192561197192),(1793,9150670547930928717944),(1794,1134993975838253151),(1795,2941239),(1796,1400650271914360840),(1797,1896046230925115400),(1798,227807566732767238920819957789),(1799,8892384591956164354210),(1800,8032705744873831698114162874482754),(1801,138553766740065),(1802,122060219670551),(1803,138554572144737),(1804,16913399905),(1805,1135007169977245719),(1806,108202698242201285109932073),(1807,70124486732196270763475077),(1808,70125667467949770584162437),(1809,574473094970082794893887996036),(1810,8560329690579020873862),(1811,8560262142083443769477),(1812,574473094970082798742581878982),(1813,65289669010057028514799751),(1814,7969916788280344584325),(1815,8191327264457543311495),(1816,2941209),(1817,981902380201853007),(1818,8560262142083443261511),(1819,107599010100150317097787465),(1820,136352864411737),(1821,113643491687322916674265141),(1823,12027664488512367419431),(1824,28317776302989068642133190450579977017155106521092),(1825,108203214755541699263078479),(1827,855785096552505513),(1828,12544240884268300673029),(1829,2190757759251544668354817846444052),(1830,136905305161768),(1831,131952670613544),(1832,35666706275905724880248852),(1833,138549740380200),(1834,102762421323925919114010644),(1835,136350716665896),(1836,105564391579688),(1837,139099496185896),(1838,138549739921448),(1839,114852565098902885036040252),(1840,8302025743849005637833),(1842,812120101569158107083049582600),(1843,8892375604549595537584),(1844,11275083816),(1845,8855464068462723014696),(1846,131404995559591),(1847,1121527164670107745),(1848,136904231419944),(1849,2150158270771006118234128973406212),(1850,8486475169636828758150),(1851,2028429149014349121198275170451460),(1852,6752265023136403062824),(1853,103366958029716727928627222),(1854,1085498363892047953),(1855,1035923583082487959),(1856,855785096552300583),(1857,307042983687519092713074475045),(1858,31240913386210107012432263249245265173528812208132),(1859,9187523506980571906232),(1860,19608344260406572436277187413438677014),(1861,103669742931986839857840166),(1862,136900472635432),(1863,28413151358217949831938068),(1864,99136086640982995342229521),(1867,1035925232349929606),(1868,569509848836932696514374058118),(1869,124523196739434889154707464),(1870,1139540463198052540),(1871,8892393620598513279152),(1873,1013416030305058844),(1874,3088695),(1875,11363464596172743024660),(1876,93696104744499922289967126),(1877,122060287959175),(1878,1121523315305422983),(1880,9187528000683587739782),(1881,1531272257522393141),(1883,3579051193655133184022),(1885,10330573038180490199057),(1890,10330573028834440093718),(1891,10330573033782376579092),(1894,1531277205324726301),(1895,12580949705037439189012),(1899,8892344075504718635209),(1905,1071984270166843593),(1906,2924853),(1912,93090424327065744601137181),(1915,70126220901794978964242566),(1917,1139540462862344349),(1923,42041724001885539835292774635983650992),(1925,118761685901462),(1926,1396180759362314271),(1927,2474746155116483258299711521964052),(1928,93696104730988573517824022),(1930,125732122414916735919751176),(1933,128452205653178585480462344),(1937,126035018231857714196570165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687892,get4 s2687892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20645ca801f0601 0x2e56185800105d6 0x10543d8854b1199 0x133c3a48d931016) (w 0x19dc52d802308ce 0x12c5ca89150cf2 0x248c05e8239046a 0x45ed8811115e)) (q (w 0x1a9c3458d610616 0x221c330879b03f6 0x3dc37f81cf05d6 0x154446647b18376) (w 0x331446645518f6a 0x364445387b3082a 0x1ece0dd84cf1192 0x23343ff85491969))) (q (q (w 0x1ec43d987b50aa2 0x119c267874904ee 0x2e5448a86790cee 0x1bfc6b0830b0002) (w 0x8e4025823501ee 0x1e6c0fd86a70d16 0xc022a8c1bb0cc2 0x19411c474983aa)) (q (w 0x6ec73b47b383fa 0x1c8416e875e8f6b 0x229e5da830485bb 0x19e252dc6171335) (w 0x2f2c63e89111196 0x151c61f88db11c2 0x1f3a5cac6610b22 0x2cb43464be189be)))) (q (q (q (w 0x4042bb468d9666 0x10e42cf8be78a9e 0xae473e4c078f32 0xc047728678981f) (w 0x4fc0bb85a4983f 0xd8c1b2830e9847 0xa5c6308688985f 0x1e645864c3d8536)) (q (w 0x10e43434c618f1e 0x50264cc66118eb 0x32d619b8c9b821a 0x32fe3f287dd163d) (w 0x37126aac7e715dd 0x170432f4d599602 0x4042ba4d798a76 0x40421f8c0c9b03))) (q (q (w 0x30360dd8e7b0ae2 0x36263cc84390aed 0x1db4204870d0ce9 0x44417983128e1b) (w 0x11c4346893e8223 0x11c619a85a1021a 0x34a65548d2908e9 0x2c3a6c5c7e115d9)) (q (w 0x1aec5634d918fc2 0x2bea54dca9b1606 0x9f438b4d958fba 0x9f63b686790cea) (w 0x4c0068017126d 0xd3c18e4d9d930e 0x2c8c4a14d9f87a6 0x25244a088191b43))))) (q (q (q (q (w 0xcfc2d680e113d6 0x15402c85849b4b 0x37062268ca49b6f 0x37161e481150619) (w 0x15d203fc42100fd 0x1112318c1070c62 0x18d45cb4dc9916e 0x2ca26f7c1bb0c5e)) (q (w 0x41c0a14b2985da 0x2760dd809c9c7b 0x27a670c1bb19c1 0x6ec402409f8376) (w 0x35760dd8d5c900b 0x123ffc1bb0ffd 0x6ec40140058376 0x33160dd8cc49007))) (q (q (w 0x201a406c1bb1019 0x6ec40548078376 0x2f6e0dd8bda9017 0x21ba623c1bb188d) (w 0x6ec62f486f8376 0x20460dd881098bf 0x97a40ac1bb1029 0x6ec53a425f8376)) (q (w 0x369e0dd8da694eb 0x2e5a08cc1bb0231 0x6ec15d4b978376 0xb3e0dd82ce8577) (w 0x33a6bfc1bb1afd 0x6ec45840cf8376 0x180e0dd86029163 0x39026afc1bb1abd)))) (q (q (q (w 0x6ec7424e418376 0x25de0dd89769c8b 0x3524aec1bb12b9 0x142c3af40d58376) (w 0x398e0928b828377 0x39de40588590409 0x39f653286a314cd 0x2f6a742c6cd1b69)) (q (w 0x73c5134e939016 0x1bd43ac4e9595c2 0x19dc26787168eb3 0x3a860e78661165e) (w 0x80a757c777160d 0x308a101cc5f10ae 0x24c242bc79d021a 0x2bd400b800d0026))) (q (q (w 0x1c7c29887549d6b 0x3af640684ac9d73 0x1dbc181866b0ecd 0xc4c3b786888cd7) (w 0x252449f88911796 0x3afe08f85868ecf 0x14ec760c7190ebd 0x2f8626e8be09d87)) (q (w 0x38ea764c1cf0601 0xd41274e3b8f22 0x16742b84ecb84aa 0x3b4668a8cd68b3b) (w 0x3b4e51285ab1445 0x3b562d985ab15b5 0x38476cc0d91345 0x316e0e28c5a9db7)))))) (q (q (q (q (q (w 0x169268ccd190ce9 0x10cc2ce4edd8b2a 0x308a2cec78b0c6a 0x9ac1d54edf820e) (w 0x115c34d4ee184c2 0xa6c39c4ee78426 0x3ba61c08ef08537 0x28fc55d85a91599)) (q (w 0x3bae2038ebc947f 0x10842b48033092d 0x3bbe3ef8b1a9ddb 0x1e74196810d0621) (w 0x41c2ba4ef385d6 0x2b5a77ac7950c72 0x2dd46264ef98ef2 0x31364a489411032))) (q (q (w 0x3bfe0e78efd98de 0x3c0658982e11461 0x1c14383853b0ea9 0x1b1c3608f009e07) (w 0x3c163f28b129e03 0x73c11e4f0985c2 0x1a5c02f86949e27 0x1dfc6a24f178e0e)) (q (w 0x3c763c08d449e33 0x3c745274f1f962e 0x232445584449e3b 0x1e946b3823a9157) (w 0x3c6678c8ad69e43 0x2c5a792c7751635 0x1df46a24f278fca 0x3cae0fd8c1a9e53)))) (q (q (q (w 0x3132796c7e71d69 0x1df42f38d59039e 0x12fc25d84b50f9e 0x7ec6434f2f8e0a) (w 0x3bbe3ba8eee990f 0x29aa798c0e10281 0x3cce0f981fb063e 0x3ca63bb8f29162d)) (q (w 0x252479ac8350281 0x3c9e7938b129e6f 0x11c2794cf291601 0x7ec11d447183f6) (w 0x3ccc11d4f39866a 0xb947824f3b8d4e 0x3cf65188071130e 0x2c6c2d6877f15ad))) (q (q (w 0x323c4a287a50fba 0x2bd40208f3d1e76 0x1a9c1f582b90fce 0x3cee79487931462) (w 0x16b40708f2f0f49 0x3a743c08ad7149e 0xd2c5274e9d8e0a 0x3a746a24f2f839e)) (q (w 0x3ca43c98a310d4e 0x12fc79683ed064e 0xfb679d84b50976 0x221c13f837b17b5) (w 0x2f2c17e8677017a 0x217442d8bab1646 0xbac58d81cf046a 0x29ac3ba8a4f03f6))))) (q (q (q (q (w 0xae4193835106ae 0x3ca435386610df6 0x9fc3d840bd9462 0xbac79582fd0782) (w 0x2f2c5998bab0f26 0x2174591867710b6 0x1bee3538661039e 0x1ec618f8e7f0641)) (q (w 0xfac13686fb14d6 0xfb458b80bd0d06 0x8d2443cf291462 0xae40e788871e66) (w 0x28c479486a707d6 0x2f61f68b17017a 0x293a443ccc10ced 0xfb458b877b017a))) (q (q (w 0x330619e8a30817b 0x2f4660877b149d 0x3b1205ec3ed162e 0x1bec11a43ed9066) (w 0x351678480bc9983 0x2c6c6a28775162d 0x39fe21c84729a8b 0xb8458987df1a89)) (q (w 0x1fc44d40bd817a 0xba410c853d023e 0x1a7436d86d300b6 0x2b5c6e3844d1b6a) (w 0x16b45628ae715ea 0x99c2d985a10b62 0x12ec25a826d0e0e 0x8fa03fc58d097e)))) (q (q (q (w 0x1a5c10cc7ad06a2 0x2c243838ead0dae 0x16ac77c423f817a 0x1fc58b823f158a) (w 0x1fe05e8b090b1a 0x1b44133ceef1625 0xc7a136c0bd1612 0x3472174c23b03e6)) (q (w 0x16f410c489b8da2 0x3c5c737845915ea 0x1c1c13686970d2a 0x86605e8b090976) (w 0x39bc57a85c7047d 0x2c2438382190dae 0x3c0c7824219817a 0x2c5c7968219162e))) (q (q (w 0x12d425d84bf0432 0x9b6086868c847f 0x28c403982df130d 0x3c0403f8dbb08f6) (w 0x2c22346c219162e 0x347638380bd0d2a 0x28c466381f30d2d 0x2c4c28d898705be)) (q (w 0x30ec346850b0eaa 0x1e944a4894710c6 0x1fc38282b9066e 0x1c1c05e8b090f16) (w 0x86458b8ac51e02 0x1dc7904cc78862 0x84451883471a8b 0x331c535869703e6))))))) (q (q (q (q (q (q (w 0x8fc5628f011a3a 0x2c243c5807f0572 0x86458b8707017a 0x21f40d689d2847f) (w 0x86458b833703e6 0x2524448869d14d6 0x37224e9c3370f4a 0x8647934cc7901a)) (q (w 0x2b5c3c38a4e9a3b 0x314c11e840b039e 0x36745188d5900e6 0x347417282e10d92) (w 0x252443182b9158a 0xcdc3d289471876 0x2f4584878b14d6 0x2c5c11f869f00fe))) (q (q (w 0x12d425d84bf0432 0x37263698f0498a7 0x86458b843118a6 0x314e11f80bd1612) (w 0x2f4584878b13a5 0x2c5c34f807f0e0e 0x8fc6298a6b0432 0x12fc10c8b171e5a)) (q (w 0x2c5a4e9c4b50976 0x37245624a6b8fce 0x2524431823b00ee 0x90451883470f4a) (w 0x1e2c03f82b903e6 0x86458b80bd1612 0x3cbc17442418d3e 0x1b4c6ac88e3047a)))) (q (q (q (w 0x28c468e82e50d92 0x2f458483eb0572 0x1a7c25a84bb097e 0x1a32174c9d3047e) (w 0x36745898ac50a36 0xba416f82e10db6 0x1fc3d289471876 0x1a7c10c8b170f16)) (q (w 0x8fc120869d0862 0x1c1c25a84bb097e 0xc7a05ec0bd1612 0x359c05e42e9864e) (w 0x274c12082e90f4a 0xfac3c5823f0d3e 0x1fe10c8b1700fe 0x2f6189877113f1))) (q (q (w 0x2a1210cc04119ad 0x232211fc07f0fd2 0x3c92120c5ed0bfa 0x171c22c42e98fc6) (w 0xba458b44b58b7a 0x1fe03f8a85047e 0x8fe3dc856f0619 0xba613c827f0ced)) (q (w 0x1a9c0fd81cf1981 0xbb41778d5c8977 0x1a364038622897f 0x22da22aceab08a9) (w 0x11c24e9c443101a 0x252444881fb047e 0x8f211fc93f1796 0x17c67e447180ee))))) (q (q (q (q (w 0x314e02f845a950b 0x99a5cac6b31729 0x1c14383807f0eae 0x33f60e382569983) (w 0x34764cf880b10b1 0x1dd458d889b1981 0x244c61d851e9137 0x102c518850b165e)) (q (w 0x2c4c4a886eb0eb6 0x1a7c03f87050e0e 0x10e407c49519982 0x2c243ef89509acf) (w 0x2b5c3bd8a4f1136 0x226e3ba8b1b0ef2 0x226c58086dd04cd 0x102c09a42679982))) (q (q (w 0xcec0708d5a826b 0x73c17e489b8b56 0x2bd41338a6a92a3 0x7cc6568f1c94d7) (w 0x30ec6dd84310d3a 0x1e944a4894710c6 0x28c42d98077068e 0x1b4c36a8b01158a)) (q (w 0x99c58b878b0d92 0x1d6c28587570d3e 0x1fc3828b130e0e 0x28c62058f188d3b) (w 0x3c7a57acd5f18bd 0x28c45804b0984ce 0x1d5c1338b170dc2 0x1c1c3ad853b158a)))) (q (q (q (w 0x2b5a518c07f0e0a 0x28c437b878309fa 0x251c41a8c3b08fa 0x293c1a089eb1292) (w 0x261c2d980731612 0x29ac29d8541158a 0x1d6c34f850b0d3a 0x1fc38287070eae)) (q (w 0x99c58b8b130f16 0x13f607f813e80ff 0x11f433c806119f9 0x3842058d5a8d3b) (w 0x1c162f58dea8def 0x204449147078816 0x28c66ae868a930f 0xb0e0e582c30479))) (q (q (w 0x293e0e884130cf1 0x29ae0fe84410f71 0x12b2562c6351191 0x3845c54ad78c6a) (w 0x2c2603b847c9603 0x2c4e62f81f9100d 0x99c58b87e500fd 0x404085880c80ff)) (q (w 0x2c5e036880684cf 0xc8258dc3750f9d 0x2f9422d4b8b869a 0x12c02480bc9983) (w 0x205442a40bd821a 0xecc5ed4cfd840a 0x185c77d43b38776 0xa7415286889b93)))))) (q (q (q (q (q (w 0x37ae01b8428854b 0x502660ccc10b15 0x15da74ec0650216 0x3bbe133880d0882) (w 0x36be2088daf0ab5 0x1c0c12e88651265 0x303421f84f684bb 0x14403825d1192)) (q (w 0x13de5e58b2d0a8e 0x219643888f70c01 0x126c24c853b0b95 0x10c4251c4a310e3) (w 0x99c56b4ef98ad6 0x976380825c9e03 0x131c6e885d1019d 0x147c2058c3f0876))) (q (q (w 0x25045918b750a8e 0x13cc06f89471876 0x12b43838444819f 0x3af22e8c80d116e) (w 0x7ec07b81110dfe 0x88c6cb886a8e0f 0x331c22281111166 0x102c20980bd0e0e)) (q (w 0x157c65a85d7099a 0x252441a88910aba 0x2f2c4a08b2316ea 0x151c4fc84f31092) (w 0x2cb40868edd0b26 0x2f63c78475127e 0x33c2638dd10ba1 0x2dd4663851f0816)))) (q (q (q (w 0x251c61d89411646 0x33e06980df09e6 0x26ca088c39d074d 0xe9e54589d9034a) (w 0x2764263c3d31af9 0x1e043ee8a711516 0x34a408380fb0fd2 0xa5410345d1868e)) (q (w 0x35da103c239047a 0x2d22383c6090c2a 0x1e3c2eb84f70202 0x2f2c53585d105ee) (w 0x19846d78a4f127e 0x11d44a08b751646 0x21262a38593068e 0x13da65ac0710479))) (q (q (w 0x36bc42480d30c5e 0x1e3c3308a6b149e 0x2dd417b85930a8e 0x24fc5e589411646) (w 0x13de2e8834708ea 0x18945a482671549 0x151c2c9855d0f1e 0x212623a894116ea)) (q (w 0x99c40680650281 0x15dc001844494d7 0x21ac1338a6b1166 0x2c62001c635095a) (w 0x104c3c080030fba 0x157c2eb84cd0816 0x164c2a3878f0aba 0x25045ba8949106a))))) (q (q (q (q (w 0xd1c23a893f165a 0x15dc02982388007 0x81a222c10b00ca 0x200c2bb88550266) (w 0x218c2a38445019e 0x37c49f8b2d1292 0x1fa46a7413381a6 0x1f746d48a709b2f)) (q (w 0x4cc06681c70f02 0xd1c23a800301b6 0x13dc6cb878f0b26 0xe6c18440038ba2) (w 0x19e406680db038e 0xffc539834b0abe 0x2c8c5ba800107f2 0x8fc3ec80f68267))) (q (q (w 0x2cb40868edd1796 0xd1c3c78475127e 0xa5c6d78dee847f 0x1dbc178823b0396) (w 0x28340328445061a 0x224411f80cf03f2 0x2c8c5ba894910c6 0x151c4fc80bd1282)) (q (w 0x2cb40868edd0b26 0x1e3c1a38475127e 0x3dc4f880ce8477 0x2f476e823b0dfe) (w 0x4cc001810d13f2 0x24fc41a8b2d1796 0xd1c23a89491282 0x1fa42c985470f1e)))) (q (q (q (w 0x41c26389b88007 0x1fa450e8d2901f6 0x2f60018a1b19ae 0x1e0451b837d1d45) (w 0x157c20988491452 0x28bc50f85930a8e 0x335c23a894116ea 0x2f43f48003143a)) (q (w 0x3de0d98cb0819f 0x2f406780db132a 0xc3f48a1d0ad6 0x26542b580f6817b) (w 0x252441a8b3f01b6 0x24fc596810d1dba 0x2f43c78cd708ea 0xe3f48003143a))) (q (q (w 0x24cc0ed825905e9 0x215442985d3040e 0x198c03b84331c8a 0x99c3da88031016) (w 0xfec0858101021a 0x2f62668b2d0ae2 0x2f2067c6df1d81 0x404086800504ba)) (q (w 0x2cb42b883fb0216 0x179c6a987ce817b 0x4ce3f28a6c81ef 0x40405e84390f69) (w 0x2cb42b883fb0216 0x1f741d340bd899a 0x33aa11dc3e103b7 0x8fe53889d90696)))))))) (q (q (q (q (q (q (q (w 0x7cc11f837d0475 0x2f4011802d0472 0xbdc2ae855f0f02 0x25045ba894910c6) (w 0x34a4083810d01f6 0x24fc2a3878f0b26 0x76a11dc34708ea 0xf8411d80db0f02)) (q (w 0xc69481071b2e 0x13bc25641db868e 0x143da825d1b76 0x40408683f904ce) (w 0x1e3c6d1823b8ade 0x30ec49f800305ee 0x3a740ed85d7128e 0x157c2668949106a))) (q (q (w 0x2dd42a385930aba 0x2d241a384751282 0x8fe1a385930f1e 0x272a12ec7811515) (w 0x2a0a17ac1a50366 0x6cc577439b8fe6 0x189c06d87851352 0xc0ed823f1b2e)) (q (w 0x8c23387b483b7 0x8c2338228847f 0x8a62bb814109e6 0x157c2668edd0bae) (w 0x28721d3c5470aba 0x1e1451543ff8fd2 0xe32001c1db0006 0x73c18282ed05d2)))) (q (q (q (w 0x198449987e91476 0x180425485d3198e 0xfec40588990f1e 0xba63e3830483b7) (w 0x76a233cda5039e 0x2c8c40c840b0fba 0x15742af84cd0216 0x29ac47c894116ea)) (q (w 0x151c3c7857107f6 0x34a4080893f165a 0x164c23a8949106a 0xea407b44c782d6) (w 0xa4c53f89e91516 0xbb45ed87e900fe 0x180425585d31266 0x20d40b58a6b11f2))) (q (q (w 0x81c0e4880b037a 0x200c42a87b50872 0xfec0858101047e 0x4342668b2d0ae2) (w 0x2dd42af855d017a 0x24fc4a488631282 0x151c2c98d2908ea 0xe6c72240bd8f1e)) (q (w 0x1ed421980bd0bd6 0x34a40858101098e 0x2cb43c7857107f6 0x15742af84cd127e) (w 0x25045ba85470b26 0xebc3ed40bd88ea 0x13d463c876b0642 0x28ec52b84ad039e))))) (q (q (q (q (w 0x151c2b883fb1506 0x73c1c0830481ef 0x17b43f480f6837b 0x256c591881903b6) (w 0x1574266810d01f6 0xfec53588f90216 0x24fc596878f0ae2 0x252441a8d290202)) (q (w 0x2dd42a3855f0816 0x3de2c984751282 0x3dc1be8467132d 0x15744a488190f1e) (w 0x25045ba85470b26 0x51205ec0bd08ea 0x20d405e80f7847e 0x34a408581011292))) (q (q (w 0x2cb43c7857107f6 0x15742af84cd127e 0x25045ba85470b26 0x97c44b40bd88ea) (w 0x368c05e41db871a 0x11d44a488350b26 0x97e3f48a3a817b 0x3b441af80bd01c2)) (q (w 0x291a05ec79f0006 0x41c1bec9bb035a 0x1f9438b438d9a52 0x36940e7830504fe) (w 0x24a44a48819071a 0x1e3c2b883fb04ce 0x1334694893f165a 0x151c2c9855d0abe)))) (q (q (q (w 0x3dc23a894116ea 0xfec0808949106a 0x24fc596878f0ae2 0x157c2668d290216) (w 0x2dd42a385930aba 0x3de3ee84751282 0x41c07b82f51881 0x164c05e8da31a52)) (q (w 0x3b4423a8949106a 0x2b5a05ec79f0006 0x31e437e82ef14d6 0x8a207bcda5039e) (w 0x3a745968a4d0476 0xbbc499422987f2 0xe9c11f87030e02 0x3c0211dc5770282))) (q (q (w 0x36fc3da423f949a 0x8ec1fc8e9d0202 0x175c74e8b2d0452 0x15742af84cd07f2) (w 0x8fc5a442298a8e 0x157c26683f90bae 0x25045ba85470aba 0x3dc3c7859308ea)) (q (w 0x13341fc85d71032 0x8a42a3855d0abe 0x25045ba89471876 0x11d449f8949106a) (w 0xc768878f0b26 0x28ea05ec0bd0f3e 0x291c62087e90366 0x1df445f40f781c2)))))) (q (q (q (q (q (w 0xc07b80bc8453 0x3de1e98324817b 0x20d42c98da30179 0xc76884751292) (w 0x10cc25640bd8f3e 0x42c08082670f6a 0x1f9c05e423b87f6 0xdfc0e98304817b)) (q (w 0x6b405e83fe847f 0x2f469481071372 0x28a43cf80031da2 0x99c5a4438d817a) (w 0x104c1cdcad70f1e 0x157c2668a2f143e 0xe342eb85470aba 0x164c23a894116ea))) (q (q (w 0x2864070879f1da2 0x32aa1d4c0bd0006 0x12b41ffc2670046 0x1e3c1d483a70c6a) (w 0x24fc5968949106a 0x157c2668a2f143e 0xe342eb85470aba 0x2dd405e8a1901c2)) (q (w 0xc76884751282 0xe6a001c5930f3e 0x104c2eb855d099a 0x2dd42a380e10abe) (w 0xe362c984751282 0x41c1cdc1ad1371 0xe3f380028753 0x125212ec25d1475)))) (q (q (q (w 0x2bea233c6d30a76 0x1e045ad44758f02 0x131e10b869a8957 0xf341e881c504e1) (w 0x13de03f83210646 0x24ca014c01f0051 0x81a2e8c7030e02 0x1fa46a6420790aa)) (q (w 0x1f6615e8c5e8dff 0x21260e4837f0609 0x1c5a429c77d1a21 0x73c4a1830504fe) (w 0x22b4219841684ff 0x180447a88f710ce 0xafc62f4417899a 0x17ac46442bf858e))) (q (q (w 0xb143ec42c78bf6 0x180652d8a7c858b 0x15742af84cd0f69 0x2bcc30b89ac8fb3) (w 0x225e3be8abe90cf 0x249244cc77d15dd 0x357434448ad900e 0x23de0e2831e91eb)) (q (w 0x23e60e483850609 0x26b657d8781148d 0xda61b4836502e5 0x3142138c07f04e1) (w 0x1fc1c749f180fe 0xe4603f8390871f 0x2302506c07f1869 0x1fc00648c180fe))))) (q (q (q (q (w 0x4e03f8012801b 0x383a00bc07f002d 0x1fc6eb4a5b80fe 0x1eee03f87ba94d7) (w 0x316a45ac07f1169 0x1e04526407f80fe 0x30d6006893495af 0x2f2628c3b517b5)) (q (w 0x5c48040bd843e 0x5c009892e98b7 0x6944d74cb1801a 0x1b6c24a4ceb950e) (w 0x30e0a480c29a9b 0x12645a584df0e59 0xb8429d86ed0ebe 0x3845e489ea9697))) (q (q (w 0x2d865b08d889793 0xbd44d381ad131d 0x5c0098c349aa7 0x365e0d98c40986b) (w 0x5c4684da5948e 0x198433b4da9801a 0x375e0708a389b5f 0x267a6f7c0e11375)) (q (w 0xd34001499f809e 0x340098c5a9c1f 0xddc1bf8bda98b7 0x3c060708a469da3) (w 0x15da781c7190d01 0x198433c4f058876 0x3c5e0708a509e13 0x3a7a782c1171e09)))) (q (q (q (w 0x27e44cc4f198dda 0xb8c37682549e3b 0x71441183229e3f 0x3c96285865e9047) (w 0x3c9e16982d904e1 0x3b12794c6ed04a2 0x6cc4df4f2d820e 0x6b44de4f2f834e)) (q (w 0xd040838b489e67 0xf541384f3b8f1e 0x30642af43d587ae 0x383c1aa8a5687af) (w 0x28e41a78a3a9833 0x30345404c199832 0x151c37386db0826 0xcdc69446e794ee))) (q (q (w 0x4c00c4c0d821a 0x2bba707c00d002e 0x266a79eca470f0a 0x142c23e4f3f8bfe) (w 0x14ec376875c9e83 0x2bc45508aee9e87 0x30e17780c29543 0x36a27a2c8c107e9)) (q (w 0xf341384da98026 0x81614e82049e8f 0x2cfa7a4c211063d 0x1e044d94b3f866e) (w 0x3cce7998a629e97 0x12aa7a6c781142d 0x3d3e3f386390fba 0x3d3c5238d0b1475))))))) (q (q (q (q (q (q (w 0x3d2a7a7c6390fce 0x1f7423a80db0366 0x1f9c2554f4b8fce 0x84441744ab8fba) (w 0x2fd45a58f518412 0x26741708f4306aa 0x32fc53887850462 0x20d45ba855f0f02)) (q (w 0x41c2d288f111d2 0x164c3c7854708ea 0x1f743f380030956 0x3d3c6068f4f1e96) (w 0x365c51d44759a9e 0x2fd47a888708957 0x101452086ed1e86 0x4f42af806100e6))) (q (q (w 0x294441a8b7505c2 0x16943f288f111d2 0x25c40d689bb020e 0x306451c84ab036a) (w 0x11d45238a3b181a 0x15ac2a987e71e9e 0x164c3c7879f0a8e 0xf447a344758006)) (q (w 0x2d2e3848d188957 0x3baa60cc7e7148d 0x4844984d4f881a 0x37c4064eeb8236) (w 0x102c1d340d381a6 0x1fa423a4f478abe 0x3c040d38dee88eb 0x27aa6f7c2f71882)))) (q (q (q (w 0x157c7a5cb751282 0x1e3c2a38def1e9f 0x18e431384750b26 0x3d461ea83209bdf) (w 0xd041c683ff074d 0x156423a85930f1e 0x18d431784cd095a 0x2dd44a4883507f2)) (q (w 0x27ac49f8b2d1282 0x37bc23a85930f1e 0x1e3c2c984751792 0x1f9c531438d8a8e) (w 0x151c0708f4e87ff 0x37be23a85930f1e 0x214e3f488530dfd 0x3d3e4cd81071e5d))) (q (q (w 0x1b9c7a9c3410945 0x15ac2a98a8714ee 0x10c41fc84050f3e 0x151c3c785930ae2) (w 0x275437684a28dcf 0xd0408381ad138a 0x1e7c2b585530dce 0x15c40288431080a)) (q (w 0x1462a3878f0b26 0x354a251cf4b10a5 0x193c1a08d29020e 0x2cb411d85708dcf) (w 0x27ac1a0893f1a52 0x102c25186e70bda 0x1e3c2a38461081a 0x13342ac84750b26))))) (q (q (q (q (w 0x3b2c0f8824e8477 0x1b9e1a08d288947 0x24fc41a8b2d00a1 0x3d3c4f585ed1292) (w 0x11d405e85930f1e 0x142429c4cd0ab2 0x6cc0d6898f0bda 0x252449f8835165a)) (q (w 0x1b9c42989eb020e 0x1e3c3f487e50476 0xe3423a80bd0b26 0x1466f784cd0ab2) (w 0x10e455085e91c89 0x151c2b8859d0862 0x103420585930f1e 0x3d4a05ec4cd07f2))) (q (q (w 0x1f9c57b8abd0dda 0x15c421880bd0fca 0x252449f8835165a 0x15ac2a9805113d6) (w 0x164c3c7879f0a8e 0x1564202838d08ea 0x6b452b40519bde 0x34a408389bd0fd2)) (q (w 0xe3423a80510682 0x1bd2028c05107fe 0x1445e440bd8a4e 0x11d42c9878f0a8e) (w 0x8ee13c81d880a3 0x3032001c0510005 0x11d2001c003071a 0x3cec4e8405181c2)))) (q (q (q (w 0xe363f38af3035a 0x246c2ff838910d1 0x1fa41c68a8287ff 0xc2c9847500a2) (w 0x1b646ea869a8007 0xe3645d847880a3 0x1a6a23ac0db1361 0x2dc22acc0511a2e)) (q (w 0x1f8c590459d8b8e 0x1b9e15a845c8bd3 0x214e297841d092d 0x2e02434c4cd10c9) (w 0x2a862fe84110126 0x3c7a5e4c6611a31 0x1cf434b4c0d8106 0x375674589f89a53))) (q (q (w 0x30fa432c41110c9 0xe9a5b0c54716c2 0x223c5ba883311de 0x1bac3d64def9112) (w 0x3a2e0f982529c8b 0x313a78fc7e114c5 0x10e464c84730e5e 0x3d2e4448310989f)) (q (w 0x27e279acf3511e1 0x17cc5fe4f4f965a 0x14400381f09ea7 0x71c7454f558506) (w 0x94c7aa82549d17 0x182430a80169eab 0x156e5dd855a9eaf 0x2eee4cb83a31475)))))) (q (q (q (q (q (w 0x351a23dcc7d08f5 0x17fc4d88f598366 0x18e47474f5b8006 0x6cc23a8b65020e) (w 0x3d6c57c87e31512 0xc5aa800315f2 0x3d765e58b5c9eb7 0x3d6e2ca877b1eb5)) (q (w 0x3d6c3bd800316a5 0x313c384855a96a7 0x236c5e5840b0cc2 0x151c61f88e118fa) (w 0x30fe7938e9e8ab7 0x3c9e38d841b0d01 0x2c2a7adc5df0c39 0x3d865878f5f8fbe))) (q (q (w 0x2bda7b1cd0d1595 0x15627b2cafb0fbe 0x17fc2ad8a4b0422 0x6cc3bb89971492) (w 0x167452086eb0ad6 0x294c1ad8e450b1a 0x18e468545598006 0x28e408681b3127a)) (q (w 0x294c3ca8559127b 0x291c51d8a510006 0x29543f087e30fbe 0x1fc694455996a6) (w 0x1dd42ac407f84e2 0x15660018b5314a6 0x239c4748b7516f9 0x102c2c885471b12)))) (q (q (q (w 0x19c0a048e78cc2 0x27646898ede96a7 0x3a225bec7950ad6 0x3d9e3ca8635087e) (w 0x2cb44198bc1074d 0x23741d3c87b1106 0x14610880509ed3 0x4fa7b4c10d1ed1)) (q (w 0x3db61828f6b98d6 0x2ccc7b7c3b91de5 0x345c2014f7190f6 0x145c21c83d69ee7) (w 0x24021ebc5470816 0x3a6a7bac11b0242 0x3a6e3988439140a 0x1b3c1898e8b18b9))) (q (q (w 0x2ac45828def074e 0x1b3e175832d01c2 0x1c52336c66d0abd 0xc2f44715930e) (w 0x2d843de8674930f 0x2c8c330840b11ce 0x239e2a38d8911d2 0x261e00189871511)) (q (w 0x3a3a745c7e115f1 0x275c08386390b9e 0x3a2c0708003035a 0x1d7a745c0030ab2) (w 0x3a2c5904f778a62 0x2ff24c3c9870006 0x41c0708e8b8a8e 0x261e2ca89869ef3))))) (q (q (q (q (w 0x3dee5f2812100a1 0x15ac53f855b1502 0x156e3bb83530dd6 0x156a7bec7e314ed) (w 0x261c3ca87e31e7e 0x3cfe2f38e8e8ab7 0x41c31c813111b5 0x151c3f189bf1a22)) (q (w 0x15647be80e10f2a 0x261c1a987770b3a 0x3dfe4778edc8263 0xf245a28639111e) (w 0x1f8c52b89bf021a 0x4c417b879518ee 0x55420583a68263 0x1e74070854711ba))) (q (q (w 0x29da1d3c10d05d6 0x295c1a9859d0ab6 0x246c47288350b2e 0x151c0d387e31336) (w 0x156409889870ab2 0x156e2bd8e9e8263 0x3dea7c0c6211685 0x1c247254f7b86a6)) (q (w 0x2c3c627c661189e 0x23845e58c7d1ef6 0x2b2c118855f11b6 0xd4c75787770b3a) (w 0x1e5437585470ad6 0x4341dc8b389ef7 0x2df43ca8f7b14e2 0x15644c380e10676)))) (q (q (q (w 0x2a1a098c1311516 0x3dee3f18b7d8fbe 0x3dea7c1c6d90f59 0x1e745334f858262) (w 0x34f47aa4f878f32 0x1b641a9821100a2 0x3da60708f689eab 0x2cb41898d2713f1)) (q (w 0x3d563bb8f549f13 0x2c7a1dbc3b71671 0x4c47c28a8b0fda 0x1f8c3f08a7c8263) (w 0x2bea7c5c1311f0b 0x2a2c0988f8d8fde 0x1bac7b141319f16 0x1c240dd4f8b8f5a))) (q (q (w 0x2fa234ec69d0377 0x3e3e3ae89f10926 0xe241ff866b0d39 0x31f447288190bfe) (w 0x102c2af88e11222 0x3d540d989aa8cd7 0x3e466fb83128d3b 0xbac086832d0862)) (q (w 0x22444cc89ab1e3a 0x3c7646d8b2d11ca 0x3e4e0e181c5049d 0x1ebc335869d1e39) (w 0x102c2af82f70f2a 0x172417080e10a8e 0x15ac1ad86eb0f5a 0x313a335c4610aa6))))))))) (q (q (q (q (q (q (q (q (w 0x17240d9866b0f32 0x15ac2a986eb0f5a 0x236c5e5846106b6 0x102c2af88e118fa) (w 0x3d84335c0e10a8e 0x261c36c85590262 0x30c46cf89d48d3b 0x3ec08381f30e16)) (q (w 0x239c5d28e4b13f2 0x19943cc86610872 0x157c46d8bcb165a 0x239e07085470816) (w 0x15ac17b8f551ebd 0x1f7c46e8a6c9863 0x1e540d98f1d0712 0x30c447288190a8e))) (q (q (w 0x239c34e87ad0b92 0x1184205855f0cd6 0xd6c2a3856b0aa6 0x156407089870262) (w 0x352429486f48cd7 0x1c2434ec7570ebe 0x3d54473c7af07fe 0x239440c88dd14ba)) (q (w 0x6cc4d0891b0712 0xbdc2a3856b157a 0x30c61ad86eb05c2 0x8445bd848904a9) (w 0x367e60089ca989f 0x19a47874e4b834a 0x269c1c483ff02aa 0x298c175832d1c96)))) (q (q (q (w 0x151c3ca87af189e 0x1bac17087ad01c2 0x4f20aac35b0b3a 0x7cc0838d511c62) (w 0x95c12782f500c2 0x1cb41ff828b134e 0x12bc293875f0e12 0x19942a387af0dea)) (q (w 0x1e6439782e101c2 0x3e3c0aa8d4915e2 0x199417086eb0f5a 0x165a17ac35b0b3a) (w 0xbac2a389331056 0x198417a8a630f5e 0x16740aa8af10f32 0x261c098835b1862))) (q (q (w 0x3d8a0aac66b0ab2 0x3d9217ac1550cd6 0xd6c0aa82f50b3a 0x5563f089870262) (w 0x2c0c37582e111cd 0x3d540d989a90fbe 0xd6c17b85470ad6 0xe241e48d5285eb)) (q (w 0xcb46f783a70622 0xbd453282eb021a 0x1e540708aef153a 0x261c098877708c2) (w 0x2afa17ac55902aa 0x29721d3caef0b3a 0xe9a334ca630b3a 0x4c41ad82f50eee))))) (q (q (q (q (w 0x5563f08155130e 0x3d5458788bd16b1 0x167456583e10ad6 0x165c53842f586b6) (w 0x236c41a8b2d05ea 0x8c217ac2f711ca 0xbd42af83a78eee 0x4c41ad85470b3a)) (q (w 0x15640708155130e 0x2c3c1eb8b0685eb 0x1bac36c86e5163e 0x154c23085c90f5a) (w 0x3dfa1ebcafb0ad6 0x35444ec891f020e 0x93c1fa81f307a6 0x1d7c396828b051a))) (q (q (w 0x1bd458784af0a4e 0x3e3c627872f1a92 0x2c7a335c66505c2 0x189c3ca866b0fd6) (w 0x19ae1ad8b710dde 0x384086832d1845 0x1ddc3358b0691cf 0xf5c56588e714e2)) (q (w 0x38417a8afb0c4e 0x4c41ad85590f2a 0x3af2098c155130e 0x4c20aac441087e) (w 0x21942ae41318b2a 0x2eac5ba8ee90abe 0x15dc016841685eb 0x3ba4180855f0aba)))) (q (q (q (w 0x223c5d58b7511de 0xbac2a383111112 0x105e4f785a487af 0x18bc1dc82f51e95) (w 0xca417585470c6a 0x181c309896c85eb 0xbac1948ea88cd7 0x239e3f58b1c90cb)) (q (w 0xf5a4c3c3b118a1 0xca43ce862f0772 0x27be0d38af887af 0x18e476f4b598006) (w 0x31464eb8c318f2a 0x156419d80e116b2 0xb041f14b598006 0x8fc59483b310de))) (q (q (w 0x20b44198bab1146 0xb061c0833b01c2 0x4fc0a2806904cd 0x2a8425688730582) (w 0xe0419d80e10a8e 0x262a451c62f0c6a 0x26c455888a30356 0x2ca610883249147)) (q (w 0x102c44d80731889 0x38c61c0833b01c2 0x99c16080691955 0x2a8419d84ad10e6) (w 0xb062a380e10702 0x1794104815f04e1 0x1bd2550c3d5064a 0x3ae44f382d31652)))))) (q (q (q (q (q (w 0x18fc5504b298dda 0x2fac1ea8b2912da 0x2a86509853b0dda 0x5d405583b307c5) (w 0x20644218145047e 0x239440588a5106a 0xcec070855d01ca 0x13ac16040ab8702)) (q (w 0x2ac2f385ed1542 0x6ac4c58e311592 0x3ec080810b163a 0x1e544518c230fda) (w 0x38455881310a8e 0x26c42ac8af90676 0xc628800316b2 0x3962ac833b01c2))) (q (q (w 0x3921d9c3d50649 0x3960018a6f0fde 0xc0728ce70261 0xcec070885681cb) (w 0x3ba46358596914b 0x275a550c2eb0676 0x4343ce83b713de 0x23724f7caa11362)) (q (w 0xed45d5886f06fe 0x2ff44168aa50762 0x27bc76386251672 0x3943ce810d114a) (w 0xc55885470676 0x3c62072c55901c2 0x1c3c3e78b1d07e2 0xc0c3b786770e12)))) (q (q (q (w 0xf2c0b68bdb03a6 0x2840ca818f0786 0x20344058ac9095a 0x4f4031806900e6) (w 0x213440c80c31646 0x17b447888e9106a 0x1e547478edd0bfa 0x15640708ab10a8e)) (q (w 0x6d44c581b31362 0x6b44eb8639020e 0xc09880e51512 0x1a403987b4831f) (w 0x2dd409e855f00c6 0x23c447488350186 0x1e547478edd0bfa 0x30e08380e10a8e))) (q (q (w 0x26c45588559031e 0x18e40da898b0366 0x39454481ad13ae 0x41c31c8f3f0006) (w 0x156407081ad13ae 0x63e00180e51512 0x2be21d8c38511b9 0x6cc57c43b5835a)) (q (w 0x2eac1d88bda8c4b 0x20b431b83bf078a 0x26c476285fd1672 0xed44eb8f790c4a) (w 0xec6196810d1562 0x2be20edc27903b5 0x117a0c7c003031e 0x23042bd873f0e7a))))) (q (q (q (q (w 0x1d7c1fa875d0e32 0x2c7456482e10dda 0x1944285851d0a32 0x30a42fa8b7511fa) (w 0x6a40d2898b1362 0x15ac2a9893907a6 0x189c509834f0a8e 0xefe25583f4876b)) (q (w 0xf161a782e10e42 0x1fac2f38b1d0f9e 0x284c1d187951886 0x17d4747451d8c4e) (w 0x275c083851d1362 0x172c0708627076a 0xed62a9856b0c9e 0x29bc196862710ad))) (q (q (w 0x394544818f076a 0x4c42ac800301c2 0x14760418256831f 0x2f9217ac2f507ad) (w 0x53c0cb43d786a6 0x63c3ba8130829f 0x65e083813e8263 0x15d22e5cbcb0aa1)) (q (w 0x102c5dc46379872 0x2edc2ae4939839e 0x242c43185ca954b 0x19840e78677122a) (w 0x2c8c13f45cb85d6 0xcf466b4b299756 0x2ede3b78bbc96b3 0x73c62e49399272)))) (q (q (q (w 0x3bcc4448def1756 0x169261cc0e1021a 0x102c49c4c519e6a 0x6b44e74939839e) (w 0x353e1fc8d4e9c63 0x105e31c83c9082d 0x238440c89111285 0x31243d84ea991ca)) (q (w 0x18a476f4c49863e 0xd5c1a88a389d73 0xc144da89429d7b 0x31d63cc8c74936b) (w 0x157a763c73b0d31 0x20645ba8c5d0ce2 0x4342d288f111d2 0x297278ec0e10a8e))) (q (q (w 0x50279aca630b8e 0x34b45204f4b98d6 0x27e27afca4714a2 0x222447483130d0a) (w 0x151c175832d1e46 0x1d72342c10d0f32 0x45420b4f618e76 0x3de63ce82eb082f)) (q (w 0x339a7bfc6bf19cd 0xc7a7c7cb1d0d6e 0x1af45774f958956 0x14ec38c8f979452) (w 0x3e6634f875d0eae 0x280a7cdc33f19ad 0x277435e8f9d8efa 0x1cf43f38f989f3f))))))) (q (q (q (q (q (q (w 0xe2c7354f9994b6 0x39ae3be89cc8717 0x2f165e287bb04a9 0x2bc27d0c77d1535) (w 0x1af450c4fa38fce 0x1df45154fa59492 0x247452785509f4f 0x22244468b23191e)) (q (w 0x3ea617581cf0cc2 0x288c5158ec31451 0x3eae0388dcc9d87 0x69457c8eb913ad) (w 0x35ac4a14eb98366 0x2eac5ba8b230aba 0x239441a8d1e9287 0x2d940d48c291316))) (q (q (w 0x3ae44d88c3113ae 0xbdc68a80e10a8e 0x35ae3ba8d158f2a 0x1e5458a86270761) (w 0x3ae678e8ce68763 0x63c1a78a6f0762 0x1b3a7d6c795162a 0xec478e8c5100c2)) (q (w 0x63c070810d065a 0x2f12367c795162a 0x1847d7c31f079a 0x16944788835027a) (w 0x8445b281070c72 0x3eb43678a6f076a 0x1b6c07087750f2a 0x2c345648d6b146a)))) (q (q (q (w 0x189c6654d6b8eea 0x35ac5cc4ccb90ae 0x3ec607d83249ad7 0xe7468acd1514a5) (w 0x34563ba8d149f67 0x345276fcedf16c9 0x1e6475c4fb58f02 0x29bc1da8ede9d73)) (q (w 0x2c540c787991d72 0x275a75cc0e10eea 0x18e457c8edf835a 0x3ae63ba8eb90c4e) (w 0x1dd47da8a351732 0x1a841e28b1c9f6f 0x262c79f80c30f9e 0x6d408386391362))) (q (q (w 0xed457c8b650366 0x2ac4070832d14de 0x1dd458a818f1426 0x3ed451a8fb71732) (w 0x33a79fcd6b0eea 0x3ecc79f4fb58a76 0x332c5374fb38eea 0x275c0d68af9076a)) (q (w 0x294c1d18c411862 0x308a665c775073a 0x39ea7dbcbbf01f6 0x3ec31c806119aa) (w 0x8245df8b6504aa 0xcb453783b50956 0x1eec34f8ccb064e 0x2c547d98a35031e))))) (q (q (q (q (w 0x23041c983a11ad6 0x294c1d18c411426 0x332e3ba8f3f073a 0x31e475982ef0fb1) (w 0x194116881916ea 0x314447888e900da 0xd1c3c785471552 0x8b607080030d7a)) (q (w 0x39aa3ecc77d14c9 0x39ae35e8d6b835a 0x3ace1fd83f916d5 0x41c3f38e6b1131) (w 0x8b600186bd045a 0x1e0410f877d1f49 0x35aa116c003045a 0x39ae31388990c72))) (q (q (w 0x8b600186bd045a 0x1e3c07083411845 0x8b451483a91e7f 0x3a7c1e989ca8753) (w 0x3ccc1a783c507ea 0xb8434f8f3f020e 0x3cfe3c780031e3a 0x9547658055010d)) (q (w 0xd3c7d9c1b517ca 0x2b046318a9f157a 0x1e3c3328f1d1e7e 0x318e17080030d3e) (w 0x3a7c1e288570fb1 0x3841a080030d3e 0x225c79fc89905c2 0x4c46c489798c6)))) (q (q (q (w 0x14a4631c017001a 0x1c645c7875f0c0e 0x226479f89e7157e 0xea417088970d46) (w 0xea611680030d3e 0x2bdc0d68c3113a9 0xea61a080e10752 0x28e419b8d9710ad)) (q (w 0x291c1708e9f078a 0xea450c8a4114a2 0x8b4001869f0fce 0x4340838f328753) (w 0xea63c083a8912f 0x2794070810d18a1 0xd541a7806113c2 0xb847c98251064e))) (q (q (w 0x70c0e289dd141e 0xc34f878f0752 0x23721d4c7e5045a 0x28a211dcc5d0476) (w 0x3846d24d978736 0x222433388c69b4b 0x1f5c3e88ef317da 0x151c175810d0f1e)) (q (w 0x18e41be86678006 0xdf61d486271b4a 0x365e31386391b2d 0x1d7c1e9865b1395) (w 0xd3c1e283f50f9e 0xdf46cb82e11e66 0x18e411680030d3e 0x22621bec3a90c4e)))))) (q (q (q (q (q (w 0x1e041be4d6b9ad6 0xea431386391ad6 0x35ae0d689d486fb 0x189c31c837d15ee) (w 0x3c8c526437d8752 0x3cfe0d689cc9b2f 0x23da1bec7e506f9 0x23de4f2834f07a6)) (q (w 0x3e7431c89b70cce 0x369631389e11b4a 0x8b41be89dd0f02 0x28b21becccb0752) (w 0x1994511838b1f32 0x1cf47a143a98d46 0x29045258a471f33 0x1e3c78e87e71f73))) (q (q (w 0x299a7ddc0030d46 0x3e6654f8a631f32 0x3ef61a782090945 0x1a8c7dd87e71f31) (w 0xc34f86651f7a 0x294478e8a929f77 0x3ef435a878f1f76 0x3eee001869f0cca)) (q (w 0x19947cc86671f71 0x3e6631380030d46 0x3e6452886671525 0xea43dd8fbd1f76) (w 0xc34f86650d6a 0x296c76143a99882 0xc34f87e71c9e 0x393e7da8a469527)))) (q (q (q (w 0x206446e8a411492 0x43455487e711e2 0x3e667de8a649d87 0x3ee652e8fb514c5) (w 0x3ec0308cd51551 0x3ee41a78bbf04aa 0x1d5c15a82b30fce 0x1a7c7618f990e32)) (q (w 0x2922554cc410006 0xc2c0008aff1ed2 0x2bc47da8ac099ab 0x3da438086849d87) (w 0x419b80030f1e 0x393c52046858616 0x1d5c39e8ec30d0a 0xcdc3e88cd50e32))) (q (q (w 0x189c001869f0f1e 0x3ed477589ca8d0b 0x3b2c02a80b7010e 0x12ac1048bbf04aa) (w 0x1c647dc875f069e 0x18e431386851f32 0x2de001869f1552 0x1f945288b111ed1)) (q (w 0x2aa63c783370d0b 0x4cc1a784ab1f6d 0x12ac7234cd58f1e 0x335419383411472) (w 0x1a12554ceb31552 0x1e3c18583370002 0x335663583048d0b 0x93c07d81c71ed9))))) (q (q (q (q (w 0xd3c2558209177e 0x393e001869f0266 0x393a759cd0b1e79 0x189c3428eb30682) (w 0x1eec05b8aa90c72 0xdd446083a91526 0xe8c62083930742 0x3c7447b40b7873a)) (q (w 0x26dc7ce80030f1e 0x27846d283411862 0x310411680b713ba 0x2cfa05bc39d0746) (w 0x8b646e88831066 0x2de66580b706f9 0xdf658186a915f9 0x3c721d4c6bf1271))) (q (q (w 0x2c540c787950762 0x8447d98af88763 0xec453783b5069e 0x1a9458e8b0d05c2) (w 0x63c34f84610d6e 0x3eb4367418f962a 0x1dd41968eb9161a 0x262c31c80c28763)) (q (w 0x6cc0da8b651362 0xec453783b515f2 0x294c68a8a35031e 0x30e05b87751562) (w 0x3144237846916d5 0x63e08683370006 0x22246f78701118d 0x63c3eb87d11de6)))) (q (q (q (w 0x1e542a380e105d6 0x43419b80030d76 0x2caa0c7c30b0002 0x38c47d143b18efa) (w 0x308c07d810717ca 0x1abc3ca87d9069e 0xc35d86c71f4e 0xd04070818f1cd6)) (q (w 0x30c00186bb0762 0x2de3c080b708c2 0x29fa061c0e10459 0x8b635e818f8efa) (w 0xc3c786671e39 0x57c09543b181c2 0xc941b98d7702c2 0x1f6c3e783af0e3e))) (q (q (w 0x31e42ae876b0bce 0x23bc40c8b7512ca 0x15c433888f111d2 0x10c4228827116d6) (w 0x1a6c694872f0e76 0x27a42a3856b0d2e 0x3841a0869f0f1e 0x295c00186a31502)) (q (w 0x1dd405b8a890762 0x11a62258ec6876b 0x11be30386131aed 0x1c7c0cc85e51aed) (w 0xecc234846f0f9e 0xed43108639137e 0x1f9c53e853b17d6 0x2a041d88a571966)))))))) (q (q (q (q (q (q (q (w 0x28ec34f89e90d46 0x2a24001822d143a 0x63c05b8a770eea 0x1dd45448bd1016e) (w 0x1aec0c743b1816e 0x2a2400183b1076b 0xc121d8c0b70eea 0x23a440c8d5b0ce2)) (q (w 0xecc4df446991e2 0x199e4f480fb020e 0x199c2bb843116f5 0x29f429d8beb08d2) (w 0x30c52b8cb30fce 0x2a1c540834101c2 0x1e3c2a386b50d46 0x8b450e8a3b0d3e))) (q (q (w 0xdd43ba8a890006 0x63c05b8a770762 0xcbc75340c3816e 0xc1da80c2831f) (w 0x2de3ba80b71512 0x2da061c5271ec1 0x8b63f780b78f02 0xec636886d31591)) (q (w 0x3be42b881a71145 0x10143ca87ef15f2 0x2f040cb855f13ae 0x21ec4418b2d1066) (w 0x151c2a980e1060a 0x2dc19c8b150762 0x56c2f24667839e 0x1b3e39d8ee28d0b)))) (q (q (q (w 0x9c44eb863f0d09 0x25b407087211862 0x2e6430b8bb10f9e 0x199a3ecc7751426) (w 0x2be43ec89b10702 0x2dc19c8ddd045a 0x1dd456486cf1732 0xee461c47d98762)) (q (w 0x2ac458a87d914de 0x1e545cc80b70672 0xaac3ab47d98eea 0x1f641ba86668557) (w 0x2c143ba8b991592 0x24a413f46678eea 0xbbc40c89111dde 0x157455288e511c2))) (q (q (w 0x19845de84110826 0x1a9c0708547039e 0x1f663538dae84ff 0xacc15548f79222) (w 0x357415d88868557 0x31e41bb82ef1016 0x245440c83051092 0x179c3e787090fb2)) (q (w 0x2ef420987b704fe 0x73c47484450cc2 0x2dc19c894310ba 0x2c543a386a70a8e) (w 0x3a0213fc0e11562 0x364c139823507aa 0x3ec13389291d42 0x275c09f86a7039e))))) (q (q (q (q (w 0xf843db8c3106be 0xce45098ab10e8e 0x2ef42088413016e 0x1f6435386610a8e) (w 0x24444198a53039e 0xc144408883191e 0xdd40e780b70672 0x199c5868c6104fe)) (q (w 0x3843ba8a53160a 0x3072133c77514a6 0x99c53781fb1f52 0x2c1458683390d4e) (w 0x2dc333877514a6 0x28c2133ce5b0efa 0xea213fc2ef05da 0x2dc19c854701c2))) (q (q (w 0x1dd45298a3519ce 0x202c768426784ce 0xdde61285748577 0xeaa1d4c79919d1) (w 0xbac77443ab86da 0x199e0e482fc888b 0x1dd405b826717ad 0x5a62f1816884cf)) (q (w 0x3c9a424c5bb1b81 0x1a9c59748878dbe 0x1c3635b870c9253 0x1b3a432c79710c9) (w 0xff466246cf8da6 0x180e13b86029273 0x3262318c54d0c61 0xfe43da49438f32)))) (q (q (q (w 0x26de3588f388f6b 0x3caa518c333190d 0xcac25d4a938f36 0x2a961fd8cc68977) (w 0x2d82554c79d1e09 0x16b45804b2f8b22 0x215e2ca88569603 0x22aa37dc32b0df5)) (q (w 0x16ac37b48ab87f6 0x21a61fc88688def 0x55259fc6db189d 0x4141db415587f6) (w 0x2d862ca8c30876f 0x3c1a20bc79d082d 0x1e647444b6b9f6a 0x308e2ca8c22983b))) (q (q (w 0x3cea612c1ff1879 0x1a9c2e54c3981b2 0x30f62d38f528b97 0x232a31bc79d0c6d) (w 0x73c2a848cb8d4a 0x250e35289428aa3 0x2e52549c32b1525 0x36c5b04b958816)) (q (w 0x30963cd8c2496c3 0x154261cc5a11871 0x1dc64d45518656 0x3146205855e989f) (w 0x1cfe293873f0eb9 0x224438187011199 0xbac4528ef305ea 0x41dc87950a8e)))))) (q (q (q (q (q (w 0xbd608687ef0616 0x2202452c0730289 0x323c2a848f791ee 0x10142914c879796) (w 0x5543454c9980c2 0x8b62ca822c82ab 0x2be23dfc7bf16f5 0xb02116c775045a)) (q (w 0x6ac4c580ab0bda 0x15c4080810b087e 0x151c45184691846 0x2c3458a80e51562) (w 0x69c4d8838118c2 0x99c19d8c3113ae 0x1dd45298595016e 0x2ae3ba822d19ce))) (q (q (w 0xecc45180fb1845 0x1e5461889d7034e 0x29bc19d8a130422 0x165458a80b713de) (w 0x2c1405587750c9e 0x1a7c29d8beb0efa 0x8b458a80b701ca 0x1dd4529859504ce)) (q (w 0x1dd42ca80b717ae 0x308c07d83b28157 0x262c451854105ba 0x20d410888a5034e) (w 0x1adc4728b0d163a 0x284c2a38c510d4a 0x2dc072869f0676 0x1dd43ca8b150b2a)))) (q (q (q (w 0x2dc3db82f4845b 0x8b457c42c18b2a 0x2cb40cb87bf13ae 0x239446d8b0d106a) (w 0x1df45828c510d4a 0x2ac56482c114de 0x99c19d80e50d3e 0x2c542a38595016e)) (q (w 0x38d2055c77514a6 0x1e0405540e580c2 0x14bc292800c8157 0x99e703868a845b) (w 0x3232160c1cd0601 0x4343ce8dd50ede 0xece06d899285eb 0x371221fc0db1329))) (q (q (w 0x1e7431c811506ee 0x2ac0708a5286ef 0x32055c7810eea 0x1c7c45a44698e52) (w 0x228e4a98a228f7f 0x284451586a31459 0x164c3f480b6916b 0x1aec51540b78156)) (q (w 0x1792451c9531146 0x1a8c525495382be 0x2e1c57849939492 0x1aec3518ac093df) (w 0x2afc3578afc9423 0x5c4e14a119422 0xdf6557837c970f 0x23ca552c6351549))))) (q (q (q (q (w 0x2c8c4da4aaf8ef2 0x4fa4dac1cf1756 0x3dac1804b419682 0x4fa618c2ef0202) (w 0x7544ae45798af2 0x368211fc23f060a 0x1de456c4c9b9756 0x331e4da8c44998b)) (q (w 0x326a01fc03f0ad1 0x184c3624ccb8d7a 0x1c44b54ce98c0e 0x2dea4b5c1071372) (w 0x14636c805100ba 0x93c765828b03e1 0xab615682709a2b 0x1d7a23dc47b1061))) (q (q (w 0x268a6aec2e1078a 0x2dea6c9c60f0c2e 0x77c2954da18806 0x46c6d0831707aa) (w 0x3b4411f43178242 0xde41c28bda847f 0xc140e9895c9b43 0x36be01186789b4b)) (q (w 0x2eb26e0c2ed05fd 0x3cbc4cd4dc581da 0x8962d082249bab 0x268a103c803040d) (w 0x1ae455f4def8366 0x327a633cc67158e 0x44c53a4c9f821a 0x7d460d4113900e)))) (q (q (q (w 0x13fc0094e31878e 0x45c6bd4e3589ae 0x252c60a8304822f 0x35ee2558320982b) (w 0x2542602cc050609 0x1c842554e4f85d6 0x1d2272dc3f50ebe 0x1f9c4734e6b81c6)) (q (w 0x7ec6b889ea91cf 0x35c619782eb0d62 0xbfa5d9cbb3027d 0x20ac5d58b2d1686) (w 0x223a740c13f105a 0x454779832d07da 0x45461b8b4487db 0x2cb451e4b458792))) (q (q (w 0x1e944a4893f1122 0x1d9c3d24a3d8f1e 0x262c0398ac88ecf 0x98413283de986f) (w 0xfb61e483ec87bf 0x218c40c80291d91 0x73c2e587d9122a 0xa60fd82eb0d4e)) (q (w 0x32b223dc47b0289 0x5122e5cba5122e 0xe0406c8cd599aa 0xc4c3b682669d13) (w 0x17145b84267991a 0xbd43b882669d43 0xbd6772830484cf 0x45431c83c91479))))))) (q (q (q (w 0x28f631c8b40822b 0x7460e8840f0cf1 0x2e9208ac32f0229 0x2cb45e585731a42) (w 0x149c72d4b418872 0x2d125d2c2e10dda 0x2cb445e4b458c72 0xd041a28a3a917b)) (q (w 0x10e408682669d67 0x1fa45e8426783f6 0x3ae63f28a0e97a3 0x197a07ac0c501e9) (w 0x3bca761c5c10a5e 0x32846274cbb9976 0xd0c0e78e889943 0x3b1e37a875a9d13))) (q (q (w 0x2dc56787e71721 0x30e46f74ed18efe 0x3b8e05b877f15b6 0x3b8c772c1ad138d) (w 0x2e4c771c0b70efe 0x2b6c5688ab90d76 0x3bae768877f016e 0x3bac777c7e914f1)) (w 0x3bae3bf80b715b6 0x290a77cc7e515b1 0x45605b81150f02 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,66527433515093),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(20,32644797613768524266119209),(23,128450877253388956818538501),(29,6789194545579405975685),(31,8117540287062857785477),(32,15099961385),(39,108203214755541699262603271),(40,75264155630653003640676503),(63,72846340961465389056073890),(68,109962438246537),(69,116560313417877),(76,1067447680156934276),(78,389300641935207681905832873525591345864708),(79,38365811920806453636391324482660539411576364630033),(85,139096274690133),(89,1062977070777794597),(91,16979255381),(94,8892407130296810021038),(97,8892375605649040023728),(99,102265185853589),(103,9335137994715271078064),(105,1842018981268070406),(106,15089819494550180372486),(107,10330573028832829308933),(114,8560262142083442728969),(120,8117540287063193264261),(122,810733704968315012),(123,869295344537821334),(124,1612350795918647366),(136,1139514621720789020),(137,540425225560827177691266369660657659428868),(138,626461737411422483028524851231),(139,767558490878600102642631122951),(140,212945636025492529259076435972),(145,9150634525732254580777),(150,117659959279767),(152,6235476935654840655957),(153,131953610137654),(154,2393581855287655530707271991894036),(156,2393557084698699248605933741490198),(167,389329884951174371177438964367626783047694),(169,968373436358566035),(170,3991994021428548795083833469492981830307168260),(172,999920078253432979),(174,855787295844065427),(180,1004404982089474194),(183,11400358069474808725516),(187,2810137),(199,11363739317949035880468),(203,10330573045877071667220),(209,1121523314164293729),(221,1085495065357164625),(222,762601591975068479025706147860),(223,1693419987324829749),(224,1139543210634780829),(232,107598235323386771469049861),(235,9187518998432269648040),(236,10773348923201055662084),(237,307041168638452088749129244700),(244,841825826218405936610255470601),(245,1026919682631073957),(246,3449191),(247,1026919682362613892),(248,1026919682631049348),(256,767558491468895913001336619015),(257,262460819745340580137078677510),(258,10847144917140509089798),(259,3300651863796167059305211869282711465090924548),(268,15100870713),(269,1035923583082487942),(270,1035927981531652230),(272,108205022599515166275854434),(274,136352864346199),(276,125906161967156),(278,1013429776953188485),(279,6896643259562672841280904940371988),(280,9298185943824139460677),(283,31133234447846165530722324),(285,762659319474357768217977749508),(287,549947482372259778042607226537179384807430),(288,119687567270473414545522717),(302,105561438289972),(303,105565196853300),(307,2393581855892155343009932313550889),(310,124825059259460919407075366),(312,102266259734690),(317,115456917310237956664705086),(318,7383678546518012172228435154403396),(319,32702415023542671729326757736682542253991788879876),(333,13503521126143398363185),(335,93696104703966975552249871),(337,8117540287063462060180),(338,108203214755541699262930991),(340,125732343802867218601263118),(341,1085497268139057319),(342,860289795288826018),(344,101167352111254),(349,2150098845719558045365482201071620),(351,14610330271413866733609),(352,93089354384380972715114501),(353,732891939054790170753278222344),(354,14610298719827592028177),(355,119688268305299409180672066),(359,277330607695589446404865884176),(366,9335137996364538290321),(372,762608847153466280123480440852),(378,13171245515396144726036),(380,1032478869355378394698168442901),(390,11437260579666835849238),(394,9187442420738211446838),(395,4706091014078297540169694620868744),(436,10478164997471759212564),(437,1270082716897075218),(443,26599578134316626766774303),(446,1080990369707925609),(453,1080989266169765993),(454,125732122559045669837373448),(455,869298644079460514),(456,869298643609600157),(461,1013416030305058846),(466,828761848849604741),(467,9298280519416314241093),(468,103366958029716727928602697),(469,7084410015749225414812),(472,1085495618804056136),(473,89620667342869),(474,9334917258952988762176),(475,35666558688430239680733215),(479,58337607600940521033662626),(482,626470506403660189539518193826),(490,860288145685758111),(491,1121523313090568342),(492,105565935550622),(494,136900472963112),(495,105015575683230),(502,3247018800380589105181),(507,80273342496835),(511,309521886043736398337828888605),(512,887298196832829572),(513,896305396087570564),(522,11953868503918762827780),(523,26599578147827425648984095),(531,1026937276964864197),(532,954875284611965060),(533,1026932878649892996),(534,1026937276696404100),(535,1026937276964839556),(543,756690505009790997),(545,12027664488512367419398),(546,93090424349583742872231965),(547,12027736550504854511622),(554,8486502191785355886792),(556,963883583378350214),(557,1035941177416278150),(558,131957435981998),(559,1035945575865442438),(563,72846304040972138493558980),(564,9335119974269313196165),(567,9335065932723052347456),(568,89464347903043452860178468),(570,1116978477548609557),(573,257518127491198472073852911624),(584,1139534415481462938),(593,574473093789347045242760929446),(595,218259904036963),(597,869299743725289634),(598,15053020595190753755202),(600,923326993851793540),(602,9187491977934352736390),(603,932334193106534532),(605,3800484172986658979881),(606,986377388634980484),(607,2150190453584401461496005454520324),(608,119860593524899),(611,1044962120432017543),(621,1085498367650930864),(635,869295895434592406),(636,126941269766614630185615374),(638,10330573028834574237715),(654,70125113957525223174865041),(655,12101519022650443767849),(656,12396716470724299653136),(657,72846340934460285912645768),(661,70126220762173494038659208),(662,36573806527533662142373929),(667,1008928926910234782),(668,1121523315305423032),(673,15975263204590680948772),(680,7261835529744121302002566739337220),(684,761165517469425716),(685,40047699456617305820200589024550240432),(688,9298122900031526633561),(697,12617996333166656798742),(700,28413003779752412733161492),(701,586853704731496090487578239174),(715,1261055730124251189),(716,1008923978503233625),(718,1121520015763767465),(721,102762421346446116274118676),(722,103367511432038939215175702),(741,2089338279360887753965761592606728),(743,74961702720203633743077461),(744,1860051524471373874),(746,12986944727089064575003),(747,12544213862120780636180),(749,1040450275608436886),(750,124826092304153396034289690),(756,138555109081153),(768,9335047902374241239068),(769,37480832969660160073408558),(785,14610298741271156064322),(786,1116998820997038176),(792,12618104421207048380447),(795,1906764406487333341657515841339414),(802,11474127045665124155400),(817,224307217989731),(819,93089501971846011145265193),(820,75262421492577838597472310),(821,9335169517714511872120),(822,841829755743855546414513037332),(830,16912769145),(834,999920078253678749),(838,262472608284849956897687650308),(839,1121523865665331384),(840,70428452361209932601024662),(846,596758434119235757445620359344),(866,981901280825409620),(871,132506654990537),(881,131957436039345),(883,131957435982015),(890,131407076245678),(891,126034243319974085320441909),(893,10957829906074121445417),(895,16913006713),(898,12544348970109601751108),(899,8302030241949530955840),(902,13134590742770001485897),(906,277331515939669825596911108140),(907,13429788193594314162220),(917,1080994217999302828),(918,1135037413527748780),(924,13503521126143398363182),(927,8892375592454497632431),(928,131957436235982),(929,131957436039342),(930,1013428127551529110),(932,93091014604860055328292869),(940,596758434119235748101247860910),(947,20106967032958327989299375140134764566),(953,15790962431127678763058),(984,8486358059002946240680),(985,89464348038151441211490311),(986,30225949719762040749342724),(988,13208413748962578186278),(989,869296994543542434),(991,626470506182420867189851832477),(993,131407076270254),(1004,13134568225872583925796),(1016,138551350992993),(1023,1751936540138848260),(1024,1535775855203237908),(1025,1769950938648330244),(1026,33551491928950896100589612),(1027,1787965337157812228),(1028,126033025614159698469126149),(1029,1823994134176776196),(1030,1842008532686258180),(1031,9924825742699498405954),(1032,1751958533056086060),(1033,15384998937023700566036),(1034,1769972931565568044),(1035,3514653),(1036,3547445),(1037,84931392655893696445202454),(1040,16912769137),(1041,963871487609299102),(1042,3481873),(1043,128452426897000134244352014),(1044,968380035106267295),(1047,131407076188334),(1049,3514649),(1050,3547417),(1054,3416349),(1056,139104864895060),(1057,3547421),(1058,3383583),(1060,1040455223679312073),(1061,3514655),(1062,3547423),(1064,10810269458237556883522),(1065,68010047270111171421732997),(1067,3468379745757979664404),(1071,136897519493157),(1073,3547433),(1074,1396151622304178198),(1075,1139532208941039644),(1076,307041169819187842248950194204),(1077,14499618272979467206722),(1078,63140865368410444705342629295335899156),(1079,1842030525603495980),(1080,5030634338930143517417094728155272),(1081,14942340130748496445506),(1082,1040453574210543817),(1083,130568047225458517709733902),(1084,13208413752811003355174),(1086,1396146674501730335),(1087,3449141),(1090,943342954769967026144683524116),(1091,1085493418036633764),(1093,3449143),(1096,3547447),(1098,3350841),(1099,869294790083797015),(1100,139103254118496),(1101,126033652970117782642851893),(1104,160950945671164982053652693012),(1105,1026930677478531177),(1106,10330573038180490182673),(1107,12580949705037439074324),(1109,262474119257666047147497807878),(1110,1643850149081956356),(1111,3318085),(1112,25390246441303524251942918),(1114,1035953269896061033),(1116,591805464962424588981524570308),(1118,1860043276791914527),(1119,138550545686580),(1120,1139516821281816738),(1122,13208413748962577801223),(1123,15385134061506068627506),(1124,14610298737421724516418),(1125,59489605696771159777096836939048624165),(1126,15938536383717355175986),(1127,80273342496875),(1128,756685010740740136),(1129,1026900988382969956),(1130,309521885785468468857410125844),(1132,900800198816596040),(1134,1387155418501275701),(1135,3449173),(1137,109960826789897),(1139,16644964449),(1141,3449189),(1143,3514711),(1145,954843394345042004),(1146,32702415028987521927355516847590045967915260461060),(1147,11400574282943886073892),(1148,93089354384378223936118804),(1149,864771401797632064),(1151,3514721),(1152,1134987379439861884),(1154,1080944183911415920),(1155,963850593599782998),(1156,819735405523927094),(1158,2535603289261842429467073706270749),(1159,8855391997672062066729),(1160,3481957),(1163,2941225),(1165,102763306749625409194074141),(1166,3481959),(1172,13134545706772720951337),(1175,1035908187637710950),(1176,1008886589873487968),(1177,15237560108916392214578),(1178,810728206269186100),(1179,657604719426961424),(1180,32039670540121858879045636),(1181,30528513220563176547229734),(1182,616562148762735666338875498548),(1185,13208364209366677250121),(1189,1032473428561865710277509947433),(1190,1134992872366907445),(1192,93091014622876103306788905),(1193,999920078253678751),(1197,3383679),(1198,419245489656327940694835022079388746301444),(1205,6198817656678209740809),(1206,1117012568181407864),(1211,262470492037476332793527459884),(1212,15385071003414905503780),(1219,14905446628856175190060),(1224,8523427204579471057065),(1225,8486529193585601749044),(1230,1261083218116001812),(1231,59488916131983744046680402108340305943),(1238,123153624596532),(1242,8458391268877382425671391185805332),(1243,89464975227449398050234376),(1248,1121515067961434281),(1249,711649014467035166),(1257,212949263467218831024366600196),(1261,8892393620598848618670),(1263,3579051193655133184008),(1265,36573991003988746660413476),(1267,9335137996365679403184),(1269,13872496543862660726837),(1271,8486529217774857560160),(1272,76171219038349435975631020),(1274,12101532540045925842961),(1276,12617969311018801217591),(1278,1013430876867518665),(1280,126035128849273411341033549),(1282,1022571721747150195846537592854),(1285,299617156656059775173943246868),(1286,76171219038349435975893196),(1288,1035953272043544681),(1290,972895730300788883),(1296,72846082639502610793832584),(1304,11437445230550092947487),(1310,292180448849484061501349347348),(1311,963886881912594521),(1319,107598235323386772274356229),(1324,124825059259460919809736759),(1325,1085473625552068770),(1333,65894390187793823386845316),(1338,65969876167093161339265914265216925700),(1346,118761685573767),(1350,1080983771162443888),(1351,8855464075059792781364),(1353,11437445230550093045801),(1355,8412616104406569263134),(1357,1080989268317249641),(1359,8412616117600708796470),(1360,3210116310531607797789),(1361,8412670170691841892436),(1362,252568483212491190554824065028),(1363,10367615169857845919800),(1364,103366404595866019775832071),(1365,8855464092651978825812),(1367,1121476580557750356),(1369,1135011022027219100),(1371,8892344075504718643407),(1378,119687567279483363183394882),(1387,16979419188),(1395,981902380337037398),(1402,262463237744594295481530769412),(1408,36574359943365023043649589),(1412,99135754527527676485861417),(1417,17613609726801645310645872814238875652),(1419,14647012054641986838534),(1421,139104060407869),(1425,3416421),(1426,28413003779752412733161480),(1427,31133418915280304415776799),(1428,567651470413229691586530920756078130307092),(1429,8412616116501197168692),(1430,3383639),(1431,31133566511758590756855830),(1432,59489240650537402473281076778280206358),(1433,3383607),(1434,2547993),(1435,292180447927029763677280714772),(1436,35666558688428590413291542),(1437,3416445),(1438,28317776298905680239081928889019472716925268705284),(1439,69823472874997517238272169),(1440,8377090783554753636595091886497865),(1441,12617996333166656643094),(1442,26599578080273431238451231),(1443,12544200349122673844244),(1444,36574359943366671505473556),(1445,4807188598122610153037415387267080),(1446,10330559518033947312136),(1447,11363464596172608782365),(1448,14093843957549575594046),(1449,84628054328774575710699527),(1450,12147720312),(1451,1135030814108516382),(1452,11274756149),(1453,1134975282261262366),(1454,108203214782563847118823494),(1455,8006751685094735937600),(1456,391859900583763997),(1457,1117016410699595806),(1458,1116958684728524830),(1459,2531613),(1460,12654862798066708676628),(1461,5132046386948807711423298992128176),(1462,255046176938117856474140295190),(1463,2548021),(1464,1121515067961442473),(1465,7221379649562506678158902086107156),(1466,3416405),(1467,11363739315200122454036),(1468,227799103071384261606796066828),(1469,1044962120432017577),(1470,131954281259072),(1471,1044962121573015718),(1472,227806659927749087301724176396),(1473,1121520016703086742),(1474,1121515067961417897),(1475,65894058146376852752597022),(1476,1121528812863561912),(1477,855784546662424726),(1478,16711122996),(1479,1139543212245614780),(1480,16979525716),(1481,16979230772),(1482,31133566511758590756855849),(1483,262470492037476332793191841836),(1484,16979525684),(1485,968375087236718727),(1486,138555109081185),(1487,109959216431156),(1488,8892199942722308997289),(1489,3088693),(1490,42041723939980376441028128842376880290),(1491,9298185943824139755625),(1492,8560262140434176327816),(1493,3416373),(1494,1116972980930379896),(1495,1139543211641512124),(1496,1139543210634739869),(1497,26598581893041406536237076),(1498,2793781),(1499,2109620689267213718252972486721556),(1500,1785062519713513823478733091405844),(1501,9334903780586948034588),(1502,2109620692289638961272484285153300),(1503,7010591510958125162646),(1504,3514709),(1505,72846340790327503502999688),(1506,70124818818631641123307656),(1507,139102986403949),(1508,2190757759856118258619976816033800),(1509,3383655),(1510,869295895434485910),(1511,131956428709984),(1512,16107700345),(1513,7416419872882348327024),(1514,9335065933273479381197),(1515,136355548954689),(1516,12544182333623511703572),(1517,1819512527466643500),(1518,123158188204128),(1519,819740899793092629),(1520,139101979844796),(1521,8892402627796627202245),(1522,1040432681274646678),(1523,12618104419557713690643),(1524,72846562187285185305059464),(1525,9335137996364538290345),(1526,36572293687334791498874900),(1527,85838345315539249942134796),(1528,101166009729078),(1529,3579082729299831734292),(1530,72845197092194933510815880),(1531,107598235323386772274618404),(1532,3121461),(1533,3121509),(1534,27808540860944495960834068),(1535,136903559659604),(1536,396363500144205855),(1537,2793769),(1538,10957636226550998532116),(1539,1540287703248609299),(1540,3210116313280453992468),(1541,11363568181163262910484),(1542,8892235968219517862033),(1543,1085498359395524657),(1544,11363464596172743024676),(1545,299617156656059788918039748630),(1546,4650124638327832933150651936424333198844305444),(1547,2793801),(1548,123157382897716),(1549,93696104730989123407880230),(1550,2231322579063310946033274303594518),(1551,2109620692288900960889202582781972),(1552,13134568226422340083780),(1553,35666780058377318633226260),(1554,886458763716739079472035536943),(1555,732891939054749636707565772838),(1556,102762273731957281459183645),(1557,107598124629397786098835497),(1558,8412616123095850721344),(1559,93696104726487173115076646),(1560,26599578017221385912483859),(1561,102763306790159455443656724),(1562,981897982156111924),(1563,1117002668415320073),(1564,4464580488031270854685),(1565,3514697),(1566,37782510914158513424089108),(1567,596758434119213226253478076578),(1568,98966516178965),(1569,292182262422707962826025254932),(1570,1873545827256008712),(1571,389300641935232441916208542080267184160785),(1572,69520355926840925075464360),(1573,12544200349672429477908),(1574,933434598162037657476048125972),(1575,693273021577906738173630029844),(1576,102762421305909871135760404),(1577,1035941177416278183),(1578,8855464086055177527368),(1579,8412616116498780954676),(1580,8412616117598292582454),(1581,1135026966690889852),(1582,1387155418165714980),(1583,1783483730447679532),(1584,136354877857879),(1585,981897982156275784),(1586,99135754527523827993837609),(1587,1080989268317118505),(1588,11400574283493642354724),(1589,2531609),(1590,1391660667127365640),(1591,1693419987324829752),(1592,6896781862905272022681340308914196),(1593,900805693085909013),(1594,108202919607636519910301769),(1595,105565331554361),(1596,11363577186163293044772),(1597,11400641839687277518884),(1598,3481929),(1599,1481732657393074184),(1600,257518127491198470974341283848),(1601,12138353964002841231380),(1602,92368641007625),(1603,8621046651157975999391358970568708),(1604,2793753),(1605,2810165),(1606,1785067471473744751977227037753366),(1607,3481897),(1608,2433305),(1609,1117009263874285657),(1610,138551351017569),(1611,27808540860944493679116296),(1612,72846340934460285911605257),(1613,1032474637598514405937420509204),(1614,3449113),(1615,100066162040855),(1616,14623272704025765023789452396507463700),(1617,93696104703966975753502742),(1618,1013430327178879174),(1619,138549740183592),(1620,138552692973652),(1621,10330573028834439921669),(1622,732891031327367257607480066056),(1623,89464237222579010938413094),(1624,1035947774888738918),(1625,8523260544995784310824),(1626,89464347826477860678565905),(1627,7084252354570109820981),(1628,963886880570155060),(1629,215420307399721715249061445652),(1630,1400667866382123028),(1631,16913399929),(1632,4503227308494622784180330819666054),(1633,138551887863880),(1634,136905304703060),(1635,42041297754332824643259720934151585800),(1636,138550679838774),(1637,1032478566755002106071914717204),(1638,257518127491198472071571210248),(1639,131953475952692),(1640,85837127803408787481796628),(1641,1697905441788559368),(1642,26598581893041405596696584),(1643,11274756136),(1644,12544240884268099248157),(1645,12544348968460132958237),(1646,1134993975838171159),(1647,136904633712742),(1648,2150128559605231334346751075393563),(1649,138555109081201),(1650,41210733388109899868707539066578862216),(1651,139104864895076),(1652,9335065932723455115348),(1653,1080951329260044316),(1654,250091696476507755075499884552),(1655,105565935476894),(1656,8560118009301034106889),(1657,117658348609669),(1658,136905305260084),(1659,1607833449241149448),(1660,103064763441275221303656456),(1661,972895730301067411),(1662,262474118076930293647676858374),(1663,9150553435095270719608),(1664,136902084034612),(1665,123709488152726),(1666,1117016415599001628),(1667,136901277941812),(1668,10367484548974702526484),(1669,1013416031110463518),(1670,131954818129992),(1671,131955623436372),(1672,6896583826352857004366684597256212),(1673,1135024764445753439),(1674,586853704731351957705168593062),(1675,109413756493959),(1676,2190757759251544668348219971371016),(1677,7221379650771543236786418746949652),(1678,3991994021096221501340137090413146846458331140),(1679,10330573028833634713617),(1680,101167350997015),(1681,1121528813870317752),(1682,127558852329543),(1683,127558851551271),(1684,1085495069048692902),(1685,1013431976379195542),(1686,1121528813467541688),(1687,846777897163235461),(1688,4706053881015717925517961905356932),(1689,1080990368634101844),(1690,138552827387990),(1691,138552693170260),(1692,138553901129830),(1693,138550679904310),(1694,127558852092039),(1695,812122821762932697843544236040),(1696,8892402626148500578480),(1697,1040432681274491015),(1698,2454463747326441736773387367555110),(1699,136352327770232),(1700,131403989049519),(1701,8892402627797768069296),(1702,69823436013043914066395305),(1703,262470492295739760873408970758),(1704,108203214782563847118823462),(1705,106109314777116),(1706,125359358943332),(1707,27808540860936799379423240),(1708,1026940575633997924),(1709,1032468592268291441402105470996),(1710,5132046386948180423032405717491874),(1711,1787965339640979460),(1712,13208332683068297371689),(1713,1026926824623685648),(1714,74961333785352945877303326),(1715,13208377720165559361609),(1716,1117018059497611305),(1717,1080987618579972126),(1718,10330573044777560039443),(1719,227807566732767238920819957780),(1720,299617156619166284277745000470),(1721,9150589481488032718968),(1722,7261716721353962852075719434764389),(1723,981897982156210240),(1724,8892344075504718618825),(1725,7121271975400181088406),(1726,869299193969549462),(1727,983009019246974761540983791647),(1728,103367511432038939215151123),(1729,10330573038180490354710),(1730,93696104730989123407855647),(1731,3137817),(1732,103366958002694580072947734),(1733,138552827191382),(1734,12544182333624451366965),(1735,864776896066879509),(1736,138553900974177),(1737,1139534415614607388),(1738,138553498476640),(1739,1032496398927426845150341120055),(1740,9298127387684947132540),(1741,1932075027944079368),(1742,981897982155816976),(1743,67705675501940474445750325),(1744,14905446626656480772125),(1745,10330573044777560121349),(1746,419245490366227133312151443086209666039812),(1747,56494340006368608151984496294695583748),(1748,981897982156013608),(1749,36574359943366671505473544),(1750,13134568226422474448964),(1751,107598235323386768985759749),(1752,138550612820052),(1753,14610379814311725465649),(1754,1071984270166909129),(1755,999917878961578119),(1756,72846340826363998915141768),(1757,99135754527527676485877801),(1758,108312969494662),(1759,10330573038180490354708),(1760,11363464597822077575188),(1761,1040435979809579158),(1762,74961259836229473207877752),(1763,1040449725718405270),(1764,1139540463197888669),(1765,12147720276),(1766,257518126605642150600849391624),(1767,8191322747112812363911),(1768,1603340298196131908),(1769,93696104703966975552176159),(1770,1013415473569841180),(1771,819754093932625941),(1772,2271899778577775274351287710793772),(1773,12064648055249806393410),(1774,1085495069048758447),(1775,7121289990349184696495),(1776,74961592143371465166717048),(1777,972895730301067399),(1778,972895730502393991),(1779,886400735277397600362400391175),(1780,6004063715209713628989395980025864),(1781,954875284611965065),(1782,16644571233),(1783,1013426477343604764),(1784,7708197100478522779962659396091940),(1785,732891939128536614101445804040),(1786,1482849),(1787,127558852591655),(1788,1040453574143418569),(1789,125732639139953822296227878),(1790,3246879188791133986824),(1791,70126220906306276918108296),(1792,72846304000439192561197192),(1793,9150670547930928717944),(1794,1134993975838253151),(1795,2941239),(1796,1400650271914360840),(1797,1896046230925115400),(1798,227807566732767238920819957789),(1799,981897982155915292),(1800,8032705744873831698114162874482754),(1801,138553766740065),(1802,122060219670551),(1803,138554572144737),(1804,16913399905),(1805,1135007169977245719),(1806,108202698242201285109932073),(1807,70124486732196270763475077),(1808,70125667467949770584162437),(1809,574473094970082794893887996036),(1810,8560329690579020873862),(1811,8560262142083443769477),(1812,574473094970082798742581878982),(1813,65289669010057028514799751),(1814,7969916788280344584325),(1815,8191327264457543311495),(1816,93696104703966975753576489),(1817,981902380201853007),(1818,1076480171736342663),(1819,107599010100150317097787465),(1820,136352864411737),(1821,13872496536165005320245),(1822,10330573045877071667208),(1823,12027664488512367419431),(1824,3456759802610970293229149224924313600726810628),(1825,108203214755541699263078479),(1826,1121528812863422633),(1827,855785096552505513),(1828,12544240884268300673029),(1829,554655474063356802105730326581),(1830,136905305161768),(1831,93091014622876103441031209),(1832,35666706275905724880248852),(1833,138549740380200),(1834,102762421323925919114010644),(1835,136350716665896),(1836,105564391579688),(1837,42041724001879494025481468188388884642),(1838,138549739921448),(1839,114852565098902885036040252),(1840,8302025743849005637833),(1841,1121520016703283359),(1842,812120101569158107083049582600),(1843,8892375604549595537584),(1844,11275083816),(1845,93091014604860055328366597),(1846,131404995559591),(1847,1121527164670107745),(1848,136904231419944),(1849,2150158270771006118234128973406212),(1850,8486475169636828758150),(1851,252559716987521837668862312452),(1852,6752265023136403062824),(1853,103366958029716727928627222),(1854,8486529194685113376822),(1855,812120101642945084477869203524),(1856,232759326963686729115865628692),(1857,307042983687519092713074475045),(1858,1071983720276877513),(1859,9187523506980571906232),(1860,30528623864989475131334664),(1861,27808540869953344483016724),(1862,136900472635432),(1863,28413151358217949831938068),(1864,99136086640982995342229521),(1865,262463237744553761983627837444),(1866,8412679160296561352741),(1867,1035925232349929606),(1868,569509848836932696514374058118),(1869,2292169807873896990894045488398344),(1870,84628054391824971768954887),(1871,8892393620598513279152),(1872,1121513418694000809),(1873,1013416030305058844),(1874,3088695),(1875,11363464596172743024660),(1876,844307751627136604152753627156),(1877,122060287959175),(1878,1121523315305422983),(1879,138555176222820),(1880,9187528000683587739782),(1881,105565196853305),(1882,1008926177124515936),(1883,3579051193655133184022),(1884,16107462777),(1885,10330573038180490199057),(1886,1121502422502916148),(1887,999917878961954963),(1888,9335137996365947863216),(1889,8302034753247149400265),(1890,10330573028834440093718),(1891,72846488530926476014780590),(1892,93091014604860055328464916),(1893,8560118009301034123397),(1894,1531277205324726301),(1895,12580949705037439189012),(1896,16980377687),(1897,954873083440341032),(1898,136353669652553),(1899,8892344075504718635209),(1900,954848888547090453),(1901,116558701961237),(1902,12618104422856248696854),(1903,1117016415599001630),(1904,864795044384989340),(1905,76473708689101881248243765),(1906,1013426477343604766),(1907,1044962121572753543),(1908,93090424349583742737989661),(1909,1139547060469039191),(1910,66498890031625530464845957),(1911,116561118437460),(1912,93090424327065744601137181),(1913,1396163717401862197),(1914,1540279456911474719),(1915,70126220901794978964242566),(1916,131955623403604),(1917,1139540462862344349),(1918,2454429081378564341324998531907604),(1919,20106683056937328827901918032605552660),(1920,1008905279020638229),(1921,9335137996365947764900),(1924,13134550211474074664996),(1925,118761685901462),(1926,1396180759362314271),(1927,2474746155116483258299711521964052),(1928,93696104730988573517824022),(1929,732891939054749636707565772808),(1930,125732122414916735919751176),(1931,1080962874132307989),(1932,8892393616748611764393),(1933,128452205653178585480462344),(1935,123157517148214),(1936,2454463747326441660207795185958920),(1937,126035018231857714196570165),(1938,1013431976714764369),(1940,596747854320938922644857962632),(1942,84628054391824972574351389),(1944,84628054382817773319536648),(1945,869294790083526686),(1946,9187455929888497270838),(1947,13909241379132012658696),(1951,1026944423051427870),(1952,99139628415845147576139784),(1953,8892402623947866505385),(1954,76471679389622843269824674),(1955,255945842735248664961679791642918711764035264049233940),(1956,1040435979876753577),(1957,11400484185107513638920),(1958,12148039804),(1959,15237406969485557547063),(1960,6789226072425796722838),(1962,75264155630653003640766633),(1963,1013431426018943123),(1964,1117016413183123576),(1965,8265145769249046364316),(1966,124825944802264998271033414),(1967,75262421483539303261339700),(1969,138554572865608),(1970,138554573062240),(1971,272378244514564321168350371862),(1974,26598581893041405596712980),(1975,1396163717603188789),(1976,1391660117975818293),(1977,7342632904284024488068),(1978,9297983259302731743356),(1979,8892393620597171101872),(1980,26599578147827425649008671),(1981,16107700349),(1982,109964048703560),(1983,9335169459982365696041),(1984,12618577297518587437078),(1985,1121523315305283753),(1986,15033958525),(1987,126456051982423),(1988,4605525872183853048983273107377500109704413206),(1989,76171514087157828387414088),(1990,138553498501185),(1991,9335169525954070257737),(1992,6288121451133017772724770960719894),(1993,1044936280432255139),(1994,7121271975400181121186),(1995,8412724196295184293984),(1997,92367097372725),(1999,1139503075641204841),(2000,1139542660542832745),(2002,8412526037911579992116),(2003,139099496022056),(2005,257518126605642150600849391633),(2007,70124818809623892112752776),(2008,104465886920727),(2014,4706083587042524787242653369860265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687892 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99e2cf879d04cd 0x99a775c7751dd5 0x1df477542678d66 0x3c160da897c9dd7) (w 0x1dd456d86bd1dc5 0x2dc5128ad11da2 0x1df405b8b930efe 0x2e4405b877f1dde)) (q (w 0xf045ed4ee3816e 0x2ec77981ff1016 0x2041a788f314be 0x11044388d1500f6) (w 0x2d7420281f30862 0x2c8c5e5867510f2 0x24fc0e981d51122 0x27ac4f189491282))) (q (q (w 0x2a442b582f70682 0xb843c7879f15aa 0x19842d087090dda 0x297a438cad10d46) (w 0x6b472d89c7022a 0x21c45218355073a 0x14ec56889f70d46 0x3d0c39786ed1d3e)) (q (w 0x1f9456c85a105c2 0x3b4477187e914f2 0x45605b877f1dd6 0x6b44e383ed1bdd) (w 0x290c46083c514be 0x45456987810e7a 0x1bb474f8f430b42 0x1f9453c8ad905c2)))) (q (q (q (w 0x2dc3bf89f70fd2 0x2e447718ed11dd6 0x30a08ac77d016e 0xff42b840c38da6) (w 0x4445dd43fb87f6 0xff610b831e8223 0x1cc639881fb0ecd 0x43e53a810f0225)) (q (w 0x3e4206bc06d01ad 0x3b12089c4310ade 0x7546d7456f821a 0x1ad453f48719956) (w 0x10e46324879950e 0x2eee1cd8a1c94eb 0x31961a080d91691 0x3472655c54f1b01))) (q (q (w 0x15d268ec439180e 0x32d2552c577154a 0xf341b942cd859a 0x280c35d89f2996b) (w 0x280e1998cd693e7 0x34765968bcb1a39 0xb2c6b389170479 0x23c03588088597)) (q (w 0x1ae0ea840f01c6 0x2ef2071c39107e9 0x1afc2058c1f0ee2 0x5c4674809839e) (w 0x2bfa48bc013001a 0x16d42c14d819012 0x396e3bf8ad49b5f 0x3b463ee85ad1632))))) (q (q (q (q (w 0x2b0c3ef8d2d1621 0x169c2d58b1915e6 0x3b8e3bc8ad50eea 0x2a0c3f187751631) (w 0x3b4458a8ee306a2 0x1b746c08a4c9da3 0x2b0c51782191882 0x6cc3d6877b15aa)) (q (w 0x16f43bc8d2d1c8a 0x2a0c5798b1106a2 0x2c643f187e10fbe 0x293676887010eea) (w 0x2c8c4a089eb15ad 0x1d6a6c0c40b1ba2 0x360472d4dd19a92 0x334c3d24d819586))) (q (q (w 0x2b5e1a08ad699a7 0x1df457f86bb1b01 0xfc46e84d819586 0x1c7c3e783ef1182) (w 0x1904329863d122e 0x304c4334dd19412 0x112407d8e270d3e 0x233c56a89170e8a)) (q (w 0x3afc30786070c26 0x16ec6e88e2f0cbe 0x2c4456b8d810a76 0x1f9458c8a8315e6) (w 0x1e2c3ee87e90fce 0x219e7688a4d162a 0x2b9248bc73b0d29 0x2f32433ca6910ce)))) (q (q (q (w 0x302c2ae4a4d86a2 0x169c070813e95af 0x2f3636b869495cb 0x38a609c3510f59) (w 0x2b3a071c20905c2 0x374656e8d818fc2 0x2520fac1f51625 0x1db42b844d589aa)) (q (w 0x1162277ce4309de 0xc8c39d857f1a2e 0x1f222bfc6970d36 0x39c2ff82ff17f2) (w 0x1e5c7864b138712 0x2f044778f4697f3 0x396e2c885471066 0x246e0738ecf1235))) (q (q (w 0x3241b7817902c5 0x31c022436f8332 0x100c132828f0516 0x3aac395847f090e) (w 0xdbc3e7877d0b06 0x161c063c0c90332 0x161a767c49108ff 0x2bac768c4910332)) (q (w 0x3b8e3ba8b91016e 0x4543bf8ed11599 0x1fee3fd8ae89da3 0x1aec6694eeb94f6) (w 0x2b841a280db00e6 0x3c1e4d28abb147e 0x25fc783853b0ff5 0x6642c3878b14f6)))))) (q (q (q (q (q (w 0x1dfc768877d0bca 0x6b40d58ee3022a 0x3b46303865f034e 0x1cac131847f0ff5) (w 0x12cc2f281790f9e 0x6dc29d877d016e 0x181c1f0865f0a7a 0x9bc0b147fb9da2)) (q (w 0x161c06480c71dc7 0x3c1e0828b48818f 0x2dc786c7e515d1 0x197c29d80c69e3b) (w 0x6cc4f4847e818f 0x1fec78e8491018e 0x197c29d8ed10966 0x1fa453d40c78c0e))) (q (q (w 0x1fee3c58cd288ff 0xd1403986bb01c2 0x25fc55d8ae1148a 0x7141384f1d94f6) (w 0x4a422d86971bba 0x1d342c385831d56 0x5e43e787210ea2 0x197c25c849102b6)) (q (w 0x56630381591da2 0x56451f80b71e39 0x154c76881b70f02 0x197c2a0877d018e) (w 0xc6434b41798c0e 0x1d4c3a8874d07ea 0x4a40b187cf079a 0x161c75580c906de)))) (q (q (q (w 0x197c25c849108aa 0x1d4630381b31da2 0x1cc35d840b1901 0x2b8452283411576) (w 0x6cc620875112fe 0x1df42a081790f02 0x2dc303865f0a16 0x3baa0bcc0c70b5a)) (q (w 0x1df43954753816e 0x58c3e78265147f 0x12442c380c906de 0x15140da81b10ea6) (w 0x12cc25c80c702f2 0x31e76886070cbe 0x1cac2a08751036d 0x58c3e782650efa))) (q (q (w 0x12cc2c380c906de 0x124476886070cbe 0x6c40ac854482f3 0x197c25984b902f2) (w 0x1dd457541598c0e 0x31c05b815902f3 0x284c7678aea8ea3 0x12cc3a8853b0eea)) (q (w 0x31c05b86070cbe 0x1d4608a8acc818f 0x45453d47538efe 0x31c0ac87529903) (w 0xdbc2c3875082b3 0x31c303877f0bca 0x3242c38acc8ea3 0x271c4d181631872))))) (q (q (q (q (w 0x3bae0d98eee9d9f 0x1f3c39582651d9e 0x2e4c2f28aab0ea2 0x14ec3bf877d1722) (w 0x197c76880c702b2 0x2a8a063c6070966 0x1dfc77541598efa 0x2aae3be8ae08ea3)) (q (w 0x1dfc5664ecf8d76 0x334c0398f049da3 0x290c06c83410f16 0x2ae43f48a790f02) (w 0x16ec2da89a302b2 0x31c2c687510ea6 0x315c68d8a488ea3 0xc9c76582189a37))) (q (q (w 0x23041b78bbe9dd7 0x6d44b84eef87ce 0x29043c58cd300e6 0x58c0648cc09e3b) (w 0x1df45cd872b04ca 0xd3c77787cf078a 0x330600a8ee28e57 0x373a02fc05f0649)) (q (w 0x7ac02284bd024e 0xdc404b877d084e 0x3304259816304ca 0x12ac6e18270812f) (w 0x370e64287fa86e3 0x373e3c5807119a5 0x2a6c6e1897b1446 0x2c1449d8a349b87)))) (q (q (q (w 0x24ee3be8b911592 0x24ec3a88c411b85 0x117437c869703e6 0x10c4063858d0e42) (w 0x1df413084b908b6 0x116c1b883a10f9e 0x3c06481610b16 0x33043958089012e)) (q (w 0x6b40da81b30116 0x181c3c084b30972 0x16ec2da85bd0922 0x1f3a007c63d018e) (w 0x334a044c7210742 0x2864620878b0d8e 0x294c5218a4100e6 0x16f42c6800f12e2))) (q (q (w 0x1cac3c085b5036a 0x16ec0d681b31982 0x181c248863d018e 0x1cac10c84b90966) (w 0x16ec0d681b31982 0x12e4248863d018e 0x2912007c6070966 0x2baa04bca43016e)) (q (w 0x391c46041618682 0xd0456d437187ce 0x1dfc04b8161016e 0x1be600787810eea) (w 0x267c22184f50d11 0xc8c42c88b303e6 0x3f45e5880b1006 0x24fc023806901f6))))))) (q (q (q (q (q (q (w 0x19843d28cd31692 0x13d6185878d0d46 0xf9c1f58d150f9d 0x1df436d8211063e) (w 0x31042d684f48e57 0x27244bf8ae115c6 0x1d4a27acacd152a 0x1dfc3be84f5016e)) (q (w 0x2bac0558b9089eb 0x1af43c68cd28157 0x310427a8ae300e2 0x16b43be8ae112fe) (w 0x331a27ac753016e 0x1cac51380710d7a 0x25fc57085ad09ea 0x2ac3a980b71882))) (q (q (w 0x1e043be877f012e 0x6d40d6800f0c0e 0x25e3ba84610df2 0x5e42d98ecf0ff5) (w 0x25fc55d80d900e6 0x3c3c08a45134a 0x2ae227ac6f9036a 0x28f2395c97d00e6)) (q (w 0x13d249dc795020e 0x334a04bc097022a 0x16b43c580710d7a 0x31044bf8a2715c2) (w 0x1df40558753022a 0x1be404b8351069e 0x3e0078781036a 0x3a04bc6bd1555)))) (q (q (q (w 0x1edc6e5400f8366 0x16cc2ed8ab889eb 0x323c4a289eb0b1a 0x73c35e878b0472) (w 0x2b6c5688a4300e2 0x27aa37cc97d144a 0x86c4a28a850b1a 0x7cc11c86f9191e)) (q (w 0x1af427b832304c2 0x28940e7897d00e2 0x37ba37cc78b15a2 0x20cc09d875381b2) (w 0x11242c1486190c2 0x2ae43298ce9128b 0x1c842c685b30f9e 0x268c1f384ab18ca))) (q (q (w 0x2b640f981b3063e 0x3ec43082cd0472 0x1c40e7878b0df2 0x25f45128ad10d7a) (w 0x1dfc5c88b93159a 0x13d410c81150eea 0x1dfc4fb46f9836a 0x26d44878f1490c3)) (q (w 0x1f3c03880d90e3e 0x6cc1f7897d1346 0x2ae44fe86c5036a 0x243e35e81cf0b66) (w 0x1e944a087531369 0x1d4e56886bd121e 0x1dc65682950479 0x35c20a4295839e))))) (q (q (q (q (w 0x249c40888af052a 0x3643a38b291246 0x2b641668f0481af 0xbb433c84cf01ae) (w 0x332c76488f90ede 0x20d443188191646 0x73c3d289491282 0x2ae206bc0d90d7a)) (q (w 0x35c2c685b3128a 0x1d4c6c98ce90c82 0x2b445218adb0f16 0xd443bf8acd144a) (w 0xc2c43387b70df2 0x45427a88610432 0x3b6466940d7801e 0x1df406b44f58366))) (q (q (w 0x109c5d28ef881af 0x27dc0078be10d8a 0x109e1a7877515b6 0x125c7178081096d) (w 0x190475f85250892 0x16cc55184f48df3 0x13d61a08ab90e56 0x33a43e783c51df1)) (q (w 0x109c27a85bb0df2 0x290c3c589f7036a 0xdc43be877515b6 0x13da213c34f13ee) (w 0x1e0421344f5823e 0x45406b877f159a 0x32c1e6816681af 0x1f3a213c11f0642)))) (q (q (q (w 0x1624329840308d2 0x11a62dd87450b0e 0x2c7237cc37d0ff5 0x1be45828b0d01f2) (w 0x1be60a2882b1796 0x1984352840b1a31 0x1d4e5828b0d1592 0x29245208bc91495)) (q (w 0x1d4c1be834118ae 0xa2c67846f98df2 0x1c9c1e286f10df2 0x163432c87cf0e12) (w 0x10c462986410b0e 0x1dd400784691a06 0x11a60d98c41069e 0x1bc62d68ed51591))) (q (q (w 0xc8c1f383eb08d1 0x2e6c5f2832109ee 0xd3c0d981ad084e 0x2efc4604469801e) (w 0x1eea37cc34f07ce 0xa423a9c3f506e6 0x160c20181df0076 0x122c27d85448077)) (q (w 0x31922a2c5830cbe 0x25b461a85ad0f16 0x102c69f47bb9c1e 0x2c144c58b1d1592) (w 0x31f44a38d1b037e 0x20c44198b751646 0x2042c6813d105a 0x1eec32084b70a8a)))))) (q (q (q (q (q (w 0x3454126869f00c2 0x1f2c1e287290516 0x6d43ba800f0e12 0x1df40d98c41069e) (w 0x194c32c803a8a8b 0xfac18d85450f9e 0x109c0b287530956 0x3c0d681b3069e)) (q (w 0xee234812701f6 0x36b2213c5530de1 0xdc401d44698816 0x154c0d987810116) (w 0x27aa01dc34f01ae 0x93434f80611e6e 0xd040e281c31f26 0x70c1708eb88387))) (q (q (w 0x38407d85ad0f16 0x3d344f08bf11426 0x35c18587b70076 0x1d6a01dc34f0eea) (w 0x16b40bc41c38a06 0xf147864179816e 0x15164fd8aeb078b 0x196605b87e515d5)) (q (w 0x291434f816119a5 0x196457487811aba 0x1cc2a287cf0cb6 0x269406d81b512fe) (w 0x2bac3c581790366 0x35c05b89fb0eea 0x14ec6ae45458076 0x27ec34f86b515d2)))) (q (q (q (w 0xf164fd83c48cb3 0x179c3098e331b4d 0x18c5ba83c50f9e 0x27ac669894100d2) (w 0xc2c433800f0cb2 0x269406d81b512fe 0x2bac3c581790366 0x2aac05b8abb0eea)) (q (w 0x29143ba854502c2 0xec06b80b70f02 0xd3c01d89fb06e2 0x291201dc0d7016e) (w 0x2dc07081618f02 0x1e2c04b87a486e3 0x2dc5138833128e 0x2b841728ec0812f))) (q (q (w 0x1a7c36186bd15d2 0x3c3417280ce878b 0x25fc03b8abb0a7a 0x86404b814500e2) (w 0xdc43ba8aeb02f2 0x35c05b803b144e 0x15166348ec8819f 0x25044f587650ec2)) (q (w 0x179c77e46599996 0x1dc55d853d078a 0x25c0a2807112fe 0x1dd457581790432) (w 0x33c74a8a2706e2 0x2dc3c08a450076 0x25040df465b81ae 0x2b8432d86f1936a))))) (q (q (q (q (w 0x2aec29e83c5019e 0x514038807712fe 0x8643ba8aeb012e 0xdc40bc803b144e) (w 0x35c05b8781148a 0x19042dd8944812f 0x3b242f38c4a819f 0x20b45d58b75136a)) (q (w 0x2e6458280e1028a 0x35c03887750efa 0x1dd44c5803b0432 0x33c3354179836a) (w 0xec51a8179084e 0xdc606b80970eea 0x1c7c3e783e70649 0x4ec0f98b1d01f6))) (q (q (w 0x20b442e8239059a 0x1df458281cf136a 0x262c038821901c2 0xdc4730896d036a) (w 0x163406b8427001e 0x1dd401d8a3502f2 0x1f3a0bccb99012e 0x15ec5b5837187e2)) (q (w 0x2b24701844d0b76 0x1a9c35f8b1d161a 0x1df434f8b051ad2 0x3dfc56443c5946a) (w 0x5e41e2866b019e 0x35c2a9800f146a 0x5e604b87750076 0x26a43c580db19a5)))) (q (q (q (w 0x2dd44a08c6e878b 0x14f6620856307cf 0x310429e8eff18ad 0x2afc03b83c48a7b) (w 0xf9c66c43c58a7a 0xf144ca8a231456 0x1e042d688a30432 0x179c0bc803b01ae)) (q (w 0x26d478e43c58c2e 0xf143c08c411282 0x5e406b85ad1146 0x864637803b0432) (w 0x35c0bc88a30b5a 0x1dc66943e78076 0x31041f38abf0f16 0x35c2d688a30f02))) (q (q (w 0xf9e01d821902f2 0x1f3c2af87091841 0x25041ba8b751646 0x1e2c20587a51602) (w 0x228c50c8a231456 0x16b410c8c4107ce 0xf143c0817901ae 0xf163be81b30076)) (q (w 0x33c6d48dcf1b39 0x31021f3c5ad0432 0x1bc44b8453d8f02 0x267a32dcdcf1306) (w 0x10c42268a2d0cc2 0x2f2c40588591a06 0x18c03480fb01fa 0x1e946698b49127e)))))))) (q (q (q (q (q (q (q (w 0x28ac5dd896f0f16 0x184c3c0865b143e 0x6cc3be853d07ce 0x3c18583e1036a) (w 0x25c1e2803b0432 0x18e0bc80d70b5a 0x119a034c0710285 0x2a34658840114d6)) (q (w 0x16ec0098017001a 0x1c7c1b889e681af 0x184c3be8b0306e3 0x1b0c35886bd01ae) (w 0xdc41c543e78d3e 0xf9c6d486130efa 0x3c34f8f9f019e 0x25c1e281790076))) (q (q (w 0x1af4570400f80c6 0x1b1201dca2715d6 0x306a031cae7016e 0x114c2c141799d4a) (w 0x1df456843718c82 0x31e31e80c68717 0x160c2c486430251 0x16ec0638a6b001e)) (q (w 0xf9e2d68b48878b 0x31c1e280cf0025 0x6b409443c58b76 0xf1400884c10e8a) (w 0xf162dd80c7001e 0x8640d98c4107cd 0x26d4444453d8f16 0x2b4406c865b97f2)))) (q (q (q (w 0x289452f89c71346 0x196c58246f19486 0x29bc4eb8a3514a6 0x8643788c410a7a) (w 0xfc40f88775049a 0x106c1d083ef073a 0x2ea424b869f17c2 0x3c07d805500b6)) (q (w 0x6b4297877f0c26 0xe8622785bb0366 0x162229ec5ad19a5 0xe861d0844f0b76) (w 0x31e446e8279188d 0x22244478bab1096 0x24d419682eb17f2 0x6408283c90f02))) (q (q (w 0x233c47989c3126e 0x6cc31083a11212 0x14bc32f81ad036a 0xf1426186130efe) (w 0x662dd800f0002 0x621d0c5ad0f49 0x16ec0638017001a 0xf1600381288033)) (q (w 0x2e7232dc0cf0031 0x8c2b146f1822a 0x240c41a80df028a 0x39fa394c8fd16ea) (w 0x47c20046ab8d56 0x16c46494753824e 0x5140238da68ec3 0x1a523ddce49027e))))) (q (q (q (q (w 0xe4c0ae47cb8d96 0x199e1c3866682bb 0x157402380231271 0x1fee09f81450ac6) (w 0x50c024804b0d15 0x47c0654811918a 0x22be2d48e6490b3 0x23ea462c7e311f5)) (q (w 0x2dc52f490f8fd2 0x18fc3a8492394c2 0x1d463ba8ca88c7f 0x1dd4493c7e315b9) (w 0x25163a88ace926b 0xb0c4a881d1097d 0x198442d887b1216 0x1dec7aa49718d4a))) (q (q (w 0x249e08a8926933f 0x3641c48c051959 0x348c2bf89a303e6 0x1f7c56c86d10366) (w 0x73c4938a7906a2 0x1dd43bd8add1486 0x2b3c020807708c2 0x303a493cad10ea2)) (q (w 0x8f46dd87d90e5e 0x323c63e89111286 0xc1443d88811796 0x1f7c06c838915b2) (w 0x10403b859f039e 0x290a51ec4390d7e 0x268c51e8a858ef6 0x2b744938ad315a2)))) (q (q (q (w 0x15ac3a88acf012e 0x25e3a88acf0366 0xea2165c6bf0595 0x12b41d4c54d0c5e) (w 0x250c204880d0e66 0x2f2c49481d1180e 0x217442d8b23165a 0x153633086bf0b3e)) (q (w 0x254415dcc070575 0x242c25f8819165a 0x34643ec840f122a 0x10e433086bf0b3e) (w 0x172c0fb81fd039e 0x74415d4a3d80ee 0x2f2c59188ef12e2 0x1cbc4a18919123e))) (q (q (w 0x150451e87090eb6 0x8f415c82c912fa 0xb2c56c854d0586 0x73c2e581fd03ee) (w 0x10403b8ad51522 0x29e454286610d7e 0x2b444938ad3012e 0x14aa04bc751159e)) (q (w 0x94a0e8c3530db2 0x30740f98d330dd6 0x10e4352866116da 0xcec0a141fd95a6) (w 0xb841718a790e56 0xaee3f18a7884a7 0xb0e3ba8add035a 0x6ac4be42cb959e)))))) (q (q (q (q (q (w 0x33ca28dce9b0a36 0x952295c56b0596 0x7c469982d90dd6 0x271c31c81fd183a) (w 0x23cc107812100aa 0x198435284390a56 0x1d442cf8ad115a6 0x1dec04b8a2506a6)) (q (w 0x15ac230899f01f6 0x146a090c097144a 0x167c31c89c70d4a 0x1bc033880c83fb) (w 0x362438684ad03fa 0x18bc48588ef180e 0x30747b38a05123e 0x2a4456c8d331ace))) (q (q (w 0x1a94330859f15aa 0x271a0fecad30872 0x7cc5b686390596 0x2b4c1a9859f0646) (w 0x41c16189c68597 0x2b4409083d70596 0x25c5128751159e 0x293449a8a788243)) (q (w 0x34543ab42c38236 0x7cc397882b04a6 0x2db460e8b410dd6 0x271c083863903fa) (w 0x1a0c33084390586 0x2b3c2cf8ad108c2 0x25c51283530ea2 0x486090877b1486)))) (q (q (q (w 0x4820fec56b133d 0x28940fe8ad30d4a 0x25e5688461012e 0x1d62090c5bd1c89) (w 0x32ea0fec4af09ae 0x17fc745425385d6 0x1bac5e142c38b2a 0x20243b68c508597)) (q (w 0x11340e2869a8a37 0x454522452b93f6 0x182630484c08a9b 0x8d2317c2e11f25) (w 0x218c0e587d904ee 0x72e4a08b231292 0xc3c02580c113a5 0x309415289b7061a))) (q (q (w 0x22440fd83350f22 0x5446240c190c6 0x285a11ac0110016 0x8d650982350eea) (w 0x243a152c6150c11 0xc3600a80110016 0x2c00a87f311f5 0xc3411a430f8022)) (q (w 0x390c21a8472846b 0xcd62a5855c861b 0x1e9221ac7e713fd 0x1ddc50944738d62) (w 0x1c363ba88208c13 0x2782395c4fb08b5 0x1f9c5d647518f02 0x146e070851a8fe7))))) (q (q (q (q (w 0x28244f68ddb0885 0x1a2471f86868887 0x247e07087509043 0x2202493c52b140d) (w 0x24d6175887b190e 0x27e24a1c35b0b39 0x16ac28d49719916 0x146c5da8c5c8a37)) (q (w 0x34474949b7839e 0x199c0fc837b01ba 0xa546568c111d92 0x28244f688631032) (w 0x274e1758077039e 0x1c345d687471d71 0x1c3600880150016 0x278630686050981))) (q (q (w 0x3da4f6cbc70ce9 0x1f7448040f7824a 0x28163f28bac93f7 0x1a6c34a82b30e85) (w 0xafc0328b169413 0x309c11c82ef05da 0x146a15fc1cf1d92 0x1dc5ac8cad1806)) (q (w 0x2a163ef8900947b 0x2a12546c0771e61 0xbac7884a858eea 0x28165428a04952b) (w 0x2a32542c6d71c49 0x19047554a8d867a 0x2aae31e8eaa9547 0x2f62573c1151641)))) (q (q (q (w 0x2dd45d58ee901ce 0x200e0688802962f 0x16542a3897111b9 0x1b5c2258e2892e3) (w 0x246e1c4891a9653 0x3445ac81cf1861 0x19c3cc8d1c81a3 0x114c48b4b4180de)) (q (w 0xa0c14589da922f 0x7ec651428384c2 0x2e4e1758ca096db 0x160a01fc043007d) (w 0x37ca5ccc6950a0a 0x16cc6694ba580ee 0x16cc4f54ba980ee 0x2f0e3308c1e977f))) (q (q (w 0xc125e3c3af1529 0x7d25e4c0d90712 0x13cc4554bf186f6 0x300e36e87ac9157) (w 0x27b25e1c1cf1785 0x226c2af83750eda 0x161a603cb751646 0x16bc6c14c0f8c7a)) (q (w 0x309e2268466983b 0x30c63b5877107fd 0x3dda634c77519cd 0x167c53a4c6f8e46) (w 0x29ac224800c94eb 0x321e3be8a8e94d7 0x282425784ff1651 0x349c2b94c93979a))))))) (q (q (q (q (q (q (w 0x9b60868b2d04da 0x2a22b9c7e31475 0x1f7c5c640a9856e 0x2e342ff8d06856f) (w 0x16ac6834ca1932e 0x6b44dd81050286 0x1de466c8a429947 0x20b45ba87771492)) (q (w 0x1dc0d989971946 0x340475e835b1432 0x328e68081b31942 0x355a656c35b1f05) (w 0x328462080770b56 0x3d7c50c821918ae 0x1d1c09086e90366 0x1ddc3d48cf50c9e))) (q (q (w 0x4ea62bc7791486 0x2474419868b01ca 0x21f4082888d111e 0x290429d81ad1376) (w 0x29440d98ca31882 0x286415b81fb0d4e 0x1eb4193835b1d7a 0x19843bc8a4318ae)) (q (w 0x1e4c2de87771492 0xddc68540e59496 0x151c6968ebd03f6 0xade50c82191486) (w 0x2e542ff81b3132d 0x2e3450c82b71482 0x290215bca491486 0x290c4a185590d4a)))) (q (q (q (w 0xdde3bb8a490ef2 0x32e41bb82b719e9 0x291452587790eee 0x49469540e581ca) (w 0xdde21e8478856f 0x28663aa82d50de9 0x392524c9430431 0x3d5449e4a4b995a)) (q (w 0x16f452280e50f2a 0x24f623082191496 0x291c525c7e11719 0x24f6529893d14a3) (w 0x3a3a5cac4571bc5 0x294262bc6270b1e 0x294c49e8a411492 0x29262df8b70927b))) (q (q (w 0x161a50cca190ebd 0x9842514a51824a 0x292e5258a528947 0x6b44cb8b611375) (w 0x24f43bc8a430366 0x265e5298a4b148e 0x304c0eb8ca31481 0x32b449e86d11a46)) (q (w 0x292c52380e50b7a 0x294c5c68ccf14a6 0x14e62e3853881cb 0x39607289971489) (w 0x24f66278c89168d 0x30d24cbc5311ccd 0xdc461388490832 0x29043c189929483))))) (q (q (q (q (w 0x1e0c5954a418b6a 0x1e0c5474a419482 0x29063f38a471482 0x201a054c5070151) (w 0x10aa283c06f00ce 0x15a426b848d0f06 0x39607285728857 0x294a027c04f0401)) (q (w 0x1edc5c682018fd2 0xb845b58c18891b 0x321c34f848d1476 0x15342268fa51482) (w 0x1edc5c68a531326 0x10c4343448d8efa 0x1a6a26bc76d0b06 0x1d0c22686cd0566))) (q (q (w 0x3c1c4dd454d8e82 0x15ce0d685ad1882 0x1e44246877f1486 0x294c0078a39066e) (w 0x12360d987b7171a 0x1edc5c687e714a5 0x291c246825e8e83 0x1edc5c68a530e82)) (q (w 0x1d063648916891b 0x39248bc11f0645 0x12362468a550fba 0x3924c9c77f117d) (w 0x294a072cb8d0f3e 0x294a4ddc0e51832 0x2d724c9c0e51326 0x385423c4a41900a)))) (q (q (q (w 0x292e6058c28948f 0x2dd4481881901ce 0xad43a14a8f91fa 0xf427084288e87) (w 0x138606e8802807b 0xab2277c4ed09dd 0x1052142c36d050a 0x40c40342ad8046)) (q (w 0x1db460f436d81fa 0x2d1e22884c69007 0x2eb23a1c7430d2d 0x302e4808b6b8fba) (w 0x241261ac7e91515 0x1f844984905940a 0x115e22b84c6990f 0x350a263c70d141d))) (q (q (w 0x2dc5134a0f824e 0x151c48d4c89944a 0x2c7c4d78ae91943 0x2dc5754ca395b2) (w 0x31041174cb995b6 0x18346d4422f95b2 0x3640a24cbb8c0a 0xc4410283129983)) (q (w 0x2f9422d8588840b 0x15242af4b9b9736 0x22cc45b886b01a6 0x229e453855e90d7) (w 0x22de302860d12d9 0x2f4a055c7750155 0x183c674470d8e1a 0x135614084d497a7)))))) (q (q (q (q (q (w 0xada263c62f098d 0xcac01442b78c86 0x18be3068ec28053 0xb2a133c33304cd) (w 0xf3c0ae42cb86b6 0xf3e36f899682bb 0x2d5a4cbc5bb184d 0xcac7184c27801e)) (q (w 0x45e3ce8116998f 0x22ba0dec3390379 0xccc4db43398d76 0x11ce3c68472915f) (w 0x2e6228dc33d0a35 0x87c51e49b788a6 0x29d63598a74947b 0x347a546c5ab1519))) (q (q (w 0xbac2a84b998686 0x332e1308fbc8aa3 0x35c2627c333189d 0xcb42b74ccf8f36) (w 0x94e19682528adf 0x7f206bc4c101ad 0x1a9c0e541fd89be 0xa5619e82948397)) (q (w 0x2ca2277c79909dd 0x1acc5d24b29895e 0x2f0e3538bc2974b 0x1d9a674c2c91f55) (w 0xfec08747678f36 0x38e1a780e2821f 0x135a027c79b009d 0x1ab439843fb8ec6)))) (q (q (q (w 0x1cc619e89d289af 0x2d024e9c0db0585 0x165449e4b4180ee 0x44e2b68112927b) (w 0x20422b6c3411691 0x38460348118d46 0x33d607682a2980f 0x340656586af161d)) (q (w 0x341e58786a3160d 0x2c7a001c7a30005 0x2c3a685ca370d86 0x13cc4bb46a98d52) (w 0x1c046cb8a6889e7 0x38452a47038e06 0x1aa63548b1e9a2b 0x346e170834f049d))) (q (q (w 0x295407381b31365 0xe440ad8cb49a3b 0xe46618891a82b7 0x3a7a618c6b1161d) (w 0x28da693c71d05b2 0x2832699cb070d7a 0x24ec5ad4be397c6 0x193c0d989b301b6)) (q (w 0x1fa437f85930a8e 0xe05b87dd0006 0x2c7a2c9c5290a11 0x241269fcacb0d82) (w 0x1b1c53b4d67801a 0x1b1c51b4d71943a 0x1f746804d839596 0x2a6c17088a29b27))))) (q (q (q (q (w 0x212420d80d69147 0x1d1c34189970e82 0x50c08480d28e83 0x34c27e4143828a) (w 0x50c0378067101a 0xbac19682fe81a7 0x13f61a58f948287 0x2a2453c800314f5)) (q (w 0x2d3e1c48b4e9b2f 0xd8e1b283630621 0x307a366c6cd16fd 0x8e449a8023003e) (w 0xbac0fd86fb1822 0x2ff200fc1cf0cc2 0x17fc63985470b2a 0x13cc2ba4b7f82d6))) (q (q (w 0x2ccc59689f91de6 0x22aa279c10d0f3a 0x15d42fd85eb03f6 0x157408b831313f2) (w 0x20ac5ba8b33165a 0x1e742ca8547105a 0x304607082eb021a 0x1e744fc88ab0ae9)) (q (w 0x37c0a04575821a 0x6b44e240df80da 0x2b2c0838b7e9157 0x1f945854b7f816e) (w 0x36763be8a1098e7 0x28da28ec2df0a39 0x190c4ec4dc3822a 0x372e7b78bf915da)))) (q (q (q (w 0x30fa6e7c77915b9 0xd7429184df06e6 0x1fb458f8d2d0dd2 0x4ec2d580611596) (w 0x237407083b706ea 0x20cc0a3877915ba 0x223c08281391756 0x27641ec8c5b1112)) (q (w 0x190c31e86411b96 0xc2c1f08a170c42 0xbdc19883b90f2e 0x4a21ecc5bd05d6) (w 0x14ec0d3865f1eae 0x113458780f9163e 0x3aac0678b070862 0x16f43bb85830b0e))) (q (q (w 0x2eac48e88dd129a 0x3ec4328889111a 0xf643bc858715ba 0x220a07cc5bd0616) (w 0x6ac4c64c3f9b36 0xd9415e86029b97 0x31e418282cd047a 0x20c45d58c9b191e)) (q (w 0x1c442f813b105a 0x130c7588a370432 0x1ddc583869f095e 0xd962268b0e857b) (w 0x336411c84bf1596 0x2dd46478c7911f2 0x4ec41688311756 0x28dc10c807110be))))))))) (q (q (q (q (q (q (q (q (w 0x179c30f84b91d62 0x2c1c34f8ab51632 0x2b7415e89b30eee 0x16ac03a8ccc857b) (w 0x12147588acb146e 0xaf432f850b09f6 0x29540d981b5131a 0x1dec56e8d150d3e)) (q (w 0x6c2de85830862 0x161c7558f7301f6 0x1eb450b8ebf0b06 0xaf61a887790b7a) (w 0x345c19186910435 0x31fc748421b8b02 0x20b4762448580e6 0x2a2c4d9833b162e))) (q (q (w 0x12144c681b50362 0xdda242c5ab01c2 0xc3446489390a0e 0x16ac3b185490a96) (w 0x151c5b48d8886ef 0x1bac2428b1e8a17 0x1a7c3778acb0462 0x2e343bb877915ba)) (q (w 0x27645cd8e1a890b 0x1bbc3d38b831e16 0x121624280fb0f52 0x2bb2348ca4d13b1) (w 0x2c642d584850262 0x2b2c34f877915ba 0x2d5468a44858dde 0x1e9e3bc8add0f3e)))) (q (q (q (w 0x16342de850b15d9 0x2b743bb82311596 0x16ac59c47a98ef2 0x2a2c5388b178772) (w 0x1e4c3d6835b06a6 0x2b745c68acb0f52 0x29c23d4c4850ef2 0x250c545835301f2)) (q (w 0x12145c687ad146e 0x26ca5b4ca370b8e 0x4b45508b9b834e 0x2b745c689c114e2) (w 0x250c54585c70ef2 0x28dc3d48b6915da 0xd4c7a447a98f4e 0x24679812f062e))) (q (q (w 0x2da62e389c0862f 0x10c45b48c0914e1 0x171c24287771c46 0x2e344a18a8b0676) (w 0xc5a63fc77915ba 0x121450b8c7f000e 0x46c6894c7f95da 0x31741808a711686)) (q (w 0x2dd4596855f0ce2 0x2404416882b1756 0x18403d80810282 0x151c2ca813118fe) (w 0x1ddc5838b1915da 0x2a2c19d877915ba 0x29c263fcb8d1286 0x2a2c63f80f916d2))))) (q (q (q (q (w 0x2b725b4cb8d1286 0x1e5c5c68779162e 0x31fe6568a8a962f 0x8447a48e450e85) (w 0x31fc58b8a7106a6 0x2b2c24285bd06e2 0x44c4fc474396d2 0x236c4488b2d04da)) (q (w 0x3144175832d11ca 0x2bb4028854714e2 0x2da456585ab0e86 0x2b743bb8b07171a) (w 0x31423a1c4850ef2 0x2c3a4fcc5470b22 0x28dc3d387a90e86 0x1ea61a987ac8e87))) (q (q (w 0x1eb41ad83d91515 0x16f42c387a914e2 0x1d0c51b8485171a 0x2a845cd89d88f53) (w 0x16545458a71076e 0x2e3451b835b06a6 0x2c5e3cc877915ba 0x1676352859d1595)) (q (w 0x1674098858d0f59 0x1ddc5838b19162e 0x28dc242877915ba 0x15da58bc7a915da) (w 0x3e2446d4b698226 0xcb472d89f9111e 0x2c6456585611a2a 0x2c1c3cf8b55156a)))) (q (q (q (w 0x2b742a384850eee 0x1e745c682eb0ef2 0x69c4ec456195da 0x2a842ca89b3076e) (w 0x1e742b085c718fe 0x2c5c58783d714e2 0x28dc3a187a915da 0x15863bc8add171a)) (q (w 0x4145768b8313b1 0x28dc1a98a71021a 0x4c23a1c56101f6 0x29c41eb8b0f0b3a) (w 0x1a3c576810d0b2a 0x12142b080fb0e86 0x1ddc3bc8b0715ba 0x3c4a242ca371632))) (q (q (w 0x3dc457645618d7e 0x2e3442f80f918ba 0x3e63bc8add090a 0x1ddc5c688af160d) (w 0x111e43584468b3b 0x2b7407c859d1595 0x154207cc4850ef2 0x8e4446806d123a)) (q (w 0x1a9c0e786fb0626 0x295458382eb0b3b 0x1e6c020877b0eee 0x1542347c48503f6) (w 0x22245d58ec901ba 0x1546446891d191e 0x2a2c347810516ad 0x16547a740f981f2)))))) (q (q (q (q (q (w 0x10c4576887b0a8e 0x2b7454281d718ba 0x1de47568b8d10be 0xc2c242821f0b8e) (w 0x2e4a07cc0f9161e 0x22bc6e7468f8b3e 0x2b2c3bb8b8d160e 0x2a3207cc48501f2)) (q (w 0x5de2a38d8902ee 0x1d0e2a38c8314e9 0x2024472876f0a85 0x38428dc1cf0a36) (w 0x2c8c5b945438b56 0x150c5c647a996ea 0x2c1c2428acb0082 0x157a404c7771b9e))) (q (q (w 0x20d45ba81411932 0x10c42bb88f111d2 0x389c2a385950f2a 0x3ec0928f7515da) (w 0x345429d84850082 0x1ba43bc8add0ef6 0x29c440485c7163e 0x3a245cd486b81f2)) (q (w 0x304c545848500e2 0x1ddc583877b14aa 0x21ac5c18aed0b2a 0x1de456e85c70dd2) (w 0x202407c8a71163e 0x16540cb486b9b96 0x15ec3ec8364832f 0xf8c15c8e9f0e12)))) (q (q (q (w 0x227c0cb8aed077a 0x220c5d589111066 0x26cc4a681bd1102 0x345452a853b0082) (w 0x2c1c3bc8add0ef6 0x2764242885f0eee 0x171c6098a8b10d6 0x2c7c37480f914e2)) (q (w 0x9fa0dec1b11012 0x2c8c5e58ec9149e 0x8f442e885b1756 0x2c3c33086a70f26) (w 0x2ad458c8431089a 0x33ec713890084ff 0xef4450837f04fe 0x295429d80411bca))) (q (q (w 0x1de456e877b1a2a 0x276442f8777160e 0x2634164807110d6 0x304c5458485037a) (w 0x1ba407c8a710b8e 0x3b220dec809163e 0x2eac596865f1f02 0x2ff4416882b0bce)) (q (w 0x151c2ca8107032e 0x21ac4ec81bd15da 0x2b7452a8d15160e 0x1de429d877b0eee) (w 0x171c2428041163e 0x2edc5dc41979012 0x9fe3f68196837b 0x216c689895b04f5))))) (q (q (q (q (w 0x312415f83af07a6 0x1c3c3b58375097e 0x2eac64d8ec9060a 0x1ae410f8ab51632) (w 0x2bb45878799039e 0x3ec083869084f7 0xd960da898c857f 0x14e413d885d059a)) (q (w 0x104c13f8a8b06a2 0x1042a38595037a 0x2bb440480f914e2 0x12140e781970d72) (w 0x6f65c68eaf1b9e 0x162427b82610435 0x11340678a088437 0x65c3a388090dae))) (q (q (w 0xb34648813a84f7 0x1604716898d00e2 0x86c62d80fb1b32 0x217c3d6863d0c82) (w 0x1fb45458351057a 0x6f413d8b0f0d5a 0x29c42428041043e 0x65c40485c701f2)) (q (w 0x184407840f98f4e 0x22445e58b30832f 0x36c20dec949127e 0x1e0c56e421b8b5a) (w 0x9fe313863684f7 0x2bea15ec0811c3d 0x184607c837f8fd6 0x29245764691963e)))) (q (q (q (w 0x1c3e3528e7b1596 0x1dae1088b3f0afd 0x29245268cdd15d9 0x1a943878acb01f6) (w 0x1de456e876b161e 0x1ddc60982e1160e 0x7c2387c3530d3e 0xb8468d8ecb0506)) (q (w 0x4f41418cf08f4f 0x20d44d980e30956 0x1c3c62188f10bea 0x3e457d8a170c4e) (w 0x1de456e8d150b1a 0x16fc57682bf0f32 0x2c1c58786a51596 0xb84609876b0f4e))) (q (q (w 0xd4c34887770ef6 0xc59046918d3e 0x1f9c57d470f81f2 0x216e590870f1013) (w 0x3e3242fc1e704ad 0x1c3c1bf486b8e1e 0xcf415f8c2286ff 0x2a2c3bd8a551a2a)) (q (w 0x28dc42d8a7110d6 0x1c3c57d86270f2a 0x16946458ec8915f 0x3454501810d05d6) (w 0x1e542c7877b14aa 0x22bc3878afb0c4e 0x216c757885b146e 0x5041118c5c915f))))))) (q (q (q (q (q (q (w 0x18dc47888351032 0x151c08680e10b4a 0x24d2111c2eb0f3a 0x189c57d45a58826) (w 0xdfc58f49358e1e 0x253619e8bfc86ff 0x295607081071845 0x2c3c11885170d55)) (q (w 0x1bac36c86e5163e 0x216c3878afb0b1e 0x27e228bcacb115e 0x2c1c56588bb16ea) (w 0x216c37286ef0a2e 0x1845f44517915e 0x3544255872f027a 0x26cc41a891d01c6))) (q (q (w 0x3b742fa88f111da 0x2bec2c78a171886 0x7cc15f8b070d22 0x1e643bb82f70f4e) (w 0x17241708b3f161e 0x38428b837f0f5a 0x22bc4358a8b06b6 0x154c2b5870f10b6)) (q (w 0xafe3878afb0c4e 0x29c4196893510ad 0x216a15fc0e1057e 0x2bea15fc2bf171a) (w 0x1d04404437f8fe2 0xafc13d451795da 0x2c3c28b8d3304f7 0x342c6998d830d62)))) (q (q (q (w 0x9ec5764517946e 0x15242a58d4e84f7 0x24e22c7c5630aba 0x102c2b18c5109a6) (w 0x5862a1816089a7 0x29146fa81b315bd 0x29ec06d89a501c2 0xd1c3bd8aea8d23)) (q (w 0x2bb41a181608d57 0x8640b046e58fc6 0x150a0b0caed043e 0x2b7a387c21f16b2) (w 0x1c3c5228df502c2 0x1fc60d989a482c3 0x16ac20585630bfe 0x29146fa8adf02c2))) (q (q (w 0x5863728a7b0e1e 0x58447288350289 0x1a420b0c0770b56 0x1aac0b046918dca) (w 0x586348870f148a 0x1cb2348c2111f5d 0x15a2273c28f09ce 0x35243d846ab884a)) (q (w 0x20261238f188dcb 0x148a42bc5031419 0x137626e84e31012 0x382a404c0811c41) (w 0x3c45f485b80c2 0x806072820090d7 0x294a42fc08110bd 0x80451d80e510d6))))) (q (q (q (q (w 0x8060728a531832 0x1db41898e150d15 0xa3c04c486b8ee2 0x39412f8a528133) (w 0x15e02b821c84bf 0x15ca10ec06f08f9 0x26ec12f87910366 0x28e40728a53066e)) (q (w 0x8064c98a430402 0x39452982291655 0x2d4a072c48d0402 0x1cc6d542018212) (w 0x97e2608a6a8453 0x2b7a147c0db135d 0xe3c072448d8fce 0x5e60bc8e3a871f))) (q (q (w 0x30042b9c78101c9 0x29840d689c90b5a 0x12362468ed1001e 0xcdc2d685ff1c19) (w 0x22fe2468d34915f 0xe74072447f88fe 0x5860b08acc873b 0x4a49ac791154d)) (q (w 0x2b724c9caab1546 0x1f8c53f49bb8bea 0x1aae30686aa9473 0x28ee05b87e1057d) (w 0x2b2c521c7e11579 0x1dec0724a458eea 0x29d63f08af694a7 0x2a1657682bf15b9)))) (q (q (q (w 0x16546514aa18fc2 0xbac3bc811515b2 0x16945e14aa38ad6 0x29222d2c2eb1d92) (w 0x1dd470b4a4986b6 0xb3e03882ce954f 0x2bda58bc10d18ad 0x17cc2ae4aa7954e)) (q (w 0x2cc616f82569657 0x2c5e07085f3162d 0x2a122cec1fb0b39 0x2d4e56687e1022a) (w 0x9dc6638c2f059d 0x154400f82390dfa 0x1a9c01484bb0df6 0x7ec1758793039e))) (q (q (w 0x9de07085a4803f 0xb3e17585511525 0x330225dc7711655 0x2b322a8cb4f18d6) (w 0x1bee3bc8ad303ae 0x2d64549c3e1003d 0x3a342c68c130df6 0x2cae2d3859b0dd2)) (q (w 0x39125abc77715a1 0x16547474b7386b6 0x1ddc5774b8d81c2 0x2e6e0e78bc89727) (w 0x2e325dbca2316b2 0x271455d8639020e 0x2ae41ad81ad0242 0x2ae42ff8a430ef2)))))) (q (q (q (q (q (w 0x1dd45654bc38ef2 0x2afa5e1cbc31833 0x6cc5224c2f8eee 0x22aa522cbc31342) (w 0x2ae455d85c916fe 0x22ac2de8a429157 0x22ae3bc8a4516b2 0x2eac5ba84bb1d91)) (q (w 0x347c3bb882d157e 0x6cc0d78abd12f6 0x2ae407088ab1342 0x2d64511858d0ef2) (w 0x348409d44bb948a 0x220c64788330472 0x238c5db82399102 0x2d640d981b51342))) (q (q (w 0x29745218a23039e 0x1de455c80e10b4a 0x2b0434f86dd157e 0x288c25d8d230f5a) (w 0x2fe225dca4516b2 0x26844e28bb716de 0x1f8455e81b3035a 0x29743bb8a45157e)) (q (w 0x12ee60c84bb06a2 0x289c50d8b171449 0x6a44b945a59452 0x253441a8c9f1a3e) (w 0x17cc619854711ca 0x354a455c0e1162e 0x308c4a685ff0c72 0x225c07085470b2a)))) (q (q (q (w 0x29161e482529487 0x268c4e380d90712 0x2b3c52f81b3035a 0x22ac5a94a439486) (w 0x1f8456f4ac19486 0x2fe44e481ad16a7 0xbac63c887b1666 0x2d645308e95159a)) (q (w 0x165c2e88c1096ff 0x20ac3ce82eb0a8e 0x2cac56045978b2e 0x1e742cb8ad11486) (w 0x1dd45428b7f16b2 0x26622cbc7770976 0x25342e8c1b30bfe 0x1654455889714c6))) (q (q (w 0x165c52f80e10a8e 0x1dd45ac8a8516fe 0x23dc5e445978eee 0x3a7c4cc88ab8e12) (w 0x299c78f81cf0366 0xfcc3748a6514e2 0x366a47bc5bf1712 0x2614441810500e2)) (q (w 0x6b40da8ec9139e 0x1bec57e8af101c2 0x374a37dc2eb16b2 0x26a44e68b4f16de) (w 0x2a4c57781b3035a 0x1f8437d81fb0f36 0xbac0eb856b16b2 0x2c1c13b8b0e8df7))))) (q (q (q (q (w 0x75c47b86fb15ba 0x12ec3ba8b590b2e 0x1ebc58942778eee 0x3a7c4ca87090b2f) (w 0xfcc6538a290366 0x2d6437485bf1712 0x1bee1758a37144a 0x16542d2891b1d45)) (q (w 0x28945ac8a270a8e 0x28dc37d8a1b05d6 0x12ec3ba82771436 0x41c52689b884ef) (w 0x3842a38c3d01f6 0x2d645128a29144e 0x293407d89d28b4b 0x2d0a37dc9cb1aa6))) (q (q (w 0x2eac5968ec90c72 0x41c09f882d1056 0x3843f08aef0df6 0x16946c08b5916a6) (w 0x34b42c685bf150a 0x1ba413b83511826 0x1de43bb84bb0eea 0x2b3c19689d284ef)) (q (w 0xd6c3348adf112e 0x6944e445a58fc2 0x298456689a51802 0x2c5c6008d528df7) (w 0x1f8433448f79b02 0xd6c2d286fb11ee 0x20d44ce82ca8b4b 0x39ec25588f10506)))) (q (q (q (w 0x269c083863901c6 0x3843f08af11aa6 0xd6c17b87a7098e 0x3a844a18d810eee) (w 0xd6c3748b710b1a 0x38e524894316a6 0x2f63af80bd0ead 0x124c3a68be90e59)) (q (w 0xf4c0dc42cb8a62 0xa3414183f50a3a 0x1d7437a84af0e5a 0x38c0b580bd0596) (w 0x1edc1ad8b711286 0x1ddc17b82e11996 0x250c2d28b3f0dd2 0x16345248ea105c2))) (q (q (w 0x2a12071c35b16e2 0x292475080e30eea 0x294c25d827706b6 0x331405b8e1681c7) (w 0x16544a6427781c6 0x36408385ff0a8e 0x26bc4ea8b1f15b2 0x6b400787791466)) (q (w 0x9dc57b89430366 0x1dec07280e3158e 0x2f24038823884ef 0x26bc4c4869f01b2) (w 0xd440d981b50f5a 0x73c53a8775163e 0x1dd458f8a3316b2 0x29243bb8b030b7e)))))))) (q (q (q (q (q (q (w 0x38c563827715d2 0x275211cc77b01ca 0x2c5c58f42779802 0x2ba47508ad9016e) (w 0x250c1ad8af71492 0xcb40d98aa28597 0x2d3c08a8b1e8927 0xcb42b7882d1756)) (q (w 0x331225dc0e505d6 0x33ac4ea862914aa 0x124c57b859b0976 0x29b419683e10f3a) (w 0x38c3bd80e50472 0xcb43cd859c8927 0x7c58544bb85d6 0x2ba43bb8b0303ae))) (q (q (w 0xcb41658a330926 0x1dec072823914da 0x8e61f080e3158e 0x2b64165c77f197d) (w 0x309441344938b5a 0xf1c14f873503fe 0x2b640d68276853f 0x32fc3f38af70efe)) (q (w 0x9de11c8b1d0926 0xc441b1829d03b5 0x8e447341db8626 0xa8e30682a28623) (w 0x21f21b1c78506f9 0x4fc4158b331bee 0x1a7c1b1844d020a 0xc1478ae907ce)))) (q (q (q (w 0x4141658ad90b5a 0x1e440d981ad13aa 0x2b1c13b833701ca 0x2bda13bc239163a) (w 0x9de13b828f8622 0x392165c00f197d 0xb2c53643118696 0x8e413b828f163a)) (q (w 0x202415e872c84ef 0xb843768e9f10be 0x14ec1938219051f 0x3c1a7828e857b) (w 0x2acc3d8428f8a76 0x86e3ee821a8597 0x1e2c62482cb1b56 0x214c34f86d300c2))) (q (q (w 0x18f42c0800d1c4e 0xa3c15e853b0c82 0x13dc07d84ab0b76 0xd8e007800b0366) (w 0x1b921bec4e30e59 0xfc474f875b0da6 0x113471344938a76 0x1bd43ae451d8da6)) (q (w 0x187a2b7c53b019e 0x166e32089fd1b5e 0x1bd441784af0972 0x112432085088b3b) (w 0x33410d8b488a13 0x122c30280450f12 0x329432f80fb0906 0x1424006863d181e))))) (q (q (q (q (w 0x1d6c39184e70516 0x1e2c052856f0b3a 0x6d41f584ab07a2 0xaf40d680071892) (w 0x22d4007800b0366 0x16ec147853b0a3a 0xa342ce875a8437 0x3c25583d107ca)) (q (w 0xd8c76b43e58a76 0xd8e007828d06fa 0x124e0d983e50925 0x124c1b187850595) (w 0x2c0d9800f1892 0x16ec147853b0a3a 0x15bc36f821a8597 0xf341e883e514b6))) (q (q (w 0x147400581b30596 0x1e2210dc53b0b76 0x294284800d0c0a 0x1c00784e3036a) (w 0x2b72165c34b035a 0x9c21b1c7dd0b5a 0x340b2872306e6 0x27f431e81b307de)) (q (w 0x243a582cb1dae 0x86c1f481ad0016 0x16720b2c53b0dbe 0x15bc0b2875b0366) (w 0x14ec2dd851d001e 0x3ec1b18daa82cb 0x114030848b0b0a 0x22d40f5808b1d3e)))) (q (q (q (w 0x107431784e309ca 0x16ec28e878b079e 0x34745a4408b8a76 0x3c3ee851715ba) (w 0x181407d83630f16 0x194c045800d181e 0x6cc147800f057a 0x24643dc408b8b76)) (q (w 0x2c3c0f5cb071936 0x1c240f987dd146e 0x33401c84e9064a 0x3bb435584310b02) (w 0x22d420e85bb06c6 0x16ec28e83cf1dae 0x36464d42cb8a76 0xdce0388cc086c7))) (q (q (w 0x1f7451b89b3131a 0xb2c3d28949106a 0x18f400683cf116a 0xa3c15e808b1dae) (w 0x98428e878b01ca 0x14ec2dd81b3036a 0xfa41a5800f02ca 0x11242cd408b8436)) (q (w 0x22a0b2c4af0972 0x6cc0b2821b07e6 0x310476c408b801e 0xb6c637421b81ca) (w 0xd2e3ee8a848597 0xd2a1f2c00f0116 0x6b432643e9801e 0x12cc1f283ef8c5e)))))) (q (q (q (q (w 0x148a1f2c08b095e 0x15a422f80330da6 0x14ec00686051dda 0x107621085c1000e) (w 0x3a62225c44b08cd 0x27621f5c3eb07e6 0x15b408384938fba 0x3cc0728d350b42)) (q (w 0x1cb41458045019a 0x350434f848b09ce 0x33cc1f5875d0eb6 0x1c29d8503035a) (w 0x112c147800f0f16 0x1162e08421083a 0x252441a8e3d0925 0x1e2c03085a10f4a))) (q (q (w 0x1a7c0d6800f08fe 0xaf40228e27092e 0x14ec00785c10842 0x3ce0708c4c808b) (w 0x22c1f2804507d1 0x2ca022c2770472 0x268a045c709080a 0x3a7a059c9a50006)) (q (w 0x1f7462d43e58dbe 0x334a20ec00f07d7 0x252441a813f12d6 0x112e3c785a10f4a) (w 0x25a408380691329 0x1e1c07280d91aa6 0x1e944a488350896 0x16843c7869f0dda)))) (q (q (q (w 0x30e420f8d068897 0x3d0c06180e51172 0x14ec17086ed0f0e 0x107e0d989b30b82) (w 0x1e1c28b8c3901c9 0x1f745ad89b3083e 0x6cc007864f07c2 0x346a20ec3e9083a)) (q (w 0x98414586f50422 0x1bb47a18f190e5a 0x34c220fc00f05c2 0x26ca245c2171cda) (w 0x15e406c84938fba 0x159c06580fb0b42 0x12f404280e50a46 0x1a6c21884510f0e))) (q (q (w 0x18840d9872d04c6 0x28342458d790bc6 0x12e43c1841f001e 0x14ec2e08605036a) (w 0x32d44118a5a8917 0x122c74f83f107e6 0x18146bc85e3035a 0x2864130872c8917)) (q (w 0x3c506848b0dea 0x112c3c184b90a76 0x193c20e81ad036a 0x9dc23f83e90366) (w 0x41d808a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,123703179010133),(2,1805979735667294212),(6,119860593524869),(7,139103321989303),(9,119860593524871),(11,119860593524883),(12,76472860093845647872565441),(15,277329702366310822334150647849),(20,3984960646211910934569),(23,128450877253388956818538501),(29,9150611998933997396054),(30,116561655931021),(31,990910679572848773),(32,15099961385),(34,557133773322124203129974947912),(39,7261870192367526728186649626689543),(40,75264155630653003640676503),(43,1035927981531652233),(47,896320791733518471),(49,9335034403677772824780),(52,10330573028833634730001),(53,126034243265919892595023877),(63,72846340961465389056073890),(68,1139543211641413805),(69,1044961014946766885),(75,75264044941172009836642377),(76,130302598029444),(78,389300641935207681905832873525591345864708),(79,38365811920806453636391324482660539411576364630033),(84,131402243891334),(85,16980295800),(89,8301998720048258031644),(91,16979255381),(94,72846488539945769561882798),(96,2654550175237601619135848983813537964417168734711540162564),(97,1085494517682479280),(99,1139534415481471191),(103,123709488226505),(104,50778611062481914188603411),(105,1012719580189823891987524681783),(106,15089819494550180372486),(107,557138912068617926376648736870),(111,84628054382817772514230277),(113,1121528811319328840),(114,1474612),(120,8117540287063193264261),(121,113944653095951862484869156),(122,810733704968315012),(123,968380035039019167),(124,138555177050236),(135,8052963399303364421297108674666500),(136,1139514613868953628),(137,6288121451129217603842244748959794),(138,2072663),(139,93694961005834405560000519),(140,212945636025492529259076435972),(144,9187564039927041032361),(145,9150634525732254580777),(150,117659959279767),(152,6235476935654840655957),(153,131953610137654),(154,2393581855287655530707271991894036),(156,2393557084698699248605933741490198),(161,1387141674270367764),(167,389329884951174371177438964367626783047694),(169,968373436358566035),(170,3991994021428548795083833469492981830307168260),(172,9335007374377319473236),(173,66195809909387146512580765),(174,1139516821147476115),(176,7896161282199799799849),(178,9298172441277165543580),(180,1004404982089474194),(183,11400358069474808725516),(187,255042247670936173400583118870),(188,2454463747326441687233791936340006),(199,11363739317949035880468),(203,8302007727800288780421),(209,1121523314164293729),(221,1085495065357164625),(222,7646760605861822754115296570949654),(223,1693419987324829749),(224,1139543210634780829),(225,8892393607403165769904),(229,113945058982852335593922598),(232,9187518980837935972488),(235,9187518998432269648040),(236,10773348923201055662084),(237,3456784305434502404136173582022734745482526742),(244,841825826218405936610255470601),(245,23021193241714514209725655772550431201958077710356),(246,3449191),(247,1026919682362613892),(248,1026919682631049348),(250,2150098843603716459575852614696964),(254,72846340956972236466946222),(256,84628054328774577925292039),(257,262460819745340580137078677510),(258,51513548157273642612160143723340152838),(259,3300651863796167059305211869282711465090924548),(268,15100870713),(269,116560313417749),(270,99135754527527676485861381),(272,108205022599515166275854434),(273,232759326963799319106684362793),(274,136352864346199),(276,299617156656059782320969924625),(278,1013429776953188485),(279,6896643259564739182899320278679634),(280,9298185943824139460677),(282,1573027),(283,31133234447846165530722324),(284,136902150586440),(285,762659319474357768217977749508),(287,549947482372259778042607226537179384807430),(288,119687567270473414545522717),(297,3210012724991399206932),(302,105561438289972),(303,8043748803320638677191),(307,463918595274367017),(310,1022608598670080904361945792567),(312,102266259734690),(315,131954348261448),(317,138553834782844),(318,7383678546518012172228435154403396),(319,1967611635298288352929357595197462),(321,1085495068981567653),(322,105016045478050),(327,596755108982805384875237253253),(330,89464348029153588610981929),(333,13503521126143398363185),(335,70622499146270254552027594074687422511),(337,8302007727800557576340),(338,1013431426018992285),(340,125732343802867218601263118),(341,1085497268139057319),(342,11953868503918762827785),(344,101167352111254),(347,1013428127954034847),(349,116561118470228),(350,623994625882471161159616602169),(351,138546787311701),(352,93089354384380972715114501),(353,37782141979262743769956372),(354,14610298719827592028177),(355,119688268305299409180672066),(357,8892375591354986143917),(358,89464680084048367610789905),(359,31133566376633557492080681),(366,9335137996364538290321),(372,762608847153466280123480440852),(378,13171245515396144726036),(380,1032478869355378394698168442901),(390,59489605733910268203474826212166672452),(391,105564056035449),(392,106115288719412),(394,9187442420738211446838),(395,41376927459826535648593583253484519557),(410,12544200349672429223955),(412,99136381775375726545518600),(421,138552828133497),(433,1032474637598514405937420509213),(434,1135030814108516368),(436,10478164997471759212564),(437,1270082716897075218),(438,1787965338030366724),(439,12684845207),(440,1040455223477985487),(441,84628054252211734053101585),(443,32704756601788517444756623521200286780203114971140),(446,1135037413527888044),(447,1135030264285593721),(453,139102448812116),(454,125732122559045669837373448),(455,869298643609600052),(456,309517654065484471737440968733),(461,1013416030305058846),(462,139101174472756),(464,13872496543862660702264),(466,828761848849604741),(467,9298280519416314241093),(468,12618036867212637823049),(469,7084410015749225414812),(472,1085495618804056136),(473,89620667342869),(474,9334917258952988762176),(475,35666558688430239680733215),(479,58337607600940521033662626),(482,819742003734659205),(487,1085493418036633776),(490,860288145685758111),(491,1121523313090568342),(492,5111783782270090635733466593288245),(494,136900472963112),(495,105015575683230),(498,8892393618949245837488),(499,36574359943365022238031892),(500,8301998720050741567609),(501,1135026966690889849),(502,3247018800380589105181),(503,557138912031755964526402019521),(507,80273342496835),(509,886432171481282662989499785299),(510,1040435979876753543),(511,309521886043736398337828888605),(512,887298196832829572),(513,896305396087570564),(522,11953868503918762827780),(523,26599578147827425648984095),(526,37388878322246232055028523268697555000),(527,4888625283147645036302738828746921),(531,136352864346197),(532,954875284611965060),(533,66498890031626076663390340),(534,1026937276696404100),(535,1026937276964839556),(538,15033720953),(543,756690505009790997),(545,403595656811166602008797437958),(546,93090424349583742872231965),(547,3791270980423222423223758612491226162634702854),(554,8486502191785355886792),(555,1044962121572868231),(556,963883583378350214),(557,1035941177416278150),(558,131957435981998),(559,1035945575865442438),(563,72846304040972138493558980),(564,107598382910852910686052425),(567,9335065932723052347456),(568,89464347903043452860178468),(569,13872496535615249514537),(570,1116978477548609557),(573,257518127491198472073852911624),(575,14362288214),(578,1135044010395533352),(582,1139528366421909590),(584,1139534415481462938),(585,138548935073820),(593,574473093789347045242962256038),(595,218259904036963),(597,869299743725289634),(598,15053020595190753755202),(600,923326993851793540),(602,9187491977934352736390),(603,932334193106534532),(605,3800484172986658922518),(606,986377388634980484),(607,2150190453584401461496005454520324),(608,119860593524899),(611,1044941228771451043),(617,462802131894104388263474821567616265535492),(618,1207024624592855044),(619,2454463750047078300782509177511958),(621,1085498367650930864),(622,4888635186668512775712544396877993),(624,1769950940997263366),(631,886468435123296014099766976591),(633,562164084249969259849537576960596833116204),(634,7932969247590541787283),(635,869295895434592406),(636,126941269766614630185615374),(638,7121267470701042122914),(643,1787969188669833225),(644,71939388270291888180371598),(645,255042247670936173401589596180),(653,250090487439953623464771133460),(654,72846304000439192561197189),(655,12101519022650443767849),(656,12396716470724299653136),(657,72846340934460285912645768),(661,1044962120633180246),(662,36573806527533662142373929),(667,1008928926910234782),(668,1121523315909402808),(670,36574359943365022238015496),(673,3726625148993588863017),(674,17946687563788652742426914298584662036),(678,8855513641600037798089),(680,37782178742144854137217032),(684,761165517469425716),(685,40047699456617305820200589024550240432),(688,732891031327367257607949852680),(697,2072628),(698,465523892287816603532332324429932125413382),(701,586853704731496090487578239174),(703,596757225156464094129975386278),(711,6896281736338437305702642129993734),(713,72846562295392469364818062),(715,37782916742513841181966365),(716,1008923978503233625),(721,102762421346446116274118676),(741,2089338279360887753965761592606728),(743,74961702720203633743077461),(744,68009198616259200864133174),(746,12986944727089064575003),(747,12544213862120780636180),(749,1040450275608436886),(750,124826092304153396034289690),(756,138555109081153),(768,9335047902374241239068),(769,37480832969660160073408558),(772,15369265272),(776,138555176222833),(785,14610298741271156064322),(786,1116998820997038176),(791,1013431976244912329),(792,12618104421207048380447),(795,1906764406487333341657515841339414),(799,9335065931620386021460),(802,11474127045665124155400),(812,20106764194006103753259422347381997588),(813,9335065929424383320257),(817,224307217989731),(819,93091900048575593386975273),(821,9335169517714511872120),(822,841829755743855546414513037332),(830,16912769145),(834,999920078253678749),(838,262472608284849956897687650308),(839,215423631798147198189671055380),(840,70126220802706441380372616),(846,596758434119235757445620359344),(852,9298240003512342618217),(853,8302007727800557142149),(866,981901280825409620),(870,1040457422434017446),(871,132506654990537),(881,131957436039345),(883,131957435982015),(888,136347495702615),(890,131407076245678),(891,126034243319974085320441909),(892,76471679385118693416779926),(895,16913006713),(897,15385404311569913700434),(898,12544348970109601751108),(899,8302030241949530955840),(902,905324691513958536),(903,454910296507981865),(906,277331515939669825596911108140),(907,13429788193594314162220),(916,13023815695588877860869),(917,1035942826683719814),(918,1135037413527748780),(920,8782686964616749568166968447901737),(924,13503521126143398363182),(927,8892375592454497632431),(928,8892371100951109099721),(929,255042247670936173401589751828),(930,1013428127551529110),(932,93091014604860055328292869),(936,16979877940),(937,7932987261437885997188),(940,596758434119235748101247860910),(944,136353669718105),(947,2454443940286366640565195148410902),(949,596757225156464085333815197865),(953,15790962431127678763058),(980,1032473428561955796015093415956),(985,89464348038151441211490311),(986,30225949719762040749342724),(988,13208413748962578186278),(989,56497869158021764166173666021795627028),(991,626470506182420867189851832477),(993,131407076270254),(997,1121527164602982598),(1004,13134568225872583925796),(1016,1013427576855248924),(1017,1116972980930379873),(1021,56497869158019043935492065869169098772),(1023,1751936540138848260),(1024,1535775855203237908),(1025,2109620687755429137334343177633812),(1026,33551491928950896100589612),(1027,1787965337157812228),(1028,70125667467949770584432773),(1029,1823994134176776196),(1030,1842008532686258180),(1031,9924825742699498405954),(1032,59488632185681164399388925892655251463),(1033,15384998937023700566036),(1034,1769972931565568044),(1035,3514653),(1036,3547445),(1037,84931392655893696445202454),(1040,59489565169092874325779411905010057288),(1042,3481873),(1044,968380035106267295),(1047,131407076188334),(1049,3514649),(1050,3547417),(1054,3416349),(1056,139104864895060),(1057,3547421),(1058,3383583),(1060,1040455223679312073),(1061,3514655),(1062,3547423),(1064,10810269458237556883522),(1067,623994626140779625236309573831),(1068,968374535534575763),(1069,1896090763427758100),(1072,16979877972),(1073,3547433),(1074,1396151622304178198),(1075,7181353014),(1076,307041169819187842248950194204),(1077,487335861518847827064340073315661701898278),(1078,63140865368410444705342629295335899156),(1079,1842030525603495980),(1080,7221231096757792477563558591635461),(1081,14942340130748496445506),(1082,1040453574210543817),(1083,130568047225458517709733902),(1084,8855464081656862548032),(1086,1396146674501730335),(1087,3449141),(1090,943342954769967026144683524116),(1091,1085493418036633764),(1093,3449143),(1096,3547447),(1098,3350841),(1099,869294790083797015),(1100,139103254118496),(1101,126033652970117782642851893),(1104,160950945671164982053652693012),(1105,8412616123651780976745),(1106,10330573038180490182673),(1107,1785062519713513841494781069656084),(1109,4807240592208833585154532856594461),(1110,1643850149081956356),(1111,37783396357863056299253789),(1112,25390246441303524251942918),(1114,1035953269896061033),(1115,9150598491986426708088),(1116,591805464962424588981524570308),(1118,1860043276791914527),(1119,117660697174102),(1120,1139516821281816738),(1122,864771401797632125),(1123,15385134061506068627506),(1124,14610298737421724516418),(1125,59489605696771159777096836939048624165),(1126,15938536383717355175986),(1127,80273342496875),(1128,756685010740740136),(1129,1026900988382969956),(1130,309521885785468468857410125844),(1132,900800198816596040),(1134,1387155418501275701),(1135,3449173),(1137,109960826789897),(1139,16644964449),(1141,3449189),(1143,3514711),(1145,954843394345042004),(1146,32702415028987521927355516847590045967915260461060),(1148,93089354384378223936118804),(1149,864771401797632064),(1151,3514721),(1152,1134987379439861884),(1154,131951194325124),(1155,963850593599782998),(1156,819735405523927094),(1158,2535603289261842429467073706270749),(1159,864771401797632121),(1160,3481957),(1163,968375087236694163),(1165,309511609325692409056575504413),(1166,3481959),(1167,139099160354837),(1169,1139528367697477686),(1171,1044945625408127062),(1172,13134545706772720951337),(1175,1035908187637710950),(1176,1008886589873487968),(1177,15237560108916392214578),(1178,10367615162160190521399),(1179,657604719426961424),(1180,32039670540121858879045636),(1181,3247018815224197406740),(1182,227807264501361874859427438612),(1185,1121520015763841193),(1186,136904231780436),(1189,1032473428561865710277509947433),(1192,93091014622876103306788905),(1193,999920078253678751),(1197,3383679),(1198,419245489656327940694835022079388746301444),(1206,1117012568181407864),(1208,3210116313280722427957),(1211,262470492037476332793527459884),(1212,15385071003414905503780),(1219,14905446628856175190060),(1224,8523427204579471057065),(1225,1013428677844238471),(1227,8892371098751414640836),(1231,9187518997882446733481),(1238,123153624596532),(1242,8458391268877382425671391185805332),(1243,1044962121640239311),(1245,9298113844446847803421),(1248,1121515067961434281),(1249,711649014467035166),(1261,8892393620598848618670),(1263,3579051193655133184008),(1264,1013431426489106595),(1265,36573991003988746660413476),(1267,9335137996365679403184),(1269,13872496543862660726837),(1270,881489780646695507367008419908),(1271,8486529217774857560160),(1272,76171219038349435975631020),(1273,1026930677142986857),(1274,12101532540045925842961),(1276,12544240881519320178708),(1277,1134987379439861881),(1278,1013430876867518665),(1280,126035128849273411341033549),(1281,11274756151),(1282,80273342496881),(1284,1080991469421576390),(1285,299617156656059775173943246868),(1286,76171219038349435975893196),(1287,1040449723772100743),(1288,1035953272043544681),(1290,972895730300788883),(1292,72846488539945770031890625),(1296,72846082639502610793832584),(1304,11437445230550092947487),(1308,125357211492452),(1309,6510272597),(1310,3726625148993387438118),(1311,1139542663026540716),(1312,487303957653347352145241982938287964635180),(1314,3210003715043230998548),(1315,6653180060358790731307307306770440),(1317,56498437043203816438514410285732962324),(1318,1121502422369558678),(1319,107598235323386772274356229),(1320,999917878961954975),(1321,2039860),(1322,35666780058377318633480223),(1324,124825059259460919809736759),(1325,1085473625552068770),(1333,8043748802220925706402),(1346,138552828133500),(1350,10330559527381406916630),(1351,874014987433613924766583267357),(1354,11437512784544503603222),(1355,8412616104406569263134),(1357,1080989268317249641),(1359,8412616117600708796470),(1360,138552828133473),(1362,465525886129805328843568571209341848305668),(1363,136905305620592),(1364,103366404595866019775832071),(1365,1013430327178879111),(1367,1121476580557750356),(1369,1135011022027219100),(1371,8892344075504718643407),(1378,119687567279483363183394882),(1387,6896781864114308599323804630949908),(1394,10330613577174206554134),(1395,136347764326487),(1402,262463237744594295481530769412),(1408,36574359943365023043649589),(1412,99135754527527676485861417),(1417,309521886043722871594081992733),(1419,4612122915425703354421),(1421,139104060407869),(1425,3416421),(1426,28413003779752412733161480),(1427,31133418915280304415776799),(1428,616563963442890313427863593161),(1430,3383639),(1431,31133566511758590756855830),(1432,70124818809616195195641992),(1433,3383607),(1434,2547993),(1435,292180447927029763677280714772),(1436,35666558688428590413291542),(1437,3416445),(1438,28317776298905680239081928889019472716925268705284),(1440,8376892688969767052955846305038345),(1442,26599578080273431238451231),(1443,1044962120633344135),(1444,36574359943366671505473556),(1445,4807188598122610153037415387267080),(1446,10330559518033947312136),(1447,11363757330148387864605),(1448,14093843957549575594046),(1450,12147720312),(1451,136903425556564),(1452,11274756149),(1453,1134975282261262366),(1454,108203214782563847118823494),(1455,8006751685094735937600),(1456,391859900583763997),(1457,1117016410699595806),(1458,1116958684728524830),(1459,2531613),(1460,31243054429274242477759453313424009761358732476438),(1461,1116972980930379901),(1462,767558491468895913001538101270),(1463,2548021),(1465,1121528812863496361),(1466,3416405),(1467,11363739315200122454036),(1468,227799103071384261606796066828),(1469,1044962120432017577),(1470,131954281259072),(1472,227806659927749087301724176396),(1473,1121520016703086742),(1474,1121515067961417897),(1475,65894058146376852752597022),(1477,855784546662424726),(1478,3468402264857574285334),(1479,1139543212245614780),(1480,16979525716),(1481,136904230862944),(1482,1040450275608289415),(1483,262470492037476332793191841836),(1484,10330573033781437038609),(1485,93091900251239226087383069),(1486,138555109081185),(1487,109959216431156),(1488,8892199942722308997289),(1489,3088693),(1490,89464311009555305910837284),(1491,9298185943824139755625),(1492,36574359943358425168420884),(1493,3416373),(1494,1116972980930379896),(1495,1139543211641512124),(1496,1139543210634739869),(1497,26598581893041406536237076),(1498,2793781),(1500,1785062519713513823478733091405844),(1501,1013402279430389790),(1502,2109620692289638961272484285153300),(1503,13872496543862660603957),(1504,3514709),(1506,70124818818631641123307656),(1507,11437841578103627227158),(1508,11363757330148387749917),(1509,3383655),(1510,1121527164602753222),(1511,131956428709984),(1512,16107700345),(1513,1139534415615606868),(1514,9335065933273479381197),(1515,136355548954689),(1516,12544182333623511703572),(1517,1819512527466643500),(1518,123158188204128),(1519,819740899793092629),(1520,139101979844796),(1521,76171219038349435975893189),(1522,1040432681274646678),(1523,12618104419557713690643),(1525,9335137996364538290345),(1526,36572293687334791498874900),(1527,85838345315539249942134796),(1528,170158797070203461017491916287379673071620),(1529,3579082729299831734292),(1530,72845197092194933510815880),(1531,107598235323386772274618404),(1532,170427993727007),(1533,3121509),(1534,27808540860944495960834068),(1535,136903559659604),(1536,396363500144205855),(1537,1121528813736100024),(1538,10957636226550998532116),(1539,567633029321879689881552235532509650624565),(1540,3210116313280453992468),(1541,1135043455338201220),(1542,8892235968219517862033),(1543,1013430327178879126),(1545,1121523865061171383),(1546,4650124638327832933150651936424333198844305444),(1547,2793801),(1549,93696104730989123407880230),(1550,10330613570577136689174),(1551,2109620692288900960889202582781972),(1552,13134568226422340083780),(1555,1013416031312379934),(1556,102762273731957281459183645),(1557,107598124629397786098835497),(1558,8412616123095850721344),(1559,136902620250184),(1560,9298194909241751183401),(1562,138551351017593),(1563,1117002668415320073),(1565,3514697),(1567,1391643072659619848),(1568,98966516178965),(1569,292182262422707962826025254932),(1570,1873545827256008712),(1571,389300641935232441916208542080267184160785),(1573,12544200349672429477908),(1574,933434598162037657476048125972),(1575,84628054391834318557487124),(1576,102762421305909871135760404),(1577,1035941177416278183),(1578,8855464086055177527368),(1580,8412616117598292582454),(1582,1387155418165714980),(1583,1783483730447679532),(1584,136354877857879),(1585,981897982156275784),(1586,36574359943366671304204310),(1587,1080989268317118505),(1588,16979525732),(1589,2531609),(1590,1391660667127365640),(1592,6896781862905272022681340308914196),(1593,131956831363174),(1594,108202919607636519910301769),(1595,105565331554361),(1596,11363577186163293044772),(1597,11400641839687277518884),(1598,3481929),(1600,139102583783488),(1602,92368641007625),(1603,1008886589873487997),(1604,1139528367697362984),(1606,1785067471473744751977227037753366),(1607,3481897),(1609,5050914272654343878444839620649158),(1610,138551351017569),(1611,27808540860944493679116296),(1613,1032474637598514405937420509204),(1614,3449113),(1615,100066162040855),(1616,309511609399492896150295822365),(1618,1013430327178879174),(1620,138552692973652),(1621,12618104422856315822099),(1622,1121523315305357481),(1623,89464237222579010938413094),(1624,1035947774888738918),(1625,8523260544995784310824),(1626,869298094726373530),(1627,7084252354570109820981),(1628,1139547059529613432),(1629,8302030245798761267240),(1630,1400667866382123028),(1631,16913399929),(1632,10330573028834440093704),(1633,138551887863880),(1634,136905304703060),(1635,11437512780696078639145),(1636,138550679838774),(1637,574473094121401951567706710185),(1639,36573806468968724037967894),(1640,85837127803408787481796628),(1641,36574359943366671505457160),(1642,26598581893041405596696584),(1643,11274756136),(1644,12544240884268099248157),(1645,12544348968460132958237),(1647,136904633712742),(1648,2150128559605231334346751075393563),(1649,138555109081201),(1650,41210733388109899868707539066578862216),(1651,139104864895076),(1652,257518126937719572724640284689),(1654,250091696476507755075499884552),(1655,105565935476894),(1658,66498890031623881197068435),(1659,1607833449241149448),(1660,103064763441275221303656456),(1661,972895730301067411),(1662,262474118076930293647676858374),(1663,9150553435095270719608),(1664,9298194951023394496617),(1665,123709488152726),(1666,1117016415599001628),(1667,9298194966416557285481),(1668,10367484548974702526484),(1670,131954818129992),(1671,131955623436372),(1672,6896583826352857004366684597256212),(1674,1135006070466060309),(1675,109413756493959),(1676,2190757759251544668348219971371016),(1679,10330573028833634713617),(1681,1121528813870317752),(1682,127558852329543),(1683,72846340952479632224264361),(1684,1085495069048692902),(1685,1013431976379195542),(1686,1121528813467541688),(1687,846777897163235461),(1691,138552693170260),(1692,138553901129830),(1693,138550679904310),(1694,127558852092039),(1695,9298239987019668201577),(1696,8892402626148500578480),(1697,1040432681274491015),(1698,2454463747326441736773387367555110),(1699,136352327770232),(1701,8892402627797768069296),(1702,69823436013043914066395305),(1704,108203214782563847118823462),(1705,106109314777116),(1706,125359358943332),(1707,27808540860936799379423240),(1708,1026940575633997924),(1709,1032468592268291441402105470996),(1710,5132046386948180423032405717491874),(1711,1787965339640979460),(1712,13208332683068297371689),(1713,1026926824623685648),(1714,74961333785352945877303326),(1715,8855419053362740609158),(1716,1117018059497611305),(1717,1080987618579972126),(1718,10330573044777560039443),(1719,227807566732767238920819957780),(1720,7379562412979373547584),(1721,9150589481488032718968),(1722,7261716721353962852075719434764389),(1723,981897982156210240),(1724,8892344075504718618825),(1725,7121271975400181088406),(1726,869299193969549462),(1727,983009019246974761540983791647),(1728,123159530414164),(1730,93696104730989123407855647),(1731,3137817),(1732,103366958002694580072947734),(1733,138552827191382),(1734,12544182333624451366965),(1735,864776896066879509),(1736,138553900974177),(1737,1135033563357323369),(1738,138553498476640),(1739,9150598488138068787264),(1740,9298127387684947132540),(1742,1139537162984693865),(1743,67705675501940474445750325),(1744,14905446626656480772125),(1745,10330573044777560121349),(1746,419245490366227133312151443086209666039812),(1747,56494340006368608151984496294695583748),(1748,981897982156013608),(1750,13134568226422474448964),(1751,1013431976379195590),(1753,14610379814311725465649),(1754,1071984270166909129),(1755,999917878961578119),(1756,72846340826363998915141768),(1757,99135754527527676485877801),(1758,108312969494662),(1759,10330573038180490354708),(1760,11363464597822077575188),(1761,92367298945064),(1762,74961259836229473207877752),(1763,1040449725718405270),(1764,1139540463197888669),(1766,257518126605642150600849391624),(1768,138553499222100),(1770,1013415473569841180),(1771,819754093932625941),(1772,2271899778577775274351287710793772),(1774,1085495069048758447),(1775,7121289990349184696495),(1776,74961592143371465166717048),(1778,972895730502393991),(1779,886400735277397600362400391175),(1780,6004063715209713628989395980025864),(1781,954875284611965065),(1782,16644571233),(1784,7708197100478522779962659396091940),(1786,1482849),(1788,1040453574143418569),(1789,125732639139953822296227878),(1790,3246879188791133986824),(1791,70126220906306276918108296),(1792,72846304000439192561197192),(1794,1134993975838253151),(1795,2941239),(1796,1400650271914360840),(1800,8032705744873831698114162874482754),(1801,138553766740065),(1804,16913399905),(1806,108202698242201285109932073),(1809,574473094970082794893887996036),(1810,8560329690579020873862),(1811,8560262142083443769477),(1812,574473094970082798742581878982),(1813,65289669010057028514799751),(1814,7969916788280344584325),(1818,1076480171736342663),(1819,107599010100150317097787465),(1820,136352864411737),(1821,13872496536165005320245),(1824,3456759802610970293229149224924313600726810628),(1826,1121528812863422633),(1828,12544240884268300673029),(1829,554655474063356802105730326581),(1830,136905305161768),(1831,93091014622876103441031209),(1832,35666706275905724880248852),(1833,138549740380200),(1834,102762421323925919114010644),(1835,136350716665896),(1836,105564391579688),(1837,71282244860768930182929207437413236756),(1838,138549739921448),(1839,114852565098902885036040252),(1841,1121520016703283359),(1843,8892375604549595537584),(1844,11275083816),(1845,93091014604860055328366597),(1846,131404995559591),(1847,1121527164670107745),(1848,136904231419944),(1849,2150158270771006118234128973406212),(1850,8486475169636828758150),(1851,252559716987521837668862312452),(1852,6752265023136403062824),(1854,8486529194685113376822),(1856,232759326963686729115865628692),(1857,307042983687519092713074475045),(1858,1071983720276877513),(1859,9187523506980571906232),(1864,99136086640982995342229521),(1866,8412679160296561352741),(1867,1035925232349929606),(1870,84628054391824971768954887),(1871,8892393620598513279152),(1873,1013416030305058844),(1875,11363464596172743024660),(1876,844307751627136604152753627156),(1877,122060287959175),(1878,1121523315305422983),(1881,105565196853305),(1882,1008926177124515936),(1883,3579051193655133184022),(1885,10330573038180490199057),(1890,10330573028834440093718),(1891,72846488530926476014780590),(1892,93091014604860055328464916),(1893,8560118009301034123397),(1894,1531277205324726301),(1897,954873083440341032),(1898,136353669652553),(1899,8892344075504718635209),(1901,116558701961237),(1902,12618104422856248696854),(1903,1117016415599001630),(1904,864795044384989340),(1906,1013426477343604766),(1907,1044962121572753543),(1908,93090424349583742737989661),(1909,8560302656885554716729),(1910,66498890031625530464845957),(1912,93090424327065744601137181),(1913,1396163717401862197),(1914,1540279456911474719),(1915,70126220901794978964242566),(1916,131955623403604),(1917,1139540462862344349),(1920,1008905279020638229),(1921,9335137996365947764900),(1922,1013426477343604752),(1923,299617156656059772975054053396),(1924,13134550211474074664996),(1927,2474746155116483258299711521964052),(1931,1080962874132307989),(1933,128452205653178585480462344),(1935,123157517148214),(1936,2454463747326441660207795185958920),(1937,126035018231857714196570165),(1938,1013431976714764369),(1940,596747854320938922644857962632),(1942,84628054391824972574351389),(1945,869294790083526686),(1946,9187455929888497270838),(1951,1026944423051427870),(1952,99139628415845147576139784),(1953,8892402623947866505385),(1954,76471679389622843269824674),(1957,11400484185107513638920),(1960,6789226072425796722838),(1963,1013431426018943123),(1964,1117016413183123576),(1965,8265145769249046364316),(1966,124825944802264998271033414),(1969,138554572865608),(1970,138554573062240),(1974,26598581893041405596712980),(1975,1396163717603188789),(1979,8892393620597171101872),(1980,26599578147827425649008671),(1981,16107700349),(1982,109964048703560),(1986,15033958525),(1987,126456051982423),(1989,76171514087157828387414088),(1991,9335169525954070257737),(1994,7121271975400181121186),(1995,8412724196295184293984),(1997,92367097372725),(2000,1139542660542832745),(2003,139099496022056),(2008,104465886920727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2687892 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa43c3834101c9 0x2acc37a441d883a 0x264469384ab07ea 0x6cc007844b8f0a) (w 0x131c06782e11e86 0x107c19382190dda 0x107a245c219019e 0x3d0c067844b019e)) (q (w 0xd3c17084c70366 0x100c24a441f801e 0x112e093811f0ea6 0x4c00b84010929) (w 0x33c2258c0f14d6 0x6d404244e58b76 0x139e00885bb093a 0x145e358878d07cd))) (q (q (w 0x6cc07d83b3124e 0x139c22484c1181e 0x107c27289dd13ee 0x122c2dd856b0a76) (w 0x3ec60784c08767 0x24dc67280690892 0x252441a81b5010a 0x27dc50385ad08e6)) (q (w 0x16ec00a801113ba 0x303c5354069885e 0x107e2dd811f19f6 0x49c55587450025) (w 0x107c4fd44e58b76 0x3b5a272c4e5001e 0x13044f084e78c7a 0x1b4c0344567819e)))) (q (q (q (w 0xecc36f848b0dda 0x8e420e84e50ace 0x14aa034c04504ee 0x3c33e43b38da6) (w 0x122e2dd8de4883b 0x296c272c7231d8d 0x12bc1e684ab07a2 0x22d40f58a368a57)) (q (w 0x15a406687dd0d06 0x120c38484e30f12 0x39b41e784db0eb6 0x10c400782191d2e) (w 0x39419281f319f6 0x14ec2dd852b1afa 0x1a0c24584b1023e 0x14ac190834f083a))) (q (q (w 0x1a0c24584b1023e 0x13da0f5c41d0a76 0xd3c37682cb0896 0x34e2241c5bb0a76) (w 0x122e2dd85db001e 0x122c093811f0961 0xa8a0f5c41d03d6 0xfbc1f442a38b82)) (q (w 0x1a425784b303d6 0x11613b8239008a 0x1a6022800f1985 0x7ae03487e71579) (w 0x2a121f4c34f1741 0x17e44d143ef8f0e 0x1f9c6ca441d8be6 0x1e04271c0690917))))) (q (q (q (q (w 0x31344f5456d81ca 0x15be17b8f010b5a 0x15e65778acf039e 0x166e7cd8a291f2e) (w 0x166a246c1150919 0x1df4034859b8fce 0x1dfc3c5856d0bce 0x9dc25587210f9e)) (q (w 0x844243869a8b3b 0x1bb46ae80bd0d22 0x296c390859d069e 0xf3413b81eb0956) (w 0xf4421a88c107a2 0x179c4da40bd80d2 0x3c041d0856f1282 0x2bbc0e7877f159e))) (q (q (w 0x1f9c7cd82f71452 0xfa43be878b116a 0x9dc034856d017a 0x121e08a8ade87a3) (w 0x11343e7874f0d29 0x6640dc812b02f6 0xc8465a80c907fa 0x1b4c1fa82e514b6)) (q (w 0x2b34070865887fb 0xec5708e950b32 0x192a01dcf9b144e 0xc642c585e30336) (w 0x1b3c01d844d0d36 0xfa43e7877f0e12 0xff408a86d30efa 0x1dfc3c5859a8077)))) (q (q (q (w 0xec2f383e90efa 0x49423f403b996a 0x3d6c0dc85e10342 0x340f7419b8c3a) (w 0x66c0c0860b0522 0x1dfc29f8b47014e 0x1c8416587cf0ebe 0xec52d82710186)) (q (w 0xfa43be82f7022a 0x1a411c83d10da6 0x9dc0f580bd0ada 0x29e3698ddc8077) (w 0x1f9c7cd85791451 0x15b403485e70efe 0xec05388b50f16 0x7ac3be80bd07d2))) (q (q (w 0x1dfc567419b84ee 0x73c4f185ad0343 0x1f9c5148aef15e2 0x15b41f48f9b00d2) (w 0x1df405e803b014e 0x66c3e7870903d6 0x1ecc458403b84ee 0x36433b89ab099e)) (q (w 0xc143b782ef01c2 0x218c0e789511296 0x250459189491032 0x20444388da4814f) (w 0x28b44ca866101b2 0x2f2c0538a2f143e 0x24fc41a88191646 0x16c43d289491282)))))) (q (q (q (q (q (w 0xe840d040bd9f36 0x355405e8a29014e 0xe8c1ba878b116a 0x29e7cd88c10526) (w 0x85434c844d0919 0x230405386d30e7a 0x9dc01d81eb00d2 0x86c7b640a78ada)) (q (w 0x1df405340bd85ee 0x46c25e8062814f 0xf3c0dc877f1052 0x332c6068ecb00f6) (w 0x1be41048bc50e7e 0xb54053834f0dda 0xec1d188c10726 0x15b417b81eb00d2))) (q (q (w 0xee034843504ee 0x158a031c7e314ad 0xc642c440a7982e 0x7ae07c8afa8337) (w 0x2b7a0f7c5030969 0x1f8c53e4215816e 0x29ec5b0899a85ab 0xe4e3f18a79137e)) (q (w 0xc7c5bd86e70d2d 0xf3e10883530db2 0x29c204bc0971571 0xf3c5318a6d0fea) (w 0x6cc4cc43d18eea 0x1adc09843e987fe 0x16f479a8a5f14c2 0x16341e8864f0b86)))) (q (q (q (w 0x29b43bb8a6514d2 0x157a098ccad079e 0x29746eb8c590b56 0x1dd43fb848487fb) (w 0x30841fe4435843e 0xf421feca6518b2 0x29b40988a57086a 0x1dd45384131879e)) (q (w 0x29b43ba8cc8879f 0x10d61a8853887a3 0x1f2229cc4191b51 0x1dd407c456f98f6) (w 0x26922ccc7df0af3 0x2aea2cdc9a3016e 0x2b84566859d8e1e 0x1c3c53b45a59912))) (q (q (w 0x2b1a2f0ca7f14f2 0x28cc58180e50e1e 0x8bc0d889888bc7 0x220c4198bc11732) (w 0x151c78b8595060a 0xe0c56c8b03039e 0x3e40728435150e 0x1134649422f8eea)) (q (w 0x1b5c2e3822f15d2 0x28cc10c8ad90bc6 0x73c5d58c14845f 0x1dec3bc822e886b) (w 0xf4409887770b32 0x26a21e8caa7045f 0x2c1a2f1c9a10e1e 0x1fac1e8461f8e1e))))) (q (q (q (q (w 0x192e3f089d88c53 0x392329cc6d1d91 0x3644d946599bea 0x2f242ff856e8cd3) (w 0x6bc4d3456f8712 0x217416689810ade 0x3c045ac8c9b110a 0x1ae43fb870b14fa)) (q (w 0x2bbc3bd80e5039e 0x1dd457d456f9452 0x2b3a2b7c56f0cfb 0xf442b786918ef2) (w 0x4c411786290eee 0x8be3878ace8263 0xf463a380e30ef2 0x19f22b7c7e303d5))) (q (q (w 0xf44314ca7d0fc6 0xf463bb8aef0262 0x1daa2b7c7750add 0x15bc53e8d2305c2) (w 0x1b441e88a2906a6 0xf465298a630262 0x12d425785291419 0x1b443bb8695096b)) (q (w 0x2b3235bc1311a46 0x6b42f04097812e 0x1b9669680e50fc6 0x4aa373c7e30bc1) (w 0x1ddc69185bd0dca 0x1dec00380090ef2 0x167457046e58262 0x7be0f784b48b3b)))) (q (q (q (w 0x3943bc87770dcd 0x1b941a884b58ef6 0x14740d3812a8df3 0x1c004853b0b8e) (w 0xc5237cc1310df2 0x31043f1899b0586 0x147415d82c386a2 0x1be425a853b0b8e)) (q (w 0x1de43bd86e506a2 0x12d602080fb0262 0x1d1c1ae870f01c5 0x1eb4372c0e5043e) (w 0x297c3bd8e2503de 0x1de43bb84b514ca 0x87c00381310da2 0x396225ac5790f6e))) (q (q (w 0x1dd407c835106a6 0x20044fc46f9896a 0x28ac5118a2701c2 0x16f44cf80970432) (w 0x1be46918d2d0b1a 0x1de43bb877b01ca 0x1be609884b501f6 0x4bc2de8b7300c5)) (q (w 0x1dd407c86f91436 0x1c0048131096a 0x7be02e81ee825f 0xd6c1ab86e51435) (w 0x3e2372c063096b 0x4b40d686f980c6 0x4b61e887791246 0x1dd43d686e501f1))))))) (q (q (q (q (q (q (w 0x1de452f812d0b7a 0x29941e881310da2 0x3d5c1c9412d8eee 0xa9416146e58236) (w 0x197c372840311e6 0xd44193877b01f6 0xa9602e84590a76 0xe4a095c19f0255)) (q (w 0x10bc24f80850362 0x4ac08d864d0966 0xc9c22c853b054a 0x4ae02e835306a2) (w 0x2344479870f11b1 0x4ac08f844d11a6 0x1a5c07c805d0e76 0x1ddc3ba87ab0d36))) (q (q (w 0x1dec072812f0ef2 0xc641a981310da2 0x67e3738e588257 0xa9607281150b49) (w 0x2732161c5e11439 0x3842a38a3d1276 0x26e45b089948633 0xb0c07181b30632)) (q (w 0x34b404b87470fc6 0x28f446943198432 0xc6408d8e7911b2 0x16f469680970b1a) (w 0x46c2ce8a268237 0x25c34d81f3042e 0x3e40f785bd00a2 0x4ac3ba8d231a5a)))) (q (q (q (w 0x4bc096877b01ca 0x4c436887790eee 0x29340cf405187a2 0x7cc2c680f90632) (w 0xf5c2ce87750afe 0x14469185bd012e 0x1dec0728d2d0ef2 0x1ddc09886d107a2)) (q (w 0x26e452682c28237 0x256c3ed86390fc6 0x1e5407089f911b6 0x46c5138a2b1446) (w 0x1adc1d787af0e5e 0x25c1eb8d430642 0x348c69680f90b7a 0x1de402887770eea))) (q (q (w 0x4c41e8877b01ca 0x4ae3f180f88237 0x1de43bb82a50586 0xd441e8877b01ca) (w 0x2b12096c11b06a6 0x15c45f388070bd6 0x2f042188e9d0aba 0x220c2338b2d1066)) (q (w 0xc14202841310f6 0x3843d788d5114e 0x73c3ca85950a8e 0x37543108a54825f) (w 0xe244cd87070cbe 0x29cc5418795025e 0x1f8c53c8315143a 0x14ec594832701ca))))) (q (q (q (q (w 0x1dd407c87770ef2 0x1ddc51c81310b8e 0x1dec096877501f2 0x46c1a9835107a2) (w 0x3e42ed819e825b 0x1ddc09685bd0eea 0x1dec072877900a2 0x46c1a9835107a2)) (q (w 0x46e3ba812a80a3 0x11843ba82390df1 0xf4409880510e8e 0x1dd43f18484825b) (w 0x295c52e80e50e1e 0x29943bc8a5f096a 0x1ddc09683d10262 0x1c241f4412f80a2))) (q (q (w 0x18c170865d0ebe 0x3e453087af0a8e 0x4bc3ba8d230242 0x2994072870f1436) (w 0x4b452e85ab0eee 0x1b443bc805114be 0x1463bd83d10262 0x4b61e780638fc2)) (q (w 0x1c340e8831703e1 0x174226848905b2 0x1a6c3b5857f17ca 0x1ddc1a982110f5a) (w 0x4c4368812d0ef6 0x1de40318a84825f 0x68c0cd419f8eea 0x1eb434d812d00a2)))) (q (q (q (w 0x4c436885bf089a 0x1c3c5654051833e 0x2c1c51b8add00a2 0x1ddc3bc877500c6) (w 0x146097877b01ca 0x13ca031c44b0bb5 0x20ac0e485fb0bd6 0x4546868f127a)) (q (w 0x2dc15f85470616 0x4b6070810d0b2a 0x1cb2097c5bd1959 0x167c6274131851a) (w 0x1c2c1c48df08337 0x12e0258574833f 0x126c34c8e350939 0x7463ba8aa08347))) (q (q (w 0x117437186930945 0xb1c2c741ef9412 0x3c8c33184a701aa 0x356185800116ea) (w 0xd7210ac215159d 0xc2c3d6828d8ef6 0x29e2152c6d100a2 0x1dd454542c38ef2)) (q (w 0xc563c380e4858f 0xc2c000838717e1 0x1dd43bc8a84862f 0xe4e3fa82388633) (w 0xf3e028830b03ad 0x389a1e8c533093d 0x363c2ae422d845a 0x126a1ebc5e70e0e)))))) (q (q (q (q (q (w 0x68a1f4c4511a7a 0x2df202dc05500b6 0x4c6b341a38256 0x112e3ef81ea8807) (w 0x584570445d95ee 0x100e00b840282c3 0x119e2d385af1571 0x122653c80b714f5)) (q (w 0x128e53e85bd14f5 0x129e54285bf1595 0x12d62e285b91575 0x12d455c85bf1599) (w 0x129c2e28aca896b 0x13ce2a18a28894f 0x2ee2299c61b0f7d 0x150c51945719006))) (q (q (w 0x20cc0a045439606 0x1dc329457f911e 0x16967a58ec88b3b 0x2a3230dc32d166d) (w 0x7d46af8313166a 0xbac185800118be 0x13cc55e41f5865a 0x3ab471244f395de)) (q (w 0x1b5c028830b195a 0x1c21783e88ca7 0x1a6c12187ac87d3 0x1ddc3bc83e91c4a) (w 0x197636b80510616 0x1dd454281d105a9 0x160c323812885ab 0x2400682d50bb6)))) (q (q (q (w 0x13fc329865d1c46 0x1441858bcd1c52 0x1b5c3bb877907d2 0xa740248cfc85ab) (w 0x206454a81411d92 0xdec4788891106a 0x25c42bb8c8d070e 0x43407085470b2a)) (q (w 0x2bcc5778acf0f3a 0xfa619682eb15be 0x11343ba8a8503a2 0x14452987770862) (w 0xe4c53d44ff8d06 0x13fc16a43938ff2 0xe4c56f42d58ef2 0x2a2c3f781ea8727))) (q (q (w 0xf3c54245db8eea 0x39ba1e7c7790eea 0x1d1c1e7835b03de 0xbdc0f585db0472) (w 0x1b5c230877514a6 0x7be16a84af0eee 0x7ba16ac08307a1 0x13fc32941ef9f0a)) (q (w 0x9b20f7c1ef0ef2 0x237443d8b330226 0x165419682eb12e2 0x22445968b688227) (w 0x157462188e511b6 0x1e7408681130f8a 0x29ec07085470b2a 0xcb4175811b14f2))))) (q (q (q (q (w 0x7bc07c86d700a2 0x44e3bc8a530eea 0x26dc12181211411 0x1de471181d70d36) (w 0x11343bb8849045a 0x1b5c028830b0226 0x14bc201411383de 0x11842cc823883af)) (q (w 0x15d2089c1ef0226 0x2bcc5dc855d099a 0x2c5c2a381170bae 0x38419682eb0446) (w 0x2f0443d8b2d1666 0x1a0c1c98c5d1106 0x16fc2e3858d00a2 0x11843ba8113094e))) (q (q (w 0xab20f7ca53039e 0x89c33c86770e22 0x24443ff83131152 0x2204032806d1666) (w 0x476485a510f6 0x73c19682eb0616 0x90e2fb8e5e8447 0x1c2c4c3823916bd)) (q (w 0x90c20a867b0e26 0x202c3ff83171152 0x256477981170626 0x220440c8b331222) (w 0xc2c000879f10f6 0x2b3c0e7832d05d6 0x1da42e28ad50b8e 0x1db42a7822301ba)))) (q (q (q (w 0x7bc25a879d021a 0x44c2c68775094e 0x45e529805108c2 0x222438586b912f1) (w 0xc5c5af83130472 0x37408b82fd0706 0x1e7c3b6854f0446 0x129c2c6832d05d6)) (q (w 0x2b5452981cf0eea 0x12d4086879d0b8a 0x144230811303de 0xcb4175827e822f) (w 0x17145678a530b1a 0x7bc25a810d0b8e 0x45c02884610226 0x21ec5968aa48447))) (q (q (w 0x7e43ce83171c9e 0x37403685a483f3 0x1b406881f880db 0x2b5408681170446) (w 0x1a0c10f81ef096a 0x1634028832d05d6 0x1dd408984a70b8a 0x15da036ca5308c2)) (q (w 0x44c2c686d71a4a 0x144086879d03e6 0x74c1bd8cfc81a3 0x215427083010286) (w 0x20647798205053a 0x1a0c06888f11122 0xcb4175830b0002 0x11843ba8113094e)))))))) (q (q (q (q (q (q (q (w 0x4343ce806d14a6 0x1f841f4406d80a2 0x16fc2e285c70d06 0x11843ba8113094e) (w 0x45e028866514a6 0x344036870311d1 0xc2c3ce811700a6 0x1b652982f700a2)) (q (w 0x129c2df85c70725 0x34623087750226 0x1c0c0a085fb0095 0xc2c070855d0bae) (w 0x4343ce832d05ee 0x189c567404b96ea 0x223c41988ef0096 0x1b418986371112))) (q (q (w 0x3443ce810d022e 0x294c19682eb0d06 0x17142e3858d00a2 0x11843ba8113094e) (w 0x3442a38d808097 0x129c2e285c70096 0x12e23087750226 0x17142e381d1159d)) (q (w 0x2e4a036c1130b7e 0x171c028806d162e 0x11843ba8113094e 0x12e068804b14a6) (w 0x1354039823914ed 0xdac3e487f50ff2 0x143ff8839103a 0x41407f8109003a)))) (q (q (q (w 0x51409f8bef02e6 0x2064419881712b2 0x2d3c1c485f91106 0xcb4175830b0002) (w 0x294c06c804b00a2 0x101c6af8e1080db 0x4fc2b1806f08da 0x20cc5e088ff028a)) (q (w 0x294c196830b0002 0x2c640258acb00a2 0xd6c59840d18eea 0x1cc51b898d0db2) (w 0x12c565806100ee 0xe9c4ef41138eea 0x317454581c70226 0x17d406888831dd2))) (q (q (w 0xbac233806d15ba 0x12c3ba8051065a 0x7aa036ca5301b2 0xbac3ba806d0aa2) (w 0x3460288a53065a 0xd9c0388e771835 0x20dc0a884d504b6 0x357c0b98175103e)) (q (w 0xc2c00081050212 0x21ec599838901b2 0xbac5a78883102e 0x8c589813f065a) (w 0x1d8c3b485490a96 0x1a0c2ff891b0ac6 0x220c5e0883301b2 0x294c19682eb169e))))) (q (q (q (q (w 0x4bc15d411380a2 0x2b3455c8077144a 0x12c0688113159e 0x3463ba806d03d6) (w 0x3b4c097886514f1 0x2b3c5668ab900ee 0x4dc025805114a6 0x4bc4328a768227)) (q (w 0x2d3c43d8b330096 0x144529832d05d6 0x1fdc1528ac6822f 0x67a0e8c04b07c2) (w 0x1d1c55f8c67039e 0x74453b82390eee 0x2aec55e81171446 0x4dc08985ff0b56))) (q (q (w 0x244443d8b330096 0x2d3c40c89591102 0xbac3ba806d03d6 0x16340288a53065a) (w 0x20cc5a6411381a2 0xcb41758b4f1106 0x271208bc05114a6 0x45c07d81051706)) (q (w 0x12c2d58abb157a 0x1443ba806d03d6 0x271a068c11301a2 0x14407d81051706) (w 0x3445678acd0276 0x2d3c44188330226 0xcb4175806d03d6 0x294c06c877500a2)))) (q (q (q (w 0x1dd464a406d8ef2 0x30040d289d881a3 0x2b2c2d7805101a2 0x294c3ba8add0096) (w 0x1f843ba89b30ef2 0x6c44bd40d180da 0x73c64d885d059a 0x288c6338c55157e)) (q (w 0x16f465687470eee 0xcb455e89a10472 0x7ac025805114a6 0x178c4ca41138eea) (w 0x14419684f30366 0x269a08bca530096 0x14408b812f1c96 0x294c07081130b56))) (q (q (w 0x45e34881138eee 0x268a097c7df135d 0x44c08b81b30ef2 0x16ac6008dd48227) (w 0x1443f18a7714f2 0x1dd40f5804b14a6 0x44c31487790226 0x1fc2068c06d01a2)) (q (w 0x2bb2036c0d100da 0x1b453d87750fc6 0x1dd46c5406d81a2 0x1b6068806d15be) (w 0xcb409f8c6b0285 0x3647a58b4e81a3 0x45e64d885c8227 0x12c36c835b1d0d)))))) (q (q (q (q (q (w 0x184209bc06d0ad6 0xc620a1c7750fbe 0x1f840cfc06d0ad6 0x5040f4857683a3) (w 0x1dcc41a88e91782 0x3842a388cd118e 0xbac380877915aa 0x144086879d065a)) (q (w 0x7a6036859f14a6 0x144086832d027d 0x7be036859f14a6 0xbdc0f781a70435) (w 0x29e20f7c77914a6 0x3520fcc9a3034a 0x314476e8aa90c6a 0x3dbc0fc80e10a8e))) (q (q (w 0x2dd45998b2d169e 0x7bc416882b1756 0xcb417586830ef2 0x144086879d14a6) (w 0x67c3d781e90b3e 0x3dbc53e40d580da 0x396c514888f026e 0xc2c00080e1025a)) (q (w 0x1b4086879d065a 0x1ebc0f48a5300a2 0x74406a8691033e 0x4b62a18cc481ab) (w 0x3540e8c2391ef9 0x3560cf81430096 0x271455c8595082d 0x223c7b789be83df)))) (q (q (q (w 0x40708e5b082e 0x1e7419682eb0616 0x7e615d859f021a 0x259c3ed872f0d29) (w 0x18e45a288910862 0x1e744e38bf90792 0x12c0f787af0b3e 0x3543bc82eb065a)) (q (w 0x144529806d033e 0x105c48d8d52840b 0x7a40fc82050a8e 0x193c3bc81ef0b3e) (w 0x1b4025832d05d6 0x67c3d78a5300a2 0x158457741e981aa 0x1cbc49587cb0536))) (q (q (w 0x1dc0cd87db09c2 0x28a4647883312ce 0x2244218843b0866 0x2d1409b888d111e) (w 0x3e145fc83c90c72 0x1a0c2cf87e11396 0x294c196830b0002 0x50c028806d0f3a)) (q (w 0x7a406a819f0f5e 0x67c0a1804b03a2 0x1b2c0968ac680db 0xcb403686d10db2) (w 0x50c028804b14a6 0x4341c180d08097 0x165405b82bf01c2 0x34344a181a280a3))))) (q (q (q (q (w 0x3502036c77501f2 0x14147148a21048e 0x35629d84af0a02 0xabc130872d1d3d) (w 0x14ec7148a0d105e 0x3843228bf8825b 0x46c52b8a791baa 0x18432181b702d6)) (q (w 0x137c79488b905aa 0x9a41358e9f03e2 0x20bc15782b304c2 0x2e1407283271382) (w 0x1ddc09688091a5a 0x12c3a382390eea 0x1b429d85c70dd6 0x2f8c12385228237))) (q (q (w 0x156a09bc53b0eba 0x4dc37a82af0236 0x1bac02580d50eee 0x1dd429d8d2d0b8e) (w 0xf6206ac77900da 0x14455d87750fc6 0xd4c1ac8a5d01ca 0x1d1c11c8a771c8a)) (q (w 0x3543bc8ab900da 0x2aec05b812a8237 0x1de455c811b0b7a 0x1d1c11c80d514ee) (w 0x1d1c0e8406d80da 0x16f455d80b701f2 0x2dc7b185c31572 0x16f42e18abb1572)))) (q (q (q (w 0x2dc08dcf8b01ab 0x14453b412b9572 0xd641ad8a5d01ca 0x14655c812b06a6) (w 0x215a095c599158d 0x160c22a84af0a52 0x2aec09586eb0eea 0x354036804b00a2)) (q (w 0x1dd47b140518cca 0x1460288c2e81ab 0x7aa095c35b1ef9 0x144327812b0efe) (w 0x1443ba811a80a3 0x4b426e865e80a3 0x1bbc0258e450a76 0x4742c3411b8b8e))) (q (q (w 0x1dd47bd80f8823b 0x1ddc08d412b9286 0x14403687750256 0x12c66f40518ef2) (w 0x46e323895280db 0x28da095ca3f0f9d 0x179c38487c70f9e 0x1bdc2b1846906ea)) (q (w 0x1a9466b8b751646 0x2fe45dd413781c2 0x28ac20581371112 0x1dfc5128ed30eee) (w 0x38c230804b145a 0x286c1f08e710e8e 0x4de1ab80e506a2 0x22245d58b4f1d45))))))) (q (q (q (q (q (q (w 0x4dc51b839b17f2 0xd5c50d80e505d6 0x4de7388cd706a2 0x3b4c6ab85ff07b9) (w 0x6d44ca843f190a 0x38c2308cd70366 0x1de45128e710e8e 0x38c6018a2b0816)) (q (w 0x1de451281370e8e 0x335c5b08ea281c7 0x16f45138779144a 0x39c45dd8e7101c6) (w 0x307a071ce4d07c2 0x33d209bc41303aa 0x5020b5c6190b6e 0x3c1a0cdc06f01ba))) (q (q (w 0x414114419f8f22 0x1f746e141a38f22 0x7460718a35144e 0x22d431e8539132d) (w 0x7a665d87831af2 0x16b46008573146d 0xf240f48a25115e 0x286c0e881ad1372)) (q (w 0x28d43a38461008a 0x7a60d9899501c6 0x1e2c66b843f07cd 0x394a0f7c0e3146a) (w 0x7a40f78a250efe 0x11840228a1b020a 0x26e40718a350e8e 0x394a022c1b3035a)))) (q (q (q (w 0x28d40f78a250c1e 0x1d1407d89fd01c6 0x7a60e880450366 0x389c24e8db70109) (w 0x190422481e90d3e 0x7442dd8045036a 0x212411640458a76 0x1db43368c7883a3)) (q (w 0x2dd44a488190ede 0x1fea0f4c0e11282 0x190455b41ef81c2 0x28743ba8e5c83f3) (w 0x14d45ea40e381c6 0x86e0718e56840b 0x3aec49a86bb1f4d 0x2eec2d9896f020a))) (q (q (w 0x11450d8a23036a 0x1f9451b8a33001e 0x335c10d8a1d0fba 0x12b2022c0e3146a) (w 0x2c8c4f640d381a6 0x1147348a2881c7 0x7760ee80e4808b 0x39210dc3a501c9)) (q (w 0xc2407242238732 0x3be07780e48453 0x392075c0eb01c9 0xd54072422d8f0a) (w 0x78e0f180e48487 0xeb2123c34d01c9 0xe54072426d85ee 0x7960f280e484ff))))) (q (q (q (q (w 0xd7214dc2f706bd 0xbdc0f842a585ee 0xab618380e483e3 0x31da15dcb5501c9) (w 0x34bc07242cd85ee 0xbf66b280e485ab 0x3920a9c15301c9 0xbdc77043079afa)) (q (w 0xc5e5c580e48613 0x310218cc2f71e01 0xbdc759434d85ee 0xd5e17b83aa86ab) (w 0x345207ac2f701e9 0x13f4072435985ee 0x3961f780e486bb 0x1d2217bc2f707f9))) (q (q (w 0x31c21afc41317b2 0x2baa1b3c0230042 0x12c569439388fe 0xbac778439595b6) (w 0xe6e0e483048733 0x2aa1d2c0731981 0x331c57a43a78f3e 0x1a221d5c2eb0626)) (q (w 0xc4a1d6c55d0eda 0x1f7c57643cf8afe 0x37416043a7874e 0x306c1e083aa8583) (w 0x7260e681c9065a 0xeae009800d170d 0x37fa0ebc52503ad 0x151c66d43d18b76)))) (q (q (q (w 0x109c6df43d98b2a 0x190445b43dd9592 0xfbe0788dc487d3 0xff66d68bfb10d9) (w 0x2c1c3bc87dd1609 0x12c220ac7830efe 0x2a2220bc0f101da 0x1dfc54587790fba)) (q (w 0x7cc21a8dfa8877 0x28d410c83250d4e 0x1f7c13b84830a56 0x2c1458686610f26) (w 0x1e0c23083890fba 0x2418a87790a5e 0x113421880c5002a 0x10fe15185bb142a))) (q (q (w 0x120e59087e500d1 0x1de43bf8461087e 0x10fc24989b0887f 0x5ae3bc877f02d6) (w 0x10fe5d681971361 0x1a450281970925 0x16ec6f28461087e 0x75a0cbc00f0ef2)) (q (w 0x75e2dd8eed194a 0x3c3bc84610905 0x37a2241c7dd087f 0x10d4006885d0a56) (w 0x18f42c08071039e 0x197c4c58a350d3e 0x6d415e828f0a46 0x11343ef82770a76)))))) (q (q (q (q (q (w 0x284c00780cf08c2 0xc541c48783160a 0x15a4019843f032e 0x37942418bad0842) (w 0x75a0cbc7790b76 0x2eb40cb8eed0a76 0x1de42dd8de50906 0x540b5841e832f)) (q (w 0x1fa42f4416b832e 0x5ac3bf843b0ef2 0x65e3f4843a82d7 0x2402147c5670801) (w 0x1de45d687dd0efe 0x35c3a38402857b 0x2c346bc8c7281af 0x10ee424863d0ef2))) (q (q (w 0x35a21fc77f1a71 0x2c3206bc9fd0876 0x241221dc779087e 0x75c062849700aa) (w 0x10ec4cb8dc7089a 0x35c29784190546 0x38ac2c440558b76 0x247452040d7889e)) (q (w 0x22340e9814d0296 0x2fe40828bed0272 0x1f744ec89b30792 0x34ec17586a30f1a) (w 0x27ea0ebc0010682 0xa8c3bf80f101da 0x16ec297841901ae 0x162477680f481e3)))) (q (q (q (w 0x75c321862e8877 0x130c0b5843b0862 0x105406683150efe 0x15415185bb0a5e) (w 0x1f8c5b1405581e2 0x2d3c43d8b3317f2 0xfbc4d8832d05d6 0x5ac02a8b2114de)) (q (w 0x35c18a87790efe 0xa8c2dd852f0832 0x154310862e80ab 0x6642f2800c80ab) (w 0x1540678d2b01ea 0x303c12f8588819b 0x16ec06789930252 0x3c602a816b01af))) (q (q (w 0x3143a28c0f002d 0xc52062c0550b76 0x3140788643019a 0x3b40d380d6818b) (w 0x31602a816b018a 0x15a4210828f1209 0x16ec02a80c51326 0x161c06485e4818b)) (q (w 0x33c06280170c7a 0x2a1a02ac5bb00aa 0xfac45b40c584ee 0x18143068779019e) (w 0x29aa02ac0550c1e 0xe52066c6070c26 0x16ec1b840d7891a 0x63c1c28c4681db))))) (q (q (q (q (w 0x22244478bab1096 0x2a4456a8edb17f2 0x15cc1e489a3020a 0x130c297865f0c42) (w 0x6cc0768bd30d8a 0x21244e381b512fa 0x35c56985bb035a 0x12ec52940ed872a)) (q (w 0x3c60258ad3020a 0x4861ad81211289 0x48451280f116ad 0xbac197831281e3) (w 0x5ae44c8afa8243 0x276457682b714e1 0x32020cccadd15f6 0x3c53c89bf056e))) (q (q (w 0x75c3bf8a5e83af 0x2bea0ccc1990342 0x4545388a8b184e 0x2dc15f41998332) (w 0x97e0078f3283af 0x3c8403a81a91301 0xea03ac6c70b52 0xc1c19f80750fca)) (q (w 0x272c5318a29024a 0x75c3c5825f15be 0x13dc16b83f480eb 0x298c4608125069e) (w 0x97c4ff8adf1396 0x6645ad81d700ea 0x1cc1da853c80eb 0x6ac1a6897506aa)))) (q (q (q (w 0x29f43c58317034e 0x154c5ad8489024a 0x97e53b89bf14ae 0x287410c8d711a89) (w 0x1e2c53b85a904be 0x16ec2c3425f94fa 0x29f4321812504be 0x1d44df8a570912)) (q (w 0xa740cc855316b6 0xeec1e583c7052e 0x356a03ac3af0526 0x2d2405e882d0ce2) (w 0x2a2205ec5ad1d8a 0x2a2a0cbc04b032e 0x12c54487dd0efa 0xd5c7d880bc8333))) (q (q (w 0x1c7c3e7899b06ea 0x29fc37f8beb0a66 0x1b543c589e90332 0x295c07083550a6a) (w 0x18f46bb8c011966 0x16b432189bf0c82 0x12c544819714f2 0x184c37f40bd843e)) (q (w 0x35dc0258a89017a 0x97205ec6410c7a 0x12c54480bd0fba 0x29dc2a68e84817b) (w 0x12c54486c110f2 0x2f45e84199950e 0x15ca05ec04b1512 0x2a2c4a4889117f2))))))))) (q (q (q (q (q (q (q (q (w 0x9763c587dd0f4a 0x35c40cc874114fd 0x28740258a890d7a 0x16ec28e80628333) (w 0x2a2a12fc9e90da6 0x3c843ee82b913ce 0x2a243c5869b03e6 0x40c103428f8096)) (q (w 0x1c6c3408a8d038e 0x29fc202840d045a 0xa3c218833908f2 0x29cc22b88fb0176) (w 0x252443188350d06 0x1e2c3d289471876 0x14d412f8a7700ee 0x8640cc825d14ae))) (q (q (w 0x190c4df863d1aee 0x65c53c85ad0c82 0x2f450e804b1512 0x40c07e82068177) (w 0x1c6c3408a8d038e 0x11e453f8405045a 0x2ec218801b0672 0x20d43418a73051e)) (q (w 0x251c61d894910c6 0x29dc03b878b0f4a 0x97452b853504be 0x190c4df863d1aee) (w 0x6640258a890b5a 0x190405e8a1d0432 0x50205dc19714f2 0x1f3c081811101b6)))) (q (q (q (w 0x13b4223846f0e3e 0x147c3ee83391516 0x1b2453f85e1185a 0x97c53b80770176) (w 0x15ac5418a730a6a 0x97452b84c30d06 0x26fc31e8d77143a 0x2dd44a488350c86)) (q (w 0x1e944a38c3b1282 0x2f410c86410332 0x65c53c85ad0f16 0x2a245e8804b1512) (w 0x67428440bb8096 0x1dc429d8ed707ae 0x1d9c1898a870e5e 0x190c2c280fb09ae))) (q (q (w 0x16ec0fd887d137e 0x2dd44a488910b5a 0x15453c83a11282 0x2f6020879b0d62) (w 0xf5c3218ed717a1 0x3874082876d137e 0x2f42188449037a 0x250449f8b751796)) (q (w 0x15453c85ad0742 0x1ac40fd879b0082 0x2ce05989b0817b 0x4465d58b7515ad) (w 0x3c220a0c1fd085d 0x1dd457641979222 0x6764738af88333 0x1d720decb9d15f1))))) (q (q (q (q (w 0x122c0de41fd816a 0x97e3788aea84bb 0x17a147c10d01a1 0x1c64245405d80ba) (w 0x26604c80b880bf 0xa4e1c480d9051d 0x2292029c0530405 0xba4079420381c2)) (q (w 0xa5e4a4881901c2 0x16f46528aab08b5 0x18cc31d84ac853b 0xade3f181d68547) (w 0xa7602584b90539 0x7642a4840710a1 0x3cc2ae8563005a 0x3ce4a08b7501c2))) (q (q (w 0x158a0ecc0e906bd 0x184c5d742bf8f8e 0x38ec5d18b7685af 0x67e19b819e85d3) (w 0x2d72189c0b7117d 0xd042b9431783da 0x3a7c1f88be08673 0xcfe36989970e3e)) (q (w 0x2c145fc8c9b1111 0x15cc070853d16ca 0x11410c869f00c2 0x3534076857b092e) (w 0x193c0258683089a 0x1c2402a879707c2 0x16ec26f87250a5e 0xd563ba86f281db)))) (q (q (q (w 0x1f345998bc707e9 0xcb407d813b1056 0x9242b98edb0b12 0x125c03083550496) (w 0x137c02a87970af6 0x1c7c2dd81b30a5e 0x35d2124c72501da 0xf246c286a11c0e)) (q (w 0x1f945b28b05161a 0x1442b9832d05d6 0x31439287970c9e 0x3b41f084610e3e) (w 0x23e462342498492 0x212c57f89a91306 0x22244478bab136a 0x408283c91b0a))) (q (q (w 0x92e17587970616 0x92c4e780291399 0x1b46b4424b9db6 0x92c2b943558d5a) (w 0x924022821906aa 0x6d4062862101da 0x1c7c392865f0366 0x130c29781ad0c26)) (q (w 0x15423083e10f6e 0xf12076c7090b76 0x3b432d42498012 0xf245b78d8481db) (w 0x1e5c56d8b6511ba 0x9da125c2eb065a 0xe8434f87e51d3e 0x2ccc4a08bf9138e)))))) (q (q (q (q (q (w 0x92c0c7887b1756 0xfc43ba832d1db6 0x184c3e78375073a 0x37240678019035a) (w 0xf84327805501da 0x1234076c79708c2 0x92c3ba8cb88497 0x3172076c77f01da)) (q (w 0x300476f424b8392 0x1dfc0768adb084e 0x1dfc77242778eea 0xd7e0d28eda86ab) (w 0x25244488bf906a9 0x9dc3c886bb177e 0x134a1aac77f0716 0x2dd459186750402))) (q (q (w 0x25040f481d5106a 0x102c1d082e91292 0xcb44e889cd152e 0x80607085b30f22) (w 0x8021b8c7e51605 0x3b4275877d035a 0x352a100c27706aa 0x284454d88a30e76)) (q (w 0xe763be838b8d3e 0x8040cf827701da 0x9dc2d9835501c2 0x21a42e98f228403) (w 0x7546d386750aae 0x4243848abf03d2 0x26840ed8dc90efa 0xbac50584eb0c9e)))) (q (q (q (w 0x2dd44a4889105d2 0xcb41d089411646 0x9dc3c88ac30b5a 0xf843bf8ab901c2) (w 0x76e07682010f6e 0x357c59e82411b4d 0x3194023836701fe 0x2dd40ed837919a6)) (q (w 0x250413c88911032 0xe8450582e91292 0x13ac175830b0002 0x16b45618791065a) (w 0x80455c80e104ee 0x9dc1ce877f01da 0x30044e241db81da 0x279a100c1ad01da))) (q (q (w 0x1e0c6318a9b1146 0x45455d85b5018e 0x1dd456442418d3e 0x16b410042418482) (w 0x90455c87751592 0x3e82100c1db01da 0x300454b424181da 0x1244044807f02be)) (q (w 0x1df44f98d590c0e 0x279c35d81db01da 0x1a7c363804505c2 0x367410085a90482) (w 0x566076815901da 0x1abc0ac831301ad 0x32c206bc77f0402 0x275a0acc96d0096))))) (q (q (q (q (w 0x163403f815f1802 0x12440448a13161a 0x564303829d018e 0x35c3bf86a5072a) (w 0x279c07681db0402 0x1afc022869f05c2 0x1fe06b820118d2 0x80403f87751f1d)) (q (w 0x35c055407f81ae 0x18f44b6407f80fe 0x35e3cf8ed48157 0x35e06b85ad1571) (w 0x1f3c1ba8edb031d 0x2064309871f0382 0x3b406b87a51292 0x9dc03f8791065e))) (q (q (w 0x18fc5fc89c682b3 0x7a433a415f8d8a 0x27144e6818f8816 0x8060cf89411646) (w 0x3b43e78b8f0e12 0x206446e837501c2 0x1e4419787a51292 0xeaa120c27700fe)) (q (w 0x76c1208607033e 0x6b4070827700fe 0x2524448815902be 0x76c07680d70f4a) (w 0x9dc197879100fe 0x1c941b841598efe 0x1f3c384867502b2 0x23741ba85630bce)))) (q (q (q (w 0x157c3b689491032 0x25045918b7501c2 0x1fc3c8832f0f4a 0x67c7488d6282bf) (w 0x57c09587271606 0x1db43e787090cea 0x5642b1855f0bce 0x30ec4a08b2316ea)) (q (w 0x206446e8375128e 0x35c3d2894901c2 0x1e4419780ed0efe 0x3cfa0afc27700fe) (w 0x1f3c0958727033e 0x5640ed84030c0e 0x206446e837501c2 0x1dfc06b87a51292))) (q (q (w 0x1fc3c8832f01da 0x2fe479f412b84ee 0x4ac30987cf0e4a 0x206446e83751122) (w 0x1dfc06b87a51292 0x1fc3c8832f01da 0x384100412b84ee 0xcbc3c887a50cca)) (q (w 0x67c0af89c483b7 0x4ac0d681db0ce6 0x252440c80e118ba 0x3b43bf80d70f4a) (w 0x9dc03f8791065e 0x1dfc0ac82771df2 0x17f41bb407f8ae6 0x51466c8c5100de))))))) (q (q (q (q (q (q (w 0x20d45e58c3b1782 0x1a9448a890b1226 0x3b606d840b0cc2 0x102c352819711c1) (w 0x3b9c022412b8b46 0x186a0acc69f0d7e 0x57e3cb81050792 0x11a20cbc6d31b69)) (q (w 0x4243ff41db8d4a 0x26ec4d9420181fe 0x12e430e4241883a 0x1ddc0b04277895e) (w 0xc4e0708bb282c3 0x11212bc2570089 0x12ac18341e583ca 0x272c0d289a6860f))) (q (q (w 0x73c6028560865f 0x1a2c2328dac86ab 0xdc65fa804486cf 0x3b221bbc77d13dd) (w 0x191c75a439d8ede 0xb6c14843ab8c92 0x1d7c16986f4876b 0x1cec2c943bb8eaa)) (q (w 0xf5e3f38930878b 0x42426780e11161 0x333c29682e901fe 0x19642d881cf0052) (w 0x247c29e40298d7a 0x2eb43bf84b111e6 0xb3c2b942e98eea 0x24c403f80bd0772)))) (q (q (q (w 0x11843ba8bad0052 0x1144698a03125e 0xa43698ef68053 0xa63be89050616) (w 0x2f631e86410981 0x2f4116886b1b19 0xfae3cd84050836 0x110c43782f1009d)) (q (w 0x1ee452784ad0182 0x280433081cb1ac2 0x2f2c38283eb11a6 0x24fc4488b751646) (w 0xe842d689491282 0x10141fb88cf0d62 0x24bc3cd81fb08c2 0x10042b589050766))) (q (q (w 0x34b2027c05511e6 0x13c5098239051a 0x114502890508c2 0x13e18582190802) (w 0x3063bb87790859 0x234c21687310629 0x1b1c3c887a51292 0x10040608bad0b66)) (q (w 0x2f42c141cb91b2 0x34a05ec5b50846 0x23cc21487050986 0x13b421881cb017a) (w 0x2dd461d8b0908f2 0x25244a08947106a 0x1e442d986c70f4a 0x236403b80c1175a))))) (q (q (q (q (w 0x1141fb88cf009e 0x240410c8401080a 0xc3c20040298052 0x293c03288ac809f) (w 0x130c174854b04fa 0x234c217855f0cc2 0x13c50b877d123e 0x11cc4a08b751646)) (q (w 0xfdc50280450d62 0x16b4497878d080a 0x27a41a2805511e6 0x10042b589050766) (w 0x1bb425783ba809f 0x15421784df0a76 0x10042b589050766 0x14b42b689e4817b))) (q (q (w 0x2f4022804f0052 0x11842028a050b5a 0x15ac48283b3125e 0x234c02a88f30802) (w 0x1ba437a8be28053 0x12bc0148a130eea 0x15ac1d98269085e 0x241429d80550802)) (q (w 0x1df43bb8c0a8053 0x2422014c029009f 0x2daa05ec00f00fe 0x285a060c0290182) (w 0x13c21680c10efe 0x284a014c4010052 0x24043ee80c18ef2 0x10040148907022a)))) (q (q (q (w 0x23cc001860881a7 0x1004014890701a6 0xb9c05a849c8397 0x8e4028875f08be) (w 0x171c37484af09be 0x10b421784610a76 0xc509804b0396 0xa448380d311e6)) (q (w 0x9a41318a05120a 0x1bd43aa40038802 0x12c48286e904d2 0x241421685310802) (w 0x1fcc21784df095e 0xf5a014c0031262 0xa420080c10006 0x1461ad84c68053))) (q (q (w 0x1df44808003190d 0x1bac02840038052 0x218448040298fe6 0x8e4387875080a3) (w 0x11205ac7e71426 0x241402880b50052 0x24c43be88d3140a 0xa64808235017a)) (q (w 0x112028c0bd121d 0x14449840b58dda 0x25b2028c9010fce 0x240425e80510eea) (w 0x14601484b70962 0x1bc2014c0150051 0x1dd424240bd8fce 0x34e1ec81d68183)))))) (q (q (q (q (q (w 0x331a0e5c6430755 0x9bc0ad42198f2e 0x8d600a841e82b7 0x482131c3290889) (w 0x1afc14a41218f22 0x9be1998ba484d3 0x32ba146c5a71801 0xcf41604295867a)) (q (w 0xb9e37e87148583 0x5da174c34319d1 0x164428541778b3e 0xc3e37e8dd885e3) (w 0x5e2194c3470a2d 0x3a409b41798f22 0x4de2d5820281d3 0x68a101c33d0b39))) (q (q (w 0x15040fe41a38b66 0xcce1a38ba883fb 0xa7a00fc32b003d 0x1f74028429f8f26) (w 0x76c3de82f88687 0x15643308799165e 0x247463e88cb008a 0x2c8c78482f111da)) (q (w 0x151c2c88d8911d2 0xbc620581d70d4a 0x11217cc6eb0089 0x77c02242d985b2) (w 0x7760ee804483bf 0x112168c2d10089 0xb8402242df85be 0xd1e377804485c3)))) (q (q (q (w 0x1121d5c6e10089 0x1b6c02243b38daa 0xd4e1a980448777 0x1121adc35b0089) (w 0x90c022434f869e 0xb8e17180448487 0x112169c2d30089 0x1f402240838106)) (q (w 0x1e603c804480fb 0x11203dc07b0089 0x91c02241e383c6 0x8261048044848f) (w 0x112105c20b0089 0x84c022420d841a 0x84610880448427 0x1120f0c1e10089))) (q (q (w 0x20402241e783ce 0x91612280448103 0x112107c20f0089 0x934022424f849e) (w 0x95612a8044849b 0x212022c2510089 0x87c14d4085843e 0x87e10f82a484a3)) (q (w 0x2eb214dc5ab180d 0xb8412a42a58686 0x2d40418db887af 0x29fc3c18a7887b3) (w 0xfbe11c88c487d7 0xe821f8c051140a 0x25041f88bad0f1a 0xa5c4f143f19756))))) (q (q (q (q (w 0x8e45d685ad0742 0xc143b2838311f6 0x73c38783f11d92 0x3840288a050d4e) (w 0x13c4694297867a 0x12c1524297852e 0x1bda14bc297125e 0x38420581db057e)) (q (w 0x1d6215fcb2316ea 0x18438484b71e82 0xff463e81c50412 0xbec470824f04ae) (w 0x17cc09585a3038e 0x16f4352840b1262 0x23ec60982e10472 0xc9c196833b1212))) (q (q (w 0x234c0708051140a 0x241414b82f9009e 0xd0c5d6804b125e 0x76c0dd847c838b) (w 0x238412b891100c2 0x4ac2d188bb038e 0xd6c352840b057e 0x17cc47d82e10472)) (q (w 0x3840288a050ff2 0x12c497890505f2 0x2e0c07d831285f7 0x1e6c17583b71386) (w 0xd4c47d89090706 0x24c42de87ad06b6 0x234c02881c505f6 0x241414b82f9009e)))) (q (q (q (w 0xd0c5d6804b125e 0x13c2d583ee809f 0x1445028343175a 0x3a1a027c2a5155e) (w 0x4d20e2c2f906b6 0x3843bb88d30d4a 0x10e43cc82bd11e6 0x12c4978a050472)) (q (w 0x270a09ac04f120e 0xbc407d8107149a 0x13c483877711a6 0x12c49782bd11e6) (w 0x242214bca050472 0x10e409a82971812 0x13c4838a050472 0x24bc15e88f301c2))) (q (q (w 0xee412941358096 0xe0c027890701c2 0x94e02882bd11e6 0x10e446d8b410719) (w 0x27e4330840b057e 0x34b446988d90d4a 0x94c48483530eee 0x23ec3fc833b1262)) (q (w 0xfdc025892f026a 0x1654070890500a2 0x13c48382bd11e6 0x127c45c81fc826b) (w 0x24c449b853b0b8e 0x1ba447d87f905d2 0x73c35388d90472 0x24bc3bb88d30e1e)))))))) (q (q (q (q (q (w 0xd0c5d6804b026a 0xaf447980e10b2a 0x144502804f120e 0x2eb45298003120a) (w 0xecc02240038686 0x1a6c680404f8422 0x844228869a80a3 0x2c7c69f86a90d86)) (q (w 0x14ec3fe8afa826b 0x19fc3af41fd9516 0x9541a781fd0932 0xb8461a41fd808a) (w 0x1ac403d81fd04a7 0x7f609a869b161e 0x95214bc34f0dfd 0x1ec14b821104a6))) (q (q (w 0x4d45838d070d7a 0x83c10b8c30854b 0x7f42278a84842f 0x7f610b82a50f06) (w 0xa9616c81e10089 0xa9402e84ab1869 0x2e9c02886c700b2 0x4d410b81fd1596)) (q (w 0xa5c1914059942e 0x79c129804480bb 0x93a02ec05d1b32 0xdc340874f052e) (w 0x93a01bcd99006a 0xd3c1708d7b03c2 0x91448b8002826b 0x4d437f41e7806a)))) (q (q (q (w 0x140c22c805d006e 0x340402886c70d2e 0x285c5658d3f174e 0x8d41a7837e806f) (w 0x79c0018887122e 0x1463c18a850102 0x1bfc02ec34f07ad 0x1b3458786b100a2)) (q (w 0x14601b8783150a 0x14435486cd04f5 0x138c37f4051806e 0x2c1c35a803708c2) (w 0x14ec1e8403780a2 0x4d606d853c80a3 0x161a01bc059006d 0x334202cc58b0902))) (q (q (w 0x1ed20fec9b108ea 0x12a42ea8da708da 0x11c002883902a2 0x144404a4005817e) (w 0x1431182590ca2 0x3b3461484d11272 0x237440e88831782 0x11c08c87ff100e)) (q (w 0x2a3c088882d028a 0x2372002c0bf01c2 0x1408c817516ce 0x4444168145008e) (w 0x2e02002c0bf01c2 0x8c00e8b790ee2 0x21fc525401d8042 0x140b9883f11be))))) (q (q (q (q (w 0x4444168145003a 0x18ac3ed400581c2 0x306c11d82a10f76 0x256c46f887f0432) (w 0x38441d883f1666 0xeec564401d878e 0x7fc66c8045161a 0x306c59e82e103e6)) (q (w 0xde446f888b0432 0x202c6d083c7070a 0x860e383811512 0x7bc31187370fb5) (w 0x2c32011cecd09a2 0x7cc0ff80450766 0x224410c8c1b05c2 0x844b0802311ca))) (q (q (w 0x3840a28061038e 0x202c6d083c7100e 0x8a010c3811512 0x21ec441895b1782) (w 0xc0401088e6817f 0x202c6d083c7017e 0x8a010c0e1100e 0x22244488b7512ce)) (q (w 0x7fc03680208047 0x1e5c1c480231836 0x317c1e387e705d6 0x1f6a010c379070a) (w 0x22444ad8c1b0542 0x17640f788e511b6 0x5c40a884a9094a 0x1e5c070801d0042)))) (q (q (q (w 0xe1462f83c7106e 0x2b4328401d86f2 0x8640f8623012a 0x8426587d10ca1) (w 0x2dd442188fd02e2 0x1da41b5855d11ca 0xe140708145003a 0x188c3ed401d906e)) (q (w 0x2cf420887690542 0xc047668c291836 0x2eac5ba8b3312b6 0xf1c00e882d1056) (w 0x357c1008c5f109e 0x3fc084879705d6 0x761c2837901c2 0x8658a82391505))) (q (q (w 0x3922011c239058d 0xbac1968e6b176a 0xcb400e8004812b 0x90c1fa4005820a) (w 0x1dc43b68544803b 0x2b60e78ea90aba 0x2fe16c82d304e1 0xff208cc3e11bd9)) (q (w 0x2aa0a8c5ff0816 0x12444b640ab8c82 0x1f8c3af8b210e3e 0x7be2de81f882e3) (w 0x1c6c17083ab0ebd 0x1f740b541ff8a6a 0x7c1dc82ce82d7 0x403))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1491011),(1,9798992004),(2,1182071540368395367148249609159298238002683908),(6,119860593524869),(7,139103321989303),(9,119860593524871),(11,119860593524883),(12,76472860093845647872565441),(14,7121298999746991915048),(15,33853723433387551487336489),(16,540493535116853312),(17,1121464484452958272),(20,89619191332988),(23,128450877253388956818538501),(27,76170886749221838834835561),(29,9334921796638550655048),(30,116561655931021),(31,990910679572848773),(32,15099961385),(34,8560081975006121230376),(37,2040039),(39,72846303851798961427906600),(40,72846340961486832418758792),(41,262464748901864310168371920935),(42,123709488275657),(43,1035927981531652233),(44,999917328266731670),(45,574474001738252496559116836999),(46,72846340790326953545629736),(47,1085497817693945977),(49,4706091021635264680043671928979588),(52,8301904128510815764552),(53,126034243265919892595023877),(54,16711123046),(58,558512880690389039),(60,79723788034088),(61,110510113611816),(62,79723788017704),(63,139103321989175),(64,110510113595432),(65,110510650499112),(66,648593671881523241),(68,1139543211641413805),(69,1044961014946766885),(74,250091696476507745181975683077),(75,75264044950195159594098772),(76,586846449257846766231025156228),(78,389300641935207681905832873525591345864708),(79,38365811920806453636391324482660539411576364630033),(83,12138371980050819481620),(84,131402243891334),(85,9150598493086072537208),(86,17946687563786840534433231559649992724),(89,9150598488138068492316),(90,132506789158952),(91,16979255381),(93,8523409194579947683904),(94,16643792983),(95,1085469776657268776),(96,136904298168360),(97,1085494517682479280),(98,131948912115776),(99,1139534415481471191),(102,76472860120872193237770402),(103,123709488226505),(104,3246897203190650028052),(105,186922815889437),(106,136905305423944),(107,116561655308377),(111,84628054382817772514230277),(113,1032518465439511900904701575236),(114,138552827412532),(116,257522057164249041770960535557),(117,86321663205428),(118,59318949502366034622140737567339249693),(119,86321663090740),(120,616566985277805979232159326239),(121,34437814405233156808590255686606622110189990805544),(122,702644564997996597),(123,968380035039019167),(124,138555177050236),(135,8052963399303364421297108674666500),(136,1032469801304868081667202785300),(137,309511608255650645092082040840),(138,2072663),(139,735369028170023139961630695444),(140,16643792961),(141,990912328974688415),(142,999917878961758355),(144,11437526291494960676886),(145,9150634525732254580777),(149,255046177048816334215395442708),(150,41875570502413029924815108706328477897),(151,131951865339932),(152,1135037413527748797),(153,131953610137654),(154,36574359943365022238089224),(155,10330559527381608341521),(156,2393557084698699248605933741490198),(160,4888635188179928286629064565178500),(161,2039921),(167,389329884951174371177438964367626783047694),(168,20771378191899166632367094494142898196),(169,968361341596360756),(170,3991994021428548795083833469492981830307168260),(172,8523364110197779636297),(173,8080543201829485658269),(174,1139516821147476115),(175,396347007335391252),(176,9187442435581618495529),(178,9298172441277165543580),(180,1004404982089474194),(181,123153423302752),(183,11400358069474808725516),(184,337600155685020142398642374898743826645057),(187,31133049971391630768676886),(188,299612924825278217823925477414),(199,62647090106609544788853619064603869237),(203,1085498367583903945),(204,136903559970902),(205,84628054328774577791090693),(206,136355549806712),(207,4464580488581160886292),(208,139103254085716),(209,36573843294903426936463377),(221,1085495065357164625),(222,138555109933176),(223,1693419987324829749),(224,1139543210634780829),(225,8892393607403165769904),(226,75264524610578171827855400),(228,6287839163020258618901046197796901),(229,1004420928095117408),(232,574474001996506921287833665669),(235,8322211925),(236,841892317728807579767397588997),(237,13134568225872584286281),(238,95118829191208),(239,95118829854760),(240,125905692565544),(241,90718635196456),(242,125905154768936),(243,64986515060305552884154408),(244,113944985186886436371497013),(245,138555176222816),(246,3449191),(247,9187564039927376830671),(248,1026915284114505781),(250,1315888260561409457992582813149577190926598148),(252,8892344074404938571983),(254,5760818392849094546946796638666783),(255,8892362091551488745512),(256,33853723433383153440825385),(257,30528623901018272754376724),(258,9335137992517187469517),(259,3300651863796167059305211869282711465090924548),(260,100617059360808),(261,96218475716648),(262,127005338427432),(263,100616522227752),(264,127005875298344),(265,127004801294376),(266,1139533865390080096),(269,828757449729155124),(270,99135754527527676485861381),(271,864792845494951977),(272,108205022599515166275854434),(273,106115557072948),(274,136352864346199),(276,846777896022474804),(278,1876020),(279,67707667772822830455365673),(280,9298185943824139460677),(282,8302003219252859297939),(283,31133234447846165530722324),(284,136902150586440),(287,549947482372259778042607226537179384807430),(288,1135023664799686749),(289,106115287646248),(291,101717106917416),(292,100066162565253),(293,51513832111009303731326392234739572774),(294,6789194543930004275240),(295,8560118009300832780328),(296,1116998273119723561),(298,8560118009300832550952),(299,8560118009300698333224),(302,16913465568),(303,136353804124257),(305,11363577191111229612061),(307,463918595274367017),(308,10920927395334150545449),(310,9298010295745312423989),(311,10920936402533539455012),(312,102266259734690),(315,1008927826794635420),(318,7383678546518012172228435154403396),(319,103916399468596),(321,1085495068981567653),(322,105016045478050),(326,436895896790540319),(327,3247018803129502572564),(329,4612082383027043737629),(330,10920927395334150496294),(333,69291141274643516831230651980239609909),(334,1121520016971981000),(335,8620910540315676669257053832101935),(337,15053020597939398524959),(340,125732343802867218601263118),(341,1085497268139057319),(342,103914923008052),(344,101167352111254),(347,5839167553),(349,8322482228),(351,8458074320866134405597820497625141),(352,1387137825644027909),(353,136902083248192),(354,14610298719827592028177),(355,136902083575872),(357,8892375591354986143917),(358,105565330546741),(360,106114751782952),(361,132503030849576),(362,846777894210412596),(363,1139543211977056444),(364,132503030833192),(366,9335137996364538290321),(367,106114751537192),(368,132504104607784),(369,132503030603816),(371,33853944789819433645621292),(378,13171245515396144726036),(379,59157542396255108832378981830990676021),(380,136905372803112),(382,74961333785319406343454750),(387,7121267465752568578100),(388,864795044049289269),(390,59489605733910268203474826212166672452),(391,277331515718263861816842534956),(392,106115288719412),(393,26599504248261139992297494),(394,1744948),(395,127243796441494256620445766),(396,1008859098793811989),(404,4464575983331326476308),(407,1008912425845768220),(409,4464643547773245136916),(410,12544200349672429223955),(412,16979533881),(415,626470506182443390687963062465),(419,136904835670056),(421,138552828133497),(422,85767611654165),(423,106115288719400),(425,136901614297128),(426,2048704127350507946611672023728136),(427,7084410015748688412725),(428,1134975281522974741),(429,136902151184424),(430,7121267465752837111860),(431,954869234545369109),(433,1032474637598514405937420509213),(434,1135030814108516368),(435,487343502470188068151151203598615534182438),(436,10478164997471759212564),(438,1787965338030366724),(439,12684845207),(440,72845197092194933309243432),(441,84628054252211734053101585),(443,9335088452364751675488),(446,1135037413527888044),(453,68917073685222119237951593),(455,869298643609600052),(456,309517654065484471737440968733),(457,16644751446),(458,116556286443604),(460,93090424327065744735379485),(461,93089501971846010809688084),(462,93091014798516488774164500),(464,13872496543862660702264),(466,84628054328774577791148049),(467,136903559880790),(468,12618036867212637823049),(469,132506789388328),(470,487340844014201450079562496967700096794644),(472,1085495618804056136),(473,132506789404712),(474,72846488364282292471103628),(477,128108608430120),(479,58337607600940521033662626),(482,72846304040975437431095438),(487,2393542227604802178607947960188936),(490,860288145685758111),(492,8892235975917911023656),(494,693321382779867169124449067028),(495,105015575683230),(498,8892393618949245837488),(499,36574359943365022238031892),(500,74961702855364405498650744),(501,105559827841088),(502,3247018800380589105181),(509,886432171481282662989499785299),(511,309521886043736398337828888605),(523,4462664967283202742408972254486662),(531,136352864346197),(533,66498890031626076663390340),(535,1026937276964839556),(538,69290471945256019351160633055429173289),(549,138555176132704),(554,8486502191785355886792),(557,1035941177416278150),(558,1135044011402985568),(563,116561655111769),(568,89464347903043452860178468),(570,1116978477548609557),(573,257518127491198472073852911624),(575,14362288214),(579,139103255052384),(581,16913268857),(593,9187455935386055524416),(597,869299743725289634),(598,15053020595190753755202),(605,3800484172986658922518),(607,2150190453584401461496005454520324),(618,1207024624592855044),(621,1085498367650930864),(626,596756619844954522577089708205),(627,8892344074405139898569),(631,886468435123296014099766976591),(634,7932969247590541787283),(635,869295895434592406),(636,126941269766614630185615374),(643,1787969188669833225),(653,250090487439953623464771133460),(654,72846304000439192561197189),(656,12396716470724299653136),(657,72846340934460285912645768),(667,1008928926910234782),(670,36574359943365022238015496),(680,37782178742144854137217032),(688,732891031327367257607949852680),(695,16710893633),(696,17282012686477014263365474452278378516),(697,2072628),(700,16711950460),(701,586853704731496090487578239174),(711,6896281736338437305702642129993734),(715,37782916742513841181966365),(716,16711950449),(717,1139528367697264668),(721,102762421346446116274118676),(741,2089338279360887753965761592606728),(743,74961702720203633743077461),(744,68009198616259200864133174),(750,124826092304153396034289690),(752,68916594038346598693904425),(753,68916151118271621449981980),(756,138555109081153),(768,9335047902374241239068),(769,37480832969660160073408558),(781,35666558584841950558601236),(783,76170738909512337499529257),(786,1116998820997038176),(792,12618104421207048380447),(805,138549069094942),(819,93091900048575593386975273),(820,1134992876326264853),(821,9335169517714511872120),(830,136904231059552),(834,999920078253678749),(838,262472608284849956897687650308),(840,136904230830164),(846,596758434119235757445620359344),(853,8302007727800557142149),(871,132506654990537),(890,131407076245678),(891,126034243319974085320441909),(895,16913006713),(903,454910296507981865),(907,13429788193594314162220),(916,13023815695588877860869),(917,1035942826683719814),(918,1135037413527748780),(924,13503521126143398363182),(928,8892371100951109099721),(929,255042247670936173401589751828),(930,1013428127551529110),(944,136353669718105),(980,1032473428561955796015093415956),(989,56497869158021764166173666021795627028),(993,131407076270254),(1004,13134568225872583925796),(1026,33551491928950896100589612),(1029,1823994134176776196),(1030,1842008532686258180),(1031,9924825742699498405954),(1033,15384998937023700566036),(1034,1769972931565568044),(1035,3514653),(1036,3547445),(1037,84931392655893696445202454),(1040,59489565169092874325779411905010057288),(1042,3481873),(1044,968380035106267295),(1047,131407076188334),(1049,3514649),(1050,3547417),(1054,3416349),(1056,139104864895060),(1057,3547421),(1058,3383583),(1061,3514655),(1062,3547423),(1068,968374535534575763),(1069,1896090763427758100),(1073,3547433),(1075,7181353014),(1081,14942340130748496445506),(1082,1040453574210543817),(1083,130568047225458517709733902),(1096,3547447),(1098,3350841),(1099,869294790083797015),(1100,139103254118496),(1101,126033652970117782642851893),(1104,160950945671164982053652693012),(1109,4807240592208833585154532856594461),(1115,9150598491986426708088),(1116,591805464962424588981524570308),(1118,1860043276791914527),(1120,1139516821281816738),(1124,14610298737421724516418),(1134,1387155418501275701),(1137,109960826789897),(1141,3449189),(1143,3514711),(1146,32702415028987521927355516847590045967915260461060),(1148,93089354384378223936118804),(1158,2535603289261842429467073706270749),(1160,3481957),(1163,968375087236694163),(1166,3481959),(1172,13134545706772720951337),(1177,15237560108916392214578),(1178,10367615162160190521399),(1197,3383679),(1198,419245489656327940694835022079388746301444),(1206,1117012568181407864),(1211,262470492037476332793527459884),(1227,8892371098751414640836),(1238,123153624596532),(1242,8458391268877382425671391185805332),(1261,8892393620598848618670),(1263,3579051193655133184008),(1267,9335137996365679403184),(1269,13872496543862660726837),(1271,8486529217774857560160),(1272,76171219038349435975631020),(1274,12101532540045925842961),(1278,1013430876867518665),(1287,1040449723772100743),(1292,72846488539945770031890625),(1304,11437445230550092947487),(1309,6510272597),(1314,3210003715043230998548),(1315,6653180060358790731307307306770440),(1320,999917878961954975),(1321,2039860),(1324,124825059259460919809736759),(1346,138552828133500),(1359,8412616117600708796470),(1394,10330613577174206554134),(1395,136347764326487),(1408,36574359943365023043649589),(1417,309521886043722871594081992733),(1419,4612122915425703354421),(1421,139104060407869),(1425,3416421),(1426,28413003779752412733161480),(1427,31133418915280304415776799),(1430,3383639),(1433,3383607),(1436,35666558688428590413291542),(1437,3416445),(1440,8376892688969767052955846305038345),(1442,26599578080273431238451231),(1444,36574359943366671505473556),(1445,4807188598122610153037415387267080),(1447,11363757330148387864605),(1448,14093843957549575594046),(1453,1134975282261262366),(1454,108203214782563847118823494),(1458,1116958684728524830),(1462,767558491468895913001538101270),(1463,2548021),(1466,3416405),(1467,11363739315200122454036),(1478,3468402264857574285334),(1479,1139543212245614780),(1480,16979525716),(1481,136904230862944),(1482,1040450275608289415),(1483,262470492037476332793191841836),(1485,93091900251239226087383069),(1486,138555109081185),(1487,109959216431156),(1491,9298185943824139755625),(1493,3416373),(1496,1139543210634739869),(1497,26598581893041406536237076),(1502,2109620692289638961272484285153300),(1504,3514709),(1508,11363757330148387749917),(1509,3383655),(1511,131956428709984),(1512,16107700345),(1515,136355548954689),(1517,1819512527466643500),(1518,123158188204128),(1519,819740899793092629),(1529,3579082729299831734292),(1531,107598235323386772274618404),(1532,170427993727007),(1534,27808540860944495960834068),(1535,136903559659604),(1536,396363500144205855),(1543,1013430327178879126),(1545,1121523865061171383),(1550,10330613570577136689174),(1551,2109620692288900960889202582781972),(1557,107598124629397786098835497),(1558,8412616123095850721344),(1563,1117002668415320073),(1567,1391643072659619848),(1570,1873545827256008712),(1573,12544200349672429477908),(1577,1035941177416278183),(1582,1387155418165714980),(1583,1783483730447679532),(1584,136354877857879),(1594,108202919607636519910301769),(1598,3481929),(1607,3481897),(1611,27808540860944493679116296),(1614,3449113),(1615,100066162040855),(1616,309511609399492896150295822365),(1620,138552692973652),(1621,12618104422856315822099),(1627,7084252354570109820981),(1630,1400667866382123028),(1631,16913399929),(1633,138551887863880),(1641,36574359943366671505457160),(1642,26598581893041405596696584),(1644,12544240884268099248157),(1648,2150128559605231334346751075393563),(1649,138555109081201),(1651,139104864895076),(1654,250091696476507755075499884552),(1655,105565935476894),(1659,1607833449241149448),(1660,103064763441275221303656456),(1663,9150553435095270719608),(1665,123709488152726),(1666,1117016415599001628),(1667,9298194966416557285481),(1668,10367484548974702526484),(1671,131955623436372),(1672,6896583826352857004366684597256212),(1675,109413756493959),(1676,2190757759251544668348219971371016),(1679,10330573028833634713617),(1684,1085495069048692902),(1685,1013431976379195542),(1686,1121528813467541688),(1691,138552693170260),(1693,138550679904310),(1694,127558852092039),(1699,136352327770232),(1704,108203214782563847118823462),(1705,106109314777116),(1707,27808540860936799379423240),(1709,1032468592268291441402105470996),(1711,1787965339640979460),(1717,1080987618579972126),(1718,10330573044777560039443),(1719,227807566732767238920819957780),(1721,9150589481488032718968),(1723,981897982156210240),(1724,8892344075504718618825),(1727,983009019246974761540983791647),(1731,3137817),(1736,138553900974177),(1737,1135033563357323369),(1739,9150598488138068787264),(1740,9298127387684947132540),(1743,67705675501940474445750325),(1744,14905446626656480772125),(1745,10330573044777560121349),(1750,13134568226422474448964),(1751,1013431976379195590),(1753,14610379814311725465649),(1754,1071984270166909129),(1757,99135754527527676485877801),(1758,108312969494662),(1760,11363464597822077575188),(1763,1040449725718405270),(1766,257518126605642150600849391624),(1768,138553499222100),(1770,1013415473569841180),(1774,1085495069048758447),(1775,7121289990349184696495),(1776,74961592143371465166717048),(1779,886400735277397600362400391175),(1781,954875284611965065),(1782,16644571233),(1788,1040453574143418569),(1790,3246879188791133986824),(1792,72846304000439192561197192),(1794,1134993975838253151),(1796,1400650271914360840),(1801,138553766740065),(1804,16913399905),(1812,574473094970082798742581878982),(1814,7969916788280344584325),(1819,107599010100150317097787465),(1820,136352864411737),(1824,3456759802610970293229149224924313600726810628),(1832,35666706275905724880248852),(1834,102762421323925919114010644),(1841,1121520016703283359),(1843,8892375604549595537584),(1849,2150158270771006118234128973406212),(1850,8486475169636828758150),(1854,8486529194685113376822),(1856,232759326963686729115865628692),(1857,307042983687519092713074475045),(1859,9187523506980571906232),(1870,84628054391824971768954887),(1871,8892393620598513279152),(1875,11363464596172743024660),(1877,122060287959175),(1882,1008926177124515936),(1883,3579051193655133184022),(1885,10330573038180490199057),(1892,93091014604860055328464916),(1898,136353669652553),(1899,8892344075504718635209),(1901,116558701961237),(1908,93090424349583742737989661),(1909,8560302656885554716729),(1914,1540279456911474719),(1917,1139540462862344349),(1921,9335137996365947764900),(1922,1013426477343604752),(1924,13134550211474074664996),(1927,2474746155116483258299711521964052),(1933,128452205653178585480462344),(1935,123157517148214),(1937,126035018231857714196570165),(1938,1013431976714764369),(1942,84628054391824972574351389),(1945,869294790083526686),(1954,76471679389622843269824674),(1960,6789226072425796722838),(1964,1117016413183123576),(1966,124825944802264998271033414),(1970,138554573062240),(1979,8892393620597171101872),(1980,26599578147827425649008671),(1981,16107700349),(1986,15033958525),(1987,126456051982423),(1994,7121271975400181121186)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2687892 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95c090834f14c5 0x11e0308049008e 0x3d92024c1570195 0x16ac11c87470eea) (w 0x55e2d68af914fa 0xd1c10bc35b0f59 0x8ee3bf8afa8433 0x1d1c11c8af90fba)) (q (w 0x55c5678a7d08c2 0x2b3c3ef823a848b 0x8ee1228af702ae 0x2af42d9877915f1) (w 0x55e0ab8acf0476 0x19f457c423b8fd2 0x55c1f08f850476 0x8441d9825482af))) (q (q (w 0xb40158b768477 0x9161bd8dc08057 0x94e18f8285049d 0x3c3c17784bf02a9) (w 0x157438985eb0f7a 0x2f2c4888bc10fb2 0x104c43d88811106 0x73c5de83050822)) (q (w 0x151c3cc86610d4e 0x206c74e415583ae 0x42e3cc810b0882 0x96638981d30ced) (w 0x367a13dc1150915 0x204a0e5c1570396 0x48408d88890bce 0x72c02c80fb0492)))) (q (q (q (w 0x11412181f30632 0x38a4217848f04ae 0x298c2028157159e 0xec39082710efe) (w 0x30c39e848b1d6a 0x11fc02f89ef089a 0x1d1c4ff8a7d04f6 0x1d7c26f875d08c2)) (q (w 0x1dfc39640598d3e 0x10c33f828b085e 0x1a7c3af84df00b2 0x1fa453e82e10fd2) (w 0x16635e816a8087 0xf240828b390ae5 0x2b3c001815d1396 0x12642db808100f6))) (q (q (w 0x1cf42268271092a 0x1c643908a6313de 0x27fc24584870076 0x11843a387a102ae) (w 0xb843af875d0086 0x1a7c3f48a7d00b2 0x3ec65e81208087 0x2b3c18c85df0b16)) (q (w 0x23043bf85730f9e 0x36d40f9820d0e9a 0x298c1bb844d0d36 0x27fc24584870076) (w 0x29f43d1869f02ae 0x3ad423087470fd2 0x16402185270a62 0x2af435d816a8087))))) (q (q (q (q (w 0x4d2021cbcf0086 0x13ec0e1405980e2 0x1d40f9817880bf 0x357c0308c5f008a) (w 0x2d2429e8379016a 0x19d42058d53157a 0x3b240f481d905c2 0x2a64384871915de)) (q (w 0xcdc3c887b715e6 0x25045918b7505d6 0x9e4070889117f2 0x206462e81c711ba) (w 0x15cc0ab81bf1292 0x368403a81788237 0x11c022880b03e6 0x182c4d3813500c2))) (q (q (w 0x1d7c29885271d6a 0x102c1708abd016a 0xac3be8aef1d92 0x1f3c2f38563066a) (w 0x31741ba81c70236 0x2bcc54c80e111ba 0xbac19b87910f6e 0x22444a08b751032)) (q (w 0x15cc0ab81bf1292 0xae5e780430342 0x158c022c40b1131 0x25045ba80e102ae) (w 0x2bbc384818e808f 0x11c2f38b8f0f9e 0x6fc01d89411646 0x298c1a0874702ae)))) (q (q (q (w 0x2f3c015877f159e 0x11458040478086 0x11c1ba803b0f16 0x1d1c021877f159e) (w 0x26b40158a63179e 0x8241ae402b8f6e 0x122a01dc223071e 0xa2015cbdd0056)) (q (w 0x67a014c00b0022 0xc34741404381b6 0x11633081db1e12 0x1ec05a820f00b9) (w 0xecc1068d28808f 0x46e05a8f7680eb 0x4863ad83b30de9 0xa015c7e70055))) (q (q (w 0x360068013002e 0x1bd2009c6130c0e 0x2d408d875505a6 0x1fc0078a5e802f) (w 0x3c099415d94f2 0x4ce0158bd100fe 0x29943848b1b0ded 0x2dd4591877d05ee)) (q (w 0x29741a089eb1282 0xe14079416b8ae6 0x25045ba811119b2 0x38a079c34113d6) (w 0x27ac1ba894103d2 0x29fc61686bb1602 0x16a43c583410efa 0x1fa4015815d14ee)))))) (q (q (q (q (q (w 0x2a7c0b540e38ae6 0x3c3be80d70f16 0x1fa40ae80e300fe 0x1aec07940e38056) (w 0x180453f85e10f16 0x179c5398a8314ee 0x1c3c079416b81ae 0x1e2c52e899914ca)) (q (w 0x3c1c588670002 0x193c1a6816b00fe 0x185c2f387e902ba 0x4c06b84eb0efa) (w 0x15cc015811501c6 0xe844da894081af 0x5c02086b101c2 0x1e2c29d815d1502))) (q (q (w 0x35dc3be8a7f0e3e 0x11fc2dd80c713fa 0x4cc06b802b022a 0x2ec76b40e38fd2) (w 0x2ec07185728177 0x45423f80d70fd2 0x16205dc1330056 0x25cc00b83391cfa)) (q (w 0x1e2c4cc833f0e3e 0x1df400c81b50366 0x27f405d807f001e 0x45423f87e902ba) (w 0x4cc01580d70a76 0x2d43be8e288033 0x14ec0ae80db0652 0x33430985bb0266)))) (q (q (q (w 0x1d1407d87b70052 0x45423f80d70026 0xac32787e90c02 0x1cec0cb40598032) (w 0x1fa402c8a808177 0x35c00c80130176 0xac08a847f0266 0xce473e83e680b3)) (q (w 0x1fc007877d17be 0x3ec05d878b00b2 0x6430b80130e8a 0x1fa40ae813301ae) (w 0x1dfc08a847f0056 0x9440784d48027 0x660b98175029a 0x2b72012c0130dfd))) (q (q (w 0x99c53840598c3e 0x4c65f40bb961e 0x35e16a8086819b 0x38e29a87230eb5) (w 0xd2a079c0131b25 0x4c69b41338026 0x5e60098cc282d7 0x34ea0c7c3890731)) (q (w 0x68c4c641978026 0x6d43ee833713b2 0x5e4012802b035a 0x67e07981970026) (w 0x6cc4d983a506c9 0x6cc33483328343 0x68e01280130056 0x27ac4a488350341))))) (q (q (q (q (w 0x4c01585b30682 0x3cc3c58179004a 0x2d2c02f41a18fba 0xc8c681843118a6) (w 0x366416a824c837f 0x19840ee81bf0636 0x7458382310956 0xccc170803b045a)) (q (w 0x3cc3c5816b01b6 0x26cc0728b0f0b66 0x263403983110366 0x3340cf8029036a) (w 0x6840bc80130056 0x1f740d08315004a 0x3ce36381a281b7 0x4141e480d90c35))) (q (q (w 0x193c0d98b5b1366 0x16cc01283e10056 0x67e009878b02f2 0x1844d980d919a5) (w 0x84411d81b3006e 0xb840cf8a71069e 0x334012802b0766 0xd040bc85b301b6)) (q (w 0x1e2c07980130f16 0x2e9a01bc7dd02f2 0x7cc49a824f03ca 0xcdc0828dfd1d76) (w 0x35a079c0730b66 0x29c401d823b141e 0x27640da898d01e6 0xac01480e5035a)))) (q (q (q (w 0x36c1d981790026 0x9412180cd05c2 0x2b72014c7dd006e 0x6cc4d98135062a) (w 0x1040bc86c700ee 0xdc3c5802b0052 0xa63ee8013004a 0x1f7401bcc0113b1)) (q (w 0x65c0d6816b0b5a 0xac00987e500d2 0x336012802908c2 0x1f744ec83ed1365) (w 0x33402a847f0b42 0x6b43f28069032e 0x94009802b0366 0x26ca066c02908c2))) (q (q (w 0xf843278b5b0086 0x1a40cb816b0b5a 0xa423080130fca 0x1f74012802b0366) (w 0x3341168d068087 0x10e3ee80430026 0x10c3a0844d0af5 0x9405a82e11d3e)) (q (w 0x16ec0098cbf0a76 0x1a6014802b0266 0x1440da8d3d0109 0x1a402186d30a3a) (w 0x32fc099853b0b76 0x9401480130056 0x1543ee80e4804b 0x4c01480cd004a))))))) (q (q (q (q (q (q (w 0xa2c12b40138056 0x49c1914025850e 0xa014c247041e 0x2e00a800b0022) (w 0x4616f808304ad 0x24ca00ac40b0535 0x199a015c2f30a96 0xe0c65b404385d6)) (q (w 0x10ac20b80f480d3 0x125402d808109b2 0x16dc2268dc70936 0x399a02dc00b0832) (w 0x82446040858756 0xed401e8680819b 0x3c0a01ec71d03c2 0x2c1420281c70756))) (q (q (w 0x38437b8d5b060a 0xd4c3d640d79756 0x3960058f5081b7 0x3ce0e782f51251) (w 0x1afc07ac7831609 0x4ce273829c824f 0x2bba09ac7ef0add 0x4d4420416b8e1e)) (q (w 0x2b220bcc1350bd2 0x73c44d8b050836 0xf8c4508405113e 0x262c0bf82c909d2) (w 0x1c7c29a81b106ea 0x275c4b683bd1762 0xcec0d380c703f2 0x1c3c673417f81c2)))) (q (q (q (w 0x5fe0bf85bb1592 0x2b2400a882d026d 0x21408d869f160a 0xe5c4c580bf13ce) (w 0x2ec438f85350362 0xcec06381f912da 0x6c44c540158016 0xf12042c33b026e)) (q (w 0x69c00680a508a6 0x5640d882710d0a 0x2c34055872100ea 0xdd435282d70f9e) (w 0x21441680d70536 0x2b243be8b050816 0x5fc00a858d0b76 0x2f5c00ac00b0676))) (q (q (w 0x5e43f78af90bce 0x1d609a85e9026a 0x296564870f1609 0x2b6a08dccef06ad) (w 0x1dfc716877d014a 0x2ac190858119fe 0x4ec11583e2814b 0x2eac419889d060a)) (q (w 0x414444888f1666 0x6dc0528a6f17f2 0xef419d82510caa 0x1fb458e82d70236) (w 0x17a4055838113ae 0xf8432189b101b2 0xb8c09089e6814b 0xb5c18480a5036e))))) (q (q (q (q (w 0x1fb458e85350e3e 0x190432180ab0bd2 0x339c59040a587c2 0x2b6c56485ff0e1e) (w 0x1fbc57c85b50b76 0x46e09a80751362 0x81406381f90019 0x46c090c5e9018f)) (q (w 0x1fbc57c8075014a 0x48208dc5e7026a 0x1fbc57c8075014a 0x5ba090c5e7026a) (w 0xa6405c823f011a 0x2361c081930136 0x2c343c980ed0089 0x51c0b8869f0766))) (q (q (w 0xef431d83e3011a 0x22ec423889f0e8e 0x1504030840b1232 0x202c09b898b05c6) (w 0x232427580671ada 0x4fc0a2806f06da 0xe0459080d7105a 0x2c54558833b01b2)) (q (w 0x4dc4c581ab13ae 0x35c3be882d160a 0x17b42fe85ff1642 0x16d42dd8adb1592) (w 0xe0408d81210b1a 0x2be403a89b10676 0x4d45eb81350fde 0x1dd43bc8dd0808b)))) (q (q (q (w 0x29f42f98a8a80cf 0x23617c821680eb 0x26e02c85f302d5 0x1d43bb8239011a) (w 0x1143ba80670aa6 0x1d453c40678e8e 0x2e62dc8ca880eb 0x2e42f9877700b1)) (q (w 0x1663a382390b72 0x164567870f1725 0x1dd403a87470472 0x16602280670b72) (w 0xc400481690305 0x83c12b80870066 0xc8c132839f0506 0x29c4004c1af09ee))) (q (q (w 0x69465485f3006e 0xb8402585e70482 0x22018c35b05f2 0xafc444400985c2) (w 0xde531832d17f2 0x269c0d289cb0012 0x2b3c0f58aef0bfe 0xd6c3bb803115e2)) (q (w 0x1d411c805905f2 0x16e42df857d0eea 0x1142f380670b1a 0x9ba004c7470096) (w 0x22045998c8f0392 0xc60fd879310f6 0x8e46e887770135 0x9f202cc74700ea)))))) (q (q (q (q (q (w 0x157c0ea836d124a 0x2dd459187a9027a 0x27d446188bb106a 0x1a940d7898d00e6) (w 0x2c3c583823113b2 0x17cc0d28359156a 0x8e402582410be2 0x291c09e409b8e8e)) (q (w 0x1f0a05cc82d1176 0x93c3ab875f0412 0x1ea40ed81c70e12 0x260403980b91646) (w 0x1a9417c82e1035e 0x2bbc205804b15e2 0x1d1c11c835b0eee 0x269c0d289cb006e))) (q (q (w 0x7ac57783190bfe 0x1ddc6e8809b15e2 0x1dd403a823900b2 0x1de4033858d0b7e) (w 0x12c02287470012 0x243ba8e188013 0x26004877508ba 0x33da01bc3870735)) (q (w 0x16619e892900ee 0x19e168834f1bbd 0xbfa04dc15f13ad 0x222409c8bab02da) (w 0x1e5c5fc81050792 0x67205cc0d905d6 0xd3c1df40d78012 0x6944eb828d14de)))) (q (q (q (w 0x2c04483a305c2 0x9c40ad896c81db 0x1a7c5868ddd0d9e 0x20b459189b50fb2) (w 0x29bc0d7898b1a3e 0x2b240d289d7051a 0x3b419e81cf0a36 0x7045c78709160a)) (q (w 0x179c06b80891df6 0x26c41d180e10ec2 0x2be43bf8adb0bea 0x2c02280091512) (w 0x260048af9173a 0x3e03f800f14dd 0x338a03fc40d0439 0x3b654480d7801e))) (q (q (w 0x46e58e8009008a 0x4a41e6834f07e9 0x1794064816306de 0x14d44b68d2b1d56) (w 0x16d40d6865f03f2 0x179c4d885ff15b6 0xb84004800f1642 0x6cc08d80451512)) (q (w 0x3260228a890012 0x2d743ed83cb00a5 0x2f2c4ad88051aa2 0x15440e9882b05da) (w 0x3643d78cd5028a 0x962029c7930712 0xd8441688051646 0x3ec136813b0243))))) (q (q (q (q (w 0x38c25584f707ea 0x2c33084c30e5e 0x19d42328b5c8253 0x20b44158b231796) (w 0x162209bc6a50cc2 0x3ec09cce751a2e 0x1f0409481370276 0x2e4537834f00a6)) (q (w 0x18841708ab1162a 0x275c2f780d90986 0x16d40da8c370c86 0x2c844d885ff15b6) (w 0x1a943c98461001e 0x2ac0ff8b05161a 0x2a2408d80090192 0x48409e4053808a))) (q (q (w 0x13dc1fa80fb04da 0x130c39780e30956 0xc7a071c00b0cc2 0x35443ed81f3075e) (w 0x1e4c4158bcb12b6 0x38e3d780e3027a 0x1a2c0a4804d1019 0x21345e58191032a)) (q (w 0x96448a890b0faa 0x1e4c3998805095a 0x28427c404d8cc2 0x11ac23283cb172e) (w 0x258c12c86750fb6 0x246448e81ed1646 0xd84071804d1aa2 0x1c8c0f9820904e2)))) (q (q (q (w 0xcc274824d0e12 0xfc21286ab0072 0x4e407d8cff0036 0x14c193832d14de) (w 0x2c343c986610d4a 0x1ebc1708ab1162a 0x2c1429a84c30c42 0x17bc06c80ab03fe)) (q (w 0x262c064864313ae 0x2b6c2da81b5186e 0x3c59089b10bfe 0x179c08d80451512) (w 0x13600584610012 0x2c1a782111f29 0x29bc19680b880a7 0xecc3af872300a6))) (q (q (w 0x2a2417089b1009a 0x190c4eb8621008a 0x46c06480ab0a6a 0x11454481b30012) (w 0x173c56d404d8012 0x14e0078b2100aa 0x48c0e788ab1431 0x11543c18657160a)) (q (w 0xcf40078b21161a 0x2862da81f91362 0x4ec35f84351059 0x34ac3c180fb160a) (w 0x3645648077067a 0xba064c5b51362 0x40c103808f081e 0x2174440813b01fa)))))))) (q (q (q (q (q (q (q (w 0x73c21a8bc9105a 0x1e0c05c8127160a 0x28434180c90c42 0x6b40da89d71316) (w 0x3641c48adb0b6a 0x2ac42f389b10bfe 0x1dc19e800f1642 0x46c0298ac9009a)) (q (w 0x6cc00480451512 0xbe00480451512 0x1364c785ff138d 0x6cc68785ff025d) (w 0xbc3ba877901f2 0x15e401740538012 0x14e0298f7b0012 0x1de44cd85ff14f1))) (q (q (w 0x11940948f5c8143 0x33541a882b910f6 0x297c07983551792 0x1e4c1c485ef039e) (w 0x268c56880f10d66 0x1043bb83951522 0x1d1c11c846111c6 0x190c02681b5011a)) (q (w 0x1dd407c8edb0cbe 0x3429a81b30ef2 0x14c2de81ef0266 0x1362f3802f0012) (w 0x3e402685ff0bc5 0x8e40d984610eea 0x16f43bb8747011a 0x136004802f00a6)))) (q (q (q (w 0x2fe42aa8f231111 0x29e41a98a571802 0x1e4c17c87790f5a 0x8f205cc04b1502) (w 0x1d5415c8709022e 0x15ea064c1cf09b6 0xabc1928e9f0b02 0x32437a82b3056a)) (q (w 0x178407086e90193 0x1c452b877914f2 0x2e402082010d4e 0x2843d781b112ea) (w 0x26fc330877501f2 0x190c0268a8114fe 0x4cc00685350cbe 0x14c3a3877703de))) (q (q (w 0x24017804b0b7a 0x4fa004c0450bce 0x240c3948835000a 0xbe2d3832d01b2) (w 0x2ccc720802d18b9 0xb62a583851756 0xeec6b9864700b5 0x6a44c540459bf2)) (q (w 0x1f5c48186510a32 0xcb409f861b106a 0x13606c815f13ae 0x14e206806f13bd) (w 0x15ac02980050099 0xcb45588b150012 0xf041e3802c809b 0x2ecc5fe882d1056))))) (q (q (q (q (w 0x36475b813f0c36 0xb63cd832d05d6 0xb4002809519cd 0x242b5877f15b6) (w 0x2e744d88ab1162a 0x16e3bf8b9c80a7 0xfd2029c0530ec2 0xf4c050c31d019a)) (q (w 0x2e6005834f024a 0x286005834f0141 0x22413b853708a9 0x2c12066c00b0956) (w 0x9341d581c70256 0x33fc104807d04aa 0x3341fa80a11182 0x2c3457c8ac90b9a))) (q (q (w 0x2e40dc877f15b6 0x1f6005834f05c2 0xb7410484ab1e89 0x2d429f808300ba) (w 0x1f4005834f05c2 0x2e7417080b90372 0x2be4586805314de 0x240ce89b101b2)) (q (w 0x1dfc0268ada80a7 0x1e5c57c8ac91c72 0x13617080b914de 0x19444bb85111315) (w 0x1f5c1c2854907b2 0xc4c5fe84050822 0x2540028eb70c36 0x1d843be802f160a)))) (q (q (q (w 0x134226804515b6 0x29bc175832d0f2e 0x2c54004856b0172 0x36457c82e11562) (w 0xbe0ce80531362 0x93c0dc807903cd 0xb841a782110476 0x1dfc3b040458766)) (q (w 0x275c0228a6f02be 0x26c406c8af9005e 0x2be45ce819d00a6 0x2102022c1a5005f) (w 0x169c5c8404d81c2 0x134022809a80a7 0xc8a022caf900a6 0x77c67f8003041e))) (q (q (w 0x6040bd829110b2 0x12ac044872102fa 0x114537834f07ea 0xbc0ce82e10746) (w 0x2be46f681bd0016 0x2dd46258ec8805f 0x3dc53740459756 0x80c14a82eb03e6)) (q (w 0x20c4647877d160a 0x39ca026c077028a 0x5cc0ba81cd029a 0x2eac47c883d19aa) (w 0x17606c8145105a 0xd8c13486030ac1 0xde43be8b050d7e 0x144c286851900ba)))))) (q (q (q (q (q (w 0x1344eb862d0ca2 0x1d1c5588b150012 0x240c4188c8f105a 0x36403b8145106a) (w 0x1365648b9d0f6e 0x624278876316a1 0x2f040b987bb0aba 0x3641828883102e)) (q (w 0x24441ce867a80bb 0x238426484c51032 0x73c3dd88c911ca 0xaa203cc045105a) (w 0x1c5c0568233044e 0x1e425084f10146 0x1741c28da10796 0x202c31686510a42))) (q (q (w 0x35fc6b688d7124a 0x262c03281a913ae 0x368c5728d1f028a 0x11441688fd12be) (w 0x2b6c3be8b05039e 0x2c5400487b70efe 0x118406c87471562 0x6744d88a89009a)) (q (w 0x2e7457c802f067a 0x14c57c811915f2 0xb14058404d95f2 0x23c09d836d030e) (w 0x2e72029c14b00e2 0x262a026caf9009a 0x1144168d1f035e 0x2a24004877d160a)))) (q (q (q (w 0x16c56d80e10ec2 0x2be4017833d009a 0x2be408c8af9173a 0xcb461f8ea6805f) (w 0x1fa022c38901b2 0xba026c40d014e 0x294202dcb1d01da 0x303c006405d8c86)) (q (w 0xf52006c5bb0e8a 0x2c03140658016 0x1e6005830680c7 0xea03ec00b017d) (w 0x2c129403b8016 0x1fe038813a8017 0x2d92022c1050089 0x21ec599864f17f2))) (q (q (w 0x3c59082eb169e 0x3414196802f1512 0x3baa044c02f1512 0x1d7a04ac3b30422) (w 0x26e09c87230766 0x17c23b88b71e49 0x1f2438486730cde 0x2eac59d8c7d060a)) (q (w 0x4ec582882d1062 0x36bc07d84310f06 0x2b2417080091a56 0x6cc4d8838901b2) (w 0x30dc2da800f1642 0xbc544805b036a 0x10dc28788768143 0x244670895d0147))))) (q (q (q (q (w 0x5d43ea83cb031a 0x2eac035809f02e6 0x20b441a8c9d107a 0x29e1c480d90276) (w 0x29c07d809b09ed 0x195c3c184c3160a 0x30dc05086210156 0x6b40da89d71316)) (q (w 0x2ac458a80090b6a 0x26c41a78ac905c2 0x16c0448a6f0366 0x2a240078b210f5e) (w 0x20b41d2409b805e 0x26c56d8ed50222 0xe2406c8ac90012 0x3c59081b31362))) (q (q (w 0xbc54481b51316 0x2743e986868137 0x253c1d7884d1796 0x1f2413983f512b2) (w 0x17c384837d0262 0x1984352865f095e 0x2c34395845b0f26 0x6c3c18095160a)) (q (w 0x3aac6f080fb0862 0x2ac458a8d2b1b5e 0x262c0d989b11592 0x1ebc170834f036a) (w 0x6b44eb800f1642 0x28c405405f8b6a 0x5240488bdb19c2 0x1f541e183cb031a)))) (q (q (q (w 0x1ac04f817302ea 0x20b441a8c9d107a 0x23ac1b3406b8712 0x1f244a789551796) (w 0x13a4126870903e6 0x1aac21280390066 0x19843528cff007e 0x2458681390f26)) (q (w 0x1ebc4d883891592 0x21a019c02f0b6a 0x16d411d8b95012a 0x3ec035813c8073) (w 0x2c1401c81390066 0x2ac32b87830986 0x16d402f862107d2 0x2b245588b150012))) (q (q (w 0x3c590838901b2 0xd3c0da898b186e 0x275c0d989b105c2 0x224537809b035a) (w 0xce0178a8900b6 0xc0c2b1808b0f91 0x1dc45d58b751676 0xe609e8c97105a)) (q (w 0xa243408deb04ad 0x3ec27b803d0e3a 0xb840ff83ab0072 0x19bc1814039869e) (w 0x143c3ed847d0eca 0xdb462f88c90e6e 0x62c04780910126 0x7f43e4814b0312))))))) (q (q (q (q (q (q (w 0x255c09e817302ea 0x2064421895b18fa 0x236c4708bc1106a 0x2c1466c840b11ca) (w 0xcc56d8ed50072 0x243d781ad13ae 0x3645648ab1162a 0x30dc0078b210712)) (q (w 0x6cc4d881b51316 0x2a2402d808914de 0xcb42cb4033805e 0x3c5908a6f05d6) (w 0x26c4384805515b6 0xb8405a8e9f0366 0xbc544805b0066 0x95c6de85228073))) (q (q (w 0xf605a80030102 0x8d408f82cb09ed 0xe41a78047007a 0xb8401985bb016a) (w 0xce0178a8900b6 0xc3c1e5863b0139 0x534047809305ce 0x5d401b82450f92)) (q (w 0x2eac59d884502e6 0x4ec416882b107a 0xe63d7838901b2 0x5cc0ba80af00a5) (w 0x220c4128833102e 0x73c1aa8bc91102 0xfe1c480d900ee 0x6cc4c589b101ea)))) (q (q (q (w 0x240d681b513ae 0x3c5908ab1162a 0xcc19e802f1512 0x20b41ee40479592) (w 0x241c480538222 0xbc544800f1642 0x2b6c0708ed5067a 0x34140198ac9008e)) (q (w 0x2db2023c02f1512 0x4140c7879b16de 0x3ec038803880bf 0x1c6c0da800d1316) (w 0x2ac458a80091432 0x33c332853b0e8e 0xcf40d689d70e82 0x2a240078b210066))) (q (q (w 0x11c02d86df005e 0x1847008b0c8073 0x23d2022c04500be 0x19843c98805004e) (w 0x13da013c9290d4e 0x3a7c67f82cb07e6 0x11341d8851d1c52 0x1c4c3888027161a)) (q (w 0x243d787c90e12 0x1542308ab1162a 0x26c41c4853b0b76 0x29bc582800f1642) (w 0x7f40a58149008a 0x205c4ac817302ea 0x220c40c8bcb1222 0x73c5e4887b1102))))) (q (q (q (q (w 0x26c41c48039160a 0xcf40078b210012 0x275c29d85bb0066 0x38402d8a89035a) (w 0xbc023805515b6 0xce0178a890366 0x1f8c019403997ae 0xcc3be85e8808b)) (q (w 0x13543528dac808f 0x141c027881f161a 0xb8c53782ef038e 0x98c774830502ea) (w 0x18461b806f00e6 0x355c40c88431222 0x336420588e511c2 0x2b2419d8ab1084e))) (q (q (w 0x2c82027c38101b2 0x13c5c88045808a 0x244d88047160a 0x212027c0390066) (w 0x3b54070840b1a12 0xbc004877f15b6 0x11c58285e90066 0x11e5648033009e)) (q (w 0x2b2456d8ed500a5 0x2940638bd6809f 0xbc2da80330c1e 0x3641c0804f008a) (w 0xcc19d80091362 0x5456d4047808e 0xbc30b80390efe 0xcc2f480470066)))) (q (q (q (w 0x13e22681d0808f 0x33c33580a51dad 0xe4019802f008e 0x185c00a4045808a) (w 0xe402a8adb0066 0x17a40178047008a 0x52401340158066 0x5d4140814d0296)) (q (w 0x244440b87d902e6 0x220444184111796 0x39c18280f310f6 0x140164027839e) (w 0xb63ba8014800b 0x16f47b2802f9c32 0x1a32019c02d002a 0x36ec328854b087a))) (q (q (w 0x2dd463e89030aba 0x101c4168831106a 0x13403b8d57028a 0x163c3b68de68073) (w 0x14345ba8bcb0aba 0xe4231882d1056 0x1e4c03b8d57028a 0x11667c85628073)) (q (w 0x22443c981fb0495 0x4242c740479032 0x2b3c18c8e54809b 0x1de400a405382ae) (w 0xbc016844a80b7 0x914720405f802a 0xbac196802b053e 0x2f2c07087af0f26)))))) (q (q (q (q (q (w 0x23241b6813c8057 0x5cc00c814d00e6 0x6cc4ea89af0712 0x3dec5888aad00ba) (w 0x38dc0ea802b14da 0xc345fb81db04b2 0x210c5e58c7d1222 0x238444888351032)) (q (w 0x102c2b188e511b6 0x1ddc58186a50cc2 0x2b643c980e10b56 0x2c2c57b8aad1622) (w 0xcc025800900be 0x54017802d03d6 0x6600a80d500b6 0x7ec47289210759))) (q (q (w 0x3112016c793008e 0x3fc0fa40338222 0x1cd402182450582 0x7ec0168031079e) (w 0x1e4c03b833d05d6 0xb2018c5ab01c2 0x457f8ad10b4e 0x50c00a402d8616)) (q (w 0x15bc00c8461018a 0x364200cc02f002a 0x26ca017c04b0eea 0x3a44ec81a5000a) (w 0x19843bc8add051a 0x2c642d7832d0d4a 0x15ac5658a8b160e 0x1dd4185800105d6)))) (q (q (q (w 0x243f08777005e 0x6ec3284005802a 0x2dd448888fd03b6 0x20a42d18e0511c2) (w 0x29c45838add01c2 0x2343ba87790b1a 0xb1c17c835b05c2 0x1f843a3802300da)) (q (w 0x5400c8777000a 0x74c01540058012 0x307c448802b9032 0x239446d88e101d2) (w 0x1a9419680e10816 0x2bcc56780530cc2 0x1de42de8aef15e2 0x1d1c025808d0472))) (q (q (w 0xbe185800105d6 0x239446d802b11c1 0xafc2b185711112 0x16ac0708c2d01d2) (w 0x1984352877914f2 0x2a045418a7f065a 0xbac000802f14ee 0x7ac3bb804b0616)) (q (w 0xaac4ed402b8eea 0x76c0e38709049e 0x102c47089111e12 0x2bc456780530d4a) (w 0x8e43bc85bd15de 0x12c1ad82e1011a 0x295a017c2f90e8e 0xac01784a301b6))))) (q (q (q (q (w 0x242b58777000a 0x1600a801905f2 0xae127805704ad 0xbe57e870f15a5) (w 0x1ccc02640438096 0x11c01683cf11ca 0x2bfc568807701c2 0xc2c000832b05d6)) (q (w 0x802016c79b03f6 0xb601680478656 0x2b4419e80e10071 0x323c14a4039953a) (w 0x103c13a8831097e 0x33546e681450406 0x1dc19e81cf00b2 0xdb42048db2809b))) (q (q (w 0x30742388c2b0fb2 0x23f441a88631646 0x18b428c86511206 0x6940d789c712fa) (w 0x1d1c02680dd1db6 0x2a4419e8661039e 0x219c01c87e10e1e 0xb201cc7470472)) (q (w 0x8e43bb80430d66 0xb63bc84670e8e 0x1ddc02186b30071 0x15ac3bc8467005a) (w 0x1d1c11c80050012 0x2bba016c0150032 0xc4568401f803e 0x43ba80f915fe)))) (q (q (q (w 0x10c185801f008e 0x2bba00fc7470472 0xfc7824031845e 0x1740d989c71346) (w 0xcf45488ad114be 0x15ac43387470472 0xe2401940398b7a 0x16ac07081b30bc6)) (q (w 0xc43ba80f90072 0x8e419e8077003e 0x1b743bc869f0e8e 0xe43878a648067) (w 0x1dd407c801f1826 0x10c01886b30b7a 0x1de43a382390eee 0x54004802d0066))) (q (q (w 0x178200fc0050032 0x5400f87770ef2 0x4d400a4005800a 0x1f840114005800a) (w 0x118400a80190e8e 0x184704401f800a 0x3754291810517f2 0x1c2426f82eb1626)) (q (w 0x1ebc1a9801714ae 0x1dd4096853b0046 0x12c2df86e90eee 0x29e40708d2d064e) (w 0x1d1c230823900aa 0x1a40134017819e 0x322013ca731336 0x18544ba8ed700e2))))))))) (q (q (q (q (q (q (q (w 0x398c4df80270362 0x33c00b821f0d4e 0x29fc096832701c2 0x14ec3bb8d2d14f2) (w 0x2a0400f8a7d00aa 0x12c00480210046 0x8e42df86e90eea 0x643a3800508c2)) (q (w 0x1600a8135002a 0x30dc09e400984be 0x2406b8af8802b 0x2baa00bca89163a) (w 0x5a00cc00515ce 0x34200bcb1d0fda 0x2f45b2401f81b2 0x9e0028aeb030a))) (q (q (w 0x262a016cb1703ad 0x2c141f282e506e6 0x23943848155106a 0x2ac406983910712) (w 0x3c5908017162a 0x2bac2ca854701c2 0xe2400f4031800a 0x5445e882a803f)) (q (w 0x6cc0da89b101b2 0x9c4eb8107161a 0x2457c800515d6 0x53a019ca891592) (w 0x24b439c825b054e 0x32ac3ed810f106e 0x23bc4b3819b0c62 0x223c448882b1096)))) (q (q (q (w 0xf245fc843314b2 0x41c1968b45003e 0x21a01cc6390f5e 0x6d412780351a7a) (w 0x29bc1a782110476 0x1a0c1d987950072 0x1457582e10066 0x5c01389d70e8e)) (q (w 0x2457c800f1642 0x3a02019cac91512 0x41c06c83890c72 0x14575802713ae) (w 0x2457c800f1642 0xce019833d1512 0x26c454480090c49 0x7c68240338066))) (q (q (w 0x2bac01389d7020e 0x2be40078b21000a 0xffa01aca890012 0x361c3ed403f8a8e) (w 0xfd403083af027a 0x10643968131004a 0x2b6c3c185c11172 0x41c3d78639007e)) (q (w 0x2bac630800f1642 0x3a7c384834f000a 0x14ec05a875d0e5e 0x26c406c82e10066) (w 0xd453780170366 0x275c0048af91512 0x2e6c5824025804e 0x2b6c41687831756))))) (q (q (q (q (w 0x1457580311e5a 0x3c590802713ae 0xcc544800915f2 0x96012833d161a) (w 0x1f6c3e283cb12b9 0x37c01b8245100a 0x23bc41a881912ca 0x3bd42fd85eb11e2)) (q (w 0x41c3d78639171a 0xc607085470216 0x2457c80251a09 0xa2c0f840259512) (w 0x84404a8783049e 0x29bc7408adb069e 0x36400f8389007e 0x3c59087af020e))) (q (q (w 0x2bac01389d70c72 0xb8474f8709000a 0xcc23080250762 0x5c544800915f2) (w 0x2457c8a891a0a 0x3641c48e80803f 0x7c19e8d05020e 0x2bac01389d70c72)) (q (w 0x2be40078b21000a 0x35e200fca890012 0x98437a85050aca 0x3c45c84190e5a) (w 0x165456d87830b1a 0x14ec170875d1d3e 0x2d4544800915f2 0x2bac00f8225002e)))) (q (q (q (w 0x8441274025800a 0xa2c5228a6f069e 0x35e432684b30e5a 0x3a7c01280c3116e) (w 0x9c4eb80b505c2 0x26c41c480d90f06 0x5c2ca8adb0366 0x14575801f044a)) (q (w 0x2457c800f1642 0x6d44c540179512 0x220c012c83300fe 0x5c19e81cf1792) (w 0x6cc58289b101b2 0x7c2ca8adb0f06 0x2457c800f1642 0x2a2401389d7020e))) (q (q (w 0x62004c00515d6 0x299a004c0090fc6 0x2200bc04b021a 0x38647b240198eea) (w 0xa4c587401f8032 0xcf403b847a804f 0x141d38ae88067 0x15e400f40358012)) (q (w 0x166400440438012 0x8dc0838d6a808f 0x2a1c3bc8ad90bfe 0x15e40238b0b018a) (w 0x2402580d9006a 0x15e40044035803e 0x11e023801e809b 0xd601a87e30085)))))) (q (q (q (q (q (w 0x166a029c5c70431 0x1f7c4d940578efe 0xd44d7800500ae 0x15e3bb8096806b) (w 0x2fca02cc7790011 0x16543a1405b81c2 0x1f8c0d98a8680bb 0xd4021801f008e)) (q (w 0x240028bfe803f 0x1cc0dd8044806b 0x1a941c481510bfe 0x2b844d2897f0816) (w 0x17243bb81b3036a 0x23417084610b56 0x2b8c3a38a7b0472 0x154c00281990096))) (q (q (w 0x7c17c803501c2 0x140cc87e30012 0x58411c40438012 0x2400f874714f6) (w 0x10c01a8553000a 0x2400281990fc6 0x10e1a98e86806b 0x11840e282c70011)) (q (w 0x8c0028009003e 0x304004801f0e8e 0x6944d540238012 0x12c01c8027139e) (w 0x1edc00f87470012 0x9e01a859f0f2a 0x11e1c487e11aa5 0xa3c06c87e1065d)))) (q (q (q (w 0x9c21c8b45008e 0x10c78f80350b3e 0x2400f82f908c2 0x3c7a013cf85000a) (w 0x11840218027065a 0x2400f82f9000a 0x9c11c8f84804f 0x8c004801f0e8e)) (q (w 0x271c1af828e804f 0x167c1968b45008e 0xd40258ad30872 0x2400f87470472) (w 0x14c2e1805714be 0x7c0048005011a 0x2401180270586 0x3de4023828e8047))) (q (q (w 0x165407081d7065a 0x18e42e88b8c8087 0x75c0d689bd193e 0x142a9808d0b92) (w 0x10c3a3823908c2 0x10e01a801f0012 0x102c35280731a31 0x26a44b484390cc2)) (q (w 0x1c2401f85951356 0x6cc3bb81b50d3a 0xbe402587af0086 0xb8401a859503ae) (w 0x154c04685c906b6 0x1d1c11c8461000a 0x375201fc009003e 0x75c52b82eb1942))))) (q (q (q (q (w 0x3de416680350b2a 0xd42ca8a57059a 0x10e0138023007e 0x238421c8b411e35) (w 0x29dc33086a511b6 0x34b453f8c2d1a22 0x10c18583530eee 0xfc5398a81004e)) (q (w 0x151c00f80090096 0xd4011859501c2 0x243f786908047 0x1f8c01140278046) (w 0xfc0268026807f 0xd415b8022804f 0x1dd405d4023804e 0xd401180090096))) (q (q (w 0x12ec1f540278fc2 0x2a0452b810d005a 0x2402580270472 0x8c01a801f0e8e) (w 0xe40898d52804f 0x2a04533801705d6 0x3e1c19e801f0e8e 0x6405d80770b3e)) (q (w 0x240258035004e 0x18e479940178046 0x1dc2cf833d164a 0x8c44b82670872) (w 0x5c1338a57006a 0x5e01380350046 0x29dc10f8d2d14f9 0x2401380170472)))) (q (q (q (w 0x5e011801f0e8e 0x5c00cc1350011 0xc741e9864a802f 0x189c2cf8b2501f6) (w 0x172c0f98439164e 0x1ddc709833d00ee 0x8c00b800906a2 0x1ddc0174027806a)) (q (w 0xb601180090096 0x9c53c807500b5 0x2401684390eea 0x1fbc3278059006a) (w 0x16451d8a78804f 0x1d1c0138239006a 0x9e3f78009003e 0xbe05b815d0429))) (q (q (w 0x2014256870118e9 0x91401b83a909de 0x20ac5d58b2d1796 0xcf40198145105a) (w 0x203421c86b300ee 0x151c19e810b081a 0x17420381770202 0x38402e83f901c2)) (q (w 0x24230802d00ae 0xbc54280170046 0x1640028035004e 0x5540d38068802f) (w 0x3843bb89bf14fe 0x29cc53c8a7d0062 0x5c11c80211502 0xcf400f87470096))))))) (q (q (q (q (q (q (w 0x2a143ca80090046 0x1401a8027005e 0x8e453c400580b2 0x24002859f0b2a) (w 0x16401a801f0e8e 0x1d72002c0130032 0x8241ed400985c2 0x5e48b80490642)) (q (w 0x15ca00cc00514a5 0x14116401f800a 0x8e0098a888043 0xc42013c0050435) (w 0x14111402d800a 0xce00282288063 0xc5201ac0050691 0x1413f4037800a))) (q (q (w 0xfe00282ac8073 0x2e7a021c0050575 0x1416a4047800a 0x13600282fc8093) (w 0x3aa029c00502a5 0x140774057800a 0x16e002824280b3 0x78a02ec00500f1)) (q (w 0x14123405f800a 0x1ae00281dc80d3 0xa200ec0050039 0x1401d4029800a) (w 0xee0098b1c800b 0x93a02cc0590005 0xb84004802b0566 0xf246b7402b80b6)))) (q (q (q (w 0xee00c803a80db 0x2b6a037c1eb1641 0x6458640718032 0xc013806480e7) (w 0x1a409280530642 0x16c1b840278052 0x19603d820b00a7 0x1ac02f84f50005)) (q (w 0x14a035c02900b6 0x162029c07b0426 0x50424c405780ae 0x1ec227805300ca) (w 0x8405a82e1000e 0x17c0548098800f 0x443ae80070ebe 0x16c05a80830a7e))) (q (q (w 0x7c12e401185c2 0x6458240538032 0x10a02cc0210026 0x2202dc0130fc6) (w 0x72004c53b016a 0xca00ec03107be 0xc03e805f0072 0x5a018c057007a)) (q (w 0xc602b8031023e 0x16ec369804f00c5 0x1a401840398a76 0xc602985bb0052) (w 0x27a031c0130085 0x11343108b0d062e 0x15ec76b84c30862 0x1cbc4c5837d0e5a))))) (q (q (q (q (w 0x24008801d1d3e 0x1e5c3db82e1016a 0x16ec58a830b0002 0x6cc4d885ff0a76) (w 0x275c1e4805515b6 0x1960108053035a 0x11d45188025111d 0x41402a8adb0366)) (q (w 0x27a012c1ad13ae 0x4ec310898b193a 0x21d403ac4c3036a 0x11340288e2900c2) (w 0x19401280730762 0x275c2ff81050792 0x6cc0d689b108ea 0x14ec56d87e31512))) (q (q (w 0x14c23080550b76 0x8458a830b0002 0x11d42ff806c8003 0x26c401b8adb1daa) (w 0x14c0d681b313ae 0x402d8a891592 0x64009805900c6 0x962058d568003)) (q (w 0x1a467f80170005 0x14a001c02900ae 0x5e00980631eb2 0x1400480670de9) (w 0x260298039019e 0x3415882db09c9 0x14c01c853b00ba 0xda440a400d805a)))) (q (q (q (w 0x20840fb89331166 0x1f4c31d868907f6 0x16e5e587930c42 0xebc3ea8221063d) (w 0x21145e5805b013a 0x6c416882b107a 0x3407d8cff00fe 0x5940da890d1316)) (q (w 0x1f8c5448009005a 0x11d42ff87930cc2 0x16ec01c8adb161a 0x1edc029846100aa) (w 0x364d88ab10f5e 0x3b5423a85ff0049 0xdc00dc9b115b6 0x2a24012c1b5186e))) (q (q (w 0x5c0068ac90fc6 0x1640298a6f13ae 0x443380630026 0x1346a3400d8032) (w 0x40068019030a 0x27a000c0630026 0x137c310852310b6 0x17fc4c5865f0986)) (q (w 0x441be872d08ea 0x16ec29d8e9f15b6 0x2ac458a87b700aa 0xb8402989b113ae) (w 0x94564400d8042 0x1a7c170801d001a 0x1f8c54483c9020a 0x3602989d714de)))))) (q (q (q (q (q (w 0x21d423a85ff00e9 0x265c56d842f00c2 0x1542dd804f00a2 0x1afc3538ac900e6) (w 0xf243f18a89001a 0x1a7c0298a6f020a 0x26c44eb8ab1162a 0x30dc00d400d8042)) (q (w 0x6d400480371592 0xe4039401180a6 0x4435f86a71592 0x14c00687e31512) (w 0x340d68d46801b 0x18c0098053002e 0x600c800100b2 0x4009801915d5))) (q (q (w 0x400c8b1c8003 0x7c03740018026 0x7c545400d868a 0x1f8c0d9864f001a) (w 0x14c0d9802300a6 0x20d40da8014801b 0x2b242138cd911ca 0x1c423a85ff00ca)) (q (w 0x2a240078b21006e 0x1045378331020a 0x275c00689b100a6 0x566a380428023) (w 0x21cc0a685490bb9 0x145428788db0546 0x11d42ff80450ac6 0x22544c58c370816)))) (q (q (q (w 0x11c03884271126 0xdc0048035036a 0x10c3d7801507c2 0x275c4d880110616) (w 0x340098b151562 0x14c000804100b2 0x6b40098014801b 0x641c98053001a)) (q (w 0x2c34108800a801b 0x2b2402f86a50066 0xa4018800300ae 0x2a241988a6f004e) (w 0x14c02083270366 0xfc06540038d3e 0x9ac15a816707ea 0x113441785810056))) (q (q (w 0x1cb42bd8ed70966 0x1c01e8e9f06fa 0xc9c02a85bb0a76 0x104170801d13e2) (w 0x33b2003c02100a6 0x2b6c76a84750bfe 0x6d461b80371362 0x3c59080071592)) (q (w 0x29bc19881051512 0xc4eb869f00a6 0x95c02480868007 0x1ac0028009036a) (w 0xc014801505c2 0x1a7c0298041064e 0x16ec08e803c8007 0x2c3416c86a51592))))) (q (q (q (w 0x494191821101ca 0x2a241988a6f0052 0x4c0018643035a 0x4020832700b2) (w 0xe00c800d00a6 0x34b457186a51575 0x3400183930096 0x14c000832700b2)) (q (w 0x45403740018076 0x4c3f180530c9e 0x17fc72840038002 0x2b6c4eb859508ea) (w 0x6cc0d680b30026 0xdc0178d97150a 0x43ca856b0c9e 0x600c800300a6))) (w 0x87df00c5 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h63 h64 h80 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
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
  have good : Claims4 f s2687892 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3318,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z956,Z4001,Z956,Z956⟩,(R u101 (R u65 Z1692 65) 101),Z2353⟩,⟨⟨Z183,Z3568,Z183,Z183⟩,⟨(R u21 Z1086 21),Z4072,(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z1846,(R Z2590 u113 113)⟩,⟨⟨(R u12 Z516 12),Z3763,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R Z1312 u58 58),Z4143,(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R u101 Z1995 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u80 Z712 80),Z3909,(R u80 Z712 80),(R u80 Z712 80)⟩,Z1512,Z2214,(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3392,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z991,Z4021,Z991,Z991⟩,Z1753,Z2382⟩,⟨⟨Z309,Z3616,Z309,Z309⟩,⟨(R u21 Z1142 21),Z4089,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u37 Z1873 37),Z2648⟩,⟨⟨Z555,Z3792,Z555,Z555⟩,⟨(R (R Z1390 u89 89) u123 123),Z4165,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,Z2034,Z2794⟩,⟨⟨Z776,Z3949,Z776,Z776⟩,Z1541,(R u12 Z2233 12),(R u64 Z3057 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1022,Z4038,Z1022,Z1022⟩,Z1785,Z2413⟩,⟨⟨(R u1 Z420 1),Z3658,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1190,Z4107,Z1190,Z1190⟩,(R u101 (R Z1904 u69 69) 101),Z2664⟩,⟨⟨(R u12 Z589 12),Z3859,(R u12 Z589 12),(R u12 Z589 12)⟩,(R u12 Z1410 12),Z2057,(R Z2853 u127 127)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z3967,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u63 Z1566 63),Z2260,(R u64 Z3172 64)⟩⟩,⟨⟨⟨Z141,Z3514,Z141,Z141⟩,⟨(R u85 Z1060 85),Z4055,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1818,(R u57 Z2490 57)⟩,⟨⟨(R u12 Z475 12),Z3712,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1226,Z4125,Z1226,Z1226⟩,(R u101 Z1938 101),Z2686⟩,⟨⟨Z663,Z3883,Z663,Z663⟩,Z1447,(R Z2142 u58 58),(R u57 Z2920 57)⟩,⟨⟨Z922,Z3984,Z922,Z922⟩,Z1606,(R u101 Z2311 101),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,Z4007,Z967,Z967⟩,Z1724,Z2359⟩,⟨⟨(R Z192 u76 76),Z3574,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u85 Z1107 85),Z4076,(R u85 Z1107 85),(R u85 Z1107 85)⟩,Z1853,Z2616⟩,⟨⟨(R u12 Z520 12),Z3774,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R Z1335 u89 89),Z4149,(R Z1335 u89 89),(R Z1335 u89 89)⟩,Z2009,Z2753⟩,⟨⟨Z736,Z3914,Z736,Z736⟩,Z1519,(R (R Z2220 u105 105) u123 123),(R u122 Z2998 122)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1000,Z4025,Z1000,Z1000⟩,Z1760,Z2389⟩,⟨⟨(R Z352 u69 69),Z3632,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1154,Z4093,Z1154,Z1154⟩,(R u37 Z1879 37),Z2652⟩,⟨⟨(R Z559 u76 76),Z3817,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1395,Z2045,Z2799⟩,⟨⟨(R u80 Z811 80),Z3953,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1546,Z2237,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1034,Z4042,Z1034,Z1034⟩,Z1796,Z2426⟩,⟨⟨(R u65 Z443 65),Z3665,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1199,Z4111,Z1199,Z1199⟩,(R u37 Z1908 37),Z2674⟩,⟨⟨Z619,Z3864,Z619,Z619⟩,Z1416,(R u57 Z2070 57),Z2863⟩,⟨⟨Z894,Z3971,Z894,Z894⟩,(R u63 Z1572 63),(R Z2271 u76 76),(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3521,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u85 Z1065 85),Z4059,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1828,Z2547⟩,⟨⟨Z479,Z3718,Z479,Z479⟩,⟨Z1231,Z4129,Z1231,Z1231⟩,Z1957,Z2690⟩,⟨⟨(R Z670 u69 69),Z3896,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1464 21),(R Z2165 u105 105),(R u57 Z2924 57)⟩,⟨⟨Z926,Z3988,Z926,Z926⟩,(R u80 Z1638 80),Z2330,(R u64 (R u63 Z3271 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3330,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,Z4011,Z971,Z971⟩,Z1729,Z2368⟩,⟨⟨Z261,Z3579,Z261,Z261⟩,⟨Z1128,Z4081,Z1128,Z1128⟩,Z1860,Z2630⟩,⟨⟨Z528,Z3780,Z528,Z528⟩,⟨Z1364,Z4154,Z1364,Z1364⟩,Z2020,Z2770⟩,⟨⟨(R Z747 u16 16),Z3941,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1529,Z2225,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3436,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1007,Z4029,Z1007,Z1007⟩,Z1765,Z2395⟩,⟨⟨(R Z378 u16 16),Z3641,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u85 Z1166 85),Z4097,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u101 Z1890 101),Z2656⟩,⟨⟨(R Z563 u76 76),Z3830,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u12 Z1400 12),Z2049,(R u63 Z2811 63)⟩,⟨⟨(R u80 Z818 80),Z3958,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1554,(R u12 Z2242 12),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3491,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1038,Z4046,Z1038,Z1038⟩,Z1801,(R Z2457 u16 16)⟩,⟨⟨(R u12 Z462 12),Z3683,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1213,Z4116,Z1213,Z1213⟩,(R u37 Z1912 37),Z2678⟩,⟨⟨(R Z644 u5 5),Z3874,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1427,(R u57 Z2083 57),Z2897⟩,⟨⟨Z899,Z3975,Z899,Z899⟩,Z1584,(R u37 Z2278 37),(R u64 (R u63 Z3214 63) 64)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3538,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4063,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1837,Z2557⟩,⟨⟨Z503,Z3724,Z503,Z503⟩,⟨(R u57 Z1248 57),Z4134,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u37 Z1961 37),Z2694⟩,⟨⟨(R Z693 u16 16),Z3901,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u85 Z1487 85),Z2191,(R u57 Z2928 57)⟩,⟨⟨Z934,Z3993,Z934,Z934⟩,(R u80 Z1646 80),Z2340,(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3339,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z983,Z4017,Z983,Z983⟩,Z1749,Z2373⟩,⟨⟨(R Z298 u69 69),Z3603,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u21 Z1132 21),Z4085,(R u21 Z1132 21),(R u21 Z1132 21)⟩,Z1867,(R Z2643 u113 113)⟩,⟨⟨Z538,Z3786,Z538,Z538⟩,⟨Z1375,Z4158,Z1375,Z1375⟩,Z2029,Z2790⟩,⟨⟨(R u80 Z751 80),Z3945,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1537,Z2229,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3446,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1013,Z4034,Z1013,Z1013⟩,Z1773,(R u63 Z2401 63)⟩,⟨⟨Z402,Z3652,Z402,Z402⟩,⟨Z1182,Z4103,Z1182,Z1182⟩,(R u101 Z1895 101),Z2660⟩,⟨⟨(R u12 Z579 12),Z3840,(R u12 Z579 12),(R u12 Z579 12)⟩,Z1405,Z2053,Z2829⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z3963,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,(R u63 Z1560 63),Z2252,(R u64 Z3161 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1046 21),Z4051,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1813,(R u80 Z2474 80)⟩,⟨⟨(R u12 Z471 12),Z3694,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1221,Z4120,Z1221,Z1221⟩,(R u101 Z1933 101),Z2682⟩,⟨⟨Z651,Z3879,Z651,Z651⟩,Z1435,Z2135,Z2908⟩,⟨⟨Z906,Z3979,Z906,Z906⟩,(R Z1602 u127 127),(R u37 Z2291 37),(R u63 Z3231 63)⟩⟩,⟨⟨⟨Z173,Z3560,Z173,Z173⟩,⟨(R u21 Z1081 21),Z4068,(R u21 Z1081 21),(R u21 Z1081 21)⟩,Z1842,(R Z2565 u58 58)⟩,⟨⟨(R Z511 u76 76),Z3749,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1296,Z4138,Z1296,Z1296⟩,Z1983,Z2699⟩,⟨⟨(R u80 Z700 80),Z3905,(R u80 Z700 80),(R u80 Z700 80)⟩,Z1506,Z2195,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z944,Z3997,Z944,Z944⟩,(R u37 (R u1 Z1666 1) 37),Z2345,(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3319,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z957,Z4002,Z957,Z957⟩,(R u101 (R u65 Z1698 65) 101),Z2354⟩,⟨⟨Z186,Z3569,Z186,Z186⟩,⟨(R u85 Z1103 85),Z4073,(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z1847,Z2594⟩,⟨⟨(R u12 Z517 12),Z3764,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R Z1313 u58 58),Z4144,(R Z1313 u58 58),(R Z1313 u58 58)⟩,(R u101 Z1996 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z722,Z3910,Z722,Z722⟩,Z1513,(R (R Z2217 u105 105) u123 123),(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3394,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,Z4022,Z992,Z992⟩,Z1755,(R u63 Z2385 63)⟩,⟨⟨Z320,Z3618,Z320,Z320⟩,⟨(R u21 Z1143 21),Z4090,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u37 Z1874 37),Z2649⟩,⟨⟨Z556,Z3810,Z556,Z556⟩,(R (R Z1391 u89 89) u123 123),Z2035,Z2795⟩,⟨⟨(R u80 Z805 80),Z3950,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1542,Z2234,(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3458,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z4039,Z1023,Z1023⟩,Z1787,Z2415⟩,⟨⟨Z429,Z3660,Z429,Z429⟩,⟨Z1193,Z4108,Z1193,Z1193⟩,Z1905,Z2665⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3861,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,(R u12 Z1411 12),Z2059,(R Z2856 u127 127)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z3968,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u63 Z1569 63),Z2261,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3515,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u85 Z1061 85),Z4056,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1819,Z2511⟩,⟨⟨Z476,Z3713,Z476,Z476⟩,⟨Z1227,Z4126,Z1227,Z1227⟩,(R u101 Z1939 101),Z2687⟩,⟨⟨(R Z665 u69 69),Z3884,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u21 Z1449 21),(R Z2143 u58 58),(R u57 Z2921 57)⟩,⟨⟨Z923,Z3985,Z923,Z923⟩,(R Z1627 u16 16),(R u101 Z2317 101),(R u64 (R u63 Z3268 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z968,Z4008,Z968,Z968⟩,Z1726,Z2365⟩,⟨⟨(R Z193 u76 76),Z3575,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u85 Z1109 85),Z4077,(R u85 Z1109 85),(R u85 Z1109 85)⟩,Z1854,Z2618⟩,⟨⟨(R u12 Z521 12),Z3775,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1341,Z4150,Z1341,Z1341⟩,Z2011,Z2764⟩,⟨⟨Z737,Z3915,Z737,Z737⟩,Z1520,(R (R Z2222 u105 105) u123 123),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1001,Z4026,Z1001,Z1001⟩,Z1761,(R u63 Z2390 63)⟩,⟨⟨Z365,Z3635,Z365,Z365⟩,⟨(R u85 Z1156 85),Z4094,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u37 Z1885 37),Z2653⟩,⟨⟨(R Z560 u76 76),Z3820,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1396,Z2046,Z2802⟩,⟨⟨(R u80 Z812 80),Z3954,(R u80 Z812 80),(R u80 Z812 80)⟩,Z1547,(R u12 Z2238 12),(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3465,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1035,Z4043,Z1035,Z1035⟩,Z1797,(R Z2432 u127 127)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3666,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨Z1200,Z4112,Z1200,Z1200⟩,(R u37 Z1909 37),Z2675⟩,⟨⟨Z621,Z3866,Z621,Z621⟩,Z1421,(R u57 Z2074 57),Z2886⟩,⟨⟨Z896,Z3972,Z896,Z896⟩,(R u63 Z1573 63),(R Z2272 u76 76),(R u122 Z3201 122)⟩⟩,⟨⟨⟨Z154,Z3522,Z154,Z154⟩,⟨(R u85 Z1066 85),Z4060,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1829,Z2548⟩,⟨⟨Z491,Z3719,Z491,Z491⟩,⟨(R u57 Z1239 57),Z4130,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z1958,Z2691⟩,⟨⟨Z671,Z3897,Z671,Z671⟩,(R u21 Z1467 21),Z2170,(R u57 Z2925 57)⟩,⟨⟨Z931,Z3989,Z931,Z931⟩,(R u80 Z1640 80),Z2335,(R u64 (R u63 Z3272 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3331,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,Z4012,Z972,Z972⟩,Z1732,Z2369⟩,⟨⟨Z262,Z3586,Z262,Z262⟩,⟨Z1129,Z4082,Z1129,Z1129⟩,Z1862,Z2639⟩,⟨⟨Z530,Z3782,Z530,Z530⟩,⟨Z1365,Z4155,Z1365,Z1365⟩,Z2022,Z2771⟩,⟨⟨(R Z748 u16 16),Z3942,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1530,Z2226,(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1008,Z4030,Z1008,Z1008⟩,Z1770,(R u63 Z2398 63)⟩,⟨⟨(R Z379 u16 16),Z3644,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u85 Z1168 85),Z4098,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u101 Z1891 101),Z2657⟩,⟨⟨(R u12 Z567 12),Z3833,(R u12 Z567 12),(R u12 Z567 12)⟩,(R u12 Z1402 12),Z2050,(R u63 Z2823 63)⟩,⟨⟨(R u80 Z819 80),Z3959,(R u80 Z819 80),(R u80 Z819 80)⟩,(R u63 Z1557 63),(R u12 Z2243 12),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1039,Z4047,Z1039,Z1039⟩,Z1808,(R u80 Z2465 80)⟩,⟨⟨(R u12 Z463 12),Z3688,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1215,Z4117,Z1215,Z1215⟩,(R u37 Z1913 37),Z2679⟩,⟨⟨Z645,Z3875,Z645,Z645⟩,Z1429,Z2117,Z2901⟩,⟨⟨Z901,Z3976,Z901,Z901⟩,Z1585,(R u37 Z2284 37),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3540,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1076,Z4065,Z1076,Z1076⟩,Z1839,Z2560⟩,⟨⟨Z505,Z3733,Z505,Z505⟩,⟨(R u57 Z1251 57),Z4135,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u37 Z1969 37),Z2695⟩,⟨⟨(R Z694 u16 16),Z3902,(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R Z1496 u89 89) u125 125),Z2192,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z936,Z3994,Z936,Z936⟩,(R u80 Z1649 80),Z2341,(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3341,Z35,Z35⟩,⟨Z985,Z4018,Z985,Z985⟩,Z1750,Z2375⟩,⟨⟨Z300,Z3613,Z300,Z300⟩,⟨(R u21 Z1133 21),Z4086,(R u21 Z1133 21),(R u21 Z1133 21)⟩,Z1868,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z550,Z3787,Z550,Z550⟩,⟨Z1384,Z4159,Z1384,Z1384⟩,Z2030,Z2791⟩,⟨⟨(R u80 Z754 80),Z3946,(R u80 Z754 80),(R u80 Z754 80)⟩,Z1538,(R u12 Z2230 12),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1014,Z4035,Z1014,Z1014⟩,Z1774,(R u63 Z2402 63)⟩,⟨⟨Z406,Z3653,Z406,Z406⟩,⟨Z1187,Z4104,Z1187,Z1187⟩,(R u101 Z1896 101),Z2661⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3841,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,(R u12 Z1406 12),Z2054,Z2838⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z3964,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u63 Z1562 63),Z2254,(R u64 Z3162 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3508,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u21 Z1050 21),Z4052,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1814,(R u80 Z2476 80)⟩,⟨⟨(R u12 Z472 12),Z3707,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1223,Z4121,Z1223,Z1223⟩,(R u101 Z1934 101),Z2683⟩,⟨⟨Z654,Z3880,Z654,Z654⟩,Z1438,(R Z2138 u58 58),(R Z2909 u128 128)⟩,⟨⟨Z908,Z3981,Z908,Z908⟩,(R Z1603 u127 127),(R u37 Z2296 37),(R u63 Z3237 63)⟩⟩,⟨⟨⟨Z177,Z3563,Z177,Z177⟩,⟨(R u21 Z1082 21),Z4069,(R u21 Z1082 21),(R u21 Z1082 21)⟩,Z1843,(R Z2566 u58 58)⟩,⟨⟨Z512,Z3756,Z512,Z512⟩,⟨Z1299,Z4139,Z1299,Z1299⟩,(R u101 Z1985 101),Z2700⟩,⟨⟨(R u80 Z701 80),Z3906,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1507,Z2196,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z945,Z3998,Z945,Z945⟩,(R u37 (R u1 Z1672 1) 37),Z2346,(R u64 Z3282 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3321,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z959,Z4003,Z959,Z959⟩,Z1712,Z2356⟩,⟨⟨(R Z188 u76 76),Z3570,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u85 Z1104 85),Z4074,(R u85 Z1104 85),(R u85 Z1104 85)⟩,Z1850,Z2604⟩,⟨⟨(R u12 Z518 12),Z3769,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1314 u58 58),Z4145,(R Z1314 u58 58),(R Z1314 u58 58)⟩,(R u101 Z1998 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z724,Z3911,Z724,Z724⟩,Z1517,(R Z2218 u105 105),(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3395,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z994,Z4023,Z994,Z994⟩,Z1756,Z2387⟩,⟨⟨(R Z347 u69 69),Z3619,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u21 Z1144 21),Z4091,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u37 Z1875 37),Z2650⟩,⟨⟨Z557,Z3813,Z557,Z557⟩,(R (R Z1393 u89 89) u123 123),Z2042,Z2796⟩,⟨⟨(R u80 Z806 80),Z3951,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1543,Z2235,(R Z3076 u58 58)⟩⟩,⟨⟨⟨Z87,Z3460,Z87,Z87⟩,⟨Z1029,Z4040,Z1029,Z1029⟩,Z1788,Z2417⟩,⟨⟨(R u65 Z434 65),Z3661,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1194,Z4109,Z1194,Z1194⟩,(R u37 Z1906 37),Z2666⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3862,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,(R u12 Z1413 12),Z2060,(R Z2858 u127 127)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z3969,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1570,Z2263,(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3517,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u85 Z1062 85),Z4057,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1820,Z2541⟩,⟨⟨Z477,Z3715,Z477,Z477⟩,⟨Z1228,Z4127,Z1228,Z1228⟩,(R u101 Z1940 101),Z2688⟩,⟨⟨(R Z666 u69 69),Z3885,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u21 Z1452 21),(R u122 Z2160 122),(R u57 Z2922 57)⟩,⟨⟨Z924,Z3986,Z924,Z924⟩,Z1634,(R (R Z2325 u105 105) u125 125),(R u64 (R u63 Z3269 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z4009,Z969,Z969⟩,Z1727,Z2366⟩,⟨⟨Z247,Z3577,Z247,Z247⟩,⟨(R u85 Z1111 85),Z4079,(R u85 Z1111 85),(R u85 Z1111 85)⟩,Z1857,Z2620⟩,⟨⟨(R u12 Z522 12),Z3776,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1362,Z4151,Z1362,Z1362⟩,Z2016,Z2765⟩,⟨⟨Z738,Z3916,Z738,Z738⟩,Z1524,Z2223,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1005,Z4027,Z1005,Z1005⟩,Z1762,(R u63 Z2392 63)⟩,⟨⟨Z366,Z3637,Z366,Z366⟩,⟨(R u85 Z1157 85),Z4095,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u37 (R Z1888 u5 5) 37),Z2654⟩,⟨⟨(R Z561 u76 76),Z3821,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u12 Z1397 12),Z2047,Z2804⟩,⟨⟨(R u80 Z813 80),Z3955,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1551,(R u12 Z2239 12),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3467,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1036,Z4044,Z1036,Z1036⟩,Z1799,(R Z2434 u127 127)⟩,⟨⟨Z459,Z3668,Z459,Z459⟩,⟨Z1201,Z4114,Z1201,Z1201⟩,(R u37 Z1910 37),Z2676⟩,⟨⟨Z622,Z3868,Z622,Z622⟩,Z1422,(R u57 Z2076 57),Z2888⟩,⟨⟨Z897,Z3973,Z897,Z897⟩,Z1580,(R Z2275 u76 76),(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3524,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u85 Z1068 85),Z4061,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1831,Z2551⟩,⟨⟨Z492,Z3721,Z492,Z492⟩,⟨(R u57 Z1242 57),Z4131,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u37 Z1959 37),Z2692⟩,⟨⟨Z681,Z3899,Z681,Z681⟩,(R u85 Z1475 85),Z2187,(R u57 Z2926 57)⟩,⟨⟨Z932,Z3991,Z932,Z932⟩,Z1643,Z2336,(R u64 (R u63 Z3273 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3334,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,Z4013,Z980,Z980⟩,Z1734,Z2370⟩,⟨⟨(R Z270 u5 5),Z3587,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u21 Z1130 21),Z4083,(R u21 Z1130 21),(R u21 Z1130 21)⟩,Z1865,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z531,Z3783,Z531,Z531⟩,⟨Z1366,Z4156,Z1366,Z1366⟩,Z2024,Z2776⟩,⟨⟨(R Z749 u16 16),Z3943,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1532,(R u12 Z2227 12),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1011,Z4031,Z1011,Z1011⟩,Z1771,(R u63 Z2399 63)⟩,⟨⟨(R u80 Z396 80),Z3645,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u85 Z1170 85),Z4099,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u101 Z1892 101),Z2658⟩,⟨⟨(R u12 Z573 12),Z3835,(R u12 Z573 12),(R u12 Z573 12)⟩,Z1403,Z2051,(R u63 Z2824 63)⟩,⟨⟨(R u80 Z823 80),Z3961,(R u80 Z823 80),(R u80 Z823 80)⟩,Z1558,Z2250,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1040,Z4048,Z1040,Z1040⟩,Z1809,(R u80 Z2468 80)⟩,⟨⟨Z469,Z3689,Z469,Z469⟩,⟨Z1217,Z4118,Z1217,Z1217⟩,(R u37 Z1915 37),Z2680⟩,⟨⟨Z648,Z3876,Z648,Z648⟩,Z1431,Z2118,(R Z2906 u128 128)⟩,⟨⟨Z903,Z3977,Z903,Z903⟩,Z1591,(R u37 Z2285 37),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨⟨Z160,Z3545,Z160,Z160⟩,⟨(R u21 Z1078 21),Z4066,(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1840,(R Z2562 u58 58)⟩,⟨⟨(R Z506 u76 76),Z3742,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1256,Z4136,Z1256,Z1256⟩,(R u37 Z1970 37),Z2696⟩,⟨⟨(R Z697 u16 16),Z3903,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1500,Z2193,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z941,Z3995,Z941,Z941⟩,(R Z1654 u128 128),Z2342,(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3372,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z988,Z4019,Z988,Z988⟩,Z1751,Z2377⟩,⟨⟨Z305,Z3614,Z305,Z305⟩,⟨(R u21 Z1140 21),Z4087,(R u21 Z1140 21),(R u21 Z1140 21)⟩,Z1869,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z551,Z3789,Z551,Z551⟩,⟨(R Z1388 u89 89),Z4162,(R Z1388 u89 89),(R Z1388 u89 89)⟩,Z2031,Z2792⟩,⟨⟨(R u80 Z755 80),Z3947,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1539,Z2231,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1015,Z4036,Z1015,Z1015⟩,Z1775,Z2409⟩,⟨⟨(R u1 Z408 1),Z3654,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1188,Z4105,Z1188,Z1188⟩,(R u101 Z1898 101),Z2662⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3854,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,(R u12 Z1408 12),Z2055,Z2839⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z3965,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u63 Z1563 63),Z2255,Z3166⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3509,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1057 21),Z4053,(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z1815,(R u80 Z2479 80)⟩,⟨⟨(R u12 Z473 12),Z3708,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1224,Z4122,Z1224,Z1224⟩,(R u101 Z1936 101),Z2684⟩,⟨⟨Z656,Z3881,Z656,Z656⟩,(R Z1441 u76 76),(R Z2140 u58 58),(R Z2910 u128 128)⟩,⟨⟨Z920,Z3982,Z920,Z920⟩,(R Z1604 u127 127),Z2299,(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨⟨Z179,Z3564,Z179,Z179⟩,⟨(R u21 Z1083 21),Z4070,(R u21 Z1083 21),(R u21 Z1083 21)⟩,Z1844,(R Z2567 u58 58)⟩,⟨⟨(R u12 Z513 12),Z3759,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1310 u58 58),Z4141,(R Z1310 u58 58),(R Z1310 u58 58)⟩,(R u101 Z1986 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u80 Z710 80),Z3907,(R u80 Z710 80),(R u80 Z710 80)⟩,Z1510,Z2203,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z946,Z3999,Z946,Z946⟩,(R u37 (R u1 Z1677 1) 37),Z2347,(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3322,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z962,Z4004,Z962,Z962⟩,Z1723,Z2358⟩,⟨⟨(R Z189 u76 76),Z3572,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u85 Z1106 85),Z4075,(R u85 Z1106 85),(R u85 Z1106 85)⟩,Z1851,Z2615⟩,⟨⟨(R u12 Z519 12),Z3773,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1331,Z4146,Z1331,Z1331⟩,(R u101 Z2000 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z735,Z3913,Z735,Z735⟩,Z1518,(R (R Z2219 u105 105) u123 123),(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3410,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z999,Z4024,Z999,Z999⟩,Z1759,(R u63 Z2388 63)⟩,⟨⟨(R Z349 u69 69),Z3620,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u21 Z1145 21),Z4092,(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R u37 Z1878 37),Z2651⟩,⟨⟨Z558,Z3816,Z558,Z558⟩,Z1394,Z2043,Z2797⟩,⟨⟨(R u80 Z807 80),Z3952,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1545,(R u12 Z2236 12),(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3462,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1032,Z4041,Z1032,Z1032⟩,Z1791,Z2421⟩,⟨⟨(R u65 Z437 65),Z3663,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1195,Z4110,Z1195,Z1195⟩,(R u37 Z1907 37),Z2667⟩,⟨⟨Z618,Z3863,Z618,Z618⟩,(R u12 Z1414 12),(R u57 Z2067 57),Z2859⟩,⟨⟨Z883,Z3970,Z883,Z883⟩,(R u63 Z1571 63),Z2266,Z3178⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3519,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u85 Z1064 85),Z4058,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1822,Z2545⟩,⟨⟨Z478,Z3716,Z478,Z478⟩,⟨Z1229,Z4128,Z1229,Z1229⟩,(R u101 Z1941 101),Z2689⟩,⟨⟨(R Z668 u69 69),Z3886,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u21 Z1461 21),(R u122 Z2163 122),(R u57 Z2923 57)⟩,⟨⟨Z925,Z3987,Z925,Z925⟩,(R u80 Z1635 80),Z2329,(R u64 (R u63 Z3270 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,Z4010,Z970,Z970⟩,Z1728,Z2367⟩,⟨⟨Z258,Z3578,Z258,Z258⟩,⟨(R u85 Z1112 85),Z4080,(R u85 Z1112 85),(R u85 Z1112 85)⟩,Z1859,Z2627⟩,⟨⟨Z525,Z3778,Z525,Z525⟩,⟨Z1363,Z4152,Z1363,Z1363⟩,Z2018,Z2766⟩,⟨⟨(R Z746 u16 16),Z3940,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1527,Z2224,(R u57 Z3002 57)⟩⟩,⟨⟨⟨Z61,Z3434,Z61,Z61⟩,⟨Z1006,Z4028,Z1006,Z1006⟩,Z1763,(R u63 Z2394 63)⟩,⟨⟨Z369,Z3639,Z369,Z369⟩,⟨(R u85 Z1159 85),Z4096,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u101 Z1889 101),Z2655⟩,⟨⟨(R Z562 u76 76),Z3823,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1398,Z2048,Z2806⟩,⟨⟨(R u80 Z817 80),Z3957,(R u80 Z817 80),(R u80 Z817 80)⟩,Z1553,(R u12 Z2241 12),(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3488,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1037,Z4045,Z1037,Z1037⟩,Z1800,Z2435⟩,⟨⟨(R u12 Z460 12),Z3670,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1206,Z4115,Z1206,Z1206⟩,(R u37 Z1911 37),Z2677⟩,⟨⟨(R Z643 u5 5),Z3873,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1425,(R u57 Z2080 57),Z2889⟩,⟨⟨Z898,Z3974,Z898,Z898⟩,Z1582,Z2276,(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3525,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u85 Z1069 85),Z4062,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1834,Z2554⟩,⟨⟨Z502,Z3722,Z502,Z502⟩,⟨(R u57 Z1245 57),Z4133,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u37 Z1960 37),Z2693⟩,⟨⟨(R Z692 u16 16),Z3900,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u85 Z1481 85),Z2188,(R u57 Z2927 57)⟩,⟨⟨Z933,Z3992,Z933,Z933⟩,(R u80 Z1644 80),Z2339,(R u64 (R u63 Z3274 63) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3337,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z4014,Z982,Z982⟩,Z1735,Z2371⟩,⟨⟨(R Z297 u69 69),Z3602,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u21 Z1131 21),Z4084,(R u21 Z1131 21),(R u21 Z1131 21)⟩,Z1866,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z532,Z3784,Z532,Z532⟩,⟨Z1373,Z4157,Z1373,Z1373⟩,Z2028,Z2777⟩,⟨⟨Z750,Z3944,Z750,Z750⟩,Z1536,Z2228,(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3445,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1012,Z4032,Z1012,Z1012⟩,Z1772,Z2400⟩,⟨⟨(R u80 Z397 80),Z3651,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u85 Z1171 85),Z4100,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u101 Z1894 101),Z2659⟩,⟨⟨(R u12 Z574 12),Z3837,(R u12 Z574 12),(R u12 Z574 12)⟩,(R u12 Z1404 12),Z2052,(R u63 Z2826 63)⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z3962,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,Z1559,Z2251,Z3158⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3501,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1041,Z4050,Z1041,Z1041⟩,Z1811,(R u80 Z2470 80)⟩,⟨⟨(R u12 Z470 12),Z3691,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1219,Z4119,Z1219,Z1219⟩,(R u101 Z1932 101),Z2681⟩,⟨⟨Z650,Z3878,Z650,Z650⟩,Z1433,Z2122,(R Z2907 u128 128)⟩,⟨⟨Z904,Z3978,Z904,Z904⟩,Z1596,(R u37 Z2287 37),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3559,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u21 Z1080 21),Z4067,(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1841,(R Z2563 u58 58)⟩,⟨⟨(R Z508 u76 76),Z3746,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1288,Z4137,Z1288,Z1288⟩,(R u37 Z1972 37),Z2697⟩,⟨⟨(R u80 Z698 80),Z3904,(R u80 Z698 80),(R u80 Z698 80)⟩,Z1501,Z2194,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z943,Z3996,Z943,Z943⟩,Z1659,Z2343,(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3375,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,Z4020,Z989,Z989⟩,Z1752,Z2380⟩,⟨⟨Z308,Z3615,Z308,Z308⟩,⟨(R u21 Z1141 21),Z4088,(R u21 Z1141 21),(R u21 Z1141 21)⟩,Z1870,Z2647⟩,⟨⟨Z554,Z3791,Z554,Z554⟩,⟨(R (R Z1389 u89 89) u123 123),Z4163,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,Z2032,Z2793⟩,⟨⟨(R u80 Z757 80),Z3948,(R u80 Z757 80),(R u80 Z757 80)⟩,Z1540,(R u12 Z2232 12),Z3052⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1020,Z4037,Z1020,Z1020⟩,Z1782,Z2412⟩,⟨⟨(R u1 Z417 1),Z3656,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1189,Z4106,Z1189,Z1189⟩,(R u101 Z1901 101),Z2663⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3858,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,Z1409,Z2056,Z2842⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z3966,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1565,Z2257,Z3167⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3512,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4054,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1817,(R Z2482 u128 128)⟩,⟨⟨(R u12 Z474 12),Z3710,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1225,Z4124,Z1225,Z1225⟩,(R u101 Z1937 101),Z2685⟩,⟨⟨Z660,Z3882,Z660,Z660⟩,(R Z1446 u76 76),(R Z2141 u58 58),(R Z2911 u128 128)⟩,⟨⟨Z921,Z3983,Z921,Z921⟩,(R Z1605 u127 127),(R u101 Z2304 101),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨⟨Z180,Z3566,Z180,Z180⟩,⟨(R u21 Z1085 21),Z4071,(R u21 Z1085 21),(R u21 Z1085 21)⟩,Z1845,Z2586⟩,⟨⟨(R u12 Z515 12),Z3762,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R Z1311 u58 58),Z4142,(R Z1311 u58 58),(R Z1311 u58 58)⟩,(R u101 Z1987 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u80 Z711 80),Z3908,(R u80 Z711 80),(R u80 Z711 80)⟩,Z1511,Z2205,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z954,Z4000,Z954,Z954⟩,(R u37 (R u1 Z1678 1) 37),Z2348,Z3317⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
