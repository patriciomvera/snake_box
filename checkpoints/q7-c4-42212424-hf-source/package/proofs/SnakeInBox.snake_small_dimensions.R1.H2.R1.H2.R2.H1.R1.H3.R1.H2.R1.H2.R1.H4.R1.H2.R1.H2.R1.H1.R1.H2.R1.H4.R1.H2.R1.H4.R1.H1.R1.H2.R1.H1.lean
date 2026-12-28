import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2743184 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539273) (lf 57349) (lf 57349)) (node (lf 35736342700049) (lf 17047535718) (lf 35736342700049) (lf 35736342700049)) (lf 9371806279240076607646) (lf 107598382910851810972958756)) (node (node (lf 110511187435657) (lf 9664552976) (lf 110511187435657) (lf 110511187435657)) (lf 1333122667527831560) (lf 114912455614661) (lf 140203773255855)) (node (node (lf 7822122132367603810436) (lf 1597475) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550840499) (lf 5839151123) (lf 17114783959)) (node (node (lf 17044376608787) (lf 138551351017536) (lf 17044376608787) (lf 17044376608787)) (lf 16845873339) (lf 123709890978005) (lf 3416479))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (lf 106113677861009) (lf 1597507) (lf 9076870068535266394278)) (node (node (lf 113809185431687) (lf 123155503644696) (lf 113809185431687) (lf 113809185431687)) (lf 4094009381) (lf 1794253) (lf 974931)) (node (node (lf 47832446984199) (lf 1335403) (lf 47832446984199) (lf 47832446984199)) (lf 103916265447573) (lf 9003002017000365523092) (lf 2056315)) (node (node (lf 33537319477269) (lf 16644595832) (lf 33537319477269) (lf 33537319477269)) (lf 95509714830349899919622172) (lf 8265136760400524181660) (lf 3490079))) (node (node (node (lf 4764803079) (lf 3539313) (lf 4764803079) (lf 4764803079)) (lf 1351717) (lf 918844288368394372) (lf 8121032805)) (node (node (lf 10134659219) (lf 109961632350236) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 14832738445) (lf 2056419)) (node (node (lf 118209782145159) (lf 12080414772) (lf 118209782145159) (lf 118209782145159)) (lf 105015777091763) (lf 1108007568553951382) (lf 1139548161054703836)) (node (node (lf 86440483642843358226989070) (lf 1736804) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 139100905906333) (lf 123710025097375) (lf 3326251))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (lf 6912663591) (lf 127008023109831) (lf 1958123)) (node (node (lf 86321931657363) (lf 109961766567966) (lf 86321931657363) (lf 86321931657363)) (lf 4362477585) (lf 1712209) (lf 16712114357)) (node (node (lf 10330573015638421454856) (lf 12214689846) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 136901614297241) (lf 6376087579) (lf 8389599329)) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (lf 106115691405471) (lf 123710025212113) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 123705863954589) (lf 16913358972) (lf 123705863954589) (lf 123705863954589)) (lf 106115691421881) (lf 108203214782563847118798918)) (node (node (lf 42333143965709) (lf 85772107743256) (lf 42333143965709) (lf 42333143965709)) (lf 1433773) (lf 128106595147913) (lf 909393)) (node (node (lf 1237015) (lf 13423108168) (lf 1237015) (lf 1237015)) (lf 6863008549520194945170) (lf 14698602707) (lf 16577650871)) (node (node (lf 87421711769747) (lf 1736771) (lf 87421711769747) (lf 87421711769747)) (lf 16845856923) (lf 121510733455517) (lf 3383707))) (node (node (node (lf 10000343173) (lf 3424613) (lf 10000343173) (lf 10000343173)) (lf 7084274890716363292816) (lf 811075) (lf 7047274597)) (node (node (lf 927837190414786694) (lf 15771828248) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906250925) (lf 1053962173398220994) (lf 811091)) (node (node (lf 87421443301511) (lf 16912449571) (lf 87421443301511) (lf 87421443301511)) (lf 9002857885867424759972) (lf 52232641470535) (lf 16980599003)) (node (node (lf 121506840682651) (lf 2080963) (lf 121506840682651) (lf 121506840682651)) (lf 103916399665309) (lf 53332690034775) (lf 3309863))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (lf 6778429477) (lf 56630687899719) (lf 860233)) (node (node (lf 10403111059) (lf 10469802012) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 6375989319) (lf 1859763)) (node (node (lf 7896026202252887867526) (lf 136351522422836) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 100617327796375) (lf 53332287348809) (lf 9335178535360133824700)) (node (node (lf 105014166282395) (lf 16644735096) (lf 105014166282395) (lf 105014166282395)) (lf 9298010295745849426076) (lf 140202699612319) (lf 3473717))) (node (node (node (lf 40133852209157) (lf 85771570872336) (lf 40133852209157) (lf 40133852209157)) (lf 88859811120685952352403462) (lf 7896134315035445444742) (lf 8389501029)) (node (node (lf 117110136283283) (lf 10604019742) (lf 117110136283283) (lf 117110136283283)) (lf 106114751766673) (lf 5436416017) (lf 2023543)) (node (node (lf 88520954929289) (lf 17047142454) (lf 88520954929289) (lf 88520954929289)) (lf 136902151184537) (lf 16846135515) (lf 8389402689)) (node (node (lf 53328528793629) (lf 138553498501216) (lf 53328528793629) (lf 53328528793629)) (lf 140200686117047) (lf 123709958095056) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 106113677910161) (lf 17047683192) (lf 106113677910161) (lf 106113677910161)) (lf 106115691323553) (lf 131407277777123)) (node (node (lf 112710479126669) (lf 98966247473176) (lf 112710479126669) (lf 112710479126669)) (lf 1433763) (lf 936859236700815496) (lf 663601)) (node (node (lf 47830836387863) (lf 14362632278) (lf 47830836387863) (lf 47830836387863)) (lf 11363716799950764785700) (lf 121510330785989) (lf 136905775456441)) (node (node (lf 102815008776339) (lf 15033172035) (lf 102815008776339) (lf 102815008776339)) (lf 68723570860085) (lf 123709890928797) (lf 3375385))) (node (node (node (lf 11074117765) (lf 3359079) (lf 11074117765) (lf 11074117765)) (lf 303139) (lf 1859779) (lf 7047274569)) (node (node (lf 6493974569610265067656) (lf 86871887822876) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906349229) (lf 14027432133) (lf 2023669)) (node (node (lf 118207768879239) (lf 100067638165556) (lf 118207768879239) (lf 118207768879239)) (lf 9002857885867424645268) (lf 103367511432038939215151126) (lf 2072701)) (node (node (lf 121506840682645) (lf 13422592072) (lf 121506840682645) (lf 121506840682645)) (lf 106115557138589) (lf 52232641437727) (lf 3424553))) (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (lf 99517413499013) (lf 98531217785703672605851654) (lf 15638249672)) (node (node (lf 7748434236364146507923) (lf 17046929436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226767) (lf 14027448463) (lf 8389599349)) (node (node (lf 18143619768341) (lf 12214362166) (lf 18143619768341) (lf 18143619768341)) (lf 9076626847213796245654) (lf 48934106505241) (lf 140203773386943)) (node (node (lf 105014166282383) (lf 14362116182) (lf 105014166282383) (lf 105014166282383)) (lf 35738356244511) (lf 140202699514015) (lf 3408183))) (node (node (node (lf 4899086345) (lf 105562780467216) (lf 4899086345) (lf 4899086345)) (lf 127005875298439) (lf 1646665) (lf 139104127393965)) (node (node (lf 99516071190661) (lf 138549069316126) (lf 99516071190661) (lf 99516071190661)) (lf 105564995944592) (lf 123709085573265) (lf 7986798679)) (node (node (lf 101715631349909) (lf 14228652096) (lf 101715631349909) (lf 101715631349909)) (lf 1116998273120780440) (lf 14698569883) (lf 794689)) (node (node (lf 35736342749201) (lf 1925220) (lf 35736342749201) (lf 35736342749201)) (lf 105015911309471) (lf 123709957996704) (lf 3195205)))) (node (node (node (node (lf 1597587) (lf 3244381) (lf 1597587) (lf 1597587)) (lf 123705863938201) (lf 869299194305118368) (lf 135805324288167)) (node (node (lf 918828892453707908) (lf 13087473688) (lf 918828892453707908) (lf 918828892453707908)) (lf 1925307) (lf 745551) (lf 958547)) (node (node (lf 47830836371475) (lf 1335396) (lf 47830836371475) (lf 47830836371475)) (lf 11363716799950764670996) (lf 1098999269653364932) (lf 136905708437688)) (node (node (lf 981886983818403986) (lf 15435874371) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221912093) (lf 139103053717709) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3539303) (lf 13221798021) (lf 13221798021)) (lf 1351843) (lf 11953832472922519257092) (lf 8121032805)) (node (node (lf 7674638256168252850312) (lf 100066027552796) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719399) (lf 14832738501) (lf 2007219)) (node (node (lf 118209782145171) (lf 109963242962996) (lf 118209782145171) (lf 118209782145171)) (lf 11437512784544503578662) (lf 122609976631447) (lf 8389501021)) (node (node (lf 8117414157133615890572) (lf 138551887888456) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472861) (lf 123710025162959) (lf 3162411))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (lf 1368103) (lf 113812943986823) (lf 909419)) (node (node (lf 15944596496389) (lf 100066161770526) (lf 15944596496389) (lf 15944596496389)) (lf 1450033) (lf 16040845519) (lf 8389566517)) (node (node (lf 10330320810210796666888) (lf 117659958689846) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101717107974297) (lf 66526963769369) (lf 1148555359906676926)) (node (node (lf 8191075032088930599054) (lf 136353804124246) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 34638576148511) (lf 1843297) (lf 3277117))) (node (node (node (lf 110511187370119) (lf 117657408552976) (lf 110511187370119) (lf 110511187370119)) (lf 2617548809) (lf 99135754491495030974873608) (lf 7449927727)) (node (node (lf 117108525670533) (lf 12214255651) (lf 117108525670533) (lf 117108525670533)) (lf 3557187603) (lf 123709085524113) (lf 16712130791)) (node (node (lf 828746454143238280) (lf 126456722931776) (lf 828746454143238280) (lf 828746454143238280)) (lf 4094124083) (lf 68725718605853) (lf 3252619)) (node (node (lf 35736342732825) (lf 15435915366) (lf 35736342732825) (lf 35736342732825)) (lf 140200551833759) (lf 55531981545509) (lf 3375433))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (node (lf 53328528744465) (lf 16643981419) (lf 53328528744465) (lf 53328528744465)) (lf 1581121) (lf 107598678058756990325784612)) (node (node (lf 900799099506311300) (lf 136349106503696) (lf 900799099506311300) (lf 900799099506311300)) (lf 385059) (lf 128106595147973) (lf 1076488969238724782)) (node (node (lf 7822230220957885309074) (lf 1335363) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12148170899) (lf 14430150867) (lf 17114783927)) (node (node (lf 32437673631771) (lf 17047224384) (lf 32437673631771) (lf 32437673631771)) (lf 12819325083) (lf 139103322218715) (lf 3482023))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (lf 123705863905425) (lf 565315) (lf 9076843046387410583718)) (node (node (lf 96217938927759) (lf 10201366552) (lf 96217938927759) (lf 96217938927759)) (lf 7315365933) (lf 1695939) (lf 974899)) (node (node (lf 87421443301523) (lf 1925283) (lf 87421443301523) (lf 87421443301523)) (lf 101716973625493) (lf 1098999269653250196) (lf 8389615707)) (node (node (lf 85837127663781805736280084) (lf 16912449603) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557187765) (lf 9298167940976811278492) (lf 3522847))) (node (node (node (lf 2617368583) (lf 3359091) (lf 2617368583) (lf 2617368583)) (lf 3557138469) (lf 954875284410613892) (lf 7047258185)) (node (node (lf 10403094675) (lf 14228357148) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 15906480269) (lf 2056403)) (node (node (lf 6715326495144419672198) (lf 126455917625396) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107957911) (lf 1108003719927611542) (lf 1139548161054703804)) (node (node (lf 86441664369572614550798358) (lf 15436775526) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7084401006900703232156) (lf 140202833862815) (lf 3375413))) (node (node (node (lf 1677795335) (lf 3383707) (lf 1677795335) (lf 1677795335)) (lf 6912532487) (lf 118211393151111) (lf 1925347)) (node (node (lf 99516071190675) (lf 14228373534) (lf 99516071190675) (lf 99516071190675)) (lf 532529) (lf 53331750412361) (lf 16980549845)) (node (node (lf 10330573015638421438472) (lf 15772074038) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 106115288703129) (lf 104576584825608357357961242) (lf 8389599297)) (node (node (lf 18144022470681) (lf 15033262176) (lf 18144022470681) (lf 18144022470681)) (lf 140200686117051) (lf 123710025212065) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 88521357598865) (lf 2080875) (lf 88521357598865) (lf 88521357598865)) (lf 106115691421873) (lf 108203214782563847118798886)) (node (node (lf 86321394720901) (lf 86871619387416) (lf 86321394720901) (lf 86321394720901)) (lf 1417379) (lf 128107132035269) (lf 909361)) (node (node (lf 30238247673875) (lf 1736739) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 14430134419) (lf 2039929)) (node (node (lf 120407194837147) (lf 1736899) (lf 120407194837147) (lf 120407194837147)) (lf 1548349) (lf 139103053766813) (lf 3358995))) (node (node (node (lf 11074084997) (lf 3457381) (lf 11074084997) (lf 11074084997)) (lf 8264866511433774596240) (lf 1614019) (lf 66527500755045)) (node (node (lf 927837191354310790) (lf 136349643374616) (lf 927837191354310790) (lf 927837191354310790)) (lf 12684992677) (lf 1679437) (lf 811059)) (node (node (lf 100615985504407) (lf 16912769148) (lf 100615985504407) (lf 100615985504407)) (lf 9002857885867424759956) (lf 52232641372183) (lf 16980598971)) (node (node (lf 121508719730843) (lf 14228717640) (lf 121508719730843) (lf 121508719730843)) (lf 139100906021045) (lf 53332690001999) (lf 3326247))) (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (lf 6778298373) (lf 47833655336967) (lf 8121032777)) (node (node (lf 14161207443) (lf 126454307012636) (lf 14161207443) (lf 14161207443)) (lf 12819226791) (lf 14027448519) (lf 1728691)) (node (node (lf 7896026205551489900678) (lf 138550545711156) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 7010591510958326464662) (lf 66526963769431) (lf 1139544861982818492)) (node (node (lf 122606352326811) (lf 16913170556) (lf 122606352326811) (lf 122606352326811)) (lf 9298023808193998979228) (lf 140202699579599) (lf 3506485))) (node (node (node (lf 4899020805) (lf 86871082516496) (lf 4899020805) (lf 4899020805)) (lf 100617059360903) (lf 8486430125394151096454) (lf 7315693645)) (node (node (lf 86321931657349) (lf 126454441230366) (lf 86321931657349) (lf 86321931657349)) (lf 105564995961004) (lf 6510223377) (lf 8121147495)) (node (node (lf 101715631349911) (lf 12885450816) (lf 101715631349911) (lf 101715631349911)) (lf 864792845495992472) (lf 14832853147) (lf 991329)) (node (node (lf 18144022437905) (lf 17047486560) (lf 18144022437905) (lf 18144022437905)) (lf 106115691307167) (lf 1013431976714698912) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3539287) (lf 1335431) (lf 1335431)) (node (lf 123705863954577) (lf 17047715964) (lf 123705863954577) (lf 123705863954577)) (lf 106115557171377) (lf 128108608643271)) (node (node (lf 112710479093893) (lf 100065759117336) (lf 112710479093893) (lf 112710479093893)) (lf 1532079) (lf 1044945627757707400) (lf 13577299093589848621104)) (node (node (lf 30238247673863) (lf 15033172003) (lf 30238247673863) (lf 30238247673863)) (lf 11363716799950764785684) (lf 117112149942421) (lf 136905641238713)) (node (node (lf 837756402579759250) (lf 15033983072) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738221977645) (lf 139103322218701) (lf 3408153))) (node (node (node (lf 13221601413) (lf 3408231) (lf 13221601413) (lf 13221601413)) (lf 319523) (lf 1613893) (lf 860263)) (node (node (lf 7674566190327676371080) (lf 10469269532) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218125) (lf 14832771277) (lf 2056437)) (node (node (lf 118209782161559) (lf 105565196386356) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 103367511405016791359471638) (lf 8389615725)) (node (node (lf 8117288054694580748428) (lf 126457259802696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472885) (lf 123710025195735) (lf 3457321))) (node (node (node (lf 10134610055) (lf 3506553) (lf 10134610055) (lf 10134610055)) (lf 98967590576290) (lf 98531217821735768159698950) (lf 136355080093896)) (node (node (lf 1220629) (lf 10603487262) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 14966972615) (lf 8121131109)) (node (node (lf 18143619751945) (lf 13087719478) (lf 18143619751945) (lf 18143619751945)) (lf 9076653869361651826838) (lf 66526426882073) (lf 1148555360443678942)) (node (node (lf 105014032031895) (lf 126458199326806) (lf 105014032031895) (lf 105014032031895)) (lf 35738356211759) (lf 8265145767599913156766) (lf 3473719))) (node (node (node (lf 4899151881) (lf 9664225296) (lf 4899151881) (lf 4899151881)) (lf 819750800901554310) (lf 48933166964805) (lf 138554371817676)) (node (node (lf 117108257235077) (lf 17046945822) (lf 117108257235077) (lf 117108257235077)) (lf 1466419) (lf 123709085556937) (lf 7986798647)) (node (node (lf 101715094446217) (lf 117660629778496) (lf 101715094446217) (lf 101715094446217)) (lf 1116998273120764056) (lf 16846119067) (lf 1729450434685042752)) (node (node (lf 53328528793617) (lf 16643981412) (lf 53328528793617) (lf 53328528793617)) (lf 140200551866551) (lf 123709823778976) (lf 3260741)))) (node (node (node (node (lf 873787397950718084) (lf 3318163) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677893777) (lf 869299194305052832) (lf 128108608413863)) (node (node (lf 1171471) (lf 109961363914776) (lf 1171471) (lf 1171471)) (lf 1053944579064430754) (lf 12175328519692063703106) (lf 958515)) (node (node (lf 47832446984211) (lf 15435874339) (lf 47832446984211) (lf 47832446984211)) (lf 103916265447603) (lf 990909030104334484) (lf 1121531563521933496)) (node (node (lf 981886983952621714) (lf 15436636262) (lf 981886983952621714) (lf 981886983952621714)) (lf 33538661785629) (lf 121510330736797) (lf 3293467))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368227) (lf 117111747322053) (lf 7047258185)) (node (node (lf 7674638256168252833928) (lf 105563585773596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228259887) (lf 15906480325) (lf 2056439)) (node (node (lf 100615985488007) (lf 14228553780) (lf 100615985488007) (lf 100615985488007)) (lf 11437512784544503578646) (lf 135804653068439) (lf 8389500989)) (node (node (lf 1302559) (lf 17047289928) (lf 1302559) (lf 1302559)) (lf 103915996946589) (lf 140202833862871) (lf 3244331))) (node (node (node (lf 13355901063) (lf 3416479) (lf 13355901063) (lf 13355901063)) (lf 3691372583) (lf 127008023060679) (lf 876643)) (node (node (lf 29139004497941) (lf 105563719991326) (lf 29139004497941) (lf 29139004497941)) (lf 401455) (lf 14966972559) (lf 7852564533)) (node (node (lf 84628054144109948558278664) (lf 123157516910646) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 136901614297269) (lf 66526426767385) (lf 1148553160883421374)) (node (node (lf 8191210140627843104918) (lf 138552827412566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638307647519) (lf 6510338137) (lf 3162431))) (node (node (node (lf 84122371432581) (lf 123154966773776) (lf 84122371432581) (lf 84122371432581)) (lf 1333122667527847972) (lf 99135754527523827993837576) (lf 140203773452495)) (node (node (lf 117110136348821) (lf 12215148598) (lf 117110136348821) (lf 117110136348821)) (lf 3959873587) (lf 941365585509941392) (lf 16712130775)) (node (node (lf 828750302635278472) (lf 12885778496) (lf 828750302635278472) (lf 828750302635278472)) (lf 12819341499) (lf 68725987057693) (lf 3293443)) (node (node (lf 53328528777241) (lf 15772467302) (lf 53328528777241) (lf 53328528777241)) (lf 140200551768223) (lf 64328208785445) (lf 3408201))))) (node (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (node (lf 53330676293657) (lf 16644923512) (lf 53330676293657) (lf 53330676293657)) (lf 35738356260913) (lf 107598678076773038304034852)) (node (node (lf 900803497552822404) (lf 138548129792016) (lf 900803497552822404) (lf 900803497552822404)) (lf 483363) (lf 110514274869385) (lf 909421)) (node (node (lf 7822230220957683957892) (lf 1597603) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550856883) (lf 14698586323) (lf 16577781975)) (node (node (lf 50029859676187) (lf 13422362691) (lf 50029859676187) (lf 50029859676187)) (lf 16845889723) (lf 123709890977949) (lf 3514795))) (node (node (node (lf 2483200005) (lf 3375461) (lf 2483200005) (lf 2483200005)) (lf 123708011454617) (lf 581699) (lf 9076870067985174806694)) (node (node (lf 113810124972175) (lf 126454038577176) (lf 113810124972175) (lf 113810124972175)) (lf 11879686309) (lf 1794255) (lf 1007715)) (node (node (lf 100615582834835) (lf 16643981347) (lf 100615582834835) (lf 100615582834835)) (lf 103915996881045) (lf 1761367) (lf 8389615675)) (node (node (lf 85837127663781805736230924) (lf 16913031292) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115557187741) (lf 9298154428528259072156) (lf 3211559))) (node (node (node (lf 2617434119) (lf 3391859) (lf 2617434119) (lf 2617434119)) (lf 6778363941) (lf 1630279) (lf 8121032777)) (node (node (lf 12013707411) (lf 117658213859356) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 8707854109071898083468) (lf 2056371)) (node (node (lf 7895918115861830975622) (lf 12080472116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015777091735) (lf 1108007568553853078) (lf 1139548161054572732)) (node (node (lf 86441664369572614550765582) (lf 1736811) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 9298023808194401697948) (lf 140202699612375) (lf 3391797))) (node (node (node (lf 40133852209159) (lf 3211649) (lf 40133852209159) (lf 40133852209159)) (lf 56628540203047) (lf 127007486173319) (lf 2056427)) (node (node (lf 117108257235091) (lf 117658348077086) (lf 117108257235091) (lf 117108257235091)) (lf 401425) (lf 6510223437) (lf 16980549813)) (node (node (lf 88520954929301) (lf 136351656640566) (lf 88520954929301) (lf 88520954929301)) (lf 136902151184565) (lf 14967087323) (lf 1024097)) (node (node (lf 18144022470673) (lf 15772418144) (lf 18144022470673) (lf 18144022470673)) (lf 106115691372719) (lf 123710025113761) (lf 3408193)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 106113677910169) (lf 2081003) (lf 106113677910169) (lf 106113677910169)) (lf 106115691421857) (lf 108203214755541699262988326)) (node (node (lf 95117487743109) (lf 10200834072) (lf 95117487743109) (lf 95117487743109)) (lf 1532077) (lf 128106595131529) (lf 892977)) (node (node (lf 47830433718291) (lf 1736867) (lf 47830433718291) (lf 47830433718291)) (lf 33538661720085) (lf 14698569875) (lf 8121032793)) (node (node (lf 102814874558611) (lf 14362001475) (lf 102814874558611) (lf 102814874558611)) (lf 35738222026805) (lf 123709890928845) (lf 3178773))) (node (node (node (lf 13221568645) (lf 3506533) (lf 13221568645) (lf 13221568645)) (lf 8265006124671624773784) (lf 1630403) (lf 57731273498697)) (node (node (lf 44531361898505) (lf 138548666662936) (lf 44531361898505) (lf 44531361898505)) (lf 11611185293) (lf 7315497029) (lf 679987)) (node (node (lf 118208171548823) (lf 2080803) (lf 118208171548823) (lf 118208171548823)) (lf 9002839869819446395028) (lf 103367511432038939215151174) (lf 17114816731)) (node (node (lf 88521223348365) (lf 117661166649416) (lf 88521223348365) (lf 88521223348365)) (lf 139100906021021) (lf 53332690001951) (lf 3375401))) (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (lf 55528894341157) (lf 56630687948871) (lf 136904835915977)) (node (node (lf 12013756563) (lf 136349911810076) (lf 12013756563) (lf 12013756563)) (lf 11745419407) (lf 14966989007) (lf 9224480056518695862450)) (node (node (lf 7896026205551422750854) (lf 17047126068) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9076653869361651925158) (lf 53332287348761) (lf 140204578824415)) (node (node (lf 105014166282391) (lf 2080980) (lf 105014166282391) (lf 105014166282391)) (lf 1564735) (lf 122609976598687) (lf 3522869))) (node (node (node (lf 1677860873) (lf 98965710602256) (lf 1677860873) (lf 1677860873)) (lf 127005875364007) (lf 8486466154191170060422) (lf 7315693613)) (node (node (lf 99516339658901) (lf 15771877406) (lf 99516339658901) (lf 99516339658901)) (lf 97318457409680) (lf 123709085573321) (lf 8121147479)) (node (node (lf 101715094462601) (lf 13087801408) (lf 101715094462601) (lf 101715094462601)) (lf 1116998273120780468) (lf 16846151899) (lf 991297)) (node (node (lf 35736342749209) (lf 15435874404) (lf 35736342749209) (lf 35736342749209)) (lf 140200686117039) (lf 123709958095008) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (lf 123708011454623) (lf 106115557171361) (lf 131407277777095)) (node (node (lf 918820095555379332) (lf 105563317338136) (lf 918820095555379332) (lf 918820095555379332)) (lf 1925295) (lf 1044949476249747592) (lf 974965)) (node (node (lf 47830433718279) (lf 15033720928) (lf 47830433718279) (lf 47830433718279)) (lf 11363716796102272647188) (lf 134705007206597) (lf 136905708437736)) (node (node (lf 981871590655615122) (lf 819267) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738221977629) (lf 123709890863261) (lf 3473689))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (lf 417827) (lf 55530505183301) (lf 8121032807)) (node (node (lf 7674638247921714299016) (lf 10940022812) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8707709976289488437388) (lf 15906513101) (lf 2007267)) (node (node (lf 100615985488019) (lf 12080144436) (lf 100615985488019) (lf 100615985488019)) (lf 34638307680295) (lf 103367511432038939215052822) (lf 8389615677)) (node (node (lf 8117414157133615939724) (lf 15772221512) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557073053) (lf 140202833862875) (lf 3506473))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (lf 94569074278532) (lf 118211393167559) (lf 136355080093896)) (node (node (lf 15944596496403) (lf 10940039198) (lf 15944596496403) (lf 15944596496403)) (lf 16040452239) (lf 16040714439) (lf 8121131061)) (node (node (lf 48929945329673) (lf 109963377180726) (lf 48929945329673) (lf 48929945329673)) (lf 9076653868811560468630) (lf 66526963769417) (lf 1148555360443678910)) (node (node (lf 122606218076311) (lf 14362173526) (lf 122606218076311) (lf 122606218076311)) (lf 35738356211743) (lf 9371954918371161129118) (lf 3506487))) (node (node (node (lf 84122371432583) (lf 109960827043856) (lf 84122371432583) (lf 84122371432583)) (lf 1035927981531652258) (lf 40136939708425) (lf 130307833036972)) (node (node (lf 117110136316053) (lf 12080021539) (lf 117110136316053) (lf 117110136316053)) (lf 3691421747) (lf 114912724066449) (lf 7986667575)) (node (node (lf 720660063086346376) (lf 123158187999296) (lf 720660063086346376) (lf 720660063086346376)) (lf 1531963) (lf 9224371956933029675162) (lf 3195139)) (node (node (lf 53330676293663) (lf 16912449636) (lf 53330676293663) (lf 53330676293663)) (lf 140200551866527) (lf 6913040483) (lf 3342661)))) (node (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (lf 123705863938193) (lf 869299194036617376) (lf 131407143297191)) (node (node (lf 87420906365063) (lf 14228324376) (lf 87420906365063) (lf 87420906365063)) (lf 1417261) (lf 1695949) (lf 1007735)) (node (node (lf 47830836371463) (lf 15436374118) (lf 47830836371463) (lf 47830836371463)) (lf 101716973740181) (lf 1098999269653364884) (lf 136905708339384)) (node (node (lf 1286173) (lf 1925187) (lf 1286173) (lf 1286173)) (lf 68723570810925) (lf 139103053717661) (lf 3490077))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (lf 1466531) (lf 117111478853765) (lf 860261)) (node (node (lf 1543675923) (lf 10469531676) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 13758931085) (lf 2023635)) (node (node (lf 118208171532423) (lf 117659824472116) (lf 118208171532423) (lf 118208171532423)) (lf 11437512780695877238806) (lf 1108007568553951430) (lf 8389369917)) (node (node (lf 52231030448159) (lf 14363033686) (lf 52231030448159) (lf 52231030448159)) (lf 139100905971885) (lf 123710025162911) (lf 3260715))) (node (node (node (lf 13356032135) (lf 3441021) (lf 13356032135) (lf 13356032135)) (lf 6912598055) (lf 118210990497927) (lf 1007723)) (node (node (lf 29138736029701) (lf 10603749406) (lf 29138736029701) (lf 29138736029701)) (lf 4362477613) (lf 16040714383) (lf 16980582645)) (node (node (lf 10330573015638421454868) (lf 12214632502) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 106115288719513) (lf 1794139) (lf 9408965512754617893054)) (node (node (lf 8191210140627843104910) (lf 17047404630) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 11732417495893935505438) (lf 6510288929) (lf 3277119))) (node (node (node (lf 110510650499205) (lf 9664495632) (lf 110510650499205) (lf 110510650499205)) (lf 1333122666856742920) (lf 99135754527527676485877768) (lf 140203773452463)) (node (node (lf 117110136283269) (lf 12885426211) (lf 117110136283269) (lf 117110136283269)) (lf 3691405331) (lf 1728595) (lf 16712130743)) (node (node (lf 828750302635262088) (lf 15772155968) (lf 828750302635262088) (lf 828750302635262088)) (lf 12685107379) (lf 12839366271999406604316) (lf 3326211)) (node (node (lf 53328528777233) (lf 136354877866086) (lf 53328528777233) (lf 53328528777233)) (lf 7084410014100092207262) (lf 107598678076773038304280644) (lf 3457353))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3293515) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106113677910173) (lf 16912449643) (lf 106113677910173) (lf 106113677910173)) (lf 11806208975238779502624) (lf 1892455)) (node (node (lf 24740957921293) (lf 17046831120) (lf 24740957921293) (lf 24740957921293)) (lf 10994736881380318609442) (lf 128107132035271) (lf 7449976881)) (node (node (lf 7822230220957885309060) (lf 13422362659) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12282388627) (lf 14295916691) (lf 16577781943)) (node (node (lf 10404369013426501156891) (lf 13423370312) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12550824091) (lf 139103053766869) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3391845) (lf 4630683653) (lf 4630683653)) (lf 123708011454609) (lf 680003) (lf 1908841)) (node (node (lf 113810124955783) (lf 10201423896) (lf 113810124955783) (lf 113810124955783)) (lf 12685025453) (lf 1794243) (lf 1007667)) (node (node (lf 118207768879251) (lf 16644333688) (lf 118207768879251) (lf 118207768879251)) (lf 6936804533563976614036) (lf 48934106488855) (lf 17114833147)) (node (node (lf 103914654638235) (lf 2080835) (lf 103914654638235) (lf 103914654638235)) (lf 139101174472891) (lf 1826911) (lf 3227943))) (node (node (node (lf 4764917767) (lf 3473779) (lf 4764917767) (lf 4764917767)) (lf 3557072901) (lf 47834058006599) (lf 991337)) (node (node (lf 14161191059) (lf 123155772080156) (lf 14161191059) (lf 14161191059)) (lf 11879702671) (lf 1695823) (lf 1859795)) (node (node (lf 7896026205551489900690) (lf 15772057652) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 105015642841255) (lf 9076798001593970114710) (lf 1139548160517701820)) (node (node (lf 88521357615255) (lf 1925332) (lf 88521357615255) (lf 88521357615255)) (lf 9298023808194401632412) (lf 122610245099679) (lf 3424565))) (node (node (node (lf 1677795333) (lf 83572547584016) (lf 1677795333) (lf 1677795333)) (lf 56628540137479) (lf 127008023044231) (lf 1941613)) (node (node (lf 117108525670547) (lf 123155906297886) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783057) (lf 6510223433) (lf 16443416757)) (node (node (lf 101715094462613) (lf 138550679928886) (lf 101715094462613) (lf 101715094462613)) (lf 136901614280857) (lf 14832853203) (lf 1024065)) (node (node (lf 35736342749213) (lf 136354475212896) (lf 35736342749213) (lf 35736342749213)) (lf 106115691372703) (lf 123709890896033) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (node (lf 123705863954585) (lf 138555109113976) (lf 123705863954585) (lf 123705863954585)) (lf 106115691389089) (lf 108203214782563847118569510)) (node (node (lf 95118293082253) (lf 10939990040) (lf 95118293082253) (lf 95118293082253)) (lf 1925293) (lf 1044949476249747652) (lf 7315529777)) (node (node (lf 30238650343447) (lf 14362001443) (lf 30238650343447) (lf 30238650343447)) (lf 11363464594523139899412) (lf 8043744303020015894674) (lf 13872496543863466164312)) (node (node (lf 120407060603027) (lf 14362894422) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026781) (lf 139103322218709) (lf 3277077))) (node (node (node (lf 10000375941) (lf 3539301) (lf 10000375941) (lf 10000375941)) (lf 1335331) (lf 1728707) (lf 7047274597)) (node (node (lf 97317584773257) (lf 17046896664) (lf 97317584773257) (lf 97317584773257)) (lf 15906218149) (lf 5167947789) (lf 111830139851395718072385586)) (node (node (lf 100615582834823) (lf 2080931) (lf 100615582834823) (lf 100615582834823)) (lf 9002857884217955877012) (lf 103366625961301253300994070) (lf 17114816699)) (node (node (lf 103914654638229) (lf 123158724870216) (lf 103914654638229) (lf 103914654638229)) (lf 106115557138605) (lf 52232909938719) (lf 3408169))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (lf 55528894275589) (lf 56630687883271) (lf 16644907238)) (node (node (lf 14161240211) (lf 138548935098396) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 16040730831) (lf 2007157)) (node (node (lf 1253401) (lf 105565330604086) (lf 1253401) (lf 1253401)) (lf 9076653869361651925142) (lf 66526426882121) (lf 140204578693311)) (node (node (lf 122606352326807) (lf 123159664394326) (lf 122606352326807) (lf 122606352326807)) (lf 35738356244535) (lf 140202699579551) (lf 3359031))) (node (node (node (lf 40133852274697) (lf 100065222246416) (lf 40133852274697) (lf 40133852274697)) (lf 127005338427527) (lf 8486466157489704943750) (lf 68726792429645)) (node (node (lf 117108525703317) (lf 136350046027806) (lf 117108525703317) (lf 117108525703317)) (lf 105564995960976) (lf 114912858284177) (lf 8121147447)) (node (node (lf 88520954912905) (lf 109964048269376) (lf 88520954912905) (lf 88520954912905)) (lf 1116994424628740248) (lf 14967070875) (lf 8120967233)) (node (node (lf 53328528793625) (lf 876644) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117023) (lf 1013431976714698912) (lf 3178821)))) (node (node (node (node (lf 1335443) (lf 3178845) (lf 1335443) (lf 1335443)) (lf 106113677893785) (lf 869299194305118384) (lf 131407277777063)) (node (node (lf 918828891648401540) (lf 10201096216) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532067) (lf 1044949476249731208) (lf 958563)) (node (node (lf 47832447000599) (lf 819235) (lf 47832447000599) (lf 47832447000599)) (lf 93091568025196665124454420) (lf 121510330671253) (lf 1121531563521933496)) (node (node (lf 981886983952629915) (lf 1597540) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723839311925) (lf 139103322218653) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3506535) (lf 13221666949) (lf 13221666949)) (lf 811043) (lf 55530236715013) (lf 7047274569)) (node (node (lf 7674638256168252850316) (lf 98966515908636) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1433647) (lf 14027432077) (lf 2007251)) (node (node (lf 118208171532435) (lf 13087703092) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579116744491030) (lf 103367511432038389123694614) (lf 68727732019261)) (node (node (lf 8117414155484147122316) (lf 136352864600136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139101174472877) (lf 123710025195679) (lf 3522857))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (lf 98967120789636) (lf 127007486189767) (lf 893035)) (node (node (lf 29138736029715) (lf 98966650126366) (lf 29138736029715) (lf 29138736029715)) (lf 8781505959783715618958) (lf 13893165199) (lf 8389566565)) (node (node (lf 48930482233353) (lf 14228570166) (lf 48930482233353) (lf 48930482233353)) (lf 106115288719541) (lf 53332287234073) (lf 1148555360443547838)) (node (node (lf 7010483411371519295630) (lf 15772336214) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738356146207) (lf 9371950412022486253726) (lf 3522871))) (node (node (node (lf 110510650499207) (lf 14228258832) (lf 110510650499207) (lf 110510650499207)) (lf 1035923583015338118) (lf 99135754527527676485877828) (lf 1957999)) (node (node (lf 99516339626117) (lf 12080930868) (lf 99516339626117) (lf 99516339626117)) (lf 3959857203) (lf 123709085556881) (lf 17114800375)) (node (node (lf 828750302635278484) (lf 12885721152) (lf 828750302635278484) (lf 828750302635278484)) (lf 4228358203) (lf 1810525) (lf 3227907)) (node (node (lf 18143888220177) (lf 2080868) (lf 18143888220177) (lf 18143888220177)) (lf 140200551833775) (lf 1053968771877191842) (lf 3342663)))) (node (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (lf 123708011454621) (lf 869298094524989600) (lf 9076870068535266394310)) (node (node (lf 96216999387271) (lf 117657945423896) (lf 96216999387271) (lf 96216999387271)) (lf 4094042157) (lf 1679555) (lf 974947)) (node (node (lf 47832447049751) (lf 1925155) (lf 47832447049751) (lf 47832447049751)) (lf 103916265447589) (lf 1098995421161226388) (lf 136905574121656)) (node (node (lf 33537051025429) (lf 16643981379) (lf 33537051025429) (lf 33537051025429)) (lf 68723570810909) (lf 139103053652125) (lf 3359007))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (lf 1859747) (lf 117111747289221) (lf 66527500738633)) (node (node (lf 82814444134824463330082835) (lf 13087506460) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228243495) (lf 15906611405) (lf 2023603)) (node (node (lf 118209782210711) (lf 123157382692916) (lf 118209782210711) (lf 118209782210711)) (lf 11437512784544503480342) (lf 999917328870719638) (lf 114852565098911132447113276)) (node (node (lf 52231030431771) (lf 15034122336) (lf 52231030431771) (lf 52231030431771)) (lf 139100905971869) (lf 140202833862863) (lf 3309867))) (node (node (node (lf 7305658333200028598407) (lf 3473789) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3691307015) (lf 127007083520135) (lf 1941739)) (node (node (lf 10182728842672787832836) (lf 13087522846) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 401453) (lf 8781650092566125265038) (lf 16712114389)) (node (node (lf 10330573011789929414664) (lf 126456051843126) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 136902151184567) (lf 6376104027) (lf 1024121)) (node (node (lf 8191210140627843072142) (lf 15033204832) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115691405495) (lf 106389051217826615441096736) (lf 3309887))) (node (node (node (lf 110511187370117) (lf 126453501706256) (lf 110511187370117) (lf 110511187370117)) (lf 1333122667527847944) (lf 99135754527527676485861384) (lf 131407143362735)) (node (node (lf 6641530511650192507012) (lf 12886237248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282405043) (lf 6107619411) (lf 17114783975)) (node (node (lf 1269787) (lf 136352327729216) (lf 1269787) (lf 1269787)) (lf 12685107355) (lf 12839492372788972978204) (lf 3350935)) (node (node (lf 53330676293661) (lf 138553901154406) (lf 53330676293661) (lf 53330676293661)) (lf 9371810785588751483038) (lf 107598678076773038304280612) (lf 3490121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2e1a586bf06a5 0xc9e19386b90661 0xa6a1a9c2ff069d 0x209a50ac3e307da) (w 0x1a84297482790b6 0x1e24405852f8a6a 0x153429ac1610f22 0x12f404b46a18b5a)) (q (w 0x1d2c3598746812f 0x16b42a6852e8e8f 0xec41b1832a8e97 0x1c042e5853c942f) (w 0x202e431880a9433 0x28762978a1b8ff2 0x287e224863708f6 0x1f5430686ab0679))) (q (q (w 0x20443c18785106a 0x18dc130852f101e 0x1f3a3c1c6f50892 0x288e3c88a2190c6) (w 0xfdc3aa82cf06a9 0x1d1c1d683c10536 0x1af43618752944b 0x6e41bf819a944f)) (q (w 0x202c3c84a298366 0x584516c5311457 0x28c60378551145f 0x28ce35186ad0a61) (w 0x146e29186b70a35 0x1b8c3a086c30a39 0x28d617a833a8a47 0x1c9c3a04a37823e)))) (q (q (q (w 0x150251dc6e31473 0x28fe0968a3d8e02 0x1512520c11f0a65 0x115429fc53f0d7a) (w 0x10f428f4a438b72 0x1b0c3598a4581fa 0x292606d8312948f 0x292e3568699072a)) (q (w 0x28e23a5c1110e95 0x252c4a68a398dba 0xecc3a14a4d9292 0x27244b889cb0dba) (w 0x1b843728a0e949f 0x260410a88f094a3 0xfac14d4a5393d2 0x8340bd43e187c2))) (q (q (w 0x295e2fa860894ab 0x147252cc7270e89 0x8544bf4a5b81ea 0x284a52ec9e711de) (w 0x1c6435d86f70e86 0x298642d87e494bf 0x1c7638f86b10e39 0x22bc37383b314b1)) (q (w 0x1c7e44e8895115a 0x298e1d986e514b1 0x210e3c488430d5d 0x17b2532c6df0e29) (w 0x1d12533c2150b86 0x1c52534c727077a 0x29b637c8a6b8c9a 0x29be4f089af13ce))))) (q (q (q (q (w 0x203a3e3c84f0f8d 0x1f0a538c835107e 0x29d619c8a739442 0xd3a53bc3f90695) (w 0x207a53cc70307f2 0x29843e2481f9042 0x29ee1878a61880e 0x29e64c18a79129d)) (q (w 0x29f63c087c50629 0x1c6253fc45b0a85 0x16f42a04a818dba 0x2a1621d85189507) (w 0x1512543c7270e85 0x151638085cf08ba 0x14fa544c6e714b5 0x28843f14a8b88ba))) (q (q (w 0x1f9c3e38318951b 0x1f1e53d84070d36 0x273253dc6bf0655 0x2a3e48689c7142a) (w 0xce2548c43b0a35 0xbd418a4a938f9e 0xc6434d830e952b 0x1bdc37d89dc861f)) (q (w 0x1b8436e894a8633 0x252407a89c8952f 0x1e163c2879c9533 0x1e7636e86e31391) (w 0x273254dc6e31275 0x2a6a54ec94d01ea 0x206c4034a9b8dca 0x2a7e143849b0f7e)))) (q (q (q (w 0x1c62550c6fb0e31 0xc0c1954aa38dfa 0x117400d4aa581d2 0x2aa61d98744954f) (w 0xfbc20e4aab8dca 0x1dfc3e04aad841a 0x29d454a47c1850e 0x1f1442d884c94eb)) (q (w 0x2ac6281851c955f 0x29d617a86ef14e9 0x77a559c703069d 0x1aac3014ab587de) (w 0xefc3728744956f 0x2aee395829a9573 0x24ea51fc5cf147d 0x147255ec0ed01de))) (q (q (w 0x125255fc59d0dc6 0xa6a560c4930962 0x216c3e24ac3854a 0x249c4d0801a958b) (w 0x2b1e41087ca9343 0x146a564c45d0a85 0x2b2e21d859b01ce 0x2a9a1f9c3f30535)) (q (w 0x8944b84aa7885a 0x8944b94acd937e 0x85c4ba4acf939e 0x199c3a34ad18432) (w 0x83c2c785ec95a7 0x2b5e154829a95ab 0x209456cc8631061 0x1af4365835095b7)))))) (q (q (q (q (q (w 0x2b7e56d860c95bb 0xd42570c7290ae9 0x1efc1434ae38e06 0x2b9637b87188f7f) (w 0x2b9e371858f14b1 0x2ba610785c30be1 0x2ae2575c56b0bd9 0x12e42544aed8b2e)) (q (w 0x17c42f984d30aca 0x2bc635c874095df 0x63c2ba4a25944a 0x170c55a418f8a1a) (w 0x1e043e84ab5842a 0x2a5417a87c50676 0x5f23c0c6ef0daa 0x6a579c21701da))) (q (q (w 0xd4246fc8d511be 0x8ec11e88fb0e12 0x85c1dc841e95eb 0x2be6427885c95ef) (w 0x2a4257dc5690d99 0xd9c49d4afd8b36 0x216c3d74aff913a 0xc4413d8b018f8a)) (q (w 0x2c0e12482e30c7a 0x1f5c29b87871025 0x2c1e37c8714960b 0x90413d4b098c36) (w 0x2c3639387529617 0x1dda587c07110cd 0x2c4600387bb1092 0x1ec2589c3bd0535)))) (q (q (q (w 0xeac58947b1909e 0x2c5617a83109627 0xce258bc2ff0659 0xf0414d4b1985ea) (w 0x9243014b1b875a 0x1df63bf877c963b 0xa6a3bfc30301a1 0xcb419583f10556)) (q (w 0x20421f8c2ff06a6 0x2c7e3ea88119042 0x18f4590c24904f5 0x92432186029647) (w 0x28de37a8a36964b 0xcf2593c72f0535 0x4443504b1f963e 0x1ffe41087fe8d43))) (q (q (w 0x1e1c3cc4b298f6a 0x10741da83e08f33 0x1a595c207083e 0x2a4a3bbc7790eee) (w 0x190c23d47798f12 0x2cb633489b09527 0x2a4a597c06d02c1 0xbfc1944a9380e6)) (q (w 0x1ede3c387b69663 0x11f23ebc7870fad 0x2cce03984e70c92 0xa1a3c3c7870f99) (w 0xd6c58b4b119622 0x2cd62738476962f 0x126a3ddc7bb050d 0xe8c14d4805900a))))) (q (q (q (q (w 0xeec1d4829a966f 0xeee18d86cc8753 0x15d241ec83f1079 0x2ce639685c90316) (w 0x1f163e2885b0f25 0x209c3fd4b3b82c6 0x2cfe1718b22967b 0xcaa5a0c8270f5d)) (q (w 0xaac1954b43806a 0x1ff641f87fc968b 0x3341844b478f2a 0x2d2e1ad8b309693) (w 0x22ea5a6c35b06a5 0x27d25a7c20503f6 0x202c3e14b518492 0x1ece41f87b296a7))) (q (q (w 0x2c7c2994b558f2a 0x1bd408b82f516af 0x2d6e1f4875496b3 0x582593c665164d) (w 0x7bc3504b5d8226 0x1bd41ea833e8d43 0x2d86393875496bf 0xcde19f86a3066d)) (q (w 0xcfe4b9835f12b1 0x2c225b1c11111b1 0xac41e14b098dba 0x2d9e3e2831496cb) (w 0x1c525b4c2f50679 0xd6c38b4b6b8dba 0x2dbe3b289ca96db 0x3740b14b099612)))) (q (q (q (w 0x924321827c96e3 0x1e243e7833c96e7 0x2dd603080b88f13 0x1a543cb8ac70625) (w 0x2d1e5a38160958f 0x34c2904b779666 0x141c18386cc96f3 0x39c0c480d096f7)) (q (w 0x1be45328b0896fb 0x1b7c38d461b8c36 0x2dfe43187ac9613 0x167428e47cf8f9e) (w 0x2e0e17088849703 0x272a5abc6f516ad 0xf5458c4b858dbe 0x2e262818540970f))) (q (q (w 0x2e2e1c483870d99 0x1c6a054c2cd0151 0x2cda5c6c3670dc2 0xa341e54b37875e) (w 0x8ec13943c5878a 0xf2e539831284e7 0x2db25c7c76713d1 0x10cc28d4b6d8dc2)) (q (w 0x2e4e3db827a9723 0x17fa5cac5030a3d 0x2e6618a8b978d56 0x1fb442787cd1052) (w 0x2c223e6c86110ba 0x2d540b1484f86d2 0x2176039864904fe 0x2e6e324807304fd))))))) (q (q (q (q (q (q (w 0x2e7636f86e11275 0x2e7e00b80130289 0x2e8629986a90c11 0x107420c82e7166d) (w 0x107c1748a149747 0xa941944ba58832 0x2e9e15487430d8a 0x2a7a5d4c4f90921)) (q (w 0x1c6254fc183030a 0x240a24bab8dbe 0x19f414d4bad8016 0x2ec615382ec975f) (w 0x2ece20e84190592 0x20a25dac6e11541 0x16e429e482995f2 0xbfc5a18b4a95f3))) (q (q (w 0x14242d9853c9687 0x4e42858542976f 0xa941934bb98e12 0x16ec3ab4bbb883e) (w 0x21d25dec70907d2 0x2cda5dfc07300da 0x24ea5e0c3b31412 0xed414d4bc38dbe)) (q (w 0x170c3ab43a5874a 0x2f165e18718876b 0x1fc253cca7911b5 0x44453c47f190b2) (w 0x9541944a798212 0xd425e3c28d0602 0x11ea5e4c05b00ba 0x1aa43064bcb967a)))) (q (q (q (w 0x2f3e50d847a979b 0xcb238dc64d0e35 0x2f46078817d0056 0x107420f83e50749) (w 0x2f5627985f297a7 0x20844164bd78b26 0x2f6e333874297b3 0x20d25eec80f0a59)) (q (w 0xaac12a4835907e 0x17c25efc32d0656 0x4cc57a4be18b7a 0x16cc2c285ec95eb) (w 0x20c65bf883097c7 0xd325bfc6770ea5 0x2f961f487550c2e 0x20a630288290e7d))) (q (q (w 0x5da415c83f1055 0x107241fc17b0052 0x2cdc1f08be78586 0xba41f04be9875e) (w 0xb5a5f5c419083e 0x2fa41f082e70146 0x2fa65f583af166e 0x14ca5f6c26d0699)) (q (w 0xf7c14d4bcd979a 0x1c0c1f4834c97df 0x89c17480b897e3 0xa4015832697e7) (w 0x192c31a89b297eb 0x2b0e1628ac297ef 0x2b0a5fcc0510c45 0x107c19583310602))))) (q (q (q (q (w 0x2fee07a851e8663 0x11fa5fec63d13e5 0x140c5fd4bff8866 0x12d42f94c018dce) (w 0x1df63be80069807 0x68c0d28087153d 0x16cc29f408783ca 0x30162dd853e953f)) (q (w 0x301e1f28be70699 0x2d6e35986b116b5 0xffa604c2e5110d 0xfdc1f94c0b86f6) (w 0x303614983c687e7 0xd32607c6770ea9 0xfdc3aa8c11859e 0xd42609c7030e4e))) (q (q (w 0x305617f83530596 0x2fb260bc5f50c15 0x30546054bed8e0e 0x2d141964c0b86a6) (w 0x30662dd8a3c968b 0x1d1415785930ce9 0x1afc19486bb0e86 0x21c260dc6e10e32)) (q (w 0x1fb43f54c1d85ca 0x307e161834a8fd7 0x1832610c0310371 0x302a611c4490bea) (w 0xbfc1958c1507e2 0x302e3788c2287e3 0xd4a611c2e510cd 0x2c4a1a9c3e90e06)))) (q (q (q (w 0x2a8a612c2ff1826 0xb944424c278dc2 0x30ae172887e9853 0x1e5a616c2e510ed) (w 0x15444db4bd997b2 0x30c61728874985f 0x51a619c2e510f9 0xd320a3c14b0022)) (q (w 0x13a4433414b80b2 0x2bd61998af490cf 0x147261acbf1125d 0xb245934c378b1e) (w 0xedc1d3829a9873 0xa2414983c89877 0x30ec1648b608793 0x30fe3628754987b))) (q (q (w 0xfa420e8c070592 0x10645d8841c9883 0x1072620c3e91882 0x147a60fc3e5183e) (w 0x11242964c43805a 0x1e8e3f687a2988b 0x26e23f6c6150ea5 0xf343ab4c478c96)) (q (w 0x1a9e35387210676 0x1b2c25d8b450ce9 0x163c52d851b0a46 0x197c2914a5b81ea) (w 0x296e07a858f14b6 0x3126478811f12cd 0x2c9c14d83f50ead 0x1b1432f874287eb)))))) (q (q (q (q (q (w 0xecc20c832b0662 0x312e3af8a128663 0x1d663ac86bb0eb5 0x1d6e17f83030299) (w 0x313601882ad04a9 0x2a204bc033012d 0x8e4626405580aa 0x9d611d82748153)) (q (w 0x11ba184c23d0611 0x1984341446f885a 0x11ae216846a8d07 0x11a2218c4310bed) (w 0x10bc2874469885a 0x110e21584428a1f 0x9da220c42b0881 0x10b423642778476))) (q (q (w 0x17de32f867288db 0x952339c65f0ce9 0x8e412b42558472 0x94e11c825284af) (w 0x2d3233ac6e11695 0x1bec5324b4b8dfa 0x2c5e3708b16969b 0x2db21c3c3871691)) (q (w 0xd5c1a94b498dfa 0x2b0e11c8ac286a7 0x9a2076c0ed142d 0x109422942698466) (w 0x1146212845088a7 0x2a5221cc4230871 0x1b945344a178daa 0x151609e854494d3)))) (q (q (q (w 0x2d0a54ac36315e5 0xd946134af386b6 0x1c6e37c871a9687 0x302a5b6c6e717f5) (w 0x1b5453a4bfb8c5a 0x2c9636d8b2494eb 0x2d7a599c5571665 0xef45d34b5f823e)) (q (w 0x2bbe2158aee877b 0x1f3253cc11714f1 0xa5c5e347cd8db6 0x2f1e1088bea974f) (w 0x2f92414c6d71051 0x8445f44be58e06 0x1a7634e86a697d3 0x1a353c7271449))) (q (q (w 0x1dd4003477b8ef6 0x2fe3c580be800f 0xa1a3bac7b9050d 0x200c24d42878f7a) (w 0x1ee6403849a8f17 0x158a24dc8090935 0x21143574563902a 0x1abe42386ae8f7b)) (q (w 0x2fa3cfc8630f3d 0x216c2b140bf90c6 0x1ef642d87bc8ac7 0x1e823cbc8210f2d) (w 0x215c3ed47a19042 0x1dd642b87748fb7 0x1a3c5c8570f15 0x21243d3400790b2))))) (q (q (q (q (w 0x1fce41d87f28f4f 0x1e6a143c83b050d 0x206c3bd479b9036 0x1ee640d87b88ef7) (w 0x6a3d5c7e10f55 0x10bc00d44a38946 0x10ae215801a885f 0x6a3f0c9010035)) (q (w 0x10b400d44218842 0x127e24f801a885b 0x6a253c4a70035 0x261c00d4803932e) (w 0x20264c5801a900f 0x6a40ac96d0035 0x26a400d481b934a 0x20ee4c7801a9043))) (q (q (w 0x6a422c9530035 0x226400d48479336 0x215e4c9801a9093 0x6a42cc9370035) (w 0x64254401b917e 0x216e48284a88033 0x12a2007c00f0951 0x248c42d4015802a)) (q (w 0x10c611f84308953 0x1f821c3c23d070d 0x240c21047e1845e 0x216e3708af28843) (w 0x201a401c9191005 0x243440448079212 0x205647f88149013 0x208240dc92b1035)))) (q (q (q (w 0x244441d4821925e 0x211647d88449077 0x2122423c91d108d 0x245442b4849911e) (w 0x216647b885890af 0xef200dc8b50035 0x1b6c58143bd8dca 0x22662058c3c90c7)) (q (w 0x2e62353c7030d4d 0x2a3420348bf8492 0x1812480c3d5146e 0x2adc18849058492) (w 0x10f421749238492 0x163c28e851b0a0e 0xe5c46749378dc6 0xbdc5884953872a))) (q (q (w 0xc4c123896d85f2 0xac12a4987861e 0x248a4c5c32d168a 0x248e36d8ac5104e) (w 0x3c00a80191341 0x209c2ff498f940a 0x4bc09289a09327 0x266e5cb8310932f)) (q (w 0x26961ea811f0675 0x524d4c7d70675 0x1d12512c5b50b7e 0x2ade3398a8d8562) (w 0x147428d84bb0d86 0x163c291c5230dc6 0x2c0e1e3832a95e7 0x2aca5cbcaaf0625)))))))) (q (q (q (q (q (q (q (w 0x153c4d54b9987e6 0x302e36989c097d7 0x2c343ab82d307f9 0x112c3bb4c3d8e4e) (w 0x3136298852f0a02 0x26aa627c63913ed 0x284a628c9c10c7e 0x18e44fa4c538ec6)) (q (w 0x315e31c89c098ab 0x27d255bcab70e81 0x10aa62cc6d10da6 0x1b544a04c5b8a0e) (w 0x12ec55b4c5d8da6 0x28ec3938c5f8a32 0x318e2c78c618dc6 0x2402632c181017d))) (q (q (w 0xf2c51b4901872a 0x31a61ea8c6785ea 0x1d5c3ac82a71871 0x173c1f7841d0832) (w 0x20ac2ff4c398e02 0xfb420e4c6b8f92 0x2fba44ccc3b1132 0x107c20c82e705d2)) (q (w 0xb9c1f2841c97df 0x1482636cbef1876 0x226420c4c6f8866 0xb1416880b09133) (w 0x31ce01a832898e3 0xb1414d8ba70602 0xcc420f8419077a 0x1fbe3f78438974f)))) (q (q (q (w 0xc9c63ac0a90371 0x31e6273847e98ef 0x12fc63dc2af0ce5 0x1d0c3a2832918fb) (w 0x2aea63fc6bb0d7e 0x2aee3a387450552 0x2c42640c6fb1755 0x1d5a641c25d04c6)) (q (w 0x1b945d34c858e4e 0xabc12a4ba78766 0x1b14194832b006a 0xa6a643c7470e8a) (w 0x1dda644c2e905ce 0x1b143a44c8b8216 0x23c048832f0ce6 0x323637281b90152))) (q (q (w 0x305a647c6c30a85 0x14e43664c9184c2 0x19dc2d387528a73 0x32563b589c89927) (w 0x325e119823104f5 0x220a64cc7991081 0x326e4938a051912 0x3276437821b1171)) (q (w 0x42c64fc2fd0675 0x2ff63238bfc8217 0x328638085cf1909 0x2a1a651c7011909) (w 0xfbc46c4ca58cce 0xfa44794ca792d2 0x2cc21f3cca707ce 0x12fc3394ca786ae))))) (q (q (q (q (w 0x13642e2898e9953 0x32ae3808b611946 0x25a656c72b0e89 0x6e42908c8d0566) (w 0x1b942ce80fb0e92 0x6e4054832e991b 0x32be372859d01f6 0x32c62e783ef1945)) (q (w 0x323665786c51919 0x1102657c2a504a9 0x9843064cb38072 0x108265bc5f5196b) (w 0x124265cc0e901fa 0x3234466445988b2 0x1472646c1e103f6 0x1b942ce8cbb81f6))) (q (q (w 0x32fe25f8744997b 0x32ae3938a871956 0x263a660c4551431 0x2a1c3a284bf0b0e) (w 0x16645424cc38e4e 0x30c07e8aa6998b 0x17142ba851d0a7a 0x3304662898f0b0e)) (q (w 0x1c9c28189270dca 0x3f428e4cc78e02 0x332e06a877a9993 0x1a4a666c2450bfd) (w 0x19dc0b08c999932 0x25944778753021e 0x172c2ab807309ce 0x26dc33383e907de)))) (q (q (q (w 0x331c5438cab1986 0x25fc50887270e02 0x27642818c8d0ee2 0x1b945fe8c950ed6) (w 0x5400c8814991b 0x1dc44bf4c95801e 0x323664683b30ed6 0x2082667c25f0679)) (q (w 0x3346506800f002a 0xd3a669c3ef0835 0x17fc48b4cd586ae 0x3366118823719af) (w 0x582645c1131915 0x5044104cdb80e6 0x337e087833a99bb 0x70a545c13d1515))) (q (q (w 0x2fd40424ce18f46 0x2dc05a840f009a 0x133c26a84dd0a8e 0x19cc2e582b3161a) (w 0x2a1c6558cc30b32 0x28443808cc714b2 0x220c1d989c90a06 0xb8c3b589d912fe)) (q (w 0x1b9464682d905ca 0x19a42fe4bf5829e 0x10a44ca89a3191b 0xa1c3ee4cab8846) (w 0x11023eec37707ba 0x2b22663c4bd0066 0x1b9c5224ac9827a 0x338e382853c948b)))))) (q (q (q (q (q (w 0x283a672c7011421 0x2fd43b58ce78eca 0x334e1038cd297eb 0x33a6382845b0a79) (w 0x9c21c877d0fe9 0xd5c1954ceb8846 0xfe46424ced85fe 0x33c632d85fe99df)) (q (w 0x33ce0a081391035 0x33d6119823104f9 0x33de46d85cf1305 0x305a023c0470c19) (w 0x214215ec2bd0572 0x17d438785ff1056 0x233a428c6d30dd6 0x33b267cc3b30762))) (q (q (w 0x11a67dc6e50766 0x1e6442a4047808a 0x33fe387816119fb 0x340650985cf11e1) (w 0x9f2681c5f50bf9 0xecc5984d0580e6 0x105a683c3570dca 0x1b143a24d0987d2)) (q (w 0x272a685c6e5065e 0x298c4d34d0d8dce 0x1482687c9a312d6 0x1cc23e4d118a06) (w 0x195e32b8cf09a27 0x33c637385031975 0x11f266ac2ff19a9 0xe421544e389c6)))) (q (q (q (w 0x345e03981629a2b 0xa025aec06316b9 0x29fa68cc24b00ce 0x1b946864d1b8a06) (w 0x347607e881a9a1b 0x1e5468fc7b304fd 0x348e5aa82809a43 0x1ffc4294d2582c6)) (q (w 0xecc4958bc09a4f 0x34a6103819a9783 0x325268ac2391a29 0x9043024c9592fa) (w 0x1dbc3b089809a57 0x34be087833c9a5b 0x34c628f84b90b45 0x10b2699c25906a9))) (q (q (w 0x5441d4d358032 0x34de4eb8019001e 0x2f7a69cc0ab0169 0x2914373830301d2) (w 0x11740a0854297bf 0x1bcc6484d3b8e12 0x34fe418827e9a7b 0x350637982611922)) (q (w 0x350e3ca87fd08fd 0x35162ff86a50e7d 0x1d626a3c81f0bbd 0x2d0413e4d4987de) (w 0x352e2fa82610c06 0x33a26a6c26104f9 0x12e42204ce98a06 0x3a46a7c51d0a3e))))) (q (q (q (q (w 0x2f640b14d518016 0x2cc442d82549aa7 0x1b3242dc35b0dc2 0x5468a474f8e9e) (w 0x355e00784409aab 0x356628e851f0972 0xcda6adc7d71071 0x1eb2511c1611446)) (q (w 0x6466847798ef2 0x173464a4cd1941a 0x34fc30645c78b8e 0x18bc2fa86f304c2) (w 0x35763cb81589a7f 0x4245bb4d5f8faa 0x140c29e8541088a 0x2d540b04b778df6))) (q (q (w 0x25ba6b1c27f1ac3 0x359e0398d658ee2 0x2ddc6b4c77112e1 0x2dde5fa8d651ace) (w 0x35642cc83210e89 0x17142e58727192a 0x1d9464089831302 0x25c44be86e10a06)) (q (w 0x2dde5fa8b770ee2 0x2dde5bb85571ac9 0x2fa45d182d3166d 0x28325e3c211178e) (w 0xca25f4c6650ea6 0x2fa26b3c23d0472 0x1b141964be98cc2 0x35b60d881009ad7)))) (q (q (q (w 0x1b846b7c3650e31 0x2fd45bb86fb17ea 0x35c61b28bb496ef 0x2ca6b9c4670a85) (w 0x22c01680a50996 0x171c2208c950a7a 0x147c55884b90b12 0x1bec370850301f6)) (q (w 0xd945a788db10e2 0x7bc10281e11902 0x8144b845c78406 0x2f1c43b4d758b8e) (w 0xd9448689c711c6 0x7bc10185c71aea 0x34d22e3cbf516ee 0x32d25bbc45508ba))) (q (q (w 0x542154bc78de6 0x35d6074842c9a6b 0x124a6bbc5031489 0x9ca6bccac10886) (w 0x35ee311861f059e 0x10c26bec2e51a7d 0x3a428f4d7f8cc6 0x31ce639832a9b03)) (q (w 0x2a1c28f865f1a69 0x8f4181831b063a 0x331455b86cd0b0e 0x19346bf87190e4e) (w 0x10b218dc6e10e2a 0x140c22e84831b02 0x1d944c04d359aee 0x330418d8d838ee2))))))) (q (q (q (q (q (q (w 0xc6e37d85031aee 0x2c346c2c2d30d05 0x32fc5434d879946 0x36260268490997f) (w 0x2fd42e3831b1ad1 0x171e3b889828637 0xe2c5ed431b8636 0x362e285842e97b7)) (q (w 0xc6a6c6c4430921 0x2fd437d86e11ade 0x363e04881b88637 0xc6c6c8c77112e5) (w 0xd6c612885a9b27 0x36563b289da90b7 0x216c3a182af0ce9 0xd6c3708727184a))) (q (q (w 0x365e08788e490b7 0x36661d98c7f0e31 0x1d944ed83650dc2 0xc6e5fa831b1b26) (w 0x2fd62818d350a79 0x34d62ac8557136d 0x11026c9c4450a79 0xf540e24d9b8976)) (q (w 0x99419c4d9d821e 0x26121e9c6f307a6 0x367e212842308ee 0xcda6d0c5c50a79) (w 0x11aa6d1c10f07aa 0x369e30a8da589aa 0x1604060800f0859 0x16c28c851f0b1a)))) (q (q (q (w 0x32e065850e9b53 0x17046d5c4ed0be1 0x1bdc34187549b5b 0x36c636f851e9b5f) (w 0x36ce03f80f102f9 0x2eee50a83af1775 0x2d82198c6e50661 0x1bf45404db58e06)) (q (w 0x36e62c7851a9b6f 0x5ec08280110105 0x22626ddc83f02ee 0x95244cc3e90e06) (w 0x4cc0bb4dbd8072 0x37066d387529b7f 0x5e25fcc04f17f1 0x9da6e1c351009e))) (q (q (w 0x187602e82cf0c3a 0x20126e2c07b02f9 0x2b742a14dc7888e 0x18543414add8266) (w 0x134c2354dc989aa 0x5ea6e6c5411b97 0x1d603a820b0252 0x373e0bb804d02f9)) (q (w 0x9526e8c43d04a9 0x37561968dd3968a 0x1c5a6ebc6e70655 0x186c3104dd98df2) (w 0xb4c608461b8c3e 0x376e28185429823 0x2d2a6e8cdd10a35 0x52e17f86fd0296))))) (q (q (q (q (w 0x1b843938c250e89 0x19f461f8bf09bbb 0x16413b4c3f84da 0xee42ce8a589bbf) (w 0x378e15484169bc3 0x37962978a710c11 0x32362fa86d71919 0xe926f3ca710c19)) (q (w 0xfbc20c87590592 0x32126f4cb2b040e 0x30445934deb8dee 0x37b61f987590eae) (w 0x2c26f7cb451b79 0x37441964df18062 0x202c56c8ba09ba3 0x2cc41ef8ac29743))) (q (q (w 0x2cc62c787469587 0x376a636c22718d9 0x18a42ff4df38282 0x7540d94df58bea) (w 0x8d419c41b3839e 0x45c2994df78466 0x37ee510884a9bf3 0x37f628c80370a39)) (q (w 0xc0c68a4dff8dbe 0x2372700c3270656 0x5720c5c8bd0316 0x7ec0c54e0381b6) (w 0x30c2104e0583de 0x1b7c6ff851d1c0f 0x38264c4856b0ae2 0x108c21286271669)))) (q (q (q (w 0x5c42f64e0b8ffa 0x383e37b89a69c1b 0x38463ac82d503bd 0x2622703c0f31c0d) (w 0x20946554e138dc6 0x385e11285ec9c2b 0x38244cf876b1322 0x1c3a70cc56f0ad6)) (q (w 0x1b9c28e4e1b8c96 0x15ac2b889891972 0xc4c069851c9c3b 0x20343c387bd0e6a) (w 0x109c2128df91026 0x1b5417a86ef0852 0x85406481429c3f 0x15bc2b885ed1832))) (q (q (w 0x212c3874e218ad6 0x1a743de4e239016 0x204c40686b10fae 0x45c2a98df91c3e) (w 0x109c2128e21131a 0x15ac2b785710852 0x24d436a82f50dde 0x254470c88971c3a)) (q (w 0x2624704899f134e 0x30c01b80fe9c3f 0x15ac2b8851d0a32 0x38966fc898c9c43) (w 0x1b8c3a283b91c41 0x15cc70f89a31312 0x386670c8e1d0ad6 0x387607c843d0a35)))))) (q (q (q (q (q (w 0x386470fc76b1321 0x265270cce09133e 0x7fc0c54e218da6 0x1db44cf418b83ea) (w 0x38644b58e0903eb 0x109c2128a4083ff 0x382632086029483 0x28fa670cce11025)) (q (w 0x24c5144e198a06 0x86410781948127 0x109467085369453 0x642104ce1884e) (w 0x38a6325847a9c4f 0x1d62715c76d12d5 0x3c2104e2d8b7e 0x163c4c44e2f8032))) (q (q (w 0x77a719c9a31c63 0x66271ac5f109a2 0x2db271bc37f0762 0x38dc1958e010d96) (w 0x38de1b186e71c0e 0x38e60cb820d02ed 0x33419580ed06fe 0x1b9c1b18e370192)) (q (w 0x109471440ed9c0e 0x1c142a14e298846 0x108c1248e089c6f 0x2652704c6d50852) (w 0x33047134e3b8c82 0x15544c289a7087a 0x1b8c2cc89910a3e 0x1c3c39a89a30b1e)))) (q (q (q (w 0x1e1c421884d0622 0x38244178825104e 0x140c71d89950492 0x1bbc2148427133a) (w 0x24d436a82f51c0e 0x25440ff898901da 0x1d7c4d145559c56 0x2644713c58f0e6b)) (q (w 0x38244ca4e3b8a96 0x3b449a884d104e 0x3824323870e9c13 0x1bbc2aa898d1c76) (w 0x262407689350daa 0x1556715895103fe 0x269a71dc3b90e8d 0x1c1453f4e3d8b76))) (q (q (w 0x10a42128cb494ff 0x38fe1dc8744996b 0x38ac0ff8e091311 0x147437187349c13) (w 0x26242aa8e070a06 0x108427680189c83 0x10ec21e82250be6 0x26144c88e070a36)) (q (w 0x1c3c2a7854b1312 0x26343778647133a 0x25440ff8e091c82 0x24d22aac5551c56) (w 0x155436a898901da 0x37e2076c1ff1c56 0x265418d86411c46 0x66457689910ab2))))) (q (q (q (q (w 0xcbc36283010606 0x38843778427084a 0x25440ff80ed112e 0x26222aac3b30dca) (w 0x1c3c2ac89911b72 0x19043018827109a 0x90421484231a2a 0x264459889889a2b)) (q (w 0x209c426870f0ab2 0x95432082af0c06 0x108c4ca8d150016 0x155412083b30852) (w 0x3b444b8e210dde 0x209c655455592a2 0x36e62e187589a2b 0x26222aac5550e69))) (q (q (w 0x269a2aac5551972 0x268c3b08991076a 0x65408183830dc6 0x1acc35880c30332) (w 0x382607c89889c0f 0x16643394e079c0e 0x1d7c4d187450e86 0x40c146837f0712)) (q (w 0x381c0618e090332 0x3b40ff80c30842 0x7540a14e078aaa 0x26646748a7f0192) (w 0x3b431f862b130a 0x16743a44ce98a06 0x202c6fc4e098dc6 0x1b8c6f089a69c43)))) (q (q (q (w 0x2642711c75f1346 0x3892720c76b15e6 0x1ccc2fe870d19d2 0x1f2440588431056) (w 0x268c1cf83130f86 0x388c45e80db1c82 0x10a42118427084a 0xbd407688970dde)) (q (w 0x155449a86d512a2 0x3b64c48e07132a 0x262406d8de11179 0x10822aac2f50626) (w 0x204a386c0c301f2 0x3b471547339352 0x26a63718c3681db 0xfd465f85d1001d))) (q (q (w 0x654146829306fe 0x1b744ce89030332 0x2642674c7270dee 0x66c1fd83b50ee2) (w 0x16743a2837f1636 0x240c37b872719d2 0x269c21086dd133a 0x47c2d68ce09c0f)) (q (w 0x33a667489a69c47 0x2c7621484231639 0x269a5c9cb93105d 0xfec1da4e258e4e) (w 0x2622720c6f70e4e 0x3b44cf81ff1c0e 0x16744c44e0792d6 0x6e401985209c87))))))))) (q (q (q (q (q (q (q (q (w 0x66c10389890e1a 0x1b743a286c30e56 0x7fc72183b90842 0x1c36076899f1c0e) (w 0x20ba703c4f10be1 0x391e18a8e458f0e 0x37e4515ca2b02b9 0x33a2725c1171c93)) (q (w 0x267c0ff84210e1a 0x1234041470d81da 0x1c740bc851f015e 0x2be1b484170832) (w 0x36c2a68a2b0e95 0xcac6408935131a 0x33a608781e9084a 0x261437d84550a85))) (q (q (w 0x39362a68557131a 0x393e2a084d30a85 0x1d2c728c98d0df6 0x39340ae87911016) (w 0x33a41b2893501b6 0x7a40578897021e 0x1b74212858f1322 0x63446e88bd1312)) (q (w 0x30c00583830322 0x6406680c9019e 0x5da057c99d097e 0xb1456b418d844a) (w 0x26744818419083e 0x85c10681968e97 0x392a56bc3690e96 0x3934640898d0dea)))) (q (q (q (w 0x36c10a89910b42 0x7840d488bd032e 0x1094195874b126a 0x2b5c44b84bf084e) (w 0x33a637d85408e97 0x7ec7268a2b0a65 0x2642515c427084a 0x36c5158e4b9c62)) (q (w 0x22f2515c1170dea 0x3240678a2b1c86 0x1d2c1b289351ca2 0x640578ad7112e) (w 0x26743a28743097e 0x32406780c30dba 0x14744c440af819a 0x28ae1b3832a8e97))) (q (q (w 0x33c3a587711c95 0x388a3a5c6dd0186 0x1d2c4b54ad78dea 0xd9419540af815e) (w 0x390e2cc8ab09c47 0xda45504e4b9312 0x2be71280ae9c9b 0xdfc1dc83691c71)) (q (w 0x7246f589a69c4b 0x32406181770396 0x11043268d7e8397 0x262453285990a3e) (w 0x1bdc39386cd0e82 0xd9c1e182b1134e 0x2c36e81890396 0xdfc06680cf0186))))) (q (q (q (q (w 0x16b42f68990819b 0x1f5440885370b4e 0x6ac49a82f5134a 0x65c08f83bf034e) (w 0x109437a80cd11ba 0x3364b5837f084e 0x620c4c7af0501 0x15042a184d31c96)) (q (w 0x3894066898d0df6 0x33c06186dd133a 0x390a066c0af0192 0x1b7461b41ab8dba) (w 0x7ec2a68e488397 0x45c37a8427084a 0x26440e589889c4b 0x62712c0db1c4a))) (q (q (w 0x262467481ab0b9a 0x65c49a8e25131a 0x25ac1dc83b3117a 0xdfc06688970e96) (w 0x30c06780c9015e 0x7fc4a8899d0e1a 0x147a057c0ed133e 0x1472066c51d0972)) (q (w 0x1d944c8470d9a62 0x382c357474b9346 0x34c657289a68d5f 0xdaa712ce450621) (w 0x32d44cc4e398616 0x1d2a724c6271c87 0x118450c474b815e 0x39462e58ce89c97)))) (q (q (q (w 0x394e37986371969 0x1d5a515c6e11455 0x262272ac3890706 0xda438e4e578b22) (w 0x396e3b389a29cb3 0x47c51b86f51609 0x16ec46e898d07aa 0x169c21384250b86)) (q (w 0x396a72ec9a7160b 0x1b5c6554e5b815e 0x2eac4c44e5f932a 0x25ac4d383690dee) (w 0x396e076899f1cb6 0x109c21281170a6d 0x398e10f85ee9cc3 0x1c54732c6df1311))) (q (q (w 0x39a64d386f71ccf 0x2032735c0ed133e 0x32d2736c6271a2a 0x2664737ccab15b6) (w 0x37e42a889850c9a 0x109c21286f51cda 0x1c845bf4e6d8c4e 0x109456c88430c12)) (q (w 0x1bcc70a8429084e 0x26342dd86270dee 0xbd44d186d91cda 0x2dfe4a88897126a) (w 0x22f436f85911561 0x385606980db1312 0x10840cc85911bf9 0x39c62818c190192)))))) (q (q (q (q (q (w 0x391e58e82491c8d 0x39b44c68e15132a 0xbd436c8e6b0c4e 0x2bc4d18951126a) (w 0x267c3a58e5b112e 0x39c44c44e1581da 0x1b8437b85bb1caa 0x1b5c68a88329cd7)) (q (w 0x209268ac6271346 0x261465585511c42 0x1b5c21384250c9a 0x388637a86271346) (w 0x263437a8d151c86 0x1bdc38a86271cd6 0x269c70a89950dc2 0x2bc3a58e5b112e))) (q (q (w 0x25440ff80ed133e 0x3b610985f0815f 0x26220ffc6070ca1 0x2664233853d0a06) (w 0x16ec37d847103fe 0x14f4284819a83ff 0x1d2e008845d0a8a 0x39543a581ff1309)) (q (w 0x7fe37d80af0b76 0x1d2e29e805b0a81 0x66a0ffc1ff134d 0x193456484311716) (w 0x1bec3a5856f0022 0x1fec4138e5e9593 0x155c039847b1a2b 0x1b7c2818ac9130a)))) (q (q (q (w 0x10940ff89911312 0x189c0578423133a 0x173c0cd41ff9346 0x140c3a58b8b0ade) (w 0x385637d80110dbe 0x3bc0cc8d7f1715 0x119c2318015019a 0x140c3a585430ade)) (q (w 0x225c09889890dbe 0x2bc008899d03fe 0x10c45c541ff8df6 0x540d580ef0332) (w 0x4c42a1846708c6 0x1d2c2b786dd0022 0x1aba721c6fb0a06 0x1b6c36685570e42))) (q (q (w 0x24d41c3899105ea 0x6640cd8cbd0b7a 0x109c4ca84311716 0x15bc00889510852) (w 0x2b244c286fb0e96 0x390c44b86dd0a06 0x10c64ce80af03fe 0x1464357c4bb0ce5)) (q (w 0xdfc1c4859d1c12 0x7540cd8195051a 0x15bc21884670a86 0x2bc00885030e96) (w 0x7560ff86dd0df6 0x26220ffc4630a7d 0x140c3a541d583aa 0x1e843ea44318df6))))) (q (q (q (q (w 0x75437d8e6688c7 0x1334284801483ab 0x125456085430a7e 0x2b0602780590df6) (w 0x150a564c6fb0e29 0x1adc3118b8b80b2 0x119c37d8ac90d6a 0x66c1c187549593)) (q (w 0x150c3a5813d0ade 0x4436086c70c22 0x2622308c467134e 0x1bec56486111c2a) (w 0x7543798999134e 0x32aa0eac0af12a2 0x12d44c287470c76 0xdfc41385f309e6))) (q (q (w 0x6542ca880d1452 0x289429b81470336 0x10942d3856f0b86 0x2bc0088427133a) (w 0x4244a8898d0dea 0x8642f64611932a 0x66c0c9856b1593 0x133c00a4cbd828e)) (q (w 0x17c43ac856b0966 0x32f40e381d30bda 0x444ce86111caa 0x184637c81d5015e) (w 0x29c55a876712d5 0x165c2ca89a3002a 0x26740cc82090bda 0x382637c8e550022)))) (q (q (q (w 0x15ac3ab81c90bd9 0x382637c8e090ae6 0x17b433e821f07f9 0x15cc2b587530eae) (w 0x3954704819b0326 0x382637c80af0022 0x87c67083d512d5 0x338608f86f503c2)) (q (w 0x7c61ea81f10385 0x7c44b582ed0835 0x33842f984f710e6 0xe0c29b88130f46) (w 0x47c146829306fe 0x23740cd81950b2a 0x169c2b785c3144a 0x5fc213899d084a))) (q (q (w 0x1c520f8c6f50022 0x225c6f589951c42 0x184409481d30d9e 0x7c472a8e09197a) (w 0x2634057801112a2 0x268a0e9c6f903aa 0x25aa0f8cdeb0eca 0x7c41f786118ee2)) (q (w 0xe941b48ba4997b 0x225c4b588730cfa 0x38140c581f30ea6 0x64c56b857303c2) (w 0x32f41e688dd0336 0x26744818e5503e2 0x2bc008817f12a2 0x264437c81d5131a))))))) (q (q (q (q (q (q (w 0x382c5ee418b83a6 0x109432689850a92 0x169c73386f5084e 0x25440e989910316) (w 0x62e37c81d5131a 0x154423d8a1b1bf1 0xd9c44b864900e6 0x1bd42118427084a)) (q (w 0x1b7c5fc8d7883a7 0x193422f87150d6a 0x17b20f8c6f90012 0x62c4d34a1b8412) (w 0x11dc59e8caa8317 0x108c21289950c76 0x28a409481de95af 0x1bc0b04b3d8022))) (q (q (w 0x784109887317bb 0x13843188476997b 0x1ff465e85f108ef 0x37e4409880f0f32) (w 0x1bd42118427084a 0x225c2a881170b82 0x17040538383167a 0x164400a81950332)) (q (w 0x26742b589890b1a 0x17ca59ec9910022 0x1e643fe8cbd08ee 0x15446fc8813101e) (w 0x108c2138425022e 0x170c4d34cbd8dea 0x32f444b820f0bda 0xe241c18dae997b)))) (q (q (q (w 0x13340cd85d70526 0x442f685f30ade 0x15bc27d85e89af3 0x28a411184a50942) (w 0x15bc67081949453 0x338646e817f0b4e 0x1ff467084770bd1 0x225c2a88df9101e)) (q (w 0x2cf465e8d791452 0x108c213842508e2 0x26644c886f50022 0x36143ab4477931a) (w 0x2cf637b8a298ea6 0x13b400a8573134e 0x35e467085e909e6 0x26144c88011133a))) (q (q (w 0x388a65ec98d08ee 0x28944d34ce18dc2 0x6a400a84ed0be2 0x32f42b581950b2a) (w 0x26144c88011133a 0xecc60d419588ee 0x36b459e41a986ca 0x1c9c6f581c98392)) (q (w 0x1b5c7374c1b8b86 0x32f64d18627132a 0x1c5435981c90769 0x1bdc2e18c1b197a) (w 0x11dc4c28195134e 0x263437a80af1322 0x62c4cc895103aa 0x1bd465e8e68832b))))) (q (q (q (q (w 0x15341308b588393 0xd941b48935112e 0x1c5223bc427084a 0x306e36e8b599c1e) (w 0x109c212854d1bf1 0x2cfc49a4cbd8dea 0x11dc1b38d7992d6 0x3d46bc4daf84c2)) (q (w 0x26246d7817914aa 0x32f444b80790252 0x20e441b87b71022 0x189c4ca8261196a) (w 0x1bd405781c91836 0x26644a881d5131a 0x25aa0e4c1950316 0x189c38e847716be))) (q (q (w 0x204c3eb8261196a 0x16b429b880f106a 0x1bd408f8425084e 0x7544c681c911ba) (w 0x6540c5899912a2 0x20dc3ff8b348393 0x108c21286371ca6 0x26340e489850a92)) (q (w 0x62c4cc895103aa 0x1b64189418b832a 0x9d402f419585ea 0x7563718cc48393) (w 0x15cc0cc44778a06 0x3bc5c04b358e56 0x306e2818b818dc6 0x35e60c5876b133d)))) (q (q (q (w 0x17b20fac18b03e9 0x6640c9856f042a 0x7d44b5874506fe 0x35e44c8858f0dc6) (w 0x26240578011166a 0x7d67098a58815f 0x269a59ac6c30e89 0x1db44b583b903ea)) (q (w 0x62c4cf80af0b2e 0x1d2a057cd791322 0xcea0fac6bb0d86 0x1d1a231c1c308c6) (w 0x16f45454d799806 0xdb6185836c9517 0x38a26d7c2f50625 0x349e325870f1a4e))) (q (q (w 0x1cd2575c56f15d5 0x2be0c5899f015e 0x3420c5c5c30bdd 0x49c07183030a16) (w 0x225c10788dc9c0b 0x109c2128df91482 0x3826320870e9483 0x38ba705c5070a39)) (q (w 0x1bbc7044e13802a 0x384e4ce8e129c13 0x343a70ac13103fd 0x17aa687c76d0ebe) (w 0x16cc5704e218b82 0x26242c78d0e9c47 0x16e47094d0f8e6a 0x1b8c6f04e298b66)))))) (q (q (q (q (q (w 0x38be71e898c9bc3 0x38f62da872d0ae9 0x26342aa8b531481 0x17a411285bb112e) (w 0x155652c838b0be6 0x290626684cf0eb1 0x290470985051c79 0xac450a8555096a)) (q (w 0x1b8c2c78a3b14b2 0x1d7c4b589a3134e 0x2bc4ce89030eda 0x24d436a89510dde) (w 0x338a2aac9891a1e 0x2d4e23085030b72 0x1082671ce271311 0x4c409386b11bfa))) (q (q (w 0x2634281853f0a7a 0x26142ad854f112e 0x17a426684ed0996 0x16fc4d3442199c6) (w 0x8945ea44218842 0x2c142da896b1c26 0x154c4c28897134e 0x108449a8ce30a9e)) (q (w 0x38bc4a88d0f0aaa 0x14643618740960b 0x343e37184b1096a 0x343c709850515c1) (w 0x2c142f4873515c3 0x155467180af0842 0x16344c444219312 0x175a39ac5e90aab)))) (q (q (q (w 0x1b846984b05841e 0x39744b54ce386ce 0x338c49a85f3044a 0x1cca671c7350aaa) (w 0x2542399ce61022e 0x105452c4e279cba 0x389c4b589a715ca 0x1b742c985e90be6)) (q (w 0x399a713c421133e 0x1bdc2dd898d1cda 0x2544210899f134e 0x15542f489a30db2) (w 0x267c67188971c4e 0x175a713c9510842 0xd9410a8aa115ca 0xf543994e438dc2))) (q (q (w 0x170c4c688dd0dea 0x390c4b589a70b76 0x15542f947338b4e 0x225c250849d0e66) (w 0x336c4c2473399c6 0x574069851b0876 0x1c540f88e489c87 0x146428d86bd1972)) (q (w 0x390c2a889850876 0x15542f981e11312 0x204c4078799106a 0x338c44b8e61022e) (w 0x1ccc3518e2f0dc2 0x389c49a87350b4e 0x1556210899f12a2 0x38ca399c6f31969))))) (q (q (q (q (w 0xd944b585e90ece 0x26140e9898d1c52 0x189c39989990c9a 0x87c1b5473595b2) (w 0x395c2f94cb98432 0xda44b54cb99972 0x22f406d8395112e 0x391c3c383111972)) (q (w 0x2c9436d8249105e 0x265439a893505ea 0x1ccc4cc864d130a 0x267c4a884290846) (w 0x189c56c85550842 0x3994210899f0e32 0x267c7078421133e 0x10844cf8e690842))) (q (q (w 0x267c37c8e668e6b 0x18a44ca48bd8842 0x32ae36786dd1956 0x267c45e899916b2) (w 0x22f639a88250842 0x2374076c5c301d9 0x1f5c0368da310e6 0x32d4171883904fe)) (q (w 0xd9444b896b04c2 0x237265cc6f306ce 0x25ac1b58b8715d2 0x23725c3c93512a2) (w 0x2dfc6978727076a 0xf345c38369112e 0x32d441c87d71632 0xbd437b86f304c2)))) (q (q (q (w 0x32ac5728cb9126a 0x1eb445e8627104a 0x2544210899f0e6a 0x50c67448dd934e) (w 0x10c42818d510426 0x11e4274898910e6 0x225c71480730be2 0x1c640e98367131a)) (q (w 0x265459289350dc2 0x266437c864d130a 0x209445e862711ba 0x108c21287350ff2) (w 0x10844cf89510852 0x16d44d341d38aaa 0x1cd62c089888aab 0x26242828e3d134d))) (q (q (w 0x1d2a45ec735015e 0x18944cc48dd8a12 0x2b6413f8e5304b2 0x11e440087f90f6e) (w 0x21cc32482e500e2 0x13c426784cb130a 0x109445e8e1309da 0x74c27089510846)) (q (w 0x1c468a8478917b 0x13c44c288730c92 0x108c2128e1309da 0x15d25bfc73109c2) (w 0x22f436086c70e6a 0x1cd60e98b7f015e 0x1cd42108e0f133d 0x18943608ab68e6b)))))))) (q (q (q (q (q (q (q (w 0x9fc72982591332 0x20043fc87b715b2 0x21cc172807108f2 0x13c426784cb130a) (w 0x108c2128e1309da 0x262245ec6dd09c2 0x38c445e84a515c2 0x2bc4a887150c4e)) (q (w 0x1cd44d186dd03a6 0x267c7078421133e 0x155470940af8842 0x2be0e980af099a) (w 0x10862598d0f1311 0x209c2108e5f1345 0x192403884790ff6 0x26142708423084a))) (q (q (w 0x2bc27b887309e6 0x2c944ca40af83a6 0x225c6408367126a 0x26242a48557131a) (w 0x108c23884e71b3e 0x189c05789910852 0x26620e9c82b0ffa 0x74c4c2864d0e66)) (q (w 0x74e3138951106a 0xc6a210c6db1639 0x25441b38897197a 0x34c423cc0af1322) (w 0x20cc4138421126a 0x19344cc89950e66 0x74c407862712a2 0x1cce37c87188aab)))) (q (q (q (w 0x74c407865108f2 0x393430841d38aaa 0x2ccc2a48897131a 0x2c9441687ff1b3e) (w 0x10940e98935132a 0x139c31384290846 0x2bc4c88555130a 0xc420e9ce6516b2)) (q (w 0x142c53f4423872e 0x35ec56086228853 0x11e6326845b0df6 0x155636f80ef1561) (w 0x184637083650e2d 0x387a39ac1f50ae9 0x2be0e9899f015e 0x14fc03c84cd0921))) (q (q (w 0x11ac29e41d38262 0x254607a8ab0917b 0x2ef24c2c5090a81 0x153c69349998e4e) (w 0x89444c4ac18dda 0x1d7c4b589a71346 0x2bc4ce89030eda 0x4bc03c817a933b)) (q (w 0x2b860978dc2934f 0x26763b5899d1321 0x267258ec70906a9 0x2eaa4cec0af06ba) (w 0xfa41a54b258dfa 0x2bc1b08d3096b3 0x1b8c28c4b7f9cca 0x26747154b878b1e))))) (q (q (q (q (w 0x28ea4cecb7f133e 0x1b9c1964b7f8b1e 0x14456e4cab81ea 0x17a256ec709009e) (w 0x1c245c44cb589da 0x32f66f18a869973 0xd52671c67716c1 0x124268ac70307f2)) (q (w 0x1d9c4e54d2780fa 0x283a6cfc9711a63 0x378e4bf8dc38ece 0x2022707ca330679) (w 0x271c00a800f0032 0x38c07888089c27 0x15042338d8a9c3f 0x11ba6c5c7050a7e))) (q (q (w 0x123c24b84d500a2 0xdc28b84429c4f 0x346e3828d1a8887 0xcb2714c3bf1175) (w 0x1b7c17f835b01f6 0x1a6c34a833a9c57 0x30e610a8c389c5f 0x3c00a80191091)) (q (w 0x3a43bf4e319152 0x1424711477f8a0e 0xe0c0cc4e238b06 0x1b0c35e83b48707) (w 0x13b427980149c67 0x36d61f98db49c87 0xcea723c6d50e1d 0x45c37a8e499466)))) (q (q (q (w 0xa6a729c80b1442 0x1d143a082b106f6 0xc9c0d8841e9caf 0x31418e83089cb7) (w 0x380e0f18e029cbb 0x36824b6c96d0625 0x7626d0c7010a12 0x17446428e5f8706)) (q (w 0x4cc29f4e61894a 0x2a162c68a849ccb 0x1dec667c121199d 0x13743414e678f7e) (w 0x29ac48d4e6985aa 0x23e437086e90de6 0x173c3ac4e6b86b6 0xf3408b8677121e))) (q (q (w 0xcf460b892d11a6 0x288456c8da31bee 0x246c1718c970f5a 0x8d411986270c9a) (w 0x39be37b892c9cdb 0x39ac7368e718e2a 0x22341b288fd0dc2 0x39ae1ad88f906ce)) (q (w 0x108e11882350845 0x108a594cb2908fd 0x33f438744238db2 0x29c42974e7382ba) (w 0x1f82538c44917f6 0x24b273ac32b0182 0xd6c6134e7787ee 0x1f8407e890a984f)))))) (q (q (q (q (q (w 0x1bf45d5890a9cf3 0x11243504e7b86b6 0xd4c49646a180e6 0x1bc4224860c9cfb) (w 0x17fa73fc2370466 0x245c36b8e818cd2 0x2d0466c4e83904e 0xb8c36b8669192e)) (q (w 0x3a1e31389171d0b 0x3412744c1330a85 0x325a682c2310466 0x16ec7324e8b85c6) (w 0x39d66398e749ccb 0x3a3673d876d1249 0x4943f04e8f91fa 0x33f40b14e91825e))) (q (q (w 0x3a4e381892c99fb 0x29c44838a451215 0x9b448d8e910466 0x243c48b8e77069a) (w 0xbfc60a81090266 0x3a542d387589d2b 0xbfc73b892d1822 0x14c274ac88d1d26)) (q (w 0x1d544964e978b4e 0x304473b8e950d86 0x2c0a74ace9305fe 0x24dc37382250432) (w 0x244c483890b1b66 0x243c74a854b0a9e 0x22340978e910266 0x39ec49282ff045e)))) (q (q (q (w 0x3a4c60a82930512 0x4e46bb87e09607 0x241c487890b0282 0x39ec492855b0aa6) (w 0x24b460989289d23 0x19a442847638ec6 0x24a41a6826d1236 0x1d8c47e8cfb07ca)) (q (w 0x245c3208e910462 0x249417f8e93182a 0x245a3b1cb031cf6 0x1b9c4854b038da6) (w 0x3a4632089169cf7 0x39dc1a6826b1cf1 0x1d8c60a80c105fe 0xd5c74747639d26))) (q (q (w 0x3a4449247638ec6 0x16473d8e749cef 0x2cdc1ab82ff17e2 0x24b41178763123e) (w 0x39d630189168ec7 0x5ea3b1c7631cf9 0x1d8c47e4e7995ba 0x191c74547639d1a)) (q (w 0x1b942c789509cf7 0x1c042dd8c849cfb 0x39f673e890a9d17 0x3a363e988350c15) (w 0x242a747c6cb0659 0xcf252dc6e514b6 0x8d4119870f1bf6 0x242c2e18ad49d27))))) (q (q (q (q (w 0x28845af892d11a6 0x1f8256ac2330f5a 0x3a5600780150032 0x249447e8ad51cf5) (w 0x243c52d836706c6 0x296e3b188f91cfa 0x17043eb8d2f11a5 0x390c00a882f0bd2)) (q (w 0x10cc48b87e10c02 0x30dc5c38cc501d2 0x199c3618729148e 0x8cc2c78b311552) (w 0x8dc118891f046a 0x296c44686ef0dca 0x23f41d9876311f2 0x3412300c90b0eda))) (q (q (w 0x1bbc38788550f6e 0x2c0c2ad876311f2 0x296c4468601120e 0x39bc38b46019d22) (w 0x2aa63248906948f 0x2aa456ace6b122d 0x24943728627148e 0x29944854aa98c02)) (q (w 0x1804492892d0dee 0x1bcc73688fc9607 0x193448d89170352 0x2c0c3008925123e) (w 0x1d8c47c8a5b111a 0x199c34a8cd68353 0x2c4c1e68a871bee 0x24b42e18e411bd6)))) (q (q (q (w 0x247c1178da311a6 0x180449286e5046e 0x1eb451087af104e 0x6a4483807304fa) (w 0x223411882331552 0x8be3b188f914b6 0x1bd434ac1170679 0x23f41b28aa1121e)) (q (w 0x9f43d68a21045e 0x8cc0d4890700e6 0x1d8c47c8231046a 0x249452d888d0dca) (w 0x291a0d4caa90c02 0x338a117c6e515aa 0x182c4968319079a 0x288456c8df71cfe))) (q (q (w 0x18dc039827d0f5a 0x246c379822f120e 0x223411b82310466 0x23e43728a4706ce) (w 0xc6c446422f8ec6 0x2c1c117460186ce 0x1a2c305422f8dca 0x1cc483864d1236)) (q (w 0x1ecc41a827d192e 0x8cc08b833d0fa6 0x189c11b8231046a 0x1d8c47c86f5045e) (w 0x291e572892c845f 0x22341b38a5b8dca 0x180452d422f845e 0x8be0d48913045e))))))) (q (q (q (q (q (q (w 0x24940d4876b1225 0x1a6429841a9845e 0x1b841b38aa0845f 0xd9474388fc8c03) (w 0x1bd44878aa10e2a 0x24a43b188f90dd2 0x1c5252dc6e10352 0x1b840d489291d0e)) (q (w 0x2aa61b288fd0df6 0x1d763ae86c30a8d 0x2aa65548c811215 0x8dc1188e830fa1) (w 0xd9452a4b038c4e 0x234c08b888d0212 0x8cc52d833d023e 0x243c3b188f9046a))) (q (q (w 0x3a0c3d747639552 0x2c0c3b1806104fa 0x24a411b82310466 0x1eba3b1c6270352) (w 0x3a1449449939326 0xd9c5d54a5b8352 0x23f452d89169553 0x1a523b1c6270ec6)) (q (w 0x32aa581c2350466 0x23f2662cb090d7e 0x39bc48b8a5b0c22 0x2b5458446118ec6) (w 0x242c49686f70ec6 0x184632486108ec7 0x18463088763120d 0x24940d4875f1251)))) (q (q (q (w 0x141c5ef41a98c22 0x245c3348cd88c23 0x296e0fb81628ec7 0x3bc18b839f1165) (w 0x1b64118823501a6 0x10e256ac1a911ea 0xc30185ff0cde 0x23d436c82370462)) (q (w 0x1be4427466f8352 0x18bc320891b124a 0x1e3c3f9866f0c4e 0xe7c47e831501be) (w 0x140018235072e 0x6a447a86d90462 0x242c562814f104e 0x8c411a89170622))) (q (q (w 0x2b140d488f50db2 0x1e3e36f8a468cdf 0x37da3f9c6451d25 0x5da427c7d707ba) (w 0x24942a787f30212 0x6a447a86d90f1e 0x213a3f9c8fd042e 0x1c3c7498855023e)) (q (w 0xda4492854f0c96 0x1b6414282830fe6 0xa0e47e81a911ea 0xd743af8b251249) (w 0x1e343ed828311f2 0x23f41cf88b301be 0x19bc21183150622 0x14001814f15aa))))) (q (q (q (q (w 0x1b64562890b0462 0xe11a81a911ea 0x160d4842311e9 0x6a447a86d90ec5) (w 0x166c2c48e9481bf 0x18e406f4283923e 0xa164928827122e 0xa12211c90b0f1e)) (q (w 0x1447e842306be 0x154c7494005958a 0x10cc73a4285822e 0x249411b82311b62) (w 0x6a447a86d9050a 0x108e31e8916850b 0x23e418a80d3050a 0x13f4001888d000a))) (q (q (w 0x8dc11882350f7a 0x242c0d488f50db2 0x1c52001c827158a 0xa1636f80058dee) (w 0x19be313892d1cee 0x8d4188873719b1 0x6a447a86d90462 0x1e243d6466f8cde)) (q (w 0xc413866e8e6f 0x391a001cac51216 0xd7c49285530c8e 0x23f2337c1a911ea) (w 0x213433787638ece 0x1a5447c466f8006 0x1f4411a82330cde 0x1d7c49240038006)))) (q (q (q (w 0xc446876306d2 0x242c3af89250f1e 0x19be1c58ad28007 0x1a5626182b30ce5) (w 0x22ca3c6c3611b6d 0x1ef63a2878f8b3a 0x24a448586e31ce1 0xe543de47db8006)) (q (w 0x1b0c29047bd8716 0x213e0698b908fe7 0x2cfc0698a7d0f5d 0x8c411a823315e6) (w 0x6a447a89170db6 0xc49487711226 0x1e3c3a34a7d9216 0xc4433380db0716))) (q (q (w 0x2a023c7c5ff062a 0x29f447e8ad386be 0x29f637e80031252 0x234c0ba820d11f9) (w 0x47c030840501a6 0x325c18a83110212 0x1e1c6fb833d19ea 0x8d411987d70f6e)) (q (w 0x189c0d488f50462 0x10163ed8a7d11f2 0xda41c5886311f9 0x1af43618bab0e86) (w 0x24a437182350466 0x17fc333890b0006 0x8c411b8405105e 0x23d436d87db0c4e)))))) (q (q (q (q (q (w 0x39844964ad58352 0x424523871102e2 0x29c11a8233067a 0x288419e811f11a6) (w 0xc543f087c3002a 0x3cc07285990b0e 0x2e046d8851901a6 0x20bc301843315aa)) (q (w 0x247c11a8233080a 0x242c37182370462 0xc4948a7d11f2 0x23d436d87db0c4e) (w 0x209c3c744058352 0x223458187d1158a 0x8c411a86db080a 0x242c0d488f5046e))) (q (q (w 0xc4948a7d11f2 0x8de48b87db0c4e 0x23d2202c59d0e89 0x1e3e37181a90f7a) (w 0x1b8c2c78b35186d 0x1f6e3b589248f7b 0x13342f948d3846e 0x2b561128e1714fb)) (q (w 0xe5425d88fd002a 0x1ca43f088b3170e 0x3cc07780e50d86 0xe2c3de8b310e8a) (w 0x1b8c0d488f5123e 0x1ca455b47bd8b1e 0x245c31c8cd88fc3 0x1b5451d86670c73)))) (q (q (q (w 0x247e2c781a911ea 0xe2c18887c91056 0x8c411a858f14b2 0xc494890b0dc6) (w 0x23d411b89250daa 0x244a001c92d0352 0x18e2001c00311a6 0x8de0d488f50daa)) (q (w 0x18e638183e916c1 0x2b92469c2a90ce5 0x1bd447c8b0386be 0xc49686ed124a) (w 0x2c9436f890a964b 0xe00186ed124a 0x218c48b47638ec6 0x23d411a8233164b))) (q (q (w 0x2cd600188fd0352 0x1c9c59a878f1215 0x23f449687631252 0x155c59440038006) (w 0x1d8e27380731a0a 0x1d8c4838cc11259 0x10cc14185911226 0x36c28f851d1166)) (q (w 0x140c0d488f501a6 0x189c001890f0dbe 0xc5436d89168507 0x8c411a8b4d0506) (w 0x6a447a8003121e 0x1bcc3438c908507 0x245c48d86db1bea 0x2d341af864d11f2))))) (q (q (q (w 0x6a447a82311502 0x23f4001890f0df6 0x37c494476385c6 0x325c68289070ec6) (w 0x20ac3d987c315b2 0x37e21182830f92 0x2c92141c3691501 0x22cc14188fd072a)) (q (w 0x23d411a82331702 0x243c28186fb0352 0x108e06f888d0006 0x108e2118e871251) (w 0x108c47e8369148d 0x2d3406f888d0dbe 0x37e4858003121e 0x3292211c1270851))) (q (q (w 0x37c3ed44298716 0x24b448f890a8ec7 0x1d8c48980df124a 0x1ef4485478f905e) (w 0x8c4188876b1226 0x23d406f89250daa 0x1e3c3c382350352 0x242c37184048f1f)) (w 0x8c411a83110716 0x23d406f89250daa 0x2358352 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,712739),(2,140204444647656),(3,14499438098204019703812),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(35,108203214755541699262603271),(42,113260906021007),(58,828749752879423623),(67,25942836127355921462632720756362311845709443399697),(73,4462669916623847844076646281920645),(75,108313439240333),(84,1351821),(87,1491011),(95,124824616366432827151122451),(101,981902380739747991),(102,1098995421161300116),(111,2039843),(118,1148541613997547665),(133,11437512784544503373843),(163,963870386419859607),(165,9187334333803909259399),(196,1873554622812291080),(197,9408852908468268695711),(198,8301904129062719373460),(199,9224371956933029240979),(202,11363757332347545362452),(212,1482787),(213,9335174015816044224660),(217,67405731727066671241920652),(228,569512266614744402236087009415),(229,9335174021313602404500),(233,64987400661665223802036359),(234,1139527817807634633),(248,136904701452423),(250,138003609215111),(255,999917328668999815),(279,103367511535625029246705686),(282,1387247790229528611),(283,195721190801443),(297,12081004709),(298,11544076420),(299,12080947332),(308,10847144912193109417990),(313,100067236438150),(314,126456052433063),(315,126455515504774),(321,1139547611432755353),(322,140204444549333),(323,14794766160564486242338),(350,108203214755541699464142895),(388,837769598330101906),(391,1387141674136010772),(396,16712130646),(397,99512312578073),(403,846777897163456660),(408,76471679362599595298521236),(411,1396149973036613654),(415,9187442420738211446838),(421,855785096552431766),(425,1148524020133961878),(438,1116998273120780341),(449,981889732597473426),(451,100067639189659),(466,8633945525139679756445),(468,8633927506343123763357),(474,9408965512753745215647),(477,619044377583625474091259470005),(478,1139511872942645421),(482,1135012671898681500),(484,1135011022027219100),(485,11474397264393022095380),(489,11437445232199360462895),(496,8633945526239057166495),(499,106115690315806),(504,345767763502031222306502102209136212230292),(505,9408893424920318804130),(506,631423777607526361175199858847),(528,1603338648727085109),(529,1040449724912705683),(532,1148557009575845949),(533,887298196832829572),(534,896305396087570564),(535,950348591616016516),(536,1121518367436087431),(540,1459208065542299652),(544,112163609419908),(545,121509726691477),(552,12027736546106405347334),(553,12027736550504854511622),(556,7674777890300112208007),(561,2393557084698662332589892580884502),(564,963883583378350214),(565,1035941177416278150),(566,1035945575462789254),(567,1035945575865442438),(571,1139528917520589001),(572,75264266387692935362191542),(589,15053020595190753755202),(591,923326993851793540),(593,932334193106534532),(595,986377388634980484),(596,119860593524899),(625,812120101421584151194838286344),(647,981902380739747986),(653,120960574849172),(657,139102986608788),(663,12617996333166656798742),(666,232759326963731751916120752136),(668,619044377583625481239829823639),(671,122060220711062),(674,1148536115969646727),(682,9187469458837173674137),(689,126035018123768025208995866),(739,17047224417),(763,16913375436),(768,136903627546777),(776,7859218300092588245139),(781,75264709141079201391853665),(782,16040648871),(796,1148557009173881015),(811,13134604256868827963428),(823,139102985756733),(825,15906472108),(826,1121499673590669476),(833,131407076245678),(842,1941645),(846,93701159967618915289718806),(848,3800466176181677580313),(851,5172640917926311784907799620984982),(855,15906414764),(902,623995532539951397781544075412),(909,1121530463137636536),(910,16712007864),(911,8117382627535962505240),(921,136905574113464),(922,67103500542410881387151495),(923,10957897434779428896790),(931,139104060407996),(933,1108007568553951367),(935,631423777976479283988485628082),(940,140203706269886),(941,7896021713497137275014),(942,631423777755100336306609701014),(945,794659),(954,14352044302795457003554),(955,14647012050793696116740),(956,10957897438628055236646),(957,14942159955973048942596),(958,15089733908562725355524),(959,959366236768223379),(960,36572293687334791498874900),(961,31133308239327159508197398),(962,3514653),(963,3547445),(964,15237542059880044871702),(965,14352044320389790793794),(966,139104932520089),(967,16979796003),(971,3514649),(972,3547417),(973,3318043),(974,16980549752),(975,3383583),(976,3514655),(977,3547423),(979,3252519),(981,3350823),(984,3449129),(985,3481897),(987,3547433),(988,14942340130748496445506),(989,14610298719827390726178),(991,14905446625006743552034),(992,15089914065743839068194),(994,2531609),(995,160950945671151468505186172948),(998,115154169283443240294711316),(999,2548009),(1003,3547447),(1006,262462633466178950501803245598),(1008,1139544860909068492),(1013,3547457),(1014,77078245480483081605071047),(1015,1747438441694011396),(1016,3219781),(1017,9261364524271848161428),(1022,3481929),(1023,3514697),(1025,80273342496868),(1026,14610298737421724516418),(1027,900800198816596040),(1028,116558031536260),(1029,3383639),(1032,3514711),(1034,864771401797632064),(1037,1134987379439861884),(1039,3514721),(1040,139647775719556),(1043,3416421),(1044,2535603290470878943056945564057636),(1045,3481957),(1048,2941225),(1050,3481959),(1053,963850593599782998),(1054,3481969),(1055,828750302635278469),(1057,124826092412252981700476978),(1058,819735405523927094),(1059,1035908187637710950),(1060,684627416702812184),(1063,120960573808661),(1064,36573991008493446672089124),(1067,1008886589873487968),(1068,810728206269186100),(1069,77078356174458869278744738),(1070,26599061472350278420471828),(1073,3726535069854014521382),(1075,684626313633931288),(1100,631425893227580087885358186656),(1118,609136020754357694537387278470),(1119,881506399539432153216383885332),(1129,15906472113),(1134,1108007568822427783),(1135,711649014467035166),(1152,215421213909605470835264708637),(1154,107598678076773038304034869),(1169,15385052987364913676341),(1179,76472860084835697019748486),(1192,9003002018100078354585),(1193,1134992872366907445),(1206,3434472669205577010996348624683278762053255172),(1218,1108007568822427798),(1219,419247152002633912475140212974033052008454),(1221,9002839869819446263945),(1223,1117012568181407864),(1225,89767022237457257977364516),(1227,9150409303414520447096),(1228,9408979012007084171447),(1229,7221300425027028199148617258672164),(1230,1253443),(1232,1116972980930379896),(1234,93696104843584061894443039),(1235,7416419880578728534151),(1236,1139534415078768788),(1290,9408893426020367302818),(1291,11363739315200122454036),(1292,1148536116574019782),(1293,1013431976714297501),(1294,12138380987250208456726),(1295,255044061096568090692025499656),(1296,3383607),(1297,217896187293743957622208512008),(1298,9408893443614701092999),(1299,140203706269907),(1300,9408965512754081022158),(1301,9187325324955051303060),(1302,84931392682915844300881942),(1303,2393557092557860895820887300947976),(1304,2393557092255444932944096265420817),(1305,12617996333166656643094),(1306,11437512784544503603222),(1307,11437373172956055117855),(1308,1148557009912430812),(1309,1148557009039884501),(1310,1148539965200285846),(1311,1148536116573626521),(1312,140201759989950),(1313,1013428127551529110),(1314,959382182841196677),(1316,93091568025196665124397081),(1317,11363568183911840456729),(1318,8707854093673298853940),(1319,75566571543979749454839872),(1320,134702322122872),(1321,9297884160865784561694),(1322,7121271962204766388360),(1323,108203214782563847118823494),(1324,1148557009576755388),(1325,84628054130599149541924872),(1326,9150310206077084893214),(1327,9187577556771425157244),(1328,11400380605617169367072),(1329,1148557007965921461),(1330,136905708339413),(1331,1148541614803132575),(1332,1148557007965823149),(1333,1121531563521925321),(1334,136905574113481),(1335,9003019980264335736904),(1336,255046176938117856474140295190),(1337,2548021),(1338,36572293687334791633207316),(1339,9408668240539762811030),(1340,58035228545009892223819799),(1341,9113790554088039424148),(1342,1013432526470504608),(1343,1040449725517078678),(1344,139104933036216),(1345,9076811512392851906710),(1346,9003024534998502449353),(1347,1148557009576886460),(1348,990909030104211609),(1349,1013428127148531847),(1350,9335178535360200933549),(1351,116561186119852),(1352,990909029768831124),(1353,99135643847059385736527897),(1354,869294244422164616),(1355,136905640345652),(1356,1116976830227611700),(1357,16980549684),(1358,139648245604404),(1359,1013430327111630998),(1360,136905573982392),(1361,136905573728439),(1362,9002970478057333629075),(1363,7933005284632488460420),(1364,1121531561441140889),(1365,1139548159443738805),(1366,9408708773486836048025),(1367,3088693),(1368,1098999269787607188),(1369,9408695262688423854230),(1370,9408852893621573304462),(1371,1139548161054572748),(1372,1139548159443640477),(1373,626471412987466033258678304930),(1374,86321931657268),(1375,1139527817807241364),(1376,4464634531228141772808),(1377,4949487357567111440831694130028721),(1378,3416373),(1379,10367606130769331109908),(1380,1013431976714281113),(1381,959379434061930643),(1382,954851641957023808),(1383,7895931627206777421888),(1384,725165861937872960),(1385,1139547611432755383),(1386,1013430876330533017),(1387,9297681479090269921347),(1388,3383655),(1389,2941285),(1390,7932928714642126086279),(1391,107900983300638041969311782),(1392,74355727132375417971966087),(1393,9408668240540568174742),(1394,140204444647608),(1395,1148557008301629628),(1396,1148541613997547673),(1397,123709756276891),(1398,1139548159779184797),(1399,8634089650774794084512),(1400,1139548160517701811),(1401,139103322153108),(1402,968375087236669593),(1403,9334921797191997825177),(1404,9076811512392852299974),(1405,74357940935342691024781490),(1406,959379434061930644),(1407,1121512867863363608),(1408,2531625),(1409,1148554810553278647),(1410,628941550262556261794629034137),(1411,136905574121703),(1412,1121531562716471480),(1413,1333156206390673446),(1414,1148557009711120606),(1415,684626313096658953),(1416,2150098843603384418178676142686212),(1417,9335106447525834768546),(1418,11363716799950899028004),(1419,1121496924677243028),(1420,11437512784544503603238),(1421,9335106447525364908189),(1422,7932955736241568268438),(1423,12654997889560707645462),(1424,10920940921526195453990),(1425,1333121018596032550),(1427,1148555905367113890),(1429,70729281719427357939589277),(1430,109959552278600),(1431,10330573015638421454865),(1432,1139540463198052540),(1433,1477234008990990361),(1435,8633945525140149616802),(1436,9408830389920510238877),(1437,11400484171913575432200),(1438,9408965514403348463822),(1439,1333121019401379878),(1440,2924841),(1441,136902151168181),(1442,9002839869819446468756),(1443,12138353934861957513224),(1444,136904768413877),(1445,1121500773102297238),(1446,136904768676053),(1447,864776896871931929),(1448,138546787033125),(1449,1040455223410860239),(1450,2433305),(1451,217903744076384856869003640854),(1452,9408708773487305867414),(1453,1148552611127369911),(1454,10330573028283274960903),(1455,11437373174605322436639),(1456,1148557009711120574),(1457,6715326459403781218327),(1458,8744621485983115149468),(1459,10367592616121956859924),(1460,11437512780696078565398),(1461,139104933036264),(1462,959382182505652377),(1463,16913170529),(1464,84628054238689389224984581),(1465,10920927395334150471688),(1466,7674638256168252850185),(1467,579421832775745762476176982148),(1468,9003002017000365522965),(1469,75566940623001156706558099),(1470,64383048328718116948459667),(1471,1148557009039925461),(1473,1134986279256596529),(1474,138555177214076),(1475,1139534415078768836),(1476,1108007568553975958),(1477,9076766473646993891463),(1478,1121531562716209305),(1479,138553498271809),(1481,1607842244797448228),(1482,1098996520874180756),(1483,13909367482122682908692),(1484,631420148985217471730276384918),(1485,1333105625097617433),(1486,16712114228),(1487,963859941059395735),(1488,8376927353406708660923870835425302),(1489,579414276066945884368210755729),(1490,631420149317281386353048944785),(1491,76473192036147686670614688),(1492,8301940165559205372040),(1493,136905708183736),(1494,963857191877664901),(1495,77077839598069161934553250),(1496,103915728519312),(1497,8818412966427202158736),(1498,136903627571381),(1499,1108009218089869510),(1500,118210789040275),(1501,5172593863207279797479064707793044),(1502,9408965501208202059959),(1503,109960826658825),(1504,869298644079460476),(1505,136905640804404),(1506,1121531559494975540),(1507,13208337187768711561271),(1508,9076694401758298259591),(1509,107900466719729889510457352),(1510,59489889687644719326815724927050891286),(1511,103669226351078687398985736),(1512,73751264213560904599675013),(1513,579414275845580449135289696413),(1514,1013430876196380832),(1515,1139534414541824160),(1516,2924825),(1517,1139548161053663293),(1518,84628054328761381772509201),(1520,1013428127618302111),(1521,1013430327111319709),(1522,631424986496493030499767738546),(1523,7121298997547902492832),(1524,16510705886),(1525,954873080286224471),(1526,8523251547150365376687),(1527,579414275993158909172884177041),(1528,9408708773487305965734),(1529,68009752068147399820951688),(1530,4990076947665602505177082419912866),(1531,126457259958377),(1532,9076843046387410083975),(1533,13208332683068834390054),(1534,2031721),(1535,99139185693987379016704008),(1536,968391031027835033),(1537,1067476821510561952),(1538,1148541614467629206),(1539,74356059178275094828277920),(1540,17046831153),(1541,14228070517),(1542,9298023808193663434908),(1543,1148555360443285615),(1544,9076874545743393079471),(1545,9408978989464948195503),(1546,9076626847213997645974),(1547,108203214782563847118823462),(1548,1148541614467727510),(1549,1139528917520195737),(1550,105562780467249),(1551,7121271975400382398614),(1552,66497856797758229383905413),(1553,83572547788824),(1554,631425893227562073486848860322),(1555,16711606453),(1556,138548129792049),(1557,126453501706289),(1558,14228258865),(1559,9150485846462082768921),(1560,109960827043889),(1561,9664495665),(1562,7121271975400583774371),(1564,77077323003645814291841183),(1565,9335106449725394895010),(1566,631425893670432554441829171358),(1567,631423777496715301140647305391),(1568,77078097667812770421407888),(1569,9002970490149545255045),(1570,846786653983331405525146026057),(1571,1135017065582633065),(1572,9297978755151536250903),(1573,17047715961),(1574,540425225560827177691266369660657860788228),(1575,17046642793),(1576,116561655308393),(1577,139654889152577),(1578,138546787590249),(1579,14228070505),(1580,16912425077),(1581,7859263343234412232836),(1582,12080586869),(1583,76473782561670766047961298),(1584,1148557007966085330),(1585,1148557008301629650),(1586,1022563257273840241868556894227),(1587,287228385538451353318900097044),(1588,287228385649131817761157406740),(1589,93393799696301145501483044),(1590,626468390340754003970409906321),(1591,9003002017000365129797),(1592,7047444454062500708488),(1593,9002857885867424759941),(1594,8117414159882596360340),(1595,66497856883338167377436820),(1596,99135754568064471178706952),(1597,15906472101),(1598,15906611365),(1599,9335165024558030192821),(1600,136903627808952),(1601,2150190453584585897408795909439492),(1602,1148557009710989502),(1603,9335151500565008548021),(1604,8633945523490613641361),(1605,119988322814686348131360772),(1606,13134644787616139747396),(1607,1130538760830238870),(1609,1148555360442638431),(1610,981897982156210240),(1612,10367565624764386639920),(1613,9150454357554480742416),(1614,7121262956098378498064),(1615,11437512784544503349267),(1616,1148557007630352543),(1617,1148557008100319422),(1619,9002880406064719110308),(1620,15906611372),(1621,7859141737249454194841),(1622,1139544860908814523),(1623,11879620740),(1624,1148557007630377119),(1625,112163609419941),(1626,1013431976714690761),(1627,108203214755541699464314935),(1628,999917329071923350),(1629,9003002017000365400221),(1630,631425893596514972658419826861),(1631,9408979025752925774012),(1632,1148536116574019785),(1633,631425893744318621474683846776),(1634,75264192519628755205128345),(1635,13423386765),(1636,9003002017000365400197),(1637,1002751380351690879196421210116),(1638,107598678076773038304280621),(1639,11437512798288398925831),(1640,139652608147660),(1641,9408708775685859303581),(1642,9076667383459068944534),(1645,10330573038178879610902),(1646,9371914363979785453700),(1647,93696104730988573316341785),(1648,9187347846801680384148),(1650,136356019495032),(1651,138555109081185),(1652,1121518367436062870),(1653,22972247214591635890520070),(1654,9002880406064719110292),(1655,9408979023552425943199),(1656,990910129817165981),(1657,9298127387684947132540),(1659,1004420927289032734),(1660,869298644079050780),(1661,1139516820879220884),(1662,13909241365938074451976),(1663,2454463750953809558968432324689928),(1664,1135029716073283614),(1665,107598678076773038438522948),(1667,1139516820879220900),(1668,9408708775686396371120),(1669,9335043396581295685780),(1670,16443154556),(1671,1139531666299691213),(1672,9003002018100078477460),(1673,99135754527527676485877785),(1674,9408663734191356371094),(1675,10330573038178879610900),(1676,10920940921525859721221),(1677,1040449725718405270),(1678,76170185763930494244798588),(1679,1914087019458641928),(1680,1265568673117290504),(1681,1265568673117274120),(1682,257518126310440197277427597320),(1683,7674750867053080617093),(1684,65893578449967793822720146),(1685,107600485893723258083909700),(1686,138551350992993),(1687,93696104699460626340372505),(1688,16913170497),(1689,9076653868811560337447),(1690,1117002665260949529),(1691,981902380337037398),(1692,4219251282054889266484086431613062),(1693,968389382095954055),(1694,13208364209916567396407),(1695,3800484181233130405896),(1696,33249297426095924538900488),(1697,84930876147055783683063816),(1698,63145550647122476612680803369643114532),(1699,129660873245408227054190624),(1700,1148548761762930847),(1701,287233524986002384268757860360),(1702,10920940922625841201160),(1703,9002970490153035006084),(1704,9002970490153035276435),(1705,13171371602989692387336),(1706,70730204155725630730969234),(1707,8634058124478226432197),(1708,604185469375452828278034333844),(1709,2941239),(1710,15827450544176243048456),(1711,11474018942780788867080),(1712,10957762314144546209800),(1713,257518126310449204476682354696),(1714,109964048474184),(1715,1098981675520925859),(1716,14228652129),(1717,9261364504478491115668),(1718,66800973678358627643179140),(1719,1121531563521614005),(1720,136903627645109),(1721,9076838533990616055943),(1722,64382642513860942950875268),(1723,968391031363379333),(1724,9335065932173229392032),(1725,74357498236005667501949062),(1726,3800484181233130151944),(1727,1884387),(1728,9002970490152766840979),(1729,16913006689),(1730,131407076245695),(1731,77078356160945873990901966),(1732,7674750867053080666247),(1733,8523395679379461947524),(1734,64080743203954847623741572),(1735,66498484090639526938181777),(1736,117660629868630),(1737,1108007568553951303),(1738,138552827191382),(1739,7895918079571503816727),(1740,9335174031757620478133),(1741,130305551278212),(1742,708130114626322906183918362638),(1743,16913170624),(1744,140202431144134),(1745,11437274089914821238809),(1746,1076486768202145926),(1747,1076488417469587590),(1748,40546200512424589341321283599322071191),(1749,1013431975842226336),(1750,1013423729102028959),(1751,11363716799950899027988),(1752,1121513419298078868),(1753,7416419879479216906373),(1754,77078356124919273377595554),(1756,1148548761964232863),(1757,4300366067607097532787966952521872),(1758,13221855397),(1759,7932928714642595979412),(1760,631424986976117399559463297158),(1761,138555109081153),(1762,6789122479188067098757),(1763,980480550969046753614878007362),(1764,131407277514926),(1765,1035950523265114246),(1766,609136020496080754009288392838),(1767,828750302635262087),(1768,4949452701291009465122568906571924),(1769,73751264213560904935178372),(1770,9002839869819446263940),(1771,7859159753297432559764),(1772,1121530463204991160),(1773,1108003720128938134),(1774,5172640921855320698655895604076706),(1775,126455515504791),(1776,1148557007496159389),(1777,138555109671032),(1778,19608344260406572436277187413438677014),(1779,103669742931986839857840166),(1780,631420150387215060626339782813),(1781,1148557009912316094),(1782,5172623586160855995789281905180834),(1783,73751743842419270405628052),(1784,53198824209243672341971077),(1785,9076766475296261464199),(1786,13134604257418516668452),(1788,846786653429897554816791928857),(1789,3088695),(1790,1098999269653364869),(1791,1121517267790217349),(1792,73751743860435318383739014),(1793,84628054238688839737745430),(1794,968373436022988947),(1795,1013431975841890449),(1796,13872496542762947772471),(1797,1098999269652856979),(1798,8302034753245269926037),(1799,6937351642940008283642415102083094),(1800,77077212210581484134981782),(1801,119860996194508),(1802,999917328669024391),(1803,1013431976714576025),(1804,1148536116774953113),(1805,13872496543863466033225),(1806,990909029500035205),(1807,954862637073735814),(1808,8302025739450421870751),(1809,1139534415481462938),(1810,13171497719174300844068),(1811,72241878047169870420320452),(1812,9334917296341484306460),(1813,9187437916045448609949),(1814,1148548761964372158),(1815,1396180210076278806),(1816,981897982155882520),(1817,1148541614199128223),(1818,68010268640041205327192214),(1819,1040449725517054102),(1820,864792845495762997),(1821,1139540462862344349),(1822,9408852908469007302810),(1823,9335178535359059861661),(1825,8634089656273023344775),(1826,2924853),(1827,13872496543862660726837),(1828,6937351642940008283642415571984406),(1829,1148544913002610895),(1830,1121530462063829145),(1831,1108003719927685270),(1832,9408960992110681120918),(1833,124825059259460919809728537),(1834,1148553159809392795),(1835,626473226745193404664540151970),(1836,136904768495769),(1837,547227834971739020926934876317),(1838,837771247731761301),(1839,4503234731599910820776388678795406),(1841,8302034753246813757597),(1842,9408852905718818726041),(1843,28317910111547137614676465219986985602716203630596),(1844,16040902799),(1849,2454463750953809558968432324689940),(1852,64986552030352146263359623),(1856,107599010154195162095173668),(1860,9076766473646994022553),(1861,1148557008301646014),(1862,93998336402091954316001318),(1863,9002961468658854166676),(1867,103371385356380809277882390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743184,get4 s2743184 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743184 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37c4928667046d 0x20ac371859d0e82 0x24b439382350f92 0x2ef447e42359216) (w 0x243c3b5876d1226 0x23e406f89250006 0x16ec64283cd14ea 0x8d445980db0466)) (q (w 0x37c492878f111a 0x1c0411881a911ea 0x24b43938003121e 0xc3b189128007) (w 0x6a62c98d788007 0x146a001c0031251 0xa118c1b9198e 0xe06f89250ebe))) (q (q (w 0x225a06fc7890f85 0x12e42214233933a 0x8de36e8a86846b 0x52a202c6df1561) (w 0x140c674414b86b6 0x1d8e07a8e1e8887 0x25423c7c6f71501 0x1be430d47bd8dce)) (q (w 0x1f6e3698e088c37 0x343a446c5031ca1 0x1bec54148978966 0x23d637b87569167) (w 0x332247cc7091be5 0xd9c66248fd8dce 0x242e37a89a4920f 0x2402482c6db1209)))) (q (q (q (w 0x18ac428490183ce 0x243e3738d5090a3 0x3672308c0170c21 0x1c9c65f491383da) (w 0x246e37a8df8922f 0x330a48fc6b118fd 0x1c046c349258dc6 0x24b61ad8ddc9253)) (q (w 0x2fd24a8c6e5190d 0x1c1c61f499d8dce 0x291e3788ba0934b 0x22fa53ac3b11cb5) (w 0x18bc6a548bf8db6 0x2c963818dec9507 0x3742594c6f51c1d 0xa241784b35968a))) (q (q (w 0x2c08342ef85de 0x18bc69e41038206 0xbc6283890e820f 0x2cd2487c3f71349) (w 0x446b649a58dce 0x1b6c3014b358012 0x332a5c0c5f50492 0x355206cc00301b2)) (q (w 0x36f42904b918032 0x342c3a386c3055e 0x167407d83bf1572 0x2c3c44d4ab98dc6) (w 0x1a540dc4b0f977e 0x1d4a5efc7471743 0x1acc358867b0b7e 0x1b545cb8e4697eb))))) (q (q (q (q (w 0x2f40238b10972f 0xc5418882bb06ee 0x1e1c58c833d04f6 0x1bcc17a87d70f6e) (w 0xc4215dc00304c2 0x1e1c15d827b053e 0xa7e13082f50f6e 0xaf4160877904f5)) (q (w 0x41c13086f30c5e 0x11c05e877a8577 0xc54301833d004e 0x1eb456288271442) (w 0x2bc17a86db0f5e 0x92437985f50666 0x9e00182610c5e 0x1e1c14f801d0629))) (q (q (w 0x11e19980af05ea 0x11c41786870bfd 0x9c13e827b053f 0x98431786db0f7e) (w 0x92417a82bb0bea 0x9e00181070cb2 0x41c32c86db053d 0x984317827d04f6)) (q (w 0x93c18a429f8bea 0x98c031827c8577 0x196625d8746857b 0x32aa343c35b1545) (w 0x1af435f8b6d1bde 0x1de61b380f50e32 0x2a8e510880b1651 0x14ca588c4f90be5)))) (q (q (q (w 0x11242a88501021a 0x39143014b298de2 0x33ba61bc6db062a 0xde419c4c3f8e06) (w 0x3346594c7f86ee 0x1bb437889fc990f 0x182622486089923 0x45c0af4c978bea)) (q (w 0x1c9c38186cc994b 0x58405e8cea9967 0x14c205ec00302c6 0x49c4104cc3821a) (w 0x11242994cc58262 0x19ac2fe4cc78de2 0x33263548699086a 0x1474665c0fd1ae9))) (q (q (w 0x46c17e833c99af 0x338e0788dc499b3 0x38e09380e302ed 0x3d43738dd31955) (w 0x33be112817c99d3 0x14c267ac6ef12d1 0x2562682c5ff0d52 0x2762687c6ed0dde)) (q (w 0x34f668789650dea 0x7f643581fd1161 0x7f40f481f310d1 0x18943308bae83e7) (w 0x29f42f641fd8dfe 0x2ebe1f783b494fb 0x14fa6a5c827117d 0x2eda6a8c04d00a2)))))) (q (q (q (q (q (w 0x349a6aac70508b6 0x1dc6c64d27887a 0x16bc2984d6d8012 0x1fdc2284d758222) (w 0x13dc278800e88a3 0x4440f681609af3 0x21e00180869b0f 0x320a4c3c003130d)) (q (w 0xc0034c838006 0x1df6001877c800f 0x1dea3bbc0030eed 0xc3df477b8006) (w 0x1f0600187c08f7f 0x1dd23ddc0030f75 0xc14347758006 0x31360018c4c850f))) (q (q (w 0x1f72675c00319d5 0xc64547dd8006 0x25b6001896c9917 0x1efa001c0031ccd) (w 0x9244e84d9d8ef6 0x371637b8b0c9b6f 0x374637b86f91401 0x215a6e9c77113d5)) (q (w 0x279400c800f002a 0x37b63be849a9bbb 0x2b6419e86ab0c15 0x37be42a884b0fae) (w 0x22742c7876b1141 0x1bdc6b74df394c6 0x37ce3728df31156 0x222a6fbcdfb0e1d)))) (q (q (q (w 0xfa41f78893146e 0x4e42a04df9879a 0x1962704c50b0e12 0x92418a46598972) (w 0x387e377870e9c1f 0x226a578c6c515e1 0x7dc458486790ce 0x156c4e44e4183d6)) (q (w 0x396e3758a009ca3 0x17ca730c0db1185 0xac40dc4e67844a 0x2f2c2fe4e6b8566) (w 0x33c2b881989797 0x15c60998cb8819f 0x15f63c588170af9 0x1ec644808d0161))) (q (q (w 0x205e26584fa8f17 0x32e615882a90835 0xf0a736c3631b65 0x2602737c2890526) (w 0x26f2738c76d0ebe 0x1c045f44beb97d6 0x10f4079851a9ceb 0x146c01484909cef)) (q (w 0x45c19d4e7b887a 0x271a73ec2f50dea 0x9643124e7f8dbe 0x3a1612482809d07) (w 0x187a743c75f1411 0x147a30fc62100ba 0x198430f4dbd9b7a 0x1afc639461f8cc6))))) (q (q (q (q (w 0x3040be4e918d62 0x1b743a14e9382f6 0x2c661308b189d2b 0x3a66130810f066d) (w 0x17f273ac5bb1ce9 0x199474a4bd997b2 0x7ac0b04e958cbe 0x10c428188bc9d37)) (q (w 0x1aac3044e9d8df6 0x3a8637b87549d3f 0xd3a751c26104fd 0x17fa752c34d1bbe) (w 0x377c1a64b939726 0x33a266ac2ff19aa 0x1e5c7014ddf948a 0x3aa658082809d4f))) (q (q (w 0xbd41408b010621 0x1d52755c6db0492 0x45c5514ead8dfe 0x3ac6036827e9d5f) (w 0x14c2228c77d08a1 0x1bfc5b04eb38236 0x188430f82729d6b 0x18861ae8dbe8c3f)) (q (w 0x36fe09380e502f1 0x30e01b80c30859 0xd6617f835919d1 0x2e1a75bc5910bdd) (w 0x140c6fe4eb98a06 0x17fa75dc58f0dc6 0x320a151c2a10546 0x2f3275ec2f705f2)))) (q (q (q (w 0xed25e6c44f0242 0xd2a75fc70307f2 0x1afc1944ec18266 0x1cc1404ec38d62) (w 0x3b1e641827a9d8b 0x11aa5c5c05d1715 0x20c460b405d80ba 0x2dac5044ec99642)) (q (w 0x1bf41af897d0ece 0x3b3636e80049d97 0x283230fc6f90c3d 0x187a767ca091d9a) (w 0x187e33182950cc2 0x1a2c4128ad9020d 0x19a42fa8df51726 0x98431989f10492))) (q (q (w 0x251c36c861f13f6 0xc6a30fc96306ca 0x170c3a94663822e 0x3b4633086650dee) (w 0x3b3c30f876712f9 0x1bdc506461f9d96 0x3b2c73f87169d97 0x1dec3d4461f8c3e)) (q (w 0x3b2c73f87188f53 0x3b2e07781769cff 0x197c33285970e81 0x29ce53983109d9f) (w 0x3b3c1fe835b0785 0x1b6c1884ecf9da2 0x1b6c5394ed18492 0x15446824ed38492))))))) (q (q (q (q (q (q (w 0x27c44da82490cd2 0x2fa42d386270c9a 0x1b641f788ed021e 0x20443e888270dea) (w 0x39d44eb8e7d0faa 0x3a54504876513ca 0x28343aa83cd0812 0x1984332861f0e22)) (q (w 0xd7c4b18365128e 0x92474048ed9cfe 0x27c44dac6d90bea 0x1f4441388ed13f6) (w 0x279473a89d71cfa 0x102474a8a090eca 0x19945068755079a 0x187c38886270cc2))) (q (q (w 0xd7c4b18365128e 0x3b3c5b046659cfe 0x28244f28a0d150e 0xa3c4be87670ee2) (w 0x197c14c82950cc2 0x187c73f87110e26 0xda433288a8851f 0xc42147ce7f051e)) (q (w 0x320c306429585ee 0x91416e82808533 0xc1c09a8b7c85bb 0x1b8c558461f8a0e) (w 0x199617e88428cc3 0x1dda388c07308fd 0x271a454c7bb04be 0x3a1c506865f16fe)))) (q (q (q (w 0x197e1478a0513ca 0x23b608681150ef9 0x197a4a3c0670eed 0xa3e1478a050ed6) (w 0x2f3232fc5971c75 0xbcc699496384ce 0x17d4023827c92fb 0x85c76540478492)) (q (w 0x18c08a815e938f 0x27962e18c3e93af 0x17ca4f8c279182d 0xecc71449fb8426) (w 0x236c4f28982940b 0x9a2504c975129e 0x283613e82810572 0x33ec68380350201))) (q (q (w 0x2ac603682808203 0x25425bec04904f9 0x165c5ef4bcd8766 0x87c4734be9843e) (w 0x27944a64c17840e 0x24c446b894b127e 0x9241ca830e99f7 0xe8414387d89a0b)) (q (w 0xe861dc8be8850f 0x9361c9824d061d 0x2d623ecc2fb0f7d 0xecc20f4b5986ba) (w 0x333666687be97d3 0x22444568df3115d 0xd741f4834e9a67 0x284c1a989669c53))))) (q (q (q (q (w 0xf9411d829a9ceb 0xa3c1a7835107be 0x342c3338d2a9cff 0x941404d0b8e8e) (w 0x196c421401d803a 0x1e9450640258cba 0xd8c1128be88cb7 0x27dc4f288e88cbb)) (q (w 0x38a25f4c95d13be 0x1c0c1aa4d2b8e06 0x36d41f488fe9c53 0x3a06147870316c2) (w 0xa3c1f488ff07e5 0xb7c16d87ba9d0f 0x38a67438e2885b7 0x3a561c9838d1d8d))) (q (q (w 0x9a214ac3910529 0x111c224849b0f56 0x24fc53189e88f57 0xd8c1934ec793d6) (w 0xd8c5e083269d97 0x3b563948cd09d9f 0x9f25bec04116f9 0x2df42998045007e)) (q (w 0x1c0c1f48c84807f 0x8f411d834c808b 0x90c1cd830e96fb 0x1c0c1f487569daf) (w 0x183e130860e9db3 0x2c3276dc35d17e1 0x2c4c76ec6ff0cfa 0x46e08d8c9e9dbf)))) (q (q (q (w 0x296447f8edf12f1 0x327e14786e514c6 0xd8c1128bbb0831 0xa3c50a4edf851e) (w 0xa6e147829a942b 0x2bba353c28f0d4d 0xa3c1f04aef851e 0x2cae1478b2a87c3)) (q (w 0xea258dc28f1635 0xa3c59b43a9851e 0xe9614783a4966f 0xfca5e9c28f17a5) (w 0xa3c61d43f3851e 0x2c4e1478b129877 0xfc21fac28f07e9 0xa3c61243f1851e))) (q (q (w 0x2e8e1478ba2984b 0x3a5ccc28f1731 0xa3c5d3400f851e 0x2fbe1478bee974f) (w 0x2aea5d2c28f1749 0xa3c6444abb851e 0x5614780149913 0x289200cc28f0031)) (q (w 0xa3c6ac4a25851e 0x355e1478d569ab3 0x36a25ddc28f1775 0xa3c42d4da9851e) (w 0x24b6147892c90b7 0x2dda44cc28f1131 0xa3c5924b77851e 0x37a61478de8964b)))))) (q (q (q (q (q (w 0x2b0a636c28f18d9 0xa3c72b4ac3851e 0x11e614784789caf 0x390a6dac28f1b69) (w 0xa3c6bc4e43851e 0x2e461478b909af3 0x210a147c28f0f15 0xcd4421478b85f6)) (q (w 0x106433e8bc0866b 0x206a421c3ef0eb2 0x1c943c54ee18246 0xfa46038ea48e4b) (w 0x231a3c5c2ff0e06 0x2162603c217044a 0x3b6c4224ee3801e 0x3b9e16c841c9dcb))) (q (q (w 0xecc3728d67174d 0x3b1e76389749dd3 0x3bae00780191089 0x3c776c0191035) (w 0x3bbe27984ed1c86 0x3bc627984ed19a1 0x2852779c6c10ea5 0x8544584ef5875e)) (q (w 0x3b8a60bcc17118e 0x28da771c019002a 0x3b9277bc8550fae 0x8f400680130476) (w 0x397c0ef4ee5802e 0x29ea72fc129014e 0x547764a7b8d62 0xe4c3df4eed801e)))) (q (q (q (w 0x112c299438d871a 0x8f411c832c8727 0x38461fd8e109df3 0xe4a77dc6770eb1) (w 0x19a43024efd8242 0x28e05180b09dff 0x2262058c1111c05 0x85446c4f019dca)) (q (w 0x4440f18e729e07 0x22ea783c6ed1e0b 0xe4a784c2250432 0x34cc44a4393823a) (w 0x3c361a98a789e17 0x134c787c4d50ea5 0x13642e94f1188de 0x6a789cc8516c2))) (q (q (w 0x6e0078019002a 0x225408482ff1e19 0x1d12786c10906a6 0x23ea78ac6e51626) (w 0x2b8e11e823b15c6 0x2aca2b1c7230ac5 0x4440848a7907ce 0x13c427b8eec8e47)) (q (w 0x547754a79910a 0xf7e1ef829a9dd7 0x24aa781cf0312b5 0xf7a683c2391a0e) (w 0x170477143df87ca 0xfdc72b4f178b6e 0x2d1473f83f09e33 0x39a40ee43f185fe))))) (q (q (q (q (w 0x13c427b898e9e37 0x379e6f3891a9e3b 0x263a78fc11702b9 0x17244c74f218b82) (w 0x17cc58285e89e47 0x1d0424e84a1096a 0x19cc11b4b05956e 0x9943054f25922e)) (q (w 0x165400c42658cf2 0xfbc47a460b8b0a 0x28847174f2791ae 0x2f3e5e7891a9e53) (w 0x143a6a1cd4302c1 0x1bfc586450f818e 0x16fc4c74f2b8cf6 0x17447914f2d8b6a))) (q (q (w 0x3cbe2b285a09e47 0x3c9e2d385ad1e4d 0x1f5c41a8e9f0675 0x1bd46638813101e) (w 0x37ac58683cd0cee 0x4a4770480f8dee 0x3b862258dec9d3f 0x10b2798c7c502b9)) (q (w 0x4ec40d4f339792 0x1bfc78d4f35826a 0x3cde0f588829e37 0x1cb45758f1b175d) (w 0x17c42598a41131e 0x170c3ac82150bda 0x16d44c74f1b87de 0x3cee41986089e73)))) (q (q (q (w 0x101a79ec1ed02b9 0x1bd44af4f3f879a 0x170c50d4f418de2 0x113c2268dec9437) (w 0x160c2c9898e889b 0x279c5eb89b69e87 0x19f41fd8b609e8b 0x2c6c52c4f478dfe)) (q (w 0xe2c0dc4f498b2e 0xa1e15082869e97 0x113c523879102b9 0x44479e42a1822a) (w 0x17242e88eea889f 0x3d3658d87449e7b 0x14c27a7cad9053d 0xb1455d4b1f963e))) (q (q (w 0x226c38d88a49ea3 0x97c2258b569ea7 0x20943db8f4e9eab 0x17d412485ff105e) (w 0x3d5e1dc8a589e9f 0x30ec50a867d0ea9 0xedc1dc88cb116a 0x13646424f598e4e)) (q (w 0x3d7639387551eb7 0xb6a7afc6f70505 0x80c5974f618eee 0xa043d382da965f) (w 0x348c0af4f63941a 0x3d9610f8bde9a47 0x3d9e1b283b3123d 0x24c24c3ced7130d)))))))) (q (q (q (q (q (q (q (w 0x22fa76bc36506be 0x2852337c30f0cde 0x2bdc54384190552 0x182245fc3b9042e) (w 0xb3c34146098de2 0x3da63e2815e95ef 0x277a7b5c63b13e5 0x19f475a4f6d8c82)) (q (w 0x3dbe16486829d6b 0x4ae106812b183d 0x21e0d28089010d 0x30ec1db8a151d69) (w 0x1a5c746833c8113 0x304c66a46978d36 0xd5c17f870307d2 0x3c00a880699ab))) (q (q (w 0x4447814e8d8032 0x1f141874eb5822e 0x38d62e08e349e07 0x1b327b8c58b0e89) (w 0x20ac6fa4f738682 0x1f1a7bac7c90cce 0x3c8c61f4f77879a 0xbe417b82989e47)) (q (w 0x3de62cb8a588533 0x9244b4829f1401 0x1bf41b087189ef7 0x3dfe33e8db49efb) (w 0xe2c3338c6b0621 0x3e063418b6098d7 0x300e3a08c03156d 0x3e0e27685c10bd1)))) (q (q (q (w 0x3e1603682011a49 0xfe3d7880d007d 0x5827c3c5a71bd5 0x12d455b4f8980c6) (w 0x3e3610c85f29f17 0x31127c0cf5d1f01 0xdec1e14c458de2 0x3e2e7c587409f1f)) (q (w 0x2c6c14d86710e8d 0x61e2b081869f23 0xc422b0cf390bd9 0xc3474a4f398486) (w 0x3e4e33d8a269d2b 0x3d520cdc56f0335 0x1b7448b456f8242 0x3e5637d8a809eab))) (q (q (w 0x33225c0c62f1701 0x1bd466c4cc98c76 0x387e36a8e1e99b3 0x36ba08dc6f50235) (w 0x102c5614daf8daa 0x2b0e27f8d748817 0x325a15dc6db0575 0x154c6524c978de2)) (q (w 0x1de636f87789aeb 0x386a7cbc6351d45 0x1bcc58c4e1b8daa 0x114621284509633) (w 0x26d2307c6f30c1d 0x1b5c77f49b58c52 0x3c061998f009dff 0x3c9277ec6f51df9))))) (q (q (q (q (w 0x1bcc1324f258dba 0x335e3738cd684cb 0x258a147c00d051d 0x4472f49638dea) (w 0x1e2e1ab878a9cbf 0x1a5a226c4250899 0x1bc46f246978de6 0x3b263178ec89bcb)) (q (w 0x1c8a783c0db1e0d 0x85442147238666 0x3d3e3178f4e9087 0xa7a58fc6f5163d) (w 0x112c3d5429f8492 0x7600e8e948f57 0x317a001c6f50005 0x1aec2c787410d7a))) (q (q (w 0x102a74ac6dd1756 0x18b464b440b86ae 0x3c061ae8f00992f 0x397a147c221051d) (w 0x154c7834e5f894a 0x210e2e188429e0f 0x1eaa7a7c6db1e9d 0x1b7453647ab884a)) (q (w 0x321476e8e569f33 0x32960398ca49dbb 0x25461df859712a1 0xc3a7cdc20f1b59) (w 0x165c1c587411eea 0x3dd639382491ef2 0x3de639485831609 0x3e764a78f5f12d1)))) (q (q (q (w 0x3e7e56c87b3053d 0x183a569c6fd15a5 0x1f44419833d0a4e 0x234c20f452784c2) (w 0x1f8c20348338e86 0xcdc6ad860e91a7 0x1aec36283549f43 0x3c862db8f209f47)) (q (w 0x3c8a7d2cd5b0c19 0x9ea65fc727197e 0x7e40ae4fa78c66 0x1e263c487909f53) (w 0x15827d5c2470629 0x16fc6d5456194fa 0x3d142b08f431f5b 0x2d5a2b0c9e7136e))) (q (q (w 0x45c37a8de70d56 0x3d0e33b81069bcf 0xbcc3d68b0b065d 0x3712585cb1f1546) (w 0xd8c7744f458b4e 0x13b47104ee9844a 0x2c4c656829a9c43 0x18ac48e4cad8dca)) (q (w 0x444516462b9232 0x190c4a04a2d889e 0x2b14413866e9f5f 0x3cc418a466f8492) (w 0x25b27d8c2f9021a 0x1b6c126830f049e 0x352e5628d4a92db 0x26aa7d9cf991391)))))) (q (q (q (q (q (w 0x225c78b4fb580e6 0x7b42f985ed11ae 0x2afa78bc58f03c2 0x1ea27dbc0e70a0e) (w 0x31e4506810d086e 0x1ebc3fd89d702be 0x1ea6039854d0f26 0x29aa63cc3e91eb9)) (q (w 0x3a52535c6f90f3a 0x10dc3884fb986be 0x1e942f9800709c2 0x57c50681e1021a) (w 0x1ebc3fd89d702c6 0x1cc124866f0f26 0x25bc4bb858f0aa2 0x4364b8896b12ea))) (q (q (w 0x296271dc59d1c75 0x3ef64578fbb8112 0x2c427dfc0350a35 0x1b4088888314ba) (w 0x345c0b1815d136e 0x3c842f64d1793ce 0x279c52e88ef17ae 0x220c1138b109e43)) (q (w 0x3c84088815900da 0x163c68b8551136e 0x345e4bf89e71392 0x3c864f98bfd0cdd) (w 0x2aee20d82e71575 0x345e68b8f210f25 0x1b8c3938a8d1475 0x3f061798354951b)))) (q (q (q (w 0x3f0e2c385991c61 0x221c2c784f913f5 0x27ee4f588f31376 0x3f16187824917d1) (w 0x6e2506c2471419 0x1142045c08b01f2 0x384a7e3c5330992 0x107a7e4c5830b26)) (q (w 0x263a7a8c4191ea2 0xa6a7e5c5870b32 0x165c46142c5858a 0x2a347bf4fcd8b1e) (w 0x14627bfc58f1e92 0x317c5784fcf8976 0x25b27e8c6c50d96 0xe643df438d871a))) (q (q (w 0x3324402438f871e 0xe662988c4d09fe 0x3cf2664c4b10881 0x1bfc7dd8c850b32) (w 0x3b72642c96907ce 0x3b7639386ff0b86 0x236437188fb1909 0x23bc76e8a10990b)) (q (w 0x1b6c7074f3d924e 0x3f4e3268b089c1f 0x1bfc7dd8f5d1f95 0x3f5e2c78fba9fab) (w 0x37e47dd8f5d1f85 0x163c7de836a9bf3 0x1b8c44783331d2a 0x16747a64fbd913a))))) (q (q (q (q (w 0x19fc3124f4d8dc6 0x30be2a98c2e9f87 0x355c00c842f0a41 0x3f662548015001e) (w 0x11fc23e84351dc1 0x19422585349dc3 0x106020845080cb 0x196a228c21f1ea1)) (q (w 0xe84461465b800e 0x25c1ef8aba9ea3 0x25e1dc81b91cd6 0x1921efc1151f11) (w 0x25c3f94065822a 0xee410f865f0e8a 0x90c00140978b3a 0x11461dc84508007))) (q (q (w 0x192432fc63d1361 0x1414254842c9577 0x117c21e843b0a0e 0x125424b851d08ae) (w 0x8ec21744958c9a 0x1b1c283862317f2 0x147428d802d090a 0x125637c864d092a)) (q (w 0x1c42311cf711c25 0x3dfc50847118c92 0x231a5fcc6e3124e 0x1b8c46888b51fae) (w 0x24bc04b89689cd7 0x1b8c7358de113d6 0x2bc17a80029ee3 0xdbc22840038666)))) (q (q (q (w 0x37842ce89eb125e 0x384a7c4c6e31cd6 0x3d1c7a64fd789ee 0xccc7c44fdb8e4e) (w 0x16ac0204f719ee2 0x2d8a020c5310a66 0x17446e24b63822e 0x12842e94f898cf6)) (q (w 0x30f455b8fdd893a 0x2c6c7aa86229fbf 0x243436e8f471f12 0x162c7dd46238e4e) (w 0x242c1e689711e26 0x238c48685251cfa 0x163c76e4b1b85ea 0x3f8e27f85309fc3))) (q (q (w 0x4763bb811d1899 0x37e2759c5011d65 0x1bfc44e86e3111e 0x1d041828b649bf3) (w 0x2d967d183550e8a 0x3f9607280f310ad 0x14c27f3c09d0165 0x9244cd4fe99022)) (q (w 0x248c427830e9fd7 0x3fb62208b869247 0x17cc58288970d86 0x163c7cc80f302e2) (w 0x3fbe3718af31d2a 0x2c8a7f8cb01061d 0x3b424beced112fa 0x2b147074ff385ea))))))) (q (q (q (q (q (q (w 0x28dc23187d1033e 0x28da0cfc11f05ea 0xbd40cf84639da6 0xfbc69e896511de) (w 0x27cc7ae8c79079a 0x378404488cd124a 0x284437f877112fe 0x17742a58525124e)) (q (w 0xda46b245db8bb6 0x1be453687191136 0x15242a686e30bb6 0x17763818c788bb7) (w 0x1ecc293868b1641 0xbd431987c9158a 0x199c7a7452784c2 0x3b441c58a871da7))) (q (q (w 0x3fd64b282f50a4e 0x8347ee8fcb156d 0x1c0c780804518f2 0x1b8c29289f31fea) (w 0x1dc44bf8a110e4e 0x176445589fd1922 0x3fd62ed854b0a9a 0x3b441c58ed314bd)) (q (w 0x374417a89f70a4e 0xda47a08f9d0dee 0x297e3988f7d0506 0x3b441c58ed3046d) (w 0x224c17a85278a4e 0x1bc43c7835f1146 0x1b8c52f88a5115e 0xbd4293897694bf)))) (q (q (q (w 0x260c7be86f1129e 0x1b8c52f889512f2 0x1dc42a68ff50bb6 0x22bc1b489828a4f) (w 0x9e56c80268bb7 0x1dc44b78f5f1375 0x3d741578a1494bf 0x2a1c492832714f6)) (q (w 0x25fc50883b306c6 0x3b4e49386e30ee2 0x377e35e86bf1bbd 0x22ac4a48a991da5) (w 0x3e76293854b0a9a 0x3fd61b483671265 0x3fde3c787791299 0x3fde7fb87711fe9))) (q (q (w 0x3fdc7fcc7711e15 0x15342938f9d0e62 0x3e762c38ab68a4f 0xfa47fbcfdd1e26) (w 0x1c9c3718703008a 0x28dc0cf8a729ff7 0xbd42d388ef03d2 0x259458683cd07de)) (q (w 0x31e433d8f5d1a7a 0x149437f8089124a 0x1b6c6f088cd124e 0x1a346fa4a738492) (w 0x2a8c3d688251646 0x16b44b28261023e 0x176429288ef1ff6 0x27f412486db0a4e))))) (q (q (q (q (w 0x2e4a7fdc9f314e6 0x92436d8ec90d0a 0x2b6c6fa46858bea 0x1a2c3468adb820e) (w 0x3c044b282610d0a 0x27f46488ffb041a 0x1b6c1248a7317fa 0x1462345c97f13e6)) (q (w 0x1dac3454ffd8a0a 0x3ffe3b58a108d17 0x1a2a800c2cf1f01 0x27ca345cfff0ee2) (w 0xe6c3ee4a7394e6 0x2b641898e7d04ca 0x1e4c3c88ac51442 0x36c08b82f502ba))) (q (q (w 0xe6e2fa86290db6 0x25fa3eec2611545 0x3fee7ff87711ff6 0x2d8421d88971c4d) (w 0xe6c4b287031e46 0x280c29289f30c9e 0x6ec4fe8de1119a 0x5721cdc97f07de)) (q (w 0x45c17a82610f12 0x17d479d89b68f13 0x3fec4f9839b1e42 0x31e45b08fcb0cee) (w 0x1e244b2870307d2 0x36c4fe8c910c66 0x25fc6f088cd03f6 0x3ffc3b8868b1156)))) (q (q (q (w 0x3ffc4bf8a730a4e 0xa7a1cdc76b0ee2 0xa7e3e987b3106a 0x28b43c98ac51495) (w 0x2aca345c0db0162 0x2e7c7144a2d82e2 0xa2c11e823b11f6 0x292e124885091f7)) (q (w 0x2b14405822f0625 0x36c0ae87930f22 0x8be17a811703f6 0x14c451986990625) (w 0x1e4c3c88ac51016 0x3bdc70f4a7382ba 0x1f7608f87dc973f 0x260a714c0d30cdd))) (q (q (w 0x1f5277bca110ede 0x3a9e08f8e7d1d4e 0x1e22791c0db0f11 0x3f523c4c0db03f6) (w 0x1e4a79dc9270dc6 0x202c7244fd58cde 0x1c3c42a884b0fae 0x1b4c3208e498dda)) (q (w 0x1a5c6f7870e9ff7 0x220c03789b68d2f 0x3b4e07a8ed29bdf 0x1df458584ff0935) (w 0x34c06a869109ca 0x5840ae85df00ce 0x1f743c8881d16ba 0x18cc66a896504c2)))))) (q (q (q (q (q (w 0x16b4501899f0c0e 0x298c2bb83b303d2 0x18405a44e58222 0x1e4459781611106) (w 0x133415482b31ca6 0x19cc1e6896509b6 0x3cec33d8c79161a 0x149c27289fd0dfe)) (q (w 0x2ae446681e90b5a 0x298c2cc86e3150e 0x25fc1d98925098e 0x3b4c7fc81110ee2) (w 0x1cc41cd876b1292 0x10020f4c76b11de 0x3ffa200c289051a 0x326459741e983d2))) (q (q (w 0x3f9a272c4eb05ca 0x52402680090132 0x77c65c8c9b0322 0x220c108841b03ba) (w 0x64431984e48323 0x1d6408b86771cd2 0x199c2e8896513fa 0x32fc2cc8f3b1482)) (q (w 0xfbc7fc8a87124a 0x25fc76983b314c6 0x1b8c29287310ee2 0x1dac4a48ab90a4e) (w 0x6467ff81e90736 0x366a0f4c7c31da1 0x8bc452439b8016 0x3fdc6f544e59196)))) (q (q (q (w 0x1c9c2ec86e30a4a 0x3a9c44747dd8dee 0x149446a88b511f6 0x23ac791888a91ab) (w 0x194476648fb9162 0x17f4275887c924b 0x1b3472e8db10866 0x177c34c84fd0d52)) (q (w 0x209c408881f0a62 0x47c51b87d10faa 0x2dc0f988fb0dea 0xa143c78627081e) (w 0xfa439386e31afe 0xacc154866707c6 0x28541f68c3b046e 0x1bdc14183cd11aa))) (q (q (w 0x23ee37a84031bc2 0x13ac4338ea710d1 0x3d4a0f9c1f30bbe 0x1842ef816109ce) (w 0x2dc05a81e1081e 0x1f543cb881f03e6 0x7ce08f83cd146e 0x36c72987c31c1d)) (q (w 0x7cc458888b11d2 0xbd447d860714da 0x8dc15982a90aee 0x136c2668a151876) (w 0x395c2c385250ba6 0x1bdc14183cd11aa 0x1b8c39384031bc2 0x7ce2ec87dd07da))))) (q (q (q (q (w 0x36c31e8d4b0f25 0x22e44ae81111c06 0x38c2266c8d91126 0x23ea00dc01b1d4e) (w 0x133433d84dd099e 0xfb461d82370cce 0xfa420183cd11aa 0x13ae6f086f70506)) (q (w 0x3c00a801b11bd 0x13ac6e2401b8032 0x133400d857703e6 0x161c1f482370cce) (w 0x3d5437187271cae 0xfb420188d51876 0x1bdc14187dd079a 0x1e2447541f39bc2))) (q (q (w 0x3714458888b0cf6 0x6c0f985a70b5a 0x3d541f484cd0dea 0x1b8c3938e570b0e) (w 0x235461d82370cce 0x378437b8283079a 0x6e3ee83ed0806 0x138405d840f0f1d)) (q (w 0x5842ef886d00c2 0x394c3c8881d165e 0x24c41e687271e4e 0x8dc15982a907d2) (w 0x23dc50a83ed1876 0x1f741f68e570aee 0x235c699811103de 0x1cc4141801b11ee)))) (q (q (q (w 0x6e37b87270dc6 0x25e20f9c7711129 0x1dc446d44cd8ee2 0x174e3ee819089d7) (w 0x1b8c3a2837b1fbd 0xa341fe47898e4e 0x1dc44a747dd8512 0x219e7c78f24903f)) (q (w 0x1e242ce88d58fba 0x176437185251efa 0x149c0c8801b0dee 0x1dc474347898ba6) (w 0x1bdc2ec8fdd187a 0x2a343a28ab706f6 0x644293801b0ba6 0x237e37187270a4a))) (q (q (w 0x23a606d87711175 0x29cc0ae86a3158d 0x23ee1c588e911d7 0x26c27080b910d1) (w 0x7142ef8061015a 0x1e8c40e81611c06 0x7bc409880b0f32 0x32cc1a0878e815b)) (q (w 0x35fc378853109fa 0x64429386e3099a 0x1e8e3b88c94838b 0x18f41248d4b0f51) (w 0x181c536896f12ee 0x2b42978425038a 0x23ec11b86670552 0x1b8c43387dd0666))))))))) (q (q (q (q (q (q (q (q (w 0x8b42bb85d3079a 0x1dc445d80db0bb2 0x13ac2d6811103de 0x1e240f988df0b3a) (w 0x2b629381910036 0x2b40e2c7711265 0x6e0c885270036 0x224c36d824915b5)) (q (w 0x2a8c0f440ad9146 0x8bc13081171192 0x39146fa41e985ea 0x1b6c12482a1130e) (w 0x257431980db03f6 0x2bc0f489611172 0x13944af41e9815a 0x3e047a082b703d2))) (q (q (w 0x223c37a822e83d3 0x181c7dd8c851eb2 0x28ec3338de103d2 0x7a63718a590716) (w 0xa0c0f4835f0f1d 0x19dc6f585a70dee 0xc220f4c7271d42 0x8b63668521018a)) (q (w 0x7a61f781bb03d1 0x3fc215842f1b61 0x12a400c800f002a 0xa0c6f081e90b32) (w 0x37ac2e486f71eba 0x3fa441b41e987de 0x8b408b810709fa 0x29da116c6f11262)))) (q (q (q (w 0x37ac1af8899039e 0x35fc116822f87de 0xb3c4a184bb1282 0xe9c61d80891476) (w 0x34cc7718f550b32 0x172433b81e911ee 0x37ac7508f5d0b4e 0x1b8c39883ef0506)) (q (w 0xa020f4c6f70e4e 0x10dc23a877705b6 0x3acc2968249120a 0x202c01287b31056) (w 0x1b6c18987c30f92 0x25da012c2f50dea 0x9452f422d8ee2 0xfc7c0837514da))) (q (q (w 0x19bc37a8e6f0786 0x13f406980ef0492 0x146428d8627103e 0x53c53282331efa) (w 0xe2c3338a8d0dee 0x1c9c55b84bb0e8a 0x7a41168a3b0dc6 0x37ac2d385270036)) (q (w 0x2d3c47d40258322 0x8ce3b888fe807f 0xa8639383fb1cad 0x9640338f6104f5) (w 0x2d9432b842102c6 0x207c3d9882b0f2e 0x4543e487cb1576 0xc3c5368109022e))))) (q (q (q (q (w 0x3e0401f83751f62 0x39bc1e18b4f11d2 0x1c9c3a2838b151a 0x8b412486db0b4e) (w 0x1b8c11982a11bd6 0x64400d81e90dee 0x6cc68a403f8a4e 0x41c06982f3103e)) (q (w 0x1e1c56c830f0622 0xb3c6fa882f104a 0xfc7ed8f4d099a 0x9436d81f30492) (w 0x1c9c3a2838b0cce 0x8b42618b610cee 0x3d746f585c90f46 0x1bdc37182330542))) (q (q (w 0x64400d81e91476 0x6c0f481c50a4e 0x8b2012c5270322 0x2c643e98835020e) (w 0xf347c484cd038a 0x371433b86f71eba 0x1e8c2e88c3f103e 0x7a401285870b32)) (q (w 0x6e29381910036 0x37fc012cd9b0a31 0x383a01fc6e30e82 0x45606d8e030f8a) (w 0xd3c12c810914e1 0x202c51941b3869a 0x4443c88115038b 0x7143c841158162)))) (q (q (q (w 0x7ec7988e0e838b 0x2f6c76841e981b6 0x1d1213dc2f51e9e 0x3e8c1798af118d6) (w 0x2dca184c6db06aa 0x58a1fdcbfb1062 0xe5406d84219e06 0x1b8c2ce8e3e89cb)) (q (w 0x1aec35e803e8ba7 0x1ea65a3847c8f13 0x9847a7868d0d09 0xcf43548fa4904b) (w 0x20944fb483196ae 0x37444b486271133 0xa0c7be871d0dd2 0x64437188af0bb6))) (q (q (w 0x6c2ec8dd31306 0x2266319889891bf 0x3f5465248e98dea 0x7842198d4291f7) (w 0x23ec0698ba10a42 0xee471d85d30d86 0x27dc0f488d10b3a 0x192408b82f50dc6)) (q (w 0x29b44dd84e700e6 0x149c37188e91402 0x17646e989830322 0x1a346a548e98036) (w 0x23ee1af87188d1b 0x1bf42ec8dd31306 0x64437188e912d2 0x6c4a688df0036)))))) (q (q (q (q (q (w 0x169c356880e8037 0x9843c186371062 0x38c23c1c4490dea 0x1ab4418480f8b0e) (w 0xd943c748319bce 0xf347c38aa291bf 0x45c0b08a230f22 0x2adc25d851a91d3)) (q (w 0x297e39386e31476 0xcdc538cd5b020d 0x37ac6e283cd0cee 0xeec7924a7384c2) (w 0x134c24887dd0a22 0x1e8c2708f5d0ba2 0x15dc2c385990bbe 0x20740ae80d314be))) (q (q (w 0x29cc2d38aa30f22 0x1c9c371822d1afe 0x1e3c30383330dee 0x18408b87831aca) (w 0x2ae45a7826111d2 0x237c29381910036 0xc2c0c887791ff2 0x394a116c7310036)) (q (w 0x3d7427583cd0b5a 0x1e8a1ddc6f71f12 0x3f7a275c5870b32 0x1d1465683ab1e8e) (w 0x1e441dd84eb151a 0x29b46b2807302c2 0xccc08b822d099a 0x149c2ec86e30a4a)))) (q (q (q (w 0x2d3c11986f70e4e 0x6443bc8ff911be 0x6c55c87310616 0x8b442d881e845b) (w 0x6c0c888df0466 0x8ce1b28d98845b 0x374c4c183bb8dc6 0x64400d85d9045a)) (q (w 0x6466e989828037 0x279c4ef8a4b13c1 0x275c4c3422d927e 0x13ae2a789ae899b) (w 0x232415b80db0999 0x27bc1c583b91876 0x1462266c9951232 0x6840cf45278d86))) (q (q (w 0x686722830e833f 0x342a40ec26117f5 0x1b0c1d986e318de 0x154c78248df9556) (w 0x261e03689fa91d3 0x26562c385991bb9 0x2f724ebc3ed1c59 0x153c44d49fb83ee)) (q (w 0x37f47f64a4b8aa6 0x37b253bc58f0dc6 0x8b2551c1850302 0x3eec51d8a630cce) (w 0x27ac4ba89150dc6 0x256c7138e80845b 0x193c2a78f4f135e 0x277c4f38525045a))))) (q (q (q (q (w 0x2a343988ec71f16 0x25d448a8fbb13c2 0x2adc51d84bb0cce 0x8b637189eb0e4e) (w 0x1e04562819f1da1 0x239c51b811f0fa2 0x2c341e683ef0b4e 0x278437f867b1eba)) (q (w 0x1bb412482f5104a 0x279c4f585dd12b6 0x99417d8d9c833f 0x2b6419e8cd912c6) (w 0x212c12587d71016 0x1bb4387885110aa 0x99613085f50da6 0x39223c0c0f51d9d))) (q (q (w 0x3d7458683cd0b4e 0x9944f086ff0cf6 0x1e044508553022e 0x19cc144829d055e) (w 0x24fc1d98a870cce 0x26443718731033e 0x3db46f088c713c6 0x256c2cc89df0da6)) (q (w 0x25d411689950bba 0x6c4f389eb0eda 0x31143548608833f 0x45c418422d8cee) (w 0x1e061248df48c13 0x1e0426648319146 0x21543c387991062 0x1bb4387884d104e)))) (q (q (q (w 0x1e066fc88a4899b 0x3f12418ce6b1195 0x20c478380db1b5e 0x2dfc33384cd0f02) (w 0x37843718a590716 0x1c3c42a87870fae 0x298c62e86ed0c8e 0x45c13244cd8b1e)) (q (w 0x19dc4f8816084cb 0x1e06740811103c6 0x914132893119f6 0x34cc7dd89431bea) (w 0x23dc49a8941116e 0x209c56c84cd128a 0x2154426884b0f32 0x2a3437687310e1e))) (q (q (w 0x100c3238b7f0cce 0x399c5318c5d1bc2 0x163c37187271f16 0x229433b80ac899b) (w 0x3eec61d8c1316c2 0x223c20a840d0d7a 0x2f5c7e881d51e16 0x399c2668a4b0aa6)) (q (w 0x199c52c87310806 0x1c9c7c58ab716fe 0x25da056c58f0dc6 0x1e1c413876d1fd6) (w 0x1b543878855109a 0xf347fd44cd8c8e 0x163c07a8a5e9063 0x253c3c08a0890a3))))))) (q (q (q (q (q (q (w 0x25ec6fa824504ca 0x209c42a879912d6 0x1c3c4258ad9109a 0x253a3c0c6ed0da6) (w 0x3a0475681111062 0x3f8433e85a711b6 0x1c7c3c08979193e 0x24cc6568a0510a2)) (q (w 0x13343b688ff12ee 0x2a3439386ed0e62 0x29641c58b7f0cce 0x2b432386e30b1e) (w 0x10ba266c01b033e 0x3cc0b7849108be 0xa5c3b6889512de 0x39bc1e18f8f1f02))) (q (q (w 0x5be28386bd035e 0x5bc428876d0e3d 0x153c2f98a5f0a32 0x12ec05684cd0aa6) (w 0x6c3988ab71f16 0x1b8c52c8b7f0e4e 0x2b60cf858f151a 0x18220b7c2610c11)) (q (w 0x1462266c2610892 0x225c25480150856 0x3de436180f301ca 0x8945828af30be6) (w 0x2ada304c58f0dc6 0x25c7bd471f9daa 0x34c06d88d11ee2 0x163c371830b0cde)))) (q (q (q (w 0x149a04bc8af125e 0x25341d98aab0cb2 0x1edc56c871f012e 0x1c3c42a884d1096) (w 0x6c37189f70da6 0x182432386ed0b1e 0x1e06292819f015a 0x18243c08553115d)) (q (w 0x1826056819f0a4a 0x18243c0c76d1305 0x261c6ba4609815a 0x34c4b488e9194a) (w 0x2f3446f88d106ae 0x2b6404b894d1572 0x212c3cc87b7104e 0x154c3878855109a))) (q (q (w 0x2b544fb88af0da6 0x6c32380ad0f02 0x18240cf86ed0b1e 0x2b634089d6812f) (w 0x19fc13784650c49 0x1b8c7c58e668c13 0x10e233fc7270b1e 0x99c12780071652)) (q (w 0x20ac19e85ff0bfa 0x1f0c3e48a211016 0x1fc408b82f50626 0x345a127c6db0bea) (w 0x25944f288ef03c6 0x2adc4f984ab049e 0x2dfc3338727133e 0x27f464884030716))))) (q (q (q (q (w 0x19fc45580db1f76 0x25243718a59124e 0x3784466858f14c6 0x99c31489f284cf) (w 0x3eec3b989fd10ca 0x249c00d87310806 0x67c371858f012e 0x3cf4510890a84cf)) (q (w 0x209476889fd0f86 0xe2c4a482f50dea 0x27cc133897f14b2 0x67c371858f012e) (w 0x1aac3bd8ccc8bfb 0x46c68c80430306 0x70c717833b16be 0x288441387b11226))) (q (q (w 0x1f8c3f287e70f3e 0x7e437a82e3080e 0x23bc021c3d5022e 0x280c4cf85a70b86) (w 0x2dfc4f9838b0cce 0x163c52c8b13056e 0x2ae446689270dc6 0x17a442888ab12fe)) (q (w 0x3e2c04b82670bfa 0x67c37187270b1e 0x17cc0b28a2c8237 0x1c9c7c58fd114be) (w 0x2c8a0b2c58f0dc6 0x3c841a687af04b2 0x23341e180db06fa 0x25fc171894913e6)))) (q (q (q (w 0x3dd43658b788307 0xeb47c889fd1826 0x29641b9818317f2 0x1c0c5bf84bb0dc6) (w 0x163c546892707e6 0x252445589f30db6 0xdce06080fe8307 0x1b8c3938183156d)) (q (w 0x2a3449383f302ca 0xc8457941658b1e 0x46c4b28165184a 0x1b8c52c8097124e) (w 0x46e133819f0b1e 0x46a0b2c677148d 0x19cc598411b97fa 0x67e27985e88307))) (q (q (w 0x344a133c3cb1cf9 0x46c50843ad8d22 0x1c9c55b4097812e 0xf2e69481b68237) (w 0x6c371811b13d5 0x8bc127895a8237 0x228437882cf01b6 0x30ec4f08b61118e)) (q (w 0xa0c78986670716 0x3eec50a8de110ca 0x1bdc51d8a8d14b2 0x1cc44f58ec70ee6) (w 0x25c38586e30a4a 0x100c00d89151322 0x277c08d84ab0942 0x1e446c3411b8036)))))) (q (q (q (q (q (w 0x1c9c6e9422f9ca6 0x46c4ba86e3156e 0x1c443d424f8036 0x1ebc47382811fce) (w 0x1b6c124866f18d2 0x34c7f2817302e2 0x1de45d58a5f127e 0x1c9c7c586f713be)) (q (w 0x37120b9c2e30dc6 0x32b433e8f471fba 0x1e0c4f08eab127e 0x22842a88073022e) (w 0x277c48a852502e6 0xe2c51d84c3151a 0x266a0b9c2e31eaa 0xa043d78ac5104e))) (q (q (w 0x24fc03986db0492 0x256c7be892d1142 0x245437182e302e6 0xe2c51d866713be) (w 0x25d41278dd31eaa 0x6c4d780970236 0x5ce5b38ca48237 0x1b6c17a824901b6)) (q (w 0x924272424f927e 0x1bdc4f545fd83f2 0xeec127467f8506 0x6c04b855113be) (w 0x256c2ee89ea849f 0x25c33f88a1049e 0x46c2ce88c7132a 0x1f72127c01b135e)))) (q (q (q (w 0x299443386511f12 0x3d743718aa91efa 0x3d1472943bb8dee 0x5844f087910cf6) (w 0x216c4ad81170f06 0x245403985fd127e 0x22840fc855113be 0x1bdc7ae83cd0776)) (q (w 0x231c12789751ba6 0x25c08d859d132a 0x5ba08dc01b135e 0x209449f416f8de2) (w 0x3df43bc895b049f 0xa7c19e43bb8dc6 0xbd43b9c2610cff 0x23ea3d8c6f1022e))) (q (q (w 0x1ec449f47e58dfa 0x1c2c53589e10466 0x1ec637187e512b6 0x1b8c3a2832114bd) (w 0xe2c46947e78e4e 0xcdc79287f19442 0x3d742e883cd0fba 0x1e3c53987e7132a)) (q (w 0x7e46e982e30dee 0x9841278ab9118e 0x1ec44ba8333022e 0x278437883bb1142) (w 0x46c4ef870b14d6 0x25b2127c01b012e 0x199c0698df51c8a 0x1d143a08a5f0716))))) (q (q (q (q (w 0x1f9e39386db0dc6 0x36c1ca81f91eed 0x16744ca88c71eba 0x1a1412e82630fce) (w 0x24fc6e9824905c6 0x93c4ad86fd0d0e 0x25d44f189910dc6 0x1bc41dd88a10f62)) (q (w 0x277c3858a6b13c2 0x46e00d80970236 0x46c3138ecd13d5 0x224a08dc0970036) (w 0x253a127c2830fca 0x1b8c12788951efa 0x5c43938c02849f 0x3a542c786e31fde))) (q (q (w 0xd947de43bb95e6 0x93c32883bb112a 0x163c3c487150a4a 0x29da127c6e31d2a) (w 0x10542f947b18d86 0x20c63a28f8b0fcf 0x146444b87e70cb1 0x1b8c41886c314ee)) (q (w 0x34c08648518b1e 0xccc3288af30c0e 0x6c428893306d6 0x3a542c787890e2a) (w 0x46c127814f0dc6 0x1b0c5c3410d812e 0x2cc43a28d9b049f 0x2bcc432c32101fa)))) (q (q (q (w 0x3a542c786e3021a 0x2402086c0970236 0x2eb407f486785c2 0x9641f9850706aa) (w 0x2a346318f7f1fc2 0x1ebc4578b2311a7 0xdac448866f05c6 0x2bcc1dd80d3111e)) (q (w 0x1c5429286511fa2 0x1b8c74a858f0f12 0x43420180970236 0x21cc4408c8291bf) (w 0xb8c587828090e7 0x17cc10985d69103 0x1ca424e88970bd2 0x163c631803f14ee))) (q (q (w 0x240148d3891d3 0x87473780ff05d6 0x130c24e85f30426 0x1d0455b8f8b0562) (w 0x23a436185070e8a 0xbae579858f0dc6 0x92433787af1101 0x130e0a7811b0b1e)) (q (w 0x154442e88d31299 0x23dc49c8f1705c6 0x2bcc06982eb0986 0x53c1b586511fa2) (w 0x1e2438a852511be 0x46c3718e950b1e 0x4360868403012e 0x163c261c6e310c9)))))))) (q (q (q (q (q (q (q (w 0x3a540868af310bb 0x17ca086c0970236 0x1c9c7bf8f8b0452 0xccc5f489f70376) (w 0x2174428836b05d6 0x24643288af30776 0x1c5400d8525021a 0x1b8c74a858f0f12)) (q (w 0x1ec2086c0970236 0x163c3718f8b112e 0x192431989b285d7 0x189c3c48a648777) (w 0x25c08d858f021a 0x1ec60ea8ab6821b 0x163c37186bb0d7a 0x2adc245824e90bb))) (q (q (w 0x163c3718bd70be6 0x1f4c0368d1e849f 0x3d3c19e887d1866 0x21964a6826105ea) (w 0xb940c4c06d0311 0x234e337824910fb 0x237e4ae893110de 0x30ac33782490311)) (q (w 0x21944f6894310fe 0x199c4578eb511be 0x89c7a087271662 0x1f941b28831082a) (w 0x5c40698f990b1e 0x2bcc74a8715049e 0x3e020c4c6e310ba 0x2a340d78f8f1cde)))) (q (q (q (w 0x21962c786e314b2 0x3fc004846f1cf5 0x2adc5bd81af093a 0x11be6bf86e30e8a) (w 0xffe13b83ff16c9 0xffc1448e6f0305 0x4406080191f06 0x2bcc2c786e301fe)) (q (w 0x24cc46988708307 0x1b443943ff92ee 0x56468c82f705f2 0x1e4c3d78c371726) (w 0x19bc2fa86db0492 0x4444fb894d1402 0xa741ff88f305c6 0x82459886670ce6))) (q (q (w 0x10cc0c181af043a 0x1ca40ea85191bfe 0x179423786c30e56 0x784069858f0a4a) (w 0x3e6443288af06d6 0x93c0b8801b0312 0x21745798e950e2a 0x1b8c04b810d0236)) (q (w 0x32d40cf871e8307 0x3e642c788650306 0x21745798715049e 0x46c08681890dc6) (w 0x8a20c1c01b012e 0x547c184db016a 0xaa415985e90856 0x19cc245848d0516))))) (q (q (q (q (w 0x1b0c39481d50a32 0xc8407e8b310e8a 0x6240c18ab901d2 0x93c0b8858f0036) (w 0x21745798e950e2a 0x25c08d86e3021a 0x1b8c42e87150c4e 0x6e086811b012e)) (q (w 0x207441c878704f5 0x3d9c4ab89c31276 0x270435d86fd0df2 0x25e00d89c90f3a) (w 0x28dc03887cf0501 0xf344718877185a 0x20cc20b8aad0442 0x1c9c321879d06d2))) (q (q (w 0x8dc79282a91eaa 0x6c4e082491392 0x7bc6a387d4821b 0x188c4718b1b0b5a) (w 0x227408b81e91186 0x27242a482f5021a 0x15dc04484e7012e 0x27043b5879d1f76)) (q (w 0x6c48689bf139a 0x255c1af8d08812f 0xaa4119893b012e 0x194404482371e4a) (w 0x1e7448689cd1d9a 0x26ac4df876b1392 0x6c4df8d690036 0x4362df8f2a812f)))) (q (q (q (w 0xf343548e970ead 0x199c1248b9f0bfe 0x3f2453187471276 0x2ebc471811f021a) (w 0x20744e186ff0112 0x18fc376801b121a 0x11d47b1411b8e4e 0x1aa41ba83930a5a)) (q (w 0x19c448285ff0536 0x22433e87470cce 0x24ec64b82491386 0x238c5318e130cee) (w 0x3f242d385b516c2 0x177402283e913ca 0x25c408d89570e06 0x202c56c876d139a))) (q (q (w 0x213442587b7104e 0x24344e2870f10aa 0x14945f586ed012e 0x302c4e089ab0c7e) (w 0x331a08dc01b1392 0x3f247dd41838d5a 0x1e0c4e18189821a 0xa0c44e8551022e)) (q (w 0x75637b86dd121a 0x2b92104c2f508c5 0xadc2d3804315fe 0xeac58988c3187a) (w 0xf54104893b15da 0x1d04471838b0cce 0x4347e48edd0e8a 0x1b7448689c51312)))))) (q (q (q (q (q (w 0x25c437b87270666 0x194400240438036 0x46c36e81d50086 0x26ac4e08643012e) (w 0x1bd426640438036 0x1f1465241d58aa2 0x6c02189cc8413 0x10c56989568087)) (q (w 0x361a127c01b0236 0x27943da88e30f2e 0x92417189cd0502 0x1cc2a889c10c86) (w 0x10c4ab878d113a 0x25c44d5811b012e 0x273204bc01b049e 0x255c04b893b10b6))) (q (q (w 0x46c00d890d0086 0x1e440b28dc48087 0x1bc434580b10b4e 0x169c6f240978222) (w 0x18dc0ea411b8cee 0x626486818882cb 0x11a0eac5b51c25 0x26fa023c7b704c2)) (q (w 0x2092127c01b0ed6 0x29d4797428b8c7a 0x45c1de82af14e6 0x298c44e84bf1e4a) (w 0x3d7c1b28a4f0766 0x100c398828b1276 0x93c39389c91382 0x255a154c6f10036)))) (q (q (q (w 0x27243ce82a90fca 0x270a154c01b049e 0x1e7402182a914da 0x273400d824f1392) (w 0x6c4df8d690036 0x2f5c0ea8e16849f 0x3d420eacfc9044a 0x391c783884d1c52)) (q (w 0x75444e82a98aa6 0x4345d78fc911c6 0x10c14589c30dfe 0x1c9c37a863d049e) (w 0xabe00d89c9139a 0x19cc2a9829d04c9 0x164c44e89c30cce 0x298c7748189150e))) (q (q (w 0xabc49d8a9b0766 0x26244e48c0b139a 0x270431e824f138a 0x209449d41898036) (w 0x1b7453589c30466 0x10c37a81890e16 0x62600d89c10c7a 0x298c44e82a91275)) (q (w 0x27947e481d511c6 0x1bb460589cd0bba 0x6244ab8ad31392 0x93c02189c10c7a) (w 0x16fc2f841898036 0x8ce3b6897083ab 0x3d52132c01b0312 0x384c1ea8b5f0fe2))))) (q (q (q (q (w 0x170c2da85bf11c6 0x45c4618a7303f2 0x209449d8aff15da 0x25c43938ae505c6) (w 0x18bc12786f50312 0x270c4e6801b04c2 0x9943ce89c91f66 0xa7600d89c10086)) (q (w 0xc241a180cb0d99 0x1d0425082b107e6 0x32e3938a59156e 0x3d741ca80db1eed) (w 0x7b40658fc91f9a 0x1a144f2825911c6 0x24ec12482e3139a 0x2274378862f0bea))) (q (q (w 0x270c6bf86870e32 0x27247d9878d0dfa 0xa744ab82650f3a 0x10c48685251382) (w 0x6c0c48971049e 0x10e2a584ea8037 0x11e1248657008d 0x14b2065c1fb1e3d)) (q (w 0x4aa0c4c425084e 0x149c3a2412b86ba 0x359c47b424f8dc6 0x313408c811c84cb) (w 0x47603388ec8233 0xe3a14ec4470731 0xa8471942a98ef6 0xabe2828b388543)))) (q (q (q (w 0xac624b8051091d 0xd52159ca9d115d 0x154c78f42b78276 0xdd606d8e728613) (w 0x5821c7c5011985 0x2ac21c9c11103c6 0xa74297439985ca 0x9c613882b6853b)) (q (w 0xade4f38549136d 0xeae5008f4f13ed 0xd7c1ffc6510e39 0x109e08487a8884b) (w 0x1e24231c65114c9 0x15242a6889a88df 0x122e26a868288eb 0x1b0c7d1861d0a8d))) (q (q (w 0x133638187570eb2 0x1d5a26dc5bb0a79 0x1c242dd871d068a 0x149e35c8ae489d7) (w 0x1b7c536452d9a56 0x1d4c1fb848a8a8f 0x1c3a245c53d0eae 0x1adc245461d8c6a)) (q (w 0x1c242dd8ae50d66 0x8dc7aa8c7a8917 0x14f2311cc250cea 0x33f438746578a06) (w 0x1a1635b853c8ceb 0x22a2345c21f0bd9 0x322c19e471f84b6 0xbd406b80dd0e3e))))))) (q (q (q (q (q (w 0x1e262e18de88f07 0x181240ec2cb17cd 0x69c0c948258c7a 0x69e0e380c906fe) (w 0x160c419c7291f15 0x26143588f8a90bb 0x1ca44de8e23038e 0x160c2f485ed0036)) (q (w 0x2176371885c90cb 0x21962c185e910ca 0x39ca14bc2970325 0x1ac42a04873821e) (w 0x234e3a5846a9153 0x17a246fc01b1379 0x237a419c5831066 0x1ac42f681a7130a))) (q (q (w 0x20cc39486b70aea 0x69e2c185e910ba 0x17b42ec876d1599 0x17a442e88330f3a) (w 0x26144de48e98b06 0x230c0c98f070192 0x87c11948ed91c6 0xa34474889d11da)) (q (w 0x315c0d387470ce6 0x1b3c3ce8a9b0aea 0x217441986b10d6e 0x12842f685e910ca) (w 0x1b320d3c5830e52 0x21aa119c23d047e 0x21c211fc20103da 0x8fe11f88db03d6)))) (q (q (q (w 0x69a14bc017052d 0xedc3a346738b66 0x20ce2da8ed88d9f 0x1ca4419867313b9) (w 0x219636a8f0690bb 0x2172474ce951421 0xd5c5d3485d8036 0x23ee328871691db)) (q (w 0x178c4de8e090201 0x23b44a88bcd0b1e 0x6c3988d0706ae 0x2cc468d8d9a8203) (w 0xfa413b89cd1d72 0xd3c1a88289076e 0x2c38481391cfe 0x21f2476c3070022))) (q (q (w 0x190632080db0cde 0x3ee422889d9118a 0x21e44e88db70b1e 0x23b449e89bd113e) (w 0x23b663681010036 0x1b8c4de8bbd1399 0x6c476890b8d66 0x244e22a853c91db)) (q (w 0x2732485c01b1215 0x6c496c9bd1332 0x3aec07f89a892a3 0x36dc32049638a06) (w 0x21e44e889d9118a 0x11444b1893d113e 0x242c4a8858f1f72 0x40400d8c6d11da))))) (q (w 0x196453e84a888a3 0x258c2c783b9043e 0x5c488890d1d72 0x2ddc5dc842a8c83) (w 0x3aec42884771a76 0x23b642e85031d72 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51509734987502575441508606129532452868),(2,140204444647656),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,2072663),(14,402911936814960925253492398189586803761170),(18,73753219744092348088909956),(19,124825391359385098349092908),(31,76473782584179417866191048),(32,3813588059175547798050338205386086438236397572),(33,1008916275814670423),(34,1148557008100139191),(35,8783169831047979684604077618421813),(42,113260906021007),(46,1035941177416278183),(50,28413003779754060390014983),(58,828749752879423623),(67,3166850113202627106908418604445470220431294481),(68,9408979015304142626978),(69,66498779238544706290983045),(73,4462669916623847844076646281920645),(75,23295503728167398889204637725401803283889647755289),(81,53199193144132843315757192),(84,1351821),(86,1148541613930717359),(87,1491011),(88,84628054391823321830498329),(94,5679292589441629160224149253193734),(95,124824616366432827151122451),(97,7342691439533838475398),(101,693275741697957409079974633492),(102,1098995421161300116),(103,116010960257179),(108,14942159953224739758086),(111,11400619292548458135574),(113,7932928713543084351635),(118,1148541613997547665),(128,9335065917328345964696),(129,954862087519273109),(131,1612349146651205687),(133,11437512784544503373843),(134,1148557008704381135),(138,250092300939426558594829754393),(140,65969876167093161339265914265216999428),(141,4848048047966142291586688609730582),(142,15089828501747556081673),(149,869295345141801113),(163,963870386419859607),(165,1121500773102297223),(178,463918595274367001),(183,31435871735624143372476441),(185,19275591006350033265347210925572300820),(193,103366958002694579468787734),(195,10404391531424638009371),(196,12618104422856315822147),(197,9408852908468268695711),(198,8301904129062719373460),(199,9224371956933029240979),(200,17047486656),(202,11363757332347545362452),(205,1004404982089474194),(207,1013431976714674377),(208,1607818055877165076),(211,139103322226907),(212,1139534414541717664),(213,9335174015816044224660),(217,334869421947519846727227343362876653625417),(226,10367493556174091345942),(228,569512266614744402236087009415),(229,9335174021313602404500),(233,64987400661665223802036359),(234,1148541613997940896),(244,250093207633638145529978494998),(248,136904701452423),(249,105563317608472),(250,138003609215111),(254,631419243840446821342454792354),(255,999917328668999815),(260,93392766584040380073975828),(278,7261949461331324320545016308752457),(279,1906764406486706179380606205632520),(280,66498779292603295183642772),(281,1126035163149123747),(282,14832672917),(283,1148557009912430780),(287,864777999537676313),(294,11363649248705133256724),(295,1139531666299584700),(297,12081004709),(298,11544076420),(299,12080947332),(306,1098981675520778292),(307,2352974934330993486388430870093844),(308,10847144912193109417990),(312,74357461157846294518292615),(313,100067236438150),(314,126456052433063),(315,126455515504774),(317,762647537982355846428642172981),(321,1139547611432755353),(322,140204444549333),(323,307041168638452088749129244700),(325,531481387656994869),(327,58337533764408135539343493),(330,11363757363134139375652),(331,89620802142363),(332,3991994021428548795083832731528630646239232004),(333,102266259734690),(334,3969998171224661886349172890817037147043971076),(335,1400676115739500597),(336,631425893596659104340713423007),(337,107598678058756990325727277),(340,2150098845719558013830938960642052),(343,9408830389920711565469),(344,1044949476249731207),(345,139647976374296),(347,9150593976835685163095),(349,11363649242107861958661),(350,10920940922624566042631),(354,860289795288826018),(365,217710416314417),(366,10920940921527000735752),(373,1139534415078760648),(375,12886352016),(376,117111411613843),(388,84629271876933286239608852),(391,1387141674136010772),(396,16712130646),(397,99512312578073),(403,846777897163456660),(408,76471679362599595298521236),(410,8376937259345317282531799124598823),(411,1396149973036613654),(415,9187442420738211446838),(421,855785096552431766),(425,1148524020133961878),(428,959367338091815044),(438,1116998273120780341),(441,6641530511650326749316),(442,20106967047813607907163977044795269142),(449,981889732597473426),(451,100067639189659),(454,67132261031769992436841700808414363654),(455,103367511432038939214684179),(457,84628054391811227068342280),(460,1333122666722435089),(461,130305551278227),(464,1139534413736157332),(466,869298643609600157),(468,851279847053607069),(469,1144040756437508149),(470,99135754527523827993681945),(474,9408965512753745215647),(477,15436677225),(478,1139511872942645421),(482,1135012671898681500),(484,1135011022027219100),(485,36558191927280464109599749622318907532),(489,11437445232199360462895),(495,10330573045875461005319),(496,869299742987010207),(499,106115690315806),(504,5152341179578116917347605451817108),(505,1148522920622260386),(506,77078097798411661318832287),(509,31133566489232893890838536),(511,136904634335416),(512,1144019320927789214),(514,1121517267924459668),(517,9002880407713986551985),(528,217895582757038166813528195080),(529,1040449724912705683),(530,1121522764475801783),(531,3062901368278893432488107186528264),(532,1148557009575845949),(533,887298196832829572),(534,896305396087570564),(535,950348591616016516),(536,1121518367436087431),(540,1459208065542299652),(544,112163609419908),(545,1121518367436087446),(550,262474421489161483201370275844),(551,84628054391829918900232212),(552,76472859994754360032903320),(553,12027736550504854511622),(556,7674777890300112208007),(561,1121531562582253768),(564,963883583378350214),(565,1035941177416278150),(566,1035945575462789254),(567,9335174024062851260616),(570,900803494868099159),(571,1139528917520589001),(572,9187519004480523280566),(581,77078208514932941027475639),(586,616567892562502540363203944596),(589,15053020595190753755202),(591,923326993851793540),(593,932334193106534532),(595,986377388634980484),(596,119860593524899),(609,626465670073282511106446106773),(614,9408839394919399743638),(621,9408947486809692717254),(625,812120101421584151194838286344),(626,217897093914312685100265054216),(629,631424987086793362052367179927),(647,981902380739747989),(653,120960574849172),(657,139102986608788),(659,140204444156083),(662,77078208348277212678660246),(663,12617996333166656798742),(666,232759326963731751916120752136),(668,619044377583625481239829823639),(671,122060220711062),(674,1148536115969646727),(675,136904701550793),(682,9187469458837173674137),(688,77078356169914583492591688),(689,126035128804232467466305562),(695,26599578134325972615708679),(696,999917329071923353),(702,262472305979671133941301526556),(739,17047224417),(745,1139548158973976733),(749,1144051206965428248),(750,1148557007093506231),(763,16913375436),(766,30528623864989474325995528),(768,136903627546777),(772,9076838540037728886919),(773,1013431426018943123),(775,13208364209916567142455),(776,959377233898021011),(781,9187550532977523703905),(782,13872496543863466156120),(783,959367336615452819),(784,7932969247039242313876),(785,77078356174431381488050338),(789,126454776930409),(796,1148557009173881015),(800,626465669999405451822467579990),(811,1108007568553976006),(812,139101979844796),(813,49183545467200384353816668648668971012),(814,9335065917328211706009),(815,13422633032),(816,1139531666433941652),(817,815204862559199255),(818,1022575349041176426090307444755),(823,126039851738175487900819476),(825,139103322202327),(826,2454463750953809558968432324673544),(831,292184982837694851586690695190),(833,131407076245678),(834,1108020213407473862),(835,136905573720245),(837,1013431976714576029),(838,15385052987363906953236),(842,1941645),(843,2454463749140420897131271312162838),(846,93701159967618915289718806),(848,3800466176181677580313),(851,631425893301488660818970255510),(855,15906414764),(871,1139540462862344365),(902,623995532539951397781544075412),(904,12101460473106039078937),(909,1121530463137636536),(910,16712007864),(911,262463237744594294381683556356),(913,631405037375556232685008658455),(914,1022576255735541137062188507191),(921,136905574113464),(922,67103500542410881387151495),(923,10957897434779428896790),(931,139104060407996),(933,1108007568553951367),(935,631423777976479283988485628082),(940,140203706269886),(941,7896021713497137275014),(942,631423777755100336306609701014),(945,99516071190662),(953,35667112162804547312828438),(954,1751958533056086060),(955,1787965337157812228),(956,136903493329049),(957,1823994134176776196),(958,1842008532686258180),(959,959366236768223379),(960,17047224441),(961,540419908648873741938555603450339256377365),(962,3514653),(963,3547445),(964,77077322904561673210945693),(965,9408875411621321023648),(966,139104932520089),(967,140204713124024),(971,3514649),(972,3547417),(973,3318043),(974,16980549752),(975,3383583),(976,3514655),(977,981897982156210273),(979,3252519),(980,2109588500407897883215809248149512),(981,2150158273491089243907087965470759),(984,76473782561661419729338569),(985,3481897),(987,3547433),(988,14942340130748496445506),(989,1783483730447679532),(990,990910129817165977),(991,1819512527466643500),(992,1842030525603495980),(994,2531609),(995,160950945671151468505186172948),(998,115154169283443240294711316),(999,2548009),(1003,3547447),(1004,14905446623357811671084),(1005,1693419987123503159),(1006,864796144030818462),(1008,1139544860909068492),(1010,136905573802167),(1011,8302025739449482584249),(1013,3547457),(1014,77078245480483081605071047),(1015,1747438441694011396),(1016,11474726029915203174432),(1017,9261364524271848161428),(1022,3481929),(1023,3514697),(1025,80273342496868),(1026,14610298737421724516418),(1027,900800198816596040),(1028,116558031536260),(1029,3383639),(1031,76472712510885858941009944),(1032,3514711),(1034,864771401797632064),(1035,941364485729869968),(1037,1134987379439861884),(1038,869295894897680544),(1039,105565330874422),(1040,139647775719556),(1042,13134604257418382180388),(1043,3416421),(1044,2535603290470878943056945564057636),(1045,3481957),(1048,76473782561664168978030777),(1049,9408965501208470495415),(1050,3481959),(1053,963850593599782998),(1054,3481969),(1055,828750302635278469),(1057,631419243803530814097991131260),(1058,819735405523927094),(1059,1035908187637710950),(1060,684627416702812184),(1063,120960573808661),(1064,9335065928324603191481),(1067,1008886589873487968),(1068,810728206269186100),(1069,9408979025199076122786),(1070,1139534415481282743),(1073,3726535069854014521382),(1074,36573843357952170841579545),(1075,26296534901074885435695121),(1081,20106967047813607907172984244184227860),(1086,1873554622006894609),(1088,89467890033738357926273060),(1094,9408960992110882447510),(1099,139102516814029),(1100,1143979183450808373),(1108,1103503968926580886),(1113,9187491976835109216406),(1118,609136020754357694537387278470),(1119,631425893596514969358139891865),(1129,609136020754357694537387278535),(1130,5172640921853771041548215094853788),(1134,1108007568822427783),(1135,16980295892),(1140,9372085523859530776696),(1141,1906764406486521671394827677384724),(1142,626465669888815066521059909794),(1146,1148555360644874430),(1148,968391031162069127),(1149,9187586568371545112760),(1150,990909030104211589),(1152,26296534901074886576562205),(1154,13134568226422339960885),(1155,9187523500931043066009),(1159,9408879915221015519407),(1161,9076798001593970188489),(1163,1148557009576632508),(1165,103366404595866019574505497),(1167,1139546508028739765),(1169,8458527442285725221245237135319076),(1170,1148557009912381640),(1172,9408979014756333183182),(1174,9335065927774377533526),(1179,76472860084835697019748486),(1187,14647012045845893816326),(1193,1134992872366907445),(1201,626465669888815059372287918226),(1214,51181282040085872058264776794507223088),(1218,1108007568822427798),(1221,9002839869819446263945),(1223,1117012568181407864),(1225,89767022237457257977364516),(1226,9335061429123894853728),(1227,9150409303414520447096),(1230,609136927448722407158200049826),(1232,1116972980930379896),(1234,66498779297104697197215892),(1235,7416419880578728534151),(1236,1139534415078768788),(1242,1603350193733673013),(1251,7859182271293958594710),(1266,1148557008301383839),(1277,84628054328759732505067537),(1286,6004321182859828938084939829657605),(1290,1148524020670759074),(1291,11363739315200122454036),(1292,1148536116574019782),(1293,1148541614802854045),(1294,12138380987250208456726),(1295,255044061096568090692025499656),(1296,3383607),(1297,217896187293743957622208512008),(1298,1148541615004549255),(1299,140203706269907),(1300,9408965512754081022158),(1301,9187325324955051303060),(1303,2393557092557860895820887300947976),(1304,2393557092255444932944096265420817),(1305,12617996333166656643094),(1306,11437512784544503603222),(1307,11437373172956055117855),(1308,1148557009912430812),(1309,1148557009039884501),(1310,1148539965200285846),(1311,1148536116573626521),(1312,140201759989950),(1313,1013428127551529110),(1314,959382182841196677),(1315,1022571721747150195846537592854),(1316,93091568025196665124397081),(1317,900803496478711895),(1318,8707854093673298853940),(1320,134702322122872),(1321,9297884160865784561694),(1322,7121271962204766388360),(1323,108203214782563847118823494),(1324,1148557009576755388),(1325,84628054130599149541924872),(1326,9150310206077084893214),(1327,1148557007966085268),(1328,11400380605617169367072),(1329,1148557007965921461),(1330,136905708339413),(1331,1148541614803132575),(1332,1148557007965823149),(1334,136905574113481),(1335,9003019980264335736904),(1336,1400679964164792375),(1337,631425893781112969950113751062),(1339,9335065928325274370248),(1340,9298172442926566572048),(1341,1112492474403037332),(1342,123709823770784),(1343,1040449725517078678),(1344,139104933036216),(1345,35062649253004379685158920),(1346,9003024534998502449353),(1347,1148557009576886460),(1348,990909030104211609),(1349,1013428127148531847),(1350,1148557007966085293),(1351,116561186119852),(1352,990909029768831124),(1353,99135643847059385736527897),(1354,869294244422164616),(1355,136905640345652),(1356,1116976830227611700),(1357,16980549684),(1359,1013430327111630998),(1360,136905573982392),(1361,2150128559605231266784510059003908),(1362,9002970478057333629075),(1363,7933005284632488460420),(1365,1139548159443738805),(1367,3088693),(1369,9408695262688423854230),(1370,9408852893621573304462),(1371,1139548161054572748),(1373,1638505),(1374,86321931657268),(1375,1139527817807241364),(1376,4464634531228141772808),(1377,103367511418528140332621849),(1378,3416373),(1380,1013431976714281113),(1381,959379434061930643),(1382,954851641957023808),(1383,7895931627206777421888),(1384,725165861937872960),(1385,139104932602039),(1386,1013430876330533017),(1387,9297681479090269921347),(1388,3383655),(1390,7932928714642126086279),(1391,107900983300638041969311782),(1392,74355727132375417971966087),(1393,1148519070989205558),(1394,140204444647608),(1395,1148557008301629628),(1396,1148541613997547673),(1397,123709756276891),(1398,1139548159779184797),(1399,1013424278723928224),(1401,139103322153108),(1402,968375087236669593),(1403,131407076245671),(1404,9076811512392852299974),(1405,74357940935342691024781490),(1406,959379434061930644),(1408,2531625),(1409,1148554810553278647),(1411,136905574121703),(1412,1121531562716471480),(1414,1148557009711120606),(1415,109961364504585),(1416,1013430875927609489),(1418,11363716799950899028004),(1419,1121496924677243028),(1420,1396172513494884405),(1422,7932955736241568268438),(1423,232759326963785807757710770198),(1424,10920940921526195453990),(1426,77077212183564285625335970),(1427,1148555905367113890),(1429,7121271971551219277981),(1430,109959552278600),(1431,10330613578821393367057),(1432,1139540463198052540),(1433,1477234008990990361),(1434,8154415732221512163463),(1435,869298644079460514),(1437,11400484171913575432200),(1438,9408965514403348463822),(1439,1333121019401379878),(1440,2924841),(1441,136902151168181),(1442,9002839869819446468756),(1444,136904768413877),(1445,1121500773102297238),(1446,136904768676053),(1447,864776896871931929),(1448,138546787033125),(1449,1040455223410860239),(1450,2433305),(1452,9408708772936409096342),(1453,1148552611127369911),(1456,1148557009711120574),(1457,819741999438700567),(1460,11437512780696078565398),(1461,139104933036264),(1462,959382182505652377),(1463,16913170529),(1464,84628054238689389224984581),(1465,10920927395334150471688),(1466,7674638256168252850185),(1467,65894390187793823386845316),(1470,1107989974287311011),(1471,1148557009039925461),(1472,1603338098971279413),(1473,1134986279256596529),(1474,138555177214076),(1475,1139534415078768836),(1476,1108007568553975958),(1477,1108003719927357575),(1478,1121531562716209305),(1479,138553498271809),(1480,981897982156251301),(1481,287234733948715503537556340772),(1482,1098996520874180756),(1483,299617156656059775173943246868),(1484,77075810226508334890238102),(1485,1333105625097617433),(1486,16712114228),(1489,58337681387915715420618897),(1490,77076142290422957662797969),(1492,8301940165559205372040),(1493,136905708183736),(1494,963857191877664901),(1495,9408965512753745240223),(1496,103915728519312),(1497,8818412966427202158736),(1498,136903627571381),(1499,1108009218089869510),(1500,118210789040275),(1501,631407757753825344061393076372),(1502,9408965501208202059959),(1503,109960826658825),(1504,869298644079460476),(1505,136905640804404),(1506,1121531559494975540),(1507,13208337187768711561271),(1508,9076694401758298259591),(1509,19275996696640531701773550594036367368),(1511,17281749012675380203244990994883747848),(1512,73751264213560904599675013),(1513,58337460022480482499559581),(1514,1013430876196380832),(1515,1139534414541824160),(1516,84931318958998741278539844),(1519,9335043396579886342292),(1520,1013428127618302111),(1521,1013430327111319709),(1522,631424986496493030499767738546),(1526,8523251547150365376687),(1527,58337607600940520094040209),(1528,9408708773487305965734),(1529,68009752068147399820951688),(1530,1148552610657870031),(1531,126457259958377),(1534,2031721),(1535,99139185693987379016704008),(1536,968391031027835033),(1537,9335178535359395627168),(1538,1148541614467629206),(1539,869283249036984348),(1540,17046831153),(1541,14228070517),(1542,9298023808193663434908),(1543,1148555360443285615),(1544,9076874545743393079471),(1546,9076626847213997645974),(1547,869283245211238428),(1548,1148541614467727510),(1549,1139528917520195737),(1550,105562780467249),(1551,7121271975400382398614),(1552,66497856797758229383905413),(1553,83572547788824),(1554,77078355904215403845820578),(1555,16711606453),(1556,138548129792049),(1558,14228258865),(1559,1117002664724062233),(1560,109960827043889),(1562,7121271975400583774371),(1563,257522057164172478927826354196),(1564,77077323003645814291841183),(1565,1139516821281816738),(1567,1148557008100057247),(1568,77078097667812770421407888),(1569,9002970490149545255045),(1571,1135017065582633065),(1572,9297978755151536250903),(1573,17047715961),(1574,65969876167093161339265914265216925700),(1575,17046642793),(1576,116561655308393),(1577,139654889152577),(1578,138546787590249),(1580,16912425077),(1581,7859263343234412232836),(1583,76473782561670766047961298),(1584,1148557007966085330),(1585,1148557008301629650),(1586,1022563257273840241868556894227),(1587,287228385538451353318900097044),(1590,76472859994754360032903313),(1592,7047444454062500708488),(1593,9002857885867424759941),(1594,8117414159882596360340),(1595,66497856883338167377436820),(1598,15906611365),(1599,11437512783995016241190),(1600,136903627808952),(1603,73752334255333666058444948),(1604,869296994543485073),(1605,14647012062339038109700),(1606,13134644787616139747396),(1607,1130538760830238870),(1609,1148555360442638431),(1610,981897982156210240),(1612,10367565624764386639920),(1614,7121262956098378498064),(1616,1148557007630352543),(1617,1148557008100319422),(1618,84628054391834318557356052),(1619,9002880406064719110308),(1620,15906611372),(1621,7859141737249454194841),(1623,11879620740),(1624,1148557007630377119),(1626,1013431976714690761),(1627,108203214755541699464314935),(1629,9003002017000365400221),(1630,631425893596514972658419826861),(1632,1148536116574019785),(1634,1144032513120985220),(1636,114912388489348),(1637,7859209291242790887558),(1639,11437512798288398925831),(1640,139652608147660),(1641,9408708775685859303581),(1643,66498779337645340180627590),(1644,1396163716931960851),(1645,10330573038178879610902),(1646,9371914363979785453700),(1647,93696104730988573316341785),(1648,9187347846801680384148),(1649,6789217058628868120709),(1650,136356019495032),(1651,138555109081185),(1652,7859141737249454104708),(1653,2804229396311583113222),(1654,9002880406064719110292),(1655,8301904129062719357064),(1656,990910129817165981),(1657,9298127387684947132540),(1658,139650191532151),(1659,1004420927289032734),(1660,869298644079050780),(1663,2454463750953809558968432324689928),(1664,1135029716073283614),(1665,107598678076773038438522948),(1666,11363649248705133125652),(1670,16443154556),(1671,117659958976631),(1672,9003002018100078477460),(1673,99135754527527676485877785),(1674,9408663734191356371094),(1676,10920940921525859721221),(1677,1040449725718405270),(1678,76170185763930494244798588),(1680,1265568673117290504),(1681,257518126310440193428935573512),(1682,257518126310440197277427597320),(1683,7859249834636969386117),(1685,9408708772937214402710),(1686,138551350992993),(1687,93696104699460626340372505),(1688,16913170497),(1690,1117002665260949529),(1691,981902380337037398),(1693,968389382095954055),(1694,136353804632183),(1695,3800484181233130405896),(1696,33249297426095924538900488),(1697,2109588500407897874208609993408520),(1698,63145550647122476612680803369643114532),(1700,1148548761762930847),(1701,15385071003414905135124),(1702,10920940922625841201160),(1703,9002970490153035006084),(1704,122060220211335),(1705,13171371602989692387336),(1706,1040455223679312073),(1707,981897982156275909),(1708,73752518736290700198477972),(1710,15827450544176243048456),(1711,11474018942780788867080),(1712,10957762314144546209800),(1713,257518126310449204476682354696),(1716,14228652129),(1717,9261364504478491115668),(1718,64080743203954847623815303),(1719,1121531563521614005),(1720,136903627645109),(1721,9076838533990616055943),(1722,84629271876933285769805832),(1723,968391031363379333),(1724,1013429776952729733),(1725,74357498236005667501949062),(1726,3800484181233130151944),(1727,1884387),(1728,9002970490152766840979),(1729,16913006689),(1730,131407076245695),(1731,84628054391829918900232200),(1732,7674750867053080666247),(1733,8523395679379461947524),(1734,64080743203954847623741572),(1735,66498484090639526938181777),(1736,117660629868630),(1737,1108007568553951303),(1738,138552827191382),(1739,7895918079571503816727),(1741,130305551278212),(1742,262463237744553761983627837444),(1743,16913170624),(1744,140202431144134),(1745,11437274089914821238809),(1746,1076486768202145926),(1747,1076488417469587590),(1748,4949465080691734459407733284421783),(1749,1013431975842226336),(1750,1013423729102028959),(1751,11363739317949035880468),(1752,1121513419298078868),(1753,7416419879479216906373),(1754,9408979019151762096290),(1755,117653515968549),(1756,1148548761964232863),(1757,4300366067607097532787966952521872),(1758,9002970490151156097172),(1759,7933059319581075726472),(1760,631424986976117399559463297158),(1761,138555109081153),(1762,1148557009912447198),(1763,980480550969046753614878007362),(1764,131407277514926),(1765,1035950523265114246),(1766,609136020496080754009288392838),(1767,828750302635262087),(1768,16712130662),(1769,17047486529),(1770,9002839869819446263940),(1771,7859159753297432559764),(1772,1121530463204991160),(1773,1108003720128938134),(1774,1008926177124515936),(1775,9113650949646416519321),(1776,1148557007496159389),(1777,138555109671032),(1781,1148557009912316094),(1783,9150485859658302169097),(1784,53198824209243672341971077),(1785,9408978994412616089624),(1786,13134604257418516668452),(1787,11474419814281224454232),(1789,3088695),(1790,1098999269653364869),(1791,1121517267790217349),(1792,73751743860435318383739014),(1793,84628054238688839737745430),(1794,968373436022988947),(1795,1013431975841890449),(1796,122060220588179),(1797,1098999269652856979),(1798,8302034753245269926037),(1799,1387164214124494868),(1800,9408839372927153725590),(1801,119860996194508),(1802,999917328669024391),(1803,1013431976714576025),(1804,1148536116774953113),(1805,13872496543861586862133),(1806,990909029500035205),(1807,13872496536165005320245),(1808,8302025738900263403679),(1810,13171497719174300844068),(1813,9187437916045448609949),(1814,1148548761964372158),(1815,1396180210076278806),(1816,981897982155882520),(1818,8301967182756507279510),(1819,1040449725517054102),(1820,864792845495762997),(1821,1139540462392582301),(1822,9408852908469007302810),(1824,711654505246302225),(1825,1013429776953188487),(1826,2924853),(1827,13872496543862660726837),(1828,2454458795566506023752210066104342),(1829,1148544913002610895),(1830,1121530462063829145),(1831,1108003719927685270),(1832,1117009261793714201),(1834,1148553159809392795),(1835,76473782561661418252648610),(1836,136904768495769),(1837,139653412757623),(1839,67103020661321796974485639),(1840,954848886466486293),(1841,8302034753246813757597),(1842,9408852905718818726041),(1843,1013430876397641881),(1844,16040902799),(1846,7416460411875863240837),(1847,864795044384989340),(1848,16913006713),(1849,2454463750953809558968432324689940),(1850,9298028307393566179382),(1851,990909029500002437),(1852,64986552030352146263359623),(1853,8117526773515532419205),(1854,11437373172956055117849),(1857,9076870067985174806567),(1858,10920940921526195453960),(1860,9076766473646994022553),(1861,1148557008301646014),(1862,981897982156275784),(1863,9002961468658854166676),(1864,1112492474403037317),(1865,828750302635253896),(1866,1139547610023633080),(1868,11437445230550092865561),(1869,84628054139606348930883592),(1870,75264118773201901591314632),(1871,9297875169613139968124),(1872,1148555360645005502),(1873,10920940922625841299464),(1874,74357424264358697190703278),(1876,1391669462683648008),(1877,31435797822529465640943624),(1878,1148555359906750654),(1879,124825059259460919339827225),(1880,10920940892388130496529),(1881,103367511432038939214929939),(1882,58337386136381010359820311),(1883,8302034749398522790045),(1884,1139534415213011140),(1885,1139534415213011077),(1886,262474420603564631530274086916),(1887,1148555359033942175),(1888,7932955736791659626649),(1889,1112492474403037348),(1890,10920940906132697022489),(1892,35667370426254067268714534),(1893,7121289988698641997972),(1894,140204713124072),(1896,1387164214594281522),(1899,1121502422502916148),(1900,1148555358832697527),(1901,9408708772937214509209),(1903,631417429234187251788138356884),(1904,245448422574926069058715598029328151317532899547348996),(1905,981897982156111924),(1906,1148524018791555126),(1907,869299194036486193),(1908,1139534413736353945),(1909,981897982156128310),(1910,1135026966690889852),(1911,9298172442926567202940),(1912,1144038015041675465),(1913,1148553160883462366),(1914,9408708777335999340706),(1915,139654621298785),(1916,1098979476296196244),(1917,140202632265839),(1918,103366404595866019775832071),(1919,13134644787616005259300),(1920,9408978994412750373017),(1924,1013398437112578076),(1926,631405037375569779219562496023),(1927,9408965512753544028359),(1928,77078245480481431196590214),(1930,9335178522162302927010),(1932,631425893818105601616806076578),(1933,9408956494007470645368),(1934,9150598490336890331256),(1938,1148557009912037548),(1940,1860050971695439894),(1942,9408956494009484279928),(1943,8265145769249046364316),(1945,609126650177158998776142250116),(1946,9297983259302731743356),(1947,9150233644879191466009),(1948,11363716799950764785709),(1951,11806776430441095626784),(1952,126456051982423),(1953,1612420065151197239),(1956,77078356151935922735431837),(1957,8117288054694178029629),(1958,9335178518313542369437),(1959,486445391383289909),(1962,1148557009912176828),(1963,9408979022452780179613),(1965,9408979023553566990526),(1966,1148557009710866622),(1968,32038969451241120420904964),(1969,6003855717405057653116527903309830),(1970,76472860116356498109735060),(1972,11400484168065083408392),(1973,136347495768137),(1974,123153423343712),(1975,131407076245681),(1977,619044377583625474091393687735),(1982,136905573720217),(1984,9408979023552962871470),(1985,1013430876330598559),(1986,257518126937683541178104053777),(1989,1139548161054572753),(1990,1013430876397346969),(1991,7084410015749225414812),(1993,1148544913472381135),(1994,139104932782264),(1995,10921017483819506597896),(1996,139104932913353),(1997,1013423729102020761),(1998,9335178535358992916684),(1999,15681592505930850164789),(2000,272378244514438206082985017366),(2001,1130507972356915350),(2003,1333122117772034084),(2004,84628054292730935486103572),(2005,11363716796102272516101),(2006,1148541613930782880),(2007,98963093528628),(2010,116561654521865),(2011,139102516387987),(2013,77078356151939224357576866),(2015,990909029164556421),(2016,9076653868810755031091),(2017,74357461319989076585472166),(2019,3813588059175507233231130902045238543733800964),(2020,1139534415615656142),(2021,9335169515514951745656),(2022,139103322218524),(2023,9003078582042522960077),(2025,9187586561223578689720),(2027,8302016734450324979857),(2028,604181238135084174876765388948),(2030,1008928926440464542),(2033,103367511432040588549742614),(2034,8265100695865148883040),(2035,62870046294216368882516103),(2040,1337602078234935316),(2041,1387164214594297909),(2042,1121498022309003316),(2046,1098999270056042692),(2047,17047683169),(2048,77078356160950822329893031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743184 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8c2c787271061 0xa02418c8ed13ba 0x9240398b730572 0x1144418892c8573) (w 0x217400d81010c82 0x11462dc8cb48203 0x19d2309c6131afd 0x244a320c64500de)) (q (w 0x78c47046458b72 0x1e640af80731182 0x20c63878e7310aa 0x3a6a476c5b91b55) (w 0x2bd4488490b80da 0x163c78089cc9227 0x3a22496c101044a 0x2e1c70949518e12))) (q (q (w 0x64007842b085e 0x2f5c4968a7d0952 0xd74112885d134e 0x4cc2eb492d8202) (w 0x6a461d812b183e 0x17b453e85f309f6 0x24b41128f0110ba 0x4ae080835d18da)) (q (w 0xd74095801b1225 0x163c4e6412b8202 0x4041128f010256 0x414041817c8203) (w 0x4ae3808b0c820b 0x16e42f884cf139a 0x4c40938105001e 0x165c2c982251b76)))) (q (q (q (w 0x5423541058b06 0x133c34145d78996 0x2176651812b07da 0xbd461687371f2d) (w 0x255c72d807104c2 0x26ac43b893b1386 0x14fc084885d1392 0x89408085f10bae)) (q (w 0x4141b485830b26 0x4142dc8fc8820b 0x1cde6fb8336820b 0x4147e4810d1399) (w 0x192475589c0820b 0x6a4038838b185a 0x384c43b893b12ae 0x16cc53e81011356))) (q (q (w 0x39320d4c2250bda 0x4140d4485d8dba 0x163c7e485b91c0e 0x10ac75c4105844a) (w 0x384c00a80190952 0x13ea489c4f71af2 0x16cc48981a9112e 0x41473385ed14fa)) (q (w 0x16e47034105844a 0x41677481048353 0x136a342c6b10d09 0x2ddc66884db8e02) (w 0x3c00c8015085e 0x4145eb88ed0952 0x3632082c2250ce6 0x1aec647492d9aa2))))) (q (q (q (q (w 0x261e004814292db 0x10aa157c589055d 0x2e24c4c1410272 0x3fd44a44999844e) (w 0xa3414982ec9337 0xbb61ce8f388527 0x17b457585910705 0x1ae436580cc934f)) (q (w 0x1afc365853c93af 0x10b4217853c93e3 0x282657289cc940b 0x367a516c76712e1) (w 0x27341b0878f0a5a 0xd1c30b87548a5b 0x1ae45f243478d8a 0x1d9c4b887190d66))) (q (q (w 0x1bf44e6878f1396 0x293e1b0871d06c2 0xa6c593837d17c9 0x243c20e8419054e) (w 0x1dc44df437d87d2 0x2d6c608827694d7 0xd8437e89cd1606 0xd244b8812f149e)) (q (w 0x3b6c4e643498a5a 0xd244b88f7d0d72 0x1d9400d89ca8693 0xd243c68d308a5b) (w 0x36d408d8dea8693 0x230c7a4828907ee 0x1d9c4e586dd012e 0x18b42fa8551121a)))) (q (q (q (w 0x25e1a4889d0892 0x25c47189e51b3d 0x19445a440978806 0x270423880971276) (w 0xa2413b40978c0e 0x6cc02c85a7164a 0x1bf44868bf1069e 0x181c1a4889d0aa2)) (q (w 0x1d520d9c3e906be 0x6cc36288f50236 0x1bf404b897107d2 0x17d41a4889d0aa2) (w 0x25e22489c10c5a 0x96449d807307f5 0xfe41da8fa31696 0x25c084811111c6))) (q (q (w 0x27041a4889d0dfa 0x8541be8716812f 0x1acc3b3897106be 0x1bf448683f9076a) (w 0x1d9c3f289708237 0xe9420c41b38d66 0x25c41af821f04ef 0x19f408a88c30ece)) (q (w 0x6cc3ab87550b4e 0x238c44e86fd121a 0xd2400d89cb0236 0x4541f48a2c822b) (w 0x22742a8801b1396 0x3040a241158692 0x1d6459385c3168a 0xd3413686171d5a)))))) (q (q (q (q (q (w 0xbfc37e8b4b0296 0x46e5a4835b0dc2 0x188c08d83e91b3d 0x243408a893b06b6) (w 0x25c4e183490a4a 0x14b44df40979382 0x46e1af8970822b 0x2f4a04bc0970229)) (q (w 0x87c1d884190816 0x25e04b89cc822b 0x24f20a2c2f504cd 0x3a54486414b8036) (w 0x8cc281890c8367 0x1d9c49587270dba 0x3400986fb102a 0x3e02133c92f002e))) (q (q (w 0x6c495426d8dee 0x249c13389110ece 0x4c0068017102a 0x140c371823284cf) (w 0xd3e06684408467 0x4aa119c7270465 0x1db440a412b8b76 0xfee009800d002e)) (q (w 0x4cc2b88dcb0a85 0x24ba205c5030e12 0x8cc49745718e02 0x1c0411945718ae2) (w 0x135c26e875c8467 0x99a0efc1df0e02 0x181c315426787f6 0x209c023885487f7)))) (q (q (q (w 0x1c3c4258ad9109a 0x11e48c86f307f6 0x1b7c1fdcae5125d 0x223c133836909af) (w 0x2462023c047124e 0x11e48680470db6 0x5c1b484d71011 0x202226bc013001a)) (q (w 0x5c00d883b0ae2 0x11aa2b8c013001a 0x202432b86238996 0x4c006801708e2) (w 0x12a42b487528c57 0x18ac48488ed0d06 0x16ec2f685f10966 0x99c4478291044a))) (q (q (w 0x1d8448a42918e02 0x3400b88210522 0x15c449586070026 0x163427684a88523) (w 0x18ae2f685f10b02 0x12a43aec58d17a9 0x24bc31585bf0b6a 0x202448a8909044a)) (q (w 0xa44488854b0a9e 0x223c009800d002e 0x249a023c04704ce 0x99c447804709ae) (w 0x11c772892e808f 0x992023c267111e 0x99647b83b30dca 0x23dc1b18cab1219))))) (q (q (q (q (w 0x223c11c823d008e 0x16ec2f8404784ce 0x135e1ae8af48523 0x24422a5c7651255) (w 0x152c49782330036 0x193438e4233921a 0x23dc1b182648a97 0x1f0c7cf87c884cb)) (q (w 0x1be4532890c8c57 0xa2e379828a8dcb 0x21143728815908e 0x341b2885906be) (w 0x2052372c0170026 0x216442286e50c9a 0x4c006836506be 0x30d442246e5802e))) (q (q (w 0x19a411d823d1e9e 0x193442381b31256 0x8cc48a86e50e3a 0x6ce009800d002e) (w 0x6cc47b86e107f5 0x181c1ff41b38dca 0x1be45d5890c8477 0x200c0d9823b123a)) (q (w 0x8ee009800d002e 0xe4406e80d71b39 0x2c5470782ed04be 0x1edc3c382b916e6) (w 0x1b6c12489211206 0x146a1fdc2f500e6 0x1b9645a83ff8b22 0x2c54707839f01a6)))) (q (q (q (w 0x205617a86db0492 0x1b9606980db0dc9 0x20ec423c5bb1711 0x24bc0af8ca50212) (w 0x20240398233122a 0x22d60098017001a 0x14646d8859101fd 0x154441d85031207)) (q (w 0x1f2c3cb86e5116a 0x20bc4828433102a 0x2144495866907f6 0x18ec11989150e26) (w 0x21241af88451012 0x8ec1b2885906d2 0x3440181b3100e 0x20245328013002e))) (q (q (w 0x6ce0098017001a 0x6ce0d986f7125d 0x188c119c21517c1 0x8ee2a0853d0286) (w 0x93a1fdc4b30bd9 0x17cc0d78b311b36 0x163c57982eb01fe 0x6ce0d982668c47)) (q (w 0x16cc372c5810bd9 0x26843af892a9007 0x4c00b800d0366 0xd8c65541b38ae2) (w 0x33c211ec239047a 0xfa43ac45718b22 0x1c04235823b09aa 0x1bec29e423b8b76))))))) (q (q (q (q (q (q (w 0x16ec32b8808900f 0x205638081b3085a 0x100c40a87a31bb9 0x6cc253849f0946) (w 0x20562e781428f47 0x251a3d1c7a31041 0xbe417b82db00c6 0x9247078b2104fa)) (q (w 0xbfc59b8ce09093 0x24263738518916b 0xd7c50288150a85 0x1c04217842d1902) (w 0x3254410814f1012 0x127c25384a30f46 0x16ec40348158366 0x24865d588089233))) (q (q (w 0x325440a8e3106d2 0x127c25384a30f46 0x1e8e41087010366 0x20842dd876b1bb9) (w 0x6cc253849f0946 0x1c0429e87a31342 0x6cc217842d1042 0x205637b89208f47)) (q (w 0x206c410875f131e 0x128c3d18d370036 0x24860d984a7093e 0xd9440486df1205) (w 0x3254217842b1242 0x37743af898f0ece 0x34dc00d881b0eca 0x129c24f84a30f46)))) (q (q (q (w 0xda440a48098366 0x263c4048767192a 0x6c40d88210ebe 0x127c25187a31a6e) (w 0x397a253c1b3094e 0x1d2a3d1c5c1041e 0x16cc3a548098b72 0x240e00d8a0e902b)) (q (w 0x1c92490c01b1bc5 0x1df438f849b09fe 0x2fc2392c25f0dea 0xbfc1ab835300b2) (w 0x279607a8dd6928f 0x64527c00f094d 0x16d453ac4f31c86 0x2a762f68a7d0be6))) (q (q (w 0x2db2554c0771fcd 0x27321a7c6df069e 0x3f4a556c94d0ef2 0x1d945094ab18df2) (w 0x2eaa563c01b1573 0x1af46de4adb8df2 0xc7c15586df0e32 0x2eb46ea431f864a)) (q (w 0xc7e18f8a10864b 0x2bae00d87691425 0xc6a578cd610501 0x253455688af158e) (w 0x3a446574af59422 0x2bfe1b28bab083e 0x23442c880fb18e9 0x78457f898303f2))))) (q (q (q (q (w 0x17d41728b92960b 0x27dc44386d70cd2 0x189c57f8261044e 0x1c744b48a131ba2) (w 0xd945a18e951756 0x17d45c94aff8482 0xb8c36b86691617 0x37444b4826113ee)) (q (w 0x284c3138bab184e 0x9845854b139d2a 0x1cc2a88af09617 0x2c4e5898982962b) (w 0x2c5258dcc870a3d 0x140c4ee811705c6 0x1b7c12084711636 0x19a45854b158c4e))) (q (q (w 0x2bcc1718a130dae 0x26ec4fb8a6d1402 0xd6c1918969162a 0x1b7c12086271626) (w 0x2c1657f8983160a 0x72c589c7671425 0x1c741918a650d7a 0x22bc5828aff1306)) (q (w 0xc640b28dd08397 0x2bd40e589ea8647 0x28444a68aad063e 0x82418b41cb939a) (w 0x164446880db073e 0x1b6412b80390a36 0x27742a88af31426 0x1b7c1208b1b0a06)))) (q (q (q (w 0x82617a84710616 0x82418bc03504ad 0xc2c18b42098616 0x2ab601c8256863f) (w 0x164446881f909c9 0x27742a88aad0a36 0x1f9458d89830a06 0x1cc1048969063e)) (q (w 0xc2c36f824108e2 0xc5c556851a8413 0xc7c2c78b12863f 0x8546d644e58616) (w 0x1bcc1308d2f11e6 0x28844b48a0105ea 0xc3c3e187e514da 0x36c272839f1306))) (q (q (w 0x163c66888d11426 0xc7c2c685810b22 0x1b7c12082091376 0x2262104c8af0616) (w 0x25a418fca010de6 0x260c36f87e514da 0x22661048dd289cb 0x45c556c26116d1)) (q (w 0x139644c84e495eb 0x277428183171635 0xc2c36f84e5158e 0x826508820913d6) (w 0x3efa0b9c2f502e5 0x6c58943178072 0xe9244cc98309cb 0xc2c12b4aff85ce)))))) (q (q (q (q (q (w 0x147c35e8baa960b 0xda458280f30072 0xb8c7d34b158dbe 0x140c57589dc9643) (w 0x2c1407980390a3e 0x2bae58a89830dbe 0x27ac2c783171609 0x3df44b44aeb95d6)) (q (w 0x2bac5894b238dbe 0x28441048b151306 0x32e2a680ca8413 0x2082575c5031b61) (w 0x72a58ac137027a 0x50a0e5c9cd0412 0x2c540608709009a 0x3bc452186450922))) (q (q (w 0x2a142c08b7719a2 0x396a104c503125e 0x290a374c6e91ae6 0x8242c08cd1198a) (w 0x107a104c503150a 0x16342eb441f85b2 0x2ca62f685f10b02 0x2cc626a84d90a7d)) (q (w 0x337259cc0731a99 0x35845b94b438272 0x1c2c7ff4b4780e6 0x2d5e3b08a129697) (w 0x3a5aec51f0dc6 0x2d725afc59b0b12 0x118457c4b5d8a06 0x16040074af98e0a)))) (q (q (q (w 0x20c25b2c3170b1a 0x33c44dd80d30ab6 0x140c2c68a85019a 0x2422418c6e70212) (w 0x35542c08b678882 0x22bc67a883119a2 0x331458a8b4304ae 0x2d2c4f58af916ca)) (q (w 0x313c4fb86d30a06 0x64c39a88209697 0x160428e8cf10182 0x1b9c58a85030b66) (w 0x1b405a88868e6b 0x2a0c7788d5100a6 0x30421984411042 0x27dc281851d1212))) (q (q (w 0x2d0c4b48cc5115e 0x14e66885b90dce 0x8245b6c55b1375 0x82606985171ce6) (w 0x1b444382270175 0x29ec541837100c2 0x147c3228ef10866 0x23440f182091a9e)) (q (w 0x1cd466880530b22 0xa3415282ab1062 0x22bc47989690dce 0x2c545a1825704aa) (w 0x140c3858241198a 0x313c05489f70da6 0x2d2c72d8a010212 0x14c75d8c4a80a7))))) (q (q (q (q (w 0x14c5ae89ea80a7 0x22ba104c0350072 0x82466282570636 0x14e292805313d6) (w 0x1840bc83631ded 0x25a453f8a011506 0x30041ac8d4f0866 0x1b9c18d82b3115e)) (q (w 0x1c2c12082570616 0x27dc36985030a4a 0x8264e681cb00a6 0x82401a803916b9) (w 0x22a2104c9cd0396 0xd45b2851f0b72 0x16e40ff40358a06 0x16040748cd11042))) (q (q (w 0x1b9c484851f0b1a 0xd6281803504ae 0x26ec4b480731505 0x150422e8a010e12) (w 0x7fe497853f1b16 0x26ec039855b0ce9 0x23cc5c881e3150a 0x7fc2dc85bd0b66)) (q (w 0x3a446888210dd2 0x90406982b301f6 0x313c4fb86d30a06 0x95c373830b0866) (w 0x8244f580350072 0x7fe4e681cb00a6 0x353c2c08a431721 0x1b9c0ff851d019a)))) (q (q (q (w 0x27ac01a803904ae 0x140c0e580530412 0x156c7234035939a 0x7fe2fa8c3680a7) (w 0x312a104c6e71b01 0x72c01a89dd0036 0x36c1cf830e806b 0x95e3b089ea8397)) (q (w 0x1c7a104c5070411 0x95c50942a58722 0xaae1ae8e7884af 0x2d20ffc24903fd) (w 0xa9c00880ab010a 0xf0c4b18e6f0452 0x1d1c577872b035e 0x26a42c786e30e82))) (q (q (w 0x12c424e8ebb1b36 0x150c75c8a77097a 0xdac38485410b7a 0x26121acc50310a2) (w 0x155c66d43718b66 0x2e041308ade8787 0x3b4225ec62f0bea 0xffa33ac2f50c56)) (q (w 0x3a428e43ff81de 0x15d2369c6e70a0e 0x3a5450946e98d76 0x1cae5048ae513d6) (w 0x5f428e802d18b5 0x8642c883ff1b9e 0x1cae2ec872a8e6b 0x2b9435987ed0d09)))))))) (q (q (q (q (q (q (q (w 0x20c62dd86fd0916 0x1d4c1a286151809 0x1d62454c5bb0eae 0x306448c8da7068a) (w 0x29b445486c303ea 0x20c438985bb0dfa 0x22a63b3894a8e27 0x20c41af89330e4e)) (q (w 0xd14598868292c7 0x258c3ab875307ee 0x16ec37e88310e26 0x1adc2758c1887ef) (w 0xfdc4b1c0050d66 0xbc0d680fe87ef 0x146428d850702e2 0x12942d1402f898a))) (q (q (w 0x115400741ad893a 0x18f44a044c596ee 0x2a0e2598ee294ff 0x266e385899b1755) (w 0x2b7e36f8ae51299 0x2bbe27b84f11dc5 0x24e25085950125 0x290a075c0eb02e9)) (q (w 0x24ea58ac8ed02d6 0x1d9c526499b9336 0x297c49d4a4d896a 0x17cc0b887671296) (w 0x2f144a6870b149a 0x266a526c94d0dee 0x266e4a68a4d0dee 0x24ea526cbb30ea9)))) (q (q (q (w 0x3b8c4cd8a5f8b1a 0x266e4a685b50b7e 0x22a42c78e0d15e5 0x2b7c49d899b1fea) (w 0x1b7c7fe48a99276 0x4c409388589337 0x2b7e779862490b3 0x23525a1c01b1295)) (q (w 0x32041b08e191836 0xdac64048d59296 0x184c2a148d591aa 0xd061a083450d9a) (w 0x330450c84610ca1 0x2a347aa85871dc6 0xd0446a8a150812 0x1c9c37b8a9711ee))) (q (q (w 0x140c4a58c81169a 0x11dc2cc803e8683 0x37ac7ae85c51dc6 0x1c9c37b85030682) (w 0x2d0c49e403f9296 0x7342f8403f807e 0x253401f893a8683 0x4f409b8a04807f)) (q (w 0x2407f41379b16 0x37f46cd8e3a8813 0x184e281859d0a32 0x2bcc31180e706e5) (w 0xd667ca8ebb06b2 0x1d4c2f8872d15dd 0x2bbc52f85f28c47 0x16fc46ac5b51dc6))))) (q (q (q (q (w 0xc8c4a682270c46 0x3aba311c8a91122 0x17e412285010e4a 0x28c43c88447086e) (w 0x12ac3d48d4315e2 0x235c77181eb1216 0x169c2df85c30b6a 0x1bd40398945126a)) (q (w 0x1c9636b81170aa2 0x13ec51184cb1d05 0x17b446b84b303d6 0x103c1f786c10be2) (w 0x1c943ac8753079a 0x250c4a0893b1756 0xfc2a88165022e 0x2534324807308e2))) (q (q (w 0xb9445488910646 0x2a0a49ac62310da 0x103c2f885ed0996 0x1acc39688070e32) (w 0x16ec3ac8753144e 0x13a449a893c928b 0x2534311886d128a 0x188e45488910646)) (q (w 0x22dc49ac5910d15 0x21043cc89fb1276 0x13a417287250d26 0x19a47d781170aa2) (w 0xfc45488911282 0x2bbc2c0893a8e4b 0x235411385f10bda 0x19ec392886d044e)))) (q (q (q (w 0x22a444881651286 0x7d46d389188e4b 0x17c2420c5bb0d86 0x12cc27d48b7881e) (w 0x17b42f88da115de 0x1944207867b0c2a 0x1457288410eae 0x2f0c37d89450b76)) (q (w 0x250c5388e9891ab 0x2ebc23c83cd11ae 0x224435986b50eae 0xfdc49885bb1152) (w 0x250437d89450cee 0x3a6446b447991aa 0x35f246bc3cd07de 0xb244cc886d00da))) (q (q (w 0x1a0c2228489090e 0x23d436186451232 0x41c41c87d711ae 0x145368e691286) (w 0x22444a088d508f2 0xfdc49885bb1152 0xb2637d89450cee 0xfde384813f1711)) (q (w 0x105a23cc6291a05 0x252241cc7551ede 0x1d9401f48d59786 0x297e1d2841a928b) (w 0x1c7a29ac1eb0a69 0x264c68c4a7185f6 0x29042f8424b8496 0x235c60781069327)))))) (q (q (q (q (q (w 0x14f246bca2115b2 0x1acc36187151b92 0x24fa541c6f70eae 0xb264a482c9128a) (w 0x24f431186770e49 0xb264a48ed70592 0x15942c685bf1dc5 0x89c27c8a9d0be2)) (q (w 0x1c961728eb08c47 0x235c3d6862310da 0x1bdc4a08a7f1276 0x24e4536894304c2) (w 0x22a444888d50592 0x1d624a2c9491dae 0x1eb42078ad91e86 0x16fc276827f0be2))) (q (q (w 0x21b477182e500da 0x250453f8623150a 0x24e4536894304c2 0x22a444888d50592) (w 0x1cb436189491dae 0xb2649f893b128a 0x252416488d515c9 0x25344a4803f0eca)) (q (w 0x2f4c57f8bee8593 0x15042b686cc8c47 0x11aa062c0c1018a 0x14fa2a0cda111ba) (w 0x140c49d456d8bae 0x3b8c660894c90db 0x23765138a1891ab 0xb244998767007d)))) (q (q (q (w 0x132c46e49459292 0x116c59e4a7f899e 0x2bc637d865695df 0x252257fc4f901d9) (w 0x24a25a1c03f0eda 0x21b40a549298b76 0x2d2e23b893a90db 0x21b643688d50295)) (q (w 0x1ca449d8a9b1f39 0x21b60a58b4b10da 0x310a46ac4671c6d 0x1d7c4a24b4b81e6) (w 0x3aec3b5893e96bb 0x251442c8b5d1296 0x253460c893e90b3 0x216642c85030ed6))) (q (q (w 0xfc4548769127d 0x216416489331292 0x110c060842c8ed3 0x102242ccaf10862) (w 0x30c2ba44098022 0x1acc2ba40c38a32 0x25163968a289153 0x2a4a5aec6df0a31)) (q (w 0x2c325bbc7950ffa 0x1c9c3ab8e5705a6 0x37fc42c840496f3 0x87440b4b7b8a06) (w 0x205e3a885e90bda 0xb1252ac12d14a9 0x50a153c37b054e 0x16ec29e8c050a16))))) (q (q (q (q (w 0x13d455442c58e02 0x2666644899889eb 0x2312554cb0f02bd 0x24f649e889f01b6) (w 0x3bb2010c0210871 0x2e1e71084398b6e 0xf461eb83d10ee9 0xf5e10e85911621)) (q (w 0x70440d817f0efd 0x137c0a3809b0142 0x19dc2228d2715e2 0x20d43d081070c1a) (w 0x368c08787d30faa 0x89c478898107aa 0x179c2f181e10426 0x17d42c685811dda))) (q (q (w 0x1a1c4b386f304c2 0x1b7c53689ff0c5e 0x284a04dc779115a 0x19dc26f81d10eb2) (w 0x1eb42228ad9020e 0xb84114827f1a7e 0x1b431782610806 0x284a083c8ad110a)) (q (w 0x26041b2817f95ca 0x259c3bc809b020e 0x179c2f185910d0e 0x27fc2c685811dda) (w 0x34ba04dc6df14da 0x984379829f05ea 0x8943f288ad12ce 0x41e2ec898114a6)))) (q (q (q (w 0x36c0368ea91a09 0x276a0e0c2e10492 0x23c458a81d19202 0x3df47cd872b12ce) (w 0x18bc17081c1115a 0x70636f8a6d13fe 0x68c01184af1545 0x1e1415e8b81034a)) (q (w 0x1f243e587b31056 0x22b447880db1a0a 0x70444282230426 0x41c1ca862f0492) (w 0x29b404d89ff1296 0x7844d18a070dbe 0x131c2c888cf0aee 0x8e2c685811dda))) (q (q (w 0x26b204dc50d15f5 0x30bc4ec8a4b0ab6 0x69649089d88347 0x9c209dc13b1a29) (w 0x1db44b941c18e0e 0x39c46f1427193b2 0x12be1718c1c857b 0x2d2286cb0f04fe)) (q (w 0x276a052c0a509e2 0x162420440b58ebe 0x178e282851f0a32 0x128e07280f30945) (w 0x1a1e07280f3094d 0x296a0d4c2270351 0x19c4367470781b6 0x26f438980048d9f))))))) (q (q (q (q (q (q (w 0x1ab477e4775812e 0x292e0d98a148f43 0x150a423c701108d 0x16344c74a5b88d6) (w 0x163c7e44aa38b02 0x26562c7899495f7 0xada588c6df1ef9 0x1b9c55242b78086)) (q (w 0xfde2de83f6954b 0x68a0d3c5b5034d 0xa3414741a3829e 0x67e2c6819e851f) (w 0xa4258ac6f51d65 0x1cb44194291844a 0x1cae36f872a9067 0x3e4a40ac5091029))) (q (q (w 0x172c53f4b918b7e 0x125636f849494ff 0xa825cfc6f5199d 0x1bac30e42a18d6e) (w 0xd1e30c83468c3b 0x244a0efc5d103bd 0x1b6417645d189e2 0x24e005809285db)) (q (w 0x12f209bc705026d 0x4bc15544bd8de6 0x18662e588dc8557 0xd3a1f8cef907e1) (w 0x18dc59c434f81ea 0x7fe31781fe8e0b 0x3132309c6df0c25 0xb847c248dd8312)))) (q (q (q (w 0x1a5e37986969227 0xdd208cc1890231 0x15445e743758daa 0x18be3178b0a9673) (w 0x1902554c14f1551 0x79404346418ab6 0x79611d846c810f 0x2aa0c4c1890539)) (q (w 0x8ee05d80b3058e 0x17aa14ec75f1159 0xa2460642c7970e 0x10bc4a8884488db) (w 0xe7c524442d885a 0x4c442b45eb8db2 0xddc19d4951824e 0x3c4765437786f2))) (q (q (w 0x13d604884f486f3 0x3a32524c5911435 0x2b22585c4f109ee 0x2b944dd4ac98b0a) (w 0x2e1e49c86e106ce 0x1d2a5d0c5bb0bd9 0x3a325d3c7010b76 0x382a5d9c5810b1a)) (q (w 0xfec5f04bc381ce 0x13cc23543fb8b7a 0x12742f481f50a7a 0x2c725e2c6c30d76) (w 0x16044e54b1d8282 0x2f3e1b38718979b 0x1b925e9c03f152e 0x170c50945b78b6e))))) (q (q (q (q (w 0x2c04146e58bda 0x128c0ec8175134e 0x13442788e350f46 0x1b942f084b31dda) (w 0x24ac10785b71dde 0x30a457881d08947 0x3bb446784f10996 0x178425985810b22)) (q (w 0x233c28181d08dcb 0x12c461483ff0a32 0x16d450941d189ee 0x1e8e2f68a7d1dda) (w 0x110c442886713b5 0x5ac11185e5119e 0x1b940e887a30432 0x2c444b386df11e2))) (q (q (w 0xd9c4a583691302 0x16f45bd41d18e56 0x2e141b58ae48bcb 0xccc2018a130dcb) (w 0x1b92395c30b029e 0x100c0a7830b0666 0x5ac0e885f08dcb 0x16ec2218e191902)) (q (w 0x1f2a3d1c8ad1396 0x29fc2f848679aba 0x1d6453f88b6934f 0x16042628da71dda) (w 0x10c45328c810b1a 0x26044e58b7b15e2 0x16ec37d892b0dca 0x7343ee83c68dcb)))) (q (q (q (w 0x1b1439785f1065e 0x1d4c3ac8b1b14fe 0x16046d38ccb1dda 0x10c44ce85710b1a) (w 0x140c5bd8af10886 0x35c42dd86fb1256 0x10c654b8005007e 0x13aa2b8c3331396)) (q (w 0x1a2c40b87dd090e 0x32416981930536 0x1d4c3ab81c71caa 0x2edc284872d1c7a) (w 0x1bec4958eed130a 0x121e2dd85e914fe 0x16ec4958b7b1395 0xfc12a832f166a))) (q (q (w 0xff4372800906f6 0x103c4b381430fba 0x22b416981cd068a 0x142c513816b0eae) (w 0x24644f88ae50d86 0x1bec3428af10a7e 0x185459e45098b76 0x1bec3a9849d000a)) (q (w 0x1b944b348178b76 0x30643a58da709d6 0x142440b86b7152e 0x2bbc2dd86fb0ea6) (w 0x127428487a30b76 0x1e8c372857089d7 0xec1448252902f 0x40c40d87591506)))))) (q (q (q (q (q (w 0xee6138e09068a 0x259c2b8872b020d 0x27fc2ca84c10076 0x120c24489f50bd2) (w 0x53c0cf8eef08b6 0x306457284a10f46 0x7d435980050d86 0xee28485bb09d6)) (q (w 0x11ac389881712cd 0x1acc0fa80050076 0x16ec24e850909d6 0x41e2c889ca8077) (w 0x1bec22183710b49 0x2104262880684a7 0x1d5c3ac86c30e5a 0x1bec4b18831068a))) (q (q (w 0x1b9421844898b76 0x12244b387a30b4a 0x24ac2dd810704a6 0x121c2f64107979a) (w 0x17c2083c5bb020e 0xec129c5ed0966 0x1a1201dc5bb020e 0x1544117410791a6)) (q (w 0x2402117c3d500e6 0x10c646782231706 0x7442c68f8d0be6 0x8bc4568bd31396) (w 0x16fc2da88f11dda 0x8be2d386f70b86 0x284a243c6431d09 0x16344e5422f845e)))) (q (q (q (w 0x122411785ec8913 0x17e427e833489d7 0x143448484070bf6 0x12c41718d431102) (w 0x189c4fa84e109ee 0x1a744e58a650bd2 0x11c420186f51426 0x5944ff86f9045e)) (q (w 0x1ecc3c88a210912 0x5843cb87e90f2a 0x45c2a884eb03c2 0x221219ac8ad00e6) (w 0x78410085ef09ee 0x17ec2fc86648403 0x143438f81890a52 0x34643d48d431102))) (q (q (w 0x138427b82e305ba 0x29942f4862713ea 0x1ecc4e583770d3a 0x1e544138a211016) (w 0x8040b087930f22 0x1be424483351426 0x594039855113fe 0x268c50388ad022e)) (q (w 0x8bc23884030dea 0x8041b3817e8403 0x2c9a100c70b14a2 0x292425143358cfa) (w 0x1634776448995d2 0x17c42f985bf0b6a 0x2eac0e8816b0947 0x3aac4fa44eb8dee))))) (q (q (q (q (w 0x26e444282e100e2 0x206c77789531af2 0x48c2db8a491302 0x5ac3138ae90252) (w 0x2994275896706d2 0x2f4c4e58b111756 0x74425141298dee 0x10c20e8c1290912)) (q (w 0x23c44c081d10432 0x2eac244896706d2 0x276c37b8bd31622 0x4a64e581290076) (w 0x284a0e8c1710be5 0x1fc07541298252 0x14742828eee80ff 0x1c7a075c6df092a))) (q (q (w 0xb8c31e8d1905ba 0x288c3608e8285bb 0x133c0fc83cd0ea6 0x3bb44678a410996) (w 0x17b44ff85810b22 0x15440b282010be2 0x100c1b5822f00e6 0x276c08b86f70666)) (q (w 0x4a44568a130076 0x3bbc0ea8eec85c3 0x26e454e85810b1a 0x1b7c0bf8a1305c2) (w 0xcec17d82dc83ab 0x19ec776410b8216 0xf343ab87590e5a 0x1ecc4fa8b9b0216)))) (q (q (q (w 0xb8c3c887951442 0x594100816113fe 0x1bd408b822f0aa2 0xec57289db06d6) (w 0x281c0398a130646 0xccc09488ad1346 0x7540f086df0806 0x67c3968eec8217)) (q (w 0x23c42e18f83076a 0x3bb20cfc3cd07aa 0x12442df85b50876 0x111444284f90bd2) (w 0x9fc306806100da 0xcdc3e987b3106a 0x17d40118261033e 0x151c31389f513fe))) (q (q (w 0xb8c50986f7000a 0x42c4dc81d50dbe 0x4a445681170dea 0xee01d8a128047) (w 0x8e011810b93b6 0x67e5cd87cf066d 0x15b2011c0231395 0x294c2de823307f6)) (q (w 0x424087837111e2 0x1c120eac9810bb2 0xcf43e987b316a2 0x35c44a582f503aa) (w 0x11c40b289db0df6 0x8c4c08129115a 0x75613086f30c0e 0x80601f8a971add))))))))) (q (q (q (q (q (q (q (q (w 0x27d410082f50cfd 0x98437980231302 0x8bc37b8a12845f 0xdc47778232845f) (w 0x43c4ed88f10df6 0x26e41178109022e 0x260409488ad03aa 0x151c4e541d58046)) (q (w 0x3f62117c1d513fe 0x147428d84b10a0a 0x87c2c885f314fa 0xb7606980db119e) (w 0x42c0b9c55102e5 0x1b6c4e586df05ba 0x260410089f50492 0x7544ff86f90046))) (q (q (w 0x4a4456822f1372 0x8c61389668047 0x23c45248a1283ab 0x1e5c20289db1b0e) (w 0x121c46787b50b22 0xb8c0ea894b01b6 0x27d409488ad00e6 0x75606989cb1372)) (q (w 0x754100c7e51301 0x8c4b389cb0dbe 0x23c427b843883ab 0x16442f985ed14fa) (w 0x233c0f081ed110a 0x9242fe8d251226 0x22b40398c271296 0x26e44fa86430252)))) (q (q (q (w 0x259c4e586df0402 0x80417181d50046 0x8c4b389cb0dbe 0x7542a8810a83ab) (w 0x42e09488ad1372 0x75616384f51035 0x78430f85911c3a 0x3ea40ae88f1119e)) (q (w 0x80409488ad089e 0x13e401189670dbe 0x18c7e3422f8216 0x1ab417c8a331d7a) (w 0x212468c82810d46 0x202c3d98e0f049a 0x1e4c3c88795158a 0x11c44d18a07045e))) (q (q (w 0x18f4489888505c6 0x8041248129115a 0x8c4b3810b0dbe 0x187c04581d480c7) (w 0xc3c467838b0b22 0x1b7c10082491a0a 0x42c27c802312ce 0x3454509408b8426)) (q (w 0x1f243d98b3f04b2 0x42408888f10116 0x22b4489888500c6 0x804124863d0252) (w 0x18e01189670dbe 0x22e0858aff1425 0x19b433583d10fdd 0x1b6c1248b811bea))))) (q (q (q (q (w 0x7547228d0483ab 0x27fc46789530f8e 0x22c478854707ae 0x3464140888502ae) (w 0x22b450387af0732 0x92431e84710252 0x272c36f820105c6 0x22e01189670216)) (q (w 0x2a742f4802f1449 0x3bbc50986df15ca 0x38745e1899b1036 0x233c30185910866) (w 0x383c68286670d56 0x22c56288271a96 0x18f418589db00c6 0x1b7c10086db0492))) (q (q (w 0x8c4b3810b1396 0x7b40ea87c6805f 0xf5c47889ff12a6 0x22145098ebf0a8e) (w 0x1ecc41583991a32 0xbcc36283150f92 0x1b7c10082e3005e 0x18f412486db1396)) (q (w 0x259c09488ad140e 0x27d408584710046 0xbc613803e805f 0xbe01d802312ce) (w 0x2c5c4c580390921 0x39ea01dc35b05fe 0x36c4e588cf0b22 0x42c09488ad1296)))) (q (q (q (w 0x294401d4063805e 0x8c4b3870b00c6 0xee01780d30216 0x3872031cb651395) (w 0x272c467808b8b22 0x4a4456894b01b6 0x2c5a0eac02f0216 0xec27681d500c6)) (q (w 0x34c085802312ce 0xbfc6ea403b805e 0x18e3858a5106b6 0x1edc1cc83d71109) (w 0x10cc1248b81105e 0x233c2c8851b13ea 0x18c4a580db1396 0x259c09488ad0076))) (q (q (w 0xbc069810b0046 0x54c79f403b8c66 0x1e1c140801d12fa 0x2e0441787eb0f6e) (w 0xb8c4fa84330492 0x1b7c2c882010a36 0x35c06d89cb119e 0x22b44d18a071296)) (q (w 0x8c4b386fd0252 0x76319802f01a6 0x1c2c528835b0e35 0x233c2c880ea80c7) (w 0x18c4a580db1396 0x8c4b38129115a 0x18e01780d30216 0x1b7c2c88bc31035)))))) (q (q (q (q (q (w 0x36c4e5805b119e 0x22b44a581d5003a 0x27fc01d802f0252 0x8c4b38c2700c6) (w 0x272c52289b8803b 0x352469640238ab6 0x169c2d68a1311e2 0x1a6c34b8b1f0cee)) (q (w 0x80c442402f8d32 0x1bbc01787368077 0x1bcc764402f822e 0x17243ab406384c2) (w 0x1dec1c640eb8e5a 0x14c434c870e8217 0x27a2094c80b10a6 0x6360c681d58ed6))) (q (q (w 0x634100c779141d 0x1d5c509418d9396 0x272c3b582008407 0x262a109c22513d2) (w 0x343429281bb0eb6 0x84c0be8dcf031a 0x2d2c3658bd0845f 0x8bc4788e9f049b)) (q (w 0x63468689cb02fa 0x373c40d42138426 0x206a117c6111b66 0x33a2163c131024e) (w 0xb76558834f0d96 0xaf2170c76d141d 0x2a22191c36706c6 0x37521a7c5050b02)))) (q (q (q (w 0x275c28d843f0646 0xe3637380f50b1a 0x27a44c0801d05c1 0x8945dd899285c3) (w 0x3d449585bf05c2 0x27a41a7838d1dda 0x2602170ca130646 0xb74507876f0426)) (q (w 0x15242198a1f13fe 0x276c10488f10b5a 0x26e4163881b1d3e 0x8bc0848061049a) (w 0x3d40bb8dcf02fa 0x283a117c2e10dce 0xd8c1b389810ede 0x8be170822f05bb))) (q (q (w 0x63216ec2dd05c1 0x34b4100418d81ea 0xb740c6820185c2 0x103435f8202831b) (w 0x380419685690aca 0x4c416380390e1a 0x276c3de8c010a06 0x3d41008a950426)) (q (w 0x5ac17085d90dce 0x636117818d02d2 0x3d45a5802b1d1d 0x1acc6b542018dce) (w 0x49c2858c188407 0x6360c689ca8427 0x58a117c3b71979 0xb2208ec15d023a))))) (q (q (q (q (w 0x40449f82c78ed6 0x2d0c49942dd9296 0x24ca16ec2dd05c3 0x1cc7cb82e311ae) (w 0x212c4a687270e02 0x156c3ed88550f6e 0x52c49d87691122 0x25244a5886d1272)) (q (w 0xfe16e8931007e 0xb1c7dd858f127d 0x250c170894d11ee 0x252c49d8a9b007e) (w 0x820a5c767007f 0x33ac05e811d0fea 0x1d7c164402187be 0xfe01f814b1266))) (q (q (w 0x250205ec44709c5 0x10fc28d403f807e 0x52e27b85f2823b 0x1ea2163cc111d49) (w 0x41a164c11109d2 0x21646a741078d6e 0x192c68942dd8a06 0xc8e088852e85c3)) (q (w 0x25121a7c6231881 0x12a4262438d894a 0x2e425b8098876b 0xa9c168809998e2) (w 0x26205ccb37075e 0x277204cc28905ce 0x3eb470942e795ca 0x34da1dbcbd7034e)))) (q (q (q (w 0x17cc53e84b5034e 0x26f41e8c58f16fe 0x2b9c4de43d7939e 0x276c1eb89dc87bf) (w 0x23921ebc76b0ebe 0xfee1e683ef1d32 0x1872218cb37007d 0x273a21cce991bf6)) (q (w 0xf7e4ee876b07be 0x1f0c51082611a5d 0xfc49e82f51b5e 0xe2c04483b313a6) (w 0x343c10f89dd1222 0x23942018acf113e 0x4044ac83d7042a 0xf5e1ef876b139e))) (q (q (w 0x2d63858271016a 0x284a138c3b3007d 0x31cc40d83df928e 0x24ac3738b37154a) (w 0x113e4b382ff06ae 0xd5c244cbf11425 0xc9224ac96705fe 0x14940c686e70376)) (q (w 0x128e1088df08377 0x6ec47844cf9e6a 0x1841668e75099e 0x1edc13e806d110a) (w 0xb0c62c870f10aa 0x125412c85530dda 0xcb41208647089e 0xd5c37382ff01a6))))))) (q (q (q (q (q (q (w 0x6ee0c688ad12ce 0x22b403986111371 0x78440e44cf831a 0x9f43da879702c6) (w 0x133c40d427d84b2 0x128c44244cf86ae 0x9f4030806d099e 0xd5c0c688ad0482)) (q (w 0xb0c166826b0c8e 0xb360748d1c84fb 0x9ac166827d0659 0x9f61ab86e705fe) (w 0xbfc1ab86e71ba9 0x9f473a8bad059a 0x113c24a826b0376 0x259c0c688ad0aa6))) (q (q (w 0x1b9c19241bb8a4a 0x63429282ff06ae 0x73c20e427d859a 0x9f44958a13164a) (w 0xf9460a826b0586 0x1bf417f83570512 0xf7c166427d941e 0x283c495827d116a)) (q (w 0xbfc1ab81bb0912 0xe45ca41bb92ce 0x50467982cd065a 0x9f64ed82ff0dce) (w 0xd441f88b8b0599 0x140c384827d06a6 0xd5c17f81bb13b6 0x27a20ddc6e712ce)))) (q (q (q (w 0x3ca4739427d8636 0x1bbc06581fb0f22 0x38bc38740cb822e 0x1e443cb8a2110a6) (w 0x2fcc1f042c38dde 0x2214478809d09f2 0x7dc0f180611372 0xb0c1848d75194a)) (q (w 0x45c2a980cb13d2 0x23c2065c3cd1256 0x78c4dc89e91516 0x57c0ae807303f6) (w 0x1edc38289b88613 0x1f6c4f488551516 0xca412089f50636 0x22b449583eb166e))) (q (q (w 0x572192c9db031a 0x23c408781e30586 0x22b406583cd064a 0x2a7c776415d831a) (w 0x26e422e8a43150a 0x5742ac855b13d2 0x276c28188d513fe 0x3ec16688cf0196)) (q (w 0x63445686e701a6 0x1b9c0118dd482bb 0xc96281818d115a 0x18463880310171) (w 0xb0c4858161110a 0x2f041d883cd1256 0x33e40f1810f081a 0x276a018c18d115a))))) (q (q (q (q (w 0xc405cc553064a 0xcb45a283e111e2 0x22b449586e70656 0xc632381bb031a) (w 0x2edc2d985810dd1 0x10340c988ed1dda 0x100412a83290746 0x27a44dc8ba7150a)) (q (w 0xccc37385590ab6 0x140c02d80fd01d2 0x233c06589db027a 0x63445680d301f6) (w 0x191c018815d059a 0xb0c184405b8376 0x32c08489db00b6 0x3ec166815d119e))) (q (q (w 0x22b40dd803101a6 0xc61e68647031a 0xc6c4f485bd1711 0x16e292818d115a) (w 0x212c065cc590e1d 0x1bbc66f815d9442 0x23c409e805a8587 0xf340c688ad0586)) (q (w 0x45c0ae833a8587 0x63445682c313b6 0x52161c3cd0dde 0x276c40a8809150a) (w 0x156c2a989e91372 0x22b437382c30ab2 0x8c45642c3831a 0x16c4ed4023831a)))) (q (q (q (w 0x337c084811711e2 0xf340c688ad0676 0xb0c40d802302ba 0x1afc17986cb0606) (w 0x6ec37786470062 0x16e01180ca8063 0x3c23d85b91b25 0x147428f85810866)) (q (w 0x26e44f4807313ae 0x1b9c2928d770636 0x1b2c35f818d115a 0x2f042228fc28197) (w 0x10cc70089b91526 0x22b4373851f148a 0x160400782cd031a 0x14820aec6e71bfa))) (q (q (w 0x1b9c0ae858d087e 0x322420b415d859a 0x10f44dc42c39256 0x33e40fd851f0786) (w 0x221418086e70586 0x1e6401189e9165e 0x1bbc365805b10aa 0x63445689db022e)) (q (w 0x96413089ff02ba 0x32c4ed8117067a 0x1f5c01182f313ea 0x16c42987ff10aa) (w 0x1b2436583031036 0x22b437782cd0d7e 0x3bbc2d14023831a 0x76a02dc4910966)))))) (q (q (q (q (q (w 0xe4c67f88f103c2 0x169c02d89b900e6 0x202c48d8531088a 0x1f6c42a884b0f32) (w 0x276c0a481170aa6 0x13f42818567019e 0x16e37788ad0666 0x180c2ff84ad0041)) (q (w 0x316402d851e8043 0x2c015803913ea 0xec41d18cf9031a 0xb34011832d0656) (w 0xbec19e405b8dce 0x16b4130802f07ba 0x45c37785310082 0x3abc3ef852900ce))) (q (q (w 0x32e06c87d71016 0xc4011805b1ba9 0x1b9c16681bb0c8e 0x23c464480a280b7) (w 0x7840fb81e3110a 0x45c4ed40a39256 0xe40518d1119fe 0x31644c58dd50152)) (q (w 0xcb4377818d115a 0xcac5e083a319f2 0x6ec32380310046 0x28e02d86e7059a) (w 0x28c03989a51371 0xc4011818d115a 0x16c16681bb0c8e 0x22b416680230172)))) (q (q (q (w 0xc432381bb031a 0x205440480148047 0x140c26d8a1280b7 0x27a44dc89db08ba) (w 0x22b42ac855b0aa6 0x284a051c023031a 0x9f42818023174e 0x2a60c688ad0a4a)) (q (w 0x1cc05ccc5919fd 0x32a06cc1170dde 0xb0442a884b01aa 0x1a5c3878cff1ce6) (w 0x9840b78c59005e 0x36408b86ef1346 0x82017c9e903f6 0xbcc354833d04f2))) (q (q (w 0x209c4058dd50082 0x34c06a87d70f32 0x2154426884b00ce 0x31643ed8cff1ce6) (w 0x7ec06c802f13ea 0x1bbc32389a313d2 0x860c688ad022e 0x1b444282271745)) (q (w 0xbe0c688ad1256 0x13e403b83011331 0x23c44428dd5013a 0x35d41c981f701a6) (w 0x21543cc802f02c2 0xc449589f50fb6 0x840c688ad022e 0xf405180a913b6))))) (q (q (q (q (w 0x1b9c0dd80230012 0x210c509402f8806 0x1bbc67f81e311e2 0x5944ff8073022e) (w 0x26e462c818d115a 0x1b9c2018021005e 0x8c01e80090c8e 0x6ec05489db0146)) (q (w 0x164410f8c768043 0x33e446781d501f6 0x1b405c40218042 0xebc174841a8047) (w 0xc63968756805f 0x1e845cf40418dfe 0x28e1c0829a813b 0x129a054c50314ed))) (q (q (w 0x39425340b991aa 0x32e28189a91d76 0x235206cc58d0239 0x5a412641498262) (w 0xbf4538415d8dce 0x5be5ad8ae482d3 0xfa43038527058e 0x185c38e41bb8e06)) (q (w 0xfa41a6816f058e 0x1d944fa416f8e06 0x105c16c848703ab 0x8ac3ca83a50f66) (w 0x8bc08481cf02c2 0x185430b81fd0696 0xfa45be814f121e 0x78403985570bb2)))) (q (q (q (w 0x76e38187171882 0x27fc0e783b90455 0x20e416787650696 0x3a8426c81db0d06) (w 0x1ae4364830511ea 0x53c620816f0d8a 0xfc2ec870307d2 0x8bc792416f8376)) (q (w 0x129a0ddc1b31876 0x17141c641238246 0x3e407384a6839f 0x7f614f8b1883b7) (w 0x8ae2f587c50e0d 0x219a117c1eb02b1 0x2c3c06d85eb021e 0x85411388c111c2))) (q (q (w 0x93617a81e1043e 0x9e617a86f30ee5 0x1cb42e2818f154d 0xddc15f8286831f) (w 0x129a13ec33d0676 0x1fe03f817500f2 0x13140bacb310c31 0x1c042e28984850f)) (q (w 0xb062c08e168537 0x2e52161c58d1521 0xc9a163c6e71c02 0xecc5438a6318fa) (w 0xbee1ab803e859b 0xa422d864f092d 0x13cc2c680d91cf6 0x4e42534029887a)))))))) (q (q (q (q (q (q (w 0x195c2d241418282 0x352a17ec5b908a2 0x115417e430581b6 0xfa17ec49d094a) (w 0x1bac4e943099cc2 0x390443443258dda 0xca6088839302c2 0x13e027804d0695)) (q (w 0x4e45dc83710989 0xe6c1e541398e12 0x1b0c2b983890a42 0xb5a0dbc1b70d66) (w 0x272a16bc26b013e 0x63445640218042 0x9461288378869b 0x273401a86e7194d))) (q (q (w 0xd4e00d83d686a3 0x22721abc01b139d 0x744f443798692 0x1062da80408703) (w 0x22e204bc0971355 0xe2606980db157e 0x129c6ff85051af1 0x256c2c88bc30be6)) (q (w 0x3d8c01e80491666 0xa544378c9d1172 0x1ffc5b983990396 0x20bc41687b70f0e) (w 0xfc1b582490bfe 0x53c36f863d12c2 0xe6e03986d70cd2 0xd941d1c767129d)))) (q (q (q (w 0xe6e4ae839b0767 0x266c53e814b1dd5 0x24144378433044e 0x1cfc41583990aee) (w 0x352c3e687c90f5e 0x18f41cf80db0bd6 0xf2e12486d70cd2 0x52c43781eb1461)) (q (w 0x23644ac8eeb16c6 0x29f450d85bb0b6a 0x164449a89690b4e 0xfc1e588b9043e) (w 0x1d944ad43cb92ba 0x1aa41d9836b0796 0xe6c355869f0d4a 0x129a1cdc14f0c0e))) (q (q (w 0x25521d9ce1d1786 0x25a21cdc39b0a8e 0xe6c4b3864d1d9a 0x3ae419086588797) (w 0xc6c4ad8af30152 0x1a343c940a992b2 0x7ec1ebc1631a4a 0x184c4ad88b90aae)) (q (w 0xdac42882490712 0x256428180a9007e 0xf2c4aa801b00e6 0x259c0a7895d0c7a) (w 0x19ac2ff40a98736 0x1d9c00d89668713 0x10f4253439b929e 0x4c40b684930797))))) (q (q (q (q (w 0x193468d845b0846 0x32c40f895a82db 0x1d9c4b3850311aa 0x118430c40cb929e) (w 0x355c4b483dd8cf6 0x10140d58aeb0b0e 0x25640b680cb02ce 0x253c3b389670736)) (q (w 0x2a6054889306d2 0x255a065c5970e8d 0x4f446a40a98152 0x2a456d8956827b) (w 0xd841af88948153 0x1be43b38bab02db 0x6ae05483790152 0x27da08ac6e10229))) (q (q (w 0x25dc1af821f069e 0xe6e3b381b30df2 0xd3a1efc35f0a95 0x26ec1af83e1843e) (w 0x34921f5c1b312de 0x21c411f80d305ca 0x12c427b85510a36 0x1c4c0398c9512e6)) (q (w 0x260c1f585b51492 0x29942f985ed14fa 0x18f42c886f90a8e 0x1d9c4b8839b0492) (w 0x24121f5c0a90356 0x1ebc4138d4b109e 0xfac10e88710732 0x19a43b389710b22)))) (q (q (q (w 0x6ac1cd82490c7a 0x2eac4e6439b8152 0xe6c1af821f069e 0xd3e05481b30df2) (w 0x164407d83171ba9 0xbfc1ad86e11c56 0xfc1ad8115145a 0x45605481b3069e)) (q (w 0x25ba18bcc270151 0x1b7c3b385470fca 0xe6e36f87e4869f 0x1eaa1f5c7671175) (w 0x154439f847d0af2 0x17fc19f84350d4a 0x20ac3898691104a 0x260c15c848716e6))) (q (q (w 0x1fec3e48bab14ca 0x352c0e587cd0f5e 0x25dc4bd86690492 0xfac06d839f0ece) (w 0xd3c03986490736 0x4540d580a90df2 0xae618b803f0db2 0x1cc24382271dcd)) (q (w 0x27344d5887707d2 0x9246a587af0732 0xd7c55d89c10cd2 0xae41848a2d07be) (w 0x6ac08a8317007e 0x1dd44e641158152 0x2a47cc86dd1356 0xd620d5c115003a)))))) (q (q (q (q (w 0xae66138f990f1a 0x19bc17187af1d89 0x274444f8db7135a 0x34c01f82b9067e) (w 0x163c00d8c270c4e 0x6ac74a8a6515e6 0x45400e878d1f32 0x248a08ac0a90df2)) (q (w 0x2fb20d5c249158a 0x50405c42b987ca 0x2e62ce8fb71bfe 0x1dc419f801b1b05) (w 0x22b218bc0a906be 0xd840f9434f8036 0x2a20f9c0a906be 0x199c11b411b8236))) (q (q (w 0x1dc408d42378716 0x2e628180b88237 0x36c2ab807307ad 0x25dc45d896f0492) (w 0x151c3138771169e 0xd7c08d80b9169a 0xc5c054835b007e 0x2a41af8d8303e6)) (q (w 0x7ce59d8e0e8237 0xd2c35c83471bb1 0x171a18bc3e91566 0xc6c01f43478f1e) (w 0xd1c6408d9e8697 0x7bc1e143478236 0x272a1ebc9b911e2 0x2b4c3b283df9902)))) (q (q (w 0xd1e08d80a9068e 0xd1c4e8801b03a9 0xbdc0248f6283ab 0x1ff418a88491666) (w 0x1e4c3ca8ac50f66 0x155c36d824902be 0x1a540db404980e6 0x16742e98e3b17be)) (w 0x26f44ed893d0772 0x6ea0dbc0d312e6 0x277436f83e9121e 0x6ee4b989bd13b6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,51509734987502575441508606129532452868),(2,140204444647656),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,2072663),(14,138555177050236),(16,9298028309044913995897),(17,5111466837276877006594486225256465),(18,73753219744092348088909956),(19,124825391359385098349092908),(20,74961702819331209761988741),(23,7121298995898500776081),(24,1148553159809654974),(26,2080933),(29,9297807599672186118169),(31,1474612),(32,1148544913673773246),(33,1008916275814670423),(34,1148557008100139191),(35,10939588632),(36,1182081069936467846712272983308595027490553876),(39,855785096552194183),(41,113643491687322915667615769),(42,113260906021007),(45,9076811512392852275335),(46,1035941177416278183),(49,4058747622506749141040),(50,28413003779754060390014983),(58,828749752879423623),(63,60754426100887967289737362),(67,386578382959305066761281567924922548912145),(68,9408979015304142626978),(69,1013427027636887685),(73,68009641239055924328562821),(75,1121512868871069783),(76,3914977999496187675971710406951044),(77,74357940935342691024519315),(78,103374594954741095223189511),(81,1130507421997170850),(82,68009715098090362155139208),(84,136904701296694),(86,1148541613930717359),(87,1491011),(88,84628054391823321830498329),(90,14362288214),(92,76473745609623728375128221),(94,812120101421584155593287475208),(95,124824616366432827151122451),(97,340322912878049595222002457726033773895814),(98,609140252142318315476731732115),(101,1139540463197847709),(102,1098995421161300116),(103,116010960257179),(108,1013427027905249413),(111,11400619292548458135574),(113,7932928713543084351635),(117,1148553159608090783),(118,1148541613997547665),(128,139103321989303),(129,954862087519273109),(130,1139534415212847257),(131,74357977846845786440712392),(133,419245490366227134823198005600562700140548),(134,1148557008704381135),(138,136904701648950),(140,8052963399303364421297108674666500),(141,1121523313224196150),(142,990909029768396933),(145,716156463525970052),(148,8681893885409724608926462415396886),(149,1148557009174143191),(155,8523395679379462021252),(156,68010010372119423368839315),(157,9408663734191356371079),(158,1040449725516734599),(160,118209782145156),(162,287228385538451353318900047892),(163,963870386419859607),(164,1040449725516685447),(165,1013430876196044945),(174,64382089111533783996244101),(178,463918595274367001),(180,32038969437731422795522052),(182,1121498024322269208),(183,42374193163535975218922530047074574361),(185,287228385944257203841720852500),(186,1148536116372619414),(191,1135044011671093372),(193,103366958002694579468787734),(195,10404391531424638009371),(196,484618917385822984173483018898564104503300),(197,9408852908468268695711),(198,138550613057660),(199,5172559208745083154613084496306308),(200,17047486656),(202,11363757332347545362452),(205,1004404982089474194),(207,22065183851956492757573654),(208,1607818055877165076),(209,1117010368754556953),(210,136353804714104),(211,140204712927451),(212,1013428127551463569),(213,126038634221541425678876725),(214,1135030266232430748),(217,163),(219,529898789746635970969852182549),(221,616563962926237348227363553344),(224,8523251546600273862791),(226,10367493556174091345942),(228,569512266614744402236087009415),(229,11363757328497979400217),(231,1148553160346525911),(232,8302025739448945418389),(233,64987400661665223802036359),(234,1121523307519942710),(237,117108525670534),(239,77076954032733892203765910),(242,42373807876989526996551201573250941062),(244,250093207633638145529978494998),(248,136904701452423),(249,250090486259258406759911555080),(250,138003609215111),(254,463926291117563957),(255,3800484180133484576788),(256,7859141737247776252037),(257,1130504673687797908),(260,117111143178387),(265,1148541614467260563),(277,309511608144956658305802051592),(278,7261949461331324320545016308752457),(279,84625951183758698876117000),(280,66498779292603295183642772),(281,1013428127618572447),(282,14832672917),(283,1148557009911390269),(285,515045321926098099812703469702),(286,959372835650035865),(287,864777999537676313),(293,287234733948715503537556234245),(294,37388594341265009296273825903220793369),(295,1139531666299584700),(296,7121289988699245977733),(297,123709957972128),(298,11544076420),(299,139654889996409),(306,1139516819536814132),(307,1573027),(308,10847144912193109417990),(310,9408979025202230313134),(312,139101174472756),(313,100067236438150),(314,126456052433063),(315,58337681387911867129921693),(316,463926290647785494),(317,762647537982355846428642172981),(318,421970740409485156754903997205410333556758),(321,1139547611432755353),(322,140204444549333),(323,631415314425745246470223970454),(325,56631627276341),(327,7121222419309793493125),(328,9408852905719489896601),(329,12550807696),(330,11363757363134139375652),(331,89620802142363),(332,3991994021428548795083832731528630646239232004),(333,140202431144086),(334,138548666638360),(335,1400676115739500597),(336,77078356066364783519350943),(337,107598678058756990325727277),(338,20771337532983820924986806187289886724),(339,105016045478050),(340,2150098845719558013830938960642052),(341,7932969247039242313863),(343,1148538315798208669),(344,1044949476249731207),(345,139647976374296),(347,1117015866312695895),(348,8523265057949247488175),(349,11363649242107861958661),(350,16913465536),(352,8302034752697393488025),(353,1013427027905683604),(354,631417430045889027577119703174),(355,64987621964039615572770950),(356,17281749012672660009299236508164825096),(358,77078356151918331220631700),(363,71938096854073946101915783),(365,217710416314417),(366,616567892230438629037757972612),(368,99136381716826182610632729),(371,1121530461996646486),(373,1139534415078760648),(374,1387177408264028205),(375,12886352016),(376,117111411613843),(381,106115288719412),(382,76171403447234030657413276),(386,126034501659974902867009561),(388,954862087518232597),(391,1387141674136010772),(395,77078208519418946388418710),(396,16712130646),(397,99512312578073),(399,139653412216885),(401,103366625961301252495368217),(402,126458199482487),(403,846777897163456660),(404,5679465925228301922500462692737032),(408,76471679362599595298521236),(410,9408970012505484394658),(411,1396149973036613654),(415,9187442420738211446838),(416,8302034746648602861719),(419,1121523315237462070),(420,136903426236569),(421,53332085735449),(422,138550612819992),(423,83571205922840),(424,1144020420842152117),(425,139102583791737),(427,139103255052384),(428,626472923812676653965676806296),(438,1116998273120780341),(440,1108009218089869462),(441,6641530511650326749316),(442,2454463747326441646688199405412374),(443,11437512783995016241174),(444,136903426236440),(446,631419848487801550297227346080),(448,138555176222816),(449,981889732597473426),(451,100067639189659),(452,107598678058756990325858340),(454,1148553160346550491),(455,103367511432038939214684179),(457,84628054391811227068342280),(460,1333122666722435089),(461,136903493427383),(464,1139534413736157332),(465,105565331103798),(466,869298643609600157),(468,851279847053607069),(469,1144040756437508149),(470,99135754527523827993681945),(473,9003002016999761223814),(474,8043748803320638677191),(475,9408979012006882910368),(477,15436677225),(478,1139511872942645421),(481,10330613570575525945366),(482,1135012671898681500),(484,1135011022027219100),(485,959377234770149510),(488,77078356066361485118668886),(489,11437445232199360462895),(491,693322591705857941982691926038),(494,140203236450511),(495,1135044009724936316),(496,631423777275354368957530521757),(499,106115690315806),(501,105563586273308),(505,1148522920622260386),(506,77078097798411661318832287),(507,1013428127954034847),(509,6288178391236706028203118634131481),(511,1013427027301343385),(514,1121517267924459668),(516,810733705035423879),(517,69521167687169556727668870),(527,869298094524858417),(528,217895582757038166813528195080),(530,1121522764475801783),(531,3062901368278893432488107186528264),(532,1148557009575845949),(533,887298196832829572),(534,64985740238497216365363254),(535,950348591616016516),(536,869298643609600052),(540,299616552156256480811582480409),(544,112163609419908),(545,1121518367436087446),(550,262474421489161483201370275844),(552,1013430876867518665),(553,12027736550504854511622),(556,7674777890300112208007),(561,1121531562582253768),(564,963883583378350214),(565,1035941177416278150),(566,1135012671898640540),(567,9335174024062851260616),(570,900803494868099159),(571,1139528917520589001),(572,13134604257418516668484),(579,10920927395334150553608),(581,77078208514932941027475639),(589,15053020595190753755202),(591,923326993851793540),(595,9798992004),(596,119860593524899),(599,12886081585),(606,3800484181234002878517),(609,626465670073282511106446106773),(610,8043748802220925706402),(614,9408839394919399743638),(619,968380035038994585),(621,1148541614467727558),(626,17046364225),(647,981902380739747989),(653,120960574849172),(657,139102986608788),(662,14227873879),(663,12617996333166656798742),(666,1906764406486890507193261574201352),(668,619044377583625481239829823639),(671,122060220711062),(672,631423777459952433327421112520),(674,1148536115969646727),(675,136904701550793),(682,9187469458837173674137),(688,77078356169914583492591688),(689,126035128804232467466305562),(695,26599578134325972615708679),(702,262472305979671133941301526556),(731,1013430326977101983),(739,17047224417),(744,9335065931074389024913),(747,8486484173537817460935),(749,1144051206965428248),(750,1148557007093506231),(753,73752555629771149290963079),(754,75263934296753965240696991),(757,11363757328498918924313),(763,16913375436),(768,136903627546777),(772,9076838540037728886919),(773,1013431426018943123),(775,13208364209916567142455),(776,959377233898021011),(781,9187550532977523703905),(784,7932969247039242313876),(785,58337460022472785783922833),(789,1391668916484759605),(791,35062833729470457977372708),(796,1148557009173881015),(800,299617157098714063553519845393),(802,9076811512392852299977),(811,1108007568553976006),(812,139101979844796),(813,49183545467200384353816668648668971012),(814,9335065917328211706009),(815,13422633032),(816,1139531666433941652),(817,815204862559199255),(825,139103322202327),(826,463926290983346229),(831,292184982837694851586690695190),(833,131407076245678),(834,134705074331846),(835,117108257235078),(837,1013431976714576029),(843,299614738804488115303301300246),(848,3800466176181677580313),(851,631425893301488660818970255510),(855,15906414764),(871,1139531665762689197),(873,120960574726291),(899,84628054238687739957616648),(902,623995532539951397781544075412),(904,12101460473106039078937),(910,16712007864),(913,631405037375556232685008658455),(914,1333122666856652817),(921,136905574113464),(922,604182749107760623844534198420),(933,1108007568553951367),(935,631423777976479283988485628082),(940,140203706269886),(941,7896021713497137275014),(942,1013427027905683616),(945,99516071190662),(955,1787965337157812228),(956,136903493329049),(958,1842008532686258180),(959,959366236768223379),(960,17047224441),(961,540419908648873741938555603450339256377365),(962,3514653),(963,3547445),(964,77077322904561673210945693),(965,9408875411621321023648),(966,139104932520089),(967,140204713124024),(971,3514649),(972,3547417),(973,3318043),(974,16980549752),(975,3383583),(979,3252519),(980,2109588500407897883215809248149512),(984,76473782561661419729338569),(985,3481897),(987,3547433),(988,14942340130748496445506),(989,1783483730447679532),(990,990910129817165977),(991,1819512527466643500),(992,1842030525603495980),(994,2531609),(998,115154169283443240294711316),(1003,3547447),(1004,14905446623357811671084),(1006,864796144030818462),(1008,1139544860909068492),(1010,136905573802167),(1011,8302025739449482584249),(1014,77078245480483081605071047),(1016,11474726029915203174432),(1017,9261364524271848161428),(1022,3481929),(1023,3514697),(1025,1013430327111753888),(1026,14610298737421724516418),(1029,3383639),(1031,76472712510885858941009944),(1032,3514711),(1037,1134987379439861884),(1040,139647775719556),(1042,13134604257418382180388),(1043,3416421),(1044,2535603290470878943056945564057636),(1045,3481957),(1049,1148541614736023735),(1050,3481959),(1053,963850593599782998),(1054,3481969),(1055,828750302635278469),(1058,819735405523927094),(1059,1148541614467752086),(1064,9335065928324603191481),(1067,1008886589873487968),(1068,75263823593770421912248452),(1069,9408979025199076122786),(1070,1139547609352380569),(1073,3726535069854014521382),(1074,36573843357952170841579545),(1075,11400231966485950660616),(1081,20106967047813607907172984244184227860),(1086,1873554622006894609),(1094,9408960992110882447510),(1099,139102516814029),(1100,17047224407),(1108,9039904516195934159002),(1113,9187491976835109216406),(1118,609136020754357694537387278470),(1119,631425893596514969358139891865),(1130,1040449725516660871),(1134,8052963399303364421297108674592772),(1135,16980295892),(1140,9372085523859530776696),(1141,1906764406486521671394827677384724),(1142,1013428127551529120),(1146,1148555360644874430),(1148,968391031162069127),(1149,9187586568371545112760),(1150,990909030104211589),(1152,26296534901074886576562205),(1153,136347764326487),(1154,13134568226422339960885),(1155,9187523500931043066009),(1156,990909030104334517),(1157,10330573015088665640977),(1159,9408879915221015519407),(1163,1148557009576632508),(1164,9408960997608574828742),(1167,1139546508028739765),(1168,136352327729239),(1170,1148557009912381640),(1172,9408979014756534509774),(1174,4503227310308306751589344032645252),(1178,1013431976244813981),(1179,76472860084835697019748486),(1187,1148524020133961863),(1192,8265109703064537825376),(1206,138003139313814),(1218,1108007568822427798),(1219,6715326495144419672197),(1220,7932987261437885997188),(1221,9002839869819446263945),(1223,1117012568181407864),(1225,9408852909567713460384),(1226,1139532216055480416),(1227,9150409303414520447096),(1232,1116972980930379896),(1235,9408852909568250470560),(1236,1139534415078768788),(1242,1603350193733673013),(1251,7859182271293958594710),(1266,7859159753297432559769),(1277,84628054328759732505067537),(1282,74357129229031411410845828),(1284,136905573957816),(1286,6004321182859828938084939829657605),(1290,1148524020670759074),(1291,11363739315200122454036),(1292,1148536116574019782),(1294,12138380987250208456726),(1296,3383607),(1297,217896187293743957622208512008),(1298,1148541615004549255),(1299,140203706269907),(1300,9408965512754081022158),(1301,9187325324955051303060),(1302,14228652157),(1303,2393557092557860895820887300947976),(1304,2393557092255444932944096265420817),(1305,12617996333166656643094),(1306,11437512784544503603222),(1307,11437373172956055117855),(1308,1148557009912430812),(1309,1148557009039884501),(1310,1148539965200285846),(1311,1148536116573626521),(1313,1013428127551529110),(1314,959382182841196677),(1315,1022571721747150195846537592854),(1316,1148541614333091997),(1317,140200686117036),(1318,631424986975937237981108371600),(1319,981897982155833478),(1321,9297884160865784561694),(1322,7932969247588931018888),(1323,108203214782563847118823494),(1324,1148557009576755388),(1325,609136020496080757307890385030),(1326,9150310206077084893214),(1327,58337681351883070110957725),(1328,11400380605617169367072),(1329,1148557007965921461),(1330,136905708339413),(1331,1148541614803132575),(1332,1148557007965823149),(1333,15034122305),(1334,136905574113481),(1335,9003019980264335736904),(1337,631425893781112969950113751062),(1338,1013429776953229513),(1339,9335065928325274370248),(1340,9298172442926566572048),(1341,1112492474403037332),(1342,123709823770784),(1343,140202162659535),(1344,139104933036216),(1346,9003024534998502449353),(1347,1148557009576886460),(1349,1013428127148531847),(1350,1148557007966085293),(1351,116561186119852),(1354,869294244422164616),(1356,1116976830227611700),(1357,16980549684),(1358,1148541614803198112),(1359,1013430327111630998),(1360,136905573982392),(1361,9150598491986426708088),(1362,959370087072440467),(1363,7933005284632488460420),(1364,84632186719220252580954132),(1365,1139548159443738805),(1366,11437512807084491972630),(1367,3088693),(1368,1121523315104096440),(1370,9408852893621573304462),(1371,1139548161054572748),(1372,17047715937),(1373,1638505),(1374,86321931657268),(1375,1139527817807241364),(1376,4464634531228141772808),(1377,103367511418528140332621849),(1378,3416373),(1379,17046446167),(1380,1013431976647172249),(1381,959379434061930643),(1382,954851641957023808),(1383,7895931627206777421888),(1384,725165861937872960),(1385,139104932602039),(1386,1013430876330533017),(1387,9297681479090269921347),(1388,3383655),(1389,136904701550776),(1390,7932928714642126086279),(1391,77078097870500594793889958),(1392,74355727132375417971966087),(1393,1148519070989205558),(1394,140204444647608),(1395,1148557008301629628),(1397,1121514519011033236),(1398,1139548159779184797),(1400,1121518367436087494),(1401,139103322153108),(1402,93696104915653750560301081),(1403,131407076245671),(1404,1040455223410835663),(1405,139103322218702),(1406,959379434061930644),(1407,1148541613527785617),(1408,2531625),(1409,1148554810553278647),(1410,11074043957),(1411,136905574121703),(1412,1121531562716471480),(1413,8302016732800453058632),(1414,1148557009711120606),(1415,109961364504585),(1416,136903493345433),(1417,17047715905),(1418,12617996333166656675859),(1420,1396172513494884405),(1421,9002970490153035145364),(1422,7932955736241568268423),(1424,1333122118912884772),(1425,1144051208845205558),(1428,69521536662590575531843744),(1429,7121271971551219277981),(1430,109959552278600),(1432,131406069620886),(1435,869298644079460514),(1436,2109586025132282222282367259844616),(1438,9408965514403348463822),(1439,1333121019401379878),(1440,2924841),(1442,9002839869819446468756),(1443,250090486997141683806180417558),(1444,136904768413877),(1445,9002970490149880799365),(1446,136904768676053),(1447,864776896871931929),(1448,138546787033125),(1449,1040455223410860239),(1450,2433305),(1451,139654889152609),(1452,9408708772936409096342),(1453,1148552611127369911),(1454,1121517267790217412),(1455,995412629462950021),(1456,1148557009711120574),(1457,819741999438700567),(1459,66498779337648090234921092),(1460,11437512780696078565398),(1461,139104933036264),(1462,1144024264635785241),(1463,16913170529),(1464,84628054238689389224984581),(1465,10920927395334150471688),(1466,7674638256168252850185),(1467,84930765466587492933730329),(1468,77078356160953570572337314),(1469,9187478468785342161058),(1471,1148557009039925461),(1472,1603338098971279413),(1475,1121506268646277172),(1476,1108007568553975958),(1477,1108003719927357575),(1478,1121531562716209305),(1479,138553498271809),(1480,1148544913673707727),(1481,287234733948715503537556340772),(1483,299617156656059775173943246868),(1484,77075810226508334890238102),(1485,1333105625097617433),(1486,16712114228),(1487,1396163716932059143),(1488,1148541614803312800),(1489,58337681387915715420618897),(1490,77076142290422957662797969),(1491,1148541614467727495),(1492,8301940165559205372040),(1493,136905708183736),(1495,9408965512753745240223),(1496,103915728519312),(1497,8302030245798761529416),(1498,136903627571381),(1499,1108009218089869510),(1501,631407757753825344061393076372),(1502,9408965501208202059959),(1503,109960826658825),(1505,1098999269652930707),(1506,75868581696523863821312205),(1507,13208337187768711561271),(1508,9076694401758298259591),(1509,19275996696640531701773550594036367368),(1511,1121531563521515673),(1513,1121531557414142004),(1515,1139534414541824160),(1516,84931318958998741278539844),(1521,1013430327111319709),(1528,9408708773487305965734),(1530,1148552610657870031),(1531,126457259958377),(1534,2031721),(1535,99139185693987379016704008),(1536,968391031027835033),(1537,9335178535359395627168),(1538,1148541614467629206),(1539,869283249036984348),(1540,17046831153),(1541,14228070517),(1547,869283245211238428),(1548,1148541614467727510),(1549,1139528917520195737),(1551,7121271975400382398614),(1552,66497856797758229383905413),(1553,83572547788824),(1554,77078355904215403845820578),(1555,16711606453),(1556,138548129792049),(1558,14228258865),(1559,1117002664724062233),(1560,109960827043889),(1563,257522057164172478927826354196),(1564,77077323003645814291841183),(1565,1139516821281816738),(1567,1148557008100057247),(1571,1135017065582633065),(1572,9297978755151536250903),(1573,17047715961),(1576,116561655308393),(1577,139654889152577),(1578,138546787590249),(1580,16912425077),(1583,76473782561670766047961298),(1584,1148557007966085330),(1585,1148557008301629650),(1586,1022563257273840241868556894227),(1587,287228385538451353318900097044),(1593,9002857885867424759941),(1599,11437512783995016241190),(1600,136903627808952),(1604,869296994543485073),(1605,14647012062339038109700),(1606,13134644787616139747396),(1609,1148555360442638431),(1610,981897982156210240),(1612,10367565624764386639920),(1614,7121262956098378498064),(1616,1148557007630352543),(1617,1148557008100319422),(1618,84628054391834318557356052),(1620,15906611372),(1621,7859141737249454194841),(1624,1148557007630377119),(1626,1013431976714690761),(1627,108203214755541699464314935),(1629,9003002017000365400221),(1632,1148536116574019785),(1634,1144032513120985220),(1636,114912388489348),(1637,7859209291242790887558),(1640,139652608147660),(1641,9408708775685859303581),(1643,66498779337645340180627590),(1644,1396163716931960851),(1649,6789217058628868120709),(1650,136356019495032),(1651,138555109081185),(1654,9002880406064719110292),(1655,8301904129062719357064),(1656,990910129817165981),(1659,1004420927289032734),(1660,869298644079050780),(1663,2454463750953809558968432324689928),(1664,1135029716073283614),(1666,11363649248705133125652),(1673,99135754527527676485877785),(1676,10920940921525859721221),(1677,1040449725718405270),(1680,1265568673117290504),(1681,257518126310440193428935573512),(1683,7859249834636969386117),(1685,9408708772937214402710),(1687,93696104699460626340372505),(1690,1117002665260949529),(1691,981902380337037398),(1693,968389382095954055),(1694,136353804632183),(1696,33249297426095924538900488),(1697,2109588500407897874208609993408520),(1698,63145550647122476612680803369643114532),(1701,15385071003414905135124),(1703,9002970490153035006084),(1704,122060220211335),(1705,13171371602989692387336),(1706,1040455223679312073),(1707,981897982156275909),(1708,73752518736290700198477972),(1711,11474018942780788867080),(1713,257518126310449204476682354696),(1716,14228652129),(1718,64080743203954847623815303),(1719,1121531563521614005),(1720,136903627645109),(1723,968391031363379333),(1725,74357498236005667501949062),(1727,1884387),(1729,16913006689),(1730,131407076245695),(1732,7674750867053080666247),(1733,8523395679379461947524),(1735,66498484090639526938181777),(1736,117660629868630),(1738,138552827191382),(1739,7895918079571503816727),(1741,130305551278212),(1743,16913170624),(1744,140202431144134),(1745,11437274089914821238809),(1746,1076486768202145926),(1748,4949465080691734459407733284421783),(1752,1121513419298078868),(1754,9408979019151762096290),(1755,117653515968549),(1756,1148548761964232863),(1759,7933059319581075726472),(1760,631424986976117399559463297158),(1761,138555109081153),(1762,1148557009912447198),(1763,980480550969046753614878007362),(1766,609136020496080754009288392838),(1767,828750302635262087),(1769,17047486529),(1770,9002839869819446263940),(1773,1108003720128938134),(1774,1008926177124515936),(1775,9113650949646416519321),(1776,1148557007496159389),(1777,138555109671032),(1781,1148557009912316094),(1783,9150485859658302169097),(1785,9408978994412616089624),(1786,13134604257418516668452),(1790,1098999269653364869),(1791,1121517267790217349),(1792,73751743860435318383739014),(1793,84628054238688839737745430),(1794,968373436022988947),(1796,122060220588179),(1799,1387164214124494868),(1800,9408839372927153725590),(1801,119860996194508),(1802,999917328669024391),(1803,1013431976714576025),(1804,1148536116774953113),(1805,13872496543861586862133),(1806,990909029500035205),(1807,13872496536165005320245),(1810,13171497719174300844068),(1814,1148548761964372158),(1816,981897982155882520),(1818,8301967182756507279510),(1820,864792845495762997),(1821,1139540462392582301),(1824,711654505246302225),(1826,2924853),(1827,13872496543862660726837),(1828,2454458795566506023752210066104342),(1829,1148544913002610895),(1830,1121530462063829145),(1831,1108003719927685270),(1832,1117009261793714201),(1836,136904768495769),(1840,954848886466486293),(1841,8302034753246813757597),(1842,9408852905718818726041),(1843,1013430876397641881),(1844,16040902799),(1846,7416460411875863240837),(1847,864795044384989340),(1848,16913006713),(1851,990909029500002437),(1853,8117526773515532419205),(1854,11437373172956055117849),(1861,1148557008301646014),(1865,828750302635253896),(1866,1139547610023633080),(1868,11437445230550092865561),(1870,75264118773201901591314632),(1872,1148555360645005502),(1873,10920940922625841299464),(1877,31435797822529465640943624),(1882,58337386136381010359820311),(1883,8302034749398522790045),(1884,1139534415213011140),(1885,1139534415213011077),(1887,1148555359033942175),(1888,7932955736791659626649),(1889,1112492474403037348),(1890,10920940906132697022489),(1893,7121289988698641997972),(1894,140204713124072),(1896,1387164214594281522),(1900,1148555358832697527),(1903,631417429234187251788138356884),(1904,245448422574926069058715598029328151317532899547348996),(1914,9408708777335999340706),(1917,140202632265839),(1919,13134644787616005259300),(1924,1013398437112578076),(1926,631405037375569779219562496023),(1927,9408965512753544028359),(1928,77078245480481431196590214),(1930,9335178522162302927010),(1932,631425893818105601616806076578),(1933,9408956494007470645368),(1934,9150598490336890331256),(1942,9408956494009484279928),(1943,8265145769249046364316),(1945,609126650177158998776142250116),(1947,9150233644879191466009),(1952,126456051982423),(1957,8117288054694178029629),(1958,9335178518313542369437),(1959,486445391383289909),(1962,1148557009912176828),(1963,9408979022452780179613),(1965,9408979023553566990526),(1966,1148557009710866622),(1968,32038969451241120420904964),(1970,76472860116356498109735060),(1972,11400484168065083408392),(1973,136347495768137),(1974,123153423343712),(1977,619044377583625474091393687735),(1984,9408979023552962871470),(1989,1139548161054572753),(1990,1013430876397346969),(1991,7084410015749225414812),(1994,139104932782264),(1996,139104932913353),(2000,272378244514438206082985017366),(2005,11363716796102272516101),(2006,1148541613930782880),(2010,116561654521865),(2011,139102516387987),(2013,77078356151939224357576866),(2016,9076653868810755031091),(2021,9335169515514951745656),(2022,139103322218524),(2023,9003078582042522960077),(2027,8302016734450324979857),(2030,1008928926440464542),(2033,103367511432040588549742614),(2034,8265100695865148883040),(2040,1337602078234935316),(2041,1387164214594297909),(2042,1121498022309003316),(2047,17047683169),(2048,77078356160950822329893031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743184 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86c02480db119d 0xc5c0b7837d0212 0x360c56b8a071426 0x1d9438e81bb0036) (w 0x6cc30384e70aae 0xd1c3b8811b0152 0x75436d8abb0616 0x6c3b289b88093)) (q (w 0x1261a38049135a 0x5be4b9876713b5 0x6ee1bc8b11113d 0xde43b28b111159) (w 0xd1c02481bb0036 0x2ac44de40498152 0x14b408d83470092 0x12608d80491562))) (q (q (w 0xbfc15c8b3706a1 0x6ec58989828377 0xfc4ee801b0366 0x360c3708b028377) (w 0x12401f81bb10b6 0x2a40d9811b068e 0x46e3b389748093 0x6240ddc4730a6d)) (q (w 0x1d9c3f2897483ab 0x45405489bf0dbe 0x32044e742f78092 0x26fc17b89e90036) (w 0x26fa17bc1150092 0x29ba05cc8c70172 0xc5e4f486dd0e16 0x140c0d58e4b1329)))) (q (q (q (w 0xc5c76289bf0f5e 0x228431e86071ba6 0x6c4e782e30492 0x6ae01f876713d2) (w 0x273c0d583950171 0x25d43b389e90036 0xd841ad835f007e 0x45402489df05ee)) (q (w 0x25c4de40498152 0x2a636b89c0812f 0x37f205cc3a90371 0x1b74583411596be) (w 0xc0c074832e8357 0x1f403b882085ef 0xbd41248c36862f 0xd462a389cc868f))) (q (q (w 0x2c4a1bec5a91fc5 0xaa21d4c9cd15e6 0x70c68c84070302 0x96c3cf87b30fd2) (w 0x67c3c887950f2e 0x4241ea89f702b2 0x179446a85a711e6 0x7e427289dd16f6)) (q (w 0x20844688073007a 0x144c01b80fb0566 0x192417183a901a6 0xccc057830b0da6) (w 0x26ec505892f0092 0x27340c8898306a2 0x3a540e88358806f 0x355c25887671426))))) (q (q (q (q (w 0x24bc5bd8af90b66 0xdc0c8898306a2 0x277201bc9cd0a26 0x260c01b818189ca) (w 0xdc2028180806f 0x3d8201bc9cd1306 0x1e1c5cf8ec5052a 0x35c06e87d70f6e)) (q (w 0x9244828173105e 0xfc36c866905ea 0x6c1b285db1426 0x2bc37c8bab13ee) (w 0x273450580490666 0xd444dd86490806 0x64601b84330303 0x1c441ac855713d5))) (q (q (w 0x181477f868f1426 0x1ecc3fe882b090e 0x92417a8e0f0f92 0x27dc01f80730db6) (w 0x393431383650bb6 0x12437c8b070e32 0x1b7c20183511376 0x391477f419f939a)) (q (w 0x7461248e0f0387 0x277420280d3033d 0x10cc4e680370322 0x160457c8d58806f) (w 0xaa62a88ca48323 0x10cc0cf818113b9 0x284c5798dd2833f 0x67c159c9830ece)))) (q (q (q (w 0x67e4e680370a2e 0x273401b85170565 0x167455c89ea8567 0x277446881910753) (w 0x176c01f818101b6 0x1c64159840306ca 0xdc2888517033e 0x273436f86f90866)) (q (w 0x16441d4403786a2 0xe7c6a24181939a 0x7a20c8c6db0cd2 0x27ac72785570212) (w 0x161c2c7859919a2 0x218428181911426 0x1f243c389dd1056 0x92406d8e0f02e6))) (q (q (w 0x176c01f82f50db6 0x604468871906ca 0x100c02486f90aee 0x26ec4e686df0c86) (w 0x14620c0c9f706a2 0x5ca0cfc6df0a06 0x176c069803f0492 0x1be438c851b06ca)) (q (w 0x1b5c20189bb0092 0x67c4ee801b1426 0x27dc4e686df06a2 0x22640c0c181006e) (w 0x20842c6805a8567 0xc6c10480fd13d6 0x140c199814f06d6 0x2354410435193ba)))))) (q (q (q (q (q (w 0x22bc07280f3198a 0x2bac640819f06a2 0x60415989dd0a06 0xdc4e680490df2) (w 0x3c5af811c806f 0x48e0918176823b 0x486090844b0a5d 0x121a0c0c5cf026d)) (q (w 0x3b44030838b083e 0x34c3db878702fa 0x92477f81d1105e 0xd4609884a68567) (w 0x1be42dd87ed1231 0x17c42ca84fa8753 0x299444e43e59c2e 0x1d441f243f19cb2))) (q (q (w 0x6cc1d28419174a 0x17ca1f2c22506d2 0x15dc0208a4d1fae 0x218419d8191079a) (w 0x1f243c38a211056 0xe7c08f8ed10f86 0xf945d788c311c6 0x89401b8bf50cfa)) (q (w 0xfc12482f50d66 0xda45d587190dc2 0xf9602486f50df2 0x17fc0c486a90375) (w 0x1f443ea88271022 0xf342d3811f146e 0x2ebc750875311c6 0x1bd421b89c50df2)))) (q (q (q (w 0x1acc1f280370092 0x89415982490cd2 0x1c64370803f05ea 0xda45d589ab0092) (w 0xea401b41bb8df2 0x1acc35b81bb137a 0x2eac38c89c10152 0x193431386f906d2)) (q (w 0x66e0cd81b48153 0x38c40a584b70526 0x292449a8a7d0be6 0x106c44485911786) (w 0x6d636f838b073e 0x47c34f843703a9 0x67c2d3888b113e 0x1cfc2bb85ed14ce))) (q (q (w 0x17fc21986a50d52 0x202c4158861120a 0x3b443e187c90f0e 0xbd433486d7114e) (w 0xf8c0cd41bb8492 0x16d471881b5096e 0x292449a8a7d0be6 0xe7c44485911786)) (q (w 0x12401b81bb0716 0x2eac1b2803f0dbe 0xe7c755419b8df2 0x2c3c6118889036b) (w 0xfc0cd8227043e 0x228c44d8bab06ca 0x12437c80a9113a 0x2b6a054c64d0c4e))))) (q (q (q (q (w 0x2a445089bf06d2 0x3a52054c6f907e2 0x22847cc889d10a2 0x1be405483810506) (w 0x3a54261836a8153 0xccc7cc858f15e6 0x2d0477f419b8092 0x66c3b388ac8377)) (q (w 0x2a4450889d112a 0xcec0b4833683ab 0x22ea149c333015e 0x1de41ff803f036a) (w 0xb94038838112e2 0x12d44b788711472 0x178427984b109ee 0x25c2159c9770c7a))) (q (q (w 0x94c15985f30b1a 0x38b2159c049192a 0x1c40da43a98cf6 0x29b438c896f1fea) (w 0x37ac3ab83810d66 0x25dc31e80490df2 0x6d41c043e385ca 0x25c43bc801b007e)) (q (w 0x25dc31e896f00e2 0x151c56641b585ca 0xf8c2dd8973036a 0xacc1118f0910e2) (w 0x6d61d480410092 0xe021f1c6e1179d 0x23941f2c7670036 0xe021f8c5bb0b86)))) (q (q (q (w 0xfc46f584018ece 0xf3402481b507aa 0xe046508356836b 0xf5447383cd0ece) (w 0xdc0da804912ea 0x10020dac0a903aa 0x298476844178f1e 0x26fa0f3c1e7072a)) (q (w 0x231c00d89cf1836 0x12417182f503ce 0x25d44ef87670702 0x14fc0048dc0883f) (w 0x273c09685cf0302 0x29b420f88e70036 0xe0436e87271d9a 0xd9c01f86f90ece))) (q (q (w 0x7541338975082e 0x4b601b80a9036a 0x6062c782eb0be5 0xbae2c9858f1c25) (w 0x230c0f3890113a1 0x5c457983f105c6 0x3e2c2dd85f31f1a 0x2a0436e82eb16f2)) (q (w 0x1cc437c8bd305ea 0x69c393810d0092 0x132c56f410d806e 0xd446c541e78cf6) (w 0x99c086840086a3 0x75409681b50152 0x94c53f800e821b 0x22ec7848ac90be2))))))) (q (q (q (q (q (q (w 0x20bc3c38ed1073e 0x19a431e82490bfe 0x16ec109835112ee 0x1a7c37a803712e6) (w 0x84e36c804905ea 0x22ec2f6859112e1 0x16d415943f19e12 0xace78483f10b7e)) (q (w 0x28dc2f685c311b5 0x211c28d897302e2 0x1cfc08484330aee 0x20ac430833b120a) (w 0x1f0c3e487871442 0xe7c4b88ed11756 0xbd40da86f90566 0x4b410986d90092))) (q (q (w 0x18f4334826703aa 0x25dc01b80a9021a 0x38920dac0a9021a 0xacc12485ff073e) (w 0xdc4bb86690c7a 0xbd436c81b50d4a 0x4340ea812d0092 0x1b8439941b58152)) (q (w 0x7540da803f1fea 0x5c40c041b5821a 0x3e64540897115e6 0x4b408681b51302) (w 0x2a637c80a903aa 0x3254086ce4b006d 0x4b628185870b32 0x59c07288d50855)))) (q (q (q (w 0x4b4291819f1bfe 0x25c400d89730a06 0x1b7413386f90e32 0xb1c01f412d9302) (w 0x2bc1ce82a482cf 0x75618881b58666 0x4b605487650259 0x362a109c7650151)) (q (w 0x272a093c351024e 0xda437c82831756 0x3bd45d1412d825a 0x1d940964267974a) (w 0x1d94456412d8152 0xa0e09680a90036 0x2bc2152c3650e65 0x203a159c4610b9a))) (q (q (w 0x2247dd8f551c96 0x227c4478503006e 0x225445686dd0506 0x4b4109889d025a) (w 0x4b6515803e8113 0x82c03a8ce30245 0x48e300803e80eb 0x22604487710151)) (q (w 0x2a60728149094d 0x82e01f86e114d9 0xe02109c1171b2d 0x19ec01b42838236) (w 0x1cc3218b38858f 0xd464d789cf13be 0xd4430d8dc1006d 0x11a421984d309aa))))) (q (q (q (q (w 0x13f436385030a36 0x129c47e80fd0d86 0x22402486f9088a 0xb2c13943f18da6) (w 0xdc33d87550c4a 0x141428d843f001e 0x23f407e86c30d8e 0xfc402483330df2)) (q (w 0x350a165c6d3094e 0x26e42a684e700e6 0x198c5a7876513b6 0x2e2c3a6862487e3) (w 0xa0a20bc6f915e2 0x3d5420b83f187e2 0x3ec21984410d9a 0x353c484831d0642))) (q (q (w 0xb2c00480890092 0x1be438c83650c4e 0x273a20bc0370dc2 0x1c641b2897507ca) (w 0x105c28186e10df2 0x360c00d831a882f 0x1c641b28417083f 0x105e37080890df2)) (q (w 0x224292831b0505 0x1b8437c871906ca 0x1c643a0836507e2 0x3ec21984410976) (w 0x1b043638d4f1212 0x12437c8627082e 0xb2c00486e10112 0x105e1b2841e87e3)))) (q (q (q (w 0xfc637083f1160d 0x144c1a884171ba9 0x1b8404480490866 0x1b2c23384450012) (w 0xd4616583f109fa 0xc8420f824f0505 0x22437c871906ca 0xd461a8851b0dc2)) (q (w 0x277c154855116ed 0x107a20bc9af139e 0x12437c84171ade 0xfc423384450112) (w 0x34c48484330596 0xb2e37083510a3a 0x25bc55d8bbf1671 0x25bc518887086a3))) (q (q (w 0x2e446fe8b6687e3 0x105e16586e1093a 0x17cc2d381e1145d 0x36464a441f8bd2) (w 0x108e47e80fd0a0a 0x20f41f88c930d25 0xaa445d879503ee 0x21c406980fb05ca)) (q (w 0x138466484f70a36 0x13f4282841f192a 0x1bd421180730d86 0xfc64b78551022e) (w 0x107c15486a917b1 0x14742198cc901a6 0x45c2a883f11212 0x25bc03989770dea)))))) (q (q (q (q (q (w 0x16ec16e43f18846 0x19a421183f112e6 0x12437c89770dae 0x53c0cd83810366) (w 0x1431385d90112 0xb7620b82cb0dc2 0x10021f8c2b507e9 0x66c16583f58bb2)) (q (w 0xb741658089029e 0xfc105803706ca 0x66e01f86e10e66 0x137c05080a70451) (w 0x7641fe40a78be2 0x79c268860900b2 0xe141c186c10bce 0x28941d48753014e))) (q (q (w 0xccc37c8465006e 0xb1c044814f0092 0x15443548bca80b3 0xd445df86d70cd2) (w 0x1d9c4bb896f12e6 0x9cc0528625088a 0xf1c23682a70fba 0x10cc0168033065e)) (q (w 0x2c6c1c286c10d8a 0x2e441d487531b62 0x22402483330df2 0x189c2ec83810366) (w 0x129c07e82c7160e 0xb601b86e105e2 0x16401685bf006d 0x163c2c8858d0b02)))) (q (q (q (w 0x54527402d85e2 0xcc5a9802c8067 0x35bc2c6858105e2 0x273a016c6e10df2) (w 0x1b8415240598636 0x7666c18282814b 0x16401985030219 0x76400d85870b32)) (q (w 0x224052802d05e2 0xb601f820b0336 0x1660168d69137d 0x176401683e512e1) (w 0xbac5bc40a580b2 0xfd4086c5bb0ce6 0xca0cdc3dd0df2 0x7662ca860b0b0a))) (q (q (w 0xca0cdc1b30335 0x8740a540338032 0x26f40cd80368297 0xb405289710dc2) (w 0x1b841528059007e 0x155c4d5402d807e 0x111c50e80bc80b3 0x159401940a58b56)) (q (w 0x1c9c36e8f550e8a 0x162c2cf8032817b 0x2dc43e282ba8337 0x1e5c0af406980d2) (w 0x1cc0f9420b8faa 0x1a606e806883e7 0x44e089825f168d 0x26f412fccb1006d))))) (q (q (q (q (w 0x43c4718d690036 0x177a139c0890092 0x208c24c84c90afe 0x350c3cc8453086a) (w 0x9cc03983c30f52 0x1ddc3be88190fee 0x1a40f980d70226 0xbd419980af0c0e)) (q (w 0xb400d87310092 0x18ec273819d0112 0x383c0a8833c80d3 0x1ebc3d68ac51442) (w 0x44e03982f516e6 0x238a0a8cf691c1d 0x8140f7897104be 0x22400d89bd00d2))) (q (q (w 0x1a47cc89aa80d3 0x1a47cc805880d3 0xdac38c40698112 0x53c02483330df2) (w 0x1b74016830b0112 0x93c07c8d9a84e7 0xee453685231c76 0xa96139859d0dba)) (q (w 0x1a2153c36b1561 0x97c4584069854a 0x7bc0fd8b4f118a 0xca12fc0890036) (w 0x3eec152c5870b32 0xdc15dc1b307ba 0x7ca165c6dd058f 0xb2c4d681b70aae)))) (q (q (q (w 0x12417a840314da 0xc2c00d86dd0e62 0x97c044814f005a 0x7ca0dbc27300d2) (w 0xbd453689ab00b2 0xc2c18486dd0092 0x6dc46181fb005a 0x17ca02cc08900d2)) (q (w 0x89c0d485d115f6 0xc247e68f6480d3 0x2b1470780d301b6 0xe6475587af0716) (w 0x9240348877185a 0x189c4d5827300e6 0x26fc33981ab1f32 0x6c02482f5137a))) (q (q (w 0x164044802d0616 0x214416389ce80d3 0x1b7437c8a8114da 0x16403482730036) (w 0x1b7416389d080b3 0x1644e082730036 0x1646c1811a80b3 0x6ae3b289be80d3)) (q (w 0x29b436f80591396 0x25c402c83f4836f 0x12419982a7036e 0xb41858089029e) (w 0x87c0ec8a9c84bf 0x15dc1138a9c84e7 0x18f41cc819110ee 0x1ecc01b85470492)))))))) (q (q (q (q (q (q (q (w 0x1e1c43087c91056 0x12401682f50bd6 0x1640db801d0112 0x230c2a389c104be) (w 0x35ec22b803704e6 0x29b40f885470d6a 0xccc37c81b704be 0x5420dbc64d0092)) (q (w 0xcf2033c0dd00ce 0xbd43eb878703aa 0x1645b741d58db2 0x2240db8fb483e3) (w 0x1be46e0800484bf 0x1b0c35b8037036e 0x4dc459853f0012 0x42408788e30b7a))) (q (q (w 0x4de48680490112 0x192412485770321 0x238c2de85ed1382 0x4dc0ac81e103c6) (w 0x97c4df89bd1356 0x1e1c415879710c2 0xe042f587c90f96 0x16402482f503e2)) (q (w 0xb404480db036e 0x16042c68d56826f 0x195c5c48b7b1b52 0x1b7c0d981b70df2) (w 0xda0f8c50315f2 0x7c60f8825f8b76 0x23940f1807302b1 0x36c02485c30426)))) (q (q (q (w 0x6dc4d6802d0112 0x7c43e58797006e 0x22402482f50bd6 0x17b2139c137005a) (w 0xe642bb8879044e 0x36dc1b589d10322 0xdc0028ae50c4e 0x53c19981f104e6)) (q (w 0x1ecc09b86df0616 0x1e1c43087c91056 0x12401682f50bd6 0x15dc0cf40058112) (w 0x9240e881910866 0x21843e4882b01b6 0xb417a85eb0f0e 0xe0431d80890092))) (q (q (w 0x277c0db89af00b2 0xe0409b8005139e 0x3404221400580b2 0xbd40f989f4826f) (w 0x7ec01680db0092 0x6dc3b289b90aae 0x16002808900b2 0x45472782b30285)) (q (w 0xccc37c800b0012 0x1b7c044814f0092 0x7bc0f941158a06 0x39c40d813d11e2) (w 0xbd44fa8d4f01a6 0x26e42ab8049005a 0x1b7c0448059036e 0x233c4e581150a06))))) (q (q (q (q (w 0x1cc0a8413d80b2 0x143b2813c82a3 0xdc1ee8032827b 0x10cc2f1819f0b36) (w 0x34c07381d110ae 0x140c08a8d4f1576 0x26fc46389df0dbe 0xb417a830b029e)) (q (w 0xe040db80890092 0x97c345411580b2 0xf7401b419183b2 0x7c446141918322) (w 0x28b408ac1150322 0x1a40f880590702 0x4f408a80590702 0x352c43e4069800a))) (q (q (w 0x52c0698879022b 0x33242f180150a36 0x2f0c185814f1076 0x47209ec9d10b22) (w 0x4f46ff80f90a0a 0x189c6db89d10cd2 0x164453285f314fa 0x22401686f90dbe)) (q (w 0x87c02c89db036e 0x26f40028069118a 0x1640b7400580d2 0x3652002c069000a) (w 0x1a400289cf00b2 0x2fc0df8186800b 0x91c00188dd0a02 0x1efc3c1879b02e6)))) (q (q (q (w 0x154419980af0f76 0xcf412d8e7d1016 0xbd408b86f51442 0x36c7b485ea80d3) (w 0x5ce2da8032827b 0x52e0a585ed14fa 0x5120c3c4b10065 0x23041e680db073e)) (q (w 0x1b645d985910752 0x34c6a587ae8323 0x12c443a851b0732 0x29f42da80331616) (w 0x9240c885f30bda 0x26ac4d88abb165a 0x53c4d7896f049a 0x6dc0448049005a))) (q (q (w 0xdc3b38765000a 0x17b427b81728323 0x1a20e8c2270be6 0xe4439d8d4b13de) (w 0x1e445628195073a 0x4f436c8aa90f26 0xbd408b855100e6 0x14140c3841e80d3)) (q (w 0x34c28d851d09fa 0x1bd40e8807300d2 0xea2034c551022e 0xdac0348a7d081e) (w 0x1a60a7830b0666 0x1cc2f583291161 0x1f542788ac50f2e 0x103c73e85f10fa2)))))) (q (q (q (q (q (w 0x16fc1d483cd07de 0x16442c685810066 0x2eac313836b00d2 0xccc37c86df14ca) (w 0xb417a830b029e 0x154401b81b70092 0x1a604480050322 0x1cc51181eb10ed)) (q (w 0x45c0f384f104b2 0x238c1e685bf0aa2 0x1d9c4b883a907de 0x25c410f85f1027b) (w 0x127425285bf0b4a 0x1d9c02480590df2 0x2240028191006e 0x5444e0418780d2))) (q (q (w 0x61c0ec830903a3 0x12408b82f50616 0x140c88551005a 0x7420c3c0690112) (w 0x7462a8811705ea 0xcc39f84b71e95 0x111c770855d0abe 0x398c29984e1027a)) (q (w 0x17fc2d386a50d52 0x204c41788610312 0x1cc12481d51002 0x27044e2821f0cd2) (w 0x34c06b80dd0612 0x2bc55d897103a2 0x45c37a830b0666 0x61c2a887670db2)))) (q (q (q (w 0x6dc04480490df2 0x64401b802d000a 0x44c5a3406980d2 0x20142af873f036a) (w 0x15bc2998777088e 0x17fc21a86a50d52 0x20bc4308189120a 0x92406b81d51026)) (q (w 0x2bc334815100ce 0x45c37a82f50666 0x44e32485510db2 0x64403489e313be) (w 0x224024802d0eca 0x209c4124069800a 0x3b8433584350ff6 0x2e7c1be8777100a))) (q (q (w 0xccc0578a211016 0x18ec05284e70dea 0xe2c66983d6814b 0x1f0c2438ff305b2) (w 0xdc05287910f5a 0x7a44c080d7119e 0x1dc40a880670492 0x155c4fa86db00e6)) (q (w 0x1a41c089b9140e 0x6dc02c802d05ea 0x1240448005022e 0x2a747d681d8800b) (w 0x29fc1a08b30805b 0xde2dd89290256 0x1acc3428f0f020d 0x17c410c85a48093))))) (q (q (q (q (w 0x166252849d0bd2 0x2c82033c0051385 0x167470e406984c2 0x296380838c8113) (w 0x161c37180c30a39 0xec401f41078e52 0x61e1b2803e827b 0x6460028b2915e1)) (q (w 0x19120dacf111cf5 0x1f820dbc6fb0a06 0x16d41c641d18942 0x319a0eac0050dee) (w 0x16ec51441e7879a 0x7c635b86b31982 0x32320fdc779007d 0x161c0e8424d8c52))) (q (q (w 0x286426a8b0c83a3 0xfa12fc7010b96 0x1b0c28f427398e6 0x1bbc43942a78d66) (w 0xb1e35987f28567 0xfa0e9c45503a5 0x35b416242cb81f6 0x17142a042dd8452)) (q (w 0xc0c01f42eb894a 0xc261b08ae08607 0x36205cc0fb0171 0xd8c01f40d981e6) (w 0xc6e53f829081f7 0xca606380c11831 0xfa1a0c367007d 0xcac01f432d865a)))) (q (q (q (w 0xd461ad803e8657 0xfa1adc3af007d 0xcbc01f40f581ea 0xc9e193803e865f) (w 0xfa07fc30b01fd 0x3a401f40f781ee 0x3c6078803e81d3 0xfa190c321007d)) (q (w 0x1b9c01f40fd81fa 0xbfe17f803e86c7 0xfa18ec31d007d 0xc2c1b743018602) (w 0xd9e18583c486cb 0xfa1b5c3bf007d 0x2a5401f436f94d2 0xe0e185838686fb))) (q (q (w 0xfa1c2cb49007d 0x300401f4387971a 0xe461de803e871b 0xfa1cecb45007d) (w 0x2e8c01f43af984a 0xef618583c88763 0xfa1dfc91f007d 0x262c01f43c38eb6)) (q (w 0xf1e676803e878b 0xfa178c2f1007d 0x291401f43c98c22 0xf96531803e87af) (w 0xfa1faccf9007d 0x2bb401f44179776 0x108e678803e883f 0xfa21bce01007d))))))) (q (q (q (q (q (q (w 0x381401f443f9556 0x113e5da803e8897 0xfa229c763007d 0x1dfc01f44559956) (w 0x11866bb803e88af 0xfa232c7bd007d 0x241c01f446799ae 0x38e071803e88d3)) (q (w 0x40a236cccb007d 0x39b401f41038616 0x11ee6f9803e88e7 0x39ba244cec3007d) (w 0x197401f44938616 0x125e76f803e892b 0xfa24cc78b007d 0xcc401f44a39e1a))) (q (q (w 0x12b653d803e8663 0xfa25ac30b1f1d 0x3c5401f44b79bbe 0x1326613803e8987) (w 0xdca11ec23d007d 0x3b2c01f43738616 0x13664f2803e899f 0xfa26fc6d3007d)) (q (w 0x35c401f44e39212 0x826104803e89cb 0xfa275caa5007d 0xc2c1ac44f5928e) (w 0xc2e185840886b3 0xfa0c6c18d007d 0x80401f42038406 0xd361a6803e8403)))) (q (q (q (w 0xfa010c021007d 0xbdc01f402f805e 0x946128803e85ef 0xfa0aec15d007d) (w 0xf8c01f42cd859a 0x99e133803e87c7 0xfa03ac075007d 0x2e401f44099976)) (q (w 0x2e603389c8807f 0x9da284c241065d 0x1bc3834277983e 0x16242cd803280df) (w 0x33c6bf86cc8a17 0xe9c16a81d70706 0x3d5420a83b91876 0x3d745b080eb1a6e))) (q (q (w 0xcf41fd88e50212 0xbd41af89111a5e 0xcfc13086f3030e 0x1e7400289d30806) (w 0x277439383190e16 0x33c14f89d0819f 0x274c201833f030e 0x26d44e840cf800a)) (q (w 0x1f2441580cf13b6 0x3ae00289d3030e 0xcf2013c0270f59 0x3747d541d78416) (w 0x19e403189d08417 0x275464582db0f76 0x144e982ed131a 0x276c36c82950416))))) (q (q (q (q (w 0x61c17a80eb019e 0x2742031c403067e 0x144e9806304f2 0x36dc201833f030e) (w 0x2eac4de4063830e 0x16fc1f48992819f 0x61c7a7889281d7 0x19a43b3889502da)) (q (w 0x22945798bab115a 0x227437b88a3000a 0x103c16e420b9156 0x24a41a28a42852b) (w 0x1446f82d59d16 0x2f216dc6f71502 0x29cc74c85bf0fe2 0xf5400289d305c6))) (q (q (w 0x7457988de85bb 0x13542cb829485db 0x2de424e84ed11da 0x16ec49480370256) (w 0x2bcc16d82ed1d16 0x1bdc00e86dd1502 0x24b214ac1b3000a 0xdc2dd82c50012)) (q (w 0x24a426a84ed093a 0x272201bce8b0256 0xa5614a8a0f15e6 0xaf614a87310579) (w 0x1d5c1cf80db03cd 0x2594358836313b2 0x20cc240851d09b6 0x146c2f4872d0a0a)))) (q (q (q (w 0x24d44668aa3131e 0x21a0f3c2c31e5a 0x6541ed87cb0f0a 0x21e1cf80db028a) (w 0x27f436285090c5d 0xe620a2c3a90eae 0x104415a82410376 0x2ff41728145142a)) (q (w 0x267c50180870862 0x131c4f986690dae 0x21e1138883015a 0x1cfc1c5839f078d) (w 0x27f423c882b10be 0xfa476c83a90e42 0x145404a808712ca 0x23343348433087a))) (q (q (w 0x17c41138cb50aee 0x79c17e89d909da 0x3cb449a89f30dae 0x123a043c7310586) (w 0x1d4c26a867b0c9e 0x17dc0d98087054e 0x23bc0f384ed0e62 0x3cb44f986d71e36)) (q (w 0x1b475140878586 0x11e441787b705ca 0x27f44b284330c52 0x1af437f87030a3e) (w 0x89c44180870d62 0x23bc0f384ed0be2 0x1b5c33482bd1e36 0xa541058f2d13e6)))))) (q (q (q (q (q (w 0x17c25340878586 0x65c21e848d01a2 0x1cbc15384d509ba 0x23d43ac86c30d8a) (w 0x14056840f04ea 0x17c437b8a651756 0x16fc65a859109da 0x34616181d50066)) (q (w 0x51639783010d99 0x29c05086810391 0x5140cb8457094e 0x10f42888483091a) (w 0x17c465a85910452 0x129a050c5bf09da 0x1354693849100ee 0x36c410480a7944e))) (q (q (w 0x34471c82290142 0x2eac36f8005028e 0x17c40db86f714ca 0x16fc65a859109da) (w 0x28616181d50066 0x25e2068c76710e1 0x51617287671a82 0x5140ddc76712ed)) (q (w 0x124403083a301a2 0x36c4513867709aa 0x1bdc5328627000a 0x75401985bf09da) (w 0x9340dd40618586 0x98413f87af104e 0x6ee3b38978828b 0x12bc03681450745)))) (q (q (q (w 0x18421980d10376 0x35fc050821515fe 0x1bdc5328627000a 0xcc2df84ed0be2) (w 0xfc2030c2c303aa 0x10f43408095160a 0x3afc1fc82a70eb2 0x1bdc0d9822905de)) (q (w 0x32d42c884ed0be2 0xb0c0ea80330b7e 0x20a204ac4c90736 0x1d9c4bb86690492) (w 0x72a050c3eb073e 0x3dcc3ab40d19c8a 0x10cc28880a10e42 0x29a050c5771afe))) (q (q (w 0x2540508db10a0e 0x1841cd84c906ce 0x16fc2768cb50b22 0x75453280330c4e) (w 0x1437b86df1756 0x82c16185f7010e 0x29d2030c2950e62 0x184516408789da)) (q (w 0x92408a4095852a 0x29e2b581968143 0x17c40438d550149 0x1d2c50240a58b76) (w 0x140c75d89a90182 0x45642385bb0e02 0x33020a2c22508e5 0x39c24f41978a06))))) (q (q (q (q (w 0x2d7401441bb9c3a 0x260a0e4c5030876 0x23fc0e4849f0652 0x72628182c31a76) (w 0x11dc0f3cc4b1421 0x1acc5de843b16ba 0x37f2105c503150a 0x9365de82418d66)) (q (w 0xe6c2818a111342 0x129c1268a1284eb 0x140c69d82750ebe 0x2edc043424d8202) (w 0x82c09c42759cf6 0x2842105c24d002e 0x10ec0e48b5d18a6 0x382409c85bb08ee))) (q (q (w 0x4e61058503002e 0x34ec014c029094d 0x140c21d8b5d0272 0x13e411485ec8393) (w 0x39dc00785b30bd2 0x1c2432283f70116 0x129c0e4820b0a06 0x22e09c85031a76)) (q (w 0x2edc083875f13fd 0x2dec4fe850300b6 0x4e66aa85b3123a 0x355409c87011401) (w 0x65c57c8a008273 0x7c450041c98a06 0x82e2818a850d62 0x4e60e481390065)))) (q (q (q (w 0x13425341c98416 0x116c13a80c10922 0x2a1435881c91a36 0x4e4279843b0586) (w 0x36246ed41398a06 0x30401441c988ba 0x1ac40e48b5d0586 0x13cc21d8503150a)) (q (w 0xa442381e68053 0x10ec2818b5d08ee 0x37f4454800e8053 0x19145c48373038e) (w 0x62007c0290a06 0x290c29f80170186 0x1aec6fe837301fe 0x30e01485030d62))) (q (q (w 0x50c1b883b50a85 0x15d20e3c64500b6 0x290c14b84a90b66 0x71c35d81430856) (w 0x290c54f80148287 0x1d240f341c988ba 0x64c146837f0d5e 0x15d422880328327)) (q (w 0x50c0e4853b0326 0x1bec3808dfd0a32 0x140c0e386b10d76 0x2612045c0290116) (w 0x290c00c85b30186 0xa400884df0182 0x1ac46fe84a68187 0x30c0458a8b0a06))))))))) (q (q (q (q (q (q (q (q (w 0x2a2c23084a68287 0x64c00785ec8327 0x30c04585bd0286 0x22e02d84a6801f) (w 0x39473b80290a06 0x10ac09881c88187 0x11c06186b10a32 0x140c0a78e7701ca)) (q (w 0x1e02061c0290272 0x72429d8a11126a 0x3c37d87010052 0x39c70e84a70186) (w 0x39c04580c3001e 0x140c061800f1c3a 0xf2c28d400f8052 0x3c28e86b100b6))) (q (q (w 0x15d2045c0290a06 0x642d989850192 0x1ac435986450116 0x140c014800f0a3a) (w 0x6dc0cb81e6801f 0x16342c0858f0066 0x164c262400f801e 0x1aac5e340198b06)) (q (w 0x212c3eb8ad90672 0x17143a9402990aa 0x3252045c7010e5a 0xcb2061c58d0b02) (w 0x269a064c6b10d7e 0x13b402c40e78b76 0x984379802880b3 0xf3477d860e8053)))) (q (q (q (w 0xa6425802915b2 0x29f209cc0fb04cd 0x50e24e84a50b4a 0x16ec14884b31c2d) (w 0x6de36e8a588327 0x18e0318369113d 0xe5c46280cb13b5 0x199c7f9838b072a)) (q (w 0xb9a065cf4f0c56 0x1e340b741c7973a 0x144e980cb12b2 0x32e4ec840313a2) (w 0x27640658341038d 0x18c18c80ce8197 0x32c0b7c973019f 0x1dc44e740cb93b2))) (q (q (w 0xf140be41c78196 0x7261f186bf173a 0x5be4ec81c702dd 0x12cc2d141c7816a) (w 0x82e277845883cf 0x1244152856503cd 0x4c422e81d30a7e 0x84c4ac407980f2)) (q (w 0xec45641d396c6 0x82e03b820a8077 0x562126c7651205 0x9d608b82611a42) (w 0x3c6214acf2d0be1 0x166c6c742978e4e 0xad604385e8854f 0x3e0215ec6f716f1))))) (q (q (q (q (w 0x6be14b81af0926 0x14f42f48bc50bad 0x69c15a42978d86 0x2abc50b42b58b76) (w 0x19ec01942c59c3e 0xad409580370b26 0x1f5c13e42db801e 0xacc5cb885503c6)) (q (w 0xbd40878e1f058a 0x19cc16d89cc84fb 0xb160a78333001e 0xbb6162801b13b9) (w 0x237c2c787e715cd 0xbbe57281a7010e 0x1af428381b5085d 0x225c1618a850616))) (q (q (w 0x30ec0d380ad131e 0x2b9c6f083e51f76 0x1c9c4e489270b1e 0x53c3ce82ef0f3a) (w 0x6d616282ed06a6 0xb0e44e8225076d 0x6c44f8acf07a1 0xb0e20185d90586)) (q (w 0xb0c082867305b5 0x2b540e88cd08587 0x2f5c4e6858f0dc6 0x6d416188af044a) (w 0x2c4c341b58666 0x29dc3618ab68017 0x163c371849d036a 0xd4a161c89d03a3)))) (q (q (q (w 0x2822162c2c3020a 0xb0c3ce89c906d2 0x26aa161c1d1058a 0x7444e042c582ca) (w 0x74413c80b885b7 0xbb6161810f05b6 0x7f408483cd1c69 0x2e4471821504f2)) (q (w 0x7f60e882db05da 0x383c16c8b2b1cc1 0x238c1b28073090e 0x1c2c0a782f50666) (w 0x1e1c3db81d1121a 0x1bbc31f805310aa 0x3982029c2c303fa 0x14c13e80d30742))) (q (q (w 0x1bbc20187310c7e 0x7f4161855b0daa 0x7444e081d1138a 0x14e0da81d11356) (w 0x197a0e8c0050775 0x9f632581fd836a 0x7f40da81d11ed5 0x285465141d184fa)) (q (w 0x69c4e641fd8b76 0x2db45cb41a79c26 0x318c32c838b115e 0x26a433980d30066) (w 0xbd40da8eb90a06 0xd4c37781d100a6 0x27640318e9483a3 0x23a213ec1d10036)))))) (q (q (q (q (q (w 0x9f4281885118c6 0x1c520e8c1b503a2 0x1b7413ec6fb0ca2 0x7f44e642c3800a) (w 0x14c57d81a70d9e 0x74446f81d10366 0x14c08288de80a7 0x6d402982250302)) (q (w 0xe4407a8a8e80a7 0x3ec24a83310832 0x14c138822504ca 0x238c0f18fcc8303) (w 0x5844e68cb114b2 0x26ac7288a9b00e6 0x69e13884e5113a 0x1e5c4298c0b0e1d))) (q (q (w 0x1bbc4d58e51034e 0x27246288181113a 0x6d402988df09ca 0x238c65889cc834f) (w 0x227446f81a7021e 0x2b9c4ee41a78302 0x69c00d805304e2 0x137c02d842a836b)) (q (w 0x6d475c8ebb0cb2 0x10fc35d86c30366 0x14c13881a70b1e 0x240058a5a80a7) (w 0x2384320886a80b7 0x11ba0d3c6ef0566 0x163c00d89d9000a 0x26f40b280b8836b)))) (q (q (q (w 0x6d623881b5113a 0x32e0da801b0195 0x32e065801b0169 0x1c9c7c084930e89) (w 0x7f61ec8a36836b 0x36d438183f31eb5 0x1d0c65487448567 0xd145138a3c85b7)) (q (w 0xbb6002848b0b76 0xbb41a28b311b09 0x1682176c0050916 0x3642177c49d094a) (w 0x6bc60142fd819e 0x26f4579858f15ce 0x33c36e80051222 0x132417e89cf0dfa))) (q (q (w 0xb720d7c9dd0e4e 0x274447281d303da 0x1b7448882bd0b86 0x2774385816f113e) (w 0x6bc4ac80cf12e6 0xb7628786cc83db 0x7b60f6858f1379 0xd2c13d8b01167d)) (q (w 0x5bc44f86dd13a2 0x9844ee87270e16 0x33c4b9800513a6 0x7b44e781af12b2) (w 0x254422e8dda819f 0xf241eb800f0856 0xe3411e80fb096e 0x1d5c4f541af8a06))))) (q (q (q (q (w 0x9c420685a30aca 0x33bc1be82030192 0x2d2c01c843702fa 0xd8c07d8d4f0012) (w 0xe3425c850301ea 0xe60e381af08ca 0x159425682710b45 0x8940288d511bb6)) (q (w 0x4c46e78179138e 0xe3425c80f501f6 0xe44df405188ca 0x16ec20b8756835f) (w 0xac10180c9139a 0x3c40d7822502fa 0xe40e380fb001a 0x89407184a6801b))) (q (q (w 0x4f4193402b81f6 0x2a6c138832a81c7 0xc6380803081e3 0x71c01c802b137d) (w 0x12fc543400d801a 0xae54d827107ca 0x5ec6a885bb1399 0x3409881af044a)) (q (w 0x360e380fb0072 0x3201cc0471239 0xd6c12840478ec2 0x71c02889cc82fb) (w 0x114c01a8326835f 0x63413880fb035e 0x1440b341af808e 0x49a028c0fb01ea)))) (q (q (q (w 0x73c6518a4b02fa 0x22fc17780331e5e 0x6bc38083e50056 0x2a6c138826500a2) (w 0x71c07d8047031a 0x632023c00d0bb2 0x3600682710eca 0x48c00680511391)) (q (w 0x133a006c1c7008e 0x1b141954047806a 0x1d7c0c640518d66 0x3c607d80f102cf) (w 0x5f635c80fb15c9 0x279c0d7c24d0019 0x133c11c849702fa 0x4b426c89c882fb))) (q (q (w 0x59a096c0fb02fa 0x4b407886b9059a 0x2722023c04701f6 0x3c6138818d0ebe) (w 0x51402384a70792 0x72407d82251b9e 0x722096c22501f6 0x2a3a0a2c22501f6)) (q (w 0xd6c07d803508aa 0xf0c00b81390762 0x11c0068525029a 0x89407d81771b9e) (w 0x11a00bc0fb00ea 0x20a03ac14501e2 0x3ec67782011b9e 0x4b400b8075044a))))))) (q (q (q (q (q (q (w 0x1d65ce8ae4802f 0x8f4486408381f6 0x9c40d5818c81e3 0x4e61308696825b) (w 0x516023827102cd 0x7ec0a2876513cd 0x5c138818d025a 0xde44e44017808e)) (q (w 0x632096c017029e 0x4b402382710ec2 0x6bc096c1fb137e 0x51409689e7028a) (w 0x3ec0ae8cee825b 0x5c092812f094e 0x89407d8177025a 0xae424c89cd025a))) (q (q (w 0x4b411280f10862 0x3ec023801705fe 0x3d424c89cc802f 0x11e00b82250c0e) (w 0x11c4ab818102cd 0x2732023c01701ea 0x11c07a8a9900ea 0x2732023c0fb002e)) (q (w 0x1d600b80f50106 0x5c03a875f1531 0x3cbc1df8a2880eb 0xf94393802b05de) (w 0x3ec03a818d04e2 0x11c30380f5157a 0x5c07a89cd002e 0x2e400d8166808f)))) (q (q (q (w 0x3400b80f5008e 0x5e3348f4e801b 0xa3c05d84d10155 0x1ec110828905d2) (w 0xda442e83de808f 0x272c36f817e80eb 0x317c3a0407b86d2 0x1d400d816e8107)) (q (w 0x65203ac07b0e16 0x5c4e0407b81a6 0x2e41a489570157 0x3c603a870b001a) (w 0x256c07dc67513bd 0x9247f88486825b 0x5360778734828b 0x8341cf807b02ed))) (q (q (w 0x47c4e388f311a2 0xbd4130833d0212 0x28043788075001a 0x3c436f8ae5000a) (w 0x2c8c3e487d306d2 0xda407886df15ca 0x1d44da89f680f7 0x2b940028a01001a)) (q (w 0x20ac1b480f10dbe 0x1b7c726407580f6 0x3c4385807502de 0x28443b589ea80eb) (w 0x1dac4ad407b80ea 0x1c045c58b5912ca 0xe4216813100ea 0x5ec112807b029e))))) (q (q (q (q (w 0x53c01c842d0262 0x135c21640399b7e 0x52401c407b908a 0x4b201ccdbf00f6) (w 0x27a44f08c07073e 0x89400683330ed6 0x3c61cf867480f7 0x23344fe89f3141e)) (q (w 0xe403a86e300f6 0x5ec4e38149001a 0x19d44f9407b8262 0xe7c03a89fd001a) (w 0x5244e388cd001a 0x4b609880750072 0x28ea0aec4a10881 0x5742ea80150976))) (q (q (w 0x4b45078fcb0a32 0x5ec1128a5509a6 0x4b603a807b0262 0x1d40968ce51bb5) (w 0x28f4508412d8262 0x4b60988075025a 0x27ac5ab8d9b0e81 0x5ec51e81f5044a)) (q (w 0x1ec28c812d0262 0x59e3b5812c82bb 0x8940bbc75f13d1 0x28ea0bec13102f6) (w 0x172c6ee89951f9e 0x8940be89eb0536 0x1ec0b3813102f6 0x161c00a4167825a)))) (q (q (q (w 0x38540ae82570b32 0x8940968167147a 0x1d0200ac13102f6 0x7fc333843300f2) (w 0xbd450089f70756 0x340698225138e 0x2a9c4b68ddb0e02 0x5ec0bc80131b7e)) (q (w 0x1c0411282570262 0x4c6df8aa71bb6 0x1c04508813102f6 0x1ec00a8aa71bb6) (w 0x1d400981310292 0x3b02009c0391b7e 0x41c262401586ba 0xe622e850308ee))) (q (q (w 0x1bcc69e800513a5 0xd4457240798666 0x172c019407b86c6 0x8540c541078b8a) (w 0x1e637a8078825b 0x11ea0aec01b019d 0xd8c17b4167801a 0x5f63b5824c82f3)) (q (w 0x9b20bfc0051d39 0x142454181800a 0x6363778a348317 0x4720d7c701039d) (w 0xd8c204411d81f2 0x73e38082ea8393 0x2da20f6c6dd0579 0x1459e41fb8dde)))))) (q (q (q (q (q (w 0x1962a880648403 0xb82101c21b0c45 0x3c0c8420d8ab6 0x49e0d981268323) (w 0x11a10dc6fd0611 0x31c06240478012 0x2661688098818b 0x122063c21d0295)) (q (w 0x285401840498d62 0x52e37182ba8063 0x20a04ac70b0129 0x91c00140838dc6) (w 0x88600783588007 0x2e6211cc6bb052d 0x14211ec33315c6 0x1b14359839d0146))) (q (q (w 0x16ec0f2865680a3 0x28e00785030e02 0x79608881e311d5 0x214c387835318b1) (w 0x156c3238797049b 0x932128c6ed0a4a 0x156c37685250c8e 0x54c5ff82c6849b)) (q (w 0x1e5c094415381a6 0xc52094c6ed0f22 0x7e06e815f003e 0x281c226838913e9) (w 0xa8c4fa425793b6 0x95c13483770f76 0x209c3eb8a070622 0x13fc354852f109a)))) (q (q (q (w 0x1c3d287770a62 0x28cc00f838f1346 0x1e1c36a884b1016 0x4a43768e4710aa) (w 0x1e5a889db0aa6 0x25e200fc363065d 0x4a600288a500ea 0x27640d184490645)) (q (w 0x12c05b4257936e 0xcd43ab404b8176 0xb2c07140b78eb2 0x233c1fa8d8e8177) (w 0x22140f081e301a6 0x43c4858cff02be 0x4bc25340e38dde 0x129a097ce9302f6))) (q (q (w 0x2832027c12f009e 0x1e9c08c800100d6 0xaac07084a68003 0xd7410b8621107e) (w 0x1604019406b8266 0x466080889281c3 0x4be06b82f90629 0x215a0bdcda11bb9)) (q (w 0x6ea104c4610412 0x15146ee8afd0b36 0x6ee0cb8915055e 0x63a10bcb5f1c39) (w 0x65c10b8da10b12 0x1d7c23b89e8831f 0x65c0c782659bba 0x156c4df89cf135e))))) (q (q (q (q (w 0x3772134c9150aa6 0x63e48a818f032e 0x63c136c35702ed 0x9a445080ef15fa) (w 0x19dc1e68fa0831f 0x18d4130808b0eae 0x42409989e112b6 0x1714396844508b6)) (q (w 0x22e3808da10536 0x5da0c7c18f137d 0x26fc02189cf1836 0x10e13488a1031e) (w 0x286426a8dc5171d 0x63e03a89750b96 0x11ac5e486b90e31 0x1409983610a86))) (q (q (w 0x2cfc4ef42698dee 0x98458c87d30f66 0xf54091800513c2 0x25d40c7826912b6) (w 0x48e51f88e700ea 0x48c0c7c503137d 0x256a091c04313ce 0x85c4df426986c2)) (q (w 0x26fa10bc18f1982 0x150c6ee8aa71596 0x330410b89510536 0x279c37b8915031e) (w 0x277a091c0430246 0x172c0cd418f84f2 0xe040db89df14e6 0x55c20387670716)))) (q (q (q (w 0x28843d987e304fe 0x98445083370fa6 0xb8c00289e10c66 0x10c4f381230212) (w 0x239c0dd89be82af 0x13920abc15707aa 0x55c4ba89df04f2 0x10c4f3800513c2)) (q (w 0x330457b41578212 0x1adc35c8b5b17e2 0x6ee0028b0306be 0x37aa10bc78f171d) (w 0x1bdc36e87270a72 0x85c1a28343171e 0x6ec4ba80051afe 0x10c4f3815712b6))) (q (q (w 0x6ec10b897482af 0x19a47a7844e8513 0x277c4f4828912b6 0xa2600289e10f1e) (w 0x19a44738cb10701 0x98414f8f4f1a5e 0x256c17a89df0de6 0x144f0835f030e)) (q (w 0xf04159819a851f 0x42a14bca870d4e 0x1e1c140812f02aa 0x20bc131825d0f6e) (w 0x199c1258df51726 0x1d9c1c086dd052e 0x277c2fa82490db6 0x18cc4f189151322)))))))) (q (q (q (q (q (q (w 0x10c4f3800513c2 0xa3c71c897505c6 0x48c45081570512 0x46a085c04313ce) (w 0x48c4508289051e 0x66a097c04313ce 0xdac0db8f55050e 0x2454085812f0702)) (q (w 0x55c14d804313ce 0x13140ba8ddc8217 0x2c72097c29b122a 0x12f4179895b0e9e) (w 0x10cc4ef8d7f03fe 0x166c06982cb0a32 0x1742358ddd019a 0x376c221888d088a))) (q (q (w 0x140e789e10dee 0xd1a02ec5030dbe 0x256c31681558bea 0x1464219898913be) (w 0x474066859b01a6 0x278448a85cb1bba 0x47628186df000a 0x46a0abc0f910b1)) (q (w 0x1b7c6a7800b1606 0x63c4ad41758a06 0x4740ab8175027e 0x73c4d789e1122a) (w 0x17602e8109000a 0x1d9c4ba81871901 0x9202ec9e700ba 0x2afc2ce8a3901f2)))) (q (q (q (w 0x1b7c281805d0702 0x279c091810b137e 0x5741c040258086 0x25d4581895a81f3) (w 0x144f087671e9e 0x277c36f810b8cd2 0x42c0c3811a823b 0x1bdc38c89e70dbe)) (q (w 0x46e4f386df13be 0x1d9c38c818712e9 0x26fc08d80f88247 0x9602189e7004a) (w 0x1942021c6f707c5 0xf3c001411b800a 0x1c0415b89ce82af 0x1db44ba41758dee))) (q (q (w 0x102c5c58b59031f 0x140c07d895b0266 0x299415b89cf13ce 0x3ee238860702ea) (w 0x1b8c52c825f1329 0x140c1c5839f13d2 0x25d40a581768267 0x265428e424b971e)) (q (w 0x3f94125825d8dc6 0x3ec4f08e4b0292 0xadc4e785030266 0x11c40ba8a6513ce) (w 0x279a07dc025118e 0x992099c28504da 0x279c09981970116 0x22e07d89af050a))))) (q (q (q (q (w 0x5244ca8fe50a39 0x3ee37185031c96 0x194a099c1970ca9 0x3f944a88ddb08ba) (w 0x4cc4ca851d1bfa 0x140c0bb86e301f6 0x9b4385808b0e02 0x141c10d84a68117)) (q (w 0xd8457240fb8d96 0x4ce4f386df12b6 0x33641e9815700d1 0x1f2451087b30672) (w 0x98417a86f30f86 0x98443189de80d3 0x25d41ca813305ea 0x279c002807513c2))) (q (q (w 0x22e01288c70116 0x10c4f3800d031d 0x376a021c9bf0116 0x6bc6ee408b9b9a) (w 0x1d7c4f4814b08ee 0x1242099c19712ea 0x11dc21d84e303ce 0x65c2818da11bba)) (q (w 0x116c6bf809a8293 0x11b44ca83030e1a 0x52422e8467154e 0x1c0448a836307ae) (w 0x5ea04dc1970a06 0x5260cb843b090a 0x279a0abc28f1901 0x4ce4ba81570266)))) (q (q (q (w 0x82422e804d1bb5 0x16c1b980cc809b 0x2bc450c85cf1bba 0x1b7c28187011bb6) (w 0x11aa02dc005039e 0x5d624e80cd0616 0x172c12f81ad16f5 0x16c0bac1751bba)) (q (w 0x32040e78b03030e 0x156c4f380050dbe 0x24544ba8133135e 0x140c02188a1004a) (w 0x2dec6e281ac80b7 0x5d2099c5cb09aa 0x73c36f8503122a 0x34144ef4175800a))) (q (q (w 0x4240ac8793158a 0x1c0406d81751bb6 0x228403988c703f2 0xf5474c4175935e) (w 0x1e4447c8a2112b6 0x3f4060815910ae 0x377447380cd01a6 0x2bc450c81090b9e)) (q (w 0x1b7c28187011bb6 0x368a060c00513c2 0x566130810f1abe 0x256c1a882ff1e65) (w 0x33447380d302b2 0x377400880090b9e 0x1c0448a846b02fe 0x3044f086df0a06)))))) (q (q (q (w 0x140e789af00e6 0x1cc0ba80c10266 0x228446381f9122a 0x279c00281cf135e) (w 0x228401289af0ab6 0xdca008c05b0086 0x265409786611bfa 0x132060c6e308ee)) (q (w 0x136380809b0292 0x1340cb85030181 0x9402d8011171e 0x42c4ef40118086) (w 0x4740ae89e8804b 0x57409189e8809b 0x279c36f86f7009a 0x228400889cf0aa6))) (q (q (w 0x61c57240118086 0x4600889be8087 0xd740048add0025 0x444f540098a06) (w 0x4e281808a8023 0x1d44ba821713d5 0x1e74034827a80b7 0x277c3b389e90e4e)) (w 0xd841a0895b13d6 0x278438589e300b6 0x16e03a8975000a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,36267323206615908051438267730149983069038468046879),(1,6287809446716622978699781021671442),(2,2040039),(3,2810185197326431202906402916830061997943078918),(4,7933059324530891366535),(5,819742003801809029),(6,12953264180),(7,123709488275657),(8,15033172057),(9,74357424376964631934189702),(10,7932969250889076621465),(11,563006585048588341),(12,76472860120872193237770402),(13,2072663),(14,138555177050236),(15,7859159749997756579892),(16,9298028309041088766004),(17,5111466837276877006594486225256465),(18,77078208577982780014329909),(19,89766542590560852282613804),(20,113950667338012690381062199),(21,1148557006959288372),(22,1148541613527793821),(23,7121298991499581726772),(24,77077212341207865775980706),(25,14631420108),(26,2080933),(27,5172640916112590991590476486197400),(28,76472749413385053704609954),(29,9297843639466133823521),(31,544757999005658408721193205812),(32,1148544913673773246),(33,1148554810553278516),(34,1148557008100139191),(35,58337054081508224680427653),(36,9408942985959314219208),(37,7674638256168252833927),(38,77078208487905295814361141),(39,57430765657760713921413252),(40,9261094283002015547444),(41,139103321989175),(42,113260906021007),(44,76170628670470486706692249),(45,1121519462786007127),(46,42373686157774010994996589637491687520),(48,77077322994643010936012920),(49,1121513967912951894),(50,3468379739159299039239),(51,16711843942),(53,968380035038945433),(55,84628054328772926913060881),(58,16711688345),(60,14362271799),(61,1148554808472821812),(63,60754426100887967289737362),(65,1139548159443902674),(67,123709689569481),(68,1139527817203261573),(73,68009641239055924328562821),(74,77078208492401747207323796),(75,1121513969188143287),(76,477902587829124472164515381380),(78,103374594954741095223189511),(80,32644834507255020404244497),(81,5172583969359257645680422563233926),(82,1148541614467653792),(83,995397782834741403),(84,69823399142078709566185604),(85,954831847391944757),(86,1148541613930717359),(87,1491011),(88,84628054391823321830498329),(90,14362288214),(91,77078097838970447452274850),(92,14228062310),(93,7859182271294428389428),(94,9408979025201760682172),(95,124824616366432827151122451),(97,8302030245798761463872),(98,74357940935341591244218515),(99,1148541614802837649),(100,1112490274037334068),(101,1139534415144755255),(102,1098995421161300116),(103,139104932773974),(104,13171538247721515458585),(108,1013427027905290373),(111,11400619292548458135574),(112,1013431426489106636),(113,1716583594654984106180824248170832088364874013263213568008),(115,1148541614467702944),(116,117107988783156),(117,9408852901320436670624),(118,1148541613997547665),(120,4612149944718035689501),(122,117108257234996),(123,86321663090740),(124,136903559970912),(125,75263491534346203352432772),(126,117107988668468),(127,5756068780064155664437),(128,139103321989303),(129,954848893111279669),(130,1139534415212847257),(131,140202699579596),(134,631425893670531651777519534242),(137,309517050082199012590687264793),(138,9408979012007084335266),(140,9335065917326264549400),(141,16712016072),(144,103366625961301252696891399),(147,1040453574142926980),(148,136896043286552),(149,1148557009174143191),(150,9408852908468268966047),(155,76171514082661373303554078),(156,36574064795469740637610006),(157,9408663734191356371079),(158,106115556941876),(160,118209782145156),(161,9298172439627897766044),(162,30528070440149266177622024),(163,963870386419859607),(165,9408979015305619218625),(166,73752776990693435527897241),(168,250090486997141690402780397588),(169,446492174391296522494881204427934501380117),(170,31435871794160492161179668),(171,631424683932924686917383749657),(174,16980582614),(178,463918595274367001),(179,1148557006152826904),(180,32038969437731422795522052),(182,1121498024322269208),(183,117658012811350),(185,1148541615004565708),(188,959370085729984564),(190,16643792983),(192,1148557009912053934),(193,103366958002694579468787734),(195,136902151184436),(196,484618917385822984173483018898564104503300),(197,9408960997608574615735),(198,11437526295343385714710),(200,9187491980683735900320),(201,9408852905719288570009),(202,11363757332347545362452),(203,1148536116775346377),(205,139103053660317),(207,1121517267924459716),(208,1607818055877165076),(209,1117010368754556953),(210,136353804714104),(211,272252148710634122337223227148368458489876),(212,1013428127551463569),(213,15034122365),(215,140203169374423),(217,163),(218,42374274424414169611322867721321021493),(219,1148557009912299708),(221,9408960992110077026487),(224,8523251546600273862791),(225,11400650844687307407396),(226,10367493556174091345942),(227,14362550358),(228,990909030104014900),(229,11363757328497979400217),(231,1148544363515273416),(232,76472860084831298301386805),(233,963870386418819095),(234,140204444491995),(235,2393542227302386202213211216969736),(236,123709890871453),(237,117108525670534),(239,77076954032733892203765910),(242,1906764406486521671394278190030868),(244,250093207633638145529978494998),(246,9408979025201693687970),(248,77078097902025242631135433),(249,250090486997141690403250184212),(250,138003609215111),(253,11437526291494960676886),(254,11437373171306787676191),(255,3800484180133484576788),(256,1148555360644874446),(257,7121271975399509958801),(261,932355636938809479),(262,12101609091893742321689),(265,963857185367072791),(272,76473745582602130610651189),(277,309511608144956658305802051592),(278,7261949461331324320545016308752457),(279,84625951183758698876117000),(280,66498779292603295183642772),(281,1013428127618572447),(282,14832672917),(283,1148557009911390269),(284,621515421257923492424390992072),(285,515045321926098099812703469702),(286,9408668240540568223894),(287,864777999537676313),(288,1130524467044958341),(294,15791282188349751238681),(295,1139531666299584700),(296,10367939430679143063577),(297,123709957972128),(298,11544076420),(299,6937198167393267421107041014636569),(302,9335011883480209588320),(303,1148557007630516431),(307,77076142272396464391069748),(308,9187487456738981707830),(310,123159664599136),(312,139101174472756),(313,9002857885867223064628),(314,2109625640724032447083811931586568),(315,477902285929814547924964843670),(316,463926290647785494),(317,762647537982355846428642172981),(318,1121530463070642376),(321,1135044010328981600),(325,56631627276341),(327,631424683932924675921730600985),(328,9408852905719489896601),(329,767558491579603399040955498500),(330,77078171598917448884289656),(332,3991994021428548795083832731528630646239232004),(334,138548666638360),(335,1400676115739500597),(336,77078356066364783519350943),(338,139103053717710),(339,64382863906313925882445969),(340,10330568534580795744276),(344,1044949476249731207),(346,9408979012007419896009),(352,8302034752697393488025),(353,139104932782280),(354,7822320263809011736601),(355,1130524467044843668),(356,17281749012672660009299236508164825096),(357,117108525670452),(362,631425893080150267527396008119),(363,71938096854073946101915783),(365,1139548161054310572),(366,5071211541165059919798140304507029),(371,1121530461996646486),(374,9408960997608574673079),(376,117111411335220),(381,106115288719412),(382,136903559749718),(383,12282388532),(385,12013690932),(386,126034501659974902867009561),(389,702645114753835061),(391,1387141674136010772),(395,1144024816069779593),(396,16712130646),(397,9408852905719422787737),(398,101716839276596),(399,139653412216885),(400,103916265185332),(401,103366625961301252495368217),(402,126458199482487),(406,9002839868169239298100),(407,9002857882567748780084),(411,1396149973036613654),(416,136901614051380),(421,53332085735449),(422,138546787024920),(423,83571205922840),(424,136901614297140),(427,139103255052384),(429,106115557072948),(433,16443416628),(434,1116994424628510773),(438,1116998273120780341),(439,1148557007965757492),(441,5756068781163868618805),(442,2454463747326441646688199405412374),(444,136903426236440),(448,138555176222816),(450,136904768413748),(451,1121531562715979828),(457,84628054391811227068342280),(460,1333122666722435089),(461,136903493427383),(466,869298643609600157),(468,1148544913673674942),(469,1144040756437508149),(470,99135754527523827993681945),(471,77078355904215403845664820),(472,58337681387905269925814324),(473,9003002016999761223814),(477,15436677225),(478,1135011021691519029),(479,1139546508028739636),(491,959382182840803380),(494,140203236450511),(496,631423777275354368957530521757),(497,136905707692084),(499,106115690315806),(501,105563586273308),(511,1013427027301343385),(512,138555175993409),(514,1121517267924459668),(527,1139548159778988084),(528,217895582757038166813528195080),(529,990910129816969268),(530,1121522764475801783),(531,3062901368278893432488107186528264),(532,1148557009575845949),(536,869298643609600052),(540,299616552156256480811582480409),(549,968358592548855860),(551,136903627571252),(560,968391031362986036),(561,1121531562582253768),(562,990910129816936500),(564,9187523500929902125108),(566,7859209280796557885492),(570,900803494868099159),(571,1139528917520589001),(579,10920927395334150553608),(580,1112492474402897972),(585,864795044049289269),(588,9408875411621320851508),(589,15053020595190753755202),(593,631405037375439139094697246743),(595,9798992004),(599,12886081585),(602,7084410015748688412725),(609,9335178522161833066548),(612,16711606324),(614,9408839394919399743638),(625,990909030104334388),(629,959370087072161844),(634,1148524020133584948),(645,121510330744989),(653,120960574849172),(657,139102986608788),(666,1906764406486890507193261574201352),(682,9187469458837173674137),(688,77078356169914583492591688),(689,126035128804232467466305562),(702,262472305979671133941301526556),(731,1013430326977101983),(739,17047224417),(750,1148557007093506231),(784,7932969247039242313876),(789,1391668916484759605),(796,1148557009173881015),(811,1108007568553976006),(813,49183545467200384353816668648668971012),(831,292184982837694851586690695190),(833,131407076245678),(834,134705074331846),(835,117108257235078),(837,1013431976714576029),(848,3800466176181677580313),(855,15906414764),(910,16712007864),(913,631405037375556232685008658455),(914,1333122666856652817),(933,1108007568553951367),(940,140203706269886),(942,1013427027905683616),(955,1787965337157812228),(960,17047224441),(963,3547445),(964,77077322904561673210945693),(967,140204713124024),(971,3514649),(972,3547417),(974,16980549752),(984,76473782561661419729338569),(985,3481897),(987,3547433),(988,14942340130748496445506),(989,1783483730447679532),(992,1842030525603495980),(998,115154169283443240294711316),(1003,3547447),(1004,14905446623357811671084),(1006,864796144030818462),(1010,136905573802167),(1022,3481929),(1023,3514697),(1025,1013430327111753888),(1029,3383639),(1032,3514711),(1043,3416421),(1049,1148541614736023735),(1050,3481959),(1059,1148541614467752086),(1064,9335065928324603191481),(1073,3726535069854014521382),(1074,36573843357952170841579545),(1075,11400231966485950660616),(1099,139102516814029),(1118,609136020754357694537387278470),(1149,9187586568371545112760),(1152,26296534901074886576562205),(1153,136347764326487),(1157,10330573015088665640977),(1159,9408879915221015519407),(1163,1148557009576632508),(1168,136352327729239),(1170,1148557009912381640),(1172,9408979014756534509774),(1178,1013431976244813981),(1179,76472860084835697019748486),(1227,9150409303414520447096),(1242,1603350193733673013),(1277,84628054328759732505067537),(1296,3383607),(1298,1148541615004549255),(1302,14228652157),(1305,12617996333166656643094),(1308,1148557009912430812),(1315,1022571721747150195846537592854),(1316,1148541614333091997),(1317,140200686117036),(1321,9297884160865784561694),(1323,108203214782563847118823494),(1326,9150310206077084893214),(1327,58337681351883070110957725),(1331,1148541614803132575),(1333,15034122305),(1340,9298172442926566572048),(1342,123709823770784),(1343,140202162659535),(1350,1148557007966085293),(1360,136905573982392),(1361,9150598491986426708088),(1363,7933005284632488460420),(1366,11437512807084491972630),(1370,9408852893621573304462),(1371,1139548161054572748),(1372,17047715937),(1376,4464634531228141772808),(1377,103367511418528140332621849),(1378,3416373),(1379,17046446167),(1384,725165861937872960),(1385,139104932602039),(1388,3383655),(1394,140204444647608),(1395,1148557008301629628),(1401,139103322153108),(1402,93696104915653750560301081),(1405,139103322218702),(1409,1148554810553278647),(1412,1121531562716471480),(1414,1148557009711120606),(1415,109961364504585),(1418,12617996333166656675859),(1420,1396172513494884405),(1428,69521536662590575531843744),(1432,131406069620886),(1439,1333121019401379878),(1446,136904768676053),(1450,2433305),(1457,819741999438700567),(1461,139104933036264),(1463,16913170529),(1466,7674638256168252850185),(1469,9187478468785342161058),(1471,1148557009039925461),(1472,1603338098971279413),(1475,1121506268646277172),(1483,299617156656059775173943246868),(1485,1333105625097617433),(1486,16712114228),(1488,1148541614803312800),(1491,1148541614467727495),(1492,8301940165559205372040),(1493,136905708183736),(1495,9408965512753745240223),(1496,103915728519312),(1502,9408965501208202059959),(1507,13208337187768711561271),(1521,1013430327111319709),(1528,9408708773487305965734),(1531,126457259958377),(1534,2031721),(1538,1148541614467629206),(1540,17046831153),(1547,869283245211238428),(1549,1139528917520195737),(1552,66497856797758229383905413),(1556,138548129792049),(1559,1117002664724062233),(1560,109960827043889),(1564,77077323003645814291841183),(1567,1148557008100057247),(1571,1135017065582633065),(1572,9297978755151536250903),(1573,17047715961),(1578,138546787590249),(1580,16912425077),(1584,1148557007966085330),(1585,1148557008301629650),(1586,1022563257273840241868556894227),(1599,11437512783995016241190),(1604,869296994543485073),(1612,10367565624764386639920),(1614,7121262956098378498064),(1624,1148557007630377119),(1626,1013431976714690761),(1627,108203214755541699464314935),(1636,114912388489348),(1651,138555109081185),(1659,1004420927289032734),(1663,2454463750953809558968432324689928),(1673,99135754527527676485877785),(1676,10920940921525859721221),(1681,257518126310440193428935573512),(1685,9408708772937214402710),(1687,93696104699460626340372505),(1690,1117002665260949529),(1694,136353804632183),(1705,13171371602989692387336),(1713,257518126310449204476682354696),(1727,1884387),(1729,16913006689),(1741,130305551278212),(1743,16913170624),(1746,1076486768202145926),(1754,9408979019151762096290),(1756,1148548761964232863),(1761,138555109081153),(1763,980480550969046753614878007362),(1769,17047486529),(1774,1008926177124515936),(1776,1148557007496159389),(1777,138555109671032),(1783,9150485859658302169097),(1790,1098999269653364869),(1791,1121517267790217349),(1793,84628054238688839737745430),(1800,9408839372927153725590),(1803,1013431976714576025),(1804,1148536116774953113),(1805,13872496543861586862133),(1806,990909029500035205),(1807,13872496536165005320245),(1820,864792845495762997),(1821,1139540462392582301),(1824,711654505246302225),(1827,13872496543862660726837),(1828,2454458795566506023752210066104342),(1831,1108003719927685270),(1841,8302034753246813757597),(1842,9408852905718818726041),(1843,1013430876397641881),(1844,16040902799),(1848,16913006713),(1851,990909029500002437),(1854,11437373172956055117849),(1861,1148557008301646014),(1866,1139547610023633080),(1877,31435797822529465640943624),(1882,58337386136381010359820311),(1883,8302034749398522790045),(1884,1139534415213011140),(1885,1139534415213011077),(1890,10920940906132697022489),(1896,1387164214594281522),(1900,1148555358832697527),(1933,9408956494007470645368),(1934,9150598490336890331256),(1942,9408956494009484279928),(1947,9150233644879191466009),(1952,126456051982423),(1958,9335178518313542369437),(1959,486445391383289909),(1963,9408979022452780179613),(1966,1148557009710866622),(1972,11400484168065083408392),(1974,123153423343712),(1984,9408979023552962871470),(1989,1139548161054572753),(1994,139104932782264),(2011,139102516387987),(2016,9076653868810755031091),(2030,1008928926440464542),(2047,17047683169),(2048,77078356160950822329893031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743184 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34aa023c08d008d 0x14941364069860e 0x1a202dc05b13ce 0x3da41874069824a) (w 0x245c37189be8117 0x26fa04dcddd011b 0x25d44f583570296 0x3063af89e90eda)) (q (w 0x256c33b810f0271 0x37742e585dd161a 0x1c0400881670056 0xae1ab8cb111ce) (w 0x17744ef828b12b5 0x27841ab81af0056 0x1d7c4f489eb0182 0x42e7b6876d12ea))) (q (q (w 0xd5c06081af0136 0x26e4f5875f13d2 0x34c4df850304b9 0x1e1c04d838b0626) (w 0x4417a8e1f10aa 0xd5c0d7802b0daa 0x27a44f580c113c2 0x3db43b689750ebe)) (q (w 0x400400a409b8216 0x26c4ad83e90c72 0xd5c380876d12ea 0x3044f5875f13d2) (w 0x2e5c0848fc0802b 0xee446380db1c06 0x391c42a87990716 0x3e04167808d0022)))) (q (q (q (w 0x239c38083e90c72 0x6bc01586eb1962 0x26fa046c9e106ae 0x43c70188c71bc2) (w 0x21543cc808d12b6 0x377400a88a11c8e 0x6bc375802b0216 0x32c447380c113c2)) (q (w 0x25d44f489eb06ae 0x3db4008876d0ebe 0xdec16d40158ed6 0x255a015c3fd0fba) (w 0x2364b880530202 0x1c9c18d8e650055 0x1a140958afb05a6 0x6460281cd0b76))) (q (q (w 0x29474581b3056a 0x14c08089688033 0x232015c0150f02 0xaa04dc0150eda) (w 0x3aec0078d9b16fe 0x6c05a809b1d72 0x2e9c45e402b802a 0x146a04dc7010b76)) (q (w 0xac73840c19992 0xac3af89b88217 0x6bc0c98032823b 0xac3af89ca8247) (w 0x43c55a88f0824b 0x22b44b381390212 0x54085802b13fe 0x312c33b8e690ebe))))) (q (q (q (q (w 0x10e4478412f8056 0x1d7c4ff88ad12ce 0x85411381a68267 0x4e6085801503c2) (w 0x11a0a4c22704cd 0x13ec020803107de 0xa440c981270066 0xc62dd81b30636)) (q (w 0x48a023c02b0539 0x1443a941238636 0x2e9c26a846d015a 0x1c0428186570136) (w 0xf3409940518b76 0x11c11987590ab6 0x48c04d84cb09aa 0x16ec38085030cae))) (q (q (w 0x4740158c4b0216 0x3122056c015024a 0x112455680290b86 0x21543eb89ff12ce) (w 0xc942a78e1b0ebe 0x312c36a80ad016a 0x545fb811d0056 0x2ca420787588053)) (q (w 0x1c0432b8051025e 0x312c0d980150b76 0x156c5fb81250056 0x42c014800d008e) (w 0x5944b34051823a 0x2d43af80ad93fe 0xa4006804700a2 0xa608e810b0056)))) (q (q (q (w 0x195c3ac84d50135 0xca028c5bb0a06 0x1a4075804f01b2 0x20cc1f4835d044a) (w 0x1a2452b89f4809f 0xac4ff8449041a 0x214c3ff884b15b2 0x153c1928e1b0ebe)) (q (w 0x1440278047016a 0x312c381810b07d2 0x2fdc01480150056 0x33fa034c11d024a) (w 0x8425181e10da2 0x1cc034849905f6 0xc942a7804f008e 0x1c0c1f48051016a))) (q (q (w 0x100c00a8bf70052 0x4740158c4b0216 0x200c53c4021824a 0xdd409c81f70be2) (w 0x259c46786ef01b6 0x4242dd8935188e 0x11c2ad8125108e 0xac62580210062)) (q (w 0x1b5408e80150216 0x31240c640298ebe 0x259c08583cd07de 0x48400340698056) (w 0x39f415f884b1016 0x21543eb811703f6 0xa02003c54f1c3e 0x7f41ed80710006)))))) (q (q (q (q (q (w 0x392458a8c29110a 0x169c27b8c4911e2 0x42c70b8e6714ce 0x281c2a786d51896) (w 0x542c6802b12ce 0x233c3c488f08007 0x39f467f80db037a 0x1cc1548007022e)) (q (w 0xcc001804706ca 0x259c03483a90082 0xac62581b30216 0x1e643eb86d5002a) (w 0x212c40588550f6e 0x153c3858d3d1c36 0x474014875f016a 0xe3238021024a))) (q (q (w 0x11b428e80cd01c1 0x140c32b83dd174e 0xd8c37f81b30b76 0xa62708152800f) (w 0x38c4788baf025a 0x191c37f858d18b2 0x584154824d0ffe 0x2d408b807304a2)) (q (w 0x312c0928021000e 0x156c00a802b12ce 0xc0068047023a 0x10401940698216) (w 0x164401f40418752 0xe4c44288cf011e 0xfbc1f688f11216 0x78403480411496)))) (q (q (q (w 0x259c128811702c2 0x11c039855b0366 0x2d408e810b001a 0x4940108003000e) (w 0xe00a802b1896 0x7842f780290ead 0xe3af80028053 0x211c5de82410281)) (q (w 0xa40af403f8a06 0xa62ad801519fe 0x4b455a84f700a9 0x424088835511e2) (w 0xac76c86c50052 0x542c6810b07d2 0x371c19140298dda 0x170c4788ac30002))) (q (q (w 0x5450380290b4e 0x2b0425583330056 0x1edc3cc80730daa 0x1ffc425880b10aa) (w 0x156c3768e1b10a6 0x1bfc30386470ebe 0x47402780470752 0x1042c6803f016a)) (q (w 0x494001802107d2 0x54085802b1896 0x13ac13984a68003 0x13d417f890f0862) (w 0xc000836305f6 0x6cc62581250042 0xca000c10b0056 0xe0c9831b039e))))) (q (q (q (q (w 0xca010c21f14bd 0x21a014c5b70b82 0x1562f885ed0b02 0x1d7402a85bf02e5) (w 0x400a812500d3 0x2192047c02b1896 0x1d7c47888cf18aa 0x85410f802b008e)) (q (w 0x2d4085808f044a 0x49400a8001001e 0x22140888022811f 0x1d7c323855314a6) (w 0x100c01585d9008e 0x2d4376808f001a 0x7840008125001e 0x1a400a810b044e))) (q (q (w 0x312c0928001002a 0x16c4e740018056 0xfe409f84cc802b 0x369429e40238b9e) (w 0x1d5c3ac86c303ea 0x32c4473402b8e02 0x464456404793d2 0x23e0d98c3880b7)) (q (w 0x228204dc727083d 0x39c4944015802a 0x8940528030816b 0x33dc0f788948063) (w 0x3dc610832e819b 0xf641ed87ba81b3 0x21411d40e18526 0x94c0738032810b)))) (q (q (q (w 0x2de52580b681c7 0x1c040958b310219 0x41c01c865681cf 0xe60d9870108ee) (w 0x332075c1b30229 0x306c46340cd840a 0x3de1cb839513d2 0x42e500862913ed)) (q (w 0x12d2054c5030151 0x6dc08381b50ce2 0x1bec0028a3903da 0x312086c1b30dba) (w 0x11dc062c0331afe 0xc2c07f80131c9e 0x2e0208ac50306e6 0x318208cc2490342))) (q (q (w 0x37fc08a411d8a06 0x1bec0028503080a 0x8844f541158dba 0xb544e64121823a) (w 0x3e545b58e390ca2 0x1bec2018121137e 0x2e844e64121800a 0x4842aa89bf0432)) (q (w 0x277a090c7710aee 0x27da091c9e10232 0x8e410041198232 0x16ec2f4808714fe) (w 0x484200412583aa 0x13dc01941218ee2 0x14092412789e2 0x393c21d80c4824b))))))) (q (q (q (q (q (q (w 0xc2c1b980ff0026 0x67c2028dff0dbe 0x4e37d80050a06 0x26fc062c1251399) (w 0x4843b885770026 0x3dc002812281ff 0x67c20280d30866 0x34c08c40f7937e)) (q (w 0xe540cf84050866 0x1446889cd1402 0x48407f80f7024a 0x370a07bc7710aee) (w 0x3fe4e48a1101d6 0x3de3b880f713ce 0x25c208cc2f503e5 0xeaa08ec983023a))) (q (q (w 0x2b4c71d89690cce 0x45600281151bc2 0x2b4c4e08f4f12ad 0x273405c8a390cce) (w 0x25a47ab88b88243 0x47408a81208247 0x354a08ac0f70aee 0x25bc2ab8b8100e6)) (q (w 0x34c01989770876 0x3342e285cb0866 0x25c45bd819f080a 0x142bb898312f2) (w 0x5544fb40cd8366 0x42c08eca0112d2 0x2d3421d86508217 0x34c3f2810b020e)))) (q (q (q (w 0x67c20286df0866 0x6cc002857716f6 0x1c740dd8650820f 0x272a085c00506be) (w 0x273408589570156 0x33400281071386 0x189c0aa88a28157 0x34c3f287151126)) (q (w 0x67c20286df0866 0x2ac4528895113a 0x1407b8577022a 0x55c45040ab8df6) (w 0x2ac4ba89eb137e 0x318450840ab81ee 0x272405585770a06 0x2ac4f38ce70156))) (q (q (w 0x14c08089648157 0x2c1b980c080a7 0x211c01f8a670bd2 0x16ec2bb89c9001e) (w 0x2e05580f712fe 0x8e047802306c9 0x28442dd868b0015 0x2ac07b897f0aee)) (q (w 0x15dc00980c48017 0x1092009c0ab0016 0x67c4e6408f800a 0x17cc5f180330962) (w 0x494009821f14fa 0x4e05585770016 0x260a060c1251305 0x2c09280f70026))))) (q (q (q (q (w 0x27ca005c5770156 0x244b282f503fe 0x2a421984a713fa 0x37f428c80d301ca) (w 0x27243ce85030a3a 0x3dc4bf800b0aee 0x264f38765141e 0x2a4001c0031421)) (q (w 0x2c4e4800f01e6 0x4e00480f712fe 0x3b4432182490385 0x10cc17a80a993e6) (w 0x4c310851b12ca 0xe7c4e4800f136e 0x41450782250aee 0x2407b897f0016))) (q (q (w 0x10cc1c580a88027 0x3c1ff8231136e 0x283c112857701de 0x1ac4b282f5020a) (w 0x25fc0048013119a 0x264e4800b01ee 0x15ec4c0810d1305 0x3dc4ba85771176)) (q (w 0x4e005800900ea 0x25c2035cf4f129d 0x1d42bb80130aaa 0x30407b800b0012) (w 0x3dc005800900ea 0x4644b240098aee 0x177c2d3804513e6 0x139c0b187991046)))) (q (q (q (w 0x244db8d3500e6 0x2665888ef03de 0x36c00480391391 0x25fc7ff8765141e) (w 0x2722004c9e70ee2 0x283c00488cd1bc2 0x1dc47ff876512fe 0x17ca004c9e71156)) (q (w 0x6a44018aa31e3a 0x219c0ca400b844e 0x102009c39f01b6 0xfa401f80510b1a) (w 0x2334720801312ca 0x8c42389350212 0x284444187010b76 0x240298a0f0016))) (q (q (w 0x272445589b700e6 0x6cc218400b92fe 0x8e0d983a48027 0xec201fc1b3075d) (w 0x6cc64440458366 0x2a60d9893680a3 0x3d32055c1b31b69 0x6cc15040c18366)) (q (w 0x3360d984c2818b 0x532072c1b30405 0x6cc1f040f38366 0x4160d981ec81ef) (w 0x2a9a083c1b304ed 0x6cc010410d8366 0x4560d981488043 0x39a05bc1b3016d)))))) (q (q (q (q (q (w 0x1b411740e78366 0x48600789c88233 0x2842005c0090016 0x2600489c901d6) (w 0x2450787670015 0x20c12f82a48013 0x2724005c7270a06 0x339c4f340839422)) (q (w 0xc00440838106 0xc0188a108007 0x20c07f800912fe 0x1a0a001c0830242) (w 0xfbc708875903be 0x8ac43d40098b9e 0x11c0048211182e 0x75c084810f11ce))) (q (q (w 0x256c17a86f304c2 0x2600289e10216 0x2dba018c00504f9 0x1437d84630586) (w 0xa0c00140478006 0xc36f80308107 0x144924031939a 0x231c06d800881ff)) (q (w 0x1cc008805d0106 0xc407f83811142 0x11c4df8003008e 0x38e420780e28013) (w 0x1240158aa105da 0x4600281cf0b76 0xc40088009135d 0x260a004c003008e)))) (q (q (q (w 0xb0c6c1401180ea 0xe02015c07512ea 0xac16187670ee2 0x2d40b580e68057) (w 0x211c0b58190808f 0x11c00e8a2d0b76 0xac2dd80491542 0x240188075000a)) (q (w 0x1418f40098006 0xd7c4b3402b8006 0x2b4c4bb40319302 0x25a2023c9f512ba) (w 0x12655c85c715a6 0x1244f5800f1399 0xae00480030056 0x2cfc4318c7f004d))) (q (q (w 0xa7c13086f30cda 0x9ea013c9f70756 0x144e189c10c56 0x1264ab87270dba) (w 0x2c0c4b8405d8072 0x17601c86dd00ba 0xa7c6978109026d 0xbd413086f304f2)) (q (w 0x144b389ff13ea 0x20e02e8b6f0eca 0x174041810b1b05 0x22b401c889c80bb) (w 0x224c14588a28107 0x1445288950216 0xdc1478e38816b 0x38e00280390f1e))))) (q (q (q (q (w 0x39e007815712e9 0x2941cc81cb1939 0x20bc4ad87b70f0e 0x9244e189b51e9e) (w 0x25e207fc6690c7a 0x270433480ff00d6 0x39c00280e30702 0x6c4081406b816a)) (q (w 0x25d404a8125014a 0x174073806b0216 0x1ae3b8805d816a 0x1bec00281f11541) (w 0x256c00b89de814b 0x38e41c080a513c2 0x26fa052c00501c6 0x1401c878f05aa))) (q (q (w 0x174201806b014a 0x1ae035805d0802 0x17403587670105 0x17600180090056) (w 0x1d44c0800b12e1 0x62c6c189748017 0x1cc400b894f06c2 0x4a400889770016)) (q (w 0x9a005c075029e 0xe44e1401185ea 0x9e002876713fe 0xe02035c7710015) (w 0x20e4ef87670032 0x3d3c43182370701 0x20c13082f50ece 0x641344027804e)))) (q (q (q (w 0x9c3b383810f1e 0x174015800b00d6 0x56a001c0030012 0x264418def03ee) (w 0x2e001890313b1 0xb1a00cc5b111dd 0x1b1425881c103b6 0x10437f8baf025a)) (q (w 0xc34762402787d2 0x1cc3cc87b702be 0x280c08989f28057 0x1764db800313b2) (w 0x14ac1d6406b92ca 0xc1404581450ff6 0x924324807301b6 0x15f401380188107))) (q (q (w 0x157c4f98083119a 0x68c4db8a03133e 0xfa402084ab0aee 0x27640be89e713fa) (w 0xb940a240198006 0x4b478e89f31106 0x2940f288ee814b 0xc0d189d901b6)) (q (w 0x27ca052c9b700e6 0x2764088808b0492 0x12c4163408b8006 0x196a05aced91cc6) (w 0x1cc032816116aa 0x104c025808480cb 0x220c09382a70122 0x27cc124806503d6)))))))) (q (q (q (q (q (q (q (w 0x34c06e80d70126 0x9c47781110116 0x294466821f01ee 0x10403986490032) (w 0xccc1f488330752 0x68c4db899f00d6 0x28444fe86ff1156 0x279c39e87390aee)) (q (w 0x272400189d902fa 0x2a00cc00b12fe 0x12e455896500ba 0xc0d1815113e5) (w 0x3cdc032405d936e 0x37406b830d054e 0x204c519805d01a6 0xb6447781110056))) (q (q (w 0x233406980b48057 0x1b6439f80830f9a 0xc4ec817d13ce 0x169c76c87210c92) (w 0x348a02ec2490cd2 0x23bc06982d90222 0x233401380b50042 0x27cc124805d073e)) (q (w 0x1042d387590cfa 0x1cc1f483a91546 0x5f44f389fd0c92 0xb5a010c00313b2) (w 0x8c20980850cfa 0x220c78e82a70122 0x27cc124806503d6 0x34c06e80d70126)))) (q (q (q (w 0x9c47781110116 0x29446680f7043e 0xc0d189d9133e 0xfa419989fd0dfe) (w 0x1cc5518a111066 0x8e4db86491156 0x87c013802b0835 0x8c1c5839f119a)) (q (w 0x267c55186490042 0xccc45581a3136e 0x27f41f480410752 0x27640be89e71422) (w 0x6402589c90006 0x279a00cc00b12fe 0xc4ec802182fa 0x77409a81988047))) (q (q (w 0x17644778a5d156a 0xfa43ab872f1066 0x2dd2013c97f0e06 0x56c113812700a2) (w 0x78c52387910012 0x233406d80270222 0xc4ec84490346 0x1d5c3978833136e)) (q (w 0xfa43ac86770e06 0x121c4f9400992fe 0x220c40082e50f6e 0x1cc2708f1d08fa) (w 0x39a4004821f1d6e 0x181c45581a30eb2 0x18c400189d90892 0x8c41983e9136e))))) (q (q (q (q (w 0x12c4bf8a110032 0x209c4da89f28013 0x170c4778257101a 0x22ac01180090b4e) (w 0x284400c80030016 0x5f44ec40099392 0x19a4050400b8006 0x27cc5fe80d31106)) (q (w 0x22ac0348061044e 0x276400d8a0f0012 0x284400589e70006 0x692004c9c912fe) (w 0xc00480198806 0x6600180188013 0xa62011c165136d 0x1aac123824315b2))) (q (q (w 0x1bc11584210f22 0x36c31b807303ee 0x7140584027873e 0x16b42a6811103d2) (w 0x202c0c183128057 0x57c3c98791158a 0x16bc0c285628083 0x17cc2588f2c8097)) (q (w 0x265c11e40518bda 0x318c73b86cb151a 0x13dc733405d8b1e 0xb9475589f280cb) (w 0x1962c6806480d7 0x23342c8805107fd 0x220c038806a80a3 0x14c507839f0c92)))) (q (q (q (w 0x1ae4db800b13ce 0xa5479682c1024d 0x142032c22500ca 0x24112806500d6) (w 0x28444e4800b13ce 0x644bf405192ca 0x62028c0510033 0x279c0048a11009e)) (q (w 0x664e480510016 0x13e507805312fd 0x1e74029836d01e5 0x279c0048a0f1392) (w 0x265c03f40518016 0x27240448fb701de 0x2400c8a0f00a2 0x3c6c2b08de280a3))) (q (q (w 0x64238820f00a7 0x284400589e70012 0x89403489c880d7 0x27644b2890112fe) (w 0x2c4f380090006 0x2bca037ca110032 0x27242b0805d02e2 0x370c02ec9e708e2)) (q (w 0xb9403588ef00de 0x2400580191422 0x10641de8bb080e3 0x8941f4835d083a) (w 0x1bc02e807112fe 0x220c172806b11de 0x6400589e70012 0x25fa02ec8cd1422)))))) (q (q (q (q (q (w 0x88c029406b8ece 0x11c450889e700ba 0x14e004800b0032 0x8ec05980570921) (w 0xa540a184c10972 0x20427c80651cce 0x283c029806b0446 0x2402e82230ac2)) (q (w 0x64238800b13ce 0x1640ec40539422 0x15e10c80691c2e 0x3cb427985951ccd) (w 0x1442b0806b00ae 0x6423880530432 0x284400589e70012 0x2400182fc8013))) (q (q (w 0x260c03a88ae8017 0x22b403a89808033 0x14e71c878e80a3 0x15e451807512ed) (w 0x14408b827913e9 0x6c3b889ff12ce 0x1660058009000a 0x272c01886df15c9)) (q (w 0x3d7424980bc8063 0x236c1fc8c3f0302 0xccc3f280470056 0xccc01886dd0dfa) (w 0xae3b88ac70012 0x1dc40b6878f00a1 0x1640048ac70056 0x1d44b8400b8016)))) (q (q (q (w 0x1d94005402b913a 0x232c13c88c88017 0x2342023c117000a 0x22e446186df1606) (w 0x11e3b888bb008e 0x447a7842910c5 0x233c36e88c904c2 0x1d445d80051196)) (q (w 0xfac17a80091112 0x46004888900ea 0xd84467878f11a1 0x1d400888b907d6) (w 0x231400480471112 0x27aa005c00b0006 0x2400189bf009a 0x85420e400b8016))) (q (q (w 0x9fc1e6821305b2 0x1cc1308b19155a 0x1f0c3e48a210f66 0x18c406d8079032a) (w 0x276c1cf800513a6 0x240018063019e 0x25641cd89bc8023 0xc4d689730022)) (q (w 0x214471c40118012 0xe040468e95029e 0x11e004800b0bb2 0x1e5c55682a91365) (w 0x6543e187cb1442 0x1634014404d822e 0x16dc09385f10be6 0x3ad40e9886f12ae))))) (q (q (q (q (w 0x1cc2248041004e 0x25544af894f0aa2 0x1764001804d12c2 0x447a080af01b6) (w 0xe7c36c8009000a 0x232023c00b008e 0x1764002838108c6 0x49c076404d8dfa)) (q (w 0x21c446d898303aa 0x112402080270222 0x25ec2a880730de2 0x23c4b5896f12f2) (w 0x1341cf86d9000a 0x11c00480db0022 0x74402d40118016 0x9e2ec838100ea))) (q (q (w 0x17cc44b8a250031 0x22540b886870bda 0x163c74a8af3004e 0x242ec8381011a) (w 0x1060b7889e804f 0x4a4023c01700ad 0x1d44498009009b 0x2c00880270012)) (q (w 0x24008804c80b3 0x440138059129e 0x2b9400c40278016 0xde4004816d0dbe) (w 0x460048011004e 0x242ec800301f1 0x440058767004f 0x9e013800a8023)))) (q (q (q (w 0x274c4ac801713a1 0x13600480050006 0xe64034822710fd 0x27b431e8249063e) (w 0x25e40ca87c90f66 0x36c1cf800512be 0x65408b80de80b3 0x26d202dc2f504c2)) (q (w 0x257402ec24901a2 0xe7c06d805900b6 0x224a02cc0051e82 0x253a023c129008e) (w 0x11c03a897701e2 0x255a023c0590252 0xe7c06d89c300b6 0xac02380051e82))) (q (q (w 0x11e004804d008e 0x144bc805d12ed 0x1340b68718809b 0x2437e86df0736) (w 0x19c02e89c0809b 0x44023804d06f2 0x46013800b0012 0x42023c00513d9)) (q (w 0x22e2008c0270ece 0x13646181d10202 0xe6c45c80171191 0x230c46780051196) (w 0x1360048075009a 0x4402683eb004d 0x33c4ed400b8016 0x27fc6f08a008023))))))) (q (q (q (q (q (q (w 0x9e004800b000a 0x10944dd81650245 0x674002859d1bc2 0x109c083404d8dbe) (w 0xd7c07282070076 0x59403988f107ce 0x1a842738449015a 0x1341c089b908ea)) (q (w 0xeec00180110016 0x9c0048075000a 0x1446f080188077 0x24005803b009b) (w 0x202c56c822c8077 0x344c4a787f90156 0x148a028c44902ca 0x14402cc89501de))) (q (q (w 0x16740828a8d0b4e 0x26044c184e70a92 0xec4ba896f12f2 0x4400580050776) (w 0x47201dc0030012 0x93c291843301a6 0xee42ce8de115a6 0x18cc004800b000a)) (q (w 0x45c33f89f480a3 0x284c01882f504c2 0x4401386f100a2 0x2c02680030012) (w 0x4ec7ee40118012 0x1ec455b826b0d96 0x1c9c08280530182 0xecc001814f1306)))) (q (q (q (w 0x167401d80090dbe 0x164008800b1302 0x2c00889810b3a 0x66c2ee80488023) (w 0x25c436e89cd1eae 0x2400580111396 0x2400180f90ee2 0x563b880148023)) (q (w 0x1b7c28e8e1d01f5 0x57400e402781de 0x4600480030022 0x2bd2018c06305cd) (w 0x1d94008403b8de2 0x12401289ea8093 0x9600486df0022 0x12644d807512dd))) (q (q (w 0x25ca026c7670021 0xc600480030062 0x27e44d9811313d9 0x1b7c0188011000a) (w 0x30c413f40518012 0x1ecc4dd80c7161e 0x98401d81650fa6 0x164436f803100a2)) (q (w 0x141dd80250016 0x26ea018c14f0012 0xc201dca0102ca 0xe6c4ac4031809a) (w 0xe6c4af405192e6 0x21ba029c00512f2 0x31c5b188d90a6a 0xe6c2d389691492))))) (q (q (q (q (w 0xb2202cc591126a 0x31c46d8871047e 0x112402c89831492 0x14c2c8855100e6) (w 0x25bc1cd895480b3 0x2c001805100b2 0x2400283bb004a 0xc600887670062)) (q (w 0x14646d80751115 0x1a2c2f68ad11129 0x2f1c35485370b4e 0x1f4c3ea88351022) (w 0x2924028811f155a 0x16442ec84490032 0x224a028c1290de2 0x3ca02cc0750736))) (q (q (w 0x1644a7889502da 0x1d9c36f804900a2 0xc402080050776 0x9400480110006) (w 0x1a41d540318016 0x25e44f6821f0cd2 0x1a44fb4049800a 0x12400b8977043e)) (q (w 0x2c01280310022 0x1a44b440498012 0x260a028c21f0736 0xe64438821d005a) (w 0x9244da882f0f6e 0x14c319805112ee 0x9401880110092 0x443b380090016)))) (q (q (q (w 0x253c01388948093 0x4a402b801700b2 0x942c880090022 0x1d9c02480310016) (w 0x6ac00840178022 0x3dc4e64011802e 0x5944ab86fd06be 0x2732012c0051386)) (q (w 0x87c01289ab005a 0xc4de802b12e2 0x4400b800b0012 0xfbc6dc4003809a) (w 0x2e00d89ac8013 0x85402a875d0051 0xe00080028023 0xcdc19d825b0fb1))) (q (q (w 0xf641ed87c0802f 0x2bc24d87b9002e 0x15e402540178666 0x3a4196402589fe) (w 0x452013c0030606 0x16440e440298006 0x4c42a1402b8006 0x227a016c4a7021a)) (q (w 0x1f42534031838e 0xc0c3404980ee 0x13600182fa8097 0xb2a028c00306b5) (w 0xc07440538006 0x15e001832080ab 0x2e7202cc00301f9 0xc1b1405b8006)))))) (q (q (q (q (q (w 0x18e00182fe80bb 0x9c2032c0030639 0xc1b740678006 0x4e001801280d7) (w 0xfa037c003070d 0xc022403f8006 0x1c600183be808b 0xf5a03ac00305e1)) (q (w 0xc1a540778006 0x1f6001842280f3 0x113a03fc0030895 0xc23040818006) (w 0x21600184648107 0x1222044c00308d1 0xc066408b8006 0x23e00184e2811b))) (q (q (w 0x1322048c00309e9 0xc5c340938006 0x29600183848143 0xba055c0030699) (w 0xc0bc402f8006 0x2c60018350815f 0xd02059c00307c5 0xc07a40b58006)) (q (w 0x306001813c817b 0x32063c0030191 0xc03d400d8006 0x10e001804280f7) (w 0x7a05dc0030175 0xc003401f8006 0x32600180d8800f 0x2ca001c0030135)))) (q (q (q (w 0xb144de409b8dee 0x8e01189d88167 0x28644d80a1136d 0x2722066c381141d) (w 0x44f340cf8002 0x35e0ae840081a3 0x3664b8800d1139 0xa341bf8255015d)) (q (w 0x1fe042807f014e 0x16602a8059094d 0xab412a40858152 0x1740dc80c9003e) (w 0x34455401f80a6 0x32c4d6405392fe 0x7c365802a814f 0x7e0608591043e))) (q (q (w 0x14da015c50b00f9 0x1f627e88110b4e 0x222015c1970055 0x16c5724089806a) (w 0x2be2808c648153 0x20c70c807f0059 0x360a015c5030056 0x1b413a402d82ba)) (q (w 0x253c0b2897880db 0x33c04d889c80ff 0x22bc00689828107 0x2a602580a8801b) (w 0x2a44b2802313f9 0x118a011c47100fe 0x2aa03fc0050dee 0x2c22060c0390ece))))) (q (q (q (q (w 0x226c4db80b50236 0x400a87010182 0x18cc02340159ba6 0x29aa023cbfd0c7a) (w 0x1abc1584015802a 0x214393806b1f16 0x1ae02e858f16fe 0x2ac57980bd069d)) (q (w 0x28400780410ece 0x273200ac0150002 0x5600a80418106 0x26bc4e7803913d1) (w 0xb44f4403980f2 0x14940008403141e 0x6c00a8dd30072 0x1d9c00a8dd30072))) (q (q (w 0x117c024805e8073 0x8a40a3826f013e 0x1a4062808d0c9e 0x214393806b00aa) (w 0x184631858f0006 0x3c2ec8a11019a 0x35c0a784030002 0x29a001c5d9001e)) (q (w 0x26e44aa80eb0036 0xfa001c0031376 0x3340308ae700ae 0x53c00085d91422) (w 0x6e00a80390006 0x7600e80b11d29 0x26ec4dc80eb0015 0x54001801d0036)))) (q (q (q (w 0x29ac001c7670072 0xdc39382dc8017 0x24c0328d9f1afe 0x2c04a81d515ca) (w 0x26ac002805b0dee 0x53c00180cf139a 0x2842001c403002a 0x1dc4068400b8002)) (q (w 0x6e04488ae802b 0x143288b4d02b9 0xc23880ab002a 0x1e45a689ce803b) (w 0x14940ae80ac806f 0x540028651006e 0x560018471003a 0x27a201bc07901a1))) (q (q (w 0xdc292877106ae 0x1bf405888fa8073 0x5400e8039000a 0x1d9c02e800308e2) (w 0x3ac4ec401594d6 0x1d9c0058001141e 0x2482005c0cf002a 0x2e00584030002)) (q (w 0x14328807f0035 0x2c00184710082 0x17645b583808037 0x1432887670632) (w 0x2c00a800308e2 0xec0528968802b 0x76002865100fe 0x2e404b80b312ad))))))))) (q (q (q (q (q (w 0x6c00a8525003a 0xc238800b0e16 0xc00080528007 0xdc00080208017) (w 0x7c46840158016 0x1d2c051401b9306 0x1c04281800700ea 0x1dda003c00f0b76)) (q (w 0x9140b480e1015e 0x1ecc1cc87251a32 0x34f43c887951442 0x244172811912ca) (w 0x1644418111007a 0x1841138a5d01a6 0x280c2ec804700d2 0x7c466899f13e6))) (q (q (w 0x25fc508800713b2 0x2c0a780150006 0x5a007c001019e 0x11f423f8447086a) (w 0x5e02382df0d22 0x1ddc28080d5017d 0x3841498169037e 0x3b1468c82450312)) (q (w 0x1ff404e80171736 0x94510880b0f66 0x1e4c3c88795104e 0x45c03980470726) (w 0x13a464c89fa802f 0xbc20d888305b2 0xfbc05b867700a2 0x297447785c30012)))) (q (q (q (w 0x8c08b86ff002e 0x176402389651a7a 0x27cc334899f1406 0x26dc00f88cd009e) (w 0x1c4ec800f185e 0x54001897f1422 0x2c00080cf029e 0xb940fb8d628013)) (q (w 0x2fc4391888304b2 0x24031804d0052 0x3c4db8c2f00e6 0x7c466800713b2) (w 0x54000897f1422 0x11c067800b029e 0xac32840018006 0xc4021889500de))) (q (q (w 0x14001801901b2 0x1e000831900b6 0x25cc03c80e700fd 0x4001898312e2) (w 0xc645d54007800e 0x2600080070096 0x12c00480811379 0x25d2003c001000e)) (q (w 0x40038525005a 0x1b443840098006 0x25e40038047095e 0x2e0018001000a) (w 0x17a4047807d106d 0x82c22280c3196e 0x1bc44bb80471752 0x754043800512f2))))) (q (q (q (w 0x12402c8007022e 0x1a40f080d30016 0x15403d894f112a 0x404d807f012a) (w 0x2e00480031306 0x8d40198a251969 0x25402c800b0876 0x2404d81d500fe)) (q (w 0x2600080031306 0x284c38c806700e1 0x1d94000804b00b6 0x22005c00913d6) (w 0x221a007c0010152 0x28040238c0900da 0x34c1cd8969000a 0xd40258bab018e))) (q (q (w 0x2400888f303c6 0x340038001003a 0xc007800b0036 0xc5c04c8044800b) (w 0x1dc0098005044e 0x745d586bd0116 0x3400580bb004e 0x24025800f006a)) (q (w 0x1c000805b0006 0x27340218970800b 0xc000805b000a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h42 h56 h63 h64 h108 h114
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743184 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3660,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z794,(R Z4153 u63 63),Z794,Z794⟩,Z1605,Z2564⟩,⟨⟨Z185,Z3912,Z185,Z185⟩,(R (R u20 Z1015 20) u28 28),Z1845,Z2852⟩,⟨⟨Z507,Z3990,Z507,Z507⟩,(R u121 Z1268 121),(R u57 Z2080 57),(R u121 Z3037 121)⟩,⟨⟨Z619,Z4077,Z619,Z619⟩,(R u85 Z1482 85),Z2356,Z3331⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,Z820,Z1659,Z2642⟩,⟨⟨Z333,Z3931,Z333,Z333⟩,(R u21 Z1081 21),(R u101 Z1891 101),(R u57 Z2921 57)⟩,⟨⟨Z532,Z4007,Z532,Z532⟩,Z1326,Z2168,Z3105⟩,⟨⟨Z683,Z4098,Z683,Z683⟩,Z1524,Z2377,Z3465⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3832,(R u1 Z92 1),(R u1 Z92 1)⟩,Z883,(R Z1761 u114 114),(R u20 Z2662 20)⟩,⟨⟨(R u65 Z434 65),Z3949,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1144 21),(R u101 Z1940 101),(R u121 Z2939 121)⟩,⟨⟨Z558,(R Z4042 u114 114),Z558,Z558⟩,Z1368,(R Z2219 u108 108),(R Z3205 u128 128)⟩,⟨⟨Z745,(R (R Z4116 u42 42) u114 114),Z745,Z745⟩,Z1546,Z2417,Z3525⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,(R u20 Z945 20),Z1808,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z486,Z3969,Z486,Z486⟩,(R u20 Z1199 20),Z2011,(R u121 Z2976 121)⟩,⟨⟨(R Z590 u28 28),Z4059,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1430,(R u37 Z2291 37),(R u64 Z3276 64)⟩,⟨⟨Z777,Z4134,Z777,Z777⟩,Z1582,Z2463,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z807,Z4159,Z807,Z807⟩,Z1633,Z2615⟩,⟨⟨Z262,Z3918,Z262,Z262⟩,(R u85 Z1060 85),Z1854,(R u64 (R u56 Z2867 56) 64)⟩,⟨⟨Z512,Z3994,Z512,Z512⟩,Z1282,(R u121 Z2102 121),(R u121 Z3041 121)⟩,⟨⟨Z645,(R Z4081 u42 42),Z645,Z645⟩,(R u85 Z1493 85),Z2362,Z3341⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,(R u65 Z63 65),(R u65 Z63 65)⟩,Z824,(R u37 (R u1 Z1678 1) 37),(R u56 Z2648 56)⟩,⟨⟨(R Z349 u69 69),Z3935,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1106 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57)⟩,⟨⟨Z543,Z4013,Z543,Z543⟩,Z1336,Z2181,(R u121 Z3137 121)⟩,⟨⟨Z701,(R Z4102 u63 63),Z701,Z701⟩,Z1532,Z2383,Z3505⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u20 Z898 20),Z1773,(R u56 (R u20 Z2666 20) 56)⟩,⟨⟨(R u65 Z443 65),(R Z3953 u114 114),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1159 85),(R u37 Z1969 37),(R u121 Z2943 121)⟩,⟨⟨Z562,Z4047,Z562,Z562⟩,Z1381,Z2228,Z3209⟩,⟨⟨Z753,(R Z4121 u42 42),Z753,Z753⟩,Z1551,Z2424,Z3568⟩⟩,⟨⟨⟨Z156,Z3896,Z156,Z156⟩,Z962,Z1813,(R u56 Z2764 56)⟩,⟨⟨Z495,(R Z3973 u114 114),Z495,Z495⟩,Z1222,(R u56 Z2030 56),Z2999⟩,⟨⟨Z596,(R Z4064 u63 63),Z596,Z596⟩,Z1439,(R u101 Z2310 101),(R u64 Z3280 64)⟩,⟨⟨Z781,Z4139,Z781,Z781⟩,Z1586,(R (R Z2482 u108 108) u128 128),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R Z4166 u63 63),Z811,Z811⟩,Z1640,Z2621⟩,⟨⟨Z288,Z3923,Z288,Z288⟩,(R u85 Z1065 85),(R Z1866 u108 108),(R u64 (R u56 Z2879 56) 64)⟩,⟨⟨Z519,Z3998,Z519,Z519⟩,(R Z1310 u28 28),Z2148,Z3087⟩,⟨⟨Z656,Z4085,Z656,Z656⟩,Z1507,Z2368,Z3432⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),(R u56 Z2653 56)⟩,⟨⟨Z400,Z3940,Z400,Z400⟩,(R u85 Z1111 85),(R u101 Z1932 101),(R u121 Z2930 121)⟩,⟨⟨Z547,Z4034,Z547,Z547⟩,Z1340,Z2193,Z3158⟩,⟨⟨Z710,(R Z4106 u114 114),Z710,Z710⟩,Z1538,Z2400,Z3510⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,Z926,Z1788,(R (R (R Z2696 u84 84) u114 114) u120 120)⟩,⟨⟨Z455,(R Z3960 u63 63),Z455,Z455⟩,(R u85 Z1169 85),(R u101 Z1988 101),(R u57 Z2947 57)⟩,⟨⟨Z566,Z4051,Z566,Z566⟩,Z1391,Z2232,Z3257⟩,⟨⟨Z758,(R Z4125 u114 114),Z758,Z758⟩,Z1556,Z2428,Z3574⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3903,(R u20 Z160 20),(R u20 Z160 20)⟩,Z982,Z1818,Z2799⟩,⟨⟨Z499,Z3979,Z499,Z499⟩,(R (R Z1234 u84 84) u120 120),Z2046,(R u57 Z3013 57)⟩,⟨⟨Z603,(R Z4068 u42 42),Z603,Z603⟩,(R Z1445 u84 84),(R u101 Z2320 101),(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨Z785,(R Z4143 u114 114),Z785,Z785⟩,Z1591,(R (R Z2486 u108 108) u128 128),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3745,(R u65 Z32 65),(R u65 Z32 65)⟩,Z816,(R Z1655 u128 128),Z2629⟩,⟨⟨(R Z298 u69 69),Z3927,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1073 85),(R u37 Z1879 37),(R u57 Z2917 57)⟩,⟨⟨Z525,(R Z4002 u114 114),Z525,Z525⟩,(R Z1314 u28 28),(R Z2164 u108 108),(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R Z669 u69 69),Z4089,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1514,Z2372,Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3792,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R u65 Z862 65) 85),(R Z1734 u42 42),(R u56 Z2658 56)⟩,⟨⟨Z404,Z3945,Z404,Z404⟩,(R u21 Z1130 21),(R u101 Z1936 101),(R u121 Z2934 121)⟩,⟨⟨Z554,Z4038,Z554,Z554⟩,(R Z1363 u28 28),Z2209,(R u64 Z3172 64)⟩,⟨⟨Z723,Z4112,Z723,Z723⟩,Z1542,Z2413,Z3517⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,Z936,Z1798,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z470,Z3965,Z470,Z470⟩,Z1182,(R u101 Z1998 101),(R u57 Z2953 57)⟩,⟨⟨(R Z586 u28 28),Z4055,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1423,Z2242,(R Z3261 u128 128)⟩,⟨⟨Z772,Z4130,Z772,Z772⟩,Z1565,Z2435,Z3602⟩⟩,⟨⟨⟨Z176,Z3908,Z176,Z176⟩,(R u20 Z992 20),Z1841,(R u56 Z2813 56)⟩,⟨⟨Z503,Z3985,Z503,Z503⟩,(R u57 Z1245 57),Z2055,(R u121 Z3027 121)⟩,⟨⟨(R Z615 u108 108),Z4072,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u21 Z1452 21),Z2339,Z3322⟩,⟨⟨Z789,Z4148,Z789,Z789⟩,Z1598,Z2551,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z795,Z4156,Z795,Z795⟩,Z1606,Z2565⟩,⟨⟨(R Z190 u84 84),Z3915,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u21 Z1049 21),Z1847,(R Z2855 u120 120)⟩,⟨⟨Z508,Z3991,Z508,Z508⟩,(R u121 Z1271 121),(R u121 Z2093 121),(R u121 Z3038 121)⟩,⟨⟨Z621,(R Z4078 u63 63),Z621,Z621⟩,(R u85 Z1487 85),Z2358,Z3335⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,Z821,(R u37 (R u1 Z1666 1) 37),Z2644⟩,⟨⟨Z334,(R Z3932 u114 114),Z334,Z334⟩,(R u21 Z1085 21),(R u101 Z1894 101),(R u57 Z2922 57)⟩,⟨⟨Z539,Z4008,Z539,Z539⟩,Z1328,(R Z2169 u108 108),(R u57 Z3111 57)⟩,⟨⟨Z694,Z4099,Z694,Z694⟩,Z1527,Z2379,Z3467⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3833,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u20 Z894 20),(R Z1763 u114 114),(R u20 Z2663 20)⟩,⟨⟨(R u65 Z437 65),(R Z3950 u42 42),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1156 85),(R u101 Z1941 101),(R u121 Z2940 121)⟩,⟨⟨Z559,Z4043,Z559,Z559⟩,Z1370,(R Z2220 u108 108),(R Z3206 u128 128)⟩,⟨⟨Z747,(R Z4117 u42 42),Z747,Z747⟩,Z1547,Z2418,Z3563⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3881,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u20 Z946 20),Z1809,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z488,(R Z3970 u42 42),Z488,Z488⟩,(R u56 (R u20 Z1200 20) 56),Z2016,(R u121 Z2978 121)⟩,⟨⟨(R Z591 u28 28),Z4060,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1432,Z2299,(R u64 Z3277 64)⟩,⟨⟨Z778,Z4135,Z778,Z778⟩,Z1583,Z2465,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z808,(R Z4160 u63 63),Z808,Z808⟩,Z1634,Z2616⟩,⟨⟨Z284,Z3919,Z284,Z284⟩,(R u85 Z1061 85),Z1856,(R u64 (R u56 Z2868 56) 64)⟩,⟨⟨Z515,(R Z3995 u42 42),Z515,Z515⟩,Z1288,(R u121 Z2106 121),Z3052⟩,⟨⟨Z648,(R Z4082 u42 42),Z648,Z648⟩,Z1500,Z2365,Z3401⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,(R u65 Z64 65),(R u65 Z64 65)⟩,Z825,(R u101 (R u65 Z1692 65) 101),Z2649⟩,⟨⟨(R Z352 u69 69),Z3937,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1107 85),Z1905,(R u57 Z2927 57)⟩,⟨⟨Z544,Z4014,Z544,Z544⟩,Z1337,Z2188,(R u121 Z3138 121)⟩,⟨⟨Z707,(R Z4103 u42 42),Z707,Z707⟩,Z1533,Z2387,Z3506⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u20 Z899 20),Z1774,(R u20 Z2667 20)⟩,⟨⟨(R u65 Z447 65),Z3954,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1166 85),(R u101 Z1985 101),(R u121 Z2944 121)⟩,⟨⟨Z563,Z4048,Z563,Z563⟩,Z1388,Z2229,(R Z3210 u128 128)⟩,⟨⟨Z754,(R Z4122 u42 42),Z754,Z754⟩,Z1552,Z2425,Z3569⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3897,(R u20 Z157 20),(R u20 Z157 20)⟩,Z979,Z1814,(R u56 Z2765 56)⟩,⟨⟨Z496,Z3974,Z496,Z496⟩,(R (R Z1230 u84 84) u120 120),(R u56 Z2031 56),(R u57 Z3001 57)⟩,⟨⟨Z597,Z4065,Z597,Z597⟩,(R Z1441 u84 84),(R u101 Z2311 101),(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨Z782,(R Z4140 u63 63),Z782,Z782⟩,Z1587,(R Z2483 u108 108),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z812,(R Z4167 u63 63),Z812,Z812⟩,Z1643,Z2623⟩,⟨⟨Z291,Z3924,Z291,Z291⟩,(R u85 Z1066 85),(R Z1868 u108 108),(R u56 Z2882 56)⟩,⟨⟨Z520,Z3999,Z520,Z520⟩,(R Z1311 u28 28),Z2152,Z3093⟩,⟨⟨(R Z665 u69 69),Z4086,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1511,Z2369,Z3433⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R u1 Z842 1) 21),Z1712,(R u56 (R u20 Z2654 20) 56)⟩,⟨⟨Z401,Z3941,Z401,Z401⟩,(R u85 Z1112 85),(R u101 Z1933 101),(R u121 Z2931 121)⟩,⟨⟨Z548,Z4035,Z548,Z548⟩,Z1341,Z2194,(R u64 Z3160 64)⟩,⟨⟨Z719,Z4107,Z719,Z719⟩,Z1539,Z2409,Z3512⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3863,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z931 u84 84) u114 114),Z1791,(R (R Z2697 u84 84) u114 114)⟩,⟨⟨Z459,Z3961,Z459,Z459⟩,(R u85 Z1170 85),(R u101 Z1995 101),(R u57 Z2948 57)⟩,⟨⟨Z576,Z4052,Z576,Z576⟩,Z1392,Z2233,(R Z3258 u128 128)⟩,⟨⟨Z762,Z4126,Z762,Z762⟩,Z1558,Z2430,Z3577⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3904,(R u20 Z161 20),(R u20 Z161 20)⟩,(R Z983 u84 84),Z1820,(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z500,(R Z3980 u63 63),Z500,Z500⟩,Z1235,Z2048,(R u57 Z3014 57)⟩,⟨⟨Z605,Z4069,Z605,Z605⟩,(R Z1446 u84 84),(R u101 Z2322 101),(R u64 (R Z3287 u63 63) 64)⟩,⟨⟨Z786,(R Z4145 u114 114),Z786,Z786⟩,Z1592,(R (R Z2487 u108 108) u128 128),Z3637⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3756,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z817,(R Z1656 u128 128),Z2630⟩,⟨⟨Z300,Z3928,Z300,Z300⟩,(R u85 (R Z1075 u69 69) 85),(R u37 (R Z1888 u5 5) 37),(R u57 Z2918 57)⟩,⟨⟨Z528,Z4003,Z528,Z528⟩,Z1315,(R Z2165 u108 108),(R Z3102 u108 108)⟩,⟨⟨(R Z670 u69 69),Z4090,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1517,Z2373,Z3447⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,(R u85 (R u65 Z868 65) 85),Z1749,(R u56 Z2659 56)⟩,⟨⟨Z405,Z3946,Z405,Z405⟩,(R u21 Z1131 21),(R u101 Z1937 101),(R u121 Z2935 121)⟩,⟨⟨Z555,(R Z4039 u42 42),Z555,Z555⟩,(R Z1364 u28 28),Z2215,(R u64 Z3173 64)⟩,⟨⟨Z724,(R Z4113 u63 63),Z724,Z724⟩,Z1543,Z2414,Z3521⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u20 Z941 20),Z1799,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z471,Z3966,Z471,Z471⟩,(R u56 (R u20 Z1189 20) 56),(R u101 Z1999 101),(R u57 Z2955 57)⟩,⟨⟨Z587,Z4056,Z587,Z587⟩,Z1424,Z2243,(R Z3262 u128 128)⟩,⟨⟨Z773,Z4131,Z773,Z773⟩,Z1570,(R u64 Z2441 64),Z3606⟩⟩,⟨⟨⟨Z178,Z3909,Z178,Z178⟩,(R (R u20 Z1011 20) u28 28),Z1842,Z2849⟩,⟨⟨Z504,Z3986,Z504,Z504⟩,(R u57 Z1248 57),(R Z2060 u120 120),(R u121 Z3028 121)⟩,⟨⟨(R Z616 u108 108),Z4073,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u85 Z1475 85),Z2345,Z3325⟩,⟨⟨Z790,Z4149,Z790,Z790⟩,Z1599,Z2561,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z796,Z4157,Z796,Z796⟩,Z1608,Z2567⟩,⟨⟨(R Z191 u84 84),Z3916,(R Z191 u84 84),(R Z191 u84 84)⟩,(R u21 Z1053 21),Z1848,(R u64 (R u56 Z2861 56) 64)⟩,⟨⟨Z510,Z3992,Z510,Z510⟩,(R u121 Z1274 121),(R u121 Z2096 121),(R u121 Z3039 121)⟩,⟨⟨Z622,Z4079,Z622,Z622⟩,(R u85 Z1488 85),Z2359,Z3337⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3775,(R u1 Z43 1),(R u1 Z43 1)⟩,Z822,(R u37 (R u1 Z1672 1) 37),Z2646⟩,⟨⟨Z335,Z3933,Z335,Z335⟩,(R u85 Z1103 85),(R u101 Z1895 101),(R u57 Z2923 57)⟩,⟨⟨Z541,Z4011,Z541,Z541⟩,Z1331,Z2170,(R u57 Z3112 57)⟩,⟨⟨Z697,Z4100,Z697,Z697⟩,Z1529,Z2380,Z3500⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3835,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u20 Z896 20),Z1765,(R u56 Z2664 56)⟩,⟨⟨(R u65 Z440 65),Z3951,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1157 85),Z1957,(R u121 Z2941 121)⟩,⟨⟨Z560,Z4044,Z560,Z560⟩,Z1373,(R Z2221 u108 108),(R Z3207 u128 128)⟩,⟨⟨Z749,(R Z4118 u42 42),Z749,Z749⟩,Z1549,Z2420,Z3564⟩⟩,⟨⟨⟨Z150,Z3888,Z150,Z150⟩,Z954,Z1810,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z489,Z3971,Z489,Z489⟩,(R u56 (R u20 Z1201 20) 56),(R u56 Z2025 56),(R u121 Z2979 121)⟩,⟨⟨Z592,Z4062,Z592,Z592⟩,Z1433,(R u101 Z2304 101),(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z779,Z4136,Z779,Z779⟩,Z1584,Z2470,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z809,(R Z4161 u63 63),Z809,Z809⟩,Z1635,Z2618⟩,⟨⟨Z285,Z3920,Z285,Z285⟩,(R u85 Z1062 85),Z1860,(R u64 (R u56 Z2874 56) 64)⟩,⟨⟨Z516,(R Z3996 u42 42),Z516,Z516⟩,Z1305,(R u121 Z2109 121),(R u64 Z3069 64)⟩,⟨⟨Z650,Z4083,Z650,Z650⟩,Z1501,Z2366,Z3412⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3782,(R u65 Z65 65),(R u65 Z65 65)⟩,Z826,(R u101 (R u65 Z1698 65) 101),Z2650⟩,⟨⟨Z360,Z3938,Z360,Z360⟩,(R u85 Z1108 85),(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨⟨Z545,(R Z4015 u63 63),Z545,Z545⟩,Z1338,Z2191,(R u121 Z3143 121)⟩,⟨⟨Z708,Z4104,Z708,Z708⟩,Z1536,Z2389,Z3508⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,Z901,Z1782,Z2681⟩,⟨⟨(R u65 Z449 65),Z3958,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1167 85),(R u101 Z1986 101),(R u121 Z2945 121)⟩,⟨⟨Z564,(R Z4049 u63 63),Z564,Z564⟩,Z1389,Z2230,Z3251⟩,⟨⟨Z756,(R (R Z4123 u42 42) u63 63),Z756,Z756⟩,Z1553,Z2426,Z3570⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3901,(R u20 Z158 20),(R u20 Z158 20)⟩,Z980,Z1815,(R u56 Z2766 56)⟩,⟨⟨Z497,Z3976,Z497,Z497⟩,(R (R Z1231 u84 84) u120 120),Z2042,(R u57 Z3002 57)⟩,⟨⟨Z599,Z4066,Z599,Z599⟩,(R Z1442 u84 84),(R u101 Z2316 101),(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨Z783,(R Z4141 u114 114),Z783,Z783⟩,Z1588,(R (R Z2484 u108 108) u128 128),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,Z813,Z1644,Z2626⟩,⟨⟨(R Z295 u69 69),Z3925,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1068 85),(R Z1869 u108 108),(R u57 Z2914 57)⟩,⟨⟨Z521,Z4000,Z521,Z521⟩,(R Z1312 u28 28),Z2160,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R Z666 u69 69),(R Z4087 u114 114),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1512,Z2370,Z3436⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R u1 Z847 1) 21),Z1724,(R u20 Z2656 20)⟩,⟨⟨Z402,Z3942,Z402,Z402⟩,Z1128,(R u101 Z1934 101),(R u121 Z2932 121)⟩,⟨⟨Z550,Z4036,Z550,Z550⟩,Z1352,Z2195,(R u64 Z3162 64)⟩,⟨⟨Z721,Z4109,Z721,Z721⟩,Z1540,Z2411,Z3514⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z932 u84 84) u114 114),Z1796,(R (R Z2698 u84 84) u120 120)⟩,⟨⟨Z460,Z3962,Z460,Z460⟩,(R u85 Z1171 85),(R u101 Z1996 101),(R u57 Z2950 57)⟩,⟨⟨Z580,Z4053,Z580,Z580⟩,Z1393,Z2240,(R Z3259 u128 128)⟩,⟨⟨Z763,Z4127,Z763,Z763⟩,Z1559,Z2432,Z3578⟩⟩,⟨⟨⟨Z172,Z3906,Z172,Z172⟩,(R Z984 u84 84),Z1822,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z501,Z3983,Z501,Z501⟩,(R u57 Z1239 57),Z2050,(R u57 Z3015 57)⟩,⟨⟨(R Z613 u108 108),Z4070,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1447,Z2325,Z3319⟩,⟨⟨Z787,(R Z4146 u114 114),Z787,Z787⟩,Z1595,(R u57 Z2490 57),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,Z818,(R Z1657 u128 128),Z2639⟩,⟨⟨Z331,(R Z3929 u42 42),Z331,Z331⟩,Z1076,(R u101 Z1889 101),(R u57 Z2919 57)⟩,⟨⟨Z530,Z4004,Z530,Z530⟩,Z1317,(R Z2166 u108 108),(R (R Z3103 u108 108) u128 128)⟩,⟨⟨Z671,Z4092,Z671,Z671⟩,Z1518,Z2374,Z3456⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,(R u85 (R u65 Z873 65) 85),Z1753,(R u56 (R u20 Z2660 20) 56)⟩,⟨⟨(R u1 Z408 1),Z3947,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R u121 Z2937 121)⟩,⟨⟨Z556,Z4040,Z556,Z556⟩,(R Z1365 u28 28),(R Z2217 u108 108),(R u64 Z3174 64)⟩,⟨⟨Z734,(R Z4114 u42 42),Z734,Z734⟩,Z1544,Z2415,Z3522⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u20 Z943 20),Z1800,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z473,Z3967,Z473,Z473⟩,(R u20 Z1193 20),(R u101 Z2000 101),(R u121 Z2973 121)⟩,⟨⟨(R Z588 u28 28),(R Z4057 u114 114),(R Z588 u28 28),(R Z588 u28 28)⟩,Z1426,Z2276,Z3263⟩,⟨⟨Z774,(R Z4132 u63 63),Z774,Z774⟩,(R Z1577 u63 63),(R u64 Z2454 64),Z3610⟩⟩,⟨⟨⟨Z180,(R Z3910 u114 114),Z180,Z180⟩,(R (R u20 Z1013 20) u28 28),Z1843,Z2850⟩,⟨⟨Z505,Z3987,Z505,Z505⟩,(R u57 Z1251 57),Z2064,(R u121 Z3029 121)⟩,⟨⟨(R Z617 u108 108),Z4074,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u85 Z1478 85),(R Z2351 u42 42),Z3327⟩,⟨⟨Z792,Z4151,Z792,Z792⟩,Z1600,Z2562,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3668,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z806,Z4158,Z806,Z806⟩,(R Z1627 u28 28),Z2594⟩,⟨⟨Z261,(R Z3917 u63 63),Z261,Z261⟩,(R u21 (R Z1059 u5 5) 21),Z1850,(R u56 Z2863 56)⟩,⟨⟨Z511,Z3993,Z511,Z511⟩,(R u121 Z1277 121),(R u121 Z2100 121),(R u121 Z3040 121)⟩,⟨⟨(R Z642 u5 5),Z4080,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u85 Z1490 85),Z2361,Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,(R u1 Z44 1),(R u1 Z44 1)⟩,Z823,(R u37 (R u1 Z1677 1) 37),Z2647⟩,⟨⟨Z344,Z3934,Z344,Z344⟩,(R u85 Z1104 85),(R u101 Z1898 101),(R u57 Z2925 57)⟩,⟨⟨Z542,Z4012,Z542,Z542⟩,Z1335,Z2179,(R u121 Z3132 121)⟩,⟨⟨Z700,(R Z4101 u63 63),Z700,Z700⟩,Z1530,Z2382,Z3501⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3839,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u20 Z897 20),Z1770,(R u56 (R u20 Z2665 20) 56)⟩,⟨⟨(R u65 Z441 65),Z3952,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1158 85),Z1958,(R u121 Z2942 121)⟩,⟨⟨Z561,Z4045,Z561,Z561⟩,Z1378,Z2222,(R Z3208 u128 128)⟩,⟨⟨Z751,(R Z4119 u42 42),Z751,Z751⟩,Z1550,Z2421,Z3566⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3895,(R u20 Z155 20),(R u20 Z155 20)⟩,Z956,Z1811,Z2753⟩,⟨⟨Z492,Z3972,Z492,Z492⟩,Z1216,(R u56 Z2028 56),(R u121 Z2982 121)⟩,⟨⟨Z594,Z4063,Z594,Z594⟩,Z1436,(R u101 Z2307 101),(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨Z780,Z4138,Z780,Z780⟩,Z1585,Z2476,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z810,Z4165,Z810,Z810⟩,Z1638,Z2619⟩,⟨⟨Z287,Z3921,Z287,Z287⟩,(R u85 Z1064 85),(R Z1865 u108 108),(R u56 Z2875 56)⟩,⟨⟨Z518,Z3997,Z518,Z518⟩,(R Z1309 u28 28),Z2112,(R Z3076 u28 28)⟩,⟨⟨Z651,Z4084,Z651,Z651⟩,Z1503,Z2367,Z3417⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3783,(R u65 Z66 65),(R u65 Z66 65)⟩,Z830,(R u101 (R u65 Z1703 65) 101),(R u20 Z2651 20)⟩,⟨⟨Z396,(R Z3939 u63 63),Z396,Z396⟩,(R u85 Z1109 85),(R u37 Z1912 37),(R u57 Z2929 57)⟩,⟨⟨Z546,(R Z4016 u63 63),Z546,Z546⟩,Z1339,Z2192,(R u121 Z3144 121)⟩,⟨⟨Z709,Z4105,Z709,Z709⟩,Z1537,Z2395,Z3509⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,Z903,Z1785,(R (R (R Z2695 u84 84) u114 114) u120 120)⟩,⟨⟨(R u65 Z450 65),Z3959,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1168 85),(R u101 Z1987 101),Z2946⟩,⟨⟨Z565,Z4050,Z565,Z565⟩,Z1390,Z2231,Z3253⟩,⟨⟨Z757,Z4124,Z757,Z757⟩,Z1554,Z2427,Z3572⟩⟩,⟨⟨⟨Z159,Z3902,Z159,Z159⟩,Z981,Z1817,Z2770⟩,⟨⟨Z498,Z3978,Z498,Z498⟩,(R (R Z1233 u84 84) u120 120),Z2044,(R u57 Z3003 57)⟩,⟨⟨Z602,Z4067,Z602,Z602⟩,(R Z1444 u84 84),(R u101 Z2317 101),(R u64 Z3283 64)⟩,⟨⟨Z784,(R Z4142 u114 114),Z784,Z784⟩,Z1589,(R Z2485 u128 128),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3742,(R u65 Z31 65),(R u65 Z31 65)⟩,Z815,(R Z1654 u128 128),Z2627⟩,⟨⟨(R Z296 u69 69),Z3926,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1069 85),(R Z1870 u108 108),(R u57 Z2916 57)⟩,⟨⟨Z522,(R Z4001 u114 114),Z522,Z522⟩,Z1313,Z2161,(R Z3100 u128 128)⟩,⟨⟨(R Z668 u69 69),(R Z4088 u114 114),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1513,Z2371,Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3791,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R u1 Z849 1) 21),Z1728,(R u20 Z2657 20)⟩,⟨⟨Z403,Z3944,Z403,Z403⟩,Z1129,(R u101 Z1935 101),(R u121 Z2933 121)⟩,⟨⟨Z551,Z4037,Z551,Z551⟩,(R Z1362 u28 28),Z2196,Z3167⟩,⟨⟨Z722,Z4111,Z722,Z722⟩,Z1541,Z2412,Z3515⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z933 u84 84) u114 114),Z1797,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z462,Z3964,Z462,Z462⟩,Z1180,(R u101 Z1997 101),(R u57 Z2951 57)⟩,⟨⟨Z583,(R Z4054 u42 42),Z583,Z583⟩,Z1421,Z2241,(R Z3260 u128 128)⟩,⟨⟨Z771,Z4128,Z771,Z771⟩,Z1561,Z2434,Z3579⟩⟩,⟨⟨⟨Z174,(R Z3907 u42 42),Z174,Z174⟩,(R Z985 u84 84),Z1839,Z2806⟩,⟨⟨Z502,Z3984,Z502,Z502⟩,(R u57 Z1242 57),Z2052,(R u121 Z3026 121)⟩,⟨⟨(R Z614 u108 108),(R Z4071 u114 114),(R Z614 u108 108),(R Z614 u108 108)⟩,(R u21 Z1449 21),Z2329,Z3321⟩,⟨⟨Z788,(R (R Z4147 u63 63) u114 114),Z788,Z788⟩,Z1597,(R Z2537 u114 114),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,Z819,(R Z1658 u128 128),Z2641⟩,⟨⟨Z332,Z3930,Z332,Z332⟩,(R u21 Z1078 21),(R u101 Z1890 101),(R u57 Z2920 57)⟩,⟨⟨Z531,Z4006,Z531,Z531⟩,Z1325,(R Z2167 u108 108),(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z677,Z4097,Z677,Z677⟩,Z1519,Z2375,Z3460⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 (R u65 Z875 65) 85),Z1756,Z2661⟩,⟨⟨Z429,Z3948,Z429,Z429⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R u121 Z2938 121)⟩,⟨⟨Z557,Z4041,Z557,Z557⟩,(R Z1366 u28 28),(R Z2218 u108 108),Z3183⟩,⟨⟨Z740,(R Z4115 u42 42),Z740,Z740⟩,Z1545,Z2416,Z3524⟩⟩,⟨⟨⟨Z139,Z3877,Z139,Z139⟩,(R u20 Z944 20),Z1801,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z481 u42 42),Z3968,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u56 (R u20 Z1195 20) 56),Z2009,(R u121 Z2975 121)⟩,⟨⟨(R Z589 u28 28),Z4058,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1427,(R u37 Z2278 37),(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨Z775,(R Z4133 u114 114),Z775,Z775⟩,Z1580,Z2457,Z3611⟩⟩,⟨⟨⟨Z182,Z3911,Z182,Z182⟩,(R (R u20 Z1014 20) u28 28),Z1844,Z2851⟩,⟨⟨Z506,Z3988,Z506,Z506⟩,(R u121 Z1265 121),(R u57 Z2076 57),(R u121 Z3036 121)⟩,⟨⟨Z618,Z4076,Z618,Z618⟩,(R u85 Z1481 85),(R Z2354 u42 42),Z3328⟩,⟨⟨Z793,Z4152,Z793,Z793⟩,Z1603,Z2563,Z3658⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
