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
private def s2743184 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449600047) (lf 6376104027) (lf 3473719)) (node (lf 44531361898505) (lf 136902151184567) (lf 1892455) (lf 3211649)) (node (lf 10805780631) (lf 11806208975238779502624) (lf 1007715) (lf 12885426211)) (node (lf 8264866511433774596240) (lf 14027448519) (lf 9335178535360133824700) (lf 1736899))) (node (node (lf 9463472261) (lf 401425) (lf 123709890928797) (lf 3490121)) (node (lf 12013756563) (lf 12819325083) (lf 7047274569) (lf 100065759117336)) (node (lf 33537051025429) (lf 1630403) (lf 9224480056518695862450) (lf 16644333688)) (node (lf 6778298373) (lf 123709085556881) (lf 794689) (lf 126457259802696))) (node (node (lf 10134560903) (lf 1482805) (lf 53332689936415) (lf 3375457)) (node (lf 117110136283269) (lf 106115557138589) (lf 15638249672) (lf 10940022812)) (node (lf 86441664369572614550798358) (lf 98531217785703672605851654) (lf 8121147447) (lf 136351522422836)) (node (lf 2617548809) (lf 52232641470535) (lf 3277079) (lf 14362173526))) (node (node (lf 900803497552822404) (lf 11437512784544503578662) (lf 9371954918371161194702) (lf 3457393)) (node (lf 100615582834823) (lf 106115691405495) (lf 140203773452463) (lf 98966650126366)) (node (lf 53328528777241) (lf 1695939) (lf 1121531563521933496) (lf 12885450816)) (node (lf 3020201997) (lf 16711868617) (lf 3408169) (lf 2080868)))) (node (node (node (lf 1335429) (lf 16040468655) (lf 14698569883) (lf 3309887)) (node (lf 7674566190327676371080) (lf 136901614280857) (lf 108203214782563847118569510) (lf 109960827043856)) (node (lf 32437673631771) (lf 106115557171377) (lf 2023669) (lf 13423108168)) (node (lf 319523) (lf 16040845519) (lf 1148555360443547838) (lf 15033983072))) (node (node (lf 13221601413) (lf 1466419) (lf 139103053717709) (lf 3244363)) (node (lf 29138736029715) (lf 35738221977629) (lf 7047274569) (lf 109961363914776)) (node (lf 103914654638235) (lf 55530505183301) (lf 8389566565) (lf 2080931)) (node (lf 1368103) (lf 1728595) (lf 3252619) (lf 14363033686))) (node (node (lf 1122313) (lf 11363716799950764785684) (lf 123710025195735) (lf 3539297)) (node (lf 47830433718291) (lf 139101174472861) (lf 1941739) (lf 13087506460)) (node (lf 7010483411371519295630) (lf 40136939708425) (lf 17114800375) (lf 12214362166)) (node (lf 1333122667527847944) (lf 12618104422856248672278) (lf 3473689) (lf 17047404630))) (node (node (lf 95118293082253) (lf 105015777091763) (lf 12986944728738600452128) (lf 3375481)) (node (lf 118209782145159) (lf 106115691372703) (lf 7449976881) (lf 14228373534)) (node (lf 106113677910173) (lf 1925339) (lf 16980599003) (lf 117660629778496)) (node (lf 11879686285) (lf 15101239449) (lf 3522857) (lf 16643981419)))) (node (node (node (lf 1335443) (lf 12819226767) (lf 12839366271999406604316) (lf 3547567)) (node (lf 7674638256168252833928) (lf 1531963) (lf 9076870068535266394310) (lf 126453501706256)) (node (lf 120407194837147) (lf 869299194305052832) (lf 2056439) (lf 14362632278)) (node (lf 1368227) (lf 53331750412361) (lf 1024121) (lf 16912449603))) (node (node (lf 1105927) (lf 3959873587) (lf 8265136760400524181660) (lf 3408215)) (node (lf 117108525670547) (lf 95509714830349899919622172) (lf 66527500738633) (lf 10201366552)) (node (lf 6936696433977169445004) (lf 117111747289221) (lf 16712114389) (lf 13087703092)) (node (lf 56628540203047) (lf 14698586323) (lf 3350935) (lf 1736811))) (node (node (lf 40133852209157) (lf 6936804533563976614036) (lf 140202833862863) (lf 3457381)) (node (lf 47830433718279) (lf 139100905906333) (lf 1941613) (lf 123155772080156)) (node (lf 18144022470681) (lf 12101532530700077023240) (lf 17114783975) (lf 117659958689846)) (node (lf 1417379) (lf 9076798001593970114710) (lf 3522845) (lf 15772418144))) (node (node (lf 918828892453707908) (lf 9076653869361651925158) (lf 1859683) (lf 3506553)) (node (lf 1253401) (lf 140200686117023) (lf 663601) (lf 126454441230366)) (node (lf 123708011454623) (lf 14027432133) (lf 2072701) (lf 12885778496)) (node (lf 15906218149) (lf 16711950537) (lf 3326251) (lf 2081003)))) (node (node (node (lf 1409359877) (lf 1450033) (lf 139103053766869) (lf 3342663)) (node (lf 10134659219) (lf 12819341499) (lf 7047274597) (lf 86871619387416)) (node (lf 837756402579759250) (lf 581699) (lf 2056403) (lf 1335396)) (node (lf 3557138469) (lf 53331750363153) (lf 1024065) (lf 14228717640))) (node (node (lf 2617434119) (lf 12148170899) (lf 53332690034775) (lf 3391835)) (node (lf 117110136316053) (lf 103916399665309) (lf 991337) (lf 138548666662936)) (node (lf 1302559) (lf 56630687899719) (lf 16443416757) (lf 123157382692916)) (node (lf 127005875364007) (lf 14832804037) (lf 3547567) (lf 2080980))) (node (node (lf 4899086345) (lf 9002857884217955877012) (lf 140202699612319) (lf 3457383)) (node (lf 47830836371463) (lf 35738356211743) (lf 130307833036972) (lf 138548935098396)) (node (lf 53328528793625) (lf 12175328519692063703106) (lf 16577650871) (lf 12214689846)) (node (lf 1053944579064430754) (lf 14430150809) (lf 3211559) (lf 15435874404))) (node (node (lf 96217938927759) (lf 9076653868811560468630) (lf 107598678076773038304280644) (lf 3416479)) (node (lf 1261025489527685140) (lf 140200551833759) (lf 958547) (lf 12080021539)) (node (lf 123708011454621) (lf 15906611405) (lf 1139548161054703836) (lf 17047224384)) (node (lf 1433647) (lf 1008923978503880856) (lf 3506485) (lf 1433647))))) (node (node (node (node (lf 9518817198302440767492) (lf 11879702695) (lf 104576584825608357357961242) (lf 3506487)) (node (lf 82209907429036952849072136) (lf 136901614297241) (lf 108203214782563847118798918) (lf 83572547584016)) (node (lf 12416393367) (lf 106115691421873) (lf 811091) (lf 12886237248)) (node (lf 8265006124671624773784) (lf 14966989007) (lf 1139544861982818492) (lf 14362001475))) (node (node (lf 10000343173) (lf 106114751783057) (lf 139103322218701) (lf 3539273)) (node (lf 14161240211) (lf 12550824091) (lf 860263) (lf 105563317338136)) (node (lf 33537319477269) (lf 1728707) (lf 8389599349) (lf 16912449571)) (node (lf 55528894275589) (lf 123709085524113) (lf 1729450434685042752) (lf 136352864600136))) (node (node (lf 11208351879) (lf 33538661720085) (lf 52232909938719) (lf 3440993)) (node (lf 7822230218758660702340) (lf 139101174472885) (lf 893035) (lf 98966515908636)) (node (lf 86441664369572614550765582) (lf 98531217821735768159698950) (lf 7986798679) (lf 138550545711156)) (node (lf 3288653833) (lf 52232641372183) (lf 3375385) (lf 15772336214))) (node (node (lf 1155085) (lf 11437512784544503578646) (lf 8265145767599913156766) (lf 3482023)) (node (lf 118209782161559) (lf 106115691405471) (lf 140203773255855) (lf 100066161770526)) (node (lf 53328528777233) (lf 1794255) (lf 2056315) (lf 13087801408)) (node (lf 7315365933) (lf 16711868569) (lf 3424553) (lf 136354877866086)))) (node (node (node (lf 1597573) (lf 12819226791) (lf 9224371956933029675162) (lf 3375425)) (node (lf 7674638247921714299016) (lf 136902151184537) (lf 131407277777095) (lf 14228258832)) (node (lf 50029859676187) (lf 106115557171361) (lf 2056437) (lf 1736739)) (node (lf 417827) (lf 14966972559) (lf 1148555359906676926) (lf 819267))) (node (node (lf 11074183301) (lf 3691421747) (lf 121510330736797) (lf 3293515)) (node (lf 15944596496389) (lf 33538661785629) (lf 8121032805) (lf 14228324376)) (node (lf 103914386186389) (lf 55530236715013) (lf 8389566517) (lf 100067638165556)) (node (lf 3691372583) (lf 6107619411) (lf 3260675) (lf 15034122336))) (node (node (lf 1677795335) (lf 11363716796102272647188) (lf 140202833862875) (lf 3375461)) (node (lf 30238650343447) (lf 103915996946589) (lf 1958123) (lf 109961632350236)) (node (lf 8191210140627843104910) (lf 57729259986953) (lf 16712130791) (lf 13087719478)) (node (lf 1333122667527831560) (lf 12618104419007622332438) (lf 3490073) (lf 15033204832))) (node (node (lf 112710479126669) (lf 105015642841255) (lf 15101321377) (lf 3408249)) (node (lf 6715326495144419672198) (lf 140200686117047) (lf 909393) (lf 117658348077086)) (node (lf 106113677910169) (lf 1053962173398220994) (lf 16980598971) (lf 123158187999296)) (node (lf 15906250925) (lf 16711852233) (lf 3244331) (lf 16644923512)))) (node (node (node (lf 1597587) (lf 16040583343) (lf 123709890978005) (lf 3195205)) (node (lf 1543675923) (lf 4228358203) (lf 9076870068535266394278) (lf 136349106503696)) (node (lf 102814874558611) (lf 869299194036617376) (lf 2023635) (lf 15033172003)) (node (lf 1466531) (lf 6510223437) (lf 8389599329) (lf 16913031292))) (node (node (lf 1543577607) (lf 3691405331) (lf 9298167940976811278492) (lf 3473751)) (node (lf 117110136283283) (lf 106115557187765) (lf 8121032805) (lf 126454038577176)) (node (lf 8117288054694580748428) (lf 918844288368394372) (lf 16712114357) (lf 109963242962996)) (node (lf 56628540137479) (lf 14698602707) (lf 3416479) (lf 1925332))) (node (node (lf 4899020805) (lf 9002857885867424759972) (lf 123710025097375) (lf 3539301)) (node (lf 47832447000599) (lf 7084401006900703232156) (lf 8389501029) (lf 10469802012)) (node (lf 53328528793629) (lf 12101532530700077006856) (lf 17114783959) (lf 123157516910646)) (node (lf 1532077) (lf 15101255893) (lf 3359007) (lf 136354475212896))) (node (node (lf 1171471) (lf 9076653869361651925142) (lf 6913040483) (lf 3539321)) (node (lf 18143619768341) (lf 140200551866551) (lf 13577299093589848621104) (lf 136350046027806)) (node (lf 106113677893785) (lf 14027432077) (lf 8389501021) (lf 15772155968)) (node (lf 12684992653) (lf 15101141145) (lf 3375413) (lf 138555109113976)))) (node (node (node (lf 2483101701) (lf 401455) (lf 139103053766813) (lf 3375433)) (node (lf 10403094675) (lf 12685107379) (lf 66527500755045) (lf 10200834072)) (node (lf 981886983818403986) (lf 680003) (lf 2056371) (lf 15435874339)) (node (lf 6778363941) (lf 5436416017) (lf 991329) (lf 117661166649416))) (node (node (lf 4764917767) (lf 12550856883) (lf 53332690034719) (lf 3178845)) (node (lf 99516339626117) (lf 139100906021045) (lf 860233) (lf 17046896664)) (node (lf 52231030448159) (lf 47833655336967) (lf 2023543) (lf 12080414772)) (node (lf 127005875298439) (lf 14832803989) (lf 3383707) (lf 123159664394326))) (node (node (lf 4899151881) (lf 9002857885867424645268) (lf 140202699579599) (lf 3506535)) (node (lf 47832447049751) (lf 34638576148511) (lf 1957999) (lf 17046929436)) (node (lf 53328528793617) (lf 1695949) (lf 2039929) (lf 136351656640566)) (node (lf 1417261) (lf 15101255881) (lf 3227943) (lf 876644))) (node (node (lf 113810124972175) (lf 106115288719541) (lf 107598678076773038304280612) (lf 3441021)) (node (lf 1261021641035644936) (lf 140200551768223) (lf 958515) (lf 12080930868)) (node (lf 106113677861009) (lf 15906480269) (lf 1139548161054703804) (lf 13422362691)) (node (lf 3288719399) (lf 1117010369560772760) (lf 3522869) (lf 3288719399))))) (node (node (node (node (lf 1106053) (lf 12819243183) (lf 14967087323) (lf 3522871)) (node (lf 114910844559501) (lf 106115288703129) (lf 108203214782563847118798886) (lf 85771570872336)) (node (lf 10805780629) (lf 106115691421857) (lf 811059) (lf 1597475)) (node (lf 1335331) (lf 16040730831) (lf 1148555360443678942) (lf 14362894422))) (node (node (lf 11074084997) (lf 106114751766673) (lf 123709890863261) (lf 3162443)) (node (lf 1220629) (lf 1548349) (lf 66527500755017) (lf 10201096216)) (node (lf 85835946946058649289785356) (lf 1859779) (lf 8121131109) (lf 16912769148)) (node (lf 94569074278532) (lf 1008921229322191048) (lf 3195139) (lf 138551887888456))) (node (node (lf 11208417415) (lf 11363464594523139899412) (lf 52232641437727) (lf 3490145)) (node (lf 1237015) (lf 106115557073053) (lf 909419) (lf 100066027552796)) (node (lf 122606352326807) (lf 127007486189767) (lf 7986798647) (lf 17047126068)) (node (lf 1333122667527847972) (lf 12618104422856248672326) (lf 3408153) (lf 136353804124246))) (node (node (lf 86321394720901) (lf 11437512780695877238806) (lf 1843297) (lf 3539313)) (node (lf 100615985488019) (lf 140200686117051) (lf 1076488969238724782) (lf 105563719991326)) (node (lf 53328528744465) (lf 1925327) (lf 8389615707) (lf 109964048269376)) (node (lf 11879686309) (lf 15101239497) (lf 3457321) (lf 138553901154406)))) (node (node (node (lf 1335431) (lf 11745419407) (lf 1810525) (lf 3408193)) (node (lf 7674638256168252850316) (lf 1116994424628740248) (lf 131407277777063) (lf 117657408552976)) (node (lf 10404369013426501148690) (lf 869299194305118384) (lf 2007251) (lf 1736867)) (node (lf 811043) (lf 16040714383) (lf 1148553160883421374) (lf 16643981379))) (node (node (lf 13221798021) (lf 3959857203) (lf 139103053717661) (lf 3342667)) (node (lf 29139004497941) (lf 68723570810925) (lf 7047258185) (lf 117657945423896)) (node (lf 103914654638229) (lf 11953832472922519257092) (lf 7852564533) (lf 105565196386356)) (node (lf 3691307015) (lf 5839151123) (lf 3293443) (lf 1736804))) (node (node (lf 40133852209159) (lf 11363716799950764670996) (lf 123710025195679) (lf 3391845)) (node (lf 47830836387863) (lf 139100905971885) (lf 1925347) (lf 14228357148)) (node (lf 8191210140627843072142) (lf 12101532530700077023300) (lf 16712130775) (lf 109963377180726)) (node (lf 10994736881380318609442) (lf 12618104422856248573974) (lf 3522841) (lf 126458870415456))) (node (node (lf 112710479093893) (lf 100617327796375) (lf 15101304993) (lf 3449251)) (node (lf 7895918115861830975622) (lf 106115691307167) (lf 909361) (lf 123155906297886)) (node (lf 106113677910161) (lf 1679437) (lf 17114816731) (lf 12885721152)) (node (lf 12684992677) (lf 14295834777) (lf 3260715) (lf 16912449643)))) (node (node (node (lf 873787397950718084) (lf 16040452239) (lf 139103322218715) (lf 3342661)) (node (lf 5570207763) (lf 4094124083) (lf 9076870067985174806694) (lf 138548129792016)) (node (lf 120407060603027) (lf 869298094524989600) (lf 2023603) (lf 15033720928)) (node (lf 1859747) (lf 5436448785) (lf 8389599297) (lf 2080835))) (node (node (lf 4764803079) (lf 12282405043) (lf 9298154428528259072156) (lf 3490135)) (node (lf 99516339658901) (lf 106115557187741) (lf 7047258185) (lf 15771828248)) (node (lf 8117414157133615939732) (lf 1630279) (lf 16980549845) (lf 14228553780)) (node (lf 88859811120685952352403462) (lf 14698569875) (lf 3482023) (lf 16644735096))) (node (node (lf 1677860873) (lf 9002857885867424759956) (lf 140202833862815) (lf 3359079)) (node (lf 47830836371475) (lf 9298010295745849426076) (lf 7315693645) (lf 126454307012636)) (node (lf 18144022437905) (lf 15638077641) (lf 17114783927) (lf 12214632502)) (node (lf 1532079) (lf 14430150857) (lf 3490079) (lf 138553498501216))) (node (node (lf 87420906365063) (lf 9076626847213796245654) (lf 1053968771877191842) (lf 3187075)) (node (lf 18143619751945) (lf 140200551866527) (lf 974965) (lf 138549069316126)) (node (lf 106113677893777) (lf 15906480325) (lf 8389369917) (lf 136352327729216)) (node (lf 15906349229) (lf 16711950489) (lf 3391797) (lf 17047683192)))) (node (node (node (lf 4630585349) (lf 401453) (lf 123709890928845) (lf 3408201)) (node (lf 12013707411) (lf 12685107355) (lf 57731273498697) (lf 10939990040)) (node (lf 981886983952621714) (lf 811075) (lf 1859763) (lf 1925155)) (node (lf 3557072901) (lf 6510223377) (lf 991297) (lf 123158724870216))) (node (node (lf 4765048839) (lf 12282388627) (lf 53332690001999) (lf 3211615)) (node (lf 117108525670533) (lf 139100906021021) (lf 8121032777) (lf 86871887822876)) (node (lf 52231030431771) (lf 56630687948871) (lf 8121147495) (lf 126455917625396)) (node (lf 819750800901554310) (lf 9003002017000365523092) (lf 3457297) (lf 14362116182))) (node (node (lf 110510650499207) (lf 1499191) (lf 140202699579551) (lf 3539303)) (node (lf 47832446984199) (lf 34638307647519) (lf 7449927727) (lf 10603487262)) (node (lf 18143888220177) (lf 1679555) (lf 1693419988264583272) (lf 138550679928886)) (node (lf 4094042157) (lf 16711950551) (lf 3309863) (lf 16643981412))) (node (node (lf 927837190414786694) (lf 136901614297269) (lf 107598678058756990325784612) (lf 3539325)) (node (lf 1261025489527685128) (lf 7084410014100092207262) (lf 974931) (lf 12214255651)) (node (lf 123708011454617) (lf 1695823) (lf 1139548161054572732) (lf 13423370312)) (node (lf 4228259887) (lf 1117015867253129368) (lf 3359031) (lf 4228259887))))) (node (node (node (node (lf 1204357) (lf 11879702671) (lf 14967070875) (lf 3277117)) (node (lf 6493974569610265067656) (lf 136902151184565) (lf 108203214755541699262988326) (lf 86871082516496)) (node (lf 1269787) (lf 106115691389089) (lf 679987) (lf 13422362659)) (node (lf 303139) (lf 16040714439) (lf 1148555360443678910) (lf 15033172035))) (node (node (lf 11074117765) (lf 97318457409680) (lf 139103322218653) (lf 3195211)) (node (lf 15944596496403) (lf 68723570860085) (lf 8121032807) (lf 13087473688)) (node (lf 85837127663781805736280076) (lf 1613893) (lf 8121131061) (lf 2080803)) (node (lf 98967120789636) (lf 941365585509941392) (lf 3227907) (lf 17047289928))) (node (node (lf 13356032135) (lf 11363716799950764785700) (lf 12913153249393756454942) (lf 3514795)) (node (lf 30238247673875) (lf 139101174472877) (lf 876643) (lf 105563585773596)) (node (lf 122606218076311) (lf 1646665) (lf 7986667575) (lf 105565330604086)) (node (lf 1333122666856742920) (lf 12617996332616565440534) (lf 3424537) (lf 138552827412566))) (node (node (lf 112709673787525) (lf 11437512784544503480342) (lf 6510338081) (lf 3252619)) (node (lf 100615985488007) (lf 106115691372719) (lf 909421) (lf 13087522846)) (node (lf 53330676293657) (lf 1794243) (lf 17114833147) (lf 14228652096)) (node (lf 12685025453) (lf 16711950549) (lf 3506473) (lf 17047535718)))) (node (node (node (lf 1597575) (lf 16040452263) (lf 68725718605853) (lf 3440961)) (node (lf 7674638256168252850312) (lf 1116998273120764056) (lf 135805324288167) (lf 123154966773776)) (node (lf 102815008792731) (lf 869299194305118368) (lf 2007219) (lf 14362001443)) (node (lf 1351843) (lf 1712209) (lf 9408965512754617893054) (lf 16644595832))) (node (node (lf 7231862348606289805445) (lf 3557187603) (lf 139103053652125) (lf 3359063)) (node (lf 29138736029701) (lf 68723570810909) (lf 860261) (lf 123155503644696)) (node (lf 121506840682645) (lf 117111478853765) (lf 16980582645) (lf 12080144436)) (node (lf 6912663591) (lf 14430150867) (lf 3326211) (lf 15436775526))) (node (node (lf 1677795333) (lf 103915996995749) (lf 140202833862871) (lf 3424613)) (node (lf 30238247673863) (lf 139100905971869) (lf 2056427) (lf 117658213859356)) (node (lf 1318945) (lf 12101532526851584983048) (lf 16712130743) (lf 14228570166)) (node (lf 1433773) (lf 14967038103) (lf 3244315) (lf 15033262176))) (node (node (lf 918828891648401540) (lf 7010591510958326464662) (lf 1013431976714698912) (lf 3473785)) (node (lf 7896026202252887867526) (lf 140200686117039) (lf 892977) (lf 10604019742)) (node (lf 123705863954577) (lf 7315497029) (lf 17114816699) (lf 126456722931776)) (node (lf 11611185293) (lf 16711852185) (lf 3309867) (lf 16913358972)))) (node (node (node (lf 1089541) (lf 8781505959783715618958) (lf 123709890977949) (lf 3227975)) (node (lf 82814444134824463330082835) (lf 4228341787) (lf 1908841) (lf 17046831120)) (node (lf 102815008776339) (lf 565315) (lf 2056419) (lf 819235)) (node (lf 1351717) (lf 6510223433) (lf 1024097) (lf 2080963))) (node (node (lf 2617368583) (lf 12550840499) (lf 1826911) (lf 3539287)) (node (lf 117108525703317) (lf 139101174472891) (lf 8121032777) (lf 136349643374616)) (node (lf 8117414157133615890572) (lf 47834058006599) (lf 16980549813) (lf 117659824472116)) (node (lf 100617059360903) (lf 14832804051) (lf 3514795) (lf 16913170556))) (node (node (lf 40133852274697) (lf 9002839869819446395028) (lf 140202699612375) (lf 3408231)) (node (lf 47832446984211) (lf 1564735) (lf 139104127393965) (lf 136349911810076)) (node (lf 35736342749209) (lf 647245) (lf 16577781943) (lf 126456051843126)) (node (lf 1532067) (lf 16711868629) (lf 3522847) (lf 17047486560))) (node (node (lf 96216999387271) (lf 9076653869361651826838) (lf 59930162274341) (lf 3219847)) (node (lf 10330320810210796666888) (lf 140200551833775) (lf 958563) (lf 17046945822)) (node (lf 123705863938193) (lf 13758931085) (lf 114852565098911132447113276) (lf 138551351017536)) (node (lf 15906218125) (lf 16711753881) (lf 3473717) (lf 17047715964)))) (node (node (node (lf 4630683653) (lf 532529) (lf 139103322218709) (lf 3457353)) (node (lf 10403111059) (lf 16845873339) (lf 7047274597) (lf 98966247473176)) (node (lf 1286173) (lf 1614019) (lf 1728691) (lf 16643981347)) (node (lf 6778429477) (lf 123709085573265) (lf 8120967233) (lf 13422592072))) (node (node (lf 9597689991) (lf 6863008549520194945170) (lf 53332690001951) (lf 3318163)) (node (lf 117110136348821) (lf 106115557138605) (lf 136904835915977) (lf 10469269532)) (node (lf 52231030431759) (lf 56630687883271) (lf 8121147479) (lf 12080472116)) (node (lf 1035923583015338118) (lf 1761367) (lf 3358995) (lf 126458199326806))) (node (node (lf 110510650499205) (lf 11437260579116744491030) (lf 140202699514015) (lf 3285391)) (node (lf 84023517546408279781031942) (lf 11732417495893935505438) (lf 140203773452495) (lf 10940039198)) (node (lf 35736342732825) (lf 1794253) (lf 16712016057) (lf 17047142454)) (node (lf 4094009381) (lf 15101255833) (lf 3375401) (lf 16912449636))) (node (node (lf 927837191354310790) (lf 106115288719513) (lf 107598678076773038304034852) (lf 3383707)) (node (lf 1261025489527668744) (lf 1581121) (lf 974899) (lf 12215148598)) (node (lf 123708011454609) (lf 6375989319) (lf 1139548160517701820) (lf 1736771)) (node (lf 4228243495) (lf 1794139) (lf 3408183) (lf 4228243495))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9da3fcc3390789 0x96a137c26f0a2a 0x9ca128c2510a1e 0xbbc0ec4277846a) (w 0x19e432642e585ca 0xf3427e83c68c9b 0x170c2dd862f078f 0x13f621f83cd81fa)) (q (w 0x15fa037c37700dd 0xf1a2bfc5830a16 0x19fc3174583887e 0x1fee1e3861b0c5f) (w 0x180c243850504c9 0x18d42da85b70cb2 0x12a40d783c70c66 0x17f22dac5470672))) (q (q (w 0x1ff62e185b78cfe 0x1ffe28985190b09 0x4cc09b829d0239 0xf2431785c2823b) (w 0x13fc28383c89003 0x201611582629007 0x159c2bc480781b6 0x922405c5351013)) (q (w 0x141c27c82a9015a 0x8f411d811a901b 0x160e0668582901f 0x15ea404c52f1011) (w 0x1d9c3db852f0586 0xbb40ec48118f6a 0x11cc24142e385c6 0x1ccc1f587349027)))) (q (q (q (w 0xfac3b348158e82 0x1e6240bc7750eca 0x1ed240cc3ef07ee 0x206640c87a307da) (w 0x1adc35483eb0d55 0x159c2be481b9032 0x1bcc0b88774903b 0xb0c40e481f8fa6)) (q (w 0x1a8c35c86bb0a72 0x14dc40e48218d56 0xfb43d548238586 0xfa43cc43ed8f3a) (w 0x16221f6c3ed07e6 0x18ca1f9c45d05e2 0x17ca412c6590cc6 0x20a613088278b6e))) (q (q (w 0x9ca415c2f904dd 0x1912416c55505f2 0x20b43a346458c8e 0x159c2bd482d8ef2) (w 0x20c628a8254905f 0x20ce39983f70e81 0x1c343d982e50f71 0x20de115824a906b)) (q (w 0x91612684fb0489 0x9362a4854d0f91 0x20e63a080b90f69 0x20ee29785350f69) (w 0x20f629b85350e69 0xd642f7863f0c55 0x8e412a483f839a 0xb0c2be48418166))))) (q (q (q (q (w 0xbc418948438a6e 0x16c42f8484582d6 0x20a441b45f1839a 0x17d433c866a9053) (w 0x8ac2a08828908f 0x21262aa82729053 0x15f2425c2f10299 0x762426c2cf0a6e)) (q (w 0x2dc39a484f8ad6 0x7940ec40b5816a 0x214633c85f4816f 0x1e3e390878f0029) (w 0x762429c6470bf1 0x15242b042f385e6 0x215e268857e90ab 0x192c42cc67f0ca9))) (q (q (w 0x21762b4840a90b7 0x20722f7c5ef0399 0x213242fc535083e 0x4542054861884e) (w 0x11544254115876a 0x16cc2ff43b582e2 0x20dc11585f504c6 0x522d9c5410a4e)) (q (w 0xc52373c6df0dce 0x1782425c1730592 0x714431c5f50cf2 0x67c10f84af048e) (w 0x101e203846090cb 0x1612230c1970389 0x199c2d348678ace 0x762434c0030bd6)))) (q (q (q (w 0x19b42f1486b859a 0x21ae15d886a8bc7 0x762436c22b04c1 0x11f2168c2bd05a2) (w 0x16c42d7486f833e 0x16c632386348b5f 0x67c0e246358c06 0x201a439c4af10e3)) (q (w 0x15bc0ec48078a8e 0x18d631a826490eb 0x188227ec0cd09f9 0x16e42e646218c8e) (w 0xc4c16282e28b9b 0xa43bc169062a 0x3fa2d3c5a90b4e 0x80c18645a98b8a))) (q (q (w 0x15407e48798416 0x21f611a825290f7 0x18122f4c5b90bd1 0x12ec1a846058b72) (w 0x17ea43fc05b072e 0x21a40e645b98b72 0x17ae2f581cc90d3 0x762314c62906b1)) (q (w 0xae40ec48818566 0x198c33042b98596 0x17d433c85c48597 0x1872330c0ff0beb) (w 0x19342f048838c9a 0x221e0158254910b 0x187a0f6c1ed04a9 0x22262e4861f8cc6)))))) (q (q (q (q (q (w 0x21f2050c0a1047d 0x9f413b488b84fa 0x59c0b086c6911b 0x22460cf87de911f) (w 0x17242f2c6630bc9 0x225631a83ca9127 0x225e2a380d30456 0x3f243ac4cf10e9)) (q (w 0x56427e4899819e 0x171e33685c689fb 0x226e2a382d904cd 0x97a44ec5670b0d) (w 0x1d4212fc26709fe 0xb4a133c7690502 0x17d4125489f83ea 0x992451c0ff1143))) (q (q (w 0x9f42b048a58456 0x22a62cb87b6914f 0x22ae0cf84b5038d 0x16ee2dd85fd04c9) (w 0x922456c049011d 0x214e27a85cb10a6 0xef2444c88901f9 0x19fc2ef48af814a)) (q (w 0x22522fec5fd1163 0x83403e48958a8e 0x220615f888080fb 0x11e02381910379) (w 0x7120dec533114d 0xfbc3d548a78bd2 0x22d61eb87aa9167 0x92c45bc50508f5)))) (q (q (q (w 0x19b42fd864f1173 0x17ee33e867b0c22 0x193e25d805b0391 0x19b6008800d01d9) (w 0x19ee1e585030905 0xc4c18782231101 0xc5411282e49177 0x79412948bd861e)) (q (w 0x7ac2bd851b117f 0x1c00280ec9183 0x231627081d89187 0x222a113c1e7044d) (w 0x1ed2443c235110e 0x79412848c787a6 0x113c2c448c9862a 0x1a222acc55905d6))) (q (q (w 0x2202465c05b00aa 0x762466c2c30fde 0x162215ac2b5058a 0x20b437248cf88aa) (w 0x184e33b8612905b 0x20b606280cd1059 0x74c11b81a504a5 0x234e281848691a3)) (q (w 0xc4c18a82e70569 0x235e268857a91ab 0x195232cc6630cb1 0xd1c26046559162) (w 0x161c24682709163 0x198c32848d985d6 0x236e10183128ca3 0x237615f888105c6))))) (q (q (q (q (w 0xc3c18a822505c5 0x88c03c821691bf 0xafc44088dd05c6 0x7ac18a48dd91be) (w 0x15f41bc846d09b2 0x6e413848e18af6 0x239646983ca91c7 0x9c2473c2e103b1)) (q (w 0x942474c55505d6 0x1e82475c023004a 0x2da476c4bd094e 0x96c11b80b7840a) (w 0x1f7212dc31504aa 0x145c2c348ef895e 0xd4a478c551092a 0x16bc00148f3864e))) (q (q (w 0xb9c46d82708b5f 0x23de110869691eb 0x23e63f782e50fed 0x161a179c2f705e5) (w 0x83c13848fb89b6 0x159c17b858711fb 0x82c13a48ff8aaa 0x121213ac23504ee)) (q (w 0x155c471490188e6 0x7b60f6825691c7 0x4da481c20304dd 0x11cc2434905804e) (w 0x9da483c5430672 0x21aa13bc2eb0aaa 0x1a52484c23511fe 0x884345490b8442)))) (q (q (q (w 0x243e0228270921b 0x21d2341c39b0d05 0xadc0ec49118412 0x75416a4913858e) (w 0x82444e4915839e 0x146c2c349179226 0xc4c47a82091233 0x89c189491b85d6)) (q (w 0x89e175891b061e 0x240e17389030625 0x1d722ebc6110bad 0x162248dc6f501b6) (w 0x247643a81d905ea 0x96c28d84c90af5 0x96e161830f04aa 0x163248fc5910fed))) (q (q (w 0x6922c5c58b0a22 0x1ba2c6c02703de 0x10c03e406f8052 0x1f60c7858c8087) (w 0x139211fc193047d 0xc9423a44e58996 0xcce18f8332864b 0x13620dfc191037d)) (q (w 0x63c0d244758992 0x69e0c781a6834b 0x223226cc5331115 0xa8c050458d8a9e) (w 0x6f62a781bc8143 0x2da13bc27b04ed 0x6240da40b7831e 0xa8e18c8342836b))))))) (q (q (q (q (q (q (w 0xcb21a0c3190681 0x149c41b432d862e 0x20de13e88868687 0x1fe2443c49d120d) (w 0x149c41447f98a86 0x222e06d889a9053 0x20b2166c2cd1181 0x14b42fd482d81a6)) (q (w 0x75e0eb88d08bf7 0x2362446c16d11bd 0x5b446e489b8aaa 0x16b62d680029183) (w 0xa2d2c5a50005 0x16fc04b40038b56 0x7362f681cc812f 0xd622d5c62506b1))) (q (q (w 0x18ac1ac45bf8c4e 0xd6631683588bdb 0x174a201c6390805 0x19fc04b45d38cfe) (w 0x100e33c8402812f 0x172a2dec6630b79 0x191c2ea45cb8c8e 0x174630885d08bab)) (q (w 0x16922d5c6750b55 0x19dc2df45a58cee 0x176e33385da8b7f 0xa308c6670c2d) (w 0x197c0e640038cbe 0x16b631f85ac839b 0x522f6c63f0bd9 0xc8c00a436186c2)))) (q (q (q (w 0xc7e18f80148647 0x5230bc7050029 0xd7400a43218642 0xd9e1b3801486bb) (w 0x52312c77d0029 0x1d8c00a46278f02 0x18b63c980148c57 0x5231cc7970029)) (q (w 0x1d2c00a463f8f0a 0x197e35380148c8f 0x52331c7890029 0x1b2400a46678e62) (w 0x4e009836a802b 0xdaa005c00b06d5 0x654192400f801e 0x2860c980a0864b))) (q (q (w 0x20da1b5c1850c2d 0x1c2431246178a66 0x189e38686268c4b 0x18b2315c7030c55) (w 0x1ca431c462d8e4a 0x18fe388863e8c73 0x197a323c6ff0c8d 0x1c54331465f8d3a)) (q (w 0x199e37d86668cc7 0xb3200ac6c10029 0x14b443242cd8a6e 0xc0e18189168ceb) (w 0x11fa33bc19f1171 0x8b44344679833e 0x9240ce867f845e 0x940d246a7848a))))) (q (q (q (q (w 0x1e3a012c25703da 0x1fac005800f0026 0x1c1645b82468d93 0x1cc616c80db04c5) (w 0x1d2e2258451001d 0x11d43b1c1f50af9 0x1e0642382488efb 0xbf23c2c5250f59)) (q (w 0x159c43385890426 0xeb419d85a68f13 0x1f823c9c3c9078e 0x12c43cc47978956) (w 0x1df42bc48378f5a 0x148c29287de8efb 0x1494293873a90cb 0x22e60f38910916f))) (q (q (w 0x244c18182ef0625 0x88c11288e68607 0xc4a468c315061e 0x2344489822305ce) (w 0x237619383bc91b3 0x21a181c303061d 0x94a46fc2050422 0x75c11b88e78056)) (q (w 0xb3410281d903af 0x241e12d8315061e 0x2446128807d026d 0x11d248bc39706a5) (w 0x248e1bc892183e2 0x14542bd857d04a6 0x7ac42749258a22 0x1622427c57f0afa)))) (q (q (q (w 0x14dc48349278ace 0x7c40d249078586 0x146c12982550056 0x952494c57f0afa) (w 0x7620ebc23703ae 0x169a495c2250446 0x146c2c040c7818e 0x1a4035825908ea)) (q (w 0x24b629b813700fa 0x1ed2497c1af1201 0x61c0e249318b36 0x173433249338312) (w 0x1fac49586928ccb 0xc2e049358e42 0x8cc131400381be 0x1706174827281bf))) (q (q (w 0x249a477c4b911dd 0xbc437149378aa6 0xbac37b49398ebe 0x21f249cc93905d2) (w 0x115c364493b84f6 0x154c44e89370712 0x15ae2b5857c927b 0xef449681f700dd)) (q (w 0x10b405f8581026e 0x1f412c45818a6e 0x14dc21680bf026e 0x11741788936925b) (w 0x24b428d8580927f 0x24b60d784868b03 0x53c0b085810dad 0x25061bc857c8b03)))))) (q (q (q (q (q (w 0x24f62b3882f127a 0x15f41bc84190d91 0x16b24a1c567105e 0x66c23d4945814e) (w 0x199633284f2928f 0x161406584db01fa 0x16c1cb875b0de6 0x134417582f108b6)) (q (w 0x20bc49e89430f46 0x1fd42b3855307aa 0xebc2c085a10eea 0x23bc498859b0f8a) (w 0x4c31545818a6e 0x1dd2315c00b001e 0xb0c498c59b0b42 0x6b413245818b02))) (q (q (w 0x252e17883109293 0x1c5a4a6c27b04e5 0x253e0c3818d08f6 0x3f2063c0cf018d) (w 0x23ac03040cf80b6 0x23404583070082 0xe141c3838d07a2 0x11d422d81f710ce)) (q (w 0x20bc49e89430852 0x1fd42a983d5103a 0x1a4c16187b5075e 0x87c2cd87c50eea) (w 0x14dc2c082190442 0x134c23c458181e2 0xc5c18e878b0f22 0xddc014833291d7)))) (q (q (q (w 0x14e405f8137077a 0xdde2a9858e8053 0x166c49ec5970fe5 0x5a44a545818b02) (w 0xcb42d786149297 0x95200fc317003e 0x249a4a8c23504f6 0x131c23d495385f2)) (q (w 0xee01d8486898f 0x157423d86510cdd 0x19be292853d08e6 0x255616182c10db1) (w 0x254629b82c312a1 0x19ca01dc0390075 0x157407e89578b9a 0x256e02d81c692b3))) (q (q (w 0x9ec29b82c310f9 0x257e175830c92bb 0x14dc12c851b0af9 0x258e1d783bc92c3) (w 0xd42238c47108f5 0x130c263496580b6 0x131e11a894c8987 0xc7a1c8c39106a1)) (q (w 0x16c07f431f805a 0x22660258898929b 0x259e0d0804f0395 0x72a4b4c0c10c59) (w 0x25b607f896b9126 0x23324b7c6210ce1 0xc7a466c2c30e4a 0x1dcc315431f831e))))) (q (q (q (q (w 0x25c60cb847e8c57 0x167e2cf85930eed 0x18a24b9c0cb04c9 0x18fa151c2a30c22) (w 0x1f0c009800b001e 0x24be2a2892e92eb 0x25de2e4861f06a5 0x162a4bcc64508d1)) (q (w 0x185c0d2497b85e2 0x185e13e853310fa 0x97a43ec6050cb9 0x1ba24bec0fd0ffa) (w 0x3f222ec7b908ba 0x26060e4897f9126 0x1d9a4c1c5a10ec9 0x261e1eb89858b42))) (q (q (w 0xf5c3b349898b02 0x22ec10988809317 0x22360b6888d1182 0x230626785850fe1) (w 0x26360c9818f04a5 0x162a460c4cb1181 0x8d417588e9091a 0x162a4c7c74f0f72)) (q (w 0xafc44082e509c2 0x263e4c784c09323 0x7624c9c3d70f31 0xc34270851b117e) (w 0x22fe4c8858b0b12 0x265620688231151 0x11a421d84410545 0x21fc1a98329132a)))) (q (q (q (w 0x171c0d6861f0c86 0x32c07e897d0b92 0x22fc16b82f10dd2 0x1ee41cb899103ae) (w 0x1c343d687b10efe 0xa1c2b084971182 0x16c24085810a66 0x1584260898f1326)) (q (w 0xa1c2a6853307ae 0x11a2151c5811312 0x3f42e38643132a 0xe5c13b874f0196) (w 0x16c21b845d0f72 0xa8c1eb83cf0f32 0x942151c5811312 0x59c3b3443b8582))) (q (q (w 0x2234345444187ae 0x117638687b30dd2 0x5941eb8441050e 0xa8e2c082a302b2) (w 0x98a220c5451259 0x8dc12c45c78b6e 0xc9626683248c87 0x1dda266c8e704a9)) (q (w 0x139245fc5a10b2e 0x24dc43388e78426 0x25064a0882e925b 0xa8a46bc2a511ad) (w 0x4da151c58107c2 0x16843b4498980d6 0x185a4c8c2a3131f 0x1f1a30bc27d1212)))))))) (q (q (q (q (q (q (q (w 0x7c426c49958b2e 0x159c48486170af6 0x1ea230bc27d0a66 0x11d40f882510776) (w 0xb0c2b3882f1282 0x24a43e482870a66 0xa1c2cb87c70586 0x160429982a31322)) (q (w 0x16061ba83328547 0x264606582d90285 0xc6418b834d0ef5 0x23c0108070932f) (w 0x3141374021811a 0xafc46449998352 0x14dc12d48c985ca 0x266e2aa889c84b7))) (q (q (w 0xc0e17585550605 0x18a24cec02d0349 0xcbc0d2499f866e 0x95c0f681a49343) (w 0x26961d883bc9347 0x1582469c8d30ff1 0x18bc1e449a78a96 0x23f610988fc9353)) (q (w 0x8d42a7890f0b19 0x159c484857c921f 0x246447449ab8a66 0x6fa48cc1b909c2) (w 0x26be47e89ad808a 0x26c6164842d1039 0xfe24d9c1eb0619 0x120a4dac5610a62)))) (q (q (q (w 0xc524dbc3c7104a 0x121a4dcc1751256 0x82415a49bb904a 0x5a4178830f0b16) (w 0x152449349bd90ee 0x162447e8874937f 0x21a4e0c2f30b16 0x216433d49c3804e)) (q (w 0x5fc46c467b8c5e 0x11cc24c847a91b3 0x5140a38132938b 0x51e06983ca8267) (w 0xc5418782a1016d 0x271e2db86688543 0xc7a4e4c3d70efd 0xc7e12882550472))) (q (q (w 0x3e24e5c0ad01f1 0xc7c1de49cd82ce 0x273e05f82c1063f 0x5324e8c3e70efd) (w 0x1dfa4e9c58b042a 0x12f42ae49d587d2 0x27662cd878693af 0x12424edc5250f15)) (q (w 0xd162a884df068a 0xd3a036c06d0239 0x11442c5411d897a 0xa74160811a869f) (w 0xc5c18c811c93bb 0x277e164857e823b 0x9424f0c2c90af9 0x11542c542a18542))))) (q (q (q (q (w 0xc7418b886e93c7 0x21be4538652863b 0x1dfa453c5b90ca5 0x9524f2c6a507de) (w 0x17840e549e7850e 0x27ae0bc846e93d3 0x23aa2eac5d50c05 0x1e2c256834d1106)) (q (w 0x1dfa18bc3170632 0x15c07e434d87d6 0x161447385889107 0x23ae29989e691cf) (w 0x151c18d8319028d 0x8ac295824893cf 0x5042ea826293db 0x27be11582488bab))) (q (q (w 0x12f42ae896f0239 0x25be1f2877e823b 0x275a4f8c45508dd 0x1e0c0a3862f0cd2) (w 0xc6c18c877f07a6 0x25bc3bd87490a82 0x2754352496f93b6 0x12cc2ae46a592de)) (q (w 0x112442e496f8a82 0x217629a89b08893 0x26c61c183850b15 0x1a9635289d10f19) (w 0x279218ec52d0639 0x265c30d862f13ce 0xd343bd83970976 0xd3635287870e92)))) (q (q (q (w 0xd361a689c90f05 0x1d2629982870ac1 0xd343c686a513b1 0x1a962b38558869b) (w 0x202a08ec53f0239 0x26cc417477b883e 0x155417c8278932f 0x1d9c2cc87b69367)) (q (w 0x1dd42cc87f29393 0x2756401826493a3 0x3c00580130c4d 0xb3c36349d98f66) (w 0x13ec27a826293b7 0x3c009865e89eb 0x112232fc6b50016 0x233a1d9c4150766))) (q (q (w 0x266a224c5190a26 0x149c2ae451385e6 0x279640182629337 0x18bc2db80d30a8e) (w 0x7d414c81d893cf 0xc524f9c57d0af2 0x272a097c251025e 0x19fc12449cb82a2)) (q (w 0x252606e89488cff 0x27d610a838d09c9 0x1c2a4fbc5490e4d 0xfbc38549f987d6) (w 0x3e44ab855c93f7 0x221c41283c693fb 0x2641b548258672 0xbdc39349ff84aa)))))) (q (q (q (q (q (w 0x61438e86169403 0x3043854a038e4e 0xf9c38540c186d6 0x28162cb871286d7) (w 0x280e501872306d6 0x13f602d833909f9 0x1a6a503c2770e4d 0x134c23d4a0993f6)) (q (w 0x193438b85291417 0x24cc442894e941b 0x221610f852909a6 0x256e0c3818912b5) (w 0x1c7a4ffc4cd13fd 0x1c04507ca030b3a 0x255e4ab80fe9423 0xf22509c5550e4d))) (q (q (w 0x23fc3914a15886e 0x19ba2cac5950e4e 0x9c40dc871b09a6 0x1c044a882e70e46) (w 0x1c5c25981870b2a 0x280c38f82351426 0x254629287168b2b 0x1c5a501c5390e15)) (q (w 0x6dc0604a178966 0x26411a8a0104e2 0x306509859504ea 0x306060827b1421) (w 0x23a40228a0313fd 0x1c74440827b046a 0x281c39381850182 0x1c6a060ca0f0e02)))) (q (q (q (w 0x19642424595890a 0xfa438549ff8c02 0x280e1f2870a9403 0x157433985e912b5) (w 0x254406086fd0a82 0x280434d8a030e0e 0x27dc2b04951942e 0x281e25d87069407)) (q (w 0x25464a8836b0e3d 0x1a6a507c0d304c9 0x280c1448a118546 0x284e29b89510e26) (w 0x16c4fcc9f90e0d 0x99430185cb01fa 0x59c509854701a6 0xa24143869b0e02))) (q (q (w 0x1bf40c581891406 0x254438985370182 0x1c6c27684848513 0x24cc02d8707097e) (w 0x18042f28659038e 0x62c0c480d304ca 0xa2424b818d030e 0x282406086fd0a8e)) (q (w 0x13b61f18a108513 0xa2438789510e26 0x25442cd87128513 0xa2614489338e3e) (w 0x16524a8c4f90791 0x6340c484db09c2 0x151c276870e8b2b 0x1c4a276c0c10dfa))))) (q (q (q (q (w 0x151c38784ed07ba 0x1c2a276c0c10dfa 0x28342ff4a1187ae 0x283624b818d030e) (w 0x13b413280d31411 0x30437e818b0312 0x1c8c5068a110e1e 0x221439140c18512)) (q (w 0x62450742898512 0x1d2438044ed8316 0x3044fb87170512 0x30649989f90976) (w 0xa2638b84d3129d 0x1c7c1f485930e25 0x2812442c70b07de 0x14ac144493387ce))) (q (q (w 0x12ac144c0c10df2 0x24cc38f864d0e2e 0x256c38349338e16 0x166438049f987d6) (w 0x22144fc869a940b 0x164438f89330bc2 0xfac50348858e16 0x221438585910e3e)) (q (w 0x215e1528856910b 0x24ce1bd81f708e9 0x15f44fcc42d0d7d 0x283625d895a940f) (w 0x18042f283eb0e0e 0xa2c37e869b09da 0x280a507c70b0502 0x2214391870b0a6a)))) (q (q (q (w 0xaa45034a03941e 0x16542c24a07854a 0x225c1e4834b086e 0xa94168824709f2) (w 0x10b439385670afa 0x273407e80ad0d7e 0x214432c85cb0b62 0x34c2ff86010c06)) (q (w 0x6140c5818909da 0x30437c81870e3a 0x2214391870b0a6a 0xce443f434b82ce) (w 0x15f416884e10e36 0x1afc17c842d0b0e 0x3fc06680ad0dba 0x6142e5862101fa))) (q (q (w 0x14d406086f90e3a 0x1c8c2b3805b0e16 0x179c50644ed910a 0xd2c37e872709da) (w 0x1a6c1f581670e0e 0x1c4c38589f707de 0xd2e501870106d6 0x15fa1b5c5190779)) (q (w 0x134405682a513f2 0x14b423d824b048e 0x1784428864d0e2e 0x62c1f5870712b6) (w 0x30437c818d030e 0x125c38588850e46 0x6364fd869b0696 0x1be21a5c42d0af9))))))) (q (q (q (q (q (q (w 0x13b629a80c1140e 0x6342cac59b0e3d 0x1c5c255894e8dbb 0x149c40584d10957) (w 0x194420f80c10df2 0x207415282470bee 0x14d40c3818b083e 0x149c44287230e16)) (q (w 0x30437c818d0e3e 0x1b74389418d8e4e 0x149c255418d831a 0x2272255c0c10df2) (w 0x244a36ec55505d6 0x614175882f1232 0x11d2442c5570e3a 0xc344a0889783d6))) (q (q (w 0x159c2978913110a 0xbac48c871d030a 0x1bf429f871f0502 0x150c38d87270a8e) (w 0x28220c2c18d0a76 0x1c1c32985e912b6 0x158424b84bf0512 0xa042a1871b0a76)) (q (w 0x14fc38f85470dfa 0x6160c28723031a 0x1c7c0c285310e15 0x28140c2c18d0a7e) (w 0x62433a8716831b 0x1c0406086f90316 0x13b43854289830a 0x63439185670512)))) (q (q (q (w 0x6160c287010e4e 0x1c2c0c283d70e1d 0x1c4a144c595031b 0x63438f859b1402) (w 0x1c2c29a834a89db 0x61c0c58247054a 0x1be40c6871f0a4e 0x1344255418b8182)) (q (w 0x10b42bc818d0e3e 0x62c2fb86510a6a 0x62e38587270ace 0x167438985590e01) (w 0x1c7c0c2870f0b36 0xb5c41486fd031a 0x2b40c4844f124e 0x13b434d818b0d7e))) (q (q (w 0x30437c818d0e3e 0x6143878553030e 0x1c4a060c7270ace 0x164439180c10512) (w 0x20ba060c18d0e3e 0x9f448741858a5e 0x6262a48748830f 0x16220c5c52512dd)) (q (w 0x151c398418d8a92 0xd2e29686788513 0x264224dc49b0cdd 0x159c4a044ab82ae) (w 0x51e2a3814689db 0x250a2cac5091249 0x154c496466f8a6a 0x19e613e89aa8ceb))))) (q (q (q (q (w 0xc7a34dc5371251 0x155c48c431f8a72 0x19ee2a1867a8d7f 0x4ba37cc539139d) (w 0x14b433b412f8582 0x1bf62aa89c08cef 0x24ba380c54713a9 0xbdc35f4707893e)) (q (w 0x30405589448d7f 0x7c44ce83bc8e17 0x21344b0857f0a32 0x14d421680bf059e) (w 0x1c3e4998136859f 0x1e044cd47138afe 0xec43447178a4e 0x91c0fe82930126))) (q (q (w 0x21b413281c50496 0x8ac30285e90b72 0xee06081af0a8a 0xec0e281dd048d) (w 0x6bc11585e90b72 0xec00c824a8077 0x9741a6822b0b72 0x194c274847a8033)) (q (w 0x1c1c262852d0032 0x6bc24f81c7038a 0x18bc380401988e6 0x3241e5403b8b6e) (w 0x7762a18339075a 0x1f8a0fec55512a5 0x120a262c53f0a86 0x13a623984838672)))) (q (q (q (w 0x1482380c0d301f5 0x7a38dc5670aaa 0x30407f80fd0126 0x1c7606483c88127) (w 0x111e2df863d088d 0x16fe2a183390795 0x13e419484d508f1 0x8cc132463d8a06)) (q (w 0xec334471f81ae 0x1d42391c0d30316 0x1f12393c53f0a82 0x1cc6393875b0a8e) (w 0x58e34381630d79 0x58c0a9815b0d09 0x125426588c482b7 0xbc446741638aa2))) (q (q (w 0x1e0632686768d0f 0x20a606684430791 0x3f2434c6190681 0x1a9a442c0cd02ae) (w 0x3042d246a78182 0x16be06085ae8b4b 0x16b22d3c0c10b4d 0x3042f745ad8182)) (q (w 0x17c606085f08bdf 0x7322f5c0c10bd5 0x3043c941cd8182 0xe06080028f27) (w 0x7a41fc0c1107d 0x304063401f8182 0x306060867e818f 0x1f1233fc40508c5)))))) (q (q (q (q (q (w 0x1ab2462c6b707b2 0x24661eb890f87de 0xf8c35548c5918a 0x16b42f749258f52) (w 0x156c46289249253 0x24960cf87bc918b 0x1f5a496c54910cd 0x3c331492f8b42)) (q (w 0x198e3e880130016 0x197a499c5af06b1 0x227449384050712 0x14dc417882306f2) (w 0x106435549438586 0x9942828484928b 0x19cc334860510b2 0x107c2cd86ae929f))) (q (q (w 0x1adc41189538d56 0x10c24a1c9430a92 0x4bc12888e10776 0x23861618537050e) (w 0x159c47089530d6d 0x7c40f5882306f2 0xb941618537105e 0x25144a186b50d3a)) (q (w 0x271c2ae46b59046 0x1a84403869891c3 0x250e16b82eb05e2 0x15724a2c19f0495) (w 0x1a0c35449538a82 0x256e05686cc8d07 0x25be0fb81f5026d 0x28e05184090235)))) (q (q (q (w 0x10262d5863b0821 0x10460fa81eb0621 0x1dda2c7c2f30b1d 0x1eca2d5c59d0b22) (w 0x34c131463b87ae 0x72a4c8c22b0a8e 0x16443f7499d833e 0x18a430883408fdf)) (q (w 0x230417884628c23 0xd961b483650fe2 0x97a1b4c1af10d9 0x3f2436c1af0196) (w 0x141424148c182aa 0x27062a485869357 0x7224e3c1af0e45 0x26b413949cd835e))) (q (q (w 0x21bc23d49cf84e2 0x131c4d6827090df 0x172c4e544c7846a 0x72c4318246935b) (w 0x2756296819f0456 0xea4fbc5510b0d 0x16bc43449f981a6 0x27ee06b83c890d3)) (q (w 0x11ba500c5511139 0x78c23d4a038842 0xce446941e383be 0xcfc06e88e491a7) (w 0x155417c88ce91cb 0x281e02d81ca940b 0x234e317885911a5 0x282643886551201))))) (q (q (q (q (w 0x1fc23b9c5a10ee5 0x16b42ee4a0d8a92 0x17e42e5894c8bbb 0xd944e04a0f8492) (w 0xefc26584cf0fe2 0x18ec3e1436588ca 0xf9c3d9436586ca 0x28341b284cb8fa2)) (q (w 0x91a1b2c4cb0ee6 0x14b412344cb904e 0x14b426544cf833e 0x67c505463b833e) (w 0x91a3b9c52b08e6 0x8bc00147c3845a 0x209e02d83528007 0x282e2f581ad0b4d))) (q (q (w 0x1fc4264877b0f65 0xd943f587d10fde 0x32406885ae8993 0x1f4602785a68f67) (w 0xd943f5859b0991 0x11bc1d183fa86cb 0x132621389de87f7 0x3ea3f5c1b311c9)) (q (w 0x7223f7c04b01a2 0xd061a08035007a 0x24023f8c45503f9 0xb0c4ed48e58382) (w 0x1b943f887789203 0x6d24edc76b0e8e 0x7ee0e381cb03f6 0x1a6a506c03d038d)))) (q (q (q (w 0x109c3894a118586 0x1fc43a24a1382f2 0x1cac37087430e72 0xac40e68606942f) (w 0xac61648a12839b 0xc52303c2310bdd 0x251c2f74a138586 0x1ae435a86ba8bdf)) (q (w 0xbac13949478d3e 0x9dc3ae4a1984fe 0x13444b84a1b8fee 0x7ea4b0c57f12c2) (w 0x5f450949718bb2 0x1fc43774a13850a 0x28763aa87cb0fc2 0x9e250cc5551431))) (q (q (w 0xbac3814a1f8aaa 0xd942aa889d0a26 0xbac38182f29443 0x86c2f54a2386ca) (w 0x288c50f4a25843a 0x1f0e15387c2944f 0x1f5c39c88230fa9 0x28ae14282509453)) (q (w 0x28b614288cd04a1 0x71a506c0351419 0x28341e580390066 0x283621f86f48073) (w 0x28be2aa82eb124d 0x28c60c9819104e1 0xaae0cc82ab0489 0x28ce2aa82eb0b11))))))))) (q (q (q (q (q (q (q (q (w 0x23a2244c1af0911 0x13844334a3584fe 0x28e64358a378aa2 0x1dba06bc0d701bd) (w 0x208c40e87031472 0xc3a06fc3650a6e 0xd94142817d1192 0xb961b282e49193)) (q (w 0xb8a0ecc36503b1 0xd9443b42e386ca 0xb461b282d090ef 0x220215cc3650571) (w 0xd9415a488186ca 0x23561b288d4856b 0xbca05bc365016d 0xd9448942f386ca))) (q (q (w 0x21ae1b2886a9227 0x242248ec3651239 0xd9445d490986ca 0x2e1b2800a9177) (w 0x2342483c365120d 0xd9445e48d186ca 0x213e1b2884e917b 0x3a495c3651255)) (q (w 0xd94009400f86ca 0x1d2e1b2874a8027 0x185a446c3651119 0xd9433c461786ca) (w 0xc0e1b283028cf3 0xa8237ec3650df9 0xd944de42a186ca 0x23661b288d8937b)))) (q (q (q (w 0x27ca4dcc3651371 0xd9428949f386ca 0xd961b2858e8a27 0xc3c2c7c4e11199) (w 0x273a51cc2f10b16 0x8d42aa82eb11ea 0x199e00586669477 0x111a51aca350c8d)) (q (w 0x241a223c83f05b6 0xb0c29b883f931a 0x28a6514876a947b 0x191e00580130c8d) (w 0x161251fc0130c59 0xafc1724a418a2e 0x4c00786669487 0x19cc30288068ccf))) (q (q (w 0x340c88a34948b 0x28d600881930012 0x28fa418c5091061 0xf2a51fc00b001e) (w 0x63c12b4a478676 0xbec4934a498326 0x162c4fa814c9497 0x24740ec855105ea)) (q (w 0x247617d89d285eb 0xbd24e9c4db0b15 0x37452342f5923a 0x293e03c8086949b) (w 0x272a528c2d10e25 0x28d41814a53819a 0x3340a889fc946b 0x3645234a558a7e))))) (q (q (q (q (w 0x295e4a386a2948f 0x118a52cc2771059 0x296e493889d0712 0x2c009800f0029) (w 0x31411a8a58802b 0x296606282770d46 0x2122201c5650805 0x334062882d1272)) (q (w 0x109c51b8a508acb 0x191e0078646905b 0x1c92170c2e103b1 0xb824aec18f12ba) (w 0xe8436442e185ce 0x26ec0a34a51873e 0x297606980f89377 0x292a52fc4590d91))) (q (q (w 0x94412b886b0a2a 0xaec1618a490f12 0x292612b851504a2 0x292e27684750309) (w 0x6c626e81b10909 0x121620b84250025 0x298637082f10319 0x13d242ac52f10a9)) (q (w 0x25dc07e4a638b6e 0x299630f835092ef 0x219a533c10507f1 0x297a534c4df0aa2) (w 0x10142184a5f88be 0x10dc21f8a6094d7 0x19644d5826294c3 0x16fc31b86330c0a)))) (q (q (q (w 0x219c16b84db0a8e 0x24ca319c549137e 0x17d407c49ab8676 0x394073862c94db) (w 0x29c60aa869294df 0x1d5a0abc15701f1 0x24ca539c5430a8e 0x227219ec33f067a)) (q (w 0x24ce2a884e105f6 0x29d621382d11039 0x1fd253bc2a5026d 0x73253cc43703fa) (w 0x29e437941cd83be 0x170c07c41df887e 0x29e6068833f0cf6 0x191a0abc0cd02ad))) (q (q (w 0x15f2323c45908be 0x216400c4a7b85a2 0x18d631a83c894fb 0xc3c53fc205109d) (w 0x2a0e10c81ca9503 0x269a365c3f70d95 0x1aa635486b3097e 0x6b60d6833b1129)) (q (w 0x1d32540ca8111a9 0x2a162b083f70a9e 0x194c32585e914f9 0x29f6239819f08f6) (w 0x20ba543c2c91039 0x1c243d382e503d6 0x212c0b983f7061e 0xa2c29786cb0592)))))) (q (q (q (q (q (w 0x1b2e1fb84c082e7 0x244c17284e10b0d 0xb1c16486d50d82 0xe24493484b8ace) (w 0x1a6a544c5670b0e 0x241e161890708da 0x10140f881051491 0x10c430b8a4b107e)) (q (w 0x208c161882f09da 0x5cc4198709023e 0xfdc1fa852f0ab6 0x169c51241738516) (w 0x20fe0b2887a9067 0x7ec0e585db1449 0x232c38488d890f7 0xadc495470980b6))) (q (q (w 0xba40b688d10626 0x25ae4b580fa9493 0x2a2e14382c30b29 0x21e61388879139d) (w 0x1a9a546c20f04dd 0xb0c47542ab8556 0x1a9e28d85670e8a 0x19de12288570ced)) (q (w 0x1392241c5430905 0x17d407d4857841e 0x2a4625987ca951f 0x1392500c4e11401) (w 0xb945004a938412 0x992500c913058e 0x13de27d84f713fe 0x155417588ff098d)))) (q (q (q (w 0x1892263c27b046a 0x1896009800b001e 0x912174c2e91461 0x106c2be49ff8bea) (w 0x134432889c4952b 0x297c0fe4a978bee 0x2a66213881c94bf 0x67c3af80190fcd)) (q (w 0xa0c3658a849537 0x2a762708512950b 0x3f254fc4e51139 0x2a2454f4aa18096) (w 0x2a8e14c82d2953f 0xb440ec84d70afd 0x6660cc8246954b 0x13b20d6c0dd0359))) (q (q (w 0x12b431e4aa78a5e 0x1c7e2a3871e8c7b 0x35a4a9c52712a5 0x149c4f740d78a8e) (w 0x20a61d5882893df 0x2732274c54309d1 0x15541b244a7894e 0x273629389d686cb)) (q (w 0x21a21b4c54506d1 0x151424448698632 0x1dce24c87728913 0x29324ebc25d1469) (w 0x14bc5254a358a8e 0x6c62a281b09497 0x1faa469c54311a5 0xc6430847eb8a8e))))) (q (q (q (q (w 0x28ee13d8a3a8c23 0x13da19ec3190679 0x150c4db44f78a8a 0x282624f8a08936f) (w 0x1592526c0ad14a9 0x5c451c456584ba 0x127e24f8a7c9473 0x6231ac5470c69)) (q (w 0x12742744019833e 0x9fe13f89d689d3 0x127a4ebc4551471 0x28dc4f9449f8a5a) (w 0x16c3804a39924e 0x15e454b824494ab 0x67c54c8427054a 0x179400c4a7d8ace))) (q (q (w 0x225c18a4a9790b2 0x146c13c48978af6 0x21f42434a998a22 0x159c4a08a5e890f) (w 0x16ee2dd85c29283 0x225252fc19d0495 0x34c2a389bb0a0a 0x2aa60f882509377)) (q (w 0x8a42ef846104b1 0x24b2230c6350076 0xa1451e4aab886e 0x15ac0ec4aad82fa) (w 0x20022b5c53710d6 0x228a0abc157019a 0x1f2c39c805b033e 0x214432686769003)))) (q (q (q (w 0x29b41254677833e 0x1e02451c22f0192 0xa044d3478190a2 0x1772557c74f0ece) (w 0x245c0fd80c90656 0x178430e87ef01f6 0x2a22064c05b0b8a 0xf9c3b545dd85d6)) (q (w 0x2362559c7671563 0x1c244b6890d0e1a 0x2ad63d687ab033e 0x18bc2f2803910f5) (w 0x141c11685c30b92 0x16c40080ff09fe 0x1f3c3ce852d033e 0xa0455a83e70f96))) (q (q (w 0x16c33b85a88073 0x1d3c3a9874d083e 0x236201cc0390eaa 0x54434586e905d2) (w 0x178454142e982ba 0x109c1648677062a 0x67c38482e90d9a 0xba60a787ad0f56)) (q (w 0x5443478a490dd9 0x2a022d4c71502ba 0x16a4368842d0592 0xa0417483e70e2a) (w 0xf9c3a942e9829e 0x2acc01c82e90e9e 0xba621689de8073 0x20722d4c17511a9))))))) (q (q (q (q (q (q (w 0xf943d147099402 0x1d363da87d3129a 0x20063ee88ef0ced 0x213e1888223109d) (w 0x1d363a688010b89 0x14d42b387631015 0x277e11482788ec7 0x292620c84290cbd)) (q (w 0x2872540c3e50f4d 0x7ea50ec245033e 0x2f409b419d833a 0x1ec0a6406580ca) (w 0x108c4ec41fb88a6 0xe0c0474a83882a 0xc52559c07b029a 0x1b2253fc30f14fe))) (q (q (w 0x76255ac4190852 0x29942e44205840a 0x1064214801494cb 0x107c21386cc956f) (w 0x29d43b18a9c884f 0x18f43144a9d883e 0x18f61e487930756 0x1c2449384290c8d)) (q (w 0x191e3af89390aa2 0x159c2a884551471 0x14d437f8646924f 0x249c3fa46478dc6) (w 0x251251cc7210de6 0x2a2455a49458a5a 0x1c2255ac5510e12 0x2a245244ab9883e)))) (q (q (q (w 0x29ea4a1c9430e12 0x26aa524c535085a 0x26ae1a983510652 0x136026833b0799) (w 0x29fa01ac03510d1 0x16944b843cd82f2 0x29ee15886cc92e3 0x25bc03782e1109d)) (q (w 0x2a82170c2c9026e 0x344026484f81a2 0x15f4170836a809b 0x10b416481790992) (w 0xf3616483cc85c3 0x132625d84af0f3d 0x12fc1fc84270799 0x14bc3b38aaf0502))) (q (q (w 0x1e7e366870d0e9e 0x1fd24b7ca9513b1 0x2a5629a8721153a 0x1b6c3608ab90da1) (w 0xb843af4a9d8a6a 0x2a7442e87d70e52 0xa341e64aa18a6a 0x217421687d70e52)) (q (w 0x292255cc535153a 0x2ae255dc5671266 0xd2550caa104ba 0xd61e483cb087a) (w 0x24b255cc32f07f9 0x118a55ec4df08be 0x1df455fc35b06be 0x25ba561c7891583))))) (q (q (q (q (w 0x24cc55e82d1154e 0xb462b3870d0a5e 0x1d9c52d841b0e11 0xefc4c8828905ae) (w 0x25be11586e90e1a 0xf22562c41f124d 0x3643c94ac78756 0xeb44fd40d98b4e)) (q (w 0x14d434e894293f7 0x227a4a1c5510d56 0x9e42be85790476 0x8840e4489f9532) (w 0x2b2603a80888393 0x1c122d8c5b10791 0x218c1224acb833e 0x2b3611584ce90c7))) (q (q (w 0x17fc09088511289 0x36c11588070baa 0x175631d88068243 0x177231dc2a5099d) (w 0x19344e24acf8aaa 0x2a240f882e495a3 0x20bc33782511062 0x1dd43fa82c3050a)) (q (w 0x20c639085350b42 0x1df252bc5a114ad 0x2b4e55f8a5b0832 0x14d42aa8a2f05d6) (w 0x4842654ad58ace 0x10dc3798153100e 0x219c16b82f10456 0x137c54487310eb6)))) (q (q (q (w 0x1544500866f0bba 0x217436b8721077e 0x2712265c19f0a5a 0x177c325887309de) (w 0x1d6c0d780db0076 0xefc3798ad5087e 0x1f8c0cf852d08ca 0x21ba265c7dd0996)) (q (w 0x67c2968a0909ce 0x216c4e244e788e6 0x166c3fa485b8e0e 0x195c2778ad090df) (w 0x1d6c0d7888709ce 0x14b40cf816b04fe 0x1dd443787dd0996 0x13143f184bb0b42))) (q (q (w 0x195e0d7803a84ff 0x8ac0d785bb01f1 0x196400c45bb81a6 0x203200cc6010bca) (w 0x294c0ab85c510a2 0x19b45134157815a 0x7440c981910dfe 0x7460cf849a8323)) (q (w 0x214431789510491 0x2b407c85c50b86 0x19b611580d302c2 0xf2440184f90491) (w 0x17142e188510c5e 0x25464cc83c68dff 0x254a37fc6ff01f1 0x36c32b4999948a)))))) (q (q (q (q (q (w 0x289e05286768caf 0x36c4c889ad0c05 0x291605685ba935b 0x9bc407830b0291) (w 0x11644fa820f143e 0x1d6c0628a2f0a26 0x2b40b0866d0dfe 0xa9417886d70d6e)) (q (w 0x203e3908913058e 0x2174407827f1031 0x40c48e427f8996 0x291435b816b108a) (w 0x119c2c5875b0412 0x244c13f843703be 0xbc442e86d70e42 0x16ea0efc7e30996))) (q (q (w 0xbd213fc0ad02c2 0x5ac18784110206 0x117c3ad827f0d6e 0x77c417866f1282) (w 0x1b5c39085350fc6 0x40e26582f110ba 0x5ae39085351569 0xbc40b584c50205)) (q (w 0xe643d041038996 0x166c08141df8d22 0x524203814c8207 0x171217ac0791566) (w 0x40c43743998cee 0x18bc4f241039262 0x157433986690c0a 0x149425984078a7e)))) (q (q (q (w 0x13dc4a7855c88cf 0x13de069883e8997 0x16ee34980570f45 0xd62348c0b91061) (w 0xe4c2d784610756 0x13c05280a709e2 0x226407e80f908d2 0x6bc32b85c30c82)) (q (w 0x120425184c70eb6 0x54c21f87e90f1a 0x334411840d0586 0x1a4c024808a8727) (w 0x279c2e1883f01fa 0xe2c1c181eb03ee 0x219c23a82d70eb6 0x15440b584df0bba))) (q (q (w 0x54c21f83930fc6 0x14d441782cf0dae 0x19bc1be88230852 0x3342d087750586) (w 0x166c3a0869114ae 0x166c37985710206 0x199441f415390de 0x2b221bec39d0442)) (q (w 0x3bc020800500e2 0x5342088935022e 0x1a4c0b683110296 0x45c251837c822f) (w 0x162c06984db13ea 0x134422f875b0fc6 0x2504214816b1362 0xbc452b882f0cde))))) (q (q (q (q (w 0x1dd434882c31046 0x14d41df85710b42 0x40c2cd8741059e 0x133a081c86f02a6) (w 0x20fc34441178be6 0x195c2da85c31036 0x19b4359415381b6 0x1c4045416b8daa)) (q (w 0x8f446180ed0082 0xc0c474826f0302 0xdf64df8abf0502 0x14d41df8ad3137d) (w 0xe4e2a4856708ca 0x1b040c889ad0d39 0x77a0c8c3bf0dbe 0x180c322846902a6))) (q (q (w 0x291434c4153900e 0x56c0a986bd0de2 0x130442a8307011a 0x6140fb81eb0ab6) (w 0x64417282ef1226 0xfac2a382ff05ae 0x1a120a9c85d07de 0x11a41ce8683135a)) (q (w 0xe5c354415b82b6 0xc1c024846901fa 0x56c046808b029e 0x201c30185cb0c8a) (w 0x25120adc0db05ae 0x1bbc05689e70be6 0xfac0ad86bd0d32 0x103411581530902)))) (q (q (q (w 0x244c0c281f703d6 0x118c1c5838305ca 0x6444f98419077e 0xbfc42e83ef05ae) (w 0xe4c17785350ace 0x1e042e2415b88ca 0x3344e580ad095e 0x1b8c35086c50eaa)) (q (w 0x544d6865e83bf 0xe341c28152802b 0x61426881df09be 0xb5c0c882ef1226) (w 0x21741f782eb05fe 0x3c00a86e682a7 0x24b200ac0130016 0x54206815b02a6))) (q (q (w 0xbac0c284d103be 0x14d42b389f30832 0xbfc0c88913154e 0xfbc1c982d705de) (w 0x9fc378415390ba 0x24b435e869909be 0x540a98437087e 0x2a9c17581df0a8e)) (q (w 0x14d42b389f30832 0x644489818509a2 0xbfc42e83ef05ae 0x205200ac39305de) (w 0x279c2e180fd00b6 0xb5c2b38a610ab6 0x5641c982eb0e56 0x543708947019a)))))))) (q (q (q (q (q (q (q (w 0x1a8a00ac57107de 0x16843b741538b42 0x6462d086e482b7 0xbf20efc3930205) (w 0x1d1a0e9c1cf03a6 0x2a8c525427f8b42 0xc1e1f7810285fb 0x2afc3c485a11445)) (q (w 0x1df414c854908ca 0x540ef87630afa 0x14d42b383bf0206 0x2b42d086c68707) (w 0x3e427f8852870b 0xa941c2838b8dfe 0x9a41db871a871b 0x1a12134c53510aa))) (q (q (w 0x204039838f011e 0x272c0a184690092 0x17342eb864101fa 0x1ce0ac86370c5e) (w 0x9a4040c3eb0981 0x18aa0a1c103064a 0x1e0406442698b42 0x1d943b684af033e)) (q (w 0xc640a1848107d6 0x13440f58073078e 0x74c12e838d030a 0x10340ef82d705fa) (w 0x1b1c05684650306 0x10fc06681590b42 0x54c1c1842d0322 0x1ce0818015060e)))) (q (q (q (w 0x1cc0a1c5a10e59 0x216a00ac103002a 0x1ac4350852d033e 0x1b4c01d811680e7) (w 0x8ac33681af01a6 0xaac45389c48077 0x584296819f14f2 0x1b143aa84a3015a)) (q (w 0x1cc1a6803b0eb2 0xec0b587568077 0xee54f8a7303f2 0x212c34e85470cd9) (w 0xec24087090c8e 0xa9440584d110ba 0x130201dc535103a 0x215451883eb0e12))) (q (q (w 0xfbc29a803b0502 0x136c4df84370a92 0x8fa01dc5671382 0x1ce29083bd013a) (w 0xee17881390075 0x11a432485cd1299 0x5841f58625072e 0x10a455b865f015a)) (q (w 0xfbc42e803b081a 0x116421b85491512 0x196a01dc2f1137e 0x34c38383a90b62) (w 0x1ce2a1872b00e6 0xa0418181451055 0x1cc04ec2f1137e 0x1cf41ba873b064a))))) (q (q (q (q (w 0x244c500880b041e 0x199c5538429056e 0x136c01d86fb128e 0x2704544843708b2) (w 0x15c417883ef137e 0xee2a485670a6a 0xe32039c5a10ed9 0x16843814117911e)) (q (w 0x159c17d89f282d7 0x13c41981c48307 0x130c18e80ff0352 0x179432885cb113e) (w 0x17dc2fc84c904fe 0xfac06280d301a2 0x45c14888a3048a 0x1d8c169888f070a))) (q (q (w 0x10dc2b3857d054a 0x26fc039819f0a5a 0x152429a816b0306 0x34608180150076) (w 0x8a413f81331365 0x9141238707014a 0x194c32585b910b2 0x29240ad820f138a)) (q (w 0x54c0cf80d11576 0xa9426883070a5a 0x227426d85670afa 0x1164134807306f6) (w 0x5ac0c18a89137e 0xec40585490a6a 0xec0a18103002a 0x1ca068c103002a)))) (q (q (q (w 0xda430086590e0e 0xb5c55e815b0286 0x24b426d85491512 0x9a422f81fd04fe) (w 0xec06884190852 0x251200ac103002a 0x2b44e5803b8bea 0x6a4062882481a3)) (q (w 0x200a08bc27104e6 0x3342e180d10c5e 0x29b44a2413394a6 0x3fa0a1c0ad02c2) (w 0x235c267415394ca 0x22aa0e2c22b093e 0x3fa0e9c8870caa 0x77e15480ad13fe))) (q (q (w 0x8fe29a842d13c1 0x139a17dc88906a1 0xbf60d7849f09de 0x22541328503090d) (w 0x40c1f786ba8607 0xe6452a4307802a 0x53c1938976863b 0xc74052870f077a)) (q (w 0xb24174823f0a32 0x1f840a186db085a 0x12ec069822b0a6a 0xfac3d3839700b6) (w 0x119449787790206 0x13bc3c042e9802a 0x2b40b080c912da 0x20fa064c19f00b6)))))) (q (q (q (q (q (w 0x72c2f280cd0b92 0x5d437b869711ee 0x10b41648a7f02d2 0x67c24080c90db6) (w 0x1e5439487e10982 0x1e9c02d8561092e 0x24bc3bc828107d6 0xba43af854f08ca)) (q (w 0xc1c00a81030a6a 0x18ca00ac0150e8a 0x12a418184370a0e 0xce42a381af0b6a) (w 0x26ec28383028193 0xc0e040818885d3 0x136c12f887d0e0d 0x6bc4df892d05ae))) (q (q (w 0x3241f58982860f 0x1204181810301a6 0x90408183ef14ae 0x2aa2181c571002a) (w 0x208c0c28a4b0776 0x279a18ec2870586 0x2a240c882d7087e 0x9a20c8c549157a)) (q (w 0x2b0a1b4c4190852 0x15f42b582bb1266 0x170c0c883690ec6 0xfac4c1805b01fa) (w 0x974069830302b6 0x159c2328535077e 0xc74447816b0a92 0x90408183ef14ae)))) (q (q (q (w 0x56e00a82cf0ae2 0x5ac0ad861704fd 0x56e00a8103063a 0x1a9c12889210af5) (w 0x90434d84290776 0x5ae29a82c3050e 0x11940ad892f0ef2 0x1f3200ac103002a)) (q (w 0x1ce43e987cb03a2 0x56e235858a8207 0x7e405687ef0555 0xa9416489130da6) (w 0x6463c587190fb6 0x221a090c1230241 0x23744b04123835e 0x210c28c82c30a6a))) (q (q (w 0x684195847c83a3 0x10a4331427f896a 0xbbc1a742ab8832 0xc760ae88828607) (w 0x40a1b4c339136d 0x1c24405882309a2 0x1f5c3b587150a6a 0xdee11587168207)) (q (w 0x16cc4288121099d 0x1bb440380db0bfe 0x219c16b82f1086e 0x1f342a884df1512) (w 0x14fc0cf822b05fa 0x1f4c3eb8acf0ea6 0x6c411889288243 0x2164132871f0fd6))))) (q (q (q (q (w 0x19a40d086050c5e 0x14fc2ae849b0ce6 0x6c60d784730a4a 0x101a1c1c0b91459) (w 0x2a2443382d7086e 0x6c43e6855109be 0x7c41c186af01a6 0x134423a81cf03b6)) (q (w 0x48439c82c3105e 0x1f3c3c385350ae2 0x1494548885d0da2 0x2b3c3a984290f96) (w 0x16743b581030556 0x40e00a87d30fae 0x136c3fc85030905 0xba606982e88243))) (q (q (w 0x1ac41c1c19f1389 0xe141c18190870b 0x193433985b90b9a 0x64629f855d0cd6) (w 0x1b521c1c9430d65 0x27bc50e4385953a 0xe0c1c28a4d015a 0xa943bd84d10322)) (q (w 0x181442e8535103a 0x12e42ae86730b72 0x107c41188b70a7e 0x6c606981b08323) (w 0x54426d88e501f9 0x285c1c1ca21019a 0x27140cd81b10e56 0x1b0c4a387090e7a)))) (q (q (q (w 0x1cfc37d872f0e76 0x173432688590322 0x1574339866b0cd2 0x13443b1853f0ae2) (w 0x217417f84b90ef6 0x14d41f48823116e 0x2b2c3b64191883e 0x19ac2dc864d0b3a)) (q (w 0x12e4293855d0ce6 0xe3616b8466870b 0x6c43a3838313b5 0x1d843b889c50336) (w 0x19ac32686730b9a 0x14942ae866910b2 0xe343a343838a7e 0x1b9451089f7019a))) (q (q (w 0x37c56284e1086e 0xfa441083830ede 0x1db4396856b1202 0x15c41c2859d0e06) (w 0x13443b185670a7e 0x107c40e82a50ef6 0x40c0c884b90a6a 0x6bc17440df802a)) (q (w 0x6bc19c82e88323 0x2a841708a9a8707 0x19dc05280ad0db6 0x1ca420f85350482) (w 0x295454043858d76 0x74413d80a50ebe 0x21641c287451422 0x19a42e685e90c9a))))))) (q (q (q (q (q (q (w 0x14942ae86730cd6 0x107c00a87e10d76 0x37c1f484b90a7e 0x16743bc41d18206) (w 0xc0a06fc0df03a2 0x77419641d189c6 0x11e40d981a30b4a 0x18bc328826508f6)) (q (w 0x9242f985f70b6e 0x11cc30980d30456 0x5443a641a38a5a 0x68c3ad87f10de6) (w 0x1e343be87dd06da 0xa943bd84d10ace 0x2b438487e3098a 0x207439083e90d6e))) (q (q (w 0x107c41187410a6a 0x1f720eec85d0dae 0x1f8c34081dd0932 0x15c417f87090b46) (w 0x107c06f8721002a 0xa220eec1030a6a 0x1f8c2f98a390b6e 0x8ac2a382fd099e)) (q (w 0x1dd440e82a50e82 0x107c06f87dd03ba 0x17ba144c1030a6a 0xdc08485050b5a) (w 0x98c44580d712ce 0x178c255814109ea 0x183c2e985b70c9a 0x87c180860b0c1a)))) (q (q (q (w 0xb64069815f0a8e 0x10dc22a86f3006f 0xa9426887e90f1a 0x21ac0fc877b0fba) (w 0x1c8429a841f103a 0x1adc3ba82cf0dae 0xe0c3d140d787d2 0x35c51b83e50fc6)) (q (w 0xa241f4886b0d6e 0x77440e87210a8e 0x40c29a841f01be 0x17840d4887281af) (w 0x2b414d880104e2 0x1d043ee86d705a6 0x22ba084c775043e 0x1f8c47f8a7d0a3e))) (q (q (w 0x42454a82bd154a 0xdd429a881d051e 0x1c8417985550ef6 0x1f74296841f0ec6) (w 0x1e8a084c7410d6e 0x4243be414186d2 0x107c1f485350ace 0x11cc1f281408213)) (q (w 0x42443584e10fc6 0x10dc1f486b7019a 0xbcc37984db0b12 0x1d6c2aa87f10a26) (w 0x37c39087dd01ae 0x1d8c29a881d0ace 0x35e0ee8103083e 0x35a081c4db0cf5))))) (q (q (q (q (w 0x13c44b240d791de 0x37c06b87f48213 0x1f5c2b3877c81af 0x1d4a06fc0150a6a) (w 0x83c056809d0346 0x227436886af0a86 0x134415289130f9a 0x217434083ef14b6)) (q (w 0x1d8c40e870905ca 0x28a42d185491016 0x14d41df85710fae 0x1c543c380d70ab6) (w 0xdb41af82ff002a 0x37e00a87cb01be 0x14d43be8567125d 0x50600a80df0ed6))) (q (q (w 0x13844998abf1259 0x1f344ea87390ad6 0x1abc02d80d30192 0x1f2c38a83bf07de) (w 0x87c55382a50ec6 0x214432687048347 0x14b40cf81cb0bc2 0x19e4357873900b6)) (q (w 0x87c0d1875307de 0x202c26887cb0e2a 0x5044978aa7054a 0x1e7406b80df0ed6) (w 0x228452a40df802a 0x14b4115819f015a 0x67c0ef41418e72 0x5ac0a041a382be)))) (q (q (q (w 0x50600a80d70f96 0x5043a98acf0fad 0xaac06b83ef0d5e 0x1e7406f842d0da2) (w 0x2aac4f34141802a 0x3f43e685c309be 0x185c3a980d30192 0x1c5402d81a30e72)) (q (w 0xfbc357815f0f96 0x24bc2a48a8905ae 0xaac36881410ed6 0x1e7406b80df085a) (w 0x150c0c840df802a 0x6bc00c82648283 0x35c1f580de82d7 0x37e00a87cb095a))) (q (q (w 0x5406f83eb0f39 0x5606b83e701ae 0x35e25d84a30f41 0x37e110805513d1) (w 0x48c32e85b90389 0x2a2c3a787af0e6a 0x1eb4288854f0a96 0x64600a87b51076)) (q (w 0x68e42a828b07f1 0x201c02c85fd0395 0xb5c374868b121a 0x225c186884502f6) (w 0x159c25a883b0516 0x61452581eb154e 0x543d6819f0f6a 0x5644bc860280b3)))))) (q (q (q (q (q (w 0xb44374896f087e 0x1aac06981430d9a 0x6443da822b00b2 0x1c242068a01072e) (w 0x1ee43d6859b1076 0x16600a870d0f56 0xa1c51e8a6704a1 0x1d3c140895e82f7)) (q (w 0x7ac0bd873500b2 0x28040c28a4b03e2 0xefc3dc81a30982 0x1eac2cd87b50e1a) (w 0x1eac4c280150f32 0x11445344059802a 0x140c50a858882f7 0x67c4cc847b05ae))) (q (q (w 0x208c2bf873509a2 0x1ba406d817b1506 0x1ebc2a88a010d0e 0x14fc00a870d0246) (w 0x21ea06dc5670962 0xa4452383c50692 0xd2c23d81d90a06 0x13842bf84d109ae)) (q (w 0x13a40cf87af1402 0x208c4ec84db0e6a 0x10dc225889d0dd2 0x28bc17587f11506) (w 0x36c3a78555159e 0x21642ce87b90ece 0x19a42f4864d0c5e 0x1ec42ae86730cd6)))) (q (q (q (w 0x12c429f80590e1a 0x1ed43c287ad0f32 0x141c2df40db802a 0x5ec54187088247) (w 0x34c06487af0323 0x14bc38683f50d56 0x68e1fa86aa8193 0x1eb425a83390282)) (q (w 0x8ac2ea41dd8f32 0x10dc01b81a283bf 0x21ac366878903f2 0x77c39a88610576) (w 0x1ba415284d105b2 0x2a0c493857d0af2 0x1c343d8877f02f6 0x15242b3825d0a5e))) (q (q (w 0x1eba01bc0150ece 0x36c064803703ba 0x1e643d684b500b2 0x151c1c14037802a) (w 0x5401b87b88193 0x1e7c0568038806f 0x241c39a84c10902 0xefc17f82810ac2)) (q (w 0x12d429784650e1a 0xfd4355854f0f5a 0x36c02c80370e9e 0x221201cc0150f32) (w 0x1fc42f386e90b96 0x67c10f87b90396 0x1aac02d87ad096a 0x16401b874f07ea))))) (q (q (q (q (w 0xe43b3879901b6 0x185c3dc4039802a 0xdc3a780390e6a 0xde06d80150e1a) (w 0x10dc2e181031259 0x3342a1815714a6 0x136c21b89b68073 0x32625480c880b3)) (q (w 0x1eaa06dc70d0321 0xbf2081c0150b36 0x4bc5354157895e 0x34c16681f1060e) (w 0x208c35583791496 0x5cc14388110586 0xd1c2b881570e6a 0x1ed43d682ff006e))) (q (q (w 0x150c00a81030ace 0x274164837c825f 0x83c10483551496 0x2a7c42a89f5039e) (w 0xbac1408a851382 0xefc240812f0e9e 0x20ec01b83470e1a 0x40c3da85490ace)) (q (w 0x1934238409d802a 0x25bc4ec85ff068a 0x50c36682d10836 0x13440cf852d0456) (w 0x614553881501a6 0x1c2450086ab0312 0x1ebc1fb84bf155e 0x1c342a484af013a)))) (w 0xbfc3d58037068e 0x40c3da883b0f5a 0x261400a87b9002a 0x4ec0150f56)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1744450650321683476025132579864580),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,16980287575),(12,1400676115739500597),(15,2804229396311583113222),(16,515044718053547161499015979150),(18,9002839869819446263945),(20,544758000333995134208894566557),(26,465525886129827611764275708054290032566276),(27,16980181079),(28,2843689419942309434717060144922360554826473497),(29,1265567024185491476),(33,113260906021007),(35,109413622202535),(38,3468379739159299039239),(44,591802740230241978953385951254),(50,66498779238544706290983045),(54,4462669916623847844076646281920645),(55,108313439240333),(57,12885721185),(62,1351821),(64,136904835907797),(73,693269394247027544480156811270),(75,124824616366432827151122451),(78,16980377687),(80,100067639189659),(81,116010960257179),(90,86321931657268),(91,105015844151461),(96,419247152002633912475140212974032112369668),(99,14647012062339038109700),(100,463918595274367001),(103,1261048029985841174),(104,30527332525338225618919446),(107,15436677225),(108,65969876167093161302309371872375095300),(109,77078356151939224693276865),(111,1873554622006894609),(132,12101532526851584827417),(138,9224371956933029240979),(139,40877614983828106289944744062851145801),(142,4464634531228141772808),(144,886468440103921425847780302921),(145,12618036865012607639574),(153,30528845324997550777016345),(160,3837386685926659776537),(161,30528955852337956302037014),(163,12617964804669589348377),(169,257515709381291294091886362632),(171,531481387656994869),(173,1148548761964232865),(177,631419243840446821342454792354),(181,35667112162804547312828438),(189,1148557008704381135),(193,77078356151933175097213087),(194,1148557009912430780),(195,1121500773102297223),(196,1148554809747972277),(197,206716307021879),(198,1148555360644874430),(204,11363716799950764785709),(206,6004321182859828938084939829657605),(210,11544076420),(211,12080947332),(214,3210102804130772172807),(216,164714612317870253329372424656922987560985),(218,10847144912193109417990),(222,136904768413877),(223,126455515504774),(226,762647537982355846428642172981),(228,1333122666856587272),(230,307041168638452088749129244700),(232,1148541613930717359),(233,31133566489232893890838536),(235,1098981675722277045),(236,102266259734690),(241,107598678058756990325727277),(246,9002839869819446468756),(253,68009715161141307633746065),(254,1148557008100057247),(258,860289795288826018),(275,77078097667812770421407888),(287,1139548158973976733),(290,1387141674136010772),(294,16712130646),(296,846777897163456660),(301,76471679362599595298521236),(303,1396149973036613654),(307,9187442420738211446838),(308,981897982156210273),(311,855785096552431766),(314,9076626847213997645974),(315,1148524020133961878),(319,13134604253569890197509),(336,58337607600939420448153748),(337,99512312578073),(341,9335061429123894853728),(344,1139534413736157332),(346,869298643609600157),(348,851279847053607069),(357,3481969),(358,1139511872942645421),(368,5132053812472980418426440963563668),(369,869299742987010207),(370,1148524020670759074),(372,292185285143080856073082814489),(377,1148522920622260386),(378,345764107516461582118808967110381446242440),(381,257515709381291294091886379016),(395,1134970883141083203),(398,10330505459994743455761),(399,544758000333941088814342766726),(400,896305396087570564),(401,950348591616016516),(402,1884387),(406,1459208065542299652),(409,112163609419908),(414,262474421489161483201370275844),(416,807226369962101599172521680944),(417,11363739315200122454036),(421,13134568226422339960885),(422,1491011),(423,1148548761964372158),(428,15053020595190753755202),(430,923326993851793540),(432,932334193106534532),(434,77078245444448234050519202),(435,986377388634980484),(437,9261364524271848161428),(443,9408965508355497582782),(445,36574359943351278275829780),(453,232759023736076107084845989908),(456,99135754568059523376398344),(473,1139534415481462938),(474,9408852893621573304462),(483,1540282755446259734),(486,626471412655424642681155109021),(502,10268442696),(505,9408965512753074151583),(509,5030594721826793206153853552230545),(513,126035128804232467466305562),(516,262472305979671133941301526556),(531,139103322218524),(541,7121271974300132548756),(544,13208337187768711561271),(547,144295676237479092629783422816950273032236),(548,1148541614199128223),(558,7822288783148149096464),(570,15906472108),(578,1013431426018943123),(580,13208364209916567142455),(591,486445391383289909),(595,10921017483819506597896),(612,1638505),(613,299617156877492785292129910806),(614,9002857885867424759941),(620,1121499673590669476),(626,131407076245678),(630,1148557009576632508),(634,1396180210076278806),(635,10330613578273650843665),(638,3800466176181677580313),(649,9408979019151762096290),(684,9408965501208202059959),(690,631405037375556232685008658455),(703,139104060407996),(704,130305551278212),(705,12618009843414641926169),(709,140203706269886),(710,1121500773102297238),(711,77077839584537472532914300),(714,1139546508028739765),(719,138551350992993),(722,1769950938648330244),(723,1787965337157812228),(724,58337460022480482499534993),(725,16913006713),(727,1842008532686258180),(731,3383607),(732,3547445),(733,9150485859658302169097),(734,3481873),(736,74356059178275094828146838),(739,15237542063728671211542),(741,3514649),(742,3547417),(744,3547421),(749,3252519),(754,3481897),(756,3547433),(757,1783483730447679532),(758,14942340130748496445506),(760,1842030525603495980),(765,115154169283443240294711316),(770,3547447),(771,14905446623357811671084),(776,262474119257666047147497807878),(779,9408979025199076122786),(783,3481929),(784,3514697),(787,116558031536260),(788,14610298737421724516418),(789,981897982156210240),(790,1134987379439861884),(791,3383639),(794,28412966863738020437475350),(796,139647775719556),(797,1387212595857367090),(798,3969998171224661886349172853883016602978533380),(799,963850593599782998),(801,9002857887516692086932),(806,3416421),(807,1333105625097617433),(808,3481957),(816,1391629878721413128),(817,1008926177124515936),(818,10367565624764386639920),(826,9408979014756333183182),(827,126039851738175487900819476),(829,124825649627337670324174870),(831,8265145769249180598430),(835,9408965512753745240223),(850,9408979012007084171447),(858,9408978994412616089624),(863,9408879915221015519407),(868,1117012568181407864),(869,136904835907737),(878,1148557009173881015),(892,544758000333963606812479692934),(894,77077212183564285625335970),(896,10330568524683177787400),(899,1612349146651205687),(900,77078356151939224357576866),(901,14942159953224739758086),(905,9335043396579886342292),(907,36574359943351278141587476),(910,103367511432038389123325971),(913,36573732709031619284221977),(915,117659958976631),(920,136353804632183),(932,1121531562716307637),(933,1148541615004549255),(945,1148557007966085293),(953,1603350193733673013),(960,15385071003414905135124),(962,14228070517),(967,1116972980930379896),(969,8052963399303364416785811996065796),(971,17046642793),(985,15089828501747556081668),(993,11363757363134139375652),(1000,14647012045845893816326),(1016,1148557008301383839),(1021,1481735960290443286),(1022,2547993),(1023,140203706269907),(1025,1540282755446104086),(1026,11437512784544503603222),(1028,1148557009912430812),(1030,11363568183911840456729),(1033,108203214782563847118823494),(1035,105561169920064),(1037,8053653528),(1038,1148557009576755388),(1039,9150310206077084893214),(1041,1148557007965921461),(1043,12101532530700077006873),(1044,12618104421206980812825),(1046,5172640916414822477991840629104788),(1047,1148557009576886460),(1050,116561186119852),(1051,116561655308393),(1052,1116976830227611700),(1053,16980549752),(1054,16980549684),(1055,1261061223655587857),(1056,9002970478057333629075),(1057,1139548159443738805),(1059,3088693),(1060,9408695262688423854230),(1062,1139548159443640477),(1063,1261055726567235591),(1064,3416373),(1066,1148557009912398008),(1067,131407076245671),(1068,3383655),(1070,1148557007496159389),(1071,1148557008301629628),(1073,1337602078234935316),(1074,16912425077),(1075,1148557009711120606),(1076,30830486416546749686530052),(1078,11437445230550092865561),(1079,17047683169),(1080,10920940921526195453990),(1082,1148555905367113890),(1083,7121271971551219277981),(1084,609136019684333936175444582578),(1085,6003855717405057653116527903309830),(1087,1477234008990990361),(1088,869298644079460514),(1094,7121271974299998347409),(1096,138546787033125),(1097,2433305),(1099,626473226745058281832110817440),(1101,631424986496493030499767738546),(1102,1148557009711120574),(1106,11437512780696078565398),(1108,16913170529),(1109,10920927395334150471688),(1110,7674638256168252850185),(1112,15638249545),(1113,136904231297120),(1114,136904231805024),(1116,9408970012502665863330),(1117,58337681387915715420618897),(1118,77076142290422957662797969),(1119,16913006689),(1120,10330316306611169271816),(1121,963857191877664901),(1122,16710811672),(1123,136354543100024),(1124,631417429234187251788138356884),(1125,109960826658825),(1126,869298644079460476),(1127,9408965512753745215647),(1128,58337607600940520094040209),(1129,124825428261900238379884582),(1130,58337460022480482499559581),(1132,76472859994754360032903313),(1133,7121298997547902492832),(1135,7047444454062500708488),(1136,1400686012485501032),(1137,8523251547150365376687),(1139,9408965512754081022158),(1140,9408708773487305965734),(1141,9187347846801680384148),(1142,126457259958377),(1143,2031721),(1144,9408911461310067622054),(1145,12101951378660031799304),(1146,74356059178275094828277920),(1148,9298028312892601024636),(1149,1148555360443285615),(1150,9076874545743393079471),(1153,7121271975400382398614),(1154,66497856797758229383905413),(1155,9335065917328413073570),(1156,77078355904215403845820578),(1157,138548129792049),(1158,14228258865),(1159,1121513969254318104),(1160,66497856883338167377436820),(1161,1139516821281816738),(1162,1135011022027219100),(1163,12101532540045925842952),(1164,136903492550680),(1165,9297978755151536250903),(1167,17047715961),(1168,15906472101),(1169,15906611365),(1170,117653515968549),(1173,869296994543485073),(1179,1148557008100319422),(1180,106115690315806),(1181,9002880406064719110308),(1182,138555109081185),(1183,1148557007630377119),(1186,1387164214124494868),(1188,11437512798288398925831),(1189,9408708775685859303581),(1190,1261048029985841172),(1192,846808417636857832456608858151),(1193,1693419987324559413),(1194,869298644079050780),(1195,1697874653382606856),(1196,299617157098853675141968347144),(1197,954848886466486293),(1198,869295345544487036),(1201,9003002018100078477460),(1202,12101532530700077023257),(1203,10920940921525859721221),(1204,76170185763930494244798588),(1205,31433842359554766616559624),(1208,49183545467200384353816668648668971012),(1209,93696104699460626340372505),(1210,981902380337037398),(1211,257515709381282286892631638024),(1213,1148548761762930847),(1214,18740379517029239962648584),(1215,1337586683192983560),(1216,31433842368565814363340808),(1218,14228652129),(1219,136903627636833),(1220,66498484090639526938181777),(1221,136903627636800),(1222,1098981675520925859),(1223,117660629868630),(1224,11437373172956055117849),(1225,136903627702344),(1226,138552827191382),(1227,631425893596514972658419826861),(1229,1693419988264484917),(1230,10920940921526195453960),(1231,980480550969046753614878007362),(1232,959377234770362533),(1233,9002839869819446263940),(1234,9003002020299101733012),(1235,1121530463204991160),(1236,15237542081323005001750),(1237,29961965646353279914391515904291907012083186728964),(1239,609138741132460106198648414359),(1242,616568497062323850772938686616),(1243,272378244514564324466885181462),(1244,58337607609948269104570513),(1246,77077212224097230953635997),(1247,1148557009912316094),(1248,1148555360645005502),(1249,53198824209243672341971077),(1251,36573806527536961952342041),(1252,16913170624),(1253,10330415389101976133654),(1254,1693419988264230965),(1255,74357424264358697190703278),(1256,138555109671032),(1257,140202632265839),(1259,631419243803530814097991131260),(1260,119860996194508),(1262,8043649714781443809426),(1263,9076653868810755031091),(1265,1148548761964232863),(1269,8302034753246813757597),(1270,11363757332347545362452),(1272,9408852908468268695711),(1273,76473782561661418252648610),(1274,16040902799),(1275,1148555359906750654),(1276,15237433991081509568537),(1277,12618104422856248451091),(1278,299617157098853675141968347156),(1280,9408979015304142626978),(1281,8302034749398522790045),(1282,1148555359033942175),(1283,10920940906132697022489),(1284,35667370426254067268714534),(1285,2150098843603716468584701136879620),(1286,9297870650066969813079),(1287,287224154224264197874370420756),(1289,9335065917328211706009),(1292,9408708772937214402710),(1293,9298028307393566179382),(1298,217710416314417),(1299,126039851738200227114164277),(1301,7121289988698641997972),(1303,1148557008100139191),(1304,1107989974287311011),(1305,1148555358832697527),(1306,12617964804669790674951),(1309,9408875411621321023648),(1311,1135026966690889852),(1312,1148553160883462366),(1313,9408708777335999340706),(1317,1148557009912037548),(1318,299616552193145460409961259033),(1319,53199193144132843315757192),(1320,9150598490336890331256),(1322,10330568534580795744276),(1324,631405037375569779219562496023),(1326,10330568524683647590420),(1327,11363716796102272516101),(1329,1860050971695439894),(1333,8265145769249046364316),(1335,9297983259302731743356),(1336,9150233644879191466009),(1337,126456051982423),(1338,77078356151935922735431837),(1339,8117288054694178029629),(1341,9335065927774377246748),(1345,1139534415615656142),(1347,9408979022452780179613),(1348,1148557009710866622),(1350,8818399452329718177942),(1351,1391626030229389320),(1352,123153423343712),(1353,131407076245681),(1355,15681592505930850164789),(1356,1130507972356915350),(1359,9408979023552962871470),(1363,1148557009912176828),(1366,1139534413736353945),(1368,1121513418089300032),(1372,74961665921339462178242693),(1373,77078356093382529704517789),(1375,1008928926440464542),(1376,626473226745148370319480373406),(1379,12618104422856517148694),(1382,1387164214594297909),(1383,1148557007093506231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743184,get4 s2743184 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743184 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40e232834707d9 0x29343358a2714f5 0x40c355812f9336 0x5ec3438a830dd2) (w 0xdc0ab87af0aa2 0x159c2a384af013a 0x5ce00a87b50f72 0x134423a81db0361)) (q (w 0x20bc21186ab0f5e 0xb0c4118aad01b6 0x1ee40b98735107a 0x1ec43bf87b50f0a) (w 0x543d684af013a 0x36e04e803707e2 0x208c355812f0e69 0x1fc454181030dd2))) (q (q (w 0x14fc3c287b9159e 0x36c3a783f10f6a 0x27401b87ad095e 0x16743b340db802a) (w 0x36e00a80db0207 0x1ed401b83f10139 0x8200ac01501b6 0x2972010c08d03e6)) (q (w 0xc6c1e2403782c2 0x263437d409d8632 0x1e4c06a80d881b7 0x36602787b281ab) (w 0x1b92097c3370c79 0x11220b9c6e3145e 0x39c13c417b8306 0x60e05689fc81cf)))) (q (q (q (w 0x1c720c8c7ff0779 0x54407e41a3875a 0x4bc1e341b1819a 0x39e0dd80e6825f) (w 0x6ee14084c11369 0x13920eec0c505f5 0x2a9c49041df870e 0x61648484d9030a)) (q (w 0x17020f8c9570ab9 0x6ac50541f38502 0x124c02384908513 0xa2e22a89bc808f) (w 0x11fa105c20b11b5 0x233c3e4428f895e 0x32c4fe42918a76 0xaf600a87688577))) (q (q (w 0x40a167c0150f51 0xf6c167410382f2 0xb461af8363074e 0x1054168810308dd) (w 0x1ee441686748207 0x21a168c70d0256 0x30c002802300fe 0x1c4c0e781eb03ee)) (q (w 0xecc168857f08ea 0xd8c081817707f6 0x213408a855b06be 0x1ee2011c569082a) (w 0x444205850d02f6 0x15a420a870d0046 0x19c431088268047 0x1efc252853d1336))))) (q (q (q (q (w 0xe3c19387c9105a 0x4a4095846f077a 0x1ab439b857d0816 0xec41e987110f36) (w 0x8c00a853507ca 0x8e20a8569109a 0x1c04d85810779 0x15f414e85790232)) (q (w 0x8ac00140878a6a 0x7c438b803300a2 0x3ea001c52713fa 0x1e40a6805b018a) (w 0x19cc0ae85cd0d1a 0xa4425b899b0006 0x21c09c817105da 0xa740fa81d905a6))) (q (q (w 0x15e43cd840b054a 0xf941d880ad0afa 0x1b3c35687370a6a 0x15a438887a90f06) (w 0xe00a8023082a 0xc421859d0579 0x60a001c4150ad2 0x1d3c37485410196)) (q (w 0x1ee429385590d0e 0x1cd42be8509010f 0x784092409b9086 0x16e42e880c1048a) (w 0x7c4339803300a2 0x2b4293855d0306 0xcc29d80868067 0x26c152891303f2)))) (q (q (q (w 0x16743b388430e6a 0x1dfc38687b10f32 0x154c3434033906e 0x57c37487670f72) (w 0x1aac366803302a2 0xf6c1d983d3020e 0x10542b480230006 0xf7c1f482ce8007)) (q (w 0x65429040038006 0xb1c2bf40238326 0x1462258a328067 0x241a043c4c10ac1) (w 0x26e2b8895d04f6 0x12cc056867701bd 0x1ea42ac87b88183 0x30e00a850b0a6a))) (q (q (w 0x37e3d486a50f71 0x24940604103802a 0x1a343de87c50d9e 0xf341e987370d5a) (w 0x30c081841f07ce 0x30604d801511b2 0x30e38883d30e19 0x29405682e10d9d)) (q (w 0x1c243df41078a6a 0x19ac4cd853d0f92 0x1f1425981070cee 0xf4c39b86ad0f7a) (w 0x37c140841f0a6a 0x5404d80c30182 0x30602a88c08137 0x26e04d83e90205)))))) (q (q (q (q (q (w 0xba2061c8e104bd 0x37e2a381b3067e 0x662081c17f011d 0x16643b34107855a) (w 0x9ac24685868223 0x215445441158a36 0xa0c3dc83f50f56 0x21d414d889a8233)) (q (w 0xc4c18781e703b2 0x2614092c2eb0d7e 0x9ba094c70d0202 0x1d9c50c82eb022a) (w 0x1eac08c81290b42 0xa0c2a787b907ea 0x4a62d087aa8233 0xe2442b412b87ea))) (q (q (w 0x9bc28d818d1382 0x4ac3b382eb1432 0x46608c82830f72 0x165c095c0150f6d) (w 0x46407187a9029b 0x26fa071c3f50f56 0x73c17b851300b2 0x14bc01c86cd14ea)) (q (w 0x11cc38685990f6e 0x38c3558339093a 0x1ba43f889c88073 0x6f201cc2ff0072) (w 0xd1c01c87350982 0x6fa01cc4810f5a 0x11421b86fd039e 0x1c344748273022e)))) (q (q (q (w 0xbac14084810a9e 0x63402c85868233 0x1d9c17581190a36 0x1274239854f0072) (w 0x74a01cc3390f5a 0x16340d4873500b6 0x1ba417c88cf1532 0x153c01c80c5019a)) (q (w 0xe63d680e30d56 0x1edc28d81f30221 0x1ba417c87f1119e 0x1aac2a780c5019a) (w 0x4942b0405981c6 0x16643b3828102e2 0x1c3417c88cf0a16 0x56c09241198a9e))) (q (q (w 0xa044748561091a 0x1c3428585990ece 0xad4187415b8a9e 0x1d9c140817902ef) (w 0x4cc366817b8b32 0x16242c3843709c2 0x1aac2a7870d02b6 0x543db81190dd2)) (q (w 0xbac088413381c6 0x1b34270817a8223 0x8a428d80d10b0e 0x46437481110266) (w 0x153c38680150f6e 0x16602c80e30d56 0x7b4068c09901d9 0x27dc2c5887508aa))))) (q (q (q (q (w 0x61c13881b9091a 0x14cc11a854f0b1a 0x2722088c1bd04fa 0x9f40c2811105d6) (w 0xefc38680590e6a 0x1eb401c87af01c6 0x1660a687aa8073 0x162088c2810ecd)) (q (w 0x79418640398072 0xe601c87b88233 0x8a099c0150e6d 0x8e2b383af0a6a) (w 0x1ca20adc5530e51 0x8a0adc15b0046 0x56c31340238aa6 0x2400880150c7e))) (q (q (w 0x14dc06d415b801a 0x1c9206dc6fb0586 0x54388417b8b2e 0x1c340bd87290046) (w 0x1bec14280da8047 0x17cc54b85f681b7 0x60e1f3870c82f7 0x1c520abc54502ad)) (q (w 0x1c92011c0230306 0x24011878f0b22 0x260ad800d0022 0x198a006c3d30c4d) (w 0xd8417f800d04d2 0x36004836706ba 0x8b4512804b0fa1 0x251443881c7045e)))) (q (q (q (w 0x22044754011833e 0xf5c3134023846a 0x113c2cd866282b7 0xd9c1ae83610c72) (w 0x60e0ad878f0012 0xf7c49f8a2f01d5 0x166c2c886630c5a 0x56c3c7818307a2)) (q (w 0x3431586390aa6 0xd741b0832106ce 0x9ca006c0090646 0xbac1408a330a36) (w 0x22e418740eb8a92 0x189a0adc58b0626 0x1b242cb866307ce 0x25d400a862d0b22))) (q (q (w 0xd9c1ae8361001a 0x543f9400d8012 0x61629c89a48307 0x23a20c3c01513a1) (w 0x8d413d8277008a 0x2e005800c8327 0x540cac5970fed 0xf9c3e487d70333)) (q (w 0x6e63fa81b387ae 0x72a0dec8c31345 0x16643fb41cb92fe 0x6e60dc87b883a7) (w 0xad20f0c1af1149 0x25fc45541e58446 0x164c3fb41eb80b6 0xf4c3eb41f38a6a))))))) (q (q (q (q (q (q (w 0xf6415186ba83eb 0x69a117c3bf03ef 0x69e3dc83bf03ee 0x7c407f84ff0075) (w 0x10b436d80ad02c2 0x7cc4b185930fee 0x1aec1ea87a700b6 0xac117874507b2)) (q (w 0x1f8429281a7005a 0x7d43dc81b90f2e 0x5448f402b8f72 0xae0dc802b0f92) (w 0x61201dc2a70511 0xdfc30841858826 0x6e625e8a06834f 0x1b61af842500d9))) (q (q (w 0x1d0a0f8ca410929 0x1cd41eb8737002a 0xbc443686e083e7 0x2a4c18641f585ae) (w 0x165c0f941f78b0e 0x9a615a8310845f 0x1c1a135c2310511 0x16dc42c81f511f6)) (q (w 0xf9c117873883eb 0x11f2117c7410e6a 0x79446842838382 0x76c13541e591aa) (w 0xb5c171826304be 0x5b403c80208513 0x9b41e840218446 0x16743a040798a3e)))) (q (q (q (w 0xf5439a422383e6 0x1644117426d8266 0xa6e2b688e68523 0x16244f9821310cd) (w 0x79c10242138ace 0x24ac08141e78532 0x1ab405686ce8207 0x7419642058e6e)) (q (w 0xa662b78162803b 0x39a14ec1870f89 0x16743b440e78aae 0x135c01942a78f8a) (w 0xe41ee87a88067 0xb462838a34857b 0xa8a169c00905c9 0x107436442d9877e))) (q (q (w 0x107c54142e18826 0xaae20f82aa85d3 0x7ea176c5391081 0x151c4fd416f82de) (w 0x1462b6805083f7 0x45217cc5471291 0x14ac0834115891e 0x1e003806c820f)) (q (w 0x132a036c5170531 0x27406a42998a8a 0x27604e812e81ab 0x244044820700fd) (w 0x4be2c886b880ff 0x61408d89dd0c85 0xa4c13141858a72 0x69c1e44207852a))))) (q (q (q (q (w 0x51e0698547028e 0x69e14382c1061d 0x1b4440811904a5 0x162424584e10a36) (w 0x7c141406d8b16 0x141c281809504ca 0x16c02580d3028e 0x4661f487b6812b)) (q (w 0x26720a3c4550fed 0xf9c3db4283896a 0xa5611485c68527 0x23a217ec4e110e9) (w 0x49447a81bf837e 0x2dc12840e181c2 0xc060d3831503ae 0x167a181c3e50f6d))) (q (q (w 0x10fc3fb86f512f6 0xa6431a84db086e 0x1a52183c4f909f6 0xc1c061431982ca) (w 0x2822061c0d30a82 0x1622183c1af0a8a 0x26a218dc56d08b2 0x13e42ae432189f2)) (q (w 0xc8e31786710792 0x1fca19fc59b0fa9 0x46419f434587de 0x38208cc7b7068a) (w 0x28642aa85610202 0x406163899681c3 0xb0429982870601 0x36407f42c782f2)))) (q (q (q (w 0x166c11740d981f2 0x1d0c04d873901f3 0x88e111872c845f 0x7d4396422f845e) (w 0x154c02d84a7043e 0x17a433487450ace 0xf6434f818b0ce6 0x9b439981330e6a)) (q (w 0x1cac0f987410e86 0x107c39c4133845e 0x1d1437d80f90e12 0x20f4099873d0446) (w 0x7207cc7430e6a 0x7c04980d90c2a 0xa4407c401d909e 0x24e19b8390803f))) (q (q (w 0x273a00fc01f0e75 0xe6c17d40d991fa 0x4ce25e896481f3 0x89a0f9c0cd078d) (w 0x5544ac41f583ca 0xd8c14d405780ae 0x23c1b980708447 0xafc0f3821111be)) (q (w 0xf943d4408f9102 0xa941bd41e78f76 0x208c40e8205003e 0x1ea4174853510ba) (w 0x84604d87270ea2 0x744489885f0f51 0x1ea2108c7110422 0x12dc3dd821107d2)))))) (q (q (q (q (q (w 0x1f1c3e481e70f36 0x156c153859b0b22 0xbc443686ea83cf 0x220400f421185ae) (w 0xe2258002845f 0x1eda136c2c3003d 0x1f52148c0150b26 0xa6e0bf816d141a)) (q (w 0x18b4153c1930fed 0x14e444082ed099a 0x1d7411a827b0e4a 0xd1647487f68603) (w 0xd263ae823504f6 0x46429c81390379 0x5b44e14139877e 0x1bd21aeca6f06ab))) (q (q (w 0x83450d835d0272 0x71c02a86950092 0x21942ae86730bd2 0xd240d4853f0406) (w 0x95c0cb84b90602 0x9ec29c8235014a 0x4e608c86b90eba 0x1a540b683e505e9)) (q (w 0x1ae402d80550f4a 0x53c10542f58232 0x71c2f385cb01fe 0x29bc17a41c78352) (w 0x1a5217ac04905ce 0x12402a82f506aa 0x46435c8197038e 0x80c10684b904f6)))) (q (q (q (w 0x2ce059896885eb 0x83417a835d04ed 0x15434a80490406 0x2cc12b8197038e) (w 0x12e429c8235036e 0x71e08c86b904f6 0x8d413d85391345 0x71c50d88c30166)) (q (w 0xc041a481b70272 0x4e61df875d0232 0x8d413d85390379 0x6f60598119077e) (w 0x1fdc37e81450625 0x6dc10181bd0e4a 0x9ec0e782e704ea 0x6f63f9854f046a))) (q (q (w 0x6f401182a70165 0x4e41a287f30e4a 0x4e63ae823504f6 0x6f615183d30fa9) (w 0x71e3e381190d72 0x1ae409c81bd0f8d 0xefc0de41398232 0x83608c86b9037b)) (q (w 0x5842e18a6313f9 0x9d60698541006e 0x16dc33884f50ab9 0x2954153c5c30b96) (w 0x9d43ea83e50f4a 0x1ae410687c701a6 0x1b6405285410232 0x15041534275817e))))) (q (q (q (q (w 0x9d616b8274854f 0x12446f8027011d 0xa9c06080fd0d2a 0x233416082d70e4a) (w 0x25540a880cb060a 0xb8c37a81190d72 0x14e412a825703da 0x9d425c81390e4a)) (q (w 0x1572013c4b90272 0x16dc334804990ca 0x98c06981c6811f 0xb5c13ac1190d72) (w 0x12e40138229011e 0x1a52013c1390a82 0x11b43d288bb063a 0x1c9421086d907ca))) (q (q (w 0x1bd2047c1190d72 0xe3c0d886950042 0x1e94413805b063a 0xf941938955119a) (w 0x23c1de831f0df2 0x2cc08c86b90a72 0x107419883bc8043 0x8605985390042)) (q (w 0x17c017824f0619 0x464198806707fa 0x8dc392892b0ab6 0x1c94495830c80cf) (w 0xd042c1810c811f 0xbc0318127052e 0x5841fe834700be 0x33c19787a4805f)))) (q (q (q (w 0x173c30c8357005e 0x169c2d781c3012a 0x10cc053895907fe 0xb04127803702c2) (w 0x103404782a512aa 0x8dc2ad87910fda 0x19342e885e9002e 0x9d4334862f0cd6)) (q (w 0x181413281af05f2 0x1f5441f86950452 0x150402486730b9a 0x46435c87c701a6) (w 0xbc55c83bc805f 0x1f5441f869500ce 0x8343e380d30042 0x156c29c87df10ca))) (q (q (w 0x19c431086730b9a 0x147c11c862d0092 0x46435c85410166 0x1f5416c83fc8043) (w 0xbe2ad81190d72 0x864017846d0625 0x46435c87a50372 0x11ec1b7801c805f)) (q (w 0x11cc01a401d88fa 0x29c4ac801d0a06 0x1f54069803702c2 0xd1c1ea83e50f8e) (w 0x17a4326862f005e 0x19cc33586690b9a 0x5c3ef88650316 0x150408c86b90f22)))))))) (q (q (q (q (q (q (q (w 0x95c0cb825512aa 0x5e29c80b30042 0x30c16f823104c9 0xf2401a843f035e) (w 0xbe02780d30a82 0x18bc4fc86090782 0x268a01bc70b0c0a 0x12e40138021002e)) (q (w 0x5e29c80b30272 0x1a5437a892b149d 0x1c940a7815d02a2 0x256406987c680bf) (w 0x1f4016805f12c6 0x1ae443280251346 0x255412b85410232 0x8412a88cd0566))) (q (q (w 0x2cc09c84b9004e 0xba012c0170a72 0x1c2c302862f0c12 0x27f43398669014e) (w 0x34c3ef88650316 0x258c0b083a90f8e 0xf944d087d5077a 0x9402d804b0f4a)) (q (w 0x46435c879105fe 0x25540f682570a82 0x8412a88cd03f2 0x2cc09c84b9004e) (w 0x256200bc0170a72 0x1504010c05b10ca 0x29c01b402581a6 0x27f410086730cd2)))) (q (q (q (w 0x30c14c855d12b2 0x1e440d7814110ca 0x58401280d30a82 0x70400e402d8faa) (w 0x8a400ec50304ca 0x193431789a3006a 0x29405386050b9a 0x19cc3358669009e)) (q (w 0x21940c5895913fa 0x584012802d0fbe 0x150425c87910faa 0xbe08c86b901a6) (w 0x15434a817f1175 0xde08c86b90e4a 0xe8c02e82370205 0x1bd434a89a300ea))) (q (q (w 0x1c040d8815d014a 0x19cc2e6803701fa 0x9c39287df0316 0xbc08c86b901a6) (w 0x14018820d0f8e 0xbfc29c8139002e 0x1bd44eb87f6804f 0x34c2a0895902a2)) (q (w 0x1ae406487e500b6 0x9c3d288650232 0x12e429c82ff005e 0x1f1c00b8031000a) (w 0x2442002c139041a 0xcfc05f842102f2 0x1600289550db2 0x11f430a83570659))))) (q (q (q (q (w 0x70428185af10d2 0x271c1e481fb078e 0x16c06985410e46 0x23e200bc04f0096) (w 0x98c114825903de 0x34c39286730c0a 0xb5c08c86b90f8e 0x4dc2a085390092)) (q (w 0xf4c0bc80bf0842 0x82422a8190804f 0x24ac0ec891f00de 0xbe0f48421021e) (w 0x44c501874b0c59 0x1ac4958085123e 0x1bd4060869500ca 0x4d43928311005e))) (q (q (w 0xbe0bc8421026e 0xbc2e586710091 0xf4c3e380d3004e 0x255436c80bf067e) (w 0x12e408c86b90a72 0xa62013c1390a82 0x15443f2802f835e 0x136c10488750b12)) (q (w 0x170a018c7250b16 0xde07e89590642 0x16c024c3e50f49 0x113c3e380370097) (w 0xe54041405d886e 0x6ac2de813f088e 0x111422185c9054e 0x150401b81b11302)))) (q (q (q (w 0x17e02a81510196 0x1a5402f83d30f8d 0x17401881db044a 0x15043c887ed08ca) (w 0xc610c81510196 0x19a4326862f002d 0x1f7c432818b0cd6 0x12e43c8843f006e)) (q (w 0x162a01bc0cb0a82 0xc402e83110b1e 0x1f1c3fb80370faa 0x5440658541041a) (w 0x9c08c86b90dea 0xb2018c1390972 0x32406f87a50606 0x1f940de802d8f8e))) (q (q (w 0x46435c82ff0062 0xc609c84b9004e 0xdc0d8804b0fa9 0xb5c10687c7054e) (w 0x1bd406581510062 0x4e425c81190d72 0x843d24031804e 0x1f1c069854107ca)) (q (w 0x46435c81390972 0xe840a3846e8043 0x22201bca3f083a 0x614077807d0082) (w 0xa240b7814b013e 0x173452a80a70156 0x1f7c0c586730c0a 0x97439287910fda)))))) (q (q (q (q (q (w 0x4e4069811f0a82 0x1ec1cf84530f8e 0x840ae86950062 0xee408c86b9004e) (w 0x114c1cf846f0776 0x840ae86950062 0x12e08c86b9004e 0x17615f82250621)) (q (w 0x17e2a8856d0b11 0xdc226891f05e2 0xb43f280310096 0x1a5417f81390972) (w 0x1ae4013802102ba 0xb4417c40218232 0x8601080488063 0x18bc01a85070039))) (q (q (w 0x29c30285cd0c9a 0x19cc3358669009e 0x21940c5895913fa 0x1f540b080250fbe) (w 0x1f1c01680d30042 0x46435c879105fe 0x9c09c85410972 0xa6c00b401d841a)) (q (w 0x154326862f0d2a 0x62c4ac866b0cd2 0x53c2a0879101a6 0x1ae40e388650fbe) (w 0x4e425c801d0232 0x13cc26d88f0802f 0x11dc0d483350596 0x26044bb82fb0b92)))) (q (q (q (w 0x242c0b284f70396 0x1c9444682f10d2a 0x3243f2805b01a6 0x1fdc1cb81190d72) (w 0x1934317809c803b 0x25dc2e285c30656 0x1bd40ac843f019e 0x12ec3ef8397003a)) (q (w 0xa1c3f687a500b6 0x46435c80d30a8e 0x5c3f982930faa 0x5c3f983eb0272) (w 0x1fcc14987d50546 0x5e08c86b9002e 0x14c41de83eb0665 0x86119826a803b))) (q (q (w 0x73c0ea85a905a9 0x21e44e78203113a 0xbac518827101b2 0xe9404540258aaa) (w 0x3b455f80710082 0x5b413783cf1186 0xc4c2d481cf041e 0x24ac1c489f509ca)) (q (w 0x8f411d818d1382 0xbac51880250a36 0xc9c48b40258aaa 0x1724096861f077a) (w 0x3f41fc867f0302 0x9bc06283cf028a 0xe2427281f7041e 0x143c28f818d1382))))) (q (q (q (q (w 0x155417580f10a36 0x53c2408465068e 0x17940e4868c804f 0x170c2e483cf11a6) (w 0x3142c580fd086e 0x9c413980d90352 0x16c113814f004e 0x3c424080d7004a)) (q (w 0x11941a3855505d6 0x10341cb8468804b 0x3b455f8099003a 0x5141e783f91186) (w 0x27042c58519086e 0x53c232834705d6 0x28ca00ec555044e 0x26d42b083cf0a16))) (q (q (w 0x192400e80d9091a 0x11406280fd0b9a 0xbac078827104e6 0x53c02d8465068e) (w 0x1f7a00ec555044e 0x86414180278b2e 0x172415a85e5061a 0x3140a280fd0302)) (q (w 0x12340b1826f0202 0x28c407886bf0916 0x53c02d846505d6 0xb62aa8561044e) (w 0x1f940a282c90301 0x7dc107859704de 0x27041c4802d09ca 0x143c28e823b031a)))) (q (q (q (w 0x3c4113801d0a36 0x7c232855505d6 0x404525401d804a 0x88a012c0091226) (w 0x2c4006402d88ae 0x15140b54035817a 0x7fc0e640378456 0x1061328263040e)) (q (w 0x20bc411892304a1 0x9ec00f40458586 0x12e05687808093 0x1efa02ac95b003d) (w 0x85a031c53f0a7a 0x1eda032c1b700ee 0x46435c4005800a 0xac29c893a80cf))) (q (q (w 0x540f3406f8f72 0x1d600a87ba80e3 0x1f5203bc0e30d55 0x112c02f407b8526) (w 0xe601c879880bf 0x20e1f385970ea5 0x1d741eb80150ea1 0x135423d40838106)) (q (w 0x20e041874e810b 0x7d2044c3e700ed 0xf9c3b3408b82f2 0xfc415e8798811f) (w 0x34204ac3e70106 0x1234011858b028a 0xbac35f88e9024a 0x9f413b81890326))))))) (q (q (q (q (q (q (w 0xb9c4714023846a 0x4940a781ea8133 0x27e47489a70352 0x99c058c015117d) (w 0x2ce04182810b42 0xf5c2d081110105 0xf5c03b40b38166 0x19844a240bd8106)) (q (w 0x143c08a89a68187 0x346175884904de 0x34406cc3d70f71 0x7a06fc0b30106) (w 0x37c4c340ed8546 0x59c10f81ca81bf 0x3140cf898b00b6 0x7c4c98073095e))) (q (q (w 0xf8406f80bd05b2 0x1bd40ac80ce80e7 0xf5c3db40bd8f4a 0xf3c51787b881df) (w 0x165c077410187ae 0x20c06f80730202 0x1ef400a802680e7 0xf443d402780e6)) (q (w 0x92c008887f045a 0x172442885e50c3e 0x14b40cf80fb0b8a 0x1afc012401180b6) (w 0x1f1c3e4853105d6 0x1b62012c7690f52 0x3140ba8011015a 0x1fdc068801d024a)))) (q (q (q (w 0x5445f83170fda 0xe5c2cb89b5004a 0x20c004854b0902 0x3c42d080b3012a) (w 0x14b4264824100e6 0x165c3d24011804e 0x443cd8015003b 0x243c03b401180e6)) (q (w 0x165c1f786b8804b 0x44012801500ee 0x1ea2008c08300e6 0x534039801107d6) (w 0x1ba008c01107d6 0x9611a80991102 0x2401281d30ef1 0x9600f87c9002a))) (q (q (w 0x8d429980e10045 0x9430b88bf0047 0x2cc0398011003e 0x1daa008c0830012) (w 0x2401180258b32 0x543ea40238fae 0x8e45a87bb0046 0x9e00880951165)) (q (w 0x171418688510c75 0x72c07e82290432 0x494062814f013e 0x269c3eb80d105d6) (w 0x12bc00485990ed6 0x7c29887cb033e 0x9c357805b0046 0x20c3d583eb0f3a))))) (q (q (q (q (w 0x1eea011c011012a 0x1f5400a802787ae 0x25400887ab0046 0xf645a87ba8047) (w 0x1dac2cc87d5002a 0x25400880230502 0xe43d440118106 0xe629487ac8047)) (q (w 0x2762037c2b9026d 0x2b1a039c41b085e 0xa1c21d40778872 0x2560d987b88107) (w 0xf1a041c0bf0105 0x1aaa04cc0dd0676 0x1aba04fc3f507ce 0x97a04fc09f1166))) (q (q (w 0x9741a682630042 0x34626f834e8167 0x3762cc801500f5 0x37e26f838103e1) (w 0x9741a682ad0075 0x2312070c2470077 0x22ea080c3ef0256 0x402081c8bd1486)) (q (w 0x1ae2080c09f0b2e 0x27c00a810d8b2e 0x40435589190202 0x27e2d0809e8203) (w 0x1eea087c2a30201 0x3c005411181ba 0x109424284170017 0x2e009800a801f)))) (q (q (q (w 0x1ea2009c3dd0f55 0x4e009876701ba 0x37626f845b10cd 0xf9c3b583d70221) (w 0x141413f40138026 0x252088c2630166 0xa8409841138312 0x232c11081cb029e)) (q (w 0x26e424b807d0d1e 0x9540cb82370e92 0x152c16080bf0106 0x4c00482870a66) (w 0x4408080d3003e 0x5740e5407d87d6 0xcdc22340838442 0x44417d8829013a))) (q (q (w 0x16dc317832b0652 0x17142e189770c9a 0x3f410d821d09e2 0x254081814f0396) (w 0x151c3e7825d069a 0x40402d801101a6 0x24143888d0dda 0x20c3478013003e)) (q (w 0x125c03e86d101a6 0xfac3ce805b0022 0x5c3e585290202 0x20e009801f002a) (w 0x10dc2c5848d00d9 0x18bc088809d05ae 0x170c04a864d0b6e 0x14cc2a581b10b8a)))))) (q (q (q (q (q (w 0x151c00f8009050e 0x40402d801101a6 0x1b404a41158a52 0x44404e82d7086e) (w 0x6a432685b70c5e 0x5744c085c50b86 0x22343478221063a 0x6840cd81150dda)) (q (w 0x1f2c02d85290106 0x152c24b8015002e 0x1f3c00482870a66 0x34c2a3801f0026) (w 0xfac3ce80110202 0x2952036c07d0da2 0x2cc32980ab0b9a 0x1f606985470222))) (q (q (w 0x7c009806d0225 0x170a01ec03d0f56 0x2dc52a8253052a 0xc540eb80a505ae) (w 0x5e416082c7034e 0xfc41f387990d9a 0x4c00f8533050e 0x4040698547007a)) (q (w 0x66c503406d8022 0xcd44784083843a 0x82c1048351012a 0xc3c34588810736) (w 0x1d2424b88bb0626 0x16c14380090a96 0xfc43cc8013003e 0x2ae080803d07ce)))) (q (q (q (w 0x1ba448689670229 0xb5c055817102fe 0x179430f808300fa 0x442e185c90b6e) (w 0x152c3a484970202 0x241c03d87ad0072 0x1ec403682870012 0x4c00f83f10f32)) (q (w 0x117201cc03d07ce 0x16c01c81b1063a 0xfc41f382870f32 0x34c01e8013003e) (w 0x1ea403680110202 0x4e01e83dd07ce 0x5a01cc01f021e 0xefc1fc80150b2e))) (q (q (w 0x119408080f10072 0x5e00f83470026 0x10f419b87fb0125 0x4c00b80b08073) (w 0x4c00f81010546 0x4e2cb8012802f 0xf61f583d70f35 0xf43cc83e10f51)) (q (w 0x5c036c015007b 0x1edc1f587a480fb 0x5c009807d0107 0x15f4202800a8027) (w 0x5e2b3852f154e 0x81436781610185 0x107c216805b0f76 0x4411587090f52))))) (q (q (q (q (w 0x1ef4388806d0a5e 0x3c40098241002a 0x283a03ec0950202 0x8ac10286cf0552) (w 0x1ef4296806d0022 0x1da41f387bb02ce 0x4c120801500fa 0x84a03ec10101e2)) (q (w 0x1f455d842d1582 0x1c44297854b07ce 0x1ea404a8567002a 0x10bc005407d802a) (w 0x16c06140938836 0x15436681610157 0x44115824100e6 0x25406e806d0202))) (q (q (w 0x1eb41ee87ab0a96 0x1b6009807d07ae 0x1eac03687091309 0xf741eb80950012) (w 0x992036c52f00fa 0x21442db894501e6 0x8ac45585e10bbe 0x2a3c4a2407380b6)) (q (w 0x2c62cb87aa80fb 0x13e057804f00f9 0x20c1f583f10161 0x99205bc34700da) (w 0x8ac30285b901c2 0x1b407740c38a56 0x1f602d807c81c3 0x22d2070c59701c1)))) (q (q (q (w 0x38607080ef87ba 0x384079c3e70f51 0x1eec0368994821f 0x1e62070c0e1021e) (w 0x165c05b879d07ce 0x4460aa868a821f 0xe7c0d4805b12fa 0xb5c22880d301be)) (q (w 0x1d9c06882f10dd2 0x44407e40df8b32 0x172c2af88bd00b6 0xb1437480470c06) (w 0xbbc0bc85171322 0x161416b82e505e2 0x137c06884350ece 0x152c1ad836308a2))) (q (q (w 0x34c036801304ba 0x2542cc80090022 0xf9c08080e1021e 0x44603e87ac808f) (w 0x904023800f00aa 0x4c00880d30456 0xf9c08080e1021e 0x34c1158110801f)) (q (w 0x15dc1b98a76808f 0x26ac1ff84010016 0xf2c1c780df066e 0x10dc280850313d6) (w 0x194c33e809d08f6 0x67c06186230c6e 0x1ec40bc84d300b6 0x2a405780550f5a))))))))) (q (q (q (q (q (q (q (q (w 0x13243b38047014a 0x151c120825d069a 0x3c2cc852b01a6 0x2dc08080110a96) (w 0x43c04a801301c2 0x1cc0f5400f87ce 0x18a420085770076 0x6b41e585a7066e)) (q (w 0x11ec19485010a06 0x194c33e809d0696 0x67c05480c30c6e 0xd34269807d009e) (w 0x34c2a3822b04ba 0x1f2c01dc4bb0a56 0x165c087800f0f9e 0x38408080110026))) (q (q (w 0x1874326828e801f 0x18a44d584d50652 0x18bc17c80770b4e 0x151c12e834d0b6e) (w 0xe62568039072e 0x864152894b0179 0x177c2f98283159a 0x1b6404a80390b86)) (q (w 0x67c0a187770152 0x16c2d0807d009e 0x1e943f687df0a5a 0x4c115800f00f6) (w 0x38406980b700da 0x1ebc007c0110202 0x4e160801e8023 0x7a01cc287003d)))) (q (q (q (w 0x150415d4047899a 0x156285836a809f 0x15e2a080cb00ad 0x1ba036c0bf003d) (w 0xa1400f406f817e 0x1de12a801e80e7 0x7a04ac27d003d 0x2e400f40b7857e)) (q (w 0x2f612c801e8173 0x7a05dc0bb003d 0x8d400f40bf8a72 0x37e120828c8187) (w 0x7a050c2410141 0x90448a40e1859a 0x43e2ca801e8203 0x7a014c029003d))) (q (q (w 0x255400f41119046 0x456421801e8227 0x7a092c189003d 0x284c00f41278d6a) (w 0x4b6464801e8257 0x7a098ca3b003d 0x96c00f413594b2 0x4fe515801e8273)) (q (w 0x7a0a0c2ed003d 0x1400f41438326 0x17602e801e800b 0x7a022c045003d) (w 0x1bc00f41038206 0x4600887b4803f 0x1482037c90302ed 0x52405080a3064a))))) (q (q (q (q (w 0xb2448982b7042a 0xc6c4ba8aa70616 0x1bac0628a89113a 0x1c444b982650422) (w 0x151401c822b0502 0x1efc17f8267035e 0x9342ad883b001e 0x1ef2050c7c90ace)) (q (w 0x99c01c80a10032 0x6600787bf05fe 0x643e387730f79 0x1efc01c85f70ca2) (w 0x2bc52f40a1801e 0x137418387bc8147 0x1f040638a250bd6 0x3c3df81070f06))) (q (q (w 0x1f1c29587c30146 0xe411580a10032 0x1ef200cc2ff04ce 0x3c3df8019006e) (w 0x249417f82670072 0x2042b040198072 0x14c40078019049a 0xf943da40198f52)) (q (w 0x1414220403987e2 0x19a4302885904c2 0x1ff406740a18ce6 0x6bc2a280a08147) (w 0xb5c4e984888143 0x28633480a110b2 0x31e3e280f11189 0xc6435c40cf83ce)))) (q (q (q (w 0x5161798586820f 0x26220a3c5970305 0x152410941498856 0x254c4238342829b) (w 0x544302804082c7 0x58c02787170ce6 0x10611580cb12a6 0xe61ed80710071)) (q (w 0x1fd40e8891310bd 0xf4c1f380710e42 0x1c20b1c6ab009f 0x1ed20b2c16307be) (w 0x13c0b2816307ea 0x596064879882c7 0xb3a0b5c04f0f69 0x5ae027816b07ba))) (q (q (w 0x251410c887712b5 0x1ba406f805b0506 0x156c078822b04ba 0x16e42f4804f0e1a) (w 0x1504258899b0ce6 0x256a078c16302d6 0x3c402080a50562 0x150417f85710962)) (q (w 0x1ec40b581630a4e 0x1e6402787ad009e 0x24da020c039009e 0x1ee2027c44f05ca) (w 0x1c2001c9d90006 0xf9c3e240f187a6 0x3c61e980f1002a 0x1ee20b1c3dd0f6a)))))) (q (q (q (q (q (w 0xba40018033009e 0x3c4004804102c6 0x20d2001c0f1059e 0x4e418780e10172) (w 0x5f406d80730256 0x109a019c00304da 0x24fc40e86e902a2 0x20f402d80fd0f72)) (q (w 0x10613686ab0f32 0x172c33887850ab9 0x20dc01985410082 0xc16783dd0f6a) (w 0x24fc3dc40398072 0xb3c01c80cb0dd2 0x1f2201cc0330d56 0x54001826d10be))) (q (q (w 0xe01c83d30072 0xe61ad83630861 0x106495816d0625 0x156c06380190d59) (w 0x3cc3dd4019931e 0xf64067404f8032 0x38641e804481b7 0x33c1ef80db0f55)) (q (w 0x20f4136807681b7 0x4441bc882e80ef 0x36a095c83d04da 0xf643dc40db8b26) (w 0x41444b4139819e 0x4e42b3812b01c2 0x36c08c883d04da 0xf643da40db80e6)))) (q (q (q (w 0x33c06d83e301c3 0xae015813e819f 0x1dc06dc5910231 0x1b2c092407780e6) (w 0x51c0674105801e 0x63c09681050fa6 0x11406d4105827e 0x1cc08280770a1e)) (q (w 0x16443da402b8056 0xfd4015826d0232 0x2c408c404587d2 0x9b406d407784da) (w 0x165c3e941058056 0x46403b83ef020a 0xae015804504da 0x120405c81310f71))) (q (q (w 0x36a022c02b02fa 0x2e4022874f0066 0xfd441c40338056 0x20e2019c02b0066) (w 0x11601583f70b22 0xe4535810f11cd 0x9b408885670256 0x2d403980450232)) (q (w 0xac01984810172 0xe601580b90f72 0x33c01982910f55 0xce01580b91072) (w 0xcc3dc84c10249 0xe4240802b0172 0x4400a80da8067 0x33c01580b90066))))) (q (q (q (q (w 0xce0ad818c8057 0x1eda01cc4d3093d 0x54063404587de 0x116022855b07c6) (w 0x1d3c039c0390f59 0x156c015801101c6 0x218c1414045808a 0xfbc0224077833e)) (q (w 0x2d62c887d4808b 0x13a05cc17113e1 0xac09340c7802a 0x36e2cd8146819f) (w 0xb203cc51500f1 0x154406e402d8aa6 0x38e297814c81bb 0x792082c5411149))) (q (q (w 0x15540a2410f82ea 0x3340a8838a8223 0x157403888648233 0x12e42e580718ce2) (w 0x1c2093c53f077e 0x1c629f83bf0972 0x29407a88f300a9 0x170c2e5832281eb)) (q (w 0x6c125412d8a7e 0x1f7a00dc0af01f6 0x1f1c3f6833d010a 0x17ac0f187de810b) (w 0x91c04281b5040e 0x19ac32686050fda 0xf241d58503078e 0x1e442d285d90b4e)))) (q (q (q (w 0x18bc401801b0346 0x19cc2dc85270cd2 0x1f1c096853f1336 0x2fc05e401b9122) (w 0x1acc022876e810b 0xce40f9412d801e 0x23209cc7a30f8a 0x162201fc091007e)) (q (w 0x2622046c58b05fa 0x54405286d90226 0x256407d8695029e 0x2462a080cb0182) (w 0x35400080530339 0x1d405a40018bb6 0x2a24049871280a7 0x31c03d40b58592))) (q (q (w 0x1f4c1df805281ab 0x2a3c12240539166 0x1d41ea87aa8227 0x1eaa09fc5910faa) (w 0x198c0a2c4ed0a6a 0x280406e8a2f08ae 0x1eaa0a3c0750e2a 0x24c513414d87b2)) (q (w 0xb5c3688175016a 0x15c40289cb0d1e 0x17340a686af0196 0x254c339866b0c0a) (w 0x37449f86ed0aa6 0x150403a87cb0a4a 0x1eaa02bc1470ea6 0x1e7402b81150556))))))) (q (q (q (q (q (q (w 0x159c54880dd027e 0x1d42ce876b0fae 0xba02bc5910faa 0x219c3a984db0196) (w 0x4ac331845b159e 0x24fc3768553019e 0x55c3a9402f80ea 0xb40178acf0f96)) (q (w 0x1f5c02b87cd00ea 0x16743b585910faa 0x53403a40b59522 0x277a067c5910faa) (w 0x2b44e58717018a 0x173415282c90da2 0x83c0a2899b0ce6 0x154c17586dd153e))) (q (q (w 0xbc29e893f0dda 0x3763e68075005a 0x272c368885d0f55 0x173406e87530196) (w 0x33c357899b0ce6 0x14f401780b50cc6 0x1bb402b87cd005a 0x1f543eb8075127e)) (q (w 0x2a442ce85910ed6 0x26c3a7402d8b36 0x1674017c7670006 0x540f383d3005a) (w 0x2d62d58057805a 0x33e02b85910f49 0x37602b85910f6d 0x4ba081c17f0205)))) (q (q (q (w 0xf4c06e411580ae 0x115448d412b805a 0x1d7419c81e10142 0x164433986050fca) (w 0x4ac0f38063139a 0x23b40678057123e 0x3243ae40a1805a 0x79c2c8812f8fca)) (q (w 0x28401581150256 0x28606780b500ae 0x4cc27588130fbd 0x216402b87e50672) (w 0x164433886210cd2 0x4540f38063139a 0x23b401683d307d2 0x2562099c0cf01ba))) (q (q (w 0x1409a814f0a46 0x16c09981310092 0x79c03183e9022a 0xb447680a107a6) (w 0x15c48f80b505fe 0x6a002c0dd019e 0x7fc334862f0132 0x181406981051322)) (q (w 0xb200dc9530ce6 0xa2c37a406387d2 0x2564056813b0db2 0x295400d80d31322) (w 0x18c08a80df00b6 0x247c00480b50eba 0x1814293802d00ae 0x1cc44e686730b9a))))) (q (q (q (q (w 0x4ac2c881e70ab6 0x6e25c80dd019e 0x2e4031c38f01e9 0x219404886f50d0e) (w 0x188425c8551083a 0x49c07e8a5500e2 0xf4c0f380d300b6 0x1d7448f80dd000a)) (q (w 0x454067802d00ae 0x1c605a801b0056 0x17e068805f0015 0x1b640348421003d) (w 0x1bd406081b10d2a 0x17c16982f105de 0x34c07e814f00e2 0x16c004875d024e))) (q (q (w 0x33c05a802b022a 0x1400d83d303ce 0xb402b891f01ba 0x11bc03185888037) (w 0x164400d401f829e 0x256400f80fa8037 0xe84021401f805a 0x9e437a80b9076a)) (q (w 0x146c00f80c5019a 0x2d417580571466 0x7e29f802d083a 0x20a4000899f03e5) (w 0x7c21b84550dea 0x97402b802d0fda 0x16c293811d06da 0x18bc33985e90b9a)))) (q (q (q (w 0x273433886210cd2 0x120425c85910a7e 0xfa408a80d10aa2 0x17c1e981e7019e) (w 0x37400d800505d6 0xb405a8057123e 0x504023800c8003 0x50c06186bf045e)) (q (w 0x6c00080bf0092 0x2448f80dd000a 0x9a2000c0b500ae 0xf9406e400582f2) (w 0x1eea000c001005a 0xd92006c6af00a6 0x6e0e782f7151a 0x21241bb81df00f1))) (q (q (w 0x6e28d801b04de 0x7e05d89050179 0x2cc16d82dd0bd5 0x10e030807e805b) (w 0x9ca023c2d30119 0x6e00485530036 0x2a029c5a101dd 0x1f4a005c39f0742)) (q (w 0x14e2d08053118e 0x21a02bc22b0155 0x1534007828107c2 0x127c3a740618a5e) (w 0x202426880610f5a 0x1b12030c7b90022 0x182031c75f150e 0x14c206898b07ae)))))) (q (q (q (q (q (w 0x146c47e81be80c3 0x6c519858b01d2 0xbac140854d001e 0x146c42b85868037) (w 0xf3c034c84904de 0xa04175801b08b6 0x1eda00dc54d001e 0x6c038c74f00e6)) (q (w 0x3c1eb87af0f72 0x18602980611316 0x2b411480ab0f45 0x14841ea87dd02c2) (w 0x2a1c2b383250dae 0x14d43fa85530e12 0x1dd43e9840d075e 0x2403086b700a6))) (q (q (w 0x1f4c49e80610f6a 0x26c3ad406180c2 0x231c03040038006 0x384030c06107ba) (w 0x1cc022898a80e7 0xfca029c05300c2 0x15c3ad40618aa6 0x11a421b8a2f0fba)) (q (w 0xe5c07f85cd0c92 0x56402987a300b6 0x1ed2029c93f0de6 0x1fcc056805307aa) (w 0x16843ba886f0b2e 0x21743da40538fa6 0x1dd43f980530dae 0x1adc2d0886f0b2e)))) (q (q (q (w 0x14e3da83d30fa6 0x234202bc0090569 0x2449540738012 0x1fe004851280f3) (w 0x22a046c009021d 0x24088408b8012 0x26600480e28123 0xca037c00900dd)) (q (w 0x2402040338012 0x1600480048083 0x11a04dc0090205 0x38402940098012) (w 0x1d9a029c0d9008f 0x5640b386e900c2 0x32c051897280c3 0x1d3c1158545035e))) (q (q (w 0x3c3d780610dd2 0x231400d893f0ace 0xf5c4c283d7077e 0x3c03887ae80c3) (w 0x22fc030801b07ae 0x1eac1eb879900c2 0x11c1eb83dd00a6 0x6c1f080468037)) (q (w 0x1eb40bd81c48037 0x159c297800f0f5e 0x57407b40478e9e 0x1f12029c6930b76) (w 0x1bca030c01b0306 0xd402a4071888a 0x2e428d837101ce 0xbac02f85510d0e))))) (q (q (q (q (w 0x3ec1218a06806b 0x28602d85cd0bd2 0x1f143f4803b0fb9 0x1d6c01dc7a30036) (w 0x18741e181088147 0x2b4025811300ee 0x12e0cf84bb00b6 0x1b5c204803500e1)) (q (w 0x1e3420087dd0096 0xdb420687a30fd2 0x1f4c3f182eb00be 0x1c600d87c501b6) (w 0x1f74349822100ed 0x1bca03bc0b914a2 0x1f1405680770232 0x1de3d1805b0036))) (q (q (w 0x334089819f0fb9 0x152055c01b0f8a 0x15651989eb06e2 0x13407e889312e1) (w 0xfc021404d80b6 0x2c0a4806b0612 0x67c02681550d26 0x2bc05480070fba)) (q (w 0x1bcc06680ab014a 0x1b5c0bc808b006a 0x16c25d807100ee 0xbac02880d100be) (w 0x1e8c3c680a304ba 0x1fd43f185510d6e 0x1f4c2ba8573081a 0x1ed400d87c501b6)))) (q (q (q (w 0x18201fc0610eea 0xee35b875b0076 0x1c63d1807d0fb9 0x90c0a48a710099) (w 0x1c405280af0152 0x33405086371006 0x152038c2190de6 0x12c2fd86d7014a)) (q (w 0x36c3e9852b0aee 0x158c25d801b0f8a 0x67c26984371466 0x864066896a8097) (w 0x15400286f3014a 0x12c15786d7006a 0x162c27087dd033e 0x344170805f086e))) (q (q (w 0x1f8c25d805b05d6 0x6c3e280db0fa6 0x10c2708064800b 0x52403580570612) (w 0x1340aa869314a2 0x2a400387dd033e 0x33405580a5015e 0x22c0bc80350de6)) (q (w 0x1f143c680770dae 0x9743f185510036 0xb843fa805105d6 0x1e8c25d86b700b6) (w 0xd40388310800f 0xa9415786d702f2 0xb8425d8005000e 0x97435b87a30f1a)))))))) (q (q (q (q (q (q (w 0x1f8c175805f01a2 0x1f1406d87d30fea 0xfc01d87b50036 0x1f4a002c0610eea) (w 0x6c3e2800781b6 0x52c072811a806b 0x1194379881f076a 0xbac2c4856f00a2)) (q (w 0x22b201fc7750aaa 0x3dc0bf800b00f2 0x54433d85c300a6 0x1b5c056803f019a) (w 0x1e8c00d87c50672 0x15542c4856f00a2 0x1dd4175858b09b6 0x17a414187dc8017))) (q (q (w 0xd4434986230442 0x280c02d838f14a2 0x162c4fa800b02f2 0x1f1419c84810d6e) (w 0xbac3d184a10036 0x1fd4002803500a2 0x1f72005c03b0eea 0x4e4318864d0ee6)) (q (w 0x2c21b84550de6 0x6c03086b7006a 0x163da87f5000a 0x2e00d80db0f89) (w 0x2c3e983e50009 0xbfc14e40058f6a 0x1e8a002c01b000a 0x20341e240358192)))) (q (q (q (w 0x17142e188510c5e 0x18bc09182488077 0x3ec2e285c310a2 0x110c0858402807f) (w 0x1f4c1f480048087 0x1dd2002c7b50016 0x31a001c7f30006 0x654005c0050036)) (q (w 0x7f40b9404b8fae 0x13612e8437087e 0x14600780c90f99 0x1a415280c50715) (w 0x15600d899480a7 0x1f9202bc045117d 0x54a02fc00f0b2e 0x314034406180b6))) (q (q (w 0x270426d8389136e 0x19608b851b1466 0xce425080ad00c1 0x17e02f810d072e) (w 0x1402f81610219 0x1402b800b00aa 0x139404840558016 0x40422f8225053e)) (q (w 0x1cc01983130082 0x1542cb86d88083 0x76005801d0016 0x1524007847300c9) (w 0x1f2c14082eb0672 0x3c3e684a10ed6 0x253202ac0510ea6 0x150c05680550076))))) (q (q (q (q (w 0xee00787cd0672 0x162c28d89af11d1 0xbac14080eb1466 0xec21b85990ed6) (w 0x1443a9800f0a92 0x1eec368800b00f6 0x12c00d800d0f3a 0x10201dc01d000a)) (q (w 0x1a3c37682eb0502 0x57c0ae81510ed6 0x1443a9803b029e 0x343ce87bb0da2) (w 0x6c025800b003a 0x62005c005001e 0x1aea00cc0050036 0x1dda00ec779008a))) (q (q (w 0x1db201dc6b9008a 0x1f7a020c6b1008a 0x1d7401d80d3006e 0x3c00a85a10fca) (w 0x5a01bc019000a 0xa045178acf00a6 0x20c026881705d6 0x142a78347001e)) (q (w 0x206c2d080ad0332 0x58440d4017868e 0x2c1a38037002e 0x1143b340178032) (w 0x165c00b40198d56 0x141f586cc802f 0x1eaa00bc0170016 0x2c00b800507d6)))) (q (q (q (w 0x1400d80f28017 0x1ec1f3802e802f 0x14005802f88ca 0x78452a87a0806f) (w 0x17cc2fc85b70b96 0x1d3a025c0d313da 0x29cc056804b07ce 0xabc002800f002e)) (q (w 0x1ee201bc00b006e 0x9cc28d86e9140a 0xfc06280cd1272 0x2b4007805b0f5e) (w 0xabc295854f04ba 0xf9c3cc828107ce 0x1400b808f005e 0x1200bc00b006e))) (q (q (w 0xe4020402f805e 0x1a840028037825a 0x5c0178005008a 0x5c01b40398016) (w 0xbc01c8747000a 0x1400b80890016 0x6c06a40178016 0x2c2cc800508ca)) (q (w 0xfc40024017802e 0x1f6200bc00b002e 0xf9c366402f801e 0x2e0058017000a) (w 0x3c3f2885d0fcd 0x18a00bc0050016 0x14440dd87a70192 0x3c216823f10ba)))))) (q (q (q (w 0xde0228531023e 0x5a408381dd00dd 0x1bd449c8281011a 0xce409780c900b6) (w 0x1ec3d284fd072e 0x6c027800b006e 0x14022800f01ae 0x217400e4017802e)) (q (w 0x1400580170076 0x18bc42c8120802f 0x25943a3861b00fe 0x1a8a00ec3390192) (w 0x1d8c21b801d07de 0x1de41cb842d0132 0x1dac3b2876f0eee 0x2c00780d7002e))) (q (q (w 0xfac00d8005009e 0x2b3c0234017800a 0x14bc3dc8a870126 0x2c00b87b70ece) (w 0x6c06a85a1000a 0x31c1494017800a 0x5e002801b002e 0x53c07c401d8b2e)) (q (w 0x23401980c50d1e 0xa043eb82eb01d6 0x1d4c02d83390946 0x3c3e6879d0192) (w 0x19c025086e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121),(1,1117016410968490048),(2,16643981365),(3,136354475212887),(4,9408947490108697223340),(5,10469965877),(6,123159664394264),(7,2040039),(8,14228062310),(9,106115556941876),(10,2072663),(11,8322482229),(12,136903425261592),(13,14429388853),(14,8053858357),(15,604181237028121879175312220212),(16,32038969437731422795522052),(17,1121513969188143287),(18,123158188236896),(19,1121519466812538966),(20,544758000333995134207485255732),(21,12953264180),(22,8032601761537641059750906886799364),(23,16710942820),(24,12618969110135473364999),(25,5050874648898949607299360267886617),(26,74960780054225078624641049),(30,16710811720),(33,1032479775090480891390486372381),(36,106115288719412),(39,16711860310),(44,15034122327),(46,7121298991499581726772),(51,16912449560),(54,117108525670452),(58,139103255052384),(64,136904835907797),(66,7859159749997756579892),(67,9187586568371545112760),(69,77078097811932906366886045),(70,869295895434469521),(74,136901614297140),(75,124824616366432827151122451),(77,9408852893623250985012),(78,59157582688699094747739625779695370244),(79,16710639640),(88,15034122365),(89,767558491579603399040955498500),(91,106115557072948),(95,16443416628),(97,12282388532),(99,16980582614),(100,463918595274367001),(118,53332085735449),(120,16980386005),(146,1148554809747972148),(148,15034122305),(151,76170812957718852141654041),(178,7822320263809011736601),(195,136352327729239),(210,11544076420),(216,10330568511489306730504),(217,17047691477),(303,1396149973036613654),(398,10330505459994743455761),(422,1491011),(428,15053020595190753755202),(690,631405037375556232685008658455),(723,1787965337157812228),(731,3383607),(754,3481897),(756,3547433),(758,14942340130748496445506),(760,1842030525603495980),(771,14905446623357811671084),(783,3481929),(791,3383639),(806,3416421),(807,1333105625097617433),(818,10367565624764386639920),(920,136353804632183),(1037,8053653528),(1039,9150310206077084893214),(1112,15638249545),(1119,16913006689),(1122,16710811672),(1140,9408708773487305965734),(1143,2031721),(1192,846808417636857832456608858151),(1202,12101532530700077023257),(1203,10920940921525859721221),(1216,31433842368565814363340808),(1265,1148548761964232863),(1283,10920940906132697022489),(1368,1121513418089300032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743184 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x17a431789510c9d 0x8844b286230c36 0xbac046868f0736 0x1d4c19c84a30502) (w 0x1f5c00787cd0192 0xfac3ce8033004a 0x2c00d801d0f76 0x32012c005002e)) (q (w 0x3600d8025003a 0x3200ec599002d 0x5a006c00507ce 0x1ee200bc00d0162) (w 0x1d3c2a782810116 0x9600787af0192 0x1d9c01283f10f31 0x1400d87a90032))) (q (q (w 0x7400b800d0016 0x2e17889e2800b 0x181a002c0010009 0x3612f82630356) (w 0x3416d82dd0be1 0x9741a683590bda 0xeac2078042801b 0x66002809a802f)) (q (w 0x2da00dc0050091 0x14036401d800a 0xce00280be804b 0xa201bc0050185) (w 0x140764029800a 0xee00281248073 0x25201fc00500b9 0x140094041800a)))) (q (q (q (w 0xae002802a8027 0x7a021c0050109 0x5943d44005800a 0xd601a87c4803f) (w 0x1f4a022c0010f69 0xf8426040478002 0x10c0f781a48093 0x940198137000a)) (q (w 0x1dd401586b6800b 0x147c1f28028804b 0x4c2108179000a 0x4e06388be800b) (w 0xf9c3ad80350fc5 0x128c0174029868e 0x206a015c8ef095e 0xf543dd402f8002))) (q (q (w 0x1f5201ac0390f3a 0x417f87f30026 0x540178035077e 0x562cc802f006a) (w 0x541f280f10f49 0xfc409480158b32 0x5600a80450f32 0x31a017c5a1008d)) (q (w 0xd6033802f07ae 0x4ba013c039004d 0x3c01383bf018e 0x9e00a8035005e) (w 0x1f52017c039008d 0xbc1df85a100ea 0x153c02080868087 0x9c01a8043001e))))) (q (q (q (q (w 0x16640198015068e 0xf4c3e240278252 0xce02280270002 0xcc17f8001030d) (w 0x13a01ac09f0067 0x106019802707ba 0x44011801f0e9d 0xd402083bf07ce)) (q (w 0xd1c01380330ab6 0x40124011802a 0x400340158022 0xf94003c015005e) (w 0xca4006401f808a 0x13c41a88353066e 0x25a006c02b043a 0x4f42d383ad014e))) (q (q (w 0x27401680b30042 0x193c50389670336 0x179430f8031001a 0x193400b85b70c5e) (w 0x6c42e285c30b92 0x36069805b0056 0x8641cd86650639 0x7401f83110d26)) (q (w 0x2c178800909b6 0x3440f86f308aa 0x1cc401480d30aa2 0x1fa4232802b0eb6) (w 0xc3ee84d30f1a 0x7c3d180050dae 0x1dd43fa83d30f8a 0x402280070022)))) (q (q (q (w 0x5744c04003802a 0x159434981a90442 0xdc00d801911d2 0x7c3d1805b0006) (w 0x1436b83d30f8a 0x1c00087750fea 0x440158045002a 0x2ac2001c8c50003)) (q (w 0x400887670072 0x22c401d40038006 0x3c1eb87c9007a 0xea002c0030002) (w 0x143dc87a90092 0xe000800f0006 0xc1df80130ed5 0x2002c0110002))) (q (w 0xea002c00507ce 0x4002800f0102 0x162002c0010366 0x1d9c01d84c107e2) (w 0x3c00180050f72 0x110002 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743184 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1144 21),(R u37 Z2278 37),Z3577⟩,⟨Z360,Z1427,Z2594,Z3888⟩,⟨(R u108 Z598 108),(R Z1627 u28 28),(R u57 Z2923 57),Z3987⟩,⟨Z825,(R u101 Z1985 101),Z3209,(R Z4082 u42 42)⟩⟩,⟨⟨(R u65 Z62 65),(R u56 (R u20 Z1201 20) 56),Z2368,Z3658⟩,⟨(R u65 Z449 65),(R u85 Z1487 85),(R u56 Z2653 56),Z3924⟩,⟨Z677,(R u101 (R u65 Z1698 65) 101),(R u121 Z2945 121),Z4012⟩,⟨(R u20 Z899 20),Z2052,(R u64 (R u56 Z3284 56) 64),Z4107⟩⟩,⟨⟨(R u65 Z116 65),Z1288,Z2391,Z3758⟩,⟨Z505,Z1538,(R (R (R Z2696 u84 84) u114 114) u120 120),Z3942⟩,⟨Z747,Z1788,(R u57 Z3003 57),Z4047⟩,⟨(R u20 Z992 20),Z2181,Z3427,Z4127⟩⟩,⟨⟨(R Z191 u84 84),(R Z1363 u28 28),Z2429,Z3829⟩,⟨Z546,Z1580,Z2850,Z3964⟩,⟨Z790,(R u101 Z1894 101),(R Z3100 u128 128),Z4065⟩,⟨(R u21 Z1082 21),(R u108 Z2257 108),Z3509,(R (R Z4147 u63 63) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1159 85),(R u101 Z2320 101),Z3611⟩,⟨Z401,Z1436,Z2619,Z3906⟩,⟨Z621,Z1643,(R u121 Z2930 121),Z3994⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1998 101),(R Z3260 u128 128),Z4086⟩⟩,⟨⟨(R u65 Z68 65),Z1235,Z2372,Z3665⟩,⟨Z462,Z1512,(R u20 Z2657 20),Z3928⟩,⟨Z700,Z1724,(R u57 Z2951 57),(R Z4016 u63 63)⟩,⟨Z936,Z2064,Z3322,(R Z4114 u42 42)⟩⟩,⟨⟨Z141,(R Z1311 u28 28),Z2409,Z3764⟩,⟨Z516,Z1542,(R u101 (R u85 Z2736 85) 101),Z3948⟩,⟨Z771,Z1822,(R u121 Z3026 121),Z4051⟩,⟨(R (R u20 Z1014 20) u28 28),(R Z2193 u44 44),Z3436,(R Z4132 u63 63)⟩⟩,⟨⟨Z287,Z1368,(R Z2457 u44 44),Z3858⟩,⟨Z558,Z1585,(R u56 Z2863 56),(R Z3970 u42 42)⟩,⟨Z806,(R u101 Z1901 101),(R u121 Z3137 121),Z4069⟩,⟨(R u85 Z1105 85),(R u108 Z2262 108),Z3515,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1169 85),(R Z2351 u42 42),Z3620⟩,⟨Z405,Z1447,Z2641,Z3911⟩,⟨Z648,(R Z1656 u128 128),(R u121 Z2935 121),Z3998⟩,⟨(R u85 (R u65 Z868 65) 85),Z2016,(R u64 (R u56 Z3275 56) 64),Z4099⟩⟩,⟨⟨Z88,(R u57 Z1248 57),Z2377,Z3718⟩,⟨Z492,Z1524,Z2661,(R Z3932 u114 114)⟩,⟨Z718,Z1756,(R u121 Z2975 121),Z4037⟩,⟨Z954,(R u121 Z2096 121),Z3328,(R Z4118 u42 42)⟩⟩,⟨⟨Z156,Z1335,Z2416,Z3780⟩,⟨Z521,Z1546,Z2753,Z3952⟩,⟨Z778,(R Z1843 u44 44),(R u121 Z3036 121),Z4055⟩,⟨(R u85 Z1061 85),Z2222,Z3458,Z4136⟩⟩,⟨⟨(R Z298 u69 69),Z1389,Z2488,Z3863⟩,⟨Z565,Z1589,(R u64 (R u56 Z2879 56) 64),Z3974⟩,⟨Z813,(R u101 Z1932 101),Z3158,Z4073⟩,⟨(R u85 Z1109 85),(R u108 Z2266 108),Z3525,(R Z4161 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1182,Z2361,Z3651⟩,⟨(R u65 Z434 65),(R u85 Z1475 85),(R u56 Z2648 56),Z3919⟩,⟨(R Z665 u69 69),(R u37 (R u1 Z1672 1) 37),(R u121 Z2940 121),(R Z4002 u114 114)⟩,⟨(R u20 Z894 20),Z2029,(R u64 (R u56 Z3279 56) 64),(R Z4103 u42 42)⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1271 121),Z2383,Z3735⟩,⟨Z501,Z1532,(R u56 (R u20 Z2665 20) 56),Z3938⟩,⟨Z724,Z1773,(R u121 Z2982 121),Z4041⟩,⟨Z980,(R u108 Z2154 108),Z3339,(R (R Z4123 u42 42) u63 63)⟩⟩,⟨⟨(R u20 Z160 20),Z1339,Z2424,Z3789⟩,⟨Z530,Z1559,(R (R Z2802 u114 114) u120 120),Z3959⟩,⟨Z784,(R u37 (R Z1888 u5 5) 37),(R u121 Z3041 121),Z4059⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u108 Z2253 108),Z3500,(R Z4141 u114 114)⟩⟩,⟨⟨Z334,Z1393,Z2562,Z3875⟩,⟨(R (R Z588 u28 28) u44 44),Z1598,(R u57 Z2917 57),Z3983⟩,⟨Z819,(R u101 Z1939 101),(R Z3205 u128 128),(R Z4078 u63 63)⟩,⟨Z1129,(R u108 Z2271 108),Z3569,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1156 85),Z2299,Z3578⟩,⟨Z378,Z1430,Z2615,Z3895⟩,⟨(R u108 Z601 108),Z1634,(R u57 Z2926 57),Z3988⟩,⟨Z826,(R u101 Z1986 101),(R Z3210 u128 128),Z4083⟩⟩,⟨⟨(R u65 Z63 65),Z1216,Z2369,Z3660⟩,⟨(R u65 Z450 65),(R u85 Z1490 85),(R u56 (R u20 Z2654 20) 56),Z3925⟩,⟨Z683,(R u101 (R u65 Z1703 65) 101),(R u57 Z2947 57),Z4013⟩,⟨Z903,Z2055,(R u64 (R Z3287 u63 63) 64),Z4111⟩⟩,⟨⟨(R u65 Z126 65),Z1305,Z2395,Z3760⟩,⟨Z509,Z1539,(R u37 (R u21 Z2710 21) 37),Z3944⟩,⟨Z749,Z1791,(R u57 Z3013 57),Z4048⟩,⟨(R u20 Z995 20),Z2188,Z3432,Z4128⟩⟩,⟨⟨Z247,(R Z1364 u28 28),Z2430,Z3830⟩,⟨Z548,Z1582,Z2852,Z3965⟩,⟨Z792,(R u101 Z1895 101),Z3105,Z4066⟩,⟨(R u21 Z1085 21),(R u108 Z2259 108),Z3510,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1166 85),Z2325,Z3614⟩,⟨Z402,Z1439,Z2626,(R Z3907 u42 42)⟩,⟨Z622,Z1644,(R u121 Z2931 121),(R Z3995 u42 42)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1999 101),(R Z3261 u128 128),(R Z4087 u114 114)⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1239 57),Z2373,Z3668⟩,⟨Z470,Z1517,(R u56 Z2658 56),(R Z3929 u42 42)⟩,⟨Z703,Z1728,(R u57 Z2953 57),Z4034⟩,⟨(R u20 Z941 20),(R u57 Z2076 57),Z3323,(R Z4115 u42 42)⟩⟩,⟨⟨(R u20 Z149 20),(R Z1312 u28 28),Z2411,Z3775⟩,⟨Z518,Z1543,(R u101 (R u85 Z2742 85) 101),Z3949⟩,⟨Z774,Z1828,(R u121 Z3027 121),Z4052⟩,⟨(R (R u20 Z1015 20) u28 28),(R Z2194 u44 44),Z3437,(R Z4133 u114 114)⟩⟩,⟨⟨Z288,Z1378,(R u108 Z2468 108),Z3859⟩,⟨Z559,Z1586,(R u64 (R u56 Z2867 56) 64),Z3971⟩,⟨Z809,(R u101 (R Z1904 u69 69) 101),(R u121 Z3138 121),Z4070⟩,⟨(R u85 Z1106 85),(R u108 Z2263 108),Z3521,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1170 85),Z2356,Z3633⟩,⟨(R u1 Z408 1),(R u21 Z1449 21),Z2642,Z3915⟩,⟨Z650,(R Z1657 u128 128),(R u121 Z2937 121),Z3999⟩,⟨(R u85 (R u65 Z873 65) 85),(R u56 Z2025 56),(R u64 Z3276 64),Z4100⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1251 57),Z2379,Z3721⟩,⟨Z495,Z1527,(R u20 Z2662 20),Z3933⟩,⟨Z719,(R Z1761 u114 114),(R u121 Z2976 121),Z4038⟩,⟨Z956,(R u121 Z2102 121),Z3331,(R Z4119 u42 42)⟩⟩,⟨⟨(R u20 Z157 20),Z1336,Z2417,Z3783⟩,⟨Z522,Z1547,(R u56 Z2764 56),(R Z3953 u114 114)⟩,⟨Z781,(R Z1844 u44 44),(R u121 Z3037 121),Z4056⟩,⟨(R u85 Z1062 85),(R u108 Z2250 108),Z3460,Z4138⟩⟩,⟨⟨Z300,Z1390,(R u57 Z2490 57),Z3864⟩,⟨Z566,Z1592,(R u56 Z2882 56),Z3978⟩,⟨Z815,(R u101 Z1935 101),(R u64 Z3172 64),Z4074⟩,⟨(R u85 Z1110 85),(R u108 Z2267 108),Z3563,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u56 (R u20 Z1189 20) 56),Z2365,Z3652⟩,⟨(R u65 Z437 65),(R u85 Z1478 85),Z2649,Z3920⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1677 1) 37),(R u121 Z2941 121),Z4003⟩,⟨(R u20 Z896 20),(R u56 Z2030 56),(R u64 (R u56 Z3281 56) 64),Z4104⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1274 121),Z2386,Z3742⟩,⟨Z502,Z1533,(R u56 (R u20 Z2666 20) 56),(R Z3939 u63 63)⟩,⟨Z734,Z1774,Z2999,(R Z4042 u114 114)⟩,⟨Z982,(R u108 Z2156 108),Z3341,Z4124⟩⟩,⟨⟨(R u20 Z161 20),Z1340,Z2425,Z3791⟩,⟨Z531,Z1565,Z2806,(R Z3960 u63 63)⟩,⟨Z786,(R u101 Z1889 101),Z3052,Z4062⟩,⟨Z1076,(R u108 Z2254 108),Z3501,(R Z4142 u114 114)⟩⟩,⟨⟨Z335,Z1421,Z2563,Z3876⟩,⟨(R (R Z589 u28 28) u44 44),Z1599,(R u57 Z2918 57),Z3984⟩,⟨Z820,(R u101 Z1941 101),(R Z3206 u128 128),Z4079⟩,⟨(R u21 Z1130 21),(R u108 Z2273 108),Z3570,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1157 85),(R u101 Z2304 101),Z3579⟩,⟨Z395,Z1432,Z2616,Z3896⟩,⟨(R u108 Z604 108),Z1635,(R u57 Z2927 57),Z3990⟩,⟨Z830,(R u101 Z1987 101),(R Z3258 u128 128),Z4084⟩⟩,⟨⟨(R u65 Z64 65),Z1222,Z2370,Z3661⟩,⟨Z459,Z1500,Z2655,Z3926⟩,⟨Z692,(R u101 (R u65 Z1704 65) 101),(R u57 Z2948 57),Z4014⟩,⟨(R (R Z932 u84 84) u114 114),(R Z2058 u120 120),Z3319,Z4112⟩⟩,⟨⟨(R u65 Z128 65),(R Z1309 u28 28),Z2400,Z3762⟩,⟨Z512,Z1540,(R u37 (R u21 Z2716 21) 37),Z3945⟩,⟨Z757,Z1797,(R u57 Z3014 57),(R Z4049 u63 63)⟩,⟨(R (R u20 Z1011 20) u28 28),(R Z2191 u44 44),Z3433,Z4130⟩⟩,⟨⟨Z284,(R Z1365 u28 28),Z2435,Z3832⟩,⟨Z550,Z1583,(R Z2855 u120 120),Z3966⟩,⟨Z795,(R u101 Z1896 101),(R u57 Z3111 57),Z4067⟩,⟨(R u85 Z1103 85),(R u108 Z2260 108),Z3512,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1167 85),Z2329,Z3615⟩,⟨Z403,(R Z1444 u84 84),Z2627,Z3908⟩,⟨(R Z644 u5 5),(R Z1654 u128 128),(R u121 Z2933 121),(R Z3996 u42 42)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2000 101),(R Z3262 u128 128),Z4097⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1242 57),Z2374,Z3670⟩,⟨Z471,Z1518,(R u56 Z2659 56),Z3930⟩,⟨Z709,(R Z1734 u42 42),(R u57 Z2955 57),Z4035⟩,⟨(R u20 Z944 20),(R u57 Z2080 57),Z3325,(R (R Z4116 u42 42) u114 114)⟩⟩,⟨⟨Z150,(R Z1314 u28 28),Z2412,Z3776⟩,⟨Z519,Z1544,(R u101 (R u85 Z2745 85) 101),(R Z3950 u42 42)⟩,⟨Z775,(R Z1839 u44 44),(R u121 Z3028 121),Z4053⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2195 u44 44),Z3439,Z4134⟩⟩,⟨⟨Z291,Z1381,(R u108 Z2474 108),Z3861⟩,⟨Z560,Z1587,(R u64 (R u56 Z2868 56) 64),Z3972⟩,⟨Z811,Z1905,(R u121 Z3143 121),(R Z4071 u114 114)⟩,⟨(R u85 Z1107 85),(R u108 Z2264 108),Z3522,Z4158⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1171 85),Z2358,Z3641⟩,⟨(R u1 Z415 1),(R u21 Z1452 21),Z2646,Z3916⟩,⟨Z651,(R Z1658 u128 128),(R u121 Z2938 121),Z4000⟩,⟨(R u85 (R u65 Z875 65) 85),(R u56 Z2027 56),(R u64 Z3277 64),(R Z4101 u63 63)⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1265 121),Z2380,Z3722⟩,⟨Z497,Z1529,(R u20 Z2663 20),Z3935⟩,⟨Z720,Z1765,(R u121 Z2978 121),(R Z4039 u42 42)⟩,⟨Z962,(R u121 Z2109 121),Z3335,(R Z4121 u42 42)⟩⟩,⟨⟨(R u20 Z158 20),Z1337,Z2418,Z3784⟩,⟨Z525,Z1551,(R u56 Z2765 56),Z3954⟩,⟨Z782,(R u108 Z1861 108),(R u121 Z3038 121),(R Z4057 u114 114)⟩,⟨(R u85 Z1066 85),(R u108 Z2251 108),Z3465,Z4139⟩⟩,⟨⟨Z331,Z1391,(R Z2537 u114 114),Z3866⟩,⟨Z576,Z1595,(R u57 Z2914 57),Z3979⟩,⟨Z817,(R u101 Z1937 101),(R u64 Z3174 64),Z4076⟩,⟨(R u85 Z1111 85),(R u108 Z2268 108),Z3564,(R Z4166 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 (R u20 Z1195 20) 56),Z2366,Z3653⟩,⟨(R u65 Z440 65),(R u85 Z1481 85),Z2650,Z3921⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1678 1) 37),(R u121 Z2943 121),Z4006⟩,⟨(R u20 Z897 20),(R u56 Z2031 56),(R u64 (R u56 Z3282 56) 64),Z4105⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1277 121),Z2387,Z3752⟩,⟨Z503,Z1536,(R u20 Z2667 20),Z3940⟩,⟨Z740,Z1782,(R u57 Z3001 57),Z4043⟩,⟨(R Z983 u84 84),Z2168,Z3395,(R Z4125 u114 114)⟩⟩,⟨⟨Z174,Z1341,Z2427,Z3792⟩,⟨Z532,Z1570,(R u56 Z2813 56),Z3961⟩,⟨Z788,(R u101 Z1890 101),(R (R Z3076 u28 28) u44 44),Z4063⟩,⟨(R u21 Z1078 21),(R u108 Z2255 108),Z3505,(R Z4145 u114 114)⟩⟩,⟨⟨(R Z349 u69 69),Z1424,Z2565,Z3879⟩,⟨(R (R Z590 u28 28) u44 44),Z1600,(R u57 Z2921 57),Z3985⟩,⟨Z822,Z1958,(R Z3207 u128 128),Z4080⟩,⟨(R u21 Z1131 21),(R u108 Z2274 108),Z3572,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1158 85),(R u101 Z2317 101),Z3602⟩,⟨Z400,Z1433,Z2618,Z3897⟩,⟨Z618,Z1638,(R u57 Z2928 57),Z3993⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1996 101),(R Z3259 u128 128),Z4085⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1231 u84 84) u120 120),Z2371,Z3663⟩,⟨Z460,Z1507,(R u20 Z2656 20),Z3927⟩,⟨Z695,Z1712,(R u57 Z2950 57),(R Z4015 u63 63)⟩,⟨(R (R Z933 u84 84) u114 114),(R Z2060 u120 120),Z3321,(R Z4113 u63 63)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1310 u28 28),(R Z2406 u63 63),Z3763⟩,⟨Z515,Z1541,(R u37 (R u21 Z2719 21) 37),Z3946⟩,⟨Z763,Z1818,(R u57 Z3015 57),Z4050⟩,⟨(R (R u20 Z1013 20) u28 28),(R Z2192 u44 44),Z3434,Z4131⟩⟩,⟨⟨Z286,(R Z1366 u28 28),(R u64 Z2445 64),Z3854⟩,⟨Z555,Z1584,(R u64 (R u56 Z2861 56) 64),Z3968⟩,⟨Z796,(R u101 Z1898 101),(R u121 Z3132 121),(R Z4068 u42 42)⟩,⟨(R u85 Z1104 85),(R u108 Z2261 108),Z3514,(R Z4153 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1168 85),Z2339,Z3616⟩,⟨Z404,(R Z1446 u84 84),Z2629,Z3909⟩,⟨Z647,(R Z1655 u128 128),(R u121 Z2934 121),Z3997⟩,⟨(R u85 (R u65 Z862 65) 85),Z2011,Z3263,Z4098⟩⟩,⟨⟨Z87,(R u57 Z1245 57),Z2375,Z3716⟩,⟨Z473,Z1519,(R u56 (R u20 Z2660 20) 56),Z3931⟩,⟨Z710,Z1753,(R u121 Z2973 121),Z4036⟩,⟨(R u20 Z945 20),(R u121 Z2093 121),Z3327,(R Z4117 u42 42)⟩⟩,⟨⟨(R u20 Z155 20),Z1319,Z2414,Z3778⟩,⟨Z520,Z1545,(R u101 (R u85 Z2746 85) 101),Z3951⟩,⟨Z777,(R Z1842 u44 44),(R u121 Z3029 121),(R Z4054 u42 42)⟩,⟨(R u85 Z1060 85),(R u108 Z2203 108),Z3445,Z4135⟩⟩,⟨⟨(R Z296 u69 69),Z1388,(R Z2485 u128 128),Z3862⟩,⟨Z562,Z1588,(R u64 (R u56 Z2874 56) 64),(R Z3973 u114 114)⟩,⟨Z812,(R u37 Z1911 37),(R u121 Z3144 121),Z4072⟩,⟨(R u85 Z1108 85),(R u108 Z2265 108),Z3524,Z4159⟩⟩⟩,⟨⟨⟨Z35,Z1180,Z2359,Z3645⟩,⟨Z429,(R u21 Z1461 21),Z2647,(R Z3917 u63 63)⟩,⟨Z656,(R u37 (R u1 Z1666 1) 37),(R u121 Z2939 121),(R Z4001 u114 114)⟩,⟨Z883,(R u56 Z2028 56),(R u64 (R u56 Z3278 56) 64),(R Z4102 u63 63)⟩⟩,⟨⟨(R u1 Z100 1),(R u121 Z1268 121),Z2382,Z3724⟩,⟨Z498,Z1530,(R u56 Z2664 56),Z3937⟩,⟨Z723,Z1770,(R u121 Z2979 121),Z4040⟩,⟨Z979,(R u108 Z2144 108),Z3337,(R Z4122 u42 42)⟩⟩,⟨⟨Z159,Z1338,Z2420,Z3786⟩,⟨Z528,Z1553,Z2799,Z3958⟩,⟨Z783,(R u37 Z1873 37),(R u121 Z3040 121),Z4058⟩,⟨(R u85 Z1069 85),(R u108 Z2252 108),Z3467,(R Z4140 u63 63)⟩⟩,⟨⟨Z332,Z1392,Z2560,Z3868⟩,⟨(R Z587 u44 44),Z1597,(R u57 Z2916 57),(R Z3980 u63 63)⟩,⟨Z818,(R u101 Z1938 101),Z3183,Z4077⟩,⟨(R u85 Z1112 85),(R u108 Z2269 108),Z3568,(R Z4167 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 (R u20 Z1200 20) 56),Z2367,Z3656⟩,⟨(R u65 Z443 65),(R u85 Z1482 85),(R u20 Z2651 20),Z3923⟩,⟨Z671,(R u101 (R u65 Z1692 65) 101),(R u121 Z2944 121),Z4011⟩,⟨(R u20 Z898 20),Z2046,(R u64 Z3283 64),(R Z4106 u114 114)⟩⟩,⟨⟨(R u65 Z115 65),Z1282,Z2389,Z3756⟩,⟨Z504,Z1537,Z2681,Z3941⟩,⟨Z744,Z1785,(R u57 Z3002 57),Z4044⟩,⟨(R Z985 u84 84),Z2170,Z3401,Z4126⟩⟩,⟨⟨Z180,(R Z1362 u28 28),Z2428,Z3823⟩,⟨Z538,(R Z1577 u63 63),Z2849,Z3962⟩,⟨Z789,(R u101 Z1891 101),(R u108 Z3098 108),(R Z4064 u63 63)⟩,⟨(R u21 Z1081 21),(R u108 Z2256 108),Z3508,(R Z4146 u114 114)⟩⟩,⟨⟨(R Z352 u69 69),Z1426,Z2567,Z3881⟩,⟨(R (R Z591 u28 28) u44 44),Z1606,(R u57 Z2922 57),Z3986⟩,⟨Z823,(R u37 Z1969 37),(R Z3208 u128 128),(R Z4081 u42 42)⟩,⟨(R u21 Z1140 21),Z2276,Z3574,(R u21 Z1140 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
