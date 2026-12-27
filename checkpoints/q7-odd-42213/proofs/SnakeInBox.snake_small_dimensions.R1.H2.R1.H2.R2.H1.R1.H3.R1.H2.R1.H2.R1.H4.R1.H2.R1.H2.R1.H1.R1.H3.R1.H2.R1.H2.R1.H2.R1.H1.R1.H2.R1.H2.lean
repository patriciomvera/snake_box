import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2569906 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 7822338331541218279556) (lf 130307497500845) (lf 1884227)) (node (lf 12013756563) (lf 16040845519) (lf 1139544861982818492) (lf 12013756563)) (node (lf 53328528777233) (lf 123709622493385) (lf 3473761) (lf 53328528777233)) (node (lf 62125695672361) (lf 12987084341976450596896) (lf 138549069316126) (lf 62125695672361))) (node (node (lf 11074183301) (lf 8486466157489704943750) (lf 9372026984762365821102) (lf 138551887888456)) (node (lf 2080563219) (lf 132506252353741) (lf 3514795) (lf 2080563219)) (node (lf 1859747) (lf 68725987057749) (lf 3449251) (lf 1859747)) (node (lf 12819325083) (lf 1603338648727093284) (lf 15301640227) (lf 12819325083))) (node (node (lf 4899282953) (lf 8560262142083443769480) (lf 2007251) (lf 16107880560)) (node (lf 120407194837147) (lf 186923151433796) (lf 3424553) (lf 120407194837147)) (node (lf 10920940892388331929608) (lf 123709890863261) (lf 15436218384) (lf 10920940892388331929608)) (node (lf 4228243487) (lf 1071984270166999238) (lf 13422362664) (lf 4228243487))) (node (node (lf 927837190414786694) (lf 14027432133) (lf 16980599003) (lf 16108011632)) (node (lf 86441664234464075638292494) (lf 119311441748167) (lf 3408201) (lf 86441664234464075638292494)) (node (lf 11611185293) (lf 140202833862863) (lf 131951865233436) (lf 11611185293)) (node (lf 581699) (lf 16175145161) (lf 1884212) (lf 581699)))) (node (node (node (lf 1597573) (lf 1468216364241534982) (lf 9298226494919463764140) (lf 16107724912)) (node (lf 5704425491) (lf 62128917192783) (lf 140203706269886) (lf 5704425491)) (node (lf 123705863954589) (lf 1008925627905638600) (lf 3391845) (lf 123705863954589)) (node (lf 11879686289) (lf 123709622460577) (lf 426019) (lf 11879686289))) (node (node (lf 11208302727) (lf 99135754491495030974873608) (lf 111225898279995991999184944) (lf 125358553464916)) (node (lf 188423) (lf 132505178546321) (lf 3375385) (lf 188423)) (node (lf 55528894308389) (lf 68725718556701) (lf 3506557) (lf 55528894308389)) (node (lf 1548349) (lf 9003074085041039229124) (lf 1925155) (lf 1548349))) (node (node (lf 1155085) (lf 1695949) (lf 1126034062429536434) (lf 15436873824)) (node (lf 981886983952629915) (lf 1531274456545656852) (lf 3244331) (lf 981886983952629915)) (node (lf 1417379) (lf 139103053717661) (lf 10940022812) (lf 1417379)) (node (lf 17114325167) (lf 1071983720075411622) (lf 15301640232) (lf 17114325167))) (node (node (lf 6493974569610265067656) (lf 15906480325) (lf 16846119099) (lf 16913358972)) (node (lf 105014166282391) (lf 122609976533143) (lf 3539273) (lf 105014166282391)) (node (lf 8707709976289488437388) (lf 140202699579599) (lf 10603528222) (lf 8707709976289488437388)) (node (lf 1859779) (lf 1958123) (lf 16912449588) (lf 1859779)))) (node (node (node (lf 1335443) (lf 118210990497927) (lf 132507192058063) (lf 2080963)) (node (lf 5704425477) (lf 53331750363153) (lf 3227907) (lf 5704425477)) (node (lf 123705863938193) (lf 16846151899) (lf 3539301) (lf 123705863938193)) (node (lf 102266595197074) (lf 1013431976714698912) (lf 13422362659) (lf 102266595197074))) (node (node (lf 13356032135) (lf 119310502125765) (lf 132507192107185) (lf 131955623329876)) (node (lf 1261025489326342152) (lf 8855378520966094717072) (lf 3490073) (lf 1261025489326342152)) (node (lf 1368103) (lf 123709890977949) (lf 86871082516496) (lf 1368103)) (node (lf 12685107357) (lf 9003074083391570215076) (lf 16107462768) (lf 12685107357))) (node (node (lf 112710479126669) (lf 1695939) (lf 16980549861) (lf 17047486560)) (node (lf 85837127663781805736280084) (lf 119311307415701) (lf 3424565) (lf 85837127663781805736280084)) (node (lf 1925295) (lf 53332690034719) (lf 13087506460) (lf 1925295)) (node (lf 1564861) (lf 57731139051561) (lf 2080808) (lf 1564861))) (node (node (lf 7674638256168252850312) (lf 1695823) (lf 1711438235534458940) (lf 17047617648)) (node (lf 8191210140627843104910) (lf 999917878962077846) (lf 3424597) (lf 8191210140627843104910)) (node (lf 12819226791) (lf 9371954918371161194702) (lf 109961766567966) (lf 12819226791)) (node (lf 55530236715013) (lf 68727060930661) (lf 14227767363) (lf 55530236715013)))) (node (node (node (lf 11074084997) (lf 127007486173319) (lf 140203773452495) (lf 125357748158536)) (node (lf 117108525670533) (lf 132506252353743) (lf 3350935) (lf 117108525670533)) (node (lf 319523) (lf 9224371956933029675162) (lf 3457393) (lf 319523)) (node (lf 170428463366166) (lf 8634112179769926238370) (lf 1753123) (lf 170428463366166))) (node (node (lf 4899020805) (lf 128107132035269) (lf 1085498367650955440) (lf 15302574180)) (node (lf 153933775536136) (lf 14698602707) (lf 3408159) (lf 153933775536136)) (node (lf 95668720124038) (lf 123709890928845) (lf 109960827043856) (lf 95668720124038)) (node (lf 16980091053) (lf 131407277777095) (lf 2080931) (lf 16980091053))) (node (node (lf 96217938927759) (lf 1925339) (lf 2007257) (lf 138553766936676)) (node (lf 8117414157133615939732) (lf 9003002018649834406036) (lf 3359031) (lf 8117414157133615939732)) (node (lf 7315234829) (lf 123710025195679) (lf 123155772080156) (lf 7315234829)) (node (lf 1450145) (lf 16175145191) (lf 14227767348) (lf 1450145))) (node (node (lf 12013707411) (lf 16040730831) (lf 1139548161054703836) (lf 12013707411)) (node (lf 2214846481) (lf 14564384981) (lf 3244381) (lf 2214846481)) (node (lf 16040452239) (lf 70925010313297) (lf 125354929586206) (lf 16040452239)) (node (lf 117111478853765) (lf 139104396091597) (lf 15033172035) (lf 117111478853765))))) (node (node (node (node (lf 1106053) (lf 8412634141899923931268) (lf 139104127393965) (lf 1884355)) (node (lf 14161240211) (lf 16040714383) (lf 140204511707358) (lf 14161240211)) (node (lf 6509830161) (lf 15101272277) (lf 3490145) (lf 6509830161)) (node (lf 62125695639569) (lf 12987084341976316379168) (lf 17046945822) (lf 62125695639569))) (node (node (lf 13221666949) (lf 1646665) (lf 1974385) (lf 17047289928)) (node (lf 188435) (lf 123709085556881) (lf 3547567) (lf 188435)) (node (lf 1351717) (lf 53332555767837) (lf 3391869) (lf 1351717)) (node (lf 12550824091) (lf 13134568226422339960868) (lf 15302156388) (lf 12550824091))) (node (node (lf 110510650499207) (lf 8560262142083443753096) (lf 2056419) (lf 16913186940)) (node (lf 120407060603027) (lf 1531274456545656852) (lf 3457321) (lf 120407060603027)) (node (lf 10920940892388331913224) (lf 139103322218653) (lf 17046831120) (lf 10920940892388331913224)) (node (lf 12819325087) (lf 1071984270166999206) (lf 14227767336) (lf 12819325087))) (node (node (lf 927837191354310790) (lf 14832771277) (lf 16980598971) (lf 16913318012)) (node (lf 86441664369572614550798358) (lf 122610110881991) (lf 3424585) (lf 86441664369572614550798358)) (node (lf 15906218149) (lf 140202699612375) (lf 138548935098396) (lf 15906218149)) (node (lf 1614019) (lf 1080992019110461640) (lf 876596) (lf 1614019)))) (node (node (node (lf 1204359) (lf 118211393167559) (lf 1957999) (lf 16912449603)) (node (lf 3557007381) (lf 53331750395977) (lf 70926889525345) (lf 3557007381)) (node (lf 10805829777) (lf 14967087323) (lf 3424613) (lf 10805829777)) (node (lf 16174686381) (lf 1013431976714764496) (lf 1335348) (lf 16174686381))) (node (node (lf 13355786375) (lf 12101532526851584983048) (lf 111225344864161882050265136) (lf 15436775508)) (node (lf 118208171532435) (lf 132506252353681) (lf 3408153) (lf 118208171532435)) (node (lf 55528894275589) (lf 105181121517887267174711324) (lf 3539325) (lf 55528894275589)) (node (lf 68723570860085) (lf 9003074085041039229092) (lf 1335403) (lf 68723570860085))) (node (node (lf 9887797121270329483268) (lf 1679555) (lf 2072821) (lf 15772418144)) (node (lf 981886983818403986) (lf 1531274456545656852) (lf 3309867) (lf 981886983818403986)) (node (lf 1532077) (lf 139103053652125) (lf 10469310492) (lf 1532077)) (node (lf 17114325151) (lf 1908841) (lf 1884200) (lf 17114325151))) (node (node (lf 7674566190327676371080) (lf 13758931085) (lf 9372081034554964132026) (lf 2080875)) (node (lf 105014032031895) (lf 999917878962176198) (lf 3244363) (lf 105014032031895)) (node (lf 3288719399) (lf 122609976598687) (lf 10603626526) (lf 3288719399)) (node (lf 1613893) (lf 1925347) (lf 2080820) (lf 1613893)))) (node (node (node (lf 1597587) (lf 127007083520135) (lf 132507192058031) (lf 116561655005256)) (node (lf 5704687637) (lf 62127843385361) (lf 3252619) (lf 5704687637)) (node (lf 15100813469) (lf 14967070875) (lf 3342703) (lf 15100813469)) (node (lf 169328817643556) (lf 1013431976446263456) (lf 13423108168) (lf 169328817643556))) (node (node (lf 1122313) (lf 128106595147973) (lf 132507192074417) (lf 138552693194836)) (node (lf 153933775552532) (lf 14430150867) (lf 3522841) (lf 153933775552532)) (node (lf 3154452519) (lf 139103053766869) (lf 9664004112) (lf 3154452519)) (node (lf 16980091067) (lf 9003074085041038983332) (lf 16912449571) (lf 16980091067))) (node (node (lf 918828891648401540) (lf 1794255) (lf 16980549845) (lf 15436906596)) (node (lf 85837127663781805736230924) (lf 121510330671253) (lf 3473717) (lf 85837127663781805736230924)) (node (lf 1925307) (lf 53332689936415) (lf 109961632350236) (lf 1925307)) (node (lf 1564849) (lf 62129453998121) (lf 548916) (lf 1564849))) (node (node (lf 7674638256168252833928) (lf 6375989319) (lf 1711438235534327868) (lf 17047715964)) (node (lf 8191210140627843072142) (lf 999917328870719638) (lf 3473749) (lf 8191210140627843072142)) (node (lf 11745419407) (lf 8265145767599913156766) (lf 116558836432926) (lf 11745419407)) (node (lf 117111747322053) (lf 139104396091621) (lf 14228676692) (lf 117111747322053)))) (node (node (node (lf 13221568645) (lf 127008023044231) (lf 140203773452463) (lf 15436677192)) (node (lf 85771907383428) (lf 123709085573265) (lf 3416479) (lf 85771907383428)) (node (lf 1351843) (lf 1810525) (lf 3482023) (lf 1351843)) (node (lf 12819341499) (lf 1876069) (lf 1753251) (lf 12819341499))) (node (node (lf 2751602697) (lf 8560262142083443769540) (lf 1085497268139327664) (lf 1884374)) (node (lf 1269787) (lf 14430134419) (lf 3440927) (lf 1269787)) (node (lf 26940786647049) (lf 139103322218709) (lf 116557896908816) (lf 26940786647049)) (node (lf 16980091037) (lf 128108608413863) (lf 426024) (lf 16980091037))) (node (node (lf 113810124972175) (lf 1053962173398220994) (lf 1908953) (lf 17047519332)) (node (lf 8117414155484147122316) (lf 9002984002601856041108) (lf 3424567) (lf 8117414155484147122316)) (node (lf 11879686309) (lf 123710025162959) (lf 125354795368476) (lf 11879686309)) (node (lf 104466222547104) (lf 15638257865) (lf 1753140) (lf 104466222547104))) (node (node (lf 14161191059) (lf 14027448463) (lf 1139548161054703804) (lf 14161191059)) (node (lf 6509830175) (lf 123709622509769) (lf 3318163) (lf 6509830175)) (node (lf 8781505959783715618958) (lf 12987084341976450695248) (lf 15436333086) (lf 8781505959783715618958)) (node (lf 125908377247941) (lf 139104396091565) (lf 15033983072) (lf 125908377247941))))) (node (node (node (node (lf 1204357) (lf 8412670172895966150788) (lf 8855504637150434525356) (lf 1925187)) (node (lf 1220629) (lf 1712209) (lf 140204511707326) (lf 1220629)) (node (lf 88521357631633) (lf 14564368585) (lf 3514795) (lf 88521357631633)) (node (lf 11879702673) (lf 123710025212065) (lf 327715) (lf 11879702673))) (node (node (lf 13221798021) (lf 12101532530700077023300) (lf 62129722499121) (lf 14363033684)) (node (lf 2080563207) (lf 132505178579089) (lf 3178765) (lf 2080563207)) (node (lf 29140078370853) (lf 68725987057741) (lf 3416479) (lf 29140078370853)) (node (lf 16845856923) (lf 130307766132933) (lf 1884195) (lf 16845856923))) (node (node (lf 110510650499205) (lf 745551) (lf 2056403) (lf 2080982)) (node (lf 120407194820755) (lf 186923151433748) (lf 3506473) (lf 120407194820755)) (node (lf 10994736881380318609442) (lf 139103053717709) (lf 86871887822876) (lf 10994736881380318609442)) (node (lf 17114325179) (lf 1044962122311188646) (lf 1753128) (lf 17114325179))) (node (node (lf 44531361898505) (lf 15906513101) (lf 17114816731) (lf 2080998)) (node (lf 86441664369572614550765582) (lf 122610110881943) (lf 3457353) (lf 86441664369572614550765582)) (node (lf 15906349229) (lf 122610245099679) (lf 17046929436) (lf 15906349229)) (node (lf 1630403) (lf 909419) (lf 1925172) (lf 1630403)))) (node (node (node (lf 1335431) (lf 127007486189767) (lf 1648378493627121710) (lf 16913031292)) (node (lf 5704491029) (lf 62128917192781) (lf 3162371) (lf 5704491029)) (node (lf 15100813471) (lf 16846135515) (lf 3457381) (lf 15100813471)) (node (lf 16174686353) (lf 8302034753247350751392) (lf 1335363) (lf 16174686353))) (node (node (lf 11208417415) (lf 12101532530700077023240) (lf 111225898279995991730552880) (lf 14227955796)) (node (lf 118208171532423) (lf 8855446076609906966728) (lf 3424537) (lf 118208171532423)) (node (lf 94569074278532) (lf 123709890978005) (lf 3383707) (lf 94569074278532)) (node (lf 68723570810925) (lf 8707908163813707907236) (lf 1925283) (lf 68723570810925))) (node (node (lf 86321394720901) (lf 1794253) (lf 2007269) (lf 131956428636256)) (node (lf 981886983952621714) (lf 121510330785989) (lf 3326251) (lf 981886983952621714)) (node (lf 1925293) (lf 9298167940976811278492) (lf 10469408796) (lf 1925293)) (node (lf 140200551866527) (lf 62129454227529) (lf 16107044904) (lf 140200551866527))) (node (node (lf 7674638247921714299016) (lf 15906611405) (lf 2072701) (lf 2081003)) (node (lf 7010483411371519295630) (lf 999917878962176150) (lf 3293515) (lf 7010483411371519295630)) (node (lf 11879702695) (lf 140202699579551) (lf 10603749406) (lf 11879702695)) (node (lf 55530505183301) (lf 2056427) (lf 13422362691) (lf 55530505183301)))) (node (node (node (lf 873787397950718084) (lf 127008023109831) (lf 140203907735759) (lf 14362935368)) (node (lf 46732801187861) (lf 62128917192721) (lf 3293443) (lf 46732801187861)) (node (lf 15100813457) (lf 14698569883) (lf 3408241) (lf 15100813457)) (node (lf 169328817643540) (lf 1013430876934635680) (lf 14227767331) (lf 169328817643540))) (node (node (lf 2751537159) (lf 119311039013063) (lf 1085498367919587504) (lf 17047388244)) (node (lf 153933104447496) (lf 14698586323) (lf 3440925) (lf 153933104447496)) (node (lf 2751782919) (lf 121510733455517) (lf 9664102416) (lf 2751782919)) (node (lf 139100906021021) (lf 131407277777123) (lf 16912769148) (lf 139100906021021))) (node (node (lf 1171471) (lf 1925327) (lf 16443547861) (lf 15772450916)) (node (lf 6936696433977169445004) (lf 9003002018649834406084) (lf 3506485) (lf 6936696433977169445004)) (node (lf 1053944579064430754) (lf 123710025195735) (lf 116558702215196) (lf 1053944579064430754)) (node (lf 1564833) (lf 132506789404901) (lf 1597492) (lf 1564833))) (node (node (lf 10134659219) (lf 14027448519) (lf 1711436585126035516) (lf 10134659219)) (node (lf 1318945) (lf 123709622509781) (lf 3490133) (lf 1318945)) (node (lf 16040452263) (lf 9371954918371161129118) (lf 14362591262) (lf 16040452263)) (node (lf 112713432342661) (lf 132507057823949) (lf 1753155) (lf 112713432342661)))) (node (node (node (lf 11074117765) (lf 7896134315035445444742) (lf 131407143362735) (lf 13422649416)) (node (lf 116558232961156) (lf 123709085556937) (lf 3449251) (lf 116558232961156)) (node (lf 1368227) (lf 53332555817045) (lf 3506545) (lf 1368227)) (node (lf 12685107355) (lf 1603340847951945796) (lf 15033172003) (lf 12685107355))) (node (node (lf 4899086345) (lf 7969930299079227113608) (lf 2056437) (lf 1753195)) (node (lf 87421711769747) (lf 14698569875) (lf 3522847) (lf 87421711769747)) (node (lf 10920940892388331929636) (lf 123709890928797) (lf 14362476560) (lf 10920940892388331929636)) (node (lf 139100905906333) (lf 127008828350631) (lf 548904) (lf 139100905906333))) (node (node (lf 96217938911367) (lf 6241787981) (lf 16376463576) (lf 1884267)) (node (lf 8117414157133615890572) (lf 9003002017000365523092) (lf 3547567) (lf 8117414157133615890572)) (node (lf 15906250925) (lf 140202833862871) (lf 15436316700) (lf 15906250925)) (node (lf 1597507) (lf 16175145189) (lf 15033172020) (lf 1597507))) (node (node (lf 10403111059) (lf 14966972615) (lf 1139548161054572732) (lf 10403111059)) (node (lf 2214830097) (lf 15101272279) (lf 3408225) (lf 2214830097)) (node (lf 1450033) (lf 12986944728738600452128) (lf 15771877406) (lf 1450033)) (node (lf 117111747289221) (lf 139104127590605) (lf 15301640259) (lf 117111747289221))))) (node (node (node (node (lf 1335429) (lf 1630279) (lf 9298240007368015970476) (lf 16107044931)) (node (lf 3556941843) (lf 53331750412361) (lf 140204511576254) (lf 3556941843)) (node (lf 10805829789) (lf 15101272265) (lf 3539297) (lf 10805829789)) (node (lf 16174686383) (lf 123709890961617) (lf 1335336) (lf 16174686383))) (node (node (lf 10134560903) (lf 12101424440460528091144) (lf 111225898279995991999184976) (lf 123159530176596)) (node (lf 253975) (lf 132506252353737) (lf 3457297) (lf 253975)) (node (lf 55528357437477) (lf 68725987057693) (lf 3441021) (lf 55528357437477)) (node (lf 9224227824150620029082) (lf 128108474179749) (lf 1884323) (lf 9224227824150620029082))) (node (node (lf 109960357789828) (lf 12175328519692063703106) (lf 1859795) (lf 125359358771296)) (node (lf 981871590655615122) (lf 186922681532436) (lf 3522857) (lf 981871590655615122)) (node (lf 1433773) (lf 121510330736797) (lf 10469269532) (lf 1433773)) (node (lf 12819226783) (lf 1071984270166769830) (lf 15033172008) (lf 12819226783))) (node (node (lf 82209907429036952849055752) (lf 14832738501) (lf 17114816699) (lf 16108052592)) (node (lf 88521357615255) (lf 119311441649815) (lf 3490121) (lf 88521357615255)) (node (lf 15906218125) (lf 140202699612319) (lf 10940039198) (lf 15906218125)) (node (lf 1728707) (lf 1941739) (lf 16107044916) (lf 1728707)))) (node (node (node (lf 1597575) (lf 127008023060679) (lf 140203907735783) (lf 2080835)) (node (lf 3556941829) (lf 62128917192777) (lf 3187075) (lf 3556941829)) (node (lf 10805813393) (lf 14832853147) (lf 3506533) (lf 10805813393)) (node (lf 12550824083) (lf 1013431976714764448) (lf 1597603) (lf 12550824083))) (node (node (lf 13355901063) (lf 12101532530700077006856) (lf 111225898279994892218925104) (lf 15772319828)) (node (lf 86871553228934) (lf 8265082710607389065360) (lf 3473689) (lf 86871553228934)) (node (lf 125355399856260) (lf 139103322218715) (lf 85771570872336) (lf 125355399856260)) (node (lf 68723570810909) (lf 9003056068993060733092) (lf 16107044899) (lf 68723570810909))) (node (node (lf 95118293082253) (lf 1925325) (lf 2007253) (lf 138553498501216)) (node (lf 1286173) (lf 121510599237829) (lf 3391797) (lf 1286173)) (node (lf 1532079) (lf 1826911) (lf 10469531676) (lf 1532079)) (node (lf 140200551768223) (lf 62129454227497) (lf 16912449576) (lf 140200551768223))) (node (node (lf 7674638256168252850316) (lf 15906480269) (lf 1711438235534458972) (lf 138554572243056)) (node (lf 8191210140627843104918) (lf 972895731106496662) (lf 3391829) (lf 8191210140627843104918)) (node (lf 16040468655) (lf 140202699514015) (lf 13087522846) (lf 16040468655)) (node (lf 55531042054213) (lf 1941613) (lf 13423370312) (lf 55531042054213)))) (node (node (node (lf 872488965) (lf 118211393151111) (lf 140203907735727) (lf 123158724870216)) (node (lf 117108525670547) (lf 123709085573321) (lf 3326211) (lf 117108525670547)) (node (lf 303139) (lf 16846119067) (lf 3441009) (lf 303139)) (node (lf 169328347742228) (lf 15504023779) (lf 14228414548) (lf 169328347742228))) (node (node (lf 2751537157) (lf 128107132035271) (lf 1085498367919390896) (lf 15034138720)) (node (lf 153933775552520) (lf 14295916691) (lf 3490077) (lf 153933775552520)) (node (lf 127005338427527) (lf 139103053766813) (lf 9664225296) (lf 127005338427527)) (node (lf 12684992669) (lf 128108608643271) (lf 2080803) (lf 12684992669))) (node (node (lf 87420906365063) (lf 1794243) (lf 2007273) (lf 131956697071716)) (node (lf 8117288054694580748428) (lf 8117540287063797563540) (lf 3522869) (lf 8117288054694580748428)) (node (lf 7315234853) (lf 140202833862875) (lf 14362574876) (lf 7315234853)) (node (lf 1548449) (lf 15638257893) (lf 13422362676) (lf 1548449))) (node (node (lf 10403094675) (lf 14966989007) (lf 14020102025498287898684) (lf 10403094675)) (node (lf 2214846493) (lf 119311441764553) (lf 3539285) (lf 2214846493)) (node (lf 16040583343) (lf 1843297) (lf 123155906297886) (lf 16040583343)) (node (lf 125908377215173) (lf 132507057823917) (lf 1753283) (lf 125908377215173)))) (node (node (node (lf 13221601413) (lf 8486430125394151096454) (lf 8855513644349823500462) (lf 131954818023496)) (node (lf 1237015) (lf 114912724066449) (lf 3482023) (lf 1237015)) (node (lf 1466531) (lf 68725987057755) (lf 3539313) (lf 1466531)) (node (lf 12819325107) (lf 1603340847951945764) (lf 15033720928) (lf 12819325107))) (node (node (lf 40134926016521) (lf 8560262138234951729288) (lf 2007267) (lf 1925334)) (node (lf 102815008792731) (lf 1744981) (lf 3408169) (lf 102815008792731)) (node (lf 10920940888539839889416) (lf 139103322218701) (lf 125353990062096) (lf 10920940888539839889416)) (node (lf 1564735) (lf 131407143297191) (lf 1597480) (lf 1564735))) (node (node (lf 113811198828687) (lf 7315496973) (lf 17114833147) (lf 1925350)) (node (lf 1302559) (lf 9003002018649834291348) (lf 3342663) (lf 1302559)) (node (lf 12684992677) (lf 123710025162911) (lf 10469859356) (lf 12684992677)) (node (lf 565315) (lf 15638241481) (lf 15301640244) (lf 565315))) (node (node (lf 12013723795) (lf 16040714439) (lf 1139548160517701820) (lf 12013723795)) (node (lf 6509830173) (lf 14564384969) (lf 3440993) (lf 6509830173)) (node (lf 62125695688745) (lf 12987084341976450695200) (lf 131951999451166) (lf 62125695688745)) (node (lf 125908377182341) (lf 139104127590573) (lf 15302418532) (lf 125908377182341))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12b6256852109fd 0x24c19080b306fe 0x7140e481548ceb 0x142629285088cef) (w 0x11fe240843d08fd 0xbaa240c0930329 0x14b426c467986d2 0x149429144a98952)) (q (w 0xeb421f83b289b3 0x1860bc8060875b 0x80a1d9c4450905 0xb5416c83f30046) (w 0xad4229846108f2 0xb7c22082d68a47 0x11e422282d885af 0x117c23c42df88a6))) (q (q (w 0xbc233dc4530a5b 0x65233ec35b0416 0x112c296467f8116 0x193c08685808a5b) (w 0x70c0e381548d03 0x71e22f847c8387 0x12d626885210969 0x1172341c44b08b9)) (q (w 0xfbc2154685889e 0x1a260e781548d0f 0x185c345c3db08b9 0x1484268468d8c92) (w 0xacc1b682ec8d1f 0x176c2b585d90bd6 0x1a4e0e584868d23 0x13f434ac52509dd)))) (q (q (q (w 0x140e28285028d2f 0xbb2278c52109e1 0x7cc16a469986be 0x1a7622f847a8d37) (w 0x1a7e1b6821105e1 0x11fa350c44b0bd1 0x128425b46a387e6 0x132c27d84ec896f)) (q (w 0x1332276c145048e 0x902266c1450932 0x133a352c23f04c2 0x141426a46a78a4a) (w 0xe0a355c4f50d53 0x13d2165c2cb0d2e 0xcdc12d46978a0a 0x132e26581448d5b))) (q (q (w 0x9f4185826704b5 0xc62357c393072a 0x52061c2bd0186 0x34a15ec5670ade) (w 0x53c0c840d3864e 0x149a2b3c11d0272 0x15be23981950d1e 0x1ac60458327035e)) (q (w 0x12fa359c5210a4d 0xdc235ac4cf0a4a 0x3cc076827d0626 0x1ade182845c86e3) (w 0x13fc271c52109c5 0x1aee1c0822d0d73 0x136a35ec45f0905 0x58c20344db8a42))))) (q (q (q (q (w 0x130235fc3a9075e 0x1382260c5170a42 0xeaa290c4ef0a4a 0x6f40aa46c187fa) (w 0xd2c35641b5836a 0x1ab609483a0837b 0xb0224bc499092d 0x112224cc49b09de)) (q (w 0x25416244ef88c2 0x100c0aa46c38646 0x11f4230846304b6 0x6d60de81b508fe) (w 0x6f609483d10741 0x4e2201c16d0271 0x1b16242846382e2 0x1b1e018811d087a))) (q (q (w 0xb8c231c4630911 0x4e2363c6c708ba 0x1b2e01886c9823a 0x117c36246cd82e2) (w 0x128426a81968d8b 0x155a367c2c509ea 0x4e40b681db020e 0x6540d481af023a)) (q (w 0xb1427a84a109aa 0xdcc2ed83210126 0x10f4232845d05c6 0xddc13e86cd090a) (w 0x1b361df83bb0062 0x118a368c28f0705 0xefc018811d0d9a 0x87413e84628d9b)))) (q (q (q (w 0x1894227845d060a 0x1b4e018811d03ca 0x117236ac2e30905 0x122424282e3087a) (w 0x47436386d28daf 0xbe422e46d38062 0x47436346d9889e 0xeec36946db8062)) (q (w 0x552366c6cd077e 0x4a42ed46d388ce 0x4fc09183ab0c72 0x8b427384a1098a) (w 0x101c02083d3051e 0x5b421c85c50c82 0x92413a86c9028e 0x18fc182821d0c2a))) (q (q (w 0x4c410381e50c4a 0x11b41de83bf0062 0x12aa36ec3bb08ba 0x141427346df89b2) (w 0x12ca262c4c509cf 0x1b6431a44b38946 0x18d236ec3bb0dba 0x1b7636686dd089e)) (q (w 0x1532370c1ef0581 0x13c429346e3811a 0x7ac23782c309e3 0x1b961d583af07de) (w 0x134424e852708e5 0x124c2488000893b 0x196c22686e48923 0xea2249c1230252)))))) (q (q (q (q (q (w 0x13d416244d1889a 0x1b3a250c4d50942 0x1122249c0930926 0x148411344f58ace) (w 0x12ac05c45218586 0x133c034849b01ea 0x4b400e81970032 0x14840f583af0246)) (q (w 0x9d415786230082 0x10e41fa8285046a 0x51c0b9816d086a 0x81c226845d0272) (w 0x17440498031023a 0x196c09486ce846b 0xef41df83bb046a 0x122c33885d10126))) (q (q (w 0xeec1bb85d10926 0x1b743668321077a 0x5c40b681da846b 0x10e4132840882db) (w 0xf4411542af886a 0x124e05f80ee8813 0x17aa24dc1a908e5 0x2da11ac6cd046a)) (q (w 0x10420445278076 0x159e04f80b28813 0x8b2263c4a3098d 0x104366c28f07a6) (w 0x1b7604981968d9f 0x892251c4a309ad 0x13240a246e7851e 0x11bc27882c4828b)))) (q (q (q (w 0x13c61e886568993 0x1462123c4eb048d 0x140628084eb8a36 0x89228cc6b90449) (w 0x1172374c1ef079a 0x1b56225845f0daa 0x17aa375c6230c42 0x6ec0b646ed8126)) (q (w 0x3d407f8565036a 0x2e20b6c66d023a 0x139424f84af0dda 0x174402083d10456) (w 0x196c22581ef02da 0x1b1c10381e50ce6 0xeec018811d0dd6 0x6d610a820f077e))) (q (q (w 0xefc1dd86db0ce5 0x118400284f4893f 0xebc1fe825b0402 0x113401881e50756) (w 0x149425544f58cda 0x149605c84cf899e 0x48c2f580930dba 0x5b42e8804109ea)) (q (w 0x1bac22e86d505c2 0x7940da844d093e 0xafc1de83bf0776 0x12fa0b6c215041e) (w 0x146c27241b58a12 0x1b8a24fc4af077b 0x2040c844e58126 0x10401e853289eb))))) (q (q (q (q (w 0x2e425683828d8f 0x1b6e1ff83aa8dab 0x5b2371c08d0a41 0x1a54255416d846a) (w 0x123c24680008dd7 0x123e28d84c2891b 0x5b432144c3895e 0x1b4e1f686d28ddb)) (q (w 0x1bbe16286eb0165 0x1b72378c6eb0589 0x8d437646f3822e 0x1bd622f84848ddb) (w 0x1912201c11d0805 0x5b4376811d0d8a 0x8720b6c3bf0062 0xbe432246c5860a))) (q (q (w 0x1bd4225845d0ddb 0x4e40b886f50c6a 0xefc1dd8031023a 0x23c05c46f782da) (w 0x5b411a86328df3 0xf4409f416d8dee 0x13c03746fb8252 0x12c435481948dfb)) (q (w 0x127e24f80b68d53 0x10420484c50df5 0x47423186728dff 0xefc018827d046a) (w 0x1b6436242358dee 0x8d422781e508ba 0x5b601883bb02da 0x15ba06cc0c101b1)))) (q (q (q (w 0x11ba11ac1af012a 0xacc176446387e2 0x6940d184488d8b 0x1c0618386368def) (w 0x10f413e845d043a 0x5c436b84850912 0xc40f2811d0272 0x4e60b683bf0776)) (q (w 0x17420b8c20f0c89 0x196c31a81ef0dfe 0x81c22e844d089e 0x19120b8c1710c46) (w 0x19442f5817105fa 0xeec0b681390262 0x5c613483aa8273 0x131c09e43bb875e))) (q (q (w 0xefe15982da827b 0x65a11ac3290469 0x135e29584dd09ae 0x1b5e21c82650869) (w 0x1bfe10a820d0611 0xf12381c3290589 0x142a382c3d7072e 0xd6c175450b8d66)) (q (w 0xae41aa82ea8d67 0x1c2615d82ee8e0f 0x1c2e020803b0a71 0x6c60d881b702a9) (w 0xe4a386c27f0841 0xd6c1c9470f86be 0xcc41c747118532 0x1aac164471386aa))))))) (q (q (q (q (q (q (w 0x143628d850c8593 0x1b120d3c0bf034d 0xfcc23d46c585ea 0x1c5e01583c48e2b) (w 0x238cc4430909 0xd741784497892e 0x19c40c185428e37 0x1c7e1ae82ec8e3b)) (q (w 0x18c2390c6d30909 0x552391c53b0306 0x1c0a392c1b90366 0xe5c1e04703812a) (w 0x48c02481688e4f 0x137425e404987de 0x121c20b86d2897b 0x1a2634484dd8912))) (q (q (w 0xec623c84430761 0x1b4c0aa81cd090d 0x18840f786588da7 0x18614180608e53) (w 0x11aa0c8c11f0321 0x794110446b87da 0x107e1f4841e8443 0xe6210fc1e5043d)) (q (w 0x79410e439983d2 0x8160f18204843b 0x80a100c1e30401 0xbec33e420383c6) (w 0x10861f484208cfb 0x101a202c3e70809 0x46c096440787ce 0x4be08d812e825b)))) (q (q (q (w 0x1c320d1c1a309e9 0x78410444f587d2 0xf961f2840c8413 0x1b02206c0ad0d3d) (w 0x114436d469f88a2 0xec622883b08d83 0x148a357c1e30d5d 0x1254000452384ae)) (q (w 0x125628d84a68003 0x2253c5050961 0x94400a400189f6 0x79e0f3801484a3) (w 0x520f1c1e30029 0x79400a41dd83ba 0x7a60f4801483cb 0x52125c24b0029))) (q (q (w 0x16fc00a425784ae 0x13ee2ff80148963 0x52282c5ef0029 0x183400a451b8be6) (w 0x17be30880148b7f 0x522f9c6090029 0x180c00a45f78bee 0x17ee2fd80148bff)) (q (w 0x522eac5d50029 0x4c12d40158aa2 0x15462c7825a8027 0x96a004c00904b5) (w 0x16b42a8400f801e 0xe66090839884b7 0x7720d1c11f0345 0x4840f441dd8b1a))))) (q (q (q (q (w 0x12c62c384b083d3 0x141227dc5a309f5 0x165c28d45058b26 0x15462da85be8a37) (w 0x17ca2c7c5b90bdd 0x166c2fb45ad8b62 0x17be2d385fe8b7f 0x17522f9c59f0bf5)) (q (w 0x152400a45d58b16 0x9361268522802b 0xe8a291c129032d 0x128c0c945f78252) (w 0x4a41f884710a56 0x17ee0b2847c88e3 0x7bc31145ff880a 0x17fc23c46038cb6))) (q (q (w 0x50c260842e8bff 0x18260c1803b052a 0xb0a306c509073d 0xa3c1174611811a) (w 0xc8c04682ca8db7 0x1c3637582c28597 0xc8c046872b8172 0x1cbe22f84868e5b)) (q (w 0x1cc60c4818502a9 0xc7618e835106fd 0x22604480a10165 0x1cba050c0a70ddd) (w 0x2da399c36d0396 0x9b423e4735814e 0x1ce610586788e6f 0x163a34dc3450d35)))) (q (q (q (w 0x1cee3368009001e 0x2da39ec1cb03b5 0x168201ac035014a 0x2da052c117073e) (w 0x41c298473f8082 0xfc41ce4531821e 0x1d060ef85fd0c16 0xb623a1c3210705)) (q (w 0x77c1604745810a 0x1d26083873c8e8f 0x10223a5c20f05d5 0x4fa3a6c1e103be) (w 0x1cf23a7c119022e 0x24405c47518216 0xdb42c04091806e 0x103c21c47538ce6))) (q (q (w 0x1d5e020813e8eab 0x11e23acc40f0911 0x13ea3adc45f07de 0x1d760048013001e) (w 0x3321e3c40f078d 0x27c178475f820e 0x16043a986928ec3 0x99c1a647538ce6)) (q (w 0x4c0f2434d85b6 0x13740c581da8ec7 0x16fa3b2c1cb020e 0x18fc0098009001e) (w 0x1da635c822e8ecf 0x1dae11780a7093d 0x1db625783bd045d 0x62c0c386770e41)))))) (q (q (q (q (q (w 0x1dbe0e584888e43 0x80a3b8c31b06f9 0x1dce16c82db04ce 0x1dd6175802f015d) (w 0xd404480910921 0x2260048202806b 0x24616c82db04ce 0x103c24184430785)) (q (w 0x110c1e0477787b2 0x1ddc207816d0906 0x73c26e477787b2 0x2dc25481988ef3) (w 0x1d3c0da83a08953 0x4c39d41b5822e 0xdb42b9473b8cda 0xbe416c474f8c6a))) (q (q (w 0xdb42b8477b8566 0xdb42b6477d8c46 0x129c058477f8c1e 0x13c61e984f08163) (w 0xdfa261c4c3016d 0x61c0aa47818642 0x120c33641878316 0xe023c1c3e907da)) (q (w 0x1da41bd4785895a 0x126619084988ed3 0x1d8e10582110ec5 0x199c009800f0b59) (w 0xa7c0fa82428f0f 0xa7e06080d483eb 0xbaa3c4c20f05e1 0x8fa3c5c20b06d6)))) (q (q (q (w 0x1b2211fc6a5040a 0x1e361e283c102ea 0xe620fac04503e9 0x6c11d439987d6) (w 0x81411d401b8482 0x1e460bb841e8f1f 0x1a723c9c72f0d7a 0x1dd417647378e6e)) (q (w 0x1e5615d81e68eeb 0x1e5e1fc83450cf5 0x10823ccc0a70ae9 0x1d1c2f8479b84f2) (w 0x1e7e10382ea8f3b 0x17b23d0c2690405 0x8960f081df044a 0xbaa1a9c3530701))) (q (q (w 0x4e41e147a386c6 0x87a3d2c3c10273 0x1ea61dc87a784fe 0xcb403a800903c9) (w 0xbc16a82db0672 0x9f4174821c8f57 0x1f406642e9805e 0x12240b781da8f5b)) (q (w 0x119c1f6867702aa 0x88613e82208f5f 0x17fa3d8c44f05b5 0x103c39043a5874a) (w 0x1ed63d484828f67 0x107a38bc0290e2d 0x87a3dbc27f0772 0xbbc3dcc2ed04fa))))) (q (q (q (q (w 0x14041c147bb8576 0x5b41e14501885a 0xe5c1d5416d8782 0xf5c1cb84d08f7b) (w 0xbba3e0c3ef0f7f 0x7bc30847c38566 0x6ec1a481c68c23 0xf5c1cb816c8f8b)) (q (w 0x1f2615982d48f8f 0xb0a3e5c33b08fd 0xa9c1c947cd83de 0x11223e8c2fb0f9f) (w 0x10439647d3872e 0xbe42f685f90be2 0xbb407b82ff05fa 0x31403e854f0ada))) (q (q (w 0xc5418b81df0186 0x1802061c30f0626 0xef43a685fd072e 0x112404982c709e6) (w 0xbe422c85ed0be2 0x17e2062c1df05fe 0x12cc05980ff071e 0x22c0ef82c709ee)) (q (w 0xb5401182d888b3 0x17c43eac44f0e9b 0x39c060854f08b2 0x314176809f015e) (w 0x68c2de80c303ba 0xc3c1898315062e 0x3fc39640c38ba6 0xc5638680b2861f)))) (q (q (q (w 0x116604680ff0646 0x174a386c3210e8d 0x2ca396c1a90902 0xc8c16147478116) (w 0x30c2fa408d811a 0x1aae35581948187 0x1f5e244817901e5 0x1f6615382fb0715)) (q (w 0x1f6e04c81f905ad 0x1f76009800903b9 0x58c09647df8532 0x1f8e0dd847e8fc3) (w 0x1f7a3f2c1bb08f9 0xdbc24447df8542 0x6c3c747e7882a 0x117c0dc847a8037))) (q (q (w 0x7723c7c3ff08a2 0x223f4c0770132 0x674369873706de 0x32c063814b029e) (w 0x117c22586050b1a 0xdbe0ef86ac818f 0x17b4112828f0c0d 0xdbc2fe83df07ba)) (q (w 0xb0427983bd0a1a 0x1442160c3cb03be 0x117c307413d827a 0x6ec225847d0d5b) (w 0xbfc36785ec8fd7 0x17f41f9845d0c0e 0xef436e81290bea 0x13dc279847b0946)))))))) (q (q (q (q (q (q (q (w 0x24c16082c70d5a 0xd0c1a485f90be2 0x174c2de87eb0636 0x112c0ef81e10376) (w 0x1fae14d83928583 0x65c3f6c4a30a21 0xb04063860e8fdf 0xbba063c0c303ba)) (q (w 0xbb2160c2ed04fa 0x31416047f185f2 0x4c2e985bd0bea 0x181423e847b04da) (w 0x20403e80830896 0x65425a80d08103 0x9b617e8698818b 0x20225ac3450ef5))) (q (q (w 0xb240ca40818d5a 0x50a164c1df012a 0x112c25a4699897e 0x23634a808c896b) (w 0x4a356c3230591 0x17c43f884b506d6 0x17d413685f90d5a 0x6ec2a780c90ba6)) (q (w 0x1f404081a9033a 0x181406380770106 0x22c06240818186 0x99c16d40c5835e) (w 0xd3416c40c785b2 0x2ec06285d2833b 0x17e407f860b064e 0xacc2fa40c58a9e)))) (q (q (q (w 0xdba136c44f05b6 0x10242e984e10a12 0x77c0f085bd07a2 0x85433c434d8bfa) (w 0x1026300860f0bea 0x7fc0fc834d0bd9 0x3140ee87e904da 0xbe42fa41f98102)) (q (w 0x1fc20fcc1f904db 0x20c204434d86d2 0x20c13680c70026 0x113c06287e903f2) (w 0x31604080c30c0a 0xda417982150c01 0x1e2c05741f98c1e 0x183a136c07d05fe))) (q (q (w 0x106430044098cf2 0x2bc075860f0912 0xb960fc807d05ca 0x1f43ba80eb0911) (w 0x1024174827f0c1e 0x7e60fc826d05ca 0x9b605780eb090d 0x121c0d081cb0199)) (q (w 0x183c15d844506d2 0x7e62fa80c303f2 0x181c172c48b0da1 0x17b43bb80ff05d3) (w 0xbcc2a782ff043e 0x102604180bd05da 0x12d60d281a1090d 0xf7c3a046ad8196))))) (q (q (q (q (w 0x14dc17f81f50796 0x7d614782950bda 0x17b430082ff0f11 0x1b460f085fd0dd2) (w 0x16f2374c44d08b9 0x1ba417f85ed0d9e 0x1ba627983bd03c2 0x1ba41e583df0449)) (q (w 0x14341de81f50da2 0x1b46305870d09e6 0x1a26302858d0d11 0x181c374c7770c01) (w 0x242f885f90da2 0xc84302840903ba 0x17e4386869509fa 0x76a204c5f10c16))) (q (q (w 0x40c29b81b70e62 0x181c24581f50706 0x182c302858d0dd2 0x121c24d87ae83eb) (w 0x1b46305858d0916 0x7d436886890c0d 0x2fc35640cb8196 0x3ac0ee80090196)) (q (w 0x183c204807d01ce 0x14342fa83210c0a 0x14a434a84fd09e6 0x182c2fc870d0d2e) (w 0x1ddc17440cb8be2 0xbfc2f6821f01f6 0x1eb404182ed05e6 0x15b430784b5019a)))) (q (q (q (w 0x13f42fa83210196 0x182c2fc870d0d2a 0x1cb40ed40838be2 0x14dc03280b68197) (w 0x3840df80cb021e 0x61c05d80a701c6 0xdfc1be848b0c0e 0x18142c680c901f6)) (q (w 0x128c25e84b30642 0x1c3434a84fd09ee 0x103c30040658ada 0x3ec1bf848b0c0e) (w 0x1940d281a1090a 0x13f4190856d06ea 0x182c2fc870d0d2a 0x37c3bf4065869e))) (q (q (w 0x17d42f8808300ca 0x20406280c303f2 0x20630287de80cb 0x1172041c3d908b9) (w 0x1f413640c387ae 0x11042fa871f06ba 0x194307845d087a 0x32617e85f4818b)) (q (w 0x153c227833d0ef5 0x214049808b0be2 0x3861eb86008197 0x38e1b781290fdd) (w 0x32c07085fd0b7a 0x32406283cb0bea 0x332032c0650ba6 0xbc17640c58572)))))) (q (q (q (q (q (w 0xdb406640cb85d6 0xbe406586f70626 0x386005844f0566 0x17f42e9809301c5) (w 0x77c0f086e681cf 0xacc17c80ca81d7 0x4dc1408420830f 0x11720eec3c50782)) (q (w 0x17b422681f585fe 0x16f41e783d30bfa 0xae400741f98c0e 0x1a9417782f104ee) (w 0xa401682ff0482 0x90617e845c8053 0xbe42f880e70b79 0x9b61cb843f08ba))) (q (q (w 0x182c34f8201075d 0x113409f870d0246 0x39c02084c70d2a 0x8942f884e909c2) (w 0xbba112c5ed05f2 0x1104174c3c5005a 0xdd610d845d087e 0x181c0fc828f0449)) (q (w 0x86c00183c1081e 0x4c41ba82ff0bda 0xf442fe42258b7a 0x16f4112839704da) (w 0x8961ba82ff0bda 0xf141e381f904d9 0x17c20fcc21b044a 0x1212073c2f901ce)))) (q (q (q (w 0x2b418980cd0342 0x111c1da82ef0196 0x86c307800b0886 0xc6c350875a819b) (w 0x1b841b78741073a 0x138434a85090932 0x33407085f101d6 0x16f42fe85ed01ce)) (q (w 0xf641eb83db0c0e 0x183c0ef81f90796 0x32c25a80c4819b 0xbf438d835d015a) (w 0x183c10d80cd0bf2 0x196032800b0c02 0x4b2062c113071d 0x1c5c11f40cd8802))) (q (q (w 0x117421f844f089a 0x38600183db0426 0xb1a032c0650be9 0x174c073c1df0126) (w 0x1e4424340eb8d2a 0x114c34d41a18906 0x76a0fcc2b305ee 0x111406542138862)) (q (w 0xc6c19e879c844b 0x2060078080847f 0x1f72136c2b705b1 0x181404042b7801e) (w 0x181415b40818532 0xb1e2288714856f 0xc4e1aa835b056d 0xc621b7c4530f89))))) (q (q (q (q (w 0xb221bac35708ca 0x182c164c54f035e 0xe7618d833f0682 0x99416a844508f1) (w 0x183a1dac45304c2 0xf1e1c585f506ba 0xf1c19c839d0be1 0xf1e1ec8600873b)) (q (w 0xe521cec39d0ba5 0x153a11fc113047e 0x38c34b823f0116 0x17f42e981bd0a1e) (w 0x18041ed83d70bda 0x38e2de83cb03be 0xdd418d83310591 0x183c3d28419056e))) (q (q (w 0x174c2f8860b0c02 0x10fc220844f0896 0xe7403280e308ba 0x8fe0de85d281c7) (w 0xcc42f886e30a9d 0x77c0f0831b065a 0x3ae07584e08593 0x77c0718285044e)) (q (w 0x183a113c04103c2 0x89c2f882b506ea 0xa1402082c900ca 0xae4065406581c6) (w 0x19603285ec844f 0x18042fa82b90e95 0x1c143a0406580ca 0x14240a081310c02)))) (q (q (q (w 0x8a427484e1098e 0x14dc1e98183007e 0xa6c13a86070bda 0x78415b8081052e) (w 0x194236828503be 0x1b842fe406581c6 0x50409886010e0a 0x13a427084c70d2a)) (q (w 0x14dc0c1803f0452 0xa6c13a86070bda 0x17c415b8081052e 0x78418d833b065e) (w 0x11741e5828503be 0x110c2ff42c98896 0x4c430087050792 0x8a427484c70282))) (q (q (w 0x17b429b8183007e 0xa6c13c82750c0e 0x78415b8081052e 0x206225828503be) (w 0x1184098c1d708f9 0xf2c164838f0102 0x182c22580e308ba 0xc4c2fa406580ca)) (q (w 0x17f2032c5bd00ca 0x98c0ef83b1047e 0x1efc3a0826504c2 0x14240a181230c02) (w 0x8a427484e1098e 0x16f41e9803f0306 0x98414281df03c2 0x181c14e85ed04ca))))))) (q (q (q (q (q (q (w 0x19415185370542 0x180201fc0c901c6 0x139c367406587b6 0xf5c2fe81bd0a1e) (w 0x77c0f085d30c02 0xfc2fc80650bda 0x3ac36740658b7a 0x17e417f85ed03c2)) (q (w 0x11742f885bd007e 0x19603285f50db2 0x17e419080930991 0xfc424585d3007e) (w 0x112c305844d0bfa 0x113c2f8803f0bf2 0xa41e2406580ca 0xa61ed820f0f1a))) (q (q (w 0xa43004081872e 0xf84302845d087e 0x17d417f80650c0e 0x38e02880728193) (w 0x24c07386eb0169 0x29c3bf86e881cf 0x17c430785d301ce 0x17e403286070db2)) (q (w 0x17b402085f5007e 0x19430383c70192 0x7dc3e4403f8b7a 0x32615c82ec80cb) (w 0x39e1d787e10751 0xb52075c2a70485 0x120a0a0c33b08a6 0x58409641bd86ba)))) (q (q (q (w 0x24009851a82c3 0x1e520efc62f001e 0x78617882ed0436 0x4b20fbc3030d09) (w 0x13440af8229804a 0x1a8c23c84430756 0xa74007423f87e6 0x66c0aa4243852e)) (q (w 0x66e23e847902ca 0xade33380090f0d 0x1d1a164c0790321 0x1154032431381ee) (w 0xdd615c87a280cb 0x107a0abc15708ed 0x64a1cec1790506 0x136435381ad02ae))) (q (q (w 0xec6262822e82af 0xfc4052850b08dd 0x7bc1d043c78b42 0xec05c4401822e) (w 0x10c620786f48813 0x29223bc2690401 0xaba052c5a107e2 0x3f405c42af881e)) (q (w 0x12f613f821c896b 0x4643ab44c98786 0x139e2478119822e 0x1172284c40f0f49) (w 0x59c202450b860e 0x1bcc2c4450f84de 0x153e20b87248a6f 0xe522b6c2770729))))) (q (q (q (q (w 0x1422180c2a70602 0xf44200450987b2 0x139e27384d28803 0x16941cb85090b6d) (w 0xbfc2c884010b42 0x134c28685850b32 0x16de2c481170dba 0x10042c880290b49)) (q (w 0x117421f844d0b42 0x1b74269850d0b6e 0x16142cc81170b52 0xf2c08c45b78b12) (w 0x16442008511098e 0xf742d0858507c2 0x2143d844018b6e 0x139c0da819703d6))) (q (q (w 0xf842d085910082 0xbe436c83cb07ba 0x161420085950566 0x6d62cc8589022e) (w 0xa3c02083b10231 0x16441ef83c68763 0x16cc2ce848b0762 0x7ac18d8349067a)) (q (w 0x22c16d82d90a8e 0x6d42d78589010a 0x166417c844f0566 0x45c36c81970796) (w 0x169208bc5890b32 0x166436c83b187b6 0x134c24781190b22 0x2042d24117822e)))) (q (q (q (w 0xf3c1e985a10b22 0x16bc2cc85a9022e 0x46208bc585036a 0x166417f859107a6) (w 0x134c24781b50b5e 0xf3c05243c78b0a 0x113422585a10b66 0x134c28681b50b5e)) (q (w 0xf1c22e40a58b0a 0xec42c840a5814a 0x1614269848f0232 0x1652052c0a50796) (w 0x29605281170a6e 0x80208bc2ab0e1d 0x11ac2244119804a 0x6d637b81a30182))) (q (q (w 0x1dea155c44b0d39 0xacc3f843b1889e 0x19617b8064878f 0xd32200c18d0ea1) (w 0x98c1da434d8566 0x936199824c876b 0x1cda235c00b0f75 0x113411f44e788be)) (q (w 0xb2e07f82ca847f 0x1c2211fc3dd047d 0x143c06e453780ea 0x4ac0cb454788fe) (w 0x1616134847e8257 0xe822c4c2670231 0x80a1d0c1970fda 0x16460638025074e)))))) (q (q (q (q (q (w 0xe3a2cac6550eb9 0xd041c8456d8ada 0xbd40a045998542 0x9c01582f08b3b) (w 0x169610787068b43 0x16a6151829b0011 0x9761c0825d06fd 0x125a246c0a50919)) (q (w 0x2942484497814a 0x605280008923 0x1332265c0a50995 0x2940a244cd814a) (w 0x13b605284ec828b 0xdca01ac0a50069 0xa1c27640a58616 0x600084ca8b5f))) (q (q (w 0x132e31c81290b89 0x17ca216c28f0859 0x192c0098009001e 0x161613385848b67) (w 0x15522a7c54f0de9 0x3722dbc0930116 0xf0a0b2c16702ca 0x4a40a1416787aa)) (q (w 0xf0c01883c08b7b 0xdca2f8c3eb07d2 0x95433687830396 0x112c23d437384b2) (w 0x666053819888f7 0xf9e1f383ed08f5 0x8a626882290755 0xe7a23dc0930169)))) (q (q (q (w 0x1214336413d827a 0x17d61f683e903a6 0x4a40a186b50325 0x8c03b81e48bf3) (w 0xbf4183821c80ef 0x1676159859c8bfb 0x6f61f483ed0379 0x95412782390559)) (q (w 0xab602081428473 0x372300c4cd0a25 0x1b22302c0f50636 0x5441f483c30be2) (w 0x197a2f8c65f07d6 0x181e2f8866707b2 0x8e40388233008d 0x1ec403182ef00a6))) (q (q (w 0x2c03f819d01aa 0x68c0c882c9000a 0x19d431782b30892 0x534325837301f6) (w 0x954127815302a2 0x115c2fa83eb04b2 0x108c3c1834f08b6 0x29c2f281d50c0e)) (q (w 0xf9c33481cb0afa 0x17c4336848503a2 0x18fa023c3e907da 0x19b40238053837a) (w 0x5360948192808f 0x19a424580530c95 0x19b424281d107ce 0x181c02383e907da))))) (q (q (q (q (w 0x14e0d48194808f 0xcf41af82f50719 0x54e020822e82a3 0x68e0a281350921) (w 0x13720dec03b0285 0x1c9a117c765036e 0x51211cc3d5081e 0x64a0a2c18102fe)) (q (w 0x740b0424f8356 0xe5c2078166803b 0x59e1ea83a882c3 0x59a12ac3ff0259) (w 0x11c33b4167872e 0x556023815484b3 0x70a164c0470d5d 0x11c35f41c3808e))) (q (q (w 0x6c602381b086e7 0x1b4a1c6c0470e49 0x11c00443e7808e 0xfa602387308013) (w 0x4a007c047001d 0x11c3904013808e 0x246023809087d7 0x1eaa044c0470111)) (q (w 0x11c3d943ed808e 0x1376023876288af 0xa20cdc0470335 0x11c0404029808e) (w 0x90e02382428103 0xaba2bec0470b51 0x11c2a742af808e 0xf940bf842e808f)))) (q (q (q (w 0x242ea417f884e 0x16a600985508a9f 0x24009800f0bdd 0x42c083852e8bcb) (w 0x17c61fb82588a5f 0x4c2a7c00f0a9d 0x2400984b08beb 0x2400785a88c0f)) (q (w 0x73e0e787d68b53 0x552305c3f10745 0x57c23f462f817e 0x181e007860688ff) (w 0xf1231fc3ef073d 0x101415544c98992 0x8c23b440589ce 0x1bba011c3af0756))) (q (q (w 0xd0400944778642 0x1db405b464b8662 0x197e10083728cab 0x1af2333c77907cd) (w 0x192c2a746698832 0xcfc2fa454f8662 0x1a3c28b466d865e 0x19de26780b28a2f)) (q (w 0x109c342c1eb0f81 0x40c14a83828d13 0x7360e684928d1f 0x1f3a249c2a10729) (w 0x8741e4469b860e 0x9f413a83908793 0x1a7e3c782588723 0x6ec0e346a3890e))))))))) (q (q (q (q (q (q (q (q (w 0xfae21983ea8d4b 0x117c24282810e5d 0x12f625e878c8867 0x1022293c1030a4d) (w 0xf6c28544098206 0x1abe08985468d5b 0x962285c3df0a15 0x133c05a46b587f6)) (q (w 0x57e0af812c8d7f 0x10c621886b50d39 0x11441d48255075d 0x1ad620d86f484ab) (w 0x1ad2368c4fd06f5 0xe361c681b904b2 0x1cea35ac021025d 0x4b2369c40f0822))) (q (q (w 0x56c1d546e18006 0x161408c415b8452 0xb1c22184d10756 0x4661ee83f30896) (w 0x12f2163c3d50f79 0x9942ff46e38006 0x80412a45ff88f2 0x1b02373c00304ab)) (q (w 0x1b6a23fc3ff08fe 0x4940c944c5898a 0x1740bc83c8824b 0x112c273405d80be) (w 0xf2617d85a480bf 0x542061c44d0185 0x113428541098212 0x1016225840482a3)))) (q (q (q (w 0x8ba02ec17300b9 0x112c35641738396 0x142e1e98660845f 0x1e921f2c60107c9) (w 0x16961cb83d70832 0x2ca300c6a70a45 0x1ba61c086c1895a 0x71a375c3490fc5)) (q (w 0x17ec33d46f3871a 0x77a2fdc45308be 0x109a33dc32f067e 0xd0c2aa45178a2e) (w 0x98410143438676 0x5ec31780f08e13 0x1ada0bdc27904ee 0x4c0f1462f87b6))) (q (q (w 0x7fc0fd825b001e 0x4c0f382dc8e1b 0x96c00780090112 0x187c1e786188e2b) (w 0xf4c0a944f189e2 0x50610181408e2f 0x10c2163c451058d 0xa4430d4431871a)) (q (w 0x96402342918a82 0xfec15540478372 0x1e821fdc04704b2 0x1e8416a4721800a) (w 0x11e622984790faa 0x148a35bc3e10d6d 0x19de04580ff0cee 0x1c9622983490fc9))))) (q (q (q (q (w 0x169a116c49f0459 0x26a24fc1210a12 0xa8438a80090026 0xc041ca856d049a) (w 0xcec22981bb03ae 0xc0622282d4849b 0x50238ac1cb0fcd 0x50619d84530e9a)) (q (w 0x36a396c0750135 0x11140a047318ebe 0x9343e5847d07f2 0xe52126c33b08a6) (w 0x11f42ff81d783ae 0xed40eb858487f3 0xfe4222814105aa 0x50619d8453049a))) (q (q (w 0x1a620ebc50b0c35 0x19a2126c1830076 0x3fc2ae43b586c2 0x114c180847c87f3) (w 0x99413083a88603 0x6f60c181bc8a17 0xe8224cc1ef0931 0xe8609483d103de)) (q (w 0x17fe15982f505d5 0xbaa334c4110e4d 0x24c05946998882 0x4ce09981a28e4f) (w 0x12a0d1c3d30859 0xf3c214404b84be 0x1b2c1e0425f87e2 0x1aac38144298786)))) (q (q (q (w 0x112c0984095812a 0xcbc1c78461065e 0x10b604f80b48263 0x1aae08f81210891) (w 0x50a365c20b05d5 0x4a402086fb02d6 0x11241db83988287 0xbec365416b85d6)) (q (w 0x1c2c2e043b786b6 0x3c10f46cb8d8e 0x78c2ce470384ea 0x77c007801304b6) (w 0x1faa2bec2a30afa 0xd54098459d86b6 0x1c2e00180ae8263 0xf0239bc35d0e5d))) (q (q (w 0x5823a0c39707ae 0x4920b0c2390062 0x79c1754125835a 0x128c274474783ca) (w 0x1d461eb83ae8e97 0x1d5e1b483630be9 0x39e1ee844d01cd 0x1aaa163c3f3058d)) (q (w 0x1322355c2b308a6 0x1326090811d001a 0x1af2355c45f0d55 0xd3c175475b86ba) (w 0x1e7a3aec20706f6 0x87c179475f869e 0x121c2448445082a 0x48408d83ba8ec7)))))) (q (q (q (q (q (w 0x1d961d584070777 0x1d923b6c49909f5 0x1d96090811b0292 0x1b423bac1af08e1) (w 0x17ba24cc3210932 0x1de63b286d187ae 0x3400380110846 0x1c142f7477b889a)) (q (w 0x1c00886cf040e 0x138c2c3811d001a 0x138e147837b09fe 0x1dec22681c70b71) (w 0x1d2c36d44ff8636 0xb5404281eb032a 0xbe415983b10082 0x16d4190851b0962))) (q (q (w 0x3400880070b7e 0x1dee18d858b089a 0x26c19183b10a35 0x6a43bd81bb002a) (w 0x1c2df831b09fe 0x138e271800d0022 0xeec1d786d90401 0x48408d80070796)) (q (w 0x71a1ddc44d0446 0x12ac18d86a700a6 0x29c07d80b30dde 0x1ccc2cb82bd0126) (w 0x122c2dc85b50d56 0x16fc22683bb09c6 0x162c0068011000e 0x29c22c801480a7)))) (q (q (q (w 0x165c15e81bb03de 0x16d43558733080a 0x524211848b0b72 0x4402984fb0b7e) (w 0x12720e3c00d000e 0x6ec24085b50642 0xa3c24c44598352 0x16d420285b88933)) (q (w 0xb2c2a484590932 0x524211859703de 0x4402984fb051e 0x71c2c5800d000e) (w 0xb2e0dd85848293 0x12c4291874b02a5 0xb541d881eb010a 0x34003801109f6))) (q (q (w 0x101622782b305f2 0xd24101809b0f61 0x136423185b5068a 0x101418d837b09fa) (w 0x88c0a482f90566 0xf342c585bf051e 0x1c008805309f6 0x96a029c1c7001a)) (q (w 0xbac2328347042a 0x47c159816b080a 0x3422785d508ba 0x15242cd8011000e) (w 0xf8c2ea8471035e 0x108c2dc845d0962 0x122c1a7828f0446 0x16d427d844f079a))))) (q (q (q (q (w 0x34008800700a6 0x47c17c859a823f 0x2bc3d4876e823f 0x441e382f905d6) (w 0x442df82b3001a 0xd3c111800d000e 0x47c22a876500a6 0x166a029c5b90846)) (q (w 0x14e02985b90d56 0x175408fc0930741 0x34003801109f6 0x52602985970b0e) (w 0x520b5c0410b0d 0x1b6c16584e1011a 0x165c11181eb0402 0x5241dd816b00a6))) (q (q (w 0x3400880070b7e 0x5436883ae802b 0x52422681210236 0x1de40068011000e) (w 0x442118149089a 0x1d9200ac00d000e 0x16fa029c3df089a 0x23609085a70052)) (q (w 0x3400380150b26 0x1a9c09540158022 0x440fa85be8237 0xf7c225800d000e) (w 0x1c008808c8243 0x484029408d801a 0x23c043800080a7 0x148c09281350356)))) (q (q (q (w 0x128c0a186fb0326 0x4a42d5858d098e 0xcf416b40018082 0x6bc04281218a92) (w 0x52609481930a46 0x486042808b0241 0x27c2df835d0d89 0x542cf85b9016a)) (q (w 0x1c08f851b0082 0x129c090800d0022 0x17dc0f5814909aa 0x16d41f880010a22) (w 0x542cf845b0282 0x12c408f851b079a 0x13ec04685050baa 0x7dc0068011000e))) (q (q (w 0x47c28d80150b3e 0x23428285d50962 0x34008800709f6 0x236086870e8003) (w 0x4400680070bdd 0x132410a85fc8243 0x4841eb87050186 0x34211800100a6)) (q (w 0x600a859f023a 0xe3a00ac263071d 0x4761aa8053865a 0xbaa090c3910439) (w 0xdb4057414985fa 0xf040ba842082d7 0xbe43d84175878a 0x71e020847a8327))))))) (q (q (q (q (q (q (w 0xbfc17c85050a36 0x7941798747013e 0x3ec39341f583ce 0x1e3422d82ee8597) (w 0x12141b6841f015e 0x6440a781c5090e 0x7940f484230892 0x163c000825103ce)) (q (w 0x1d1c0b582ee838b 0x5ae0f381e505f2 0xaf407d80a70ce9 0x1db215ec34f06da) (w 0x116c255850506e6 0xaf417581f505fe 0x7a421185d50962 0x146c0f381e503c6))) (q (q (w 0x122c000824b02d6 0x163c0e2845f0aa2 0x121c0e580ae838b 0x154424582bd05e6) (w 0x71421e844b0baa 0x5ac28d81e703ca 0x5220b5c0010b1e 0x5ac2d941c586ba)) (q (w 0x9440f381e5038a 0x163c000824b04ae 0x95c12582510ece 0xcf416a416b8002) (w 0xc1416a41e3889e 0x7a61ad80ca83cf 0x149a0fac3550195 0x240b5424b814e)))) (q (q (q (w 0x90c0098257856e 0xe541ab8243853a 0xade183838f0ada 0x25215ec4d908e5) (w 0xe9422e4095835e 0xb5c16f844504d2 0xe0a16fc45305b2 0xb6a145c28b064a)) (q (w 0xacc32243258b22 0xc0c22781f7064a 0xf5c33243738446 0x7dc1b98021025e) (w 0x941d3812e86e7 0x188c35686648723 0x19921b9c44f06e6 0x1b321d0c44f0c5e))) (q (q (w 0x131409f43a58eba 0x23c16d813303d6 0x65c0d58085010e 0x10435382bd02ae) (w 0x13f41d2413f87a6 0x104147813f09c2 0xf7435a413f8566 0xaf6227845d064a)) (q (w 0x159404580ff0da9 0x19ac09f86730692 0xa3c020831b0c1e 0x1cb41eb846a827f) (w 0xd24010812f0136 0x122c22e8673064a 0xacc15e8671027e 0x48c1d086230c8a))))) (q (q (q (q (w 0xdcc32885d1089e 0xb541c8845c827f 0x4fc322844f0566 0xaf61ee845c827f) (w 0xc961ee83f50751 0x64a09fc6ed027d 0x4fc2f541938566 0x9f4386413f8c6a)) (q (w 0xacc0f082ef0616 0xf0414082ea83c3 0x9fc14082f084fb 0x10426186fa8503) (w 0xd1c19a800886e7 0xe8610a86b28723 0x3521d2c3390925 0x4ca03ec07500fa))) (q (q (w 0xd5406443a78356 0xeee14c838a8193 0xf1622683970ea1 0x1a0a202c3650e19) (w 0x1d0222cc2ff07c2 0x2209cc3970272 0x17d2105c4dd0416 0x12b439f445b84c6)) (q (w 0xa6c2fa447b8702 0xd1416a44938546 0x10cc1b1870d0bea 0xbe42f486a10e5e) (w 0x17a42c5869f0566 0x19e410a83e28933 0x17c19985f50e72 0xfec12c81d10bf6)))) (q (q (q (w 0xbe42f486d90b16 0x11e224ec4990566 0xd8c2fa81f9068a 0x126424e872f0866) (w 0x17a422f82f90566 0x1a7c21944798bb6 0x126607483928867 0x139420c83370be9)) (q (w 0x1af418d80a10bc2 0x1ccc2b585d901f6 0x1d5c22f81c90336 0x6e423c85db00be) (w 0x1a842f4858b04b2 0x75413c839288f3 0x177417e866d093b 0x17c3ab86bd08f2))) (q (q (w 0x9640e481b90336 0x176c22f86a10b16 0xe342f041b98bd2 0x1cbc3ab805f0b16) (w 0x17ac2f485db0372 0x27c103822c8373 0xacc17c83c705d6 0x141c3b882d488f3)) (q (w 0x1cfc32a84b303d6 0xc04d44b18082 0x1316002870a8987 0x17d2264c72d0ee5) (w 0x124a14cc2990542 0x13761c7839506aa 0x1674271c3410be9 0x137608884dd0662)))))) (q (q (q (q (q (w 0x1c442cc854f071d 0xe541aa829889ff 0x1cb42354505871e 0xec43a680830136) (w 0xca42ec844f0566 0x11ae2a681b90636 0x2342b580f70e69 0x14d2046c0c90532)) (q (w 0x3dc07e856b022e 0x23404f80b701ea 0x14141aa84e2811b 0x2de089871109fe) (w 0x176207bc35d0bd5 0x20c2ef844f0c22 0x12ac34a85e10186 0x10405b854d011a))) (q (q (w 0x88c05b846b0b76 0x1cb438f85ea811b 0x113c15983b10e9a 0x6e42a683290bb2) (w 0x3dc06240b78636 0x17aa05bc31b016e 0x9e413a82eb0766 0xe4c06283410562)) (q (w 0x88c08984dd01ee 0xe4c08a853481ef 0x116a07ec2850526 0x7541c9838f04ea) (w 0x120c1d984650292 0x142208bc35d0912 0x148214cc083087e 0x3dc05b80fd09ca)))) (q (q (q (w 0x176c1ae8149040e 0xa642f384410082 0x177c22785d903de 0x71205bc5bb0186) (w 0xbf422282250f52 0x7541c940f786ba 0x68424e848681fb 0x11340a8845d01ee)) (q (w 0xac20a4c35d05fa 0xe4c1ba849304c6 0x75420c83b9071e 0x3dc046848707c6) (w 0xbf408b835d08ba 0x32c3d3408d8bae 0x23422080b70d32 0xbf408b835d0bae))) (q (q (w 0x10fc01485e0811b 0x178207bc08d016f 0x23604680f70d5a 0x113406182bd0291) (w 0x23617e8117011a 0x40c29382950f09 0x45e38c816c81ef 0x5ca0a4c44f0d6d)) (q (w 0x1b5c3ab42b186da 0x103c3bb845707b2 0x178404685dd0b16 0x3da22dc5db0773) (w 0x15ac29a80f7814e 0x119c1a7836d07d2 0x122c2c584850912 0x2342ee845b0bce))))) (q (q (q (q (w 0x11ae2dd81b90bb6 0xbb4065807d015d 0xf4c190850080fb 0xbfc17c85d70bb2) (w 0xbaa065c1b90916 0x10f4222845d0f6e 0x113c3174483890e 0xdb407b856a8927)) (q (w 0xa540658483069e 0x6e42f3848b0206 0xf6c36c40cb8816 0x1cfc3c085d70bb2) (w 0x147c28e84b30a06 0x2042ef40f78372 0x3dc0d1825f0bae 0x15ac20f80fb014e))) (q (q (w 0x121c1a7836d06d2 0x32c29a83e908ce 0x16ec235840b02de 0x116c2f3848b0b16) (w 0x6e42ed808d0bba 0x12b4125408182fa 0x2060e980808197 0x32e07d80cb0e85)) (q (w 0x19c0de8049085d 0x60c24a848f09d6 0x18bc2eb40498076 0x124257873f0bc2) (w 0x176422786d90796 0x179c24582950196 0x3ec04081b908b6 0x29c2ed808d0bba)))) (q (q (q (w 0x1262c58259036e 0x1cfc2eb83db0bc1 0x1172033c0a701f6 0x175c17f8067016e) (w 0x2342ee80fb0e7e 0x19e2033c5db014e 0x83c0148063088e 0x1bc2eb804305fe)) (q (w 0x10e142828f00e6 0xf2c2eb834f0961 0xacc36c862f00fa 0x1d0c2ec844f05f2) (w 0x12cc28385e10086 0x14d4087804f00ce 0x9640e481b70092 0x116c2f3848b0b16))) (q (q (w 0x3ec06f80810372 0x29c2ed808d0bba 0x11e43a185d88087 0x11ec259834f0a0e) (w 0x122c1e980410e7e 0x18bc2f040498372 0x1d0c031c5d9089e 0x6e424584b30a0e)) (q (w 0x3ec05380490bae 0x2342ee845b0bce 0xc72024c0670bb6 0x126c12385290a06) (w 0x3ec2458321006a 0x18e03185d6806b 0xc8401a86df0935 0x14d408781db00c6)))))))) (q (q (q (q (q (q (q (w 0xa3c144828d052a 0x178c2e980430092 0x177422d85e70916 0x2040dc85db011a) (w 0x6c420d85e0806b 0xdb4083848903b6 0x162c01a856b0396 0xd62dd80810bb6)) (q (w 0x13f417f82e50bad 0xb1404f869505da 0xdb4243844508ee 0x3fc193856b0396) (w 0xd427281b90a9a 0x1394050808d0bba 0xd42a680ff064e 0x10e0dc808d0bba))) (q (q (w 0x27c05986df08c5 0xd3c1ef83c70bbe 0x122c172837f0bae 0x1a42024c6d90372) (w 0x122031c09f014e 0x8cc3da40498d82 0x1d5c1ba8465044e 0x11b40638193033a)) (q (w 0xacc17c844f0372 0x21402440678db2 0x176417c806300ce 0x3fc0dc83270086) (w 0x2342ee80350a9a 0xd41dc85e6806b 0x60421740358bb6 0xc4090404387a6)))) (q (q (q (w 0xf5c1cb87410786 0xc4201404982a2 0x17aa018c3c10786 0xc442244035806a) (w 0x18e03a807905da 0xc340f0807f0891 0xacc03182d905b6 0x59a033c39708aa)) (q (w 0x89c10f407387ea 0x58410e407d86ea 0xecc33c407f8472 0x23613c82750103) (w 0x2de17c82b305d5 0x1af2063c35d0f25 0x37e20a80cb86d2 0x13b207bc21b05dd))) (q (q (w 0x1d40f2412186a2 0x58605b8187078e 0xc620c1c00b0985 0x68203bc2d500ee) (w 0x113c0f3419388ca 0x66c0bb86bc833b 0xec20cdc45f090e 0xacc17c87d502c2)) (q (w 0x6de14383528347 0x8020e4c1770841 0x2ba00fc01f04d6 0xd74175871b0576) (w 0x78636580b483a7 0x7962ed808b0aad 0x16c20b5c16b0b59 0xae427740018002))))) (q (q (q (q (w 0x115438683a883cf 0xb5419a81828467 0xf1211cc2b505b6 0xe5c3868233019a) (w 0x9ac3df40cd87ae 0x4542ce423384de 0x97e04584b4848f 0xfcc0b38589058d)) (q (w 0x4e61eb813882cf 0x16ba137c4550fa5 0x9741bf8381063e 0x2fe05f80f084bb) (w 0x20a13cc49f0001 0xcec33d42878896 0x12e0ac804a8513 0x7d20acc3d50cd1))) (q (q (w 0x113415e41f58572 0x78e18181e2851b 0x23214ac44d0649 0xa6c2be408d86d2) (w 0x9f610a827c8537 0x5ea040c3690101 0x40429c417b84f6 0x3cc05d805701a2)) (q (w 0x6bc33f40bb81de 0x3c10c815881a3 0x9b2080c397052a 0xf741204159812e) (w 0xd7c00a870e8433 0xbac14e821e802b 0x1114124838b044a 0x14e1ac805284db)))) (q (q (q (w 0x198a13dc3e10481 0xbf409486590186 0x12ac35386dd0b9e 0xa562b180a70626) (w 0x16a414ec08d0725 0x31419883410226 0x3f215ec35d05fa 0x1ea42d48489011a)) (q (w 0x7dc19c832d0416 0x18cc0d180b7030e 0xbf42da82bd052a 0x75424340fd86ba) (w 0xd740e28445052b 0xa561ae8294838b 0x198a15ec0fd0371 0x1602163c1c5041e))) (q (q (w 0x1ea424480e9057a 0x894120871f058e 0x71414a843d088a 0xe4a074c35d05fa) (w 0x6e404680fd0d02 0xd7417e83770b52 0x119415e875281fb 0x98c1c940fd81fa)) (q (w 0x3f407481b9871e 0x16f2074c2fd06ba 0x99c00d40fd87a2 0x3a4339401b8476) (w 0xbc1b840e98c86 0x9fc02e8177043a 0xc32f402f89ea 0xe5c0ba878d0492)))))) (q (q (q (q (q (w 0x5d610e878c80bb 0x121a08bc40f022d 0x176a0bbc46506ce 0x7f416b41c5823e) (w 0x8ee151839483fb 0x1dca10cc44d0431 0x1fa0b0c2b302c2 0x94c0c9407f8b4a)) (q (w 0x96e12d820a8327 0xa56197833f0ecd 0xa8e1ab83610ecd 0x3a0e2c1c50c49) (w 0x4720f4c1f503d2 0xd942ca411d85ea 0xcd406c42bd86d6 0xb40bd807081b3))) (q (q (w 0x18e2016c4fb004e 0x1652038c051057a 0x30405e83e9005a 0x41407880bf01e6) (w 0x70c038804d00a2 0x69a016c5a3009e 0x6c427d8469031e 0x16402b859502aa)) (q (w 0x168c0e1802d00b6 0xb60268051009e 0x1652028c1cb0cb5 0x9dc06b830b04c6) (w 0x3c4076806f00ea 0x168c0d88059030a 0x14405e802d020a 0x69c233865a80b3)))) (q (q (q (w 0x35403c81db07d2 0x168c05e805100b2 0x2fa016c02d020a 0x1461f481890386) (w 0x173c14783f10855 0x1b0a02cc5cd0b92 0xc841c184fd0d2a 0x83c21f878c80b7)) (q (w 0xf6c07086ad00df 0xd8c0c94071860e 0x11341ef845c80f3 0x384037868a817b) (w 0x1904330806f87b6 0x2fc17f8640817f 0x35e19082c4817f 0x10ea05fc0bf0c3d))) (q (q (w 0x63415481db0be2 0x964109848481db 0xeb41d783f70886 0x40c01d872b03d6) (w 0x166c1f080ed0a7a 0x132c322844d0b8a 0x65436e81a90246 0xc8425083210126)) (q (w 0x84c15540ed8126 0x3c61fd80470dea 0x3b4321859b0c8a 0xd405f81490c4a) (w 0x41626b846e81db 0x148c26a869701ad 0x18ac32986630126 0xa414686d908b2))))) (q (q (q (q (w 0xf8417f845d087e 0x6161b6869282f7 0x10fc014817b0b95 0xf8407682ff08ba) (w 0x4e2076c0bf006a 0x133c12f417b881e 0x5ec30d418f81a2 0x186a0d3c6230c32)) (q (w 0xd3c07241c3881e 0x29c034877700aa 0x15c4027861b01f6 0x164c0df81cb04b2) (w 0x142430d404f831a 0x13c02ac4850886 0x1cd2019c1c30066 0x1540e5857101f6))) (q (q (w 0x5ca019c1c30066 0x92c2b886150efa 0x15c2027c6230b26 0x76c20081bf0332) (w 0x6a4043808f0266 0x5342918125049e 0x12e425d86a709b6 0x13c29c818d0066)) (q (w 0x4a4311861d0bda 0x9dc05281648067 0x1ddc21a86d90e7a 0x103c22b82af0eaa) (w 0x6a4042861b07b2 0x1b740a685230c26 0xddc01984ab0d4e 0xe6c311846d0b26)))) (q (q (q (w 0x1ddc3b140338252 0x15c43be81cb0176 0x27c05384b70c2a 0xc9c068867709aa) (w 0xcc2a9808b035e 0x2fc2e08623034e 0x188a019c03501da 0x164c019862101e2)) (q (w 0x186a019c0bf01da 0x2fc309844f0106 0x18ac0148624809f 0x15622e843f089e) (w 0xb24110802b01d5 0xa643224069854e 0x54400d869b00d2 0x1a61f082a7072a))) (q (q (w 0x1a4107835d0cc9 0x1a6c1ca81510036 0x192200dc3e1054e 0x6e00d86510532) (w 0x6c18382ff0c6d 0x1a617e86148037 0x188c03482990c35 0x13a00dc01b0c2e)) (q (w 0x6c15f86170606 0x6c0a480bf0066 0x186a00dc0bf0066 0xe2430b403387b2) (w 0x188c14c81170eaa 0x7640ea80330c36 0x180425540338036 0x1912027c0930e4e))))))) (q (q (q (q (q (q (w 0x11642cd863b0862 0x24c37840698896 0x14f40858574814b 0x2940598409014e) (w 0x189431b80930642 0x117417f86430b8a 0xf8407a814902a2 0x6c0198069089a)) (q (w 0x103c0ea871880d3 0x6c31d86450a12 0x1504085857a814b 0x129c3938409014e) (w 0x194c049852309aa 0x10fc01480f500aa 0x2ee17f83e108ba 0x1354053803b0161))) (q (q (w 0x454291857b0a82 0x194c3248093021a 0xa405d80f500aa 0xbfc1f0845d087e) (w 0x1a400d8033014a 0x172c21f80288037 0x6c2e282ff08ba 0x6e01a803307c2)) (q (w 0x1a2a014c2ff0179 0xbfc0374033887e 0x6e00d80be8077 0x1f6202ac5b70069) (w 0x1c84398406986aa 0x111418b81a505ba 0x872037c0db087a 0x13443c6827f0462)))) (q (q (q (w 0x51c0b1800b0852 0xe5c010812d013a 0x7ec203409d87ae 0xe5c22683c50756) (w 0x1bf2052c12d07ae 0x51c3cd84210506 0x2ee10d82e88163 0x8fa05fc19103cd)) (q (w 0xc421c40db82ce 0x39620382288063 0x51c09b821d0492 0xe5c21483c30782) (w 0x98421d842081d7 0x940a382010492 0x1134268815b0452 0xf4c34486da804b))) (q (q (w 0xe5c0b6840b051e 0x113406d40ed87ae 0xef427580ec81b7 0x42e17e813081e3) (w 0x1b6a092c0e90c9d 0x7c4047811b09c2 0x159a08dc3cd0072 0x4a430641318966)) (q (w 0x106410a8080826f 0x2b605680f68103 0x18e4312811f0c29 0x47c2ad41518b8a) (w 0xd3c35d41638aa6 0x59617782ed040e 0x27c23d875f0459 0x148a0b2c04102ca))))) (q (q (q (q (w 0x3ec2b841678a4a 0x1ba027c11f009e 0x1c9437585470a1e 0x190c0f281bb0692) (w 0x19ca037c0850c4a 0xca423a416d8916 0xbfc3464173835e 0x666327844b0c2e)) (q (w 0x188a0d2c11f0ae1 0x69e2e8865b023e 0x6fe284840f0e31 0x15e40d2c1a50ad1) (w 0x766111801a8387 0x7c619b834b03bd 0x4e2109c3910e99 0x7ac30180730da6))) (q (q (w 0x804073865e80e7 0x69a10ec0030403 0x181416142218736 0x138425986950172) (w 0x1e34103822b09d2 0x7c13482010006 0xf141d5802303d6 0x3440d481230aca)) (q (w 0x24c02084810dba 0x11342368623057e 0x88432d83d7072e 0x1cac07a80d48463) (w 0xae40aa83210dee 0x104c36983f70ca2 0x7ac00f82690432 0xf141d580230ce2)))) (q (q (q (w 0x6a4091856507a6 0x120436e80d10462 0xafc2dc80930082 0xe5c22686230c8a) (w 0x88432d813907ae 0x7ac04982c282ab 0x8406a4231878a 0x159407380c10362)) (q (w 0x3fc0f580730b06 0x2e416180a701ea 0x740498041038e 0x104c32883210462) (w 0x188c32285b90432 0x196c09c8397089a 0x135434b84a70442 0xa4c215401d82aa))) (q (q (w 0x64036871d0a86 0x9a413283c5025a 0x394114823307de 0xf4c0a3816f02f2) (w 0x74338805d09ea 0x102c0aa84d309d6 0x11341cb83d70272 0xafc23682210cb6)) (q (w 0x1405f40198c46 0xff412a873b003b 0x51c0a7841d0452 0x9243734021872e) (w 0xe5c27a84210f1a 0x4e401080db00db 0x112c32282bf07ae 0x174400c8673034e)))))) (q (q (q (q (w 0x66322803b006a 0x8600c84930c69 0xfc438b813709c1 0x188c1e980c30cb6) (w 0x144c0bf403b8042 0x109438b4073899a 0xef428680fd0746 0x4a429184d3091e)) (q (w 0x174432d80350082 0x188c22e80c30796 0xbe404186710042 0x2fe00c8635089e) (w 0x4a429187ed0c15 0xec404280be8183 0x7ac00c86350c8a 0xcb41d0809081ab))) (q (q (w 0x7ac05f86448123 0xb3c2278082817f 0x39600c863501aa 0x1944339828f0075) (w 0x19142b280910692 0x30c2e880350116 0xb4c05f80e50ce2 0x7ac06a82cf059a)) (q (w 0x188c00c8635089e 0x50c039403b8042 0x6b40d584bf0a2a 0xd409484710c1a) (w 0x9c41f883d10cd6 0x19cc39d828f02da 0xd2419a83470ca2 0x188c31a85d1067a)))) (q (q (w 0xec1e2865b0042 0xe7a039c019027e 0x27c33b409187e2 0xd1439d86510582) (w 0x24433983330676 0x134c322850d0566 0xd4094808b0a46 0xf4403985650dda)) (w 0x8431186350ba2 0x4fc01d83c50cb6 0x218032 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1966243),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,8302007728900068868255),(12,17047543893),(13,917576),(14,76473561119667192300257413),(15,116561655931021),(16,139653480685681),(17,604184865318429938479321612437),(18,5152323846001486377415899858141349),(20,15369691337),(22,8412431456273836417124),(23,345766766479614918238448705824736391987359),(24,8892402627798170878160),(25,127008828489929),(26,52),(29,17047544005),(31,67),(33,911162558709718143862825132073),(35,1148557009375174818),(36,71939609694280514199535776),(37,1207024624592855044),(39,495223772010706086598036234262),(40,549698878387692532640177594510),(41,8302021240249243664543),(42,14228357141),(44,61149599567606382061974649203318980648),(45,316950432567971507787887018013),(46,42208100637578482466414868395944640710),(47,140204712763580),(48,131401304367238),(49,604183051560720600715033223315),(50,1031445275377049801),(51,4685803661178187157829537433280644),(52,8892344074405139898569),(54,42208120910084263572347346486709256366),(55,72543961856055641780158485),(56,127008694264009),(59,2787925302296982284059550938786404027631575174),(60,1148549861811642583),(62,631418941461512557183219908808),(63,9408924972111030304968),(64,1148544913069760719),(65,134156593717464),(68,8412697195593711812805),(70,1148536666665394383),(72,13134644792564009181220),(74,68725181423645),(78,69823915668929374925922453),(80,414377897110003732),(82,76171182113334440890826884),(86,8523368657784919023751),(88,628946084324486453285314863249),(91,122060220833990),(93,70126220951342823417462919),(94,15369699529),(96,309519165813126850279870111764),(97,15504023768),(98,1013431976714764445),(99,77078356133924276428005582),(100,1013430327178879126),(101,1148557009174061263),(102,69823915673432424395153540),(104,169333179719709),(105,703187724824897537175839735820),(107,1531292599292960788),(108,66196547783641049131622548),(109,9335137995816192082120),(111,1148557009375387855),(112,127008090169479),(113,62871706577752443885592712),(115,1085493419445878916),(116,16913277052),(117,5111771407403723084427816838283464),(118,61151141008453641777368246953716293640),(120,8620596079065835824245064195186696),(123,8523368657784918950023),(126,89464237222577361335427080),(128,8892371100950639181959),(130,38690238400125901826457620),(132,8302003224201131188381),(133,139103322202327),(139,9408924972660920139873),(140,9335137994715539505340),(141,4169419077551936413701),(142,1013430327111753888),(143,454910296507981865),(144,17614238573113873849913672600012554271),(146,16912449632),(149,1387164214124249093),(150,11544076420),(151,15302172804),(152,238054401114132),(153,262463237744544753136515039236),(158,32644834507252272699064356),(160,9335079445721628975304),(161,89464348029153588610981929),(162,14610330271413866733609),(164,16174981321),(166,1387164214594281513),(168,1026938377013362741),(169,12101532530700077006889),(171,15385161086951720656941),(172,9003002018649833971859),(173,9003074085041039229105),(175,12684927108),(176,4949472511052274667291276333039748),(177,68916151118271621449981980),(178,35893517124231019640990983358624636960),(179,3726481016211716079624),(181,131951194325124),(182,1144052852475175009),(184,73753035317191154129739940),(185,14020088505352013127709),(186,70126220951341723301773446),(187,140202430939295),(189,140203907670245),(193,10470203527),(194,140204511518879),(195,122060220833927),(199,562979092425744392),(200,12483715218),(201,1148549861811667163),(204,1008924522353262664),(205,9408979022452914618530),(206,990909030104375492),(208,9408965509455546138830),(209,999920077985456290),(210,7379409253755987075102),(216,103915527094429),(218,628949711286637938232201027739),(219,106390194929462836482801695),(220,1013431976446238880),(222,10920981455571303825425),(223,140203907670206),(225,8412616104404152918046),(226,963886875268423721),(227,10330559527381406916630),(228,1144046262788145343),(230,77077212197062438848536726),(231,9408839372927153725590),(233,77077323008161509486608518),(235,1080990367828746281),(236,1646704),(238,628946084066479763374172848263),(239,981901280825409620),(240,1261117856490373140),(241,1013427028241186973),(242,14362574869),(243,9335151503865624060082),(244,8302007728900404772999),(248,9335047913376740253780),(250,1013430327178879111),(251,15571099861),(252,1139528917520589001),(254,8117540287063461625989),(256,5111771404985539376773186914418820),(257,1026932878649892996),(258,1026937276964839556),(260,179225630400518),(261,8043748802220925706402),(265,73752444949314405359919237),(268,132506520920279),(270,5111771404985539376773186914418823),(271,1035941177416278150),(274,1130525566757953671),(275,999919528296767623),(276,9003074085041039229100),(278,31435023117833409923301384),(279,139103724904649),(281,127008962617485),(282,576529477484847133),(284,9002997515050206920839),(285,8302025743848334164113),(288,134155989688535),(289,8855450585157538005193),(291,1013428677844263057),(293,1261061224729403409),(294,15348200033261596213265),(296,932334193106534532),(298,626467786025566783427774578820),(299,8855419053362740609158),(300,140200551743650),(301,8043748803320638677191),(302,3925105400284590803149657326618661757854777376),(310,621515421257923492424256774349),(311,9224412494277075681458),(316,2089123),(317,1099010815330803913),(318,70126220951342823417462991),(320,1076479072627450006),(323,139104396042456),(324,1139534415615606868),(325,106390195055573521922596896),(326,16175112408),(328,1035937875122462801),(330,1139534415615672526),(333,76472860107361394892087380),(334,77077323035183658147897504),(335,66195625320336024197562508),(337,1148541615004631244),(342,10920940906132697063460),(344,9408924963310440538269),(347,9408920465212263964832),(352,972895731106570390),(357,10330613577174005047318),(363,990910679573102740),(367,9335133486168378351764),(384,9335043411976606220476),(391,436895897662758920),(393,1261037034802487318),(394,3394583752916426997780),(417,1139534415614607388),(422,1148536116775346326),(439,140204712829085),(441,30528070408617471045271574),(442,1148538315999994054),(454,1148557008704086178),(456,995412629462950021),(460,15436906723),(462,131957436235919),(464,8523409190731657134287),(466,8892344072205713907872),(467,20771337532983820851159295846537904132),(472,120960709206164),(474,1148557008704381135),(475,1013428127752904905),(477,8892344075504718643407),(478,3481929),(479,9002984003701568995476),(482,127008962543780),(483,122060220833942),(484,1040455223679312073),(498,4095654608808867905580),(499,9408839372378203242655),(500,102266460979345),(501,1148550411768438946),(502,40546017948455235769150623125876261015),(508,126454306971681),(514,69219231389185426411004063),(516,1261061224729313297),(518,9408812373322373521543),(528,1144046262788145326),(532,1071984270166999214),(534,153941761490952),(536,9408979022454189777058),(537,1148557008570015906),(568,38690238422648848235536425),(575,9335097462319832858797),(576,169330495422517),(582,1751936540138848260),(584,1787965337157812228),(587,1842008532686258180),(588,68010268680583499658551447),(593,3547445),(595,3514649),(596,279244069765562376),(598,2892057),(601,3547417),(603,3514653),(606,72241878051680067520102534),(608,3023145),(610,10604437637),(611,3547433),(612,4949472509238775234879742398357636),(613,125358687297573),(615,2531609),(619,209460522156052),(620,3416445),(627,1148557009576632508),(629,3481969),(632,1080989268317118505),(644,140203907670242),(645,9003056068993060839629),(646,3481957),(651,93394242440680211672268880),(652,13023869734385554604100),(657,1387164214124421140),(662,140204713017564),(663,88521356574736),(664,88521222373392),(667,972895730300788883),(680,1134987379439861884),(694,1013430876934627488),(695,4722929483404628369428),(714,1026940575633997924),(718,8302007728900203085969),(720,999917878961578119),(722,140203236565199),(729,1008926177124515936),(735,117657543164036),(754,126458468614348),(759,126453636186244),(761,1008886589873487968),(764,31435797822528365793714184),(767,1013431976379195590),(768,1878056573507805204),(771,119860593524776),(772,316946806196426611259936636945),(774,1878060425221546020),(799,1603411766451937316),(805,1013431426018943123),(810,31435023117832310411673608),(815,41875631369449486008200261808541991044),(819,9408924967159402348703),(828,9408812373322977894598),(830,1013428127551529110),(833,16980443352),(834,127008961830981),(835,111229919670204060412805168),(837,134155922505929),(839,12987084350772745043985),(841,140204511576223),(842,3416405),(843,3514709),(846,1148557009576886460),(849,9408979025751919280290),(850,1148557009576755357),(851,3416373),(852,154485410668564),(855,626470203840308025336049934484),(856,576529478290153501),(860,2892105),(862,140204713033950),(863,169876023050248),(864,194065949966356),(866,1013431976379195542),(867,9664274441),(868,11678310534),(871,12101573072442572193833),(874,38689205310393581574455304),(876,15571017941),(877,99136086640987943144554504),(878,169330495365156),(880,11544076423),(881,72241878051680067520102533),(882,40546159957512829663725449207706460180),(884,38689205319400780829212692),(885,139104060350621),(888,154487558414356),(889,9408979022453518598306),(890,140204713033918),(892,1261037034869424133),(895,8523404687681584226503),(896,119311374557280),(897,8486484173537817460935),(898,127008962560166),(899,1013430327178879174),(900,1026935627428962436),(902,1031444175731146949),(903,8302007728900270194847),(904,8892344072205848141984),(905,8302021240249377882269),(906,140203907473567),(907,12101573063096723341353),(913,8855391997672062066729),(916,9298185943824139460677),(918,85772041625732),(919,140204712902846),(921,140204712845471),(923,1148557008301646014),(924,9408812373322977894601),(927,1261048030589878294),(929,106390195055573522459525152),(930,9003002018649834405909),(932,1148521270884950173),(935,1004420928631373854),(940,1148550411634589886),(941,1148557009174143191),(944,999917878962077719),(947,119861130412236),(948,2596405950115504701278193147478024),(949,31435023117832310411747336),(953,604183655912936430039030988932),(954,38690238422648847765676061),(958,1004420927825969182),(966,1044962122311188614),(971,1148557009375371469),(972,14362591255),(976,1067478469435760772),(978,130857454854370),(979,1076486768202145926),(984,972894631594852500),(986,77078245421930237054738566),(988,569517707998579934010404946054),(991,129757876101316),(993,972895731307823254),(995,130857387728993),(998,12544240884268099248148),(1000,8892344075504382976160),(1002,990910679573217413),(1005,8117540287063193264261)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2569906,get4 s2569906 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2569906 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x113c15982f905a9 0xec010864500e7 0x1912010c0190c6a 0x8433883d90db2) (w 0x7f200cc0190c6a 0x1cba004c0090722 0x112c1b181e7033e 0xc41c380488043)) (q (w 0xc606183d7072e 0xe9a01dc4210851 0x2da024c03f035a 0x1b205fc21506d6) (w 0x1b61eb85a5083a 0x48c09d86870755 0xef427581970db6 0xb0c27b84f30946))) (q (q (w 0x18206ac3d3051e 0x3cc1f381db0312 0x1860d881cb020e 0x56a016c02d02d5) (w 0x5c41e240e582ba 0xd8c11387b481e7 0x1c34080413786ea 0x3c12b41018822)) (q (w 0x2de1a780b68273 0xd0432583310271 0x4fe0e286388277 0x8ea09cc0130271) (w 0x167409c41558222 0x44608881550e26 0xe5c07586e30cbd 0x17341e685c882b7)))) (q (q (q (w 0xe5c079415d89e2 0x106406540f387ae 0x60409382ac8197 0x49c2608042824f) (w 0xbfc310404387a6 0xbe430a41278c86 0xbfc2e2416f860a 0x18920bcc5c102e3)) (q (w 0x5be0b7861305fe 0x744286863f0d39 0x132c29183cf09a6 0x1f1c01a844b0c72) (w 0x29c027417f8dea 0xdb43be8619009f 0x1f1c35e817f05fe 0x5e400c816f0126))) (q (q (w 0x13c0d2417f806a 0x4e2027c6190e66 0x1a8c185818180be 0xbfc02786f3071a) (w 0x117c13c816f0896 0x13e01a81790846 0x1a4c07f80a10ae9 0x4e419b830b0aae)) (q (w 0x1bcc1c6831b00be 0x112c0bf8419009e 0x9e401a816f0126 0x6c211801908be) (w 0x5e63808614809f 0x13c0bc82fd0331 0x7412a404f88da 0x155c07f8166803b))))) (q (q (q (q (w 0xd24020863703ca 0x1bcc2e281510676 0x166c02782230896 0x5e600c80350c72) (w 0x14b40cd83fd0545 0xc2400c859b0896 0x5fe0bc804f0446 0x62036c06d0781)) (q (w 0xc240bf8295076a 0x1b220bfc04f0446 0x9fc20e87050dc2 0xf143b383ff0313) (w 0xb3c19983450f7e 0x5fc18186370f8e 0xc0ba419982f2 0x1184137419b872e))) (q (q (w 0x66c096419f856a 0xf5c1cb847f0312 0x18dc3e3804f0446 0x6640bf81790606) (w 0x5e42d28018825b 0x6440d9847c8313 0x88c22581750016 0x11840cf83d7072e)) (q (w 0x4b407981890ece 0x112c0bc817f0332 0xd2c09c400b809e 0x88c06d412d866e) (w 0x36e00582f9009e 0xea00ec01d0271 0x8a413381470a5a 0x112c00e83fd0f7e)))) (q (q (q (w 0x2c17c804f0446 0x7606d83d7072e 0xff421080210271 0xe5c22582290852) (w 0x740a7814b07ae 0x1b200ec0db0016 0xf5c06d801d0dfe 0xbf40278223072e)) (q (w 0x171a00ec00b05f2 0xee3238021823e 0xe437c84cf0255 0xbf401d804e8073) (w 0xee01a800b003a 0x2c036c7330031 0x152c053831281b7 0x12cc08f8223034a))) (q (q (w 0x24c18d87cd09ee 0x11f406d804f006a 0x36e00c845f0896 0x11f406d84310259) (w 0x32c22f82790896 0x9e41c6800b0032 0x1ccc2bc40db8032 0xcdc2ad80ff0142)) (q (w 0xc6c1c6805f0b2a 0x24c01d80db0de6 0x9e400e844b006a 0xee00580190196) (w 0x170c02fc04102cd 0x7c402a855501fe 0x189c00c80cb009e 0x7401d862905fa)))))) (q (q (q (q (q (w 0x1bcc01a800b05f2 0x2e225801904f2 0xdca00ec08f0071 0x189201cc0a9026a) (w 0xee053857300da 0x914139832b06f9 0x12cc10481ed0a0e 0x10439f822d0caa)) (q (w 0x125c27c84df0076 0x17c04380390922 0x11b401f801d0b86 0xf3414780cf006a) (w 0xee00582870c62 0x15ca027c6bf0a45 0x189401d80fb00da 0xec34586128077))) (q (q (w 0x1e8201dc00b0896 0xb7c37583010132 0xa1c22581bb0d16 0xe6c01d83490016) (w 0x155c03685448077 0x4e2036c0fb01fe 0x1bcc067c333068a 0x36e00c80010102)) (q (w 0x4ae225800b050e 0x1854037805f0b89 0x112c236868b0256 0xe6c0058287006a) (w 0x184a036c03b00da 0x112c2e1868b00be 0x3fc01a80550016 0xee01d806d0aaa)))) (q (q (q (w 0x91c14d82890729 0xd0c357406d822a 0x148c042808b00aa 0x17e425f81a90d4e) (w 0x1b429d8723037a 0x184c2e180410252 0x42c341822f0796 0xd431286310c4e)) (q (w 0xec1cd800b050e 0x50406d863680ab 0x2c143844b0d16 0xee01d80550736) (w 0x112c06180db0c71 0x59202ac00b050e 0x186414785c902ba 0x30c314406d8cae))) (q (q (w 0xee005803b00aa 0xe3406581370301 0x1a0c22f83d702a2 0x2c1438001006a) (w 0x185a01dc03b057e 0x782010c6470042 0x6202ac31b0de2 0x112c005868b0076)) (q (w 0xf6c070878c8017 0x122c26581048077 0x24c190801b07e2 0x190c31b86250c72) (w 0x1a2c227803b041e 0x30c111800b006a 0x4ec15b40338066 0x88c00d84230226))))) (q (q (q (q (w 0x4a41e780908077 0xd406884d30a1a 0x6c005803301d2 0x1c42e286390446) (w 0xec2ab80330186 0x10fc3c6820d0032 0xcc038868b01c2 0x35c31b403387b6)) (q (w 0x24c36e84d50d2e 0xcc09382ff060e 0xd409482230016 0x23c01b804e8077) (w 0xcc01d816e806f 0x5c4019403b8446 0x1a14237403b8076 0x128c34b852b0586))) (q (q (w 0x1b94091819709aa 0x1134049832107b6 0x122c01d8639072e 0xd418286250036) (w 0x49c17f83070c6e 0xce111800b0066 0x122c025803d0035 0x123425286b108ea)) (q (w 0x34c05180a9002e 0x12dc29580b90166 0xc9c26a84a3094e 0x22c01f80d1035e) (w 0x173a00bc0ff006a 0x129c05c803b8082 0x12e00580330c42 0x2c019803b0c41)))) (q (q (q (w 0x7ac1e287288077 0x1b74091803b061e 0x5c319804b09aa 0x22c019800b01fe) (w 0x91c0ef403b806a 0x14ec17e80c9002a 0x25431386250ae6 0x2e404f80a701ea)) (q (w 0x129c045818f016a 0xec09280d109aa 0xd2025c0350016 0x1042e1406f812a) (w 0xcc025806f0c26 0xee005803b024a 0xcb419c870d0111 0x17fc36281a307da))) (q (q (w 0x113c04180010066 0x62025c2b30742 0x12e025806f86ba 0xf5c26580910c71) (w 0x12c320845d0796 0x143401d844f0106 0x1c601a80d109a6 0x134c28681290121)) (q (w 0xf342e3803501a2 0xcc30b800b024a 0x22406186468113 0x224041864c8113) (w 0x49401d844f00e2 0xbe431b40718016 0x1c601d80710606 0x1c400580170c85))))))) (q (q (q (q (q (q (w 0x24617c80c28113 0x196404ac05f0b9d 0x3fc01a808b0122 0x2c01980170c42) (w 0x5e01d80710112 0x84c16080bf015d 0xbe422780050006 0x3ec04a40058566)) (q (w 0x25c2a880ad0b02 0xd432c8773010a 0x113c00580330c42 0x24400282b305f2) (w 0x196408f85ce8077 0xcc31080c300e3 0x22601a800b0c66 0x18cc01980710c41))) (q (q (w 0x1c601d80350016 0xb8c0e481b501dd 0x17437f82e105ce 0x3940ed408b872e) (w 0xdb40e583e70362 0x41c04580958836 0x113400585b50066 0xf12045c3d7072e)) (q (w 0x1c5c051c12303d6 0x1a9c1de85cf0dba 0x3ec05984ab095e 0xa3c0458581014e) (w 0xcc31083770846 0xd400586330126 0x1c43e3803b0112 0x22628480188077)))) (q (q (q (w 0xe5c005803b0cde 0xee005856300e2 0x4a038c6c10e85 0x19e0338159068e) (w 0x13c0b5809f01ed 0x1043b98085012e 0x6c32b85cd000a 0xacc01980350ac2)) (q (w 0x22e22782f90106 0x1ba2027c041009d 0xa3c027856901f6 0x134c286839e8153) (w 0x170409483cf0a46 0x2b407b809f0152 0x180427086ce8153 0x14dc2a9854b040e))) (q (q (w 0x214054816b012e 0xcc0b08773069e 0xacc17c844f006a 0xec1f8848b0002) (w 0x109c13983e48153 0x14540a186cf06f6 0x6ac25f84e109fa 0x4a423880430c1a)) (q (w 0x157c2a5828f079a 0x1f54002831b0aa6 0xcc01a83f10152 0xec24582b305f2) (w 0x14fc056802c8153 0x3ec08180050af2 0x122c054806d0ab6 0xacc01d80330116))))) (q (q (q (q (w 0x24422782f90106 0x1b60948104805b 0x184c2e080930642 0x122045c3f10916) (w 0x3ec0278373010e 0x1a9c0a64049814e 0x282024c4ab0092 0x246049804f81f6)) (q (w 0x1a5406b40a18642 0x2a604981c70956 0x15ca045c08b0035 0x12b434740ad8386) (w 0x22c30c40bf8812 0x182045c033006a 0x12240e782f30436 0x72c1b68107088a))) (q (q (w 0x2a42bc809f030a 0x186413c80350142 0x18a42ad85c90066 0x18600c802d0076) (w 0xf4298852f0a89 0x3d405980b9014e 0x5f42058058807b 0x6fc0ed848902ba)) (q (w 0xcc00581cb06da 0x29c07d831480b3 0x6a401e8059034a 0x12cc25184eb032a) (w 0x7bc3e684f709e6 0xec01a80930642 0x170c03080190066 0xf601985c1005a)))) (q (q (q (w 0x14ec2b980490495 0x3d40878107003a 0x1cfa00ec11f0c5a 0x29c07d80370092) (w 0x76c1f4853a806f 0x122c1f881b10c12 0x122423386310836 0x1d3c0c281cb0eb2)) (q (w 0x155400e8037015a 0x22c08f83d10c5a 0x9e4030803d0252 0xb401d80350032) (w 0x113404a401d8066 0xf608383d7072e 0x113401980250755 0x62012c3d7072e))) (q (q (w 0x1262cb87c7007a 0x13ac318848b01d9 0x64257817b077a 0x15cc05380fb0e7e) (w 0xb401d85550092 0x15fa024c041003a 0x145c0cb40598142 0xf143df812307de)) (q (w 0xa3c1e980d503d6 0xf5c1cb844d0916 0xd404987c70816 0xf402c40618642) (w 0x6413c85090ac2 0xec01a804900c2 0x12600e87c7072e 0x15a405380fb00e1)))))) (q (q (q (q (q (w 0x173401e848b051e 0x743e3803b0a96 0xd404980010092 0x12401685c30032) (w 0x12600e83970112 0x6401e804f0ae1 0x164c2a980930642 0x743e380490c26)) (q (w 0xcc01a803b005a 0x4ec088401d802e 0x12fc0de8539048e 0x13c430c81290c02) (w 0xbf421180c30b82 0xd430b85530036 0x9d42ca402d8066 0xd7c00a870f05e2))) (q (q (w 0xee04f80a70af2 0x12612380550ad9 0xd04027c06f0189 0xec024859500ab) (w 0xd40498033023e 0xee08982fd0e26 0x29c07c815d0ca9 0x1b1c29982850542)) (q (w 0x540aa8395034a 0x1662e481ef0682 0xd6c10a87610091 0x1c4c01d80590c0e) (w 0xd404980330226 0x58c2a5403b85fa 0xb401980210076 0x8aa010c0350126)))) (q (q (q (w 0x1a9c1de86dd0146 0xee01a84ab095e 0xf5c1cb803d0f49 0x71c05385770032) (w 0x171c2cf84d5094e 0xd4049802d0ab2 0x41c14f403d8042 0xec1e9864c8093)) (q (w 0x29c0e3801902f6 0x8542d980490aee 0x804001878d040e 0x8c1e280f3003e) (w 0x1b7424081230352 0x15642e38041007a 0xb415f80330016 0xe5c22680350126))) (q (q (w 0x30a00fc02107ae 0x8400f802385fa 0x9f403385f2803f 0xbe415980050176) (w 0x8c2cf86270ab2 0x7c226839707ae 0x6404081388043 0x7ac11c8073068e)) (q (w 0x21404b80c10be6 0x1dcc2e3864d02ba 0xbe415980050106 0x189c2ac8647089e) (w 0x49401980350c2e 0x8e010801f0016 0x78c00287090729 0xbf401982b3067a))))) (q (q (q (q (w 0xbf409d804e800b 0xb40408018805b 0x77a016c2fd0106 0xb422083a100aa) (w 0xbf40898713000a 0x140258554800b 0x7c010802305fa 0x932002c017003a)) (q (w 0x554042853d0c02 0x1c2411c800f05ae 0x18e419e81590b7e 0x26415a8008801f) (w 0x132c320800f0faa 0xe542b683cb0b8a 0xc0c0fb80830186 0xcc01a844f067a))) (q (q (w 0x5c00285570226 0x2409f85c48013 0x3e01980050c2a 0x274001815f01b9) (w 0xd040798233097a 0xcc005815b01d6 0x5c00285570226 0xf5c1cb844d0012)) (q (w 0x87200ec00f0186 0xc401284bd07ea 0xe5c1eb801d00fe 0x44c004800f089a) (w 0x142ab80330016 0x3c42574009802e 0x19042e280410e7e 0x18dc3cc801900fe)))) (q (q (q (w 0x1401986150012 0xc0668766801f 0x30c25e81770612 0xe5c01985a50396) (w 0x2431b87c707ae 0x3c00c801d800a 0xb4406c8100801f 0x104c07383090362)) (q (w 0x5c2ab859b051a 0x15d425e800301ea 0x18dc3e383d701f6 0xe5c00280330012) (w 0x29402880b0803f 0x7c017805d03ba 0x7425e800300ae 0x3ec08185750a7a))) (q (q (w 0x166c019800b01ea 0xe5c22680170aae 0x2431b87c707ae 0x1fc00c4017800a) (w 0x5c007848b0c82 0x18dc00586430066 0x1712007c0050012 0x72c00bc575006e)) (q (w 0x190400c83d9022e 0x2c32180350916 0x185400486370c7a 0x1400786390066) (w 0x190c00b8034803b 0xcc30a863d0016 0x2431b800f0c72 0x18dc08b81cb000a)))))))) (q (q (q (q (q (q (q (w 0x641ec80050012 0x131c0be80fc802f 0xe7c0d4851103b6 0x1714265804108e2) (w 0x3d407d85750396 0xfc41e6801d006a 0x190c00b86410032 0x18dc00786390016)) (q (w 0x1401986150012 0x4cc0a2813c8033 0xe404381ab0922 0x4a402f84710086) (w 0x17141f883cd007e 0x1904147811b0032 0x3c31c801d002e 0x190c31e80090c6e))) (q (q (w 0x2c01a80050c2a 0x126414040058066 0xd74063875b011a 0xaec05582ec8013) (w 0x114c03b82d88017 0xeda007c4610666 0xd5c0c940178566 0x1c340394019800a)) (q (w 0x142e5401d819e 0x19e413f86bc803f 0x634071402186d2 0xdb43334023821e) (w 0x94c1b1807c804b 0xbe1478518805b 0x4e2018c0050c55 0x18ea019c335068e)))) (q (q (q (w 0x10cc1024039800a 0x74c00185a1047a 0xa5c124800906ba 0x417d80c704fe) (w 0x90a001c7370eb6 0xf240c94009852e 0xd741c987d10012 0xacc17b87388077)) (q (w 0x10e227827a807b 0x1260f982b30339 0x2bc064825b05dd 0x12e17d83b703d2) (w 0x1d433e80c90025 0x26a009c04905f6 0xacc17d80130faa 0x5ac15381088027))) (q (q (w 0x1f6c04b81e90096 0x12415982fb0026 0x5c09c40138762 0x10c0098339065a) (w 0x5e1ae829c8027 0x72021c6a90165 0x7d410f401d8042 0x1c0a010c2fd0e0e)) (q (w 0x1114175838b04da 0x1412980208093 0x12e1ef82408043 0x1792027c0050cc9) (w 0x6dc0904051800a 0x3c105405584ba 0x3e10882b303f2 0x76a02bc18b02d1))))) (q (q (q (q (w 0xda409c405984b2 0x142f7405d86c6 0x26153800880c3 0xea011c2a50045) (w 0x1134025403b85f6 0x19e00281a08097 0x142031c07b00c5 0x6e438887d10042)) (q (w 0x14324406f85fa 0x76159801c80e3 0xefa03ac7b90f85 0x81c05b407783fe) (w 0x1d6159807480f7 0x9e013802b0f85 0x142015c3a500a1 0x43400a80530e22))) (q (q (w 0x474015401585ea 0xbaa015c2f50e22 0x122422282250f4e 0x72c1b68053890e) (w 0x1e4273805080fb 0x1e6000843308a2 0x14203fc0a70595 0x5c02840818542)) (q (w 0xa2c02a40178372 0x20e0d5847280ab 0x7e402e800f05d5 0x617b80010566) (w 0x44003800d00c1 0x3626284c8800f 0x142007c45500ed 0xbc1c040118a16)))) (q (q (q (w 0x4c43e1402f851e 0xbc1c082070a0e 0xe64031402f851e 0x7e4032806380a2) (w 0x60c04d80750582 0x68203bc2b30e5a 0x117421e84410e72 0x172044c2ff000a)) (q (w 0xdac202408b851a 0xec43ea8076812b 0x112c00282b305f2 0x204034802080ef) (w 0x23402480668043 0x641ae838b0012 0x18a004c2fd000a 0x1d4160806503e6))) (q (q (w 0x113c0c1872d0136 0x1cc17c83b10faa 0x8200cc0050566 0xd74004838b0776) (w 0xa440b2400985fa 0x18aa010c223000a 0x1992024c6630642 0x18e002807706de)) (q (w 0xc8c33286a50ab9 0x1418d80630062 0xde43b540638896 0x3d402f80210af2) (w 0x105c0d8805700b2 0x199415883eb086e 0x80c384826b0046 0x52402083cb0f42)))))) (q (q (q (q (q (w 0xa3400d812f0db2 0x1cc0f580050846 0x5643ea8061004e 0xc6c1d880850032) (w 0x1c15982f9089e 0x3ec0b6802e8043 0x22c2c186710c46 0x1940fd809503ae)) (q (w 0x68c1a782f9000a 0xec4042807303d6 0x7cc1f14023800e 0x8c332805d0db2) (w 0xc6c0d180730042 0x140248007000a 0x860388063003e 0x8418d8009009d))) (q (q (w 0x4cc0e084a88013 0x55c283808300aa 0x1cfc25584b309b2 0x104043808f014e) (w 0x1c1f4402181f6 0x9e00382508047 0x11a012c0070049 0x16c3314007800e)) (q (w 0x10a017c3f90aba 0x1e407d80a70352 0x47c39986530af6 0x10e002862b0126) (w 0xbe4018404785f2 0x1d240e680228063 0x14c42bd809f06da 0x6a405080a90a82)))) (q (q (q (w 0x122c2b780bf005e 0x24c3308663051e 0x186c02380050062 0x13c00f8071000a) (w 0xdea011c00905fa 0xef428386cf00f6 0xbe14784af0966 0x13c016801d0085)) (q (w 0xf8c22e401d800a 0x112c002801d0063 0x1b3c35c837a803b 0x1f0c1e38207069e) (w 0x2ac2c14043851e 0x1da41a7818700c2 0x21400787b103d6 0x3ec021809f016a))) (q (q (w 0x1040b6802f02ca 0x10a023c2b3051e 0xbe020802f085a 0xbc021c48b0cc5) (w 0x3ec2bd402f800a 0x2ac259873f0093 0x85c01384e9013e 0x1c340a98679069a)) (q (w 0x21400787b103d6 0xacc023802d005e 0x3e147800503ae 0x10402480430da9) (w 0x122c0104027851e 0x24c319862d0ae6 0x13c03e803f004e 0xc2010c01d000a))))) (q (q (q (q (w 0x14010844f001e 0x3e0028661003a 0x7a00ec00500f9 0x186c0118009001e) (w 0x5a007c071000a 0xb41ae805303aa 0x8c027800f000a 0x140098648801f)) (q (w 0x1b74267807e8027 0x194c315857b0252 0x2f422f8185000a 0x198a00bc00105fe) (w 0x143294021800a 0x1b401987448047 0x8c1f887750aba 0xacc22780210916))) (q (q (w 0x6c17f8005007a 0x8dc03540238446 0x14fc297804d008a 0x184175839d0ab6) (w 0x11142448235017e 0x72c04980890016 0x18a41b6840d030a 0x122c17f80050af2)) (q (w 0x1b2005c2230036 0x122c1f8862b0126 0x18a4048800a804f 0x140118663004e) (w 0xa400b82230036 0x5e02580708017 0x14000800300e1 0x135c0b9855c8003)))) (q (q (q (w 0x18ac01d80930226 0x194c1f881290c92 0x6c0028001024a 0x2c00980170446) (w 0x3c004801f009e 0x194c08f862a8003 0x341e34003800a 0xac0898019070a)) (q (w 0x113c17c82b3002a 0x189a004c0050c92 0x1922005c647023e 0x142006c0050432) (w 0x15ea007c0df0f2e 0x8432e8653006e 0xb400e800f000a 0x7c00282f9051a))) (q (q (w 0x4211801b009e 0x1e0038118801f 0x110c23280110875 0x1c540c2818b07ee) (w 0x4622683dd004a 0x18ac33180a10af5 0xc00280070022 0x7c00784230036)) (q (w 0x22001c001009e 0x7540294007801a 0x1417e835d00de 0x14003800a800b) (w 0x108c00d8003001a 0x764027801f0002 0xd401c80010846 0x0))))))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h44 h59 h92 h96 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u59 (R u57 (R u27 Z3012 27) 57) 59)
  have u51 := (R u59 (R u57 (R u27 Z3014 27) 57) 59)
  have u43 := (R u59 (R u57 (R u27 Z3015 27) 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569906 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1760,Z2798,(R Z4089 u51 51)⟩,⟨(R u65 Z449 65),(R u101 Z1998 101),(R Z3210 u128 128),(R u65 Z449 65)⟩,⟨Z792,Z2260,Z3761,Z792⟩,⟨Z1195,(R Z2460 u44 44),Z3979,Z1195⟩⟩,⟨⟨(R u65 Z69 65),Z1817,Z2856,Z4112⟩,⟨(R u12 Z513 12),Z2051,Z3337,(R u12 Z513 12)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2341,Z3861,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1487 85),(R (R Z2565 u49 49) u58 58),Z4001,(R u85 Z1487 85)⟩⟩,⟨⟨(R u12 Z161 12),Z1869,(R u121 Z2933 121),(R Z4129 u43 43)⟩,⟨Z648,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3510,Z648⟩,⟨(R Z1014 u28 28),Z2370,(R Z3911 u51 51),(R Z1014 u28 28)⟩,⟨(R u27 Z1570 27),(R Z2641 u123 123),(R Z4022 u84 84),(R u27 Z1570 27)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1932 101),(R u121 Z3137 121),(R Z4150 u51 51)⟩,⟨Z746,Z2198,Z3653,Z746⟩,⟨(R u85 Z1108 85),Z2416,Z3957,(R u85 Z1108 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u124 Z2690 124),(R (R Z4043 u51 51) u90 90),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1791 u43 43) u51 51),Z2804,Z4096⟩,⟨(R u12 Z463 12),Z2019,(R (R Z3262 u123 123) u128 128),(R u12 Z463 12)⟩,⟨Z807,(R Z2271 u76 76),Z3776,Z807⟩,⟨(R u96 Z1222 96),Z2479,(R Z3983 u90 90),(R u96 Z1222 96)⟩⟩,⟨⟨(R u65 Z117 65),Z1841,Z2881,Z4116⟩,⟨(R u27 (R u12 Z520 12) 27),Z2056,Z3432,(R u27 (R u12 Z520 12) 27)⟩,⟨Z898,Z2348,Z3878,Z898⟩,⟨Z1500,Z2588,Z4006,Z1500⟩⟩,⟨⟨Z247,(R u101 Z1889 101),(R (R u121 Z2945 121) u123 123),(R Z4134 u51 51)⟩,⟨(R Z668 u69 69),(R (R Z2142 u41 41) u58 58),Z3521,(R Z668 u69 69)⟩,⟨(R u85 Z1061 85),Z2374,Z3942,(R u85 Z1061 85)⟩,⟨(R u96 Z1588 96),(R Z2646 u123 123),(R Z4026 u84 84),(R u96 Z1588 96)⟩⟩,⟨⟨Z400,(R u101 Z1937 101),(R u121 Z3150 121),Z4159⟩,⟨Z756,Z2214,Z3660,Z756⟩,⟨Z1128,Z2425,(R Z3963 u84 84),Z1128⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),(R Z4048 u90 90),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1800,Z2838,(R Z4102 u63 63)⟩,⟨(R u12 Z474 12),Z2029,Z3321,(R u12 Z474 12)⟩,⟨Z818,(R u101 Z2316 101),Z3783,Z818⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z2485 u128 128),Z3993,(R (R Z1282 u90 90) u91 91)⟩⟩,⟨⟨(R u65 Z130 65),Z1846,Z2889,Z4120⟩,⟨(R (R u12 Z586 12) u28 28),Z2060,Z3437,(R (R u12 Z586 12) u28 28)⟩,⟨Z936,Z2359,Z3897,Z936⟩,⟨(R u96 Z1529 96),Z2592,Z4010,(R u96 Z1529 96)⟩⟩,⟨⟨Z288,(R u101 Z1894 101),(R u121 Z2977 121),(R Z4140 u63 63)⟩,⟨Z694,Z2158,Z3566,Z694⟩,⟨(R u85 Z1068 85),Z2386,Z3948,(R u85 Z1068 85)⟩,⟨(R u96 (R u92 Z1633 92) 96),Z2663,(R (R Z4033 u63 63) u84 84),(R u96 (R u92 Z1633 92) 96)⟩⟩,⟨⟨Z404,Z1958,(R (R Z3180 u58 58) u61 61),(R Z4164 u63 63)⟩,⟨Z774,(R Z2221 u123 123),Z3710,Z774⟩,⟨(R u85 Z1166 85),Z2429,Z3969,(R u85 Z1166 85)⟩,⟨Z1728,Z2764,Z4081,Z1728⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1810,Z2849,Z4106⟩,⟨Z503,Z2045,Z3328,Z503⟩,⟨(R u21 (R u1 Z842 1) 21),Z2325,Z3829,(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),Z2537,(R Z3997 u43 43),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩⟩,⟨⟨(R u12 Z156 12),Z1856,(R Z2910 u128 128),(R Z4125 u43 43)⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u121 Z2102 121),Z3462,(R (R (R u12 Z591 12) u28 28) u44 44)⟩,⟨(R (R Z983 u84 84) u91 91),Z2366,Z3906,(R (R Z983 u84 84) u91 91)⟩,⟨(R u96 Z1541 96),Z2626,(R Z4016 u63 63),(R u96 Z1541 96)⟩⟩,⟨⟨Z334,(R u101 Z1901 101),(R u124 (R u92 Z3094 92) 124),Z4146⟩,⟨Z720,Z2166,Z3572,Z720⟩,⟨(R u21 Z1086 21),Z2412,Z3952,(R u21 Z1086 21)⟩,⟨(R u96 (R u92 Z1649 92) 96),(R u124 Z2678 124),(R Z4039 u90 90),(R u96 (R u92 Z1649 92) 96)⟩⟩,⟨⟨(R u65 Z440 65),(R u101 Z1987 101),(R Z3205 u128 128),(R u65 Z440 65)⟩,⟨(R u12 Z782 12),(R u124 Z2252 124),Z3745,(R u12 Z782 12)⟩,⟨(R u85 Z1171 85),Z2449,Z3973,(R u85 Z1171 85)⟩,⟨Z1753,Z2793,Z4085,Z1753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1761,Z2799,(R Z4090 u51 51)⟩,⟨(R u65 Z450 65),(R u101 Z2000 101),(R (R Z3258 u123 123) u128 128),(R u65 Z450 65)⟩,⟨(R u12 Z795 12),(R u124 Z2261 124),Z3762,(R u12 Z795 12)⟩,⟨Z1201,(R Z2461 u44 44),(R Z3980 u63 63),Z1201⟩⟩,⟨⟨(R u65 Z70 65),Z1818,Z2859,(R Z4113 u63 63)⟩,⟨(R u27 (R u12 Z515 12) 27),Z2052,Z3339,(R u27 (R u12 Z515 12) 27)⟩,⟨Z883,Z2342,Z3874,Z883⟩,⟨(R u85 Z1490 85),(R Z2567 u58 58),Z4002,(R u85 Z1490 85)⟩⟩,⟨⟨Z174,Z1870,(R u121 Z2939 121),(R Z4131 u43 43)⟩,⟨Z651,(R (R Z2139 u41 41) u44 44),Z3512,Z651⟩,⟨(R Z1015 u28 28),Z2371,(R Z3917 u63 63),(R Z1015 u28 28)⟩,⟨(R u96 Z1582 96),(R Z2642 u123 123),(R Z4023 u84 84),(R u96 Z1582 96)⟩⟩,⟨⟨(R Z352 u69 69),(R u101 Z1933 101),(R u121 Z3138 121),(R Z4152 u51 51)⟩,⟨Z747,Z2201,Z3654,Z747⟩,⟨(R u85 Z1109 85),Z2420,Z3959,(R u85 Z1109 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z2696 u84 84),(R Z4044 u90 90),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1796,Z2806,Z4099⟩,⟨(R u12 Z471 12),Z2022,Z3278,(R u12 Z471 12)⟩,⟨(R u96 Z811 96),(R u101 Z2304 101),Z3778,(R u96 Z811 96)⟩,⟨(R u96 Z1223 96),(R Z2482 u128 128),(R Z3984 u90 90),(R u96 Z1223 96)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1842 u44 44),Z2882,(R Z4117 u51 51)⟩,⟨Z551,Z2057,Z3433,Z551⟩,⟨Z903,Z2354,Z3879,Z903⟩,⟨Z1507,Z2589,Z4007,Z1507⟩⟩,⟨⟨(R Z270 u5 5),(R u101 Z1890 101),(R u124 (R u121 Z2973 121) 124),Z4136⟩,⟨(R Z669 u69 69),(R (R Z2143 u44 44) u58 58),Z3524,(R Z669 u69 69)⟩,⟨(R u85 Z1062 85),Z2375,(R Z3943 u84 84),(R u85 Z1062 85)⟩,⟨(R u96 Z1589 96),Z2647,(R (R Z4027 u51 51) u84 84),(R u96 Z1589 96)⟩⟩,⟨⟨Z401,(R u101 Z1938 101),Z3155,(R Z4160 u63 63)⟩,⟨Z762,(R Z2217 u123 123),Z3665,Z762⟩,⟨(R u21 Z1130 21),Z2426,(R Z3964 u90 90),(R u21 Z1130 21)⟩,⟨Z1712,(R u101 (R u85 Z2745 85) 101),(R (R Z4049 u63 63) u90 90),Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1801,Z2839,Z4103⟩,⟨(R u12 Z475 12),Z2030,Z3322,(R u12 Z475 12)⟩,⟨(R u96 Z819 96),(R u101 Z2317 101),Z3825,(R u96 Z819 96)⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),(R Z2486 u128 128),Z3994,(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z141,Z1847,Z2892,Z4122⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R u121 Z2093 121),Z3439,(R (R (R u12 Z588 12) u28 28) u44 44)⟩,⟨(R u27 Z941 27),Z2361,(R Z3900 u84 84),(R u27 Z941 27)⟩,⟨(R u96 Z1530 96),Z2593,Z4013,(R u96 Z1530 96)⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1895 101),(R u121 Z2978 121),(R Z4141 u51 51)⟩,⟨Z697,Z2161,Z3568,Z697⟩,⟨(R u85 Z1073 85),Z2391,Z3949,(R u85 Z1073 85)⟩,⟨(R u96 (R u92 Z1637 92) 96),Z2666,(R Z4036 u90 90),(R u96 (R u92 Z1637 92) 96)⟩⟩,⟨⟨Z405,(R u37 Z1969 37),(R (R Z3181 u58 58) u61 61),(R Z4167 u63 63)⟩,⟨Z775,(R Z2222 u123 123),Z3712,Z775⟩,⟨(R u85 Z1167 85),Z2430,Z3970,(R u85 Z1167 85)⟩,⟨Z1749,Z2790,Z4082,Z1749⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1811,Z2850,(R Z4107 u51 51)⟩,⟨(R (R Z506 u76 76) u90 90),Z2046,Z3331,(R (R Z506 u76 76) u90 90)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2329,Z3830,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1475 85),Z2541,(R Z3998 u43 43),(R u85 Z1475 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1865,(R Z2911 u128 128),(R (R Z4126 u43 43) u51 51)⟩,⟨Z618,(R u121 Z2106 121),Z3463,Z618⟩,⟨Z1001,Z2367,Z3907,Z1001⟩,⟨(R u96 Z1542 96),Z2630,(R (R Z4017 u84 84) u90 90),(R u96 Z1542 96)⟩⟩,⟨⟨Z335,(R u101 (R Z1904 u69 69) 101),(R u124 (R u92 Z3098 92) 124),(R Z4147 u63 63)⟩,⟨Z722,Z2167,Z3575,Z722⟩,⟨(R u85 Z1103 85),Z2413,Z3953,(R u85 Z1103 85)⟩,⟨(R (R u96 Z1656 96) u128 128),(R u124 Z2681 124),(R (R Z4040 u43 43) u90 90),(R (R u96 Z1656 96) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),(R u101 Z1988 101),(R Z3206 u128 128),(R u65 Z441 65)⟩,⟨(R u12 Z784 12),Z2254,Z3756,(R u12 Z784 12)⟩,⟨Z1180,(R Z2456 u44 44),(R Z3974 u51 51),Z1180⟩,⟨Z1755,Z2794,Z4086,Z1755⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1763,Z2802,Z4092⟩,⟨Z459,Z2011,(R (R Z3259 u123 123) u128 128),Z459⟩,⟨Z805,(R u124 Z2263 124),Z3763,Z805⟩,⟨(R u96 Z1216 96),Z2465,(R Z3981 u84 84),(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1839 u44 44),Z2875,(R Z4114 u43 43)⟩,⟨(R u12 Z517 12),Z2053,Z3372,(R u12 Z517 12)⟩,⟨Z894,Z2343,Z3875,Z894⟩,⟨(R u85 Z1493 85),Z2579,(R Z4003 u51 51),(R u85 Z1493 85)⟩⟩,⟨⟨Z180,(R u37 Z1879 37),(R u121 Z2940 121),(R (R Z4132 u43 43) u63 63)⟩,⟨Z657,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3514,Z657⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2372,Z3940,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u96 Z1583 96),(R Z2644 u123 123),(R (R Z4024 u43 43) u84 84),(R u96 Z1583 96)⟩⟩,⟨⟨Z360,(R u101 Z1934 101),(R u121 Z3143 121),(R (R Z4153 u51 51) u63 63)⟩,⟨Z749,Z2203,Z3656,Z749⟩,⟨(R u85 Z1111 85),Z2421,(R Z3960 u63 63),(R u85 Z1111 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),(R Z4045 u90 90),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1797,(R (R Z2832 u51 51) u63 63),Z4100⟩,⟨(R u12 Z472 12),Z2025,Z3317,(R u12 Z472 12)⟩,⟨(R u96 Z813 96),(R u101 Z2310 101),Z3780,(R u96 Z813 96)⟩,⟨(R u96 Z1228 96),Z2483,Z3991,(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1843 u44 44),Z2884,Z4118⟩,⟨Z556,Z2058,Z3434,Z556⟩,⟨(R (R Z930 u84 84) u90 90),Z2356,Z3881,(R (R Z930 u84 84) u90 90)⟩,⟨Z1518,Z2590,Z4008,Z1518⟩⟩,⟨⟨Z284,(R u101 Z1891 101),(R u124 (R u121 Z2974 121) 124),Z4137⟩,⟨(R Z670 u69 69),Z2148,Z3525,(R Z670 u69 69)⟩,⟨(R u85 Z1064 85),Z2379,(R Z3944 u90 90),(R u85 Z1064 85)⟩,⟨Z1595,Z2659,(R Z4030 u84 84),Z1595⟩⟩,⟨⟨Z402,(R u101 Z1939 101),Z3158,(R Z4161 u63 63)⟩,⟨Z771,(R Z2219 u123 123),Z3668,Z771⟩,⟨(R u85 Z1156 85),Z2427,Z3967,(R u85 Z1156 85)⟩,⟨Z1724,(R u101 (R u85 Z2746 85) 101),Z4079,Z1724⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1808,Z2840,(R Z4104 u43 43)⟩,⟨Z478,Z2031,Z3325,Z478⟩,⟨(R u96 Z823 96),(R u101 Z2320 101),Z3827,(R u96 Z823 96)⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z2487 u128 128),Z3995,(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u12 Z149 12),Z1849,(R Z2907 u128 128),(R Z4123 u63 63)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u121 Z2096 121),Z3454,(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R u27 Z944 27),Z2362,(R Z3901 u90 90),(R u27 Z944 27)⟩,⟨Z1536,Z2621,Z4014,Z1536⟩⟩,⟨⟨Z300,(R u101 Z1896 101),(R u121 Z2980 121),Z4143⟩,⟨Z718,Z2164,Z3569,Z718⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2409,Z3950,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u96 (R u92 Z1638 92) 96),Z2674,(R Z4037 u90 90),(R u96 (R u92 Z1638 92) 96)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1985 101),(R (R Z3183 u58 58) u61 61),(R u65 Z434 65)⟩,⟨Z777,Z2250,Z3713,Z777⟩,⟨(R u85 Z1168 85),Z2432,(R Z3971 u43 43),(R u85 Z1168 85)⟩,⟨Z1751,Z2791,(R Z4083 u43 43),Z1751⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1813,Z2851,Z4108⟩,⟨(R (R Z509 u76 76) u90 90),Z2048,Z3333,(R (R Z509 u76 76) u90 90)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2330,Z3831,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1481 85),(R (R Z2562 u49 49) u58 58),Z3999,(R u85 Z1481 85)⟩⟩,⟨⟨(R u12 Z159 12),Z1866,(R u121 Z2931 121),(R Z4127 u43 43)⟩,⟨Z645,(R u121 Z2109 121),Z3467,Z645⟩,⟨(R Z1011 u28 28),Z2368,(R Z3908 u43 43),(R Z1011 u28 28)⟩,⟨Z1546,Z2636,(R Z4020 u84 84),Z1546⟩⟩,⟨⟨Z343,(R u37 Z1907 37),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R Z4148 u51 51)⟩,⟨Z723,Z2168,Z3620,Z723⟩,⟨(R u85 Z1106 85),Z2414,(R Z3954 u51 51),(R u85 Z1106 85)⟩,⟨Z1659,(R u124 Z2684 124),(R Z4041 u90 90),Z1659⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1995 101),(R Z3207 u128 128),(R u65 Z443 65)⟩,⟨(R u12 Z788 12),(R u124 Z2255 124),Z3759,(R u12 Z788 12)⟩,⟨Z1182,(R Z2457 u44 44),Z3976,Z1182⟩,⟨Z1756,Z2796,Z4087,Z1756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1765,Z2803,Z4095⟩,⟨(R u12 Z462 12),Z2016,(R (R Z3260 u123 123) u128 128),(R u12 Z462 12)⟩,⟨(R u96 Z806 96),(R u124 Z2266 124),Z3764,(R u96 Z806 96)⟩,⟨(R u96 Z1217 96),Z2472,(R Z3982 u84 84),(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1840 u44 44),Z2880,Z4115⟩,⟨(R u27 (R u12 Z518 12) 27),Z2054,Z3395,(R u27 (R u12 Z518 12) 27)⟩,⟨Z896,Z2345,Z3876,Z896⟩,⟨Z1496,Z2583,(R Z4004 u51 51),Z1496⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),Z4133⟩,⟨(R Z666 u69 69),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3515,(R Z666 u69 69)⟩,⟨(R u85 Z1060 85),Z2373,Z3941,(R u85 Z1060 85)⟩,⟨(R u96 Z1587 96),(R Z2645 u123 123),(R Z4025 u84 84),(R u96 Z1587 96)⟩⟩,⟨⟨Z379,(R u101 Z1936 101),(R u121 Z3144 121),Z4155⟩,⟨Z751,Z2205,Z3658,Z751⟩,⟨(R u85 Z1112 85),Z2424,Z3962,(R u85 Z1112 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),(R Z4046 u90 90),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1799,Z2837,(R Z4101 u63 63)⟩,⟨(R u12 Z473 12),Z2028,Z3318,(R u12 Z473 12)⟩,⟨(R u96 Z817 96),(R u101 Z2311 101),Z3782,(R u96 Z817 96)⟩,⟨(R u121 Z1280 121),(R Z2484 u128 128),Z3992,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1844 u44 44),Z2885,Z4119⟩,⟨(R (R Z559 u76 76) u91 91),Z2059,Z3436,(R (R Z559 u76 76) u91 91)⟩,⟨(R (R Z933 u84 84) u90 90),Z2358,Z3896,(R (R Z933 u84 84) u90 90)⟩,⟨Z1519,Z2591,Z4009,Z1519⟩⟩,⟨⟨Z287,(R u101 Z1892 101),(R u124 (R u121 Z2975 121) 124),Z4139⟩,⟨Z671,Z2154,Z3564,Z671⟩,⟨(R u85 Z1066 85),Z2382,Z3947,(R u85 Z1066 85)⟩,⟨Z1599,Z2660,(R Z4032 u84 84),Z1599⟩⟩,⟨⟨Z403,(R u101 Z1941 101),(R (R Z3179 u58 58) u61 61),Z4163⟩,⟨Z773,(R Z2220 u123 123),Z3708,Z773⟩,⟨(R u85 Z1159 85),Z2428,Z3968,(R u85 Z1159 85)⟩,⟨Z1726,Z2753,Z4080,Z1726⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1809,Z2841,Z4105⟩,⟨Z492,Z2042,Z3327,Z492⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z2322 101),Z3828,(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u121 Z2516 121),Z3996,(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u12 Z155 12),Z1850,(R Z2909 u128 128),(R Z4124 u43 43)⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u121 Z2100 121),Z3456,(R (R (R u12 Z590 12) u28 28) u44 44)⟩,⟨Z981,Z2365,Z3904,Z981⟩,⟨(R u96 Z1540 96),Z2623,(R Z4015 u63 63),(R u96 Z1540 96)⟩⟩,⟨⟨Z331,(R u101 Z1898 101),(R u124 (R u92 Z3093 92) 124),Z4144⟩,⟨Z719,Z2165,Z3570,Z719⟩,⟨(R u21 Z1083 21),Z2411,(R Z3951 u43 43),(R u21 Z1083 21)⟩,⟨(R u96 (R u92 Z1644 92) 96),(R u124 Z2675 124),(R Z4038 u90 90),(R u96 (R u92 Z1644 92) 96)⟩⟩,⟨⟨(R u65 Z437 65),(R u101 Z1986 101),(R Z3184 u58 58),(R u65 Z437 65)⟩,⟨(R u12 Z778 12),Z2251,Z3715,(R u12 Z778 12)⟩,⟨(R u85 Z1170 85),Z2435,Z3972,(R u85 Z1170 85)⟩,⟨Z1752,Z2792,(R Z4084 u43 43),Z1752⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1814,Z2855,Z4110⟩,⟨Z512,Z2050,Z3335,Z512⟩,⟨(R u85 (R u65 Z873 65) 85),Z2332,Z3832,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1484 85),(R (R Z2563 u49 49) u58 58),Z4000,(R u85 Z1484 85)⟩⟩,⟨⟨Z160,Z1868,(R u121 Z2932 121),(R Z4128 u43 43)⟩,⟨Z647,Z2117,Z3509,Z647⟩,⟨(R Z1013 u28 28),Z2369,Z3910,(R Z1013 u28 28)⟩,⟨Z1553,Z2639,(R Z4021 u84 84),Z1553⟩⟩,⟨⟨Z346,(R u37 Z1915 37),(R u121 Z3132 121),(R Z4149 u51 51)⟩,⟨Z724,Z2169,Z3651,Z724⟩,⟨(R u85 Z1107 85),Z2415,Z3955,(R u85 Z1107 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u124 Z2687 124),(R Z4042 u90 90),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u65 Z446 65),(R u101 Z1996 101),(R Z3208 u128 128),(R u65 Z446 65)⟩,⟨(R u12 Z790 12),(R u124 Z2257 124),Z3760,(R u12 Z790 12)⟩,⟨Z1189,(R Z2458 u44 44),Z3977,Z1189⟩,⟨Z1758,Z2797,Z4088,Z1758⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
