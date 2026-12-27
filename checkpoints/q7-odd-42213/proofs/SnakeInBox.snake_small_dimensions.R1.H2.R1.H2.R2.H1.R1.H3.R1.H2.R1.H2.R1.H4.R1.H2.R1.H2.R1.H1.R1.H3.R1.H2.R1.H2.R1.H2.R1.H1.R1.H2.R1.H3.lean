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
private def s2569906 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126459138850916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819325083) (lf 1843297) (lf 3178789)) (node (lf 10403094675) (lf 1630279) (lf 16175145161) (lf 3457383)) (node (lf 122606352326799) (lf 1712209) (lf 1085498367919587536) (lf 138548935098396)) (node (lf 1532079) (lf 14967070875) (lf 8523833435) (lf 14227767348))) (node (node (node (lf 10000343173) (lf 138554572243056) (lf 10000343173) (lf 10000343173)) (lf 12684992669) (lf 1876069) (lf 3473717)) (node (lf 117108525670547) (lf 99135754491495030974873608) (lf 68727060930605) (lf 3473779)) (node (lf 10805829777) (lf 132506252353681) (lf 811059) (lf 131951999451166)) (node (lf 8707709976289488437388) (lf 139103322218715) (lf 114852565098911132447113276) (lf 15033172035))) (node (node (lf 13355901063) (lf 1144019321196232862) (lf 108203214782563847118798918) (lf 3227975)) (node (lf 1543675913) (lf 1794255) (lf 1957999) (lf 3441023)) (node (lf 29140078370853) (lf 121510330671253) (lf 8389566565) (lf 15033172003)) (node (lf 62125695639569) (lf 8265136760400524181660) (lf 1148555360443678942) (lf 123158724870216))) (node (node (lf 918828891648401540) (lf 1859779) (lf 57731273498665) (lf 3178845)) (node (lf 33537319477275) (lf 15906480269) (lf 8855513644349823500462) (lf 86871887822876)) (node (lf 6912532487) (lf 5839167561) (lf 7986798679) (lf 548904)) (node (lf 11363716799950764785700) (lf 123710025162959) (lf 3350935) (lf 139652204838996)))) (node (node (node (node (lf 1597573) (lf 138553766936676) (lf 1597573) (lf 1597573)) (lf 1548349) (lf 123710025212065) (lf 3457321)) (node (lf 12013723795) (lf 118211393167559) (lf 909419) (lf 3309933)) (node (lf 8191210140627843104910) (lf 62128917192777) (lf 1085497268139327664) (lf 10603528222)) (node (lf 1053944579064430754) (lf 1810525) (lf 16980599003) (lf 15435874356))) (node (node (lf 11074183301) (lf 1135011022429847708) (lf 107598678076771388835266596) (lf 3408183)) (node (lf 188435) (lf 128107132035269) (lf 110016824868412175078228012) (lf 3449251)) (node (lf 15100813469) (lf 6107603027) (lf 2007267) (lf 1335336)) (node (lf 7449485359) (lf 139103053766813) (lf 1139548161054703804) (lf 15435874371))) (node (node (lf 22541129293829) (lf 1548465) (lf 108203214782563297027211302) (lf 3539273)) (node (lf 1269787) (lf 1053962173398220994) (lf 69826572574799) (lf 10939924496)) (node (lf 55528088969221) (lf 1098995421161226388) (lf 7852564533) (lf 15435874339)) (node (lf 16174686381) (lf 53332690034719) (lf 1148553160883421374) (lf 15772221512))) (node (node (lf 113810124972175) (lf 97926090784102505085681668) (lf 62129454227529) (lf 3408225)) (node (lf 103914386186389) (lf 6375989319) (lf 70926084202605) (lf 10469408796)) (node (lf 57727112241161) (lf 712777) (lf 2023655) (lf 14362001448)) (node (lf 4228177943) (lf 123710025097375) (lf 3383707) (lf 14362173526)))) (node (node (node (node (lf 1335443) (lf 138553901154406) (lf 1335443) (lf 1335443)) (lf 68723570810925) (lf 1013431976714698912) (lf 3244331)) (node (lf 1220629) (lf 127007083520135) (lf 1958123) (lf 3408241)) (node (lf 18144022470673) (lf 132505178595529) (lf 958515) (lf 109961766567966)) (node (lf 4094009381) (lf 68725987057749) (lf 9372081034554964132026) (lf 16912449588))) (node (node (lf 2617434119) (lf 8523341871) (lf 128108474179749) (lf 3522871)) (node (lf 5838659603) (lf 1044949476249747592) (lf 139104396091597) (lf 3391869)) (node (lf 319523) (lf 14698586323) (lf 2023651) (lf 1335363)) (node (lf 16040468655) (lf 139103322218701) (lf 1139544861982818492) (lf 16107044931))) (node (node (lf 4899282953) (lf 1597507) (lf 131407143297191) (lf 3293515)) (node (lf 87421711769747) (lf 7315497029) (lf 110621361574202983892762670) (lf 13087408144)) (node (lf 125355399856260) (lf 103367511432038389123694614) (lf 2007253) (lf 1925283)) (node (lf 434227) (lf 69825364451415) (lf 70927023743073) (lf 117661971955796))) (node (node (lf 82209907429036952849055752) (lf 117111478853765) (lf 15638257893) (lf 3375461)) (node (lf 6936696433977169445004) (lf 16040730831) (lf 70926084186161) (lf 116558702215196)) (node (lf 10920940892388331929608) (lf 794697) (lf 16577781975) (lf 876584)) (node (lf 1396180759026647062) (lf 140202699612319) (lf 3408153) (lf 139652339056726)))) (node (node (node (node (lf 1409359877) (lf 16912449643) (lf 1409359877) (lf 1409359877)) (lf 11658900734477227884572) (lf 6913040483) (lf 3178801)) (node (lf 3556941829) (lf 8486430125394151096454) (lf 68727060930661) (lf 3539313)) (node (lf 2214830097) (lf 132506252353741) (lf 1007715) (lf 125354929586206)) (node (lf 12684992677) (lf 68725718556749) (lf 114852675792889672658419804) (lf 14227767363))) (node (node (lf 11208302727) (lf 12819226783) (lf 9003056068993060733092) (lf 3178821)) (node (lf 118208171532423) (lf 1679555) (lf 139104127393965) (lf 3539325)) (node (lf 1368227) (lf 1744981) (lf 2056403) (lf 14227767331)) (node (lf 16040452239) (lf 121510330736797) (lf 115457138711704186634616894) (lf 17046683715))) (node (node (lf 109960357789828) (lf 811075) (lf 9076870067985174806694) (lf 3490135)) (node (lf 981886983952629915) (lf 14832738501) (lf 140203907735727) (lf 123154966773776)) (node (lf 2751782919) (lf 1108007568553951382) (lf 2023543) (lf 16912769148)) (node (lf 3959840787) (lf 105784551419033653416149022) (lf 3227907) (lf 14227955796))) (node (node (lf 7674638256168252833928) (lf 7822338331541218279556) (lf 15638257865) (lf 3539301)) (node (lf 86441664369572614550765582) (lf 13893165199) (lf 111225898279995991998988336) (lf 126454307012636)) (node (lf 1417379) (lf 16846135515) (lf 2056315) (lf 17046683688)) (node (lf 4094124083) (lf 140202699514015) (lf 3440925) (lf 15772418144))))) (node (node (node (node (node (lf 1106053) (lf 15301697636) (lf 1106053) (lf 1106053)) (lf 12550824091) (lf 53332690051153) (lf 3375401)) (node (lf 12013707411) (lf 56630687899719) (lf 1080992019110461640) (lf 3506535)) (node (lf 105014032031895) (lf 62127843434569) (lf 1085498367919587504) (lf 139648446742556)) (node (lf 1925295) (lf 14698569883) (lf 8523833403) (lf 14362001460))) (node (node (node (lf 13221568645) (lf 139654083887216) (lf 13221568645) (lf 13221568645)) (lf 16980091053) (lf 107598678076773038304280644) (lf 3506485)) (node (lf 117108525670533) (lf 128106595147973) (lf 68726792429645) (lf 3506547)) (node (lf 15100813471) (lf 8855446076609906966728) (lf 111830139851395718072385586) (lf 138549069316126)) (node (lf 1433647) (lf 123709890977949) (lf 114852675792886373586534460) (lf 15033983072))) (node (node (lf 13356032135) (lf 1564861) (lf 108203214782563847118798886) (lf 3293511)) (node (lf 270359) (lf 1925327) (lf 69826572574823) (lf 3473791)) (node (lf 55528357437477) (lf 1098999269653364932) (lf 8389566549) (lf 15033720928)) (node (lf 11216124826914795126800) (lf 9298167940976811278492) (lf 1148555360443678910) (lf 125357748158536))) (node (node (lf 918828892453707908) (lf 1613893) (lf 62129454243913) (lf 3211615)) (node (lf 51131384569883) (lf 8707854109071898083468) (lf 9372026984762365821102) (lf 10469269532)) (node (lf 95668720124038) (lf 712789) (lf 974951) (lf 1597480)) (node (lf 11363716799950764785684) (lf 140202833862871) (lf 3416479) (lf 123159664394326)))) (node (node (node (node (lf 1204359) (lf 139653278580836) (lf 1204359) (lf 1204359)) (lf 33539064504349) (lf 123709958095056) (lf 3522857)) (node (lf 12013756563) (lf 127007486189767) (lf 876643) (lf 3285391)) (node (lf 8191210140627843072142) (lf 62127843385361) (lf 974965) (lf 10603626526)) (node (lf 1417261) (lf 68725718605909) (lf 16980598971) (lf 876596))) (node (node (lf 13221666949) (lf 1564735) (lf 107598678076773038304034852) (lf 3424567)) (node (lf 253975) (lf 1044949476249747652) (lf 139104396091621) (lf 3187075)) (node (lf 15100813457) (lf 5704933395) (lf 2007251) (lf 426019)) (node (lf 7449468967) (lf 123709890928845) (lf 1139548161054572732) (lf 15436636262))) (node (node (lf 2751537157) (lf 1548449) (lf 131407277777123) (lf 3162443)) (node (lf 17044376608787) (lf 1679437) (lf 69826572574767) (lf 9664004112)) (node (lf 55528894341157) (lf 9003002017000365523092) (lf 7852433461) (lf 15436374118)) (node (lf 16174686353) (lf 69825498701903) (lf 9408965512754617893054) (lf 131954818023496))) (node (node (lf 113810124955783) (lf 117111747322053) (lf 62129454227497) (lf 3490145)) (node (lf 121508719730843) (lf 7449731143) (lf 62129856946225) (lf 10469531676)) (node (lf 26940786647049) (lf 6510256201) (lf 2023639) (lf 15033172008)) (node (lf 1396149972701069334) (lf 140202833862815) (lf 3457297) (lf 15772336214)))) (node (node (node (node (lf 1597587) (lf 139653412798566) (lf 1597587) (lf 1597587)) (lf 68723570810909) (lf 123709957996704) (lf 3260715)) (node (lf 3556941843) (lf 127008023109831) (lf 1925347) (lf 3441009)) (node (lf 2214846481) (lf 132506252353743) (lf 1007735) (lf 116558836432926)) (node (lf 7315365933) (lf 53332555767837) (lf 2072701) (lf 17046683700))) (node (node (lf 4764917767) (lf 8523341855) (lf 9003074085041039229124) (lf 3178813)) (node (lf 5838725143) (lf 1044949476249731208) (lf 139104396091565) (lf 3416479)) (node (lf 417827) (lf 14295916691) (lf 2023635) (lf 1597603)) (node (lf 12819226791) (lf 123709890863261) (lf 2089087) (lf 16107724912))) (node (node (lf 110510650499207) (lf 565315) (lf 9076870068535266394310) (lf 3391829)) (node (lf 120407194837147) (lf 14027432133) (lf 140203907735783) (lf 109960827043856)) (node (lf 1368103) (lf 122609976533143) (lf 16980549861) (lf 16107044899)) (node (lf 3959857203) (lf 69825364418639) (lf 70926889525345) (lf 123159530176596))) (node (node (lf 7674638247921714299016) (lf 125908377247941) (lf 128108608659657) (lf 3391845)) (node (lf 8117414157133615890572) (lf 14027448463) (lf 111225898279995991999184976) (lf 117658213859356)) (node (lf 10920940892388331913224) (lf 1549291054145634376) (lf 2023657) (lf 1925160)) (node (lf 1396180759831953430) (lf 140202699579599) (lf 3473689) (lf 125359358771296)))) (node (node (node (node (lf 4630585349) (lf 16913358972) (lf 4630585349) (lf 4630585349)) (lf 12685107357) (lf 106993846205060452603936802) (lf 3375413)) (node (lf 5704687637) (lf 8486466157489704943750) (lf 62129722662989) (lf 3359091)) (node (lf 6509830173) (lf 123709085556881) (lf 1007699) (lf 126454441230366)) (node (lf 15906218149) (lf 68725718556701) (lf 114852675792889672658419772) (lf 14228676692))) (node (node (lf 13355786375) (lf 17114325167) (lf 9003074083391570215076) (lf 3227973)) (node (lf 86871553228934) (lf 1794253) (lf 8855504637150434525356) (lf 3359103)) (node (lf 1466531) (lf 51132995510293) (lf 1859795) (lf 14228414548)) (node (lf 1450033) (lf 139103053717661) (lf 115457138711704186097745982) (lf 17047249022))) (node (node (lf 1155085) (lf 1614019) (lf 1908841) (lf 3539287)) (node (lf 981886983818403986) (lf 15906480325) (lf 140203773452495) (lf 125353990062096)) (node (lf 6912548903) (lf 1108003719927611542) (lf 8523800679) (lf 17046683683)) (node (lf 102266595197074) (lf 123710025195735) (lf 3252619) (lf 15772319828))) (node (node (lf 1543675923) (lf 8412634141899923931268) (lf 16175145189) (lf 3359079)) (node (lf 88521357615255) (lf 16040845519) (lf 111225898279995991730552880) (lf 10469859356)) (node (lf 1532077) (lf 14832853147) (lf 8523849851) (lf 548916)) (node (lf 8254873627) (lf 8265145767599913156766) (lf 3490077) (lf 131956428636256))))) (node (node (node (node (node (lf 1204357) (lf 15772450916) (lf 1204357) (lf 1204357)) (lf 16845856923) (lf 6510321745) (lf 3408169)) (node (lf 14161191059) (lf 56629748359175) (lf 1925227) (lf 3539303)) (node (lf 122606218076311) (lf 62128917192783) (lf 1085498367919390896) (lf 10603487262)) (node (lf 1532067) (lf 16846119067) (lf 8255135803) (lf 15033172020))) (node (node (node (lf 11074117765) (lf 139654889193596) (lf 11074117765) (lf 11074117765)) (lf 16980091037) (lf 107598678076773038304280612) (lf 3522869)) (node (lf 85771907383428) (lf 128107132035271) (lf 68726792429613) (lf 3539315)) (node (lf 10805813393) (lf 8855378520966094717072) (lf 2023669) (lf 139648580960286)) (node (lf 3288719399) (lf 139103053766869) (lf 139104127525053) (lf 15301640259))) (node (node (lf 1122313) (lf 1564849) (lf 108203214755541699262988326) (lf 3375433)) (node (lf 188425) (lf 1794243) (lf 62129856897103) (lf 3539327)) (node (lf 29139809902597) (lf 990909030104334484) (lf 8389566517) (lf 15301640227)) (node (lf 11879702673) (lf 1826911) (lf 1148555360443547838) (lf 126457259802696))) (node (node (lf 25840603766799) (lf 55531042054213) (lf 62129454243881) (lf 3318163)) (node (lf 85837127663781805736280084) (lf 1695823) (lf 9372022478413690945710) (lf 10940022812)) (node (lf 26940786663461) (lf 6510272585) (lf 974935) (lf 13422362664)) (node (lf 11363716796102272647188) (lf 123710025162911) (lf 3514795) (lf 125358687682646)))) (node (node (node (node (lf 1335431) (lf 15772467302) (lf 1335431) (lf 1335431)) (lf 68723570860085) (lf 1013431976714698912) (lf 3162411)) (node (lf 14161240211) (lf 127008023060679) (lf 1007723) (lf 3342703)) (node (lf 1318945) (lf 62128917192721) (lf 1007733) (lf 10603749406)) (node (lf 4094042157) (lf 68725718605853) (lf 17114816731) (lf 1925172))) (node (node (lf 13221798021) (lf 4228341791) (lf 130307766132933) (lf 3473719)) (node (lf 188423) (lf 936859236700815496) (lf 132507057823949) (lf 3219847)) (node (lf 1335331) (lf 6107586579) (lf 2007219) (lf 1335348)) (node (lf 7449600047) (lf 139103322218709) (lf 1139548160517701820) (lf 1925187))) (node (node (lf 2751602697) (lf 1450145) (lf 131407277777095) (lf 3195211)) (node (lf 32437673631771) (lf 6241787981) (lf 69826438291535) (lf 9664102416)) (node (lf 88255274378863047984037892) (lf 1098999269653250196) (lf 2072821) (lf 1925155)) (node (lf 1080961229026328720) (lf 53332689936415) (lf 70927023841393) (lf 138551887888456))) (node (node (lf 113811198828687) (lf 125907840344261) (lf 57731139051561) (lf 3514795)) (node (lf 88521223348365) (lf 14027448519) (lf 70926084202545) (lf 13087506460)) (node (lf 10920940892388331929636) (lf 794709) (lf 17114783975) (lf 15301640232)) (node (lf 1396180759832051750) (lf 140202699612375) (lf 3391763) (lf 131955757547606)))) (node (node (node (node (lf 873787397950718084) (lf 16107044971) (lf 873787397950718084) (lf 873787397950718084)) (lf 68723570745373) (lf 123709823778976) (lf 3309867)) (node (lf 3557007381) (lf 127008023044231) (lf 2056427) (lf 3457393)) (node (lf 6509830175) (lf 123709085573265) (lf 974931) (lf 117658348077086)) (node (lf 11879686309) (lf 68725987057741) (lf 68727732019261) (lf 13422362691))) (node (node (lf 4765048839) (lf 12819325087) (lf 9003074085041039229092) (lf 3277117)) (node (lf 5838659591) (lf 12175328519692063703106) (lf 139104127590605) (lf 3441021)) (node (lf 811043) (lf 14698602707) (lf 2023603) (lf 13422362659)) (node (lf 16040452263) (lf 139103322218653) (lf 115457138711704186634747998) (lf 16912449603))) (node (node (lf 110510650499205) (lf 581699) (lf 9076870068535266394278) (lf 3490133)) (node (lf 837756402579759250) (lf 14832771277) (lf 132507192058063) (lf 116557896908816)) (node (lf 3154452519) (lf 1108007568553951430) (lf 16980549845) (lf 16107462768)) (node (lf 3557187603) (lf 69825364418591) (lf 3162371) (lf 125358553464916))) (node (node (lf 7674638256168252850316) (lf 117111747289221) (lf 16175145191) (lf 3424613)) (node (lf 1302559) (lf 14966972615) (lf 111225898279995991999184944) (lf 123155772080156)) (node (lf 10994736881380318609442) (lf 6241869851) (lf 2007273) (lf 16107044904)) (node (lf 11437512784544167936022) (lf 122609976598687) (lf 3490073) (lf 126458870415456)))) (node (node (node (node (lf 2483200005) (lf 17046683755) (lf 2483200005) (lf 2483200005)) (lf 16980091067) (lf 15504023779) (lf 3391797)) (node (lf 29139004465157) (lf 1646665) (lf 62129722662957) (lf 3391859)) (node (lf 10805829789) (lf 132506252353737) (lf 1007667) (lf 10604077086)) (node (lf 15906349229) (lf 105180088500219139439820828) (lf 114852675792889672658288700) (lf 14362001475))) (node (node (lf 13355835527) (lf 17114325151) (lf 9003074085041038983332) (lf 3293509)) (node (lf 117658348609682) (lf 1925325) (lf 9298240007368015970476) (lf 3383707)) (node (lf 1859747) (lf 102762974726246480931749908) (lf 9224480056518695862450) (lf 14362001443)) (node (lf 62125695688745) (lf 139103053652125) (lf 115457138711701987074490430) (lf 116561655005256))) (node (node (lf 86321394720901) (lf 1630403) (lf 62129454243941) (lf 3211609)) (node (lf 981886983952621714) (lf 13758931085) (lf 140203773452463) (lf 126453501706256)) (node (lf 56627600613383) (lf 1108007568553853078) (lf 8523800663) (lf 17046986878)) (node (lf 33538661720085) (lf 140202833862875) (lf 3293443) (lf 131955623329876))) (node (node (lf 82814444134824463330082835) (lf 8412670170696942895236) (lf 132506789388489) (lf 3408231)) (node (lf 105014166282395) (lf 14966972559) (lf 111225898279994892218925104) (lf 15771861020)) (node (lf 1925293) (lf 14967070931) (lf 8389615707) (lf 1597492)) (node (lf 12819341499) (lf 9371954918371161129118) (lf 3490079) (lf 138553498501216))))) (node (node (node (node (node (lf 1335429) (lf 131956697071716) (lf 1335429) (lf 1335429)) (lf 9224227824150620029082) (lf 106390194929471084095471648) (lf 3424553)) (node (lf 10403111059) (lf 98530627489893313900199942) (lf 893035) (lf 3178861)) (node (lf 7010483411371519295630) (lf 62128917192781) (lf 1085498367650955440) (lf 10940039198)) (node (lf 1925307) (lf 9224371956933029675162) (lf 17114833147) (lf 15301640244))) (node (node (lf 13221601413) (lf 139100905906333) (lf 107598678058756990325784612) (lf 3359031)) (node (lf 1237015) (lf 128106595147913) (lf 110016824881924623630434348) (lf 3252619)) (node (lf 123705863938193) (lf 1728595) (lf 2056437) (lf 327715)) (node (lf 4228259887) (lf 121510733455517) (lf 1139548161054703836) (lf 15302418532))) (node (node (lf 2751537159) (lf 1564833) (lf 108203214782563847118569510) (lf 3408201)) (node (lf 1261025489326342152) (lf 1925339) (lf 62129856897071) (lf 86871082516496)) (node (lf 55528894308389) (lf 1098999269653364884) (lf 7852564565) (lf 15302156388)) (node (lf 16174686383) (lf 69825498701915) (lf 1148555359906676926) (lf 13422649416))) (node (node (lf 43432789811215) (lf 55531042021381) (lf 57731273269289) (lf 3375457)) (node (lf 121506840682651) (lf 6376005711) (lf 1974385) (lf 10469310492)) (node (lf 22542605918217) (lf 794711) (lf 2089207) (lf 14227767336)) (node (lf 11363716799950764670996) (lf 140202833862863) (lf 3547567) (lf 126458199326806)))) (node (node (node (node (lf 1597575) (lf 131956831289446) (lf 1597575) (lf 1597575)) (lf 33538661785629) (lf 123709958095008) (lf 3195179)) (node (lf 7748434236364146507923) (lf 118210990497927) (lf 1941739) (lf 3375473)) (node (lf 2214846493) (lf 123709085573321) (lf 958563) (lf 13087522846)) (node (lf 7315267629) (lf 53332555767885) (lf 17114816699) (lf 16107044916))) (node (node (lf 4764803079) (lf 8523341883) (lf 130307766132901) (lf 3506487)) (node (lf 712727) (lf 1044945627757707400) (lf 132507057823917) (lf 3375485)) (node (lf 303139) (lf 14430150867) (lf 2056439) (lf 1597475)) (node (lf 11879702695) (lf 123709890928797) (lf 9335178535360133824700) (lf 1597547))) (node (node (lf 40134926016521) (lf 104466222547104) (lf 128108608413863) (lf 3244363)) (node (lf 50029859676187) (lf 6241755205) (lf 69826438291503) (lf 9664225296)) (node (lf 94569074278532) (lf 1761367) (lf 2007269) (lf 1335403)) (node (lf 1466419) (lf 69825498701855) (lf 70927023841377) (lf 139651399532616))) (node (node (lf 927837191354310790) (lf 125908377215173) (lf 62129453998121) (lf 3342691)) (node (lf 121506840682637) (lf 14966989007) (lf 62129856716849) (lf 109961632350236)) (node (lf 10920940888539839889416) (lf 696393) (lf 17114783959) (lf 15435874344)) (node (lf 1396180759832051734) (lf 122610245099679) (lf 3375385) (lf 138552827412566)))) (node (node (node (node (lf 1089541) (lf 16108052592) (lf 1089541) (lf 1089541)) (lf 11658617006051033448476) (lf 1859683) (lf 3326251)) (node (lf 5704491029) (lf 7896134315035445444742) (lf 1941613) (lf 3482023)) (node (lf 53328528793617) (lf 123709085556937) (lf 974899) (lf 123155906297886)) (node (lf 15906250925) (lf 68725987057693) (lf 68726792364093) (lf 13423370312))) (node (node (lf 10134560903) (lf 17114325179) (lf 8707908163813707907236) (lf 3547567)) (node (lf 118208171532435) (lf 1695949) (lf 139104127590573) (lf 3473789)) (node (lf 1351843) (lf 14430134419) (lf 2056419) (lf 13423108168)) (node (lf 16040583343) (lf 139103053717709) (lf 115457138711704186634747966) (lf 16913031292))) (node (node (lf 79174032212100) (lf 680003) (lf 9076843046387410583718) (lf 3539285)) (node (lf 981871590655615122) (lf 15906513101) (lf 140203907735759) (lf 117657408552976)) (node (lf 56628003282983) (lf 999917328870719638) (lf 16443547861) (lf 16912449571)) (node (lf 417811) (lf 69825364353055) (lf 3187075) (lf 126458065109076))) (node (node (lf 7674638256168252850312) (lf 125908377182341) (lf 132506789404873) (lf 3457381)) (node (lf 86441664369572614550798358) (lf 16040714439) (lf 111225344864161882050265136) (lf 125354795368476)) (node (lf 1433773) (lf 14967087323) (lf 16510779624) (lf 16912449576)) (node (lf 4228358203) (lf 140202699579551) (lf 3522841) (lf 15033262176)))) (node (node (node (node (lf 4630683653) (lf 17047576702) (lf 4630683653) (lf 4630683653)) (lf 139100906021021) (lf 8634112179769926238370) (lf 3424565)) (node (lf 46732801187861) (lf 40136939708425) (lf 68727060930637) (lf 3424627)) (node (lf 123705863954589) (lf 123709085524113) (lf 811091) (lf 15771877406)) (node (lf 15906218125) (lf 123709890978005) (lf 114852675792889672121417788) (lf 14362894422))) (node (node (lf 11208417415) (lf 140200551768223) (lf 1892455) (lf 3211591)) (node (lf 117658348609670) (lf 1695939) (lf 9298226494919463764140) (lf 3408255)) (node (lf 1351717) (lf 121510330785989) (lf 2007157) (lf 14362632278)) (node (lf 62125695672361) (lf 9298167940976811344076) (lf 115457101795695841518534718) (lf 117661166649416))) (node (node (lf 95118293082253) (lf 1728707) (lf 57731273498697) (lf 3227993)) (node (lf 1286173) (lf 15906611405) (lf 140203773255855) (lf 138548129792016)) (node (lf 6912598055) (lf 6510272597) (lf 1040503) (lf 426024)) (node (lf 11363464594523139899412) (lf 123710025195679) (lf 3326211) (lf 138552693194836))) (node (node (lf 10134659219) (lf 8412670172895966150788) (lf 15638241481) (lf 3424615)) (node (lf 105014166282391) (lf 16040714383) (lf 132507192107241) (lf 131951865233436)) (node (lf 1433763) (lf 16846151899) (lf 8389615675) (lf 13422362676)) (node (lf 12685107355) (lf 9371950412022486253726) (lf 3522847) (lf 139653010145376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8cc413c57b0b71 0x8ec0c448298abe 0x1acc3394237846e 0x16b2415c6910ce7) (w 0x78a2d6c5b10a4e 0x16c60e8854b0136 0x20b62b783f306a9 0x20a2417c6bd0c4d)) (q (w 0x1ac2418c3cf0b9e 0x14a421e48338d66 0x5540f64437886e 0x18440a681750462) (w 0x17642eb85db0c02 0x5362af80010baa 0x170221ec4c30b6d 0x9ea300c5330a72))) (q (q (w 0xd0c1a384ab0056 0xcc42aa85890b4e 0xfa41ef82c8906b 0xd342958344906f) (w 0xd3629c8346868b 0x7ba41cc5550b4e 0x20f6059883b83a2 0x155441fc5870b4d)) (q (w 0x210e2b783589083 0x1abc422c6bd0d75 0xd5c299835c908f 0xd761f0828906af) (w 0x1a42424c2710691 0x13cc2cc884b9066 0x213e04a81e2909b 0x1e4c41fc54d107d)))) (q (q (q (w 0x12ac3ea48518f22 0x169a429c7dd0fbe 0x48c39148558a5e 0x8e40c448578ffa) (w 0x161c2d54235846a 0x187c35485f890b3 0x216e356864c8bf3 0x1a6e2f4869b0a45)) (q (w 0x15da42ec54d0aed 0xfac207485f8aa2 0x11e42bb48618246 0x1aa430f48638ad2) (w 0xcbc1fb88428c3f 0x1e0c38587810f26 0x219e11e85c490cb 0x194a434c82f0c35))) (q (q (w 0x19b433546538d66 0x178c30e81e48cd7 0x21b6146835a90d7 0xd0a437c3e506b1) (w 0x161c2d4487184d6 0x21d6147835690e7 0xd1243bc6bd0d5d 0x189c0f6487984d6)) (q (w 0x79c28881de90f7 0x159c2b587f083bf 0x21f635e868e83cf 0x15343c8487f8cf6) (w 0x220e25585ac9103 0x19422f2c5e50bf5 0x5d415a86150cca 0x5d42f086168bf7))))) (q (q (q (q (w 0x2216295835a8c2f 0x109a443c23d0215 0x162c0c448898a42 0xeec2aa83469117) (w 0xabc16982b0911b 0x2246359861c911f 0x224e1de84b10b59 0x195632a866d0c45)) (q (w 0x16b244ac28f06b5 0x1af433d4897892e 0x111444dc6711133 0x185630a8174913b) (w 0x227e2aa83ad10b1 0x140243ec87d0d75 0xb6416448a185b6 0x104c20a82f506ee))) (q (q (w 0x48c1f588869147 0x1c1c3878014910f 0x58c0c081da8e0f 0x187c35a470f8272) (w 0x84c2ce81e30c3f 0x22962a28095072e 0x1672453c6a90d69 0x217c3de48a98c3e)) (q (w 0x1672455c44f0ad2 0x15a442f48ad872e 0x22ac14687d1115f 0x22ae227837106da) (w 0x22c630e86b30c09 0x10e2455c3671155 0x22a40f048b384de 0x22d62a28213072e)))) (q (q (q (w 0xd64015807f0029 0xde41bf8343068e 0x15a42bb48b7865e 0x22ee2c385c09173) (w 0x18ae36086a90c55 0x184445ec6a70bb1 0x66c25e48bf8002 0x181a460c4330872)) (q (w 0x5b4303c6930d52 0x445e864e9187 0x7440f048bd856a 0x231e25a8432918b) (w 0x622464c1d103d9 0x109a10fc21f044e 0x17842ef4227828e 0x178633686588bbf))) (q (q (w 0x14f232cc14702d9 0x4fc0f248cb8b12 0x51c2368426919b 0x6be0d78162919f) (w 0x149c2e181b302c5 0x6ce2bb80430272 0x15da0b1c13902c5 0x7440f248d18a9e)) (q (w 0x141c0cb850091a7 0x113c22881b291ab 0x159441e41b38ad2 0x140446a84be88a3) (w 0x163e2c78188897f 0x1ba22fbc5e70bed 0x17640004097812e 0x17a443d45d98bb6)))))) (q (q (q (q (q (w 0x20f62a784328bb7 0x1f2a387c70f0a79 0x182a43dc7c30932 0x179c318460b8bce) (w 0x234a46cc1ed11af 0x179c31248d38136 0x22fe45f81748bcf 0x7b2308c61102e9)) (q (w 0x11b440348db8a42 0x193e32782b491bb 0x181234ac6970d29 0x26c0f248df8ce6) (w 0x26c04b48e18a96 0x22e04581da812f 0x238e2af80ab03e5 0x17562eb85d50001))) (q (q (w 0x20222ebc23311c5 0x238e2a78881028e 0x163a304c6970c11 0x4cc470458f892a) (w 0x161c2e148e5825e 0x6be09c81ae91cf 0x7ae0f9851703d5 0xd1a0f9c1d103e1)) (q (w 0x5ba474c0910712 0x7c2475c14708da 0x16722f4c5e90c4e 0x23be0f188ed8a3a) (w 0x178e2f1861d0d62 0x23aa30ec2770689 0x1af430146b180a2 0x1662313c62711e3)))) (q (q (q (w 0xcbc1ac48f38932 0x814101853c91eb 0x1284108859a91ef 0xad442d866291f3) (w 0x16d443e84f48cc7 0x23ee26581bd10b7 0x23f63c083630f05 0x1f8247fc86903c5)) (q (w 0x1fc442f890186c6 0x1f82481c569051a 0x15dc2a8890586de 0x6cc48187cf0ad2) (w 0xb6c21a41b3889e 0x98c1a2444f8872 0x241e305816c9207 0x19c2484c32f0691))) (q (q (w 0x148421246bd8d7a 0x19d4486c1e51217 0x1ad431b86a90c4a 0xcec0f246258d72) (w 0x1664212842b0a42 0x1514357861b0ce2 0xcee24c846b028e 0x243e237805102e1)) (q (w 0x17ea488c4c30b69 0x1aea489c0cd019e 0x21f427d46bb8d7a 0x1b0235ec5cd0b6a) (w 0x107422b49158d52 0x19d248bc56908e2 0xf841aa48a7914e 0xcd41ed83549233))))) (q (q (q (q (w 0x247619b835a9237 0x1b4a48fc3e30b89 0x23f2490c051009a 0x24961a789238aa2) (w 0x249e10d82210311 0x1e3a494c3eb0b89 0x21dc33d492b88f6 0x106424c84430b36)) (q (w 0x133c2fd48778a82 0x1aa4349492d899a 0x1a4e221867f09ea 0x15ec26185cd10ed) (w 0x12642e6869290ef 0x20a2497c4190986 0x14740fa493187aa 0x1a5c360862d0b7e))) (q (q (w 0x24ce33f86810d52 0x7d249ac82b09e9 0x110c31b85210c62 0xf5449889330d8a) (w 0x10520fac2330166 0x24ce1d88631862e 0x109233ac6a90ce9 0x12940a185a1114e)) (q (w 0x120440b49378a82 0x125c2d449398f92 0x245648a867e9277 0x1c2a35ec57b0d79) (w 0x20de3be878d106e 0x104a340c6970d01 0x85449b493d87ca 0xc4c1f08412926f)))) (q (q (q (w 0xf6c1d1840e927f 0x19ee478867a9283 0x23c63de84810fb9 0x166a032c0651225) (w 0x195419e49138932 0x19de34b86768cab 0x16a24a1c3890689 0x130c3eb49458956)) (q (w 0xec22b49478fba 0x166442584fc9293 0x253629b85c29297 0x24a7c2d70829) (w 0x17344a545df8bbe 0xf8c1ab494b8af6 0x130c2e681f492a3 0x254e1cd859c83eb))) (q (q (w 0x110a4aac4c10b85 0xf8c42149578832 0x256e26184f492b3 0x20824aec58f0b85) (w 0x1b724afc6df0382 0x1f724b0c80f0382 0x1b4a4b1c6d50382 0x1b6a4b2c7cb0382)) (q (w 0x2f24b3c8070382 0x7d205ec0bf0016 0x1aa433f40bf8aca 0x19fe1d6834683eb) (w 0x25a6111821d0311 0x125c09f805b0341 0x17fe31b85fe80b7 0x163a31bc42d0b4d))))))) (q (q (q (q (q (q (w 0x163e2e485c509b2 0x15e40f7822b0b89 0x14dc21d496b8a3a 0x17224b7c5a712db) (w 0x76a2e3c5c70a5e 0x12542c841db8276 0x139624884e48b23 0x138214dc25d0535)) (q (w 0x97414c44e18922 0x107e130841e8533 0x9fa14bc25d052d 0x96c13c427f84b6) (w 0x9ee12d827a84f3 0x138a13ec25b04f9 0x123c25d44e38922 0x12f624784bc8977))) (q (q (w 0x5420a7c137029d 0x15ac42f4151826e 0x238e2a688e28b93 0x12a2045c2030115) (w 0x121c2534203890e 0xa1e12a8286894f 0x1342134c25304d1 0x122c20d44a98912)) (q (w 0x13462a588d28837 0x233a459c5571165 0x154c4b748cf8a92 0x228e12d88a291a7) (w 0x24ba312c5490c49 0x117443b492f88ba 0x20d6162883490ef 0x24b245bc2c5116d)))) (q (q (q (w 0x144c4b5492d8912 0x536097814c92d7 0x1f2000c5dd0001 0x18340ba407d8bda) (w 0x17b630781748bbb 0xad20bac61302e9 0x193415a460d8c96 0xad632882b48c1f)) (q (w 0x148a20dc66f0835 0x1a7c29146138d3a 0x193635285228c97 0x148a328c6a30a45) (w 0x1acc03e45238d42 0x184e359861280fb 0x192a2f5c6970bd5 0x19b42fa464b8d52))) (q (q (w 0x17f633685fc8beb 0x18322eec6ab0bb9 0x1ab42f6460d8d56 0x183e356860e8bdb) (w 0x190231dc6a70c75 0x1a9c32f46418d4e 0x5d634581748cbf 0x190a31ec6650c79)) (q (w 0x199400046438cca 0xad633282b48003 0x5215fc2bf0029 0x96c00a425f84be) (w 0x1996397801484b7 0x52336c7af0029 0x97400a425184a2 0x986130801484bb))))) (q (q (q (q (w 0x5215cc2b90029 0x1d8c00a42c5858a 0x1a2e3d380148cdf 0x5234bc7970029) (w 0x1edc00a469d8f36 0x1a863dd80148d3f 0x52351c7b30029 0x1eac00a46a58f3e)) (q (w 0x1aa63d180148d4f 0x52355c77d0029 0x1bb400a46ad8da2 0x4e00982c8802b) (w 0xb22359c7330591 0x3c16440098012 0xb263a886b2801f 0x22a20fc13d083d))) (q (q (w 0x4b4332408b8276 0x19963a7866c825b 0x982128c73104a1 0x4d420d4261827a) (w 0x19b6394866e8837 0x1a5a337c7470d15 0x1cec34e468b8e6e 0x1a763ac869e8d2f)) (q (w 0x1a8a34fc75d0d41 0x1cfc35246a18eaa 0x1a963a586a68d47 0x1aaa353c7430d51) (w 0x1b2435646a98e5a 0x5637280148d57 0x21da356c55b125d 0xaec41a46b38ab6)))) (q (q (q (w 0x1b4629788b68d93 0x10aa376c1471219 0x22240f0472f828e 0x9c412f4733828e) (w 0xeb41a383450666 0x74c45f474b8aaa 0x78c0a2876383aa 0x9bc159477d83be)) (q (w 0x1cca3cbc31d08fa 0x1cce2a488910ce6 0x179c33a890b03c1 0x12642cd86b90d6a) (w 0x1e6e2a2814708d6 0x7ba3cfc5411225 0xf9c00747a391ae 0x6742d547a787ba))) (q (q (w 0x14e43d7c4bb0f57 0x15541a3834505b6 0x16623d9c3ad1072 0x20cc07b879f01c6) (w 0x24c436286bf0bfe 0x12642bd83d50466 0x63c16885fa81c7 0x1ede2128427090e)) (q (w 0x1eee3c784c30f11 0x38a3d7c7af0b4d 0x19407c40e38a82 0x19607c806701ee) (w 0x5cc033c60709f9 0x3e60e0804d061a 0x181e31086770849 0x1e6c0f088358a32)))))) (q (q (q (q (q (w 0x12640a3854908d6 0x9a23cdc79b0a3a 0x14642cc48778c72 0x15043398833084a) (w 0xcac19488bc9113 0x16ac0cb888a916f 0x57445f488b8b5a 0x161c2e248bd82ae)) (q (w 0x243605485d89217 0x1064261815b0885 0x24be24d84f29227 0x255a498c53906b5) (w 0x4bc0b6496f82b6 0x2dc04749718262 0x1a24101408f866e 0x75c0f74203856a))) (q (q (w 0xfdc48546898152 0x15bc48549738ade 0x25de1fb823d12eb 0x1112031c2dd00c5) (w 0xf3c2de497982b6 0x157c489497b8466 0x25f616f85aa9227 0x21c24bfc2891059)) (q (w 0x14740f64981876e 0x26160ac81f09307 0x207c004800f0d3d 0x17402a8078930f) (w 0x1064261844080ab 0x4d4212874480bb 0x2b44864989825e 0x262e05581ee921b)))) (q (q (q (w 0x3da43ac0b910e9 0x1264211498d8bfe 0x9643d287b5131f 0x18cc10b499184a6) (w 0x18ce0488346842f 0x16624c9c22b049d 0x2e444a448d891a 0x26562bf859c912b)) (q (w 0x265e3068687094d 0x265a4ccc04b02dd 0x177430c4997890e 0xa341aa41c38386) (w 0x129a4cdc5710c33 0x122c21244a7831e 0x1236243848c933b 0x267e098812f02dd))) (q (q (w 0x255a019c0330889 0xca4d0c1a9034a 0xfdc39140318062 0x134c2834033904a) (w 0x269620c84229347 0x26724d3c05102dd 0xb412d499d890e 0x7600e816e9353)) (q (w 0x24009800f0cdd 0x52402581729357 0x21b6197886c935b 0x26a24d7c60902e1) (w 0xf141ab49a9826e 0x219a4d8c0a70502 0x219e41287230066 0x7c22c1c5830b6d))))) (q (q (q (q (w 0xb641e149b38156 0x4c12e49b58692 0x163c0e4824e936f 0x1a8a4dcc23d023a) (w 0x1fac0098009001e 0x16f428985ba9377 0x25ba2dec9150b77 0x19ec0b849bd8ac6)) (q (w 0x109428c85a0937f 0x71c11b895c9383 0x8f42e3495d8392 0x109c46f816e9387) (w 0x5ba4e2c41902b6 0xbac22249c782b6 0x158c20c846112de 0xcbc4cd42eb82b6))) (q (q (w 0x272631588309337 0xb6413d49cb8bae 0x16a24e6c3470692 0x10405d49cf8b16) (w 0x3c4d449d186aa 0x274e004827a9353 0x27561a3834905b2 0xad24ebc8d70d09)) (q (w 0x193a15ac3cb078e 0x180a4ecc3cb078e 0x237c21345db8bb6 0x237e0978135133e) (w 0x261e40f8013130d 0x276e3f083f70e25 0x1c424eec32f068d 0x11124efc7cf07ee)))) (q (q (q (w 0x10642b1815b137e 0x17d406349e188c2 0x23724f2c62f13c7 0xbb419148dd88de) (w 0x7240e3818893cf 0x12542e0881e8393 0xa3c4db49e98922 0x3c35049b78512)) (q (w 0xd524f5c8170026 0xaba4f6c28907ea 0xb224f7c88f04fe 0x98412e813b1196) (w 0x114c0da81629197 0x7044f049f188ae 0x27ce249841e93c3 0x8e15880230555))) (q (q (w 0x13824fac27f0555 0x25d445d89f7836e 0x25f64be887293f3 0x24ea421c9d11085) (w 0x275c0f5493b8412 0x255c0b284f493a3 0x97a4fdc695084a 0x159c2bb49fd866e)) (q (w 0x280614082b093ff 0x5ba501c0ab0e29 0xb6c13d4a058c4e 0xd601a8286940f) (w 0x4486816103e1 0xd52504c6150c22 0x158c5044a0b87da 0x283626084429413)))))))) (q (q (q (q (q (q (q (w 0x16cc22981b308a9 0xbdc14c41b38ace 0x972508c44d141f 0xeac1cf807f0012) (w 0x284e02083430692 0x10417a8353052d 0xd4e1878412852f 0x15ec4264a1587d2)) (q (w 0x216a50bc5cd0986 0x156c26185cd0af6 0x159c27085c290b7 0x2cc2e680e29433) (w 0x286e17a829a81c7 0xd1250ec5510691 0x12ac2d34a1f875a 0x288e21687ae9443))) (q (q (w 0x2572512c69509f5 0x17024aec56d09a6 0xe44a44a279422 0xbdc22684e09293) (w 0x28ae18684fc9453 0x28b61ac82f50531 0x1152517c4c30b75 0x20f2455c4531156)) (q (w 0xd6a518c471083a 0xeec42c4a33865e 0x10744554a35844a 0x244251bc56908e2) (w 0x15044c749118ab6 0x21f4279498f8832 0xd0a43ec4c31222 0x159c4854a39865e)))) (q (q (q (w 0x28f606480e49477 0x16b251fc26f0685 0xc742844a41875a 0x291648a85b69487) (w 0x291e20c845d0849 0x7b2524c31d0825 0xd62525c1310266 0x15ac1c08383010e)) (q (w 0x293e1b687a0949b 0xac1a34a51881e 0x29562a88a538686 0x2ec07d8a510f32) (w 0xe0c526825106b2 0x29362b5837b0702 0x29461c0837b081d 0x94252bc3630f31))) (q (q (w 0x154452a83470102 0x1e8252cc37b0706 0x130451b4a5b86ce 0x1e7452c8a56946f) (w 0x6e40854a4d949a 0xc742054a598b8e 0x28c138834494bb 0x8f4055870c94bf)) (q (w 0x1ee42b785c512d6 0x1b4085496b8af6 0x26364c6865a80db 0xd42530c27713a5) (w 0x263612b8255131a 0x942531c3e70b8d 0xc4c532c0130012 0x104c179810a94cf))))) (q (q (q (q (w 0x29a604f81e285e7 0x53a535c57106b5 0x8942d64a6d8336 0x96412a897894df) (w 0x29c611285aa92f3 0xd22533c31914cd 0xfa40364a7384de 0x135c1fc85c680db)) (q (w 0x15541dd85ae94eb 0x27d601189f494ef 0x154c2c382230b51 0xedc2d54a79896e) (w 0x36406b801303fe 0x8dc4ba83f707e6 0x1cc42c38a79146a 0x94253dc5570f5a))) (q (q (w 0x196a53ec0810146 0x155433f47a38f46 0xfa416b8a6094ff 0x103c20a874b143e) (w 0x37406d811f14fa 0x14e42d585a703fe 0x1eb439883ad14aa 0x16ba3a5c2510a9a)) (q (w 0xbb400482d5096a 0x153423f82b3055e 0x2a0623c87a894c3 0x89e12c8253044d) (w 0x1ee2483c9070cf1 0x15e42c3869b0abe 0x22541c25904ae 0x103c20a83e905ae)))) (q (q (q (w 0x162c06e82510f5a 0x3cc013834a950b 0xdb43cc4a8794fa 0x2a143d08a871513) (w 0x14e42c580dd023a 0x9442a685ad0b56 0x2a243d04a85844a 0x2a141da83bb150f)) (q (w 0xc542094a85949a 0x1e9425581cd1513 0x179c0f28761028e 0x48c1f48657049e) (w 0x152c04f83c1067a 0x1bac12982570672 0xf060e882df0712 0x79432bc5e70cf1))) (q (q (w 0x94c0a384291517 0x14cc1a4442984b2 0x298423f80210aee 0x1e52530c2770a9a) (w 0x1eb45308a8d86e2 0x1e942a4842894c3 0x16a424b876114c2 0x1e840e880950a9a)) (q (w 0x241e087990e96 0x16ac2d4877b05be 0x6040ff82050402 0x1bac06d80d702f6) (w 0x29343d68251150a 0xa241ad43c18a9a 0xdc43ce87950ad6 0xbd41ad442986ce)))))) (q (q (q (q (q (w 0x15ac1ac474b86b2 0x1e841d68a5694c3 0x2a16043808d0852 0x2a143ce856b0e95) (w 0x16ac2d482df0026 0x21c046854d0f5a 0x2a3e24089fe950b 0x17e60f185f901c9)) (q (w 0xd9c3d0867f14ad 0xedc4ee467f8a9a 0x4c1b687991523 0x15343d6835907ea) (w 0x1e74297886f0f42 0x21c04680d90cfe 0x262a549c0810b16 0xeec4ee4a9583a2))) (q (q (w 0x18a4309854b0f32 0x153412c8257152a 0x235c2284a9783a2 0xf54228c3510cb6) (w 0x8cc54b879d0166 0x1dec54980d10e1a 0x15e42c387b90abe 0x20412b8255150a)) (q (w 0x2a161c4833c8cb7 0x152c04f865503c5 0x5ca32ac25304ae 0x15345484a938c0a) (w 0x2a5e1c986549523 0x298454883f50025 0x21bc3d08a970f32 0x74433f879d0ad6)))) (q (q (q (w 0x89437580d90ef6 0x21c32d820903fe 0x1eb41e08081011a 0x2542fc40d9949a) (w 0xf060e885450426 0x17e61a382d90691 0x1dea32dc9b5068d 0xe5c06483c18782)) (q (w 0x1bac3d0811b0f6a 0x26d64bc87608cff 0xcbc548c3670f39 0x20b254bc5510692) (w 0x9c45464a998526 0x19fc1288a7d152e 0x2982128c7a101b2 0x21c2144a9787e6))) (q (q (w 0x2342fc8013011a 0x154433f8a7d04a2 0x1e8406c8a4d0f5a 0x158c233897884a3) (w 0x19fe0e8869a8853 0x29f605d81030b89 0x372128c251150d 0x8042e24a87847a)) (q (w 0x15ac2bb4a9b840a 0x11240ad8760953b 0x299e3d68a668893 0x2a7e3d285411321) (w 0x26443bd867f0ce1 0x96412b853f0a9e 0x7442a286128cff 0x96412b867d0ef6))))) (q (q (q (q (w 0x157c4da857b0abe 0x19c411387609543 0x1dec3d281d10d36 0x11d42bb853f0a9e) (w 0x95c55087a90ad2 0x2a862bd855f04b2 0x2a8e2b484750aed 0x39c1c483c10dd5)) (q (w 0x324209840b021a 0x8cc1ea898c8783 0x2a9623888b8931b 0x19c44bc89910f52) (w 0x1514309869b0cfa 0x95c3b0877b03a2 0x1ed42bd867f04b2 0x2a843d88aa78abe))) (q (q (w 0x2aa606c87b51543 0x2342555c0af06a1 0x95455548d18ad2 0x8cc54a4aab84ae) (w 0x1e741f2870d155b 0x19342f088d71556 0x95c0e885450ca2 0xf142bd855f04b2)) (q (w 0x1942558c77b155f 0x96412b81d10a8a 0xf02328c57b0abe 0x19443bd43c194ce) (w 0x23443d245e18bc2 0x1ec4232846b0f52 0x116c55883c10ec2 0x3643da8a4d1552)))) (q (q (q (w 0x21c53e43c184a2 0x1e72043c95907c6 0x15443cc808706c6 0x159c2bb85270a56) (w 0x21e12883c10f72 0x19464c8889b12f1 0x11e43d887a90ec2 0xda43ca848108fe)) (q (w 0x25aa468c45b0aca 0x19f446b86130af2 0x158c3b089790d0a 0xf8c22d825904ae) (w 0x1ed42a288d10f3a 0x27724b5c77b03a2 0x1e643758551075e 0x2936048809b012a))) (q (q (w 0x29f6238896b0f51 0x2a2e11381471515 0x293453e87a50ec2 0x21c22d88d10f3a) (w 0x1ed43bd81d10a8a 0x9441e087b901b2 0x36619a80dc810f 0x14e419a8a870b89)) (q (w 0x2e442142519536 0x2c1f1825112b2 0xd62128c56b010e 0x2a82020c3550082) (w 0x9443dc87b508b6 0x107c47b80dc84a3 0x2c23f8479112a 0xf062b580410702))))))) (q (q (q (q (q (q (w 0x1e642a8832f151a 0x1eb412887a106da 0xfdc06e4251810e 0xcbc02088f70702) (w 0x210e2b5800b0aa2 0x1e82526c5cd1051 0x23dc06e83e506e2 0x1041c0800b083e)) (q (w 0xcbc1e087950ad6 0x1eb404382510a9a 0xf942eb870c883f 0xdc453d87a10f72) (w 0x25e40ad868511ae 0x116c3d4841f0ec2 0x1e542b580410702 0x9442a6832f0782))) (q (q (w 0x12ea1e0c7ad010e 0x29dc1a1841f85b6 0x5ec0ff82050776 0xd6c08280dd01ae) (w 0xf0414a847508e2 0x2c19780410702 0x9442a6856b010e 0x946113877a820b)) (q (w 0x11e41e0c36f0f29 0x94247bc1050f32 0x1d8422d87a50a8e 0x94423f83c084a3) (w 0x1d844bc867d0ce6 0x1e6447b87a908b6 0xcbc0204105820a 0x15ac42e42518ad6)))) (q (q (q (w 0x23de2fe862e8783 0x1e9404d84611515 0x15dc2a8854f0f32 0x1d843bd81d10a8a) (w 0xf043da4a778ad6 0x1d8253bc10514ee 0x1d8253dc7a508d6 0xcd40074a7d88de)) (q (w 0x223c1ad835705de 0xe401f856b0562 0x223e2948a9c8073 0xfc1ad852b1539) (w 0x12ac21a4a8788ae 0x223e4478a869543 0x41453b87a9052a 0xd6a082c56b010e))) (q (q (w 0x15ac447403f807e 0x8042e1488f852a 0x10405c838101ba 0x14dc29d844b06b6) (w 0x112e14a87b90016 0x112c421836b0f31 0x15ac44784790f2a 0x2a6c06c436b8f72)) (q (w 0x25441f180b90082 0x1ee414a836b0f42 0x4142b1855f0f52 0x366043800b0ad6) (w 0x3a082c3eb0179 0x171c1bd82d505e2 0x3ec081840f0826 0x21c3d68105017a))))) (q (q (q (q (w 0x1ac44340bd81b2 0x47c20783b3001e 0x2a6c00587ad01b6 0x3f4207406b8ad2) (w 0x1ac1c2837b0b8a 0x4a4207406b8ad2 0x37406a837b01f7 0x21c0058a9b00d6)) (q (w 0x734127406b8ad2 0x134c09484150636 0x7fc10282010b86 0x35c1d9817b0302) (w 0xe041f587a701ba 0x3562b4800b0f5a 0x21c06a80bd00d5 0x108c41584f280d7))) (q (q (w 0x11e41b28794817b 0x15441af879881ab 0x1ac3d080d50aee 0x1ae2b480d90f3a) (w 0x15dc33884711321 0x15ec2a2867f0d36 0x15a412c82570f6a 0xd943d040d583a2)) (q (w 0x12ec0bd80db076a 0x16ac2d4837b05be 0x179c54181e10412 0x51c46786790ce2) (w 0x11c43b087a50a92 0x964129854d0aee 0x352081c1d10ad2 0x139c3bd810314fa)))) (q (q (q (w 0x25244f740d58aca 0x15dc29485510a9e 0x15a400184790522 0x4161b087988207) (w 0x1ec423a85770aa2 0x1ee4081879501aa 0x1e74043800b00d6 0x7c2035c56901b2)) (q (w 0x10b42bb40d5815e 0x5ee41c8a1f0a66 0xe041778319001d 0x28620e6c40f082a) (w 0xffc0c082050402 0x7341c082ef01ba 0x376005840f082a 0x7361c0812901ad))) (q (q (w 0x17120ffc3690f39 0x159c100c5c113ee 0x8144c687b8840b 0xc3c18e800f070a) (w 0x4340e6840b062e 0x2c06487ad01ba 0x7fc3ca87a10aca 0x3763ce870d0166)) (q (w 0x1e9c1a885e10f71 0x3c1878413078a 0xed41d980e70f6a 0x95406e837b01ae) (w 0x159400582570f5a 0x2cc0ff87950f42 0x104a06bc79d0e1a 0x112206ec31d155e)))))) (q (q (q (q (q (w 0x3743d880e78986 0x7442a285230d02 0x15ec12c825704aa 0x3762b281230ef6) (w 0x28544998a51001d 0x1eb406e87b50246 0x1e840ff879501ae 0x3643ce806b0f52)) (q (w 0x285410240dd810e 0x28ec2bb80fd0902 0xfac2b3854d0b0e 0x1d842a08650839b) (w 0x11fc24087a50f62 0x812148c7b508b6 0x3f450a8413063a 0xa442bb85271252))) (q (q (w 0x1ee42b383eb039a 0x7fc3ca80d701ba 0x1e742b280870f42 0x1ae03587a901b2) (w 0x1ae03580d91521 0x29ca043c09103c5 0x15544c040d78aae 0x288206ec32f01b3)) (q (w 0x14e402040fd8aa6 0x23dc0f741cd8a5e 0x253c2d6435181ee 0xdae0078a6686cb) (w 0xd1a1bdc26f0689 0x3c53243818666 0x112625589ce870b 0xdae18987ad06d5)))) (q (q (q (w 0x25121c2c7ad0709 0xf841c2444b8aa6 0x155451a452387b6 0xf742c683868bc3) (w 0xbbc17885c68ca3 0x1bac10986548cff 0xec41d987b50cab 0x14e42d347a78712)) (q (w 0xb4c16b83431057 0x2bc3d148438aaa 0x27923d1c1d11556 0x157c3b08a95009a) (w 0x221e05583e30f72 0x221c3ce85650f45 0x92c42c47a3878a 0x2543d182330f72))) (q (q (w 0x4a4367870d0dd6 0x1054086812b0246 0x1e8e2a683b10816 0x23442bb855114ad) (w 0x1ee42b383e30f3a 0x221e3da8545155e 0x1e9e1d587a70f31 0x1e8c3d388870815)) (q (w 0x25e23d1c77b03a2 0x4143ce47a78ac6 0x104c20a8523075e 0x1baa082c7a30252) (w 0x15245458105012a 0x1e543d2877b03a2 0x1e9c3d4847908e2 0x4163b0845b1132))))) (q (q (q (q (w 0x1ea2443c3610f39 0x159c2b487b901ce 0x39e12c82550ab2 0x22642b1845d1369) (w 0xe241d18654911f 0x136c1c286510cab 0x15ec34d46518366 0x1ea432887b90abe)) (q (w 0x1ed43d281d1111e 0x15342a7877b0f32 0x14a4295853f0aa2 0x226408280e70aee) (w 0x1e8c035825904ae 0x153c53d8990820b 0x15a42bb853f0a9a 0x264422e87a48ca3))) (q (q (w 0x223e29f854d0a9e 0x1ea444780e70aed 0x39e08286710ca2 0x235c3b0815b01a9) (w 0x158c0e880e70d0a 0x223c2bb856b0f3a 0x41433886510f52 0x24a438640e78ef6)) (q (w 0x8ac4b589b30b0e 0x25e434288d71192 0x7442b3856302b6 0x1d84073845b0ef6) (w 0x24f43ce46518f72 0x8cc38680af0246 0x1d840ad88c903e2 0x110434288d703a2)))) (q (q (q (w 0x39c22d86510986 0x1dec12c856304aa 0x223e467877a8ca3 0x11c43ca87a50ec2) (w 0x39c32887a908f2 0x96412981050ce2 0x16fc119870c81cf 0x195420583c507be)) (q (w 0x157c2bd864b0d82 0x135426983850f72 0x1ed425f81d10982 0x15342a7877b0f32) (w 0x11d42bb853f0aa2 0x96412b87ad0ad2 0x8cc0598450820b 0xf7c228c7b90e1a))) (q (q (w 0xf1412b825507ba 0xfa41f3845089ab 0x95c12a84d5070a 0x1dec291879d078a) (w 0x2ac4f242578ac6 0x1c3404a804d1366 0x4ac09186eb0d9e 0x158c3b0812902b6)) (q (w 0x104c3bd81d1021a 0x1ec408287a904ae 0x12f2073c7a301ce 0xdbc3cc4105833a) (w 0x1b441c34257873e 0xdbc3ce8799066a 0x95c035873106d2 0x114619a804084af))))))))) (q (q (q (q (q (q (q (q (w 0x7fe3ca825703fe 0x186212bc2911501 0x15943d4879d066a 0x95c2bb42918ac6) (w 0x7fe2c981ff0522 0x54c3d48917153d 0x19cc44c81710852 0x192432386450c16)) (q (w 0x11bc0e0804f0542 0xbb43d887950d9e 0xe141b5830f062a 0x164c180825304aa) (w 0x7fe07381ff04af 0xc743d88465154d 0xa441b087948523 0x1e743d4839f0f32))) (q (q (w 0x15ac2b483870f72 0x1ac29785330ace 0x1952148c59301ce 0xe1c3bd879903a2) (w 0x7fc293852b0aa2 0x39c03582570522 0x14ec1aa888683ff 0x10a40a987a908b2)) (q (w 0x1914305889902e2 0x70402782a10c92 0xbb43d887950d9e 0xdac187831505e2) (w 0xeb41d08799070a 0x116c180825304aa 0x1eba12bc54d0aee 0x1ea448b84590a6e)))) (q (q (q (w 0x22640b8842902a6 0xa8432486450c16 0x1e5436781c1009e 0xc5417882ed0f62) (w 0x9541c2836b061e 0x54e2a6830104a6 0x1624148c24b0b55 0x116c12b840f02a6)) (q (w 0x1ed42a680e70aee 0x21fc27b415383fe 0x11bc0e084c30852 0xc543d887950d9e) (w 0x125c1c2836b061e 0xc0403585a7070e 0x13c4df406b8a9a 0x1b3c23781c10852))) (q (q (w 0xc3c18a87b10f2a 0x1ac1d0838506d6 0x15a43dc87a902b6 0x54c29785330ace) (w 0x1ae07381ff0f6a 0xe142b284d50ef5 0x1ac29182ef0f3a 0x1e92035c76101ce)) (q (w 0x96412988d3111e 0x54e16b82d305aa 0x28c40a98a9f0f69 0x5cc214813f0f52) (w 0x191430586731132 0x70415086490c8e 0x9543b0846f009e 0xb5c169830104a6))))) (q (q (q (q (w 0xc643d883170f2a 0x39c035831b0d9e 0x1ae12585ac809f 0x19cc3bd8549044d) (w 0x1ea43d287a70cfa 0x116c23c847f0ec2 0x39e02787a1151a 0x1e720a9c04f14b5)) (q (w 0x39e0738153153a 0x15443cc804f149d 0xe422b404f81ce 0x11e4146856b13e2) (w 0xaaa073c41d0073 0xa641aa415384de 0x89e1378a3883ff 0x10ca129c33506b1))) (q (q (w 0x14ec12ac43914da 0xc7415942578a56 0xd8604888cc8543 0xdae1d685550685) (w 0x17021c2c2bb07f9 0xb6c13f43fd87c6 0x1a5a011c2ab0046 0x1f6c00780090026)) (q (w 0xd6414a89fc8853 0x21b226ac57106ae 0x8c42fd44f78ae2 0xb40a74523845e) (w 0x10d441e81990c33 0x12ac44185a70a6e 0xc3c18b800e8c8b 0x6740fe81888c8f)))) (q (q (q (w 0x27aa0cec5ab0b4e 0x76a0fec8170012 0x1d8c0f146498106 0x89e2ab82268c97) (w 0x19462b783351415 0x19562bd82131159 0x21c2367c2110b39 0xbfc27046d18756)) (q (w 0x19ec22142ff8372 0x1dc07680728dd7 0x1584141844481db 0x10923b1c1350262) (w 0x229c2cc47a38932 0x1e963a284991312 0x109a3d3c4c30885 0x99609a812f04ca))) (q (q (w 0x1d123d4c57b0eb5 0x1a0422147b5884e 0x4c09647b98c5a 0x35a096c009001e) (w 0x35a436c5770a66 0x8ac4b94887865e 0x4c44d98a4b0e0a 0x14ec45947058266)) (q (w 0x15b62b688e6911f 0x16da2dec5bd0885 0x14e41ac48a78c56 0x1d142a087a4915b) (w 0x130c375899e8f4b 0x11c4393874900a2 0x233622d81350262 0x171a467c3c51221)))))) (q (q (q (q (q (w 0x12644c448d1941a 0x23de39585450e8a 0x1d341dc83a70259 0x35c13187b4825b) (w 0x1ed609a812f143a 0x25160978131134d 0x15143da87350e4e 0x2bc0f8862d0c12)) (q (w 0x1ed609981310e56 0x1d1423088b90e91 0x1c9c22d855101ae 0x2443da83690e6a) (w 0x4cc309832703ca 0x1cac2a28135025e 0x184e33988910e72 0x1d6c3dac55113fd))) (q (q (w 0x25124a4c45b0af6 0x18b439a894f8c12 0x2bc4c481f108fe 0x4c439381e10b2a) (w 0x1cac2a2812f0266 0x15ec3ad87b51292 0x1ce430988910ce6 0x4cc09880d48b2b)) (q (w 0x16562ca862901ab 0x3520d9c4d30365 0x4bc268861390d2 0x16562ca89498e56) (w 0x12ea44bc209112d 0x1caa0cfc2e1033e 0xed42d542e191ca 0x24430981de8977)))) (q (q (q (w 0x14cc2d583470412 0x4bc1d6885f0a5e 0x252439c85550e56 0x1b8a309c5950eae) (w 0xd9c3a048e58776 0x14e41a546138c26 0x25ce048890292d7 0x18124bcc5e70d09)) (q (w 0x23942d6486b90d6 0x78424b80950412 0x2244339842503ca 0x4cc2a480d50c52) (w 0x1ce43958135025e 0x116c2ca87571292 0x235c06a45958c26 0x1d2439a87630d0a))) (q (q (w 0x16543a2847108fe 0x25a206ac61308b6 0xbbc20a44d989b2 0x184e18e84148b2b) (w 0x6ca06ac56501a9 0x11b413241b388ea 0x1d8e4a7862084cb 0x98c0228281055d)) (q (w 0x158c213816f088a 0x1cd401c874908c2 0x14a42a7874504ca 0x226430486770aee) (w 0x4c4268861b0c42 0x15ac09a812f0e9a 0x152c39380d50e7a 0x116c4a242af8e56))))) (q (q (q (q (w 0x1cd413286790c16 0x11ec3a287270902 0x996395854b055e 0x79413180911439) (w 0x1442a4876311be 0x11ec24087450e6a 0x1ce419785c908b6 0x4bc099872704ca)) (q (w 0x99606a873d0e56 0x11fc4bf87a90f49 0x1d042e983710e6a 0xeec09683af0eae) (w 0x2541a386e30712 0x9943a9872b0122 0x35439e8551065e 0x20bc382412d88b6))) (q (q (w 0x251446686030eb6 0x1d143ab847f0e6a 0x79428585490a8a 0x4cc2e4845b025a) (w 0x1d4c06a873d025e 0x25ba096c72b04ca 0x1524523856309d6 0x11fc23c87450e92)) (q (w 0x1cf4395812f0b92 0x1cd4132875301aa 0x186c44c8971128a 0x4b431086770c12) (w 0x1cd40738748825b 0x11ac23784650e8a 0x35439e874d025a 0x4b639382650ea6)))) (q (q (q (w 0x1d143ab846b11ed 0x9943a9854f0a9a 0x4ce39386210cee 0x4cc06a8a9d0e79) (w 0x13ac2b1844281ab 0x11fc23c89890e92 0x4c44a2816d0e6a 0x9943a98135025e)) (q (w 0x1cac09687390a96 0x19dc304861b1132 0x35422d87270c42 0x4b4170873881ab) (w 0xbc427240d581aa 0x24f2096c5030a12 0xec41b2412f8642 0x179c10481e08263))) (q (q (w 0x4d611288928267 0x106a132c5e90c35 0x1534439425984b2 0xb862a889dc855f) (w 0x22aa1b2c32f14c1 0xcbc54b441b8ad2 0x17a62ab8a3e8a17 0x21ba371c2d51085)) (q (w 0x159c2e247058ad6 0x11262a984488e4f 0x25ea364c3a50d91 0x1194489472b8abe) (w 0x17622e805c8e6b 0x25f2397c5490e5d 0x151432a47398b0e 0x80e24382028cab))))))) (q (q (q (q (q (q (w 0x191239ec56f13f1 0x152437647418a9e 0x1d1623089c48ddb 0x1723a4c4611379) (w 0x173c32a405d8ab6 0x1d0623d87408cab 0x16f23a6c07f1239 0x152421345bd8ab6)) (q (w 0x26a23a9c419028e 0x67c07947578026 0xc445f40f38b5a 0x7840d381f700f6) (w 0x23240f8816d03ca 0x74446b860b0bce 0x1d6e06a815b0ac6 0x1d6c0b6818d03c1))) (q (q (w 0x56c0e8860b0bce 0x6b42ed816c831b 0x56c2b184611342 0x1ec00041ad8e92) (w 0x109c0f8801f0062 0x2244339882f03ca 0x7442a486050c06 0x51c2b18419009e)) (q (w 0x7e06a815b08c2 0x179c0c6801903c9 0x1932018c04f03a2 0x4134857d0656) (w 0xa7c16884eb094e 0x109c21287b70036 0x5b401780310cf2 0x18f4343801f02de)))) (q (q (q (w 0x13c2a486150bba 0x56c230844505d6 0x7440d684190ac6 0x3543a48489028e) (w 0x1614196864c80f7 0x9a445b864c831b 0x193c4cb863b0afe 0x21da195c0d505a2)) (q (w 0x63432685d50652 0x63c03d832b0b0a 0x109414f82d109d6 0x15240188679084e) (w 0x1d2424482eb009e 0x11140b7802f02da 0x10642b1815b08c2 0x96434d402f81aa))) (q (q (w 0x574023816e8063 0x96616d85ac831b 0x109a14fc31f0829 0xbae2a481e50cae) (w 0x7b60fb81f903d9 0x69c0fcc8db0885 0x10c413d41a78352 0x26aa0d4c5f9005a)) (q (w 0x75c0f84329900a 0x165420740b18162 0xc641d9841083af 0xcb611e89288657) (w 0x80a208c6730dd9 0x80e27984fb031e 0x10c601b803b06ad 0x1094168849d0bf5))))) (q (q (q (q (w 0x246a168c0d5084e 0x7aa253c571051a 0x22059c2330166 0x24b2275c31b062a) (w 0x3543be458581aa 0x176e06a88bc8b2b 0x177a2eac0d50ba9 0x3542ec45df81aa)) (q (w 0x606a80008bb3 0x19230ac0d50c29 0x35430b406581aa 0x184606a86108c2f) (w 0x17b22eec0d50bb9 0x3540ba45ed81aa 0x17ee06a85fa82eb 0x24320e1c0d50385))) (q (q (w 0x354504463b81aa 0x148e06a85228c7b 0x185206ac0d50c95 0xa14222464b8002) (w 0x1f940a387688c9b 0x1a1e2b388ba8c9f 0x4c004800f0d4d 0x1484221475b8ff2)) (q (w 0x1d8e46b889903e2 0x133c11888a71191 0xb6412c44cf82be 0x1df60a381e484b3) (w 0x1d9226cc4d911cd 0x1bc23d2c76706de 0x36a3d4c09b012a 0xe72046c08d0706)))) (q (q (q (w 0xdd41c1c60d0cc2 0xe6c04f88ee86eb 0xab21cec8331122 0x9c613883450042) (w 0x7442b280af03dd 0x12542a985a88c1b 0x51c0b94661891e 0x115402184528f6f)) (q (w 0xfea421c4930922 0xb0c40f89e9047a 0x15342d443fb858e 0x21de0ad88c890df) (w 0x7aa453c5850b6d 0x10f2455c15b0156 0x1254437443d8af6 0x11fc21a486f891e))) (q (q (w 0x5b4487813f0f92 0x22de2a78493091e 0x22f641e86190869 0x123c0be854f08f6) (w 0xcbc0ff48bf8926 0x17ea0ffc56b04a2 0x26c42da48cd8942 0x226442281f1088e)) (q (w 0x74445b8603105e 0x156c232878d02b6 0x189c45b48db8986 0x2bc0ad81d103e2) (w 0x236c3f584650f1a 0x1dcc0dd857b0b9a 0x201445f88170ab6 0x206c1248660916f)))))) (q (q (q (q (q (w 0x170a330c805116e 0x22fe40f88b78ace 0x91424884950cc2 0x64c10686148cc3) (w 0x784212801f035a 0x180c44886731132 0x15240a3816d0c0a 0x1e340ad81d11036)) (q (w 0x12140dd824910de 0x1dcc33084610832 0x8bc0c9807a803f 0x156c0e8887703c2) (w 0x180c44c882f1122 0x51c3028673084a 0x10920d6c4610832 0x6b40b64661920e))) (q (q (w 0x237e2e8875a91b7 0x40c23c81af08a9 0x20342b484930922 0x240c3ed48e5803e) (w 0x134421583890122 0x224433988890dda 0x173424c81730c0a 0x1e3440d8545028e)) (q (w 0x207c0dd824910de 0x12542488245116e 0xca423a881708b6 0xb0c15e82c708e2) (w 0x7c406877300a2 0x4ac20a48ef8f92 0x5cc45881e091ef 0x240e2a4814703a2)))) (q (q (q (w 0x23bc22a8843035d 0x20342b484930922 0x5c200fc8e5003e 0x186421941af809a) (w 0x123c0be88bc91cb 0x20412e48bd8926 0xcbc1b5402b8056 0x15541978a528103)) (q (w 0x15bc1fe48ef875a 0x236a1fec491092a 0x11840ad81470a92 0xaf4154832291b7) (w 0x10c01f49078586 0x10e26385fa807f 0x19ee32c867b12ad 0x170a486c54f1179))) (q (q (w 0x21bc24885670486 0x210c0b14913892a 0x20340b1c56908aa 0x77c30d88990e6a) (w 0x1bf44028095028e 0x8943c688bd0ee6 0x140c40b84930306 0x15342478491003e)) (q (w 0x244c40f886f0412 0x226c03d44559036 0x58a421c147148e 0x58e24981830922) (w 0x1e6c108820d1085 0x1d22421c5450932 0x198427686711132 0x126420c8843148e))))) (q (q (q (q (w 0x11944868805028e 0x15140b1880d02b6 0x205c22a878d0ee6 0x123c248801f0a06) (w 0x115609f81de82c7 0x1adc44c867513f5 0x13b620c86af0d6a 0x17ea45ec1c10d79)) (q (w 0x281224dc49d0936 0x21dc0a3805102b6 0x8ac22d85630f1a 0x11d440687731272) (w 0x58c40b847b100a 0x15cc40f85c3121b 0x244e248849502c6 0x241c03b82a300b1))) (q (q (w 0x2874037835b00c2 0x2c044865b01e2 0x22c0ed8649000a 0xdb43ed832f0a7a) (w 0x60c0be87f907f6 0xb1c16182bd030e 0x139c2ba801f0926 0x21bc11e82471226)) (q (w 0x15cc40f85c30486 0x186248849502c6 0x222404882631285 0x51c24c81e50e5e) (w 0x22633988910a8a 0x11fc078c3690f91 0x1f6c044817d900a 0x1fac306862906c6)))) (q (q (q (w 0x74440d806107fa 0x90c3c6877310de 0x207c2e1822b08b6 0x124424a81630ae6) (w 0x15240f040619226 0x6b447541db828e 0xaf63c6854902b6 0x1dcc406880500a2)) (q (w 0x205c49c847508f6 0x1f22163c06102c6 0x203423c83fb86e2 0x4cc437449382c6) (w 0x210c39a881b0d0a 0x1dcc0a381d100c2 0x1f6a099c78d0a92 0x169c1d6890786de))) (q (q (w 0x58c2ba848f092a 0x22419d87da9227 0x58c22d8629105e 0x15ec3c681d10ee6) (w 0x5c26a408980c2 0x1fac30a83e50002 0x18340ac8155014e 0x22446481ef0d12)) (q (w 0x4a4127822b0482 0x83410882130dfa 0x244c40d879b0412 0x124c23c87f90f92) (w 0x60c3a88133101a 0x7c3d68485030e 0x1dcc16385b302c6 0x1e340e880610abe)))))))) (q (q (q (q (q (q (q (w 0x21dc315843c803f 0x11fc1fd40898abe 0x4ce0b1801f100a 0x7c40c1c9d7088d) (w 0x241a0c3c0af0506 0x61c3f583e503fe 0x206c04482330e3e 0x56c09987f91226)) (q (w 0x11fc40687c90986 0x74400f880508e2 0xb0c3c687730abe 0xb1c030816308b6) (w 0xf601e8298803f 0x125448682bd117d 0x20343b989390922 0x205c23d880508ea))) (q (q (w 0x1dcc49c805102c6 0x11e4078406182c6 0x174c3fc83fd0fd6 0x184121886f1036) (w 0x15cc40f85c3003e 0x226248849502c6 0x151420c81470f45 0x224406817d01e3)) (q (w 0x1fac30686290ce6 0x206c2e987f907fa 0x170c115824310de 0x116c2488495103e) (w 0x18400f81630ae6 0x1f22044c7730f1a 0x1fe40b184791226 0x2242e6881b0ba2)))) (q (q (q (w 0x1f22099c01f00c2 0x1cd4489880508fe 0x186c44c8133101a 0x8241d687db0b62) (w 0x1fe440d886f0b4e 0x1dcc04485d10b9a 0x15d424784950f1a 0x7e030801f02c6)) (q (w 0x53a030c63b0c21 0x74c0f040898052 0xf2c26685b48267 0xebc1f2840c82c7) (w 0x524133842682fb 0x61e091824e8293 0x1872120c57b1221 0x146422142838146))) (q (q (w 0xb0e2618911057b 0x5ca163c3910b39 0x4a438b43fb809a 0x5d431a43fd823a) (w 0x8842c741758432 0x5944ab42199372 0x103618b81fc82cb 0x1216255847d0a11)) (q (w 0x53200ec0190039 0x5360a381d10282 0x123e0df81bd0c21 0x1662099c20d0265) (w 0x115446944918a3a 0x115625588830412 0x83e0a0820f03bd 0x53a249c15b088d))))) (q (q (q (q (w 0x7c11b4495896e 0x62600f8188846f 0x8d2266c01f1145 0x7c10f4235803e) (w 0x163e00f88c0843f 0x12fa30ec01f124d 0x7c4b444bf803e 0x2600f80088c6b)) (q (w 0x3a344c01f1115 0x7c009400f803e 0x1bf600f89d48027 0x72238fc01f13a5) (w 0x7c50941c9803e 0x1dce00f895c8ea3 0x6723c6c01f136d 0x7c01c419d803e))) (q (q (w 0x39e00f80e68073 0x13aa323c01f0c8d 0x7c3ab44eb803e 0x7e00f84d88eaf) (w 0x13cc25481bd09f9 0x136600486a88953 0x1a7210bc5dd042d 0x191c00487a38026)) (q (w 0x1a923d6c317061e 0x1f260048013001e 0xff437a81230dc1 0x136600784d887fb) (w 0x4c33647db8026 0x106421247eb8012 0x2400787a28ff3 0x201611f8a588f47)))) (q (q (q (w 0x1702215c4990855 0xa6e14d82f505ee 0x24009800f0029 0x1fae00787ea901b) (w 0x16da40bc4c709f5 0xfa43ed481b8996 0x28dc3c4481f87be 0x1052437c9110b6a)) (q (w 0x12dc0c4488b8642 0x228e29188a6896f 0x4a453c49f1199 0x1c9a45fc3a30766) (w 0x137c2e548c1847a 0x1f342e687ca89bf 0x1ff42e687fa8b97 0xe8c45f84d8919b))) (q (q (w 0x32606480f689b3 0x241e1d083b10fb5 0x243629285310871 0x244e18081bb09f5) (w 0x24761cc838b0bf5 0x5d2493c3190829 0x24a60fb81758322 0x99c496c899005d)) (q (w 0x6b40f282eb0c36 0x7442a581470832 0x5360a2814c9273 0x24b225dc2250975) (w 0x109433c86710c16 0x24b60e88419028e 0x242a4a1ca79046d 0x25162c385c305f6)))))) (q (q (q (q (q (w 0x3ca4a4c3a10fd5 0x88c30c40f38252 0x1866225883d086a 0x207c50a8907081d) (w 0x1c2c40fc1231266 0x16561078594929f 0x1bb225dc54d0975 0x15da376c1df112e)) (q (w 0x48c207495d88fe 0x25be091870892d3 0x14224b8c199029d 0x72413687570622) (w 0x1d5e21a84330b12 0x1d5a4bdc5531541 0x154c22584490a6e 0x13742b647578956))) (q (q (w 0x226442282c28adb 0x88c11b856c92fb 0x11f43ab456d8c6a 0x143c3dc81f08eaf) (w 0xc7424247b98a22 0x24007868a890b 0xfa417949818026 0x112622481c885e7)) (q (w 0x16aa463c26d118d 0x12cc0c449898752 0x1fe623087f88313 0x154c29785310c31) (w 0x16ba30cc47b0956 0x25221d4c5890752 0x74401745af9266 0x24e24a4c1471026)))) (q (q (q (w 0x24d4523493988c2 0xc3c1f4840a926b 0x12de2c584b6931b 0xef625a83bd0b4d) (w 0x264643b862b145d 0x16b216bc2d70f5d 0x12de10f85ab096e 0x10ea16bc2d70b4d)) (q (w 0x131402149978332 0x267e0a081e08087 0x1ce2013c02700c5 0x153c55240638a9a) (w 0x1d4e23087528e73 0x902058c5650161 0x47c0be42418b9a 0x5f62a7895c823f))) (q (q (w 0x1b3a1dec5530779 0x156c21e46cf8a8a 0x21de2b18876887b 0x522249c5630925) (w 0x151447c41498a8e 0x3c622e80f091f3 0x10aa0b1c55b02c5 0x1504479442b8a82)) (q (w 0x12de2a984b691e7 0x133a1cec5450739 0x121c45344cf8abe 0x126e243849a914f) (w 0x1ee24aec55b12f9 0x122402147b98ac6 0x57e0af81a68087 0xb0a0d3c4610cf5))))) (q (q (q (q (w 0x8f410c42c38ab6 0x1226230892c8433 0xba33dc45d1269 0x1194276402f828e) (w 0x24b62af899089db 0x21ba032c11100c9 0x267416841118ba2 0x10f62e6843c85a3)) (q (w 0x6b21cec2130739 0x158c0af41ad8a92 0x12262a4848882bf 0x2362437c54d10c5) (w 0x28bc2de86c50a42 0x119c40745bd8986 0x162c0c448d988de 0x62610f85ab0b5a))) (q (q (w 0x87e3e7847f1015 0xba2c5c2631509 0x280249ac8990c12 0x5140f2497d808a) (w 0x26761f383529323 0x26860ad89d10e69 0x137a4d3c4c10e91 0x27fa11fc3f9047e)) (q (w 0xf7c20744df8a9a 0x2413049a98742 0x7f24d5c00f0026 0x11b43c349b187ba) (w 0x19cc37649b58ebe 0x1042376c1471122 0x16243d744119122 0x26e64378764936f)))) (q (q (q (w 0x223605083331119 0x21624dec3bb14dd 0x71434449bf8ada 0x1eac42041c5849e) (w 0x42a344c5550b0e 0xec4214406980d2 0x11cc459410b8742 0xed43784473883a)) (q (w 0xb4c13d47ab875a 0x27160e981e29083 0x16e24e7c3150851 0x1df24e8c8d70d8a) (w 0x1b8c3f5477d8a92 0x48c4d4841503ae 0x274e3b38709075a 0x10540eb86e31301))) (q (q (w 0x8cc38881231352 0x26fc31487cf0c1a 0x116c3e183ad0dda 0x1ce44dc87370f7a) (w 0x153443783691172 0x21bc3e049b986c6 0x27761bb842893ab 0x26e41b3836913a9)) (q (w 0x27961b4877e9373 0x15344dc89e990c6 0x3c009825a9373 0x27ae13b82730592) (w 0x1c7c009825f0695 0x27be164800f0012 0x1f0a4fbc7390f65 0x27e646e87cb08d6))))))) (q (q (q (q (q (q (w 0x27524fdc86f0f79 0x2a8c1b4836713ee 0xd8c1b489fb0a9a 0x1e124dcc9b90122) (w 0xedc3ed49d586ce 0x55446449f7874a 0x70436c41558462 0x27f60e0817093f7)) (q (w 0x77a05ac0b51309 0xdaa4b9c73312e6 0x125c244498584f6 0x1ee44c807a9403) (w 0x28163c785d10f25 0x15240d384e90cc1 0xd0a274c419028e 0x15541d286618662))) (q (q (w 0x1df404e802e9413 0x18b444886090d02 0x7a04ec1d10c52 0x14f200fc223046e) (w 0x4ec09e82c90662 0x8dc25982ae9417 0xd2a157c567003e 0x24007825f014a)) (q (w 0x12d44f582c90026 0x281c1a14a0d8aaa 0x284e2aa85a714aa 0x182c2f3801d0ef9) (w 0x51c24487f90cf2 0x56c0e8854908c2 0x12262408576803b 0x18440e180490bb1)))) (q (q (q (w 0x2d40aa818f045e 0x74464816f0162 0x6b446d8461013a 0x13c0e8856502b6) (w 0x24ec0ed4049828e 0x15da058c1d1003a 0xeec53840b58c32 0x14cc509493b8aaa)) (q (w 0x13c42744a198a5e 0x1d22274c15b003a 0x184c50344f193ae 0x16ac1b58a530496) (w 0x155429785330b4e 0x4c05249d7875a 0x2886131872e943f 0x27bc50fc009143d))) (q (q (w 0x10540eb86c90632 0x1554112824b0c26 0x14e41a14613875a 0x28d632b81de8d93) (w 0xd2e21d80890695 0x261251bc23d14e9 0x26161d6855514a6 0x292e205812307fd)) (q (w 0x292527c30f0815 0xc5c2054a5180fe 0x23fe47f860c94af 0xd9c52cc3690f81) (w 0x2744de86f494b7 0x56c00e81f1092e 0x1e142b080af03a2 0x298643787f50ed6))))) (q (q (q (q (w 0x16ac1a38209010d 0x29843f940878aaa 0x1252530c36714b6 0x243441e80d70052) (w 0x11fc2bb85310a66 0x155452d8a6104de 0x296e55187fa892b 0x12c4530c5391309)) (q (w 0x15543098a410b56 0x92c20a4a65875a 0x29b62d582d714cf 0xd0c3718a6704b1) (w 0x29945368539130a 0x1254532c3ad0aaa 0x29ce29c836a94e3 0x155416b86e314c1))) (q (q (w 0x14bc42f42d7875a 0xeb423d80fd14c3 0x15540bd8a7e94ef 0xda43b2417b875a) (w 0x29ee1b487ce94f3 0x21a53ec3690f95 0x7c43dc86291122 0x21e0e8815b0986)) (q (w 0x21c540c3690f89 0x14cc2978a7b14fa 0x217c4ff8565015e 0x29e44f283ad0aaa) (w 0x2822043ca770e72 0x18de2aa85890c6e 0x29042d5842d14e5 0x287a504c3ad0aaa)))) (q (q (q (w 0x92c20a81d70dc6 0x21c31b8a09044a 0xdaa043c17b075a 0x15544f58a0d1056) (w 0xb2412f417b875a 0xa0c29c83bd001e 0x27ac0bd836b111a 0x21c538417b875a)) (q (w 0x28245304087892a 0xef61d685550b56 0x23643e584650f89 0x1d94231876e9057) (w 0x3f446cc82b0eea 0x22bc42f852f1432 0x12541d6808708b6 0x3644eb87ae810f))) (q (q (w 0xeb42aa852f0a66 0x1ebc1548a7281b3 0xeb42aa8933082a 0x108c35d85be8f5f) (w 0x152420c84c30466 0x1d7c3b7877913a6 0x26ba35dc76d0eea 0x1b6c4b3862d009a)) (q (w 0x56c0e8801d03e2 0x26be11989a092cf 0x1e1c3c787930e16 0x134549496792ce) (w 0x274a4ebc1c113a7 0x1b744b086ed028e 0x1aec4b388010f12 0xaa420583c5015e)))))) (q (q (q (q (q (w 0x29041a1849704c6 0x159429c85790b0e 0x29b412581230256 0x24443783ad06c6) (w 0x12243d985770f5e 0x1254043855501b2 0x155406c857708b6 0x5f206cc087092a)) (q (w 0x21c06c85e90a66 0x2772043c495075a 0x28ec4a2885900c6 0x1cec2b382af003e) (w 0xfa420940d98a9a 0xd8c06c42a98626 0xda43de43e9810e 0x1aee1b18087092b))) (q (q (w 0x13a23d7c3630929 0x1d9c3c0896188d6 0xd8c06c87dd0faa 0x1f5a06cc561010e) (w 0x153435d80d910c6 0x10a206cc363010e 0x89409a83a90622 0x6ec24b86f10a12)) (q (w 0x1f6446d801d0092 0xd8c3ee87670d76 0x2a8c3eb4049810e 0x1f7447887810092) (w 0x153406c87e10ba2 0x1f4c35d829d0faa 0x2d206cc08706c6 0x2d635d847f0aa6)))) (q (q (q (w 0x1f742e884df0fc1 0xd8c043847f016a 0xd8c3e980d90d76 0x1243c040b5810e) (w 0x153443784810fae 0x1f843ea84e70d76 0x126043836307d2 0x1d5c24281c70c69)) (q (w 0xd8c043873b0092 0x1e02024c0b50d76 0x159443787d709d2 0x1f743ea846b0d76) (w 0x21c1b187670092 0x43c50a871281b3 0xac402280c7021a 0xa042d5810b061e))) (q (q (w 0x17d40f184470412 0x18b431788910d02 0x1ee404a81f10c52 0x2bc4a386f103a2) (w 0x11943f084bb0f02 0x1f5c26f852f02b6 0x1594437847f02fa 0x1f7405a87670d76)) (q (w 0x154c04383630092 0x1b242d5404981b2 0x6ec4c940878aaa 0x3660ad895c816b) (w 0xd2a09ac00904bd 0x940a74311932e 0xacc01d82aa804b 0xd2e1f389b08567))))) (q (q (q (q (w 0x202a1d4c1c107f5 0xd521f4c813003a 0x14ac1aa43fb865e 0x12ee23c8452890b) (w 0x1f321e6c3cd080d 0x1ff43ef88090f2e 0x126423584f489d3 0x1b2630f85a08d77)) (q (w 0x151404f839b03c6 0x157c556409f8426 0x1494298858e8f2f 0xe842a6829091e3) (w 0xe861d0840f0b12 0x4ee09d813d0a79 0x12cc4aec2230b59 0x259e17a82708967))) (q (q (w 0x29fa4c9c28906a9 0x265e19788ef014a 0x4a412c81d70591 0x2044cb83ad044a) (w 0x265e008873f0e76 0x14447581a502e5 0x88c01241a5828e 0x12d417185ad11a6)) (q (w 0x293a012c31704da 0x12d42d642e387c2 0x181e303877c9363 0x1d924c9c3e11325) (w 0xec401249d39242 0x27761f08352804b 0x28264dd83630851 0xa62506c56f1175)))) (q (q (q (w 0x20250cc2ed001e 0x3c00982c904b6 0x20618d84eb0852 0x215250fc3e11511) (w 0xf6c1d048558a4a 0x1216292848494c3 0xd541ad83e50175 0x29843c6856b14e7)) (q (w 0x3c2b5899294f3 0x2ea53cca6114f2 0xb244ee835d0246 0x11fc13f4a83801a) (w 0xf8421882ad0562 0xcbc12f8647001e 0x2984541878d14f2 0xab4125825894f3))) (w 0xa3c4998317006e 0xd6c29c8a6c9507 0x942a6856b0902 0x12c28f0762))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(14,486445391383273513),(15,9408979023553701060770),(17,71637415128354257066598598),(18,626468088109398191050998333575),(19,108313439338637),(21,7342691439533838475398),(23,886454532439467931273647169540),(24,8377645362256788207715756328763442),(25,9298163434072474353694),(26,12027664488512367419431),(28,127008761372873),(30,1035941177416278159),(31,1108003719927357575),(32,1108007568553951367),(33,279808000370424893023302664236),(36,16979599447),(39,67),(42,62871559003799854209179781),(45,6936768500364279586829),(46,13208440776058035019846),(48,32038969451239472898433028),(49,140204712763580),(50,389300641935232441916208542080267184160785),(51,89767464981835224367890480),(52,67103020796430335752716433),(53,139104060407969),(54,68009715161149554038136982),(61,124825391359385098214801449),(62,126033542186047456325828627),(64,626465669999504546960073957460),(67,1139531666299584700),(68,11544076437),(69,1466523),(70,116010960257179),(71,7932901679850289528979),(75,10469679125),(78,11474338740137854574621),(79,37783433354946639397535773),(88,762647537982355846428642156585),(89,1396185709312000031),(90,103364830945329),(94,21270000971880375883730585089565392964),(95,314474553079782138636379930655),(100,86443915016481287933517846),(106,419247152002633912475140212974032112369668),(107,1031441426750709908),(108,1022577162761933733861903810601),(110,1139528917520589001),(113,314474553079768619037713752093),(115,127008962699465),(118,62870636581021727692275848),(120,107599010140683813456879657),(121,626470203840308025336049934484),(124,316946806196426611259936636945),(125,123709958095005),(126,1139548160853319900),(129,15503794311),(130,1135039063399170237),(133,9335065932723455115348),(136,7748447483520827115919100164685876),(143,8302003224201131188381),(150,76775681939149551442460846),(151,8892344071652400947345),(152,1139534414541717664),(153,11363757363134139375652),(154,65894242622850079749456006),(157,1126035163149123747),(164,107598235323386772274356229),(166,51510160965148391581751650419803832326),(167,11544076420),(168,15302172804),(169,8560320691627848442054),(170,11437553347727341248553),(175,13209264929842041069615),(177,115457138711704185628008527),(178,7261394825205866787613916289900581),(186,37480611392548597034950684),(189,9335083949321390563534),(190,16510656713),(193,93998336402091954315771942),(195,1013414382380908703),(196,76473561187221733714968733),(198,10920940922624901677063),(206,76473782561661418252648610),(207,131957302001805),(210,89464348029153588610981929),(211,292187098531873319065309487142),(212,604185166959516967586600624276),(214,10957937993567776972841),(215,10920940892388331929617),(217,140203907670242),(225,33853833920188962826453008),(226,626471412470822091204982997137),(228,132503634845858),(230,138003609215111),(235,123709823770784),(237,11363649245956354228265),(239,1387141674136010772),(243,16576921686),(245,170428463366166),(246,1396180759765016614),(249,1396180759227973654),(250,3449191),(252,886458764233279465124794974246),(254,1080983771162443888),(255,8486502191235465855176),(256,77078245480486929828659406),(257,4103511361706824297865518482581042586588905538),(258,9408965509455546138830),(263,11363433064927097757716),(267,32038784983802034472189980),(268,77078097884006441846825117),(271,1144042406913278024),(275,1031445275377049801),(282,105014904504479),(283,140200551743650),(287,9408965512752537133215),(288,14093884498193834369118),(296,122060220833927),(297,1108007568822427798),(298,9003056068993060733060),(299,1044961021792911492),(300,139101979844796),(301,887298196832829572),(302,896305396087570564),(303,950348591616016516),(304,124804368744580),(306,1391677159399276566),(308,11953868503918762827780),(312,8117526773515532419205),(316,954875284611965060),(317,1026932878649892996),(318,1026937276696404100),(319,1026937276964839556),(321,1031445275242373253),(323,12027664488512367419398),(328,1139548161054572705),(331,122608969900183),(332,1035941177416278150),(333,77078245480481431196590214),(335,1013430875927609489),(336,8892375602350102446216),(340,1085491219147260063),(343,1148557009375191202),(345,1044949476249731207),(346,122408425186410819356295234),(348,923326993851793540),(350,108203399286036679835312166),(351,932334193106534532),(353,7748766872353378643851472991404070),(354,986377388634980484),(355,940873120095352198417036779580),(356,119860593524899),(360,3969690555134157295794631275832246199942234148),(363,76473413554725100279439560),(368,120960709206164),(369,1013430876867518665),(373,257522057164172478927826354196),(377,8301967182756507279510),(383,131957436235919),(392,4949492320208892375100748774015165),(404,1026940575633997924),(405,8892344075503711551645),(406,1148555360443572383),(413,8356669707137978649490077480558633),(418,120960574849172),(421,9408920465212465315952),(422,1130537661654278292),(424,292182261315732151377418469398),(425,1013431975842226336),(427,122060220711062),(430,1013428127551529110),(432,11363937525265001259058),(434,122060220833942),(437,1139534415078768836),(442,2150173130585244568318257590927387),(445,1031445275242733716),(448,1098999269652856979),(449,2150173130585465956269840052797468),(450,9371954918370355814558),(462,15385161086951250894877),(464,139103322226907),(468,10920981455571303825425),(478,1139536614907355324),(480,16980443351),(486,871548476862218107113712123935),(500,76775276074692850508800041),(509,1108007568553976006),(510,88517128732700),(518,72543851193610551338541168),(520,126034501659974902867107860),(525,1071984270166999137),(527,1080994217999245484),(532,981901280825409620),(533,107599010140684363212816420),(536,122060220211335),(539,1062977070777794724),(542,14093884498193834369086),(548,9335137994713928704162),(549,1139548160853319868),(551,9003056068993060806820),(552,1108007568822427783),(554,762647537650246963435265237012),(569,1040457422299799716),(578,134705074331846),(580,135256306753737),(582,14020102025498824892508),(583,14610330271413866733609),(584,114852675792886373586534451),(585,13208364209916567142441),(586,116561655029844),(589,279807395833728110513388732462),(595,1040455223679312073),(596,500956458884889002432725870670730534436905),(601,139104395952301),(603,9335083946569658286237),(605,9076870067985174831302),(606,1135039063399170220),(607,76171219038349435975893196),(614,1013424278723928224),(615,4722938507099443208239),(616,169330495365156),(618,8523395679379461947524),(620,8302030241950336262196),(623,17114833128),(624,1080995317645164718),(625,1144046262788145326),(626,1144045712428351662),(628,623994622598536329341751165000),(629,1013429776952729733),(630,63307079739874798150436261614186176553),(632,1400679964164792361),(635,1040449725718405270),(645,1148536116775346326),(657,314468809833471633322033012780),(694,1148557008704086178),(705,115457138711701987074228283),(706,314470321470415540720478142508),(709,102766849015396963443163156),(711,623995533130310267332200071364),(712,1144052860663316666),(714,419247152002633912475140212972383449022470),(726,139104060407996),(727,76472860120867245435125800),(728,169330495422517),(733,14093889002892771967038),(734,2596462901704873412078283958763558),(739,140203706269886),(740,15571017941),(741,9298239987020003795016),(746,1751936540138848260),(747,170432825442335),(748,1787965337157812228),(749,2150190453584585897409895756611588),(750,1751958533056086060),(751,1842008532686258180),(752,140204712829085),(753,1032480683002443303965184925716),(754,3514653),(755,3547445),(756,1031445275242807497),(757,3481873),(758,1769972931565568044),(762,3514649),(763,3547417),(764,1098995421161300116),(765,262470492037476332793191841836),(766,3514655),(767,3547423),(768,140203706269907),(771,19275996696640531701615911960748261396),(772,3481897),(773,3547433),(774,170430141284405),(775,14499618272979467206722),(776,1783483730447679532),(777,9335137994166656213181),(778,1819512527466643500),(779,1842030525603495980),(780,139104798777573),(782,103915527094429),(783,3121461),(786,115154169283443240294711316),(787,2548009),(789,3137847),(792,1013430876196380832),(793,1098999269653364757),(794,139100905914530),(795,9335101965919057567957),(797,218257487486980),(798,51509735027119074660946957828498800644),(800,3252551),(801,3318087),(802,9335151512112833798364),(803,1013429776953188487),(804,12483715221),(805,262463237744553761983627837444),(806,886400735277397600362601693191),(807,1026938368556441637),(808,140202431144134),(809,3416405),(810,14020097521897922011165),(811,2924853),(812,89464348029142593159110694),(813,623995532539951397781544075412),(815,3252569),(816,1098999270056042692),(817,12950091770787864870978),(818,80273342496875),(821,3514721),(822,80273342496808),(823,1026900988382969956),(825,3416421),(826,3449189),(827,3481957),(829,2596435665512741196743906431467556),(831,140201759989950),(832,3481959),(835,140204713033950),(836,1148557007966085293),(837,900800198816596040),(841,21270041536699583187071434083579330598),(842,3481969),(843,954843394345042004),(845,124826092412252981700476978),(846,1134987379439861884),(847,1143994578694602878),(848,1080944183911415920),(849,963850593599782998),(850,1035908187637710950),(851,1008886589873487968),(852,80273342496820),(853,657604719426961424),(854,38388006967746293204910118),(856,10920927395334150496294),(857,38388006967746293205008422),(861,911162559152462536124544712745),(862,2576175540341064627155384631164976),(868,93394131800751464596078652),(871,114852675792889671047356461),(872,9003024534998502449353),(881,139102516814029),(885,89767096033440752204529702),(886,1032518465439133596883513319444),(894,604183655986723406334272274580),(898,1013428127752511638),(899,711649014467035166),(903,619044377583625474089782755462),(911,8412697195593711812805),(915,140204511576254),(917,14093889002892771991583),(919,107598382910851808959569961),(921,126034354072493372836585513),(922,13208440776058035019817),(924,1892581),(926,77078356133924276226678990),(928,139104396026076),(930,35062649253004378745634824),(932,1612349146651205673),(933,1108003719927685270),(934,1108003719121903763),(936,4949465080691734459407733284421783),(937,13134545706772720951337),(939,9335137994714801209506),(941,1008926177124515936),(945,1072180899965941583060912095254),(953,1148550411634221218),(958,11363649242107862130708),(966,65894390187793823386845316),(971,170432825565215),(973,38690238422648848235536425),(975,114852675792889672457035836),(977,1135026966690889852),(978,14228717608),(979,886403455877045606638934573094),(980,116558701961237),(981,1139534415614607388),(982,9298172442926567202940),(983,14228717655),(985,9335133490567028842644),(986,17114661077),(987,89464348029142593159110664),(988,4317033566388563001366),(989,1080990362929848372),(996,1035947774888738918),(1005,119860593524788),(1013,119860593524776),(1020,107598678076772488547999780),(1026,9408839372927153725590),(1030,981897982155915292),(1035,911162558709700142109169156143),(1037,945824880326280696912056664111),(1039,1139534414273044532),(1043,115457138711705835902058558),(1044,14093889002893778599967),(1045,1080990367828746281),(1046,1148536116574019782),(1047,3383607),(1048,1720444885033295903),(1049,3416445),(1050,93394057986749173678776356),(1051,1013432525395492894),(1052,1139540462862508180),(1053,1396180759832076310),(1054,1062977070778040516),(1055,140204713017564),(1056,1026935627428962436),(1057,38690238422649950498627625),(1058,3383679),(1059,3137917),(1060,9002970490153102114949),(1061,3121521),(1062,21270183535851543029125133690326450256),(1063,11363716799950764785693),(1064,1062970466795225140),(1065,8744711522236567945300),(1066,139104798736604),(1067,1134995625105686558),(1068,1148557009576755388),(1069,314474553079800153585719427120),(1070,16980558056),(1071,16510681301),(1072,140202833838239),(1073,16376455369),(1074,5534590722950551732254),(1075,76171551115762207072157726),(1076,2548021),(1077,10957888426480662511636),(1078,9003056068992188358804),(1079,16980435145),(1080,9003002017000365596873),(1081,1148557009576886460),(1082,999917328266420359),(1083,1396172513494868009),(1084,990909029768831124),(1085,8855464086055177527368),(1086,2596462902913799249707862003007568),(1087,3023207),(1088,16442687540),(1089,1139543212245614780),(1090,1108020212937572502),(1091,1031442526463664276),(1092,1032480683002407281767987511332),(1093,1085491220019675281),(1094,139102516387987),(1095,8560320691628049768612),(1096,3416373),(1097,1139543210634739869),(1098,9076766473647195152519),(1099,139102985756733),(1100,3383655),(1101,2941285),(1102,107900983300638041969311782),(1103,1148557008301629628),(1104,8892402627796627202245),(1105,34894779011851728648353300725913021199009339359276),(1106,38690238463179045388828701),(1107,309519165997544756919495245870),(1108,93394242494730004807254076),(1109,1396172513494769695),(1110,1130538761300140182),(1111,15571149013),(1112,2531625),(1113,8560320698775009566884),(1114,316950433490362739825284775965),(1115,140204511707326),(1116,16376463591),(1117,1148557009711120606),(1118,21104030026474001425656910898503426065),(1119,1013431426018943123),(1120,140204511576223),(1121,13614165527149926465572),(1122,1387172460931489828),(1123,76473561146694288360972489),(1124,1396180759832076326),(1125,42041825443638678169279933591151755396),(1126,9298240000214143328352),(1127,115460643597584540124455015),(1128,7261734054629726838555180886933542),(1129,9335115476717939490980),(1130,1085498367650955437),(1131,3547447),(1132,131956832010345),(1133,4685936921012739637289),(1134,1080989261941514281),(1135,67707889606689053230489713),(1136,1387155418031472676),(1137,134698496237605),(1138,73753182904656193364787365),(1139,1148557009711120574),(1140,1098995421160382485),(1141,89464237222577360865640456),(1142,114852675792886372512530483),(1143,1139534415213011077),(1144,76171440408285519812329668),(1145,114852675792889672457035868),(1146,1108007568553975958),(1147,123709823778961),(1148,114852675792889672456642605),(1149,21270224100671354795366779500466921513),(1150,14363033652),(1151,35062058781549237331443732),(1152,139652204838999),(1153,31435797822528365793714184),(1154,139652204838985),(1155,1139534415615606836),(1156,1098996520874180756),(1157,1148557009710989502),(1158,1112516666678870180),(1159,10920981438529343397926),(1160,115457138711704186299146334),(1161,111228886940776205038501992),(1162,3137895),(1163,127008962560166),(1164,9076811512392852299974),(1165,1108009218089869510),(1166,2535563671855448907461402672087084),(1167,9408965512753745420478),(1168,109960826789897),(1169,16443424820),(1170,16442384436),(1171,1085491220020043936),(1172,37480611401557445557133340),(1173,128108473483316),(1174,316951037621258197951658237993),(1175,911162558709727164258098741325),(1176,1130538760830238870),(1177,1139534414541824160),(1178,1052373858783932616013489971204),(1179,2535603289261842429467073706270749),(1180,38387195256953955630260244),(1181,139104999874717),(1182,1013428127618302111),(1183,1085491219684516000),(1184,1013430327111319709),(1185,1148557008569884834),(1186,1148557009710866622),(1187,8855473099851636269140),(1188,7261835575385830572207797172510724),(1189,2576175539736601708340870654853168),(1190,1148553160883462334),(1191,1139534414272167966),(1192,1148541614467629206),(1193,940873120095352198416231268381),(1194,1148555360443285615),(1195,108203214782563847118823462),(1196,1148541614467727510),(1197,911162559226249511320073068592),(1198,139104060407981),(1199,9298239956233342033961),(1200,38992211623136575858581545),(1201,8855391997672062066729),(1202,8855337954475728314409),(1203,67405731970289092424966277),(1204,123709958095007),(1205,9261364524271848161428),(1206,9261364533069014925476),(1207,123705862979614),(1208,12684927108),(1209,69292256807204661012440982612533911588),(1210,1148557008100319422),(1211,140204712845471),(1212,2941237),(1213,9335137996365948010660),(1214,1044949476248707081),(1215,1148536116574019785),(1216,981897982156275784),(1217,1396183512369315878),(1218,76472970819349935096955080),(1219,1144034165945630846),(1220,9335178535358992711837),(1221,1396180759832051743),(1222,1013430876330598559),(1223,107599010140684363347304516),(1224,93091567993669817861308421),(1225,9076811512392852299977),(1226,114852675792886372512530491),(1227,9335065931070898356308),(1228,10920940888539839889413),(1229,1040453574143418569),(1230,1148541613930782880),(1231,93091568025196665124528169),(1232,38387564200851425773035542),(1233,9408924972660920287408),(1234,107598678076773038438522948),(1235,1612420065151197225),(1236,1139534415481012383),(1237,124809201172684),(1238,10920940921525859852293),(1239,38387564200851424363667478),(1240,1139536614571745468),(1241,1396180759026647071),(1242,125351372595252),(1243,76473561182722535221584076),(1244,16980435031),(1245,981902380337037398),(1246,139104060350621),(1247,9408979022453518598306),(1248,63145550647122476612680803369643114532),(1249,140203706269855),(1250,11363716799951167463444),(1251,10920940922624901677064),(1252,1400689311489990687),(1253,572025878662660127),(1254,73752887671172173986431108),(1255,68010121088617062100770900),(1256,93998705413544518783582270),(1257,109960827043849),(1258,15033098292),(1259,15348200033261596213265),(1260,119688342092277903713206338),(1261,8228216247351033626654),(1262,1013428127551529120),(1263,8228216240753963761694),(1264,34155954888294506376077320),(1265,1932061833804546056),(1266,13422485556),(1267,8855446076609772716231),(1268,134155921449012),(1269,1031444175731146949),(1270,9076766473647598149791),(1271,4949472510447885535449209307201684),(1272,9076843046387410583686),(1273,15436906723),(1274,70126110207823587592184006),(1275,1139532216055480372),(1276,1080989268317118505),(1277,8264789925497070297129),(1278,89464680084040121072099336),(1279,17114759400),(1280,8744220617228840935428),(1281,117658348077079),(1282,1144046255405277236),(1283,1067478469435760772),(1284,981902380739707084),(1285,75566940622994009411387555),(1286,1148557009174118615),(1287,1076486768202145926),(1288,1076488417469587590),(1289,76473782489603825691410632),(1290,1013423729102028959),(1291,2576175539736601708340871393149008),(1292,8486484173537817460935),(1293,1035950524204638342),(1294,117112082825364),(1295,1013428127551193233),(1296,107601666449312979251273769),(1297,5132068673496845808525083936391365),(1298,128453091209504457470115888),(1299,631424986976117399559463297158),(1300,1080995317846433966),(1301,911162558709718157058575302673),(1302,609136020496080754009288392838),(1303,115457138711699237825658942),(1304,129757876101316),(1305,1108003720128938134),(1306,1607818055877165076),(1307,140203907473567),(1308,1098999269787607236),(1309,140204712902846),(1310,85839452097665674579779604),(1311,9003042553245503996105),(1312,1139540463198052540),(1313,8892393620598513279152),(1314,108505815248920068880187454),(1315,107598678099293235598630948),(1316,1085491220154228896),(1317,628941550151875797352506310817),(1318,14093884498193834295327),(1319,1013431976714690761),(1320,85772041625732),(1321,1098999269653364869),(1322,120960574963845),(1323,1013431976714674377),(1324,123158724870231),(1325,1099005317704712288),(1326,1085491220154384585),(1327,990909029500035205),(1328,139103322202327),(1329,1148548761964372158),(1330,1139536065151541448),(1331,123709823779005),(1332,93091568137790504300855325),(1333,1040449725517054102),(1334,76473782561672415852372188),(1335,139104060407965),(1336,1139536064346128471),(1337,74357239909522245436981382),(1338,1148550410023714975),(1339,1139543212245655765),(1340,76472860093844548159160452),(1341,139651399532631),(1342,131954818023511),(1343,1139534415078768788),(1344,126457259802711),(1345,76472860093845097915015303),(1351,140204109078729),(1354,1396180759832076319),(1356,1148544913002610895),(1358,16376463575),(1361,16376537319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569906,get4 s2569906 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569906 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169a498c52f1261 0x21564988855110a 0x37425a80250045 0xa3c18b83b110aa) (w 0x64403240239506 0x22442fe88e10b62 0x7443cb86290c5e 0x5405582330d52)) (q (w 0x1a7c34b87070d56 0x4a41e280230cca 0xc5c20581230256 0xb2c1d880dd1266) (w 0x2400ac04f14f2 0xc05d40238026 0x6462888490804b 0x12462cf850d0b45))) (q (q (w 0x14362b783e31215 0x1092288c12b00ed 0x1b0433981f502ca 0x904261885b0d7e) (w 0x59624c85410832 0x27ac2cfc3ab0685 0x1aae2ab89810ccb 0xd5242dc211133d)) (q (w 0x24ba442c25d04be 0x11c421c490b860e 0x23fe0e888fe925f 0xa3409c813d08ad) (w 0x1f6a09cc73f0ae2 0x952498c3f307da 0x267e23d82558a9e 0x161c19785550275)))) (q (q (q (w 0xf6633183d894f3 0x282a331c3e31419 0xa244654a0b8b1a 0x232e00680070022) (w 0x111a53cc56f14f1 0x5862b18161050a 0xa161f783f50591 0x4f409b847d1165)) (q (w 0x2a0e176829888fb 0x210a318c3ab0c61 0x8cc21e4a858b9a 0x2a264b08842950f) (w 0x113a545c46102c9 0x12f4227c13d026e 0x4f409b8179086a 0x2a36109879a82f3))) (q (q (w 0x270a548c22504b1 0xd941aa80bb1422 0x15bc197800d0022 0xb0415d8a0a9387) (w 0x4ec16085909417 0xcbc0c2856b03fe 0x160e11785829527 0x25fc16483b90149)) (q (w 0x4ec1a183790b22 0x1544197856b0692 0xdb41b386970d46 0x61400680070022) (w 0x17254bc3710e6e 0xa0422e89a51136 0xdfc4cd83550d4a 0x1c008875d0b22))))) (q (q (q (q (w 0x15041978185001a 0xb2244dc7590932 0x4ec44d897f1416 0x1544197856b0cde) (w 0x1a5c351826b04de 0x2a5c131836d06ce 0x1cdc00680070022 0xa1405d489b86e2)) (q (w 0x15ac465835b06aa 0x1a5c35180dd065e 0x442a6836d06ce 0xdc439b800d000e) (w 0xd422042859136 0x153c0bc40358886 0x2a74351417988fe 0x226e459873b06c6))) (q (q (w 0x1882465c8b102dd 0x24d60e8861b126a 0x1a5c04a89bd0dc9 0x1c00884d103ca) (w 0x4e2372c1d1001a 0x1b924cdc4791372 0x28042a48147126a 0x1c008889a9403)) (q (w 0x153409e8137001a 0x28043a3813788fe 0x1aa44cd86a50cda 0x4f600680070022) (w 0x1ca20bcc13702f1 0xd8c39d474788d6 0x4e62b4813910be 0x12c3ae81ad02dd)))) (q (q (q (w 0x56c3ac813d09be 0x1a942b189611086 0x1aa40a387470272 0x4400680070cda) (w 0x1b9402588ca8273 0x56c3ac8497027a 0x158c4b08843003a 0x152409c84790d4a)) (q (w 0x19b43a386a9028e 0x4e6008800d000e 0x83404c80930c95 0x23143be885b02b2) (w 0x182c2f381a511d6 0x15240a3874f0e62 0x29209ec1d100a2 0xcbc1a18a1d075e))) (q (q (w 0x1cbc13183690d46 0x1d6424c813d0cf2 0xa143a1857514ca 0x19b41b7869708d2) (w 0x19bc09c868b0d52 0x217c0068011000e 0x4e4345836f0d2e 0x3400880070cde)) (q (w 0x1d7454286a4827b 0x29942b385690eb2 0x19b41b78697027a 0x19bc09c868b0d52) (w 0x1d0c00680070022 0xf6c2c84139850a 0xcbc09d81851526 0xf8c4e1413b8ad6)))))) (q (q (q (q (q (w 0x29844cb413d8b92 0xda4351813d0276 0xa143a183390e72 0x4e40bc868b0a9e) (w 0x44006800709ce 0x4f6091893c8277 0xd641aa80bb1506 0x5e41b7868a82b3)) (q (w 0x3400384e70272 0x4e609d873b0022 0x103a09dc2331259 0xe7c207417985aa) (w 0x85a142c3db030b 0xd520afc1bf02be 0x229c2cc45758ad6 0x114c0da84e28b23))) (q (q (w 0xf942ba41b588ae 0x1a2c1b8875a88a7 0x8cc383847908a6 0x6d412f82b9058a) (w 0x16cc130856b04ba 0x114e2738139057e 0x115e12f825d14e5 0xb0a06cc46501b1)) (q (w 0x18b446b86810d8a 0x7c4053835a8587 0x237c16144e383a2 0x138c44283c507ca) (w 0x1c1c336846502b6 0x15ac12f825d0466 0x1aa422986a50ab6 0x4e415c82c5057e)))) (q (q (q (w 0x15ac09c845688a7 0x11642a6870e88af 0x1a94260869d0af2 0x28bc2dd88270b72) (w 0x4e412f825d04c2 0x7bc0e886a888b3 0x29c22c86c511ae 0x114c12f825d06b6)) (q (w 0x1d6c2e8855f0ad6 0xb1415c82bf08ae 0xf1444241ef8272 0x7be09c856b03de) (w 0x22141fb80bb06b5 0x4e42b7825f04ba 0x15d2229c1ef0d3e 0x11e44f8445787c6))) (q (q (w 0x138e1b4868a88b3 0xafc22983691375 0x16ee09c82b9058a 0x1aa400e84590d49) (w 0x19bc24c866d04c2 0x1a7c2b3825d02fa 0x26ec024869d0b9a 0xb1415c82bf08a6)) (q (w 0x114c4dd84e30272 0x4e416282b9057e 0x11fc2a7858e88b3 0x96c13084e709c7) (w 0xd0a2c7c1390572 0x1a5a325c551075e 0x84c406864b06c6 0x164c2c7866f0f36))))) (q (q (q (q (w 0x114c4dd825f04b6 0x4e416282b9057e 0xdac504458f88b2 0x97c12d858f0d3a) (w 0xb1415c82bf08a6 0xd7c34b458f8272 0x163c3ad84531376 0x4e416282b9057e)) (q (w 0x64428c860686bf 0x11ac0a3862511e6 0x1514271866f0932 0xae413084e70b26) (w 0xe2450e809108b2 0x96c12f85510686 0x292229c35f0272 0xd0c229869d0776))) (q (q (w 0x96c1af8551143a 0xb144c0813904be 0x19b409c82b9057e 0x10212fc5bb0d52) (w 0xf6c02042b987c2 0xb1619088f6857f 0x1264479884b09f1 0x7f4004825e86bf)) (q (w 0xc5c323801308a7 0x75c20a83dd08b3 0xa2c4fa44f9881e 0x23b40ed451988f2) (w 0x15da2c7c8911066 0x14cc29c82db1446 0x15541a383451072 0x6540cd812c8b77)))) (q (q (q (w 0x6a41a4419582ee 0x181e1b481e68353 0x6a419783690fe1 0x181c14e855110be) (w 0x5bc2a2886a8353 0x204c520815b104a 0x53c238842f0332 0x116c048802902a2)) (q (w 0x744303885f0352 0x6663bc8051027e 0xd141bd802d02a1 0x9bc12b85e8805b) (w 0xa40a881a988fe 0x48c50a402d805a 0x158c0ad89b30e4a 0x218c417881303a2))) (q (q (w 0x25410981df0c36 0xeb44c38703104a 0xb41d5839f075e 0x154409f81990f9e) (w 0x2a2441141518ef2 0x79c2e48489043e 0x56c0f880af0fe2 0x218c40981d10ac6)) (q (w 0x66614e87790aa2 0x2524405821f10d9 0x1a040f280910132 0x18b40e888910c12) (w 0x151443181990c52 0xa743bc8551027e 0x1c9404e89b28333 0xcbc2e489ed043e))))))) (q (q (q (q (q (q (w 0x56c1b387f103ce 0x261c40981d10ac6 0xe941db88630e06 0x15440cc88250776) (w 0xa740a887ff0ef2 0x7ce0ad81f28333 0x2a8c4114257815e 0x181e1b887ce885f)) (q (w 0x6660a887ff0332 0x544336c3710ffd 0x5460cc802d0f9e 0x66623d84ad0865) (w 0x1e7a219c3ef04a5 0x179c35b81e10a3a 0x126452386790cee 0xcbc50e41e18a8a))) (q (q (w 0x1f840a887928d3b 0xe7c1d58a1882a3 0xd5a34fc40f0826 0x271a372c2f705f6) (w 0xe9c004470780a2 0xa4c48c470f8772 0x40403c472f8ae2 0x1064175410180e6)) (q (w 0x1d1e1d589268e63 0x1d3e04a821303bd 0x85610a84a10921 0x18e42ee81d90ba9) (w 0x51c39841d984d2 0x17560bd8a6484d3 0x4a400a8a6103ae 0x1fc4778a51075a)))) (q (q (q (w 0x94a2eec32f14fe 0xc4c205463987b6 0x153c20e892e8e63 0x1d761f789ea883b) (w 0x24d423086091331 0x1df4409862102b6 0x14a44058039028e 0x26c2408a9d02fa)) (q (w 0x1f3c3f881e703a2 0x1de41b783630f26 0x1d4c0ad889c901b 0x1722413c4610832) (w 0x20343f088398902 0x203630383670fe2 0xf0a425c4810781 0x54a435c2b70582))) (q (q (w 0xa24004415388fe 0xbc428c478d8f1a 0x6d625d81b5056e 0x12ee22d83c111f9) (w 0x1e1c3bf84730f11 0x11ce235846f08ca 0x28c228cc2d50fb5 0x1e240a7826f0336)) (q (w 0x11ac23284730f0e 0xc543ed419b8ebe 0x9bc27144738636 0x14cc298854f0da2) (w 0x156c522874890db 0x5c40ad87889137 0x293442388f2913b 0x1982465c57b0b9a))))) (q (q (q (q (w 0xedc1a146618aa2 0x25141f689eb0fb6 0x1e442b388811476 0x1e443968943065e) (w 0x20b4149848291bf 0x18c1d287db12fe 0xabc11b82430d12 0xcbc3c885c90e5a)) (q (w 0xedc50942af91be 0x25141f687db01ba 0xcbc46f82af1476 0xabe3c885870ace) (w 0x22042c38a6d13a9 0x13fc15787830f22 0x137c47385b310a2 0x1e442b3894513ee))) (q (q (w 0x1a26344823689ff 0xabc3c183ad13a9 0x1cb427f86890f22 0x28fc3bf44ff8f22) (w 0x25143ed836906fa 0x214425a89431476 0x159c2d988810e5a 0x1e44157878309fe)) (q (w 0xdf64a18944855f 0x159c39682af13ee 0x104a157c4ff0f22 0xdb43c044ff81fe) (w 0x104a428c2af0d13 0x241c46fc24705e2 0x24c434388510f0a 0x8ec111819d00c6)))) (q (q (q (w 0x161c440872d046e 0x88e3c882af11fa 0x88c28686890f09 0x88e3c882af11fa) (w 0x2ac3c389af0f11 0x15dc23f84790ebe 0x15ac11187931102 0xabe3c8884b0f1e)) (q (w 0x183c4ec85811221 0x226a307c63f0c82 0x235c0ad855f1306 0x1a4a31fc7490d0a) (w 0x18ec31e848f093a 0x56c20c81f10152 0x12763a4868511ae 0xf1c2fd814305a1))) (q (q (w 0x127428e81631222 0x242c31f8231045e 0x19cc34786c30292 0x1d2433e88990d02) (w 0x1e243dd85470832 0x11e43af855f0f0e 0x1dec502857708fe 0x88c3c988810f16)) (q (w 0x212c3c784bb0ad6 0x1dfc3c8833911fa 0x1e44157894e85a3 0xce447e82d10f0a) (w 0x1e341ad42d18efe 0xcbc06e88f507de 0x7bc4fb8a54893b 0x127444a89ed016e)))))) (q (q (q (q (q (w 0x212c157878f0e16 0x1e44396856b065e 0x1e043bf82230f26 0x207c4ea41ef85a2) (w 0x7bc3c187910efe 0x29dc30985aa855f 0x1e143c78579075a 0x1b141b38a2f0b72)) (q (w 0x8cc2eb83d511ae 0x1e0c02482af0e16 0x157c3c4815b03de 0x1e4c440879110c6) (w 0xb443c0877f0446 0x2dc44241ef8ebe 0x7ba157c4d50172 0xc05242d186e2))) (q (q (w 0x960028024893b 0x26f225dca511399 0xeec1a18a53140e 0x7d40fc44d5865e) (w 0xc643ed41f991ae 0xdbc0f743138626 0x147453287808a3b 0xb443c281ef053a)) (q (w 0x1e0a28ec4210f22 0x184e0f7854786d2 0xcbc0bd85dd0e95 0xdbc3c045dd94c2) (w 0x184c2b585dd0c7f 0x7bc111851d0f0e 0x7be16887850f22 0x103c20a83db08e5)))) (q (q (q (w 0xb461d987da8447 0x49c11183a3143e 0xcac26c840e8a3b 0xf6c189432b927e) (w 0x1f6a26cc40f082a 0xcbc17082d90e96 0xdbc04887810d3a 0x1c2c08780ab018e)) (q (w 0x15ac31c8313027a 0xae400281588627 0xe7c3ed827b07c2 0xb8416c8aa308f6) (w 0x1a742a8832f0b92 0x31c1b780910f02 0x1b320acc29d0ad6 0x43c08c870b025e))) (q (q (w 0xc4c0538159021a 0x13641ed82d0825f 0x566094893f0656 0x24fc3ed83ab0c7d) (w 0xe7c31f42d189b2 0xb4626c82d10627 0x2a8c195c5510c7d 0x14841f188d089b3)) (q (w 0x56c11981f10f26 0x13643c485631156 0x91c091870b0156 0x17bc44c882f05a2) (w 0x1440ac86e9025e 0x17dc063412f8ebe 0x293408780ab0d8a 0x1c143c983c50e16))))) (q (q (q (q (w 0x244528895906b2 0x154419782e114a6 0x7bc374839b0f02 0xdd2168c3890ad6) (w 0x13242ff80f706de 0x44c05586bd0d8a 0xb2c2af8233149a 0xc940e087930e16)) (q (w 0xf141f183e50602 0x3ec0eb84150d9a 0xb4406f81290a3a 0x7bc3c5877b0712) (w 0x1e3c028829d0802 0x182c39c889c81ef 0x13ec1af86990f0e 0xb460f785cd0af6))) (q (q (w 0x88c209831308e5 0x88e0e086cd0256 0xb46237805105a2 0xc2c209812b0d99) (w 0x88c4a5430b8602 0x1ce43c385410932 0x11bc0f782d10f76 0x88e3c7830b0ebe)) (q (w 0x104c20782ed0a31 0x18042c68575048e 0xb461f185c70b82 0x6ca185c3af01f5) (w 0x802189caa30a52 0x12142938289051a 0xd7e2b583e313fe 0xcbc36889930fb5)))) (q (q (q (w 0x15da1bac56b0aa2 0xdd407381b50a52 0x139c23c84a7051a 0x1d7a073c56b0efe) (w 0x10f436288d71156 0x6d6119878903de 0x11a411180f70ebd 0x6d407387390f0e)) (q (w 0x232a0dac5b309ce 0x1e1c234875f01ee 0x16cc27380e70e72 0xf9438583c503de) (w 0xe244b4870a86eb 0xf1447981b509b3 0x150424c816509da 0x7bc2e6857b08ca))) (q (q (w 0x8cc38544fb8ab6 0x88c1e283e50b7a 0x5f43bf80f702b6 0x1eec2ad84fb0f0e) (w 0x139c2b581ef0b9a 0x3de3af878908ca 0x14e40e68a1108ad 0x104a28cc3e309f7)) (q (w 0x237c2e2451d848e 0x5f44ff85190402 0x15d61f1856b0a9e 0x194423982d50649) (w 0x136c226840f0826 0x4bc2e28483048e 0xf8c4ff845b0a32 0xcac3bf856b05a2)))))))) (q (q (q (q (q (q (q (w 0x13c445543258efe 0xe4115870b0f12 0x149c29485c5065a 0x15ac16884c107c6) (w 0xcae192875f0f0e 0x8ac11e88ab0e15 0x1b3402689e0865b 0xa9c15281b10a22)) (q (w 0x264c22b84e10502 0x235c19687270a72 0xbfc3c487490d0a 0x27fc54788630f1e) (w 0x1e1c192875f0656 0x15ac16884c107c6 0xa9e23d89fe854b 0xa942a787390aea))) (q (q (w 0x24aa152c56b05a2 0x15ac2a7857701ee 0x1204097877e85a3 0xc9622d80f70f1e) (w 0x31a195c56b0aee 0x1a042fa844512fa 0x175c055862d0c5e 0xc7409e870b021e)) (q (w 0x4bc37480970efe 0x56c230878f02b2 0x1e04192875f01ee 0x1e1c20c832b0aa2) (w 0x25e3c4855b05a2 0x12044f240f79246 0xf5426c88f282b3 0x12640b284ed078a)))) (q (q (q (w 0x15ec2ad87870a82 0x1e3c2e687bb08b6 0x1e2404b878302b2 0x27920acc75f03de) (w 0x25c3c1815908fe 0x35c46a808882b3 0x16fc3c084c11166 0x175c46b86c506c6)) (q (w 0x662044c23307aa 0x48c524883704da 0x15ec18e80890e16 0x5f4299853103de) (w 0x22443688fc8113 0x7bc2c9855b02fa 0x5641b4877f02b6 0x1e0c3c4875f01ee))) (q (q (w 0x6ec0c34089812e 0x1ab4385822b0412 0x56c05f89a10d66 0x48c52440bf88c2) (w 0x235c059870b106e 0x12fc26087490d0a 0x1e3c18e88fd0da2 0x15dc3c38533017e)) (q (w 0x56c1b4877f0112 0x3dc0ac875f015e 0x7bc2c980970f06 0x71c27240898f12) (w 0x4443c340978a02 0x199c419884511e6 0x7bc2e7857b0cd2 0x2fe22e89a48167))))) (q (q (q (q (w 0x10c2e1818b046d 0x253420d40438982 0x1d8c35740f78ace 0x5f43c341118d72) (w 0x566237846b0efe 0x1e141d7812909f1 0xda41b388fd0efe 0x12220c3c78309ce)) (q (w 0x6663bf818b8aa2 0x1e3c3c1836911fa 0x1d220c3c567030e 0x20bc44c832d12aa) (w 0xdc40cc878084db 0xa943c2819986da 0x21c2168c567030e 0x1e043bf83258772))) (q (q (w 0x14e4498836d06e2 0x159c2e185c70a4e 0xcae0c382a50f0a 0x14e42bb8a2906a9) (w 0x106e2b385c50a4e 0x1dfc222c55110c5 0x11361b683710f02 0x6c420d83f309c2)) (q (w 0xa943c282d10656 0x13f20d8c245030e 0x1a5403883a900b6 0x1340e085eb0c12) (w 0x1e24431877e80b7 0x16c316832d06e2 0x1e042a885c908b6 0x1e3c2e9830d06da)))) (q (q (q (w 0x4540d881ef05a2 0x8840c382a50f0a 0x31a02dc72d046e 0x1e04038c69d0122) (w 0x13f41b6826302d6 0x19cc34a89a5148e 0x150424c86290c5a 0x11fc3c487871156)) (q (w 0x7bc2e9845b08f2 0x2ac08a83710efe 0x8842e486888443 0xa943c282d10f1e) (w 0xcdc4bf4221830e 0x15402986a900de 0x884180807900ea 0x3d40d883710efe))) (q (q (w 0x8ac0c382a50f0a 0x1b3402f81250476 0x14e396823700b6 0x1e2202dc3710efd) (w 0x17bc417832d089a 0x61c152878500a6 0x15e40af879e80a7 0x1264136822d09fa)) (q (w 0x11fc3c487871156 0x15442e4886308b6 0x226434a836d0f02 0x17bc2f98833105e) (w 0x37c2b3878b0be2 0xdc43bf81ef0ba6 0xa943c282d10f1e 0x5ac038406f830e)))))) (q (q (q (q (q (w 0x108c21284fd04c6 0x1f6a038c6790d32 0x73c29e858d064a 0x126403888d703e2) (w 0x10640ad85630a82 0x11fc3c4878713e6 0x1724431897f08b6 0x159c0f78551065e)) (q (w 0xdc43bf806f0d12 0x7bc168878f0ba6 0x61c1528785022a 0x1924170406f8156) (w 0x168c2bc83890a7a 0x1c619785510b36 0x26b40a1804703b1 0x26cc3fc89a502e2))) (q (q (w 0x235c305867509de 0x1c435c86b50222 0x56c2b185410932 0x11fc3c4878713e6) (w 0x15442e4819b10c6 0x7bc3c5877b0f02 0x68c1b6877f0156 0x154104861d0436)) (q (w 0x1dfc3668125049e 0xc041848307061a 0x159c396805300de 0x1e14168878f0ba6) (w 0x6c40f78187054a 0x444163878080a7 0x56c2b187b905c2 0x1e2407480eb08ca)))) (q (q (q (w 0x6e426e80a70212 0x1304104861d100a 0x17142e3824f0af2 0x1c2c11e83f7023a) (w 0x174c2b3872d00a6 0xa943c282d10f1e 0x1d7c0d881ef030e 0x17ec182840680a7)) (q (w 0x1a0c10a81bd0cd6 0x10c3a484ed0d26 0x12641cb857d0afe 0x158c0ad84190ba6) (w 0xa941b687848087 0x29c055886480ab 0x11441518a2680df 0x196c49886510b1a))) (q (q (w 0x7bc2c985f90d3a 0x172419785510ace 0xb2c02188f280e3 0x9b41e289310d5e) (w 0x1cb43c5877b040a 0x139c08d83970ace 0x1e2415287850ba6 0x762021c1ef0a82)) (q (w 0x31c4d280470096 0x17dc33a84c703e2 0x1ad427682cb11ae 0x23cc49b87db0d72) (w 0x158c02185790b1a 0x150424c841902b6 0x11fc43187870f12 0x2441b8877f12fe))))) (q (q (q (q (w 0x172422d806f00e2 0x1543c08551065e 0x16cc3c5877b0ba6 0x1d7c0f78397069e) (w 0x1e1402986e90236 0x6643c74043854a 0xa943c28043008f 0x249454740438ace)) (q (w 0x10c3c183690efe 0x156021892280a7 0x1f6a037c0430a8d 0x104c1bb83ab07ce) (w 0x1c6095831f09f2 0x1c436681c1035d 0x56447e826d0c06 0x5f43c380530f1e))) (q (q (w 0x218c3c4815b0ace 0x10c02a806f0efe 0x269c2e340758ebe 0x104c30182471132) (w 0x1341f3830f02e2 0x1b4436687db0382 0x14c3c7815900e2 0x56c2b3817d0f0e)) (q (w 0x1bc3bf88630f12 0x163429c875f00aa 0x1e1402188fd00ea 0x10e021878306ce) (w 0x14e1178231042d 0x142202ac47b0aed 0xa04249406f812e 0x1e1c0fa815300e3)))) (q (q (q (w 0x119412081650d82 0x157c0f7878f0f76 0x1e4c18088630f12 0xdc43bf875f0086) (w 0x6641b687810aa2 0x1d61b387830ad6 0x44425080530b39 0x119443e87b90b7a)) (q (w 0x11143c487bb02b6 0x1d420380c30236 0x1dfc0cc878f0166 0x1e2c1b683710f02) (w 0x1d7c0f785cf0af6 0x15ac02187930abe 0x16a029c3670f06 0x56c4e5870b112a))) (q (q (w 0x59c213405b865e 0x262c063852102d2 0x1afc46b85f70ce6 0x8cc08a88310d8a) (w 0x2e42a0870b1396 0x245c1ad8787014e 0xfc02d8789052a 0x24405082630d52)) (q (w 0xcbc170834314a6 0xe5c3c086e90aa2 0x157c0f783890722 0x1544344403f8ad6) (w 0x128c0f688a280b7 0x1b0c2cc859d094a 0x19f434088d71066 0x15042af857b0d0a))))))) (q (q (q (q (q (q (w 0x1d439a804680eb 0x7bc2e7878b0ef6 0x11343c4815b0ad6 0xfc02983c70796) (w 0x1e4c3af83670f06 0x7e436040478086 0x1d62af85b70d8a 0x150c05383650f01)) (q (w 0x13d204bc1ef0f72 0x1adc2918695037e 0x25c50b8599060e 0x1d41178231114e) (w 0x1543c787bb08ca 0x56c02d80470f0e 0xf1c1e5844d0f12 0x15ac01f8053078a))) (q (q (w 0x1dec3af83670f06 0x1e4c2e7857b0f16 0xd201fc1ef0086 0x226442280478c1e) (w 0x1e042a889e880a7 0xfc3c2808906c6 0x4ba02dc0430f26 0x14a401c877f136a)) (q (w 0x1e1404487391546 0x25e0218793007e 0x48c20783890445 0x39c1ba81b50e16) (w 0x1e1404480970f1e 0xfe0218793007e 0xfe01f805b0f05 0x10e0e386350891)))) (q (q (q (w 0x20c1ac837f0a79 0x114414c405b80fe 0x28641ab40838ca2 0x25e300882c8113) (w 0xfea059c2f105da 0x39e1df80c38ad6 0xb5419189e70582 0xb0417680e681d3)) (q (w 0xf6c0ff40e785aa 0x15bc1be40f58582 0xd5414084408213 0x1cf2097c3270a3e) (w 0xadc1c2414387c6 0x135c1f98a0c82b3 0x59614a8a6a82bf 0x9720b3c87f09e5))) (q (q (w 0x30c128836500fe 0x5ae005849c82d3 0xae1a1802b070d 0xd0a0c3c58d0401) (w 0x6dc45d41998aa2 0x66e2c385c5033a 0xcbc52a816905c1 0x254419b80ba833b)) (q (w 0x6be2b783e306aa 0x1e0c0d8c0950de5 0x6de2748820836b 0x71e09383af053d) (w 0x158c04e81d11365 0x100442b877702b6 0x73e12f86a0813b 0x1da209cc1390ea9))))) (q (q (q (q (w 0x5aa0ecc76706c6 0xcc41a48343074e 0xe7c1d587ea83f3 0x8560958a1e8403) (w 0xd6a10bc4b912b9 0x11f409c421b8532 0x88e2a68aa28443 0xe82085c3ad0215)) (q (w 0x154c463422d87ba 0xa7e1d58a5684db 0x152152c335057d 0x157c2c140558a9e) (w 0x2ce1f980b2857f 0x202163c3a50c6d 0x151442d4081862a 0xabe2b882ae85a3))) (q (q (w 0x25a176c563104d 0xbbc073409787e6 0xbe0e8802e81cf 0x442191c4670e0d) (w 0x118413441118ac6 0xc962a884d484d3 0x4ba195c5410b1d 0x155c188412f8a2a)) (q (w 0xcb645084be8623 0x1e7a19ac7731345 0x1f521bac57b0b9a 0x20221bfc7e506c6) (w 0x78a1c2c0490b9a 0x23ca1dfc1d10a8a 0x213a20dc57b0b9a 0x112a211c5450426)))) (q (q (q (w 0x10962a984ab12da 0xc5618a831b1301 0x24d400d801905d5 0x56c0d688c502de) (w 0x660a3841903a2 0x6e1cf83ab1301 0x2a721c0c0a10701 0x5e449e442788f6)) (q (w 0xc5c14c417987ca 0xadc20581cd06aa 0x224a220c5390a5e 0xf7c0c244498412) (w 0x11364f18622830b 0x20243bb877d009a 0x56c487446f82fa 0x1ce4410895f1022))) (q (q (w 0x51c4718809084e 0x11f61b787cc88e7 0x2ac2b586df08de 0x11be087809b03a2) (w 0x4ac209831f08f9 0x11be1f1870108de 0x1e8c23ec0b30825 0x3ec1d183b30252)) (q (w 0x2cc28e449d87c6 0x28443d185c70943 0x217c1d5839f0f1a 0x1f7c0ce80c304a2) (w 0x15ac3ac849d08de 0x91c2e2446f87c6 0x15ac22b8539093b 0x15ac24e445787c6)))))) (q (q (q (q (q (w 0x11bc0f7449d87c6 0x1c0404e81ee8947 0x202420588110766 0x15ac0be87ad051a) (w 0x27622b83e30576 0x171c07f84a30e45 0x27fc4ac809d1422 0x12742938539039a)) (q (w 0x104a04ec3e308ae 0x7bc059846f10ae 0x3fe1f184010f46 0x16cc2b584a310cd) (w 0x104a07fc0ff0b1a 0x27422bc40f05aa 0x1eda04ec3e301fe 0xb644fa40ff88da))) (q (q (w 0x189c0f5446f8556 0x5e404441eb921e 0x1c8c42b83e5027a 0x100405380ab0c72) (w 0x27ac2cf87a28113 0x1f7c10a80f5065e 0xdbc47184731012 0x18b4304832311d6)) (q (w 0x1e440e8808903e2 0x1441b487ef0ad6 0x56c2b1843f053a 0x1a0401740898eee) (w 0x7c40b7862d0096 0x7442308147035a 0x5f441287911012 0x56c2b1856b013a)))) (q (q (q (w 0x3d604487cd0eee 0x22443be8099005d 0x18b434086090c52 0x744239c1f1005f) (w 0x158c0be880903de 0x2243e6877702b6 0x7c40e881ee893b 0x128e3bb815b0ac6)) (q (w 0x21b4252c3630fbd 0x1fbc04487cd09ce 0xbc404849d01ea 0x1ddc3c884a303a2) (w 0x9bc010899e8973 0x1f343ef81b701ae 0x12e41b188211012 0x128c3c881d1005e))) (q (q (w 0x1fbc24e85310a66 0x2243bb840101ea 0x18e43d6813c8043 0x2ac3f787230ad6) (w 0x1f3401080a7015e 0xd8c3f740218112 0x111429487df0072 0x226010881110c6)) (q (w 0xd14169833113dd 0xebc20a81d7068e 0x24404a87010252 0x4f40c284ea81eb) (w 0x1e5c39183e5055e 0xda43f7809d104a 0x18240b9895f0256 0x1df430d8621105e))))) (q (q (q (q (w 0x1f7c2a88aa301ea 0x744236836f028e 0x1d6439c81ef1012 0x1f3402880211022) (w 0x256a010c7770112 0xe8c1c3408988ca 0xe7c2f4409d81a6 0x158c0d340d38662)) (q (w 0x99c49a40f582b6 0x3de26980f682e7 0x69e2c683f10b89 0x6de37784f70de1) (w 0x99e26381570885 0x105213ac2750689 0x153c21343878636 0x109e00280ba87e3))) (q (q (w 0x127619781691399 0xb60cc802d111d 0x61a153c54f054d 0xbe401e41878582) (w 0xb26164878c807b 0x1c5217cc57b1169 0x128e115823d1156 0x24ea25cc1130e29)) (q (w 0xcd226ac55512d6 0xefa19ac31d08ee 0x1cfc30e803f036a 0xdbc3e844778412) (w 0xa9415c800e89af 0xe4e1c987de8573 0x13663f283670fe5 0xdaa252c4a50fdd)))) (q (q (q (w 0x1f74010853304de 0x201c1b1842302fa 0x7c4314802f1122 0xdae05781d102b6) (w 0x111426ec3630fb9 0xdae37f836b101e 0x15743e58775007e 0x13ae1d181fc89d3)) (q (w 0x7c4069802f100d 0x75c0ad831703fa 0x11141d7880f082a 0x74405783630fba) (w 0x1dd401f855d09d2 0xd4c0fe44e98f96 0xd2e1d983a30696 0xd2c1a9c56506d5))) (q (q (w 0xfc274882309f2 0x7f21a5c7cb0eea 0x104c23c8317030e 0x15ac4ee83e306be) (w 0xe7c49c87dc86bf 0x15ac0be88070eea 0x255a1b5c35f1046 0x32c06785850bb6)) (q (w 0x17940a480e5019a 0x188431188990cee 0x1d3c08789370c36 0x1c843ee857b0426) (w 0x24cc0bc83ab1042 0x11841b581fd0596 0x1ec440a855b0832 0x5f4403814713ba))))))))) (q (q (q (q (q (q (q (q (w 0xd7c41187750ad6 0x27c2065c389012a 0x40c431828d0a52 0x33e2b580cd88f2) (w 0x103c20a83db0819 0xecc27540e593ba 0x203c07280cb0dfe 0xd2c3f689dd019e)) (q (w 0x61a065c7cb007e 0x5cc13440e587da 0x23020b9c1d10efa 0x1c8405383f7115a) (w 0x56c01789b303e2 0x7f62b581d10ac6 0x1340e1434b8eea 0x64c0b781550387))) (q (q (w 0x6b446d802f03da 0x7440ad801d0032 0x11841a588230ab6 0x1dd40a38549102a) (w 0x64c066880e8327 0x3362b5817d100e 0x3340c9c3670fd9 0x2840e740cd8ff6)) (q (w 0x28c424434b8146 0x1f2c06580cc86bf 0x56c23940cb807e 0x7c4017880a819b) (w 0x744057815b1166 0x1fc4409877902a2 0xa44cf436b8672 0x120413780d71166)))) (q (q (q (w 0x5540f681c2881b 0x640b78487031e 0x7446d81ad005e 0x7442ad814708c2) (w 0x18942cc418f82b6 0x7b604d81728387 0x21da239c7e11016 0x2302243c1d1005e)) (q (w 0x12bc09644e987ee 0x4b612282350472 0x140c28482f11301 0x10c25583a5076e) (w 0x1ef4538847b0c8a 0x63a021c73706c6 0x1f143e182398a92 0x7fa178c47508f6))) (q (q (w 0x1f3c4ef80a70a16 0xbc17889b303e2 0x1f0c0e8856302b6 0x2a8c23d87c50eca) (w 0x1ef43df85510b92 0x1c4a275c0cb007e 0x158c0ad802f1366 0x1d9c3eb87d109d2)) (q (w 0x2a3c18987b50a4e 0x1f42276c1d10902 0x14a42a887d70072 0x15dc2b587e689df) (w 0x13be277886309e3 0x13d63b385c90ed1 0x1524276818f1019 0xd9c24084f509de))))) (q (q (q (q (w 0xfc43ea44ed86da 0x1f92280c7d109ef 0x17242988533081a 0x13b424085010316) (w 0xfc1b6836709d6 0x187c36745018196 0x14cc206450385a2 0xa82288c0550a62)) (q (w 0xc742668a1b0076 0x27fc48081e6899b 0x1fc228ac54f02fa 0xc4c3f0851986c6) (w 0x14542378a49099a 0x1476240831d082a 0xf8c3bc84731025 0x1454237851d051a))) (q (q (w 0x120418e8a49082a 0x1fd40b987f28a2b 0x159c189809b00aa 0x14543ff87d30ed6) (w 0x1f0c0b987648a2b 0x159c18980550f8a 0x14543de87cf0136 0x2bc2b280cc8a2b)) (q (w 0x13ac3e287c30eca 0x1f3c551856700aa 0x14542a8833903a2 0x147601f80cb0a02) (w 0x1724298855906d5 0x1204222818b0f6a 0x32c28085150a3a 0x63c3e44515807e)))) (q (q (q (w 0xcb417d87eb0652 0x8415581530a8a 0x120422283ad099a 0x292418e841506ee) (w 0x44c06482068557 0x1b5429785350bfa 0x9240e4817d0c5e 0x8cc3cb82450396)) (q (w 0xbec3898507097e 0xd8c39d8429142a 0x10541bb83c50902 0x3260578a49063a) (w 0x15dc266861913e9 0xaac064854d10de 0x326524831d0902 0x25408c844d0845))) (q (q (w 0x72c1b186d50de2 0x841508509008a 0xeac1d982d905be 0x120405780c91266) (w 0x32618e841503a2 0x179408c8a3d040d 0x188c36b85270a5a 0x72c12481c91546)) (q (w 0x1bc1098423048a 0x8437981b50a12 0xadc49983b305be 0xc7420a83890902) (w 0x44c06341b58e7e 0x11431786d70bea 0x26c05587970396 0x1f4438a85070562)))))) (q (q (q (q (q (w 0xaac50a82fb05ea 0x16cc06481b51376 0x10541bb81d10902 0xb22064ca49063a) (w 0x1724237806f05be 0x3244ee83f1019e 0xc74524841506ee 0x1fd2037c4810b66)) (q (w 0x14a429f818f0072 0x15ac02a85770fe6 0x1f4a064c76b0902 0x14cc20681b586c6) (w 0xbc3f980550a62 0x1dac0e8815b03e2 0x11140da41c9815e 0x3243f181c90fea))) (q (q (w 0x140403780c98abe 0x1be28a803f0196 0x31c1ef81130e21 0x1b4c49086ab0122) (w 0x3ec16281d7068e 0x17d421186ef075e 0x18a431787c31122 0x56c2a281f1031e)) (q (w 0x10c29987c50f9a 0x1ef42a8885f1546 0x157c0e880af06c6 0x14543e0876505e2) (w 0xfc065850100de 0x31c08c86ee8393 0x29c36989211282 0x5e438283211302)))) (q (q (q (w 0x17d43cb8711027a 0x1df430d8623105e 0xfc449f852b0f86 0x13ac3df809b153a) (w 0x7443b282f10392 0x1f0428a803f0196 0x16fa037c50100de 0x51c3a740cb878a)) (q (w 0x277c45641c98eca 0x29c05787bf09d2 0xbc4d981f10e22 0x1f0c3e7815b0ac6) (w 0x11d423d82f10f8a 0x72e0e887650ae6 0x1f042e4836d0f79 0x1c4405781230f7e))) (q (q (w 0x158c01789b303e2 0x81e3e181d102b6 0x1c44150c9c90f2d 0xbe4377811d0557) (w 0x1e5a162c1d10b9e 0x1bbc38881c910d2 0xb143e081290246 0x81c3e283130f9e)) (q (w 0x7263b287c3028e 0x25421180ab0899 0x4ac37787111242 0x74408681290246) (w 0x15dc2b587be840f 0x153c10387c106ce 0x1bc3b281cb0392 0x10c1e087be8393))))) (q (q (q (q (w 0x7243e681cb0a9a 0x5cc11187e68087 0x26c1b181d90fca 0x1f5a0e4c84b0672) (w 0x26e40578565019a 0x1d9c3e887d503a2 0x136427680c88397 0x27cc2ac87b506d6)) (q (w 0x62c240884b088a 0x92c29785ab075a 0x212c0e481cb0316 0x92c3ab41c98a9a) (w 0x122209bc1c9026e 0x125c04f41c98a9e 0x1f8c0948a430de6 0x79c0e8857b06da))) (q (q (w 0xb162b584810fa2 0x254109823311fd 0x4a409186f10e26 0x15141b187d30fc2) (w 0x159c162836705bf 0x14cc2b5840d094a 0x4dc12681c90a62 0x1f8a0e4c06f0086)) (q (w 0x47409186f30caa 0x22da162c7970e2a 0x6cc26982470a6e 0x1ae43f382c50fe2) (w 0x186c2f38173105e 0x1f440e888e10136 0x1f4a0d9c64f0fca 0x1f5c3f0833501ee)))) (q (q (q (w 0x1f4a07bc4810e76 0x1bc409482c586ce 0xbc60e8861b0846 0x3dc2d984ed05bd) (w 0x18340f8822b02b6 0xd8c3ea82f1105e 0x6cc0e880af0aca 0x7240218137094a)) (q (w 0xdb43ea40f780de 0x278a178c4ed0367 0x1b7431180ab009a 0x48c095877d0e36) (w 0x13bc40087f50136 0x1c5a026c1d1021a 0x11cc4d98a4309d2 0x740c7802f092e))) (q (q (w 0x15ac2bb853f0a4e 0x158c0ad81d10902 0x108c43489b285f3 0x4a409186f70e32) (w 0x56c2b182f90fe6 0x9341a782f1009a 0x15ac2bb85290072 0x2042026c1d10902)) (q (w 0xbc63ef880903da 0x15dc2948039009a 0x4dc24080f70ad6 0xe60e4806f0086) (w 0x27c2bd891f0ef1 0x4a452186e7092e 0x93412384ed0ed6 0x12042b585770a4e))))))) (q (q (q (q (q (q (w 0x7640e887770ece 0x10c09b80390eda 0x1be201cc1c900de 0x1be2026c71b023a) (w 0x3de37b86e7031e 0x1da43f2818f09dd 0x3dc09480c906ce 0xdac19c85450426)) (q (w 0x27cc0c585590f6a 0x93624085c9088a 0x1ddc40482391021 0x195409180c885f3) (w 0x1ae43cb804d0e36 0x76c30d85e7105e 0x1360e88545031e 0x18a437b88910845))) (q (q (w 0x56c06481f10252 0x1f94057880106ce 0x1ed41b581d1009a 0x11144f9818b0ab2) (w 0x13612684810b92 0x3dc1b381290191 0x62c2ac87b506d6 0x1da42a2844513e6)) (q (w 0x3de02684810b92 0x8cc4b783670191 0x1da407b809511fe 0xbe42a2824d009a) (w 0x17244f9855906d6 0xe4222818b0f6a 0x120403781370392 0xd4a01cc03f0086)))) (q (q (q (w 0x1fea021c7750252 0x1f2c01f804306ce 0x5f2021c03900de 0x158c066404d8ad6) (w 0x14a4431406f83a2 0x7f40c788228193 0x201c2a480cf101e 0x1dd402187ed009a)) (q (w 0x10e01c87cb007e 0x272066c0c102dd 0x14d4047409d87be 0x2dc05080d111ea) (w 0x14944f6870e811f 0x23c0e7835f14be 0x20a2047c32f10ea 0xd12068c7970c56))) (q (q (w 0x3de1c485971442 0xfa09bc3ab10f1 0xddc20a418b8f52 0xf6c52e41c98826) (w 0xe441cb86f083b7 0x93601087fc83fb 0x19e0e080670751 0x2224208809101ed)) (q (w 0x97a07bc1470ce6 0x25a17cca5f0702 0x59204bc4db0526 0x173403341658172) (w 0xca641a85a080cf 0xcb637883630de5 0xcd63e8836f0f7d 0xd4e0a3889112e5))))) (q (q (q (q (w 0xcae1a983890655 0x1bba1a9c3bb05c1 0xdc43e6436b86de 0x17442e98824881b) (w 0x1d3c1cd832888df 0x1c42194c5490426 0xdbc3e7447386de 0x122614e804288eb)) (q (w 0x1c3c52944a589ce 0x13362a688b8897f 0x134e28c80cf08e9 0x136626984450fc1) (w 0xbae0e8814705d5 0x12a2275c4d914f5 0x19b2254c6170d1a 0x19dc215882514ca))) (q (q (w 0x51c0e8877d0c42 0x116c3bc880b007e 0x13643e788b90e72 0x1f842a88aa31046) (w 0x195c21544ed89a6 0x13b2215c1470efa 0x13ac3f882e10122 0x13b613184d30fc2)) (q (w 0x19b41cf872f0df9 0xd0439c84eb0fe2 0x1f842a884ed067e 0xcfe26c87cf09a6) (w 0x181434881a50951 0x1e6c4448211041a 0x11b440e803f028e 0xc2423782e50932)))) (q (q (q (w 0xee43ff8825130e 0x10fc1d783bb074e 0x13643e787e10ef2 0x54419f841d1016) (w 0x27020d2c38909a6 0xb962a484990426 0xb9441283ad0cd9 0x18842f386770d72)) (q (w 0x7440a380950efa 0xe240d28703007e 0x1f3c3f0877908da 0xcfc20e880b09b2) (w 0x28e20d2c4d302a2 0x29ec3f843098aa2 0xcfc3f084d90612 0x154421781a509a6))) (q (q (w 0x9d20d2c4d30fc2 0x97a13ac0090e1e 0xcfe1a9888d0146 0x10521a0c4db14c5) (w 0x30a16bc3ad05ae 0x289a149c29307ea 0x107632883ed08a2 0x4d2217c0af1405)) (q (w 0x4d618b830f0c8e 0x1146063837113a5 0xe8c229c00f08a5 0x114a236c3b3117e) (w 0x49c1c344538026 0x250450f8452870f 0x1db2237c127070e 0x12a64fc877508d2)))))) (q (q (q (q (q (w 0x134e1b683710f79 0x136626d83f31175 0x114a275c06308a5 0x153403185ab06ee) (w 0x218c26944ed8b0e 0x28c50344ef8a9a 0x218c2dd89bd010e 0xeec111854d044a)) (q (w 0x141e21084ef0a03 0x218c28ac3710ddd 0x114208dc54d0236 0x21142fa85b903d2) (w 0x78c03c861b0c46 0x82412582490af2 0x9c12c80590b4e 0x2441848a53083e))) (q (q (w 0x1bf41db86e3042e 0x7441e283ef08a6 0xfc2a484210446 0x5942a688630236) (w 0x25dc0d2855f065e 0xedc22940278526 0x27f4369411b874a 0x7c41b880c50eca)) (q (w 0x22e422d85d1004e 0x6744bb81a50abe 0x210412480790272 0x9ec16e816500b2) (w 0x182430d882f0496 0x16b410481e30c42 0xcbc5298309140e 0x1524210854d10c6)))) (q (q (q (w 0x46c170809103a2 0x9e01f82230526 0x9c03cc3710085 0x25c08d89be804f) (w 0x21a43be41e98272 0x1c443b280950f2e 0x7a40d283710dde 0x88c01f81d1004e)) (q (w 0x1efa013c54d10c6 0x218c013821786e2 0x13bc28389b90a9a 0x2040858414804f) (w 0x3ca040c12b042a 0x24404a818b0f56 0x181410488910efa 0x1b544b183a91206))) (q (q (w 0x1d9c02881470102 0x1334437845b0f7a 0x1f443ee87d314c2 0x88c01f89b903a2) (w 0x402040c0270842 0x210413d805905ba 0x46c0ce830914a6 0x6ec36c829302ca)) (q (w 0x1e5c07f83a90e2e 0x186c310882f0c12 0x51c04a81a50efa 0x1bd419781e900a2) (w 0x1f8c3e087fb0ed6 0x218c45c8a6508b6 0x26e42a681d10a02 0x10841118139007e))))) (q (q (q (q (w 0x1b1446b879681e7 0x9c07980808203 0x218c53287f2804f 0x1f0a040c54d0e72) (w 0x1ce443180f386e2 0x1f52040c0810a9a 0x9e01380810e72 0x26e42a688630669)) (q (w 0x9a040c0270672 0x107427541e986da 0x161c19a856d09b2 0x4e44dc856909be) (w 0x92601383390446 0xea216ec36f0f81 0x1b4c0a3877d1162 0x1e941b780430f86))) (q (q (w 0xce40e88453042a 0x5e219aca610136 0x1bb43d2441d8246 0xce423987970c52) (w 0x1f0a228c3b10136 0x1074228847386de 0x20422d82dd066a 0x153401f87391172)) (q (w 0x6940f480270446 0x9e2a688630492 0x27c2040c61f0921 0x7a623c85690206) (w 0xd9c111c1b50fc5 0xdb43e84249851a 0xa34111824905bb 0x324431855103d2)))) (q (q (q (w 0x126431283288193 0x1f9432786f308d6 0x7640c582df0fa2 0x1da20c5c4010252) (w 0x20bc3e887e50676 0x15ec068879707aa 0xc7c36b41e98b9a 0x18141c483a9082a)) (q (w 0x11ac24c84110386 0x1f943b4864f0136 0x1052111c5450fa2 0x1bc4236809d08b2) (w 0x1c4c3b3879b0426 0x7a411183630faa 0x6942bd85cd0316 0x33c0138021007e))) (q (q (w 0x10c27384450e72 0xa2c2958527053a 0x14a42b4810313e2 0x27623c80c910c6) (w 0x139c094846d09f1 0x13e20c5c29d0086 0xca436a83890256 0x51c23583a905ca)) (q (w 0x182404e84e7088a 0x179c35c86210cee 0x126401f81d10846 0x10c01380c90042) (w 0x33c0ec837f053a 0x62c19684450e72 0x14a44f8828b013a 0x33c4318103088a)))))))) (q (q (q (q (q (w 0x27623c85690192 0x1443d240c989a6 0xb92067c09d0f7a 0x139c3e189f9028e) (w 0x40e3b280430e72 0x274067839b06de 0x179c35c86210cee 0x9c064824d0846)) (q (w 0x40a067c03f03a2 0x1ae43108677013a 0xfc0e884230bce 0x324126836f0736) (w 0x289c4ff4103804e 0xc20f4c09d0ad2 0x6942af857b06ea 0x177c55187dd03d2))) (q (q (w 0x5c29c852b064e 0xabc38283570006 0x2a4056871307ca 0x13c21f80a70156) (w 0x1cec01f854503a2 0x1f741c482e48063 0x103c3ea88dd028e 0xf9439c87670642)) (q (w 0x46438986d5027a 0xc4063810d021e 0x40c3e987d10f7a 0x19dc2fa86b9019e) (w 0x186c31086230bce 0x32412684230426 0x25404e802703a2 0x27ac38f4031807e)))) (q (q (q (w 0x6743a8839f0756 0x2742b483fb11ea 0x1cbc2a88aa30272 0xdd438c40c9865e) (w 0x1e5c1a1872104e6 0xf8c22981a50756 0x1cbc06483e507b6 0x1544551803f065e)) (q (w 0x43c02880c6819f 0xfac21787150ed2 0x2743df803f012a 0xe3426485228207) (w 0x16e42da88f9093e 0x15ec2e6859b0b3a 0xf1408181a50abe 0x17d44228545009e))) (q (q (w 0x33c3f687e90c46 0x186c41785e70d72 0xfc10981d10846 0x40e01885511546) (w 0x1fb41ba87390fc9 0x20bc2f386b9019e 0x84c0e884230c36 0xc42a88aa3007e)) (q (w 0x1b5c095840e821f 0x1f9417283a90712 0x116c23887690c9e 0x40c08781a513fe) (w 0x154455180cf0fda 0x186c41782130062 0x1ae431086770c12 0xfc0e884230bce))))) (q (q (q (q (w 0x98c1c48308819f 0x2540a3842b05ca 0x179c35c86210cee 0x40e01f81d10846) (w 0x1daa087c2630611 0x9c12684690206 0x1fca081c09d0f82 0x1f8c52d81030e72)) (q (w 0x9340188551019e 0x1ce443d4031804e 0xc4c3e585d30922 0xdc435c8655034a) (w 0x108c10983970bce 0x33e04e803f03a2 0x1032019c03306c9 0xc4013809d019e))) (q (q (w 0x1d2c14980ba8063 0x15a40028003097e 0x1032067c32f0aa2 0x1452081c027013a) (w 0xdc43884119819e 0xcbc3a681cf02ca 0x2841b881b683d3 0xce414a825d052e)) (q (w 0xee4087842a836f 0x1724007876508b6 0x3cc54c83ed06e2 0x29440e780d1034a) (w 0x6dc519874d03d2 0x12744e683c50122 0x27401f81d10ad2 0x15445518139065e)))) (w 0x40c39c80790ba6 0x274269809d0232 0xf38062 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1823994134176776196),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,76776124611458376775385220),(12,314471832664642107693014097961),(13,8302030245798761529416),(14,486445391383273513),(15,9408979023553701060770),(16,16913277052),(17,628950012817080541043446350025),(18,10604437637),(19,2072807),(21,340322912878049595222002457726033773895814),(22,8560320695476474683588),(23,11474338740137854648361),(24,15502852125),(25,76170259695022525572415518),(26,59489565169092874325779411905010057288),(28,16174153800),(30,126457260597391),(31,52),(32,1108007568553951367),(33,917576),(35,157163663628278084865142799906943822028378356607807664086428745794),(36,16979599447),(38,15369691337),(39,67),(41,20740328866477978879330720063060175750166476196351311822258242),(42,16510755045),(45,609140252142318315476731732115),(46,13208440776058035019846),(48,32038969451239472898433028),(49,140204712763580),(50,389300641935232441916208542080267184160785),(51,2576175538829722858161565606379537),(52,67103020796430335752716433),(53,139104060407969),(54,68009715161149554038136982),(55,463926290513469462),(56,13208765033582005379113),(58,316951037953331121976131436582),(60,917601),(61,124825391359385098214801449),(62,126033542186047456325828627),(64,11400664367031531569212),(65,631423777459952433327421112520),(67,1139531666299584700),(68,911162559226249511320005509161),(69,1466523),(70,116010960257179),(71,72543740499637508886487197),(75,140203236450511),(78,1892553),(79,37783433354946639397535773),(88,762647537982355846428642156585),(89,140202162659535),(90,103364830945329),(94,21270000971880375883730585089565392964),(95,107598678099293235598630980),(97,122060220833990),(100,1040455223880638677),(101,115460643593078191449555006),(102,89464347758918368374218773),(103,1040449725718044805),(104,4722938508748106670111),(105,1031448024424554697),(106,419247152002633912475140212974032112369668),(107,1031441426750709908),(108,124826313813712613929631785),(110,1139528917520589001),(113,314474553079768619037713752093),(114,9408947495057036632279),(115,9298167940976609992911),(116,623994323614149801949261340872),(118,62870636581021727692275848),(120,107599010140683813456879657),(121,127008022208598),(122,4058747622506614882345),(123,69290329750484750654796701129463210025),(124,316946806196426611259936636945),(125,123709958095005),(126,1139548160853319900),(127,89464237222577361335427080),(128,210564999979039),(130,1135039063399170237),(132,9408979014206107541666),(133,1139534415615606868),(136,14056914437307206254614),(141,1139542661952872654),(143,8302003224201131188381),(150,628946386297930165078958817439),(151,886439425257561279649062641747),(152,1139534414541717664),(153,11363757363134139375652),(154,68010121084113462272213138),(155,1013427027905683604),(156,1966243),(157,316951037621258197951054159903),(158,123709488234655),(161,77078356133924276428005582),(164,107598235323386772274356229),(166,51510160965148391581751650419803832326),(167,11544076420),(168,139649050722388),(169,1031441426616492230),(170,11437553347727341248553),(172,1144037465621373086),(175,1148557009375387855),(176,13208364209916567166983),(177,115457138711704185628008527),(178,1040449725516734599),(179,108505815185863076356096080),(180,8191322759755786788996),(181,10470203527),(185,3800484189479333339156),(186,37480611392548597034950684),(188,1013428127416975519),(189,9335083949321390563534),(190,16510656713),(193,93998336402091954315771942),(194,1013430326977101983),(195,9408947495057036656859),(196,76473561187221733714968733),(197,1148541613863674013),(198,10920940922624901677063),(199,38387674921849366805651497),(200,14020102025498287898675),(201,131955757547617),(202,9372031484513433788581),(204,120960574963908),(205,77078356160953570572337314),(206,999920077985456290),(207,131957302001805),(210,17047543934),(211,1148553159608090783),(212,1031445275242733700),(214,10957937993567776972841),(215,9408852905718818521222),(216,963856087936049173),(217,125358553464929),(218,123159530176599),(225,174245343525695838983214428212186218528788),(226,626471412470822091204982997137),(227,1013427027636887697),(228,123709756670112),(229,9335079439674045530165),(230,138003609215111),(231,131951194325124),(235,123709823770784),(236,14363033640),(237,8892344074405139898569),(239,1387141674136010772),(240,316950433158348394485227364388),(243,16576921686),(245,34154847907997603707797526),(246,463926292661051433),(247,1015860),(249,11437512807084357656598),(250,3449191),(252,1098998719897436295),(254,954848891298914397),(255,8486502191235465855176),(256,1013431426489106472),(257,4103511361706824297865518482581042586588905538),(258,9408965509455546138830),(259,68009456776100639213527081),(263,11363433064927097757716),(266,123709488226449),(267,117661166739542),(268,77078097884006441846825117),(269,609136020496080757307890385030),(271,1144042406913278024),(272,125908377215139),(275,1031445275377049801),(278,140204712927451),(282,105014904504479),(283,140200551743650),(284,4685977454512118865961),(287,9408965512752537133215),(288,14093884498193834369118),(294,16912449632),(296,122060220833927),(297,1108007568822427798),(298,1044961022799544452),(299,11437512807086639456297),(300,139101979844796),(301,887298196832829572),(303,80273342496881),(304,124804368744580),(306,1391677159399276566),(307,886400735609443500039457857577),(308,31133566403653505653219348),(310,9335097462319832735945),(312,8117526773515532419205),(314,8043739796118229385349),(316,954875284611965060),(317,1026932878649892996),(318,1026937276696404100),(319,1026937276964839556),(321,1031445275242373253),(322,1013430327111753888),(323,12027664488512367419398),(328,1139548161054572705),(332,1035941177416278150),(333,77078245480481431196590214),(335,1013431976244912329),(336,572025878662783007),(338,1108009218089869447),(339,17114734821),(340,1085491219147260063),(341,60452120723884629616558133),(345,1044949476249731207),(346,122408425186410819356295234),(348,9076811512392852275335),(350,108203399286036679835312166),(351,1720445434923434043),(353,770037394747716157782482468902),(354,123159530102868),(355,1139538814199095509),(356,8043748803320638677191),(360,11363757328498919055401),(363,76473413554725100279365792),(366,117661972045910),(368,120960709206164),(369,1013430876867518665),(373,31435797993673398306545684),(374,3800484181234002862121),(376,76170813164932815995183145),(377,8301967182756507279510),(380,73752592523262043945484401),(383,131957436235919),(388,120960709206212),(389,123709958037661),(392,584376917884791657619460227261),(394,8302016732800453058632),(401,1333122119449780260),(402,9335079440223869403293),(404,7707625167042290613441294739210269),(405,8458292205869720520899562402390057),(406,117661972529180),(415,9335020892325443321969),(416,1148544913673674942),(418,120960574849172),(421,1080981019094589574),(422,1130537661654278292),(424,292182261315732151377418469398),(425,1139528917520195732),(427,122060220711062),(430,1013428127551529110),(431,9002970490153102188677),(432,11363937525265001259058),(434,122060220833942),(437,109961632456732),(442,14020097521898996146236),(445,1031445275242733716),(446,9408979023552895901858),(448,1098999269652930707),(449,2150173130585465956269840052797468),(450,8412296331790058815575),(451,1013430876196020369),(457,9298113844446847803421),(462,15385161086951250894877),(464,139103322226907),(468,10920981455571303825425),(478,1139536614907355324),(479,1387177408733814804),(480,16980443351),(486,871548476862218107113712123935),(492,2150173131189928875084353894891550),(500,76775276074692850508800041),(504,16175112407),(510,88517128732700),(518,138551887888481),(520,126034501659974902867107860),(525,14020097521898996146268),(526,123709488210079),(527,1080994217999245484),(529,1387177408264028189),(530,9335137994714465665188),(531,86871553130629),(532,981901280825409620),(533,2535581006341135157492696559722516),(535,14362591255),(536,122060220211335),(537,1108005919286091926),(539,1062977070777794724),(542,14093884498193834369086),(544,75868581696523863821312205),(548,1139543210634485821),(549,1139548160853319868),(550,1391629878520086536),(551,1099005867796832419),(553,131956026753228),(554,762647537650246963435265237012),(555,123709957972128),(556,8855450585157538005193),(566,1080987620459790493),(567,8855450586257451884689),(569,125357748158549),(570,139651399532629),(571,11364158223640867872854),(574,9408852909568250470560),(578,134705074331846),(579,463926291117547561),(580,1646704),(582,14020102025498824892508),(583,14610330271413866733609),(584,14020102025498287898684),(585,13208364209916567142441),(586,116561655029844),(589,279807395833728110513388732462),(590,604183656134306367772067905668),(592,9408852909568250470591),(593,93701159823486683441709097),(594,1974473),(595,1040455223679312073),(596,1080989268317118537),(601,139104395952301),(603,9335083946569658286237),(604,963857187447513105),(605,604183655802242449297380663428),(606,1135039063399170220),(615,4722938507099443208239),(616,169330495365156),(617,14228717665),(618,9335043410326197608596),(619,117661971955785),(622,131955623329879),(623,17114833128),(624,1080995317645164718),(625,76171182104325591764902084),(626,1144045712428351662),(628,140204511518879),(630,9408979020253958357180),(632,1099005867863097430),(634,127549120872488),(635,1085485721924173908),(636,9408920465212263964832),(637,631425288949317887835567218888),(639,8302034746648602861719),(641,316950433490340221827147997225),(645,1148536116775346326),(646,1148557008301646014),(648,132506520821961),(657,314468809833471633322033012780),(709,102766849015396963443163156),(712,4237315833064344092732280400734514098184077358),(714,419247152002633912475140212972383449022470),(726,139104060407996),(727,76472860120867245435125800),(728,169330495422517),(733,1139542661885763732),(739,140203706269886),(740,15571017941),(741,9298239987020003795016),(746,9335065931074254782664),(748,1787965337157812228),(749,2150190453584585897409895756611588),(750,76776124706041667142738133),(752,140204712829085),(753,1032480683002443303965184925716),(755,3547445),(756,1031445275242807497),(758,1769972931565568044),(762,3514649),(764,1098995421161300116),(765,262470492037476332793191841836),(766,3514655),(771,139651399532641),(772,3481897),(774,170430141284405),(776,1783483730447679532),(778,1819512527466643500),(783,3121461),(786,115154169283443240294711316),(792,1013427027905683616),(793,1098999269653364757),(794,139100905914530),(796,1108009218089869462),(797,218257487486980),(798,51509735027119074660946957828498800644),(800,3252551),(801,3318087),(805,1013427028241186973),(806,886400735277397600362601693191),(807,1026938368556441637),(809,3416405),(812,89464348029142593159110694),(815,3252569),(816,120960977641668),(817,1148557009174143191),(818,604183958476455246671172452557),(821,3514721),(823,1026900988382969956),(825,3416421),(827,3481957),(829,2596435665512741196743906431467556),(831,140201759989950),(832,3481959),(837,900800198816596040),(842,3481969),(843,954843394345042004),(845,124826092412252981700476978),(846,118211795779732),(847,69521536662590575531843744),(849,963850593599782998),(850,1035908187637710950),(851,1008886589873487968),(856,10920927395334150496294),(861,911162559152462536124544712745),(862,2576175540341064627155384631164976),(868,93394131800751464596078652),(872,9003024534998502449353),(882,131406069620886),(885,89767096033440752204529702),(886,1032518465439133596883513319444),(915,140204511576254),(917,14093889002892771991583),(919,1040455223410835663),(920,1085491220154384591),(921,126034354072493372836585513),(922,13208440776058035019817),(924,1892581),(928,139104396026076),(930,35062649253004378745634824),(931,1085491219550281888),(932,1612349146651205673),(933,1108003719927685270),(934,1108003719121903763),(937,13134545706772720951337),(941,1008926177124515936),(942,69219231389185426411004063),(958,11363649242107862130708),(966,8043748802220925706402),(971,170432825565215),(973,38690238422648848235536425),(978,14228717608),(979,886403455877045606638934573094),(980,116558701961237),(983,14228717655),(985,9335133490567028842644),(986,17114661077),(988,4317033566388563001366),(996,1035947774888738918),(1013,119860593524776),(1035,911162558709700142109169156143),(1037,945824880326280696912056664111),(1045,1080990367828746281),(1046,1148536116574019782),(1047,3383607),(1049,3416445),(1050,93394057986749173678776356),(1052,132505581297865),(1053,1396180759832076310),(1054,1062977070778040516),(1055,140204713017564),(1056,1026935627428962436),(1057,38690238422649950498627625),(1058,3383679),(1059,3137917),(1061,139104395911369),(1062,21270183535851543029125133690326450256),(1065,8744711522236567945300),(1066,9335115471769801638038),(1068,1148557009576755388),(1070,16980558056),(1071,16510681301),(1072,140202833838239),(1076,2548021),(1077,1135030266232430748),(1078,76171440408283870276526281),(1081,1148557009576886460),(1083,1396172513494868009),(1085,8855464086055177527368),(1086,2596462902913799249707862003007568),(1089,1139543212245614780),(1090,74357129229031411410845828),(1091,1031442526463664276),(1093,1085491220019675281),(1094,139102516387987),(1096,3416373),(1098,9076766473647195152519),(1099,139102985756733),(1100,3383655),(1103,1148557008301629628),(1106,38690238463179045388828701),(1107,309519165997544756919495245870),(1108,93394242494730004807254076),(1111,15571149013),(1113,8560320698775009566884),(1115,140204511707326),(1116,16376463591),(1117,1148557009711120606),(1118,21104030026474001425656910898503426065),(1120,140204511576223),(1121,13614165527149926465572),(1124,1396180759832076326),(1126,9298240000214143328352),(1127,115460643597584540124455015),(1129,9335115476717939490980),(1131,3547447),(1132,131956832010345),(1136,1387155418031472676),(1138,73753182904656193364787365),(1139,1148557009711120574),(1140,1098995421160382485),(1143,1139534415213011077),(1144,76171440408285519812329668),(1145,114852675792889672457035868),(1146,1108007568553975958),(1148,114852675792889672456642605),(1149,21270224100671354795366779500466921513),(1151,4280036472357084635156),(1154,139652204838985),(1156,1098996520874180756),(1158,1112516666678870180),(1159,10920981438529343397926),(1160,115457138711704186299146334),(1161,111228886940776205038501992),(1162,3137895),(1165,1108009218089869510),(1166,2535563671855448907461402672087084),(1168,109960826789897),(1172,37480611401557445557133340),(1174,316951037621258197951658237993),(1177,1139534414541824160),(1178,11400551763843016368132),(1180,38387195256953955630260244),(1181,139104999874717),(1182,1013428127618302111),(1183,1085491219684516000),(1184,1013430327111319709),(1185,1148557008569884834),(1186,1148557009710866622),(1187,8855473099851636269140),(1189,2576175539736601708340870654853168),(1193,940873120095352198416231268381),(1200,38992211623136575858581545),(1201,8855391997672062066729),(1202,8855337954475728314409),(1203,67405731970289092424966277),(1206,9261364533069014925476),(1207,123705862979614),(1208,12684927108),(1210,1148557008100319422),(1211,140204712845471),(1212,2941237),(1213,9335137996365948010660),(1215,1148536116574019785),(1218,76472970819349935096955080),(1220,9335178535358992711837),(1221,1396180759832051743),(1222,1013430876330598559),(1223,107599010140684363347304516),(1224,93091567993669817861308421),(1225,9076811512392852299977),(1226,114852675792886372512530491),(1230,1148541613930782880),(1236,1139534415481012383),(1237,124809201172684),(1240,1139536614571745468),(1241,1396180759026647071),(1243,76473561182722535221584076),(1244,16980435031),(1245,981902380337037398),(1246,139104060350621),(1250,11363716799951167463444),(1254,73752887671172173986431108),(1255,68010121088617062100770900),(1256,93998705413544518783582270),(1259,15348200033261596213265),(1261,8228216247351033626654),(1262,1013428127551529120),(1269,1031444175731146949),(1270,9076766473647598149791),(1273,15436906723),(1276,1080989268317118505),(1277,8264789925497070297129),(1279,17114759400),(1283,1067478469435760772),(1287,1076486768202145926),(1290,1013423729102028959),(1292,8486484173537817460935),(1298,128453091209504457470115888),(1301,911162558709718157058575302673),(1302,609136020496080754009288392838),(1303,115457138711699237825658942),(1305,1108003720128938134),(1306,1607818055877165076),(1307,140203907473567),(1316,1085491220154228896),(1317,628941550151875797352506310817),(1319,1013431976714690761),(1320,85772041625732),(1321,1098999269653364869),(1322,120960574963845),(1324,123158724870231),(1327,990909029500035205),(1328,139103322202327),(1330,1139536065151541448),(1331,123709823779005),(1332,93091568137790504300855325),(1335,139104060407965),(1336,1139536064346128471),(1338,1148550410023714975),(1340,1148557007630540963),(1342,131954818023511),(1343,1139534415078768788),(1344,126457259802711),(1345,1035942826683719814),(1347,14093884498193834369055),(1349,314474553264290111771061764137),(1350,38690238422648847765676061),(1351,140204109078729),(1352,139101979844765),(1354,1396180759832076319),(1361,16376537319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569906 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b4c10a846d08dd 0x51c20886050752 0x1d944fc887b0f86 0x1bbc02184e70e72) (w 0x93404e803f0f82 0xfc04d836f004e 0x69404b84528207 0xc2438b87970772)) (q (w 0x98c0b281f9105e 0x1df421586a70c36 0x1fec25480910142 0x33c55189cd0ed6) (w 0x1bd43f98551065e 0xfc0e887c10fa6 0x40c013824d013a 0x210420a410f8e72))) (q (q (w 0xcbc1d7864b019e 0x19c0d240cf813a 0x105436a83e30602 0x114c236838701f6) (w 0x1f743b381291282 0x694180894a8233 0x25c20989630712 0x4641f0821503ae)) (q (w 0x22e422d87dd0932 0x51c09485451546 0x34204bc03f0ece 0x6943ee81198b9a) (w 0x1c4c1e283e30632 0xecc0bc80fb082a 0x25c295872f0852 0x4a44a080cf0faa)))) (q (q (q (w 0x4640d24097807e 0xf941f186ff0dc2 0x15440648aa3078a 0x1ce408780970de2) (w 0x9c126803f0206 0x275a04bc03101e6 0xe1c04886d70822 0x21040fc800f068a)) (q (w 0x1f941d783810d46 0x28c19882748193 0x1f9424c80c914aa 0x116c3b4864f0fda) (w 0x2a8c39c841503ae 0x15a42a883af10be 0x9c3f7809d007e 0xc404b86f30252))) (q (q (w 0x27404b87bf09ae 0x3260dd80fe8063 0xc4067c3710fc5 0xc604e80970f7e) (w 0x2d4306409786d2 0xc04314869109fa 0x81c1d7841501ee 0x84c37783670f82)) (q (w 0x11ac3cd87bd0412 0x126404b876506c6 0x2d6018809d007e 0x1ef4079c471115d) (w 0x2743e1803106c6 0x2d60188369016a 0x103c0eb83dd08a5 0x84c47f40ff870e))))) (q (q (q (q (w 0xd04377822b012a 0x6e2a2801b075e 0xea404884110c09 0xc5416986d3068a) (w 0x103c0eb83dd08a6 0x21ec0a3801b082a 0x1ef407987c313f2 0x1f043b28363040e)) (q (w 0x139c018809d007e 0x2d42e681a50ba6 0x93a00dc03106d2 0x10341264031823a) (w 0x6e04e80270036 0x6e00d80970085 0x9e27c899d08d9 0x159c2e284fb0b8d))) (q (q (w 0x13fc372409787c6 0xf8c0a186630166 0x2d617483d8813b 0xd62079c39f0cc1) (w 0x10f2081c337016e 0x1e5c11988d70d8a 0x1abc1838052821f 0x126422e88f3109a)) (q (w 0x15ec20c855b0986 0x100c0b3804680a7 0x9040b18053072a 0x15ec22e84190ab6) (w 0x13c2023c4c30932 0x20443eb854d06c6 0x27fc3bc40538036 0x13e44ce820082cb)))) (q (q (q (w 0x6962b5891a82cf 0x1faa0dbc3bb14bd 0x1054207831707b6 0x43c01f41e993ba) (w 0x7e600d80430ede 0x104c38483e30ef2 0x16bc3bb8317083a 0x91c3b289dd03d2)) (q (w 0x9262b781868447 0x10f435f839d007d 0x1dd412487790b9a 0x129c373831d0ede) (w 0x1fac1d181c907b6 0x16bc3b387770446 0x8ac4ee81e90402 0xd1a0e4c765048e))) (q (q (w 0x16241d285550056 0x88e1b6876a83d3 0x8f40ff80970ece 0x120400d83f7146e) (w 0x139c1b7803884bb 0x1274128842684eb 0x9d43b3855106ca 0x974240847b0e52)) (q (w 0xa2e1b8876a84bb 0xa36273803907c6 0xa34149c3690ed1 0x1e92146c4e70072) (w 0x139c01c829d0b92 0x139c1498038852b 0xa3412e8294852f 0xdc401c425d852e)))))) (q (q (q (q (q (w 0xa2c01c428d89ce 0x1d04532428b89ce 0x139c01c829d075a 0xe414e87a5052b) (w 0x1faa14bc28b09ce 0x25bc0c287470552 0x1d1c3f542a98e12 0x1da40948941127e)) (q (w 0x224421183690dce 0x1d9c15487970c52 0x74414b877704ea 0x1de42738039007e) (w 0xd0a01cc28b04ba 0x1a7c061425d93d6 0xf943d282758036 0x48c14e83690ed2))) (q (q (w 0xe7433e805c8517 0x5f401f82810eda 0x6c3b7856b034a 0x76401c87750b9a) (w 0x1b9c1bc88c10ef2 0x16bc23687eb0eee 0xe4207841305aa 0xa2c3b28123142a)) (q (w 0xf940ec405d8ece 0x18c43f5405d80ba 0x1d9450a805d030a 0x9c202ec1230516) (w 0x4a4052816b0536 0x14e4197808507fe 0xa7c31881370a66 0x8043f583170da2)))) (q (q (q (w 0x4de2a8805d0036 0x12401f8101145d 0x8cc3b680e30eee 0xf9c17a877902a6) (w 0x1dd400d876f078a 0xc3c02e87090072 0x38e09486e7021a 0xa7402e81f90e11)) (q (w 0x15e4364842282a7 0x12642a081d10426 0x91c3b6803f0e4e 0x54c3bc816508fe) (w 0x102c1c483ad0eee 0x154401c877501c6 0x38e09486e7061e 0x5962b5832f1325))) (q (q (w 0x1de41d681530eed 0x1da40718167082a 0x38e01c830f02ca 0x61a0a9c2bb136d) (w 0x59e00d856707ba 0x21140b38a870ef1 0x12642a080bf0ce2 0x98c3b681530eee)) (q (w 0x80409b80f301a6 0x1dd400d876f01c6 0x154402e87090072 0x17740878776817f) (w 0x13d42b58483007e 0x1dbc3bc83690ed2 0x1c2401c87750036 0x2fc3b2833900ba))))) (q (q (q (q (w 0x3ce1be817a81c7 0x1da454a822b012d 0x108c30d8369105e 0x1d9400d876f0ac6) (w 0xf8c149409783a2 0x1ddc04b86e70616 0x59c241803f01e6 0x1d94071856713fe)) (q (w 0x6c3948551017e 0x25e02e87090072 0x25c0ec40bf8f4a 0x27c0c586e681c7) (w 0x1c9c29c857912fe 0x74407183e30392 0x5f43b68499007e 0xe43ba80bf053a))) (q (q (w 0x27e2b380970ece 0x50c1f184a112e9 0x6c04f877703b2 0xab204fc0970072) (w 0xc3c17182890b16 0x44c06387a5008a 0x8541f086cb025e 0x32c22040458ece)) (q (w 0x1fac1d885ab0af2 0x1b142d88209008a 0x224432986810bea 0x18a4316862f11ae) (w 0x2a542a5809b08b6 0x8cc0f7885d0156 0x15340ec856b14c2 0x1d9c02e87090eee)))) (q (q (q (w 0x1de4261855b012e 0x1dd400d876f013e 0x43c3b740458072 0x1c2401c87750036) (w 0x11404f877900ba 0xee41844045807e 0x98c22e898e80bb 0x1dbc11383090eda)) (q (w 0xa8401f40978036 0x20204fc0450ed6 0xee437384230426 0x9ac24c83090712) (w 0x1fac3b6803f03a2 0x6c4bf80e502fa 0x1d9401c87750ba6 0x1da4197856b06e2))) (q (q (w 0x1dac1b6876706ce 0x211c20d4081808a 0x2fe2e98541008e 0x1b9c1af80a104bd) (w 0x221c01f81d1114a 0x154401c87750ba6 0x27c38488950af6 0x1d9c19780810ef2)) (q (w 0xd9c3b4856b06da 0x1143b583710eca 0xe243398096813f 0x150402380bf0d7e) (w 0x2043bc809f0eda 0xdb43b287690ece 0x1dc43b0837106ce 0x1dac2e9801b0ede))))))) (q (q (q (q (q (q (w 0x11e01c8775008a 0x54a040c0450445 0x4043954097874a 0x27c4f68708813f) (w 0x25fc3bc84c30ba2 0xcbc06e80970fd6 0x1dbc24180810ece 0x1dac01c87750036)) (q (w 0x15ac2bb803f008a 0xe602387770a9a 0x46c023c9eb0611 0x5f41b887648103) (w 0x1143b580390ad6 0x1141b3876a8073 0x22ea01cc0390ed2 0x15bc1f9882d05ee))) (q (q (w 0x1a61fc8068808b 0x104c430867f08d9 0x32e11e83eb0252 0x178a071c3e10e61) (w 0xfb404140f38a8a 0x149c4b640838582 0x44e18d89ce8203 0x29a209bc01b0fad)) (q (w 0x5040ef415383a2 0x1af40e08768830f 0xc6c23184c30dae 0x158c1e287f10602) (w 0x103c43084150f7e 0x6c3f383ab0c62 0xc0445e86d68317 0x156c20a83870ed2)))) (q (q (q (w 0x72600d87e70986 0x1bca0ecc5b1007d 0x74402f81ef8846 0xc8c09f803f0342) (w 0x224430486d708ee 0x18a431681bb0382 0x56c251842f03d6 0x8dc11e89430fde)) (q (w 0x1f9c39f822b0476 0x8a202fc7690036 0xd0c4d580eb076e 0x29c3e881a7020e) (w 0x26cc0f885b10e2a 0x5dc0c088d70bce 0xbfc22184e10d0a 0x22dc10484c105f6))) (q (q (w 0x93c29d84170b8a 0x4fc0dd843b0202 0x153c2738323121e 0xfc0e8805f08ca) (w 0x79c3b4815b0ac6 0x17e00d87e70fe2 0x82408d85b10fa1 0x3ae4398945107e)) (q (w 0x4061d383b908a5 0x1efc22184c300bd 0x11ec23f84170fda 0x158c21b843b08b6) (w 0x6c3f3876902b6 0x182430d88990a9e 0x7bc3f7405f8c42 0x85a0c0c3b70772))))) (q (q (q (q (w 0x1df43f2843708fe 0x77c09f85a503a2 0x16c43e883ad0fc6 0x9bc10b41a18412) (w 0x1f441d687e30342 0x1df43f282090b62 0x1da401f81d10362 0x1f8c1d684d68343)) (q (w 0x55403041ef86e2 0x110a030c1d103e2 0x194c340833d0a3e 0x130c03086290c5a) (w 0x82c0a2817d03ce 0x1f440ec854b09a2 0x1efc021826f08ca 0x1e743f4826303de))) (q (q (w 0x6c3f3815b0ac6 0x1f94379820f0712 0xfc0e881b10efa 0x38403e41d98ed2) (w 0x123c31d85d9018e 0x1efc028890f02c2 0x147c20b843908fe 0x1fb423284c30886)) (q (w 0x1fa409f8145084a 0x56c2b181d10f3a 0x153400d87e70ed2 0x1824314803f0416) (w 0x18bc2fa862d0d02 0x143c23287a680fb 0x1f419181e50086 0x6c3f3815b0ac6)))) (q (q (q (w 0xfc0e8877d0fca 0x18b434086090ed2 0x112c27685c480fb 0x79c2c38943128a) (w 0x5ba070c73f0fe2 0x58623284c30dd6 0x109423d8195029d 0x79428781610fda)) (q (w 0x158c00b81450096 0x16cc00d87e702b6 0x7443be87e501c2 0x20f200bc769007e) (w 0x11ec22584ab0a6e 0x82c03e8060829f 0x56c2b1879d0fd2 0x384107801b0fce))) (q (q (w 0xfc0e8877d0fca 0x18203ec0170ed2 0x174446b86c3057e 0x110c3f186850d02) (w 0x78c3e8850f077a 0x1194261807d0b62 0x38400b814f0fda 0x1df43f281a103b2)) (q (w 0x1fa437981b1041e 0x158c01f81d10f3a 0x6c3f3876902b6 0xeec16e87e2802f) (w 0xf1407d4195876a 0x7dc2e885bf0fc6 0x78c0f28175057e 0x1a0436284430a1e)))))) (q (q (q (q (q (w 0x7443f4862d11ae 0x37c2c9815b0ac6 0x12dc0d185ab0af2 0x1fb426184650e7e) (w 0x125c00e87e5029e 0x1f9c3b4803f0b5a 0x89442c87f10036 0x174407c41758a9a)) (q (w 0x71403686d70fc6 0x2a4056811d029a 0x8ac1178715014e 0x1fa446489b303e2) (w 0x1fc40e8879d0e7e 0x8942d6849710b2 0x26c26a87d080db 0x119403681750122))) (q (q (w 0x12dc25a87ed1376 0x162400e87e5029e 0x6542d685ab092e 0x56c2b1803f0e7e) (w 0x153400d87e70ed2 0xd3449d406d844a 0x26c0d887d10776 0x3e62a6803f0122)) (q (w 0x16ac216852f0aed 0x5d62a6814f8b5a 0x5d20cac225032a 0x9a43f28195002e) (w 0x1da401f81d101f2 0x224400d87e704c6 0x79c47341758c52 0x110c26084c30fe2)))) (q (q (q (w 0x82412181e30a1e 0x1d043f6846502ea 0x6544488681002e 0x56c2b186290c5a) (w 0x74407c82690fca 0x1f9c1318769007e 0xb6c22941758036 0x20fc2c3823f034e)) (q (w 0x1820cac7f103ce 0x5b40b781bf0096 0x77c310860902db 0x18d40ca822f029a) (w 0x1e7439f87e90412 0x26cc38a88c90456 0x5d40f880ad0152 0x1fb4232815b0ac6))) (q (q (w 0x3e413487e50e82 0x1f9c131803f03a2 0x15340a787690036 0x98c07c82690fca) (w 0x1f9c3b4803f03a2 0xeec3e840f98036 0x53e01f84d1002e 0x10c23280c502dd)) (q (w 0x65631086090646 0x7440ba81f1029e 0x1da40ad8563007e 0x53e07c801b0fce) (w 0x26ea0d0c22f0299 0x1fc40f381a7128a 0x3e416c814f0342 0x8ac38a80a9015a))))) (q (q (q (q (w 0x5d446489b303e2 0xfc0e8879d0fd2 0x1f9c3b4815b0ac6 0x17c07540f98036) (w 0x144f98971096a 0x22c04680db0a7a 0x87400f81b9020e 0x18c12582250c6a)) (q (w 0x251447381a71376 0x7c42518715014e 0xfc0e8873f1366 0x1f9c3b4815b0ac6) (w 0x79c07c854d0036 0x110a002c7f10b0e 0x1fb4260850f08ca 0x82400f88e703c6))) (q (q (w 0x1b407089430362 0xbc44886810fca 0x79c00286290c5a 0xfc0e8873f0fe2) (w 0x1f9c3b4815b0ac6 0x1f2002c0f90036 0x143c0f1801f8412 0x1fb423284c30886)) (q (w 0x1bcc0d8801708aa 0x224434087e500da 0x744314862d005e 0x1da40ad8563007e) (w 0x1407c801b0fce 0x6c400f81de802f 0x53407c806d0de6 0x2a400288c9045e)))) (q (q (q (w 0x7c4056879d0fd2 0x158c01f81d1002e 0x6c3f3876902b6 0x10c232816c803f) (w 0x7c31086090646 0x8bc05480ad029a 0x1400b88c903e2 0xfc0e8879d0fd2)) (q (w 0x1f9c3b4815b0ac6 0x6540f840058036 0xfc0e8861b105e 0x1f9c3b4815b0ac6) (w 0x5f43df40178036 0x1f440c580ce803f 0x1a44dd801f06de 0x5c40e086d70242))) (q (q (w 0x11943108609018a 0x1c5411581a7014e 0x6840f387f11366 0x193c3f4879d1192) (w 0x7c405480ad002e 0x158c0e8861b105e 0x6c3f3876902b6 0x17e01f80050fde)) (q (w 0x6ec28482d3086d 0x1444dd8171095a 0x10c23d8a7508ce 0x79c0d3805f0fda) (w 0x4fc32781a10fe2 0x1c5405480ad002e 0x23244d981f10456 0x186c310882f0c12)))))))) (q (q (q (q (q (q (q (w 0xfc0e8879d0fd2 0x1f9c3b4815b0ac6 0x1543f640178036 0x79404c863c80bf) (w 0x23240aa81a1045e 0x2a40ad856303a2 0x23a43e84063815a 0x8242d881e30b42)) (q (w 0x6ec21a824f092e 0x18241918171027e 0x18c314862d1066 0x159c0f3812d0af6) (w 0x11ec02f85310a66 0x1e7439f87e90a9e 0x1fb4168854502b6 0x14400d87e708ce))) (q (q (w 0x10bc08e87690086 0x1fbc00b84230de6 0x17e01f81d1000a 0x1ac4099807b0c05) (w 0x15140ad87e50c9e 0x1a63b481d105a2 0x15140f188e90b41 0x8d425c86d680db)) (q (w 0x1f8c12783af1116 0x7740638371021a 0x125c257806d0412 0x14cc0f384350af6) (w 0x108c379873f0a62 0x20cc3f6847b0a9e 0x6ec191813f0c52 0x144316860902e2)))) (q (q (q (w 0x17d41b787d108ce 0x158c0e881f10c5e 0x5c034805f02b6 0x6c3f380050fde) (w 0x1543b48043007e 0x1f9c3f6804300d2 0x143f780170036 0x9043f8405f807e)) (q (w 0xebc07d80ff078a 0x1b5c09283710fc6 0x108c379890f0382 0x139c00287ef002e) (w 0x1b14316860900be 0xfc0e881f111ae 0x1f9c3b4815b0ac6 0x105c22140698036))) (q (q (w 0x1fc40c084c309c6 0x11fc13787b5005a 0x18b434080690f7e 0x158c01f81d103e2) (w 0x139c00b800502b6 0x6c3f3805f08ca 0xebc06740698ed2 0x1fbc00b84230de6)) (q (w 0x1b601f81d1000a 0xf143f881c9001d 0x3ec1ef80cb03ae 0xa0c35183710fc6) (w 0x5f43df806d0702 0x1bcc034842f023a 0x143f780170846 0x1194273803f03a2))))) (q (q (q (q (w 0x1da400d87e700be 0xdbc00f406d8a9e 0x35a00fc06d0fa2 0x2642036c8b306c2) (w 0x79c00f407b8132 0x3d441787e500c6 0x18440b784c70c06 0x1fa431d80c1091e)) (q (w 0x1194168815b0f3a 0x1ec00d87e700be 0x15140f281330ed2 0x74400b80050fde) (w 0x1a43f24063807e 0x13443e8806300de 0x1da401f801b0fce 0x8ac0184063802e))) (q (q (w 0x12f403a8715032e 0x43c26182db020a 0x243421a857b0b9a 0x7c298857303ce) (w 0x18c09f864f0a9e 0x1bcc02f84e708ca 0x143f780170846 0xfc0e8876902b6)) (q (w 0x182002c01b0fce 0x5140a088c9045e 0x20bc3048323002f 0x229200fc61b0c42) (w 0x42413f40318af6 0x6bc0018431055a 0xc3c15b809d07c6 0x198c09c814305ee)))) (q (q (q (w 0xc3c22c405f8a1a 0x184253824880c3 0x18e1f184131492 0x782034c5130579) (w 0x25fa03ec2110296 0x9ac184408b865e 0x440158012811b 0x2944052835d06ae)) (q (w 0xcbc292852f14a6 0xb241ad402b811a 0x264c15c80bb0c72 0xf6c01582528133) (w 0x2c03f835d0026 0x2954052402b811a 0x47a015c32f0056 0xae404c81cf063a))) (q (q (w 0xac52f80a10ad6 0xae170808d065e 0xeac1cf816508a5 0xfa015c8390056) (w 0x6c3eb80ab00de 0x86203fc76709ee 0x1c4c39d87e113b6 0x150c1098952811b)) (q (w 0x2761f1847c8133 0x18b403a868100d1 0x35203ac15b10ee 0x5040a2852104ce) (w 0x205a050c1df03c6 0x173c01840bb837a 0x5740ab85948063 0x19f435c84470bce)))))) (q (q (q (q (q (w 0x17342bd80f30b3a 0x31610985450986 0x102a063c0450101 0x159c0cd40cb80c2) (w 0x35618184f2819f 0x15ac0d282a50531 0x102c2208a1881b7 0x36a070c53906aa)) (q (w 0x4ba06dc01b0582 0x3ae261851b119e 0x27fa079c47f0781 0x8b406540f588fe) (w 0x136c22940cb87c6 0x32c331805f0762 0x1bc40540cb8056 0x2ac01c804d007e))) (q (q (w 0x3e400d881281f3 0x184065813d0e4a 0xb2065ca611096 0x1bc405821f04de) (w 0x6c01c803f1026 0xd8c05787e1075a 0xb6065829d0fe2 0x72c1d68a67113d)) (q (w 0x8b401f847f00c2 0xa7402189ff09ce 0x4161b1800481f3 0x32c016854d01f2) (w 0x14e42048354805b 0x32e2d485ad0a5e 0x1bdc36d820f00c9 0x224437685fd1006)))) (q (q (q (w 0x8cc4c586290c5e 0x7442af804f0156 0x1c6c00e871880cb 0x14a032c7a900ca) (w 0xfa029c45b08ca 0x6c01c805300ca 0x4a40958043078a 0xec449984b50816)) (q (w 0x164c1658317083a 0x125c015802d053a 0x8e530802280cb 0x9fc00580570559) (w 0xc3c1448215002a 0x94079802b0046 0x8c187835d027a 0x2e01685b300ca))) (q (q (w 0x2774242824b0195 0x56005828907c2 0x8c1d8806b1265 0xb42d9800b002a) (w 0x26a450a84288017 0x14c4389826d0246 0x1d40be847f0466 0x4dc4a381cb08ca)) (q (w 0x6c016804906c6 0x2c02184e70072 0xfc0058005053a 0x8e069817a802b) (w 0x25c0308a4b0829 0x1b1a032c555075a 0x18a430287970752 0x2002065c1470dda))))) (q (q (q (q (w 0x1c644dc8233125a 0x116c06587e5070a 0x9c40b580570562 0xf1417a81290256) (w 0xc3c0eb898d0122 0x10c03287b3149e 0xb42d9829d094a 0xfc00a83ad0016)) (q (w 0x259c052400b8072 0xccc09a8a4f1276 0x34c1bd80230a72 0xeb400582210bd2) (w 0x92c1de400b802a 0xa4200ac3ad03ae 0x2c00a89850a72 0xeb40eb8555056e))) (q (q (w 0x2c3d78004802b 0x48c1794023802a 0x7c4389822b014e 0x180c417879710ee) (w 0x1f744b187e1121e 0xdbc0ad856303a2 0x5c268402d842a 0x180c448882f00af)) (q (w 0x1f1c4b281710c0a 0x56c01687bd0f9e 0x236401c89210212 0x13c1f882150272) (w 0x158c21f80150016 0x11cc3ea40238046 0x8e00a800b0046 0x2c00d836f0f89)))) (q (q (q (w 0x8e00a8023026e 0x4dc016c06f0071 0x2ac011801506de 0x1d940f687c480cb) (w 0xbca069c01b0f7a 0x1bc24380a70456 0x4dc38981230072 0x8c069836f00ca)) (q (w 0x1f2200ac0150016 0x27ac18840238036 0x3f429b85390b12 0x1ebc53884ab1106) (w 0x2c00283630216 0xdbc2144065802a 0x34a079c31901a7 0x1ac20a40d3802a))) (q (q (w 0x3cc06983b10962 0x1940218a61052a 0x21a032c4e7002a 0xb5a035c3ad04b2) (w 0xaec035824b02f6 0x1ae03280150016 0x1f143e7813b0e21 0xf1401c83690086)) (q (w 0xe840b3824b030a 0x1ac22985890b56 0x2c00280491372 0x15541d68065002a) (w 0x12453085d48093 0x120a024c0150016 0x15ac2bb824b1362 0x2c1d8801b0a9a))))))) (q (q (q (q (q (q (w 0x36c229406b80ca 0x19400a800b00d6 0x9414c885480d7 0xb4c46989710006) (w 0xec409884b5082a 0x29842bb84530906 0x2c00d854d0ad6 0x1ae0358065002a)) (q (w 0x1ac530841d08a5 0x41400ac065002a 0x19424a87d080cb 0xfc0058049002a) (w 0xc012821a8017 0x2842ed864c8007 0x14840e981d5028a 0x119c0f181df0a2e))) (q (q (w 0x7f41c98700802b 0x1ae24c801c80cb 0x119412089150925 0x173404c40a18986) (w 0x199401140998af6 0x84c1cb84908047 0xfd41f7875a81a7 0x3740f4878c81e7)) (q (w 0x20ea07cc28f065e 0x114a082c55f13a2 0x10a083c3ed07e6 0x1d12084c29d04be) (w 0x74403782690182 0x19bc01f8541028e 0x42e23d81ce8183 0xe208ec10904f9)))) (q (q (q (w 0x6c35282630182 0x141430280c88183 0xe4272873300a2 0x96415b8209007e) (w 0x1a2c13d8841140e 0x3043ac884b14f2 0x19bc0bf8263039e 0x1a8c08e825b0036)) (q (w 0x30423080388183 0xda4337801b0d4a 0x9e2060c1090d16 0x172435140c98912) (w 0x1a2c0e7847b06d2 0x324060825b0442 0x73c23d854f089e 0x306060825b04be))) (q (q (w 0x3262b783f71109 0x3ca030c31d00c1 0x6c0ff40f387ca 0x3962b780e48213) (w 0x20a04bc555012d 0x153406740838ade 0x3d62a780f4819f 0x258208ec01b0409)) (q (w 0x156c545411f8ac6 0x496288886c8243 0x9d2096c54b02a5 0x119405d412f8056) (w 0x16e042805a8177 0x62042c12701fd 0x156c0b0401988c2 0x8e2ab802281ff))))) (q (q (q (q (w 0xcaa070c52f01c1 0x15040e140f781ee 0x31623280c4824f 0x42c060826104a9) (w 0x1a92085c1ed0cde 0x42e01c810b0036 0x30434e864b0149 0x3060858697065e)) (q (w 0x97c06080790d4d 0x3061b4804280f3 0xfc03c86a304be 0x162411289888217) (w 0x4ce18283cc8263 0x4c00780090215 0x24fc52480db0013 0x131406a400f88ae))) (q (q (w 0x35624c80f68027 0x24e04981d503c9 0x3de38b80ab00dd 0x221c3e94135912a) (w 0x93209fc0910136 0x26cc24c871712ee 0x158c0ad802f003a 0xfc0be81d10fe6)) (q (w 0x1fd42b380430072 0xe20a1c29d0036 0x98c4f587f305da 0x1d6c1dc803f0686) (w 0x159c519850b0502 0x154400d80830fea 0xbac01c414b865e 0x27ac3f9845f0832)))) (q (q (q (w 0xee4048834304c6 0x1fd41f9875b0bf2 0x53619785510036 0x27320a7c0a302d1) (w 0x54e2a88421004a 0x56c0f5807713f5 0x8ac123824500b2 0x9dc3fd85c70072)) (q (w 0x1fd40a987f3054e 0xbdc01e80a70f82 0xcbc0208a830212 0x242400d80c30ace) (w 0xb43f941538aa2 0x54c05b80c904ee 0x534020814f1212 0x1f043fa85670e86))) (q (q (w 0xcbc2a8801b0106 0x1f4c01f814b014e 0x1060a187c106de 0x1fd2064c5e10499) (w 0x52e24c801b003a 0x154454787fb0072 0x54e0be87f2829b 0x3242b3803f029a)) (q (w 0xd8c1b487d30f82 0x31a020c0410fc6 0x28b451940c7865e 0xc52885f88193) (w 0x30c41683f70eb6 0x1544197856f1466 0xa62001c01b0106 0x53615b85f902d6)))))) (q (q (q (q (q (w 0xfcc022886b0339 0x20c001814d0eb6 0x1d0c0a1801b0aa2 0x1ba001c32f0082) (w 0x5f401c87f3015e 0x1fd42b387e30083 0xda401f87c10036 0x1f02001c0030fc6)) (q (w 0xd8c1b787e30286 0x1fd2001c0030fa6 0x124a022c01b02e6 0x1e8444c80d9016a) (w 0x2d623284c30fee 0x5c27982e70585 0x16c4470891d0b2e 0x1abc30d868f11f2))) (q (q (w 0x1e841cc838b016a 0x7440ad855b0fee 0x8bc2bd84cf021e 0x2d623284c300ea) (w 0x15ac3e0804502a5 0x26c1b783630fc6 0x282022c03f0072 0x2e41e2835b0502)) (q (w 0x286197856b04a2 0x25a0aac2771211 0x123a04bc7fd02fa 0x51c3cd867b041a) (w 0x3120abc5450932 0x40406186f50502 0x89c09f838906ee 0x173401c81570fe6)))) (q (q (q (w 0x1fd42ad84c3012e 0xdcc00d856b0cbe 0x1ffc3fb87a10582 0xfc02287d30006) (w 0x12943fd834f053a 0x140c11785ec812f 0xe240e884cf00ea 0x11940ab87f3044e)) (q (w 0xe4261865d0cbe 0x1fdc00d87f506e6 0x17341a7829d0fa6 0x1fec00187ff0af6) (w 0x29c03787f2818b 0xe43fa874b02fa 0x3743ad801b0ad6 0x129404b80c50ffa))) (q (q (w 0xfc02287d3065e 0xb6057802c812f 0x35c486802904a9 0xb43f9826f08fe) (w 0x1f4c01f85310a66 0x1f8c00d87f5008a 0x6c3fa8041012e 0xa601f80970fc6)) (q (w 0x1ffc0a381ad0645 0x1f0400d87f50006 0x3ac34d402d8fe6 0x1062ad8899108a) (w 0x1c5a016c02d0071 0x9dc08580b7021e 0xb041e1814f0692 0x9440ce8365056e))))) (q (q (q (q (w 0xc3ff87430212 0xda43f1832f0aa2 0x1fec3e0801b0fea 0x9cc02e40978b26) (w 0x108c38b86f501e6 0x6c3fa81d1021e 0x31636285e700bb 0x15ec04b83c51222)) (q (w 0x1543fd80030ffe 0xda43f1856b005a 0x25e3e0801b0fea 0x30c0f882810305) (w 0x1c5c3a583f5014e 0x1d40e882330102 0x15dc01c82c702b6 0xcbc2a880970ffa))) (q (q (w 0x1fec26184630ab6 0x1f4c01f802d00aa 0xda43f1856b008a 0x6c3fa80030ffe) (w 0x1c5a04bc0290f82 0xf141fa85bf0466 0x124c03482810186 0x18b446b86810d8a)) (q (w 0x7443a580a703e2 0xb1c01c808102b6 0x130c04b88cd0aee 0xb402a87fb08c6) (w 0x15ac19787f50ab6 0xda43f1801b0aa2 0x1f4c01f80290f82 0xe00187ff008a)))) (q (q (q (w 0x1cc07680ef05c1 0x28c085402980ee 0x322016c353111a 0xec5194045865e) (w 0x6ac32c4037806e 0x271201dc1bd0d76 0x16c3c64069841a 0x374170810b0e9a)) (q (w 0x1fd43a1832f026a 0x6c4f987f30aa2 0x2061b787de80ef 0x2204bc2130259) (w 0x24fc00440a38e8e 0x3260918179030a 0x28e49f82850145 0x104c207839f00c1))) (q (q (w 0xf9c1ee800881af 0xd5206bc63101ae 0x171c29c81cd141e 0x22075c56f0b8a) (w 0xfdc07540ed8962 0xc6400440ef847a 0x115c04e800881e7 0x4b60e882d0813b)) (q (w 0xd5209ac20d1329 0x15bc06e810701f2 0x42a07cc139065e 0x1e0088007001a) (w 0x552006c0250975 0x24a40f240118aae 0x89c405410b83c6 0x204c231845d0f9e))))))))) (q (q (q (q (q (q (q (q (w 0x33c1f680ec8273 0x3b6003815f107e 0x16e00489f300b5 0x1143a580dd044e) (w 0xcbc528816b014a 0x51c51a875281bb 0x53e1538106827f 0x1f820aac3f50eb9)) (q (w 0x25ea0abc7df01da 0x3f607e853711ca 0xcbc1708a5501b9 0x3762a6856b0036) (w 0x153423d84ab01f9 0x244224813e81fb 0xb8452a826304f6 0x3f4425832f0612))) (q (q (w 0x1c2a6818902ee 0x1de1138076827f 0x3cc0aec1db01b5 0x2cc070811c81e7) (w 0x59c1f1840b00c2 0x9ac02d40b38036 0x294022874b044e 0x29542a8816b14a2)) (q (w 0x6c197830905c2 0x1cc4079405b8ad6 0x2961f180b30816 0x125c09b801d10a5) (w 0x139c1c48a6f064a 0x11ec01c884b0b26 0x16c37840b38782 0x10c1b783890166)))) (q (q (q (w 0x134c3e940b389ce 0x37c02d836f01c3 0xe2442580430166 0xbb43f940b389ce) (w 0x28cc14083710fea 0x9ec01c81590172 0x1e402a8043053a 0x154402d838104c6)) (q (w 0xe24197830914aa 0x139c2d9856b0036 0x1f540c7803880f3 0x1f7c09b80550a8a) (w 0x2cc273856b00f2 0x2ce1b7804280f3 0x1f5203cc4e700f2 0x212c07040f3831e))) (q (q (w 0x674273804306de 0x386003838900f2 0x2042a280f3026d 0x139c021856b00aa) (w 0x1e40ce80e10072 0x10c1b780070712 0x156c00f405589ce 0x101443e401f82b6)) (q (w 0x32c40040798ba2 0x10c039838900f2 0xbf414e8077032e 0x67c20f83f505de) (w 0x116c2168009064a 0x172409884970af2 0x26f449d8a910072 0xb41e28091006e))))) (q (q (q (q (w 0xc241708a5501ba 0x6c1c4832f033a 0x1c2a680550ad6 0x15ac0be84d2806f) (w 0x225c00c4073806e 0x1f5400cc549003a 0x24e437c4077826e 0xdb403b40798dee)) (q (w 0xdc03980390712 0x5044618088806f 0x56c03a8523037e 0xa039c4c308ca) (w 0xaac3e64037806e 0x89c0aa837100ef 0xb0c0f940818712 0x1c6a044c55b02b6))) (q (q (w 0x29c04488110542 0xa8c0218a330ba2 0x204241829d112a 0xc24197856b0036) (w 0xb841a5819d078a 0x1c22d838900b6 0x20602a80370b92 0x48412080c50fe5)) (q (w 0x2043fa824d0ff6 0x6741e280370036 0xe4003838900aa 0x20841c887dc8103) (w 0x20441c887d68113 0x229c3ec8072818b 0x8c41178391072a 0x130c23285d100ea)))) (q (q (q (w 0x152c04d810a80e7 0x18f2065c7df1032 0xe44096807b0fb2 0x7cc05480cb0a8a) (w 0x37c06c82c30c36 0x56c0e8855b00ca 0x174403a8231045e 0x80a054c4c308ca)) (q (w 0x26c31086951272 0x1cc3ef80cb071e 0x2a41e384030796 0x13c0e880750462) (w 0x130c2e8806501be 0x1ce00d80c508ca 0xefc03482110bf5 0x1cc01c40a98a8a))) (q (q (w 0x8440c340738112 0x1fd41a780b48197 0x1fec46680390036 0x20403987d3049a) (w 0x37201bc055006e 0x202c1b78157027e 0x10c40984b301fa 0x164c00d84e701da)) (q (w 0x125c21683e880ab 0x3742e485e1137a 0x1f52039c01b0612 0x125c08384b5003a) (w 0x1f8409b883f019e 0x154039836d000e 0xbaa02ac0390712 0x1ce409880b0832)))))) (q (q (q (q (q (w 0x89c139814f0c0d 0x2060038309033a 0x2d6411813900e5 0x41c2e4826b0905) (w 0x2441468081016a 0x67418482e104c6 0x2d6003801b0712 0x2362b5807f0119)) (q (w 0xa7404683910819 0x19603284e70086 0x2363ef806b0fa9 0x26c1c881731011) (w 0x224269804d011a 0x6c05a80c500ca 0xc01b80550072 0xf6c1f08046806f))) (q (q (w 0x1b1440d80a8808f 0xf5c31488d71122 0x157c06887970466 0x247202ac5cd0af6) (w 0x542cb801311f6 0x7d434a80cb00d2 0x1b1436086c30bce 0x17342bd85451222)) (q (w 0x1c4a009c4650ab6 0x1f7200ac6e10736 0x1963f08137021e 0x1bfc38186fb00a9) (w 0x1941cd838b0732 0x15600a804f0f52 0x16c052840f0246 0xdc1c4800b0042)))) (q (q (q (w 0x1a41f2805480d3 0x2c01080a500b6 0x1af202ac0370712 0x1f744a389630ab6) (w 0x4a034c7e1026e 0x1c9438d87110e3a 0x2ca009c7210e1a 0x26c00984750232)) (q (w 0xb4c415830900d2 0xf94004830100c2 0x75c20a8941078a 0x15409480fb08de) (w 0x29400d800b0042 0x4e01b80390712 0x102c1f2807f0029 0x4a402d800b0042))) (q (q (w 0x5740048319082a 0xe2401b801301c6 0x541cd836a802b 0x4a414e800b0042) (w 0xc6420a84e70086 0xe24071815d0012 0x4ea009c0370026 0xefa00ac5d1079e)) (q (w 0x1842010c5451152 0xefa01bc20d0422 0x1561098095089a 0x67203fc00702d1) (w 0x2ac02a4007800e 0x158c43481f28113 0x972052c0ab012e 0xcbc3a584330236))))) (q (q (q (q (w 0x2ce4bc877c8153 0x7443be40b58e6a 0x101c1e488a6818b 0xc3451581330176) (w 0x2ee23281170382 0x151409388350189 0x56c02b40c5828e 0x15e2f388d70ab6)) (q (w 0x15ac01680b90151 0x120c2bb402d8a9a 0xc241dc814c8173 0x28cc28589eb0012) (w 0x20c2a8832f0ad6 0x91401440cb8036 0x3ac01e805910d6 0x30c128810901d2))) (q (q (w 0x3ba014c01b000e 0x1c4061403d8036 0x46c31683f50d02 0xb4053805b03e6) (w 0x15ac04f87110152 0x130c2a680391056 0x174400d87c50ab6 0x15ac05c83710f96)) (q (w 0xb6269854d0036 0x137c24180c709a5 0x6c01687cf0106 0x44345402d86e2) (w 0x1bbc022834b016e 0x74403b80310142 0x1f2c00d87c50ad6 0x1f0c26987cf0f9a)))) (q (q (q (w 0x1e541a787cf017e 0x1f2c00d87c50f8e 0x53c01440458f9a 0x1bbc05d83b90da6) (w 0x1a543358423026a 0x18b431788911066 0x7442b181f30c52 0x100401e8711004a)) (q (w 0x174c00d87c50f2a 0x2043e685450f96 0x11406580a70b66 0x15ac00d85510172) (w 0xdc401c802d09a6 0x11c03f40258026 0xc53f88ef075a 0xd2c0084029865e))) (q (q (w 0x94437a81030d4e 0x43c02e84230e2e 0x1e842b581d1003e 0x1fec00d87f50fee) (w 0x46014824d0ffe 0x29c37c810d00a9 0xf843a5830b025e 0xcbc2b5801b0046)) (q (w 0x43402a83fc8047 0xb61b2812f014e 0xf8402383ab0011 0x1bfc0878702808b) (w 0xb4097810d0112 0x11400383af0046 0x93400880db00a2 0x2e401c80250052))))))) (q (q (q (q (q (q (w 0x1e2a8801b0ad6 0x46012800b0005 0x18b2011c36f0fad 0x44c0f98963144a) (w 0x24f403d863b0602 0x1c4c00f86110246 0x8bc0e8855b0fb2 0x140c1b784c300ea)) (q (w 0x15140e8810f099e 0x13c415857b0b9a 0x36c00d8023120a 0x7c1b787dc803f) (w 0x4c0018011049a 0x1e0038039004a 0x1f340228207025d 0x6c42f800b0906))) (q (q (w 0x463e080db0ad6 0x82409e8913049d 0x1d42ce87110456 0x1ae42bd8207021e) (w 0x15c3e685cb0d32 0x1f1c3ca882b0016 0x6c3e287cb0986 0x1f3c00887bd0a96)) (q (w 0x9400980070f82 0x9400140078072 0x3ac123809c8023 0x4400d808307c6) (w 0x2fc3ea4007800e 0x25a008c7d90fc2 0x1aba00fc0990c3e 0x106420d80258082)))) (q (q (q (w 0x1c62014c57b08ba 0x15140e880290542 0x463cc80108053 0x27b419f811b00b5) (w 0xb6197856b112a 0x106211861f01a5 0x7ec2c0849b0821 0x132c314880108b6)) (q (w 0x15dc1a881050992 0x1e5c055823302fa 0x157c1e78115013e 0x74400d88130e36) (w 0x1d22022c54d009e 0x2d438c40478166 0x87a028c1d10e4a 0x14400a80ab00de))) (q (q (w 0x116022829d08fe 0x1c0c37c80150dc1 0x114048809506a6 0xa74021801b005a) (w 0x1f5a016c56b10ba 0x15600d804586da 0x74426180470365 0x87c0b987e080af)) (q (w 0x15e021805500ae 0x6b4037815b0199 0x1f843ea87d7028e 0x11fc01680570136) (w 0x15ac00d885d08b6 0x744023402d853a 0xf2c20b8034808f 0x18b4161806d0d02))))) (q (q (q (q (w 0x74414e81f30f72 0x11940ad84c30abe 0x1ec28780fe806b 0xd431d81450096) (w 0x83c30a86110c86 0x8bc0ad804f03a2 0x119426180750462 0xf1405388f4806b)) (q (w 0x157c41780d903e6 0xd41a587008097 0x11c404847f110e 0x22542618819069e) (w 0x186c00a8723065e 0x15ac00d88110096 0xb840808700806b 0x27b401a8091012a))) (q (q (w 0x54391856b065e 0x1f7a00ac01b1022 0xb4412801506da 0xe4003829d0086) (w 0x1bc0668046802b 0x56c2618147035a 0x2c3fa87ff0fe6 0x93442e817d08b6)) (q (w 0x10c2b5801b002a 0x5601c8007053a 0x27b444a810105f1 0xc415086f90e36) (w 0xb619781d11026 0x127c00b82b50585 0x12342cc81e50c2a 0x133c357861b045e)))) (q (q (q (w 0x15ec02580750a06 0x151402781d10986 0xc62b1846502b6 0x4041a580e70565) (w 0x10dc24b80410e06 0x544040888704de 0x210c018821f1016 0x6c19c8551005a)) (q (w 0x164c0e8829d0ad6 0xf1c2c840318802 0x18ec16181110796 0x7440f2807b002e) (w 0x158c0ad8545009e 0x11942618075045e 0x15ec2678021006e 0x58c0568286802f))) (q (q (w 0x226442281f30926 0x190400b861b105e 0x130c2b18465006e 0x5e2bd8021099e) (w 0x5c24580250919 0x15140e8834f0af6 0xdb43f0401788ca 0x15ac0188055002e)) (q (w 0x40200bc29d0086 0x202c37b802913da 0x221c170802d1086 0x15ac00d832f0aa2) (w 0x1f5c0be80108043 0x24404d80950042 0x6c009834f002e 0x1c14e80430ad6)))))) (q (q (q (q (q (w 0x1bd2008c0150072 0x221c05084230696 0x12c3f987170c36 0x1fd43ff8843021e) (w 0x7442b5801b0056 0x11ac24c80c4802f 0x1f5c04d817d1002 0x5f404640218036)) (q (w 0x4f44a08060804b 0x13403c80510252 0x6c087801f0006 0x134405401f8136) (w 0x844218025003e 0xa74021856b002e 0x4c00a80110b26 0x202a008c0070072))) (q (q (w 0x1fca00ac813023e 0x93400587f5023e 0x5f400a85d10b9a 0xe42b5801b0022) (w 0x46003829d0086 0x24d438986770291 0x106405880ab0c42 0x6c02281b300de)) (q (w 0x161c27485870a9a 0x10c2b5817d00a6 0x5e07c8593053a 0xbc4d980a70065) (w 0x7440ad856300de 0x7e00d88111012 0x2a341fb808f0df1 0x1bda010c8010e36)))) (q (q (q (w 0x13a40478579114a 0x174c38c81d107ee 0x84421829d0086 0x16cc00f85d30036) (w 0x1bda010c29d0086 0x22440cc84230772 0x26cc004862904d6 0x7440ad856301ca)) (q (w 0xcbc045801b1002 0x31408086328013 0x126454688430df2 0x174c010800908d6) (w 0x22c1978551003e 0xa7402185b30036 0x1f5c04d80c48013 0x174c23584991086))) (q (q (w 0x6c00482f10366 0x13400b829d0086 0x3e402f81428013 0xac0a140178036) (w 0x1c6405286f6803f 0x1f5403181230252 0x1be2010c8010fe6 0x26c09486250652)) (q (w 0x743fa87d700c6 0x8424c846b028e 0x10c00d8017049a 0x2400f80f5053a) (w 0x1c00980390022 0x8a004c28d000f 0x63c3f040118036 0x1ffa009c54906de))))) (q (q (q (q (w 0xd9200bc7f30472 0x4a402d8409001a 0x154419780c90146 0x3400b87f4801b) (w 0x1f5200bc4e70036 0x10c008801306de 0xdbc3e9401189ce 0x11ec00b80108027)) (q (w 0x17241f88010802f 0xe40038009002e 0x1fd407b87f28023 0xa9c00d803d001a) (w 0x3c12380ea801b 0x4a007c01b07c6 0x10c004800f001a 0x4401c800709ce))) (q (q (w 0x1e00384e70912 0x2616782cd0179 0x3630286910075 0x29640038367042d) (w 0x12007c007000a 0x4e1b38011800e 0x2c12640038006 0x5e001800b8802)) (q (w 0x186c41781f31501 0x159404a80af077e 0xe4109801b0022 0x4940be401d802e) (w 0x35c09586dc803f 0x51c1ba80150752 0x7c400846b151a 0x18842f386090d72)))) (q (q (q (w 0x84c2c9801b077e 0x2bc1324015812a 0x860e8815b077e 0x15941098095002a) (w 0x841b187d6802b 0x6c2b28213012a 0x4414e8043002a 0x5c001801d0072)) (q (w 0x5e024832c802b 0x1ac377801f0ded 0x6c37c803906d2 0xd8c378401d8e02) (w 0x1c3798017003a 0xe00180150dfe 0x1400d83670fe9 0x643f94015800e))) (q (q (w 0x98c048807306ce 0x6dc04385bb0352 0x6c11283bb0bc2 0x93200bc4650006) (w 0x3c00a801706ce 0xb1400380050072 0x304003800506c6 0x6a2002c007000a)) (q (w 0x2c002400f94be 0x2e2b08256800b 0x24c0c8807b0001 0x179c35b818d0c2a) (w 0x19dc1068605001a 0x1e6c06a807d0cf2 0x151424c814701e2 0x23c40be400188ca)))))))) (q (q (q (q (w 0x9bc007847f0772 0x40048382801b 0x343f984190932 0x173426183d107a6) (w 0xce42a2859301be 0x1fd423287f70f42 0x54a000ca590036 0x263ff85670296)) (q (w 0x2a000ca590002 0x1fd412086c511ae 0x296400480010036 0xc00380130fc6) (w 0x64a000c039000a 0x600087fb000e 0x42004c0030616 0x5c2006c01b1502))) (q (q (w 0x1f3c042892112ca 0x235c30486c50482 0x56c00583690c5a 0x241e28011001a) (w 0x400183af000a 0x2600d80391056 0xfa436e830100cd 0x11ac06b81c7082a)) (q (w 0x20040948499028e 0x361d7800f0036 0x35c1e282411015 0x235c36281290616) (w 0x44006800b00d6 0x2401c800f000a 0x60018001075e 0x1c0008a7d0fd9)))) (w 0x6d2000c0010912 0x2600080110026 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16107872309),(1,16107405365),(2,16107143221),(3,1761333),(4,16107962421),(8,704565),(13,231),(19,9408920465210988560541),(28,40),(31,52),(33,917576),(50,76775644937516179295477791),(52,345766766297026165297458574678031545794601),(566,1080987620459790493),(622,131955623329879),(1290,1013423729102028959)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569906 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (w 0xf14180831f00d1 0x2e00d840f082a 0x11b450a80650e25 0x11943de80270016) (w 0x1f5c094803906d2 0xc00d80070fa2 0xe0048001000a 0xe00183630021)) (w 0xc3f6800109b9 0xda40084001800e 0xfc00084e70086 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h27 h44 h92 h96 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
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
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569906 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4141,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1487 85),Z2435,Z3488⟩,⟨(R u65 Z437 65),Z1765,(R u124 Z2690 124),Z3789⟩,⟨Z759,Z2011,(R Z2906 u128 128),Z3959⟩,⟨(R u85 Z1066 85),(R u101 Z2317 101),(R u57 Z3117 57),(R Z4039 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4163,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u96 Z1540 96),Z2541,Z3568⟩,⟨Z492,Z1841,Z2768,Z3839⟩,⟨(R u96 Z811 96),Z2057,(R u57 Z2927 57),Z3977⟩,⟨Z1128,Z2358,Z3183,Z4085⟩⟩,⟨⟨(R u65 Z129 65),(R Z1605 u91 91),Z2615,Z3645⟩,⟨(R u12 Z567 12),(R u101 Z1895 101),Z2806,Z3883⟩,⟨Z894,Z2161,(R u57 Z2951 57),Z3999⟩,⟨Z1201,Z2377,(R Z3258 u128 128),Z4105⟩⟩,⟨⟨(R Z296 u69 69),(R u101 (R u65 Z1704 65) 101),Z2651,Z3742⟩,⟨Z674,(R u101 Z1941 101),Z2855,Z3940⟩,⟨(R u27 Z956 27),(R u44 Z2225 44),(R u57 Z3013 57),(R Z4020 u84 84)⟩,⟨(R Z1310 u28 28),Z2413,Z3328,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4146,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1500,Z2465,Z3512⟩,⟨(R u65 Z446 65),Z1796,(R u37 (R u21 Z2716 21) 37),Z3816⟩,⟨Z774,Z2028,(R Z2911 u128 128),(R Z3963 u84 84)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2329,(R u121 Z3137 121),(R Z4043 u90 90)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1551 u90 90),Z2566,Z3574⟩,⟨(R u27 (R u12 Z515 12) 27),Z1856,Z2778,Z3861⟩,⟨(R u96 Z819 96),(R u57 Z2070 57),(R u121 Z2932 121),(R Z3982 u84 84)⟩,⟨(R u21 Z1133 21),Z2365,(R Z3206 u128 128),Z4089⟩⟩,⟨⟨Z153,(R u96 (R u92 Z1643 92) 96),Z2620,Z3660⟩,⟨Z618,(R u101 (R Z1904 u69 69) 101),Z2814,Z3899⟩,⟨Z899,(R Z2167 u108 108),(R u57 Z2955 57),Z4003⟩,⟨(R u96 Z1223 96),Z2386,(R Z3262 u128 128),Z4109⟩⟩,⟨⟨Z335,Z1734,Z2659,Z3759⟩,⟨Z703,(R u37 Z1969 37),Z2861,(R Z3944 u90 90)⟩,⟨Z999,(R u44 (R u12 Z2232 12) 44),(R u124 (R u121 Z3027 121) 124),(R Z4024 u84 84)⟩,⟨(R u27 Z1358 27),Z2417,Z3341,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4152,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1518,(R Z2485 u128 128),Z3521⟩,⟨Z459,Z1801,(R u101 (R u85 Z2742 85) 101),Z3827⟩,⟨Z779,Z2043,(R u57 Z2918 57),Z3969⟩,⟨(R u21 Z1081 21),Z2341,Z3155,(R Z4048 u90 90)⟩⟩,⟨⟨(R u1 Z102 1),(R u27 Z1571 27),Z2583,Z3579⟩,⟨(R u27 Z528 27),(R Z1869 u108 108),Z2793,Z3874⟩,⟨(R u21 (R u1 Z842 1) 21),(R u121 Z2096 121),(R u121 Z2936 121),Z3991⟩,⟨(R u85 Z1159 85),Z2369,(R Z3210 u128 128),Z4095⟩⟩,⟨⟨(R u12 Z161 12),Z1659,Z2639,Z3668⟩,⟨Z645,(R u37 Z1911 37),Z2832,Z3905⟩,⟨(R (R Z933 u84 84) u90 90),Z2196,(R u124 (R u121 Z2975 121) 124),Z4008⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2394,Z3272,Z4114⟩⟩,⟨⟨Z379,Z1753,(R u124 Z2675 124),Z3775⟩,⟨Z718,(R u101 Z1987 101),Z2874,Z3950⟩,⟨(R Z1014 u28 28),(R u44 (R u12 Z2241 12) 44),(R u121 Z3039 121),(R Z4028 u84 84)⟩,⟨(R (R u27 Z1365 27) u28 28),Z2424,Z3433,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4158,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1524 u32 32),(R u57 Z2490 57),Z3545⟩,⟨(R u12 Z473 12),Z1814,Z2764,Z3832⟩,⟨(R u12 Z788 12),Z2051,(R u57 Z2923 57),Z3973⟩,⟨(R u85 Z1107 85),Z2346,Z3179,Z4081⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1587 96),Z2591,Z3632⟩,⟨Z556,(R u101 Z1890 101),Z2799,Z3879⟩,⟨(R u85 (R u65 Z868 65) 85),Z2117,(R u121 Z2940 121),Z3995⟩,⟨(R u85 Z1171 85),Z2373,Z3234,Z4101⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R u37 (R u1 Z1678 1) 37),Z2646,Z3722⟩,⟨(R Z668 u69 69),(R u101 Z1936 101),Z2841,Z3909⟩,⟨(R u27 Z944 27),(R Z2219 u108 108),Z2999,Z4014⟩,⟨(R u57 Z1254 57),Z2404,Z3321,Z4118⟩⟩,⟨⟨Z405,Z1760,(R u124 Z2681 124),Z3783⟩,⟨Z749,(R u101 Z1997 101),Z2883,Z3954⟩,⟨(R u85 Z1061 85),(R u101 Z2310 101),Z3105,(R Z4033 u84 84)⟩,⟨(R u21 Z1452 21),Z2428,Z3454,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4142,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1490 85),Z2437,Z3508⟩,⟨(R u65 Z440 65),Z1773,(R Z2696 u84 84),Z3791⟩,⟨Z762,Z2017,(R Z2907 u128 128),Z3960⟩,⟨(R u85 Z1068 85),(R u101 Z2320 101),(R u57 Z3118 57),(R Z4040 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4164,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z1541 96),Z2562,Z3569⟩,⟨Z503,Z1847,Z2770,Z3840⟩,⟨(R u96 Z813 96),Z2058,(R u57 Z2929 57),Z3979⟩,⟨Z1129,Z2359,Z3184,Z4086⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u92 Z1633 92) 96),Z2616,Z3649⟩,⟨(R u44 (R u12 Z572 12) 44),(R u101 Z1896 101),Z2811,Z3884⟩,⟨Z896,(R Z2164 u108 108),(R u57 Z2952 57),Z4000⟩,⟨(R Z1206 u32 32),Z2379,(R Z3259 u128 128),Z4106⟩⟩,⟨⟨(R Z298 u69 69),Z1712,Z2653,Z3752⟩,⟨Z681,Z1957,Z2856,Z3941⟩,⟨(R (R Z983 u84 84) u91 91),(R u44 (R u12 Z2227 12) 44),(R u57 (R u27 Z3014 27) 57),(R Z4021 u84 84)⟩,⟨(R Z1311 u28 28),Z2414,Z3331,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1506,(R (R Z2482 u108 108) u128 128),Z3515⟩,⟨(R u65 Z449 65),Z1797,(R u37 (R u21 Z2719 21) 37),Z3823⟩,⟨Z775,Z2030,(R u57 Z2914 57),(R Z3964 u90 90)⟩,⟨Z1076,Z2335,(R u121 Z3138 121),(R Z4044 u90 90)⟩⟩,⟨⟨(R u65 Z70 65),Z1553,Z2567,Z3575⟩,⟨(R u27 (R u12 Z518 12) 27),(R Z1865 u108 108),Z2790,Z3866⟩,⟨(R u96 Z823 96),(R u57 Z2074 57),(R u121 Z2933 121),(R Z3983 u90 90)⟩,⟨(R u21 Z1142 21),Z2366,(R Z3207 u128 128),Z4090⟩⟩,⟨⟨(R u12 Z155 12),(R u96 (R u92 Z1644 92) 96),Z2621,Z3661⟩,⟨Z619,Z1905,Z2815,(R Z3900 u84 84)⟩,⟨Z901,Z2168,(R u57 Z2956 57),Z4004⟩,⟨(R u96 Z1228 96),Z2390,Z3263,Z4110⟩⟩,⟨⟨Z344,Z1749,Z2660,Z3762⟩,⟨Z707,(R u37 Z1970 37),Z2863,Z3947⟩,⟨Z1001,(R u44 Z2234 44),(R u124 (R u121 Z3028 121) 124),(R Z4025 u84 84)⟩,⟨(R (R u27 Z1362 27) u28 28),Z2418,Z3395,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4153,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1519,(R (R Z2486 u108 108) u128 128),Z3522⟩,⟨(R u12 Z462 12),Z1808,(R u101 (R u85 Z2745 85) 101),Z3828⟩,⟨(R u12 Z782 12),Z2045,(R u57 Z2919 57),Z3970⟩,⟨(R u21 Z1085 21),Z2342,Z3158,(R Z4049 u90 90)⟩⟩,⟨⟨(R u1 Z103 1),(R u27 Z1572 27),Z2588,Z3598⟩,⟨(R u27 Z531 27),(R Z1870 u108 108),Z2794,Z3875⟩,⟨(R u21 (R u1 Z847 1) 21),(R u121 Z2100 121),(R u121 Z2937 121),Z3992⟩,⟨(R u85 Z1166 85),Z2370,Z3211,Z4096⟩⟩,⟨⟨Z174,(R u37 (R u1 Z1666 1) 37),Z2641,Z3708⟩,⟨Z648,(R u101 Z1932 101),Z2837,Z3906⟩,⟨Z936,Z2214,(R u121 Z2977 121),Z4009⟩,⟨(R u57 Z1242 57),Z2399,Z3278,Z4115⟩⟩,⟨⟨Z402,Z1755,Z2676,Z3776⟩,⟨Z723,(R u101 Z1988 101),Z2880,Z3951⟩,⟨(R Z1015 u28 28),(R (R u44 Z2244 44) u60 60),(R u124 (R u92 Z3087 92) 124),(R Z4029 u84 84)⟩,⟨(R (R u27 Z1366 27) u28 28),Z2425,Z3436,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4159,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u96 Z1529 96),Z2511,Z3563⟩,⟨(R u12 Z475 12),Z1817,Z2765,Z3833⟩,⟨(R u12 Z790 12),Z2052,(R u57 Z2924 57),Z3974⟩,⟨(R u85 Z1109 85),Z2348,Z3180,Z4082⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1588 96),Z2592,Z3635⟩,⟨(R (R Z559 u76 76) u91 91),(R u101 Z1891 101),Z2802,Z3880⟩,⟨(R u85 (R u65 Z873 65) 85),Z2135,(R u121 Z2942 121),Z3996⟩,⟨Z1182,Z2374,Z3235,Z4102⟩⟩,⟨⟨Z247,(R u101 (R u65 Z1692 65) 101),Z2647,Z3724⟩,⟨(R Z669 u69 69),(R u101 Z1937 101),Z2849,Z3910⟩,⟨(R u27 Z945 27),(R Z2220 u108 108),(R u57 Z3010 57),Z4015⟩,⟨(R (R Z1282 u90 90) u91 91),Z2409,Z3322,Z4119⟩⟩,⟨⟨(R u1 Z408 1),Z1761,(R u124 Z2684 124),Z3784⟩,⟨Z751,(R u101 Z1998 101),Z2884,Z3955⟩,⟨(R u85 Z1062 85),(R u101 Z2311 101),(R u57 Z3106 57),(R Z4036 u90 90)⟩,⟨(R u21 Z1467 21),Z2430,Z3456,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4143,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1493 85),(R u44 Z2446 44),Z3509⟩,⟨(R u65 Z441 65),Z1775,Z2700,Z3792⟩,⟨Z763,Z2019,(R Z2909 u128 128),Z3961⟩,⟨(R u85 Z1069 85),(R u101 Z2322 101),(R u57 Z3124 57),(R Z4041 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4167,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1542 96),Z2563,Z3570⟩,⟨(R (R Z506 u76 76) u90 90),Z1850,Z2771,Z3841⟩,⟨(R u96 Z817 96),Z2060,(R u121 Z2930 121),Z3980⟩,⟨(R u21 Z1130 21),Z2361,Z3204,Z4087⟩⟩,⟨⟨Z141,(R u96 (R u92 Z1637 92) 96),Z2618,Z3652⟩,⟨(R u44 (R u12 Z574 12) 44),(R u101 Z1898 101),Z2812,Z3886⟩,⟨Z897,(R Z2165 u108 108),(R u57 Z2953 57),Z4001⟩,⟨(R u96 Z1216 96),Z2382,(R Z3260 u128 128),Z4107⟩⟩,⟨⟨Z308,Z1726,Z2654,Z3756⟩,⟨Z694,Z1958,Z2858,Z3942⟩,⟨Z990,(R u44 Z2228 44),(R u57 (R u27 Z3015 27) 57),(R Z4022 u84 84)⟩,⟨(R Z1312 u28 28),Z2415,Z3337,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4149,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1507,(R Z2483 u108 108),Z3517⟩,⟨(R u65 Z450 65),Z1799,(R u37 (R u21 Z2720 21) 37),Z3825⟩,⟨Z777,Z2031,(R u57 Z2915 57),Z3967⟩,⟨(R u21 Z1078 21),Z2339,(R u121 Z3143 121),(R Z4045 u90 90)⟩⟩,⟨⟨(R u65 Z71 65),(R u27 Z1565 27),Z2579,Z3577⟩,⟨(R u27 (R u12 Z520 12) 27),(R Z1866 u108 108),Z2791,Z3868⟩,⟨Z830,(R u57 Z2083 57),(R u121 Z2934 121),(R Z3984 u90 90)⟩,⟨(R u21 Z1144 21),Z2367,(R Z3208 u128 128),Z4092⟩⟩,⟨⟨(R u12 Z158 12),(R u96 (R u92 Z1649 92) 96),Z2626,Z3663⟩,⟨Z621,(R u37 Z1907 37),Z2823,(R Z3901 u90 90)⟩,⟨Z906,(R Z2169 u108 108),(R u124 (R u121 Z2973 121) 124),Z4006⟩,⟨(R Z1231 u84 84),Z2391,Z3266,Z4112⟩⟩,⟨⟨Z346,Z1750,Z2663,Z3763⟩,⟨Z708,(R u101 Z1985 101),Z2868,Z3948⟩,⟨(R Z1011 u28 28),(R u44 (R u12 Z2236 12) 44),(R u121 Z3036 121),(R Z4026 u84 84)⟩,⟨(R (R u27 Z1363 27) u28 28),Z2420,Z3403,Z4129⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4154,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1520,(R (R Z2487 u108 108) u128 128),Z3524⟩,⟨(R u12 Z471 12),Z1811,(R u101 (R u85 Z2746 85) 101),Z3829⟩,⟨(R u12 Z784 12),Z2046,(R u57 Z2921 57),Z3971⟩,⟨(R u85 Z1103 85),Z2343,Z3167,Z4079⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1582 96),Z2589,Z3602⟩,⟨(R u27 Z532 27),(R u37 (R Z1888 u5 5) 37),Z2796,Z3876⟩,⟨(R u21 (R u1 Z849 1) 21),(R u121 Z2102 121),(R u121 Z2938 121),Z3993⟩,⟨(R u85 Z1168 85),Z2371,Z3232,Z4099⟩⟩,⟨⟨Z180,(R u37 (R u1 Z1672 1) 37),Z2642,Z3713⟩,⟨(R Z665 u69 69),(R u101 Z1933 101),Z2838,Z3907⟩,⟨(R u27 Z941 27),(R Z2217 u108 108),(R u121 Z2978 121),Z4010⟩,⟨(R u57 Z1245 57),Z2401,Z3317,Z4116⟩⟩,⟨⟨Z403,Z1756,(R u124 Z2678 124),Z3778⟩,⟨Z724,(R u101 Z1995 101),Z2881,Z3952⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z2285 37),(R u124 (R u92 Z3093 92) 124),(R Z4030 u84 84)⟩,⟨(R u27 Z1367 27),Z2426,Z3437,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4160,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u96 Z1530 96),(R u121 Z2516 121),Z3564⟩,⟨Z476,Z1818,Z2766,Z3835⟩,⟨(R u96 Z806 96),Z2054,(R u57 Z2925 57),Z3975⟩,⟨(R u85 Z1111 85),Z2351,Z3181,Z4083⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1589 96),Z2593,Z3639⟩,⟨(R (R Z561 u76 76) u91 91),(R u101 Z1892 101),Z2803,Z3881⟩,⟨(R u85 (R u65 Z875 65) 85),Z2142,(R u121 Z2945 121),Z3997⟩,⟨Z1189,Z2375,Z3236,Z4103⟩⟩,⟨⟨Z284,(R u101 (R u65 Z1698 65) 101),Z2648,Z3726⟩,⟨(R Z670 u69 69),(R u101 Z1938 101),Z2850,Z3911⟩,⟨Z946,(R Z2221 u108 108),(R u57 Z3011 57),Z4016⟩,⟨Z1305,Z2411,Z3325,Z4120⟩⟩,⟨⟨Z429,Z1762,Z2685,Z3786⟩,⟨Z753,(R u101 Z1999 101),Z2885,Z3956⟩,⟨(R u85 Z1064 85),(R u101 Z2313 101),(R u57 Z3111 57),(R Z4037 u90 90)⟩,⟨(R u85 Z1475 85),Z2432,Z3465,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4144,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1496,Z2459,Z3510⟩,⟨(R u65 Z443 65),Z1787,(R u37 (R u21 Z2710 21) 37),Z3810⟩,⟨Z771,Z2025,(R Z2910 u128 128),Z3962⟩,⟨(R u85 Z1073 85),Z2325,(R u121 Z3132 121),(R Z4042 u90 90)⟩⟩,⟨⟨(R u65 Z68 65),Z1546,Z2565,Z3572⟩,⟨Z512,Z1854,Z2777,Z3854⟩,⟨Z818,Z2064,(R u121 Z2931 121),(R Z3981 u84 84)⟩,⟨(R u21 Z1131 21),Z2362,(R Z3205 u128 128),Z4088⟩⟩,⟨⟨(R u12 Z149 12),(R u96 (R u92 Z1638 92) 96),Z2619,Z3653⟩,⟨(R (R u12 Z586 12) u28 28),(R u101 Z1901 101),Z2813,Z3897⟩,⟨Z898,(R Z2166 u108 108),(R u57 Z2954 57),Z4002⟩,⟨(R u96 Z1217 96),Z2385,(R Z3261 u128 128),Z4108⟩⟩,⟨⟨Z309,Z1732,Z2657,Z3758⟩,⟨Z701,(R u37 Z1960 37),Z2859,(R Z3943 u84 84)⟩,⟨Z992,(R u44 (R u12 Z2230 12) 44),(R u124 (R u121 Z3026 121) 124),(R Z4023 u84 84)⟩,⟨(R Z1314 u28 28),Z2416,Z3339,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4150,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1517,(R (R Z2484 u108 108) u128 128),Z3519⟩,⟨Z455,Z1800,(R u101 (R u85 Z2736 85) 101),Z3826⟩,⟨(R u12 Z778 12),Z2042,(R u57 Z2916 57),Z3968⟩,⟨(R u21 Z1080 21),Z2340,(R u121 Z3144 121),(R Z4046 u90 90)⟩⟩,⟨⟨(R u1 Z92 1),(R u27 Z1566 27),Z2580,Z3578⟩,⟨(R u27 (R u12 Z522 12) 27),(R Z1868 u108 108),Z2792,Z3873⟩,⟨(R u21 (R u1 Z836 1) 21),(R u121 Z2093 121),(R u121 Z2935 121),Z3990⟩,⟨(R u85 Z1156 85),Z2368,Z3209,Z4093⟩⟩,⟨⟨Z160,(R (R u96 Z1656 96) u128 128),Z2630,Z3665⟩,⟨Z622,(R u37 Z1910 37),Z2824,Z3904⟩,⟨(R (R Z930 u84 84) u90 90),Z2170,(R u124 (R u121 Z2974 121) 124),Z4007⟩,⟨Z1235,Z2392,Z3267,Z4113⟩⟩,⟨⟨(R Z352 u69 69),Z1752,Z2666,Z3774⟩,⟨Z712,(R u101 Z1986 101),Z2869,Z3949⟩,⟨(R Z1013 u28 28),(R u44 (R u12 Z2238 12) 44),(R u121 Z3037 121),(R Z4027 u84 84)⟩,⟨(R (R u27 Z1364 27) u28 28),Z2421,Z3432,Z4131⟩⟩⟩,⟨⟨⟨⟨Z35,Z4155,Z35,Z35⟩,(R Z1521 u32 32),Z2488,Z3525⟩,⟨(R u12 Z472 12),Z1813,Z2753,Z3830⟩,⟨Z786,Z2048,(R u57 Z2922 57),Z3972⟩,⟨(R u85 Z1106 85),Z2345,Z3178,Z4080⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1583 96),Z2590,Z3620⟩,⟨Z551,(R u101 Z1889 101),Z2797,Z3877⟩,⟨(R u85 (R u65 Z862 65) 85),(R u121 Z2106 121),(R u121 Z2939 121),Z3994⟩,⟨(R u85 Z1170 85),Z2372,Z3233,Z4100⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R u37 (R u1 Z1677 1) 37),Z2644,Z3715⟩,⟨(R Z666 u69 69),(R u101 Z1934 101),Z2840,Z3908⟩,⟨Z943,(R Z2218 u108 108),(R u121 Z2980 121),Z4013⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2402,Z3318,Z4117⟩⟩,⟨⟨Z404,Z1758,Z2679,Z3780⟩,⟨Z747,(R u101 Z1996 101),Z2882,Z3953⟩,⟨(R u85 Z1060 85),(R u101 Z2304 101),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z4032 u84 84)⟩,⟨(R u21 Z1449 21),Z2427,Z3439,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4161,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1536,Z2537,Z3566⟩,⟨Z478,Z1822,Z2767,Z3837⟩,⟨Z807,Z2055,(R u57 Z2926 57),Z3976⟩,⟨(R u85 Z1112 85),Z2356,Z3182,Z4084⟩⟩,⟨⟨(R u65 Z128 65),Z1599,Z2594,Z3644⟩,⟨(R (R Z563 u76 76) u91 91),(R u101 Z1894 101),Z2804,Z3882⟩,⟨Z883,Z2148,Z2946,Z3998⟩,⟨Z1195,Z2376,Z3237,Z4104⟩⟩,⟨⟨Z287,(R u101 (R u65 Z1703 65) 101),Z2650,Z3727⟩,⟨Z671,(R u101 Z1939 101),Z2852,Z3916⟩,⟨(R u27 Z954 27),(R u44 Z2224 44),(R u57 (R u27 Z3012 27) 57),(R (R Z4017 u84 84) u90 90)⟩,⟨(R Z1309 u28 28),Z2412,Z3327,Z4122⟩⟩,⟨⟨(R u65 Z434 65),Z1763,(R u124 Z2687 124),Z3787⟩,⟨Z756,(R u101 Z2000 101),Z2886,Z3957⟩,⟨(R u85 Z1065 85),(R u101 Z2316 101),(R u57 Z3112 57),(R Z4038 u90 90)⟩,⟨(R u85 Z1481 85),Z2434,Z3467,Z4140⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
