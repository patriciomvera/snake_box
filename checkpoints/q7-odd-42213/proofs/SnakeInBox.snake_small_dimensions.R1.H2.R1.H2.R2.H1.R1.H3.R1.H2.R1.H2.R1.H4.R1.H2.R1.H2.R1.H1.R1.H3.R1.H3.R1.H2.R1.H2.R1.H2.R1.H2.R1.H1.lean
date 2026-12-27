import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2607348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 1925155) (lf 1368227) (lf 1368227)) (lf 106115691307167) (lf 123709890978005)) (node (node (lf 42333143965709) (lf 3277107) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053944579064430754) (lf 14227767363) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 40136939708425) (lf 1099008067021586628)) (node (node (lf 7822122132367603810436) (lf 3277151) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959873587) (lf 16040714383) (lf 1957999)) (node (node (lf 103914654638235) (lf 1597592) (lf 103914654638235) (lf 103914654638235)) (lf 8254890043) (lf 53332287348821) (lf 8523817079))) (node (node (node (lf 2483101701) (lf 3211529) (lf 2483101701) (lf 2483101701)) (node (lf 25841275035655) (lf 117659019165736) (lf 25841275035655) (lf 25841275035655)) (lf 869299194305052832) (lf 9298167940976811344076)) (node (node (lf 113810124972175) (lf 3244351) (lf 113810124972175) (lf 113810124972175)) (node (lf 15906349229) (lf 116561655005256) (lf 15906349229) (lf 15906349229)) (lf 647245) (lf 128108608413863)) (node (node (lf 100615985504407) (lf 3244399) (lf 100615985504407) (lf 100615985504407)) (lf 11363716796102272647188) (lf 123709085524113) (lf 130857723297968)) (node (node (lf 34636696838159) (lf 100066027552796) (lf 34636696838159) (lf 34636696838159)) (lf 33539064504349) (lf 123709622509721) (lf 2039929))) (node (node (node (lf 13221798021) (lf 3522845) (lf 13221798021) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 12080472116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 112713432342661) (lf 123710025195735)) (node (node (lf 3422724115) (lf 3260743) (lf 3422724115) (lf 3422724115)) (node (lf 11879702671) (lf 123159664394326) (lf 11879702671) (lf 11879702671)) (lf 6241755205) (lf 15638257833)) (node (node (lf 10268876937) (lf 3277179) (lf 10268876937) (lf 10268876937)) (lf 12819292327) (lf 1744981) (lf 2023669)) (node (node (lf 35736342749201) (lf 98966650126366) (lf 35736342749201) (lf 35736342749201)) (lf 139100906021021) (lf 9150593986187843240088) (lf 2072701))) (node (node (node (lf 1122313) (lf 3408169) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 138550679928886) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687883271) (lf 123710025212113)) (node (node (lf 46732801122309) (lf 3391829) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702697) (lf 16643981419) (lf 11879702697) (lf 11879702697)) (lf 5436465223) (lf 909419)) (node (node (lf 120409073885339) (lf 9663963152) (lf 120409073885339) (lf 120409073885339)) (lf 12148088985) (lf 1761367) (lf 8121131093)) (node (node (lf 123708011454623) (lf 12215148598) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956087) (lf 14967070875) (lf 8523735103)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 16644333688) (lf 29140078370853) (lf 29140078370853)) (lf 864796144299262110) (lf 121510733455517)) (node (node (lf 112710479126669) (lf 3506485) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094009381) (lf 15033172035) (lf 4094009381) (lf 4094009381)) (lf 99135754527527676485861384) (lf 1099008066618687652)) (node (node (lf 30238650327059) (lf 3514795) (lf 30238650327059) (lf 30238650327059)) (lf 12550840499) (lf 12396644407632502292496) (lf 13503516619794991923246)) (node (node (lf 121508719730843) (lf 15033630816) (lf 121508719730843) (lf 121508719730843)) (lf 94905178124558541550665754) (lf 66526963769431) (lf 8523800679))) (node (node (node (lf 4630683653) (lf 3244303) (lf 4630683653) (lf 4630683653)) (node (lf 56627600613383) (lf 136350717116456) (lf 56627600613383) (lf 56627600613383)) (lf 680003) (lf 1826911)) (node (node (lf 113811198828687) (lf 3408193) (lf 113811198828687) (lf 113811198828687)) (node (lf 3288719399) (lf 13422649416) (lf 3288719399) (lf 3288719399)) (lf 876635) (lf 8781695141208057757862)) (node (node (lf 118208171532435) (lf 3359091) (lf 118208171532435) (lf 118208171532435)) (lf 12148056213) (lf 5839167571) (lf 129757943038128)) (node (node (lf 88521357615255) (lf 109961632350236) (lf 88521357615255) (lf 88521357615255)) (lf 35738221977629) (lf 123709622493385) (lf 2056315))) (node (node (node (lf 4764852231) (lf 3178785) (lf 4764852231) (lf 4764852231)) (node (lf 57727112241189) (lf 12080627764) (lf 57727112241189) (lf 57727112241189)) (lf 14295867589) (lf 123710025097375)) (node (node (lf 10403094675) (lf 3408201) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 138552827412566) (lf 16040452263) (lf 16040452263)) (lf 6241755149) (lf 136904835915977)) (node (node (lf 7969714099905612644488) (lf 3416479) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12282405033) (lf 102762974726248130400632852) (lf 2007219)) (node (node (lf 53328528777233) (lf 13087522846) (lf 53328528777233) (lf 53328528777233)) (lf 139101174472877) (lf 6376104027) (lf 8389369917))) (node (node (node (lf 9740205138888510980100) (lf 3195179) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 483375) (lf 109964048269376) (lf 483375) (lf 483375)) (lf 113812943986823) (lf 123709890961569)) (node (node (lf 117108257235091) (lf 3539285) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686313) (lf 1032299) (lf 11879686313) (lf 11879686313)) (lf 5302181903) (lf 1958123)) (node (node (lf 981886983952621714) (lf 136349106503696) (lf 981886983952621714) (lf 981886983952621714)) (lf 16711688361) (lf 103367511432038939215151126) (lf 7852433461)) (node (node (lf 123708011454621) (lf 1335363) (lf 123708011454621) (lf 123708011454621)) (lf 34638576148511) (lf 1810525) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 11611218085) (lf 1335422) (lf 11611218085) (lf 11611218085)) (lf 4362477601) (lf 123709890928797)) (node (node (lf 918828892453707908) (lf 3473719) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90673421238059478307602444) (lf 1925187) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 119311039013061) (lf 61029808365639)) (node (node (lf 47830836371463) (lf 3309923) (lf 47830836371463) (lf 47830836371463)) (lf 1482805) (lf 123709085573265) (lf 16040714415)) (node (node (lf 8117414157133615939724) (lf 16644243576) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12819325083) (lf 66526426865737) (lf 7986798647))) (node (node (node (lf 10000343173) (lf 3522835) (lf 10000343173) (lf 10000343173)) (node (lf 100617059377319) (lf 105565196386356) (lf 100617059377319) (lf 100617059377319)) (lf 1728707) (lf 53332690001951)) (node (node (lf 82209907429028706310520840) (lf 3547567) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 4228243495) (lf 13422805064) (lf 4228243495) (lf 4228243495)) (lf 1794253) (lf 1908841)) (node (node (lf 118209782145159) (lf 3375481) (lf 118209782145159) (lf 118209782145159)) (lf 30239992635415) (lf 5839151123) (lf 974931)) (node (node (lf 8191075032088930599054) (lf 10469859356) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 68723570810925) (lf 119311307448473) (lf 8523833435))) (node (node (node (lf 10134560903) (lf 3195173) (lf 10134560903) (lf 10134560903)) (node (lf 10920940892388331929636) (lf 109963377180726) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 7822338331541218279556) (lf 1008928926708908190)) (node (node (lf 7748434236364146507923) (lf 3195211) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 15772418144) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14832738501) (lf 1908905)) (node (node (lf 50029859676187) (lf 3383707) (lf 50029859676187) (lf 50029859676187)) (lf 12953510041) (lf 121510599237829) (lf 2023603)) (node (node (lf 10625756967207516209168) (lf 136350046027806) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 139100905906333) (lf 8255168603) (lf 139104127525053))) (node (node (node (lf 110511187370117) (lf 3326251) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417379) (lf 126456722931776) (lf 1417379) (lf 1417379)) (lf 127008023109831) (lf 8302034753247350751392)) (node (node (lf 117108525703317) (lf 3490135) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460905) (lf 16912466044) (lf 12953460905) (lf 12953460905)) (lf 14966989007) (lf 2072813)) (node (node (lf 33537319477269) (lf 10604445726) (lf 33537319477269) (lf 33537319477269)) (lf 1116998272919437480) (lf 135804653068487) (lf 16712114357)) (node (node (lf 123708011454609) (lf 14227767331) (lf 123708011454609) (lf 123708011454609)) (lf 69823216672799) (lf 53332555767885) (lf 8523817057)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 11274838056) (lf 12148056197) (lf 12148056197)) (lf 12953575601) (lf 139103053717709)) (node (node (lf 9961593105863934074886) (lf 3178813) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12684992677) (lf 16912449603) (lf 12684992677) (lf 12684992677)) (lf 8560226109437932765320) (lf 108203214782563847118798918)) (node (node (lf 10256777031044682629126) (lf 3457383) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 33538661720085) (lf 15101206733) (lf 16040960177)) (node (node (lf 18144022454295) (lf 10469269532) (lf 18144022454295) (lf 18144022454295)) (lf 9224227824150620029082) (lf 136903762043093) (lf 16712130743))) (node (node (node (lf 11074117765) (lf 3244315) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 116560312827956) (lf 127005875364007) (lf 127005875364007)) (lf 46734143692805) (lf 69825364418639)) (node (node (lf 7674638256168252850316) (lf 3342661) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7449600047) (lf 15772319828) (lf 7449600047) (lf 7449600047)) (lf 1053962173398220994) (lf 66527500509225)) (node (node (lf 10805780631) (lf 3506553) (lf 10805780631) (lf 10805780631)) (lf 11437512784544503578646) (lf 14698602707) (lf 811091)) (node (node (lf 1318945) (lf 10470015004) (lf 1318945) (lf 1318945)) (lf 106115557187765) (lf 136904298930329) (lf 16980599003))) (node (node (node (lf 13355835527) (lf 3211559) (lf 13355835527) (lf 13355835527)) (node (lf 11879653543) (lf 126456051843126) (lf 11879653543) (lf 11879653543)) (lf 56630687899719) (lf 6510338129)) (node (node (lf 46732801122323) (lf 3342667) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416605737) (lf 15435915366) (lf 35737416605737) (lf 35737416605737)) (lf 14832738445) (lf 16712016073)) (node (node (lf 10404369013426501148690) (lf 3211649) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16711606425) (lf 9003002018649834406036) (lf 1859795)) (node (node (lf 88521357598865) (lf 11275624488) (lf 88521357598865) (lf 88521357598865)) (lf 35738356244535) (lf 14832853203) (lf 1139548160517701820))) (node (node (node (lf 6198790635083801870468) (lf 3457327) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1532079) (lf 138551351017536) (lf 1532079) (lf 1532079)) (lf 8486430125394151096454) (lf 1013430876934635680)) (node (node (lf 117108525670533) (lf 3244381) (lf 117108525670533) (lf 117108525670533)) (lf 1466419) (lf 16040714439) (lf 16980484269)) (node (node (lf 85837127663781805736280084) (lf 12080840756) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1531963) (lf 9076770979996205891734) (lf 2007253)) (node (node (lf 319523) (lf 15033172003) (lf 319523) (lf 319523)) (lf 106115691405495) (lf 68725718556749) (lf 8389599297))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 1466531) (lf 1335403) (lf 1466531) (lf 1466531)) (lf 105015911309471) (lf 139103322218715)) (node (node (lf 9887797121270329483268) (lf 3375413) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1417261) (lf 14228676692) (lf 1417261) (lf 1417261)) (lf 99135754527527676485877828) (lf 1099008067021586596)) (node (node (lf 7822230218758660702340) (lf 3318163) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3691405331) (lf 8781650092566125265038) (lf 69826438291535)) (node (node (lf 121506840682651) (lf 13423018056) (lf 121506840682651) (lf 121506840682651)) (lf 4228341787) (lf 48934106603593) (lf 8121147495))) (node (node (node (lf 4630585349) (lf 3178765) (lf 4630585349) (lf 4630585349)) (node (lf 56628003282983) (lf 123156577386536) (lf 56628003282983) (lf 56628003282983)) (lf 1597507) (lf 8265136760400524181660)) (node (node (lf 113811198713999) (lf 3326271) (lf 113811198713999) (lf 113811198713999)) (node (lf 15906218125) (lf 117661166649416) (lf 15906218125) (lf 15906218125)) (lf 745549) (lf 131407143297191)) (node (node (lf 118208171548823) (lf 3285391) (lf 118208171548823) (lf 118208171548823)) (lf 93091568025196665124454420) (lf 14027399313) (lf 1071986469257216176)) (node (node (lf 86441664369572614550798358) (lf 105563585773596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860085) (lf 136903762043081) (lf 13872496543863466164312))) (node (node (node (lf 1543577607) (lf 3359007) (lf 1543577607) (lf 1543577607)) (node (lf 1384489) (lf 15772057652) (lf 1384489) (lf 1384489)) (lf 14295834821) (lf 123710025195679)) (node (node (lf 3422740499) (lf 3293511) (lf 3422740499) (lf 3422740499)) (node (lf 16040468655) (lf 126458199326806) (lf 16040468655) (lf 16040468655)) (lf 7315497029) (lf 16712016103)) (node (node (lf 14563877013) (lf 3309947) (lf 14563877013) (lf 14563877013)) (lf 12282290327) (lf 51132995510293) (lf 2056437)) (node (node (lf 53328528793617) (lf 100066161770526) (lf 53328528793617) (lf 53328528793617)) (lf 106115557138605) (lf 9150562459341049888920) (lf 8389615709))) (node (node (node (lf 40134925950983) (lf 3457321) (lf 40134925950983) (lf 40134925950983)) (node (lf 385069) (lf 12214845494) (lf 385069) (lf 385069)) (lf 98531217785703672605851654) (lf 123710025212065)) (node (node (lf 10182836931262867980292) (lf 3424597) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106114751783057) (lf 16644923512) (lf 106114751783057) (lf 106114751783057)) (lf 6376005711) (lf 876643)) (node (node (lf 981871590655615122) (lf 105562780467216) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711590057) (lf 52232641372183) (lf 8121131061)) (node (node (lf 106113677893785) (lf 12885426211) (lf 106113677893785) (lf 106113677893785)) (lf 35738356146207) (lf 14698569883) (lf 8523604031)))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 1204357) (lf 1204357)) (node (lf 29139809902597) (lf 16912449571) (lf 29139809902597) (lf 29139809902597)) (lf 860289795624386718) (lf 139103053766813)) (node (node (lf 112710479093893) (lf 3522869) (lf 112710479093893) (lf 112710479093893)) (node (lf 3020201997) (lf 15033983072) (lf 3020201997) (lf 3020201997)) (lf 114912455614661) (lf 1099008067021340836)) (node (node (lf 47830836371475) (lf 3162467) (lf 47830836371475) (lf 47830836371475)) (lf 12148170899) (lf 123709085573321) (lf 13503584176538449985582)) (node (node (lf 6936696433977169445004) (lf 15436284006) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12819341499) (lf 66526426882121) (lf 8523800663))) (node (node (node (lf 4630814725) (lf 3522833) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 138549740404776) (lf 56628540203047) (lf 56628540203047)) (lf 811075) (lf 53332690034775)) (node (node (lf 783713206245908614) (lf 3440961) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4228259887) (lf 15772221512) (lf 4228259887) (lf 4228259887)) (lf 12175328519692063703106) (lf 9076843046387410583718)) (node (node (lf 118209782145171) (lf 3391859) (lf 118209782145171) (lf 118209782145171)) (lf 9002857884217955877012) (lf 6107603027) (lf 958563)) (node (node (lf 122606352326811) (lf 117658213859356) (lf 122606352326811) (lf 122606352326811)) (lf 68723839311925) (lf 136904298930389) (lf 8523849851))) (node (node (node (lf 2617434119) (lf 3211553) (lf 2617434119) (lf 2617434119)) (node (lf 26940786663433) (lf 105565330604086) (lf 26940786663433) (lf 26940786663433)) (lf 117111747289221) (lf 122610245099679)) (node (node (lf 10403111059) (lf 3457353) (lf 10403111059) (lf 10403111059)) (node (lf 12819226767) (lf 14362329174) (lf 12819226767) (lf 12819226767)) (lf 14027432133) (lf 136904835915945)) (node (node (lf 1269787) (lf 3441021) (lf 1269787) (lf 1269787)) (lf 12282405017) (lf 102762974708232082422267924) (lf 2056439)) (node (node (lf 10625612834976808796176) (lf 117658348077086) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 139101174472861) (lf 8255152219) (lf 114852565098911132447113276))) (node (node (node (lf 110511187370119) (lf 3244331) (lf 110511187370119) (lf 110511187370119)) (node (lf 876603) (lf 116561118134336) (lf 876603) (lf 876603)) (lf 127008023060679) (lf 123709890896033)) (node (node (lf 117108525670547) (lf 3359063) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751766673) (lf 1925246) (lf 106114751766673) (lf 106114751766673)) (lf 7449862223) (lf 1925347)) (node (node (lf 1286173) (lf 138548129792016) (lf 1286173) (lf 1286173)) (lf 16711688345) (lf 103367511405016791359471638) (lf 16980582645)) (node (node (lf 106113677861009) (lf 1597603) (lf 106113677861009) (lf 106113677861009)) (lf 69823216705591) (lf 53332555817045) (lf 8523849849)))) (node (node (node (node (lf 1335431) (lf 3391749) (lf 1335431) (lf 1335431)) (node (lf 12148088997) (lf 98967321215016) (lf 12148088997) (lf 12148088997)) (lf 11806208975238779502624) (lf 139103322218701)) (node (node (lf 17043571204103) (lf 3506487) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879686309) (lf 1597547) (lf 11879686309) (lf 11879686309)) (lf 114912455598217) (lf 61029808365607)) (node (node (lf 47832447049751) (lf 3342691) (lf 47832447049751) (lf 47832447049751)) (lf 33538661834789) (lf 14027448465) (lf 131407143362735)) (node (node (lf 8117414155484147122316) (lf 16912679036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16845889723) (lf 66526963769417) (lf 7986667575))) (node (node (node (lf 11074084997) (lf 3178773) (lf 11074084997) (lf 11074084997)) (node (lf 127005338443943) (lf 12080144436) (lf 127005338443943) (lf 127005338443943)) (lf 1859779) (lf 69825498701855)) (node (node (lf 82209907429036952849072140) (lf 3178821) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3154436111) (lf 117661971955796) (lf 3154436111) (lf 3154436111)) (lf 1695939) (lf 66527500755017)) (node (node (lf 6715326495144419672198) (lf 3408249) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638307581975) (lf 14430150867) (lf 974899)) (node (node (lf 8191210140627843104918) (lf 15771861020) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810909) (lf 136903762026649) (lf 8523833403))) (node (node (node (lf 11208302727) (lf 3227941) (lf 11208302727) (lf 11208302727)) (node (lf 10920940888539839889416) (lf 116560447045686) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1630279) (lf 1004422578034032798)) (node (node (lf 1220629) (lf 3244363) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 136354475212896) (lf 1450033) (lf 1450033)) (lf 15906480325) (lf 16712016073)) (node (node (lf 10404368998033204142098) (lf 3408255) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711688375) (lf 119311307415701) (lf 2056419)) (node (node (lf 88521357631641) (lf 138549069316126) (lf 88521357631641) (lf 88521357631641)) (lf 7084401006900703232156) (lf 8255135771) (lf 1139548161054703836))) (node (node (node (lf 110512261111941) (lf 3391789) (lf 110512261111941) (lf 110512261111941)) (node (lf 1532077) (lf 12885778496) (lf 1532077) (lf 1532077)) (lf 118211393151111) (lf 1013431976714764448)) (node (node (lf 99516071190661) (lf 3539287) (lf 99516071190661) (lf 99516071190661)) (lf 11879653521) (lf 16040730831) (lf 1941709)) (node (node (lf 51129505521685) (lf 1245219) (lf 51129505521685) (lf 51129505521685)) (lf 1116992775226982552) (lf 9076798002144061571270) (lf 2072821)) (node (node (lf 7084274890716363292816) (lf 14228414548) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216607263) (lf 68725987057749) (lf 8523817025)))) (node (node (node (node (lf 873787397950718084) (lf 3547567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 13087604776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12953559217) (lf 121510330736797)) (node (node (lf 9961593105864873598982) (lf 3244349) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11611185293) (lf 16913031292) (lf 11611185293) (lf 11611185293)) (lf 8560262138234951729288) (lf 108203214782563847118798886)) (node (node (lf 87421443301523) (lf 3506535) (lf 87421443301523) (lf 87421443301523)) (lf 11363464594523139899412) (lf 123709085556881) (lf 16040730801)) (node (node (lf 34636831121435) (lf 10940022812) (lf 34636831121435) (lf 34636831121435)) (lf 1548349) (lf 119311441764505) (lf 16577781975))) (node (node (node (lf 13221601413) (lf 3277083) (lf 13221601413) (lf 13221601413)) (node (lf 127005338427527) (lf 117659824472116) (lf 127005338427527) (lf 127005338427527)) (lf 11953832472922519257092) (lf 52232641437727)) (node (node (lf 7674638256168252850312) (lf 3162439) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7449468943) (lf 136353669906516) (lf 7449468943) (lf 7449468943)) (lf 1679437) (lf 1908967)) (node (node (lf 10268893321) (lf 3539321) (lf 10268893321) (lf 10268893321)) (lf 11437512780695877238806) (lf 14430134419) (lf 811059)) (node (node (lf 18144022470673) (lf 10603487262) (lf 18144022470673) (lf 18144022470673)) (lf 106115557187741) (lf 136903761928345) (lf 16980598971))) (node (node (node (lf 13355901063) (lf 3227943) (lf 13355901063) (lf 13355901063)) (node (lf 15637749927) (lf 12214689846) (lf 15637749927) (lf 15637749927)) (lf 47833655336967) (lf 6510321697)) (node (node (lf 29139004465157) (lf 3178833) (lf 29139004465157) (lf 29139004465157)) (node (lf 26941055115281) (lf 136354877866086) (lf 26941055115281) (lf 26941055115281)) (lf 15906480269) (lf 16712016041)) (node (node (lf 87421711769747) (lf 3342721) (lf 87421711769747) (lf 87421711769747)) (lf 12953493673) (lf 9002984002601856041108) (lf 1728691)) (node (node (lf 106113677910169) (lf 12080021539) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244511) (lf 14832853147) (lf 9335178535360133824700))) (node (node (node (lf 7379454313395251101828) (lf 3522863) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1925295) (lf 12885934144) (lf 1925295) (lf 1925295)) (lf 8486466157489704943750) (lf 1859683)) (node (node (lf 117110136348821) (lf 3277149) (lf 117110136348821) (lf 117110136348821)) (lf 3691421747) (lf 13893165199) (lf 15906480301)) (node (node (lf 85837127663781805736280076) (lf 12215058486) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 4228358203) (lf 9076798002144061472918) (lf 2007221)) (node (node (lf 417827) (lf 15033720928) (lf 417827) (lf 417827)) (lf 106115691405471) (lf 51132995575837) (lf 8389402689))))) (node (node (node (node (node (lf 155655) (lf 3195139) (lf 155655) (lf 155655)) (node (lf 1859747) (lf 1925283) (lf 1859747) (lf 1859747)) (lf 105015642808479) (lf 123709890977949)) (node (node (lf 9887797121271134789636) (lf 3391797) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3288703013) (lf 14362001475) (lf 3288703013) (lf 3288703013)) (lf 99135754527523827993837576) (lf 1062977070576468132)) (node (node (lf 7822230220957683957892) (lf 3342687) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 92484965266054652776169490) (lf 1712209) (lf 69826438291503)) (node (node (lf 103914386186389) (lf 14228324436) (lf 103914386186389) (lf 103914386186389)) (lf 8254906427) (lf 66526426882133) (lf 8121147479))) (node (node (node (lf 4630618117) (lf 3244301) (lf 4630618117) (lf 4630618117)) (node (lf 30239321546759) (lf 126455112319016) (lf 30239321546759) (lf 30239321546759)) (lf 565315) (lf 9298167940976811278492)) (node (node (lf 96217938911367) (lf 3350935) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707709976289488437388) (lf 123158724870216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 876621) (lf 9076870068535266394310)) (node (node (lf 118207768879239) (lf 3342703) (lf 118207768879239) (lf 118207768879239)) (lf 11363716799950764670996) (lf 15101206673) (lf 130857723101360)) (node (node (lf 86441664369572614550798350) (lf 10469531676) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723570860061) (lf 119311441666201) (lf 16712016089))) (node (node (node (lf 2617319431) (lf 3490079) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663461) (lf 136351522422836) (lf 26940786663461) (lf 26940786663461)) (lf 117111478853765) (lf 123710025162959)) (node (node (lf 82814444134824463330082835) (lf 3342663) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226791) (lf 15772336214) (lf 12819226791) (lf 12819226791)) (lf 5167947789) (lf 15638257865)) (node (node (lf 14563942553) (lf 3342715) (lf 14563942553) (lf 14563942553)) (lf 9076653868811560468630) (lf 102762974726248130400632900) (lf 2007267)) (node (node (lf 53330676293663) (lf 105563719991326) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472885) (lf 9150593986187843141784) (lf 8389615677))) (node (node (node (lf 40134925950981) (lf 3522857) (lf 40134925950981) (lf 40134925950981)) (node (lf 483373) (lf 12885450816) (lf 483373) (lf 483373)) (lf 118211393167559) (lf 123710025113761)) (node (node (lf 86321931657363) (lf 3473749) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953460911) (lf 16912449643) (lf 12953460911) (lf 12953460911)) (lf 6375989319) (lf 1007723)) (node (node (lf 981886983952629915) (lf 9664225296) (lf 981886983952629915) (lf 981886983952629915)) (lf 16711590041) (lf 103367511432038939215151174) (lf 8389566549)) (node (node (lf 123705863938201) (lf 12886237248) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956079) (lf 16846119067) (lf 69827243532351)))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 1335429) (lf 1335429)) (node (lf 10773096719422698307588) (lf 16912769148) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1581121) (lf 123709890928845)) (node (node (lf 774704907479523460) (lf 3359031) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4094009357) (lf 15435874371) (lf 4094009357) (lf 4094009357)) (lf 114912455614601) (lf 1892455)) (node (node (lf 47832446984211) (lf 3195235) (lf 47832446984211) (lf 47832446984211)) (lf 12550856883) (lf 14027448521) (lf 16040911055)) (node (node (lf 8117288054694580748428) (lf 1245291) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12685107355) (lf 53332287332425) (lf 8523800631))) (node (node (node (lf 78582687194285503361908741) (lf 3391763) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 56628540137479) (lf 11275321384) (lf 56628540137479) (lf 56628540137479)) (lf 1614019) (lf 53332690001999)) (node (node (lf 927837190414786694) (lf 3473729) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3288719375) (lf 136352864600136) (lf 3288719375) (lf 3288719375)) (lf 1695949) (lf 9076870068535266164902)) (node (node (lf 118208171532423) (lf 3506547) (lf 118208171532423) (lf 118208171532423)) (lf 1499191) (lf 5704933395) (lf 958547)) (node (node (lf 122606218076311) (lf 123155772080156) (lf 122606218076311) (lf 122606218076311)) (lf 35738221912093) (lf 123709622493337) (lf 8389615707))) (node (node (node (lf 4764917767) (lf 3244321) (lf 4764917767) (lf 4764917767)) (node (lf 26940786647049) (lf 12214362166) (lf 26940786647049) (lf 26940786647049)) (lf 13758931077) (lf 122609976598687)) (node (node (lf 12013756563) (lf 3490121) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 126458870415456) (lf 16040583343) (lf 16040583343)) (lf 14832771277) (lf 2040041)) (node (node (lf 17044376608787) (lf 3539325) (lf 17044376608787) (lf 17044376608787)) (lf 16711606453) (lf 102762974726246480931749908) (lf 2023651)) (node (node (lf 10625756967207516225564) (lf 123155906297886) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 139100905971885) (lf 6241869851) (lf 139105067180253))) (node (node (node (lf 110512261111943) (lf 3260715) (lf 110512261111943) (lf 110512261111943)) (node (lf 10994736881380318609442) (lf 117660629778496) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 118210990497927) (lf 123709622460577)) (node (node (lf 117110136283283) (lf 3408215) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 138555109113976) (lf 12953460909) (lf 12953460909)) (lf 6375989263) (lf 2056427)) (node (node (lf 33537051025429) (lf 9664708624) (lf 33537051025429) (lf 33537051025429)) (lf 16711491737) (lf 103367511432038939215052822) (lf 2040053)) (node (node (lf 123705863905425) (lf 13422362659) (lf 123705863905425) (lf 123705863905425)) (lf 34638307647519) (lf 68725718605909) (lf 8523849825)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 11342749829) (lf 100066832859176) (lf 11342749829) (lf 11342749829)) (lf 12953575613) (lf 123709890863261)) (node (node (lf 25840603766799) (lf 3522871) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685025453) (lf 16643981379) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443769540) (lf 56631493189671)) (node (node (lf 47832446984199) (lf 3359079) (lf 47832446984199) (lf 47832446984199)) (lf 33538661834773) (lf 123709085556937) (lf 1076488969238724782)) (node (node (lf 8117414157133615890572) (lf 1245310) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12550824091) (lf 123709622509781) (lf 16712130791))) (node (node (node (lf 13221568645) (lf 3211543) (lf 13221568645) (lf 13221568645)) (node (lf 127005875314855) (lf 13087703092) (lf 127005875314855) (lf 127005875314855)) (lf 1613893) (lf 69825364451415)) (node (node (lf 97317584773257) (lf 3260741) (lf 97317584773257) (lf 97317584773257)) (node (lf 7449468967) (lf 123159530176596) (lf 7449468967) (lf 7449468967)) (lf 1794255) (lf 66527500754985)) (node (node (lf 7896026205551422750854) (lf 3449251) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437260579116744491030) (lf 14698586323) (lf 1007715)) (node (node (lf 8191210140627843072142) (lf 136349911810076) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 95509714830349899919687708) (lf 136904298930377) (lf 8255135803))) (node (node (node (lf 13355786375) (lf 3309861) (lf 13355786375) (lf 13355786375)) (node (lf 10920940892388331929608) (lf 117659958689846) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 47834058006599) (lf 1843297)) (node (node (lf 29139004465171) (lf 3260747) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416622121) (lf 138553498501216) (lf 35737416622121) (lf 35737416622121)) (lf 13758931085) (lf 16712016041)) (node (node (lf 10404369013426501156891) (lf 3506559) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12282306713) (lf 9003002018649834406084) (lf 2056403)) (node (node (lf 106113677910173) (lf 10604232734) (lf 106113677910173) (lf 106113677910173)) (lf 9298010295745849426076) (lf 104576584825608357357961242) (lf 1139548161054703804))) (node (node (node (lf 110511187435657) (lf 3457325) (lf 110511187435657) (lf 110511187435657)) (node (lf 1925293) (lf 15772155968) (lf 1925293) (lf 1925293)) (lf 127008023044231) (lf 1013431976714698912)) (node (node (lf 117108257235077) (lf 3391835) (lf 117108257235077) (lf 117108257235077)) (lf 12953460881) (lf 14027448463) (lf 1941677)) (node (node (lf 51131384569877) (lf 1335448) (lf 51131384569877) (lf 51131384569877)) (lf 1116998272919339160) (lf 8191327264458147414166) (lf 16980549845)) (node (node (lf 1335331) (lf 14362001443) (lf 1335331) (lf 1335331)) (lf 96114251527134608856891438) (lf 53332555767837) (lf 8523620417)))) (node (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 109962437656616) (lf 1368103) (lf 1368103)) (lf 12953559201) (lf 139103053717661)) (node (node (lf 87420906365063) (lf 3277117) (lf 87420906365063) (lf 87420906365063)) (node (lf 15906218149) (lf 1032259) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443769480) (lf 108203214755541699262988326)) (node (node (lf 118207768879251) (lf 3539303) (lf 118207768879251) (lf 118207768879251)) (lf 11363716799950764785700) (lf 14027432081) (lf 15906709713)) (node (node (lf 34636831121431) (lf 92369446043676) (lf 34636831121431) (lf 34636831121431)) (lf 35738222026805) (lf 123709622509769) (lf 16577781943))) (node (node (node (lf 11074183301) (lf 3326235) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298439) (lf 123157382692916) (lf 127005875298439) (lf 127005875298439)) (lf 117111747322053) (lf 69825364418591)) (node (node (lf 7674638256168252833928) (lf 3211591) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 91277957943850287122137102) (lf 138552693194836) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 5436448837) (lf 16712016103)) (node (node (lf 14563877015) (lf 3187075) (lf 14563877015) (lf 14563877015)) (lf 11437512784544503480342) (lf 14698569875) (lf 679987)) (node (node (lf 35736342749213) (lf 10940039198) (lf 35736342749213) (lf 35736342749213)) (lf 139101174472891) (lf 9150593986187843240136) (lf 16846119099))) (node (node (node (lf 13356032135) (lf 3326247) (lf 13356032135) (lf 13356032135)) (node (lf 97318121808009) (lf 15772074038) (lf 97318121808009) (lf 97318121808009)) (lf 56629748359175) (lf 106389051217826615441096736)) (node (node (lf 46731190509573) (lf 3342673) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737416572945) (lf 138553901154406) (lf 35737416572945) (lf 35737416572945)) (lf 8707854109071898083468) (lf 15638012073)) (node (node (lf 102815008792731) (lf 10201726992) (lf 102815008792731) (lf 102815008792731)) (lf 12953493657) (lf 9003002017000365523092) (lf 9224480056518695862450)) (node (node (lf 123705863954585) (lf 12080930868) (lf 123705863954585) (lf 123705863954585)) (lf 35738356211759) (lf 14967070931) (lf 1139544861982818492))) (node (node (node (lf 1155085) (lf 3178801) (lf 1155085) (lf 1155085)) (node (lf 1532067) (lf 13422362691) (lf 1532067) (lf 1532067)) (lf 1646665) (lf 13060772241828601151522)) (node (node (lf 117110136283269) (lf 3342685) (lf 117110136283269) (lf 117110136283269)) (lf 3959857203) (lf 16040845519) (lf 16980484301)) (node (node (lf 85837127663780156267462668) (lf 12886147136) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 4094124083) (lf 9076798001593970114710) (lf 16443416757)) (node (node (lf 811043) (lf 15435874339) (lf 811043) (lf 811043)) (lf 106115691372719) (lf 68725718556701) (lf 8120967233))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227907) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 16643981347) (lf 1351717) (lf 1351717)) (lf 864796144299327662) (lf 139103053766869)) (node (node (lf 86321394720901) (lf 3424565) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094042157) (lf 14362894422) (lf 4094042157) (lf 4094042157)) (lf 99135754527527676485877768) (lf 1099005867595432100)) (node (node (lf 1237015) (lf 3490145) (lf 1237015) (lf 1237015)) (lf 12282405043) (lf 53331750363153) (lf 13503584176538450182222)) (node (node (lf 121506572230805) (lf 14362542166) (lf 121506572230805) (lf 121506572230805)) (lf 8254873627) (lf 53332287348809) (lf 8121147447))) (node (node (node (lf 2483200005) (lf 3211535) (lf 2483200005) (lf 2483200005)) (node (lf 56628540153895) (lf 11275165736) (lf 56628540153895) (lf 56628540153895)) (lf 581699) (lf 9298154428528259072156)) (node (node (lf 113810124955783) (lf 3375425) (lf 113810124955783) (lf 113810124955783)) (node (lf 1433647) (lf 126457259802696) (lf 1433647) (lf 1433647)) (lf 745551) (lf 9076870068535266394278)) (node (node (lf 118209782161559) (lf 3482023) (lf 118209782161559) (lf 118209782161559)) (lf 12685058213) (lf 1728595) (lf 130857454665904)) (node (node (lf 86441664369572614550765582) (lf 13087506460) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738221977645) (lf 136903762043033) (lf 1121531563521933528))) (node (node (node (lf 4764803079) (lf 3522847) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 138550545711156) (lf 22542605918217) (lf 22542605918217)) (lf 13490495621) (lf 123710025162911)) (node (node (lf 10134659219) (lf 3375433) (lf 10134659219) (lf 10134659219)) (node (lf 11745419407) (lf 136353804124246) (lf 11745419407) (lf 11745419407)) (lf 7315628109) (lf 15638257833)) (node (node (lf 14563877001) (lf 3391869) (lf 14563877001) (lf 14563877001)) (lf 12953510069) (lf 102762089264516544363790356) (lf 2007251)) (node (node (lf 35736342732817) (lf 10603749406) (lf 35736342732817) (lf 35736342732817)) (lf 106115557073053) (lf 1794139) (lf 68727731888189))) (node (node (node (lf 40134926016521) (lf 3162411) (lf 40134926016521) (lf 40134926016521)) (node (lf 876589) (lf 13087801408) (lf 876589) (lf 876589)) (lf 127007486189767) (lf 123709890961617)) (node (node (lf 99516071190675) (lf 3490133) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702673) (lf 16913358972) (lf 11879702673) (lf 11879702673)) (lf 7449731143) (lf 1941739)) (node (node (lf 981886983818403986) (lf 123154966773776) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953395353) (lf 103366625961301253300994070) (lf 8389566517)) (node (node (lf 106113677893777) (lf 1597475) (lf 106113677893777) (lf 106113677893777)) (lf 69823350956063) (lf 9224371956933029675162) (lf 69826438225983)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (node (lf 10773132750418740527108) (lf 1032227) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 4362575921) (lf 139103322218709)) (node (node (lf 918828891648401540) (lf 3408183) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7315234829) (lf 15436636262) (lf 7315234829) (lf 7315234829)) (lf 128106595147913) (lf 57731273252903)) (node (node (lf 30238650327047) (lf 3228003) (lf 30238650327047) (lf 30238650327047)) (lf 6863008549520194945170) (lf 15101206735) (lf 16040911023)) (node (node (lf 8117414157133615939732) (lf 1925272) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16845873339) (lf 66526963769429) (lf 7986798679))) (node (node (node (lf 9463472261) (lf 3490067) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 100067638165556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1630403) (lf 69825498701911)) (node (node (lf 26940249612297) (lf 3522881) (lf 26940249612297) (lf 26940249612297)) (node (lf 7449485359) (lf 138551887888456) (lf 7449485359) (lf 7449485359)) (lf 1679555) (lf 9076870067985174806694)) (node (node (lf 118209782210711) (lf 3252619) (lf 118209782210711) (lf 118209782210711)) (lf 34638307680279) (lf 6107619411) (lf 958515)) (node (node (lf 7010483411371519295630) (lf 126454307012636) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 33538661785629) (lf 136903762026697) (lf 8389615675))) (node (node (node (lf 4765048839) (lf 3178789) (lf 4765048839) (lf 4765048839)) (node (lf 10920688686960707141640) (lf 13087719478) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14295801989) (lf 1008928926708973774)) (node (node (lf 14161240211) (lf 3162443) (lf 14161240211) (lf 14161240211)) (node (lf 16040452239) (lf 15033262176) (lf 16040452239) (lf 16040452239)) (lf 15906513101) (lf 1908937)) (node (node (lf 32437673631771) (lf 3359103) (lf 32437673631771) (lf 32437673631771)) (lf 12953510057) (lf 102762974726248130400518164) (lf 2023635)) (node (node (lf 10625756967207516225552) (lf 126454441230366) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 139100905971869) (lf 6376087635) (lf 139105067049149))) (node (node (node (lf 92919001325701) (lf 3309867) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433773) (lf 123158187999296) (lf 1433773) (lf 1433773)) (lf 127007083520135) (lf 1013431976714764496)) (node (node (lf 86321931657349) (lf 3473751) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879686289) (lf 16644030584) (lf 11879686289) (lf 11879686289)) (lf 14027448519) (lf 1941613)) (node (node (lf 51131384569883) (lf 10470227996) (lf 51131384569883) (lf 51131384569883)) (lf 864791196094234776) (lf 103367511432038389123694614) (lf 16712114389)) (node (node (lf 123708011454617) (lf 13423108168) (lf 123708011454617) (lf 123708011454617)) (lf 69823216672815) (lf 51133398294557) (lf 8523849793)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 105564391079976) (lf 12148121765) (lf 12148121765)) (lf 106115691421857) (lf 139103322218653)) (node (node (lf 43432789811215) (lf 3359035) (lf 43432789811215) (lf 43432789811215)) (node (lf 15906250925) (lf 16644595832) (lf 15906250925) (lf 15906250925)) (lf 7969930299079227113608) (lf 61029808136231)) (node (node (lf 10256632915856606773254) (lf 3408231) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 29140480991253) (lf 14027432137) (lf 16040960209)) (node (node (lf 1302559) (lf 86871887822876) (lf 1302559) (lf 1302559)) (lf 16845856923) (lf 119311441764553) (lf 16712130775))) (node (node (node (lf 10000375941) (lf 3277079) (lf 10000375941) (lf 10000375941)) (node (lf 127004935774343) (lf 109963242962996) (lf 127004935774343) (lf 127004935774343)) (lf 46734412161093) (lf 52232909938719)) (node (node (lf 7674566190327676371080) (lf 3293509) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4228243471) (lf 126458065109076) (lf 4228243471) (lf 4228243471)) (lf 1794243) (lf 57731273269289)) (node (node (lf 10268893333) (lf 3473785) (lf 10268893333) (lf 10268893333)) (lf 11437512784544503578662) (lf 14295916691) (lf 1007699)) (node (node (lf 8191210140077751713934) (lf 138548935098396) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 95509714830349899919622172) (lf 123709622395033) (lf 114248139091603012690067514))) (node (node (node (lf 11208351879) (lf 3326245) (lf 11208351879) (lf 11208351879)) (node (lf 10920940892388331913224) (lf 123157516910646) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 56630151028807) (lf 6510338141)) (node (node (lf 46731190509587) (lf 3293515) (lf 46731190509587) (lf 46731190509587)) (node (lf 26941189333009) (lf 15033417824) (lf 26941189333009) (lf 26941189333009)) (lf 15906611405) (lf 15638012073)) (node (node (lf 10404369013426366930962) (lf 3539327) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16711606441) (lf 8117540287063797563540) (lf 2056371)) (node (node (lf 123705863954589) (lf 11274616867) (lf 123705863954589) (lf 123705863954589)) (lf 1564735) (lf 14967087323) (lf 1139548161054572732))) (node (node (node (lf 110512261243017) (lf 3522861) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433763) (lf 136352327729216) (lf 1433763) (lf 1433763)) (lf 7896134315035445444742) (lf 1013431976446263456)) (node (node (lf 117110136316053) (lf 3178845) (lf 117110136316053) (lf 117110136316053)) (lf 7084346957107568115856) (lf 14966972615) (lf 16980484301)) (node (node (lf 85835946946058649289785356) (lf 11275534376) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1116998272785121432) (lf 9076798002144061571222) (lf 16980549813)) (node (node (lf 303139) (lf 14362632278) (lf 303139) (lf 303139)) (lf 96114251527134608856825886) (lf 68725987057693) (lf 8389599329)))) (node (node (node (node (lf 1409359877) (lf 3178761) (lf 1409359877) (lf 1409359877)) (node (lf 30239724216359) (lf 116559507521576) (lf 30239724216359) (lf 30239724216359)) (lf 12953460897) (lf 139103053652125)) (node (node (lf 96217938927759) (lf 3326269) (lf 96217938927759) (lf 96217938927759)) (node (lf 12684992653) (lf 1597566) (lf 12684992653) (lf 12684992653)) (lf 8560262142083443753096) (lf 108203214782563847118569510)) (node (node (lf 87421443301511) (lf 3211631) (lf 87421443301511) (lf 87421443301511)) (lf 11363716799950764785684) (lf 15101206729) (lf 130857723298000)) (node (node (lf 34636696870935) (lf 98966515908636) (lf 34636696870935) (lf 34636696870935)) (lf 35738222026781) (lf 136904298930391) (lf 16577650871))) (node (node (node (lf 13221666949) (lf 3490077) (lf 13221666949) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 126455917625396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13758963909) (lf 105785658228184424664121374)) (node (node (lf 1543675923) (lf 3227975) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 14228111444) (lf 11879702695) (lf 11879702695)) (lf 6241787981) (lf 15638257865)) (node (node (lf 10805780629) (lf 3219847) (lf 10805780629) (lf 10805780629)) (lf 93696104730988573316399126) (lf 8043744303020015894674) (lf 111830139851395718072385586)) (node (node (lf 53328528793629) (lf 92369580261406) (lf 53328528793629) (lf 53328528793629)) (lf 139100906021045) (lf 8265118743802991411352) (lf 1135045110511911098))) (node (node (node (lf 7305658333200028598407) (lf 3375401) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342749833) (lf 136351656640566) (lf 11342749833) (lf 11342749833)) (lf 56630687948871) (lf 123710025212121)) (node (node (lf 46732801187861) (lf 3375445) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215908654132681342992) (lf 15436071014) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1695823) (lf 136904835670185)) (node (node (lf 120407194837147) (lf 86871082516496) (lf 120407194837147) (lf 120407194837147)) (lf 16711688373) (lf 9003002018649834291348) (lf 8389599349)) (node (node (lf 106113677910161) (lf 12214255651) (lf 106113677910161) (lf 106113677910161)) (lf 35738356211743) (lf 16846151899) (lf 8523833439))) (node (node (node (lf 24740957921293) (lf 3211569) (lf 24740957921293) (lf 24740957921293)) (node (lf 1925307) (lf 13423370312) (lf 1925307) (lf 1925307)) (lf 44535120453701) (lf 1892579)) (node (node (lf 6641530511650192507012) (lf 3211615) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187603) (lf 14966972559) (lf 16980484269)) (node (node (lf 85837127663781805736230924) (lf 1245251) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 4094124059) (lf 1777753) (lf 2023543)) (node (node (lf 1351843) (lf 15436374118) (lf 1351843) (lf 1351843)) (lf 106115691372703) (lf 105181121531399715726917660) (lf 1729451534465105984))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15923dbc6e50f6d 0x1592579c4590b0e 0x2ad257ac45f0c5a 0x2b0257bcab30b12) (w 0x2bde57b858f0b0a 0x62a57cc5290ad1 0x159a57dc2990536 0x1f622b3c56d0e62)) (q (w 0x23aa2b6c7dd0e86 0x1f7646387d992a2 0x224c34e873b0675 0x23c440b88191232) (w 0x1adc113856711de 0x223240bc79308b2 0x25244a34afd92a2 0x1a143a2868a928f))) (q (q (w 0xfbc10f83368d0b 0x213c435820d04da 0x200440388031012 0x1f4a345c78d000e) (w 0x1dd43dc8aff8de2 0x6541c681689603 0x1cf42b44b03831a 0x1d1c2ab4b058e66)) (q (w 0x1d542ac45578abe 0xce22afc7750fa6 0x2c260898b0785f6 0x2c2e29485830a91) (w 0x6a4a7c951129d 0x15aa586c11b023e 0x1e4c2c18b0f8226 0x1d3c2bd4b118a52)))) (q (q (q (w 0x191423285758aea 0x3f4222855a8af7 0x29dc1b68a169627 0x2c5e3788a46962b) (w 0x1f4a58cc76b0fa5 0x7844e94b1b8e96 0x285a58ecad514f2 0xa0258fc36106ba)) (q (w 0x2a821fdc3fb0802 0x2aea590c5b30b76 0x2c865908aad0b62 0x26444c185af1309) (w 0x16e45524b239642 0x16dc5564b258b76 0x2622593cb2515a6 0x2c9c4c889830b6a))) (q (q (w 0x2cae07b85589653 0x23ae475895111bd 0x2c52596c9491151 0x1b645584b2f86d6) (w 0x2cbc1b38a289663 0x76c4e64b15962a 0x147c3374b2f83de 0x1594475854a9667)) (q (w 0x2cd629487610b0a 0x24a640e89290e7d 0x1e9a59bc76b0f4d 0xd945144b398ede) (w 0x24d44434b3b86c2 0x246449388ee910f 0x2cfe57e8882967b 0x26425a0c94911c1))))) (q (q (q (q (w 0x1a025a1c9830da6 0x1b5c3404b458de2 0x285c1aa8a4a968f 0xd441b38a149693) (w 0xd3c4be4b499692 0x2d265a4897b12ee 0x241a5a5c46b0d55 0x2cb444249079212)) (q (w 0xc6c5a6c413165b 0x174c1c38158969f 0x2d4623585788ba7 0x25dc4be83691321) (w 0x24d44714b53962a 0x24d6323857691c7 0x2c7c4bb835b12f9 0x2d5e21e855496ab))) (q (q (w 0x2d6653485b714dd 0x2d6e55885b715ad 0x2cec509836d1489 0x2cae3be8b2a96bb) (w 0x2cd25afc46d0ae9 0x1d842a64b358f0a 0x2d8e0f1899696c3 0x229a08bc835022d)) (q (w 0x221c192483595fa 0x2d3c209872f1156 0x268c1b3899c9157 0xadc1598336969f) (w 0x2d9e21e855696cb 0x19e25b4c1d30361 0xbec1904b6b8a3e 0xc94397831a96db)))) (q (q (q (w 0xc963cb8aca8637 0x2dbe3b8876b148d 0x2dc652280f71575 0x20fa5b9c6f10ad9) (w 0x1dd455d48199032 0xd9c509483f8ed6 0x2afa58fcb1f1462 0x235a5baca4901ee)) (q (w 0x9b4255886f1206 0x2de61e287d696ef 0x1cb42a74b7b8eee 0x204443845478a8e) (w 0x1d1c2bc454f84da 0x22144a489328e5b 0x2df6299855890e3 0xa025bfc78b15dd))) (q (q (w 0x74c0a44b818f76 0x2e163ba85589707 0x74c4df4b878c3a 0x126c265849c9713) (w 0x2e364a488849717 0x2a5e5048a970035 0x2e3e1aa836d14bd 0x187c5c8c6f70ad9)) (q (w 0x239c48488889727 0x2e5e2a58321172b 0x26525ccc76905f6 0x2e765a98b9b8fea) (w 0x28c2473c90911cd 0x29ba5cfca3d03de 0x27325d0c1e503c6 0x2d7a5d1c1e503a6)))))) (q (q (q (q (q (w 0x7940a44ba58c82 0x2ea63238574974f 0x1c7a48ac9511229 0x1ee42f34bab8de2) (w 0x2ebe309866e975b 0x152a5d8c6f10e41 0x21bc1364bb38e7a 0x2ed62ed867290df)) (q (w 0x12e25dbc4f90e29 0x19e427b85d709a2 0x1d243e94bb98cee 0x2ef630b896e9777) (w 0x2efe37c82e90e51 0x185c3d3874b0fad 0xce440a888e9783 0x1d8c5b682fb110a))) (q (q (w 0x272400d48858f0e 0x49408e89c9937a 0x2c344e54bc38246 0x2c365e189f7150e) (w 0x2d9a443c8871295 0x110c2ad4b678c36 0x2cb6596831e978b 0x1e9a5e3c0750291)) (q (w 0x113c2ad4bc98f2a 0x132c26786809797 0x26141b28a38979b 0x25e41a6897a979f) (w 0xd641b28a2e97a3 0x11242aa4bd197a2 0x2f561f0833697a7 0x13dc5ebc5e10c9d)))) (q (q (q (w 0x23ca5ecc1b5035e 0x2f6e44a856f1036 0x1d725eec4430d0d 0x1cf418f4bdf8f7a) (w 0x2f8e2d787a697c3 0x25725f2c61917a5 0x24bc4034be780ce 0x2fae003886b17d3)) (q (w 0x2fb61df83cd0501 0x12ac0038be911a5 0x2fbe17d831c97d3 0x1e2c5f8c62f0ac9) (w 0x23844a488c897e7 0x2fd617d83369193 0xf441404bf78f1a 0xe442034bf98782))) (q (q (w 0x203a203c1b50362 0xc2c068480f9022 0x2fee186875c9023 0x224c5fec90911e1) (w 0x200c459843a97ff 0x300e25588cf1803 0x2fe25fbc3e117ed 0x37c2a44c058472)) (q (w 0x264a603c7690bea 0x1fd44be4c098fda 0x2ec460489949817 0x25f41b4823f057e) (w 0x174100832d0fea 0x30364ca86a10d46 0x30344bd83531815 0x1db43d34c0b932a))))) (q (q (q (q (w 0x303e3798680981b 0x304629487930ac9 0x304e3b785990f4d 0x8fa584c7931611) (w 0xcea60ac2bf04b2 0x13bc3934c1797fe 0x233648488cc9833 0x298a471c8e31295)) (q (w 0x201c003494b8fda 0x1db434048079012 0x15244758bf09013 0x15225f8c5290f16) (w 0x108260dc3210e7a 0x1c9a162c2c5057e 0x5740d94c1d8a0a 0x308629c8bde983f))) (q (q (w 0x2252432c81b10c9 0x8cc14048959036 0x206e40d888a9847 0x9b2445cbeb04d9) (w 0x1cec19b486b90d6 0x234e46984aa97d7 0x1a0a1dcc3b90501 0x1e345ea4c258de2)) (q (w 0x232e49388ca97ab 0x152a066c0cd061d 0x23842a3430f9192 0x1bfc3414815902a) (w 0x200c40080069193 0x218e49388629007 0x20060038c011001 0x1512470cc170ad5)))) (q (q (q (w 0xf7c19e4c01886a 0x80460a4c278f26 0x30a62948bf2982b 0xcd619e87330669) (w 0xcf6536835314a9 0x30ae53587f5157d 0x1a1a616c2fb0675 0x223419d4c2f889e)) (q (w 0x135c2aa481d903a 0x30c62278556911b 0x1552619c443093d 0x56c0684c358886) (w 0x292c11a8a16986f 0x11dc60a8c189873 0x1e9c2d385bb06b2 0x1a8402e842f0f2a))) (q (q (w 0x2fc2605cc0b0d46 0x306606f87690bea 0x156261dc5a70f4d 0x16ec3d34c3d8c3a) (w 0x23863c988e0987f 0x2cb63b480df1659 0xcfa605c76d1815 0x1842434c41912a)) (q (w 0x31161ef8bf49887 0x1d72623c5330aed 0x15aa624c397072a 0x312e3c9833f17fe) (w 0x2ce21dcc3c30771 0x16e460643c38b66 0x2cfc18f4c4d95ae 0x1e546268994967f))))))) (q (q (q (q (q (q (w 0x1a0a350cc0b0d42 0x156a626c68709a6 0x44c6254c4f8a66 0x133c3904c5187e2) (w 0x119c2df4c538e4e 0x1cd43f44c5588e2 0x1ce434c4c578d32 0x17f42a44c598ad6)) (q (w 0x53c0a88b7698b7 0x9bc139840882a3 0x1af433f86aa84e7 0x19142b94c5d8f2a) (w 0x14e4320857298bf 0x4ac29d857898c3 0x23ac2a44c638f3e 0x2b9c1dc4c6595f2))) (q (q (w 0xf1c1404c67878a 0x1c145bb43c78776 0x1ce434e4c698e06 0x31b628f849e98d7) (w 0x1a9a3eec7dd0909 0x1ce42b74c6f8cfe 0x2c2c475856a98e3 0x14a43c784590b06)) (q (w 0xcfc39e856e98e7 0x1a7219fc89111de 0x23c439d89091236 0x23c63c7856b1896) (w 0xfc4089863d067d 0x312e28a8678867f 0x238c3e54c758c26 0x2466493891891c7)))) (q (q (q (w 0x19da63bc50f0ced 0x191433b4c798c8e 0x19e263ec50f18f7 0x18143394c7f8c2a) (w 0x2544454c818c82 0x69c0a7814d0126 0x274a049c1bb0346 0x2565648af10c7a)) (q (w 0x15aa641cb950a99 0x1fac4ca4c8598d6 0x32263ec8930990f 0x322e28f86cf0e4d) (w 0x311a646c7eb1325 0x5740c74c8f8b2a 0x324e64689949923 0x2a9a64ac7eb15d5))) (q (q (w 0x1f5264bc6b90d6a 0x1fac55e4c998de2 0x29843f58a629937 0x327e02a86aa993b) (w 0x14cc650c0f70ab5 0x133c33c4ca38efa 0x203e4078006994b 0x5e40bf807f02a1)) (q (w 0x1e6c355407f8376 0x12220a8c67f0d76 0x1fac5734ca780ce 0x32ae22c88f09953) (w 0x2bba656c7ef14ed 0x1fac53c4caf8fde 0x32ce37886889963 0x4d600580090269))))) (q (q (q (q (w 0x1d72187c30f0909 0x22c44574cb5871e 0x32b66568aee915f 0x127265bc4590909) (w 0x2be265cc51f0d8a 0x14a462d4cbb8b06 0x283265ec75f0b0a 0x183c2ac4cbf8fd6)) (q (w 0x1bcc21f86809983 0x33163f58a489987 0x331e1e483bd0501 0x1f52664c7eb148d) (w 0x37c62d4ccb8ee6 0x19fc3524c5b8ed2 0x6740cf8178999b 0x31962948c64833b))) (q (q (w 0x1592667c0350ab5 0x22c44234cd188b2 0x2dfe3c28b7e908f 0x157a65cc46f1971) (w 0x33563078cd38de2 0x335e4e9811314c1 0x1f4c66cc7530d11 0x1efe37687be99b7)) (q (w 0x11ea38ac6e90e29 0x10bc23c447b885e 0x11de217847688f3 0x114229fc4310a7d) (w 0x16742bd4451885a 0x8fe100823e8af7 0x86a120c2010481 0x1ba45db421b83fe)))) (q (q (q (w 0x304e3cb8c12976f 0x328a066c3950199 0x7e411743958b36 0xc160fd8304845f) (w 0x118a21dc4250875 0x1b843854463884e 0x1c1e37087068e17 0x19f2384c6e10e11)) (q (w 0x7dc106467d8dc6 0x83e0fb820e841b 0x2f725b6c76316d9 0x1dcc4644bdd8ef2) (w 0x30a62c08c289193 0x3282617c779185d 0x1e3c5794ca18efa 0x2bd63c78af495e7))) (q (q (w 0x336a613c113184d 0x1e3419f4ca38ee6 0x2ee62168bb8867f 0x315a5f8c58117e1) (w 0x1b846344c578f12 0x1a2e0fb868a98d3 0x1a406c80d000d 0x202c0034805900a)) (q (w 0xb6409802c800f 0x312405c82d0189 0x20c40624813905e 0x20b6433826c818b) (w 0x9b2417c86904d9 0x21cc148426d90da 0x219e43a82909063 0xaf2148c8770521)))))) (q (q (q (q (q (w 0x21ec15e486990f2 0xc164408304857b 0x12aa1c4c8970711 0x2344255486d919e) (w 0x21d646a84aa90e7 0x12aa43bc8d70955 0x23d42ea44ab91b2 0x21e6487867c8bab)) (q (w 0x19f243dc9130cf9 0x244433e4881921a 0x19f6485867c912f 0x1cfa467c92b0e7d) (w 0x25043db473f925a 0x23564a287b691a3 0x210a3dbc9430f6d 0x25441c4484392a2))) (q (q (w 0xb64a4802c8713 0x20c2405c9491015 0x25242ea48319292 0x233e4a488ce8bab) (w 0x21a2433c92710cd 0x24244224869924e 0x204e4848812908b 0x20aa420c8b11081)) (q (w 0x22c4062482b9162 0xa464588290818b 0x22ea15ec8b10579 0x24f441648b1927a) (w 0x21b649e886c905b 0x214233ec93d0cf9 0x24fc4024851927e 0x20be49f882e900b)))) (q (q (q (w 0x2202439c93f10e5 0x24bc4294881927e 0x216e497885a90a7 0x21e245dc92f117d) (w 0x248c45a4879925e 0x22fe49188c0916b 0x9b2003c923000d 0x248c43a426d9246)) (q (w 0x22de48188b690eb 0x2032460c9031185 0x240c43b480d9206 0x228e45288a290ef) (w 0x20f242bc8a510ad 0x229442e483d914a 0x227e452889e90bb 0x6a259c4b30035))) (q (q (w 0x10b400d44318862 0x22964f3801a885b 0x6a461ca930035 0x10bc00d44238846) (w 0x10ce219801a885f 0x6a257c4af0035 0x286c00d44b7896e 0x236653f801a91af)) (q (w 0x6a47aca830035 0x2a6c00d490394ce 0x242e54f801a9213 0x6a486ca870035) (w 0x2a3c00d490f949e 0x244e4c0801a9223 0x6a491ca8b0035 0x269c00d4927946a))))) (q (q (q (q (w 0x6600c84b88037 0x12e2495c9eb0971 0x5425c400f801e 0x12e6502892a802b) (w 0x2292066c2030199 0x280c46148a583ea 0x108e4f484229187 0x21ea219c2050865)) (q (w 0x7f444b487b83fa 0x19f60fe867c912f 0x21e2440c1fd1101 0x276446b487983fa) (w 0x23664f788d891af 0x240a47ac9f311e9 0x2834484490393ca 0x242e508890a9213))) (q (q (w 0x243a486c9f71219 0x27fc488490f93c2 0x244e4ba89129223 0x249a491c9fb1245) (w 0x266c00d492793ba 0x24ae2c08c188037 0xf7c58488350825 0x24b60358cb8906b)) (q (w 0x24be1d483ab136d 0x24f617f82fd1115 0x24fe18d831f0416 0x147c4a0c6cf1865) (w 0x5400c8a969287 0x127a4a2cae3001e 0x2526367851f088e 0x25461ef81130671)))) (q (q (q (w 0x8d44c0c79d0d55 0x266e44a8338846b 0x1ca43dd82e907a5 0x1dcc378856d0fa6) (w 0xfc458449a78da2 0x147c36e849c93cf 0x16142c58aa093d7 0xf9c1ef8a62940b)) (q (w 0x1fe43f98af09437 0x1e142c28af8946b 0x299e287866e949f 0x2c2241ac3a91069) (w 0xf7c53fc2fb167e 0x14b42958be89507 0x2d045d9831e950f 0xa5c5c04a8b971a))) (q (q (w 0x222a14bc56d0fae 0xa02114c2230452 0x15e2171c2eb05c6 0x7dc12842eb8eaa) (w 0xc0c19c4a8f83f2 0x2a6e43189369527 0x1a7254fc7bb0fad 0x3f42114b3f844e)) (q (w 0x18645ab40fd81da 0x193432589449703 0x5400c89029767 0x89419d4be9801e) (w 0x3c00a890a9833 0x4b45af4c3395d6 0x32e642381a296bf 0x15d266dc0d30ab1)))))))) (q (q (q (q (q (q (q (w 0x1df45894cdd8c9a 0x10a421285449627 0xb7c416887c99bf 0x236e43688da90fb) (w 0x338618083eb066d 0x80437482c917d9 0x339639d869c99c7 0x339e15582a90669)) (q (w 0x33a60fc81f704a5 0xcaa675c04d0d39 0x12c6754ced878a 0x33be39887a299d7) (w 0x6921fbc38507ed 0x1d5c3eb4cf182ae 0x33d6020842c99e7 0x2d4267bc02704a5))) (q (q (w 0x24e267cc5330b2e 0x28346334cfb919a 0x7fc67a4c67878a 0x2fa653a8be899eb) (w 0x33f63fe87f714f1 0x24da67fc2f512d9 0x10ba680c7a31232 0xb644374d038032)) (q (w 0x8e435342d585aa 0x544864d058e1e 0x341e5628019001e 0x2512684c52b0a89) (w 0x2512685c61f0c16 0x77c2104d0d8f72 0xb241404d0f85ea 0x1d4c3dd86ab0d4a)))) (q (q (q (w 0x34462b687d70df2 0x2512689c70d1289 0x1f5268ac50d0a2e 0x1c3c3564d178f76) (w 0x346e00a8cf49a33 0x30ca68ec8951239 0x1562619caeb0032 0xa0268fc5330b32)) (q (w 0x15e2690c2ed05ca 0x11b46814d2388ea 0x1e4459f4d0388ca 0x349e220849e9a4b) (w 0x1aac35282c9047d 0x127401a84949a53 0x34b6076855a9a57 0x34be2ba81070669))) (q (q (w 0x4c623681310ae9 0x2a02698c53b0861 0x8ac19b4d3399be 0xcea69ac79107ba) (w 0x120c53e4d37845a 0x1a9a69cc427084a 0x5a2350c6a50d42 0xbc0484d3b8196)) (q (w 0x19da05cc0b90176 0x34fe3248d3d8a16 0x6cc0d882cb0159 0x11ea6a0c4b50c86) (w 0x1dbc2ad4d4389ee 0x351e3f78a2c9a8b 0x2bfa6a4c53f0eb9 0x35363dc8d4b8ee6))))) (q (q (q (q (w 0x28aa6a7c5e90ce5 0x48c49a4d518fd6 0x14c64f4d538b42 0x327e379872880a7) (w 0x234a6aac1270aed 0x1ac2184d5788aa 0x15dc27b84789ab3 0x1e5c29d85791ab7)) (q (w 0x357e0898a4e9abb 0x358650e86b31449 0x358e3a0874d0d0d 0x1a0a6b2cc6b15e5) (w 0x1a9a6b3c6f5042e 0x1a0a605c6a51816 0x19fc4044d698cfe 0x14cc2bc4d6b8d7a))) (q (q (w 0x35be22185569adb 0x302a6b8c5050e49 0x302e3ca86bd0cfe 0x5e26b9c5330aa9) (w 0x16a461a4d758296 0x1f6448a8c58986b 0x35de463848698b3 0x1ca26bcc60f0ad9)) (q (w 0x142c3374d7b8a3e 0x19da6bfc6451afb 0x173c2a44d818a3e 0x7ec19b45cf8b92) (w 0x1eac54c4d8383f2 0x2bf44984d85953a 0x1db433f875c9b0f 0x15cc6c5c4791b13)))) (q (q (q (w 0x18cc54e4d8d8f2e 0xce444988450346 0x1e4408381c507be 0x48c4bf4d8f949a) (w 0x15dc0a58d8f138e 0x1e5c2b9846b151a 0xbec2f085a30bc6 0x19cc5444d8f949a)) (q (w 0x176c6c7cd8f1b23 0x4cc0d48d8b0bc2 0xc4406685e5096a 0x178c2f085770ae6) (w 0x363c6c641a98f2e 0x12d42bb81a90272 0x176c2f085e30bca 0x6a618880cd0f2e))) (q (q (w 0x6a26c5c5a712fd 0x178c6c585770196 0x15620d4c7970bc2 0x1dbc6c5c555007e) (w 0x363e1b5897e9b1b 0x6a60d48d9394ca 0x25fa6cac6d30f4d 0x36665198d9786ca)) (q (w 0x1fbc54e41a98352 0x36760f786729b37 0x29926cfc1e50ce5 0x1d9466f4da18fea) (w 0x1eac54e4da38be6 0x369e06484229b4b 0x36a63b585bb1b29 0xbec0af8951138d)))))) (q (q (q (q (q (w 0xd945328a3307a6 0x22541c6879306d6 0x1f5c3e982a111e6 0x36ae2f285db0ed6) (w 0x36ac6d6cbf31539 0x109c6d48a7d0b0e 0x1fec5324da98852 0x25fc6d48a9906d6)) (q (w 0x36a652681a9150a 0x1dbc2ac8d8d1b4d 0x36ae2ed85e30b66 0x26944b282dd1069) (w 0x7740f281ed138e 0x29945198a190372 0xdac1b2836d0ce6 0x176c2f08da91512))) (q (q (w 0x29340d4897f150a 0x16e46d48a889b5f 0x19ca6d4cdaf12fe 0x25fc6d7c5b903ba) (w 0x176c2f087f51512 0x25fc2dc86729b63 0x68c0dc81c51512 0x18f42b788f3108e)) (q (w 0x109c6d889c70226 0x176c2f0814b0852 0x25fa0e2c3e10f26 0x17f466f4dab9b56) (w 0x16e46ce4db18eca 0x28cc49589a49b67 0x2a643eb8b790796 0x2fcc4768b411b46)))) (q (q (q (w 0x25fc6d98a890b02 0x7145328dab1502 0x2a146d48741153a 0x293421484270352) (w 0x6a62ed85e10bca 0x301c0e2cb95063d 0x24ae3b1858f01be 0x369a5bcc7f11539)) (q (w 0xd9c50c4da781ea 0x36ae3bc85589b53 0x15fc3394db59b4e 0x1f7c54e4db783de) (w 0x1f644948c110fbf 0x36e62158429084e 0x120c6ddc6b91b51 0x19d42828db9118e))) (q (q (w 0x16dc5428a8114fa 0x1d8c33985a10b5a 0x1e1c212842705f6 0x2de45448db703de) (w 0x17842ed81a9152a 0x16b45954db7949a 0x36e61ae8a329657 0x1fac54e4db79b6e)) (q (w 0x28626dfca991b7b 0x16743374dc186b6 0x1dcc3eb4dc38a3e 0x36de6db897e9b8b) (w 0x29f26e3cb791511 0x179457f4dc98886 0x164453e4dcb8bb6 0x373e6e58a989b9b))))) (q (q (q (q (w 0x29f26e8c5250ce9 0x1dcc6e74dd38a3e 0x109c5874dcf9532 0x1fe46e74b0f8852) (w 0x6a454a8db714ca 0x36de23386a48353 0x23ca6e7c0a90369 0x14cc6da4cb99972)) (q (w 0x37563f98a9c9b6b 0x58c007808b1605 0x58a045ca910846 0x3a6ebc1e503ba) (w 0x191c2bd86710a2a 0x19c26ecc5a10246 0x22a6edc6450a16 0x108c6ec816301de))) (q (q (w 0x22e2d08ddb1522 0x10a42138cb90add 0x121435c8a189973 0x1094213806100de) (w 0x37766ea8a6480df 0x161458788eb19bd 0x108a475c7610f0e 0x143c6efc019001e)) (q (w 0x378e54884cd1bc3 0xea418f8b9516c1 0x109421482fb01be 0x111c24b4de58ec2) (w 0x3c28584651bcf 0x52409181630c2a 0x16445428a7d00e2 0x37a66eb8a910b0a)))) (q (q (q (w 0x1d8454c860f1501 0x13d40da4deb8ebe 0x4dc0a18ded8cee 0x2a64309800f0c92) (w 0x28cc17d831f0766 0x23a407983911036 0x108c0b18167134a 0x34c064818716c2)) (q (w 0x17a421284291522 0x3262079c1ef0ec2 0x37c654c8def8ee6 0x23a440d831f0766) (w 0x10a417d80df16c2 0x36e43b085e9084a 0x26940b3838d072e 0x37d66dd87a29be7))) (q (q (w 0x337c53e8b411266 0x37a43b0857f0b6e 0x36944944de98bd2 0xbec6f48cdf11be) (w 0x185c54c835d1466 0x10ac21484231be6 0x3cc3b085e90f0e 0x2a1447589c681e7)) (q (w 0x1ae453e857b1a7e 0x23ae3b087870f46 0x1644542857b14f9 0x23ac6d44cdf8b0a) (w 0x1592475ccdf03de 0x23ac2d08a850fbe 0x2a44213801919be 0x2a042f487870852))))))) (q (q (q (q (q (q (w 0x37c18f47df8196 0x2a644d283b311d7 0x24cc3ef86130c2a 0x2d0440d87d91252) (w 0x10ac21488e911be 0xbec54087610f0e 0x6430a89a48fbf 0x15145b08cdf01be)) (q (w 0x10942148a910fbe 0x32c54087610bd2 0x371c54080f31b72 0x78c0ed816281e7) (w 0x1bc67d87a28fbf 0x5240388a7d0d72 0x1212037c4230fbe 0x2d8621284270d72))) (q (q (w 0x2a34681879b0af1 0x2fd454c82270c32 0x271c54e83f10f56 0x14cc50c8a9113d2) (w 0x233c49d88950016 0x1e1c21587631266 0x36962148a3305f6 0x186400c8d0319b9)) (q (w 0x369454e87ab1532 0x27a40308b6114fa 0x233c0058a191522 0x1e1c21587631266) (w 0x23342148a3305f6 0x19c5b04da59272 0x1de42ad844314fa 0x36940a481eb12ca)))) (q (q (q (w 0x14cc50c8939119a 0x11ac33f8d289b4b 0x1ad453e8a8d0f36 0x37a650c86b10d72) (w 0x1d8c3c38da50f45 0x36fa6d2c0cb1466 0x37de5448df38c1e 0x108c53e8da50b26)) (q (w 0x1de42ad844f0886 0x3cc299835d1b4e 0xd9c52681a91bd2 0xa7410d4da59bba) (w 0x2f7434080711bf3 0x19fc3bc84431286 0x286435886b5151a 0x37de2c48df69bf7))) (q (q (w 0x1842ad8b611b91 0x76c0378149019e 0x15ac4e381070ef2 0x24e43ec88cd161e) (w 0x1e1c21484271262 0xd7451987631b4e 0x1fdc3788a989bfb 0x19fc3bc8a890d02)) (q (w 0x29f45468dfb0886 0x1e8c35886b90d6a 0x36945428df71bfa 0xd7451987630f0e) (w 0x286452681a901e6 0x36b26d2cddd06ce 0x1ae43d189310fb2 0x16c45448a8514fa))))) (q (q (q (q (w 0x36942bf85ad0b36 0x28cc3b183671432 0x10a421380f306ba 0x377452687870352) (w 0x2a246d68a8481e7 0x109c2d6859b1b4b 0x15fc49887d90852 0x159431486749b5b)) (q (w 0x1e842138a850b7a 0x15fc49887d90f0e 0xf2c2b64df78852 0x26946ffc6f11bf7) (w 0x2a246d185f51532 0x25940f58df70b42 0x120c242850500ce 0x1094213847d0d72))) (q (q (w 0x34cc5408939119a 0x15fc4998b411b5a 0x16dc2d28da49b47 0x10a42138da314fa) (w 0x36a42bf89310fb2 0x36966fe8da89b47 0x369454285331b55 0x1dd46c24da59b4e)) (q (w 0x162c54285330ab2 0x233c6e48da71b4a 0x155c1ae8a3305f6 0x1e1c21584291b4e) (w 0x34ca6c2cda31266 0x2a244d2858f0bea 0x369654081ef03c6 0x48c4e383f11539)))) (q (q (q (w 0x2a142c2856a9b53 0x109c08383391b52 0x26926d4c7870852 0x1bc4e380df02b6) (w 0x10a42c28b0f0a96 0x2d426d6c787084a 0x109c59f4b518f36 0x1c46e64b3f8856)) (q (w 0x1d7429d843100de 0x2a743d58a990ee6 0x2cfc546867f0f36 0x5246d68a851bd2) (w 0xbec46787a91b52 0xd9c51980cd1432 0x10ac21489e906ba 0x1f6449d88950f0e))) (q (q (w 0x2a046d18931122a 0x6a40798d851b4a 0x37744998b41149a 0x29f46ec816280df) (w 0x16440778a89150a 0x152c211858f0b0a 0x369403780d30192 0x24cc5a08d851502)) (q (w 0x293421284291522 0x1be0798ddd0352 0x22c6ed8c4b0031 0x163c2c88a8914fa) (w 0x3cc0d48a910afe 0x36161b38de88117 0x29343c3808b0f46 0x36d2045c06f1bba)))))) (q (q (q (q (q (w 0x2a026d2c59b01e6 0x3772045cda50116 0x2e1454c4d859b0a 0x15fc2c787f71502) (w 0x3240678d850f46 0x22c0f787df1512 0x377452687870352 0x62045c06f01e6)) (q (w 0x7bc33c84230a16 0x369c2ab843d088a 0x16245408a7d1512 0x1e8c2bf85850b16) (w 0x1ae46e9443d9522 0x7bc33c83671432 0x2e1628c8de08fbf 0x1f7c2db8dbb14f9))) (q (q (w 0x22c542843d1b8e 0x29343c381a900de 0x36e2037c0f31bba 0x1be6ee806f0ec6) (w 0x25fa045c6491b9d 0xf243ea406f80de 0x10f63fc8a6481e7 0x33023efc99b11e5)) (q (w 0x1dd457f499b8eea 0x1fd454e4d858c1e 0x29926d3ca891b4b 0x1b343d34da59b4a) (w 0x24a43c68a9c9b53 0x36b621584290f52 0x3bc0ca802f0291 0x1924267800e805f)))) (q (q (q (w 0x36d62dc8daf0cf2 0x52426580331945 0x19e432481ad001e 0x25fc2dc8daf1b6a) (w 0x59c0eb8617030a 0x6b6548838d02d2 0x5a40eb8db512fd 0x185c2b687d70f76)) (q (w 0x36d60d6876b1522 0x19da6ddc5b912fd 0x37266dd86491bc6 0x3c6e481dd12fd) (w 0x58c1cb87d70c26 0x2a240d68db502ce 0x1dac0d48a911b4a 0x363c211806f152a))) (q (q (w 0x19da0d6c06f152a 0x1dac64c43978a22 0x15dc27b85789b4b 0x109c3c9856a9b6b) (w 0x16642bb4dc98852 0x7645e34dcd8f2e 0x24a4441831e83b3 0xea43b480df178f)) (q (w 0x374e215842905f6 0x33045404dd99b32 0x37663b58dbb1bb2 0x25fc29285b90cf1) (w 0x32e40dc81c112ca 0x185c4e381130c7a 0x52c6ec89a502b6 0xf84064878d019e))))) (q (q (q (q (w 0x2e463098b909bb3 0x167c2bb86450032 0x33c5488dd9150a 0x1fd45444dd98196) (w 0x376654e8dd91bb7 0x347a49ac59f1269 0x37646c94de18c32 0x2c226ecc74b0f52)) (q (w 0x37646d24de3912a 0x16cc6608dda9b4b 0x376606780c90ed6 0x239c6edc5e90a99) (w 0xc7c3d488890fa6 0x2a043b480df1ba6 0x1dac21284291bb2 0x28cc17d87930736))) (q (q (w 0x320c18f4dd386ca 0x1094214876901be 0xa846e98a9c9907 0x56c4d2836507a6) (w 0x36426e9ca65071a 0x15bc2bf86290c62 0x25444498bfd161e 0x6040c48a3305f6)) (q (w 0x271c0b28113079e 0x10a421387931ba6 0x35726c8ca65071a 0x5243d3848f0d7a) (w 0x15e4064876b0302 0x32c06787970b4e 0x59449a8da68193 0x32406580cf0f2e)))) (q (q (q (w 0xdac5328d91150a 0x3782064cda5071a 0x3244bf40cb8ed6 0x2a540d48a4d035a) (w 0x13442ad40c980de 0x366c53241818ab2 0x1e4435b8b3e8353 0x123e3f78a64835b)) (q (w 0x286249ac517093d 0x2a445c24d5d86da 0x36466cd8a98970b 0xdac53240c98192) (w 0x1be0378a950192 0x1e54064c6c30f4d 0x28cc1af848e9b4b 0xbec3b3873e9ba7))) (q (q (w 0x1eac3c6842b0852 0x155a6e9cbfd1ba6 0x1bc4bf4dd98c1a 0x15cc02d857680df) (w 0x11ce23985749bc3 0x58c00a8de9825a 0x37de00886170c26 0x1e5c29985991bc1)) (q (w 0x380642288929bfb 0x1e9a701cd9b1b25 0x25fa702c76b0f2e 0x380c54c876b1876) (w 0x1e9a61dc6cd0f2e 0x1a1a701c7970b3e 0xf7c5324e0788a2 0x1e4c0dc81e91972))))))))) (q (q (q (q (q (q (q (q (w 0x7040d14cb98226 0x1db40644e0987be 0x1b246064e0b8f2a 0x75c3394e0d8f2a) (w 0x38466dd8a889c1f 0x19542df836b1b41 0x16cc4bf4e139c22 0x16ec4bf4e139c26)) (q (w 0x30ec7058a9d1c26 0x385619386829c27 0x1d2c3a68e178faa 0x1b3470cc6f10f4e) (w 0x59a70dce110ed6 0x33545b9838d030a 0x3844008860f1602 0x146400a41859512))) (q (q (w 0x19cc33c85e109e2 0x25fc6d789c699ab 0x109c6088b110c52 0x35744bf4daf8b06) (w 0x23bc48c8d5d835a 0x36be5408a891b5e 0x41c4bf8dd70369 0xe4406f864918e6)) (q (w 0x59c4d28015014e 0x176c30b861302c6 0x2a043b48daf0bd2 0x2a4470d8a33030a) (w 0x6165448a8d0022 0x34cc46f89151ab9 0x35762a085830eca 0x446eb811f0369)))) (q (q (q (w 0x29c1c8897f1b5f 0x540b181670c92 0x3574540860d0c22 0x4454885e90bb6) (w 0x7bc0d44d5d9512 0x178465c81629c37 0x32e64e3814b0c52 0x357466a8e1b12fd)) (q (w 0x2a2454881851532 0x6165428a8d1c22 0x2a4466a8cb91665 0x29f47088a890022) (w 0x2a72599ca85030a 0x19dc314856f1ba6 0x60c54c80150a16 0x176c0b186170c2a))) (q (q (w 0x10a454884271666 0x384454487930022 0x271c089818514fa 0x2ee424f4183950a) (w 0x25fc03581dd093a 0x60c0378a910a3e 0x2a24708818514fa 0x29340378c3b1c26)) (q (w 0x2cce2f08bb48307 0x61453e86d90305 0x29340378c3b1c26 0x2a746c78da08307) (w 0x17a469941838306 0xbec3b3831e830b 0x2f163bc8bc4976b 0x14cc2cb87751701))))) (q (q (q (q (w 0x1eec2f281669703 0x1dd40788c3c8bcb 0xc7a61dc5330b36 0x143424f4c3d8766) (w 0x60c5bc8a949973 0x335635c87a296f3 0x59a0c2cb410309 0x17943eb838d1b96)) (q (w 0x126a699c7750c1e 0x446994d5d88de 0x34ce5bc8a8900de 0x541c880a71b5d) (w 0x352c2ed861302ce 0x18a43ec8b0f138e 0x109c2a58b3511be 0x1e1c21284291522))) (q (q (w 0x16144bf80110bca 0x37c6dc45e58ec2 0x37744d2897f0bca 0x1bc6998a891502) (w 0x2de45268183152a 0x60c6ea8a948bcb 0x2cd46ff8a64966b 0x2de454485e50c2e)) (q (w 0x2cd630b8dfe8bcb 0x58a699c7550fad 0x37820b1c5e10c8e 0xce26c7c74b0eaa) (w 0x15b26d0c1a31c02 0x185c1c68ca5994a 0x58c6eb8169002a 0x2a442f086470c8a)))) (q (q (q (w 0x19ca0b1c5a10022 0x445488dd71bee 0x1fcc53241698b42 0x5a42ed8a9d1b3a) (w 0x2a144bf85a102c6 0x60c54a806f0bca 0x233a037cb791512 0x191c5af416385f6)) (q (w 0x179617d831e82d3 0x1ae43d18cfb16c1 0x4946e48a8496bf 0xd740824b79820e) (w 0x1bc6df4daf8292 0x125a037c183152a 0x36e628a8183887e 0x2dca6e4c51f0ce9))) (q (q (w 0x6146d14dcb878a 0x2a043b0857f1266 0x15fc3c38df4830b 0x2a043b085b714fa) (w 0x25fc6ee85ad030a 0x7bc21e4185949a 0x35ec161871e887b 0x2a645b986f117da)) (q (w 0x2a444f4851f087a 0x2d7e0338b5e887b 0x1d8421e8a7d0b22 0x29340f689650f0e) (w 0x19c3ee443d9432 0x29f42c58b0f0d72 0x155c2998443150a 0x10f454080f71656)))))) (q (q (q (q (q (w 0x271c4b283611432 0x109421381dd03da 0x25fc0c28a4d0f0e 0x1f7600a8b84887b) (w 0x2a6437887d30f72 0x19e428c850f1b7a 0x14cc5954b859522 0x16442c58a81150a)) (q (w 0x35be07b8d6e9b47 0x1dec0c2843d1709 0x1ac236849c887b 0x7b433c4b858846) (w 0x19c282897f12ca 0x2d8653e8b611a72 0x23345b08da312fd 0x29f450c81ad1236))) (q (q (w 0x1aec36786d1151a 0x614526843d0d62 0xc2c29d80d0887b 0x5248dc11d01ce) (w 0x2cfa5b0c57b174a 0x271a59fc7871a02 0x2e96587897f03ba 0x25fa680c5370ab1)) (q (w 0x368e6ea8a6503de 0x1eec6dec7eb1531 0x374c64c8dbc9ba7 0x348417283b90ef6) (w 0xee654e89e91522 0x13f464cc0151bbd 0x2a44394872709ae 0x2cfc50c4dbd8bae)))) (q (q (q (w 0x1ac435d86d1151a 0x19841dc8dbc967f 0x293421e8deb167e 0x37043c38b5e8773) (w 0x147c2928a7d12ca 0x368c0c283b90cee 0xee6526843d1bd6 0x1f7259fc6f11a2d)) (q (w 0x13343eec50f1522 0xee61dc8ddc96bf 0x11ca64cca911931 0x108c3228473824a) (w 0xe5448d8c99089e 0x2a0454286010c1a 0xe562c8858b12fe 0x25fc29b80710861))) (q (q (w 0x125402a80fd178a 0x147c4f489430886 0x1c44a440fd8d9e 0x2a1448d8b851293) (w 0x3f4540858512fe 0xe5453e851f0d9e 0x614037843d0772 0x11b46dc8b6081fb)) (q (w 0x5221cac06b024a 0x16143d143b981a6 0x2f125b0c761087b 0x19243384b858a6e) (w 0xe6c3e28df09a2f 0x206c494831f0f52 0x34c2a588e911be 0x1e1c21584250852))))) (q (q (q (q (w 0x2a04519876305f6 0x79430b818e9b47 0x36e606f897f134a 0x152c46f8dad1bdd) (w 0x1bc21284291b72 0x2a04519876305f6 0x368e52680fd1b46 0x10a46dcc1c50a95)) (q (w 0xf2c6ee4dbd884a 0xe6c6de80df134a 0x1d8c52682fb1b46 0x36fc54080fd1466) (w 0x19043228c989b47 0x368c5808dbe9b7b 0x19bc27e87269b83 0x15b426987dd1932))) (q (q (w 0xc7c3d1839b0d62 0x36b469088831262 0x15540698aff0f76 0x1e1c54889e91982) (w 0x36b63ba876305f6 0x271c168821d18a1 0x19bc32484ff082e 0x326417287110cf2)) (q (w 0x2a1437b8cc70fba 0x1d5429987d30fae 0x2a6453287751b5a 0x27a421387eb0fe6) (w 0x2a7417d84291522 0x3f451981851b82 0x368c6f98da3149a 0x105e6f0842e85a3)))) (q (q (q (w 0x29924f4c4430929 0x7940f789a51bca 0x368e1d98c829523 0x185454c8dad934a) (w 0x379a6e0c5e90c26 0x49408e842300e2 0x181464c8cdf08ca 0x29f454c8da3134a)) (q (w 0x25fc2c28a850b22 0x37cc5408dc10bd2 0x31ec64c4cdf85f6 0x2a446e08cdf0c06) (w 0x2a042c28a8512fe 0x2a462f482fb1be6 0x32642c8850b14f9 0x133430786031502))) (q (q (w 0x142c3028c9898f7 0x16446d18a7d134a 0x31ec54c84cd0bd2 0x2a043008b5e98f7) (w 0x2a4617d8a9118f6 0x4743a08d8b0845 0x14cc2ba8573024a 0x29f42c5897f150a)) (q (w 0x19bc278850b09de 0x279a5afca331522 0x2a145edc11317b6 0x192432289c7153a) (w 0x10a42138b5f0c52 0x2f6a5afca330f0e 0x31ee3c38429084e 0x7743218c4b1931))))))) (q (q (q (q (q (q (w 0x3f45af8a331522 0x162c53e8a4d030a 0x2a72625c2d112fe 0x28cc62589c718f6) (w 0x312e3148a4d01fa 0x1fac54c877517a5 0x14cc3208a9d1932 0x28cc5488c4b150a)) (q (w 0x61407e82d116be 0x1d543e94bd3949a 0x132c26785551897 0x14d45d64c7b8eea) (w 0x19bc6df8c7b1932 0x2a440378b5f17a6 0x61407e8a3305a2 0xfc419c4b5f949a))) (q (q (w 0x271c083888f175b 0x1ea46a98577119e 0x14e42f38a9d0e96 0x1e1c037842b0852) (w 0x28cc548876305f6 0x2a14526818501fa 0x2d7c540897f0b0a 0x35f464c4bd385a2)) (q (w 0x3f45198a9117a6 0x164453e8a4d030a 0x36f41688b5f1502 0x2d7c5408585150a) (w 0x7bc5324bd385a2 0x2a4454e87f30cf2 0x29340c280fd1466 0x29f45e9851512fe)))) (q (q (q (w 0xb445af8a810b22 0x6160f7867681fb 0xd9451982fb1b45 0x2a04168ca99134a) (w 0x17a430686130c2a 0x104a5afc66f1523 0x32c16e8a81165a 0x194c1b6813f1432)) (q (w 0xf7c1d48d9b1532 0x29944e38965134a 0x7bc0ee81ed03ca 0x28cc17d86790372) (w 0x12b45af8a9106ca 0x6b454640cb8962 0x259636c86c314fa 0x2a5452680cb12fd))) (q (q (w 0xf8419c40cb81fa 0x17a43028dac9523 0x2a745ed89c6965b 0x10a4213864316bf) (w 0x19245af4bd38c52 0x10a42138bd31932 0x36646de8a850c52 0x183c6c84b5f8f22)) (q (w 0xea46418a8097b7 0x79453289a517b6 0x3f454a897f06d6 0x293451982fb0bd2) (w 0x2d7c33786771b2e 0x2a540658e0b151a 0x3782065ca4d01fa 0x25943554b5f8a72))))) (q (q (q (q (w 0x2a340d8805700b2 0x2de458781ad138e 0x1bc3ec8915174a 0x1e4c53e80fd152a) (w 0x1ac43d34057949a 0x15c4638d3892cb 0x36cc0d440578a0a 0x160c54086010353)) (q (w 0x2a545af8a8500ae 0x15e53e80cb01fa 0x362c2ac80e90845 0xb42587c6010a6a) (w 0x2a52168c5e90c0a 0x2a0416880fd0352 0x25fc4b28057161e 0x1f0407e8a95149a))) (q (q (w 0x1f7407e8a951b2a 0xb444bf40578196 0x1d642f386011502 0x1f0403780570ea6) (w 0x3f454a80cb0fba 0x2d046d84057949a 0x29f40d68583122e 0x181454089a50a3e)) (q (w 0x179c5428a8d0c02 0x1d2c3a787970f2a 0x3f454a806f149a 0xbec59641a98196) (w 0x1dbc2f38a331502 0x15c3a187470ee2 0x1bc52687dd0352 0x15e06580fd152a)))) (q (q (q (w 0x1f4a0d4c6030fb9 0x6a43ee87b90e3a 0x2a643b580cb0f4e 0x6b607e8a9500ae) (w 0x6a403785e70fb9 0x2a640d6874b0e9e 0x362202bc0cb00ae 0x89c17c8a8d0f2a)) (q (w 0x23cc44a83350672 0x271c08983f10ade 0x17742ef8643153a 0x13c45428c990f26) (w 0x109c02b86291b7a 0x3f454a8a4d0852 0x2f4c51940578196 0x30320d4c79306c6))) (q (q (w 0x286407e8a950daa 0x123c54c41ad80ae 0x1f742f3860306d2 0x15c50c80cb00de) (w 0x6b454e874f0e96 0x3262037c0fd152a 0x2a1403784f10352 0x15c50c81ad0f2e)) (q (w 0x32c07e8a95149a 0x2a546dd80cb0a32 0xeac18e405781fa 0x32e1eb81b280df) (w 0x369a07ec53b16a1 0x347a0d4cd9300ae 0x30320d6c76f01e2 0x22405e42d18d9a)))))) (q (q (q (q (q (w 0x123e1e78b728113 0x1c822efc39b1bdd 0x27a238ec72909e6 0x1f76232850d0d9e) (w 0x2f2a4b2c7110e41 0x15c6e349a581ea 0x35ba02bc1a9152a 0x41c19d41a98b62)) (q (w 0x3dc2cd8b7c938f 0x28662218d7293d3 0x1a02519c5390aed 0x37e43404a4d8eb2) (w 0x29f63a387590d0e 0x2d12540c0e91709 0x1e7c1a24a858ee6 0x183c3ba8554951b))) (q (q (w 0x2cb63cf8c46961f 0xd6454a83511bb9 0xa6c10d4b5f80ae 0x2b242c18abc96f3) (w 0x2c1419d4b7d955e 0x3c00c88f4970b 0x34c25d2cab9002a 0x1e6c2ba857708ea)) (q (w 0x39407788f49797 0xf6405f888a81cb 0x3be19b8d350676 0x1c82445c45f1851) (w 0x15b45fc870f05c2 0x13e402a847a97a7 0x11da5edc495093e 0x30a635386a90f36)))) (q (q (q (w 0x2fea623c79b19f1 0x16ac59c4bfb8f3a 0x320e020821a9673 0x1d4c34188090532) (w 0x32663788b730fa6 0x8d21e7c3cf1345 0x38440742358cfe 0x644894cdf81b2)) (q (w 0x33e64c7800f002a 0x521c8c39102cd 0xce2698c50b0a2a 0xe2c1404d39960a) (w 0x24f649e831e9adf 0x2e0a50cc7791431 0xe440d84b83823e 0x8d636082349ae7))) (q (q (w 0x1d143a983cb0fa9 0x2d5e3068b569afb 0x214c08a8c190419 0x3626437886b101a) (w 0x1f6419d804f0ad5 0x45449d8931112a 0x138627084629b23 0x1ba6c9c7f5141d)) (q (w 0x32ea037c1f703f6 0x2c24089889317fa 0x1d9c0374cbb8f26 0x365e3f58a0680df) (w 0x283a6ccc7f913c5 0x1fcc5074d9b8fe2 0x369e3f989e29b47 0x281a637c23918dd))))) (q (q (q (q (w 0x278c1a68dad9b46 0x7b405d4db1868e 0x183c4f44db38a4a 0x2f5450749e98eee) (w 0x36f60fd81f91b77 0x36fe44889190d35 0x36ea6e0cd870675 0x7ec0fc885f15fa)) (q (w 0x5400c88a49b8f 0x13642eb88a5801e 0x2f433b867909fe 0x25840f685251b66) (w 0x2a3c03082d305ba 0x13665008dc719d2 0x85c3878b3f0501 0x1bc4341871f064e))) (q (q (w 0x27b44fe851f0cfe 0x136435886b90d6a 0xd7450389d713c6 0x28040fa836506c2) (w 0x13663bb8db113be 0x2d8449d88951b75 0xd744eb89e30d72 0x27b40fd81f906c2)) (q (w 0x36c44ef87870b6e 0x16b44f885a113ea 0x136626c85b9140e 0x25ca4b0c6f11af1) (w 0x1d2c6f744d989b2 0x36c610b88c899d3 0x27e26d9c36512e5 0x36cc50384d90fe2)))) (q (q (q (w 0x14cc2cb8bc489b3 0x136626c8a0e9b77 0x233a6e3c4d308a1 0x7f40fd87650a52) (w 0x8ce1198d189ba7 0x282c68cc7eb141d 0x13666d98a0709b2 0x30a268ccd19140d)) (q (w 0x26626d9c6a909de 0x34c07883230766 0x276c3b381f703f6 0x16c45e2432389b2) (w 0x2e3419189ed1bab 0x13e423b432393e2 0x10826eec6a71baf 0x2a3c6efc3d705a6))) (q (q (w 0x24ec44a88651b06 0x275c2c586b90f46 0x1d9c1b58367140e 0x278c0f184d913b6) (w 0x37941a889de9bcb 0x278c1cd83b31332 0x7dc191806f063a 0x1d9c4678527171a)) (q (w 0x7ec0fe84d913b6 0x18440f4867880df 0x25ca191c51f0b52 0x1f1418e406f80de) (w 0x7ec5c6806f1bcb 0x13644ed876703ee 0x379e5fb8a0e80df 0x13644ed8deb93c6)))))))) (q (q (q (q (q (q (q (w 0x7e4037888f13be 0x1bc1b58d1880df 0x3664503406f92e6 0x25cc037835906a2) (w 0x7e41b58dea80df 0x346668c84d913b6 0x223c5c68de51ba5 0x1d9c0fb81fb1a32)) (q (w 0x1be03784d913b6 0x277c3fc835113c5 0xd644ef4d1980de 0x1be68c8a0700de) (w 0x25ca68cc5b50f4d 0x352c505406f80de 0x36662a485e90f52 0x1f4c34085e91801))) (q (q (w 0x27f43b986f10cfe 0x276c3b486b10d6a 0xf5c6c14c0189b2 0x78c1a8842113be) (w 0x103c06f89e31332 0xc7419082d30736 0x24ec432881b151e 0x282c0fb8c0116c2)) (q (w 0x1ea457e858500de 0x1da40fe81fb1252 0x25cc29484d913b6 0x177e2ef831c951f) (w 0x7ec5b0893b1036 0x1da40378a0b03ee 0x2daa600c4d913b6 0x374e4f68d838b6e)))) (q (q (q (w 0x13644ed87691b31 0x27f43788bd29b33 0x185c6c189ed0d66 0x366406f899903ca) (w 0xd9c4f187fd13f2 0x2a3c4eb8c010d62 0x1bc5058a0103ea 0x7ec49487a90b0a)) (q (w 0x13644ed876903fa 0x26620fac9730a52 0x17a430b854901be 0x27b626c89db0ed2) (w 0x374a0fac1f5140d 0xd9c4eb49fd8d72 0x366c4fc89ed13fa 0x26646d189e303c6))) (q (q (w 0xc843d1897301be 0x7ec0fa88831262 0x14a40378a0b03ee 0x161426c89db0ed2) (w 0x7ec2ef41f5940e 0x13644ed876903ee 0x237c40d89290f52 0x7f40fd81f511d2)) (q (w 0x1da4294806f1416 0x2fda0fac4d913b6 0x1ea44678a0f111e 0x276c0fe81fb03f2) (w 0x185c3eb41fd89b2 0x37c1cd89990bbf 0x7dc0fd8321063a 0x266626c89db0ed2))))) (q (q (q (q (w 0x26644418afd1bcd 0x7e41b589e303fa 0x1dac26c89db0ed2 0x1bc50581f50a52) (w 0x364c4f141fd92e6 0x25cc0fe89f906d6 0xd644b941fd83ea 0x7d60fa81fd13be)) (q (w 0x278c0fec36b12e5 0xc6c4418afd17ee 0x277c507839b01a6 0x1d3c3cc87d70ab2) (w 0x16ac3078b390e96 0x13644ed81f703f2 0x282c0fa89f10eea 0x364c4fc499980de))) (q (q (w 0x7f60fe89e31332 0x7f24ccc81b1239 0x190c45241fd8d9a 0x19e43398c7b0c92) (w 0x275e50085ad0c1e 0x275c4f6cd9b13f1 0x26ec6de89e303b6 0x7ec0fc833b0226)) (q (w 0x1bc50581f513e2 0x5220fcc1fd140e 0x7e44b949bb80ee 0x183c6998cc083f3) (w 0xe6c4f687750b5a 0x2e345b6831d01a6 0x7dc0fd81f9111e 0x1bc50581f513e2)))) (q (q (q (w 0x276c0fe8a070ec6 0x2dca037c97309b2 0x13c433c41f58c3a 0x7e60f78d9d03ef) (w 0x281c1a88da313c5 0x1bc4ef897303fa 0x7ee3d888ce80df 0x31ba0fec39b16e5)) (q (w 0x2e542a444d98f3a 0x1bc3c58a0e93af 0x27d42d3897280df 0x27d43cb8da900de) (w 0x304a4edc76d00de 0x280445249df8d9a 0x111c038849a914b 0x3f608e80fc93db))) (q (q (w 0x1c8439484f30e29 0x278c4ed8dac93e3 0x276c6cd8a0693c7 0x1142500c9f913fb) (w 0x78c2104a8f8082 0x1bdc28c87289803 0x2d462d28b5098df 0x19da63dc6131949)) (q (w 0x2292652c1ed0a4a 0x19cc63e86130c06 0x1bc4fa8a010b42 0x33040f789e29983) (w 0x2e4a4f1c9731402 0x7bc6d34a018796 0x229430985190cf2 0x16843228641141e)))))) (q (q (q (q (q (w 0x278c4b989fd13f2 0x281c03789f51416 0x276c6cb406f93b6 0x1d72037ca0f00de) (w 0x3124066815f0f7e 0x22965af897e8f7f 0x21e244bc42b112d 0x10ac43d48798856)) (q (w 0x19f6215867c90f7 0x347a215c42b1101 0x14cc6e648818ede 0x5a62ce816892e7) (w 0x2a024bfc5971431 0x169407e49db8b62 0x250e2d4894281fb 0x2d82496c5b71259))) (q (q (w 0x1de461a49e38f0a 0x27e63b98b3e93eb 0x1f724a4c5b71291 0x1b1c11947dd8b2e) (w 0x27f63038b008467 0x20d24a8c79312a1 0x16941ca4835837a 0x281e2ce8d7e872b)) (q (w 0x3162505c7691515 0x1db464c4a0f8f1e 0x2a063c98d909433 0x2f4a545c7931709) (w 0x1d343564b018d8e 0x1b3450c46a98d52 0x17ac2f884aa8d5b 0x123e30b848e9433)))) (q (q (q (w 0x358259fc0191a35 0x2f9c4c14b5f992e 0x2e1643d892896c3 0xc6a400c06f1001) (w 0xe6c2a48bd3972a 0x2f9e3e987d50bd2 0x25f261ac6171345 0x134c2b64c5986ca)) (q (w 0x2bf43ec8a8a9933 0x33062688a8e9517 0x147c2e14d1b8d06 0xcda68fc6730cea) (w 0x1a6a1bdc37b06fa 0xabc155837d97d6 0x1e143c78ada97d7 0x1a6622c86989a67))) (q (q (w 0x358637c83cd0ad9 0x35fe28f85a90cdd 0x3646092811d1215 0x364e43988ff0c7d) (w 0x15aa6cbca9d15d2 0x59a6ccc78f08b2 0x366e0da81b703a6 0x368e25585ed0a89)) (q (w 0x369e08683030675 0x1bc401883301c5 0x20ce142820e81c7 0x32265278c8913c5) (w 0x18ce31986311595 0x18cc4e5862f13a9 0x1e043c38a628c67 0x36b63f88af09397))))) (q (q (q (q (w 0x36f63c2878714a9 0x36f452f8793158d 0x16242c98aa29b7b 0x7de0fb86729b9b) (w 0x374e086811501c5 0x379628c86150ce9 0x35ba6f3c595161d 0x6340c782cb053e)) (q (w 0x15d214fc1b316d2 0x3182165c05100aa 0xcd26b7c79b08d6 0x118a6f5c3f10226) (w 0x18e45bb4df1918a 0x3a6f9c06f0c6a 0x24a6fac51b0a22 0x1bc03f409380de))) (q (q (w 0x31a60378c6880ff 0x8a249fc06f127d 0x1bc401422980de 0x1e03780069007) (w 0x2a1a402c06f1009 0x1bc4074a8780de 0x201e0378806901f 0x21ba406c06f1019)) (q (w 0x1bc2a7486f80de 0x21ae037886a8a9f 0x20ba416c06f1059 0x1bc136482f80de) (w 0x2dde0378b7684db 0x21f216ac06f05a9 0x1bc077487d80de 0x24f6037893c81df)))) (q (q (q (w 0x362266fc06f19bd 0x166c563406f80de 0x16cc4c34d899322 0x19426c4cd890b32) (w 0x1b4c7024df78bae 0x26604c81a49c03 0x384614e82930e45 0x21bc41c82bb19e1)) (q (w 0x207a678c80d100e 0x1e5456f481f9006 0x3c00a89229c27 0x1c7a70dcad10032) (w 0x12aa70ec6f70a2e 0x182c67c4e1f901e 0x1cec34d4e218c3e 0x24c444a89150676))) (q (q (w 0x4ac2bb4e239276 0x1ca2712c53b0f3e 0x38a628f8e278de2 0x1fac3f889931312) (w 0x64c0d581949c57 0x6ae2688c988327 0x1f542b687b90c45 0x38be3c387a29c5b)) (q (w 0x2eea718c58b0ac9 0x1e0c56f47578eae 0x168433c4bbb8f02 0xa840ca4e3383de) (w 0x8046114e358546 0x33c2f181669847 0x2cb60938b2c9c6f 0x38e65e584790ae9))))))) (q (q (q (q (q (q (w 0x1e0431c84551c61 0x116c66f887a9c63 0x201408b4e3b88b2 0x9bc13c83d2822f) (w 0x8dc23a86aa84f3 0x2fc07142378f36 0x18b431588d29c7b 0x1da41d488ea9c7f)) (q (w 0x2a8c2c88ab29c83 0x16445554a05940a 0x390e21b8e1e9557 0x32f42a280dd01ae) (w 0x1154294875f0b16 0x16c42ab4cbd88b6 0x206c5a08c1a9c8b 0x1aba60dc93b1266))) (q (q (w 0x1bb46654e47847e 0x2a3c3414ccb8dce 0x22ec2314e498d02 0x21e446948bb91a6) (w 0x1bb43bb87d49c97 0x2a6c12a4e4d8dce 0x1dac3ea4a9b8f46 0x39461138bf49c9f)) (q (w 0x393a729c4510d09 0x320a727c6e70dda 0x1b34404868306be 0x1bac37382750eda) (w 0x2b9c64a8ae28dd7 0x1bae375841b1996 0x1baa64ac22704a9 0x319c72646eb85e2)))) (q (q (q (w 0x19e2633c27b15ce 0x203c6f84ccb83e2 0x39363f88aea9be3 0x2c6637386ed1631) (w 0x39563418c830d01 0x19ca72bc10d0ad1 0x1dd43e94e598c4e 0x11da72dc6e70dda)) (q (w 0x379a72ec59f0b6a 0x14cc6c54de78a66 0x2b8a72fc60f0eea 0x1fcc5754e618fe6) (w 0x2b42731c6eb14ea 0x185c1e94e658fea 0x2b9c1b18b191c9e 0x9d43fa87ef15a2))) (q (q (w 0x2b8c5758a7504fe 0x3992573c6eb1cc6 0x1b9c374871f0a4a 0x1bac13a82f714ea) (w 0x1a0a13acae704f6 0x10241a24ae78ef2 0x2c6610582568813 0x1a26b2c4591ac9)) (q (w 0x454642481f903e 0x9d45754c8588c2 0x44c40b42758d9a 0x339667283369c9f) (w 0xee2731c895122a 0x14a45278549020e 0x29d413a8e608773 0x29d213acaeb0dd6))))) (q (q (q (q (w 0x8a412846eb8fe6 0x1f6448a8d64949f 0x398602e847894eb 0x9d437386e90e41) (w 0x399e103831a9ccb 0x11e2734c6cd1cc9 0xf410d4e6b80b2 0x39be67d84869cdb)) (q (w 0x1422738c2290d39 0x148433848db91b6 0x21ac11288069ce7 0x396e3078e5a9ceb) (w 0xc7c2f4839b0ad9 0xe0c0aa4e778a92 0x2b8c63386ea82ab 0x39a457187eb1cd2))) (q (q (w 0x39e6047819498cf 0x1bae73486eb15c5 0x37ea73dc351131d 0x2d0473b4e7d8c2e) (w 0x161449d89331036 0x1d8c373843d0a52 0x10f617d8e6915c6 0x38bc392851f1555)) (q (w 0x1ba418f8b8d1266 0x2b8c3b182750dce 0x319c52182fb1cd2 0x1d043a38d528dd3) (w 0xe6c21087d50816 0x37c21e8ac50dd2 0x39ec52e8e7d1366 0x9ec3768e5b1572)))) (q (q (q (w 0x1e0413a86e704fe 0x319c5218e6915c6 0x30c213ac98f03de 0x9d465440f981f2) (w 0x39a45718ad10dd6 0x9ee03b89ea84eb 0x399213ac27515d5 0x1a6a13ac2750d62)) (q (w 0x19c243427f8e6a 0x39a47268ae2887b 0x454403427584ea 0x1ba61168c848dcf) (w 0x9165fa82450639 0x1a0a375c0590361 0x38440346ed8ee6 0x11c0278254931f))) (q (q (w 0x13471e49b388c6 0x14a43c28c890aca 0x278c49887d90b0a 0x20042a24a43914a) (w 0x10ec2e48d0894bb 0x24a2555c8b90956 0x9ae372826b060a 0xc1645c843b1b45)) (q (w 0x17fa55cc5cb1251 0x1702562c87511f6 0x170624d84990a3e 0x26cc568c4a70bfd) (w 0x9aa571c8c511fa 0xd1c53c426b8dc6 0xf141e74aeb94c2 0x95c154822e879f)))))) (q (q (q (q (q (w 0x18545f44c3184a6 0x13c1294c678c0a 0x32a63678e26809f 0x2dca684c48f15ad) (w 0x98c1174da38bd2 0x30c4419820f04aa 0x342668489b89c4f 0x29ea726c7f915e1)) (q (w 0x1edc4944e5b8ffa 0x216442a8e269ccb 0x37c2734c805101a 0x39ee2558e77886e) (w 0x89c64a883304a5 0x39fe4068df110aa 0x1702740cd0915e1 0x20cc12a45c18d9e))) (q (q (w 0x1fcc5164e8384a6 0x8c24088009d0b 0xad615a82549d0f 0x2272744c6f11945) (w 0x17fa136c3b704da 0x1fcc524489d8952 0x1484007808e9d17 0x1bf43dc85c30a16)) (q (w 0x19d40ca86730546 0x39f41e587730fae 0xa8e13a81e90c2e 0xd12290ccc5148d) (w 0x10843a58297058a 0x331613a87730fae 0x434746c34b1495 0x3a460ee8d829d1f)))) (q (q (q (w 0x3a4e362851f0929 0x273a74ac34b14c5 0x147c0ee84950d8a 0x389a4e7c5b71b06) (w 0x21b4469884f10b6 0x3a663f989949d2f 0x2174407810d1c4d 0x323274dc4ab10ae)) (q (w 0x26544bc85e91b96 0x2d042a48e9912fa 0x16143b089e31266 0x3a3c4004e998a52) (w 0x24a41988e829d1f 0x203443d88551d3b 0xd2c525810d101e 0x3a6c51885290b96))) (q (q (w 0x3a3c22a848108b2 0x3a3e02684c11462 0x21ec427885d1c4d 0x1fcc7474e278cfa) (w 0x219464488a50ec2 0x24c43ec85651276 0x14a43c2858513c6 0x357c74889c49d1f)) (q (w 0x29bc534834b1496 0x10e43f98e9b9462 0x24c43ec85e91d1e 0x3a545244e8f93c6) (w 0x134400810d1d3f 0x3a5a750c4c1114a 0x30c71389290b96 0x172c74e4e279cd2))))) (q (q (q (q (w 0x12ac734c87b10aa 0x389c086880f101a 0x3a8422a848108b2 0x13426088a50a52) (w 0x24a446088969d2f 0x3a7625385cb08c6 0x2b7c5588b5b1d25 0x292474a822715ae)) (q (w 0x10e4011802b04a6 0x219464487611d2e 0x159422984351276 0x16144f189310fb2) (w 0x3a3e74785290f0a 0x94a74bce8d1461 0x116411388010056 0x115470f4ea19d0e))) (q (q (w 0x16dc0ec4ea38872 0x1524747854a9d4b 0x278c3b089331682 0x3a3e74c85290b0a) (w 0x28f451b8b9f1b05 0x10342f48ea786ba 0x24c43ec856508b2 0x14a43c2858513c6)) (q (w 0x3a9e2068ea69d53 0x3a9c21c84551c4d 0x24c429487850ec2 0x17a44f1893b10ca) (w 0x2baa713c04d0982 0x28ba575c40d16f6 0x1ea45758ea786a2 0x30c459867d1252)))) (q (q (q (w 0x8c2408e870876 0x17a43b08ea91c4e 0x1f642b2804d0982 0x1e142c289e31262) (w 0x360a061cc890a52 0x2dec5578ad5163a 0x22ec27387e90f52 0x94c19983311d3a)) (q (w 0x253c3c288010056 0x3a84743840d0bd2 0x22ee260804d021a 0x3a8c407880d1cd1) (w 0x3a8474385290872 0x2bae260804d021a 0x22ec51e89cf146d 0x357c0868ea115d6))) (q (q (w 0x24ec43287610186 0x114c26084350bd2 0x24c43ec8565009a 0x14a43c2858513c6) (w 0xd7452440c39912 0x30e45280c31177 0x3a3c06187eb1175 0x2d042a4854b1d32)) (q (w 0x16144f187611266 0x1fcc57440c38a52 0x2bae1ae8a72939f 0x30c4c68a41139e) (w 0x117c1118b768187 0x389e1c08928963b 0x265272dc7f11cb5 0x396c3f88e699176)))))))))) (q (q (w 0x3a344be40c38186 0x3a6611e86aa9d1f 0x3742f785fb1c3d 0x3a7424789a29d3b) (w 0x7746c18a6908aa 0xd2c5258d5f138a 0x29cc537897d14f2 0x17a445287f30fd6)) (w 0x1f642b2804d017e 0x1e142c289e31262 0x754cc890a52 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(22,126033025614159698469126149),(23,544758906216522944908151144581),(39,89464347894028006462652423),(41,9076843046387410083975),(43,1491011),(55,28317910111547137614676465219986985602716404957188),(63,3166850113202627131669033295454382120826470417),(68,62871706577752443885592712),(69,68009715161149554038136982),(73,389300641935207681905832873525591345864708),(74,1135024764445753439),(76,389327891109150983242244042177918917541894),(92,515044718053547161499015979150),(97,299612925046751752641841537044),(98,130869245464505973024653331),(100,1121531563521925336),(101,8191075032088930598975),(102,100067639189659),(113,19949194611137382822494212),(114,7822126636516986896468),(119,28317910111549796070685366212282779530186689921028),(121,9335178535360133603501),(124,990910679572783237),(126,1040449724912705683),(139,19949268407121976427069444),(152,8191327264457543311495),(154,963870386419851397),(168,127008023036070),(170,10404369016175280226331),(177,1032478869355459468289500438581),(180,1013428127148531847),(192,9002984002601856114836),(193,7969930301278451712136),(194,8302034751047790502041),(201,67405731857672160349945996),(206,703177749932507118923143110676),(212,990909029500231833),(213,139101979844796),(214,9187469458837173674137),(226,12581201908815595192340),(236,65289410566464070132859025),(250,139102516641949),(251,1013430876934627488),(252,8302025743848468652185),(253,1032480380512733986576573022258),(254,16980344893),(262,1315075283132653572),(263,1315079681447600132),(269,810742502202318980),(276,2150190453584585897409895756611588),(279,10847144912193109417990),(281,1108012515215138985),(282,127006882062505),(283,8560329705974398263431),(287,819750800968704134),(288,1035923583082487942),(290,422001312653412968016266689079482897539113),(309,8377625554007159994497039079997458),(310,307041168638452088749129302044),(313,105565935476894),(314,235),(316,864795044384989340),(317,8302007721203017785497),(319,108203399286036679835312166),(328,130870204740245898366582796),(331,626471412987466033258678304930),(335,318541185977412686956187226029941211709588),(337,42041865961419791052419105605586976916),(346,89464606297067675128766472),(350,130870278536229392593764366),(354,869298093920936096),(357,999917878961578119),(360,16712122584),(362,14905446628855839596585),(369,8633945523490613641361),(373,9261373529272213880982),(386,37272083048782234036689458444906552169246887526404),(391,19275915527383199544317861489042161672),(397,1387141674136010772),(401,1013427027637182621),(402,136905774579798),(410,1396149973036613654),(414,1121513960731312182),(415,128150822743997068924469279),(445,11437512783995016241190),(446,7261870196599025378302320429162534),(452,124826092160020613624643610),(456,981889732597473426),(458,8634089654623218638983),(459,8302034751047723122833),(476,31243388918662352765689780744907946384138489749589),(481,1121531562716471449),(483,8633945525139679756445),(487,1139514621720789020),(507,96114251792847536963043358),(509,8633945526239057166495),(515,549703412597448901392638066830),(516,4989948187695199432464221724721302),(523,4990022473165680938140083596443780),(529,80273342496835),(533,26374619235),(534,887298196832829572),(535,896305396087570564),(536,950348591616016516),(537,124804368744580),(541,1459208065542299652),(542,812120101089506725772310945809),(552,954875284611965060),(561,12027736546106405347334),(569,8191327264457945718919),(571,963883583378350214),(572,1035941177416278150),(573,1035945575865442438),(583,139103321890973),(597,15053020595190753755202),(599,923326993851793540),(601,932334193106534532),(603,986377388634980484),(604,119860593524899),(620,1071984270166646959),(624,12027736547755672788998),(656,138550545686580),(671,981902380739747986),(675,12544200349672429617172),(679,1842030525603495980),(683,990910679573102740),(687,9335115471769868869780),(691,12617996333166656798742),(694,139104060407996),(698,999917878962077846),(701,1013428127551529110),(736,614082944839222818653569482888),(743,102762974739760578751537172),(745,1270082716897075218),(746,126035018123768025208995866),(751,9335178535359395365021),(754,11363716799950899027988),(793,117658348167263),(830,26106183779),(834,129757942939812),(837,3456788386828252150479121184780894575161032708),(844,886400735498763035597200875593),(848,75264709141079201391853694),(852,1071984270166769830),(854,1139547609687818408),(883,119989097627488584571437060),(884,7261949424761318277199185171636231),(885,67102725513416617487417479),(886,1139540463667921060),(899,1648386740300070990),(900,1648378493358686254),(901,1648386740299874350),(906,131407076245678),(910,129757943029936),(918,9076901584935490994326),(927,129359564235807841105625138),(939,139104060407987),(987,14905536733288342437946),(991,41875671944170399535920279178701938843),(1004,3383639),(1006,118211795869897),(1007,12654997893409333985302),(1024,22972247214609227875139588),(1025,1751936540138848260),(1026,1769950938648330244),(1027,1787965337157812228),(1028,1121526065158439108),(1029,126033542186047456325828627),(1030,1823994134176776196),(1031,1842008532686258180),(1032,7748447747163028619411),(1033,129660319644891343849947155),(1034,15384998937023700566036),(1035,255044061096568090691153240086),(1036,3514653),(1037,3547445),(1038,15237542059880044871702),(1039,21763099804354644795244548),(1045,3547409),(1046,1751958533056086060),(1047,1769972931565568044),(1048,126034501461787381667758092),(1049,1315079681783144452),(1050,26296534901074886576562205),(1054,3350811),(1055,139104663568468),(1056,3547421),(1057,3383583),(1058,3514655),(1059,3547423),(1064,3219749),(1065,3252517),(1067,3350821),(1069,3252519),(1070,3350823),(1073,3481897),(1074,3547433),(1075,128452353101016640017170444),(1076,128452426897000134244352014),(1077,1783483730447679532),(1078,14352044320389790793794),(1079,1819512527466643500),(1080,3088693),(1081,14499618272979467206722),(1082,14794766178158820032578),(1083,14942340130748496445506),(1084,26643054691),(1085,27381252195),(1086,32038895664264827462058000),(1088,1121517267924459668),(1090,36572293687334791498874900),(1091,3121461),(1093,103367843513969610435764303),(1094,73753219726077949579468996),(1098,3547447),(1099,27112816739),(1102,105181121580940961096761372),(1103,3350845),(1105,3350847),(1106,67),(1109,160950945671151468505186172948),(1111,3547457),(1112,3187015),(1114,3285317),(1115,3318085),(1117,106113140768820),(1119,3285319),(1120,3318087),(1121,80273342496875),(1124,1139538264241578148),(1125,3481929),(1126,3514697),(1127,126035018231867610875183154),(1128,14757962780698666025018),(1129,14610298737421724516418),(1130,15053110685878018850874),(1131,756685010740740136),(1132,900800198816596040),(1133,262472305868950137102397882384),(1136,217903744076384856869003640854),(1137,103065538357668497993728060),(1139,3514709),(1141,93091568137790504300855325),(1144,17282053251296826546188019068156821526),(1146,954843394345042004),(1153,864771401797632064),(1155,3514721),(1156,1134987379439861884),(1157,80273342496894),(1158,963850593599782998),(1159,819735405523927094),(1160,1035908187637710950),(1161,83572682702980),(1162,3383655),(1164,3481959),(1165,968373436022988947),(1169,1008886589873487968),(1171,810728206269186100),(1172,124826092412252981700476978),(1173,299610809094503501972048855069),(1174,1040455222470844551),(1175,1134992872366907445),(1178,8560262140434176311432),(1182,419247152002633912475140212974032112369668),(1183,419247152002633912475140212974033521770502),(1184,972894631460675720),(1185,123709353959560),(1186,1117012568181407864),(1187,3416445),(1188,123708548259973),(1189,100063947530294),(1191,3383679),(1192,11437373174605322534943),(1200,139103322153148),(1202,1062977069301235887),(1209,1121518367436087446),(1215,120960709206217),(1216,8560329705973257527462),(1223,119989023840511190087385094),(1228,2941237),(1229,9335065929974743187604),(1234,9002984002601855688837),(1235,76472675594872015193186460),(1241,6612798422729536300421297610293289),(1245,65289410611503914898604180),(1251,11437661434118532382758),(1252,711649014467035166),(1253,12214804599),(1255,8121049153),(1259,93393799624234754296659988),(1261,117111478493331),(1263,16711868629),(1265,1693419987324821589),(1267,11437553330685045284895),(1268,9335065929424987136153),(1269,8302007721203017785480),(1270,8560262138234951377029),(1272,1062977070844739758),(1274,1013430876733325513),(1276,16980082875),(1278,16980336853),(1280,139101979811997),(1282,963886881912594521),(1283,1013430876867518665),(1285,126033763704625420093005844),(1287,1022571721747150195846537592854),(1292,123314344747336099095494722),(1293,100059920719903),(1305,9076798003793396162710),(1306,16912425025),(1313,2454429081982990357641964999057412),(1318,1099008067021463748),(1319,3300654586388159899674493626128887334977028100),(1326,3791284590056364263554365459605299640850759684),(1331,1013431976714764495),(1338,8376927351593283010995480424947750),(1342,8560239617486827618436),(1343,287228385538451353318900097044),(1344,113944505517494023846510599),(1345,287228385649131817761157406740),(1346,139103792021700),(1347,262468981064678267941168398340),(1349,124825059259460919339827222),(1350,7932955736241568268438),(1351,954875284611965093),(1352,93696437024588977114857494),(1353,11437512784544503349267),(1355,1116972980930379896),(1357,2454463750953809558977229491585032),(1359,1139544860908814523),(1365,4549814823795215706718070919808102895198945284),(1372,1022574140041488767624826994738),(1378,2515281263158786803703400460992540),(1384,105181121531399714988720156),(1393,37271592431024742972193084475093835429611324121116),(1395,1062977070576607396),(1397,99516070846528),(1401,103366958043230825345597513),(1402,103366958043227526810714191),(1403,1008923978503233625),(1404,103367511432038939215175702),(1405,6383316631413488566420),(1406,3383607),(1407,139105000128732),(1408,626468995135876361187879043229),(1409,544759509646406076895413289100),(1410,12617996333166656643094),(1411,11437512784544503603222),(1412,11437373172956055117855),(1413,102762974726247580644745236),(1414,689133764974657566),(1415,9335065929974743187652),(1416,103366367693365725098336287),(1417,7969952822025367494789),(1418,84120693112872),(1419,130304208502836),(1420,89464347812967061796225029),(1421,1139546511787262172),(1422,144296839210555928168030771995941166981159),(1423,84116934918184),(1424,977365239832674376),(1425,119305065365576),(1426,1121515614495309896),(1427,977365239832772680),(1428,119305065463880),(1429,8302025742199402438809),(1430,8191327264458348617881),(1431,869283249036984350),(1432,136904835055688),(1433,1013430327178428571),(1434,139103321989277),(1435,1139547611433074904),(1436,1121531562716569813),(1437,99516070953000),(1438,2941271),(1439,8634058124478226407589),(1440,3416405),(1441,128103306166344),(1442,1139544861714432196),(1443,9003074081740625051817),(1444,4295409704),(1445,74357498236005668642955430),(1446,11400380605617169367072),(1447,702645658804617244),(1448,8523364151435908554902),(1449,8053588008),(1450,12147228712),(1451,73752777004220180550230217),(1452,8006751703237483102272),(1453,977365240235425864),(1454,84120693014568),(1455,1035937876733272169),(1456,900803498021822473),(1457,7121168378863580069916),(1458,11437512780695877312527),(1459,7969952819276588228756),(1460,67101249760377172994998414),(1461,1013430876934578336),(1462,11363739315200122454036),(1463,136905640345652),(1464,9150274193224595308596),(1465,16980345020),(1466,689132665060360244),(1467,262470492037476332793191841836),(1468,810740302977540228),(1469,1139548159443738805),(1470,9298122900031526633561),(1471,16643973207),(1472,1139528917520589001),(1473,65287861030954679141466247),(1474,1022661787384861841762177138738),(1475,9335025395928627650708),(1476,6198831174628346757150),(1477,8560262140434176327816),(1478,3416373),(1479,92919001186358),(1480,139103322087612),(1481,139101979771037),(1482,2793781),(1483,2352977417163207235219136799080468),(1484,217903139613466042355362856980),(1485,10201342017),(1486,83570937569320),(1487,6641553030194527731764),(1488,725165861937872960),(1489,725165861937872926),(1490,981901280825409620),(1491,68010047053911997807755400),(1492,8302007728899599098006),(1493,139104194724048),(1494,93696437024583479221018646),(1495,9335065933273479381197),(1496,139104194724016),(1497,9150589481488032718968),(1498,11363757332347545362452),(1499,131407076188334),(1500,70730462455180858096132256),(1501,15436030071),(1502,1139534415615164444),(1503,1139538263033618601),(1504,626472924513729496558448640157),(1505,968358042658701342),(1506,972894631594893460),(1507,2474746160557239841457292339200020),(1508,1121530463204991192),(1509,69823657410009289765077124),(1510,1099005867595538637),(1511,136903425425460),(1512,16710549556),(1513,1535760461839237140),(1514,11437553318590417354790),(1515,1008928926440472731),(1516,554661822473859659052858130574),(1517,591805464962424588981524570308),(1518,1044959372659728548),(1519,74357940935341590908985522),(1520,11363716812595618291732),(1521,9187586568371679437001),(1522,9335151498367663227085),(1523,344407298648350289697609408256735699042324),(1524,981897982156210240),(1525,7261870196598804012843447135625254),(1526,9335106447525834768546),(1527,11363716799950899028004),(1528,314471832406338143370275766292),(1529,103367843486943064869191750),(1530,11437512784544503603238),(1531,11437553318590417379366),(1532,9335106447525364908189),(1533,75566866777478066511241399),(1534,3514711),(1535,2810167),(1536,7121298999746992775321),(1537,262470492037476336092465086468),(1538,626468390562096917905585488029),(1539,102762273731957281459183645),(1540,138548666687585),(1541,136905171460193),(1542,136905708339416),(1543,1099005867595505860),(1544,103366625961301253502320695),(1545,136904768676053),(1546,100067437764742),(1547,12654997889560707645462),(1548,93696104699460626541625351),(1549,933441851864542824582573490196),(1550,130857454403665),(1551,67102393593621030745907350),(1552,74357940935341591244529842),(1553,8634116660276118233255),(1554,1139544861714432164),(1555,11437373174605322436639),(1556,589329584920792348176835461254),(1557,116561118240852),(1558,11437512780696078565398),(1559,1044959372659425413),(1560,6004321182859828938078344638955526),(1561,119860593524862),(1562,9335065932722111774748),(1563,63475173286816934754680979),(1564,8523260544995784310824),(1565,1139528917520195737),(1566,93091900318791571029073940),(1567,9187586568371679338649),(1568,130870573684138420438614038),(1569,99136972084698533870510150),(1570,93696104744499372399837215),(1571,1040449725718405270),(1572,9076897086833086128283),(1573,1139544861982818515),(1574,1099005867595505828),(1575,9002984003701568995476),(1576,2576083923407838528698169916964895),(1577,130857454641328),(1578,69823731201487537983512728),(1579,7748766872050519959116362566647870),(1580,136902084042816),(1581,102763306749625409194074141),(1582,136904701427878),(1583,74357239914028594649227462),(1584,9076811514592278274246),(1585,972895730301067411),(1586,2393611563733162676467502080507924),(1587,8302030241949530955840),(1588,314470321470415540720478142508),(1589,108203214755541698256355366),(1590,8560302678878136598664),(1591,1139538264174731440),(1592,103367511454560235886788630),(1593,287233222348656069942127542292),(1594,9335065929974206242976),(1595,1013431976446255264),(1596,8302007728900270194847),(1597,9335065929974206136480),(1598,1013428677844263072),(1599,8302007725051778171037),(1600,8302021240249377882269),(1601,887308094182588581),(1602,59489889687644719326815724926044258311),(1603,10201571449),(1604,4464580491881843695638),(1605,130856984846512),(1606,138548666687609),(1607,9076811516241478590614),(1608,66497856896837421320347796),(1609,16912679033),(1610,89464348038150891925479432),(1611,1035937873579024425),(1612,1139531665762721980),(1613,1135023662853726292),(1614,138550679904310),(1615,127557309145264),(1616,7969952822025031950489),(1617,1139540462862368932),(1618,1013431976445812881),(1619,812120101089506725772176728081),(1620,139102181204144),(1621,17282053251296826546201529867038933014),(1622,136352327770232),(1623,136347831435329),(1624,1135012667737448512),(1625,1139544861311533220),(1626,74357940935336641697374386),(1627,812120101642945084477399400456),(1628,8560262141533687939208),(1629,232759024658503399257558917151),(1630,3791296845040390002765814717956572204096831517),(1631,138549404885113),(1632,995412079304810661),(1633,1099005867595505865),(1634,42041297974713053925464675987517341846),(1635,9335106449725394895010),(1636,1135006070667681844),(1637,8302025743848535761041),(1638,1108016365787996358),(1639,73752444949314401467441285),(1640,846786653983331405525146026057),(1641,1139531666501050516),(1642,113643491687329513744179241),(1643,9297978755151536250903),(1644,1130537662727880868),(1645,9003002018649834405909),(1646,7969961827575153287318),(1647,15089819494550180372486),(1648,11437553347727743967270),(1649,1139542110049312935),(1650,7261870196598804012851694345314342),(1651,1396146124343336982),(1652,16980566204),(1653,108203214755541699262603271),(1654,76473560971027511392895124),(1655,13872496542763149099091),(1656,1753257968495126248690778603419513006452332608870556942340),(1657,1139544860908814515),(1658,108312969494662),(1659,89464347758918367367462917),(1660,119860593524888),(1661,3088713),(1662,138551350992993),(1663,106114751381520),(1664,9003002018649833898131),(1665,579421832775745762476176982148),(1666,9076843046387410460847),(1667,981902380337037398),(1668,1139510219983552540),(1669,9335169515514481582200),(1670,9335183041156771053688),(1671,869299194304913553),(1672,42041825443645932683549921937397874850),(1673,9150661547879103561848),(1674,1117012568382709880),(1675,68010194893607205894095007),(1676,9187586568371679535305),(1677,604186074354930022499361554629),(1678,2941239),(1679,614086269754247217548077826200),(1680,1053948428160475298),(1681,74357461274957479163379847),(1682,108202698242201285109932073),(1683,70125667467949770584162437),(1684,609136625549358428175966994566),(1685,8560262142083443769477),(1686,73752444949314404689027219),(1687,767589927709886204974876516390),(1688,8634089656273023344775),(1689,136354877857879),(1690,11437445232199360462895),(1691,93696104915636158038458375),(1692,6937351642940008283642415571984406),(1693,981886983952621719),(1694,8302034751047723458720),(1695,8302007724501753921695),(1696,557139212270719285252192338054),(1697,1035950524204638342),(1698,9187451443338951557268),(1699,92367365873704),(1700,5071211541165059919798140304507026),(1701,16980590812),(1702,16980345051),(1703,1013431976445870173),(1704,1134999473597915176),(1705,9076811512392851906713),(1706,74357129233564152391721113),(1707,980480550969046753614878007362),(1708,63778253305456582278062212),(1709,4990042280206309504225034221305990),(1710,70126220906298579530875015),(1711,103367622112502831582208031),(1712,139102986346669),(1713,135805256892580),(1714,59489889687644719326856261173129060390),(1715,1099005867595309229),(1716,1099008067021627556),(1717,136905037242564),(1718,9076770979996407218326),(1719,8523409192380991725769),(1720,130857722839121),(1721,4503234731599910820776388678795406),(1722,85839452097665674579779604),(1723,124523196739434889154707464),(1724,1139540463198052540),(1725,1062977070509400240),(1726,1139540463332106397),(1727,1013431976714739913),(1728,1013431976446206112),(1729,1013430875927609497),(1730,139104999973077),(1731,3088695),(1732,119311306784854),(1733,9003002018649834406021),(1734,9187469459386929922181),(1735,1130525566757953671),(1736,968358042658701438),(1737,2555846082366163931527589801771038),(1738,1121531563521802441),(1739,38084705520614419095715870),(1740,103366958002694580072947734),(1741,4503234731298638596562915014361230),(1742,8302034753247350628505),(1743,8302034753247350333593),(1744,2393557084698662332589892580884502),(1745,16980082781),(1746,136905574113496),(1747,11437512798288398827539),(1748,136905708437720),(1749,990910679573217428),(1750,138546787590241),(1751,35893456234921920675547322936431018116),(1752,1139538264241643693),(1753,589329584920792349826102902918),(1754,9076770979996205965462),(1755,74357719601440902302261449),(1756,2352977417163207235222985291218964),(1757,118211795820692),(1758,136353804632183),(1759,93998336402091954316001318),(1760,13909376486572957155350),(1761,1013431976714756297),(1762,139104999932092),(1763,1067469673342738564),(1764,1013431976714641568),(1765,139102986444981),(1766,963880279541031001),(1767,67103020796438582157107350),(1768,1013431976714305681),(1769,215421516141055859897210675204),(1770,959382182840967316),(1771,1076477972109123718),(1772,8302007727800557535380),(1773,102766848650588350994481172),(1774,4990047236500344315685013342699654),(1775,869298092913451057),(1776,9076798002144061571207),(1777,15975272215088604815391),(1778,1013431975707672733),(1779,1139534415213011140),(1780,8191327264457945768071),(1781,11437553330685045162015),(1782,557140121031335525053537443990),(1783,16980590780),(1784,252563344724350999821138575364),(1785,2576128491667288936085707345477676),(1786,8634089656273022886021),(1787,1008928926910234782),(1788,1067452079008948356),(1789,1139540462862344349),(1790,1121518367436087431),(1791,139102986444957),(1792,1139547609419669705),(1793,1121530463204942039),(1794,1139547610493419735),(1795,604184865207686419244234604676),(1796,708130114626322905633826979857),(1797,16711999704),(1798,136904701575369),(1799,8302034753247350349981),(1800,1071984268623061157),(1801,136905774579814),(1802,9003074085040837599413),(1803,76473782561670217097560245),(1804,9335174031760237985973),(1805,1008926177124515936),(1806,1139541563179376841),(1807,262470492037476332790507159556),(1808,1139532215585317016),(1809,933442456991607486040481513494),(1810,999917878961954963),(1811,1022574140041488761575499587634),(1812,1139538264174698672),(1813,8560194570493558251641),(1814,626471413061271037147977580700),(1815,13872496542763149099063),(1816,103367843595028905834700873),(1817,8302025743298779947161),(1818,8744747577974843482260),(1819,116010960257179),(1820,4503229787095005882048728666259588),(1821,245138425051357206955090681877),(1822,19949194611138482535448580),(1823,119687567288493311217205314),(1824,11363577191111095369757),(1825,17614096571487847391846150224063021060),(1826,8117526769666905809044),(1827,4990062091780815668180820811907206),(1828,73753182904654543158083784),(1829,32040297801484556246286402),(1830,138546921807937),(1831,255044061096568090691153240095),(1832,93696104915640006664953897),(1833,71335183601388607151308932),(1834,73753182904654541010337960),(1835,846786653651262990050518294547),(1836,5111724360241326109880549926764700),(1837,12885893217),(1838,9187491977934352736390),(1839,9335065929974877429893),(1840,1035941177416278183),(1841,8783305932520772082984367411355686),(1842,562213598723068134750521506118262166339634),(1843,1387199398966370324),(1844,12953042996),(1845,1035941177416278159),(1846,810742502202318997),(1847,113945095817806883876028424),(1848,32702415023542671729326757736682564768141433520132),(1849,68010268698602296885641361),(1850,17613609726801645310645872814238875652),(1851,16949381144215908341804923156946796548),(1852,4462635249165255850931743397904516),(1853,4549496317173304172377184380061087216026304516),(1854,1139540463197888669),(1855,27038940035552090550680900675133361399526603145220),(1856,815220810108895260),(1857,732948758678933967724783665156),(1858,92367097438248),(1859,22972210321121080456060934),(1860,139102986469540),(1861,98964167204916),(1862,864790644525629494),(1863,105565263495222),(1864,1013430875927601305),(1865,8523409190730717511876),(1866,99516071002166),(1867,864775245390069812),(1868,74357498236005667501957255),(1869,3813726909336202390168302444656166534558253108),(1870,2150165700526935801809428260470790),(1871,84121095684148),(1872,3300651863962746538902743577775959869596254214),(1873,144294679154210597108698960016868626284550),(1874,68009493660596985775947921),(1875,869293694397104180),(1876,261366934154851006250378861242172209537045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2607348,get4 s2607348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2607348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95a67bc01f19ed 0x30a755c01f004e 0x3a544ca4ea99d52 0x115446d84889d2b) (w 0x2d6c0ec8ab091b7 0x27542fc85ed11b6 0x7665748af112da 0x1b8e37286e31251)) (q (w 0xb7468481d91329 0x2294521801f1d56 0x3224083854301a6 0x24e4466893b10ca) (w 0x14a43c285850aca 0x24c43ec8e951abe 0x360c55841d993c6 0x275474e81dd08aa))) (q (q (w 0x1b962f48ad715d2 0x236e0ee81ed12bd 0x24a474e845f10f5 0xf6419787b70dc6) (w 0x5d40b985290826 0x203440785fd0bde 0x5ce02680bf01ba 0x2fc6af86e51329)) (q (w 0x16143ec8565009a 0x32244f189310a52 0x3a540ec8785114a 0x5d60618ea914f6) (w 0x372c0ecc35d1919 0xcbe18881750bd2 0x3a32372c7f312f9 0x2d641dc47b78fe6)))) (q (q (q (w 0x2d042a280610902 0x1f642b287611266 0x14a43c285851262 0x24a43d88ea292bf) (w 0x3a6c198887b086e 0x21944198253044e 0x24cc5a085451276 0x203442a880f0ec2)) (q (w 0x1e142c28565009a 0x257c5398c890a52 0x1f646af89c503ba 0x3a364f18a6f1262) (w 0x129c3d887090fd1 0x22e4751843a9d37 0x151401480bf101e 0x229419789331682))) (q (q (w 0x14a43ec8565009a 0x30c64489e31262 0x1d843c285850622 0x128473b4ea994e6) (w 0x87c1998e9b1d52 0x257c7468255192a 0x249453789c503ba 0x1b943db8d5f101e)) (q (w 0x1e142b2804d129e 0x2d042a28029114a 0x24ec432832f1266 0xc440618c89017e) (w 0x1f643b085290b0a 0x3a0a73bc9e31262 0x12aa746c80d10aa 0x3a6c73d4ea9886e))))) (q (q (q (q (w 0x87c1998e7b844e 0x2fa426f8e8d1d5b 0x774309860312be 0x29cc53789c51cee) (w 0x21943db8d5f0fe6 0x2fc372880f124a 0x24cc5a085450052 0x159402688a5065e)) (q (w 0x24c44a785290fb2 0x30c64489e31276 0x1d843c285850622 0x32c63f98cb08f6f) (w 0xd744bd47b78f6e 0x372c3db4e77868e 0xb5e16b886a9d5f 0xcdc24080690602))) (q (q (w 0x201c3b085451d1a 0x1a645288051042 0xa0c034821f1cf5 0xb4c21083d707f6) (w 0x24943b08545129e 0x1a613a88a5101e 0xc2c19b81670195 0x81c19582f90612)) (q (w 0x1a475680cb84a2 0x180c67c84df0c92 0x25c40f08eaf0c26 0x41c4c689751312) (w 0x253c49d8865112a 0x203c4928e3d02d6 0x24cc5a085450052 0x15940268761065e)))) (q (q (q (w 0x229429487850b0a 0xf143bb8c89017e 0x34c3db8e771abe 0x24c43ec83110186) (w 0x1a63db835d13c6 0x3a6a184c7eb15a9 0x3a0c751821f0666 0x24ec432843708b2)) (q (w 0x21544078925129e 0x1f642b2804d101a 0x1e142c289e31262 0x2b92197cc890a52) (w 0x1a40ec48218fd6 0xe9c18d40698f6e 0x1fcc51841d98412 0xa1c18d47b780d2))) (q (q (w 0x81c6514e7b8412 0x120422c86f11862 0x10ea746c43514d2 0x21943f98e8d08fa) (w 0x152c26085e91276 0x24cc5a087610a92 0x201442c880f1172 0x24c43ec8565009a)) (q (w 0x14a43c2858513c6 0x1fcc5394e8d9912 0x3a364528e8c9d5b 0x3abe17f81fd063d) (w 0x17a449d881b1d1a 0x14a42c287610a92 0x3a364f189331682 0x3a8c13483eb1d35)))))) (q (q (q (q (q (w 0x24944008ea10d16 0x4345b6880f0412 0x206c432889505f6 0x1594026894f1276) (w 0x32243c289310fb2 0x1d842a4854b0982 0x24cc5a085290b0a 0x1fcc5374e9b93c6)) (q (w 0x229474d8e8c9d63 0x7f418d4e8d9d5a 0x3a34756c20b03fb 0x206c3b085490bd2) (w 0x16144998b411276 0x1aaa746c9e30a52 0x19fc35d8b73180a 0x29a422c8a710f3a))) (q (q (w 0x185c4f284531b06 0x1bc43924c0584ea 0x1f6460285649d67 0x278c49885290b0a) (w 0x268c5d08a4b0f0a 0x301674687f301be 0x3a8c71d87b11251 0x3a3606c8529086e)) (q (w 0xdc275ace3b1251 0x3ade03487a1065a 0x1edc75b8c051d61 0x3a9c4bc47b78dca) (w 0x89c2738708980b 0xc043d983370fd2 0x1252753c26907d6 0x3ac62db851f0d9e)))) (q (q (q (w 0x1f642b28481065d 0x1e142c289e31262 0x18473f432f8a52 0x10ec2db84a10772) (w 0x203c45c832f146e 0x22943b085430052 0x24cc5a0893b10ca 0x24c43ec8565009a)) (q (w 0x14a43c2858513c6 0x301464480bf1482 0x28f42068979173e 0xcbe03487b70186) (w 0x3a7422a8d83146d 0x159402688a51c7a 0x16144f189310fb2 0x29044bc85290f0a))) (q (q (w 0xee62f48c89017e 0xfec0ad8013124d 0xf2c2108e35031e 0x3aac4cf82d31cfa) (w 0x17a41dc801d01ba 0x357c4e0832f0a8a 0x28f45cf80d3180a 0x14a43b080c312f2)) (q (w 0x24ec43280690b0a 0x24c43ec89331682 0x9d43db840d13c6 0xf2c2f7896e803b) (w 0x22e421d8b731d46 0x159402688a5101e 0x32243c289310fb2 0x152c26085e9131a))))) (q (q (q (q (w 0x14a42c287610a92 0xcbe4f189331682 0xee6662877319e5 0x25c41cd83ff03c2) (w 0x41c17f810b063e 0x3ab419743ff92ea 0x24ec40d897b07fe 0x1d842a485e91912)) (q (w 0x24cc5a085290b0a 0x82c74d432f93c6 0xcbc4cfcb6d07ff 0x278c49d881b114a) (w 0x2cd44b7432f931a 0xad2197c32f01be 0x21ac1f987e9055e 0x172c104892905fa))) (q (q (w 0x11647518c3110f6 0x24ec43288011d0e 0x15242a584c1129e 0x201c4998b410ec2) (w 0x1344028859101e 0x278c49887d90aca 0x322429487850b0a 0x27061a88a5a856b)) (q (w 0x13445282b5022d 0x278c49887d90aca 0x322429487850b0a 0x24ec40d82b59d5e) (w 0x16143b085490bd2 0x27044998b410a52 0x24ec40d8ead13c6 0x16143b085490bd2)))) (q (q (q (w 0x278c4998b410a52 0x2db437183fe998b 0x1e143b08cc505f6 0x206c49888a50a52) (w 0x26a21ffc9e31276 0x3a34662cb351d62 0x114c3c28761086a 0xd444d04cf381be)) (q (w 0x17a474dcb730796 0xc5c6798eab8a8a 0x37c4998b410ec2 0x1f642b2804d1382) (w 0x1e142c289e31262 0x30c2679cc890a52 0x3314756c48108b2 0x114c49d8865086a))) (q (q (w 0x384402885901be 0x1f642b2804d01b2 0x1e142c289e31262 0x33cc7558c890a52) (w 0x37c4998b410ec2 0xffc294858513c6 0x2cc40f4cc5914a 0xa34755c25719e7)) (q (w 0x1fa2146c8a5050e 0xa341db83eb0f66 0x13846f884e709d2 0x138645288071136) (w 0x26c104828d0639 0x39441f783eb10d6 0x10ec25084bd1be2 0x20a466f88b91d1a))))))) (q (q (q (q (q (q (w 0x229406c80e1100e 0x139e29482fb0dc6 0x3abe17d82090d15 0x21ec49487a91b89) (w 0xedc1438251044e 0x3a9c757831d0736 0x1b8c27385450bd2 0x33146af82fb039a)) (q (w 0x201c492884d1136 0x37c07080d919be 0x22943b0832f07fe 0x20ac40d8865112a) (w 0x253c4998b411276 0x24c43ec8565009a 0x14a43c2858513c6 0x1edc20687c11912))) (q (q (w 0x1bfc344432f803a 0x206c10582b487ff 0x1d842a485e91276 0x24cc5a085290b0a) (w 0x206c0fe8acf13c6 0x1d842a485e91276 0x24cc5a085290b0a 0x206c452899f13c6)) (q (w 0x7f656789e31276 0x262415ac35114ad 0x138423e85bc998b 0x94403082270292) (w 0xc741db828704ae 0xbec75381cd1d5e 0x213444d8cc51abe 0x201c46289251742)))) (q (q (q (w 0x38406c8cdf135a 0x26240fe80d301be 0x103400e832f159e 0x15043d087c10f6e) (w 0x41c45285610ec2 0x20ac40d8865112a 0x1594026894f1276 0x16144f189310fb2)) (q (w 0x7664485290f0a 0x33220fec80f10f5 0x2982034c01d00d2 0x16f64c9832f86a2) (w 0x17bc1db47b78fd6 0x1ede3db8cb09993 0x278c49d881b133d 0x7475b87b6933f))) (q (q (w 0x242404e805e9b8b 0x63c0ca815b010e 0x19c2a2896b0bd2 0x87411384e10902) (w 0xa1c12b825100c2 0x7bc20681cd076e 0x264c4e989b71b8a 0xc741cd87eb15aa)) (q (w 0x213444d8ea71d5e 0x337c40388c5124a 0x267c06980df01c2 0x1edc6af82fb021a) (w 0x13400e80691042 0x1f644a7856508a6 0x219440d882b1682 0x24cc4988107112a))))) (q (q (q (q (w 0x1d844f18c891276 0x22942c285290f0a 0x2c7442d8c30803b 0x300a02fc25310d6) (w 0x942034caf515e6 0xf8419983b7050e 0x763f8801c810f 0x17b457884351d11)) (q (w 0x17a410388011d46 0x3ab4400409d8982 0x22944028859013a 0x152c260893b10ca) (w 0x1d844998b410a92 0x24c43ec8565009a 0x14a43c2858513c6 0x2dcc578409d9912))) (q (q (w 0xbfc18f839b0f92 0x226466444e18bd2 0xaa4207882d00be 0x95c17e87c91cf6) (w 0x8c190831b04a6 0x1304452809d0416 0x1f642b284e1009a 0x15242a587851262)) (q (w 0x14a42c289331682 0x278c49d88651036 0x27657487611912 0x21b445a84550875) (w 0x13042ff88f711f6 0x115422c8e4a89c3 0x22cc22f867c8f6f 0x24a43db843b1806)))) (q (q (q (w 0x19f626084e10f8e 0x11543db88771cc9 0x7404e80c28f93 0x20860e08412813b) (w 0x21ac12a83e3103e 0x2294406880705aa 0xf8c1ed838887c7 0x24a471d88970d2a)) (q (w 0x203429485cb0b9a 0x82407088a501b2 0x2bc21edc319062e 0x24a43d485cd9a96) (w 0x1e143b08e3b10b7 0xf8a436c7f90a52 0x7da1f1c8a50452 0x26e46198b5b03ca))) (q (q (w 0x352c3dc899515ae 0x23ee0f28d82916b 0x2b544c989b7155e 0x17fc25d886d116a) (w 0x1e143b0831707b6 0x2194457893101be 0x38408b89e31276 0x13466f88fd01b2)) (q (w 0xf6e3fc85e9114a 0x1d2c3dd840914c5 0xa9c578840d1a96 0xb54128821d045e) (w 0x10263fc82f905fa 0x24a41ce85cb11a9 0x116471d8409063a 0x24c429487850ec2)))))) (q (q (q (q (q (w 0x278c49d881b10ca 0x201442c880d19be 0x1fe42f480d901c2 0x1d2c1a28a628813) (w 0x104c1eb8af11a96 0x94440f821d0382 0xbf418a82d504ae 0x203443288af05f2)) (q (w 0x2b8a0e0c7f9114a 0x9441148df10942 0xc7420783a7073a 0x37c3b084090382) (w 0x206c43280d901c2 0x229466f89e31276 0xf6c3fc85e9032e 0x3640708117020e))) (q (q (w 0x22720e0c8a5009a 0x37c3fc81c1094a 0x22940268cdf11fa 0x24a43e187fe8383) (w 0xc5c4ad85291c76 0x24a422f889687b7 0x14a42fc87c3060a 0x10261a88a62860b)) (q (w 0x1ffa3e1c99514f6 0x17b44694305860a 0xb6c16b45ed8bf2 0x21b61a88a7285af) (w 0x1f0a44ec98d14b6 0x2fe44d741c18382 0x37bc34482050cfe 0x267e13a87730de2)))) (q (q (q (w 0x21ac1538af1086a 0x234c49487a90f6a 0x115422c8e3b086e 0x37c29487850ec2) (w 0x81c3fc89e31262 0x26a2571c3170412 0x1a1258ecaa50c2e 0x2c745adc6f10d9e)) (q (w 0x2aba45ac207116a 0x22d456a89931d62 0x37c57188010976 0x38406c880708a6) (w 0x151421a88a5009a 0x278c4998b410382 0x1fe42c287610a52 0xb5441883e2916b))) (q (q (w 0x229440682fd062a 0xe9c1ce8a4e87c7 0x37c41f1831d081e 0x200425084c3098a) (w 0x219445788b51d5a 0x216408b893b1036 0x364070804d100a 0x2d040e08545114a)) (q (w 0x1d8429489e31266 0x1f642b28ae90b0a 0x278c64487851262 0x1ffa1f1c5850a52) (w 0x10dc46989290f5a 0xc5c29484551c76 0x29441a88a689063 0x3ac415a48b59306))))) (q (q (q (q (w 0x15043d085c112be 0x1f642b284530ac2 0x151421a87851262 0x1d8429489331682) (w 0x6e445a80610b0a 0xae41578cf104aa 0x1cd443582290d36 0x21943ff87cb0f5e)) (q (w 0x24544a3893b108e 0x128c44e8807022e 0x20042508df10986 0x1d844998b410a8a) (w 0x15944528c89009a 0x16144f189310fb2 0x29ba2e0c5290f0a 0x20c42e048b5986a))) (q (q (w 0x36440382090632 0x13466f895b01c2 0x15940e08545114a 0x32243c289310fb2) (w 0x14a44f189331682 0xf8c44e85850ec2 0xe8c114495f81be 0x12846f8889d0b82)) (q (w 0x24cc5a085451002 0x2294644804d0ec2 0x278c49887d90aca 0x1ffc29487850b0a) (w 0x293c1d88290949f 0x200426284c304a2 0x219440288591d5a 0x1f642b2804d1276)))) (q (q (q (w 0x229464487851262 0x278c4998b410a8a 0x1ffc2c287610a52 0x94c16b881e95c7) (w 0x201c2e08a4f0746 0x201442c8ead113a 0x24cc5a08545114a 0x1594644804d0ec2)) (q (w 0x1e142c289310fb2 0x278c49d88650a52 0x2622e0cae30ffe 0xb6c0ab83f503a2) (w 0x2b8c2e0826504c6 0x20a44508117108e 0x1284403884d1072 0x216475688010946))) (q (q (w 0x13449d8865100a 0x1e1449887d90aca 0x24cc5a085451912 0x16143b0852913c6) (w 0x337c4ad895f114a 0x229406c80e1009a 0x24c43ec85650382 0x14a44f18c890f0a)) (q (w 0x26606f83e30b0a 0xb5c154881f04a5 0x706452880710d6 0x2620e8c81f1861) (w 0x292204cc09d003a 0x5ea0bac01d02ea 0xeb41458413033e 0xf8e0de820f1066)))))))) (q (q (q (q (q (q (q (w 0x104c1d6839f0451 0x94440f80b30342 0x2ce0de88a504ae 0x103c16a814f02f5) (w 0x12f42628df10166 0xf8c75688010942 0x6f442c885504d6 0x45c402880d000e)) (q (w 0x5d42a280291c7a 0x103404c88a50ec2 0x2194457809d017e 0x2d0449d882b1082) (w 0x1f642b2804d1266 0x1e142c289e31262 0x301204ecc890a52 0x1ffa059ca7b1cee))) (q (q (w 0x1f2a0d0c80f12b6 0x2ca135c7af074a 0x26604e8099003a 0x69204ec4a115a1) (w 0x692059c2b10566 0x2cc12882ad0556 0x952059c84710ca 0x70412842ad99e6)) (q (w 0xab2159c8a50452 0x217411742ad914a 0xe7e22a84590956 0x130475188971571) (w 0x1b8c2c285490a96 0x1d843c2852905f6 0x91c24443a588b2 0xf6425f83e397ea)))) (q (q (q (w 0x24a42e588d50bfe 0x23f417d85291c76 0x87c43543f58a86 0xe9c1ce85c184a2) (w 0x20a617d831d081e 0xf7410f8b650579 0x3a8c3da806f05aa 0x38ec2a28929086e)) (q (w 0x116438383a507ea 0x2d0444a858508aa 0x1b8c49c88cd1266 0x1d843c285291262) (w 0x39044078925101a 0xbec4f1893b1036 0x130440043f58412 0x3ba383c5490a96))) (q (q (w 0x27452e485d844e 0x21746f888a18942 0x20a410483f50e0e 0x22542c287f91c82) (w 0x2d0449d881b10ca 0x24c417d86e31266 0x1d843c2852913c6 0xfd640788fd100e)) (q (w 0x172c414c38111a9 0xf6c18e8eb512bf 0x24ec40d88a50bda 0x278c49882fb0dc6) (w 0x11543b087850a52 0xa1c1c0886a87b7 0x95c18e8929043e 0x1204418889704a6))))) (q (q (q (q (w 0x11641d283db0a8a 0x24ec40d88650b0a 0xbec37189331682 0x1e1429489e31262) (w 0x256c40688070ec2 0xf6e45283f5101e 0xc12418c7610e0d 0x1e1449882fb0dc6)) (q (w 0x203c4ad880d0ec2 0x24cc5a083db07ea 0x14a42c288a513c6 0x1dcc3e88688860b) (w 0x297645281a0949f 0x1ebc34d82b900dd 0x394452e87cb0e6a 0x12842618df1044e))) (q (q (w 0xc6418285451002 0x24544a388950412 0x1e1449882fb0dc6 0xf6c41883f50ec2) (w 0x278c49d89331682 0x1614452810d022a 0xacc44b43058a52 0x1f141d183b11252)) (q (w 0x203417d86e30342 0xf6c182831d114a 0x45408688a507ea 0xbec49d881b10ca) (w 0x1e1429489e31262 0x82c5b641a18ec2 0xb542e042b381c2 0xbec18e83a7073a)))) (q (q (q (w 0xc161238bf485ab 0x235425f838507c5 0x23f42a185cb0bfe 0xaac12a43db81be) (w 0x1ed4037821f17ea 0x151424084370956 0xbec294820907b6 0x120412b43db88aa)) (q (w 0x257c1db8545050e 0x14a41ed831d0702 0x15121edc0df05f6 0x17b43d683e39d52) (w 0x1b8c71d892907b6 0x115444d852905f6 0x203c47e88a087b7 0xade15b809a87eb))) (q (q (w 0x6822e0c8a51d55 0x278c49d881b0566 0x37bc33f8a4e8343 0x1ea42e68af115be) (w 0x120412a83311252 0x99c74e8545086a 0x1d84103820f1066 0x24c42c285290f0a)) (q (w 0x24cc5a0893b10ca 0x225c22a885513c6 0x116408a810d101a 0x15143718e9c84cf) (w 0x95c12884810662 0x5ec2e989288b97 0x10dc12980830662 0x10440ba85450902)))))) (q (q (q (q (q (w 0x44c206840f05ba 0x201c41c88251082 0x172c22c880d112e 0x30c521845504ce) (w 0x1f642b2801d0342 0x24ec43289331682 0x278c498810d022a 0x161445280991912)) (q (w 0x1ffc3b087850a52 0x45400e880f12b6 0x229404c8c89021a 0x103c16c87fe881f) (w 0x21943b082670b96 0x290c4998b411276 0x256c00e81a10186 0x4344528115101e))) (q (q (w 0x1f642b284551912 0x161404c89e31262 0x32f2133c5290f0a 0xcc437189290f5a) (w 0x17f42a284811d06 0x21943b0889704ce 0x290c4998b411276 0x215400e81a10186)) (q (w 0x454452810d101a 0x1f642b284591912 0x161404c89e31262 0x1ffa133c5290f0a) (w 0x1284400854502e6 0x83c12882271be2 0x2154407895b0a52 0x103e08a810d101a)))) (q (q (q (w 0x56440f81c702f5 0x200425084a31cfe 0x1e143b081730a8a 0x44c49885850a52) (w 0x24ec4208865115e 0x20e44f189331682 0x229408a810d100e 0x256c144828b0ffe)) (q (w 0x9940868115101e 0x1f642b28a43081e 0x21944998b410a52 0x278c498893b115e) (w 0x1e142c288a51912 0x235449441598ec2 0xcc46f88897094e 0x9940ac8251044e))) (q (q (w 0x21944578761081e 0x15944998b411276 0x16144f189310fb2 0x203c52185290f0a) (w 0x454452810d101a 0xb743ff41599912 0x5d6206817482e7 0x24c43ec85650342)) (q (w 0x14a43c2858513c6 0xa2e00e80991912 0xa2c207ce6914f5 0x39fc25088010a8a) (w 0x1d840ac8173103e 0x24cc5a0893b10ca 0x1f642b281a10186 0x1e142c289e31262))))) (q (q (q (q (w 0x203c4ad801d0a52 0x322408a88a5021a 0x9fa0acc2670132 0xa2413187cb0e16) (w 0x207c16b8251041e 0x37c473f826b044e 0x200425084a50986 0x1d840ac85fd0a8a)) (q (w 0x251c5a0893b10ca 0x30c52189151266 0x24c43ec85650342 0x14a43c2858513c6) (w 0x203c4928807003a 0x2294086880d10aa 0x99c04c8c89022a 0x5b60b6841282b3))) (q (q (w 0xcdc0b9c3851251 0x9ae0e7817a84cf 0xdec19b838302f5 0x207c05782d70602) (w 0x13146f88e7f044e 0x201c2a188010942 0x5d42a2427f914a 0x68406181590052)) (q (w 0x1e1449887d90aca 0x24cc5a0801d1912 0x1d84294809913c6 0x22ec53d40c38b0a) (w 0x6844ca80c302b3 0x1e1449887d90aca 0x2644f1801d1912 0x1f2204cc5850a52)))) (q (q (q (w 0x3a8c1cf82ff04d2 0x229444e84370a52 0x4343718ea28187 0x229429480c305f6) (w 0x29e2061c437009a 0x267c5304175933e 0xd444cf89928343 0x87c0bac1750342)) (q (w 0x1ea43da886b054e 0x38ec18b88071252 0x12a42f58549017e 0x95c10382090186) (w 0x10d421c848104aa 0x24ec43288a50ec2 0x1344998b41180e 0x32243c285850aca))) (q (q (w 0x278c49887d915e6 0x2862061c7fd0a52 0x15142a58cdf15d2 0x2d0445287610186) (w 0x1154644804d1266 0x278c49887d90aca 0x30e29487850b0a 0xbfc3e48e27063d)) (q (w 0x68629487b71d46 0x1b8c53982fb1381 0x6842a54269931a 0x17ac2f88a1919be) (w 0x5d2145c4550a52 0x24a416f87a9054e 0x81c10483170386 0x21fc42c8c31022e))))))) (q (q (q (q (q (q (w 0x5d645280bf100a 0x24a40e587b505ad 0x212c0ba82fb0226 0x3a8c40288070cba) (w 0x10d4240847f086e 0x151405f80e11c76 0x1ff4134828b0a92 0x219445287610186)) (q (w 0x24e4483893b1036 0x1344998b41180e 0x32243c285850aca 0x278c49887d915e6) (w 0x2c62061c7f70a52 0x225a0bac8011d0e 0xe04371892900d2 0x22dc104889f076e))) (q (q (w 0x10ec18f83211172 0x1a63ec800305fe 0xbf41548ae900bd 0xacc73d832104a6) (w 0x200474381750416 0x1d842a187fd00d2 0x24ec40d8865114a 0x1344998b41180e)) (q (w 0x278c49887d90aca 0x322429487850b0a 0x17e2f885eb0186 0x55c12880b3045d) (w 0x1a643282fd062e 0x23541c383850349 0x196c42380691252 0x21644038839022e)))) (q (q (q (w 0x1a645280bf100a 0x225c03482fb10b5 0x20342f48af509d2 0x1f642b2804d017e) (w 0x742034c8a50f0a 0x201c17e831705ae 0x2ce452880510b2 0xe1c1c2865b0349)) (q (w 0x45c059892911aa 0x229405f880d112e 0x257c1c282448167 0x2cc17d892911aa) (w 0x2bd42748069112e 0x337c4068ae91432 0x17c2a580bf01c2 0x225445287610bd6))) (q (q (w 0x24ec40d884710ca 0x1344998b41180e 0x278c49887d90aca 0x322429487850b0a) (w 0x2d6c534405f8186 0x37bc1e589a880d3 0x264a059c06916b6 0x33f466b815786a2)) (q (w 0xc5c49487a90166 0x95412b8695040e 0x45c0cb81c3103e 0x24c445287850ec2) (w 0x2d04603893b10ca 0x14a42c289e31266 0x1ff407080bf009a 0x2bc45ad8ab082eb))))) (q (q (q (q (w 0x89c12881a5840e 0x10d449d886502ea 0x12f432e84a11be2 0x159402680e11002) (w 0x30c3c289310fb2 0x22946448549017e 0x14a44998b410a8a 0x24e448385850ec2)) (q (w 0x7404c805f13c6 0x70e3fe87c282eb 0x72c05781a504a5 0x5d40e18113044e) (w 0x12f46f8865d0ffa 0x201c400884d0942 0x151405f80e1086a 0x22943b0805f0a92))) (q (q (w 0x24e4483893b10ca 0x1344998b41180e 0x278c49887d90aca 0x322429487850b0a) (w 0x1fdc00e80990186 0x1ff404c404d8132 0x17c026840e80bf 0x10244ca401d803a)) (q (w 0x17e004808e809b 0x25ac55785050879 0x2666e88d830cea 0x328a057c45b0341) (w 0x1bc45b9839b1cce 0x17a421a8af10187 0x14a43b085490a96 0x2d0449d881b0b0a)))) (q (q (q (w 0x26c20bac9e31266 0x3a8a0d0cacf0c2e 0x337a0d2c43708b6 0x694255856b0222) (w 0x44606c8529086e 0x4420e1c5b71b01 0x30ca088c63b0c6e 0x19d43e9850f0f72)) (q (w 0x72e30b81e51bca 0x72c0e8c7fd15ad 0x2bc44dc87730de2 0x18a40ba80df132a) (w 0x185c47d4175803a 0x9160ee8996845f 0x94a027c047009d 0x13c2b5804b0086))) (q (q (w 0x143c007821a809f 0x352c33a83d10f72 0x26a43788b731946 0x9a613a81c3163a) (w 0x9a613481e50489 0x2fe470d84051b9d 0x27ec14f87db02be 0x48613a81d30242)) (q (w 0x143424c81470929 0x114c090860b1c36 0x1d4c02781170ad6 0x1b3c5ad8681040e) (w 0x273455287730de2 0x22941348a57135a 0x185c0eb8dc88243 0x26244b789711306)))))) (q (q (q (q (q (w 0x14a425d84370242 0x1fcc0ba4121886a 0x9a62de8a7882eb 0x152c2f484350186) (w 0x37fc4cb428b8a92 0x3a6c5f442a9938a 0x352c28c850f0f72 0x26b218bc1dd0cea)) (q (w 0x25ba1bdca6f1bfe 0xdec18b897d0546 0x33ac4d742a98552 0x1a2433d867f1afa) (w 0x337c2b5804f040e 0x1bc42558c03034a 0xaa445a81a10ee6 0x229429485610a82))) (q (q (w 0x36407080df01a6 0x17a42a28121086a 0x14a42b085410552 0x38406f80d30622) (w 0x18e4145826901b2 0x1f0c317863d0c6a 0x24543ec86290a52 0x1e143b087a102ea)) (q (w 0x206c432801d0b0a 0x24c44998b411276 0xe45bc412193c6 0x8241d7831a82eb) (w 0x15ac08688028343 0x13042ff84e111ee 0xaa608688128517 0x24a4275869f112d)))) (q (q (q (w 0x23441d284ab043e 0x1c1c4078eaf00de 0x5bc1548007101a 0x245444a89390742) (w 0x1e1449886e30566 0xbec18f85cf1502 0x1d842a4854b0982 0x24cc5a085290b0a)) (q (w 0x24ec40d8b6d0412 0x4342b5431793c6 0x38fc6018807015e 0xc5c145862d0c5e) (w 0x15242a585cf0982 0xacc3ec89331682 0x24c4371893b1036 0xbec54087610f0a))) (q (q (w 0x2be294858513c6 0xfd41ec8305090d 0x18fc46a84e509c6 0x24a43f985d1120a) (w 0xb54104885d10f6 0x2d04432889512a2 0x1b8c49c88cd1266 0x37c3b087851262)) (q (w 0x364403880d19be 0x161417d8a81015e 0x206c15988a50a52 0x37c216ac9e31276) (w 0xc5e19d8305844e 0x44c31d81110ad6 0x44606c82fb0a52 0x394434f82b90e15))))) (q (q (q (q (w 0x38ec44b837b844e 0x128c2e88aab1252 0xbec3718915094e 0x23521c1c9250a52) (w 0x1a7c43d8929070a 0xe1617d891517ea 0x21ec18e88291251 0x121c1c28227048e)) (q (w 0x139427184eb07ea 0xe1648282fb0c7e 0xe121c3c7730d0d 0x203466f80df0706) (w 0xbec371811101b2 0xe221cfc7d90a52 0xc6434583eb0f66 0x1a7a1c4c2fb0412))) (q (q (w 0xe961138e510fce 0xedc131809b0519 0xe9443d89290702 0x12f41c4831d04c7) (w 0x18e40a984ab086e 0x7341cf84e70c6a 0x1b8c48a87d90222 0x337c06f852905f6)) (q (w 0x20ec40188991092 0x3644028827000e 0xf6c182428d914a 0xe14089856b0676) (w 0x37c17d87d90a52 0xc1606c880719be 0xce411387e51709 0x120c13143858676)))) (q (q (q (w 0xe2418e83850ac6 0xc1431e81cd02a6 0x17242ff809d097e 0x225416a828d0a8a) (w 0x24cc5a0882b10ca 0x1b8c49c88cd122a 0x37c3b087851262 0x22644248cdf11fa)) (q (w 0x209c003883b1006 0x7405780d9100a 0x2a0449d881b0566 0x14a42c289e305f6) (w 0xc5a0a9c8a50242 0x2cc57842638ac6 0x23541c0831d040e 0xbec43d89290f52))) (q (q (w 0x10dc3fe826306f6 0x38fc50c8545086a 0x54c316862f0c56 0x36466f8807124a) (w 0x7445280af01be 0x24544998b41112a 0x1b8c49d881b0566 0x2a043b087851262)) (q (w 0x14a42c289e305f6 0x31a434f40af8242 0x23fc08582230c7e 0x21cc5bb880f10f2) (w 0x121a059c4ab11a6 0x21ec21d869f048e 0x233449889151172 0x2e840e141219272))))))))) (q (q (q (q (q (q (q (w 0x25f44d18a6f14d2 0x1fac3fc87c282a7 0x18c2424223815e 0x203c090428d88b6) (w 0x2cc08684e309d6 0x1f1c33e89290ad6 0x17cc2fc82090746 0x152c5b685cf063e)) (q (w 0x316c48a87d90a92 0x206c15989331682 0x1e1449886e31276 0x278c17d8a810ec2) (w 0x1a7a059c5290b0a 0xaac1564121844e 0x214037821f17ea 0x200c41182fb0412))) (q (q (w 0x1f1c18e4085914a 0x21ec49487af010a 0x120c3fc81cd0242 0x138c27684eb0c76) (w 0x150c2fc85ed09ca 0x20ac43288950be6 0x316c49c88cd122a 0x24c437189331682)) (q (w 0x201c66f87610f0a 0x2cc06c88031092 0x14a42c282fb1502 0x24ec40d82b3114a) (w 0x22541c1408593c6 0xacc06c880d1682 0x337c3f5893b1036 0xbec2c28a810166)))) (q (q (q (w 0x1d843c285291262 0x18fa0e6c9e31266 0x108216ac9050fee 0x26e467f8b2f078e) (w 0xf5c13a89951422 0x91c03782bd054e 0x1e1418e8209049a 0xbec40d8895114a)) (q (w 0x93627584ed0c5a 0x87c5fa82ab04a1 0x93418c83b110de 0x21ec1b889290f5e) (w 0x10ec243812100ce 0x128427284e309d6 0x151408881cd05aa 0x203445c87eb010a))) (q (q (w 0x1e8405980d919be 0x2254188801d114a 0x233448a87d910ca 0x2d040578c5b1272) (w 0x206c159832d1266 0x1e1449886e31276 0x278c17d8a810ec2 0x21611185290b0a)) (q (w 0x204a057cd1f1311 0x2922059c14d0216 0x2152085c7f31d2a 0x121c741843b116e) (w 0x138c2b580430096 0x15aa021c00109ca 0x116c0318e830096 0x10c43b8c0310aa))))) (q (q (q (q (w 0xd4451840438002 0x1522088c979145e 0x10c70f41cd8cae 0x1a02111c6370c76) (w 0x35c74e424d8ea6 0x44473b8e8e8567 0x2ca085c0850216 0x2ce46682230606)) (q (w 0x1edc088c7e51251 0x434181856b0672 0x292431c84ab101e 0x36742db8a370872) (w 0x29040218e8b1462 0x22943c28a3d12f2 0x24ec43288950c52 0x24e446689310fb2))) (q (q (w 0x152c26085e90b9e 0x14a42c287610a92 0x88e4f189331682 0xc21c8ea108c5) (w 0x2b1443980b3117a 0x18ec2b58ae90086 0x21943c281130c7a 0x233449887d91276)) (q (w 0x152c26085cf1272 0x14a42c287610a92 0x2ce4f189331682 0x1bc415ec6bb0d01) (w 0x1ddc16acadf0cfe 0x13942758121060b 0x2a4a1bdcd97062f 0x1fcc1bd4383821a)))) (q (q (q (w 0x10d449889150f0a 0xc0c08883828713 0xe7e3bb8afe8223 0x94c23183310ad5) (w 0x203c01584390046 0x14a444b81111252 0x94a1edc6390fb2 0x369c407802b0046)) (q (w 0xf6c3d4839e87eb 0x12ac45e83f5044e 0x14a4021887710e6 0xe7e31c87d9114a) (w 0xe7c208caeb1319 0x1e14111838906f6 0x245449d8865112a 0x173c49c88cd1262))) (q (q (w 0x152c26084350bd2 0x14a42c287610a92 0x2cc4f189331682 0x139404c4223914a) (w 0x24e446686291b26 0x2b544e981dd15ca 0xb6c0e781768133 0x8c0128257050e)) (q (w 0x1fcc4078df30056 0xf6c08887b30ba6 0xfd410f8227112e 0x12ac42588bd1076) (w 0x2b1443b887310ea 0x264c02180990c72 0x1304059822315ca 0x15242a585cf0bd2)))))) (q (q (q (q (q (w 0x161429487850ec2 0x21044328895114a 0x1f644998b411276 0x278c49c88cd1262) (w 0xa40d28df08087 0x2ce00f84888133 0x2642a282b31d01 0x8941138a4915d2)) (q (w 0x1d841ef8c270706 0x2d0449d8895114a 0x1614089856b1266 0x1e144f189310fb2) (w 0x18f4021840f0a52 0x29e20bbc6370c76 0x11c741422386ba 0x15aa16dc225008f))) (q (q (w 0x201408a8225008e 0x1bfc10d404790a2 0xcb4206837086f7 0x118a1c4c10b0f42) (w 0xb6c1fa88b1044e 0x2aac21d88571166 0xb521cfc4a30952 0x1d842b1839f1b32)) (q (w 0x22942c285290f0a 0x2d0449d8865112a 0x278c49887d91266 0xb5601484350eee) (w 0x6d4065809f17d9 0x21744b683d705b2 0x3a0c39d8067066e 0x1ddc06982270d3a)))) (q (q (q (w 0x77418282751422 0x213c4ca8ad713aa 0x374c401880102d6 0x15ac08380bf022a) (w 0x12a425185c705aa 0x22942c285290f0a 0x2254042801d0c52 0x24543ec893b10ca)) (q (w 0xa421a89e31262 0xb5621b84628197 0x15ac37182271b26 0x1408680c11b4e) (w 0x23fc4808047117e 0x1e143b080cb0c7e 0x7445285850a52 0x24ec4328895010a))) (q (q (w 0xa44f189310fb2 0x24543c28435062e 0x5dc02189e31262 0xe2400e80850216) (w 0x365c2fd8e808197 0x342216cc5c909ca 0x18fc47f804701ba 0x2fc2e4893b10ca)) (q (w 0x2d042a282d90ad6 0x22940bb87611266 0x278c49887d90b0a 0xc1602185290f0a) (w 0x2b5c4ea8e911561 0xc142718483132a 0x32c2a285e905b2 0x2d042c285290ec2))))) (q (q (q (q (w 0x278c49c88cd1266 0x74042810b02ee 0x32e3f98af10712 0x1dcc15ec67f0579) (w 0xa0216cca3f162e 0x9d45dc428184ea 0xc5e13a83fa860b 0xf1a1c4c27517f1)) (q (w 0x9d4663439f84ea 0xf6e13a8bec878f 0xa5a007c275001d 0x9d4171429784ea) (w 0x5613a801485c7 0x344200cc2750031 0x9d469043fb84ea 0x11fe13a8d028877))) (q (q (w 0x2c021cac2750729 0x9d4698448184ea 0x129e13a8df48947 0x2cfa14fc275053d) (w 0x9d461144a984ea 0xb5c142887c84eb 0x26cc180885319ce 0x694540804f05b6)) (q (w 0x14a402388bd0132 0x1f6449d8865112a 0x21da271c0291262 0x44444b88c105aa) (w 0xb6420884e3000a 0x225449888a50a52 0x18e431a84351276 0x278c021840f0ac6)))) (q (q (q (w 0xb563b087850b0a 0x2143e080cb081d 0x12fc05944e58486 0x2b146e98a370167) (w 0x28c46ce8e9d0b6e 0x229451e89791482 0x45405f85e90f82 0xf3e1e78b7289cf)) (q (w 0x45427384111d3a 0x22943c2856b017e 0x233449887d90c52 0x21402180cb1272) (w 0x7427286390c6a 0x24cc5a085450bd2 0x90c3e0810b13c6 0x139e2c287610a52))) (q (q (w 0xacc56280b301c5 0xf3a059c8a5051a 0xa1443543cf81ba 0x26cc180885319ce) (w 0x22f4540804f05b6 0x2cc1e780471be2 0x219444a88a50f0a 0x233449887d91276)) (q (w 0x139431c86351272 0x24cc5a085450bd2 0x16143b0852913c6 0x32c20884e70ac6) (w 0x2143e0810b0086 0x219a027c243003a 0x118c244824b048e 0x227c2a788c1076a))))))) (q (q (q (q (q (q (w 0x225c26484c7097e 0x2b141c2821f07d6 0x3046d383830222 0x1044027800501ae) (w 0x24dc49888a50f0a 0x24e4466893b112a 0x18d404280430196 0x2d042a284e50c72)) (q (w 0x1f0408589e31266 0x158c2c287610a52 0x13e121801d09ce 0x28dc05987e30705) (w 0x29045188d9d0b6e 0x17a40278a3d12f2 0x1e143b085290a8a 0x24ec44a86290b0a))) (q (q (w 0x24e446689331682 0x214085804313c6 0x18e431a87c10196 0x13e121801d09ca) (w 0x207c1258ce105ad 0x9aa059c8a5100e 0x174c0e082d7050e 0x3a0c19889290f66)) (q (w 0x20ec40388330166 0x2294401884f000e 0x17040b882908223 0x87c123809b10de) (w 0x24a43d987e5066e 0x20344158865112a 0x33b40344171914a 0xbe41988251040e)))) (q (q (q (w 0x2c40e741c18eee 0x87c144809b02f6 0x174c12b82550d16 0x70449481710f66) (w 0x10dc26184c50222 0x1d8420884ab097a 0x20ac4208865112a 0x203c2a1843501a6)) (q (w 0xa405f80071076 0x212c43d82d9114a 0x374c023880f104e 0xb542b580bf022a) (w 0x14a402784350052 0x219445285850f0a 0x278c49887d91276 0x21408581770086))) (q (q (w 0x18e431a87c10196 0x13e121801d09ca 0x98c19b87e70241 0x1a41e2832b05f2) (w 0x10dc0598251040e 0x32c3bb84110956 0x139431c863501a6 0x213c74183f5086a)) (q (w 0x1f6448a8c851006 0x369c45285851262 0x13c1138785112a 0x7404280430052) (w 0x42c4f1893b10ca 0x28da034c2430f82 0x2e7c25584370386 0x1a451e89791482))))) (q (q (q (q (w 0x219431488a507ea 0x18e431a80cb010a 0x24ec44a801d09ca 0x24540278227190a) (w 0x42c4f189310fb2 0x16143c282430f82 0xacc2088a4080d3 0x1a42a28cf701c6)) (q (w 0x13c1138da7190a 0x10c06584e50c72 0x16143c287610a52 0x22544528085003a) (w 0x24cc5a0893b10ca 0x278c49889150fb2 0x10e12187c10216 0x24a2027c30104cd))) (q (q (w 0x13c46a82d70382 0x203c3e08e83103e 0x2294401884f100e 0x207c16f8256809f) (w 0xe04107817b0392 0x24a446a85d304ca 0x1f04027821f0662 0x213c003883b101e)) (q (w 0x10dc26288a51006 0x26443d84ab0ad6 0x22543b080e3101e 0x18bc31686311082) (w 0x34c00e80430c56 0x11c43f8543086a 0x219449887d90052 0x21408589e31276)))) (q (q (q (w 0x14a42c28243114a 0x138c2b5404f8f0a 0x1e14294804f022a 0x1f6445280850b0a) (w 0x18b408589e31262 0x90c00e80430c56 0xfdc494404f8822 0x22f4462842b1146)) (q (w 0x1edc0b987c880d3 0x87c0348463086e 0x369c1c1856b0dc6 0x13c002810d0182) (w 0x1e143b085291492 0x225445280850b0a 0x278c49887d91276 0x18b431887c10216))) (q (q (w 0x74021862b0c5e 0xae419b404f8486 0x48434e870b0e76 0xadc1564069844e) (w 0x1a42b1827f066a 0x10dc262881f0392 0x20ac42084ab097a 0x18ac317862d0c62)) (q (w 0x2494071801d0086 0x14a4023882707ea 0x3214401884f1d06 0x161449887d9122a) (w 0x22943c288951b4e 0x21940148227010a 0x90c08589e31276 0x1b8475081208053)))))) (q (q (q (q (q (w 0x369c6428029094a 0x16143c2804f044e 0x24ec4328895114a 0x278c49889150fb2) (w 0x1512014c2430216 0x1d8429480290cae 0x278c4998b410b0a 0x734121801d0086)) (q (w 0x2d042c287610a52 0x7402189e31266 0xc04713401d8486 0x10c3fe801c8053) (w 0x291c1118992803b 0x26240f089708087 0x1fac2074047965e 0x2140218243010a))) (q (q (w 0x249a021c01d0486 0x21e4494404f801e 0x2661ee886e810b 0x32a04dc7f90085) (w 0x10c206809b19fa 0x243a00ec243003a 0xacc2a5404386a2 0x3c00c890e8137)) (q (w 0x2fe00c89088163 0x145428584a3001e 0x14542858c328183 0x6400a89108197) (w 0x744bb40e3801e 0x446229856a8217 0x337c0b8c2fb1501 0x1dc36e8c6c82e7)))) (q (q (q (w 0x5ee3fb8af082ef 0x13e00c8015009d 0x28b20e0c6f50d05 0x378c49d41cd803a) (w 0x26541b381cc839f 0x6446b41cd94f6 0x76c5b14223801e 0x29c6b981b48497)) (q (w 0x14a40b940a7823e 0x1ff40e6411f8b0a 0x3c00a80be82e7 0x98e51a81cc817f) (w 0x9ea132c5b71375 0x1bc434242678b6e 0x151421a826b8da2 0x84c4f189331682))) (q (q (w 0x98c2c287610a52 0x116c2b5427b8216 0x5de2db817684ff 0x28b2142c5051885) (w 0x9ec143c01d06c2 0x25bc06f897884f7 0x9fe08a827e8523 0x9165d182451359)) (q (w 0x2b5c3b986f10395 0x292406f89b902e6 0x24cc5a08549132a 0x16143b0852913c6) (w 0x72e13d82630c52 0x72a131cb891339 0x7458f427b8cae 0xade3fc8902855b))))) (q (q (q (q (w 0xb5617082e90501 0xaa2130c6dd04c2 0xac403838302aa 0xbec08f83210a96) (w 0x1e143b0852902e2 0x206c44a89390b0a 0x20f44998b411276 0x92c0e989c4823f)) (q (w 0x241466f854a82ab 0x17246c9863f0982 0x23f408f88f88497 0x17243b0824b013a) (w 0x2d04294858502e2 0x7944d1411f9266 0x16dc739424b83de 0xb6601588008553))) (q (q (w 0xa0216dc36714d1 0x2b7a16fc4050806 0xd9c53d4235846a 0xe063fc81cc8663) (w 0x28b453183551329 0xa1c4ca43b5803a 0xbec4a88330850f 0x47c7208330879f)) (q (w 0x24ec44a881b079e 0xa1c5248e2f05f6 0xe041da899504f6 0x1d840e58a2d153a) (w 0x2fa208fc01d0b0a 0xac38341cb8c16 0x6400a801a84f7 0xa642b64381801e)))) (q (q (q (w 0xf3e0ad829e876b 0xf7628f86dd0e4d 0x14a422a81a50135 0x26e2f785850ec2) (w 0xc821fbc36714dd 0x88a13dc54b04f6 0x540584223802a 0xfe61fc82808163)) (q (w 0x8d2201c5f51371 0x265211ac45308b2 0x9940e8440586ce 0x34c083801d145a) (w 0x322408989d503a6 0x26e44ca811f039a 0x103e1438a4901be 0x28b4208c6f10901))) (q (w 0x2bc430b8adf1422 0x11640b98ad70ff2 0x26e400e840f1562 0x24c43ec856501be) (w 0x14a43c2858513c6 0xa1c524811f039a 0x81f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,544992735355641897),(20,1022574140041488761575499587639),(22,126033025614159698469126149),(23,544758906216522944908151144581),(33,7121132343468217106486),(35,106113677393950),(38,12953042998),(39,981897982156111924),(41,9076843046387410083975),(43,1491011),(47,918828891648401543),(52,498232874412924259184759683211518196244521),(55,28317910111547137614676465219986985602716404957188),(63,3166850113202627131669033295454382120826470417),(66,1022658462838857901531946696754),(67,28867958020458762706045726030857752341798705135639),(68,62871706577752443885592712),(69,68009715161149554038136982),(73,389300641935207681905832873525591345864708),(74,1135024764445753439),(76,122105418783589787358388268),(77,3791291398029953091947922503852494398293164038),(78,12839492374438441771036),(83,4503234736435614099234905578946695),(87,614085362986068507580593012832),(88,981897982156128310),(89,3456788388822905475202962124037201360542810116),(92,515044718053547161499015979150),(95,1135026966690889852),(96,9298172442926567202940),(97,11364333881070241357844),(98,130869245464505973024653331),(100,1121531563521925336),(101,1013429776953188478),(102,100067639189659),(113,1035947774888738918),(114,7822126636516986896468),(119,28317910111549796070685366212282779530186689921028),(121,9335178535360133603501),(124,990910679572783237),(126,1040449724912705683),(133,6198790622437203173461),(136,103370499912665271219404822),(139,19949268407121976427069444),(143,38085627907365398196707413),(144,886400735498763035595321565225),(152,8191327264457543311495),(154,963870386419851397),(168,127008023036070),(169,8191219112636886548508),(170,5940558740992907526172),(171,138551418609788),(172,84121095766068),(177,1032478869355459468289500438581),(180,1013428127148531847),(182,792301272474824569175759085589),(184,113944505517494023846535175),(185,4649124499310833754197),(186,98967322140813),(187,1013420430231675033),(189,138546921807969),(192,9002984002601856114836),(193,7969930301278451712136),(194,8302034751047790502041),(201,67405731857672160349945996),(206,703177749932507118923143110676),(208,11363433064927097757716),(210,2150158273491421285300415744196626),(212,990909029500231833),(213,139101979844796),(214,9187469458837173674137),(224,1099005867595243684),(225,1013431975439237273),(226,12581201908815595192340),(229,76472712479359561232523328),(230,4649124499310162649152),(231,13909236878833135034399),(232,123153759019073),(236,11363487112520941248532),(250,139102516641949),(251,1013430876934627488),(252,8302025743848468652185),(253,1032480380512733986576573022258),(254,3763581683684949934084),(262,1315075283132653572),(263,1315079681447600132),(269,810742502202318980),(273,981897982156013608),(276,2150190453584585897409895756611588),(279,1139534414273028249),(281,1108012515215138985),(282,6752269508589793124423),(283,8560329705974398263431),(287,819750800968704134),(288,1035923583082487942),(290,725163659088871452),(293,1013398437112578076),(294,1130537662728175812),(304,60755385385630143480086664),(305,6198831172421740118044),(306,68009493705636830541693076),(307,1013420430365892761),(308,138546787123254),(309,139101375635620),(310,307041168638452088749129302044),(313,105565935476894),(314,1040433780048076967),(316,864795044384989340),(317,31060344265947902211269040557377512141288026292230),(319,846786653429897554816993255431),(320,102266259734690),(322,99139628564472732379062342),(323,6678288874763339882581),(325,17174910554113994490621983065613084087114950193636715194793988),(326,812120101089538250969568321543),(328,810733705034899477),(331,76473561092628549555568802),(335,36890539414285154468593473806165786772),(337,42041865961419791052419105605586976916),(340,68010268698594047796912273),(342,46245877180747599351119924),(345,262471398990104467994314973190),(346,1008912429671514166),(347,7084207323526202368121),(350,134156258173124),(354,869298093920936096),(357,999917878961578119),(360,16712122584),(362,102266461036706),(363,14610298719827592028177),(364,22972247214609229150306310),(365,900812844474892352),(367,860288145685758111),(369,869296994543485073),(373,9261373529272213880982),(386,8302007725051375820960),(388,1135030259923492960),(391,19275915527383199544317861489042161672),(395,869299742987010207),(397,1387141674136010772),(401,1013427027637182621),(402,136905774579798),(407,1135013219238117430),(408,92919001235520),(410,1396149973036613654),(414,1121513960731312182),(415,128150822743997068924469279),(445,9335119953376042066052),(446,7261870196599025378302320429162534),(448,981897982155915292),(449,11437512798288868728851),(450,4605659275829549645173563513196848719927255062),(451,1139538264241766564),(452,1139514621251829917),(456,981889732597473426),(458,1013428127148482695),(459,8302034751047723122833),(463,869298643609600157),(466,487335859591778750118532721092048957382697),(474,1139540462862180517),(476,5131994381678839590510823631749270),(481,1121531562716471449),(483,1139516821281816738),(487,36890539414285154468593473256208629907),(493,1139514621721690274),(494,1071980419862626473),(497,4549814823795215699291035257717621498978050114),(506,4560924392418323822031692019704357676793511942),(507,1008899235531980864),(508,7121303500597706981538),(509,5132058769976236350548959324242082),(511,9335151503864080212132),(513,702630817612669013),(514,12953395326),(515,549703412597448901392638066830),(516,106113140768822),(519,311997463817137337629246152725),(520,9335092953768577482909),(523,4990022473165680938140083596443780),(529,80273342496835),(534,887298196832829572),(535,896305396087570564),(536,950348591616016516),(537,124804368744580),(541,106115355779234),(542,812120101089506725772310945809),(552,954875284611965060),(569,8191327264457945718919),(571,963883583378350214),(572,1035941177416278150),(573,1035945575865442438),(575,65894390187793823386845316),(576,76473265994280557752893597),(583,139103321890973),(593,1013429776953188487),(595,1013429776952729733),(596,981897982156251301),(597,15053020595190753755202),(599,923326993851793540),(601,932334193106534532),(603,986377388634980484),(604,119860593524899),(620,1071984270166646959),(624,168797668211071234015058216751266124759044),(656,138550545686580),(671,981902380739747986),(675,12544200349672429617172),(679,1842030525603495980),(683,990910679573102740),(687,9335115471769868869780),(691,12617996333166656798742),(694,139104060407996),(698,999917878962077846),(701,1013428127551529110),(743,102762974739760578751537172),(746,126035018123768025208995866),(751,9335178535359395365021),(754,11363716799950899027988),(758,119688268305299409180672066),(793,117658348167263),(834,129757942939812),(837,3456788386828252150479121184780894575161032708),(844,886400735498763035597200875593),(848,75264709141079201391853694),(852,1071984270166769830),(854,1139547609687818408),(881,15237542093418975084594),(882,105563317854329),(883,119989097627488584571437060),(884,7261949424761318277199185171636231),(885,67102725513416617487417479),(886,1139540463667921060),(899,462803294603477711304008013758753784512516),(900,1648378493358686254),(901,1648386740299874350),(906,131407076245678),(910,129757943029936),(918,9076901584935490994326),(927,129359564235807841105625138),(939,139104060407987),(991,41875671944170399535920279178701938843),(1004,3383639),(1006,118211795869897),(1007,12654997893409333985302),(1025,1751936540138848260),(1026,1769950938648330244),(1027,1787965337157812228),(1028,1121526065158439108),(1029,126033542186047456325828627),(1030,1823994134176776196),(1031,1842008532686258180),(1032,7748447747163028619411),(1034,15384998937023700566036),(1035,255044061096568090691153240086),(1036,3514653),(1037,3547445),(1038,15237542059880044871702),(1040,96716463925156081685487633),(1046,1751958533056086060),(1047,1769972931565568044),(1050,26296534901074886576562205),(1055,139104663568468),(1057,3383583),(1058,3514655),(1073,3481897),(1074,3547433),(1076,128452426897000134244352014),(1077,1783483730447679532),(1078,100615582474304),(1079,1819512527466643500),(1080,3088693),(1081,14499618272979467206722),(1083,14942340130748496445506),(1084,26643054691),(1085,27381252195),(1088,1121517267924459668),(1090,36572293687334791498874900),(1091,3121461),(1093,103367843513969610435764303),(1094,73753219726077949579468996),(1098,3547447),(1106,67),(1109,160950945671151468505186172948),(1111,3547457),(1114,9335047902374241239068),(1121,80273342496875),(1124,1139538264241578148),(1125,3481929),(1126,3514697),(1127,126035018231867610875183154),(1131,756685010740740136),(1132,900800198816596040),(1133,1013398437112299536),(1136,217903744076384856869003640854),(1137,103065538357668497993728060),(1139,3514709),(1141,93091568137790504300855325),(1144,17282053251296826546188019068156821526),(1146,954843394345042004),(1149,1013430875927584921),(1153,864771401797632064),(1155,3514721),(1156,1134987379439861884),(1157,80273342496894),(1158,963850593599782998),(1159,819735405523927094),(1160,1035908187637710950),(1161,83572682702980),(1162,3383655),(1164,3481959),(1165,968373436022988947),(1169,1008886589873487968),(1172,124826092412252981700476978),(1173,299610809094503501972048855069),(1174,1040455222470844551),(1175,1134992872366907445),(1178,8560262140434176311432),(1182,419247152002633912475140212974032112369668),(1183,419247152002633912475140212974033521770502),(1184,972894631460675720),(1185,123709353959560),(1186,1117012568181407864),(1187,3416445),(1188,123708548259973),(1189,100063947530294),(1191,3383679),(1192,11437373174605322534943),(1200,139103322153148),(1202,1062977069301235887),(1209,1121518367436087446),(1215,120960709206217),(1216,8560329705973257527462),(1223,119989023840511190087385094),(1228,2941237),(1229,9335065929974743187604),(1234,9002984002601855688837),(1235,76472675594872015193186460),(1251,11437661434118532382758),(1252,711649014467035166),(1253,12214804599),(1255,8121049153),(1259,93393799624234754296659988),(1261,117111478493331),(1263,16711868629),(1265,1693419987324821589),(1267,11437553330685045284895),(1268,9335065929424987136153),(1269,8302007721203017785480),(1270,8560262138234951377029),(1272,1062977070844739758),(1274,1013430876733325513),(1276,16980082875),(1278,16980336853),(1280,139101979811997),(1282,963886881912594521),(1283,1013430876867518665),(1285,126033763704625420093005844),(1287,1022571721747150195846537592854),(1292,123314344747336099095494722),(1293,100059920719903),(1305,9076798003793396162710),(1306,16912425025),(1318,1099008067021463748),(1319,9335070436322008604836),(1331,1013431976714764495),(1338,8376927351593283010995480424947750),(1342,8560239617486827618436),(1343,287228385538451353318900097044),(1345,287228385649131817761157406740),(1346,139103792021700),(1347,262468981064678267941168398340),(1349,124825059259460919339827222),(1350,7932955736241568268438),(1351,954875284611965093),(1352,93696437024588977114857494),(1355,1116972980930379896),(1357,2454463750953809558977229491585032),(1359,1139544860908814523),(1378,2515281263158786803703400460992540),(1395,1062977070576607396),(1401,103366958043230825345597513),(1402,103366958043227526810714191),(1403,1008923978503233625),(1404,103367511432038939215175702),(1405,6383316631413488566420),(1406,3383607),(1409,544759509646406076895413289100),(1410,12617996333166656643094),(1411,11437512784544503603222),(1412,11437373172956055117855),(1413,102762974726247580644745236),(1414,689133764974657566),(1415,9335065929974743187652),(1416,103366367693365725098336287),(1417,7969952822025367494789),(1418,84120693112872),(1421,1139546511787262172),(1422,9335047906772287815708),(1423,84116934918184),(1424,977365239832674376),(1425,119305065365576),(1426,1121515614495309896),(1427,977365239832772680),(1428,119305065463880),(1429,8302025742199402438809),(1430,8191327264458348617881),(1431,869283249036984350),(1432,136904835055688),(1433,1013430327178428571),(1434,139103321989277),(1435,1139547611433074904),(1436,1121531562716569813),(1437,99516070953000),(1438,2941271),(1440,3416405),(1441,128103306166344),(1442,1139544861714432196),(1443,9003074081740625051817),(1444,4295409704),(1445,74357498236005668642955430),(1446,11400380605617169367072),(1447,702645658804617244),(1448,8523364151435908554902),(1449,8053588008),(1450,12147228712),(1451,73752777004220180550230217),(1452,8006751703237483102272),(1453,139101711401124),(1454,84120693014568),(1455,1035937876733272169),(1456,900803498021822473),(1458,11437512780695877312527),(1459,7969952819276588228756),(1460,67101249760377172994998414),(1461,1013430876934578336),(1462,11363739315200122454036),(1463,136905640345652),(1464,9150274193224595308596),(1465,16980345020),(1466,689132665060360244),(1467,262470492037476332793191841836),(1469,1139548159443738805),(1470,9298122900031526633561),(1471,16643973207),(1472,1139528917520589001),(1473,65287861030954679141466247),(1475,9335025395928627650708),(1477,8560262140434176327816),(1478,3416373),(1479,92919001186358),(1480,139103322087612),(1481,139101979771037),(1482,2793781),(1483,2352977417163207235219136799080468),(1484,217903139613466042355362856980),(1485,10201342017),(1486,83570937569320),(1487,6641553030194527731764),(1488,725165861937872960),(1490,981901280825409620),(1491,68010047053911997807755400),(1492,8302007728899599098006),(1493,139104194724048),(1494,93696437024583479221018646),(1495,9335065933273479381197),(1496,139104194724016),(1497,9150589481488032718968),(1498,11363757332347545362452),(1499,131407076188334),(1501,15436030071),(1502,1139534415615164444),(1503,1139538263033618601),(1504,626472924513729496558448640157),(1505,968358042658701342),(1506,972894631594893460),(1507,2474746160557239841457292339200020),(1508,1121530463204991192),(1509,69823657410009289765077124),(1510,1099005867595538637),(1511,136903425425460),(1512,16710549556),(1513,1535760461839237140),(1514,11437553318590417354790),(1515,1008928926440472731),(1516,554661822473859659052858130574),(1517,591805464962424588981524570308),(1518,1044959372659728548),(1519,74357940935341590908985522),(1520,11363716812595618291732),(1521,9187586568371679437001),(1522,9335151498367663227085),(1523,344407298648350289697609408256735699042324),(1524,981897982156210240),(1525,7261870196598804012843447135625254),(1527,11363716799950899028004),(1528,314471832406338143370275766292),(1529,103367843486943064869191750),(1530,11437512784544503603238),(1531,11437553318590417379366),(1533,75566866777478066511241399),(1534,3514711),(1535,2810167),(1536,7121298999746992775321),(1539,102762273731957281459183645),(1540,138548666687585),(1541,136905171460193),(1542,136905708339416),(1543,1099005867595505860),(1544,103366625961301253502320695),(1545,136904768676053),(1546,100067437764742),(1547,12654997889560707645462),(1548,93696104699460626541625351),(1549,933441851864542824582573490196),(1550,130857454403665),(1551,67102393593621030745907350),(1552,74357940935341591244529842),(1554,1139544861714432164),(1556,589329584920792348176835461254),(1557,116561118240852),(1558,11437512780696078565398),(1559,1044959372659425413),(1561,119860593524862),(1563,63475173286816934754680979),(1564,8523260544995784310824),(1565,1139528917520195737),(1566,93091900318791571029073940),(1567,9187586568371679338649),(1568,130870573684138420438614038),(1570,93696104744499372399837215),(1571,1040449725718405270),(1572,9076897086833086128283),(1573,1139544861982818515),(1574,1099005867595505828),(1575,9002984003701568995476),(1576,2576083923407838528698169916964895),(1577,130857454641328),(1578,69823731201487537983512728),(1579,7748766872050519959116362566647870),(1580,136902084042816),(1581,102763306749625409194074141),(1582,136904701427878),(1583,74357239914028594649227462),(1584,9076811514592278274246),(1585,972895730301067411),(1586,2393611563733162676467502080507924),(1587,8302030241949530955840),(1589,108203214755541698256355366),(1590,8560302678878136598664),(1591,1139538264174731440),(1592,103367511454560235886788630),(1593,287233222348656069942127542292),(1594,9335065929974206242976),(1595,1013431976446255264),(1596,8302007728900270194847),(1597,9335065929974206136480),(1598,1013428677844263072),(1599,8302007725051778171037),(1600,8302021240249377882269),(1601,887308094182588581),(1603,10201571449),(1604,4464580491881843695638),(1605,130856984846512),(1606,138548666687609),(1607,9076811516241478590614),(1608,66497856896837421320347796),(1609,16912679033),(1610,89464348038150891925479432),(1611,1035937873579024425),(1612,1139531665762721980),(1613,1135023662853726292),(1614,138550679904310),(1615,127557309145264),(1616,7969952822025031950489),(1617,1139540462862368932),(1618,1013431976445812881),(1619,812120101089506725772176728081),(1620,139102181204144),(1621,17282053251296826546201529867038933014),(1622,136352327770232),(1623,136347831435329),(1624,138551351042169),(1625,1139544861311533220),(1626,74357940935336641697374386),(1627,812120101642945084477399400456),(1628,8560262141533687939208),(1629,232759024658503399257558917151),(1631,138549404885113),(1632,995412079304810661),(1633,1099005867595505865),(1634,123158255108150),(1637,8302025743848535761041),(1638,1108016365787996358),(1639,73752444949314401467441285),(1640,846786653983331405525146026057),(1641,1139531666501050516),(1642,113643491687329513744179241),(1643,9297978755151536250903),(1644,1130537662727880868),(1645,9003002018649834405909),(1646,7969961827575153287318),(1647,15089819494550180372486),(1649,1139542110049312935),(1650,7261870196598804012851694345314342),(1652,16980566204),(1653,108203214755541699262603271),(1655,13872496542763149099091),(1658,108312969494662),(1659,10920940888539839766533),(1660,119860593524888),(1661,3088713),(1664,9003002018649833898131),(1666,9076843046387410460847),(1667,981902380337037398),(1669,9335169515514481582200),(1670,9335183041156771053688),(1671,869299194304913553),(1673,9150661547879103561848),(1674,1117012568382709880),(1675,68010194893607205894095007),(1676,9187586568371679535305),(1677,604186074354930022499361554629),(1678,2941239),(1681,74357461274957479163379847),(1682,108202698242201285109932073),(1683,70125667467949770584162437),(1684,609136625549358428175966994566),(1685,8560262142083443769477),(1686,73752444949314404689027219),(1687,767589927709886204974876516390),(1689,136354877857879),(1690,11437445232199360462895),(1691,93696104915636158038458375),(1692,6937351642940008283642415571984406),(1693,981886983952621719),(1694,8302034751047723458720),(1695,8302007724501753921695),(1696,557139212270719285252192338054),(1697,1035950524204638342),(1698,9187451443338951557268),(1699,92367365873704),(1700,5071211541165059919798140304507026),(1701,16980590812),(1702,16980345051),(1703,1013431976445870173),(1704,1134999473597915176),(1705,9076811512392851906713),(1706,74357129233564152391721113),(1707,980480550969046753614878007362),(1708,63778253305456582278062212),(1709,4990042280206309504225034221305990),(1710,70126220906298579530875015),(1712,139102986346669),(1713,135805256892580),(1714,59489889687644719326856261173129060390),(1715,1099005867595309229),(1716,1099008067021627556),(1717,136905037242564),(1718,9076770979996407218326),(1719,8523409192380991725769),(1720,130857722839121),(1722,85839452097665674579779604),(1723,124523196739434889154707464),(1724,1139540463198052540),(1725,1062977070509400240),(1726,1139540463332106397),(1727,1013431976714739913),(1728,1013431976446206112),(1729,1013430875927609497),(1730,139104999973077),(1731,3088695),(1732,119311306784854),(1733,9003002018649834406021),(1734,9187469459386929922181),(1735,1130525566757953671),(1736,968358042658701438),(1738,1121531563521802441),(1740,103366958002694580072947734),(1741,4503234731298638596562915014361230),(1742,8302034753247350628505),(1743,8302034753247350333593),(1744,2393557084698662332589892580884502),(1745,16980082781),(1746,136905574113496),(1747,11437512798288398827539),(1748,136905708437720),(1749,990910679573217428),(1750,138546787590241),(1751,35893456234921920675547322936431018116),(1752,1139538264241643693),(1753,589329584920792349826102902918),(1754,9076770979996205965462),(1755,74357719601440902302261449),(1756,2352977417163207235222985291218964),(1757,118211795820692),(1758,136353804632183),(1759,93998336402091954316001318),(1760,13909376486572957155350),(1761,1013431976714756297),(1763,1067469673342738564),(1765,139102986444981),(1766,963880279541031001),(1768,1013431976714305681),(1770,959382182840967316),(1771,1076477972109123718),(1772,8302007727800557535380),(1773,102766848650588350994481172),(1774,4990047236500344315685013342699654),(1775,869298092913451057),(1776,9076798002144061571207),(1778,1013431975707672733),(1779,1139534415213011140),(1780,8191327264457945768071),(1781,11437553330685045162015),(1782,557140121031335525053537443990),(1783,16980590780),(1784,252563344724350999821138575364),(1787,1008928926910234782),(1788,1067452079008948356),(1789,1139540462862344349),(1790,1121518367436087431),(1792,1139547609419669705),(1793,1121530463204942039),(1794,1139547610493419735),(1795,604184865207686419244234604676),(1796,708130114626322905633826979857),(1797,16711999704),(1798,136904701575369),(1799,8302034753247350349981),(1800,1071984268623061157),(1801,136905774579814),(1802,9003074085040837599413),(1803,76473782561670217097560245),(1804,9335174031760237985973),(1805,1008926177124515936),(1806,1139541563179376841),(1808,1139532215585317016),(1809,933442456991607486040481513494),(1810,999917878961954963),(1812,1139538264174698672),(1813,8560194570493558251641),(1814,626471413061271037147977580700),(1815,13872496542763149099063),(1816,103367843595028905834700873),(1817,8302025743298779947161),(1818,8744747577974843482260),(1819,116010960257179),(1820,4503229787095005882048728666259588),(1823,119687567288493311217205314),(1824,11363577191111095369757),(1825,17614096571487847391846150224063021060),(1826,8117526769666905809044),(1827,4990062091780815668180820811907206),(1828,73753182904654543158083784),(1830,138546921807937),(1831,255044061096568090691153240095),(1832,93696104915640006664953897),(1833,71335183601388607151308932),(1834,73753182904654541010337960),(1835,846786653651262990050518294547),(1836,5111724360241326109880549926764700),(1837,12885893217),(1838,9187491977934352736390),(1839,9335065929974877429893),(1840,1035941177416278183),(1841,8783305932520772082984367411355686),(1844,12953042996),(1845,1035941177416278159),(1846,810742502202318997),(1847,113945095817806883876028424),(1848,32702415023542671729326757736682564768141433520132),(1850,17613609726801645310645872814238875652),(1852,4462635249165255850931743397904516),(1854,1139540463197888669),(1858,92367097438248),(1862,2531777676972782361470447016266904513563188129192325849094),(1865,8523409190730717511876),(1867,864775245390069812),(1868,74357498236005667501957255),(1871,84121095684148),(1874,68009493660596985775947921),(1879,3456788386828252150479121295447848218536230916),(1880,1013420430366113945),(1881,139104194527408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2607348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28b4207835514c5 0x2b5a207c995003a 0x74516817304ce 0x1f642b28453132a) (w 0x1e142c289e31262 0x5ce558811f0a52 0x1fe4103838715e1 0x298c360867f16da)) (q (w 0x5cc22c823515be 0x1594207854b086a 0x24c440d8b410fb2 0x29244f1893b1266) (w 0x47c51681cd050e 0x16143c287610a52 0x353c2a4411f803a 0x1b745ed83dc82e7))) (q (q (w 0xa8c14841cd85e2 0x2d5211ac54101a6 0xf8a143c979003a 0xf3a151c2b3101e) (w 0x35c151411b8236 0xab414342a381ba 0xab61fe83f8850f 0x1212159c7f11479)) (q (w 0x7e21c854b003e 0x46e0ee86170235 0x7a1c3c4391c85 0x24e446689331682) (w 0xf3e43d81fa803f 0xa1e08f87f3050d 0x26244b881d7015d 0xf8e18885410522)))) (q (q (q (w 0x2d221fcc50f0ce9 0x120453843fd8fe6 0x1fcc65889a313ca 0x47c00e83fc881f) (w 0x1bc43b9824c87fb 0x264c215cd4b0da2 0x17a42154463886a 0x129628687148913)) (q (w 0x10e41c3880f079d 0x12f63218cf8879f 0x9141fb826505b5 0x64c26d8cf884cb) (w 0x39f41e586490c86 0xa444c982350c2e 0x9944c4897112fa 0x38d473c419381a6))) (q (q (w 0x39f430b8c75005e 0xf2c0ed85b71d4a 0x203c25f84aa805f 0x23341c3801f0906) (w 0x130416c401f9272 0x288a11ac54b0642 0x287413182659b06 0x8d406f83e30326)) (q (w 0x1e842b085e9003e 0x15c0b88311003a 0x279c5a0881b065a 0x18a43f887eb0fe6) (w 0x24cc29486390c6a 0xce42b181070706 0x1e1417d811f0fc6 0xff4717893b112a))))) (q (q (q (q (w 0x7e14387610b0a 0x26fc515802f1445 0x28744ce81530216 0xe1c06980df0326) (w 0x41c00f85450a92 0x18e43f183830672 0x1e842b086290c6a 0xbec188801d0f0a)) (q (w 0xcb402b852902e2 0x22544f389331682 0x1d842c28e2f1276 0x1fac3f983fd050e) (w 0x103a00fc11f0fe2 0x17a41b38cb10de2 0x24cc5a0809b08b2 0x5c449887d91822))) (q (q (w 0x7c644810d0a52 0x1614717832d00ae 0xff4143811f0ec2 0x190c5008cf8805f) (w 0xa444c983e30c92 0xc444c4897112fa 0xb6621d842084c7 0x1be40c7831702ba)) (q (w 0x288c4ce83cb1cfa 0x27644df8a171456 0x34c1318245005e 0x116404d83cf0a96) (w 0x1e143d085611c62 0x14a40b882fb003a 0x24cc5a0832d00ae 0x1fcc49d889513ce)))) (q (q (q (w 0x304408f87f10fd6 0x1d8471789310fb2 0x7c644810d0b0a 0xbe2f483fd050e) (w 0x26e18880df0325 0xbec2948561046a 0x5765a0832d00ae 0x288c50e81db1b05)) (q (w 0x57408589bf142e 0x743d085e9005e 0x206c499852902e2 0x1fcc49d889513ce) (w 0x38bc08f87f10fd6 0x43408385850ec2 0xff4143801f1912 0x288c1178a1c805f))) (q (q (w 0x26c4ce810b1456 0x15142a480df1d1a 0x30446448107005e 0x1fcc3f587f1003e) (w 0x22545a087d913ce 0x15c49d89331262 0xcb417d8e2f02e2 0x158408f828707fa)) (q (w 0x1e143b087a10a52 0x263200fc01d0b0a 0x290400e8a2706c2 0x1b8c498402f803e) (w 0x7a04dc2fb1c5e 0xecc471410b939e 0x29ca08fcc5b0bfa 0x26c52d834f0216)))))) (q (q (q (q (q (w 0x7400f8a27005e 0x14a43b087850b0a 0x7e6ee86aa803b 0xbe28a8441092d) (w 0x232204dc4c11589 0x1c3c353410b8422 0x5c6302894482bb 0x19e2088c7d90221)) (q (w 0x19244a241938a4a 0x8d632483f88423 0x98e3dc86f71289 0xb84143c7110e49) (w 0x1a0a16dc3db0fa2 0xa021c1c6f10da2 0x134422843cf8dfe 0xfde229856e87c7))) (q (q (w 0x1a1c341803f1b8d 0x118411688f087f3 0x181430a801887fb 0x13063fa8a30881f) (w 0x152a261c05b0dd5 0x85422840238046 0x202434184cb098b 0x1db436a87d30ea6)) (q (w 0x132630b8e0e898f 0x2ff448c895518ad 0x18e4381856511de 0x143c16d44e388be) (w 0x5c630a817085b7 0x1396379843f0d09 0x741218b5d1321 0x13b63fa8aee89cf)))) (q (q (q (w 0x139a2a1c5d70c45 0x9d40ae44e786c6 0x9d63a987bb0502 0x741218b5d12f1) (w 0x1fd452444e789ce 0x13a2e0ca3d0b7b 0x11ea2e4c6030c26 0x172e24d849f09de)) (q (w 0x301c2e6cb951c81 0x1fbc57645d185f6 0x11422f8c01d0ba7 0x173462d45f98a32) (w 0x17c457745cd85f6 0x5da2f8c01d14ee 0x18ae28f8267060a 0x251231bc7691b71))) (q (q (w 0xa7c33a815f0a1e 0x18ee0f28de51412 0x2d4a31fc6f50e49 0x7420686578486) (w 0x146433c45f18be2 0x19f63f68aee8cb7 0x18aa34ac5170e51 0x1fbc4be46e183ba)) (q (w 0x1ebe2da8b6a8dd7 0x26523dac5b51b01 0x1f0e1b687b78dd6 0x1fbc53147c58be2) (w 0x1f263f789b88f8f 0x264a3edc3d70825 0x1f9e2f887e586da 0x2542400cb8d1c81))))) (q (q (q (q (w 0x1f143f3481385f6 0x1e3c3c98a588f8b 0x2c445ff89508fcf 0x208e3f78ad6903f) (w 0x29ea413c36d1311 0x1fd457848298fda 0x20c628787149057 0x1f12419c36d1329)) (q (w 0x12122f8c5f106d2 0x2254465868b0042 0x23a447283a7073a 0x1da45cc854b0c6e) (w 0x114243402185f6 0xe76400888e808b 0x1da45c68b4104f5 0x2384465804484f7))) (q (q (w 0x11613f845b11de 0xc7c19083a70419 0x121e2f581a4874f 0x15242b5802b09c1) (w 0x2ff472083210a96 0x223c4498b8d1682 0xbec3b485290672 0x1f163ef8af889c3)) (q (w 0x26e2a5809b0a91 0x1f7e30186131289 0x19d459485050905 0x232c4da86170992) (w 0x152c31b88e50752 0x2512400cad30ed2 0x31d43398d3f0c06 0x238241ccaad1652)))) (q (q (q (w 0x2a42230c22d08c2 0x2ca463a483b85f6 0x251241ecad3155a 0x262420cd3f0c86) (w 0x34346a5409987b2 0x274425584bb046a 0x2a5431c863d0c6a 0xf660f2861715de)) (q (w 0x211e31e863b13a1 0x36f40228cdf07b1 0x185c33a85050ac2 0x297c17d862903ca) (w 0x26d454a852906aa 0x139c2f8899101be 0x7943398b29003a 0x139c06f89b50c2e))) (q (q (w 0x7456989910be2 0xf8427040458c52 0x2bbc1ecc7930c6a 0x138654a87c1171e) (w 0x212600e8b8f1321 0x2644273804509c1 0x3432022c01d0be2 0x138611a8d4b0a32)) (q (w 0x18ea425c01d171d 0x34c06f89b50c2e 0x44c4e881070c52 0x17c44c88ad31096) (w 0x18ee00e804509ce 0x2b4c4c881dd1071 0x239c24485489073 0x203442a83a71112))))))) (q (q (q (q (q (q (w 0x200421a88390872 0x4344e881dd0c76 0x212c17d8113022a 0x14a431480450ac6) (w 0x2a5427387690486 0x7456985f11322 0x352c3a98382808b 0xf8457743a78ee6)) (q (w 0x122617d87930f8a 0x352c39487bb05a9 0x282436886f109c2 0x20e441e88408c77) (w 0x26440ee8aad1652 0x275c720480195a6 0x185c4da80df1073 0x18ec420c7690bd2))) (q (q (w 0x44c4e8884b83ba 0x11442482fb0912 0x17c44c884e70a52 0x90c5a9801d15a6) (w 0x2592022c7f5003a 0xf061e0838905aa 0xf044fc82d50e39 0x2bba1e0c6d10de2)) (q (w 0x90c5a9801d008a 0x5741404045803a 0x143c28c84a88913 0xe9c4d3842b0f72) (w 0x9343e9471d9a96 0x9363b986fd087e 0x25ea136c28904d9 0xe241fd484986da)))) (q (q (q (w 0x25bc4c587950466 0x114c36d836d12ea 0x15142b58d990bd2 0x223c4498b4117fa) (w 0x1dac3b485291076 0xd5c42480df0f16 0x6341e8805e8467 0x1ee40af87d71a82)) (q (w 0x75c11a8dd119f2 0x26244b789710c2e 0x337c25584bb06da 0x1dac1198107022a) (w 0x18a445280df01a6 0x212431a86390c7a 0x139c31785f106ae 0x225441d405f808a))) (q (q (w 0xe1c13f811511e6 0x3643c5852900be 0x212431a8639114a 0x17e02284e706ae) (w 0x26244b784c912e1 0x7402f8b2906da 0x139c06f80450be2 0x17e31e862f0c52)) (q (w 0x10420c6c5b90ced 0x2b12119c61712ea 0x315c25f869303f6 0x25545fb85450906) (w 0x22545a088cb1232 0x23cc47688ef17fa 0x262c22c84e31822 0x1f043b485290466))))) (q (q (q (q (w 0xdb44b78989114a 0x1e2c17d805f07c2 0x17c402283571092 0x1f0423184e701be) (w 0x262406f896f0c2e 0x139c2f8804506da 0x7ec3d7898283f7 0x25bc4b8861703ae)) (q (w 0x1f14089836d1312 0xd5c42482fb07c2 0x37c3c580450be2 0x17e3fa805f09ce) (w 0x8645283870041 0xf6408a810d0ac6 0x139c29486390c6a 0x229402f85f10f82))) (q (q (w 0x1fa43498bf683f7 0x1ec444a8955119e 0x8447988ed17fa 0x8ce22c84e31822) (w 0x21221ecc36d0089 0x7ee022835703f6 0x152421a85e90185 0xd5c02b44118a96)) (q (w 0xea45de83fa88c7 0xe1c22986370736 0xbec4c489750042 0x2f1c21c81fc8043) (w 0x33e22b1c7690c6e 0x185c0eb8b93046a 0x158c1cd83a912de 0x23da2e3c5c70f62)))) (q (q (q (w 0x15242ff802b1006 0x2d0472083210a96 0x304447988ed1036 0x171c01084a108aa) (w 0x1da4294898b0f2a 0x17c2f8876b0f82 0x45402286db1312 0x1e2c17d87c5021a)) (q (w 0x139c1f08cbb12e2 0x1f1408a810d0466 0xd5c42482fb07c2 0x1e2c27387690a52) (w 0xf64022846300be 0x20e44b7402183f6 0x19bc4b881d70bd2 0x14a4314863d0f6a))) (q (q (w 0xe0a015c51f0ed2 0x23b20fdc9eb04be 0x114c608823384f6 0x1f1408a810d03f6) (w 0xbec1f0874d0056 0x260c42486db0f4e 0x14a41ab89891652 0x1e2c3b584e7003a)) (q (w 0x17c4022846300be 0x16fa010c02107b2 0x1fd4010405f86da 0xf661b6898a8043) (w 0x26e222ac3571091 0x84419446381be 0x56c6a44021808a 0x1e8432b40cd819a)))))) (q (q (q (q (q (w 0x72e30f81ca82b7 0x3aba250c1ff0705 0x305c2b444e78416 0x118608a84608b8f) (w 0x1f6448a83a50ac9 0x2fca1d2c78b15fa 0x220c3d887d9034a 0x14a418f86370ac6)) (q (w 0x152a2b1c78b0ed2 0x239c5f98549090e 0x14a444188890fb2 0x225401484e6890f) (w 0x1592014c8e911be 0x1ecc0d2873f17fa 0x15242a583b70bd6 0x21ec44c8029180e))) (q (q (w 0xa24105880f1006 0x4542b184870642 0x18bc3c58769021a 0xc82144c52905f6) (w 0x23cc40d831f04da 0x2be42fa83eb07de 0x1da41448c650f8a 0x9b631782fb0f16)) (q (w 0xc8410581fd0051 0xbec474881b063e 0x17a41e583fa8053 0x301c2a4845312de) (w 0x22243ec88e717e6 0x25d43b485291106 0x82c38341fd9316 0x4540fe83210052)))) (q (q (q (w 0x1da44528529021a 0x2ca45a982fb0f16 0x1dac4c186c90f4e 0x1e841b5898b0f2a) (w 0x10d43a9868683fb 0xc842a587d7040e 0x25bc40d8b410796 0x17a42fa88f311da)) (q (w 0x14a40fe8c6515f2 0x18bc17d878b0ed2 0x260c36487a71652 0xdac4c587950ed6) (w 0xc5c0d941fd8f42 0x182c37f84fd019a 0x25d43eb87d51c42 0xa5a144c1d50796))) (q (q (w 0x108416482979c42 0x37c41eb8c5d09be 0x254c5f987e908a6 0xa243d488cf11da) (w 0x21ec605867f0e02 0x4544b88cdf03aa 0x15842a081070226 0x1e2c3b488a50a52)) (q (w 0x18bc4ba82fb065a 0x260c36487a71652 0x1e844c587950ed6 0xa441e580d901c2) (w 0x315414b42898622 0x10846058c5d0586 0xfc410e897103aa 0xa243e285c707ae))))) (q (q (q (q (w 0x18bc0fe82910796 0x1b243d38b290b6a 0x1dac29485411306 0x1e8417d878b0622) (w 0xdac4c5879512ea 0x19542df80c883fb 0x11f43ca85610a82 0x1c4c3d286a68513)) (q (w 0xa0467c82c503ee 0x1d4c3dc87bb09b6 0x185c2ef8e35032a 0xa244c481e91cfa) (w 0x1dac06982910796 0x262c3ca89750622 0x1a9a144c1fd06d6 0x33e41408713058a))) (q (q (w 0x1bfc37e87b90f76 0x1dac0f48e7d0bbe 0x19fc35e879512ea 0x1bf426f8cf8852f) (w 0x1f5c2b683870f72 0x15242a585e90bde 0xb163b488a50052 0xede112845b11c1)) (q (w 0x6841bf83ef0a9d 0x31419c8385063e 0x23a446f88951036 0x1da4294854918ca) (w 0x2382062c2fb0f16 0x1a9c352821d08a6 0xa043898cf886ff 0x1ee43dd86ff0dfa)))) (q (q (q (w 0x3142f487d70ada 0x1dac14b896f058a 0xdfc1db89750f16 0x262c3ca86bd0cfe) (w 0x317214bc52905f6 0xc7c16488830222 0xdfc14b839b078e 0x1e544ba878b0ed2)) (q (w 0x14a417d867f0d7a 0x13bc33a41119316 0x34a472e829789ee 0x1a1c37f821b0012) (w 0x152c2f484351012 0x45401480470a92 0x1e9c088810d0226 0x9b44c486bd0cfe))) (q (q (w 0x262c3ca81fd0512 0x56c3b587c10a52 0x1e2c3b48311114a 0xdac3d08b53065a) (w 0x33401c818a8223 0x1a1c3e686ff0436 0x336305876b1012 0x3340fec7531bdd)) (q (w 0x1e845a183cb086a 0x21c18e40cd83aa 0x206c72883eb09ce 0x21e17d889510ca) (w 0x17a42a28ce90199 0xc4429485610a82 0x23a435683cb0ed2 0x171c0898971010e)))))))) (q (q (q (q (q (q (q (w 0x89c19687c10c5e 0xc4414880df01a6 0x200c44c87690f16 0xbec23088a501c2) (w 0x2622066c0d90a52 0x2d0c0668b291782 0x1dac3d082910796 0x239c01140cd8622)) (q (w 0x94412988890166 0x39441f584e70642 0x229413d888f10c2 0x8e11382fb0ed2) (w 0x2ca44c4804702e5 0x18a4317863d1682 0x4346d385c7111e 0x1da43d080cd0046))) (q (q (w 0x14a417d84610f16 0x2cd44c440b3844e 0x226404388f317e6 0x37c07082911006) (w 0x1da418888a50f82 0x238408684610f16 0x14a422c822705f6 0x15242f486ac819b)) (q (w 0x11641d288df019a 0x2d4c1b581110166 0xc440ad87a10a52 0x1b2461f40b38ed2) (w 0x16423b40cd8f2a 0x31744e284f917b2 0x1f1410e83d707e2 0x1e2c29485610b8e)))) (q (q (q (w 0x13f428084068223 0x72c35641738e26 0x44408989c502e6 0x302c3d3813d028a) (w 0xc4432a862f0d7a 0x1e540ad82fb065a 0x268c3b58a71019a 0x16e4064411181be)) (q (w 0x1e5408880c994de 0x322088c76b14e2 0x334534879504da 0x1dac3e0811114e2) (w 0x30da064c15b142e 0x1e9c4818a7d0ea2 0x524369806b00e2 0x29a42a285bb086a))) (q (q (w 0x23cc4458af31432 0x21c4e2815511d2 0x18bc2e381070226 0x25f43c587690622) (w 0x268c66f80d3044e 0x384401889901be 0xbec50b8461114a 0x29a2066c0d90a52)) (q (w 0x30445f484590a2a 0x21c4e288f30c86 0x19e431485c70226 0x2e842dc867303ee) (w 0x22640668a6f116a 0x38406c89a31006 0x1da43b587c101be 0x14a417d84610f16))))) (q (q (q (q (w 0x22944be80c9044e 0x21e0ad80b3142e 0xc7c5f8839b1b45 0x434011848708b2) (w 0x1da4452862f0b8e 0x14a417d84610f16 0x5bc14540cd844e 0x2ff418f85490a96)) (q (w 0x18d45c68b411016 0x369c2e3888f1126 0x1da42948003021a 0x2fa2001c2fb0f16) (w 0x31ec33981f70c86 0x15240ee839b0bd2 0x220c46f89c5063e 0x8c22c83a518a2))) (q (q (w 0x33453785b90006 0x3242308227010e 0xbec059897d142e 0x22940ad87c10a52) (w 0x25ea001c78b0ed2 0x141c653402386a6 0x2ce1b58022810f 0xd6452540c98006)) (q (w 0x324088c97d019b 0xdac4ca80038006 0x25e2001c00314f6 0xc064c36b06be) (w 0x55462c8a3082ab 0x375c69440038006 0x320c176872882ab 0x19fc40486830922)))) (q (q (q (w 0x56e364876b0de2 0x35ac3418613151d 0x5be33f86f10d5a 0x36520b9c6c91a31) (w 0x10941c342898b6a 0x1a0c1e48c828517 0xb163788def1012 0xb2631e83f10f89)) (q (w 0xdfe1af8353145d 0x26321c2c81b0635 0x1e3c34c43fb86d6 0xfee1fd8a72880f) (w 0x1da40b140038006 0x109638686a882c7 0x1ca20adc15b1315 0x35f4404843b0922))) (q (q (w 0xa441e586f113f2 0x15043d385bf06be 0xdac4ba86550ac2 0x56a243c6b10ed6) (w 0x15043d385bf06be 0xdac1b486550ac2 0x56e00186b10ed6 0xfac40d84e70641)) (q (w 0x223c2a48e5111d2 0x434356827b0bd2 0x56c11384610b8e 0x25dc4bd82fb090e) (w 0x15c1b4835f0a52 0x1e9c2df847d06a6 0xdac32a85610a82 0x1e2c00186b10ed6)))))) (q (q (q (q (q (w 0xd7c4bc87690c5e 0x56e1b5899506d6 0x37c38681cb1345 0x29c41368c0b0d5a) (w 0x16ec5258a690d6e 0x1e9c1b68b5306b2 0x1ac43b587a10f82 0x56c4be8a650006)) (q (w 0x31645188a7b0622 0x11f40b7415b82b6 0x1e8459489891316 0x1e9c2a086b10ed6) (w 0x56c1b5836906be 0x5be00186b10ed6 0x5bc59486b716a5 0x1dac0ad87a70f42))) (q (q (w 0x25f20b7c0030d62 0x1e9c0b78a6f0b72 0xc358876b02b6 0xd7c1b482c482b7) (w 0x1d343a586b10ed6 0xf241e28c8282df 0x1bc46f788090d06 0x72e3a6874b0ed6)) (q (w 0x5be0ad816f0005 0x111c162c2990435 0x1bc46f788090d06 0xdb41b286b714d2) (w 0x1ac43b587a116a6 0x29c44be874d0e96 0x56c0b780030f2a 0x1c34393400387f6)))) (q (q (q (w 0x251468a843b02b7 0x5be50487b90f76 0x3ca243c70d0e3d 0x1a0c21f8c8302de) (w 0x19fc3b986f10d02 0xd7455680f38d7e 0x744c8804515b6 0x2804724416f8006)) (q (w 0x19fc3b986f10d76 0x11f413680df136a 0x1f042a08aef02de 0x1145148adb114a) (w 0xd4452f835d148a 0x5be001801d1322 0x6aa136c1130591 0x10464184510792))) (q (q (w 0x1bc435d86810d06 0x366a164c67f0ee6 0x192409e81430236 0x251421082c103ee) (w 0x1ee43dd83170502 0x39f43eb86fd0dfe 0x1dcc50483cb0c2e 0x21e40b1411b83de)) (q (w 0x1f5c0d087a910d6 0xfac1f785e91036 0x1f1463288f311da 0xbec3b485290ad2) (w 0x314014454f81be 0xedc06f87691616 0x1082062c52905f6 0xc5c14081b50582))))) (q (q (q (q (w 0x367437f87bb027a 0x3142f4856d0fae 0x7bc3b9854f0c52 0x1f5c26f8262818b) (w 0x17a42f783870ada 0x43401485490a96 0x282429480c5022a 0x26d406f87730ed2)) (q (w 0xbec13689d10236 0xd4452f85611b7a 0x2be2062c35d148a 0x3042131c3390fc6) (w 0x4340d283870c72 0x9fc2a485ef04c6 0x222457e87d911ce 0xe6c31b831f1106))) (q (q (w 0x46c4da80df018a 0x2bbc13689d11002 0x2294294816f15a6 0x15846de80451452) (w 0xd7452282fb0ed2 0x744c8835114be 0xbec13640458006 0x46e15f86a8818b)) (q (w 0x2ab418880f315b5 0x3ce001899106ce 0x1dcc340837b0d0d 0xd440628a5e82df) (w 0xd9c16441a58f16 0xc2a0847d1322 0xc56d80f30622 0x98e1ae899081e7)))) (q (q (q (w 0x9b622382190d0d 0xc07982631489 0x9fe0d5845081e7 0x1c3425442c18432) (w 0xbb46f787210f72 0x1a0421f8c830792 0x1dcc33f86f10d06 0xf1c210437b8d62)) (q (w 0xf745df870f062e 0x1fc44c480470a3e 0x1e145a480c512e2 0xe1e178824312ea) (w 0xe1a2a7c7850189 0x262c4c1837b0d62 0x265402280f30622 0x12a4286872886f7))) (q (q (w 0x1a043dc843b087e 0x37bc4fc83878d06 0x1ac43b9867f0de2 0x180c69f84b88ac7) (w 0x26f42db8d830c26 0x314023856313f6 0x1bc424345638f0a 0x147c30986030162)) (q (w 0x158c52b81ef1b06 0xdec3f883510d62 0x11407983110592 0x1c3c5d845638a82) (w 0x1ac45d845eb878e 0x360c3e88d7a8be3 0x17c438783c713f6 0x158c20e841b0fe2))))))) (q (q (q (q (q (q (w 0xc44164837b0d62 0x158e2a0804501e6 0x30922f8c9f90875 0x7fc10285ff8ee6) (w 0xd9c2b146578d62 0x1d4c1c3456386f6 0x1bc43b98def13f2 0x35ec3f88acc870f)) (q (w 0x1bc41c383bd0876 0x158c55389ff0d62 0xe1a2b1c0f3008a 0x1a4e35882c90cae) (w 0x195c383c43b0bd5 0x1a4e34983bd0d62 0x1a4a39fc3871561 0x2b7c188854106ce))) (q (q (w 0xdee022837b0ac6 0x1a0c34082c1146d 0x1dcc33f86f1070e 0x11435885410cae) (w 0x2774383456386f6 0x1ac42b183bd078a 0x25d22b1c37b008a 0x1ac41c3469386ce)) (q (w 0x2a9c51f83c513fe 0xdee1bd80450ac6 0xb022b1c6b10e7d 0xb243418681078a) (w 0x2d7c3b9867f0de2 0x9fc34042c18d62 0x19fc1c186f1042a 0x1ac42a0827f8ee6)))) (q (q (q (w 0x1e961b3898a8e7f 0x150423e82c10e7e 0xbc434985ea8e7f 0xb0439f87a50bd7) (w 0x1ac42a0837b08fa 0xe1a022c0f3008a 0x2b8400e86b11406 0x3ce0228aa90006)) (q (w 0x280c07983bd0e0d 0x2b8400e86b115b2 0x9fa079c003008a 0x11f435c8a270bd6) (w 0x2b6400e86b101e6 0xc2a0804515c2 0x2ab45048386808b 0x3ce0018aad0d9e))) (q (q (w 0x9fe4ba83871305 0xd9c50e89d9070d 0x1ad400e86b104fe 0x3ce02280f3003a) (w 0x301c089880113a1 0x222457e88e70676 0x89c17d831f1106 0x1e3c294835114be)) (q (w 0x2d4c3b480df1322 0xf2c4da839b008a 0xc07983c5148a 0xb065a7896e84ff) (w 0x28721bdce2b1305 0x17a41bd836704ca 0xc7c44488e70a92 0xbec16080df0fe2))))) (q (q (q (q (w 0xe6c20e841b1692 0x38a451142658ec2 0x14a4132437b943a 0x1ad435880f30796) (w 0x996022827f003a 0x18a4057836706f5 0x2564439845f1822 0x17a42fd85ef0ffe)) (q (w 0x1f6437188e70a92 0x24ac18f88831112 0x2d2416082fb01be 0x15842a0841d0836) (w 0x229400187c10a52 0x3cc1e5839b0f1e 0x7435a86b10ec2 0x2be132804504fe))) (q (q (w 0x1fe0bf808100fd 0xf140578b1f12f1 0x9fc00e86b501e6 0x52c2ea4081808a) (w 0x12ac4478afb0c6a 0x138c5fa89b50d12 0x37c66f8435086e 0x15141eb831701a6)) (q (w 0x1d4c3d484211616 0x2dcc6f7843b0bd2 0x237c3b986f113f2 0xbec1d281db08c2) (w 0x69452f89d1044e 0x11643c7852906a2 0x1adc3b48a0915c2 0x1144528b5315de)))) (q (q (q (w 0x2be00189910102 0x2bc079c35d1489 0x2bba057c0031322 0xbec18f8883074a) (w 0x14a435b835114be 0x29143b480df08b2 0xf2c1e289b516a6 0x20402280af0736)) (q (w 0x72057c0031322 0x11404080af0d66 0x20650485f0808b 0xcea057c6cf070d) (w 0x696397872b1b7e 0x2a92132c51f1951 0xc5c16c427f815e 0x3c00a88d88583))) (q (q (w 0x1dcc250437b8032 0xe1449d4387840a 0x117e3248dec870b 0x1286390870f078d) (w 0x1c843dc870d17d1 0xa6414981ab1bde 0x19fc3418e550d02 0x1ad453887730de2)) (q (w 0x1b82255c6b10486 0x1fc45348a6f16b2 0x25f400e84ab142e 0x29dc518854f138a) (w 0x10922a7c0450006 0x184c5f4442588ce 0x153c5a445d58c06 0xc53b801d0956)))))) (q (q (q (q (q (w 0x12044d3454f808a 0x85422884cb09a2 0x1dcc33f83830d02 0x11f43598a710de2) (w 0x12ac50b86b113ca 0x12ac2a78a7a8957 0x15040018a77003a 0x14340ad44ab808a)) (q (w 0x1c3c286871e82b7 0x27e43dc828117d2 0x153e37889e51bde 0x1c7c390848b0235) (w 0x10fc2a783db0e1e 0x29c433f8db10d02 0x279435c86b514d2 0x46e37887770d62))) (q (q (w 0x1ca4671849304c1 0x1acc1708a690e42 0x37bc53883db077e 0x9ac34187530cfe) (w 0x1bc408d8a170426 0x29dc00e86b113ca 0x12ac3bb8003008a 0x1163868c328007)) (q (w 0xdba08dc70d1b6d 0x1c7a130c7a7164a 0xa4c394426b8e22 0x395434184910927) (w 0x1b3433f8d6b0957 0x19fc6b58bc91a36 0xa64341454f8d9a 0x1d2c3a68def1caa)))) (q (q (q (w 0x17ae36686f10ee6 0xc3fa83591329 0x1b3425588088dc3 0x1e9c3708b288957) (w 0x1b8636687730bd6 0x16ec371c7f51561 0x1034370826106de 0x1dcc2f587a70006)) (q (w 0x124c34146e18d9a 0x13b400144939caa 0x395414986828e0f 0xddc5938ca48e7f) (w 0x1c5414a84fd05ee 0x1cfc3a9867f1bde 0x99428f871f0586 0x1b3c378877315a6))) (q (q (w 0x103438387a5955a 0x2742370c6e10006 0xd642df47a99506 0x39c22dfc7990f4e) (w 0x1ebe39d82ff05fa 0x1eec3d8cd050501 0x6ac54747e38ea6 0x37bc3a988090d06)) (q (w 0x1ffe36686f10ed6 0x202e00187f515bd 0xbec318828d022d 0xc7c579843505fe) (w 0x206c3ec88cb0d0a 0x237c47282070416 0x15245f38c7311d2 0x45e35b87690a52))))) (q (q (q (q (w 0x81c34e89990639 0x18c634086850cf6 0x1f6448a8af500d1 0x151447488df112a) (w 0x337c4928631086a 0x298c17d822708c2 0x1b342f486f10a52 0x15c3b4839b0ed6)) (q (w 0x1adc22c81170fea 0x16fc02b87e71016 0x1bc400185610caa 0xe6c3b586cd0bd2) (w 0x150423e87ff0f9e 0x3c28080b680d3 0x1a14228803b006a 0x2f9c14a82f7040e))) (q (q (w 0xa4413c871f0e52 0x180c30b86670cd2 0x15842df83590c26 0x1bc4001840d0a52) (w 0x17ac3b586cd0f4e 0x1ab42a087ff0f9e 0xe9446f40358ed2 0x18c421a854515ae)) (q (w 0x1adc22c82fb044e 0x1f9c2dc8acd14ae 0x1da4034803506de 0x17a4001840d0a52) (w 0x1e9c37886ad0a9e 0xe6c2f5876b0d9a 0x1a62a0847d0ffe 0x170205bc32d17a1)))) (q (q (q (w 0x1a405b836f0b72 0x103436685eb0f4e 0x1a63b586e10006 0x2a438f84f10361) (w 0x182c1c482230e22 0x26fc4ce81890c3e 0x1164511881f0ba2 0x5142dc813d05f6)) (q (w 0x1e9c50a8a2506de 0x17ac3ff80350a9e 0x276437886cd0d5a 0x15043b580691426) (w 0x11f4001840d0a52 0x1c1c56940358dc2 0x1a6208bc03500d3 0xa3456d893f0e0a))) (q (q (w 0x1a0c21a86b10d76 0x68418d82070d12 0x239440d89151196 0xea42a488e911be) (w 0x2dfc39d89b501be 0x17a4420861715de 0x14a46f78b730ea6 0xc3b48a9515c2)) (q (w 0x2b120c4c6f10ee6 0x159458585cf0c72 0x220c44487d911ce 0x14a421a84370186) (w 0x30e32a87690f82 0x18c40d81d9127d 0x30c2a5830f11d2 0x30e00187690a52))))))))) (q (q (q (q (q (q (q (q (w 0x138411a84dd1289 0x86c00580391606 0x352c3dc86f11946 0x18a442341d98c2e) (w 0x11646cc8565020e 0x23f404e8508846b 0x337c03384bf11ba 0x151414684850906)) (q (w 0x23b44778b411196 0x7940ec8435046a 0x116406180d31322 0x395435886bb15b6) (w 0xa9c5778b7f0ea6 0x185c1e883891a96 0x2b843e0852902d6 0x1dcc3b48a09152a))) (q (q (w 0x6241cd86550de2 0xd45228a29022e 0x1aec6b4409d8dc2 0x1adc22c8e708187) (w 0x82c48a80c315b6 0x2f9c46f82070412 0x152439d82ff05fa 0x14a42f488410f9e)) (q (w 0xc3b48a9515c2 0x5ae0c486f10ee6 0x1a7418780650451 0x245c39d82ff05fa) (w 0x1ac4505863708b2 0x30c341843515b6 0xf4c14182991946 0x5ac6a587530f76)))) (q (q (q (w 0x2a54570840d0a52 0x1bc43b980030ed2 0x26d406f81890736 0x45c04e8b7f148a) (w 0xd637080351452 0x19ba032c79502e5 0xf3a04ec50b0c92 0x187c3e941178f76)) (q (w 0x9ec447416b8dfa 0x1f4c3a98e5482e7 0x7663fa80028313 0x8a6144879906dd) (w 0x19e211acbff0ad1 0x15b213dc5b903ca 0x45e1c487d7022e 0xf4a146c78f19a1))) (q (q (w 0xed446442fd8716 0xbec72042ff8dfe 0xe2630b8116861f 0x34321c5c2090639) (w 0x2ca441e87d703ee 0x2b4c4c881e50c2e 0x33c2f1853e876b 0xc345fd8399019f)) (q (w 0xf3e03182548733 0x3921dbc115076d 0x16746b740e581e2 0x12fe2cd8b2c87a3) (w 0x1392270c5951cbd 0x1b1421244e58d9e 0x14063c98da6884b 0xaa2284c7631c5d))))) (q (q (q (q (w 0x1dac2ef42a983da 0xa263b682888a9f 0x20ea1c1c7730705 0x1dec13645658f1a) (w 0x16fe3b185e484db 0x46a2e0c79d1a09 0x1dcc0b5411b8d8a 0x173e2148a8682d7)) (q (w 0x33522e8c6b51929 0x1e4472845df8ec6 0x109e2138df08bc7 0x18aa2f2c7910241) (w 0x1dcc1c4460b8b6e 0x187e3b48c1a8713 0x1ba2315c78f14e9 0x4405346318f26))) (q (q (w 0x47e3b3811e814f 0x138a1fec11507f9 0x1e2c06244e38f12 0x6963c881a4818b) (w 0x2faa0e9c1d3053d 0x1e3c6b2429f8456 0x171e3c985c68d33 0x12aa370c7930f89)) (q (w 0x1e4407744ab8eda 0x1be3c9806e81df 0x29a014c78d0051 0x1e4414f40a7896a) (w 0x1963b58064853f 0xd4374c3651329 0x1f161b289768e0f 0x1d343f3c6f11c2d)))) (q (q (q (w 0x2622405c2890e96 0x180c337481f8fea 0x2ca470c48398c86 0xc3b586d90fea) (w 0x34fa41dc0350e0e 0xd944c1483d83ba 0x30a41dc0351076 0x210637887ff064e)) (q (w 0x211e23e876b0a82 0x245a424c31117a1 0x352c34e85e9102a 0x1adc3a9867b086a) (w 0x1a0c342822708b2 0x1ffc1b283271316 0x150442386cd0de2 0x212423e878b0ed6))) (q (q (w 0xd4383883b0f8a 0x1c9a3e2c8330e0f 0x1c1a40ac50d0e22 0x5cc5fa483b88aa) (w 0x4341198c110d1e 0x8419680570dc2 0xc17d8461131a 0x1941ec802b0a52)) (q (w 0x1e2c1b689831312 0x76400182fb07c2 0x1f1441d81d91652 0xdb44bc402b8e0e) (w 0x1c1c1b187070056 0x131c17087288057 0x10ac2f48b0a82e7 0x18dc444843511ce)))))) (q (q (q (q (q (w 0x1da43ff839b063e 0x14a42a0897905f6 0xac22a836d08fa 0xae38383630e0e) (w 0x10343b585eb04c1 0xf5c2f1423386b2 0x2654598823284c3 0x8ce01585810b06)) (q (w 0x1b4c1ecc76b1791 0x1f5c21a8dda88c3 0x1dac3d3874b1ac6 0xc7c190839b040e) (w 0x178c4478b8d1682 0xf8417d8461159a 0x1da41ac86d314ae 0x288c5528a3d1312))) (q (q (w 0x16042c1857f0a52 0x7dc63a84bc88c3 0x12f630b81d70992 0x1e9a114c2291305) (w 0x15fc3b584c78bd6 0x18de369802b0993 0x153c63d87b906f5 0x2c741cd81e503ee)) (q (w 0x2e34720831f1352 0x382c55385e3111e 0x29443b482fb07c2 0xd6431b8a1d146e) (w 0x103411984610452 0x16042c1857f0ed6 0xdac53742298056 0x72c14442339312)))) (q (q (q (w 0x8cc4c1897d1686 0xac2c185810452 0x8ce36984c88397 0x72c119836b14d1) (w 0x72e01585830452 0x260c3b58b431015 0x16044c485830453 0x72c1b281cb0056)) (q (w 0xb4c0dc84128397 0x13dc45483dd0f6a 0x390467c8b8d09f2 0x25bc30186130752) (w 0xbec3b5854f0fae 0x1f4404e423388aa 0x2edc70e871f19f2 0x25c425e883904f2))) (q (q (w 0x7ec119839b1506 0xda403287690a3e 0xf843d3874d0e96 0x11543b586df132a) (w 0x25e44c1898916a6 0xac2c085830afe 0x72c1b681cb0486 0x842015c1cb06c6)) (q (w 0xac4c8409d8c86 0x84601a83550397 0x212c119c02b00d1 0x14a41088a5f05f6) (w 0xc01a81cb148a 0x2e3c0e542118056 0x274457780c5006a 0x8460158a450422))))) (q (q (q (q (w 0xbec1ef81130dc1 0x13263678b4488c3 0x37bc14087531b61 0x1c7c16183db13f2) (w 0x99437886cf0a9f 0xac504851f0c6f 0x72a347c2330422 0xac52f82110696)) (q (w 0x1454285800e8dc3 0x1c7c38783da8e0f 0x86422885190356 0x1aec33f80c30d02) (w 0x237a3e2c6f10eee 0xa2a405c8e91cc6 0x4342a585490bde 0xff427188f11016))) (q (q (w 0x2b6c22c86b7044e 0x123c3e28a29136a 0x2b84294854106c2 0xf845bf82111412) (w 0x2ab457780030dc2 0xac0e582330d1e 0x20ee68e869c9073 0x116435b8227066e)) (q (w 0xd843e28a2915b6 0x72c41c872f0e56 0x2dfc1088a090a82 0x2bbc00186e107c2) (w 0x8cc015868f155a 0x846145854a8397 0x160c2c0840d0f49 0x8fa119c02b0396)))) (q (q (q (w 0x1b14212815b057e 0x2ec27f87de8a97 0x1d40f68ca50326 0x147c16982dd12d2) (w 0x153e2a782648d1f 0x282428f86370465 0x160c556858115a6 0x152a119c02b0396)) (q (w 0xe6c0574637925a 0xd4452f83f114fe 0x26445778aad1412 0x8cc53b880113a2) (w 0xac0e585830b02 0xf1405746e18ed2 0x8cc53b86e1148a 0x72c2c18aad1412))) (q (q (w 0xed44da42338056 0x20043d4839b0752 0xd5452f87730ed2 0x26442c085830466) (w 0x2d4c0158a450396 0x26441b082330486 0x2622015c2330056 0x207c4ca41cb8b02)) (q (w 0xed60e580030467 0x131a370c3650069 0xd942dd876b0db2 0x160c55247a5876a) (w 0xed43d286e10b02 0x2bbc2c081d8876b 0x37aa0ecc3b515a6 0x1e4c31e8113046a))))))) (q (q (q (q (q (q (w 0x89c35b8caa846b 0x199c1358cf8876b 0x1e9c6a586030c26 0xc9c341874d0ea6) (w 0x1bc43ff86cd07b6 0x25d4114847d0ed6 0xd9401a81d90a82 0x37c51b46e1806a)) (q (w 0x118c52447a59352 0x20e630b86ac8f53 0x20e43d285eb0511 0x1b840ec802b0b06) (w 0x1e941b282288f4b 0x8a60ec86e10b06 0x19e433985190139 0x229c0b681a28dc3))) (q (q (w 0x6f44498afd108a 0x15bc04b842682db 0x210c3ec8969034e 0x104c6c188a703da) (w 0x21ac31b83ad0fbe 0x87c180880715b6 0x37ac4a88225044e 0x2b840de868f02da)) (q (w 0x18f45568a29152a 0x25e1f88113065a 0x5b60eb809d0ce9 0x33920d1c2291321) (w 0x23cc47788951232 0x1cac41d8bd4875b 0xa3431a82a30e5e 0x138c1fe880b075a)))) (q (q (q (w 0xd2c52f83e1044e 0x26d435b845915de 0x1f142478adb1a66 0xac2948541006a) (w 0x28a45048a9515c2 0x20042c1800308fa 0x68c11481d90caa 0x19e428f8aac8547)) (q (w 0x79401a857f0b06 0x291406f89b50c2e 0x8a40d181d90056 0x25c1a58a5e806b) (w 0x123c4da8655164e 0x8d204bcb7f15de 0x2b6c1a58a5f044e 0x2bbc04b847d0f8a))) (q (q (w 0x123c4da80dd01ae 0x76401585290a82 0x27440d18a291412 0xc01a82290546) (w 0xf6c0578a76846b 0x37406b82c3012e 0x99428f89b50e3e 0x14a4378848f0d9e)) (q (w 0x68c50481d90056 0x2ab401a82a313a2 0xd611482350b06 0x262401a82431739) (w 0x26540628970812f 0x25e414885b5097a 0xe2437881728347 0x1ac41ab897b0346))))) (q (q (q (q (w 0x185c4ba898d0042 0xd42a08003012e 0x7ea010c02b0522 0x25444498bfd07ee) (w 0x1d344ca863d0226 0x1e9c3c982fb12e2 0x11545a986df097a 0x160c0e589791306)) (q (w 0x14a414880210afe 0x1dac01a82430056 0xd41b1803506da 0x18ea034c0690043) (w 0x3144e8861703ca 0x2e3c03480df136a 0x840158991006a 0x84522802115de))) (q (q (w 0x90c59d899080d3 0x1a60348021006a 0x2d7406f822f1369 0x160456982430056) (w 0x1a44c88583155a 0xa010c0350042 0xae010858503a2 0xd651186b51599)) (q (w 0x161400187f30055 0x1f8c3f3402b8042 0x1ddc3ce867f1b62 0x28b435a8ade80d3) (w 0x2d7c28f854e812f 0x1ac432b86f100d2 0x10341ba8377003a 0x843d085850006)))) (q (q (q (w 0x9940e840698056 0xc51686b91562 0x74358873f0b0a 0x1dcc378867f0042) (w 0x1614001834b0fe6 0x1142034c02100d2 0x1c8c0b9c48b0996 0x574352823b182a)) (q (w 0x1d2c3dd82810e1e 0xdc46d883271bde 0x30c340804100d2 0x1ac43d085410cfe) (w 0x195c2c28003081a 0x1bc43b98021003a 0xc3f9809680d3 0x8400e80690b0a))) (q (q (w 0x5762858d1680d3 0x19fc06182991ca9 0x1bc430b84808347 0x147c24341d1870e) (w 0x180c30984510952 0x85401581d10e3a 0x150433f80c30d02 0xc206801d0d62)) (q (w 0x1dcc03480210b0a 0x99c4ca41d18de2 0x99438f82e1176e 0x1acc3788ab10a3e) (w 0x1a40e8802b15be 0x1fcc010801d0d62 0xe01085850006 0x1ddc1ed8a9f0501)))))) (q (q (q (q (q (w 0x64007843283a3 0x37bc16d81d9802a 0xe0c30186130ea6 0xac1098387074e) (w 0x2ad2001c0690006 0x1f4a015cabb00ca 0x1bc425540658f72 0x2e1a114c67f1b4a)) (q (w 0x37ea11ac0eb0a6e 0x1124689423b8c3a 0x1a0439f872113fa 0x99e33f86bb0de2) (w 0x30bc151c03d0aad 0x184c5d242db889e 0x1afc5ee43638c06 0x13c405d43758cfe))) (q (q (w 0x1a22050c0a1036a 0x2ee3ba86fd0892 0xe0e30386191289 0xe9e1d083af10dd) (w 0x10b21fbc5ab1c15 0x112425c80150032 0x82403743fd889e 0x1be196805705f6)) (q (w 0x2fd2213c5311cad 0x248a22ac3ef043e 0xff2240c0e901ea 0x45460c448783ee) (w 0x10c42168b0e8953 0x5400780190972 0x19e40fb89fd0a32 0xb02255c5ad0c1e)))) (q (q (q (w 0x1f5c2b687bb0df2 0x35406d880c8583 0x1dcc06144bd874e 0x153e2dc8e0a8a63) (w 0xe0a31bc58909d9 0xf240c4463b902a 0x1dd431d86f1015e 0x2bc1de843b078e)) (q (w 0x90c31dc6cf1412 0xc4431b8a7716a6 0x18de2c48587155a 0x28b2347c8950bc5) (w 0x2d4c5ce87f506da 0x26541b58a7a8e3b 0x1c7412185ea8e57 0x16243ba86d917c6))) (q (q (w 0x29a238ec6370622 0x1c744c1836b0dc6 0x2f1231bc5870c6e 0x1bc422186cf149a) (w 0x15fc55686e38eea 0x1624001899116e2 0x28c238ec6370b0e 0xd942de836b06ca)) (q (w 0x1cbe5cd897c8b7b 0x16f62de897906be 0x155231bc6370e3a 0x1c763ba86070a6a) (w 0x1c923d2c2271515 0x1a4c4ec480189e2 0x1f446b8865c8d27 0x18ec55648158bd2))))) (q (q (q (q (w 0x205e1888a29102e 0x1d546a548398226 0x26441b388389087 0x2bbc317863713a2) (w 0x13c40da483995b6 0x1f4438880a90e4a 0x17840b340a98706 0x10b405281b5035e)) (q (w 0x15546c5855901d2 0x6bc27f864e814b 0x29429a8e370366 0xd9c40b81070152) (w 0xc5c21d899103b6 0xf2c1e483bd078e 0x282432a87750ac2 0x26420b3caef0c5e))) (q (q (w 0xc441b945e186ce 0x1a62327c32d06e7 0x2ff431d8aad0d6e 0x178c44888931232) (w 0x76c040842107ae 0x178451482270c9e 0xc4431b883902ce 0x59e56d8aef0c5e)) (q (w 0x297c327c3511321 0xd4452f416782ce 0xc443ba8266902f 0x1aec0d142678bc2) (w 0x36c0d041a38de2 0x1c2448f8805105e 0x12439b87e90576 0x69c2b3856909d2)))) (q (q (q (w 0x2e344228bfd12ae 0x224c44a814d029e 0x44c5848da1111e 0xb02024c2fb07e2) (w 0x5363ba861d03aa 0x13c427780a71c8d 0x1f54392874b0ea6 0x108418b84010df2)) (q (w 0x17c4386835103b6 0x59e1338166834f 0x1e920e7c1cf0a11 0x1c4461942678226) (w 0xaee3038619102a 0x15a418f852719b5 0x99c02644e9960a 0x28b404b87a31262))) (q (q (w 0x1d8c31b8adf080a 0x1fc44ea85610c66 0x99e3638bb0809b 0xf1c21d870f0346) (w 0x28441888775077a 0x30722f0c04d0fe2 0x181c30c865d008a 0x1ae42b1465d8bd2)) (q (w 0x1fc435d865c8ac7 0x1fc450885f10c6e 0x19740df89b88cbb 0x241c5b9861d8c3a) (w 0x28b42b187a31272 0x275402685e1080a 0x1d8c31b85610c66 0x292026c7f11422)))))))) (q (q (q (q (q (w 0x41c4ca81db1086 0x18dc3b1877509d2 0xc5c1e583bd0736 0x28441e3804d0792) (w 0x1f6449d881b0fe2 0x144c39240a59262 0x30cc0e4871112da 0x181c30c87d10576)) (q (w 0x26e41e38637014a 0x28441de843b0796 0x29649c89070fe2 0x25b455884590879) (w 0x1c4439285130a1a 0x181c30c87d11866 0x16fc0698cd28393 0x7244ca835114c6))) (q (q (w 0x206c46680a50cb2 0x25c3d1893b1272 0x1014516876315be 0xef421d839b0c6e) (w 0x68c3f88a11078e 0x1fc420283110eea 0xf5c2f88420814b 0x76c1a88a630bc6)) (q (w 0x1e8c49d8895132a 0x28443b18adf012e 0x69c61941c9945a 0x181c30c89950577) (w 0x2940a681c916e6 0x1fc4508804d080a 0x2dfc31b877502ce 0x2bbc3fa8a76809b)))) (q (q (q (w 0x13602680a59cb6 0x18aa0b3ce4f14bd 0xfd449241c9844e 0x196431684830e16) (w 0x178c318862b0572 0x298c22c82270bca 0x18dc2d883511562 0x265448a87d9153a)) (q (w 0x24e444a8865119a 0x25c3d1893b1262 0x18dc56f8405145a 0x1fc43b18b7f009a) (w 0xc443ba81a28573 0x1584319861c87eb 0xfd45b987f113aa 0x2ac42ef8939120e))) (q (q (w 0x1fc451686370b62 0xae45bf804d132a 0xfd63f884050fe2 0xaea21ec3110345) (w 0x53416086070c32 0x28443ba81db087a 0xae41fa8405132a 0xd440b342b98fe2)) (q (w 0x17120b3c0031642 0x158451481670c76 0xd9c31783110caa 0x205a0b3c9d11322) (w 0x6fc1338a290092 0xf1c4da843b0e1e 0x2b8454a83cb077a 0x99e56d862f1412))))) (q (q (q (w 0x12631781bf0091 0x2a5402481f51369 0x59c133881715c2 0x2bbc2068b1513a2) (w 0x25a2024c99116fe 0x10d41fe80870142 0x352c3aa87b90aba 0x1adc113862b118e)) (q (w 0x2f5c0da40878eea 0x27e04f80a1035e 0x2a404381a315b5 0x10ec09e81470286) (w 0xf241de83c7062e 0x76c577862f0eea 0xd9c51480031642 0x1241a88a5f0622))) (q (q (w 0x246434c40879412 0xf5c2f183ad1122 0x1adc04082270842 0x2b6a040c62f08b2) (w 0xb041c18081034e 0x28a452f8087029a 0x76c1b38b2106a2 0x28245bf87750006)) (w 0xae44c8804915de 0x126052804d0c6e 0x24c444a87d91a71 0x1363c287a31276))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16979255381),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,66527433515093),(15,609136625549358436973267959942),(16,139096274690133),(17,136902150914102),(20,31149669900843607730053939385916478129775958966278),(21,76473081441260979087999060),(22,126033025614159698469126149),(23,68010047270111171421732997),(26,8486511172590022500448),(33,7121132343468217106486),(34,1076487319165960318),(35,106113677393950),(36,9335169511109119631413),(38,2454458795566506023752210066104342),(39,981897982156111924),(41,9076843046387410083975),(43,1491011),(47,75263897389754469116870825),(50,1139544861982818523),(52,139099495915605),(55,421967749017621098016838501415330152333316),(63,3166850113202627106908418604445470220431294481),(66,1022658462838857901531946696754),(68,62871706577752443885592712),(69,68009715161149554038136982),(73,389300641935207681905832873525591345864708),(74,1135024764445753439),(75,1035920281728655465),(76,14905446628856175190060),(77,31058292597392628380056852849211788158836362412052),(78,9150598493085333971064),(79,37222724788103240020365959704943403144),(82,16644571233),(83,67103020661321796974485639),(87,1139521219596877986),(88,981897982156128310),(89,16711688246),(91,16711606324),(92,515044718053547161499015979150),(93,1139534964834541732),(95,1135026966690889852),(96,9298172442926567202940),(97,134156258173092),(98,38386641791581349694840863),(100,16711688244),(101,1013429776953188478),(102,1121501870599700534),(103,117661972979867),(113,1035947774888738918),(114,707149264137011284),(119,3456759802610970310560007358970267057571020804),(121,1116998820728602676),(124,990910679572783237),(126,1040449724912705683),(133,1139538264241578153),(136,136902083084342),(139,9335151500564068843677),(141,1108012517094449353),(143,309521886043736398337828888605),(144,886400735498763035595321565225),(152,8191327264457543311495),(154,963870386419851397),(168,127008023036070),(169,8191219112636886548508),(170,40878608940755437874414784485063458950),(171,138551418609788),(172,84121095766068),(173,1044962121036144816),(174,68010194893606655735627935),(177,1032478869355378396349382189109),(180,1013428127148531847),(181,139104999809181),(182,614086269680406192556596240504),(183,76473118397796776538341508),(184,9150598491985956544632),(185,954878033323925636),(186,98967322140813),(187,1013420430231675033),(189,138546921807969),(192,9002984002601856114836),(193,7969930301278451712136),(194,8302034751047790502041),(196,626471413061307070341432311976),(198,9187491980683265704089),(201,1013430876934242449),(206,703177749932507118923143110676),(208,11363433064927097757716),(209,9335151506612389576872),(210,35365138975855109248172054),(212,990909029500231833),(213,139101979844796),(214,9187469458837173674137),(224,1099005867595243684),(225,1013431975439237273),(226,12581201908815595192340),(228,8376892688969730191000593328693289),(229,1008889885388103765),(230,4665511347147453021144332090482857),(231,299612924825390811113144623135),(232,9335043392732535292066),(233,4503239674595318867594980774559892),(236,124809201172684),(251,1013430876934627488),(252,8302025743848468652185),(253,626471412692340661472235929769),(254,16980402364),(262,1315075283132653572),(263,1315079681447600132),(264,3791284592382553828425722691992756842823565318),(269,810742502202318980),(273,981897982156013608),(276,76473745668179318818635944),(279,1139534414273028249),(281,15033630785),(282,1139529467276009619),(283,8560329705974398263431),(285,1139540462392582301),(287,819750800968704134),(288,1035923583082487942),(290,725163659088871452),(293,1013398437112578076),(294,1139538263839187145),(304,11437841569857290018857),(305,136352395337848),(306,139103322054832),(308,138546787123254),(309,1062977069368598703),(310,1044959371854258309),(313,105565935476894),(314,626473529050426283463456137378),(316,864795044384989340),(317,9187491979583754051737),(319,76472823101268410227228744),(320,102266259734690),(322,99139628564472732379062342),(323,1062963875161702575),(324,136905708282057),(325,262470492295739760873408970758),(326,103366958029716727928602697),(328,810733705034899477),(331,1013430876330582176),(335,108210298305266000844955695),(337,8117540287062857785477),(340,8302034753246343667857),(342,869299743725289634),(345,1008905281101307956),(346,1008912429671514166),(347,7084207323526202368121),(350,134156258173124),(354,851279296895164548),(356,76473081441260434231820456),(357,999917878961578119),(360,16712122584),(362,102266461036706),(363,14610298719827592028177),(364,7121298999747663904928),(365,8560307184677793996933),(367,860288145685758111),(369,869296994543485073),(373,9261373529272213880982),(382,7084410015749225414812),(383,1139538264241963181),(386,8302007725051375820960),(388,1135030259923492960),(391,11363577191111229612061),(395,869299742987010207),(397,1387141674136010772),(401,1013427027637182621),(402,136905774579798),(407,1135013219238117430),(408,92919001235520),(410,1396149973036613654),(414,1121513960731312182),(415,128150822743997068924469279),(433,9335065932723455115348),(441,1116992774421545013),(442,127007888842916),(445,981897982156275784),(446,7261870196599025378302320429162534),(447,136902150111284),(448,981897982155915292),(450,1697890048424574996),(451,16979927203),(452,1139534412461129885),(453,93091568025196665124528169),(456,981889732597473426),(458,1013428127148482695),(459,8302034751047723122833),(460,41543324348218522390642658449754120375),(462,11474257655553352679453),(463,869298643609600157),(466,562167573757449068208421846165829737422889),(467,14905446626656480772125),(470,849262534098836176721727119398),(474,2089306092920198452038083394478102),(475,217903744076398367667885776903),(476,5131994381678839590510823631749270),(480,1139524516520935581),(481,1121531562716471449),(483,1139516821281816738),(487,89464347903039054343880711),(488,1040455223679312073),(492,1139547610493542616),(493,1139514621721690274),(494,1071980419862626473),(497,995412079304810628),(507,136904701649109),(508,73753035303672658330419349),(509,16710983744),(510,119861063303365),(511,9335151503864080212132),(513,702630817612669013),(514,12953395326),(515,108202919607636519910301769),(516,106113140768822),(519,1013431426018943123),(520,6896781912774605870005301170053140),(523,4990022473165680938140083596443780),(529,80273342496835),(530,127007486189734),(531,103367511432038939214929939),(533,139102986469545),(534,887298196832829572),(535,896305396087570564),(536,950348591616016516),(537,124804368744580),(541,106115355779234),(552,954875284611965060),(554,93696437024583479422476329),(559,68010047279112320812572822),(560,232759326963799324054486687775),(561,702630816807034901),(569,8191327264457945718919),(571,963883583378350214),(572,1035941177416278150),(573,1035945575865442438),(575,65894390187793823386845316),(576,8265100695865148883040),(579,68010194902618803598303392),(580,609136625549358421578226122914),(583,139103321890973),(585,73753182904654542889451688),(592,626468995062089370050976153762),(593,1013429776953188487),(594,1076486768806142126),(595,1013429776952729733),(596,93696104843578564000686087),(597,1139534415078359193),(599,923326993851793540),(601,932334193106534532),(603,986377388634980484),(604,119860593524899),(606,262463237855265752723526688774),(607,999917329071923353),(608,864790093025255476),(609,8191250673024489439367),(610,7822338331541218074789),(611,76473745668179869581082792),(612,1139544861311574212),(620,1071984270166646959),(624,1139534415213011077),(625,314468205850222213968555532350),(626,13758963876),(627,421971238626495623837783361260723659489286),(630,136347495702593),(640,1396163716931960851),(644,13872496536165005320245),(656,138550545686580),(664,139104060498084),(671,981902380739747986),(673,8265145769249046364316),(675,12544200349672429617172),(677,8523328117689812320390),(679,136904701649049),(683,990910679573102740),(687,9335115471769868869780),(690,11437553318590417379350),(691,12617996333166656798742),(694,139104060407996),(698,999917878962077846),(701,1013428127551529110),(734,16710901812),(735,11363739317949035880468),(736,1044962122311065775),(739,232759326963785807757710770198),(740,9335065932723052249140),(741,574473699433001609407595872390),(742,309511609325692414004512071709),(743,32039670540121858879045636),(744,89464975227449398050234376),(745,1135043454063018049),(746,9335065932723052347456),(751,113643491687314119574593577),(753,11437445230550093045801),(754,108202919607636518030991401),(757,1139547611499757736),(758,119688268305299409180672066),(760,1139516821214732450),(764,8301989711202689261700),(767,139103792021668),(773,1013420428419661977),(783,113944653095951862283403284),(799,130855843791021),(807,136352395354232),(811,16979877993),(813,1013430876934611104),(830,136347831435361),(834,129757942939812),(837,3456788386828252150479121184780894575161032708),(839,15975344272682642743337),(841,12953346088),(842,1062977069167222960),(848,75264709141079201391853694),(852,1071984270166769830),(854,1139547609687818408),(880,74961702841850854146039928),(881,1139529467276370068),(882,105563317854329),(883,119989097627488584571437060),(884,16711590014),(885,105563317854333),(886,1139540463667921060),(899,1013429776953188485),(901,1648386740299874350),(906,131407076245678),(910,1139531116745236676),(917,16711139392),(918,9076901584935490994326),(919,12886147169),(927,73753182904654541010378920),(939,139104060407987),(980,810733703290069013),(983,3991994021428548795075370103158827757202644996),(984,609136625549358421578964369570),(986,1121520017173192864),(987,12886147197),(991,41875671944170399535920279178701938843),(993,136902083944573),(994,76473081499813826927173794),(995,100063947268150),(996,85770296107036),(1004,3383639),(1005,11806776430441095626784),(1006,118211795869897),(1007,9335169517714511872120),(1009,626473529050426283464194359458),(1010,138555176591484),(1011,9335178535359865438389),(1023,1139547609151111356),(1024,1071986468653228208),(1025,1751936540138848260),(1027,1787965337157812228),(1028,1121526065158439108),(1029,844310773941694655622130622502),(1030,1823994134176776196),(1031,1842008532686258180),(1032,7748447747163028619411),(1033,11437373174605322559519),(1036,3514653),(1037,3547445),(1038,15237542059880044871702),(1039,123155503898689),(1040,96716463925156081685487633),(1041,123153691705409),(1043,136904231428192),(1044,105561505669184),(1045,138546787393601),(1046,1751958533056086060),(1048,1076486769879949486),(1049,16711491710),(1050,26296534901074886576562205),(1053,93998336375069806460190758),(1054,8302007724501753913497),(1055,139104663568468),(1056,76473745668179319556997301),(1058,3514655),(1073,3481897),(1074,3547433),(1076,128452426897000134244352014),(1077,1783483730447679532),(1078,100615582474304),(1079,1819512527466643500),(1080,3088693),(1083,14942340130748496445506),(1085,27381252195),(1088,1121517267924459668),(1090,36572293687334791498874900),(1091,3121461),(1094,73753219726077949579468996),(1098,3547447),(1106,67),(1109,160950945671151468505186172948),(1111,3547457),(1114,9335047902374241239068),(1121,80273342496875),(1125,3481929),(1126,3514697),(1127,126035018231867610875183154),(1131,756685010740740136),(1132,900800198816596040),(1133,1013398437112299536),(1136,217903744076384856869003640854),(1139,3514709),(1141,93091568137790504300855325),(1146,954843394345042004),(1149,1013430875927584921),(1153,864771401797632064),(1156,1134987379439861884),(1157,80273342496894),(1158,963850593599782998),(1159,819735405523927094),(1160,1035908187637710950),(1161,83572682702980),(1162,3383655),(1164,3481959),(1165,968373436022988947),(1169,1008886589873487968),(1172,124826092412252981700476978),(1174,1040455222470844551),(1175,1134992872366907445),(1178,8560262140434176311432),(1182,419247152002633912475140212974032112369668),(1184,972894631460675720),(1185,123709353959560),(1186,1117012568181407864),(1187,3416445),(1188,123708548259973),(1189,100063947530294),(1191,3383679),(1192,11437373174605322534943),(1200,139103322153148),(1202,1062977069301235887),(1209,1121518367436087446),(1215,120960709206217),(1216,8560329705973257527462),(1223,119989023840511190087385094),(1229,9335065929974743187604),(1234,9002984002601855688837),(1251,11437661434118532382758),(1252,711649014467035166),(1253,12214804599),(1261,117111478493331),(1263,16711868629),(1267,11437553330685045284895),(1268,9335065929424987136153),(1270,8560262138234951377029),(1272,1062977070844739758),(1274,1013430876733325513),(1276,16980082875),(1278,16980336853),(1280,139101979811997),(1282,963886881912594521),(1283,1013430876867518665),(1285,126033763704625420093005844),(1287,1022571721747150195846537592854),(1293,100059920719903),(1305,9076798003793396162710),(1306,16912425025),(1319,9335070436322008604836),(1331,1013431976714764495),(1342,8560239617486827618436),(1343,287228385538451353318900097044),(1345,287228385649131817761157406740),(1346,139103792021700),(1349,124825059259460919339827222),(1350,7932955736241568268438),(1351,954875284611965093),(1355,1116972980930379896),(1357,2454463750953809558977229491585032),(1395,1062977070576607396),(1403,1008923978503233625),(1404,103367511432038939215175702),(1406,3383607),(1410,12617996333166656643094),(1411,11437512784544503603222),(1412,11437373172956055117855),(1414,689133764974657566),(1415,9335065929974743187652),(1417,7969952822025367494789),(1418,84120693112872),(1421,1139546511787262172),(1423,84116934918184),(1425,119305065365576),(1428,119305065463880),(1429,8302025742199402438809),(1431,869283249036984350),(1432,136904835055688),(1433,1013430327178428571),(1435,1139547611433074904),(1436,1121531562716569813),(1438,2941271),(1440,3416405),(1443,9003074081740625051817),(1445,74357498236005668642955430),(1446,11400380605617169367072),(1448,8523364151435908554902),(1449,8053588008),(1451,73752777004220180550230217),(1453,139101711401124),(1455,1035937876733272169),(1456,900803498021822473),(1458,11437512780695877312527),(1459,7969952819276588228756),(1460,67101249760377172994998414),(1462,11363739315200122454036),(1463,136905640345652),(1465,16980345020),(1466,689132665060360244),(1467,262470492037476332793191841836),(1469,1139548159443738805),(1470,9298122900031526633561),(1471,16643973207),(1472,1139528917520589001),(1473,65287861030954679141466247),(1477,8560262140434176327816),(1478,3416373),(1480,139103322087612),(1483,2352977417163207235219136799080468),(1487,6641553030194527731764),(1488,725165861937872960),(1490,981901280825409620),(1491,68010047053911997807755400),(1492,8302007728899599098006),(1493,139104194724048),(1494,93696437024583479221018646),(1495,9335065933273479381197),(1497,9150589481488032718968),(1498,11363757332347545362452),(1499,131407076188334),(1501,15436030071),(1503,1139538263033618601),(1505,968358042658701342),(1506,972894631594893460),(1509,69823657410009289765077124),(1510,1099005867595538637),(1511,136903425425460),(1513,1535760461839237140),(1514,11437553318590417354790),(1518,1044959372659728548),(1519,74357940935341590908985522),(1520,11363716812595618291732),(1521,9187586568371679437001),(1522,9335151498367663227085),(1524,981897982156210240),(1527,11363716799950899028004),(1530,11437512784544503603238),(1534,3514711),(1536,7121298999746992775321),(1539,102762273731957281459183645),(1540,138548666687585),(1541,136905171460193),(1542,136905708339416),(1543,1099005867595505860),(1544,103366625961301253502320695),(1545,136904768676053),(1546,100067437764742),(1551,67102393593621030745907350),(1552,74357940935341591244529842),(1556,589329584920792348176835461254),(1557,116561118240852),(1558,11437512780696078565398),(1559,1044959372659425413),(1561,119860593524862),(1564,8523260544995784310824),(1565,1139528917520195737),(1566,93091900318791571029073940),(1568,130870573684138420438614038),(1570,93696104744499372399837215),(1571,1040449725718405270),(1572,9076897086833086128283),(1573,1139544861982818515),(1574,1099005867595505828),(1575,9002984003701568995476),(1577,130857454641328),(1580,136902084042816),(1581,102763306749625409194074141),(1583,74357239914028594649227462),(1584,9076811514592278274246),(1585,972895730301067411),(1587,8302030241949530955840),(1589,108203214755541698256355366),(1590,8560302678878136598664),(1591,1139538264174731440),(1592,103367511454560235886788630),(1594,9335065929974206242976),(1595,1013431976446255264),(1596,8302007728900270194847),(1598,1013428677844263072),(1599,8302007725051778171037),(1600,8302021240249377882269),(1603,10201571449),(1605,130856984846512),(1606,138548666687609),(1607,9076811516241478590614),(1608,66497856896837421320347796),(1609,16912679033),(1611,1035937873579024425),(1612,1139531665762721980),(1613,1135023662853726292),(1614,138550679904310),(1615,127557309145264),(1616,7969952822025031950489),(1617,1139540462862368932),(1618,1013431976445812881),(1619,812120101089506725772176728081),(1622,136352327770232),(1623,136347831435329),(1624,138551351042169),(1625,1139544861311533220),(1626,74357940935336641697374386),(1627,812120101642945084477399400456),(1628,8560262141533687939208),(1631,138549404885113),(1632,995412079304810661),(1633,1099005867595505865),(1634,123158255108150),(1637,8302025743848535761041),(1638,1108016365787996358),(1639,73752444949314401467441285),(1643,9297978755151536250903),(1644,1130537662727880868),(1646,7969961827575153287318),(1647,15089819494550180372486),(1653,108203214755541699262603271),(1655,13872496542763149099091),(1658,108312969494662),(1659,10920940888539839766533),(1660,119860593524888),(1661,3088713),(1664,9003002018649833898131),(1667,981902380337037398),(1669,9335169515514481582200),(1671,869299194304913553),(1674,1117012568382709880),(1678,2941239),(1681,74357461274957479163379847),(1682,108202698242201285109932073),(1683,70125667467949770584162437),(1684,609136625549358428175966994566),(1685,8560262142083443769477),(1686,73752444949314404689027219),(1687,767589927709886204974876516390),(1689,136354877857879),(1690,11437445232199360462895),(1691,93696104915636158038458375),(1693,981886983952621719),(1694,8302034751047723458720),(1695,8302007724501753921695),(1697,1035950524204638342),(1698,9187451443338951557268),(1699,92367365873704),(1701,16980590812),(1702,16980345051),(1704,1134999473597915176),(1705,9076811512392851906713),(1706,74357129233564152391721113),(1707,980480550969046753614878007362),(1708,63778253305456582278062212),(1709,4990042280206309504225034221305990),(1710,70126220906298579530875015),(1712,139102986346669),(1713,135805256892580),(1715,1099005867595309229),(1717,136905037242564),(1718,9076770979996407218326),(1720,130857722839121),(1722,85839452097665674579779604),(1723,124523196739434889154707464),(1724,1139540463198052540),(1725,1062977070509400240),(1727,1013431976714739913),(1729,1013430875927609497),(1730,139104999973077),(1731,3088695),(1732,119311306784854),(1733,9003002018649834406021),(1734,9187469459386929922181),(1735,1130525566757953671),(1736,968358042658701438),(1743,8302034753247350333593),(1746,136905574113496),(1748,136905708437720),(1749,990910679573217428),(1750,138546787590241),(1751,35893456234921920675547322936431018116),(1752,1139538264241643693),(1753,589329584920792349826102902918),(1754,9076770979996205965462),(1757,118211795820692),(1758,136353804632183),(1760,13909376486572957155350),(1761,1013431976714756297),(1765,139102986444981),(1766,963880279541031001),(1770,959382182840967316),(1772,8302007727800557535380),(1775,869298092913451057),(1776,9076798002144061571207),(1778,1013431975707672733),(1779,1139534415213011140),(1780,8191327264457945768071),(1781,11437553330685045162015),(1783,16980590780),(1787,1008928926910234782),(1788,1067452079008948356),(1790,1121518367436087431),(1792,1139547609419669705),(1793,1121530463204942039),(1794,1139547610493419735),(1795,604184865207686419244234604676),(1796,708130114626322905633826979857),(1797,16711999704),(1798,136904701575369),(1800,1071984268623061157),(1801,136905774579814),(1802,9003074085040837599413),(1805,1008926177124515936),(1809,933442456991607486040481513494),(1810,999917878961954963),(1814,626471413061271037147977580700),(1817,8302025743298779947161),(1820,4503229787095005882048728666259588),(1823,119687567288493311217205314),(1824,11363577191111095369757),(1826,8117526769666905809044),(1830,138546921807937),(1833,71335183601388607151308932),(1834,73753182904654541010337960),(1836,5111724360241326109880549926764700),(1840,1035941177416278183),(1844,12953042996),(1845,1035941177416278159),(1846,810742502202318997),(1847,113945095817806883876028424),(1850,17613609726801645310645872814238875652),(1854,1139540463197888669),(1858,92367097438248),(1865,8523409190730717511876),(1867,864775245390069812),(1868,74357498236005667501957255),(1871,84121095684148),(1874,68009493660596985775947921),(1880,1013420430366113945),(1881,139104194527408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2607348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2060d28e230f45 0x2943f880491cd1 0x291413180a4810f 0x1c92024c049010e) (w 0x25c2043c6f9052a 0x3fc2ae40a18226 0x6400780150862 0x1dd437e83fd0972)) (q (w 0x53636c8be28153 0x1ca439084f3001d 0x37bc1e4841b0436 0x154434086850ea6) (w 0x17ac30386190f4e 0x1dd435686f10d9a 0x1fd450b41678092 0x1b3426341a5945a))) (q (q (w 0x1cbc02487750b66 0x1544404416782ce 0x10ac3dc83fc834f 0xda439741af9a96) (w 0x59e024816706da 0x1c342a88d4d07f9 0x36943788c0b1ad6 0x1ce441d41bf8eea)) (q (w 0x30ca0fac8e10676 0x1ba40b342638c32 0xd7c62c42678092 0x59c02482670fea) (w 0x107425589948093 0x59e3788ad71af2 0x59a133c1ef0955 0xd444c441678092)))) (q (q (q (w 0xc7417d8cc48573 0x2db425484bc8577 0xb063c582fb08aa 0xaea1c1c58b1549) (w 0x2a2444a881b0582 0x120a160c763159e 0x386c21a87111ae2 0xaec10380bb0d12)) (q (w 0x24ec49c881b119a 0x2a942c584590f46 0x6243a987b90d9e 0x28f43b186f11a96) (w 0xf1c20d83c90736 0x68c01a8acd13f6 0x39bc3d140bb8eea 0x259c2c5845900ce))) (q (q (w 0x14142868513154a 0x186470d87110e4a 0x2b3401a80bb0c0e 0x1dd40d1841b078e) (w 0x1d8c51189fb0de2 0x98456640bb947a 0x81c59780c30842 0xd4452b82c113ce)) (q (w 0x1e8c49d8989112a 0x9fc2f8858b0d72 0x27ec3c587750176 0x1bc411d89ad1446) (w 0x2ee51e8ad30ec6 0x15720c4c4fd0e49 0xf1a11dc6891cda 0x143c392871112ea))))) (q (q (q (q (w 0x9fc4ba843a84ff 0x10ec143427f877a 0xff2143c3bd078e 0x1d543dc823b04fe) (w 0x35e43e983c90ea6 0x1bc405d860f04ce 0x2ee024877502ce 0x29bc0b3c7f315ad)) (q (w 0x2ec0248ad30477 0x12ac09f899a84ff 0x352c3aa83770b5a 0x2ee05d827f0c1e) (w 0x2b4c11d835d1311 0x13213fc0bb0092 0x136089863d07e2 0x352c3aa8b2b1329))) (q (q (w 0x2dcc1e286e50c1e 0x2ec6a587551656 0x2cac4c8827f0c1e 0x9fc3078d4b0eaa) (w 0x143424e40bb8176 0x181c30c8e1a84ff 0xa02160c1af0577 0x1eec08582d512ca)) (q (w 0xdde36886f10ea6 0xfd61788965078d 0xb041bb8def0476 0x27ec56986f10da2) (w 0x6ba160c0bb0092 0x183c1c38d4b06ee 0x2ee05d82c10837 0xb061468739080d)))) (q (q (q (w 0x3fa0fcc5ad03f1 0x1d4c70a4407818e 0x1bc46a58b730d5a 0xf0c4c4443d8d9a) (w 0x2622241c6cd0bd6 0x12405d848306ca 0x12602480bb104e 0x104a241c2dd1069)) (q (w 0x2ce2263c2dd1152 0x183c3668d4b0e96 0x2a46258b0e89d3 0x2a6307877507fa) (w 0x54279c4b90861 0x8d407c875502d6 0x183c1fe80a9161e 0x2ec27480488153))) (q (q (w 0x143c32486768093 0x5ae28c8ba48177 0x2afa0e8cd6103a1 0x8d600180490fe2) (w 0x30ac001836b1309 0x12455a82351576 0x31ac1d242358006 0x1e142ef8931122a)) (q (w 0xe9611384590d72 0x26141d2835d1471 0x287c5508561140a 0xe960248003157e) (w 0x2612164c7c50591 0x2adc1d28a5306a2 0x2aec11a89f30592 0x2afa1d2c0030092)))))) (q (q (q (q (q (w 0x157653585058fe6 0xc0248abb074a 0x1e9c2dc8984874b 0x1c7c16183db0bd6) (w 0x1ffc1b1850f0e52 0x27cc37886cd087a 0xc1d282350ee6 0x1945d243a58092)) (q (w 0x31bc394850f06c6 0x1dcc37886d105e2 0xe9411a800300cb 0x124001855d0092) (w 0x2aec1b689848abb 0x12400183a50aba 0x99417283c6874b 0x1244f9855d815e))) (q (q (w 0x158e11a83a50006 0x1d2c3a687e70bd5 0x141455d86d30512 0xc2b18a6b0ee6) (w 0x158e11a83a50092 0x7ea2e2c1ef0c15 0xa242da8bb70e9a 0xb842828abb0056)) (q (w 0x1bc41328a6b0e3e 0x1dcc32a851f00ca 0xe9411a85630dae 0xe0a015c0030092) (w 0x1b140ad40498b12 0xf241e28e5480cb 0x1bc46a58b730ea6 0x8d6173828082b7)))) (q (q (q (w 0xff400c8433149d 0x18643038015001e 0x110c2d8855485cf 0xe962218e448707) (w 0x1262282c10d0dcd 0x2f7224cc6d70886 0x1acc55845638dae 0x3d453e45e195be)) (q (w 0x187601c821a8c17 0x1252315c4351945 0x2652316c49f00aa 0x145c007463196ea) (w 0xccc34f46338a1a 0x188231bc915141e 0x1dbc0a646218bb6 0x3c00c88c2829b))) (q (q (w 0x16542b9463b802a 0x1fcc43646598a66 0x296c1ac8ae114b6 0x1a663668e048cbb) (w 0x1a9234fc70d1999 0x184c31d46ad8d7a 0xff42aa463b8c06 0x2ba432e898c8dcb)) (q (w 0x1b9e293857c8cbb 0x3842374cbe10a91 0x9bc25685170e2a 0x1e9610f8e748e13) (w 0x182e2ab860b0aa9 0x2aba3e2c1270689 0x1f9e56a8abd1286 0x1d8c1d483850f45))))) (q (q (q (q (w 0x15e43268478870b 0x17411f48058aee 0x1f2a40ac6a70d4a 0x37c2fe831f110e) (w 0x3ca40bc3b30ece 0x160c3f78a77018a 0x297c4e8802115da 0x37c0e28c5a81e7)) (q (w 0x10e45cb41c58eca 0x180c6a648278416 0x20e62c88982905f 0x297c17d839d0ac9) (w 0x210e0158a6c9077 0x15b2423c02b1565 0x20fa424c6f90792 0x15ca010cac70042))) (q (q (w 0x3fc4cd484b88ca 0x2136299859509c2 0x7a40d581f70971 0x379c426860f0796) (w 0x5c4fb89f30b2a 0x21463c08aca909b 0x15b465183c90c39 0x145421f86fd09ba)) (q (w 0x196471284168793 0x165427080a90c8a 0x20bc4c3879f0a66 0x20bc1a3884d130a) (w 0x13e439244178056 0x1876001898689c3 0x16744254659882e 0x34ac218484b8c8a)))) (q (q (q (w 0x119442581311c4a 0x19143cf859d0a16 0x11961a989908263 0xee40c7812f1a75) (w 0x6400782ad0206 0x19642a0882f0972 0x1bf40f48417068e 0x1f5c3dd8e7d0dfe)) (q (w 0x23a156c7730796 0x34ec0c8818f006e 0x1444277857d025e 0x1eec15686450cea) (w 0x1f5c37e86ff0eaa 0x20bc1e58e7d03d2 0xde3b986590f3e 0x25d4378828716e5))) (q (q (w 0x1e044ca408f8a1e 0x282c103862a8323 0x15b440d839b0636 0x177c37e893b1266) (w 0x20e44bb898319f2 0x20bc04781910522 0xd3c1a3803708ca 0xde1a38979082e)) (q (w 0x1522047c34712f1 0x218c5a0893719de 0x2d7a0c8c76110c2 0x262a156c6570592) (w 0x954157869b0592 0x21dc03183a70442 0x1ce429585cf063e 0x151c2a484370e7a))))))) (q (q (q (q (q (q (w 0x206c5a089150416 0x24ec49989310c3e 0x25bc3c084df0f46 0x26544bb898319f2) (w 0x6443b088a512ea 0x23c41c8541055a 0x17a430986170522 0x19744178347006e)) (q (w 0x105c232834f065a 0x18e30983c8806f 0x23e2ce86451a79 0x38c216847f1d25) (w 0x167400a8019001e 0xd3c1a380628323 0x1b3c0984063806e 0xdc4ba806319f2))) (q (q (w 0x2e9201bc82f0cb2 0xda031cd070006 0x1d64357403786a2 0x2fd2098c79b0ae6) (w 0x5423c42219b0e 0xfc462042af89de 0xbec5e182271276 0x2c45dd85910bbe)) (q (w 0x3c619822301c6 0x184c3ef85c906f6 0x30ca164c1070c06 0x41c5e18895175a) (w 0xbec2848daf1276 0x16443c3807b0d72 0x6400782230162 0x1f7c2e4837b002a)))) (q (q (q (w 0x16840f7803706c6 0xdac30186170c26 0xd3e2d081ef18fa 0x19040fb816b1c65) (w 0x5ae0f785a10ce6 0xe0426784cb1945 0x16fc18e80df040e 0xdea18ec2fb0ed2)) (q (w 0xe9e28485910a32 0x2dcc1cd83cb0639 0x7dc1d3893b1036 0x14644a242ad855a) (w 0x7dc719836b055a 0x7bc2d086730c82 0x146405842ad82d6 0x38cc0fb8037055a))) (q (q (w 0x7bc2d086730c82 0xab428c804e855b 0x38cc33981f70c82 0xc762d081ef069e) (w 0x7dc719804f0a36 0x7bc2d086730c82 0xb22156c541055a 0x10c471c85730f36)) (q (w 0x5400c84b9085e 0x16842888661094e 0x1a2a164c6030c26 0x16fc11281090742) (w 0x82c1048bf50672 0x24ec30f88951036 0xbec06f83f10a12 0x272c2c889c90d72))))) (q (q (q (q (w 0x88c05883811866 0xdec00a8019001e 0x31e432287df0c76 0x7bc01b80570cee) (w 0x184c2f4836b0b42 0xc72111c6030c2e 0x15041b580370592 0x19142e442c9855a)) (q (w 0xab416486770446 0xc72111c5a103de 0x183c1b18645072e 0xab611185a103de) (w 0x88c15684ab02d5 0x2c6a0b5c35d03de 0xd9c0b542238e82 0x11fc2168eb082d7))) (q (q (w 0x12e40078019002a 0x20bc0b58c75011e 0x4ca0b5c1ef0b42 0x5ac48942ad8c8e) (w 0xb2c367849c8593 0xb2425180150c8a 0xb262ce882f08fe 0x23c2bd81e10265)) (q (w 0xdc16480130972 0x60a164c82f02d6 0x11b42ce851500a2 0xb2e3a582ea8307) (w 0xb2c111872d0fa5 0x11b40c186fd05d7 0xb24489859d0c26 0x24099418382d6)))) (q (q (q (w 0xc763f68aec8593 0x1774328434f8056 0x2a321b1c5750af2 0xb7e16f812f04b2) (w 0xe063ca867f0d59 0xff41cbc60d0aa9 0xe2a1d3c77906f6 0x1b1c13a438b8762)) (q (w 0x2ccc308839084eb 0x10c42b943918ce6 0x167c70543b1885e 0xf263f9890a8773) (w 0x105e52a800314a5 0x2af2232c6bd0d0d 0x1fbc55f44a38fda 0x14bc31a828c8a37))) (q (q (w 0x80410286aa8a5f 0x18ee0158a3a8c57 0x1db43438df91011 0x60c50646578d9a) (w 0x1fcc3f589fb13ca 0x60e00680170fe2 0x1bc450687ef1421 0x7fc3b686cd0d06)) (q (w 0x4c5048903040a 0x14c232cc017001a 0x4c00f45318de2 0x240a00fc2050402) (w 0x5c009800d0fe6 0x5c009800d1216 0x1a2e30881948cbb 0x1a6e10281ff15cd)))))) (q (q (q (q (q (w 0x1ac43598bdd13dd 0x1a22356c20503fe 0x1dcc65946af8dfa 0x1962363c20503fe) (w 0x3644c746598cba 0x1976296854881b3 0x412396c7f11421 0x11e475282a9030e)) (q (w 0x6cc2ba84fb015a 0x5c2d08647036a 0x2b613b8013001a 0x1cb4082c36b1411) (w 0x1a341eb80ad13f6 0x19644de81db0622 0x2c340098017121a 0x2b62a08975001a))) (q (q (w 0x2b42f1836713b1 0x1962056c65912ea 0x25d20c3c97506ce 0x1e8a13bc65906d6) (w 0x9dc50442a98d6a 0x61c46b82a90e5b 0x1da40568afd1262 0x3400980170f22)) (q (w 0x192c32684b8815b 0x7fc3678bdc830f 0x13ec0da484d840a 0x201423c857110a7) (w 0x14cc3468013109a 0xff444686888ae3 0x15d4325864d030e 0x235c2f183d70ae2)))) (q (q (q (w 0x8140ff877906ce 0x19642cd853303b6 0x4c00b800d12ea 0x1e443d1893b112a) (w 0x19641b58a970d5a 0x4c00b800d12ea 0x23d41b58a970ec6 0x5c4868b0d015a)) (q (w 0x19644ba8013001a 0x30f400d40ad937a 0x3400b80d301ca 0x377c2e840e58026) (w 0x52446b80610bc6 0x1fdc4fd85ad06ce 0x3400b827107aa 0x76c188827d0026))) (q (q (w 0x39443288950cb2 0x1ab43d1893b1036 0xbec2a08a0d0f22 0x32dc46c418792ea) (w 0x155c1d28061086a 0x5c2d686110292 0x27ea138c013001a 0x3940c382710fee)) (q (w 0x24ec49c881b119a 0xac3568a0d0f46 0x26f40ed82fb0f22 0x4142a0865912ea) (w 0x412072c65912ea 0x61e32c89750ec6 0x89c6e040e581ca 0x2a5c46b86ad0f46))))) (q (q (q (q (w 0x3400b836b06ce 0x1e4432c89750026 0xbec0c380e5020e 0x1ad434940e5815a) (w 0x27cc0828659003a 0x19644ba80ad01ca 0x178c1f8890a815b 0x235c154893b112a)) (q (w 0x1e4432c897506ce 0x9dc54b8763015a 0x2b60098017001a 0x164c4f781831421) (w 0xac486816b13f6 0x25d4009800d002e 0x11e2072ccbf0cb2 0x394485418389de))) (q (q (w 0x2b4009800d002e 0x10c32c8975020a 0x25d4009800d002e 0xd744ee40438cb2) (w 0x10e4ba86590086 0x2b610281ff1899 0x31e2072c6110aad 0x1334339410583c2)) (q (w 0x9c63008672830f 0xa5c23b42778c82 0x183430084b884fb 0x1e5c2cf8572852f) (w 0x16840918ba8874b 0x15c63be855487ab 0x29a072c5ad01c9 0x3782053c64903ba)))) (q (q (q (w 0x19046f046938c8a 0xc3b28aec8d5b 0x21560158aec900b 0x156a42bc5251995) (w 0x2694219485981ea 0x166c2bb8de1023a 0x216e3ac87450e9a 0x2bc40e2c3b30389)) (q (w 0x217600185290b06 0xc430c5f315e1 0x21b61b28a4890cf 0xac439c7fb15e1) (w 0x1a7a43bca7b10eb 0xa744f8469f88e2 0x2652149c26f0526 0x21e6577886d90da))) (q (q (w 0x30b243ec6cd1671 0x369456f487f844e 0xa8e02082a2910f 0xa4a445c44314f9) (w 0x1fec56b488d8d9a 0x222e4458bc4912f 0x86c2d98e0b1119 0x192c519488d8622)) (q (w 0x89c22c81f49133 0x21d4565489b8f26 0x3d4020855b0a66 0x29ec2d9876f111a) (w 0xa8c446489d86d6 0x2b5c2d9860f111b 0x16cc446489f913a 0x1924287818c911b)))))))) (q (q (q (q (q (q (q (w 0x223430686011866 0x2bf44a889d503ba 0x1d9c1d58bef1106 0x81c17d889f15e2) (w 0x227456b836b14f6 0x22861ac8a62911b 0x286c57e85e3110d 0x354c5f789d51106)) (q (w 0xc943b383ab0a66 0x227c4468af11596 0x227456b88a1065a 0x26542d9836b14f6) (w 0x2bbc3b78207145a 0xc941b68aee864b 0x4a4096890a864b 0x21e419289948253))) (q (q (w 0x854485412d957e 0x1e7c0288132842b 0x212c24b8129018e 0x11fc61980cb0af6) (w 0x14cc5088b570c02 0x8dc51640518b2e 0x1ac42f086b90cfe 0x348c5dd40cb9562)) (q (w 0xe5c61942378efe 0x14cc322864107fa 0x85451643258ef2 0x32e55886b90196) (w 0x2bc43ee871d04c5 0x25fc22185970fee 0x30cc6c8857a842b 0x14cc5ab80510c02)))) (q (q (q (w 0x85456b40518b2e 0x110c4bf803d00a2 0x2afc3bc812d1b76 0xe141a88a7a80a3) (w 0x12fc1928ad70b26 0x856299859b046e 0x19dc300860d055d 0x361451a42378ce6)) (q (w 0x363c11b81ef14f6 0x2b5c19285751796 0x2e3449985090b26 0x26e410a8a6316da) (w 0x2dd407880cb1216 0x26542cd80e91b22 0x2afc50880d3007a 0x144558812d040e))) (q (q (w 0x4b44cd8e4c8197 0x2afc29980cb0b36 0x8540c28a7a842b 0x18042ba8bcb055e) (w 0x6042ac8a11064a 0x156c0208d9100a2 0x1de406585330b36 0x54456f4181957e)) (q (w 0x121410e822708a6 0x24e443288cd04a6 0x292435c85df1276 0x18453189cb145a) (w 0x5241a8836706ba 0x33ec28441518b26 0x292453186b9194e 0xd9c1ae8351145a))))) (q (q (q (q (w 0x5440f5896d0a0e 0x1046c88435040e 0x1de4299859b0ab6 0x32c0528ab10b26) (w 0x4b43d08abf00a2 0x2b5a028c18115ae 0x13f42ba40cb8fee 0x178c56f415189f2)) (q (w 0x14602889948303 0x7ae3cd847118bd 0xa8c3068601001d 0x8de3be8d2c842b) (w 0x1c2a131c60d0cb5 0x14dc11b42a389d6 0xac0658af0846f 0x110c15e40cb9596))) (q (q (w 0x1de404b86b91562 0x29ea192ca2d0486 0xc6c3184385946a 0x242a1cbc20701a6) (w 0x276c4a4894300d6 0x2b2c0158a3488ff 0xcc424bc12d00a2 0x1440654331932a)) (q (w 0x125c0ac40cb825a 0x11fc5584159932a 0x1d7c3c287a30b16 0x26e223fc02b15e2) (w 0x206c5f783b30d16 0xd44531847f1276 0x86c14e8299064a 0xac578875f040e)))) (q (q (q (w 0xa66188817503de 0x5241a880bb0269 0x2b2c14c8033042a 0x11fa05dc1ef0b5a) (w 0xecc192839710e2 0x3c410d89b9053a 0x56418880bb007a 0x125c53d83310196)) (q (w 0x2b2c0158af1132a 0x14655f812d00a2 0x18412389c70291 0x14c426282bc8177) (w 0x1da420840cb8ee6 0x4d63208a32825b 0x5663b6867f08c9 0xcea10ac46b1d25))) (q (q (w 0x2b7c11385e3033a 0x222457e8819042a 0x1ea41d9831f1106 0x275426886151372) (w 0x191c2f482fb1866 0x298c4e58a2d0bae 0x23c6c18af11492 0xd441b381ef0386)) (q (w 0x2ac4565816b06ba 0x1d842c88585132a 0x1cac577419d8afe 0x67653d819d048f) (w 0x67456b858f048d 0x91e2228858833b 0x2b2c36c8e0510e5 0x163c2c08ab115de)))))) (q (q (q (q (q (w 0x6762bf819d0b1a 0x265214cc7a715dd 0x1f7461985d710b6 0x2f743ac855509ca) (w 0x110c2bf80510d9e 0xc960ce8abf0ef2 0xc9456585890531 0x1b3c3bc8bdd0e9a)) (q (w 0x6740288abf0afe 0xc9630485588533 0x2bbc198c9df157d 0x2ac42c385931596) (w 0x3920cec19d0532 0x168c70040e581e2 0x19fc70986a08533 0x2464635856e872f))) (q (q (w 0x89c35b833f075a 0x44c31e878b1456 0x1d4636433f88b2 0x1bec34a44118b6e) (w 0x1bcc3688728888b 0x4742bc44658a32 0x12b425a862488ff 0x12fe2248dd8892f)) (q (w 0x19bc09c84ef0ae9 0x2922262c64503ee 0x16261b58a310fde 0x28ec2c4802b148d) (w 0x16e436687a70f2e 0x7b40c945898eda 0x1e9c2d3836e8b1f 0x18c600480fe8b27)))) (q (q (q (w 0x13064bc836b0981 0x196c027468b9492 0x13e4178c7d0b92 0x19da2e4c63b148d) (w 0x191434983a50306 0x36a20c1c59f0f2e 0x17243cb859f16de 0xb421d2c68b147a)) (q (w 0x196e2cf85c98f2e 0x323a2c4c58912f1 0x1212345c79f025e 0xb9438a445d88ba) (w 0xe7c21046958e3e 0xc0618087a48d43 0x179234ac6950e51 0x1304522470b88a6))) (q (q (w 0x1e5414444c19492 0x1a9c02e827c8e3f 0xa2435e867f0702 0x17460a427d8f2a) (w 0x1f2a02ec6a50d4e 0x33c3df43818bd2 0x13042c48a3c819f 0x145c64f44c1948a)) (q (w 0xf1c2f845898d9e 0x1e6c34f45f185ca 0x1df637982bc8d3f 0x166c2b9477f87fa) (w 0x1e7c6aa478b8a66 0x14b43d2833a8f7f 0x48c519484b8e7a 0x15ca42cc7970b4e))))) (q (q (q (q (w 0x216e3cb85990a66 0x3562439cceb1a6d 0x1aec34f487980e2 0x1b423484988d3f) (w 0x221e07a8cce8933 0x1302446c0f1174d 0x31c21744c18f42 0x216e42d8dfd12e6)) (q (w 0xace26082b31489 0x2202318c0110c61 0x14cc2cc8d8d10b6 0x22766c4855890b7) (w 0x42e33f86c10215 0xee01d84d508a1 0x21423f2c7e51455 0x190c05f485196fe))) (q (q (w 0x3a620aec15d113f 0x359a237c79d08de 0x228e35f877b0cfe 0x2fc140853d17bd) (w 0x1e74506811b0b82 0xd0e1a188109163 0x1dec18386f31161 0x19fc237826d1212)) (q (w 0xd12408c8a30d7e 0x1e7411c84d9059a 0x6466184769147 0x19fc4c084f91163) (w 0x14f429d80110ef6 0x22de08d80189167 0x1a1c34184d308a2 0x19fc3ce8399064e)))) (q (q (q (w 0x14dc3aa800b0ef6 0x1a9a193c53d0a76 0x1e7419383411166 0x4ac45843278cfe) (w 0x2604353834509f2 0x1d741c987bd0022 0x1e7433f8307064e 0x134c45b412b8ef6)) (q (w 0xca41fc86870d06 0x1ef4095834301da 0x1e74193875d1892 0x3b63bd83070cfe) (w 0x19fc11c8d670501 0x4ae07680170ef6 0x228c14083290381 0x5c3bd8307018e))) (q (q (w 0xcaa063c67f01da 0x1dec10b86830542 0x4ac06384890383 0x19fc3ce801701da) (w 0x32c457840c7860e 0x14fc65a40ed95da 0x1bd425a832b0502 0x9b4341847707f2)) (q (w 0x4ae3bd80090432 0x1f8c3eb83e30d01 0x16c45183db0de2 0x1e74237823d1302) (w 0x19fc6d8877b060e 0x23d4034890c8543 0x1a61a480c70542 0x2ac2150c1ff0a61))))))) (q (q (q (q (q (q (w 0x2afa193ca2d0d72 0x1fac48543418fd6 0x29ba1ccca970687 0x32c21f1c7ef0fda) (w 0x1fb456944898f82 0x242a244c3470912 0x1ae4558846f04da 0x28b455f8aef003a)) (q (w 0x19fc1a484891596 0xa845064349818e 0x1c4c23b89808913 0xcac1ed823909b2) (w 0x2410c826d07f2 0x1dec183867f00d2 0xd2424480ed00d3 0x4ac21740ed868e))) (q (q (w 0x1a9426c8201047a 0xc1c33f879d0d4e 0x11bc216412b818e 0x704343803f07f2) (w 0x1dec183867f042e 0x1c5c337403f818e 0x176425884510d02 0xe4c3ae853f0bba)) (q (w 0xd2c1a285c301da 0x8f44c0805b069a 0xc1c33f879d08de 0x70609580c70ef6) (w 0xd341a3c7eb152d 0x70448583499212 0xfc1408069018e 0x17742ec866e80d3)))) (q (q (q (w 0x1c3438b875d001e 0xcac07685c3071e 0x1a0c1fc834d089a 0xd2c10c826d0d0e) (w 0x19fc3ce828100d2 0xfc095877b060e 0x10bc136847680d3 0x1c4c451898100b6)) (q (w 0xc1c33f80690472 0x2822034c12b018e 0x2844244834d0fd6 0x7a034c06901db) (w 0x1dec6b3412b909a 0xff460780148383 0xd141c9875d0a6a 0xc1c351847700b6))) (q (q (w 0x17040e082810ef6 0x1e74034812b0cfe 0xd1c484405b8e1a 0xd1611e821900a2) (w 0xe4e3438c2f0859 0x1504378834d0689 0x16c355823d0726 0x4ac33f877b018e)) (q (w 0x33d4340879d00d2 0x16c355823d0726 0x4ac063877b0cfe 0xe4a02dc79d00d2) (w 0x1a9411e842f0432 0x31c3bd867f0d4e 0x8f63ce80690256 0x12542d487ed1245))))) (q (q (q (q (w 0x1a0437887171022 0x110c1ba8051085e 0x8f402d846f04da 0x1e7403485410256) (w 0x16e063877b0cfe 0x1f8c35283490089 0x85c21784af096e 0x1d7406383930432)) (q (w 0x19fc183805b0a66 0x1a6076877b0f3a 0x3b63ce84751d31 0x10b4226870d001d) (w 0x11437883488257 0x1a1c3408219095e 0xfc1408c210256 0x1aac352862b0472))) (q (q (w 0x31c3bd83070f3a 0x19fc02d80ed00d2 0x3c61087b08257 0x10bc10c8687089a) (w 0x1dec183879d007e 0x19fc0768069018e 0xfe02d812b08e2 0x340ff80ad1c0d)) (q (w 0x1a4095846b007e 0x1dec33f805b01da 0x3c22686ae807f 0xfa02dc77b0432) (w 0xf34195403f8d76 0x15f2034c77b042e 0x18744c240ad8c8e 0x1dec10b83fe818f)))) (q (q (q (w 0x4ae1fe868081db 0x4aa11cc5290389 0xc563412b8ef2 0x5d426e423d9576) (w 0x1554304863082eb 0x35aa183c5350ab6 0x12ca1a2c4db09aa 0x14c21a4c0e901ea)) (q (w 0xd3637882bd1982 0x1bb21c9c6bd072d 0x8140ff86f10d9e 0xe5e23c8578840b) (w 0x19da1e6c135094d 0x25121ffc5a10c82 0x82237c6010c1a 0x1d8440240218ed6))) (q (q (w 0x12263d0885088eb 0xaea253c76b1b49 0x1a341c942bb8c1e 0x13563fa88748727) (w 0x216226cc6470d15 0x16dc41e44db8c96 0x109e3c984268a7b 0x1f121c1c7790705)) (q (w 0x14e4356453f8f3e 0x11fe29d847e8a73 0x223210ac59d0429 0xe1c1e045c18b5a) (w 0xdde1c383768783 0x12a20d1c7730345 0x1db421e43878f26 0xaa63c182a8887b)))))) (q (q (q (q (q (w 0x9d21c5c7670715 0x168426242758e96 0x13163a587e28953 0x202a1d6c7910759) (w 0x1dac11445d98f22 0x64625c81908453 0x202065c6f10195 0x1e4431b40818f22)) (q (w 0x182e3bc860a8c3b 0x21ca315c6b71135 0x1e3c0fa46378f22 0x386070882683eb) (w 0x212a03fc1bb00fd 0x1acc56e44298852 0x32c41c2468b955e 0xc2e28cb08d47))) (q (q (w 0x1abe0018c8d0d5b 0x17164ca85c50709 0x1392357c0030d5e 0x55a0bac6f302ea) (w 0xc65887eb0006 0x1bb60f781c282af 0x14020aec15d0ce1 0x206c5b680290492)) (q (w 0xbec4748895070e 0x14f444f86ec8053 0x274c21f8cb11326 0xc5238585018a) (w 0x19e420789088493 0x24b412289b71a7e 0x264c06f85b71292 0x11d400e86550052)))) (q (q (q (w 0x1a3428f85290f42 0x2b943578a2b00ae 0x55c53080c513a6 0x1fac0018a470b0a) (w 0x103c0ba815c8053 0x3ac44db890908ce 0x16dc4a4892d048a 0x147c32a899301be)) (q (w 0x572122c9d3148e 0x5d44c985b703ba 0xa412285490bd2 0x291c06289d30492) (w 0x11d400187eb14c2 0x147c2c285290f42 0x32c2014c1570d5e 0x1df20abc00306ba))) (q (q (w 0x55c4c9415d887e 0xa63f580290006 0x30cc2a5892d1329 0x20520abc0290d5e) (w 0x91639186a7057e 0x29244dc82fb0389 0x5d430a8af114c6 0x55c21f815d0ef6)) (q (w 0x147c2c285290006 0x2f4a0abc0290d5e 0x1ea44dc85490766 0x17a430a8af11492) (w 0x10fc2728175040e 0xfc3ce811b1866 0x1e8423a800302ae 0x19fc28f85850a52))))) (q (q (q (q (w 0x360a0abc0290d5e 0x5760f786ed0bae 0x2bc44ca87f914f6 0xa601481570006) (w 0x7404b80030b89 0x55e0018c8c812f 0x1fac51586b515b9 0xc00e81570d5a)) (q (w 0xa601480970052 0x264a04bc50f0a05 0xc3f58cb106ce 0xc202838482af) (w 0x1ae4534415782ae 0x1ae45154175942e 0xa40ab87eb155e 0x55c193801d0006))) (q (q (w 0x1a2a00ec029003a 0x642014c5e10fd6 0x85434f83d1087e 0x7453641578d1a) (w 0x248a0c8ca7714d6 0x2d2a124c11d024a 0xc9e3cd867f0d7e 0x1dcc3788cd91bdd)) (q (w 0x1d842c887a2870b 0xf463028d9e870f 0x912202c0eb1a01 0x1a9410c821302e6) (w 0xaf4061867f0f36 0x31e2061c77b0d76 0x299a0b9c647030e 0x145423c41878c8a)))) (q (q (q (w 0x12b43378d8f0ae6 0x2b22122c7550e96 0x16b42d08abd003a 0xdac7208a78881f) (w 0x14061b283a488eb 0x2fa138c64304e1 0x16160fb85038a32 0x5241c8800b00f5)) (q (w 0x117c05383490362 0x133405f84f50a22 0x9c406085850cc2 0xdb42dc8a0d03ba) (w 0xe4628780be814f 0x25aa22fc4cd0c02 0x26dc41a82dd0326 0x19042ac8ac901e2))) (q (q (w 0x19cc0fb80bf0a6a 0x29e43f2876f0b72 0x29841b28a4706d6 0x2b220c9c9d306b2) (w 0x26dc4b9896b0906 0x79409c81ed0cca 0x274c22f85190326 0x29e43f2835914c2)) (q (w 0x64e1b28a4706d6 0x28aa22fc6d91c05 0x22a420982dd06da 0x19da27ace41171a) (w 0x2b72288c673099a 0x13d44b545859c16 0x14040f682fb125e 0x26dc57883e11326))))))))) (q (q (q (q (q (q (q (q (w 0x29842cf86770372 0x29e40f7899289eb 0x13d62cf867709ea 0x36922b1c25f0ac5) (w 0x14022e2c5b90ede 0x171455e8b7d08c2 0x90c4e9833f15ba 0x18a423e85610fca)) (q (w 0x2b72280caf107c2 0xeb414645c58a9e 0x14a411386b708b2 0x1f942e2868b8b06) (w 0x171657883e10c52 0x39409b80a70cf1 0x2af43068449097e 0x190c32480bf0b8a))) (q (q (w 0x264c2dc850103ba 0x19cc3068390814f 0x274c0ee8271031a 0x90c7058add067e) (w 0x264c1f080a70fca 0x14c5c14137957a 0x1af404d8d2901a6 0x18e422987950cfe)) (q (w 0x2be42b58add0c6a 0x90c54c8ae5076a 0x160c2948793065a 0x13ec23b409b936e) (w 0x33c0298b691a52 0x1db43ca867f0d7a 0x232c145848480a7 0x1a2c27188910c6a)))) (q (q (q (w 0x2b7435b84590bc6 0x5244db806100a6 0x90c57280d301be 0x150423e832d0ac2) (w 0x14a452382fb076e 0x14e08681070b06 0x138c2ec86350421 0x89c35b84590d16)) (q (w 0x14c2c285830a52 0xedc3b48ae5021a 0x160c2948a4705f6 0x26a029c1dd0fca) (w 0x2e345a08bfd1c82 0x14c2b2888f1126 0xf8405387e50caa 0x3144e9876905f6))) (q (q (w 0x160c4c98365148e 0x26e229848480a7 0x264a029c053026d 0x2b72029c0530b72) (w 0x220c57e85e31c1a 0x19e430a89b708ea 0x16e43f280c1017e 0xf841b28a4705f6)) (q (w 0xdac53c835914c2 0x190c3da40a795e2 0x7742dc8d3f014e 0x2fc3068678814f) (w 0x29c55e82710182 0x29e0ee85b91a7e 0x5cc63c84ef017d 0x7742dc83d509b6))))) (q (q (q (q (w 0x29840298a788183 0x2abc029c35906d6 0x29c0608ac915e2 0x3440a58e08814f) (w 0x1d403584b312d6 0x127432981410276 0x147c3a787510bae 0x1b4c0e18d831292)) (q (w 0x15bc0f284530512 0x283423a8529136e 0x1e341b58a790b72 0x2abc66b809505f6) (w 0x21144478b8d00a6 0x2b24584889317fa 0x2bc41f88365148e 0xd6453080a713a6))) (q (q (w 0x1f9c0a08bc4812b 0x5343a78abd155e 0x14c5578095157a 0x2bc42dc86551592) (w 0x220409f867880a7 0x4e46da40958b72 0x183405f81eb0306 0x64c36980950c02)) (q (w 0x29c2dc85331826 0x13d204ac0530f2e 0x14c1ac81e50cc6 0x1ca2060c095157a) (w 0x104c56e82d30d86 0x2e3457e88a90bc6 0x24bc72081bd1106 0x2fc30a84d7136e)))) (q (q (q (w 0x3040c683ff0c8a 0xfc41b58a790fca 0xbec05389d315e2 0x2af4029835914c2) (w 0x3061b28a47012a 0x39044b58b8d098d 0x26dc49781b903da 0x1f94060827b0cf2)) (q (w 0xfc41b58a790b72 0xbec05389d315e2 0xd94523835914c2 0x140a060c095157a) (w 0x140a09bc139026a 0x12a409b86730c82 0x30402987970b72 0x26dc1ce8338826f))) (q (q (w 0xbec5198c81020e 0x1984266866b0722 0x25455e80c1026e 0x1e341f880530f2e) (w 0xd945308a79148e 0x29c4e9835906d6 0xe92029c5b915e2 0x14c4c9409586be)) (q (w 0x29e1828c6c80a7 0x3060af86050bcd 0x4de29a860113e9 0x52e029801d15d9) (w 0x52c56a8dad15d9 0x6363fa8a788307 0x264a0c9c36b14f1 0x2bc40c6818306d6)))))) (q (q (q (q (q (w 0x11ea0a5c14b15aa 0x12f45b641838d8a 0x1a8a0c6c76317de 0x70e1b28aed06ba) (w 0x1524295852d0515 0x112c2ab42118a8e 0x8d61778234867f 0x349a0ebc1d718fd)) (q (w 0xcc5ee42ef80e6 0x30321c8c75914fa 0xd345b9439d8da6 0x1fcc52243a58346) (w 0xa921daca310982 0x5dc10d42a58076 0x139421f89490e12 0xacc52441778d9e))) (q (q (w 0x18ec2d0804e8567 0xed4524404f8566 0x2e7c0278520876b 0x29141da840d12f2) (w 0x13e15986550982 0x5ac09188530ba9 0xed627d8e6a8567 0xffe56487eb1595)) (q (w 0x19e40fc85191a0d 0x112430783fe8893 0x1fac4fe8ac887ff 0x281456083ff1596) (w 0xffa224c57f1b9a 0xa1c3ea43ff82ba 0x2b043f88aca8897 0x11242bf83ff08eb)))) (q (q (q (w 0x1fac2ae8ac887ff 0xffc57b89f71596 0x1fcc56543ff8892 0x261c1ff844994da) (w 0x11de4178d0687ff 0x712242c35d009d 0x12f63d187330e62 0x11da110c2210a11)) (q (w 0x1bc4368846507ea 0xfd64fb83bd0876 0x261c06f84ab1565 0x157464b44659356) (w 0x1e8c1fa8a210346 0x11942df8b8d1266 0xc444fb839b0796 0xfd601b8a550ec6))) (q (q (w 0x1ae456182270441 0x1084551834d07ae 0x17c42ae8b731af2 0x29544fb87730de2) (w 0x119651083f5006e 0x37ba23bc3f516e5 0x180c309806306ee 0x106c23283f508ee)) (q (w 0xf144b0437788ca 0x1c9427e867687eb 0x1ee430980630a1e 0x15746f78b730b86) (w 0xf141fa86f10be2 0x2b241bb804f06ba 0x1fc43f58a6d1582 0xffc56584890fe6))))) (q (q (q (q (w 0x261a031c7a113ee 0x13a031c06303de 0x18c23a435d9b96 0xd6e1ad804e80c7) (w 0xc7a0e6c51f0399 0x37c17d83a9169a 0xfd6031844886ef 0x521e2c3c5009d)) (q (w 0x7021ffc5390d26 0x9da0e0c67f0d76 0xfc02742778b2a 0xcfe306833e8893) (w 0x2af2180c3030601 0x1fb4181cac90296 0x11d63f6898888cb 0x195a23bc5f30a91))) (q (q (w 0x110c5e28bdd007a 0x1d343a785af0db2 0x27c2263c14d0983 0x106418b84010dea) (w 0x136e38c873e8803 0x1e5c2f584650e55 0x1504188840d05a2 0xc0c3f6899488cb)) (q (w 0x150423285a3018e 0xdac4c183690192 0x261426082d088cb 0xc443d084651646) (w 0xdac4c183690192 0x1f2c18c824e88cb 0x2d044a388630a9a 0x18421a888f1122)))) (q (q (q (w 0x127424a8deb05a6 0x13f427b89711916 0x1bbc3798cf91a7e 0x262c3a682270926) (w 0x1eac705876d0512 0x31c3b4852900a6 0x25dc36c8311130a 0x147c33c85d70bd2)) (q (w 0x131a127c9870f6a 0x135c34a42898622 0x93c047871f19f2 0x175c36c835312f6) (w 0xa243da851f0cf2 0x260c594899506d2 0x31b2127c7a11312 0x147c1828d4300aa))) (q (q (w 0x324232824e80ab 0x20c4390424f86d6 0xc6637788168513 0x119639484a50e41) (w 0x7a46bd831912dd 0x1eac17d86d908ea 0x107c1a9897b132a 0xc661b5824f1306)) (q (w 0xc4418c84c71309 0xc661b5898306d2 0x25d418c80af1325 0xdac1278983083a) (w 0x190c060424f8192 0x8ac14f88688183 0x8ae1f78b650e0a 0x34aa14fc4690929))))))) (q (q (q (q (q (q (w 0x324a18cc6c508d6 0x1112234c351006e 0x60c01742ed85da 0x242db807118da) (w 0xd02017c441095a 0x19e20c1c3f5003a 0xc0a1a0c6770bae 0x1fac61943038306)) (q (w 0xd0425c40bf817e 0x11163208dc28883 0x2abc23ac7eb1561 0x1bc42f88728894b) (w 0xe7c64844c18d76 0x7560ea82e50876 0x2b02263c02b00c5 0x1fc44ca44e38056))) (q (q (w 0x13d623483511312 0x295227bc14312f5 0x140670585990056 0x1db41b4835f0749) (w 0xd346a543a58a02 0x1e542c9810b04ea 0xe944f086bd0eda 0x10f2085c501082e)) (q (w 0x21040854275869a 0x105a085c76d0a02 0x382c08585af0b46 0xe9602e87268217) (w 0x140653187ef1495 0x2682281c10b14c2 0x1c3408f80b10c0a 0x124c1d286ef09ae)))) (q (q (q (w 0x124e2bf867f0cce 0xeec0b081e9031d 0x47c14080b11342 0x278437786f50de6) (w 0x1ca402085f88163 0x136c05888090d06 0x16d42bf870d0e1e 0xd7c1bf849309ee)) (q (w 0x14a433f8a630f56 0x16ac529859f14aa 0x1af4705810b14c2 0xe92058c7950eda) (w 0x124c058827d0cda 0x1eac281835f06fe 0x19fc3b6879514c6 0x14a40858a610d7a))) (q (q (w 0x16ac529859f14aa 0x1402058ce0b14ae 0x42c53080b106d2 0x42c4a58a608163) (w 0x1db413a40b18162 0xcf42d185990217 0xd5c4148a790056 0x47e70580b106a6)) (q (w 0xfc0df82290215 0x1fec3fa8af106ae 0x1ffa085c0b1023e 0x47e01f83570346) (w 0x2b520b0c44d001d 0xc560418f80a6 0x8a40d3811e8347 0x19fc37884a7087a))))) (q (q (q (q (w 0x29ba01fc03f0d7a 0x1fbc565411f9046 0x47c2dc87b6834f 0x382c01f818f06a6) (w 0x2c41ab810b0162 0xd641a9897c807f 0x4bc1e686708163 0x13f4354410b8c8e)) (q (w 0x29e28f80a6837f 0x8a638684710d51 0x265213ac5bb1329 0x150413a805f0b72) (w 0x1dc46d2405f9c16 0x1df4022839284eb 0x52a022c545086a 0x26542dc8003112e))) (q (q (w 0x29ea13acacb04ea 0x1caa13ac27506be 0xfc17d831f0756 0x14a42c08476867b) (w 0xd5e001814b0eca 0x3444dc81c71ae9 0x4ec0eb84af12da 0x30cc20880710282)) (q (w 0xd0418280a70bd2 0x1d242a58d291b06 0x24b428f87450e8e 0xfc19687951b4a) (w 0xdac53d85bb1422 0x204c4ea81dd0d92 0x2b5c1b58a7b0756 0x2bf440c88e706ae)))) (q (q (q (w 0x1d9419e88831112 0x13c56580030296 0x265401f805f04ea 0x654310818a814f) (w 0x29ec01d84d303c6 0xeac0ac868307f2 0xc8418f82070736 0x2b5c23b88e91036)) (q (w 0x1db433f86bd0a9e 0x2ac42c1885d1372 0x1d942948541014e 0xbec56580030296) (w 0x265401f8275009e 0x29e22886568077 0x24a460887ad1aad 0x1e4c19680570fb2))) (q (q (w 0xc0a587650a52 0x34446f804481a3 0x1d9425d84b11c7e 0x1db466f868d10f6) (w 0xec17d83b701b2 0x16044338ab100ae 0x28b413a804f065a 0xc0a5852900be)) (q (w 0xee01f8ae91596 0x1af40aa8009014d 0x1e5433f83930076 0x9d4196805f0a82) (w 0x16ec706403b807e 0x62a01dc9950076 0x153c56b4045868a 0x382a01dc9950076)))))) (q (q (q (q (q (w 0xee01d89950b4e 0x13a02fc40d0e55 0x154c6d240d186ca 0x4ee01d8abf0ede) (w 0x4ec44088771595 0x4ee56b803b157e 0x4ea0a0c64107f9 0x17c01d8abf07ee)) (q (w 0x17c2a88e0a80bf 0x155202fc03b157e 0x4ee3b785330b32 0xec028805f02b1) (w 0xda43fd897c8077 0x116c2b3405f86da 0x1fd401d4115822a 0x129c0158d8882b3))) (q (q (w 0x90c3d0805f0fca 0x26220c5c36d130a 0xdb44c2818b1672 0x261a0c5c6cb0f2a) (w 0x1fb401d41c78056 0x78e1b5898683af 0x25f413ac7ef0075 0xcf61b4836d0643)) (q (w 0xcf40c7836d018d 0x264a19ec18b0a82 0x62c2a080c700be 0xf6202fc36d067a) (w 0x9d44c9881f0b3e 0xdb401d86cb00be 0x17e3d0824316a6 0x382c2d3859f1311)))) (q (q (q (w 0x9d61b589888317 0x1e541d2866704f9 0x1af433f803f065a 0x114053427d9c16) (w 0x44004839f0206 0x33c13e81550e1e 0x25bc0f480c512e2 0xcb42948583038a)) (q (w 0x1db402f85410f82 0x1af400f836b0cfe 0xbec23e803b0f2a 0x78c1af803f009e) (w 0x460c58275049e 0x9d41b58b391309 0x1e54008801f8d7a 0xfe0d18ab48023))) (q (q (w 0x1504022c3b9018d 0x63c1b58989003e 0xc84008c7950022 0xc0419a401f9326) (w 0x29e19680570672 0x262400f83f70089 0x443f78a6e803f 0x169c27140118076)) (q (w 0x7c008818f094e 0x29e2008c01f0a9e 0xee001801f83ae 0x29ac3b785b31b49) (w 0xee53680110076 0xec2d384a7003d 0x48c66e401f8022 0x7e1b5801e8077))))) (q (q (q (q (w 0xac022c1d71325 0x112062c011003e 0x4400f805f087a 0x7c022801080bf) (w 0x1143b5834c808b 0x261c3618c1300be 0x93c00f847d018a 0xc9200fc01f12fa)) (q (w 0x56400f40458a6a 0x1c1c69540118022 0x14542858be8803f 0x31600784f280bf) (w 0x33e535800314d9 0x842081c0150189 0x7840b941559682 0x62e1278a6882b3))) (q (q (w 0x7ec02a86631a95 0x38143d3874b0e9a 0x16d436d80110ed6 0x1543e1805280ab) (w 0xdb44c14055849e 0x14a02ac0550347 0x79431340538fde 0x12d4256866f0cee)) (q (w 0x1e9c3cb80c683af 0x25f20fdc76b06da 0x7ec029427586da 0x7ec307805283f7) (w 0x15413a851f0cde 0x68c36f85b506d2 0x183c6bf40539066 0x68e3cb8c6080ab)))) (q (q (q (w 0x2d4a0fdc513050d 0x11ea13ac7a1081a 0xff409d427d8986 0xc962278c4e8643) (w 0x2260f382f50111 0xe120f3c0f11ba9 0x110c305433d8736 0x3ec02743458b62)) (q (w 0xac6a38a2a81f7 0x196c13a8a171442 0x28b40b58d5086af 0x2eba1afc3571452) (w 0x3a1451443658a32 0xd7c4bb437f86ae 0x28b21afc37f142e 0xd7c510437f8fd6))) (q (q (w 0x28a41bf8a2b0056 0x1fc4516435786ae 0x6921afc3571446 0x288c1af8a2904ea) (w 0xc2c02741a586ae 0xd5e3a18cd88617 0xcfa1afc7790efd 0x18aa19fc5ad01ea)) (q (w 0x494623437f8226 0x3de07b804e8727 0x3fa195c32b009d 0x39c02740ff8622) (w 0xca6194804e81cf 0x13a1cfc777009d 0xd2c027436186c2 0xe9618883d28697)))))))) (q (q (q (q (q (q (w 0x13a1dcc3bf009d 0x85c02742138426 0x86610c804e842f 0xdc21b7c31106dd) (w 0xc4410d43718622 0xeee650804e8437 0x13a1dfc3db009d 0x6a402743cd9626)) (q (w 0xf4e5bd804e8353 0x13a1ecc91b009d 0xc4453e43db93d2 0xfe6247804e87ef) (w 0xa4213cc31104f1 0xc440b742918622 0x104618885ea82df 0xbf2136c26d009d))) (q (q (w 0xc4405442fd8622 0x7460e8804e8153 0x101a21ec3110cad 0x15c402744078622) (w 0xb1618882c4889b 0x13a11bc237009d 0x1a4027405b80b6 0xc1e188830680d3)) (q (w 0x13a22dc3110c61 0xc440bb40ed81da 0x30e061804e82ef 0xe420e1c1c3009d) (w 0xc4444543918622 0x13e0e0804e88ef 0x2b1a0e0c3110689 0x3cc556431187ea)))) (q (q (q (w 0x23aa079cac715de 0xfb4437434585f6 0x203441b811907d2 0x81c1c24007800e) (w 0x1ca426586848233 0x1de4372448f8de6 0x2512249c5950a66 0x2bba253c5d7099a)) (q (w 0x1dbc22f44b18ba6 0x1f7405f846e88bf 0x183c300860d08be 0x1b3459b40bf92fe) (w 0xdb42dc84118822 0x117e55d80d11576 0x245419b873b1a49 0x12ee49d8931112a))) (q (q (w 0x29bc55280af15a9 0x136453044c393f6 0x2af456a89d31592 0x271426c88428997) (w 0x121a269c03714d6 0x379c30781e1105e 0x29544e18a4b0b2a 0x1552243c4d314a6)) (q (w 0x226415d8e1b1932 0x14cc3cf83c71b6a 0x134e4fd812f0eea 0x295c269859b1311) (w 0x2b0453789cd156a 0x2b52243c4cb090e 0xac5308a7908d2 0xc0a54469890e))))) (q (q (q (q (w 0xdc0b5897a8297 0x295a265c063090f 0x9a40a584cb09ea 0xc3416f44cb88d2) (w 0x37ba16ac2e905aa 0x6cc14087bb071a 0x27940678647025e 0x96c1448bbe85bf)) (q (w 0x90c5258a8d1872 0x13ec2ea42898df2 0xa243ad87570afa 0x279416a82df0df2) (w 0x4bc32381b50f3e 0x9a45378a4b019e 0x25f2144c9c50a82 0x2714537828903ba))) (q (q (w 0x10bc159810a8513 0x168429d81b500b2 0x258c6a988db07aa 0x5d454d806712fa) (w 0x29a42c88289142e 0x191c4f287610f02 0x33c097879f14de 0x2714525854104d2)) (q (w 0x90412d82ee80b3 0x314235875b151a 0x15d42bb843100be 0x5a42bd8e251466) (w 0x1e7c09780590b3a 0x292c0678a6f0c8e 0x9a426589e5138a 0xaac15884690a82)))) (q (q (q (w 0xa9c1f283f307de 0x1a5c697405987ae 0x1e4425d405f88a6 0xd3c57740c5844e) (w 0x2e345a086e8819f 0x67c5fa410b8ed2 0x940a787a50852 0x37c0bf8179051e)) (q (w 0x1da41a288891032 0xce2012c52d0e62 0xcea097c1990336 0x20920a7c225021e) (w 0x53c1478083100e 0x10dc0dd812f02fa 0x1f2c2a380250872 0x71439887370a5a))) (q (q (w 0x17f406f810b111e 0x2224473881905f6 0x1da41a2881b129a 0x12d431381f6804b) (w 0x1f7c33c4083895a 0x1b3c340412f98fa 0x86a0a7c43f0de6 0x20246a2803d053a)) (q (w 0xf63a6874f1ac6 0x18cc24f41698f4e 0x78c56341758d9e 0x10440d38ac882f3) (w 0x5e453685b901a2 0x5f6563836d158e 0x5f456087f51595 0x5fc0f18a6c82ff)))))) (q (q (q (q (q (w 0xac1fa417f958e 0x66e0158ac68333 0x67e1a88bb514bd 0x213443c85b11281) (w 0x1b3c0e041a793b6 0x133428681028377 0x69c4ed85350383 0x13bc08141bb8376)) (q (w 0x1b5c5a3849b099e 0x1d642d884430ef2 0x276c42688790a6a 0xac0bf41c5834e) (w 0x6ea120c19903c7 0x7040d441bb838a 0x276c29a81a70376 0x6a635f8d5c834f))) (q (q (w 0x2b4c0ddc67d15d9 0x1254035842e8383 0x1dc21e41c5893e 0x10bc54b84330936) (w 0x110c1dd89db109a 0x1de42d881a7048e 0xdb40b442698d9e 0x16c40d387790776)) (q (w 0x20720b4c4430d9e 0x220c17d82270226 0x29dc1a8819f14be 0x4fc13e89d10ff6) (w 0x34cc56d8ad301a6 0x26d457683b302fe 0x67e3fd8a76827f 0x67a09fc13f1451)))) (q (q (q (w 0x2b4c576813f06ce 0x176c303846d02d2 0x540d4849b0bae 0x79c1dd826900d6) (w 0x147c1c184cd178a 0x91c36781c50a1a 0x276c2d88779034e 0x5ea09fc84d0886)) (q (w 0x1fac56b41698fe2 0x181c0b487e702f7 0x150423e806b002a 0x143428f8383099a) (w 0x1de412386cf038a 0x69c09f884d13b6 0x5ba09fc4430b62 0x10cc24d862500ee))) (q (q (w 0x147c09f842f096e 0x91c36781c5099a 0x69c1dd81e70706 0x1de442689db0b62) (w 0x1bc4095413f8886 0x6ea095c62503b2 0x93c08f416f829a 0x11f40b78ad315aa)) (q (w 0x5ec56a416f8a3e 0x5bc0b4c169033f 0xc403c85630e9a 0x4ac29a8607178a) (w 0x133428f85230a1a 0x4fc221849b092a 0x1fc4028416f8d9e 0xac24b847b06ea))))) (q (q (q (q (w 0x19540b785410ac2 0x2e0438e812a834f 0x6a63ee86cf0886 0xfd432a87f71b5a) (w 0x183c27141a7834e 0x67e0d3819f038b 0x6412e84f90e4d 0xcc14e80ff0436)) (q (w 0x1d3c6b18681178a 0x4fc22187790e9a 0x183409b851f0d9e 0xc403c41d99286) (w 0x19dc1c881f1178a 0x4fc2218d43039a 0x7364a1851f0d9e 0x46c0198019085d))) (q (q (w 0xce426867f06ea 0x76401981cd0d45 0x4dc30681a7038a 0xce0b7819f1286) (w 0x1cc01883911789 0x2fc0bd40318886 0xcc05f81a915aa 0x304c0e04033834e)) (q (w 0x142039c0bf0d9e 0x6a4039417b8fda 0xf72039c033017e 0x13e4708821b04ba) (w 0x11ec2468031092e 0x5bc36784430b96 0x5ec569419f80e6 0x2bb40cf846708de)))) (q (q (q (w 0xac019816f0a82 0x5ee0398033158e 0x2bb424b81cd1959 0x5ec1ba8b5b08f6) (w 0x1cc019816f0886 0x14c01e814c8067 0xf6367844308fa 0x13e401e8bab092d)) (q (w 0x442e5847b091a 0x110c0b780730066 0x250c31240338d9e 0x11dc3ac806d029e) (w 0x116c1838bc50dc6 0x110c3bc80330012 0x3fa019c6cf027e 0x155c3ac853705b6))) (q (q (w 0x110c3bc80330aaa 0x52019c6cf027e 0x10c40a7806d1972 0x10143ac853507ee) (w 0x1de4426855501f2 0xf601986cf0886 0xfdc218850d0931 0x110c42685370206)) (w 0x538d9e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,16979255381),(3,17614015394803177156301048845757890564),(7,119860593524869),(8,2040039),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,123703179010133),(15,70125999554385140944257157),(16,139104664338552),(17,136902150914102),(18,1393940869254970563464071082348164324404748317),(20,1135033563357323369),(21,2072663),(22,126033025614159698469126149),(23,8301998716202987495557),(24,70125667490465565402767413),(25,972894630990544949),(26,8486511172590022500448),(27,139103321989303),(29,7969961827575153287321),(30,990910679573143605),(31,1139533865390080096),(33,1335399),(34,9002997515050206601364),(35,106113677393950),(36,1008916275814670423),(38,314473344264642980203125465119),(39,15503564852),(40,11073994836),(41,65894316432344375341645877),(42,1139534415682773193),(43,1491011),(44,4686031507602916499503),(45,9335070434673411792948),(46,74357719601440902302056625),(47,6288096687799387399363561903341623),(49,117660697174102),(50,127007486189744),(52,1139508573870653492),(55,421967749017621098016838501415330152333316),(63,386578382959305066761281567924922548912145),(64,299614738804488115303301300246),(65,76170628643448888942133404),(66,1022658462838857901531946696754),(67,1139541561568633005),(68,7674768878700193783944),(69,68009715161149554038136982),(71,1013428127551529120),(73,389300641935207681905832873525591345864708),(74,136902150684724),(75,8781663611061588770958),(76,14905446628856175190060),(77,99139259480963673385107464),(78,9150598493085333971064),(79,37222724788103240020365959704943403144),(80,711652309847171095),(82,16644571233),(83,6287839163020111044943508718927876),(84,626465669999509052758724640821),(86,74357239909522245437087894),(87,1139521219596877986),(88,16711606336),(89,16711688246),(91,16711606324),(92,515044718053547161499015979150),(93,421986027383414278394050515269844455432201),(95,123709488275657),(96,9224385467181551575197),(97,71939794170722952454520884),(98,113945095885355379990126633),(99,139102583947416),(100,16711688244),(101,9335092949372880093353),(102,1121501870599700534),(103,136347495702615),(104,16711360564),(108,14647097636781151133702),(112,2352977417163207257737134935973893),(113,1035947774888738918),(114,1013427027301343385),(115,84122639949876),(118,1139534963693428788),(119,3456759802610970310560007358970267057571020804),(121,614082944396415370498501705813),(123,117108257234996),(125,117108525670452),(126,1040449724912705683),(129,981900731069595794),(130,8302007728900270465183),(133,126033911292098154500366356),(136,136902083084342),(138,103366625961301252696891399),(139,9335151500564068843677),(140,139101375791141),(141,1108012517094449353),(143,123158188236896),(144,886400735498763035595321565225),(148,968361341193584766),(149,574471886228757649197180223644),(150,841892323336617778176846110740),(151,626472621581226255008058835064),(152,71939609662750368669941926),(154,9076811514592278274198),(155,123709756711113),(157,1121517267924459716),(159,14295834777),(160,8302039254097997709509),(165,8322211925),(166,136905708183753),(167,134155586871497),(168,1076479072627450006),(169,8191219112636886548508),(170,69288362302273860338241681474954887174),(171,127008694264009),(172,8302007728900069138591),(173,9335151507164225872040),(174,1013430326172065945),(176,119860593467525),(177,1032478869355378396349382189109),(179,123153423269953),(180,16913268857),(181,1139534415212847257),(182,614086269680406192556596240504),(184,9150598491985956544632),(185,8302007728900068868255),(186,8043753304170949574789),(187,8486515696535984087093),(188,117660697165910),(190,1013427574171172950),(191,117658012811350),(192,93700237089895309034037289),(193,1013427578130636921),(194,8302034751047790502041),(195,1013430876934693071),(196,1062972121566273712),(197,136902620020800),(198,51177732271744540592822693277680771078),(199,138555176222816),(200,9150598488138068787264),(201,1135044005563695168),(204,16980295801),(205,139104865665144),(206,8456511577),(208,11363433064927097757716),(209,9187491979034535583942),(210,1376296),(213,139101979844796),(214,9187469458837173674137),(215,1139531666299666601),(221,138555109081185),(223,8560329704324594188454),(224,138555109933176),(225,138548733771828),(227,16980295832),(228,8376892688969730191000593328693289),(229,1008889885388103765),(231,299612924825390811113144623135),(232,1139531663682060340),(233,4503239674595318867594980774559892),(234,66498041319243261653786772),(235,623989790068512244248981659801),(241,139102583464056),(245,8523409190731657134287),(250,2109625641027444592700024500305942),(251,1013430876934627488),(252,8302025742199201210521),(253,76473265886179324631203985),(254,16980402364),(258,16980189347),(262,1315075283132653572),(263,1315079681447600132),(264,56494542842844045061542538519756570630),(265,11342749748),(266,1040455223410761924),(267,11611185204),(268,11074052148),(269,774711505958502453),(272,299617156656059776273589116966),(273,139104798736604),(276,1044962121573064870),(277,70622499146272975151635090492348579887),(279,1139534414273028249),(281,15033630785),(282,102266460979345),(283,972894630654926900),(284,37782178881774034973245469),(285,123158188204128),(286,1139547059529613432),(287,819750800968704134),(288,16980295833),(290,621515421257923492424256774349),(291,73752444949314405024342149),(292,8265109703064537825376),(293,1013398437112578076),(294,1139538263839187145),(295,16711688264),(304,11437841569857290018857),(305,1013428677710028960),(306,139103322054832),(307,1139534415078629529),(309,1062977069368598703),(310,1044959371853865012),(312,8302021240249243664543),(313,105565935476894),(314,16711688232),(315,1013430327111753888),(316,864795044049289269),(317,9187491979583754051737),(319,8560262141533687955592),(320,102266259734690),(322,99139628564472732379062342),(323,76473265890690621108625570),(325,262470492295739760873408970758),(326,103366958029716727928602697),(328,702645110458195989),(329,127558785278117),(331,1013431426489106595),(332,139104932782281),(335,70125667467950870096281735),(336,16980435107),(337,1648386740300013614),(338,584371778990724007074964283556),(340,13872496542763081990185),(342,557140423225784329681402740870),(343,8486484173537817460935),(346,1008912429671514166),(347,7084207323526202368121),(348,123158255820896),(349,1139532216055480416),(350,134156258173124),(352,7261949422343466637973225424478281),(354,851272699623800885),(356,6715326495144419672197),(357,1130522268155822230),(360,16712122584),(363,14610298719827592028177),(364,7121298999747663904928),(369,869296994543485073),(371,9335047913926496329892),(373,76473265944738765915865238),(374,1044947826982265005),(382,7084410015748688412725),(383,1139538264241963181),(384,262463237633895815541051154436),(385,1135030815518523513),(386,8302007725051375820960),(388,1135030259923492960),(389,12013690932),(391,11363577191111229612061),(392,16644751446),(395,869299742987010207),(396,8523368657784785150085),(397,1387141674136010772),(398,1135043454063018081),(400,9187469460486575792334),(401,1013427027637182621),(402,9002984003701568602245),(403,127008023060646),(404,11074183220),(405,9002857882567748780084),(407,1135013219238117430),(408,136903627096148),(410,1396149973036613654),(414,139101375594557),(415,1013427027905290373),(416,1013430327178821792),(417,657599221734547577),(418,93091568137790504435097629),(419,9150242659781672165501),(420,7859245309593845407878),(421,12282175540),(422,9335151506614537322696),(427,138004548583588),(429,12953395252),(430,139102986444852),(431,1040451374985887949),(432,11342651444),(433,609134207144267341509550129302),(434,1139534415682797773),(439,864791195288797237),(440,1116998272919339061),(441,1116992774421545013),(443,2352969983477604496554597858672669),(445,981897982156275784),(446,7261870196599025378302320429162534),(447,255042247670882120309248696351),(448,114856106887287382635020348),(450,139101375791268),(451,13872496543862660702281),(452,1139534412461129885),(453,11363757328498919055401),(457,8523364153085175996551),(458,1013428127148482695),(459,4990042280206309504228332823298182),(460,1116972980930379901),(462,136905708208329),(463,16980549684),(466,7084401006900166230069),(467,557138912105542943020330582088),(470,103669226418631032005124134),(472,609133602681357510002217107588),(474,126457260597391),(475,217903744076398367667885776903),(476,139100906020916),(479,1139514621251829812),(480,139102113833117),(481,1121531562716471449),(482,139101174472756),(483,1139516821281816738),(484,657599221734514753),(486,7969952822025367101492),(487,89464347903039054343880711),(488,8302034752697594519705),(489,1139548159443738676),(490,1013428126947205273),(492,968358592548855860),(493,9335065929424986906676),(497,123158188253309),(506,14362288214),(508,139103321694260),(509,16710983744),(510,119861063303365),(511,74357239914028594649202823),(512,8560325184231218364575),(513,702630817612669013),(515,5756068781163868618805),(516,106113140768822),(519,9298172442373052661881),(523,1139528367697477686),(525,139103322153129),(529,80273342496835),(530,127007486189734),(531,12617996333166656675859),(533,139102986469545),(534,887298196832829572),(535,896305396087570564),(536,950348591616016516),(537,124804368744580),(541,106115355779234),(542,9187496469986557329461),(544,68010047283624719485788320),(546,1013430877136019657),(548,15503646772),(549,626473226745202405267799023778),(550,8117540287063797563444),(552,954875284611965060),(554,93696437024583479422476329),(557,702645114753835061),(558,812120101642945076780481970183),(559,9335065927771692662868),(560,232759326963799324054486687775),(561,702630816807034901),(562,8707908164361785835694),(567,9150598491986426708088),(569,8191327264457945718919),(570,109959552376904),(572,1035941177416278150),(575,9076770979995400216723),(576,8265100695865148883040),(577,215421213909605466986906886161),(578,12953264180),(579,1139534415212847158),(580,14362288247),(583,127557107581092),(585,8302025744948517314766),(592,626468995062089370050976153762),(593,1135023662853529684),(594,138551887863880),(595,9150589484786903531640),(596,1013430876867518617),(597,1139534415078359193),(599,923326993851793540),(600,138555109081153),(601,932334193106534532),(603,986377388634980484),(604,119860593524899),(606,7626495532557135580863269878276125),(607,1013428677710028948),(608,1139537713277968546),(609,8264988089927988740160),(610,76473819401112416920371362),(611,139102583791737),(612,1139544861311574212),(618,6510272577),(624,1062963875161890992),(625,139103255052384),(626,13758963876),(627,421971238626495623837783361260723659489286),(628,139104932864213),(630,136347495702593),(634,12953510009),(642,14647106643980540108804),(644,13872496536165005320245),(648,1013431976446238880),(653,116556621840449),(663,103367843513966311968006217),(664,16980435108),(668,9076811514592278274183),(670,1013423729102020761),(671,7932955736241568268441),(673,8265145769249046364316),(675,12544200349672429617172),(686,1139534414273323170),(687,9335115471769868869780),(694,139104060407996),(698,999917878962077846),(701,1013428127551529110),(708,13758963888),(711,1013430876934185105),(734,16710901812),(735,11363739317949035880468),(736,8301994186211859808392),(739,232759326963785807757710770198),(740,16711876823),(742,309511609325692414004512071709),(743,32039670540121858879045636),(744,89464975227449398050234376),(745,1135043454063018049),(748,103064763508823717417771046),(751,113643491687314119574593577),(752,1035937873914699881),(753,11437445230550093045801),(754,108202919607636518030991401),(758,119688268305299409180672066),(760,139101174374562),(767,139103792021668),(782,8376907544552654404374835960995895),(783,113944653095951862283403284),(789,255042247670882120309248696342),(790,8560262142083443753095),(795,886458763716739102561779728391),(799,130855843791021),(807,136352395354232),(812,1573027),(813,16711950551),(814,102762974726248130400124947),(834,129757942939812),(839,15975344272682642743337),(842,8707908164362255843521),(844,139104932790487),(845,129757943079075),(847,15503909071),(848,58337681351883070110957725),(849,16913006713),(867,16980148387),(880,74961702841850854146039928),(883,9076798001593164415059),(885,105563317854333),(886,1013431975439507609),(900,8560325190828959309989),(901,108206203155103788065808425),(906,131407076245678),(910,1139531116745236676),(917,16711139392),(918,1335416),(919,12886147169),(939,139104060407987),(965,9076798001594171441305),(978,2150098843603716459575852614696964),(983,3991994021428548795075370103158827757202644996),(986,1121520017173192864),(987,12886147197),(991,8191327264458147291289),(995,100063947268150),(996,85770296107036),(1004,3383639),(1005,11806776430441095626784),(1007,9335169517714511872120),(1023,1139547609151111356),(1024,1071986468653228208),(1025,1751936540138848260),(1028,1121526065158439108),(1030,1823994134176776196),(1031,1842008532686258180),(1033,11437373174605322559519),(1036,3514653),(1037,3547445),(1040,96716463925156081685487633),(1044,105561505669184),(1045,138546787393601),(1046,1751958533056086060),(1047,16980386011),(1052,900803496478711893),(1053,5030488230267736517742854200860694),(1055,139104663568468),(1058,3514655),(1059,139102583947348),(1060,139102986444973),(1062,14295834787),(1066,136347764326487),(1067,1013430876934512785),(1069,9187478468785342161058),(1072,1134976381840236629),(1073,3481897),(1074,3547433),(1077,1783483730447679532),(1078,16711139380),(1079,1819512527466643500),(1080,3088693),(1084,7785431311701242953865),(1085,27381252195),(1086,136905708282069),(1087,93696104915636158239940630),(1088,1121517267924459668),(1090,36572293687334791498874900),(1091,73752444949314401802985605),(1098,3547447),(1100,9076784491345179041942),(1102,73752592523266991143714902),(1104,136899466346550),(1106,67),(1109,160950945671151468505186172948),(1111,3547457),(1114,9335047902374241239068),(1121,80273342496875),(1126,3514697),(1127,126035018231867610875183154),(1132,900800198816596040),(1139,3514709),(1146,954843394345042004),(1149,1013430875927584921),(1153,864771401797632064),(1156,1134987379439861884),(1157,80273342496894),(1158,963850593599782998),(1159,819735405523927094),(1160,1035908187637710950),(1161,83572682702980),(1162,3383655),(1164,3481959),(1169,1008886589873487968),(1174,1040455222470844551),(1178,8560262140434176311432),(1182,419247152002633912475140212974032112369668),(1186,1117012568181407864),(1187,3416445),(1188,123708548259973),(1191,3383679),(1215,120960709206217),(1253,12214804599),(1263,16711868629),(1270,8560262138234951377029),(1276,16980082875),(1278,16980336853),(1280,139101979811997),(1283,1013430876867518665),(1293,100059920719903),(1343,287228385538451353318900097044),(1345,287228385649131817761157406740),(1346,139103792021700),(1349,124825059259460919339827222),(1350,7932955736241568268438),(1351,954875284611965093),(1355,1116972980930379896),(1403,1008923978503233625),(1406,3383607),(1410,12617996333166656643094),(1411,11437512784544503603222),(1412,11437373172956055117855),(1418,84120693112872),(1423,84116934918184),(1432,136904835055688),(1435,1139547611433074904),(1436,1121531562716569813),(1438,2941271),(1440,3416405),(1448,8523364151435908554902),(1449,8053588008),(1456,900803498021822473),(1459,7969952819276588228756),(1462,11363739315200122454036),(1465,16980345020),(1467,262470492037476332793191841836),(1471,16643973207),(1477,8560262140434176327816),(1478,3416373),(1480,139103322087612),(1488,725165861937872960),(1493,139104194724048),(1497,9150589481488032718968),(1498,11363757332347545362452),(1499,131407076188334),(1501,15436030071),(1506,972894631594893460),(1509,69823657410009289765077124),(1510,1099005867595538637),(1511,136903425425460),(1514,11437553318590417354790),(1518,1044959372659728548),(1522,9335151498367663227085),(1524,981897982156210240),(1527,11363716799950899028004),(1530,11437512784544503603238),(1534,3514711),(1536,7121298999746992775321),(1539,102762273731957281459183645),(1540,138548666687585),(1544,103366625961301253502320695),(1545,136904768676053),(1551,67102393593621030745907350),(1556,589329584920792348176835461254),(1561,119860593524862),(1565,1139528917520195737),(1570,93696104744499372399837215),(1575,9002984003701568995476),(1577,130857454641328),(1585,972895730301067411),(1587,8302030241949530955840),(1591,1139538264174731440),(1592,103367511454560235886788630),(1594,9335065929974206242976),(1595,1013431976446255264),(1596,8302007728900270194847),(1598,1013428677844263072),(1600,8302021240249377882269),(1603,10201571449),(1609,16912679033),(1613,1135023662853726292),(1614,138550679904310),(1618,1013431976445812881),(1622,136352327770232),(1623,136347831435329),(1624,138551351042169),(1658,108312969494662),(1659,10920940888539839766533),(1660,119860593524888),(1669,9335169515514481582200),(1671,869299194304913553),(1674,1117012568382709880),(1678,2941239),(1682,108202698242201285109932073),(1690,11437445232199360462895),(1695,8302007724501753921695),(1701,16980590812),(1705,9076811512392851906713),(1709,4990042280206309504225034221305990),(1718,9076770979996407218326),(1723,124523196739434889154707464),(1730,139104999973077),(1732,119311306784854),(1733,9003002018649834406021),(1734,9187469459386929922181),(1735,1130525566757953671),(1736,968358042658701438),(1748,136905708437720),(1749,990910679573217428),(1753,589329584920792349826102902918),(1754,9076770979996205965462),(1758,136353804632183),(1776,9076798002144061571207),(1778,1013431975707672733),(1779,1139534415213011140),(1780,8191327264457945768071),(1781,11437553330685045162015),(1783,16980590780),(1787,1008928926910234782),(1793,1121530463204942039),(1794,1139547610493419735),(1805,1008926177124515936),(1814,626471413061271037147977580700),(1817,8302025743298779947161),(1820,4503229787095005882048728666259588),(1824,11363577191111095369757),(1833,71335183601388607151308932),(1836,5111724360241326109880549926764700),(1840,1035941177416278183),(1867,864775245390069812),(1871,84121095684148),(1881,139104194527408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2607348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b600a850d053d 0x2f74291825f00f1 0x10bc219849b092a 0x21340298bc501d6) (w 0x186c304806d027e 0x110c3678033007a 0x14c018817480a7 0x110c019803d0c12)) (q (w 0x9b425940318d9e 0x1143ac810300da 0x213407d8b67178a 0xc411b86cf0ef2) (w 0x147c09540338886 0x12cc2188495089a 0x1b3c426842f095e 0xcc2218031046e))) (q (q (w 0x1b428b862c8067 0x9b43ac83cc807b 0x110c01e803280a7 0xce367803100a6) (w 0x1c7409b81690381 0x1d343d380330886 0x2f7201ec7790d9e 0x14d45e2803d0652)) (q (w 0xc636780310066 0x66401885a902d1 0x5a2019c0310b2e 0xc2201ec59709c6) (w 0x16a401e405389c6 0x5a201ec7f10062 0x33c569406d8de2 0x165c2d78ac70b52)))) (q (q (q (w 0x2b1a018c0310066 0x9ac1df4033819e 0x1e6215815a80e7 0x1a62067c4590c39) (w 0x1e640a640eb8b32 0x3ee2d087be81f3 0x167c0d1853908f1 0x1cf409640ff8f2e)) (q (w 0xaba081c0df1c82 0x1d542b9866f048a 0x4b63f7814a8257 0x3fe00884b501fd) (w 0x12e5fa804b160d 0x139a09bc81b0689 0x2c1c02583a10212 0x1e043b0834516da))) (q (q (w 0x11c4157404b87e2 0x1674267857d19f2 0x19d43a587550f72 0x17a41e9856d0ce6) (w 0xcdc083873d0a92 0xf1401b897b066a 0x5be35c83ce829b 0x5d6284887116d9)) (q (w 0x20bc0478c751865 0xc031417b8b3a 0x5f6001817d0333 0x71c0be813f108d) (w 0x5ac4ba855c82fb 0x2c164417d82fa 0x7dc20e8b728017 0x66a0d1c60f033f))))) (q (q (q (q (w 0x131c0d185ab0b2a 0x42a0d1c1a30b2a 0x22144478207067a 0x11444ca83f1160e) (w 0x12b419681070016 0x260c4c285910f0e 0x8b40aa41a792e2 0xe1c110893302ab)) (q (w 0x26544c583f10d66 0x25c40d3857508e2 0xa442c8850f020a 0x263406389850c8a) (w 0x68c26f817d1306 0x185c2f487630f0e 0xd9c0d24105833e 0x69e0b584c6833f))) (q (q (w 0x69c1b94105820a 0x2dda0d4c32d0f42 0x410885ef0bf6 0xebc416884f041a) (w 0xa441a281750742 0x1d8c196805712de 0x2d0449d881b131a 0x7063c383871266)) (q (w 0x137c17d822b0782 0x24c448a893b112a 0x26540d48243126e 0x260c0d18985070e) (w 0x15fc0d3878702fa 0x1640e041c5820a 0x1c4c10e8389066e 0x19fc36086a50d56)))) (q (q (q (w 0x137c17d87c10caa 0xe1c49d889512ea 0x1e6c23882430f0e 0x6a44ca81c51316) (w 0x31c4c2817d1306 0x68c082857f034e 0x1acc34f898a80b3 0x69c4c180c700b2)) (q (w 0x264202cc1a302fa 0x68c06381058cb6 0x5ac0f141a380b2 0x380a02cc0590346) (w 0xdea0d1c6b10ed6 0xdcc1788c6f105e 0xcb40018aa30346 0xe9a0d1c6b100b2))) (q (q (w 0x2a8c2998595105e 0x5ac0d141a98056 0x6a455080031546 0x32a0d1c05902fa) (w 0x6941788c6f02fa 0x32e0d186b10d72 0x31bc065882f01c5 0x1acc358805905e2)) (q (w 0x32e0d186b9034a 0x2a62ca882f0151 0x106c06541a982d6 0x32e0d186b9034a) (w 0x38e4a2801101c5 0x1ee4637816108a1 0x1f7c3e985f100f2 0x1dcc32d86f11412)))))) (q (q (q (q (q (w 0x16406581a90d62 0x6bc0ad407982fa 0x586010823d0fbe 0x1adc309860301c5) (w 0xda435881a502b6 0x1e401086b102c2 0x8602c81a30196 0x8f203cc02b02f1)) (q (w 0x19044a240cb8956 0x1e40b5899081c7 0x1e603c865b02c3 0x2a820bcc5911309) (w 0x26120bcc1791072 0x15b41cd85bf0522 0x206c30986f71402 0x5f40bc87a31276))) (q (q (w 0x1e401087630f0e 0x5e621a83848043 0x8402c882f19f1 0x18a010c079034e) (w 0x8401582670152 0x1214010c05900f2 0xd72031c98500b3 0x18e03180210c1e)) (q (w 0x1d2c32281eb0255 0x20e44c840798eaa 0xec415682ca8153 0x3c00c84b9085e) (w 0x1d5403c86f707fe 0xcb41e9856d0e96 0x8402c83c502fa 0x191467c412b905e)))) (q (q (q (w 0x4ac309882f00b2 0x12e40998e388347 0x4ce00a800f0032 0x40410181ff0655) (w 0x13842b941018966 0x107c6f7874b0f9a 0x143c010853b078a 0x184c0d1813318fa)) (q (w 0x5f402c882f0256 0x363c6f741a7865a 0xe7c1e281a70202 0x185c03185410042) (w 0x4ac30981a30266 0xcb40be8059105e 0x5442f88eb2834f 0x143c0d3800d0016))) (q (q (w 0x5f419681a30266 0x4ac309882f00b2 0x78463e8cf88017 0x184c41780590016) (w 0x841ad400b8256 0x16406489908257 0x28c14041338042 0x3b2051c4ad0172)) (q (w 0xb8c0518217054a 0xf143ea87530f76 0x4c08040ed873e 0x17c4080c017001a) (w 0x16403185410c2e 0x68e01083c5073e 0x27e439282cd0815 0x69e21083170de2))))) (q (q (q (q (w 0x199c334832d0346 0x150430b81010016 0xf141cf805900c6 0x5ba0d1c2830042) (w 0x8940a6416f844a 0x8406480a90422 0x17a43b0817d00b2 0x2254005865f0cd2)) (q (w 0xe1c4998b411276 0x4ac0d286b900c6 0x69a0a6c1330f0e 0x199c334832d05a6) (w 0x150430b81010016 0xf141cf805900c6 0x25ba0d3c2830042 0x16002821101ae))) (q (q (w 0xde437f82e30145 0x9445b087a501da 0x404196805704ae 0x200a051c3c5073e) (w 0x28c107884f02de 0x150419680570346 0x219400586670cd2 0x24cc5a080051276)) (q (w 0x4ac0d286b9070e 0x17a430b84df0f0e 0x32405481330ec2 0x164031817d0042) (w 0x18405e8b608147 0x81c10c82530122 0xcdc17c832b00d2 0x1b9c4674091873e)))) (q (q (q (w 0x1ecc238879b10f6 0x1e94180898b101e 0x26540488227044a 0x41c196805701a6) (w 0x10841eb814d014e 0x184c05182d3034e 0x2c333865f0cd2 0x24ec4328895078a)) (q (w 0xe1c4998b41000a 0x1e1c09581a50d72 0x1d842f4861709be 0x8406480a90266) (w 0x1602c806302fa 0x410880dd12dd 0x8406480a9000a 0x17a43b0817d00b2))) (q (q (w 0x24cc5a084df0c2e 0x69435c8063070e 0x263409987870256 0x1640be898300b2) (w 0x164309860319f2 0x601083c516e6 0x840cc80c90479 0x600080630a82)) (q (w 0x2c22002c4590241 0x1fb40a5400b87d2 0x16609181b28043 0x295c529801d14a9) (w 0x24610981a480c7 0x28e25684b50c45 0x1e84053c17f130d 0x2f608589328153))))))) (q (q (q (q (q (q (w 0x27fa06bc0a90621 0x1fc448540438086 0x3b668e8d2481bb 0x40608e8125152d) (w 0x3ce2b0801d01e5 0x2a92040c2270101 0xf656b8ab5007a 0x38ca012c3b30049)) (q (w 0xb42090c6150a32 0x2942095c7970b4e 0x1ce46924133827e 0x5be36a81a4829b) (w 0x5fe30c86070029 0xf20ccc1131515 0x6942f2891d026e 0x262452b876306ce))) (q (q (w 0x56c1738e52807b 0xd9c162848f0de2 0xf423e84790012 0x10ec1e2839b1312) (w 0x1c041e589ad077a 0xf1c3878acd0e22 0x262201ec45313f6 0x1c3c01e803506ce)) (q (w 0x13d401ac9fb078e 0x46c5c58e1a807b 0x27ec3ac85dd10f2 0x192c70d411b8d8a) (w 0x1b3c5d541378c9a 0x1b44542415b8a3e 0x69e3b984c88347 0x17fc32d83991211)))) (q (q (q (w 0x243a0d4ccf50866 0x10a0d7c0370002 0x10b40d481b38d76 0x1c5c6d980428353) (w 0x10b410084330d36 0x1b341a341c18a3e 0x6bc48481c1038b 0x6fc14b41c19216)) (q (w 0x7bc33c8677060a 0x7144ba80430b5a 0x6bc484842d0402 0x24220dfc1c11216) (w 0x10cc36685ff0fde 0x10b40df89e519ea 0x7160158cb08383 0x24340e281c11411))) (q (q (w 0x284421681bf0352 0x7439641bf885a 0x6a448681bf11ea 0x10c21641a9885a) (w 0x37449141bf8022 0x6a60df8a970352 0x10f20dfc9090d8e 0x1b740d241a38346)) (q (w 0x6bc1e489028383 0x6be48480dd1246 0x10cc0d781a31289 0x12bc48484b70352) (w 0x2a20d1c1bf0966 0x5c0df40a98056 0x7163268de8837f 0x4da0e3c4f1094d))))) (q (q (q (q (w 0x81405741378c8e 0x7363c68454815f 0x13020ecc787160d 0x12b41af41e38542) (w 0x22628e808883cf 0xd320f5c5b1048d 0x1da41a241f18ee6 0x72635b81c88407)) (q (w 0x382102c7870441 0x1f4403940e18ed2 0x1be105806e80e7 0x692003c8a5000d) (w 0xba40d2420d86da 0x84617881a4841f 0x692109c6d10349 0xbcc0d242178d82))) (q (q (w 0x88617081a48433 0x692115c2590349 0xd540d2407780ee 0x8de12d81a4845b) (w 0x692118c2310349 0x90c11f41a586c2 0x86e121821a847f 0x1ea122c24305ed)) (q (w 0x90c1b7407b8486 0x90e1218370848f 0x1a0436681af152d 0xe7c21981a90de2) (w 0xd0c0d1c1a31212 0x1b34128ca97035f 0x9663fd890284a7 0x196c70d81a304ea)))) (q (q (q (w 0x2a5c25784b3096e 0x32412c425b835e 0x386c14e825b0436 0x1db432d88090d0e) (w 0x6a421981af152e 0x12cc25b84af0346 0xa7410d41af84a6 0x1db4404868704a7)) (q (w 0x1a1c129868084b3 0x96e24282b684a7 0x9762d280770935 0x97e534813f14d5) (w 0x99e03b81c10935 0x9a649d881b17dd 0x68c3fc819f1205 0x6bc0d9825284d7))) (q (q (w 0x9ac21981a90ef2 0xc446c41b3921a 0x82c3d7426d8d72 0x34c18d831f0342) (w 0x16b400d855b0766 0x245406e892301ca 0x24c421884591036 0x1e8c02189111276)) (q (w 0x2364129858b0d76 0x230c21180310ef2 0x68c3af84330352 0x6cc3c2826b04da) (w 0x110200dc1a304b6 0x1a1461486f30e2e 0xc9c35d869f03de 0x7fc10080430cb2)))))) (q (q (q (q (q (w 0x7448681af0b42 0x10cc0d480dd1246 0x76200dc01b11ea 0x83454b404387e2) (w 0x94c06840dd8036 0x10cc0d4876d0d9a 0x6e06e801b152e 0x94406ec6cd04b1)) (q (w 0x9420d0c4330352 0x6bc0ff86870eda 0x68421981a90426 0x6e00d89128343) (w 0x29a20d1c7610cb9 0x93c53c8a6d0532 0x262c1b58a708353 0x88414041af8022))) (q (q (w 0xeac5da41b3841e 0x1dc0e0849c83ff 0x38e32280e280ef 0x86a0e0c59f030d) (w 0x1a2426e829b0072 0x21201cc5190de6 0xe8c6d5886b0a4e 0xb403085c0810b)) (q (w 0xc54189807d020e 0xe6c0428195160a 0x3c430887d90b5a 0x295a016c0e5086a) (w 0x10e08381270086 0x1b1423585a513d9 0x2d4408d8bca80c3 0x11ac07e80610492)))) (q (q (q (w 0x1862d289fb0f36 0xb2c6fb8d4b02d1 0x143422382490aea 0x16940cb807704ce) (w 0xf2c10189ac80fb 0x1fcc53784c30736 0x223c5c681690fd6 0x11f41f8807d0bc6)) (q (w 0x4fc55a8061159a 0xd8c43c827e80c3 0x1e7c0938c630af2 0x65c367806114ae) (w 0x122030c5a513f6 0x356c6b64049827e 0x21615f823e80fb 0xff42aa861902d1))) (q (q (w 0x15fc325864d026e 0x29bc299836b15a6 0x29ba072c7791312 0x113c124411b8572) (w 0x1d2c20e8dee827f 0x37ba0a4cdb50292 0x221c03d86f103f6 0x4fc6da81490e96)) (q (w 0x156415d855b13f6 0x67c0b484810ef2 0x164455a85330afe 0x29bc1b58ad3154a) (w 0x10c4e6407b9312 0x1bc41118de0827f 0x7140b480e502fe 0x2ad4299807b139a))))) (q (q (q (q (w 0x2b4c552857f0b22 0x396537898906d6 0x3784239817f0445 0x13f440041498a66) (w 0x17c40a4865102ff 0x5a44fe81498de2 0x2ad403d80e5032e 0x15fc4fd8aa50b22)) (q (w 0x29bc4c4836b15a6 0x27345c5813680f7 0x121456b80610d9e 0x1ac537836b15a6) (w 0x49403d846d0aea 0x27b2035c57f1312 0x39603d89890afe 0x2b4c242806115ad))) (q (q (w 0x262403d8a6f06d6 0x27340a7813680c3 0x11fc3a0874d00c2 0x39412489230aea) (w 0x1ac03d89890afe 0x1ae367807a80c3 0x86a072c0ed0bc5 0xd439040ed8e12)) (q (w 0x1dcc05786f10be2 0x1ac03089fb02d2 0xdac569807b0236 0x2bda01aca6f1312) (w 0x2b4c01a8ac10092 0xd6537898906d6 0x12621f86cf1269 0x18656b87f30069)))) (q (q (q (w 0x2b542bf86990151 0x10341f1806115a6 0x1f201acad7006a 0xac56a40618a66) (w 0x1bbc2f687ca80d7 0x30442f2868309d6 0x251c48c87350cf6 0x223c44880e5075a)) (q (w 0x2fbc0778099040e 0x1d9411381ff0716 0x1ee0a583ab05f6 0x34d460882a30bc9) (w 0x220c57e87d9122a 0xdac08f407d85f6 0x1584029406b80d6 0x14e56b806b15a6))) (q (q (w 0x5a2035c06d0e51 0x29bc35a8acd03c6 0x844035406d82ce 0x1ac40b38a6f00da) (w 0xf412e898880d7 0x1bc43b980af0e42 0xf627182110d62 0x1f52036c67f034d)) (q (w 0x26638b870f078e 0x59c537803d02d1 0x2b340368168807b 0x15d201ec03d0d6a) (w 0x352c2eb89890492 0x5a427187b9088e 0x122c28685171c36 0xf6035803d0922)))))))) (q (q (q (q (q (q (q (w 0x1c8470d87b90131 0x1bc43b9869f179a 0x19fc0b484e303c6 0x1ae43598211159a) (w 0x1ac44fd803d154a 0x138201ec16714de 0x386c21d806b89de 0x1d543dc87bb0ae6)) (q (w 0x1b64fd87d50e96 0x46204cc1890af9 0x38b406f861f0356 0x1dcc3788035156a) (w 0x3be4d68b730bd2 0x1b46da8137027d 0x138c2cd86190576 0x2dcc3b986f1090a))) (q (q (w 0x1b66f787550e96 0x2e8416c8261033d 0x1b40f880ef159a 0x27ec4fc8b73015e) (w 0xd4452b8485081a 0x295c284893b112a 0x121401e803506a2 0x1e2a036cad71312)) (q (w 0xaec035844b09e2 0x166c2ac87d10f9e 0x34c55a85330eea 0x24ec40d85bf0406) (w 0x121427180350a12 0xb941e589ad0736 0x3be15a89fb078e 0x13c44e680430ae9)))) (q (q (q (w 0xaec03582870076 0x2ad42cd85590fa2 0x206c2df820301a6 0x295c284893b112a) (w 0x3bc3a0874f0f3e 0xf1c4d682e515ae 0x1214036839b0796 0xd44fd84e31312)) (q (w 0x33dc0ba403b807a 0x178c1c580070416 0x219444a82fb044e 0x43c284893b1036) (w 0xec0b4403d8212 0x2f4154403b8476 0x4c0df40438ec6 0x9a4284406d801a))) (q (q (w 0x2bc0f840bd8ec6 0x1bc425080ef96e6 0x151c1cd81788213 0x81c4998b410216) (w 0x6742f081750a12 0x5243a58060821f 0x27f420e81db1bde 0x117208cc59b0062)) (q (w 0x2ec6278007086a 0x34c06a80270412 0x10841cd85bf017a 0xf5c43f81070232) (w 0x81444a881b119a 0xaa4113893b1272 0xc456f85e11562 0x30ec4dc85f10a62))))) (q (q (q (q (w 0x14455f87750b36 0xbec4e5876315d2 0x1e53d848514c6 0xe6c1e582031371) (w 0xf5c6008462804f 0x2b7c2f485e3021e 0x17c407780af16e6 0x206c01388950a82)) (q (w 0x298c284893b090a 0xac0cf8007090a 0x6740b48a7b098e 0x1fc43fe87f700da) (w 0x17c408440278076 0x9c35886b515be 0xac0ce80070a82 0x29ec0b484c7033e))) (q (q (w 0x1fc43fb806d0ffa 0x1aec08440078076 0xd4400340278be2 0xec3f887fd14f6) (w 0x2ee0188ab0800f 0xec3f880071329 0xee278857c800f 0x26206ac7530bfd)) (q (w 0x89c1be409980d6 0x24c448a893b112a 0x5400c801a81df 0x184c301800f801e) (w 0x17fc6378a8e802b 0xe3c3a981b30d02 0x1f040368b731a96 0x6610987730de2)))) (q (q (q (w 0x7c45dd85e1070d 0xe6c231810b1266 0x1ca40d989f90772 0x17a430b80150a1e) (w 0x1c55885910032 0x1fcc55f87c100da 0x7ca084c2130de2 0x15ec00f80770252)) (q (w 0x88438a8bb70712 0x5ec4178bab0432 0x167428f815704ca 0x1b400382130212) (w 0x103401583f50f82 0xb742e840778fe6 0x2b44ea410980ce 0x179450d810708a6))) (q (q (w 0x1c9438080ef0102 0x298c084896d046a 0xac1fa87c100da 0x219435c80070fe6) (w 0x20649889151276 0x398416e87db0a7d 0x163c2bc81b912da 0x26542d081270cf2)) (q (w 0xfd461985190102 0x24ec4578bbb0056 0x16440038adf0552 0x88c3b087f31562) (w 0x16844ca40818eae 0x1d543dc808100f2 0x2dcc6a5839b071e 0x1bc401583f5000e)))))) (q (q (q (q (q (w 0x42474f40818fe6 0x1fcc2d08ca512da 0x19140818995000e 0x20430b80151372) (w 0x24cc432881b1682 0xfd456f82a91276 0x164400387610056 0x30a040c7f31562)) (q (w 0x131410d83bf0e1e 0xbfc0208b731a96 0x19fc29882bd03e2 0x1f0403680810d76) (w 0x1fcc55f802b07ea 0x1de03b87730de2 0x4a46c880b503e5 0xe242bd849d003e))) (q (q (w 0x2eac1618715176e 0x1b3c132817b105e 0x1dc2ce851f02ae 0xfd43e0806d000e) (w 0x7e3f9840d0056 0xf5409882c70155 0x25c2d08ca508e6 0x1c9203bc64508e2)) (q (w 0x20638a8087048a 0x29ac000803714a5 0x10d404d82ea810f 0x23448184dd024a) (w 0xe940b2805b07b2 0x19e4466826f1742 0xaa428c89390102 0x1e40338d5317d2)))) (q (q (q (w 0x88c3a987550f76 0x1bc46a58b730032 0x258c41787610caa 0x21c2c885a10b1e) (w 0x5ac5348a710d66 0x7c003802b07ea 0x16c00f897c80b7 0x401b897a80f3)) (q (w 0xde003805b00f2 0xfc449981550409 0x1acc2c887610a12 0xe6c021821280b7) (w 0x7c0438def1756 0x1c00a850f0bd2 0x3ec093875502a2 0x17a406f805b1496))) (q (q (w 0x29cc53d864509be 0x21c2c88655116a 0x168463e81dd138a 0x1c01583f5002a) (w 0x17c0774043803e 0x24ec44a83f1018a 0x2c7c1548e9700b7 0x10c00a85a10c8a)) (q (w 0x168463e81dd138a 0xdc00a8bbb0ec2 0x164453d802b07ea 0x29c43598007010e) (w 0x17fa01bc01f14d2 0x84c048807303fa 0x25f2021c7c100da 0x121a01bc01f006e))))) (q (q (q (q (w 0xac1fa80370002 0x10410d4001800e 0x14c415e82ff006f 0x1dcc00c86bb0cfe) (w 0x6600380010de2 0x1c3c37884490185 0x1f04036801903a2 0x7c401583f50002)) (q (w 0x1b3c12640018002 0x281c417801f17d2 0x1c000802b07ea 0x66003800102fa) (w 0x11cc08e89491205 0x1c2bd86450b3a 0xfd4000801512fa 0x64003801f0056))) (q (q (w 0x6003800102fa 0x379c307818707f9 0x400cc595105e 0x6003802b07ea) (w 0x84c37a820f0e51 0x10628781d6803f 0x17e4a483950035 0x1d640468039003d)) (q (w 0x1bcc2aa84dd01ee 0x163c3bc83fd097e 0x98c0f28519067e 0x4351401f8b5a) (w 0x1b600089928073 0x1a82039c1e91bc9 0x144c1407983d2 0x1bec39240059316)))) (q (q (q (w 0x16b40c240878a32 0x34009801a811b 0x321c036400d802e 0x5e00080288027) (w 0x1c2d08183081d 0x16c4e9401b8002 0xa65788add14c2 0x2afc4dc802513a9)) (q (w 0xa43f58ae914c6 0x1d8c3d180570002 0xa423a80259776 0x5c3b187a30002) (w 0x1c0f780591776 0x1a014c01b0072 0x2afa02bc0010606 0x129202cc0011936))) (q (q (w 0x176c014405b8002 0x19cc288800f07a2 0x7bc0cf801b18fa 0x15c01c80070026) (w 0xa602d80590b22 0x1b601c819f0025 0x274c04bc3f10bc5 0x26e5788add14c2)) (q (w 0x2b7c4ea803d10fd 0x26c3f58ae914c6 0x1b42ef893b112a 0x400380290c8e) (w 0x15c2b080171776 0xa602d80590b22 0x6c201ec19f0071 0x941ea8123076a))))))) (q (q (q (q (q (q (w 0x144400783d10bb6 0x7bc00d8c7d0ce6 0x164402b80170072 0x1c036805b00b2) (w 0x298a012c0011926 0x225404d87eb0302 0x191c03685df1276 0x164401483d7004a)) (q (w 0x4003805700b2 0x3a012cbbb00b6 0x1914320802984c6 0x1804007409b8b2a) (w 0x23413186730a1e 0x3272046c5ad03de 0x23400940ab8002 0x2b60128039000e))) (q (q (w 0x2b742f187e10581 0x53414640b595e2 0x2d43f58adf08b2 0x24c444a87d9122a) (w 0x42c585091276 0x4a00bc01700b6 0xfd404d80b583de 0xe4003806d002e)) (q (w 0x2b431480250156 0x962428012802f 0xe200bc039002e 0x5e009801706a2) (w 0x165463e82770051 0x1aec247800e8053 0x2f44db82071902 0xe4210839b0406)))) (q (q (q (w 0x1ae40038c7d002e 0x16442ef893b1036 0x4578878100b6 0x1c6c2f48e3280db) (w 0x1e9402e80d90346 0x89435d867f10d6 0x95c12a82090416 0x10ec4b5837900ce)) (q (w 0x3403682d305ea 0x5c3cd8ae5114a 0x24cc5a088650d72 0x24ec44a80ab039a) (w 0x16c02c85910bbe 0x15c01e8af10f02 0xe40f78001081e 0x12a02ec013000e))) (q (q (w 0x274c30a89b701be 0x3c28c81591c66 0xf5c0ec8107026a 0x2b9445280ab00ba) (w 0x206c44a80170f36 0x31f401e85df1276 0xe40f7840f00ae 0x1642c88013000e)) (q (w 0x4578878100b6 0x12e009803906a2 0x1761388649001d 0x1744e9804d065d) (w 0xfd42c5803d0d72 0x12c046802904c6 0x16c0008af1081e 0xe400981ef0ec6))))) (q (q (q (q (w 0x4840074001800e 0x12e0f78c7d1902 0x17f408589330979 0x12c4dc84630766) (w 0x6c2c8803d0d72 0x1d8c02d805700b2 0x1fac00380390026 0xb44dc401b8002)) (q (w 0x1e9439b80bd031a 0xe2c2b483ed00de 0x6640058115084e 0x1d8c17d8113039e) (w 0x225449986b915d2 0x24c43ec893b1036 0x67c204858b0bbe 0xfd4244805d13aa))) (q (q (w 0x23401482630c52 0x43f5801b0b5a 0x1c452801303de 0x5c346805b0072) (w 0x3a000c039004a 0x23c1a0867909ae 0x1b3c34a400b8b3a 0x19e400784d1042a)) (q (w 0x1674047800b0682 0x4003851f00ae 0x2d400080310072 0x2b02000c039000e) (w 0x3a003c98900a6 0x36449e400b8a32 0x5e17d838a8027 0x6e07a87790649)))) (q (q (q (w 0x2afa012c0311305 0x169c4ca402d8806 0x1fd4052816f1c0a 0x79c4a24039881a) (w 0x13620680a4807b 0x3812016c7f50059 0x25fc030405782de 0x314a02cc40708b6)) (q (w 0x8c411b822b0e2a 0x1de444e405b951a 0x1fec415406181e2 0x1a7c01e40398072) (w 0x17fc01b8808807b 0x1b343788d4b0ea6 0x1b608b826f006f 0x1be02687f50661))) (q (q (w 0x16644408d8d00b1 0x1e5c00880598a66 0x1eec17f8280811f 0x1b346a582790ea6) (w 0x3414c808f0ffe 0x26c02c8abc8137 0x1a6202cc7970022 0x1dac036409b8b4e)) (q (w 0x4ac4c9800d0bd2 0x1340378541005a 0x2cda016c0390ff6 0x111407f403982de) (w 0x1b60e0827b0016 0x15a037c6450281 0x9bc4c485a7006e 0x196c006876b022e)))))) (q (q (q (q (q (w 0x63a02bc02d0bd2 0x15c56b80ab8fde 0x16202bc65b005a 0x166047851b081a) (w 0x1f4c366875305fd 0x23e3b580370df2 0xa0438a8235010d 0x1f4c13c80810f76)) (q (w 0x3c37b85191722 0x20bc3b580110382 0x17a40c78087801a 0x1f22056c989081a) (w 0x2b605680b58bfa 0x167c3cb8039031d 0x16405a80ad1312 0xe602b802d0bd2))) (q (q (w 0xc8202cc9df1569 0x21a056c4a9105e 0x1bc09d40b5881a 0x2d4055406f90b6) (w 0x1bc55f40b580b2 0x8340068059016a 0x17f404d818e80b3 0x21c05540b5935a)) (q (w 0x21e05a840d0bd2 0x31143aa8d5313a9 0x220c37e8afd0fa6 0x298c3c88227061e) (w 0x20bc1ac84a9001e 0x2b7c2fe818f0ed6 0x1e5c00880871372 0x16410685e9016a)))) (q (q (q (w 0xb42f480570072 0x38a02bc9910073 0x16609786730a32 0x21e2d081e50962) (w 0x17a40168ad300ae 0x9cc17e40b58072 0x20bc0c3800e817b 0x7c55d40c586ca)) (q (w 0x31407186410c8a 0x81c298401f8b42 0x103416e80811156 0xb4c1bb408192d2) (w 0x16c38a8a5f0e4a 0x8b452f405b8ed2 0x1ca4169837701b3 0x1bdc3ab805b042e))) (q (q (w 0x49c41d405b8ed2 0x37c04040ef820e 0x2f400f80ef00b6 0x1bdc5c883e704f2) (w 0x6e40f6866513a2 0x164322864701c6 0x26d41d4840d018a 0x2d42f4801f8b42)) (q (w 0xb401c8ad300ae 0xe457780390ba6 0x29bc2f98a78805b 0xde42480368073) (w 0x17a44be808f04e9 0xe45354057805a 0x1662cc84a28073 0x262402c85f31325))))) (q (q (q (q (w 0x29ea02bc5c900ae 0xde01685e9006e 0xb401b827514f5 0x277c4308abe806f) (w 0x15c56b8057006e 0x191424940379322 0x3403740578c82 0xde082803680b3)) (q (w 0x15541fe81011b69 0x17d455d8d891b16 0x88c3aa87b9136a 0x2dcc3788d4b0796) (w 0x29dc2f485610ee6 0x2b4c016803715da 0x26d4299806080b7 0x16c2f985f71576))) (q (q (w 0xdc2f4856115a6 0x17a402b867280b7 0x17f455d81ef0b42 0x29dc01b816b15da) (w 0x12a02bc05b005a 0x15c4da804b8b42 0xb453b803700b6 0x36d44fe83fc80af)) (q (w 0x363407481a1024a 0x29e4299813b1102 0x268c2fa85f714d6 0x29bc2d387970bd2) (w 0xdc02b836b005a 0x6b434c803880b7 0xdac2d385e900b6 0xe6016803700ae)))) (q (q (q (w 0x17a42fe805914d5 0x271457e809680b3 0x1d541018d531106 0x1bf42b687d30736) (w 0x12a45258a6b001e 0x1dac4178359015a 0x6bc3cb8059031e 0xdac2f48a7b0caa)) (q (w 0x1b41b589a3041a 0xb401b80570072 0x5fc2b9402d8bd2 0x342c3a5875500d6) (w 0x1bc42f88b731bde 0xa0201bc00d0796 0x341e34039801a 0x166006843a80af))) (q (q (w 0x17c202dc00d03a5 0x341a44061801a 0x1be006840080db 0x1e2040c00d03a9) (w 0x340134079801a 0x360068148804f 0x37ba047c70b07a9 0xed43a581b5082a)) (q (w 0x362429985750aee 0x26440ed81230ac2 0x71c39240979766 0x1ac2af81510aea) (w 0x184378806d0202 0x251404b800d0036 0x29dc41f89fd17ca 0x264455d8d890a66))))))))) (q (q (q (q (q (q (q (q (w 0x36569831d0ac2 0x173a00dcb151321 0x1ce431b869d08ae 0x151c6038439086e) (w 0x223c48b888911ce 0x1e4417d810b0406 0xe5a036c58d01be 0x108400481450272)) (q (w 0x1c5413782cd0436 0x1d2c3aa83570e4a 0x38b405184d1099a 0x1843788b731bde) (w 0xecc57640098ee6 0x1adc036839b0012 0x342a0801b044e 0x26d44c88ae1005a))) (q (q (w 0x297c5698a77155a 0x9a004caef15b6 0x27f401e400d8a82 0x6ec53b800d1576) (w 0x26441a88ad30012 0x23c4e8400994ee 0x24542f183f10fc2 0x1adc101888315fa)) (q (w 0xecc5568a5f162a 0x7bc0148abb136a 0x5ac5768aef15b6 0x3653b89910012) (w 0x48c0ac88991cb1 0x7bc0b585a10c8e 0x1fa43148510807b 0x1a9c09a8701001e)))) (q (q (q (w 0xcdc19c821d020e 0x1e3401e89d107e2 0x19fc35d8aef0f56 0x80c4418afd129e) (w 0x297c00682fb0f36 0xa41d98abb0c9e 0x5ac0f78aed18fa 0x264453b80090b42)) (q (w 0x362768009936a 0x2644307801f15dd 0x1fc4e840298962 0x31f465281dd12d2) (w 0x7c3ef84df0c8a 0x2a54570802d15de 0x26442d089b50752 0x2bf440c8d350962))) (q (q (w 0x37c18788831112 0xbec4da80291576 0x2b6c0068ad30012 0x2b4c0148008807b) (w 0x345694029801a 0x264401e80d8801b 0x23e3ef801e80ff 0x1fbc10e8aed0452)) (q (w 0xc3c4418afd17aa 0x2bbc17d80291576 0x1fc116821714be 0x344da80091322) (w 0xa5413c82448053 0x329439287550faa 0x38c0a8850f1b6a 0x2bbc00f86130fbe))))) (q (q (q (q (w 0x168420687730de2 0x1e7c4c88127001a 0xf452f80290012 0x1da014c0090962) (w 0x2bbc00f87df0e1a 0xa44c8800d0012 0x2bb43f78008801b 0xc4004caef001a)) (q (w 0x41c0db89d0801b 0x150c2f1887f07e2 0x220c6a58afd0bb6 0xb3c16682030f72) (w 0x11942c4839b1a2a 0x1bc405787290e42 0x3455d86cf00c2 0x1e2453b8009136a))) (q (q (w 0x6c52f8adb15de 0xd445778ad3063a 0x3b2006c99114ee 0x1b3c02484e500e2) (w 0x2b4c026800c803f 0x1dd40f58a96801b 0x9c07e83930a66 0x2b4c57787ed15da)) (q (w 0x2644004800d14ee 0x365698aef0fea 0x57463e81771289 0x344c885a503de) (w 0x15ec04740278012 0x2aec4da899101de 0x174c004800d017e 0x9e577802714ee)))) (q (q (q (w 0x3f44968319152d 0x1694006851f004e 0x262004c9910012 0x1d2c3aa806b0076) (w 0x2dcc6f78d0b027a 0x2bb41e580610de2 0x26440048a770fda 0x1fb401b8aec801b)) (q (w 0x2bbc53b8009001a 0x12c006cad3009a 0x5c2013c9910012 0x9c53b808718fa) (w 0x2400681e50b42 0x1b44b740099322 0x5cc157400d8736 0x9e0ee83d518f2))) (q (q (w 0xa6004827512f9 0x1ffa018c6cd0011 0x93c3ff800d0796 0x2614008898b131a) (w 0x265435b82271812 0x304c12780111316 0xa401680310046 0x196c4c4400d8012)) (q (w 0x364be8009001a 0x8ca014c65b14dd 0x3600680090cb6 0x15840d4824f1051) (w 0xa4006847d0012 0x24006847d049e 0x1fec14c882a8053 0x63c32d811e805b)))))) (q (q (q (q (q (w 0x93c14c8029005a 0x36004800d08fa 0x3a014c7ef15b9 0x4ac006402d803e) (w 0x3601980098012 0xc60048855158d 0x5b2019c0090335 0x11ba01bc4ad0a1e)) (q (w 0x32bc018403b89fe 0xf602a823c8063 0x12617d822703e9 0xbd4687809f00ad) (w 0x1adc0e48d768097 0x156283806708b2 0x16a00dc0310035 0xec05c403182be))) (q (q (w 0xbd429288570c7e 0x24c3f489690e02 0x2e344228957002e 0x223c449889501b6) (w 0x44c1f88b0914fe 0xecc314809d13a2 0x2bb404687670f56 0x2a540f7816104c6)) (q (w 0x6c0048ac715c2 0x26440068ad30b5a 0x120c4b4403b936a 0x2b1c0ee81ed13a2) (w 0x3456989910012 0x12ac2e940578036 0x26d401d8a7700ae 0x15e0068ad31322)))) (q (q (q (w 0x7e44a287790089 0x18440f285ad04c6 0x6c02b824301e2 0x2b4c52f80091b7a) (w 0x1165778991001a 0xc604e80311289 0x1084435839b0025 0xce400b83d707d6)) (q (w 0x87c47988951036 0x1da417d85c70ad2 0x255a009c14b0a52 0x1aec3f48adb0d1e) (w 0x1bcc39287290e02 0x3456985190036 0x18a43d583eb00af 0x26d40968a7700e6))) (q (q (w 0x2b1c2c1814b0472 0xbec0068ad30012 0x2b6c067885e80b7 0x1c0435886bb04aa) (w 0x15c39287290666 0x6c0048ac70de6 0xb5c0068ad30a32 0x141403387ab00b6)) (q (w 0x29dc03986290026 0x8e44da81e5025a 0x2b841db89910296 0x160c29480e1152a) (w 0x2b4c00d8009158e 0x20401882fb001a 0x160c11c89b5006e 0x4b453b814b05f6))))) (q (q (q (q (w 0x2b4c0048ac71322 0x106460f4013801a 0x1aec393405780b2 0x14bc14540598e1a) (w 0x14a42ec83ad0a8a 0x1e202dc4590b06 0x43402d83d70116 0x2b6c35b82270c56)) (q (w 0x199c26f805700b2 0x2b842f481710cbe 0x79429483b70ed2 0x160c11c89b51322) (w 0xbec0068ad30036 0x15e0048ac70296 0x4c018808912d1 0x51c0a18057006e))) (q (q (w 0x2b4c2c18239136a 0x29dc0a582fb001a 0x245638991025a 0x5c404e80408027) (w 0xc60f286e10c2a 0x3cc018813d0025 0x8f46de899115de 0x2ab42c18239136a)) (q (w 0x297c17d800d15a6 0x2b1c0228abb0296 0xd4453b40138012 0x2b1c0158aed0fde) (w 0x2bbc00989910012 0x1394176821a8027 0x1bb404e802f0d9e 0x4c00d87ef14ee)))) (q (q (q (w 0x2b4c0ee80cb15da 0x2bbc0048991001a 0xf42e98a768057 0xec52f402f8dda) (w 0x574329808306a2 0x2bb43f78a7703de 0x16dc015802f0066 0x3456989910026)) (q (w 0x245638b7f15de 0x109404280648063 0x1fa43488adb125a 0x58c5fe89570ade) (w 0x14a44478893112a 0x2aec08983f11612 0xd44191865314be 0xbc3f78a7702ba))) (q (q (w 0x1eac01589d10c7a 0x2644018822f15da 0x4c0068ad30036 0x245638b7f15de) (w 0x3400480a8801b 0x6e099897a8027 0x292a015c1931325 0x29aa017c97b06d6)) (q (w 0x97a018c98506d6 0xbec1bf403386d6 0x2841b589c4806f 0xee17d862b006e) (w 0xf64e2836b12e1 0x3a022c0d51a95 0x98c138805d18ee 0x93c12340578b56))))))) (q (q (q (q (q (q (w 0x3400980aa80b3 0x21f456b40138fea 0x1fb4015405d957e 0x29c26a8b5280c3) (w 0xa1402540658012 0x44378806f0e52 0x1840ef82f50d9a 0x724083895d118e)) (q (w 0x25ec17d862b00aa 0x1adc32a897d06a6 0x1cac31781af08b2 0x12e00480a7001a) (w 0x1a04149844f0435 0xf0c378874d0d06 0x1b343b780110056 0x1cac02587ed001a))) (q (q (w 0x8c4be402b801a 0xdac0664023801a 0x340d780370046 0xac01e8009014e) (w 0x1354032800d0062 0x29a011c009014e 0x32015c00909aa 0x97c39740338066)) (q (w 0x2b7a025c00d049e 0xa600680110052 0x12e02587f50175 0x12a00dc3590035) (w 0xac535404b8046 0x34011824f0096 0x1fbc6c2818e8047 0x25f459c874b132a)))) (q (q (q (w 0x1c106816f04ea 0x63a015c00d0012 0x24003800d09d2 0x7740f0897c8097) (w 0x29c0d7803b00ae 0x15a02ac00d0012 0x1fbc4ea806183ba 0x10340148037048e)) (q (w 0x24053832d00aa 0x36a201bc7c1001a 0x16ac3b7897b0f32 0xd643e34055801a) (w 0xdc059811100aa 0x1c015800d0096 0x92015c0090046 0x3201bc00d041a))) (q (q (w 0x156196803300b2 0x15402cc7ef0175 0xac01180370096 0x260c07c897a806f) (w 0x3401580370036 0x3428d80308037 0x261422f818f0057 0x3401180070036)) (q (w 0x1fec395401b8012 0x29c010814b001a 0xba010c01b0012 0x4b44ca40238162) (w 0x6c5a9800d041a 0x1201bc009014e 0x18e4381828d167a 0x1635b878f08fa))))) (q (q (q (q (w 0x5c44187e10c39 0x16c1f583ef10de 0x1da400880050bda 0x141411383fb0296) (w 0x1164024810d101a 0x38400681af0d6e 0x14a417d83b7114a 0xdc00480a70036)) (q (w 0x2a002c00d0e56 0x2e2dc827b03ee 0x2c63386490081 0x1e9c3a5874f0182) (w 0xdac2dc824b1346 0xbec01d8239000a 0x6c0a580030a82 0x840038037014e))) (q (q (w 0x1db436681af0012 0x160068023001a 0x1db4574807d00f5 0x1fbc35b84590d9a) (w 0x2034006814b000a 0x141449083b7021a 0x14a417d80e10c56 0x24053801b006e)) (q (w 0x29c0018029114a 0xe004801b000a 0x6c0a587ef0009 0x2654002c009014e) (w 0x2c00288a08017 0x1baa001c00d0006 0x52c0068003049e 0x265400480a70036)))) (q (q (q (w 0x93c1f1872a800b 0x29c0a5800d0006 0x14c3fd801b0012 0x24053814b000a) (w 0x44c01e400b8036 0x18a463385c71a7e 0x268c0a9824b11f6 0x292c17d82270472)) (q (w 0x52c0c581af0162 0x24053801b0a52 0x16e432a8003049e 0x2c0068005041a) (w 0x6c0a587ef002f 0x2ac4010c009014e 0x34fc4ea40038006 0x1854314800f08c2))) (q (q (w 0x79447d87b50682 0x52c53185cd1372 0x24053801b0a52 0xd6428f80170b72) (w 0x34002800b0006 0x11c02b40038042 0xeb46384005807a 0x1e3c31e83f101ca)) (q (w 0x1cac005c113044e 0x1c01880b3000a 0x161c2c184590d6e 0x29c4be824f04ea) (w 0x340d780030012 0x161c2c08032800b 0x140018009014e 0x116435b800a802f)))))) (q (q (q (q (q (w 0x444030803d04be 0xdac0d780a70062 0x1c006872b000a 0x2e5a98009002e) (w 0x14f40ee83410059 0x34001857f0022 0x1a443f4401b8a3e 0x58c5fe89570ade)) (q (w 0x37ac4478893112a 0xf431e811307e2 0x2c452582270036 0x14a42c187ab0316) (w 0x5c003800b0296 0x1e3c001872b16a6 0xdac00480a7035e 0x2612002c00d000a))) (q (q (w 0xd40e58587004a 0x2e00480a70006 0x265400284e90155 0x2e006800b0caa) (w 0x2654005812d1309 0x2e0028009014e 0x1200bc00d041a 0x86001819d0fea)) (q (w 0x1c0c7804b08bd 0x3400580090042 0x1cd41c085588047 0x223c07280d3128e) (w 0x204c1ef8a830dde 0x1d343a786cd0d06 0x1fbc02e805113aa 0x15fc01484590d6e)))) (q (q (q (w 0x1f0405380170006 0x1dbc00283ab0ece 0x2c011802b00c2 0x340048021000e) (w 0xd6400280230f8e 0x146a010c00d0016 0x14011802100b2 0x4e00980048043)) (q (w 0x1c9c4b682d31041 0x3c24e84fd00ea 0x7943da8341060a 0x2a0c57e8463114e) (w 0x1d3406e881307be 0x7c1ce894913aa 0x2ac4598851f0036 0x5c2bf80110026))) (q (q (w 0xeac2c187690016 0x160400380050296 0x2405380030042 0x4c4504003801a) (w 0x4006800b0006 0x121404d80a48007 0x4ac1ed8ad30006 0xc0e180010006)) (q (w 0x1412081c2800b 0x1fd40c740058006 0x2bc453c800115da 0x404a8aec8013) (w 0x2b4a004c0090006 0x2400080a50032 0x2642005c00901d6 0x324006c001000a))))) (q (q (q (q (w 0x112005c0030016 0x3e00180910426 0x27e2002c0051325 0x12009c0030772) (w 0x1fbc005800d0152 0x2e0008990800b 0x14006c00114ed 0x5c242800a802f)) (q (w 0xc0d240178006 0x6e0008aee8033 0xc4368017802e 0x3244be4005800a) (w 0x14001801701a2 0x26442428a76800b 0x5e001804d0002 0x7e0018005179d))) (q (q (w 0x5e00b80030b79 0x2aea010c0030191 0x7e002801f0002 0x3c00a850f0085) (w 0xc00b80191312 0x5600180e6801f 0x2da00cc0030615 0xc1fc40238006)) (q (w 0xa6001834a804b 0x30a015c00300d1 0xc027402d8006 0xce00180d08063) (w 0x22001c0030909 0x4569400f801e 0xfc4c4809b006b 0x2400b8005004a)))) (q (q (q (w 0x540158038804b 0x17c00982c30032 0x26c01a826502b6 0x7b4292812e802b) (w 0xb2a00cc5a10136 0xe6c6928def08a6 0xcdc20981070e76 0x2bf448a88ad066a)) (q (w 0x19c12a885f10c6 0x6f400c896905ba 0x26d455689d10d6e 0x168441780270002) (w 0x1a341f08015006a 0x26c01282270f22 0x5c00f814b01ae 0x26c006800f0012))) (q (q (w 0x52c004800301ae 0x196c005400d803e 0x344c480c7001f 0x360048017000a) (w 0x52c06b809b0035 0x3400f8009132a 0x40958ad2801b 0x32b2003c017000e)) (q (w 0x5609580030002 0x43f7803315dd 0xcc0c84019801a 0xc00380150032) (w 0x2622003c00d000a 0x3e00b8007001e 0x744c880210f6d 0x1c4c4800f130e)))))))) (q (q (q (w 0x1e006801f002e 0x5c56680110069 0x1c3c01c400d800e 0x3e0028031005a) (w 0x196c007800115b5 0x52c37880d70026 0x2bbc00f87ef0012 0x40068033000e)) (q (w 0xc000803314ee 0x262c008800a8007 0x297a001c0070006 0xc52b865b0002) (w 0x1fbc0174007802e 0x105c0318a6114be 0x5c0018005000e 0xa4001c00314c6))) (w 0xa000c0011322 0x10046 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h12 h64 h92 h114 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2607348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4006,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1587,Z2356⟩,⟨⟨Z262,Z3559,Z262,Z262⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4081,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1822,(R u114 Z2588 114)⟩,⟨⟨Z507,Z3754,Z507,Z507⟩,(R u57 Z1248 57),(R u101 Z2000 101),Z2806⟩,⟨⟨Z700,(R Z3927 u12 12),Z700,Z700⟩,(R u21 Z1456 21),Z2224,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z942,Z4024,Z942,Z942⟩,(R Z1656 u128 128),Z2376⟩,⟨⟨Z335,Z3609,Z335,Z335⟩,⟨(R u85 Z1111 85),Z4103,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u37 Z1873 37),Z2630⟩,⟨⟨Z544,Z3821,Z544,Z544⟩,(R Z1312 u28 28),Z2055,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z741,Z3945,Z741,Z741⟩,Z1506,Z2256,Z3052⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3458,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z985,Z4044,Z985,Z985⟩,Z1751,Z2409⟩,⟨⟨(R u1 Z414 1),Z3647,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u85 Z1158 85),Z4124,(R u85 Z1158 85),(R u85 Z1158 85)⟩,(R u37 Z1910 37),(R u114 Z2677 114)⟩,⟨⟨(R u92 Z605 92),Z3870,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u92 Z1372 92),Z2117,(R u121 Z2930 121)⟩,⟨⟨Z785,Z3964,Z785,Z785⟩,Z1536,Z2272,Z3158⟩⟩,⟨⟨⟨Z141,Z3509,Z141,Z141⟩,⟨Z1038,Z4063,Z1038,Z1038⟩,Z1785,Z2463⟩,⟨⟨Z479,Z3708,Z479,Z479⟩,⟨(R u120 Z1215 120),Z4156,(R u120 Z1215 120),(R u120 Z1215 120)⟩,(R u37 Z1959 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z654,Z3898,Z654,Z654⟩,(R u92 Z1434 92),Z2170,(R u57 Z2949 57)⟩,⟨⟨Z813,Z3986,Z813,Z813⟩,Z1560,(R u101 Z2317 101),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z894,Z4012,Z894,Z894⟩,(R Z1603 u127 127),Z2362⟩,⟨⟨Z288,Z3569,Z288,Z288⟩,⟨(R u21 Z1081 21),Z4085,(R u21 Z1081 21),(R u21 Z1081 21)⟩,Z1844,(R u114 Z2592 114)⟩,⟨⟨Z524,Z3763,Z524,Z524⟩,(R u121 Z1268 121),(R Z2035 u56 56),(R Z2829 u56 56)⟩,⟨⟨Z707,(R Z3931 u12 12),Z707,Z707⟩,Z1470,Z2229,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3385,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z946,Z4031,Z946,Z946⟩,(R u37 (R u1 Z1677 1) 37),Z2382⟩,⟨⟨Z346,Z3615,Z346,Z346⟩,⟨(R u21 Z1130 21),Z4108,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u37 Z1885 37),Z2643⟩,⟨⟨Z551,Z3833,Z551,Z551⟩,(R u92 Z1328 92),(R u57 Z2067 57),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z751,Z3949,Z751,Z751⟩,Z1512,Z2260,Z3105⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3469,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z993,(R Z4049 u127 127),Z993,Z993⟩,(R u114 Z1755 114),Z2417⟩,⟨⟨(R u65 Z437 65),Z3653,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1168 85),Z4131,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u37 Z1914 37),Z2681⟩,⟨⟨Z613,Z3875,Z613,Z613⟩,(R u92 Z1422 92),Z2140,(R u121 Z2934 121)⟩,⟨⟨Z792,Z3968,Z792,Z792⟩,Z1541,(R u37 Z2278 37),(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3519,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u21 Z1050 21),Z4067,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1798,Z2474⟩,⟨⟨Z489,Z3715,Z489,Z489⟩,⟨(R u120 Z1221 120),(R Z4160 u127 127),(R u120 Z1221 120),(R u120 Z1221 120)⟩,(R u37 Z1971 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z670 u69 69),Z3915,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u92 Z1438 92),Z2193,(R u57 Z2956 57)⟩,⟨⟨Z819,Z3991,Z819,Z819⟩,Z1565,Z2329,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z922 114),(R Z4016 u127 127),(R u114 Z922 114),(R u114 Z922 114)⟩,(R u64 Z1626 64),Z2368⟩,⟨⟨(R Z298 u69 69),Z3577,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1102,Z4092,Z1102,Z1102⟩,Z1855,Z2606⟩,⟨⟨Z530,Z3773,Z530,Z530⟩,Z1288,Z2046,(R u120 Z2842 120)⟩,⟨⟨Z721,(R Z3937 u12 12),Z721,Z721⟩,(R u85 Z1487 85),Z2237,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3410,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z967,Z4035,Z967,Z967⟩,(R u101 (R u65 Z1703 65) 101),Z2389⟩,⟨⟨Z376,Z3620,Z376,Z376⟩,⟨(R u21 Z1140 21),(R Z4113 u127 127),(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u101 Z1891 101),Z2647⟩,⟨⟨Z558,Z3858,Z558,Z558⟩,Z1355,(R u57 Z2080 57),(R u57 Z2921 57)⟩,⟨⟨Z772,Z3955,Z772,Z772⟩,Z1518,Z2264,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1011 u28 28),Z4053,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1760,(R Z2432 u127 127)⟩,⟨⟨Z455,Z3663,Z455,Z455⟩,⟨Z1180,Z4136,Z1180,Z1180⟩,(R u101 Z1936 101),(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨Z622,Z3881,Z622,Z622⟩,(R u92 Z1426 92),Z2154,(R u121 Z2938 121)⟩,⟨⟨(R Z803 u12 12),Z3978,(R Z803 u12 12),(R Z803 u12 12)⟩,Z1546,(R u37 Z2290 37),Z3204⟩⟩,⟨⟨⟨Z182,Z3525,Z182,Z182⟩,⟨(R u85 Z1061 85),Z4072,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1808,Z2483⟩,⟨⟨Z498,Z3722,Z498,Z498⟩,⟨(R u120 Z1226 120),(R Z4167 u127 127),(R u120 Z1226 120),(R u120 Z1226 120)⟩,(R u101 Z1986 101),(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨Z683,(R Z3919 u12 12),Z683,Z683⟩,(R u92 Z1442 92),Z2213,(R u121 Z2976 121)⟩,⟨⟨Z823,Z3995,Z823,Z823⟩,Z1572,Z2340,(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3337,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z929 114),Z4020,(R u114 Z929 114),(R u114 Z929 114)⟩,(R u92 Z1637 92),Z2372⟩,⟨⟨(R Z323 u5 5),Z3598,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u85 Z1107 85),Z4099,(R u85 Z1107 85),(R u85 Z1107 85)⟩,Z1867,Z2615⟩,⟨⟨(R Z534 u12 12),Z3789,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1305,(R u120 Z2051 120),(R u120 Z2889 120)⟩,⟨⟨Z725,Z3941,Z725,Z725⟩,Z1496,Z2252,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3445,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z980,Z4039,Z980,Z980⟩,Z1727,Z2399⟩,⟨⟨Z403,Z3641,Z403,Z403⟩,⟨(R u21 Z1144 21),Z4119,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u101 (R Z1904 u69 69) 101),Z2667⟩,⟨⟨(R u92 Z597 92),Z3863,(R u92 Z597 92),(R u92 Z597 92)⟩,(R Z1364 u28 28),(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨Z777,(R Z3960 u127 127),Z777,Z777⟩,Z1527,Z2268,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3500,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1020 92),Z4058,(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1773,(R u64 Z2443 64)⟩,⟨⟨Z469,Z3670,Z469,Z469⟩,⟨Z1193,Z4148,Z1193,Z1193⟩,(R u101 Z1940 101),(R u120 Z2690 120)⟩,⟨⟨(R Z644 u5 5),Z3888,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u92 Z1430 92),Z2166,(R u121 Z2942 121)⟩,⟨⟨Z808,Z3982,Z808,Z808⟩,Z1554,(R u101 Z2307 101),(R Z3208 u128 128)⟩⟩,⟨⟨⟨Z188,Z3540,Z188,Z188⟩,⟨(R u85 Z1066 85),Z4077,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1814,(R Z2487 u128 128)⟩,⟨⟨Z503,Z3745,Z503,Z503⟩,Z1235,(R u101 Z1996 101),(R u120 Z2794 120)⟩,⟨⟨Z694,(R Z3923 u12 12),Z694,Z694⟩,Z1447,Z2220,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z3999,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1580,Z2346,(R u64 Z3277 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3318,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4007,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1591,Z2358⟩,⟨⟨(R Z270 u5 5),Z3563,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1076,Z4082,Z1076,Z1076⟩,Z1839,(R u114 Z2589 114)⟩,⟨⟨Z509,Z3756,Z509,Z509⟩,(R u57 Z1251 57),Z2009,Z2823⟩,⟨⟨Z701,(R Z3928 u12 12),Z701,Z701⟩,(R u21 Z1461 21),Z2225,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3372,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,Z4025,Z943,Z943⟩,Z1659,Z2377⟩,⟨⟨Z336,Z3612,Z336,Z336⟩,⟨(R u85 Z1112 85),Z4104,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u37 Z1875 37),Z2639⟩,⟨⟨Z545,Z3823,Z545,Z545⟩,Z1313,(R u120 Z2056 120),(R u120 Z2908 120)⟩,⟨⟨Z747,Z3946,Z747,Z747⟩,Z1507,Z2257,(R Z3076 u28 28)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3460,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z989,Z4045,Z989,Z989⟩,(R u114 Z1752 114),Z2412⟩,⟨⟨(R u1 Z420 1),Z3649,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u85 Z1159 85),Z4126,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u37 Z1911 37),(R u120 Z2678 120)⟩,⟨⟨(R u92 Z607 92),Z3871,(R u92 Z607 92),(R u92 Z607 92)⟩,(R u92 Z1375 92),Z2135,(R u121 Z2931 121)⟩,⟨⟨Z786,Z3965,Z786,Z786⟩,Z1537,Z2273,(R u64 Z3161 64)⟩⟩,⟨⟨⟨Z151,Z3512,Z151,Z151⟩,⟨(R u21 Z1044 21),(R Z4064 u127 127),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1788,Z2465⟩,⟨⟨(R Z480 u12 12),Z3710,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1216,Z4157,Z1216,Z1216⟩,(R u37 Z1960 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z666 u69 69),Z3903,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u92 Z1435 92),Z2188,(R u57 Z2950 57)⟩,⟨⟨Z815,Z3987,Z815,Z815⟩,Z1561,(R u101 Z2320 101),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,Z4013,Z897,Z897⟩,(R Z1605 u127 127),Z2365⟩,⟨⟨Z291,Z3570,Z291,Z291⟩,⟨(R u21 Z1082 21),Z4086,(R u21 Z1082 21),(R u21 Z1082 21)⟩,Z1845,(R u114 Z2593 114)⟩,⟨⟨Z525,Z3765,Z525,Z525⟩,(R u121 Z1271 121),Z2042,(R Z2830 u56 56)⟩,⟨⟨Z718,(R Z3933 u12 12),Z718,Z718⟩,(R u85 Z1475 85),Z2231,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3399,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z954,Z4032,Z954,Z954⟩,(R u37 (R u1 Z1678 1) 37),Z2383⟩,⟨⟨(R Z347 u69 69),Z3616,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u21 Z1131 21),Z4109,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u37 (R Z1888 u5 5) 37),Z2644⟩,⟨⟨Z554,Z3835,Z554,Z554⟩,Z1339,(R u57 Z2070 57),(R u57 Z2916 57)⟩,⟨⟨Z754,Z3951,Z754,Z754⟩,Z1513,Z2261,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3470,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z995,Z4050,Z995,Z995⟩,Z1756,Z2421⟩,⟨⟨(R u65 Z443 65),Z3656,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1169 85),(R Z4132 u127 127),(R u85 Z1169 85),(R u85 Z1169 85)⟩,(R u101 Z1932 101),Z2682⟩,⟨⟨Z618,Z3876,Z618,Z618⟩,(R u92 Z1423 92),Z2141,(R u121 Z2935 121)⟩,⟨⟨(R Z798 u12 12),Z3971,(R Z798 u12 12),(R Z798 u12 12)⟩,Z1542,(R u37 Z2284 37),Z3183⟩⟩,⟨⟨⟨Z176,Z3521,Z176,Z176⟩,⟨(R u21 Z1057 21),Z4068,(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z1799,Z2476⟩,⟨⟨Z492,Z3716,Z492,Z492⟩,⟨Z1222,(R Z4161 u127 127),Z1222,Z1222⟩,(R u37 Z1972 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z671,Z3916,Z671,Z671⟩,(R u92 Z1439 92),Z2194,(R u121 Z2973 121)⟩,⟨⟨Z820,Z3992,Z820,Z820⟩,Z1566,Z2330,(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3330,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z924 114),Z4017,(R u114 Z924 114),(R u114 Z924 114)⟩,(R Z1627 u28 28),Z2369⟩,⟨⟨Z305,Z3578,Z305,Z305⟩,⟨(R u85 Z1103 85),Z4093,(R u85 Z1103 85),(R u85 Z1103 85)⟩,Z1857,Z2607⟩,⟨⟨Z531,Z3774,Z531,Z531⟩,Z1293,(R u120 Z2047 120),Z2851⟩,⟨⟨Z722,(R Z3938 u12 12),Z722,Z722⟩,(R u85 Z1488 85),Z2240,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3412,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,Z4036,Z969,Z969⟩,(R u101 (R u65 Z1704 65) 101),Z2392⟩,⟨⟨Z377,Z3632,Z377,Z377⟩,⟨(R u21 Z1141 21),Z4114,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u101 Z1894 101),Z2655⟩,⟨⟨Z559,Z3859,Z559,Z559⟩,Z1358,(R u121 Z2093 121),(R u57 Z2922 57)⟩,⟨⟨Z773,Z3956,Z773,Z773⟩,Z1519,Z2265,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1013 u28 28),Z4054,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1765,(R Z2434 u127 127)⟩,⟨⟨Z459,Z3665,Z459,Z459⟩,⟨Z1182,Z4138,Z1182,Z1182⟩,(R u101 Z1937 101),(R u114 Z2687 114)⟩,⟨⟨(R Z640 u5 5),Z3882,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u92 Z1427 92),Z2158,(R u121 Z2939 121)⟩,⟨⟨Z804,Z3979,Z804,Z804⟩,Z1547,(R u37 Z2296 37),(R Z3205 u128 128)⟩⟩,⟨⟨⟨Z183,Z3528,Z183,Z183⟩,⟨(R u85 Z1062 85),Z4073,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1809,(R Z2484 u128 128)⟩,⟨⟨Z499,Z3724,Z499,Z499⟩,(R u120 Z1227 120),(R u101 Z1987 101),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨Z684,(R Z3920 u12 12),Z684,Z684⟩,(R u92 Z1444 92),Z2217,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z824,Z3996,Z824,Z824⟩,Z1573,Z2341,(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3339,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z930,Z4021,Z930,Z930⟩,(R u92 Z1643 92),Z2373⟩,⟨⟨(R Z326 u5 5),Z3601,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u85 Z1108 85),Z4100,(R u85 Z1108 85),(R u85 Z1108 85)⟩,Z1868,Z2616⟩,⟨⟨Z539,Z3791,Z539,Z539⟩,(R Z1309 u28 28),Z2052,(R u120 Z2895 120)⟩,⟨⟨Z727,Z3942,Z727,Z727⟩,Z1500,Z2253,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3446,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z981,Z4040,Z981,Z981⟩,(R Z1735 u50 50),Z2400⟩,⟨⟨Z404,Z3642,Z404,Z404⟩,⟨(R u21 Z1145 21),Z4121,(R u21 Z1145 21),(R u21 Z1145 21)⟩,Z1905,(R u120 (R u114 Z2674 114) 120)⟩,⟨⟨(R u92 Z599 92),Z3864,(R u92 Z599 92),(R u92 Z599 92)⟩,(R Z1365 u28 28),(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨⟨Z779,Z3961,Z779,Z779⟩,Z1529,Z2269,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3501,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 Z1024 92),Z4059,(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z1774,(R u64 Z2451 64)⟩,⟨⟨Z476,Z3689,Z476,Z476⟩,⟨Z1194,Z4151,Z1194,Z1194⟩,(R u101 Z1941 101),(R u120 Z2691 120)⟩,⟨⟨Z645,Z3892,Z645,Z645⟩,(R u92 Z1431 92),Z2167,(R u121 Z2944 121)⟩,⟨⟨Z809,Z3983,Z809,Z809⟩,Z1556,(R u101 Z2311 101),Z3209⟩⟩,⟨⟨⟨Z190,Z3543,Z190,Z190⟩,⟨(R u85 Z1068 85),(R Z4078 u127 127),(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1817,Z2488⟩,⟨⟨Z504,Z3746,Z504,Z504⟩,(R u57 Z1239 57),(R u101 Z1997 101),(R u120 Z2795 120)⟩,⟨⟨Z695,(R Z3924 u12 12),Z695,Z695⟩,(R u21 Z1449 21),Z2221,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4000,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1582,Z2347,(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3319,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4008,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1596,Z2359⟩,⟨⟨(R Z272 u5 5),Z3564,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u21 Z1077 21),Z4083,(R u21 Z1077 21),(R u21 Z1077 21)⟩,Z1842,(R u114 Z2590 114)⟩,⟨⟨Z510,Z3757,Z510,Z510⟩,Z1256,Z2011,Z2824⟩,⟨⟨Z703,(R Z3929 u12 12),Z703,Z703⟩,(R u21 Z1462 21),Z2226,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z944,Z4027,Z944,Z944⟩,(R u37 (R u1 Z1666 1) 37),Z2379⟩,⟨⟨Z343,Z3613,Z343,Z343⟩,⟨Z1128,Z4105,Z1128,Z1128⟩,(R u37 Z1876 37),Z2641⟩,⟨⟨Z547,Z3825,Z547,Z547⟩,(R Z1314 u28 28),(R u120 Z2057 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z748,Z3947,Z748,Z748⟩,Z1510,Z2258,(R u92 Z3098 92)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z990,Z4047,Z990,Z990⟩,Z1753,Z2413⟩,⟨⟨Z429,Z3651,Z429,Z429⟩,⟨(R u85 Z1166 85),Z4128,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u37 Z1912 37),(R u120 Z2679 120)⟩,⟨⟨(R u92 Z610 92),Z3872,(R u92 Z610 92),(R u92 Z610 92)⟩,Z1393,Z2138,(R u121 Z2932 121)⟩,⟨⟨Z787,Z3966,Z787,Z787⟩,Z1539,Z2274,(R u64 Z3162 64)⟩⟩,⟨⟨⟨Z157,Z3515,Z157,Z157⟩,⟨(R u21 Z1046 21),Z4065,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1796,Z2470⟩,⟨⟨Z486,Z3712,Z486,Z486⟩,⟨(R u120 Z1217 120),Z4158,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u37 Z1969 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z668 u69 69),Z3904,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u92 Z1436 92),Z2191,(R u57 Z2952 57)⟩,⟨⟨Z816,Z3988,Z816,Z816⟩,Z1562,(R u101 Z2322 101),Z3227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z906 u50 50),Z4014,(R Z906 u50 50),(R Z906 u50 50)⟩,Z1606,Z2366⟩,⟨⟨(R Z294 u69 69),Z3572,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u21 Z1084 21),Z4089,(R u21 Z1084 21),(R u21 Z1084 21)⟩,Z1851,Z2594⟩,⟨⟨Z528,Z3767,Z528,Z528⟩,(R u121 Z1274 121),(R u120 Z2043 120),(R u120 Z2838 120)⟩,⟨⟨Z719,(R Z3934 u12 12),Z719,Z719⟩,(R u85 Z1481 85),Z2234,(R u57 Z3012 57)⟩⟩,⟨⟨⟨Z61,Z3403,Z61,Z61⟩,⟨Z956,(R Z4033 u127 127),Z956,Z956⟩,(R u101 (R u65 Z1692 65) 101),Z2387⟩,⟨⟨(R Z349 u69 69),Z3617,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u21 Z1132 21),Z4111,(R u21 Z1132 21),(R u21 Z1132 21)⟩,(R u101 Z1889 101),Z2645⟩,⟨⟨Z556,Z3840,Z556,Z556⟩,Z1341,(R u57 Z2074 57),(R u57 Z2917 57)⟩,⟨⟨Z763,Z3952,Z763,Z763⟩,Z1514,Z2262,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3471,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1001,Z4051,Z1001,Z1001⟩,(R u114 Z1757 114),Z2426⟩,⟨⟨(R u65 Z449 65),Z3658,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u85 Z1170 85),Z4134,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u101 Z1933 101),(R u120 (R u114 Z2684 114) 120)⟩,⟨⟨Z619,Z3879,Z619,Z619⟩,(R u92 Z1424 92),Z2142,(R u121 Z2936 121)⟩,⟨⟨(R Z800 u12 12),Z3972,(R Z800 u12 12),(R Z800 u12 12)⟩,Z1544,(R u37 Z2285 37),Z3192⟩⟩,⟨⟨⟨Z177,Z3522,Z177,Z177⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4069,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1800,Z2479⟩,⟨⟨Z495,Z3718,Z495,Z495⟩,⟨(R u120 Z1223 120),Z4165,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u37 Z1973 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z677,(R Z3917 u127 127),Z677,Z677⟩,(R u92 Z1440 92),Z2195,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z821,Z3993,Z821,Z821⟩,Z1570,Z2335,(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3331,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z925 114),Z4018,(R u114 Z925 114),(R u114 Z925 114)⟩,(R u92 Z1633 92),Z2370⟩,⟨⟨Z308,Z3579,Z308,Z308⟩,⟨(R u85 Z1104 85),Z4097,(R u85 Z1104 85),(R u85 Z1104 85)⟩,Z1865,Z2610⟩,⟨⟨Z532,Z3784,Z532,Z532⟩,Z1294,Z2048,(R Z2858 u127 127)⟩,⟨⟨Z723,(R (R Z3939 u12 12) u127 127),Z723,Z723⟩,(R u85 Z1490 85),Z2250,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3424,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,Z4037,Z971,Z971⟩,Z1712,Z2394⟩,⟨⟨Z396,Z3637,Z396,Z396⟩,⟨(R u21 Z1142 21),Z4115,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u101 Z1895 101),Z2656⟩,⟨⟨Z564,Z3861,Z564,Z564⟩,(R Z1362 u28 28),(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨⟨Z775,Z3958,Z775,Z775⟩,Z1523,Z2266,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1014 u28 28),Z4055,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1770,Z2435⟩,⟨⟨Z465,Z3666,Z465,Z465⟩,⟨Z1187,Z4139,Z1187,Z1187⟩,(R u101 Z1938 101),(R u114 Z2688 114)⟩,⟨⟨(R Z642 u5 5),Z3885,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u92 Z1428 92),Z2164,(R u121 Z2940 121)⟩,⟨⟨Z806,(R Z3980 u127 127),Z806,Z806⟩,Z1551,Z2299,(R Z3206 u128 128)⟩⟩,⟨⟨⟨Z185,Z3531,Z185,Z185⟩,⟨(R u85 Z1064 85),Z4074,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1811,(R Z2485 u128 128)⟩,⟨⟨Z500,Z3735,Z500,Z500⟩,(R u120 Z1228 120),(R u101 Z1988 101),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z690,(R Z3921 u12 12),Z690,Z690⟩,(R u92 Z1445 92),Z2218,(R u121 Z2978 121)⟩,⟨⟨Z830,Z3997,Z830,Z830⟩,Z1575,Z2342,(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3341,Z35,Z35⟩,⟨Z936,Z4022,Z936,Z936⟩,(R u92 Z1644 92),Z2374⟩,⟨⟨Z331,Z3602,Z331,Z331⟩,⟨(R u85 Z1109 85),(R Z4101 u127 127),(R u85 Z1109 85),(R u85 Z1109 85)⟩,Z1869,Z2618⟩,⟨⟨Z542,Z3792,Z542,Z542⟩,(R Z1310 u28 28),(R u120 Z2053 120),(R u120 Z2897 120)⟩,⟨⟨Z730,Z3943,Z730,Z730⟩,Z1501,Z2254,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3449,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,Z4041,Z982,Z982⟩,Z1749,Z2401⟩,⟨⟨Z405,Z3644,Z405,Z405⟩,⟨Z1154,Z4122,Z1154,Z1154⟩,(R u37 Z1906 37),(R u114 Z2675 114)⟩,⟨⟨(R u92 Z601 92),Z3866,(R u92 Z601 92),(R u92 Z601 92)⟩,(R Z1366 u28 28),(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨⟨Z780,Z3962,Z780,Z780⟩,Z1530,Z2270,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3506,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1027,Z4060,Z1027,Z1027⟩,Z1775,Z2457⟩,⟨⟨Z477,Z3696,Z477,Z477⟩,⟨Z1199,Z4152,Z1199,Z1199⟩,Z1957,(R u120 Z2692 120)⟩,⟨⟨Z647,(R Z3895 u12 12),Z647,Z647⟩,(R u92 Z1432 92),Z2168,(R u121 Z2945 121)⟩,⟨⟨Z810,Z3984,Z810,Z810⟩,Z1558,(R u101 Z2313 101),(R Z3210 u128 128)⟩⟩,⟨⟨⟨Z247,Z3545,Z247,Z247⟩,⟨(R u85 Z1069 85),Z4079,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1818,(R Z2511 u50 50)⟩,⟨⟨Z505,Z3749,Z505,Z505⟩,(R u57 Z1242 57),(R u101 Z1998 101),(R u114 Z2796 114)⟩,⟨⟨Z696,(R Z3925 u12 12),Z696,Z696⟩,(R u21 Z1452 21),Z2222,(R u121 Z2982 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4003,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1584,Z2348,(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3321,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z883,Z4011,Z883,Z883⟩,(R Z1601 u127 127),Z2361⟩,⟨⟨Z284,Z3566,Z284,Z284⟩,⟨(R u21 Z1078 21),Z4084,(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1843,(R u114 Z2591 114)⟩,⟨⟨Z512,Z3762,Z512,Z512⟩,(R u121 Z1265 121),Z2029,(R Z2827 u56 56)⟩,⟨⟨Z704,(R Z3930 u12 12),Z704,Z704⟩,(R u21 Z1467 21),Z2228,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3384,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z945,Z4028,Z945,Z945⟩,(R u37 (R u1 Z1672 1) 37),Z2380⟩,⟨⟨Z344,Z3614,Z344,Z344⟩,⟨Z1129,Z4107,Z1129,Z1129⟩,(R u37 Z1879 37),Z2642⟩,⟨⟨Z548,Z3830,Z548,Z548⟩,(R u92 Z1325 92),Z2064,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z749,Z3948,Z749,Z749⟩,Z1511,Z2259,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z992,Z4048,Z992,Z992⟩,(R u114 Z1754 114),Z2415⟩,⟨⟨(R u65 Z434 65),Z3652,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1167 85),Z4130,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u37 Z1913 37),(R u120 Z2680 120)⟩,⟨⟨(R u92 Z611 92),Z3874,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u92 Z1421 92),Z2139,(R u121 Z2933 121)⟩,⟨⟨Z791,Z3967,Z791,Z791⟩,Z1540,Z2276,Z3168⟩⟩,⟨⟨⟨Z160,Z3517,Z160,Z160⟩,⟨(R u21 Z1048 21),Z4066,(R u21 Z1048 21),(R u21 Z1048 21)⟩,Z1797,Z2472⟩,⟨⟨Z488,Z3713,Z488,Z488⟩,⟨(R u120 Z1218 120),Z4159,(R u120 Z1218 120),(R u120 Z1218 120)⟩,(R u37 Z1970 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z669 u69 69),Z3909,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u92 Z1437 92),Z2192,(R u57 Z2953 57)⟩,⟨⟨Z817,Z3990,Z817,Z817⟩,Z1563,Z2325,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z908 u50 50),(R Z4015 u127 127),(R Z908 u50 50),(R Z908 u50 50)⟩,(R u64 Z1621 64),Z2367⟩,⟨⟨(R Z296 u69 69),Z3574,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u21 Z1086 21),Z4090,(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z1854,Z2604⟩,⟨⟨Z529,Z3769,Z529,Z529⟩,Z1282,(R u120 Z2045 120),(R u120 Z2839 120)⟩,⟨⟨Z720,(R Z3935 u12 12),Z720,Z720⟩,(R u85 Z1482 85),Z2235,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3408,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z962,Z4034,Z962,Z962⟩,(R u101 (R u65 Z1698 65) 101),Z2388⟩,⟨⟨Z370,Z3619,Z370,Z370⟩,⟨(R u21 Z1133 21),Z4112,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u101 Z1890 101),Z2646⟩,⟨⟨Z557,Z3854,Z557,Z557⟩,Z1353,(R u57 Z2076 57),(R u57 Z2918 57)⟩,⟨⟨Z771,Z3954,Z771,Z771⟩,Z1517,Z2263,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3488,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1010 u28 28),Z4052,(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R u114 Z1758 114),(R Z2429 u127 127)⟩,⟨⟨(R u65 Z450 65),Z3661,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1171 85),Z4135,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u101 Z1934 101),(R u120 (R u114 Z2685 114) 120)⟩,⟨⟨Z621,Z3880,Z621,Z621⟩,(R u92 Z1425 92),Z2143,(R u121 Z2937 121)⟩,⟨⟨(R Z802 u12 12),Z3974,(R Z802 u12 12),(R Z802 u12 12)⟩,Z1545,(R u37 Z2287 37),Z3194⟩⟩,⟨⟨⟨Z181,Z3524,Z181,Z181⟩,⟨(R u85 Z1060 85),Z4070,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1801,(R Z2482 u128 128)⟩,⟨⟨Z496,Z3721,Z496,Z496⟩,⟨(R u120 Z1224 120),(R Z4166 u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u101 Z1985 101),Z2753⟩,⟨⟨Z681,(R Z3918 u12 12),Z681,Z681⟩,(R u92 Z1441 92),Z2196,(R u121 Z2975 121)⟩,⟨⟨Z822,Z3994,Z822,Z822⟩,Z1571,Z2336,(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3335,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z927 114),Z4019,(R u114 Z927 114),(R u114 Z927 114)⟩,Z1635,Z2371⟩,⟨⟨Z309,Z3589,Z309,Z309⟩,⟨(R u85 Z1106 85),Z4098,(R u85 Z1106 85),(R u85 Z1106 85)⟩,Z1866,Z2613⟩,⟨⟨(R Z533 u12 12),Z3786,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1296,(R u120 Z2049 120),(R u120 Z2888 120)⟩,⟨⟨Z724,Z3940,Z724,Z724⟩,(R u85 Z1493 85),Z2251,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3427,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z972,Z4038,Z972,Z972⟩,Z1723,Z2395⟩,⟨⟨Z401,Z3639,Z401,Z401⟩,⟨(R u21 Z1143 21),Z4117,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u101 Z1898 101),Z2657⟩,⟨⟨(R u92 Z594 92),Z3862,(R u92 Z594 92),(R u92 Z594 92)⟩,(R Z1363 u28 28),(R u121 Z2100 121),(R u57 Z2924 57)⟩,⟨⟨Z776,Z3959,Z776,Z776⟩,Z1524,Z2267,Z3129⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1015 u28 28),Z4056,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1771,(R u64 Z2438 64)⟩,⟨⟨Z466,Z3668,Z466,Z466⟩,⟨Z1188,(R Z4140 u127 127),Z1188,Z1188⟩,(R u101 Z1939 101),(R u114 Z2689 114)⟩,⟨⟨(R Z643 u5 5),Z3886,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u92 Z1429 92),Z2165,(R u121 Z2941 121)⟩,⟨⟨Z807,Z3981,Z807,Z807⟩,Z1553,(R u101 Z2304 101),(R Z3207 u128 128)⟩⟩,⟨⟨⟨Z187,Z3534,Z187,Z187⟩,⟨(R u85 Z1065 85),Z4076,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1813,(R Z2486 u128 128)⟩,⟨⟨Z501,Z3742,Z501,Z501⟩,Z1229,(R u101 Z1995 101),(R u120 Z2793 120)⟩,⟨⟨Z692,(R Z3922 u12 12),Z692,Z692⟩,(R u92 Z1446 92),Z2219,(R u121 Z2979 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z3998,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1577,Z2345,(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3351,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z941,Z4023,Z941,Z941⟩,(R u92 Z1649 92),Z2375⟩,⟨⟨Z334,Z3604,Z334,Z334⟩,⟨(R u85 Z1110 85),(R Z4102 u127 127),(R u85 Z1110 85),(R u85 Z1110 85)⟩,Z1870,Z2619⟩,⟨⟨Z543,Z3820,Z543,Z543⟩,(R Z1311 u28 28),(R u120 Z2054 120),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z736,Z3944,Z736,Z736⟩,Z1503,Z2255,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z983,Z4043,Z983,Z983⟩,(R u114 Z1750 114),Z2406⟩,⟨⟨(R u1 Z408 1),Z3645,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u85 Z1156 85),(R Z4123 u127 127),(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u37 Z1907 37),(R u114 Z2676 114)⟩,⟨⟨(R u92 Z603 92),Z3868,(R u92 Z603 92),(R u92 Z603 92)⟩,Z1367,Z2112,(R u57 Z2929 57)⟩,⟨⟨Z781,Z3963,Z781,Z781⟩,Z1533,Z2271,(R Z3155 u127 127)⟩⟩,⟨⟨⟨Z139,Z3508,Z139,Z139⟩,⟨(R u92 Z1029 92),Z4062,(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z1782,Z2462⟩,⟨⟨Z478,Z3707,Z478,Z478⟩,⟨(R Z1206 u56 56),(R Z4153 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z1958,Z2693⟩,⟨⟨Z648,Z3897,Z648,Z648⟩,(R u92 Z1433 92),Z2169,(R u57 Z2947 57)⟩,⟨⟨Z811,Z3985,Z811,Z811⟩,Z1559,(R u101 Z2316 101),(R u64 Z3214 64)⟩⟩,⟨⟨⟨Z261,Z3546,Z261,Z261⟩,⟨(R u85 Z1073 85),Z4080,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z1819,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z506,Z3752,Z506,Z506⟩,(R u57 Z1245 57),(R u101 Z1999 101),(R u114 Z2797 114)⟩,⟨⟨Z697,(R Z3926 u12 12),Z697,Z697⟩,(R u21 Z1455 21),Z2223,Z2999⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4004,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1585,Z2353,(R u64 (R Z3288 u56 56) 64)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
