import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2733668 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1630403) (lf 3416479) (lf 9518817198302440767492)) (node (lf 99516339658901) (lf 123709890978005) (lf 2080803) (lf 99516339658901)) (node (lf 106113677893785) (lf 1007667) (lf 15772418144) (lf 106113677893785)) (node (lf 11363716796102272647188) (lf 16980517089) (lf 11363716796102272647188) (lf 11363716796102272647188))) (node (node (lf 13221568645) (lf 1794255) (lf 13087473688) (lf 13221568645)) (node (lf 100615582834823) (lf 140202699612375) (lf 13087719478) (lf 100615582834823)) (node (lf 1368103) (lf 8389566517) (lf 2080875) (lf 1368103)) (node (lf 9076653869361651925142) (lf 3383707) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 13356032135) (lf 132505178579089) (lf 13087506460) (lf 13356032135)) (node (lf 828746454143238280) (lf 108203214782563847118569510) (lf 17047224384) (lf 828746454143238280)) (node (lf 1053944579064430754) (lf 16712130775) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 12819325083) (lf 3375413) (lf 12819325083) (lf 12819325083))) (node (node (lf 7674638247921714299016) (lf 1108003719927611542) (lf 136350046027806) (lf 7674638247921714299016)) (node (lf 86441664369572614550765582) (lf 893035) (lf 1925332) (lf 86441664369572614550765582)) (node (lf 132503030849681) (lf 14020088513050675216444) (lf 132503030849681) (lf 132503030849681)) (node (lf 35738356244511) (lf 3514795) (lf 35738356244511) (lf 35738356244511)))) (node (node (node (lf 1597573) (lf 112163408068740) (lf 83572547584016) (lf 1597573)) (node (lf 117110136316053) (lf 139103322218709) (lf 12080144436) (lf 117110136316053)) (node (lf 8265006124671624773776) (lf 2007251) (lf 17047486560) (lf 8265006124671624773776)) (node (lf 9002857885867424759972) (lf 16711950529) (lf 9002857885867424759972) (lf 9002857885867424759972))) (node (node (lf 13221666949) (lf 14027432133) (lf 10201366552) (lf 13221666949)) (node (lf 118209782145171) (lf 9371954918371161129118) (lf 12214689846) (lf 118209782145171)) (node (lf 56628540203047) (lf 16712114357) (lf 2081008) (lf 56628540203047)) (node (lf 101717107974297) (lf 3490073) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 204809) (lf 14295916691) (lf 126454307012636) (lf 204809)) (node (lf 50029859676187) (lf 7047274597) (lf 15033983072) (lf 50029859676187)) (node (lf 12685025453) (lf 17114783927) (lf 12685025453) (lf 12685025453)) (node (lf 35738221977645) (lf 3522869) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 1543675923) (lf 6510272537) (lf 12215148598) (lf 1543675923)) (node (lf 35736342749213) (lf 2056427) (lf 2080980) (lf 35736342749213)) (node (lf 3959857203) (lf 17114833145) (lf 3959857203) (lf 3959857203)) (node (lf 140200551866551) (lf 3359079) (lf 140200551866551) (lf 140200551866551)))) (node (node (node (lf 1335443) (lf 118211393151111) (lf 136349106503696) (lf 1335443)) (node (lf 6641530511650192507012) (lf 139103053717661) (lf 123157382692916) (lf 6641530511650192507012)) (node (lf 1859747) (lf 2056403) (lf 2080868) (lf 1859747)) (node (lf 1499191) (lf 3162371) (lf 1499191) (lf 1499191))) (node (node (lf 4764917767) (lf 1695823) (lf 16107372568) (lf 4764917767)) (node (lf 7896026205551422750854) (lf 6913040483) (lf 17047142454) (lf 7896026205551422750854)) (node (lf 1333122666856742920) (lf 2023543) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 106115288703129) (lf 3375401) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 86321394720901) (lf 990909030104334484) (lf 98966650126366) (lf 86321394720901)) (node (lf 981886983952621714) (lf 860263) (lf 16643981379) (lf 981886983952621714)) (node (lf 4228259887) (lf 1693419988264583272) (lf 4228259887) (lf 4228259887)) (node (lf 68723839311917) (lf 3375425) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 1220629) (lf 794649) (lf 15033172003) (lf 1220629)) (node (lf 35736342732825) (lf 140203907735783) (lf 15772336214) (lf 35736342732825)) (node (lf 12282405043) (lf 17114800369) (lf 12282405043) (lf 12282405043)) (node (lf 1581121) (lf 3252619) (lf 1581121) (lf 1581121)))) (node (node (node (lf 1409359877) (lf 12175328519692063703106) (lf 10939990040) (lf 1409359877)) (node (lf 30238650327047) (lf 123710025162959) (lf 16107601972) (lf 30238650327047)) (node (lf 6778429477) (lf 8389599349) (lf 1966187) (lf 6778429477)) (node (lf 11437512780695877238806) (lf 3350935) (lf 11437512780695877238806) (lf 11437512780695877238806))) (node (node (lf 13355786375) (lf 13893165199) (lf 86871887822876) (lf 13355786375)) (node (lf 88520954929289) (lf 1892455) (lf 123158187999296) (lf 88520954929289)) (node (lf 1532077) (lf 7986798679) (lf 1532077) (lf 1532077)) (node (lf 1116998273120780440) (lf 3522857) (lf 1116998273120780440) (lf 1116998273120780440))) (node (node (lf 96217938927759) (lf 1761367) (lf 123155906297886) (lf 96217938927759)) (node (lf 6936696433977169445004) (lf 991337) (lf 2080963) (lf 6936696433977169445004)) (node (lf 4362477615) (lf 17114816699) (lf 4362477615) (lf 4362477615)) (node (lf 68723570810909) (lf 3547567) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 10182728842672787832836) (lf 14967087323) (lf 1966243) (lf 10182728842672787832836)) (node (lf 88521357631641) (lf 1007735) (lf 17047404630) (lf 88521357631641)) (node (lf 1482805) (lf 17114734785) (lf 1482805) (lf 1482805)) (node (lf 1441187619047604256) (lf 3449251) (lf 1441187619047604256) (lf 1441187619047604256))))) (node (node (node (node (lf 1106053) (lf 1728707) (lf 3506557) (lf 1106053)) (node (lf 117108525703317) (lf 139103053766869) (lf 2080931) (lf 117108525703317)) (node (lf 123705863938201) (lf 811059) (lf 16107962464) (lf 123705863938201)) (node (lf 11363716799950764670996) (lf 16980517057) (lf 11363716799950764670996) (lf 11363716799950764670996))) (node (node (lf 11074117765) (lf 1794243) (lf 14228324376) (lf 11074117765)) (node (lf 118207768879239) (lf 122610245099679) (lf 117659958689846) (lf 118207768879239)) (node (lf 3691372583) (lf 7852564533) (lf 2081003) (lf 3691372583)) (node (lf 9076626847213796245654) (lf 3178773) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 1122313) (lf 1080987069898670284) (lf 117658213859356) (lf 1122313)) (node (lf 828750302635278472) (lf 128108608413863) (lf 1736899) (lf 828750302635278472)) (node (lf 4094042157) (lf 16712130743) (lf 4094042157) (lf 4094042157)) (node (lf 1548349) (lf 3391797) (lf 1548349) (lf 1548349))) (node (node (lf 7674638256168252850316) (lf 1108007568553853078) (lf 138549069316126) (lf 7674638256168252850316)) (node (lf 8191075032088930599054) (lf 909419) (lf 1966292) (lf 8191075032088930599054)) (node (lf 1080969475564880044) (lf 14020088509751603462204) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 35738356211743) (lf 3391845) (lf 35738356211743) (lf 35738356211743)))) (node (node (node (lf 1204359) (lf 1630279) (lf 86871082516496) (lf 1204359)) (node (lf 117108525670533) (lf 123709890928797) (lf 13087703092) (lf 117108525670533)) (node (lf 1351843) (lf 2007219) (lf 1966180) (lf 1351843)) (node (lf 9002857885867424759956) (lf 16175079617) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 13221798021) (lf 14832771277) (lf 126454038577176) (lf 13221798021)) (node (lf 118209782210711) (lf 1843297) (lf 16107618358) (lf 118209782210711)) (node (lf 1035923583015338118) (lf 16980549845) (lf 138555109113976) (lf 1035923583015338118)) (node (lf 136901614297269) (lf 3293467) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 84122371432583) (lf 14698602707) (lf 136349911810076) (lf 84122371432583)) (node (lf 10404369013426366930962) (lf 7047274597) (lf 1597540) (lf 10404369013426366930962)) (node (lf 12684992677) (lf 16577781975) (lf 12684992677) (lf 12684992677)) (node (lf 35738221977629) (lf 3359031) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 10134659219) (lf 991319) (lf 12886237248) (lf 10134659219)) (node (lf 53328528793629) (lf 1941613) (lf 123159664394326) (lf 53328528793629)) (node (lf 3557187603) (lf 17114833137) (lf 3557187603) (lf 3557187603)) (node (lf 140200551833775) (lf 3539303) (lf 140200551833775) (lf 140200551833775)))) (node (node (node (lf 1597587) (lf 127008023044231) (lf 17046831120) (lf 1597587)) (node (lf 1237015) (lf 9298167940976811278492) (lf 12080414772) (lf 1237015)) (node (lf 1351717) (lf 2056371) (lf 16108011622) (lf 1351717)) (node (lf 11437260579116744491030) (lf 3187075) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 9597689991) (lf 14027448519) (lf 136349643374616) (lf 9597689991)) (node (lf 1253401) (lf 107598678076773038304280644) (lf 13087801408) (lf 1253401)) (node (lf 1333122667527847944) (lf 8121147495) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 136901614280857) (lf 3408169) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 95118293082253) (lf 1098999269653364884) (lf 105563719991326) (lf 95118293082253)) (node (lf 1286173) (lf 8121032805) (lf 16644595832) (lf 1286173)) (node (lf 7449468967) (lf 1121531563521933496) (lf 7449468967) (lf 7449468967)) (node (lf 68723839311901) (lf 3408193) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 29139004465171) (lf 8120967193) (lf 15033720928) (lf 29139004465171)) (node (lf 35736342732817) (lf 8892402629997261095088) (lf 16107880534) (lf 35736342732817)) (node (lf 12550840499) (lf 17114800353) (lf 12550840499) (lf 12550840499)) (node (lf 35738356260913) (lf 3375481) (lf 35738356260913) (lf 35738356260913)))) (node (node (node (lf 2483200005) (lf 1695949) (lf 98966247473176) (lf 2483200005)) (node (lf 100615582834835) (lf 140202833862871) (lf 136351522422836) (lf 100615582834835)) (node (lf 98967590576290) (lf 8121131109) (lf 1966315) (lf 98967590576290)) (node (lf 11437512784544503480342) (lf 3416479) (lf 11437512784544503480342) (lf 11437512784544503480342))) (node (node (lf 13355835527) (lf 6510223439) (lf 10940022812) (lf 13355835527)) (node (lf 101715631349911) (lf 108203214782563847118798918) (lf 16107700288) (lf 101715631349911)) (node (lf 1532079) (lf 7986798647) (lf 1532079) (lf 1532079)) (node (lf 4228358203) (lf 3244331) (lf 4228358203) (lf 4228358203))) (node (node (lf 113810124972175) (lf 1108007568553951430) (lf 10604019742) (lf 113810124972175)) (node (lf 8117288054694580748428) (lf 136905372803303) (lf 14363033686) (lf 8117288054694580748428)) (node (lf 35737416622097) (lf 2072701) (lf 35737416622097) (lf 35737416622097)) (node (lf 9298023808194401697964) (lf 3293515) (lf 9298023808194401697964) (lf 9298023808194401697964))) (node (node (lf 117108257235091) (lf 14832853203) (lf 16643981347) (lf 117108257235091)) (node (lf 106113677910169) (lf 974947) (lf 15033204832) (lf 106113677910169)) (node (lf 11363464594523139899412) (lf 17114603713) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1441187618913386528) (lf 3473785) (lf 1441187618913386528) (lf 1441187618913386528))))) (node (node (node (node (lf 1204357) (lf 1613893) (lf 3539325) (lf 1204357)) (node (lf 99516071190661) (lf 121510733455517) (lf 100067638165556) (lf 99516071190661)) (node (lf 123705863905425) (lf 2023669) (lf 136354475212896) (lf 123705863905425)) (node (lf 103915996995749) (lf 16712081633) (lf 103915996995749) (lf 103915996995749))) (node (node (lf 13221601413) (lf 1053962173398220994) (lf 117657945423896) (lf 13221601413)) (node (lf 118209782161559) (lf 140202699579599) (lf 123157516910646) (lf 118209782161559)) (node (lf 3691307015) (lf 16980582645) (lf 16644964472) (lf 3691307015)) (node (lf 9076653869361651826838) (lf 3375385) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 73735) (lf 14430150867) (lf 123155772080156) (lf 73735)) (node (lf 828750302635262088) (lf 1908841) (lf 14362894422) (lf 828750302635262088)) (node (lf 7315234853) (lf 17114783975) (lf 7315234853) (lf 7315234853)) (node (lf 35738222026805) (lf 3473717) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 7674638256168252850312) (lf 794711) (lf 17046945822) (lf 7674638256168252850312)) (node (lf 8191210140627843072142) (lf 1007723) (lf 16644735096) (lf 8191210140627843072142)) (node (lf 1466419) (lf 17114587327) (lf 1466419) (lf 1466419)) (node (lf 35738356146207) (lf 3457381) (lf 35738356146207) (lf 35738356146207)))) (node (node (node (lf 1335431) (lf 6912925767) (lf 98965710602256) (lf 1335431)) (node (lf 117110136348821) (lf 139103053717709) (lf 14228553780) (lf 117110136348821)) (node (lf 1368227) (lf 2023635) (lf 16643981412) (lf 1368227)) (node (lf 9002839869819446395028) (lf 1144052860462039232) (lf 9002839869819446395028) (lf 9002839869819446395028))) (node (node (lf 1105927) (lf 14832738501) (lf 10201423896) (lf 1105927)) (node (lf 118209782145159) (lf 12986944728738600452128) (lf 136351656640566) (lf 118209782145159)) (node (lf 3288653861) (lf 16980549813) (lf 17047683192) (lf 3288653861)) (node (lf 106115288719513) (lf 3490077) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 84122371432581) (lf 14430134419) (lf 17046929436) (lf 84122371432581)) (node (lf 87421711769747) (lf 8121032807) (lf 1966147) (lf 87421711769747)) (node (lf 11611185293) (lf 16577650871) (lf 11611185293) (lf 11611185293)) (node (lf 68723839311925) (lf 3506487) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 10403111059) (lf 712729) (lf 1736867) (lf 10403111059)) (node (lf 35736342749201) (lf 1957999) (lf 14362116182) (lf 35736342749201)) (node (lf 3959873587) (lf 17114833121) (lf 3959873587) (lf 3959873587)) (node (lf 7084410014100092207262) (lf 3342703) (lf 7084410014100092207262) (lf 7084410014100092207262)))) (node (node (node (lf 873787397950718084) (lf 1035941177349128326) (lf 85772107743256) (lf 873787397950718084)) (node (lf 30238650343447) (lf 1826911) (lf 126455917625396) (lf 30238650343447)) (node (lf 3557138469) (lf 1728691) (lf 136354877866086) (lf 3557138469)) (node (lf 11437512784544503578662) (lf 3227907) (lf 11437512784544503578662) (lf 11437512784544503578662))) (node (node (lf 10134560903) (lf 14966972615) (lf 138548666662936) (lf 10134560903)) (node (lf 10330320810210796666888) (lf 107598678076773038304280612) (lf 14228652096) (lf 10330320810210796666888)) (node (lf 10994736881380318609442) (lf 8121147479) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 136902151184537) (lf 3424553) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 918828892453707908) (lf 1098995421161226388) (lf 13087522846) (lf 918828892453707908)) (node (lf 85837127663781805736280084) (lf 8121032805) (lf 16913031292) (lf 85837127663781805736280084)) (node (lf 12819226791) (lf 8389615675) (lf 12819226791) (lf 12819226791)) (node (lf 33538661785629) (lf 3440961) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 29139004497941) (lf 991257) (lf 1335396) (lf 29139004497941)) (node (lf 53330676293661) (lf 974965) (lf 136353804124246) (lf 53330676293661)) (node (lf 12148170899) (lf 17114800321) (lf 12148170899) (lf 12148170899)) (node (lf 1441187619047702576) (lf 3408249) (lf 1441187619047702576) (lf 1441187619047702576)))) (node (node (node (lf 9463472261) (lf 1679555) (lf 100065759117336) (lf 9463472261)) (node (lf 118207768879251) (lf 123710025162911) (lf 138550545711156) (lf 118207768879251)) (node (lf 94569074278532) (lf 8121131061) (lf 16643981419) (lf 94569074278532)) (node (lf 7010591510958326464662) (lf 3514795) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 11208417415) (lf 132506252353743) (lf 98966515908636) (lf 11208417415)) (node (lf 720660063086346376) (lf 108203214782563847118798886) (lf 136352327729216) (lf 720660063086346376)) (node (lf 1925295) (lf 17114800375) (lf 1925295) (lf 1925295)) (node (lf 12819341499) (lf 3309867) (lf 12819341499) (lf 12819341499))) (node (node (lf 927837191354310790) (lf 999917328870719638) (lf 126454441230366) (lf 927837191354310790)) (node (lf 8117414157133615890572) (lf 16108036326) (lf 15034122336) (lf 8117414157133615890572)) (node (lf 4362477613) (lf 14020088513050675347548) (lf 4362477613) (lf 4362477613)) (node (lf 9298023808194401632412) (lf 3318163) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 117110136283283) (lf 1810525) (lf 16644333688) (lf 117110136283283)) (node (lf 123705863954585) (lf 974899) (lf 126458870415456) (lf 123705863954585)) (node (lf 11363716799950764785700) (lf 16980582641) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12953559201) (lf 3539321) (lf 12953559201) (lf 12953559201))))) (node (node (node (node (lf 1335429) (lf 117111747289221) (lf 3383707) (lf 1335429)) (node (lf 117108257235077) (lf 123709890928845) (lf 105565196386356) (lf 117108257235077)) (node (lf 123708011454617) (lf 2056437) (lf 138553498501216) (lf 123708011454617)) (node (lf 6936804533563976614036) (lf 16712081601) (lf 6936804533563976614036) (lf 6936804533563976614036))) (node (node (lf 11074183301) (lf 1679437) (lf 123155503644696) (lf 11074183301)) (node (lf 118208171532435) (lf 140202699579551) (lf 126456051843126) (lf 118208171532435)) (node (lf 6912663591) (lf 16712114389) (lf 16913399932) (lf 6912663591)) (node (lf 9076653868811560468630) (lf 3408153) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 139273) (lf 14698586323) (lf 10469802012) (lf 139273)) (node (lf 32437673631771) (lf 66527500755045) (lf 15033172035) (lf 32437673631771)) (node (lf 11879686309) (lf 17114783959) (lf 11879686309) (lf 11879686309)) (node (lf 68723839311931) (lf 3506485) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 7674638256168252833928) (lf 8120967255) (lf 12080930868) (lf 7674638256168252833928)) (node (lf 1318945) (lf 1958123) (lf 16913170556) (lf 1318945)) (node (lf 3691421747) (lf 9408965512754617893054) (lf 3691421747) (lf 3691421747)) (node (lf 140200686117047) (lf 3539301) (lf 140200686117047) (lf 140200686117047)))) (node (node (node (lf 1597575) (lf 127008023109831) (lf 123154966773776) (lf 1597575)) (node (lf 117110136283269) (lf 121510330736797) (lf 117659824472116) (lf 117110136283269)) (node (lf 1466531) (lf 2023603) (lf 16912449636) (lf 1466531)) (node (lf 9002857885867424645268) (lf 1144052859925168320) (lf 9002857885867424645268) (lf 9002857885867424645268))) (node (node (lf 2617434119) (lf 13758931085) (lf 15771828248) (lf 2617434119)) (node (lf 6715326495144419672198) (lf 15101304993) (lf 138550679928886) (lf 6715326495144419672198)) (node (lf 1333122667527847972) (lf 16443416757) (lf 17047715964) (lf 1333122667527847972)) (node (lf 136901614297241) (lf 3522847) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 79174032212100) (lf 1098999269653364932) (lf 10940039198) (lf 79174032212100)) (node (lf 981886983952629915) (lf 8121032807) (lf 1966275) (lf 981886983952629915)) (node (lf 15906218149) (lf 2039929) (lf 15906218149) (lf 15906218149)) (node (lf 35738221912093) (lf 3522871) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 7748434236364146507923) (lf 991329) (lf 14362632278) (lf 7748434236364146507923)) (node (lf 53330676293663) (lf 1648378493627121710) (lf 14362173526) (lf 53330676293663)) (node (lf 3691405331) (lf 17114833089) (lf 3691405331) (lf 3691405331)) (node (lf 9371810785588751548590) (lf 3482023) (lf 9371810785588751548590) (lf 9371810785588751548590)))) (node (node (node (lf 1089541) (lf 4765294601) (lf 86871619387416) (lf 1089541)) (node (lf 30238650327059) (lf 123710025195735) (lf 12080472116) (lf 30238650327059)) (node (lf 3557072901) (lf 9224480056518695862450) (lf 17047535718) (lf 3557072901)) (node (lf 11437512784544503578646) (lf 3293443) (lf 11437512784544503578646) (lf 11437512784544503578646))) (node (node (lf 11208302727) (lf 16040714439) (lf 17046896664) (lf 11208302727)) (node (lf 84122774184073) (lf 107598678058756990325784612) (lf 117660629778496) (lf 84122774184073)) (node (lf 1433773) (lf 8121147447) (lf 1433773) (lf 1433773)) (node (lf 1116998273120780468) (lf 3457321) (lf 1116998273120780468) (lf 1116998273120780468))) (node (node (lf 17043571204103) (lf 1098999269653250196) (lf 117658348077086) (lf 17043571204103)) (node (lf 121508719763613) (lf 860261) (lf 2080835) (lf 121508719763613)) (node (lf 1450033) (lf 17114833147) (lf 1450033) (lf 1450033)) (node (lf 68723570810925) (lf 3522881) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 29139004465157) (lf 6376087579) (lf 1966115) (lf 29139004465157)) (node (lf 53330676293649) (lf 958515) (lf 138552827412566) (lf 53330676293649)) (node (lf 12282388627) (lf 17114734817) (lf 12282388627) (lf 12282388627)) (node (lf 1441187619047702560) (lf 3424633) (lf 1441187619047702560) (lf 1441187619047702560)))) (node (node (node (lf 11074084997) (lf 1695939) (lf 105563317338136) (lf 11074084997)) (node (lf 118208171548823) (lf 123710025097375) (lf 17047126068) (lf 118208171548823)) (node (lf 98967120789636) (lf 8389566565) (lf 16644923512) (lf 98967120789636)) (node (lf 9076653869361651925158) (lf 3547567) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 13355901063) (lf 132506252353741) (lf 105563585773596) (lf 13355901063)) (node (lf 828750302635278484) (lf 108203214755541699262988326) (lf 138551351017536) (lf 828750302635278484)) (node (lf 1925307) (lf 16712130791) (lf 1925307) (lf 1925307)) (node (lf 12685107355) (lf 3326251) (lf 12685107355) (lf 12685107355))) (node (node (lf 7674566190327676371080) (lf 1108007568553951382) (lf 16107421726) (lf 7674566190327676371080)) (node (lf 86440483642843358226989070) (lf 16644907238) (lf 1736811) (lf 86440483642843358226989070)) (node (lf 4362477585) (lf 14020088513050675347516) (lf 4362477585) (lf 4362477585)) (node (lf 1564735) (lf 3490145) (lf 1564735) (lf 1564735))) (node (node (lf 86321931657349) (lf 68725987057693) (lf 16912769148) (lf 86321931657349)) (node (lf 88521223381137) (lf 1007715) (lf 15033262176) (lf 88521223381137)) (node (lf 11363716799950764785684) (lf 16980582625) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1614019) (lf 3391869) (lf 1614019) (lf 1614019))))))
set_option maxRecDepth 65536 in
private def p2733668 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c607481e303ed 0x6760ce830f0349 0x61e0c3830b031d 0xf8a0c7c1710341) (w 0xa9412d41a58802 0x101c1e543e3868e 0x14d620083fe8a67 0x94612b830904a1)) (q (w 0x97a12bc167032d 0x14e604f8537868e 0x97612e830d04c5 0x94a131c2b10575) (w 0x10041e942bb8112 0xf7e1f083de8a77 0xaea29ec53b0785 0x14cc1e842bb865e))) (q (q (w 0xf2e1e581948a7f 0x5ee0c182f702f5 0x60e19e834109f1 0x13a21cec39d0759) (w 0xf6a1d6c49f0112 0x4d410c83bd07ba 0x1f40ba818a8433 0x4d41cc83be87b7)) (q (w 0xf0c20083f48733 0x15061228252877f 0xada2a1c3490341 0xa9c29c45458606) (w 0x204041848c8a73 0x100620083c28103 0x134e23e84d30029 0xfda0f4c1e90281)))) (q (q (q (w 0x151e1ea83f787f2 0x101c1f4454986a2 0xc3418a81a28a97 0xef61de81348a9b) (w 0x113e22784550029 0x43c234834d0345 0x14fc0fb4455821a 0x13cc1b884f88a9f)) (q (w 0x13a41b884e28aa3 0x14c429f81928aa7 0xdc4218455583c6 0xdd421b4557886e) (w 0x7dc29d83fe8ab3 0xed41fc83d48a77 0xeec1f88394876b 0xbfc15a43958002))) (q (q (w 0xeee0b38194856b 0x39407181c103dd 0x3960ba806e81c7 0xada0f7c119025d) (w 0xd821f8c11905ae 0x14f40fb43f98a76 0xf2a29ec17f0a77 0xe7c1dc43a18742)) (q (w 0xf2e1cf83ce8773 0x4d21cfc39f0791 0xdc42934135872a 0xdf4294439586d2) (w 0x62a1cac3950a5e 0xe4400043c98296 0xf4c0fd43918726 0xede1f783b68727))))) (q (q (q (q (w 0x64e0cd82fd0325 0x4c20cdc36909d1 0xeea1e7c11905ae 0x14c031454f8a9e) (w 0x157618083608ab7 0xf0c1ff855f82fe 0x77c29e439b8736 0x13041b884ba8787)) (q (w 0xdd41c3852887ff 0x127a1ffc3ff0ac3 0x159624c856386e2 0xc8420183c70abd) (w 0x100e026805e878f 0xec22afc32706a5 0xa4412943b1880e 0x101e0f183ba8523))) (q (q (w 0x97a29dc53b02f9 0x1442014567848a 0x100e0df81da80a3 0xd4a2b4c15f03f5) (w 0x15922b5c1b30652 0x52c0ee456d8366 0x14241c285288adf 0x15ce10282508ae3)) (q (w 0x8622bac24504a9 0x96a063c0c70192 0x1040d140c98532 0x5540954219807e) (w 0x9840d181a10432 0x7c0c64155814a 0x1152042c085018a 0xfa20aac155014a)))) (q (q (q (w 0xb0c0d143b18762 0xf920d1c0a504c2 0x6f42b743e587de 0x14a20dec18d0316) (w 0x22412a438b8716 0xfbe197824507d3 0x7720f4c1eb03d1 0xac415e41eb8276)) (q (w 0xf261e4818c857b 0x2c222ac29b0a6d 0x14a2058c0050006 0x15de1c2856f86e6) (w 0x63a1ebc3d907ad 0xac415f418f83d2 0x63a106c20d03d3 0xce4106418f8692))) (q (q (w 0xce61448252841b 0xeba1a4c02104a9 0xdcc24f43af87b2 0x15e619a852c87b3) (w 0x42c011814d0239 0x53610082148047 0x4aa104c1ff0411 0x42c08e410d821a)) (q (w 0x47e085811e823b 0x157a08dc10b0235 0xb8c177412b8682 0x14607f8050842b) (w 0x832177c32f07d1 0xc8c1f8420d8592 0x68e1a581a28593 0x20aac19102a9)))))) (q (q (q (q (q (w 0xf841d44001872e 0xea61ee83aa872f 0x52000c3dd0001 0x80c00a421f843e) (w 0x7fe0ff80148407 0x52100c2010029 0x88c00a421d843a 0xeae26580148447)) (q (w 0x521eec4c30029 0x135400a43e18966 0xfc626c801487d3 0x52259c4cf0029) (w 0x128400a44c3898a 0x108621080148943 0x52262c4c90029 0x110400a448b8916))) (q (q (w 0x4e0098224802b 0x892004c0090449 0x11d41d5400f801e 0xeae23683dc844b) (w 0xfa21eec46b07c1 0x120c1f843e188fe 0xfc623c84b287d3 0x1282220c46f0985)) (q (w 0x1064210446988d2 0x108623984c48833 0x52233c4670915 0xd340aa40158876) (w 0x10ee2a481fa82ab 0x11ae08c854502f9 0x45c0b581690269 0x11aa08bc17b02fe)))) (q (q (q (w 0x5a61918401034a 0x24007801309a5 0x7740c5416b8a3e 0xc4e18983590792) (w 0x59c1a883bf02fd 0xefe2a381f686b3 0xd42235c1cb0875 0x152429843bf877e)) (q (w 0x11be169851088db 0x10f2183c3070625 0x124a189c1cd03a6 0xb4c287447585a6) (w 0x626013818885a7 0x1ba15ec1270579 0x5aa053c24d014e 0xac104448b8542))) (q (q (w 0x12ce09382be8943 0xfa2261c08d04a5 0x13162918009001e 0x8be11780250411) (w 0xd82172c2e506b9 0xd1c1b3435d86aa 0x5ae147816a8993 0xb92265c3790a5d)) (q (w 0x71c1ae42e185c2 0x138c1bc84e885cb 0xc601882be86bb 0xc21fdc3e507f5) (w 0x77c0ca402f805e 0x65619981e88063 0x7da0f4c02b03fd 0x7a20e3c1c703c2))))) (q (q (q (q (w 0x7940fc410b8216 0x954116829283c3 0x5640ae83bc83d3 0x13e41bc84f282b3) (w 0x7e41da8132899f 0x14b41b5852a876b 0xaf619d82bc89ab 0x14b21d8c3b10265)) (q (w 0x143e29284d986f2 0x9542a2c22d0411 0x1403e854984a6 0x15f600482088af7) (w 0x15fe1298255045a 0xfe22c0c3cb07d5 0x13121fcc27f03a6 0x1502262c5230026))) (q (q (w 0xafa2a2c2550a8a 0xac419d81270762 0xe5c05a43b18596 0x8cc1214397879a) (w 0x160e1ba8528879b 0x12ca2c2c21304c1 0x14cc0cb44b38676 0x1f4100458787a2)) (q (w 0x6260c4818a8b13 0x7822c5c0930325 0xa8412d415b82b6 0x2540f1819283c3) (w 0xd7e0e6835e8b1b 0x152036c06d01a1 0x760318065003a 0x53202ac32704a9)))) (q (q (q (w 0x29412f40658072 0x163e16d835281a3 0x1536052854d04c1 0x4722c8c2350299) (w 0xd406245938056 0x7f40c34595817e 0x7f6010802b018a 0x63408ec3c90239)) (q (w 0x1666197818a8b2f 0x4322cdc24504c1 0x2b42cd410d807a 0x93c0148252815b) (w 0x42a2cfc3270b3b 0x62e0c3818b02ea 0xace1a883fb0565 0xfee26b83770999))) (q (q (w 0xfee1fd826f098d 0x982263c2450a71 0xfd41a845398696 0xce619583388b43) (w 0x9822d1c39f07cd 0x97a2d2c25f046a 0xdc426645a78682 0xa342a044cd89ae)) (q (w 0x8b412a44d7864a 0x7a412945a984a6 0xfec26684d083d3 0x133610783e287f7) (w 0x7da2d5c2a50b4d 0x57c0fc45878b0e 0x96c01f825e83f3 0x846108825c8b5b))))))) (q (q (q (q (q (q (w 0x16be1a082450b59 0xa4201ec03d04c1 0x914148c32b0106 0x16ce12585ac8b63) (w 0x15022dac1cd02f9 0x96a2dbc3270106 0x2242a045b9829a 0x16f60ef81a68b77)) (q (w 0x8522dfc24b04bd 0x79c0ce421582a6 0xa24195824e83cf 0x224197818c8b83) (w 0x8401480c08b87 0xdc01c854c8b8b 0xd342b34037869a 0x2400983aa8a9b))) (q (q (w 0x65a2e3c4e1001e 0x78217ac2f705ea 0xd8a0f0c3470496 0x10040eb817d028a) (w 0x4ec0ed41d78a6a 0xdc423b41db826e 0x294130424b8902 0x5560d1815485ef)) (q (w 0x68e0e980e9077d 0xcb619682890b75 0x11c21b1c3150319 0xddc23b447184de) (w 0x11c423d44778902 0xcdc1a8424b8496 0xcfc16d855e88e3 0x1206038857288f7)))) (q (q (q (w 0x9422b9c2450671 0x11dc125422f845e 0x11de19385408497 0x16ea2d3c2450b4d) (w 0xb1c0ca45bb865e 0x16ae12285aa832b 0xc1a056c34d0159 0xcbc2bd430786ae)) (q (w 0x56e076815a8af7 0xfe21acc33706b1 0xa40fe43f981ea 0x7f618e846a8053) (w 0xaf2235c33708d9 0x9242bd42bd8596 0xd6618e835888db 0xada014c1b10051))) (q (q (w 0x15ee15881190646 0x6ec034802f0269 0x4bc0c0817d02a2 0xee41cf83bb0332) (w 0x49c19d81670796 0x50c0be402f8496 0xee41cf802f025e 0x602017c12702ce)) (q (w 0x59c1cf802f0032 0x85c15b401987f6 0xb8c191801907ce 0xb2c15f8131057a) (w 0x66158833b024e 0xbe051809d07d1 0x170a034c08f0b11 0x476044832f023a))))) (q (q (q (q (w 0x12c2097c1070189 0x92c0634131866e 0x45e1258116818f 0x209ac24b0721) (w 0x92c1de40018496 0x60612583988287 0x50a0acc24b02b1 0xcfc28b41bb8002)) (q (w 0x3c2104217867a 0x92e28080130012 0x153215ec3330a2d 0x14fc29842bf814a) (w 0xeea171c1e3032e 0x2540c94391824e 0x9142dc4193824e 0x146a1ccc3410b5e))) (q (q (w 0x49c09943bd86f2 0x67c08681a08267 0x67e1de8522821b 0x17020d0c07106b1) (w 0x9142ce4359848a 0xd9a1dec2890656 0xb9e17382e90536 0x19613080650179)) (q (w 0xa6c17382bf03d9 0x131c1a3813f027a 0xf6020803c827b 0x10bc280813d09c1) (w 0x9ac13a826f09e2 0x14da09ec19f0a46 0xc24185854306ca 0x148c1b8851a827f)))) (q (q (q (w 0x464191817c833f 0xee01d814c83db 0x6020acc00102b1 0x84128415382a6) (w 0xb9e0e985308303 0x147a0fec15f03f9 0x5f209ec19f027a 0xe7c0fa83bb025a)) (q (w 0x5ea096c3d70796 0x79a0cfc1190396 0x41420541ad835a 0xdac28141e781fa) (w 0xdbc1b684b883eb 0x4540ea817a85d3 0x75609382c0822b 0x502160c0a107c1))) (q (q (w 0x4f40c74141827a 0x2609e8008831f 0x4a007c13d001d 0x4f42bf4013827a) (w 0x4f609e857c86cf 0x119a1b7c3790931 0xde428143bb8012 0x3c1dd440b86f6)) (q (w 0xc040be43bb8026 0x7140e48142885f 0x7262178360838b 0x12ba15bc2b1056d) (w 0x86410042c18582 0xe7c08a81168433 0x10c09083ce822b 0x71600081c4822f)))))) (q (q (q (q (q (w 0x4ca165c2cb0af5 0xcec1c84133859e 0x75619d81d4859f 0x75a1afc32106bd) (w 0x46400c41d78642 0xd0c0d783528033 0x152c1db80188687 0xd4e093842a8033)) (q (w 0x14221c8c04d0179 0x9421c0c36b0702 0x8a410443b7804e 0x14b41b585248453) (w 0x127c1b58498885f 0x4d41d1807889c3 0x21c210407987f6 0x6dc062413580f6))) (q (q (w 0x5a4240817a8747 0xdfe1bf85088903 0x1302278c16703d9 0xfc20dac437036a) (w 0x168c0bd450180f6 0x836093820c82f7 0xa36141828d0495 0x7609b81610039)) (q (w 0x720b0c14902c5 0x5740fd401d80b2 0x21c2804059839e 0x73e133838082bb) (w 0x73c1c0c2670a05 0x73c1b685288a37 0xeb421b41cf8a36 0x147e13285048a37)))) (q (q (q (w 0x73c1ad8395085d 0xe4e0b483928a47 0x146229bc1210b79 0x133409e451986e2) (w 0x95412985a9050a 0x115413784fe8a87 0x10b613a842d014a 0x10b6216824509bd)) (q (w 0x12a421685190a39 0x96a216c52109de 0xc2412d44a9848a 0x141c1c285268613) (w 0x13be1b8850889bf 0x14662bb84ff8a06 0x97a2a6c0a5034d 0x3cc0fe4577860a))) (q (q (w 0x43c088831683fb 0x10602081a6821f 0xc22088c34d05ed 0xc05742f7860a) (w 0x95413d8292815f 0x16a213dc32f04a2 0x1502184c30b062a 0x1ba18bc32f011a)) (q (w 0x1be12681770152 0x2a6187831504b5 0x14cc1fb82f506a1 0xeea126c3d107aa) (w 0x83217ac2a50542 0x120a167c2cf0b02 0xc3e23c847d06e2 0xd5c122832b021d))))) (q (q (q (q (w 0xafc2c88260821f 0xd5e122834d014a 0xfa2104c5a90411 0x11cc1eac3f106ee) (w 0x34008800704de 0x361a3810e800f 0x532003c007061d 0x641e240118466)) (q (w 0xa2c12840198782 0xc3e14d8566821f 0x93a18bc28b062d 0x2242cc43c1865e) (w 0x16a4250805487ef 0x7b20c3c329030e 0x11f620085350aba 0x722241c0f70ad1))) (q (q (w 0x10da0e4c4010a6a 0x128627c82710b76 0x6cc1fb8315030d 0x157613284f88a83) (w 0xac15783ef0a12 0x6cc1938597010a 0x9420c2c541030a 0x15040a581850b26)) (q (w 0xc9c10482ee830b 0x13a41d681848413 0x9c421b4185893e 0xeb62968571055f) (w 0x163a0c2c185055d 0x14b210bc517042e 0x6162968571030a 0x1572157c02b076d)))) (q (q (q (w 0x21c0158255048a 0xede0bc811f064e 0x14ea151c2a30b7d 0x146229dc321039a) (w 0xeb629683ad076e 0x6121dbc24500a9 0xaf20c2c4e9075a 0x2215ec3310b0a)) (q (w 0x362198c28f050a 0x1304142810100da 0x7240ec81cd089a 0x52c297835107ea) (w 0x127c08d832b0272 0x9c13e83ef04aa 0xbc15781310056 0x9cc21b809f014a))) (q (q (w 0x144418d82450226 0x322036c46f0046 0x22064c34b041e 0x36615782870502) (w 0x4060178275086d 0x1b428480c901b2 0xbcc2944113848a 0x8dc16f8147029e)) (q (w 0xcbc17b811b0466 0x9c06c82550532 0x9141a781010056 0x9cc21b41018226) (w 0x40403685088227 0x9c428d854880db 0x91408f8179065e 0x3ec1c6410189d2)))))))) (q (q (q (q (q (q (q (w 0x97c13c82350552 0x954182832b04c2 0x7c12280bd055e 0x40408980270056) (w 0x614036834f0556 0xa642bb40fb89d2 0x91401380d904aa 0xfa414c8210804f)) (q (w 0xa1c140807d098a 0x47c19783c104aa 0x146a013c245004e 0xac08f817904ea) (w 0x1b407d8509004e 0xcbc2a484e9030a 0x1424013802b023e 0x9140c2806d01f6))) (q (q (w 0x9ac27c402789d2 0x372013c185004e 0x7ea036c0db0806 0x16fa06cc1d301e6) (w 0x640f640db852e 0x14440b381cd0033 0x11942aa844c81e7 0x314049809f01ae)) (q (w 0x840b281c30b8a 0xfbc2e181870412 0x3cc24f851b0942 0x91421b8027024e) (w 0xf0a079c4e909f2 0x67407381cd00e2 0xdc061849f0a92 0x5940b88003007a)))) (q (q (q (w 0x12c40aa8357014a 0x1444260831f01e6 0x4ac1228395070e 0x9c427c8183086e) (w 0xc9c10b82b904ca 0x9bc296403789d2 0xa442974037806e 0x30e0e681cb089a)) (q (w 0xfa200cc1670031 0x6403d85170426 0xbc13085110a92 0x30c0d784b1064e) (w 0x13a412281b3093e 0xbfc1b08394805f 0xe7c1f284050592 0x144419181ed078a))) (q (q (w 0x167c02a827d040a 0x59c061802f010e 0x6bc0d984b1093e 0x10dc12281b50306) (w 0x9bc13884f90a5a 0xbe01b84e904ca 0x94a01bc083021d 0x156197824900fa)) (q (w 0xa4a03ec0ed03f1 0x1262061c21b0442 0x27423340f385b6 0x15b42af40fb8146) (w 0x1272079c0f3067e 0xc048410186d2 0x406080849e8123 0x43e11e823f0775))))) (q (q (q (q (w 0x2ae1a680ab0acd 0x44e24f83750935 0x46e0f085b30299 0x1262068c34d01a1) (w 0x11aa087c281021e 0x124208fc3190626 0x43e246826f021e 0x126a095c3410951)) (q (w 0x14e2087c10f0aca 0x21c1a441478426 0x55608f8486829f 0x59607d80b70301) (w 0x10f20c0c0870301 0xa2c24e837b02aa 0x59422883bd090a 0x115426380fb014a))) (q (q (w 0x55623a8245093e 0x841db826f0935 0x12420b2c0fb016e 0x15120c1c26f02aa) (w 0x98401c846700f6 0x126c1938341029e 0x126a0c1c2450306 0x8424883b702aa)) (q (w 0x60c07d80b702ca 0x11c0af83b08043 0x30c11c8051081a 0x1214051820b029a) (w 0x3cc24a835b014a 0x404122859f021e 0x124c1ec8113090e 0x127a05bc0fb0936)))) (q (q (q (w 0x16a405b825b05ea 0x91424d83270682 0x10f205bc0fb010e 0x4141d140f3823e) (w 0xd3c043826f0922 0x9dc065410183e2 0x402b80e101be 0xefc0e881430752)) (q (w 0x40420680ed02b6 0x5b40b780f301a6 0xff41e583af032e 0x12240f1824d06a2) (w 0x121419b8017092e 0xdbc24f40018632 0x8423a8001090e 0x29404980fb016e))) (q (q (w 0x1272000c09f08a2 0x1242000c00109c2 0x914000845504de 0x158c24d4001893e) (w 0x802000c4990002 0x4ac2d785a700d6 0x15e00580908043 0x24613182150329)) (q (w 0x9142cf802108ed 0x2de2bc84f88043 0x362065c0610211 0xccc04840d982be) (w 0x37e1a3830e8123 0xa3205bc34f016d 0x9ac28f40e18512 0x3ee19783da81e7)))))) (q (q (q (q (q (w 0x1532055c29d0155 0xaf405b4101869a 0x44e19b824c821f 0x11f20a1c0890411) (w 0x16940324155863e 0x4de09b81ea80cb 0x804101811108d1 0x27405184208223)) (q (w 0xd1c14d85ac82b7 0x4e409d816282cb 0x4ee0b3853c8273 0xb020b1c15f0769) (w 0x4dc0a0416d8136 0x39407d83c9037e 0x149a072c24902ea 0xc5404241418996))) (q (q (w 0x5b42574085829e 0x13402583e082db 0x28c04e83e082df 0x50c18a811c82eb) (w 0x149c1bb852e823b 0x91c14082ba8287 0x50e0a185068307 0x4740c2c26f0a55)) (q (w 0xcbc04480c5010a 0x9bc0a140858286 0x6760d9852b032f 0x35c0724085810a) (w 0x156197805501f6 0x16ec12280d7030d 0x5bc084826509ee 0x7c40cb852b00aa)))) (q (q (q (w 0x2140a182ab08fe 0x12fc044819d0182 0x11ec0c240558282 0x17411580610272) (w 0x4dc0ee827b021a 0xc340a08109037a 0xabc12a80d70186 0x170c1e4810b0046)) (q (w 0x5c404d80a10312 0xcbc04484af02da 0x2e405d81430556 0x62a011c08500aa) (w 0x7dc1f780a30386 0xb4c133811309ee 0x24c0a1832f0112 0xf3204dc4bf03c6))) (q (q (w 0xe64054806108f6 0x77402e82790292 0x42409b80c303d2 0x62c0c680d702e6) (w 0x5d4116802b004a 0x16ec1f782450146 0x50c155832f0112 0x21402a80b90176)) (q (w 0xac058811c8057 0x118c073809b0a56 0x64404280550176 0x50a011c1410046) (w 0x7c1b1402b84ca 0x7e1978089029e 0xac27b84c70a5d 0x1f2011c4e70046))))) (q (q (q (q (w 0x78c19b83510a8e 0xb1c15882b28057 0x424740558636 0x9cc133841b091a) (w 0x1860a983ec8003 0x94203ec3770921 0x403e4085840e 0x127c24c85650936)) (q (w 0x1f603f83908003 0x1e201dc2390075 0x161c00d80970132 0x1e6152848a8037) (w 0x91419c83bd0a01 0x26e051814680ff 0x170a050c3070001 0x16fa054c1710352))) (q (q (w 0x10d2058c3470542 0x1ec08840238046 0xeda05cc2450a92 0x51c05c85c5010e) (w 0x120205cc245064e 0x55205dc1190802 0x12ea05dc0bb04fa 0x99428140c18b06)) (q (w 0x29405c40d78ade 0x11e427182710862 0x15bc06b84f30a06 0x9c421840b98956) (w 0x39613484f281af 0x140c05c81af01ad 0x13bc05cc56f0956 0x1672073c0b9070a)))) (q (q (q (w 0xbc07340fb8662 0xd9a05cc0b906e2 0xa400040e78192 0x42601785088053) (w 0x93a085c529070a 0x1522086c327048a 0xcc404240fb81f6 0x24c2c340858012)) (q (w 0x4e61b885028227 0x42a096c1670259 0x26c0ff414186e2 0x11dc086859f00f6) (w 0x32c0624143848a 0xc012805d0486 0x3ec0a7813702c2 0x474263822d099a))) (q (q (w 0x50c1228089030e 0xca400385190556 0x59c08c853a818b 0x154413285188197) (w 0xc7c15a835e823b 0x51e26384e2826f 0xfba0a9c11d0216 0x54c22f40c5818a)) (q (w 0x6cc06241538862 0xffc0f8811d071e 0x138c28c82ab06b6 0x10c428580cb0002) (w 0x2e40a981e301de 0x2e60a083ff0a32 0x2e605c81410a4d 0x133408540c58336))))))) (q (q (q (q (q (q (w 0x50c26b8283027a 0x1c06282450aea 0x572062c0b9064a 0xdf427182450136) (w 0x13ca062c0c50172 0x31405c837d0a46 0x9b427540b98aae 0x152418a8596818b)) (q (w 0x2e413884fe8197 0xe1425d40b986e6 0x2e605c810a823b 0xe7c1f28405026d) (w 0x734190817d078a 0x4de18b80008217 0xe6a046c08d0001 0xa8408d413d8642))) (q (q (w 0xc0429e411b8442 0xc840e583f901ea 0x50e0d880008283 0x20a9c1ab0001) (w 0x23c00040898112 0x5761978000811f 0x20b0c1a90001 0x5e40db416d82e2)) (q (w 0x5c62b5800082df 0x20b9c3ef0001 0x11b40004175831e 0x616196800082fb) (w 0x20c3c17903b5 0xfdc000406980d2 0x1b60bc806c8313 0x15a0c5c2ef0001)))) (q (q (q (w 0x5e408f405782f2 0x5e60c18000823f 0x200fc01f0001 0x8c00040a98152) (w 0x32e06580008047 0x662000c4c30001 0x101a092c1250132 0x153a0c1c5310a7e)) (q (w 0xdc427a418d839a 0x12da0c7c4f909e6 0x4f20cbc4f306f2 0x10209ec1d904fe) (w 0x14057403f807e 0x1060cb84f8800b 0x68a057c37709f1 0x11c0b141978632))) (q (q (w 0x29e06680a682c7 0x1522066c36b09f1 0x914044815d0052 0xde428d402982e6) (w 0x66604480b309c6 0xa6267802906b9 0x4bc00f8595009d 0xdec27481070286)) (q (w 0x4bc02680ca803f 0xdec00f84e902ba 0x102c284401f8286 0x7c1c040cb803e) (w 0xdd429283790052 0xe1c296401f86f2 0x32c133801f0a52 0x154c272401f8052))))) (q (q (q (q (w 0x7e0cc801e8053 0x5d2065c01909f5 0x10c2083c0a502c2 0x3bc21c412f86ee) (w 0x341f4414381ea 0x5d600381fe801b 0x340ccc5230881 0xfc2006c3e10756)) (q (w 0x113a0cdc3e10706 0xf4c298802f098e 0x894191817f0802 0x540b380710396) (w 0x16c421081110aea 0x340ba83f106b2 0x66c1ee83e10656 0x5d40c583e10332))) (q (q (w 0xf8200ac00d0406 0x9c420c417f8a46 0xd6421080150317 0x5fc22083e102ea) (w 0x87c10e82230b8e 0x2e41cc400d801a 0x5fe19b8256802b 0x21203ec0ff00f9)) (q (w 0x57400040858116 0x22e1a3811a8003 0x47a02ac33300a9 0xb1c048411b81a6) (w 0xcdc08884408123 0xde41f84111866a 0x2ec1fa411f87d2 0x7340888351044a)))) (q (q (q (w 0xc6408f83dd000e 0x562006c2d9001a 0x5840c44045808a 0x80c12a411182da) (w 0x34044815d000e 0xfa2006c3ab02ea 0x3426983f106e2 0xf54210818b001b)) (q (w 0x56612082f2823f 0xb5c1e7804503dd 0x19c0198062808b 0x18e0e784348067) (w 0x19e28183790971 0xc6c0e680bb0b41 0x5d6033816185aa 0x12e20c4c1e302fd))) (q (q (w 0x131c22c840b0056 0x91406884a50632 0x13f402882cd081e 0x1334119823902b6) (w 0x91415283e30b4a 0x13ac2d88507068e 0x582015c4dd084e 0x12e427d84a5066e)) (q (w 0x2c41bc8001014a 0x914015824b050a 0x109c27585b10a0e 0x5d4283400189ba) (w 0x16a427d815d0b62 0x12e2015c083048a 0xf9c1bc839f0b6a 0xac17e82fb0592)))))) (q (q (q (q (q (w 0x16c428383190232 0x9142d484fb02ba 0x20c1478251040a 0x137421384eb0002) (w 0x613a826b0a06 0x1412015c1e30275 0x600080518272 0xcf41a380f309d5)) (q (w 0x5840fa850681a3 0xf40d684b909f6 0x32c25280a506ae 0x13ac2828333048a) (w 0xae4068851901e6 0x72c1748506807b 0x55c0ac40cb83b2 0x3640fd82eb081e))) (q (q (w 0x140c1e9810b05e2 0x58408c80bb05fa 0x294058824b09f6 0x32c283811b094a) (w 0x19c0748245099a 0x3462638459088a 0x34419580e104a5 0x13f4266809b026a)) (q (w 0x91406582d9007a 0x146428280f309d6 0xb7a01ec001088a 0x14ea065c03d069e) (w 0x77c08c816105fa 0xb0c184810109f6 0x294058859b0496 0x3a408d8135094a)))) (q (q (q (w 0x32c03384cd0136 0xb1400084450a0e 0x11641228347007a 0x4d412940cb898e) (w 0x914266809b01c2 0x32c16f80d18656 0x13aa01ec34f007a 0x14401e80cb84d6)) (q (w 0x91404581e8807b 0x129416c846a81c3 0x2c418c81d3014a 0x1334068824b0a0e) (w 0x2c62638459048a 0x16a405881f501c1 0x5740448445048a 0x4e4282801f0972))) (q (q (w 0xf409c85050196 0xc4264403d8002 0x75425982ed0606 0x49c19d85330a96) (w 0xf601e84dc8063 0x86c2d480570299 0x841b480c280af 0x15c12580b1854a)) (q (w 0x22c193824508e6 0x67c27d40578172 0x24c05a83a70802 0xd1c03a80570b36) (w 0x109c024844501e2 0x12940f1819280af 0x10841d280ad0a66 0x1c4047806b016a))))) (q (q (q (q (w 0xa9c12584590b52 0x166c09583e30126 0x13f41938245068e 0xe5c2c6406b8172) (w 0x86203ac127012a 0x1d4252815302da 0xa9c2d4845900e2 0x54125800b0006)) (q (w 0x9141a38473029a 0x12403584fd064e 0x15c05880b90116 0x109c22280f108e6) (w 0x109c00082750a0a 0x109c0628067007a 0x1424000c4dd007a 0x2e04b81c48007))) (q (q (w 0x5601a80390b35 0x7cc1f583b903dd 0x49c167820d0032 0x57c099401985a2) (w 0x1840484035808e 0x47a01cc19504c6 0x26009800f0012 0x3e22382e708b5)) (q (w 0x4e1998337094d 0x974188820b0061 0x4b2023c34704be 0x78c091817f0016) (w 0x59c1e58125080e 0x162c023400b866e 0x78c0cb8449024e 0x9bc26e4047866e)))) (q (q (q (w 0x118a024c4e306ee 0xe202bc4af0312 0xc6402a82b7028a 0x15613980028073) (w 0x202bc057097d 0xdac03f400184de 0x9140b284af083a 0x131c1bd805680c3)) (q (w 0x37c049836d086a 0xff41e580490002 0x19e1bb84aa80af 0x124030805708e1) (w 0x202bc31d0002 0x78c22d406180ce 0x131c1bb84bb02c2 0x1ae19b80490002))) (q (q (w 0x107c03ac1610851 0xdec19b804900d6 0xd441fe83cb02fe 0x24c02b8061066e) (w 0xb64024800101be 0x117202bc275063a 0x11c172800f0072 0x82c26383770976)) (q (w 0x8c42ba8205026e 0xa042d480090192 0x6941fe83cb07ae 0x14d417083f30a96) (w 0x9f418c835107ea 0x594034815d04a6 0x91400083470952 0xc2007c0070092))))))))) (q (q (q (q (q (q (q (w 0x3c0dc842b0142 0x19c1f98137069e 0xc64064801306a2 0x82c13a85730046) (w 0x94c14085a90012 0x12a40b2806902ba 0xb6402b8245068e 0xdec00380490002)) (q (w 0xafc097400f8002 0x9d4024800f0002 0x36043800c801f 0x57412280890b51) (w 0x3c14d80008027 0x10fc07584528003 0x6c29d400f8286 0x59c01581e30676))) (q (q (w 0x19200dc321039a 0x27c07c8253060a 0xc612284330106 0x21418580a7023d) (w 0x26c12985a50546 0x9142198083013e 0x45c05e40398696 0x78c25680a50202)) (q (w 0x73407781f703be 0x118401c8030808f 0x120c20880ff008e 0xb5c0b483d30766) (w 0x94418582050a1a 0x9c4219808304a6 0x13942258245039a 0x4640bd82ca8063)))) (q (q (q (w 0x1124041842a80af 0x10a4041844680c3 0x814038806100ae 0x2e40e6810d08ee) (w 0x6e077801a80c3 0xc413880610051 0x14aa014c27d04fe 0xa41ca8029085e)) (q (w 0xa41b4837e8053 0x13ec14d85108063 0x15c1c284fc80c3 0x11dc102807100c2) (w 0x73405c8021021a 0xddc2744061800e 0x13ea030c06109ba 0x8140e684fd00ae))) (q (q (w 0x145c02b851080cf 0x73405c80670536 0x1c408682050042 0x138c26f800708ee) (w 0x9f401884df00c2 0xddc29240218052 0x15e28280318a5a 0x14b2010c0290042)) (q (w 0x4402f402986ee 0x156420f40118076 0x142201dc02104e2 0x12f201dc03b00a2) (w 0x8401d80518a1e 0xe2402fc0310077 0xdcc01084c10076 0x14201dc03b00be))))) (q (q (q (q (w 0xda4260405f8042 0x12e421f827f097e 0x18602f85610042 0x9f403085b70969) (w 0x8401d805f0ac2 0x8402f8561023a 0x141413884328043 0x17e26c84bc8077)) (q (w 0xea003c007020d 0x75c0dd403b8062 0x4a41e9807706aa 0xac1fc8099012e) (w 0x78c17181830a62 0xc8429684c708c2 0xec268851d0042 0x3d419d81670396))) (q (q (w 0x1394225852509aa 0xae28a805700a2 0xab402c823b018d 0xf7c1e981e501aa) (w 0xf1c09e8141073a 0xfa02bc0f50396 0x15c038830906ca 0x131c03c8461044e)) (q (w 0xa54217852b0a5a 0x841ab82bf0b36 0x14422584d10a3a 0xac25680a5069a) (w 0xae27285050076 0x1394263853108c1 0x13c420083d30a5a 0x112c0e5803b0a1a)))) (q (q (q (w 0x14dc022403f80a2 0x1dc0fb81c70612 0xf4c1d9807100e6 0x1434113815500ae) (w 0xafc230829500f2 0x14742688021098e 0xd2c22580f50396 0xfc25680a50056)) (q (w 0x144217852b0076 0xa4272852d0a0a 0x8141c940218a4a 0x1044128850d02be) (w 0x19403c80ff051e 0x3bc25680a5057e 0x14ac23081cd0036 0xdac0418245098e))) (q (q (w 0x34c01d80b309ca 0x14b41a3805f0042 0x1414292851505a2 0x49c0f1818c8037) (w 0xc400d402b8676 0xe42d2816a8037 0x2cc1a582a3048a 0x8401d84e5013e)) (q (w 0x3fc02340398036 0x120c07d84110616 0x14b41e983b3099a 0x14340e682d70176) (w 0x16c404182450a56 0xe4230805109ca 0x6c010803b0a0a 0x35c281401b8062)))))) (q (q (q (q (q (w 0x8600d852906e6 0x117a015c0ef0055 0xae289802b028e 0x6bc16e813f0685) (w 0x149a018c0b9014a 0x2e428183690056 0xc425585610976 0x6c010852906e6)) (q (w 0xd9c00285aa8043 0x22c19382450a92 0xbc01040058172 0x841c285088057) (w 0x841b8802b0036 0x1ec006401b8036 0x6c07984f4801b 0xa428240218556))) (q (q (w 0x172010c5250042 0x524029855b0066 0xa606e806d030e 0xae13282710849) (w 0xbe05c82dd0685 0xc6281801b01c9 0x12aa00cc0190a15 0x2e42898019005e)) (q (w 0x10c400d80c1031e 0x15bc0188021064e 0x63a00cc4e30042 0x6e00d802f84ca) (w 0x6400d83850005 0x9bc00140198042 0x862b984e88037 0x62018c0010a51)))) (q (q (q (w 0xc4279403384ea 0xe601984308063 0x12c201dc04909d1 0x13da01fc4a30002) (w 0x1192022c52f0002 0x12da023c4570002 0x1422024c4c10002 0x14e27580518002)) (q (w 0x10da02bc0ab09d1 0x6401984250002 0x10dc1bc803880b3 0x1d201cc033083e) (w 0x18c01c8423066a 0xce01980590032 0xe6288800109d9 0x16622680010885))) (q (q (w 0x11a02ec26b0031 0x9bc00c400b8016 0x17c028801880bf 0x404184e880a3) (w 0x54408a40618032 0xd441df843b07fa 0x914006810f005a 0x6400083fb063a)) (q (w 0x6442168033014a 0x13a40e5807104b2 0x1484005803e801b 0x27404f811f002e) (w 0xd4405f859507fa 0xc741a7813102de 0x64000825907f6 0x2e01980510206))))) (q (q (q (q (w 0x6041148029009d 0xce400a85a5045e 0x2f4122828b006e 0x427480330206) (w 0x2c052834d0032 0x2c02b803300a2 0x18402880190002 0x7f400c400b8066)) (q (w 0x10040f68038802b 0x36400a83d305fa 0x6412c80590396 0x4841d983ce802b) (w 0x70401c81a70176 0x13a40bb806f019e 0x10c025804d023e 0x6412c8001017a))) (q (q (w 0x414052834d01b6 0x54209800d0066 0xc7423584b101d2 0x96402380590396) (w 0x8200ac0190002 0x11400680190002 0x11ac07484b1002a 0xc7402380590396)) (q (w 0x14400c800104b2 0x68405f400d8016 0xd3c019816f007e 0x1640e580570032) (w 0x2c006809f01fa 0x14400c800104b2 0x6400084c10066 0xe2a005c01905b2)))) (q (q (q (w 0x14c00580190002 0x602f801904b2 0x102005c0cd09e5 0x2c27b400d8002) (w 0xddc05b400b8002 0x6427984ed02c2 0x402f80030016 0x600084db001a)) (q (w 0x2005c04b023d 0x74071400180ba 0x4dc057400d80b6 0x3200ac00100b2) (w 0xa7c27c8413013e 0x11ac02381e706ee 0x64400a80d303a6 0x8f400f80490632))) (q (q (w 0x2600081790012 0xe82006c0f702c5 0xfe40fb83d10602 0x23200ac0f503a6) (w 0x40ae40178002 0x7600081708033 0x5f2010c00102e5 0x405440298002)) (q (w 0x8e0008022805b 0x5e2019c0010309 0x404040378002 0xfe00080888073) (w 0x1a00fc001003d 0x408840078002 0x600080128083 0xe405e807d0015))))))) (q (q (q (q (w 0x4e07681628017 0x39a01cc03b09c9 0x64122803f006e 0x12f400f8432806f) (w 0x78c093800c8077 0x1184208851505ae 0xf41b8850d095a 0x63c1228542801b)) (q (w 0x641b8800d01e6 0x2e41a9400d802e 0x102416b81e30026 0x10a420e84170866) (w 0x1334008400d801a 0x53c01280a307c6 0xa4005854901f6 0x3cc0c782450042))) (q (q (w 0x5c00c837101fe 0x14015400b801a 0x5c00584270866 0x63c21780e0800b) (w 0x2e001801904ca 0x16fc18082f90225 0x1e418f81d307f2 0x914000802303d2)) (q (w 0xd14132818f085e 0x112c00781e30016 0xc28684ad08c2 0x7c400c803f06e2) (w 0xc7c00a400b800a 0x49c19d836b0046 0x10cc0f180b90856 0x109c20e8415082e)))) (q (q (q (w 0x16002800b0852 0x2e263802f0005 0x2c006c3710865 0x16084801b000a) (w 0x52c0018007005d 0x6c006802d0082 0xa002c109000a 0xea001c00504e2)) (q (w 0xc084801b06e2 0xdc41bc84bc800b 0xc084800500aa 0xc2a980388007) (w 0x7405c82dc8007 0x13cc01883470a4a 0x140c13284310a52 0xc28182710006))) (q (q (w 0xff41dc80348007 0x4c418d83510012 0x429680230a2e 0x13e41c28033006e) (w 0x144416b84b1086e 0x161c2852c8003 0xc274800104d6 0x10da000c00306ee)) (q (w 0xddc2748027005a 0x1302000c0030002 0x41bb8437003e 0x9d400240018006) (w 0xc1bb80010006 0x149413580308003 0xc000852906e6 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2733668 : (runProg 5 (evenMask 217) (s2733668,get4 s2733668 0) p2733668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h42 h44 h56 h63 h114 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733668 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 (R u65 Z1698 65) 101),Z3875,(R (R u1 Z18 1) u5 5)⟩,⟨Z497,Z2356,(R Z4015 u63 63),Z497⟩,⟨Z815,(R u57 Z2925 57),Z4136,Z815⟩,⟨(R Z1312 u28 28),(R u128 Z3304 128),(R Z1312 u28 28),(R Z1312 u28 28)⟩⟩,⟨⟨(R u65 Z65 65),(R u101 Z1895 101),Z3927,(R u65 Z65 65)⟩,⟨Z546,Z2420,Z4052,Z546⟩,⟨Z936,(R u57 Z2953 57),(R Z4160 u63 63),Z936⟩,⟨Z1390,Z3341,Z1390,Z1390⟩⟩,⟨⟨(R u65 Z130 65),Z2053,Z3948,(R u65 Z130 65)⟩,⟨(R Z615 u108 108),Z2619,(R Z4078 u63 63),(R Z615 u108 108)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z3028 121),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u85 Z1487 85),Z3563,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z402,(R Z2220 u108 108),Z3978,Z402⟩,⟨Z749,(R u37 (R u21 Z2710 21) 37),(R Z4119 u42 42),Z749⟩,⟨Z1218,(R Z3181 u64 64),Z1218,Z1218⟩,⟨Z1556,Z3763,Z1556,Z1556⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1761 u100 100) u114 114),Z3895,(R u65 Z23 65)⟩,⟨Z501,Z2367,Z4036,Z501⟩,⟨Z827,(R u121 Z2933 121),(R Z4140 u63 63),Z827⟩,⟨Z1336,(R u128 Z3309 128),Z1336,Z1336⟩⟩,⟨⟨(R u65 Z70 65),(R u101 Z1932 101),(R Z3932 u114 114),(R u65 Z70 65)⟩,⟨Z554,Z2432,Z4059,Z554⟩,⟨Z954,(R u121 Z2976 121),(R (R Z4164 u56 56) u63 63),Z954⟩,⟨Z1423,Z3437,Z1423,Z1423⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u121 Z2100 121),Z3954,(R u36 (R u20 Z161 20) 36)⟩,⟨Z622,(R u36 Z2650 36),Z4086,Z622⟩,⟨(R u85 Z1104 85),(R u121 Z3038 121),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1511,Z3570,Z1511,Z1511⟩⟩,⟨⟨(R u1 Z408 1),(R u44 Z2230 44),Z3986,(R u1 Z408 1)⟩,⟨Z780,(R u101 (R u85 Z2746 85) 101),(R (R Z4123 u42 42) u63 63),Z780⟩,⟨(R u57 Z1242 57),(R u128 Z3291 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1592,Z3784,Z1592,Z1592⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1809,Z3915,(R u65 Z31 65)⟩,⟨Z506,Z2374,Z4041,Z506⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2940 121),(R (R Z4147 u63 63) u114 114),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1341,Z3317,Z1341,Z1341⟩⟩,⟨⟨(R u1 Z103 1),Z1958,(R Z3936 u56 56),(R u1 Z103 1)⟩,⟨Z564,(R u57 Z2490 57),(R Z4064 u63 63),Z564⟩,⟨(R (R u20 Z1013 20) u28 28),Z2999,(R (R u20 Z1013 20) u28 28),(R (R u20 Z1013 20) u28 28)⟩,⟨Z1432,Z3508,Z1432,Z1432⟩⟩,⟨⟨Z284,(R Z2165 u108 108),Z3964,Z284⟩,⟨(R Z670 u69 69),(R u36 (R u20 Z2657 20) 36),Z4097,(R Z670 u69 69)⟩,⟨(R u21 Z1131 21),(R (R Z3074 u28 28) u64 64),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1515,Z3614,Z1515,Z1515⟩⟩,⟨⟨Z459,(R u44 (R u36 Z2241 36) 44),Z3999,Z459⟩,⟨Z789,Z2837,Z4128,Z789⟩,⟨(R u121 Z1265 121),(R u128 Z3295 128),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1606,Z3854,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u37 (R Z1888 u5 5) 37),Z3921,(R u1 Z37 1)⟩,⟨Z529,Z2413,(R Z4046 u56 56),Z529⟩,⟨(R u20 Z898 20),(R u57 Z2947 57),(R Z4154 u56 56),(R u20 Z898 20)⟩,⟨(R Z1365 u28 28),Z3328,(R Z1365 u28 28),(R Z1365 u28 28)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1997 101),Z3940,(R u65 Z118 65)⟩,⟨Z596,Z2594,Z4070,Z596⟩,⟨(R u85 Z1062 85),(R u57 Z3013 57),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R Z1445 u84 84),Z3515,(R Z1445 u84 84),(R Z1445 u84 84)⟩⟩,⟨⟨Z334,Z2170,Z3972,Z334⟩,⟨Z718,(R u36 (R u20 Z2667 20) 36),(R Z4102 u63 63),Z718⟩,⟨(R u20 Z1187 20),(R u121 Z3144 121),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z1519,Z3620,Z1519,Z1519⟩⟩,⟨⟨(R Z481 u42 42),(R u101 Z2304 101),(R Z4010 u56 56),(R Z481 u42 42)⟩,⟨Z804,(R u57 Z2919 57),(R Z4132 u63 63),Z804⟩,⟨Z1288,(R u128 Z3299 128),Z1288,Z1288⟩,⟨(R (R Z1631 u28 28) u64 64),Z3861,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 (R u65 Z1703 65) 101),Z3878,(R u65 Z19 65)⟩,⟨Z498,Z2361,(R Z4016 u63 63),Z498⟩,⟨Z816,(R u57 Z2927 57),(R Z4137 u56 56),Z816⟩,⟨(R Z1314 u28 28),(R u128 Z3305 128),(R Z1314 u28 28),(R Z1314 u28 28)⟩⟩,⟨⟨(R u65 Z67 65),(R u101 Z1898 101),(R Z3929 u42 42),(R u65 Z67 65)⟩,⟨Z547,Z2421,Z4055,Z547⟩,⟨(R u20 Z941 20),(R u57 Z2955 57),(R Z4161 u63 63),(R u20 Z941 20)⟩,⟨Z1391,Z3412,Z1391,Z1391⟩⟩,⟨⟨Z141,(R Z2058 u100 100),Z3951,Z141⟩,⟨(R Z616 u108 108),Z2630,(R Z4082 u42 42),(R Z616 u108 108)⟩,⟨(R u21 Z1078 21),(R u121 Z3029 121),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1500,Z3564,Z1500,Z1500⟩⟩,⟨⟨Z403,(R Z2221 u108 108),Z3979,Z403⟩,⟨Z772,(R u37 (R u21 Z2716 21) 37),(R (R Z4120 u42 42) u56 56),Z772⟩,⟨(R Z1230 u84 84),(R Z3184 u64 64),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z1559,Z3776,Z1559,Z1559⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1765,Z3897,(R u65 Z25 65)⟩,⟨Z503,Z2368,Z4037,Z503⟩,⟨(R u85 (R u65 Z862 65) 85),(R u121 Z2934 121),(R (R Z4144 u56 56) u114 114),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1337,(R u128 Z3310 128),Z1337,Z1337⟩⟩,⟨⟨(R u65 Z71 65),(R u101 Z1933 101),Z3933,(R u65 Z71 65)⟩,⟨Z557,Z2435,(R Z4061 u56 56),Z557⟩,⟨(R Z985 u84 84),(R u121 Z2978 121),Z4165,(R Z985 u84 84)⟩,⟨Z1424,Z3447,Z1424,Z1424⟩⟩,⟨⟨Z172,(R u121 Z2102 121),Z3958,Z172⟩,⟨(R Z643 u5 5),(R u20 Z2651 20),(R Z4088 u114 114),(R Z643 u5 5)⟩,⟨(R u85 Z1107 85),(R u121 Z3039 121),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1512,Z3572,Z1512,Z1512⟩⟩,⟨⟨(R u65 Z434 65),(R u44 (R u36 Z2231 36) 44),Z3988,(R u65 Z434 65)⟩,⟨Z781,Z2753,Z4124,Z781⟩,⟨(R u57 Z1245 57),(R u128 Z3292 128),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1597,Z3792,Z1597,Z1597⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1811,(R Z3917 u63 63),(R u65 Z32 65)⟩,⟨Z512,Z2379,(R Z4042 u114 114),Z512⟩,⟨Z883,(R u121 Z2941 121),(R Z4150 u56 56),Z883⟩,⟨(R Z1362 u28 28),Z3318,(R Z1362 u28 28),(R Z1362 u28 28)⟩⟩,⟨⟨(R u65 Z115 65),(R u101 Z1985 101),Z3937,(R u65 Z115 65)⟩,⟨Z565,Z2562,Z4066,Z565⟩,⟨(R (R u20 Z1014 20) u28 28),(R u57 Z3001 57),(R (R u20 Z1014 20) u28 28),(R (R u20 Z1014 20) u28 28)⟩,⟨Z1436,Z3509,Z1436,Z1436⟩⟩,⟨⟨Z287,(R Z2166 u108 108),Z3966,Z287⟩,⟨Z671,(R u36 Z2661 36),Z4098,Z671⟩,⟨(R u21 Z1142 21),(R Z3102 u108 108),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1516,Z3615,Z1516,Z1516⟩⟩,⟨⟨Z465,(R u44 Z2242 44),Z4000,Z465⟩,⟨Z791,Z2908,(R Z4129 u56 56),Z791⟩,⟨(R u121 Z1268 121),(R u128 Z3296 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1608,Z3858,Z1608,Z1608⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 Z1889 101),Z3923,(R u1 Z43 1)⟩,⟨Z541,Z2414,Z4047,Z541⟩,⟨(R (R Z931 u84 84) u114 114),(R u57 Z2948 57),(R Z4155 u56 56),(R (R Z931 u84 84) u114 114)⟩,⟨(R Z1366 u28 28),Z3331,(R Z1366 u28 28),(R Z1366 u28 28)⟩⟩,⟨⟨(R u65 Z127 65),(R u36 Z2016 36),Z3942,(R u65 Z127 65)⟩,⟨Z597,Z2615,(R Z4075 u56 56),Z597⟩,⟨(R u85 Z1066 85),(R u57 Z3014 57),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u21 Z1449 21),Z3521,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z335,(R Z2217 u108 108),(R Z3973 u114 114),Z335⟩,⟨Z719,Z2678,(R Z4114 u42 42),Z719⟩,⟨Z1190,Z3158,Z1190,Z1190⟩,⟨Z1548,Z3668,Z1548,Z1548⟩⟩,⟨⟨Z489,(R u101 Z2307 101),Z4011,Z489⟩,⟨Z809,(R u57 Z2920 57),(R Z4133 u114 114),Z809⟩,⟨(R Z1309 u28 28),(R u128 Z3300 128),(R Z1309 u28 28),(R Z1309 u28 28)⟩,⟨(R (R Z1632 u28 28) u64 64),Z3862,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1712,Z3879,(R u65 Z21 65)⟩,⟨Z499,Z2362,Z4034,Z499⟩,⟨Z821,(R u121 Z2930 121),Z4138,Z821⟩,⟨Z1319,(R u128 Z3307 128),Z1319,Z1319⟩⟩,⟨⟨(R u65 Z68 65),(R u101 (R Z1904 u69 69) 101),Z3930,(R u65 Z68 65)⟩,⟨Z548,Z2425,Z4056,Z548⟩,⟨(R u20 Z944 20),(R u121 Z2973 121),(R Z4162 u56 56),(R u20 Z944 20)⟩,⟨Z1392,Z3432,Z1392,Z1392⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),(R u121 Z2093 121),Z3952,(R u36 (R u20 Z151 20) 36)⟩,⟨(R Z617 u108 108),Z2647,Z4084,(R Z617 u108 108)⟩,⟨(R u21 Z1083 21),(R u121 Z3036 121),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1501,Z3568,Z1501,Z1501⟩⟩,⟨⟨Z404,(R u44 (R u36 Z2228 36) 44),(R Z3980 u63 63),Z404⟩,⟨Z775,(R u37 (R u21 Z2720 21) 37),(R Z4121 u42 42),Z775⟩,⟨Z1235,(R u128 Z3247 128),Z1235,Z1235⟩,⟨Z1561,Z3780,Z1561,Z1561⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u36 Z1773 36),Z3901,(R u65 Z26 65)⟩,⟨Z504,Z2372,(R Z4039 u42 42),Z504⟩,⟨(R u85 (R u65 Z868 65) 85),(R u121 Z2937 121),(R Z4145 u114 114),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1338,(R u128 Z3313 128),Z1338,Z1338⟩⟩,⟨⟨Z88,(R u101 Z1936 101),Z3934,Z88⟩,⟨Z558,(R Z2459 u64 64),Z4062,Z558⟩,⟨(R u20 Z990 20),(R u121 Z2979 121),(R Z4166 u63 63),(R u20 Z990 20)⟩,⟨Z1426,Z3456,Z1426,Z1426⟩⟩,⟨⟨Z178,(R u121 Z2106 121),(R Z3960 u63 63),Z178⟩,⟨Z645,(R u36 Z2655 36),(R Z4095 u56 56),Z645⟩,⟨(R u85 Z1108 85),(R u121 Z3041 121),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1513,Z3578,Z1513,Z1513⟩⟩,⟨⟨(R u65 Z443 65),(R u44 (R u36 Z2232 36) 44),(R Z3996 u42 42),(R u65 Z443 65)⟩,⟨Z785,Z2806,(R Z4125 u114 114),Z785⟩,⟨(R u57 Z1248 57),(R u128 Z3293 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1600,Z3825,Z1600,Z1600⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1814 u100 100),Z3918,(R (R u65 Z34 65) u69 69)⟩,⟨Z518,Z2382,Z4043,Z518⟩,⟨(R u20 Z894 20),(R u121 Z2944 121),Z4151,(R u20 Z894 20)⟩,⟨(R Z1363 u28 28),Z3321,(R Z1363 u28 28),(R Z1363 u28 28)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1995 101),Z3938,(R u65 Z116 65)⟩,⟨(R Z586 u28 28),Z2563,(R Z4068 u42 42),(R Z586 u28 28)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z3002 57),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1439,Z3510,Z1439,Z1439⟩⟩,⟨⟨(R Z298 u69 69),(R Z2167 u108 108),Z3968,(R Z298 u69 69)⟩,⟨Z694,(R u20 Z2662 20),Z4100,Z694⟩,⟨(R u85 Z1166 85),(R u57 Z3112 57),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1517,Z3616,Z1517,Z1517⟩⟩,⟨⟨Z471,(R u44 (R u36 Z2243 36) 44),(R Z4002 u114 114),Z471⟩,⟨Z793,(R u57 Z2914 57),Z4130,Z793⟩,⟨(R u121 Z1271 121),(R u128 Z3297 128),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z1628 u28 28) u64 64),Z3859,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u101 Z1890 101),Z3924,(R u65 Z62 65)⟩,⟨Z542,Z2415,Z4048,Z542⟩,⟨(R (R Z932 u84 84) u114 114),(R u57 Z2950 57),Z4156,(R (R Z932 u84 84) u114 114)⟩,⟨Z1388,Z3337,Z1388,Z1388⟩⟩,⟨⟨(R u65 Z128 65),Z2045,Z3944,(R u65 Z128 65)⟩,⟨(R Z613 u108 108),Z2616,Z4076,(R Z613 u108 108)⟩,⟨(R u85 Z1068 85),(R u121 Z3026 121),(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨(R u85 Z1475 85),Z3524,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R Z352 u69 69),(R Z2218 u108 108),Z3974,(R Z352 u69 69)⟩,⟨Z723,(R (R (R Z2696 u84 84) u100 100) u114 114),(R Z4115 u42 42),Z723⟩,⟨(R u20 Z1193 20),(R Z3179 u64 64),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1550,Z3756,Z1550,Z1550⟩⟩,⟨⟨Z495,Z2329,Z4012,Z495⟩,⟨Z810,(R u57 Z2922 57),Z4134,Z810⟩,⟨(R Z1310 u28 28),(R u128 Z3301 128),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u128 Z1648 128),Z3864,(R u128 Z1648 128),(R u128 Z1648 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1756,Z3881,(R u65 Z22 65)⟩,⟨Z500,Z2366,Z4035,Z500⟩,⟨Z822,(R u121 Z2931 121),Z4139,Z822⟩,⟨Z1335,(R u128 Z3308 128),Z1335,Z1335⟩⟩,⟨⟨(R u65 Z69 65),Z1905,Z3931,(R u65 Z69 65)⟩,⟨Z551,Z2427,Z4058,Z551⟩,⟨(R u20 Z945 20),(R u121 Z2975 121),(R Z4163 u56 56),(R u20 Z945 20)⟩,⟨Z1393,Z3433,Z1393,Z1393⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u121 Z2096 121),(R Z3953 u114 114),(R u36 (R u20 Z160 20) 36)⟩,⟨Z621,Z2649,Z4085,Z621⟩,⟨(R u85 Z1103 85),(R u121 Z3037 121),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1504,Z3569,Z1504,Z1504⟩⟩,⟨⟨Z405,(R u44 Z2229 44),Z3984,Z405⟩,⟨Z777,(R u101 (R u85 Z2742 85) 101),(R Z4122 u42 42),Z777⟩,⟨(R u57 Z1239 57),Z3263,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1586,Z3783,Z1586,Z1586⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1808,Z3909,(R u65 Z27 65)⟩,⟨Z505,Z2373,Z4040,Z505⟩,⟨(R u85 (R u65 Z873 65) 85),(R u121 Z2938 121),(R Z4146 u114 114),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1340,(R u128 Z3314 128),Z1340,Z1340⟩⟩,⟨⟨(R u1 Z102 1),(R u101 Z1938 101),Z3935,(R u1 Z102 1)⟩,⟨Z559,(R u128 Z2477 128),Z4063,Z559⟩,⟨(R (R u20 Z1011 20) u28 28),(R u121 Z2982 121),(R Z4167 u63 63),(R (R u20 Z1011 20) u28 28)⟩,⟨Z1430,Z3467,Z1430,Z1430⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z2164 u108 108),Z3962,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z668 u69 69),(R u20 Z2656 20),(R Z4096 u56 56),(R Z668 u69 69)⟩,⟨(R u85 Z1109 85),Z3052,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1514,Z3579,Z1514,Z1514⟩⟩,⟨⟨Z455,(R u44 (R u36 Z2240 36) 44),Z3998,Z455⟩,⟨Z787,(R (R Z2830 u56 56) u63 63),Z4127,Z787⟩,⟨(R u57 Z1251 57),(R u128 Z3294 128),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1601,Z3830,Z1601,Z1601⟩⟩⟩,⟨⟨⟨Z35,(R u36 Z1822 36),Z3919,Z35⟩,⟨Z524,Z2409,Z4044,Z524⟩,⟨(R u20 Z897 20),(R u121 Z2945 121),(R Z4153 u63 63),(R u20 Z897 20)⟩,⟨(R Z1364 u28 28),Z3325,(R Z1364 u28 28),(R Z1364 u28 28)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1996 101),(R Z3939 u63 63),(R u65 Z117 65)⟩,⟨Z593,Z2565,Z4069,Z593⟩,⟨(R u85 Z1060 85),(R u57 Z3003 57),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z1442 u84 84),Z3512,(R Z1442 u84 84),(R Z1442 u84 84)⟩⟩,⟨⟨Z305,(R Z2169 u108 108),Z3971,Z305⟩,⟨Z713,(R u36 (R u20 Z2663 20) 36),(R Z4101 u63 63),Z713⟩,⟨Z1182,(R u121 Z3132 121),Z1182,Z1182⟩,⟨Z1518,Z3619,Z1518,Z1518⟩⟩,⟨⟨Z476,(R u37 Z2291 37),(R Z4009 u56 56),Z476⟩,⟨Z797,(R u57 Z2918 57),Z4131,Z797⟩,⟨(R u121 Z1277 121),(R u128 Z3298 128),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z1629 u28 28) u64 64),Z3860,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1894 101),Z3925,(R u65 Z64 65)⟩,⟨Z545,Z2417,(R Z4049 u63 63),Z545⟩,⟨(R (R Z933 u84 84) u114 114),(R u57 Z2951 57),Z4157,(R (R Z933 u84 84) u114 114)⟩,⟨Z1389,Z3339,Z1389,Z1389⟩⟩,⟨⟨(R u65 Z129 65),Z2051,Z3946,(R u65 Z129 65)⟩,⟨(R Z614 u108 108),Z2618,Z4077,(R Z614 u108 108)⟩,⟨(R u85 Z1073 85),(R u121 Z3027 121),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u85 Z1481 85),Z3525,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z401,(R Z2219 u108 108),(R Z3977 u56 56),Z401⟩,⟨Z745,(R (R (R Z2697 u84 84) u100 100) u114 114),(R Z4118 u42 42),Z745⟩,⟨(R u20 Z1199 20),(R Z3180 u64 64),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1553,Z3762,Z1553,Z1553⟩⟩,⟨⟨Z496,Z2345,Z4014,Z496⟩,⟨Z814,(R u57 Z2923 57),Z4135,Z814⟩,⟨(R Z1311 u28 28),(R u128 Z3302 128),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3874,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2733668 ok2733668)
