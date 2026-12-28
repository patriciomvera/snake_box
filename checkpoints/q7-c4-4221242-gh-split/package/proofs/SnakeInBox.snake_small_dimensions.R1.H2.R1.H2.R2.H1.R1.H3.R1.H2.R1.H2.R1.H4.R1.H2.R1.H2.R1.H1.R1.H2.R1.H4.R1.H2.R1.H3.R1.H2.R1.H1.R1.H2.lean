import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2076024 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 576496490458251296) (lf 3285391) (lf 141838207991812)) (node (lf 819742003734659206) (lf 745555) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3288703013) (lf 132506789404901) (lf 3288703013) (lf 3288703013)) (node (lf 105015642742935) (lf 1126034062429536434) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 9597689991) (lf 15503843527) (lf 126454307012636) (lf 9597689991)) (node (lf 1318945) (lf 8389369947) (lf 1318945) (lf 1318945)) (node (lf 12819243183) (lf 139104396091621) (lf 12819243183) (lf 12819243183)) (node (lf 1548349) (lf 68726792364093) (lf 1548349) (lf 1548349))) (node (node (lf 95117487743109) (lf 1794255) (lf 95117487743109) (lf 95117487743109)) (node (lf 99517145063557) (lf 6913040483) (lf 99517145063557) (lf 99517145063557)) (node (lf 132503030849681) (lf 16040911055) (lf 132503030849681) (lf 132503030849681)) (node (lf 106115557138589) (lf 2105473) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 14161191059) (lf 16040730831) (lf 14161191059) (lf 14161191059)) (node (lf 127005875298439) (lf 1071984270166999238) (lf 127005875298439) (lf 127005875298439)) (node (lf 32988906012692) (lf 9445818463007429755056) (lf 32988906012692) (lf 32988906012692)) (node (lf 11732412989545260630046) (lf 3252619) (lf 11732412989545260630046) (lf 11732412989545260630046)))) (node (node (node (lf 9798992004) (lf 9445602264933595545760) (lf 1179664) (lf 9798992004)) (node (lf 120409073885339) (lf 761877) (lf 120409073885339) (lf 120409073885339)) (node (lf 15906250925) (lf 132506789404841) (lf 15906250925) (lf 15906250925)) (node (lf 855784546461073558) (lf 974951) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 11208351879) (lf 15503777927) (lf 138551351017536) (lf 11208351879)) (node (lf 10805829789) (lf 14832853149) (lf 10805829789) (lf 10805829789)) (node (lf 11745419407) (lf 139104396091565) (lf 11745419407) (lf 11745419407)) (node (lf 68723839311925) (lf 576529479028670524) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 87420906365063) (lf 14027432133) (lf 87420906365063) (lf 87420906365063)) (node (lf 125906229502117) (lf 486445941139456036) (lf 125906229502117) (lf 125906229502117)) (node (lf 132504104607917) (lf 1974385) (lf 132504104607917) (lf 132504104607917)) (node (lf 103915996946589) (lf 8657969217) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 3556941843) (lf 1513254010252525584) (lf 3556941843) (lf 3556941843)) (node (lf 1384489) (lf 1071983720075411622) (lf 1384489) (lf 1384489)) (node (lf 9002857885867424759956) (lf 1007699) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12953575599) (lf 3178789) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 13221568645) (lf 6778626117) (lf 1474612) (lf 13221568645)) (node (lf 6936696433977169445004) (lf 1720470) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15906349229) (lf 15638241449) (lf 15906349229) (lf 15906349229)) (node (lf 106115288703145) (lf 8389615707) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 1122313) (lf 1044949476048404616) (lf 1122313) (lf 1122313)) (node (lf 864779649745649808) (lf 1135028616763637916) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1450033) (lf 1135037413527748780) (lf 1450033) (lf 1450033)) (node (lf 68723570810909) (lf 9445872513899808129212) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 927837191354310790) (lf 15906611405) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 56628540153895) (lf 8707908163813707907236) (lf 56628540153895) (lf 56628540153895)) (node (lf 8855301943827497320616) (lf 4722875450107926216752) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 7084401006900703232156) (lf 2105585) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 99516339626117) (lf 14027448465) (lf 99516339626117) (lf 99516339626117)) (node (lf 8560118009301034123428) (lf 57731273498665) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1499191) (lf 2007267) (lf 1499191) (lf 1499191)) (node (lf 12819292335) (lf 3244331) (lf 12819292335) (lf 12819292335)))) (node (node (node (lf 13221798021) (lf 125907840311429) (lf 1884262) (lf 13221798021)) (node (lf 8117414157133615890572) (lf 14832853147) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7449485359) (lf 62129722662989) (lf 7449485359) (lf 7449485359)) (node (lf 12685107355) (lf 2056411) (lf 12685107355) (lf 12685107355))) (node (node (lf 9731907717) (lf 745551) (lf 9731907717) (lf 9731907717)) (node (lf 10773348923201055662084) (lf 17181671584) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 62126769446953) (lf 16175194343) (lf 62126769446953) (lf 62126769446953)) (node (lf 103916399665309) (lf 140754267521214) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 7674638256168252850316) (lf 5436465223) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 100616656707719) (lf 4353927054535982596134) (lf 100616656707719) (lf 100616656707719)) (node (lf 12550840499) (lf 132507192107217) (lf 12550840499) (lf 12550840499)) (node (lf 35738356244535) (lf 141304224686273) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 12282159251) (lf 14027432081) (lf 12282159251) (lf 12282159251)) (node (lf 1532077) (lf 7584161893) (lf 1532077) (lf 1532077)) (node (lf 531454995955236886) (lf 2056403) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1581121) (lf 3195211) (lf 1581121) (lf 1581121))))) (node (node (node (node (lf 1106053) (lf 106115691389089) (lf 3252619) (lf 1106053)) (node (lf 87421711769747) (lf 1794259) (lf 87421711769747) (lf 87421711769747)) (node (lf 7315234853) (lf 15638257893) (lf 7315234853) (lf 7315234853)) (node (lf 855785096552530086) (lf 16980549861) (lf 855785096552530086) (lf 855785096552530086))) (node (node (lf 10134560903) (lf 13893165191) (lf 138550679928886) (lf 10134560903)) (node (lf 35736342749213) (lf 8389369933) (lf 35736342749213) (lf 35736342749213)) (node (lf 11879702671) (lf 132507057823949) (lf 11879702671) (lf 11879702671)) (node (lf 68723839311931) (lf 576529479968325724) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 95118293082253) (lf 14631420108) (lf 95118293082253) (lf 95118293082253)) (node (lf 125906229469349) (lf 15504023779) (lf 125906229469349) (lf 125906229469349)) (node (lf 106114751766697) (lf 16040911023) (lf 106114751766697) (lf 106114751766697)) (node (lf 139101174472885) (lf 8658067569) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 10403111059) (lf 16040714439) (lf 10403111059) (lf 10403111059)) (node (lf 819750800968704134) (lf 1071984270166999206) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 32988905898004) (lf 1007735) (lf 32988905898004) (lf 32988905898004)) (node (lf 12953575611) (lf 3260675) (lf 12953575611) (lf 12953575611)))) (node (node (node (lf 2483200005) (lf 9445602264933327044768) (lf 1277980) (lf 2483200005)) (node (lf 981886983952621714) (lf 6241689621) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12684992677) (lf 15638257833) (lf 12684992677) (lf 12684992677)) (node (lf 106115288719541) (lf 974903) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 11208417415) (lf 15503843527) (lf 126459138850916) (lf 11208417415)) (node (lf 12953329823) (lf 16980353229) (lf 12953329823) (lf 12953329823)) (node (lf 16040452263) (lf 132507057627309) (lf 16040452263) (lf 16040452263)) (node (lf 68723839311917) (lf 9445872513900345131228) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 96217938927759) (lf 14832771277) (lf 96217938927759) (lf 96217938927759)) (node (lf 125906229436549) (lf 130307766132933) (lf 125906229436549) (lf 125906229436549)) (node (lf 132503030833297) (lf 62129856946225) (lf 132503030833297) (lf 132503030833297)) (node (lf 139100905971885) (lf 17249050865) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 3557007381) (lf 1712335) (lf 3557007381) (lf 3557007381)) (node (lf 468400752277372964) (lf 1908841) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 9002839869819446395028) (lf 1007667) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12953575583) (lf 3309861) (lf 12953575583) (lf 12953575583)))) (node (node (node (lf 11074117765) (lf 15369609413) (lf 1490998) (lf 11074117765)) (node (lf 8117288054694580748428) (lf 14094483606) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15906218125) (lf 16175145129) (lf 15906218125) (lf 15906218125)) (node (lf 101717040857256) (lf 8389615675) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 92918464454791) (lf 127556637982856) (lf 92918464454791) (lf 92918464454791)) (node (lf 1351717) (lf 17248788689) (lf 1351717) (lf 1351717)) (node (lf 62126769446959) (lf 1957999) (lf 62126769446959) (lf 62126769446959)) (node (lf 68723570745373) (lf 9445872510601273245884) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 6493974569610265067656) (lf 14832738445) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 56628540137479) (lf 9003056068993060733092) (lf 56628540137479) (lf 56628540137479)) (node (lf 3691421747) (lf 4722875450107657584688) (lf 3691421747) (lf 3691421747)) (node (lf 9298023808194401697948) (lf 17248952513) (lf 9298023808194401697948) (lf 9298023808194401697948))) (node (node (lf 1237015) (lf 1712333) (lf 1237015) (lf 1237015)) (node (lf 8560118009301034107016) (lf 7584161895) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 279253416822489110) (lf 2007251) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 12819292319) (lf 3260715) (lf 12819292319) (lf 12819292319)))) (node (node (node (lf 7231862348606289805445) (lf 125358017388676) (lf 1966192) (lf 7231862348606289805445)) (node (lf 1302559) (lf 16846119067) (lf 1302559) (lf 1302559)) (node (lf 4228243495) (lf 68727060930637) (lf 4228243495) (lf 4228243495)) (node (lf 12819325083) (lf 2056379) (lf 12819325083) (lf 12819325083))) (node (node (lf 11342520453) (lf 181425459019852) (lf 11342520453) (lf 11342520453)) (node (lf 99517413531813) (lf 140752254009504) (lf 99517413531813) (lf 99517413531813)) (node (lf 62126769446929) (lf 132507192058063) (lf 62126769446929) (lf 62126769446929)) (node (lf 139100906021045) (lf 17181917374) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 7674638256168252850312) (lf 7449747535) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 127005875314855) (lf 4353900032388126785574) (lf 127005875314855) (lf 127005875314855)) (node (lf 12148170899) (lf 9445818464107210014928) (lf 12148170899) (lf 12148170899)) (node (lf 35738356244511) (lf 17249050817) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 10671546503) (lf 1974481) (lf 10671546503) (lf 10671546503)) (node (lf 1532079) (lf 62129454227497) (lf 1532079) (lf 1532079)) (node (lf 531458844581478422) (lf 2056371) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 576496490592567344) (lf 3293515) (lf 576496490592567344) (lf 576496490592567344))))) (node (node (node (node (lf 1204357) (lf 106115557171361) (lf 3187075) (lf 1204357)) (node (lf 102815008792731) (lf 1728659) (lf 102815008792731) (lf 102815008792731)) (node (lf 11879686309) (lf 128108608659625) (lf 11879686309) (lf 11879686309)) (node (lf 855785096552530070) (lf 16980549813) (lf 855785096552530070) (lf 855785096552530070))) (node (node (lf 11208302727) (lf 1892551) (lf 126456722931776) (lf 11208302727)) (node (lf 35736342749201) (lf 8389369885) (lf 35736342749201) (lf 35736342749201)) (node (lf 16040468655) (lf 132507057823917) (lf 16040468655) (lf 16040468655)) (node (lf 68723570860061) (lf 576529479968325692) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 112710479126669) (lf 5436448837) (lf 112710479126669) (lf 112710479126669)) (node (lf 125905424130181) (lf 15436906723) (lf 125905424130181) (lf 125905424130181)) (node (lf 97318390276241) (lf 16040714415) (lf 97318390276241) (lf 97318390276241)) (node (lf 106115557073053) (lf 8658067521) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 7748434236364146507923) (lf 13893165199) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1035923583082487942) (lf 1044962122311188646) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6936804533563976614036) (lf 974899) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 106115691372719) (lf 3293443) (lf 106115691372719) (lf 106115691372719)))) (node (node (node (lf 10000343173) (lf 9445602263833815416992) (lf 1294366) (lf 10000343173)) (node (lf 1286173) (lf 50583038361620) (lf 1286173) (lf 1286173)) (node (lf 11611185293) (lf 16175145189) (lf 11611185293) (lf 11611185293)) (node (lf 101717107974313) (lf 7986798647) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 13355901063) (lf 127557309087940) (lf 138554572243056) (lf 13355901063)) (node (lf 10805813393) (lf 14832738461) (lf 10805813393) (lf 10805813393)) (node (lf 16040583343) (lf 139104127590573) (lf 16040583343) (lf 16040583343)) (node (lf 68723839311901) (lf 9445872513900345131196) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 113811198713999) (lf 14832738501) (lf 113811198713999) (lf 113811198713999)) (node (lf 1026915284316102788) (lf 9003074085041039229124) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 132504104607913) (lf 62129722499121) (lf 132504104607913) (lf 132504104607913)) (node (lf 139100905971869) (lf 2105597) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 3556941829) (lf 16174948559) (lf 3556941829) (lf 3556941829)) (node (lf 468400752277372936) (lf 62129454243941) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 9002857884217955877012) (lf 811059) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12819325111) (lf 3227943) (lf 12819325111) (lf 12819325111)))) (node (node (node (lf 11074183301) (lf 13758931077) (lf 1572928) (lf 11074183301)) (node (lf 8117414157133615939724) (lf 1622166) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8707709976289488437388) (lf 1941613) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 105565532897448) (lf 2072827) (lf 105565532897448) (lf 105565532897448))) (node (node (lf 9731907719) (lf 127557309087880) (lf 9731907719) (lf 9731907719)) (node (lf 55528357437477) (lf 17181671632) (lf 55528357437477) (lf 55528357437477)) (node (lf 62126769446957) (lf 62129856897103) (lf 62126769446957) (lf 62126769446957)) (node (lf 106115557187765) (lf 16846282943) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 7674566190327676371080) (lf 15906480269) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 10846928735012546469894) (lf 9003074085041038983332) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 3959857203) (lf 4722875449008145956912) (lf 3959857203) (lf 3959857203)) (node (lf 9298023808193998979228) (lf 2105537) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 1252017190627065862) (lf 16174948557) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 163831125229612) (lf 62129454243881) (lf 163831125229612) (lf 163831125229612)) (node (lf 531458844581576742) (lf 2007219) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 12819226783) (lf 3309867) (lf 12819226783) (lf 12819226783)))) (node (node (node (lf 2617434119) (lf 1630279) (lf 2064508) (lf 2617434119)) (node (lf 105014166282391) (lf 1126020867820241050) (lf 105014166282391) (lf 105014166282391)) (node (lf 7449600047) (lf 68727060930605) (lf 7449600047) (lf 7449600047)) (node (lf 16845856923) (lf 16846119099) (lf 16845856923) (lf 16845856923))) (node (node (lf 11342585993) (lf 1695949) (lf 11342585993) (lf 11342585993)) (node (lf 95119098552453) (lf 17181573280) (lf 95119098552453) (lf 95119098552453)) (node (lf 106114751783081) (lf 16175194319) (lf 106114751783081) (lf 106114751783081)) (node (lf 139100906021021) (lf 17181819070) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 7674638256168252833928) (lf 7449731143) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 100617059360903) (lf 4353927054535982366758) (lf 100617059360903) (lf 100617059360903)) (node (lf 1482805) (lf 9445818464107209818288) (lf 1482805) (lf 1482805)) (node (lf 35738356211759) (lf 17248952513) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 12282224791) (lf 1712273) (lf 12282224791) (lf 12282224791)) (node (lf 12483674284) (lf 7047258153) (lf 12483674284) (lf 12483674284)) (node (lf 105015777091735) (lf 1859795) (lf 105015777091735) (lf 105015777091735)) (node (lf 576496490592567328) (lf 3211601) (lf 576496490592567328) (lf 576496490592567328))))) (node (node (node (node (lf 1204359) (lf 9445602264933595545776) (lf 3219847) (lf 1204359)) (node (lf 120407194837147) (lf 761925) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685025453) (lf 16175145191) (lf 12685025453) (lf 12685025453)) (node (lf 828762948696850582) (lf 16443547829) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 13355786375) (lf 1630343) (lf 131954281152576) (lf 13355786375)) (node (lf 35736342732817) (lf 16980353243) (lf 35736342732817) (lf 35736342732817)) (node (lf 12819226791) (lf 139104396091597) (lf 12819226791) (lf 12819226791)) (node (lf 35738221977629) (lf 576529479968194620) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 112710479093893) (lf 6241787981) (lf 112710479093893) (lf 112710479093893)) (node (lf 99517413499013) (lf 486445941139456068) (lf 99517413499013) (lf 99517413499013)) (node (lf 132503030833321) (lf 1080995317645164718) (lf 132503030833321) (lf 132503030833321)) (node (lf 139101174472877) (lf 70926889525313) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 1220629) (lf 16040714383) (lf 1220629) (lf 1220629)) (node (lf 1035927981531652230) (lf 1071984270166769830) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9002857885867424759972) (lf 1007715) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12953575607) (lf 3277079) (lf 12953575607) (lf 12953575607)))) (node (node (node (lf 11074084997) (lf 1613893) (lf 1376296) (lf 11074084997)) (node (lf 121506840682645) (lf 1720518) (lf 121506840682645) (lf 121506840682645)) (node (lf 15906218149) (lf 132506789388457) (lf 15906218149) (lf 15906218149)) (node (lf 106115288719529) (lf 2056315) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 13356032135) (lf 114362498449544) (lf 13356032135) (lf 13356032135)) (node (lf 12953329821) (lf 16980353181) (lf 12953329821) (lf 12953329821)) (node (lf 16040452239) (lf 1135039063399170220) (lf 16040452239) (lf 16040452239)) (node (lf 68723570810925) (lf 9445872513900345000124) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 927837190414786694) (lf 15906480325) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1368103) (lf 9003074085041039229092) (lf 1368103) (lf 1368103)) (node (lf 132503030800529) (lf 4722875450107926216784) (lf 132503030800529) (lf 132503030800529)) (node (lf 139100905906333) (lf 17249050817) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 99516339626131) (lf 16174948559) (lf 99516339626131) (lf 99516339626131)) (node (lf 6789194545579406164104) (lf 7047274597) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9002857885867424645268) (lf 2056437) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12819325087) (lf 3162411) (lf 12819325087) (lf 12819325087)))) (node (node (node (lf 13221666949) (lf 15369543813) (lf 1867876) (lf 13221666949)) (node (lf 8117414155484147122316) (lf 14094483606) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 3288719399) (lf 68727060930661) (lf 3288719399) (lf 3288719399)) (node (lf 12819341499) (lf 16980599003) (lf 12819341499) (lf 12819341499))) (node (node (lf 92918464454789) (lf 127557309071496) (lf 92918464454789) (lf 92918464454789)) (node (lf 55528894308389) (lf 14765654176) (lf 55528894308389) (lf 55528894308389)) (node (lf 35737416572945) (lf 62129856897071) (lf 35737416572945) (lf 35737416572945)) (node (lf 106115557187741) (lf 17181917422) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 7674638247921714299016) (lf 1695823) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 100617059377319) (lf 4353927054535982596166) (lf 100617059377319) (lf 100617059377319)) (node (lf 12282405043) (lf 132507192107241) (lf 12282405043) (lf 12282405043)) (node (lf 1564735) (lf 17249050865) (lf 1564735) (lf 1564735))) (node (node (lf 10671546515) (lf 16174948557) (lf 10671546515) (lf 10671546515)) (node (lf 1433773) (lf 7047274537) (lf 1433773) (lf 1433773)) (node (lf 531458844581576726) (lf 2056419) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 7084410014100092207262) (lf 3277119) (lf 7084410014100092207262) (lf 7084410014100092207262)))) (node (node (node (lf 4765048839) (lf 1695943) (lf 100066027552796) (lf 4765048839)) (node (lf 855771900802154638) (lf 1810525) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11879702695) (lf 68726792429645) (lf 11879702695) (lf 11879702695)) (node (lf 9224227824150620029082) (lf 2072701) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 86321394720901) (lf 1794253) (lf 86321394720901) (lf 86321394720901)) (node (lf 125905692598437) (lf 140752254009504) (lf 125905692598437) (lf 125905692598437)) (node (lf 132504104607919) (lf 16175194287) (lf 132504104607919) (lf 132504104607919)) (node (lf 106115557138605) (lf 16779165886) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 10134659219) (lf 14027448519) (lf 10134659219) (lf 10134659219)) (node (lf 127005875364007) (lf 131407277777063) (lf 127005875364007) (lf 127005875364007)) (node (lf 32988906012708) (lf 9445818464106941382832) (lf 32988906012708) (lf 32988906012708)) (node (lf 35738356211743) (lf 3227907) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 12282159239) (lf 16174948497) (lf 12282159239) (lf 12282159239)) (node (lf 1417261) (lf 7584161833) (lf 1417261) (lf 1417261)) (node (lf 101717107859607) (lf 1728691) (lf 101717107859607) (lf 101717107859607)) (node (lf 576496490592469024) (lf 3318163) (lf 576496490592469024) (lf 576496490592469024))))))
set_option maxRecDepth 65536 in
private def p2076024 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5960b2837502dd 0x31e03880c70392 0x5920b7c1570309 0x3f2060c0710182) (w 0xec20f1c1e303d2 0x5e21bac3b306de 0xb521d8c2db06da 0xeda168c2d106e2)) (q (w 0x66404542d586f2 0xa520ccc0930132 0xf3c1d74371843e 0xe541d743b3872a) (w 0x70c1c283b2885f 0x10c60f981848767 0x10ce11280db05c9 0x103a21ac22505c9))) (q (q (w 0xc2c20984190866 0x105221bc419081e 0xeb221cc40f0322 0x89c14a443b872a) (w 0x10be1e6842e887b 0x8ec1fa83ff07f5 0x3640c343f581ea 0x10fe113800887f7)) (q (w 0xeba220c0bb02c9 0x3f20e6c1cd070a 0xc9c1ba4105820a 0x106c17c84168887) (w 0x11160f680fc85f3 0xa72223c31506e9 0xaac15a4449872e 0x73615781cc8897)))) (q (q (q (w 0xe02226c3c90835 0xe541db439d873a 0x6ec0e580fc889f 0x114e0a9815e88a3) (w 0x5d222ac3670591 0x11402a445782a6 0x6f40e780fc88b3 0x73e1cb8380837b)) (q (w 0x4261af810906b5 0x3f21cbc35b0662 0xc541d1445b8736 0xf841ef800088bb) (w 0xf861b5817887bf 0x59a1cec2830739 0x1186064845f82ae 0x5d21f8c3f101e9))) (q (q (w 0xd9c163446386da 0x6d60da80fc88cb 0x6e60e481b901f9 0x5ca085c10b02d1) (w 0x5e20b9c17b06ca 0x10c02c417b82a6 0xd961b583a680b3 0x77c22b446782c2)) (q (w 0x13e094804e88af 0x7520dac1bf0369 0x4520e9c1d301f2 0x3f20eac14906ae) (w 0xa0c14744698686 0x11b60f383ba88d7 0x6de0db81c501f9 0x61a0e2c0af0419))))) (q (q (q (q (w 0xad2237c02d005e 0xb0c17144718562 0x11d613782bc88e7 0xe9215cc2a90571) (w 0x47c1054477862e 0x11ee06f818288f3 0x592042c085033d 0x11b223ec00d001e)) (q (w 0xac071447f87aa 0xeb20c0c1270302 0x48408244818642 0x79423c8182820b) (w 0x11160f8844483cb 0xee423cc12b0305 0xb62241c39503e2 0x42c0b544858582))) (q (q (w 0x121e16082da8217 0x120e0ab848308a1 0x14a244c45b0771 0x116a245c0250052) (w 0x6b420f448d824a 0xcfc22d448f8846 0xeea248c3bd0776 0xdac1c7817703ae)) (q (w 0xf141e4842c8927 0x3f40f783ba885b 0x434066449588b6 0xa4027410d8026) (w 0x124e1b18492809f 0x21f2c3e50001 0xfbc07a400187c6 0x3d61f980f487c7)))) (q (q (q (w 0xf8a11dc3f90475 0x101c11d43e3880a 0xfb620183ec8477 0x3d2000c4010001) (w 0xffc1f240f58802 0xfbe0a9816087cb 0x7da1f9c4450309 0xe5422783bb025a)) (q (w 0xf2409d81fe87f3 0xef4083848c87ff 0x7ac10582090776 0x100e05b815e8803) (w 0x59a202c47706d6 0x43404c4407802a 0xe541dd410d82ca 0x125e0688484891b))) (q (q (w 0x802042c1590109 0x1dc03244998272 0x1bc041815b050a 0x1de06882da80cb) (w 0xa3a041c251075d 0x62c0c242db843e 0x1ee03d843c8937 0xe9a24ec317058d)) (q (w 0x6960d2849f8726 0x1232250c3cf0875 0x55c0ca44a383c6 0x12320b2c16502da) (w 0x6fc24844a583e6 0xf4c0c581e7040e 0x127e0d1849e840f 0xc7c12284650745)))))) (q (q (q (q (q (w 0x46408b8484863f 0x4660eb8174822f 0xb82242c33906bd 0x129e19c8307044a) (w 0xe92243c389090d 0x55c24d446588ca 0x6600c80088937 0x76e0d181db03f9)) (q (w 0x10ea254c33d089d 0x12ae1c281cb0652 0x79c10381490921 0x14402b420787a6) (w 0x7861fb81e080af 0xeea1fbc377077d 0xe541e584ab088a 0x125e1c68496895b))) (q (q (w 0x12be1e981e30921 0x52409f81e30911 0x4b424a413f87a6 0x1226255848d089e) (w 0x12ae147802d0101 0xe9a258c1f50921 0x1f421844b3835a 0x12d61bd816a8863)) (q (w 0x1da25bc21f0485 0x85411b4077871a 0x12e60d58200846f 0x4611a80110459) (w 0x5a225dc21b0459 0x4b41a34407880e 0x12fe246844f097b 0xa52255c4ab0521)))) (q (q (q (w 0x10c2260c22700fe 0xcf41cb443182ae 0x45e08b81fe872f 0x4fa261c1a90749) (w 0x78c104413f8672 0x11e609684788413 0x392037c06f0011 0xb0424e44c58056)) (q (w 0xeec23c845a893b 0x392263c445077a 0x9ec1b044c9823e 0x11860e484608997) (w 0xb2616082ed0591 0xaf2037c07100dd 0x6a420244cd84f6 0x133e13d82b4880b))) (q (q (w 0x8861a0822105c1 0x662268c339076d 0xcf41de4047808e 0x12ee00884ba8333) (w 0xe0c1ca81c70759 0xe540e6432d865a 0xeb609b81fe839b 0xeea269c33305ad)) (q (w 0xa420cec19d0336 0xeea26ac28f005a 0x135225ec3b7097a 0x9cc15b44d786f2) (w 0x136e090835c89b3 0x1202089c113065d 0xe6414e44818706 0x12661e3849889bb))))) (q (q (q (q (w 0xd7a1a9c13906a5 0xf2c244426d84da 0x137e14182908913 0xeaa270c39508fd) (w 0xe0c1ca83210796 0x138e06d81868707 0x802202c3c70809 0x7cc0c444e5835a)) (q (w 0x8f4137839689cf 0x7bc042439787a2 0x21607e845b0372 0x11615680450125) (w 0x1002049c0170435 0x11220f7c3d50156 0x90a200c2a70506 0x3f2224c26b04e6))) (q (q (w 0xebc1d58111032e 0x40e08183a8875f 0x13a60978267068d 0x40e0d7810302bd) (w 0x7f20d7c07f07f5 0x13ae0d683fb8146 0x5aa239c0df08e5 0xde414b44ed86fe)) (q (w 0xcf413644ef877e 0x2f605e80f284db 0x10ca223c1a1088d 0x95408944338586) (w 0x24e12680928227 0x121a12ac3cf0659 0xe1c230432d85de 0x116056804488c3)))) (q (q (q (w 0x12e2182c3050865 0xbc424b4135826a 0x91e123831e85e3 0x10aa09ac3c70269) (w 0x113a17ec2f705fa 0x118c16c431f879a 0x118e15582428867 0xc641634487854e)) (q (w 0xc661418296858f 0xba222ac45508ed 0xab415d446988d2 0x7403a449784ee) (w 0xa5203ac17702ea 0xa5225cc02b005e 0x11aa013c023004e 0x9c4121446b844a))) (q (q (w 0x12961e684a489e3 0x54009808b012d 0xf941f54013800a 0xfb406a40158172) (w 0x6dc0e2409787e2 0x6de1e7848c81ab 0x5e60bc836d05b1 0x12aa0e2c3cf089d)) (q (w 0x43c0b3837f02b6 0x7ac0e183850942 0x7ae0db81e303ce 0xd04178c2f10831) (w 0x7ac21c82a70486 0x95420b81c50666 0x6dc0f381e30826 0x70c1d984a104a2))))))) (q (q (q (q (q (q (w 0xa420dbc1f9070a 0x520e1c28500f2 0x2e0af81610016 0x5607b80fb03a1) (w 0x119a0e2c18d08bd 0xefa0e8c2a500d6 0xf0c21441eb888a 0xc0417143b38792)) (q (w 0x60c26281848793 0xf3e0ab8182830b 0xf961c882a10745 0xb2219bc33707e9) (w 0xada05bc317016e 0x4e40fd43eb84fa 0x10e6068817287db 0x7f2250c18d02dd))) (q (q (w 0xd9c16c44ab83ae 0x46c08e82d8898b 0x1d400083e68237 0x1d603683de8003) (w 0x3921efc3cd0919 0xf9e04f80290252 0x13ce0f983d10779 0xa841c8c391074d)) (q (w 0x13de156824289eb 0xe4c1d244f98552 0x10741e681cc8727 0x10720e6c4110816) (w 0xe4a0dbc411036e 0x6dc20a43938346 0x38607082e489f7 0x96612c825d069d)))) (q (q (q (w 0xc0419c82c305c1 0xb0c19c83c884bb 0xb7606882dc869f 0x90a1e4c343063d) (w 0x62c20944fd8682 0x79c0f2818489ff 0x4e41aa41e582ae 0x104410384128a03)) (q (w 0x90a281c415040f 0x6fc0f145058732 0x822105c20b041a 0x82c09e8143036a) (w 0x6d62228490827b 0xfe20dbc39f036d 0x6a41d4420b82b2 0x14261e2841c8a0f))) (q (q (w 0x57c005810103f5 0xd0423183ae8017 0xe5418f848d0686 0x1ac2084101879a) (w 0xccc1de406b8816 0x11140dc844082bf 0xfa405c444183e2 0xe1c06181c48173)) (q (w 0xfa6037840a838b 0xaea271c15709c5 0x44c00d450b84de 0x854117401b85a2) (w 0x96c1a8411384e6 0xd141df421586aa 0x9ce09681bc84b7 0xc7a1a2c4b10929))))) (q (q (q (q (w 0x84c16843558682 0x13a41df44958646 0x11bc00444b1813e 0xa8c15083f488df) (w 0x9d613a83608543 0x6f615781bd085d 0xeba217c2770485 0x123408083c9054e)) (q (w 0x9540f14101872a 0x8c610d823084ab 0xf2610b80cb05a5 0x542255c0a10955) (w 0x48e02e80550246 0x11ca274c0ad00b5 0xcd419b44738686 0xcde0c684e2866b))) (q (q (w 0x12a224ac30d0929 0xe1c1e444a9879a 0xb761c682dc8793 0x82a09ec1910279) (w 0x62c0f2420b82ae 0x11060c6844083cb 0xe0a0e8c1b103a1 0x6221c1c4a9090e)) (q (w 0x20c21d44e386f6 0xbd617a80ea8107 0x96a049c093045d 0x65c0fb41f583ea) (w 0x106200ac015091a 0x1436207825b85ee 0x9ec228833f06b5 0xc841ca83cb0902)))) (q (q (q (w 0xbbe17784188643 0xa9c15584a90485 0xbbe177841686b7 0x120620c82f30835) (w 0x3f207ac0f503c1 0x69c20541218242 0x5560aa816083c3 0x92612482610485)) (q (w 0xad2287c44d0829 0x50407e451184d6 0x3d608e80f48283 0xfaa08ec1a707f5) (w 0x6341e741a7815a 0xde414740db81b6 0xb5a1f5c47f079f 0xdcc14743fb85ee))) (q (q (w 0x145618a84c28a27 0xbee18b82fb06a1 0x2228bc3cd097d 0x11ac25f45198196) (w 0xa9c15a827b0482 0x12fe0178188854f 0x71e19481c706e9 0x2228dc26306b9)) (q (w 0x87c26081c30022 0xdf4174451d84d6 0xdf4147451f851e 0x148e03c80088a43) (w 0xbc1a7452580fe 0xdfc147402f84ba 0xdac28a82d084bb 0x6a40b181610166)))))) (q (q (q (q (q (w 0x149e16a828e8a2b 0x14a60d483c703f5 0x226cc2ad09b1 0x60a9806900da) (w 0x27c132826709dd 0x1d6034807489df 0x3ba273c07d09cd 0xa9a077c18d01b2)) (q (w 0x46c08b452b879a 0xd9420141178582 0x4dc05282008237 0x5ee068817a86cb) (w 0x11da17ac13905e9 0x98c14a436b86d6 0x17c03180908807 0x22e14c808a88ef))) (q (q (w 0x6ce0d9831d0751 0x29e0d680a70401 0x121214cc0a50759 0xcac13a431d87a2) (w 0x8fc156804684eb 0x4be0978050808f 0x3f211fc3c70751 0x27415e43ad825a)) (q (w 0xd7c08883ac813b 0x4ba1d6c19706c2 0x97c293412f84ce 0x77c21c426784c2) (w 0x95612a848c8873 0x12f2242c21d05ad 0x4b4227448d8732 0xebe1ca83bb075e)))) (q (q (q (w 0x41e0cb81070241 0xa3c14a82850101 0x38611480e08243 0x55c142845b0701) (w 0x3e407d83870586 0xe04110850481f7 0x93c088816d00c2 0x3f406482d3059e)) (q (w 0xe1c0ab82c301be 0xed41c0419781f6 0x55c02f80610312 0xb0c0cb82e3070e) (w 0xb3c088816c832f 0x3f2088c3870192 0x3ec0cb811108e6 0x2207dc1570586))) (q (q (w 0x444169801701c2 0xe1c0ab82c30192 0xcec197411181f6 0x5b416782430376) (w 0x2400b80190432 0xb4a00bc3870586 0x3f41ce80170a32 0xb9417080df0222)) (q (w 0x38407d838702ae 0x73a00bc2250586 0x9e427440198506 0x3861cd846881bf) (w 0x3ee1d9842d084d 0x11b200bc303002d 0xa0c26a41118732 0x160028046832f))))) (q (q (q (q (w 0x382023c1070759 0xc3419040e186ee 0x5e61c68178820f 0x74a0ddc38907f5) (w 0xf0c20d4015802a 0xf441cc84d0839f 0x866136824283a7 0xb8a114c13f0639)) (q (w 0x93e1bb845b023e 0xb3e16183030869 0x116a169c2670579 0x93425d42e38686) (w 0x3441d8422d845a 0x12da172c38905ee 0xaa414e432189b2 0xec05e4087810e))) (q (q (w 0xa7606280f2817b 0x12d2197c4490021 0xdcc276433b86de 0x61e0ab81868703) (w 0x8d21d6c1df0531 0x2cc16442238446 0x29a164c31702d6 0x612053c3c70276)) (q (w 0x52c0a0418588f2 0xec61b783b68283 0xa7211bc03b046d 0x7741f1429d8076) (w 0xece10e829683bb 0xed60ef80a507fd 0xa521e1c2410919 0xc1c11443e38642)))) (q (q (q (w 0xce4279422984f6 0xffe1eb844a87f7 0xcc2213c07b0011 0x132c14e8237017a) (w 0x13840c7814d0626 0x4205ec27b07ba 0x144211bc307044a 0xdec0c2429d8562)) (q (w 0xf740f3847f077a 0x2f613d8237017a 0xae423a84f7057d 0xa720c2c3dd015e) (w 0x58a11bc23d0482 0x104420581b100d6 0x94c0ea80b3083a 0x90c0a4820504ea))) (q (q (w 0xef40da84cd056a 0x61411b81e70222 0xf7427080bd0316 0x52413a40bd84f6) (w 0x2f605e841a8223 0x220b1c30d0995 0x2f426081858386 0x35606a841e817b)) (q (w 0x11520c5c1f108f5 0x22c04841b1862e 0x81609c82fa83ab 0x8cc17382490469) (w 0x5d400e80008467 0x8ca000c15302ee 0x100a00ec0230056 0x145c18f8267013a)))))))) (q (q (q (q (q (q (q (w 0x8f41308470813b 0x5de1e184bd076e 0x11940b0828b0751 0x88a0b0c31706d6) (w 0xbd2111c2430892 0x7640ee423381a2 0x7060e0841083b3 0xdcc1b782db0979)) (q (w 0x906176849c83bb 0xedc1ae838f08b9 0x94e20384108493 0x9c22480930569) (w 0xee2049c197044e 0x1042113c33f09b6 0x56c20842678592 0x71e1ec81c682b7))) (q (q (w 0x186030805f0521 0x10420e4c1c90821 0x59c20840bb8176 0x5ae0b5841082cf) (w 0x1042063c0c70821 0x5a4208416f82de 0x6fe0df841082d3 0x10420b6c16d0821)) (q (w 0x1c420840c18182 0x9d61c2841080e3 0x104214ec3870821 0x63420841918322) (w 0x55e0ab8410831b 0x10420acc1590821 0x32420840c38186 0x32e06584108193)))) (q (q (q (w 0x10420c9c15d0325 0x117c20841cb8396 0x6e60dc84108573 0x104215fc47d0821) (w 0x1144208410b8216 0xb9e24184108593 0x1042032c0650821 0x12b420842ed8936)) (q (w 0xbee244841085eb 0x10420b2c1650821 0x10c4208410d821a 0x1be0378410860f) (w 0x1042198c4610821 0x13fc208436b8942 0x82e1058410870b 0x1aa0f2c1e50821))) (q (q (w 0xfa4208406b82ba 0xcde19b8410870f 0x1042042c0850821 0x4f420841c5838a) (w 0xee62208410827b 0x521e4c3c90821 0x41c208401582ba 0x36e06d8410820f)) (q (w 0x1042077c0ef0821 0x61c2084017802e 0x61e19d841082bb 0x8fa19dc3810821) (w 0x5f41b8423f835a 0xb221b8c3df0a2e 0xb2c12a843b002a 0x9c111822f0436))))) (q (q (q (q (w 0x27415381210006 0x145c131826b047a 0x4b41e681dd037a 0x8fa00ac3df063e) (w 0xee406d4027862e 0x4b609a83f4813b 0x109a09ac479068d 0x4a402d406580ca)) (q (w 0x47e0dc80ad023e 0x1334224846b0785 0xd8c26241bd857a 0x147c0c083be8437) (w 0xa5411083410616 0x894147837d06f2 0xefc16f80108447 0xa5425c81810012))) (q (q (w 0x894147828506f2 0x6b41e383a68023 0x17e02f80808303 0x20426f84b70525) (w 0xdb403b423d89aa 0x134c16a417582ea 0xf4414a8291043a 0x9561cc83b6847f)) (q (w 0x56e1bf815b0479 0x5d6068838d02e9 0x5d40eb815f05b9 0x5d60ea809882bf) (w 0x84c191830d0599 0x2e60ec80b883ab 0xbb2016c02d097d 0xf440cc41d98a4a)))) (q (q (q (w 0x84e22482b48333 0x60204bc01f012d 0xa841c84181854a 0x1c404c423d87ea) (w 0x11240084263807e 0x32c0b6401188d6 0x9ae033816c8197 0xc7c1ef827306e9)) (q (w 0x118a139c2af079a 0xfe41d782c5073a 0xbec13a820b0672 0xa4e254831f05ea) (w 0x84e1e6852b0425 0x13f2150c2ab0885 0x84c18f80150556 0x12a41ff82428557))) (q (q (w 0xf6c15382ab04f6 0xaae1ed84a2854f 0x1262005c1530015 0x105420d841d0352) (w 0x55c1dc81828597 0xbb61e284ea85bf 0x1ba0b0c1a902c1 0xc361dc833700fe)) (q (w 0x91c11d83fd04d1 0x4e414c8501042a 0xf940b0830d081e 0xc5c176840b078a) (w 0x10540f9840d082e 0xb3a10ac1d703ce 0x85610a83050022 0xb6416b8133012d)))))) (q (q (q (q (q (w 0x84419a820506a2 0xc5c120839307ca 0xe240b884170582 0x69a04bc415078a) (w 0x10241fa825709f2 0xcd41a8813b0266 0x6840e2840e8477 0x9141d485070a02)) (q (w 0xe4c1f2823b0546 0x2fc18882d0838b 0xc541078353081e 0x1ba107c0ff066a) (w 0x6e40b6817d087a 0x55c14e80c90662 0x25c20a817d8a52 0x111407f82150832))) (q (q (w 0x9160eb81e703e2 0x68c24f828b02a9 0x83c11c823c82ab 0x4540e481550342) (w 0x103c20480bf0086 0x4e409d8133069a 0xc5418d82450262 0x25c20a83c5038a)) (q (w 0x111407f82150832 0x7c16b40bf83ce 0xfc41b3821b00ea 0x6a424f83a708ce) (w 0x7c14f81a6803f 0x4ec099834b0812 0x7e1e283890a52 0xe8419a82810519)))) (q (q (q (w 0x103c1f683530346 0x6e40b6818d00ce 0x55c14e80c90662 0xc6c1e280ff003e) (w 0x7c1a6817c803f 0x85420c8097082a 0x79c0f8844501fe 0xa3200fc0bf03ae)) (q (w 0x55c14e80c904d6 0xea428383690342 0xf9411d82a30746 0xf1405f801f0726) (w 0x85420c8097082a 0x7e0f3844501fe 0x75c00f84eb0815 0x10340f38415078a))) (q (q (w 0xb0c21b401f83e6 0xbfc17982f90902 0x7e0b88349003e 0x142c03ac29f0491) (w 0x1740108051025e 0x9fc1e8804300b2 0x28405281310812 0x102c1e281fd03f6)) (q (w 0x262028c40d05da 0x841c3812f00ea 0x2b41e8805900ba 0x86205804304fe) (w 0x6341dc81af070d 0x8202cc1570816 0x103c14c84090282 0xbb402880590342))))) (q (q (q (q (w 0x79c20a83c503ae 0x7cc20681ed03e2 0x8600f841b088a 0x106c01081a900a1) (w 0x7cc0f88445003e 0x7e0f3841503ae 0x103a010c225051d 0x30c207405181e6)) (q (w 0x1760ac819e80b3 0x1d61b7837b02d1 0x79204bc0d102f1 0x148204cc3d5027a) (w 0x6e205fc4a7044a 0x6340ab818301ae 0xdac1f381888187 0x2840ab81f300fa))) (q (q (w 0x37c278811e8193 0x3b4059803102ca 0xf4420d813901d6 0x7ac1de836f0732) (w 0x1434067840f03f2 0x39407b812b0252 0x7c0ab81890992 0xefa018c40b070e)) (q (w 0xd1c12180950536 0x52c138827909f2 0x94021848b00aa 0x116412140958052) (w 0x16a075c19904fe 0x3ac0a880df09e2 0x116c07e805d0112 0xa406e81b9012a)))) (q (q (q (w 0xc400f8189004a 0x9620581f902ae 0x734052840900fe 0x284064840d0146) (w 0x10c23b81748053 0x7aa018c0f90392 0x9c413c82430732 0x10e0298055024a)) (q (w 0x154021827f02a1 0xfc291404380a6 0xe429140438086 0x90a021c0310086) (w 0x7ac1cc845b009a 0x132029c005009b 0x14c0048063008a 0xe1c0188043025e))) (q (q (w 0x7e405080250052 0x1024051840b039a 0x96064840d014a 0x3f4004806300b9) (w 0x35c01880c100ea 0xee416f816f0186 0xa60c6840b070e 0x11140a280bb01dd)) (q (w 0xa406c80330306 0x2942048025031a 0x55c064840d0146 0x3d410240258142) (w 0x6c405a81fb0726 0x102c18b81ad0272 0x105c17c841d0836 0x3ec04d801702e2))))))) (q (q (q (q (q (q (w 0x103c0fc84a507f6 0xa601281f301b6 0x102c019c0a30819 0xafc15981228087) (w 0x131c0dc83d1021a 0x27400b81570316 0xe6c1df4045807e 0x24427c808b0682)) (q (w 0x90a026c03f04c6 0xefc1cc80e10456 0x5fc02681b90686 0x1400f8031008a) (w 0x240e683870812 0x9405081f9014a 0x10c019807f00f2 0x1603e840d00fa))) (q (q (w 0x622014c0290085 0x7340ab801f0022 0x940028337011a 0x43c15c40058052) (w 0xf7c22282e70876 0xa82008c275079a 0xe54041402587ae 0xc6189840e8053)) (q (w 0x812019c3d10a15 0xf440da4045878e 0x14e1e68292809b 0x103a02dc143081d) (w 0x2ec207405d828e 0x1d60a6840e80c7 0x103a03cc30f081d 0xc2420740838622)))) (q (q (q (w 0x22e185840e8113 0x103a048c18f081d 0x53c20740958322 0xf601e840e813b) (w 0x103a01bc037081d 0x35c20740a3831a 0x2d6062840e814b 0x103a01dc03b081d)) (q (w 0x3c420740bb81b2 0x30e07480e28183 0x332062c0e901c9 0x3a40ca40c981d2) (w 0x35e0748192819b 0x22206cc1270185 0xddc17082e90186 0x212044c4d10672))) (q (q (w 0x1c4063818703ea 0x2d410b801a80e3 0x12602480c48037 0x2161de82e30775) (w 0xefa05ac4e10825 0x1dc199836d0232 0x1de068838d05ba 0x762028c09d00a1)) (q (w 0xdc028409d83ce 0x14612f851a806f 0xeac164824b044d 0x9d41ca83270052) (w 0x8c19282308053 0x10fc1218319095e 0xd641ab80070006 0x1e06884328007))))) (q (q (q (q (w 0xf04061c487099d 0xa9a063c44d0952 0x36e1ef850f03ce 0x121c20a81c70555) (w 0x31c06d80dd8952 0xc9402e8360818f 0x31c284405d80f2 0xcf42934079882a)) (q (w 0xab41548243096e 0x42412740db899e 0x107206fc339063a 0xeca063c1cf018e) (w 0x38604b815f00e6 0xeea071c0af092d 0x382072c1990a0a 0xef419983bb06f2))) (q (q (w 0xa5a070c1d70782 0x874199807305aa 0x3440af800702e6 0xba40158296800f) (w 0xddc19c82d50112 0xcac1ae402b89a2 0x8ac121808984ee 0x12c02440e98056)) (q (w 0x12e1e081bc8093 0xef4112837b0269 0x79c1f5809108fe 0x39c10180c08123) (w 0x444087800301ca 0x9b42658229095e 0x9ec03a835f067e 0xd2405e80038062)))) (q (q (q (w 0x1e402583c1018e 0xf0407080068097 0x42a03ac2f70716 0xdcc1bf83bb0406) (w 0x6f404984d509ae 0x104c03a84188127 0x31c1a480bd017e 0xae2025c0790096)) (q (w 0x7cc258407580c6 0x3061c4841880f3 0x28c05d807f02b9 0x28c0e5807480ff) (w 0x28c183407584ea 0x77c069800a8177 0x2e1c4804b08ae 0xc7c15782610575))) (q (q (w 0xb4a063c3cd0a2e 0xf3428b83df0956 0x9cc08e840a81a7 0x129419481d7081a) (w 0x386026841d07be 0x12a4194848706e9 0x66c20040e787a2 0x39c19f824301fa)) (q (w 0xf7c18f84a9004a 0x39e0d0841d004b 0x14e211838300a5 0x14e02982f50839) (w 0x137419f819d03ed 0xf4414182a904aa 0xe64141808681d7 0x16e02d8208810f)))))) (q (q (q (q (q (w 0x83205ac0b50839 0xf5405781c100b6 0xccc1df405b812a 0x85c033851481db) (w 0x24041803b0036 0x58426081c3082e 0x12c20d8413083a 0xabc0f080d280cf)) (q (w 0x2e400040d38426 0x1b4144800b0206 0x54c1f7845300d2 0x107403381a902c2) (w 0x120420d838901a6 0x862000c04b0832 0x1ac09882ad0552 0xa7c02584670402))) (q (q (w 0xd6c050841d0352 0xc41e884cf057a 0x620a800104f6 0x60c12980a50591) (w 0x1d41f984450a4a 0x2e13a81570146 0xb14121820b0031 0x12a41e581070052)) (q (w 0xb1a00cc2fb04ea 0x2c00a40298422 0x8d415483208017 0x9f401e81a7015a) (w 0x1bc01d801a80cf 0xed4206807b00ca 0x20c1a480670812 0x14741a383f68037)))) (q (q (q (w 0x60c05280830792 0x4b201dc1570146 0xcb41f2802904b2 0x105c18b82c1022e) (w 0x60c0ed80cf0076 0x7c0e18009081a 0x55c05d80a3000a 0x12c209841900fe)) (q (w 0x8d201dc41d0692 0x9f401e8335090a 0xea420483670636 0x6040d281b309ea) (w 0x102c15281ad014e 0x12c20e80830036 0x6b411d840a8037 0xa414383a90356))) (q (q (w 0xb0412083e50726 0x106400d8417062e 0x2c20e804b0076 0x6e06080010692) (w 0x1052014c1b902d9 0x64005401b8036 0xdc05840198002 0xe5c116846f09f2)) (q (w 0x18c02e827b0062 0x2ec02680a30386 0x133c20981bd02ae 0xee20d827b07a2) (w 0xbb40b6808f0815 0x56c0eb8047081a 0x17424a8491068a 0x9ec0188059053a))))) (q (q (q (q (w 0xf61e881bd099e 0x1cc20584930965 0xe5c160823f09f2 0x106414f803d082e) (w 0x106c01883d1099e 0xe2c0b8841d0096 0x105400080190076 0xee1e880da8063)) (q (w 0x2c403180370011 0x2ec02680a30386 0x6c018403780fe 0x137c02f816c8037) (w 0x56c1588047032e 0x17424a83450922 0xec13d8059053a 0xdc17783d1099e))) (q (q (w 0x12041e8803b037a 0x6400d82eb0002 0x6604182cc8003 0x2bc20e81d10815) (w 0x12c1ea8015037a 0x87c048401b8002 0x6c00083d507d6 0x106413384168037)) (q (w 0x20400c8061083a 0xad41488251049a 0xdec26b80910486 0x8dc224837706f2) (w 0x7bc1e1817703ba 0x106c1ea805b0016 0x2e000801b012a 0xd2405e80030379)))) (q (q (q (w 0x6000800b07a6 0xcbc142801d0011 0x11ac1128021052a 0x6000808b0007) (w 0xddc06f8221085d 0x2e0e983d109a2 0x661e682750201 0x6e01c80350309)) (q (w 0x27c2718049009d 0x7603e807909de 0xa541bc821d00ed 0x7cc00e40318522) (w 0x62409580c4806b 0x10a016c02d077e 0xd440ff831504e6 0xc7c1ef833303ae))) (q (q (w 0xde09c841d0096 0xf60bd80730061 0x13e4117826500a9 0x69c13e801b007e) (w 0x85c20683650812 0x2842058417003a 0x74405b801f0352 0x34c004841d0596)) (q (w 0x104c20a81c30982 0x102a00dc0010096 0x2d40de81d1015e 0x12c20c801b07aa) (w 0xe2c01e84188037 0x106c00082ff0036 0x7618180028037 0x4e41f6844706a1))))))))) (q (q (q (q (q (q (w 0x105423f82a6807b 0x121c19981d7007a 0xe541aa831f07be 0xbfc00d804b079a) (w 0x105a01ec41d0002 0x400d8405003a 0xf5415a401d807a 0x11ac111844909f2)) (q (w 0x740e8840b082a 0x106c00d804b007a 0x25c0eb80ec8037 0xf3a00ec0d102e6) (w 0xb9400e803d843a 0x32a00ec03100e6 0x264209403f853a 0xe64190828e808f))) (q (q (w 0x137c1f1404986f2 0x11401f8416809f 0x1bc1df81a10666 0x130400f85250402) (w 0x4e42098157000a 0x13c20a803f8096 0x6f41ea8049083a 0x116000801b018e)) (q (w 0x90a024c1e30109 0x11426c846b0446 0xbfc01b84fa808b 0xde04d801b0002) (w 0x102c002813909c9 0x12c2098055882a 0x11c000801b006e 0x107201bc0450036)))) (q (q (q (w 0x11e025841300aa 0x340b681a10401 0x8bc0118009001e 0xadc09c8043049a) (w 0xa142248243082a 0xf5412e82950a26 0x894010846b0446 0x26c0228037037a)) (q (w 0xde000801b0096 0x104c00080350819 0x1f42064035806e 0x34007816b019a) (w 0x93411780230012 0xa142248243056e 0xf5412e82950a26 0x894010846b0446))) (q (q (w 0x401b8035037a 0x10e420a40358036 0x1c412140378832 0x8cc04380650166) (w 0xdc20c840d082a 0x13c1ea8073019a 0x5c400d81bd09b2 0xf8201bc001006a)) (q (w 0x344018818100e6 0x10642058415083a 0xdc0de801507aa 0xbfc01a838b02e2) (w 0x3c19d40318002 0x8bc0118009001a 0x90c06682b7049a 0xf5414a82850892))))) (q (q (q (q (w 0x894010846b0446 0xd40b88031037a 0xb2006c01b0002 0x8e148829506f2) (w 0x5b416d84f90025 0xdbc1bc83990736 0x8040d08023007e 0x7c0ab81390096)) (q (w 0x24037808d039a 0x4e20981c30982 0x44c1a1800f0051 0x144c1bc8243077e) (w 0x894010846b0446 0x70c03780090026 0x104c0ab84c1003e 0x7342068409075a))) (q (q (w 0x12c04680a9015a 0x3405080010036 0x11c1b88010801f 0x105400780010036) (w 0xa9401340118826 0x6400b841d082e 0x102c00d84130022 0x52008c415001e)) (q (w 0x8040d6841d0032 0x3c205801102e2 0x6c02584150272 0x3e00680a10002) (w 0x131c1b781bf04a5 0xe140ab847f013a 0x57a008c3d50826 0x4e20c84bd007a)))) (q (q (q (w 0x12409083030125 0x5c400982250006 0x6c0db82370022 0x2bc1ea800105fe) (w 0x106c006800f0156 0x3617b801c8007 0xd2421180bd0851 0x38c205400f8006)) (q (w 0xb0420b4011882a 0x10640ea821d0376 0xde41cc8243051e 0xccc19c836f06ee) (w 0x41e883bd0776 0x75c009c0030332 0x340ea842a802b 0xce41bb836f0002))) (q (q (w 0xeec1cc8243077a 0x5e00183d10332 0xce419982f10001 0x6600183d1077a) (w 0x7c2094017802e 0xd3c01780d88037 0x940708422803b 0x30a00fc1fb0342)) (q (w 0x7a010c3d10952 0x14c00a80030096 0x7ea00fc1f90006 0x392011c04b0352) (w 0x21c075402587a2 0x3340828166804f 0xa7c1bd839b0492 0xcf401983b70762)))))) (q (q (q (q (q (w 0x94013824304de 0x140d0848f092e 0x12c0ff81fb0142 0x7e4000800307a2) (w 0x5400f8023073e 0x5407381fa800b 0x108200fc0030096 0xef40128339092e)) (q (w 0x144121402787a2 0x3dc044810f0056 0x94c0b381050192 0xec41bd839b019a) (w 0xce40e9801d09a2 0x6b4013841907a2 0xf44003801f0046 0x2840b881f90006))) (q (q (w 0xe2c0fd81a103fe 0x12c00a8001000a 0xc06e800e800b 0x52406b80d4801f) (w 0x10540f381e303d2 0x744000800307a2 0x1052007c00f0096 0x3c103801d800a)) (q (w 0x1600280030026 0x78c09f81e901d1 0x106419c81d3003a 0x5c41c58007002e) (w 0xc00083d1000a 0x412d8005802a 0xc00282eb0016 0xc010841c800b)))) (q (q (q (w 0xce40e980e88027 0x58a00ac0f707a2 0x13420b8017864a 0xc1e881310826) (w 0xe402b401d800a 0x6a408d401f8082 0xa7c00e80130096 0xc1e88001099e)) (q (w 0x1024273801e803b 0x314004801d02ae 0x9ec26080f7046e 0x104c02681c30076) (w 0xe7c00183d10262 0x1400081370026 0xef400d80128013 0x2400183d10672))) (q (q (w 0x2400684188013 0x94c064400d8002 0xe940d080cd02ce 0x9dc1ae83150986) (w 0x49c174822b0486 0xddc1bd838f08b6 0x541d883bd0602 0xce400581d309a2)) (q (w 0xf44098804b001a 0x40fc80130006 0x260048171000a 0x3c0e880110049) (w 0x4c1e8804b0a06 0x105a005c0030012 0x1c00b81d70032 0xe2c20a8419095e))))) (q (w 0xf4400281310016 0x1e00180090002 0x12ba005c0bf0005 0xbdc17e8425002e) (w 0xf44004800b000e 0xc00080050262 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2076024 : (runProg 5 (evenMask 217) (s2076024,get4 s2076024 0) p2076024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h28 h44 h63 h76 h106 h124 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u42 := (R (R (R Z3929 u12 12) u76 76) u106 106)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u60 := (R (R (R Z3937 u12 12) u76 76) u124 124)
  have u127 := (R (R (R Z3939 u12 12) u63 63) u76 76)
  have u43 := (R u60 (R u44 (R u42 Z2226 42) 44) 60)
  have u48 := (R u60 (R u44 (R u42 Z2235 42) 44) 60)
  have u36 := (R u60 (R u44 (R u42 Z2237 42) 44) 60)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u100 := (R (R (R Z3928 u12 12) u36 36) u76 76)
  have u107 := (R (R (R Z3930 u12 12) u43 43) u76 76)
  have u112 := (R (R (R Z3931 u12 12) u48 48) u76 76)
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u123 := (R u127 (R u121 (R u107 Z3037 107) 121) 127)
  have good : Claims4 f s2076024 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1632 u28 28) u160 160),Z3823,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z559 u76 76),(R u57 (R u42 Z2070 42) 57),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u21 Z1077 21),Z2674,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1384,(R (R u121 Z2945 121) u123 123),Z1384,Z1384⟩⟩,⟨⟨(R u65 Z115 65),(R u100 Z1797 100),Z3954,(R u65 Z115 65)⟩,⟨Z777,(R u42 Z2335 42),Z777,Z777⟩,⟨(R u85 Z1157 85),Z2790,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1500,Z3178,Z1500,Z1500⟩⟩,⟨⟨Z285,(R u101 Z1895 101),Z285,Z285⟩,⟨Z923,(R u57 Z2490 57),Z923,Z923⟩,⟨Z1218,(R u127 Z2849 127),Z1218,Z1218⟩,⟨Z1538,Z3264,Z1538,Z1538⟩⟩,⟨⟨(R u65 Z441 65),(R u101 Z1987 101),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z982,(R Z2641 u123 123),Z982,Z982⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2911,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R Z1579 u63 63),Z3322,(R Z1579 u63 63),(R Z1579 u63 63)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1655,(R (R Z3895 u12 12) u76 76),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z654,(R u44 (R u42 Z2130 42) 44),Z654,Z654⟩,⟨(R u85 Z1106 85),Z2680,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R Z1393 u123 123),(R u60 (R u57 Z3001 57) 60),(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨(R u65 Z126 65),(R u100 Z1801 100),Z4077,(R u65 Z126 65)⟩,⟨(R u112 Z807 112),(R u112 Z2359 112),(R u112 Z807 112),(R u112 Z807 112)⟩,⟨(R u85 Z1167 85),Z2794,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1513,(R (R Z3184 u58 58) u190 190),Z1513,Z1513⟩⟩,⟨⟨Z331,(R u101 Z1932 101),Z331,Z331⟩,⟨Z927,(R (R Z2563 u58 58) u178 178),Z927,Z927⟩,⟨Z1223,Z2859,Z1223,Z1223⟩,⟨Z1543,(R u60 Z3282 60),Z1543,Z1543⟩⟩,⟨⟨(R u42 Z469 42),(R (R Z2033 u36 36) u48 48),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z989,(R Z2646 u123 123),Z989,Z989⟩,⟨Z1337,(R u57 Z2924 57),Z1337,Z1337⟩,⟨(R u127 Z1588 127),Z3488,(R u127 Z1588 127),(R u127 Z1588 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u42 Z1729 42),(R (R Z3923 u12 12) u76 76),(R u65 Z65 65)⟩,⟨Z718,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z718,Z718⟩,⟨(R u85 Z1111 85),(R u100 Z2689 100),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1431,(R u57 Z3111 57),Z1431,Z1431⟩⟩,⟨⟨Z141,(R u100 Z1867 100),Z141,Z141⟩,⟨(R Z824 u76 76),(R Z2380 u106 106),(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1182,(R Z2804 u117 117),Z1182,Z1182⟩,⟨Z1519,Z3208,Z1519,Z1519⟩⟩,⟨⟨(R Z352 u69 69),(R u101 Z1939 101),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z945,Z2590,Z945,Z945⟩,⟨Z1230,(R Z2881 u184 184),Z1230,Z1230⟩,⟨Z1547,(R u127 (R u112 Z3298 112) 127),Z1547,Z1547⟩⟩,⟨⟨Z502,(R u112 Z2046 112),Z502,Z502⟩,⟨Z1037,Z2651,Z1037,Z1037⟩,⟨Z1341,(R u121 Z2932 121),Z1341,Z1341⟩,⟨(R u127 Z1597 127),Z3521,(R u127 Z1597 127),(R u127 Z1597 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1757,(R (R Z3933 u12 12) u76 76),(R u65 Z71 65)⟩,⟨Z723,(R u101 Z2311 101),Z723,Z723⟩,⟨(R u21 Z1133 21),Z2765,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u85 Z1481 85),(R u127 (R u121 Z3143 121) 127),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u37 Z1879 37),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z906 u17 17),(R u112 (R (R Z2484 u108 108) u111 111) 112),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1200,(R u127 Z2837 127),Z1200,Z1200⟩,⟨Z1532,(R u127 (R Z3259 u123 123) 127),Z1532,Z1532⟩⟩,⟨⟨Z403,(R u37 Z1959 37),Z403,Z403⟩,⟨Z970,(R Z2616 u179 179),Z970,Z970⟩,⟨(R u121 Z1268 121),Z2888,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1554,Z3305,Z1554,Z1554⟩⟩,⟨⟨(R u107 Z554 107),(R u112 Z2052 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u85 Z1062 85),(R u60 Z2658 60),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R (R Z1365 u28 28) u155 155),(R u121 Z2940 121),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z1606,Z3663,Z1606,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1638,Z3854,(R u65 Z19 65)⟩,⟨Z645,(R u121 (R u107 Z2102 107) 121),Z645,Z645⟩,⟨(R u21 Z1083 21),(R u100 Z2676 100),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R Z1389 u123 123),(R u121 Z2977 121),(R Z1389 u123 123),(R Z1389 u123 123)⟩⟩,⟨⟨(R u65 Z116 65),(R u100 Z1798 100),Z4063,(R u65 Z116 65)⟩,⟨Z780,(R u42 Z2346 42),Z780,Z780⟩,⟨(R u85 Z1158 85),Z2791,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1504,(R (R Z3179 u58 58) u190 190),Z1504,Z1504⟩⟩,⟨⟨Z287,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z287,Z287⟩,⟨Z924,(R u121 Z2516 121),Z924,Z924⟩,⟨Z1219,(R u127 Z2850 127),Z1219,Z1219⟩,⟨Z1539,(R u60 Z3275 60),Z1539,Z1539⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1996 101),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z983 u81 81),(R Z2642 u123 123),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2919 57),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R u127 Z1583 127),Z3323,(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1657,(R (R Z3918 u12 12) u76 76),(R u1 Z43 1)⟩,⟨(R Z670 u69 69),(R u42 Z2135 42),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1107 85),(R u100 Z2683 100),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1421,(R u60 (R u57 Z3003 57) 60),Z1421,Z1421⟩⟩,⟨⟨(R u65 Z128 65),(R u107 Z1808 107),Z4141,(R u65 Z128 65)⟩,⟨(R u112 Z813 112),(R u112 Z2369 112),(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R u85 Z1168 85),Z2795,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1515,Z3205,Z1515,Z1515⟩⟩,⟨⟨Z334,(R u101 Z1933 101),Z334,Z334⟩,⟨Z929,Z2579,Z929,Z929⟩,⟨Z1224,Z2863,Z1224,Z1224⟩,⟨Z1544,(R u127 Z3292 127),Z1544,Z1544⟩⟩,⟨⟨(R u42 Z478 42),(R u112 (R u100 Z2042 100) 112),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2647,(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨Z1338,(R u57 Z2925 57),Z1338,Z1338⟩,⟨(R u127 Z1589 127),Z3495,(R u127 Z1589 127),(R u127 Z1589 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u100 Z1750 100),(R (R Z3924 u12 12) u76 76),(R u65 Z67 65)⟩,⟨Z719,(R (R (R u107 Z2220 107) u108 108) u123 123),Z719,Z719⟩,⟨(R u85 Z1112 85),(R u100 Z2692 100),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R (R Z1444 u76 76) u124 124),(R u57 Z3112 57),(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩⟩,⟨⟨Z173,(R (R u100 Z1868 100) u108 108),Z173,Z173⟩,⟨Z883,(R u112 Z2475 112),Z883,Z883⟩,⟨Z1191,Z2806,Z1191,Z1191⟩,⟨Z1520,Z3210,Z1520,Z1520⟩⟩,⟨⟨Z400,(R u101 Z1940 101),Z400,Z400⟩,⟨Z956,Z2591,Z956,Z956⟩,⟨(R u57 Z1239 57),(R Z2884 u184 184),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1549,(R u127 Z3299 127),Z1549,Z1549⟩⟩,⟨⟨Z512,(R u112 (R u100 Z2048 100) 112),Z512,Z512⟩,⟨Z1041,(R u60 Z2652 60),Z1041,Z1041⟩,⟨(R (R Z1362 u28 28) u155 155),(R u121 Z2933 121),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u127 Z1598 127),Z3522,(R u127 Z1598 127),(R u127 Z1598 127)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z1763 u97 97) u106 106),(R (R Z3936 u12 12) u76 76),Z87⟩,⟨Z724,(R u101 Z2322 101),Z724,Z724⟩,⟨(R u21 Z1140 21),Z2767,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u85 Z1487 85),(R u127 (R u121 Z3144 121) 127),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u100 Z183 100),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z920,(R u112 (R Z2485 u111 111) 112),Z920,Z920⟩,⟨Z1202,Z2838,Z1202,Z1202⟩,⟨Z1533,(R u127 (R (R Z3260 u111 111) u123 123) 127),Z1533,Z1533⟩⟩,⟨⟨Z404,(R u37 Z1961 37),Z404,Z404⟩,⟨Z971,(R Z2618 u179 179),Z971,Z971⟩,⟨(R u121 Z1271 121),Z2906,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1556,(R u112 Z3306 112),Z1556,Z1556⟩⟩,⟨⟨(R u107 Z556 107),(R u112 (R u100 Z2054 100) 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u85 Z1066 85),Z2660,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R (R Z1366 u28 28) u155 155),(R u121 Z2941 121),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R Z1628 u28 28) u160 160),Z3668,(R (R Z1628 u28 28) u160 160),(R (R Z1628 u28 28) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1644,Z3866,(R u65 Z21 65)⟩,⟨Z647,(R u121 (R u107 Z2106 107) 121),Z647,Z647⟩,⟨(R u85 Z1103 85),Z2677,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R Z1390 u123 123),(R u121 Z2979 121),(R Z1390 u123 123),(R Z1390 u123 123)⟩⟩,⟨⟨(R u65 Z117 65),(R u107 (R u100 Z1799 100) 107),Z4072,(R u65 Z117 65)⟩,⟨Z785,(R u42 Z2348 42),Z785,Z785⟩,⟨(R u85 Z1159 85),Z2792,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1510,(R (R Z3180 u58 58) u190 190),Z1510,Z1510⟩⟩,⟨⟨Z288,(R u37 Z1906 37),Z288,Z288⟩,⟨Z925,(R (R (R Z2537 u81 81) u97 97) u117 117),Z925,Z925⟩,⟨Z1220,(R u127 Z2852 127),Z1220,Z1220⟩,⟨Z1540,(R u60 Z3277 60),Z1540,Z1540⟩⟩,⟨⟨Z455,(R u101 Z1997 101),Z455,Z455⟩,⟨(R Z985 u81 81),(R Z2644 u123 123),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1335,(R u57 Z2922 57),Z1335,Z1335⟩,⟨Z1584,Z3325,Z1584,Z1584⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1658,(R (R Z3919 u12 12) u76 76),(R u65 Z63 65)⟩,⟨Z671,(R (R (R u42 Z2142 42) u58 58) u170 170),Z671,Z671⟩,⟨(R u85 Z1108 85),(R u100 Z2685 100),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1422,(R u57 Z3014 57),Z1422,Z1422⟩⟩,⟨⟨(R u65 Z129 65),(R (R u100 Z1865 100) u108 108),Z4163,(R u65 Z129 65)⟩,⟨(R u112 Z818 112),(R u112 Z2370 112),(R u112 Z818 112),(R u112 Z818 112)⟩,⟨(R u85 Z1170 85),Z2797,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1516,Z3206,Z1516,Z1516⟩⟩,⟨⟨Z336,(R u101 Z1936 101),Z336,Z336⟩,⟨(R Z932 u81 81),Z2588,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1226,Z2875,Z1226,Z1226⟩,⟨Z1545,(R u127 (R u112 Z3293 112) 127),Z1545,Z1545⟩⟩,⟨⟨(R u42 Z479 42),(R u100 Z2043 100),(R u42 Z479 42),(R u42 Z479 42)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2648,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨Z1339,(R u57 Z2927 57),Z1339,Z1339⟩,⟨(R u127 Z1592 127),Z3501,(R u127 Z1592 127),(R u127 Z1592 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u100 Z1751 100),(R (R Z3925 u12 12) u76 76),(R u65 Z69 65)⟩,⟨Z721,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z721,Z721⟩,⟨Z1128,Z2753,Z1128,Z1128⟩,⟨(R (R Z1445 u76 76) u124 124),(R u127 (R u121 Z3132 121) 127),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩⟩,⟨⟨(R u100 Z174 100),(R (R u100 Z1869 100) u108 108),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z896,(R u112 (R (R Z2482 u108 108) u111 111) 112),Z896,Z896⟩,⟨Z1197,Z2812,Z1197,Z1197⟩,⟨Z1527,(R u127 Z3252 127),Z1527,Z1527⟩⟩,⟨⟨Z401,(R u101 Z1941 101),Z401,Z401⟩,⟨(R Z957 u17 17),Z2593,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u57 Z1242 57),(R Z2885 u184 184),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1552,(R u127 (R u112 Z3300 112) 127),Z1552,Z1552⟩⟩,⟨⟨(R (R Z534 u12 12) u43 43),(R u100 Z2049 100),(R (R Z534 u12 12) u43 43),(R (R Z534 u12 12) u43 43)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2654,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1363 u28 28) u155 155),(R u121 Z2934 121),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u127 Z1599 127),Z3524,(R u127 Z1599 127),(R u127 Z1599 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1765,(R (R Z3938 u12 12) u76 76),(R u1 Z102 1)⟩,⟨Z756,(R Z2325 u111 111),Z756,Z756⟩,⟨(R u21 Z1144 21),Z2768,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u85 Z1493 85),(R u121 Z3150 121),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u101 Z1889 101),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z921,(R u112 (R (R Z2486 u108 108) u111 111) 112),Z921,Z921⟩,⟨Z1213,(R u127 Z2840 127),Z1213,Z1213⟩,⟨Z1536,(R u127 (R (R Z3262 u111 111) u123 123) 127),Z1536,Z1536⟩⟩,⟨⟨Z405,(R u37 Z1970 37),Z405,Z405⟩,⟨Z979,(R Z2619 u179 179),Z979,Z979⟩,⟨Z1288,Z2909,Z1288,Z1288⟩,⟨Z1558,(R u112 Z3310 112),Z1558,Z1558⟩⟩,⟨⟨(R u107 Z557 107),(R u112 (R u100 Z2055 100) 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u60 Z2662 60),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1373,(R u121 Z2942 121),Z1373,Z1373⟩,⟨(R (R Z1629 u28 28) u160 160),Z3690,(R (R Z1629 u28 28) u160 160),(R (R Z1629 u28 28) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1654,Z3868,(R u65 Z25 65)⟩,⟨Z648,(R u44 (R u42 Z2128 42) 44),Z648,Z648⟩,⟨(R u85 Z1104 85),(R u100 Z2679 100),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R Z1391 u123 123),(R u121 Z2981 121),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨(R u65 Z118 65),(R u107 (R u100 Z1800 100) 107),Z4075,(R u65 Z118 65)⟩,⟨Z791,(R u112 Z2358 112),Z791,Z791⟩,⟨(R u85 Z1166 85),Z2793,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1512,(R (R Z3181 u58 58) u190 190),Z1512,Z1512⟩⟩,⟨⟨Z291,(R u37 Z1907 37),Z291,Z291⟩,⟨Z926,(R (R Z2562 u58 58) u178 178),Z926,Z926⟩,⟨Z1221,(R Z2855 u117 117),Z1221,Z1221⟩,⟨Z1541,Z3279,Z1541,Z1541⟩⟩,⟨⟨Z459,(R u101 Z2000 101),Z459,Z459⟩,⟨(R Z988 u81 81),(R Z2645 u123 123),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1336,(R u57 Z2923 57),Z1336,Z1336⟩,⟨(R u127 Z1586 127),Z3427,(R u127 Z1586 127),(R u127 Z1586 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1712,(R (R Z3922 u12 12) u76 76),(R u65 Z64 65)⟩,⟨Z710,(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z710,Z710⟩,⟨(R u85 Z1109 85),Z2686,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1425,Z3105,Z1425,Z1425⟩⟩,⟨⟨(R u65 Z130 65),(R (R u100 Z1866 100) u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u112 Z819 112),(R u112 Z2371 112),(R u112 Z819 112),(R u112 Z819 112)⟩,⟨(R u85 Z1171 85),(R Z2803 u117 117),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1518,Z3207,Z1518,Z1518⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1937 101),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z936,Z2589,Z936,Z936⟩,⟨Z1227,(R Z2880 u184 184),Z1227,Z1227⟩,⟨Z1546,(R u127 Z3294 127),Z1546,Z1546⟩⟩,⟨⟨Z491,(R u112 Z2045 112),Z491,Z491⟩,⟨Z1036,(R u60 Z2649 60),Z1036,Z1036⟩,⟨Z1340,(R u121 Z2931 121),Z1340,Z1340⟩,⟨(R u127 Z1595 127),Z3517,(R u127 Z1595 127),(R u127 Z1595 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u100 Z1754 100),(R (R Z3932 u12 12) u76 76),(R u65 Z70 65)⟩,⟨Z722,(R (R (R u107 Z2222 107) u111 111) u123 123),Z722,Z722⟩,⟨(R u21 Z1130 21),Z2764,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u85 Z1475 85),(R u121 Z3137 121),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z179,(R (R u100 Z1870 100) u108 108),Z179,Z179⟩,⟨Z898,(R u112 (R (R Z2483 u108 108) u111 111) 112),Z898,Z898⟩,⟨Z1199,Z2813,Z1199,Z1199⟩,⟨Z1529,(R u127 (R (R Z3258 u111 111) u123 123) 127),Z1529,Z1529⟩⟩,⟨⟨Z402,Z1958,Z402,Z402⟩,⟨Z967,(R Z2615 u179 179),Z967,Z967⟩,⟨(R u121 Z1265 121),Z2886,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1553,(R u112 Z3304 112),Z1553,Z1553⟩⟩,⟨⟨(R u107 Z551 107),(R u112 Z2051 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u85 Z1060 85),(R u60 Z2656 60),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R Z1364 u28 28) u155 155),(R u121 Z2939 121),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z1600,Z3610,Z1600,Z1600⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u107 (R u100 Z1796 100) 107),Z3945,(R u1 Z104 1)⟩,⟨(R Z775 u111 111),Z2329,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u85 Z1156 85),Z2770,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1496,Z3158,Z1496,Z1496⟩⟩,⟨⟨Z284,(R u101 Z1891 101),Z284,Z284⟩,⟨Z922,(R u112 (R Z2487 u108 108) 112),Z922,Z922⟩,⟨Z1217,(R u127 Z2841 127),Z1217,Z1217⟩,⟨Z1537,(R u127 (R (R Z3263 u111 111) u123 123) 127),Z1537,Z1537⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1985 101),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z980,Z2627,Z980,Z980⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2910,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨Z1559,Z3321,Z1559,Z1559⟩⟩,⟨⟨(R u107 Z558 107),(R u112 Z2057 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1076,(R u60 Z2665 60),Z1076,Z1076⟩,⟨Z1375,(R u121 Z2944 121),Z1375,Z1375⟩,⟨(R (R Z1631 u28 28) u160 160),Z3756,(R (R Z1631 u28 28) u160 160),(R (R Z1631 u28 28) u160 160)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076024 ok2076024)
