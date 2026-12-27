import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2351709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 57349) (lf 57349)) (lf 88521357598865) (lf 106115691307167) (lf 9371954918371161194654)) (node (node (lf 110510650499205) (lf 3285391) (lf 110510650499205) (lf 110510650499205)) (lf 101716705222823) (lf 40136939708425) (lf 128108608430249)) (node (node (lf 47830433718279) (lf 109961766567966) (lf 47830433718279) (lf 47830433718279)) (lf 62126769446929) (lf 62127843434569) (lf 1007667)) (node (lf 87421711769747) (lf 106115288719529) (lf 14564384921) (lf 3293443))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (lf 7084274890716363292816) (lf 35738356162593) (lf 12986944727638820388896)) (node (node (lf 112710479093893) (lf 3391869) (lf 112710479093893) (lf 112710479093893)) (lf 12483674284) (lf 8560226109437932765320) (lf 1957999)) (node (node (lf 100615985504407) (lf 1490998) (lf 100615985504407) (lf 100615985504407)) (lf 132503030800529) (lf 132505178595473) (lf 15638143161)) (node (lf 8117414157133615939732) (lf 8254873627) (lf 6241869853) (lf 3211543))) (node (node (node (lf 4765048839) (lf 3178833) (lf 4765048839) (lf 4765048839)) (lf 30239321546759) (lf 9445602264933327044768) (lf 1603340847951675428)) (node (node (lf 82209907429036952849072136) (lf 100065222246416) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906349229) (lf 7315628109) (lf 140203773452495)) (node (node (lf 7896026205551422750854) (lf 131954818023496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1387141674337452052) (lf 6107586579) (lf 14093884496544902529118)) (node (lf 105014031999119) (lf 4094009373) (lf 53332690001999) (lf 3490079))) (node (node (node (lf 13745036271621) (lf 3514795) (lf 13745036271621) (lf 13745036271621)) (lf 1035923583082487942) (lf 56630687883271) (lf 130857387475110)) (node (node (lf 1946329107) (lf 123155503644696) (lf 1946329107) (lf 1946329107)) (lf 16040583343) (lf 6375989319) (lf 13577312604388730732592)) (node (lf 119307817394327) (lf 855785096552431766) (lf 122060287959238) (lf 17249067233)) (node (lf 53328528793617) (lf 34638576148511) (lf 123710025195679) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (lf 123705863954577) (lf 140200551866551) (lf 53332690051161)) (node (node (lf 92919001391241) (lf 3441009) (lf 92919001391241) (lf 92919001391241)) (lf 128104447402121) (lf 99135754527527676485877828) (lf 15638012073)) (node (node (lf 47832446984211) (lf 126454441230366) (lf 47832446984211) (lf 47832446984211)) (lf 132503030849705) (lf 62127843418185) (lf 13651140118577370775602)) (node (lf 981886983952621714) (lf 12416639145) (lf 14564270233) (lf 3416479))) (node (node (node (lf 13221601413) (lf 3375433) (lf 13221601413) (lf 13221601413)) (lf 3020234789) (lf 11806208975238779502624) (lf 9445746397716005191888)) (node (node (lf 25840603766799) (lf 3506557) (lf 25840603766799) (lf 25840603766799)) (lf 3288702989) (lf 181425459019852) (lf 69826572574799)) (node (node (lf 118209782161559) (lf 131953610063926) (lf 118209782161559) (lf 118209782161559)) (lf 483379) (lf 132506252353741) (lf 1007675)) (node (lf 1302559) (lf 12819325083) (lf 6241755165) (lf 3408153))) (node (node (node (lf 13355786375) (lf 3473751) (lf 13355786375) (lf 13355786375)) (lf 56628540137479) (lf 4899512325) (lf 108203214782563847118798886)) (node (node (lf 7674638247921714299016) (lf 117657408552976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228259887) (lf 14832738501) (lf 1144046262788145326)) (node (node (lf 48929945346057) (lf 1884262) (lf 48929945346057) (lf 48929945346057)) (lf 1499191) (lf 65427317907527) (lf 14093884494345342271550)) (node (lf 8191210140627843104918) (lf 106115557073053) (lf 53332689936415) (lf 3309863))) (node (node (node (lf 40134925950981) (lf 3424613) (lf 40134925950981) (lf 40134925950981)) (lf 31338833174565) (lf 127007486189767) (lf 7047274537)) (node (node (lf 10182728842672787832836) (lf 86871887822876) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 26941189333009) (lf 7449731087) (lf 9445818464107210014928)) (node (lf 7969822190145161576596) (lf 104465886920854) (lf 999917878962077846) (lf 141304358772929)) (node (lf 53328528777241) (lf 69823216672815) (lf 140202833862863) (lf 3375413)))) (node (node (node (node (lf 872488965) (lf 3473729) (lf 872488965) (lf 872488965)) (lf 123705863938201) (lf 140200551833759) (lf 53332555800657)) (node (node (lf 7379454313395251101828) (lf 3539313) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560081976655523119240) (lf 110514274869385) (lf 7584194637)) (node (node (lf 47832446984199) (lf 109962437656616) (lf 47832446984199) (lf 47832446984199)) (lf 106114751766697) (lf 53331750363153) (lf 7986798679)) (node (lf 85837127663781805736280084) (lf 12953526425) (lf 6376087635) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 3490121) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 368677) (lf 106115691389089) (lf 9445746396616225063072)) (node (node (lf 113810124972175) (lf 3408255) (lf 113810124972175) (lf 113810124972175)) (lf 11879686309) (lf 14631420108) (lf 13503521126143398363182)) (node (node (lf 100615985488007) (lf 117660629778496) (lf 100615985488007) (lf 100615985488007)) (lf 4094107699) (lf 123709085524113) (lf 7315628093)) (node (lf 86441664234464075638292494) (lf 4362575931) (lf 123160135155916) (lf 3522841))) (node (node (node (lf 11208417415) (lf 3211615) (lf 11208417415) (lf 11208417415)) (lf 100617059377319) (lf 13691822212) (lf 131407277777095)) (node (node (lf 1204243) (lf 85772107743256) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 14832738445) (lf 62129856946225)) (node (node (lf 84628054144109948558278664) (lf 131955757547606) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 93696104730989123407855638) (lf 103367511432038939215151126) (lf 141304358756543)) (node (lf 18144022470681) (lf 35738356244511) (lf 69825364451359) (lf 3424553))) (node (node (node (lf 40134926082057) (lf 3359079) (lf 40134926082057) (lf 40134926082057)) (lf 26940786647049) (lf 127008023109831) (lf 7584161865)) (node (node (lf 1237015) (lf 117658213859356) (lf 1237015) (lf 1237015)) (lf 35737416605737) (lf 16040730831) (lf 9445818464106941382832)) (node (lf 1269787) (lf 3825655833) (lf 53332287348761) (lf 141303419248833)) (node (lf 35736342700049) (lf 96114251527134608856825886) (lf 122610245099679) (lf 3506485)))) (node (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (lf 106113677861009) (lf 9371810785588751483038) (lf 106389051217826615441096736)) (node (node (lf 86321394720901) (lf 3449251) (lf 86321394720901) (lf 86321394720901)) (lf 163831125229612) (lf 128106595147913) (lf 893005)) (node (node (lf 87421443301523) (lf 131952670539816) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607917) (lf 123709085573321) (lf 2105529)) (node (lf 103914386186389) (lf 4228358203) (lf 122060556427418) (lf 3457297))) (node (node (node (lf 4764803079) (lf 3244363) (lf 4764803079) (lf 4764803079)) (lf 11544076420) (lf 7121298999747529801888) (lf 1603340847951921220)) (node (node (lf 44533509398541) (lf 3539327) (lf 44533509398541) (lf 44533509398541)) (lf 12684992677) (lf 7315529805) (lf 132507192058063)) (node (node (lf 6715326495144419672198) (lf 139650862661696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094107669) (lf 8855378520966094717072) (lf 1711434935858593852)) (node (lf 105014166282391) (lf 4362575901) (lf 1826911) (lf 3490077))) (node (node (node (lf 13745036271623) (lf 3408225) (lf 13745036271623) (lf 13745036271623)) (lf 127004935774343) (lf 56630687899719) (lf 130857454854342)) (node (node (lf 10403111059) (lf 105563317338136) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 5436465223) (lf 13577312605488510992464)) (node (node (lf 84628054252200188107194376) (lf 139653010145376) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015777091751) (lf 122610110881991) (lf 140754602934462)) (node (lf 18144022437905) (lf 69823350956087) (lf 105785658228184424664121374) (lf 3162411))) (node (node (node (lf 92919001325703) (lf 3506535) (lf 92919001325703) (lf 92919001325703)) (lf 89464347790445215167578120) (lf 1035945575865442438) (lf 16175145191)) (node (node (lf 17044108140551) (lf 139648446742556) (lf 17044108140551) (lf 17044108140551)) (lf 62126769446957) (lf 16040845519) (lf 974931)) (node (lf 32437673615379) (lf 4362543145) (lf 15101272279) (lf 3195139)) (node (lf 88521357631641) (lf 140200686117051) (lf 140202699579551) (lf 3424567))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 155655) (lf 155655)) (lf 106113677910169) (lf 140200686117039) (lf 9371954918371161129118)) (node (node (lf 92919001325701) (lf 3342703) (lf 92919001325701) (lf 92919001325701)) (lf 97318121824393) (lf 48933703852101) (lf 16175145161)) (node (node (lf 47832447000599) (lf 1294366) (lf 47832447000599) (lf 47832447000599)) (lf 91882494582086001678942224) (lf 62128917192783) (lf 811091)) (node (lf 102815008792731) (lf 106115288719513) (lf 15101272265) (lf 3326211))) (node (node (node (lf 10000343173) (lf 3227975) (lf 10000343173) (lf 10000343173)) (lf 8264866511433774596240) (lf 96716463925156082222497824) (lf 123710025179297)) (node (node (lf 112711552966797) (lf 3416479) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 8560262138234951729288) (lf 69826572574823)) (node (node (lf 118208171548823) (lf 117659958689846) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607889) (lf 123709085556937) (lf 140753059381432)) (node (lf 8117414157133615939724) (lf 94905178124558541550665754) (lf 6510321741) (lf 3277079))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (lf 56628540153895) (lf 9445602263833815416992) (lf 1892455)) (node (node (lf 82209907429036952849055752) (lf 105562780467216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906218125) (lf 14027432133) (lf 140203773452463)) (node (node (lf 1253401) (lf 139651399532616) (lf 1253401) (lf 1253401)) (lf 1387139474911428628) (lf 1761367) (lf 14093884496544902529086)) (node (lf 122608365592719) (lf 499757) (lf 69825498701911) (lf 3522847))) (node (node (node (lf 40133315338245) (lf 3539297) (lf 40133315338245) (lf 40133315338245)) (lf 1035927981531652230) (lf 12027664488512367419398) (lf 1908841)) (node (node (lf 1946361877) (lf 126454038577176) (lf 1946361877) (lf 1946361877)) (lf 16040452239) (lf 7449731143) (lf 132507192107217)) (node (lf 119309428072601) (lf 104465954168998) (lf 999917878962077846) (lf 17249067201)) (node (lf 53330676293663) (lf 69823216705591) (lf 123710025162959) (lf 3326251)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (lf 123708011454623) (lf 140200551866527) (lf 53332690051153)) (node (node (lf 110511187435657) (lf 3457393) (lf 110511187435657) (lf 110511187435657)) (lf 101716705222793) (lf 99135754527523827993837576) (lf 1080992019110232232)) (node (node (lf 30238650327047) (lf 131951999451166) (lf 30238650327047) (lf 30238650327047)) (lf 106114751783057) (lf 62128917192781) (lf 8523800679)) (node (lf 1286173) (lf 12416639129) (lf 1008925627905540248) (lf 3449251))) (node (node (node (lf 11074183301) (lf 3408201) (lf 11074183301) (lf 11074183301)) (lf 2751766533) (lf 11806208975238511067168) (lf 9445746397716005191840)) (node (node (lf 43432789811215) (lf 3539325) (lf 43432789811215) (lf 43432789811215)) (lf 7315267629) (lf 1695949) (lf 69826572574767)) (node (node (lf 100615985488019) (lf 139650191573046) (lf 100615985488019) (lf 100615985488019)) (lf 417811) (lf 123709085556881) (lf 8523833435)) (node (lf 17044242358287) (lf 104466222637210) (lf 12839366271999406604316) (lf 3424537))) (node (node (node (lf 10134610055) (lf 3490135) (lf 10134610055) (lf 10134610055)) (lf 10846928735012546469894) (lf 1459208065542299652) (lf 108203214755541699262988326)) (node (node (lf 7674638256168252850316) (lf 126453501706256) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449485359) (lf 15906480325) (lf 1144045712428351662)) (node (node (lf 18143619751945) (lf 1966192) (lf 18143619751945) (lf 18143619751945)) (lf 34638307581975) (lf 52232641372183) (lf 115457101795695841518534718)) (node (lf 8191210140627843104910) (lf 103916332482716) (lf 69825498701855) (lf 3326247))) (node (node (node (lf 22541666230281) (lf 3457381) (lf 22541666230281) (lf 22541666230281)) (lf 31339370061863) (lf 127008023060679) (lf 62129454243913)) (node (node (lf 86321931657363) (lf 105563585773596) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688745) (lf 100949364644900102929432590) (lf 9445818464107210014896)) (node (lf 7969822186296669536392) (lf 1515577) (lf 122060220711062) (lf 17248952545)) (node (lf 35736342732817) (lf 69823216672799) (lf 123710025097375) (lf 3391797)))) (node (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (lf 106113677893777) (lf 140200551768223) (lf 53332555800609)) (node (node (lf 7379454317793767399558) (lf 3359091) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 8560118005452542083208) (lf 119311039013063) (lf 7584194605)) (node (node (lf 84022336846697872777953286) (lf 1376296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 97318390276241) (lf 62127843385361) (lf 7986798647)) (node (lf 85837127663781805736230924) (lf 12416524441) (lf 8255135771) (lf 3383707))) (node (node (node (lf 1105927) (lf 3539273) (lf 1105927) (lf 1105927)) (lf 303109) (lf 141300197744801) (lf 843875)) (node (node (lf 927837190414786694) (lf 3441023) (lf 927837190414786694) (lf 927837190414786694)) (lf 12685025453) (lf 1679437) (lf 13503584177088541343790)) (node (node (lf 118208171532423) (lf 123158187999296) (lf 118208171532423) (lf 118208171532423)) (lf 4094058533) (lf 132505178546321) (lf 208915397443676)) (node (lf 86441664369572614550798358) (lf 4094124061) (lf 123160135155868) (lf 3195163))) (node (node (node (lf 13355901063) (lf 3244383) (lf 13355901063) (lf 13355901063)) (lf 127005338443943) (lf 1630279) (lf 131407277777063)) (node (node (lf 1543675923) (lf 86871619387416) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 15906480269) (lf 62129856716849)) (node (node (lf 84628054252200188107210772) (lf 139652339056726) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93696104703966975552176150) (lf 103367511405016791359471638) (lf 140203773386943)) (node (lf 18144022470673) (lf 69823350956091) (lf 69825364418639) (lf 3457321))) (node (node (node (lf 79791760605864921497911300) (lf 3408231) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 57727649128485) (lf 127008023044231) (lf 7584161833)) (node (node (lf 17044108140563) (lf 123155772080156) (lf 17044108140563) (lf 17044108140563)) (lf 26941055115281) (lf 14966972615) (lf 9445818463007429755056)) (node (lf 17044376608787) (lf 35737953558569) (lf 48934106505241) (lf 1157564758318907584)) (node (lf 53328528744465) (lf 96114251522628260181950494) (lf 140202699612319) (lf 3522869)))) (node (node (node (node (lf 4630683653) (lf 3227973) (lf 4630683653) (lf 4630683653)) (lf 123705863905425) (lf 9371806279240076607646) (lf 12986944728738600517664)) (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (lf 1433773) (lf 119311039013001) (lf 892973)) (node (node (lf 100615582834835) (lf 139649252048936) (lf 100615582834835) (lf 100615582834835)) (lf 132503030833297) (lf 132505178595529) (lf 1777849)) (node (lf 121508719730837) (lf 4094124083) (lf 1810525) (lf 3490065))) (node (node (node (lf 4764852231) (lf 3293515) (lf 4764852231) (lf 4764852231)) (lf 1368103) (lf 9445602264933595545776) (lf 1603340847951921188)) (node (node (lf 26940249612297) (lf 83572547584016) (lf 26940249612297) (lf 26940249612297)) (lf 11611185293) (lf 5436448781) (lf 132507192058031)) (node (node (lf 7895918115861830975622) (lf 1638472) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3825508373) (lf 8855446076609906966672) (lf 208914457788476)) (node (lf 122606352326807) (lf 532541) (lf 53332690034775) (lf 3359007))) (node (node (node (lf 22541666164743) (lf 3440993) (lf 22541666164743) (lf 22541666164743)) (lf 127005875364007) (lf 47833655336967) (lf 130857454854310)) (node (node (lf 84672462880915) (lf 109961363914776) (lf 84672462880915) (lf 84672462880915)) (lf 11745419407) (lf 6376005711) (lf 13577312605488510992432)) (node (node (lf 84122774184073) (lf 131956831289446) (lf 84122774184073) (lf 84122774184073)) (lf 105015777091735) (lf 122610110881943) (lf 1153061708313116862)) (node (lf 35736342749209) (lf 35738356146207) (lf 105785658223678075989245982) (lf 3195179))) (node (node (node (lf 110511187370119) (lf 3539303) (lf 110511187370119) (lf 110511187370119)) (lf 89464347826474012186542088) (lf 1646665) (lf 132506789404873)) (node (node (lf 30238650343447) (lf 92369580261406) (lf 30238650343447) (lf 30238650343447)) (lf 35737416572945) (lf 16040714383) (lf 974899)) (node (lf 10404368998033204142098) (lf 4362543129) (lf 123709622509721) (lf 3227907)) (node (lf 88521357631633) (lf 106115691372719) (lf 140202699514015) (lf 3473719))))) (node (node (node (node (node (lf 141838207991812) (lf 3440955) (lf 141838207991812) (lf 141838207991812)) (lf 123705863954585) (lf 140200686117023) (lf 9371954918370892693662)) (node (node (lf 110511187370117) (lf 3375473) (lf 110511187370117) (lf 110511187370117)) (lf 128104984289447) (lf 44535120437257) (lf 16175145129)) (node (node (lf 30238650327059) (lf 117658348077086) (lf 30238650327059) (lf 30238650327059)) (lf 91882494649641645491191824) (lf 53331750412305) (lf 811059)) (node (lf 120407194837147) (lf 12953526455) (lf 123709622395033) (lf 3350935))) (node (node (node (lf 11074084997) (lf 3293511) (lf 11074084997) (lf 11074084997)) (lf 1351717) (lf 11806208975238779568176) (lf 141302345490641)) (node (node (lf 918828892453707908) (lf 3441021) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288703013) (lf 8560262142083443769480) (lf 62129856897103)) (node (node (lf 100615582834823) (lf 123157516910646) (lf 100615582834823) (lf 100615582834823)) (lf 8855234388183685070992) (lf 132505178579145) (lf 1040507)) (node (lf 8117414155484147122316) (lf 12819341499) (lf 53332555702301) (lf 3326231))) (node (node (node (lf 10134560903) (lf 3408215) (lf 10134560903) (lf 10134560903)) (lf 56627600613383) (lf 1613893) (lf 61029808136231)) (node (node (lf 6493974569610265067656) (lf 109960827043856) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8707709976289488437388) (lf 14832771277) (lf 131407143362735)) (node (node (lf 18143619768341) (lf 1753174) (lf 18143619768341) (lf 18143619768341)) (lf 1387141673934684180) (lf 48934106488855) (lf 14093884496544902398014)) (node (lf 7010483411371519295630) (lf 499741) (lf 53332690001951) (lf 3211559))) (node (node (node (lf 22541666164741) (lf 3375461) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 12027736546106405347334) (lf 7584161895)) (node (node (lf 1677893637) (lf 131951596797976) (lf 1677893637) (lf 1677893637)) (lf 1450033) (lf 5302181903) (lf 132507192074417)) (node (lf 6789122479188201341064) (lf 104465954168982) (lf 122060287959190) (lf 141304358904033)) (node (lf 18143888220177) (lf 69823216705567) (lf 140202833862871) (lf 3178801)))) (node (node (node (node (lf 9798992004) (lf 3408193) (lf 9798992004) (lf 9798992004)) (lf 88521223381137) (lf 105015642808479) (lf 53332690051105)) (node (node (lf 110512261177481) (lf 3482023) (lf 110512261177481) (lf 110512261177481)) (lf 6789194545579406164104) (lf 99135754527527676485877768) (lf 1941613)) (node (node (lf 47830836371463) (lf 139648580960286) (lf 47830836371463) (lf 47830836371463)) (lf 132504104607919) (lf 53331750395921) (lf 8523800663)) (node (lf 51129237069837) (lf 106115288604825) (lf 1794139) (lf 3482023))) (node (node (node (lf 13221666949) (lf 3424585) (lf 13221666949) (lf 13221666949)) (lf 335909) (lf 11806208974138999439392) (lf 9445746397716005126304)) (node (node (lf 87420906365063) (lf 3359103) (lf 87420906365063) (lf 87420906365063)) (lf 7315234853) (lf 1794253) (lf 69826438291535)) (node (node (lf 118208171532435) (lf 109964048269376) (lf 118208171532435) (lf 118208171532435)) (lf 3959873587) (lf 132505178579089) (lf 8523833403)) (node (lf 52228882882575) (lf 1548349) (lf 123709890977949) (lf 3473689))) (node (node (node (lf 11208351879) (lf 3539287) (lf 11208351879) (lf 11208351879)) (lf 10847144907794660253702) (lf 112713432342661) (lf 108203214782563847118569510)) (node (node (lf 7674638256168252850312) (lf 131951059927056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228243495) (lf 13758931085) (lf 1974385)) (node (node (lf 48929945329673) (lf 2080894) (lf 48929945329673) (lf 48929945329673)) (lf 93694038668630720082395158) (lf 103367511432038939215151174) (lf 141304358887647)) (node (lf 8191210140627843072142) (lf 1564735) (lf 69825364451415) (lf 3375401))) (node (node (node (lf 40133852274697) (lf 3506533) (lf 40133852274697) (lf 40133852274697)) (lf 26940786663433) (lf 118210990497927) (lf 62129454243881)) (node (node (lf 86321931657349) (lf 109961632350236) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622097) (lf 14027448519) (lf 8892402629997261095088)) (node (lf 7969822190145161576584) (lf 4362543159) (lf 1777753) (lf 17248952513)) (node (lf 53328528777233) (lf 69823216607263) (lf 140202833862815) (lf 3424565)))) (node (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (lf 123705863938193) (lf 7084410014100092207262) (lf 53332555735073)) (node (node (lf 7379454317793767399556) (lf 3539315) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 8560118009301034123400) (lf 128107132035271) (lf 7584194637)) (node (node (lf 84023517438318590189256710) (lf 117659019165736) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030833321) (lf 62128917192721) (lf 7986667575)) (node (lf 88521223397525) (lf 864792845495894168) (lf 14967087323) (lf 3178761))) (node (node (node (lf 1543577607) (lf 3162443) (lf 1543577607) (lf 1543577607)) (lf 95119098552453) (lf 106115557171377) (lf 7315726373)) (node (node (lf 927837191354310790) (lf 3473791) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879686285) (lf 5436448837) (lf 13503584176538181550126)) (node (node (lf 118209782210711) (lf 126456722931776) (lf 118209782210711) (lf 118209782210711)) (lf 4094058517) (lf 132506252353681) (lf 208915397443644)) (node (lf 86441664369572614550765582) (lf 499771) (lf 121510666272924) (lf 3244315))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (lf 100616656707719) (lf 47834058006599) (lf 128108608413863)) (node (node (lf 10134659219) (lf 92369177608216) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 8707854109071898083468) (lf 62129722499121)) (node (node (lf 84628054252196339615170568) (lf 126458870415456) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93696104730989123407757334) (lf 103367511432038939215052822) (lf 140754603065566)) (node (lf 35736342749213) (lf 35738356211759) (lf 52232641437727) (lf 3506473))) (node (node (node (lf 92918464454791) (lf 3424615) (lf 92918464454791) (lf 92918464454791)) (lf 89462576903014139050622984) (lf 963883583378350214) (lf 7047028777)) (node (node (lf 30238247673875) (lf 126454307012636) (lf 30238247673875) (lf 30238247673875)) (lf 62125695672361) (lf 16040714439) (lf 1007735)) (node (lf 32437673631771) (lf 35737953558553) (lf 53332287234073) (lf 3162371)) (node (lf 53330676293657) (lf 106115691405495) (lf 140202699579599) (lf 3359031)))) (node (node (node (node (lf 4630814725) (lf 3293509) (lf 4630814725) (lf 4630814725)) (lf 123708011454617) (lf 1581121) (lf 12986944728738600452128)) (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (lf 1532077) (lf 8560262142083443769540) (lf 132507057627309)) (node (node (lf 118207768879251) (lf 105565330604086) (lf 118207768879251) (lf 118207768879251)) (lf 106114751733905) (lf 132506252353743) (lf 17248887001)) (node (lf 6936696433977169445004) (lf 4228341787) (lf 6510321755) (lf 3178773))) (node (node (node (lf 2617434119) (lf 3342667) (lf 2617434119) (lf 2617434119)) (lf 30239724216359) (lf 9445602264933595545760) (lf 1603338648525766692)) (node (node (lf 44532435656713) (lf 85771570872336) (lf 44532435656713) (lf 44532435656713)) (lf 15906218149) (lf 6241755205) (lf 140203907735759)) (node (node (lf 7896026202252887867526) (lf 117661166649416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 4093943829) (lf 6107619411) (lf 2089087)) (node (lf 122608365609119) (lf 4362575917) (lf 69825498701915) (lf 3408159))) (node (node (node (lf 40133852209159) (lf 3473761) (lf 40133852209159) (lf 40133852209159)) (lf 127005875298439) (lf 56629748359175) (lf 1071984270166769830)) (node (node (lf 1220629) (lf 1245208) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 7449747535) (lf 13577312605488510795824)) (node (node (lf 119307280507029) (lf 139653412798566) (lf 119307280507029) (lf 119307280507029)) (lf 101717107859607) (lf 119311441649815) (lf 140203706269886)) (node (lf 53328528793625) (lf 69823350956079) (lf 123710025195735) (lf 3244331))) (node (node (node (lf 110512261111943) (lf 3211631) (lf 110512261111943) (lf 110512261111943)) (lf 89464347826477860678582280) (lf 44535120453701) (lf 15638257865)) (node (node (lf 47830836387863) (lf 100066161770526) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446953) (lf 1712209) (lf 1007715)) (node (lf 10404369013426366930962) (lf 3825541145) (lf 14564384969) (lf 3252619)) (node (lf 106113677910173) (lf 106115691372703) (lf 9371954918371161194702) (lf 3506487))))) (node (node (node (node (node (lf 1106053) (lf 3277119) (lf 1106053) (lf 1106053)) (lf 106113677910161) (lf 105015911309471) (lf 1843297)) (node (node (lf 110512261111941) (lf 3408241) (lf 110512261111941) (lf 110512261111941)) (lf 101716168335497) (lf 48933166948361) (lf 132506789159081)) (node (node (lf 47830836371475) (lf 123155906297886) (lf 47830836371475) (lf 47830836371475)) (lf 106114751783081) (lf 53331750395977) (lf 679987)) (node (lf 981886983818403986) (lf 101717107875993) (lf 15101272217) (lf 3391749))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (lf 3020234789) (lf 11806208975238779568160) (lf 141302345490593)) (node (node (lf 17043571204103) (lf 3473789) (lf 17043571204103) (lf 17043571204103)) (lf 4094042157) (lf 8560262142083443753096) (lf 62129856897071)) (node (node (lf 118207768879239) (lf 126456051843126) (lf 118207768879239) (lf 118207768879239)) (lf 450611) (lf 114912724066449) (lf 1007707)) (node (lf 8117414157133615890572) (lf 12685107355) (lf 6510321693) (lf 3375385))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (lf 56628540203047) (lf 5167980613) (lf 108203214782563847118798918)) (node (node (lf 7674566190327676371080) (lf 1179664) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719399) (lf 15906513101) (lf 1080995317645164718)) (node (node (lf 13745439023113) (lf 1835104) (lf 13745439023113) (lf 13745439023113)) (lf 1387141674337337364) (lf 47834326425623) (lf 14093884496544365527102)) (node (lf 8191075032088930599054) (lf 106115557187741) (lf 69825498701903) (lf 3227943))) (node (node (node (lf 40133852209157) (lf 3391845) (lf 40133852209157) (lf 40133852209157)) (lf 26940786663461) (lf 118211393167559) (lf 7047274569)) (node (node (lf 1946329093) (lf 139648178307096) (lf 1946329093) (lf 1946329093)) (lf 35737416622121) (lf 7449862223) (lf 141303419363537)) (node (lf 7969714099905612644488) (lf 101167352037526) (lf 118761685827734) (lf 141304358904001)) (node (lf 35736342732825) (lf 34638307647519) (lf 123710025162911) (lf 3211569)))) (node (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (lf 106113677893785) (lf 140200551833775) (lf 53332689952801)) (node (node (lf 110512261243017) (lf 3506545) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123428) (lf 99135754527527676485861384) (lf 925805)) (node (node (lf 47832447049751) (lf 105564391079976) (lf 47832447049751) (lf 47832447049751)) (lf 132503030849681) (lf 62128917192777) (lf 8523800631)) (node (lf 51129505521685) (lf 12953526441) (lf 6376104027) (lf 3514795))) (node (node (node (lf 13221798021) (lf 3457353) (lf 13221798021) (lf 13221798021)) (lf 2751766533) (lf 106115691389105) (lf 9445746397715736690848)) (node (node (lf 96217938927759) (lf 3383707) (lf 96217938927759) (lf 96217938927759)) (lf 7315365933) (lf 1794255) (lf 69826438291503)) (node (node (lf 118209782145171) (lf 1572928) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 132506252353737) (lf 8255135803)) (node (lf 52231030431767) (lf 4362575931) (lf 123709890863261) (lf 3490073))) (node (node (node (lf 13355835527) (lf 3178845) (lf 13355835527) (lf 13355835527)) (lf 10847144912193109417990) (lf 13691846853) (lf 108203214782563297027211302)) (node (node (lf 7674638256168252833928) (lf 139647641436176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468967) (lf 15906611405) (lf 62129856946257)) (node (node (lf 84626873552489231146975240) (lf 126458199326806) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 93696104730989123407855654) (lf 103366625961301253300994070) (lf 141304358887615)) (node (lf 1318945) (lf 35738356244535) (lf 52232909938719) (lf 3408169))) (node (node (node (lf 40134926016521) (lf 3539301) (lf 40134926016521) (lf 40134926016521)) (lf 57727112241161) (lf 127007083520135) (lf 57731273269289)) (node (node (lf 85771907383428) (lf 1277980) (lf 85771907383428) (lf 85771907383428)) (lf 62126769446959) (lf 14966989007) (lf 9445818464107209818288)) (node (lf 7969822190145161560200) (lf 3825655849) (lf 53332287348809) (lf 17248821441)) (node (lf 53330676293661) (lf 96111964126363120197550110) (lf 140202699612375) (lf 3473717)))) (node (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (lf 123708011454621) (lf 9371810785588751548590) (lf 12986944728738600517712)) (node (node (lf 15944059559941) (lf 3252619) (lf 15944059559941) (lf 15944059559941)) (lf 8560118009301034107016) (lf 119310502125705) (lf 7584194605)) (node (node (lf 84023517546408279781031942) (lf 123156577386536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106114751766673) (lf 101553901283135817486237712) (lf 2105561)) (node (lf 88521223397517) (lf 1531963) (lf 14967070875) (lf 3375377))) (node (node (node (lf 2617319431) (lf 3195211) (lf 2617319431) (lf 2617319431)) (lf 11275640964) (lf 141300197630113) (lf 7315431461)) (node (node (lf 44531361898505) (lf 3506559) (lf 44531361898505) (lf 44531361898505)) (lf 15906250925) (lf 6241787981) (lf 140203907735783)) (node (node (lf 118209782145159) (lf 131954281152576) (lf 118209782145159) (lf 118209782145159)) (lf 4094107685) (lf 8855446076609906966728) (lf 208915397312572)) (node (lf 105014166282395) (lf 4362575917) (lf 123160135041180) (lf 3277083))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (lf 127005875314855) (lf 56630151028807) (lf 131407143297191)) (node (node (lf 10403094675) (lf 100065759117336) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 1695823) (lf 62129454063665)) (node (node (lf 84628054252200188107210760) (lf 131956428636256) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93696104730988573316399126) (lf 103367511432038389123694614) (lf 140754603065534)) (node (lf 53328528793629) (lf 35738356211743) (lf 69825364418591) (lf 3522857))) (node (node (node (lf 110510650499207) (lf 3457383) (lf 110510650499207) (lf 110510650499207)) (lf 89464347826477860678582308) (lf 1035941177416278150) (lf 62129453998121)) (node (node (lf 47830433718291) (lf 131951865233436) (lf 47830433718291) (lf 47830433718291)) (lf 35737416605713) (lf 13893165199) (lf 974947)) (node (lf 50029859676187) (lf 31339772715033) (lf 123709622509769) (lf 3187075)) (node (lf 53330676293649) (lf 106115691405471) (lf 122609976598687) (lf 3408183)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3342661) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 123708011454609) (lf 35738356260913) (lf 12986944728738332016672)) (node (node (lf 112710479126669) (lf 3375485) (lf 112710479126669) (lf 112710479126669)) (lf 1532079) (lf 7969930299079227113608) (lf 15906472108)) (node (node (lf 87421443301511) (lf 109963377180726) (lf 87421443301511) (lf 87421443301511)) (lf 132504104607913) (lf 123709085573265) (lf 17248755897)) (node (lf 8117288054694580748428) (lf 8254906427) (lf 53332555816989) (lf 3326229))) (node (node (node (lf 4764917767) (lf 3359055) (lf 4764917767) (lf 4764917767)) (lf 56628003282983) (lf 9445602264933595480224) (lf 1603340847549022244)) (node (node (lf 44533509398537) (lf 86871082516496) (lf 44533509398537) (lf 44533509398537)) (lf 12684992653) (lf 7315497029) (lf 140203907735727)) (node (node (lf 7896026205551489900678) (lf 126457259802696) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1387141674337452068) (lf 5839151123) (lf 69826438225983)) (node (lf 105014032031887) (lf 4362575901) (lf 53332690034719) (lf 3440927))) (node (node (node (lf 40134925950983) (lf 3490145) (lf 40134925950983) (lf 40134925950983)) (lf 819750800968704134) (lf 56630687948871) (lf 127558852591782)) (node (node (lf 1677893651) (lf 117657945423896) (lf 1677893651) (lf 1677893651)) (lf 12819226767) (lf 5436465167) (lf 13577312605488242360368)) (node (node (lf 101715631349911) (lf 139654083887216) (lf 101715631349911) (lf 101715631349911)) (lf 105015642742935) (lf 122609976533143) (lf 17249067249)) (node (lf 35736342749201) (lf 69823350956063) (lf 140202833862875) (lf 3260715))) (node (node (node (lf 84122371432581) (lf 3244399) (lf 84122371432581) (lf 84122371432581)) (lf 89464347826477860678565896) (lf 48933166964805) (lf 15638257833)) (node (node (lf 30238247673863) (lf 105563719991326) (lf 30238247673863) (lf 30238247673863)) (lf 62125695639569) (lf 53331750412361) (lf 1007699)) (node (lf 10404369013426501148690) (lf 35737953443865) (lf 119311441666201) (lf 3260675)) (node (lf 123705863954589) (lf 140200686117047) (lf 8265145767599913156766) (lf 3522871))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7544b0c3d7084d 0x11642b7854c92c7 0x117c2e0854c92cb 0x424088800492cf) (w 0x25ae44c885a92d3 0x25be30d896d8f56 0xfac4b8c7250e89 0x100c15049738e1e)) (q (w 0x1bfc3a2497587f2 0x21400649778df2 0x228c433497980f6 0x153a4bec88712f7) (w 0x210c2a7c5550df2 0x55c2aac7a70f26 0x26062e2857112ff 0x260e2e285710a9d))) (q (q (w 0x210a4c2c5f50ac1 0x26264148987915e 0x1e9c4c5c8af0fe9 0xc9c0a98351131b) (w 0x26462e58972931f 0x21644c9c8a31141 0x186c4cbc733132b 0x266e34c85a31333)) (q (w 0x1e9a4cec6a30e85 0xd424cfc551130e 0x22cc3fe87450e02 0x211c425878b0f1e) (w 0x1bec38385509343 0x17a42ef84b09347 0x43c1938350934b 0x26a60918564934f)))) (q (q (q (w 0x227c4d5c8af1159 0x175c39b8745135b 0x324d7c7250e1a 0x26408fc119023e) (w 0x26ce4c988869363 0xd024dac6d90e66 0xdec1dc89b781c6 0x3f44c149b98e0e)) (q (w 0x243e1c9890e9307 0x5b24ddc20502d9 0x100415049bd871a 0x80c0b6440187ee) (w 0x27063198646937f 0x23744e1c5891275 0x271e451880c938b 0x1c8c487c391121d))) (q (q (w 0x272e44e88369393 0x22b44e6c8af10ad 0x1c224e8c61f139f 0x18aa449c7931126) (w 0x22643f649d38ed2 0x275e44e87da93ab 0x17e44ecc4050eb1 0x21dc446884893b7)) (q (w 0x277e4c587e893bb 0x1c8a4f0c41106c1 0x10441b249e38d12 0x279e4e6884293cb) (w 0x95c32f49e98a9a 0x27b6430885e93d7 0x27c630f89ef9026 0x271c3f549f38852))))) (q (q (q (q (w 0x27de4f6861c93eb 0x5fe2c983a102fd 0x159a1d0c8590c39 0xe3c46c459388d6) (w 0x159246ac90f11aa 0x1bfc3a0490f8bce 0x15a24fdc54d13f3 0x27fe2fc89fd88da)) (q (w 0x202a500c3d90e89 0x22743d94a03915e 0x281610788e88f67 0x44a503c8af113d) (w 0x262c40541138f42 0x203c4ea83468f43 0x1a0c3914a098846 0x283618882a09417))) (q (q (w 0x71a507c9751299 0x1fd41a74a1183f2 0x285605181a29427 0x21c450bc8af1109) (w 0x1ee63c787b89433 0x12a43f088551075 0x9541b34a1b8532 0x139427489fa943b)) (q (w 0x13a6236800c89cb 0x11024fdc3cd06c9 0x1f8a50fc203080a 0x26f23f1c2990f0a) (w 0x23bc4978913041e 0x28862368566937b 0x18f2511c9770a99 0xf342154a258e0a)))) (q (q (q (w 0x28a62fc89a8944f 0x130e25184c30949 0xa823d2c7850f49 0x228c3f54a2b8562) (w 0x28be43087f0945b 0x22b2518c4090541 0x27d42164a039406 0x251c10e892e9467)) (q (w 0x28de18f8296946b 0x219451cc8af10e1 0x28f639587449477 0x71251fca3b0c95) (w 0x1f8414c4a4181ae 0x8142f6862e9487 0x285e50b88ac948b 0x96414a4a478e86))) (q (q (w 0x11a42584a498d02 0x1a0425384a50992 0x293627a86ca9497 0x12c2527c4cb0dd1) (w 0x18c427985950992 0xc7c2204a518c5e 0x29564bb855094a7 0x1fac1a887890fed)) (q (w 0x29662d3819294af 0x1baa52dc11f1205 0x29763438297057a 0x297e092811b0019) (w 0x2986343831f0529 0x2292531c7a1084d 0x1cdc1a08a6593aa 0x299e07185a7078a)))))) (q (q (q (q (q (w 0x1cda534c8991149 0x29b61a38a6b94ca 0x2512537c5a70e6d 0x15d449d8a7188d6) (w 0x29d6045816694e7 0x29de17281cf0859 0x1b8253cc1ed0c39 0x26b439a4a7b910e)) (q (w 0x29fe3d0834c94fb 0x109a540c98b113d 0x184c39b4a7f94fe 0x202c44f8a83884e) (w 0x1c3c1a787f5115e 0xd3a542c72507b2 0xf6438787371502 0xe2c4904a818e4a))) (q (q (w 0xf641a74a8791ba 0x18f43af86f7129a 0x9ec17e84871296 0x1fd43e7886b04ee) (w 0x1fbc3c987890f1a 0xc9c19f87e90fd6 0x2a2633a822d06f2 0x1e2c40688a51505)) (q (w 0x2a0e3f587ed0f12 0x1e4c545c80b084d 0x1d140b488ad039e 0xcfc1a386fb01ba) (w 0x16e44a687251506 0xd942b283cd0ea2 0x8b454489210252 0xeec1bc88dd1276)))) (q (q (q (w 0x2a0e2b6823b0e32 0x24bc3b6868f1295 0x121c31f4a898e6a 0xcfc13d868f0e0a) (w 0x1db411686751296 0x1fb4434892f1276 0x22943c4878b0f9e 0x10e2243ca891142)) (q (w 0x32546c2d905a6 0x2a460768a8f81d6 0x97c0948a9382d2 0x24bc477820f151a) (w 0x8ec24383ad078a 0x121e38c82650ada 0x2a5649787631299 0x75c2d389970c39))) (q (q (w 0x8c00680eb11de 0x5a40b6850f0d1e 0xff4219894b1206 0x16e4497893b0eda) (w 0x248409483650aca 0x1c64392848706de 0x2a0c46e8a950ada 0x29cc538894500aa)) (q (w 0xf64531834e890f 0xe4c4894a838e1e 0x271e4e388a0952f 0xf345204a99884e) (w 0x20c3a280b3001a 0x5a40b685b90112 0x240c09182030aca 0x2ce392870f1322))))) (q (q (q (q (w 0x16741e183b51435 0x1cd435586a90b46 0x221444f86d90e66 0x19c405988ad0f26) (w 0x1db44a5850f0d1e 0x15b454a892f0e4a 0x1bd439a40b39276 0x1e243fa88a1069e)) (q (w 0x109c405880d0f26 0x240c34781e307ae 0x25343af8a291296 0x2cc1dd836d150a) (w 0x95c1298921064e 0x121c46e8a971226 0x11c42b680550476 0x2ce5398a71128a))) (q (q (w 0x24bc4a683bb1509 0xb643ab8487864e 0xe4c12f89211483 0xdac46e83910716) (w 0x8ec53980b30e46 0x15b432b865500aa 0xe4c520825e8167 0xdac54383910716)) (q (w 0x23742b6823b0e46 0x1fac45187ce9483 0x19cc19f827714e7 0xd4a542c22d05fa) (w 0xb94078842d0f42 0x374309829702d6 0xcfc1a0873b044a 0xc9c2b687eb1142)))) (q (q (q (w 0xc042164a9b8776 0x5b410081cf118e 0xd4c1eb80f11206 0x1e243fb880d069e) (w 0x2a14489808f1536 0x2a544a583bb0d1e 0x1c642b6873d0ebe 0x3740b54a9b864e)) (q (w 0xd4c1a08a9d81e2 0x1e4c3c587f50fda 0xc9c544889f114a 0x354076800c953f) (w 0x23bc4de820f02de 0x23c54f8aa1878a 0x2a7e20e871904ca 0xf14546820f11dd))) (q (q (w 0x299419f4a8d875a 0x8b45468aa39512 0x1c9454f891304be 0x2a6c243894d083a) (w 0xc9c38c856d0476 0x29e446344879242 0x23bc18e84fd0b4e 0xb40768297094e)) (q (w 0x26fc08f816f0056 0x21644c889030406 0x22843c98789115a 0x1cd253cc08f113e) (w 0x252c3478a791542 0x1db439285c3011e 0xdbc4978a951226 0x248438a848706da))))))) (q (q (q (q (q (q (w 0x23742b7893b0ada 0x5ba243c7190ae2 0x297c4bc8a7981da 0x3ac4bc4a9b8236) (w 0x2a6e54d816d02d2 0xf1449788ef041e 0x3c42ab4a9f8776 0x18ec1e6870306ca)) (q (w 0x210c456886912e2 0x227c45287930f16 0x170c34786731512 0x2a544a587250e1a) (w 0xe82550c41d0eda 0x129c3f584fd0f12 0x5bc06e802d068e 0x297c48189790b8a))) (q (q (w 0x231a1d0c1210236 0x22c06e8a0905f6 0xd940b68169079a 0x23bc2d381ef0742) (w 0xe861bc8a9f1536 0x1d144a5875f1299 0x1cdc39a86090d1e 0x228419f86fb0e02)) (q (w 0x1e4c3c488ad0fd6 0x25e6213880b101a 0x28263e88899101d 0x19cc17e8277085a) (w 0xf7c4a6875f1296 0xf341b281211206 0xde41d081cf12f2 0x8b454f8aa1125e)))) (q (q (q (w 0x1c6424382571226 0x24ec2b6823b08a6 0x15c452088dd0ade 0x15432a86570166) (w 0x13cc2cb85fc8167 0x22aa1d0c1cd038a 0x29ac19f44878f22 0xee40f78a828b2f)) (q (w 0x12a44e5887c8bfb 0x212c51149798d62 0x1ff43c5878f1166 0xf642e1834f0ff2) (w 0x22644234a238e2a 0x2a6e2a688b31483 0x288c38087071402 0x10aa511c70f0b86))) (q (q (w 0x22644164a9f87be 0x1234552c85b1543 0x1cd2554c61f154f 0x1fe2243c7ff090e) (w 0xd3c3fcc8b31132 0x20b42464aab8e8a 0x1bc45d4aad8f16 0x1f7444b877a955f)) (q (w 0x22643e84ab1800a 0x9dc55ac8891567 0x1e4c44f8732956f 0x265e4cb86169573) (w 0x2aee3c488a10e6d 0x188455ec9950e6d 0x187c4e687f4957f 0x78c1eb85c506ae))))) (q (q (q (q (w 0x1e4c44f8734939b 0x2b0e193833e9583 0x1532562c6fd0c75 0xd3a563c70d0b86) (w 0x2b2e1b68ac9864e 0x8b431e4acd8e1e 0x187c4e78744959f 0x105a568c3df0b96)) (q (w 0x105e0e681c70752 0x185a3c1c7850f05 0x227a3c2c8b713da 0x21844254ad3930e) (w 0x9da56bc7fd15ab 0x2b6e3398ad9845a 0x2aaa566c3d91599 0x1c9438785cb07d6))) (q (q (w 0x2b7e4ca862095bb 0x109a570c3f50879 0x186a4f7c61b13de 0x1a3c49449e993d2) (w 0x2b9654c873695c7 0xd04573c9f5084d 0x2bae287862095d3 0x1bac276869d0961)) (q (w 0x1a743744aed8de2 0x2af655e861a95df 0x1ba2578c3590ead 0x1d52579c6f1056e) (w 0x29fa2acc7230ab2 0x24bc07d83270776 0xd6412f838f1242 0xdac3ab83cd05b2)))) (q (q (q (w 0x8ec0ee89450ab2 0x17e43aa4a7f80aa 0x29fe53f89451206 0x2b2c57acad70a9d) (w 0x248449787150206 0x16e41e68411080a 0x8ec22987550eae 0x195432b8a7f0166)) (q (w 0x269e38a89a695ef 0xbf42154af986e2 0xffc489892f06fa 0x1ff457c892104ae) (w 0x212c3c9878f1016 0xf340ee89831086 0x29fc57b87571206 0x2bde32b865508a6))) (q (q (w 0xa744a5869f0dd5 0xb641c78281082a 0x1ba4579869e95f3 0x1c8c249894b15f7) (w 0x17fc23a84ad15f2 0xb6412f875509e6 0x1bc44a54af980aa 0x2bb41504afd8926)) (q (w 0x2bbc2584aed9296 0x1c8c249894b0542 0x17cc23a8aed0502 0x2be4205875509e6) (w 0x15430382d904be 0xa0412f4aed8a86 0x2bb43ab428185a6 0xa842498af295db)))))) (q (q (q (q (q (w 0x1024391858b1296 0x2bb412d875706b2 0x195c32a86070a86 0x195453f88dd15ee) (w 0x1cd21acc8dd0cae 0xeec2168409938e 0x7d41dd8a8294ff 0x2b5c1a94aed864e)) (q (w 0x40c193854f15df 0x2bde38685c315e7 0x20c24c0c0fd1301 0x12343ea8af990c2) (w 0x2484576892e95ff 0xdac11d8257071e 0x1ec63c887b09603 0x1a3434786eb1295))) (q (q (w 0x1fb43c588a50e6a 0x7f421f83ad067e 0x2b74533890311de 0x248416c82d3064e) (w 0xdac11d838504be 0x2c0e489822d0e4a 0x1cd4172868d0dd5 0x1e2c40688a5085a)) (q (w 0x252c3f587ed0f12 0xeec1168a85067e 0x2c162f885648fdb 0xbec463853308ea) (w 0x2b4453f84b11206 0x13f4276868d098e 0x2b4639286f10dd6 0x2c1e17e868f14fd)))) (q (q (q (w 0x170c584c5651289 0x13f442f861f0b72 0x1a3440986e90f1e 0x2b441728a7f085a) (w 0x1fb437d8b071296 0xe540fa83bb06ba 0x2c044898b03125e 0xdac38d894d0e4a)) (q (w 0x195c32a80550476 0x1fb61ac88dd0166 0x203c03886751559 0x13f4249842d1276) (w 0x114c37586e905ca 0x2b4633a848c955b 0x13f449d882b00e2 0x22843788afd0f12))) (q (q (w 0x1a3453f873505ca 0x114c583894b155a 0x2a0a556c3bb06f6 0x244c12b8921064e) (w 0x7d41bd83bb155a 0x2cc32b86550476 0xf242004aad8e4a 0x2c0e0fe84430882)) (q (w 0xa8420083c70879 0x7f45818b078622 0x2b74533890311de 0x95c1298921064e) (w 0x231a585c7250476 0x9d44a5806b0646 0x9d6172822d15b6 0x1ac1b280f102ad))))) (q (q (q (q (w 0xa8446383f503e6 0x29c2586c3190646 0x1bdc381893b0a9a 0x1b8431d850f0c16) (w 0x252c34786730e66 0x228444487ad161a 0x1e2c3c6884310ce 0x1f443e987930f12)) (q (w 0x97c13a87cd0f9e 0x8ec22982e505a6 0x9d6489822d00aa 0x172c433c5150c3d) (w 0x73c1098903118e 0x10ec22188ef07fa 0x229c39a83ad078a 0x332538c72510ba))) (q (q (w 0x23bc5818213016a 0x24ec53384690926 0x15c0388705118e 0x2b6c13d863b05fe) (w 0x29c43c687d310d6 0x1c9402a823b04b6 0x244c339868f045a 0x2c0c48144939616)) (q (w 0x10ec56e83cb0f1b 0xa6c14f82d9064e 0x29c611d825f1242 0x2bfe33a8aff04f5) (w 0x1bc449d84fd00e2 0x29c4249894b15fa 0x2c2c489822d04ea 0x195c02a823b08a6)))) (q (q (q (w 0x2ab449787250166 0x244a249c6550e46 0xdc41be892104ae 0x23743f6894d0926) (w 0x7f4583435986b2 0x1df43bd80048927 0x1fb63c98a128efb 0x562509c22d0685)) (q (w 0x1a3c3994a718f52 0xb64169843a955b 0x25be4b78158960f 0x1bac37884c70d3d) (w 0x2c360c181c89617 0x55a587c68f1281 0x1f8c4414b1180d6 0x2c5634686ec9627))) (q (q (w 0x12fc3994b1789fa 0x25ae4b587d09633 0x1ffa3ebc7910fad 0x19dc2464b1b8f22) (w 0x2c7e0388b1d8a1e 0xa62590c7910fe5 0x1f7414c4ab19562 0x2c8e382834e8fbb)) (q (w 0x12a2592c6fd0c71 0x271c39d4b279072 0x222e446888a9653 0x1d72595c6e110ba) (w 0x2cbe1e68b2d8b72 0x2cc62f981850b31 0x2cce3f588a30f51 0x25ec4154b3582b2)))))))) (q (q (q (q (q (q (q (w 0x2ce617e8ada966f 0x205437087911121 0x20be446882e8f23 0x2cf60ac8b3b8f5a) (w 0x2cfe28785151189 0x2cf60388b3d1639 0x2d060ac896d0c41 0x125a1c7010e89)) (q (w 0x10b23bac7770eea 0x261c3f44777901a 0x2d1e44687d2968b 0x7a430d4b498f5a) (w 0x2d3657785529697 0x2d3e38a8103064e 0x186a5a8c3ff0ead 0x204c3c7885f165a))) (q (q (w 0x81c21c4b2d885a 0x26060ee898096a7 0x203c3d5c8990f55 0xd525abc15316ab) (w 0xd325acc71507ae 0x23f21a6c3550df6 0xf4c589435581fa 0x1d043a282d10d62)) (q (w 0x2d76599834296b7 0x1bc457e84ed08e9 0xc9c1a94afd8d9a 0x2bfe1168afe96bf) (w 0x2bca5b0c5cb1205 0x1c1c1a94af38e2a 0x1c1c2a94b638aa6 0x1fd44218b6296cb)))) (q (q (q (w 0x2d540ab4b638e2a 0x2b925b3c42d16ab 0x1cd25b4c72507b2 0x2db64a58b6b8d1e) (w 0x1e4c3af83bb113e 0x1bfc5b1894d152a 0xdc45a7810315ee 0x22dc56a898295ef)) (q (w 0xf341fe89711206 0x25fa5a7c5c30e1a 0x84c07888c700d6 0x2d3c21c8365039e) (w 0x2a541c285c304ea 0xeb41dd88ef125e 0xdf439987350b4e 0x2bdc49082571226))) (q (q (w 0x114c11d80b306b2 0xd9213ac68f11ba 0x170c2a78b4f81e2 0x10741c283fd152a) (w 0x2cc1ac8af71242 0x23744c189030476 0xbf453f4b6f88a6 0x210c5b7892f03ea)) (q (w 0xdf413a889f0f26 0x2bdc49082571226 0x114c11d80b306b2 0x1d7213ac68f11ba) (w 0x153448185b90822 0x202c3c988431306 0x7d41dd82fd085a 0x1bfc392894d152a))))) (q (q (q (q (w 0xdf432b82750dea 0x2bdc49082571226 0x114c11d80b306b2 0x1c641b2427591ba) (w 0x2dc6072815896df 0x25c45b9c3cd16dd 0x2dd64a5875f129a 0x187c39a82e5162d)) (q (w 0x202c42b889f085a 0x153c0788b74962f 0x2c5c3c98843115a 0xeec392870d0b86) (w 0x1d7c497894d03ea 0x9d41be894b0eda 0x2bdc49082571226 0x195c32a823b08a6))) (q (q (w 0x9d61ac88dd0166 0x1e3c3ea822d04f5 0x114c58e86771062 0x1e3e49d807106fa) (w 0x114c37684fd15fd 0x19d413d48319276 0x3c45b94af7845a 0x1ea44068157084e)) (q (w 0x1a3439a88a10f12 0x24bc1dd807106fa 0x1d7c4a687250eda 0x1e2c3e88af695ff) (w 0x20c4172842d101e 0xeec576892115fe 0x1d7c497894d03ea 0x1c43c7894b0eda)))) (q (q (q (w 0x195c32a823b06fa 0x24ec1ac88dd0166 0x1e3e13a894508d6 0x1d7c4978aed1299) (w 0x10e2418c3710eda 0xeb447783cd03fa 0x2a24533834f1206 0x1c943878add0ee6)) (q (w 0x181c39e8aed1602 0x2484418832706e2 0x109a57fc23b04ae 0x7d41dd861f165e) (w 0xb9457f894d152a 0x203c42d88890dc2 0x1e243c587f51142 0x20a4415882d0f26))) (q (q (w 0x20c44a5868f06e2 0x1e2e11d82571242 0x1e4e3c987f506a5 0x187c481885701f6) (w 0x2b2a57fc5b90bf2 0x1d741e68b1794c6 0xc9c1b886f515fe 0x275c4284aff83ea)) (q (w 0x163c27385db0532 0x188436c83d7079e 0x216444384270c3e 0xbbc4508789101a) (w 0x2bfc53f873505f2 0x253454a81f50776 0x20c44a58371128a 0x13140df81a293af)))))) (q (q (q (q (q (w 0x27406780c50a6e 0x2a8c1d684390802 0x23bc0fe8297044a 0x1dcc5338903063a) (w 0x2bb4580872515ba 0x1b446389d70e7a 0x19c43c5848d00ae 0x20c44a5850f0d1e)) (q (w 0x95c4908371064e 0x11c449d878f1226 0xd6413a894508d6 0x195411d860708a6) (w 0x6fe46e80b30cae 0xd4c1e680f10741 0x2740654275869e 0xe86380873686b3))) (q (q (w 0x1fac45085378682 0xb9458a47898f12 0x1ebc51783408f17 0x153c4f3861e8f1f) (w 0x20c659d81568fd7 0x324ebc31b0195 0x1c457b4a2f8042 0x22a43f885369547)) (q (w 0x2bb628787ea8a6f 0x24bc57fc3791225 0x2c5645787cc9603 0xdb45114b2f8fea) (w 0x31a59dc9511252 0x105e20b80891362 0x114c11d8a231241 0x23c420b88c89363)))) (q (q (q (w 0x78c0f781f7120a 0x2240664417883a 0x10ac17283011192 0x8344644417882e) (w 0x10ac1dc830111e2 0x202c20b81cf1506 0xf6456687f5115e 0x13cc4d88923064e)) (q (w 0x15423a84f709da 0x8ec2298b3b0e7a 0x26c61b68920882f 0xc9c2fe4417882e) (w 0x1c545a645fd86da 0x2cee0fc8168959b 0x23c23a4b4d9522 0xb6c27b89bf04be))) (q (q (w 0x1fdc5b1827501e2 0x228444f88a3115e 0x1c5402a84530476 0xa0c0b742758406) (w 0x10e4477825f1522 0x2a241d683c5151a 0x240c1e6820304ea 0x288c56e8aab125e)) (q (w 0x181c02a84530476 0x1c5419387170e32 0x25144a685c30e4a 0x210c2d38ab884eb) (w 0x3c4548854f11de 0x71a141c16d02de 0x13cc27b816901ae 0x20c23a800d023e))))) (q (q (q (q (w 0x114c1018283011e 0x2c6c1ab40d7928a 0x25cc1f5810f1172 0x252c34780d71206) (w 0xdbc49789130eda 0x1c942e1827506da 0x8ec4a2894d0e2a 0x1c640df80b300aa)) (q (w 0x123206bc3270e2e 0x19c428789bd00ae 0xd5c4a583c501e2 0x20a43ff876d1512) (w 0x22bc40b892f113e 0x22b445c836d06de 0x172c4b983eb15ba 0x1c3c39283270e2e))) (q (q (w 0x19c4287848c823f 0x228c4a580571056 0x24bc450876d137e 0x23bc1e285fd1512) (w 0x47c4818123169a 0x8ec4a6893b0e4a 0x1c5c38c805508a6 0x9d61eb8aca823f)) (q (w 0x2cc06b846b023d 0x78c55e40d7837e 0x35c490411f8776 0x169c0f78ae481af) (w 0x2d341dd88ef1602 0x1c6438b892f079a 0xa0c392894c8507 0xa0e0908b6f07fa)))) (q (q (q (w 0xa622fecae7067d 0x1ac23edc89d0fb6 0x137436787ff9626 0x1d0415783b507da) (w 0x1ccc39b86170e8a 0x226444f88571166 0x153c4218847115e 0x1b3e2e587250e1a)) (q (w 0x4a40788453128a 0x5bc01081a6951b 0x24bc544820f075a 0x227c459874507be) (w 0x210c42388af1132 0x2514548870d0a9e 0x2a342cd85a711de 0x114c078812914be))) (q (q (w 0x692544c5cb0e4a 0xea41d280db145e 0x5a40b5820f0832 0x166c2d388ef1522) (w 0xf140eb8abc834b 0x23bc2198a928833 0x69408f8419125e 0x1c9438b871916de)) (q (w 0x1c643218a890b96 0xa0c481894d0e2e 0x15406b825704b6 0x24ba06bc1bf0166) (w 0x47e1b583911446 0x69634b83c30e69 0x21f43f082990d62 0x227442a83ed07ca))))))) (q (q (q (q (q (q (w 0x20dc41d874112e2 0x2264254889f1166 0x211c2d1859d115e 0x1c942a786cf1086) (w 0x185a141c5cb0e1a 0x272c428443393ce 0x5ba2edc5db0952 0x1b3e2c48393011e)) (q (w 0x23aa4e5c2fb0859 0x1d8c4974a23878a 0x1bfc2a64a2f81ae 0x109c39d87350c1a) (w 0x2184405889f1096 0xd3c3fa87fd115e 0x1c543ae83cd0d1e 0xc042d38b2c8feb))) (q (q (w 0x8040fc88c711de 0xdb43fa894a9097 0x195c229823b064e 0xeec06b875f0166) (w 0x1f4456d47f5945e 0x78c216880f1132 0x4844f247d185fa 0x2c043e889031513)) (q (w 0x24844a582571226 0x1c641dd81bf0476 0x35c3b1875f0fea 0x229a3e8c945145e) (w 0x1c043e98735111a 0x1a3c1dd8a851672 0x240c0e7884a8fa7 0x1fd6078810f02da)))) (q (q (q (w 0x2b345b186ff1581 0x23c49083270fea 0x8ec3e9891304ae 0x1a3c1dd865708a6) (w 0x2c0412b89208feb 0x25144a587f506da 0x1d4423a85890e32 0x15451787d109e6)) (q (w 0x1d8c3af81bf0166 0x2dbc490471981ae 0x1f441b689608fa3 0x187c42f88611026) (w 0x17e43a8890303c6 0x298a3e8c5b90abe 0x3c4481834d03c6 0x1d741e685651452))) (q (q (w 0xeec2c0823b06da 0x212e09485648feb 0x143c3e887f51242 0x16043af894b1276) (w 0x11ac39e8a950776 0x2cc32b80d70e32 0x43c48140d7837e 0x24bc20b894c8e33)) (q (w 0x240a20bc05504be 0x2af420c81cf0396 0x23bc2e187250b4e 0xe941d38945129a) (w 0xeb427b84f3078e 0x169c0f68abc874f 0x23bc46385c30e4a 0xa5c0448945129a))))) (q (q (q (q (w 0xa841e482b90566 0x106a1d3c3ad074e 0x110c21e83a90926 0x124e548820f0342) (w 0x1a3c39285a7132d 0x23bc2e187d18a1e 0x251449d894d1296 0x105c1d384930feb)) (q (w 0x13b42d8875515f6 0x11d425584af09e6 0xe4c39185810b12 0x195c32a805504be) (w 0x35c0df80b30c0e 0x1d0450b86da874f 0x124e35582eb082f 0x211c31d8703158d))) (q (q (w 0x22cc457889910ca 0xa0c48145b1915a 0xf341b280f10242 0x8b439285b10e8a) (w 0x170c386868f0cea 0x24ec4a6894b1226 0x13b43aa8afb128a 0x11d425584d709e6)) (q (w 0xe2c39185810b12 0x154229864304ae 0x6fc05986570caa 0xe44581428381ae) (w 0x26445008903125e 0x217e38685c30e4a 0x8bc42389690a9d 0x217c45985b11132)))) (q (q (q (w 0x12a441c88970ef6 0x150c39e89210fea 0x265c2d1859d0b86 0x19dc2e187250d1e) (w 0x135c4a5893b0a1e 0x2bf42a1845308ea 0x150c08f87230b12 0x248402a84530476)) (q (w 0x2c2c3e9894a823f 0x1c8c1b58391125e 0x8ec08f89450b02 0x94c3ab8913129a) (w 0xe9c14d82d305b2 0x2cc0df80d70506 0x257a059c6570caa 0xc9c14d8a851616))) (q (q (w 0x97c48d89390776 0xe4c1c882811256 0x161c391836b0716 0x11d206bc23b12b2) (w 0x15642c4875509e6 0xe4c12f411f8e46 0x1d5c16c811f0716 0x1d5a06bc05501ae)) (q (w 0x47e02a825f05b2 0x2d640dfc9df0681 0xc9c08183bb0507 0xe9e490892f1206) (w 0xc9c1dd810f0505 0xe9c46b88d511a6 0x1e841a6428386d6 0x232407d83010856)))))) (q (q (q (q (q (w 0x254449889051246 0x3741b5828311be 0x73c00680c901b6 0x129c318844d099a) (w 0x2c2c4d285231496 0x105405a829d0752 0x160c2ef85ed027e 0x1d5c1e682650476)) (q (w 0xa1c3aa84f308ea 0xa0408f8253071e 0x251c02a86570caa 0x17944a340db8166) (w 0x2cc32b80db0eaa 0x2bca06dc65715e2 0x160c4a3411f86e2 0x1d542798475027f))) (q (q (w 0x15406d87230ab2 0x253405986570caa 0x195432b80b301ae 0x36e55a827c81af) (w 0x10b2141cb570859 0x1b3a1d3c3bf03ce 0x1d844a3455983f2 0x35e05980d7129a)) (q (w 0x16c62eb83df0e89 0x1f4e1c5812106c9 0xd0c42fc7050c75 0x22643f98869115b) (w 0x1fce45588a5102e 0x131e37884c70dd5 0x56246ac2db0169 0x1c433b827d1692)))) (q (q (q (w 0x11c4234858a9237 0x25a6038827c92c3 0x153a517ca470db5 0x291e2b984590bae) (w 0x154c525c7030c8d 0x110c18b8974950b 0x1a8c3a04a8d887a 0x5d40bb8a1a9527)) (q (w 0x1d0450b86de82ef 0x2b0644c88b29573 0x2b6e00480070275 0x10f416b82b30649) (w 0x29a44344ae78882 0x1582578c73514d3 0x17742b04af38bc6 0x2c4e097856695fb))) (q (q (w 0x2cb6038806b1189 0x2d361e383c90541 0x5425abc5ed0eb1 0x16b40c44b598f62) (w 0x110c15a819d034e 0x281c4384189842e 0x18cc34786490e6a 0x281e10b8442856b)) (q (w 0x2d8e029805506cd 0x1b225b9c5b50c51 0x2cdc2454b7589ea 0x1ab43578a1a96ef) (w 0x2dee381864a96f3 0x1b6c444c8991111 0xb641304b7d90ea 0xd9c11d864896ff))))) (q (q (q (q (w 0x2df43244b818c66 0x15a6091856896fb 0x2dfa5c1c1290acd 0x159c1b3836516c6) (w 0x8440774b7f8252 0x1c023816d02d6 0xd9416c82610016 0x1a8c15a4b8586ce)) (q (w 0x1a3c5be42b58e4a 0x1b6a5bec6330d46 0x23725c3c63b12fa 0x1dbc1b587230b0e) (w 0x110c1fd8b4c9713 0x2d345704b8b8882 0x2e2c18c830d0542 0x2e3635186da95c3))) (q (q (w 0x18ea5c7c89910d1 0x1a6c114873914d2 0x21b6430886c9723 0x2df43478269170d) (w 0x21d2134c6a30c66 0x1c9455c4ac19582 0x110c18c84009573 0x223443b4b7d887a)) (q (w 0x2e1e2f3862e90ef 0x18aa5c9c5af0c61 0x11025cac5dd0b5a 0x2e5e1ff87570dca) (w 0x98415083f506c5 0x6ca5ccc30d0632 0x1e5c3df80c3031a 0x210c42388af1132)))) (q (q (q (w 0x22bc3cb40c383a6 0x2ac0d980c10f76 0x20e414c84a902ea 0x1dec42a88970fc2) (w 0x8fc12280050f02 0x2c54438418d83a6 0x63432582790ef7 0x1bc06185570a7e)) (q (w 0x18c427e8535118e 0x1c442cd85a90b42 0x2d141a240c388b2 0x14fc19580e10aae) (w 0x1bbc27c86ca831b 0x30c4d747978c5e 0xeb447782a10546 0x2e2c1e683f507f6))) (q (q (w 0x2e642eb84410886 0x4944a68903001e 0x2514078812114be 0x24845bf8b85172e) (w 0x1a2c1b78633045a 0x2e24331826508f6 0x23742c3876f043a 0x30e1b5837d125e)) (q (w 0x1eee49d86831295 0xd94169812504c1 0x157c23c47e186c6 0x12ac2268007093e) (w 0x3540cd85b501de 0x18c40b6816f0b2a 0x66e298808b0c5e 0x24aa24fc08514f1))))))))) (q (q (q (q (q (q (q (q (w 0x1c2c134483986de 0xb5c3ab883904d3 0xacc3f0819b064a 0x8741328441087a) (w 0x1b341b585870ede 0x20e605481768337 0x5cc05380a91561 0x74c0d981b502ea)) (q (w 0x24841ff894c814f 0x1a2c0cd836f04d2 0x237406187bb0d9a 0xdf41328b890cc6) (w 0x1982054c949125e 0x2482061c6a108a6 0x194c1b1417386de 0x19020cdc3ff0eae))) (q (q (w 0x9e43708269890a 0x22643e7888710d2 0x1cd445088a51146 0x2534116868f0e4a) (w 0x9e61d6894b1276 0x9e2329c5d71205 0x87421e83630476 0x66c33e86790cc6)) (q (w 0x1dbc2c3872302e6 0xc5c5c5427986d6 0x19541b346618542 0x29f232ac1290ace) (w 0x175c4778971078a 0x240c330868f0e1a 0x1c941b5894b128a 0x8ec07883669087)))) (q (q (q (w 0x25c450b86e0908f 0x1a3c38686530a26 0x252c49d8945118e 0xf3410e894d1086) (w 0x198c1fd83f507fa 0x9e40cd867d0cf2 0x1dbc39181730caa 0x21aa13cc36b0b0e)) (q (w 0x9e44974653911a 0x8c0b440a98152 0x19e4391402382da 0x20b2421c76b04f3) (w 0xb4c220482d9112 0x110c18b840090d3 0xf345a7486b887a 0xfec18c82a090e3))) (q (q (w 0x222621e844307ea 0x8ec450c4530cbd 0x2c561fa82a0935f 0xd8a5a2c1830755) (w 0x1a8c4a44b8987fe 0x11644a04b979296 0xb545154b9992a2 0x2e6e024865e9457)) (q (w 0x2e7639989b30dc1 0x2e723c1c7830009 0xf3421e4b9d8e4a 0x21a41b14b9f875a) (w 0x1adc130486987f6 0x2e863ab83630d7e 0xd8a518c40f1461 0x20b42464ba385ba))))) (q (q (q (q (w 0x20b628986a30dbe 0x15925d2c6330c91 0x1c0a04ba78bca 0xf341b04ba98012) (w 0x205c40a4bab8476 0x2eb645c8429102b 0x10341b082db0399 0x2ebe169836085b7)) (q (w 0x192a5d8c5130dc1 0x2ece38884590c66 0x252a5dac7250e6d 0x1eba5dbc8c705fe) (w 0x226443a486d90da 0xa6c14f83ca90eb 0xfec5d784409133 0x2ee622c854c975f))) (q (q (w 0x8745ddc2651601 0x1c945d685b0977b 0x1f0a5d6c70d07be 0x3c05387c3902e) (w 0x3c452f88c710f6 0x2e144a485351766 0x1b3442187970f76 0x25342eb87230cc6)) (q (w 0x29f44b840a78b0e 0x29c4a5868f0f2f 0x1c9447782a30582 0x2e2c150870d0bae) (w 0xfd41d6894d1206 0x110c1e683ff07fa 0x2a4172826b0882 0x9945dd841d10d2)))) (q (q (q (w 0x2c02053cbbd06d6 0x29e13280a70ede 0x1c8c054c65516fd 0x2eec3b789450b0e) (w 0x29e1b58265014e 0x5ca135c6510ea9 0x160c50540a7814e 0x29c1be88dc82e7)) (q (w 0x16c639285b0814f 0xd4432ac3cd0eb1 0x102c3ac48178e02 0x175c4b8440b8542) (w 0x235602688d49417 0x27fa0b9c76b02e5 0x1f452449ff8266 0x297e3338bb29493))) (q (q (w 0x26724b2c71112c9 0x1c444b34a7d8e16 0x28063878a0092cf 0x2ce2510c57d1441) (w 0x15d458f4b3986f2 0x291e07e8a46963f 0x282a2d8c70d0b61 0x1c3c4d04a0b8e1a)) (q (w 0x297618a8a5c9343 0xad2435c20710d5 0x174c27242b58cca 0x2aae3878aaa89cb) (w 0x205a20cc5a70831 0xa740c448178dea 0x198610986608313 0x2732416c66b1059)))))) (q (q (q (q (q (w 0x1e0400249cd8e2a 0x1de63bc80048f03 0x7a002c77f0009 0x1f6414c401f8f0e) (w 0xa663ef82988eff 0xe8a3c3c8010745 0x20141d147d99006 0x1f7e41a84a88747)) (q (w 0x12a2400c8370951 0x20f425448039076 0x13ae41f84ea8953 0x1e1a384c8950e11) (w 0x22bc2754787915e 0x7e451801e89d7 0x1e623ecc8a30fb1 0x21843cd4799911a))) (q (q (w 0x1ebe43087ae8f37 0x1dfa3e0c8610f81 0x226c3ef477f9136 0x1de644e87788fbf) (w 0x1f1a400c89d1001 0x225c40d47c7912e 0x206e44b8822900b 0xa62002c8810009)) (q (w 0x215440e42999102 0x208e42a8824903b 0x200a3c0c8550f01 0x20243e5480390aa) (w 0x1e7e404879e8f97 0x139215ac70b0569 0xf240c444e58e1a 0x202608789cc8313)))) (q (q (q (w 0x1902412c22d1159 0x289419f4835845a 0xca45584837845a 0xd04115883b8656) (w 0x25ec41b483d868e 0x25ec31d4837945a 0x2156037827e907f 0x2c845c7885f067d)) (q (w 0x1a3c39a88ab114a 0xd42430c22d0ce6 0xd42440c3d7021e 0x8e2446c8b91636) (w 0x1a0452482930562 0x28c41b2489584b2 0xc043478bb0912f 0xaac25f8a1a9137))) (q (q (w 0x1df244ec63b0c7a 0x15442a7853f08b6 0xf7c1eb892a9147 0x6cc41c81b4915b) (w 0x269a055c1b50156 0xf5c1b68327037e 0x250418088c49073 0x231655a86e0915f)) (q (w 0xbfc035851504fe 0x1fbc329863a939b 0x19cc430833f0dfa 0x1102512c68f045a) (w 0x28cc19f4a498806 0xc2c18b8b149467 0x289258ac443087a 0x2baa430c8610e02))))) (q (q (q (q (w 0x2bae0fa8a258aea 0x264c31d86fd0e65 0x143c2474bb192f6 0x8fc1228ab09767) (w 0xc5c18582a09777 0x2ef607a877c862f 0x12a25dfc5bd1479 0x1b625e0c5030a16)) (q (w 0x90c5d24bc38d22 0x2f1e2df861a978b 0x2f2635085b90ea9 0x22425e5c2fd0859) (w 0x143d14bcd8f62 0x186a5e7c1170f47 0xcbc1a84bd1939e 0x2f561fe836497a7))) (q (q (w 0x192a266c4cd0149 0x119c4c24bd78486 0x2f6e120835297b3 0x2f7604c8081019d) (w 0x2f7e31986a30c8d 0x316056809d0189 0x2d25f0c3e50e89 0x139c36c4be389f6)) (q (w 0x2ef607f8bbc97cb 0x23fa5f3c07102ad 0x4cc4fe4be9826a 0x27f63928b6a8267) (w 0xe641f88299100d 0x2fae2fb856287e3 0x1d0a5f6c7290e6d 0x1f925f7c2c90596)))) (q (q (q (w 0x2102182c3050efe 0x207a28bc5170fbe 0x6c3f2c44b0f06 0x1e963d284a8903f) (w 0x1cea420c2c9069d 0xec45f64bf1854e 0x2fd601f864a97e7 0x2fde16582c71749)) (q (w 0x13845fcc4e70c8d 0x2fd601e8bf497f7 0x1bc25fec4b50895 0x18cc31c4bff8d6e) (w 0x300e1ff843a9803 0x23f2602c63317e9 0x14cc2504c078bf2 0x302e038848c9813))) (q (q (w 0x171c30f84dd0e81 0x1a6c1538734981b 0x30461e98426981f 0x24aa609cb250e69) (w 0x13fc2464c07980e 0xec41e88426982b 0x3066288848e982f 0x306e34d8ac5181d)) (q (w 0x2fc260ec01904f5 0x2d2413f4bf18556 0x4d41b44c1f82b2 0x308e43f86b09843) (w 0x1d0a612c5c70e89 0x3ec1a94c278e5a 0x30ae3b389d89853 0x3042616c3cd0ead))))))) (q (q (q (q (q (q (w 0xbc452143b18762 0x2a942474c1185ce 0x1c2c3584aa58c3e 0xfca617c7450e8e) (w 0x4dc2b343f3900e 0x2a9c3104c3188da 0xf4c3968c2e954f 0x30be4008a1b10fa)) (q (w 0x30ce3d5880f084d 0x1d1e3a486f50e8d 0x30d621587499406 0x55a61bcac10e8d) (w 0x1c4c5e24c398f62 0x1d9c4ba87589877 0x1eb4417848e987b 0x18ec37e8738987f))) (q (q (w 0xaac15282a71883 0x1d5a621c99312f6 0x31163b3831912ea 0x1d12623c4490915) (w 0x29a431c4c499356 0xc8c103843e9897 0x2f14271864a989b 0x90c38986330cd2)) (q (w 0x313e3d78156978b 0x10ea628c4530ac5 0x2642629c3ad079a 0x2a645da4c558ff2) (w 0x2f465e889709533 0x315e3af86b70ea9 0x2af2436c86d02b1 0x316e2e58c598e4a)))) (q (q (q (w 0x1d6262ecb1b10f5 0xefc5724c5f8826 0x10242134ae58b4e 0x171c2de88028813) (w 0x55c4c6834c98c3 0x171c2de8b2698c7 0x1fb63f687cc98cb 0x1d0a633ca090845)) (q (w 0x17e44814c698e1e 0x26ac4b84c6b929a 0x31be3d7814e98db 0x4d44f24c718ffa) (w 0x2d265a4815698e7 0x186a63ac68f0dc1 0xc341504c778b4e 0x25b430f4c798632))) (q (q (w 0x119c2584c7b82b2 0x2f5e3898bd698fb 0x31fe405898b06a1 0x3206293844d094d) (w 0x10b2641c7270e65 0x271c2164c859652 0x130c22884a2990f 0x196416e825e9913)) (q (w 0x2046404c8b8cbe 0x1294013849c8103 0x3236228849c9903 0x1b1a5eec1fb17b9) (w 0x99c36d4c8f85c2 0x3246445863b174a 0x11b623681370ac5 0x324e30d89cf0e81))))) (q (q (q (q (w 0x2bea64ac7250e81 0x2bc0654c978d7a 0x104c3ab40af861e 0x13c4364430f8d7e) (w 0x30660368c188827 0x13fc24484e10c3d 0x326e02e81569933 0x18e25fcc45717f1)) (q (w 0xd4264ec4470d32 0x158264fc0fb07ae 0x2fec30f4ca188a6 0x118e020846297f7) (w 0x1c4c1ea8247069d 0x2ef412483529947 0x329652187dd0f02 0x329e26e84d90c8d))) (q (q (w 0x21f43594bfb97f6 0x21f62e4861e8d67 0x196a652c7131949 0x32a639e865901ae) (w 0x11da655c3bb0e69 0x11d2328c65109ea 0x32b602984f30abe 0x16ce2db84ad0b65)) (q (w 0x1a0c2dbc76d0e45 0x7cc288861e995f 0x32ce28c862e9963 0x32d635187251369) (w 0x105a636cc6d1015 0x105e38586a30e4a 0x22c465bc99316d5 0x32ee27984789973)))) (q (q (q (w 0x28be3478725145d 0x11ac5894cbd8d46 0x1a3c6094b1396fe 0x330635b8c44997f) (w 0x11da39cc6990e71 0x48c4874cc38092 0x11c5cd4cc58af6 0x331e59083449737)) (q (w 0x11e1b3804702d5 0x1cea65fc3bb197d 0x312e1dd868f1896 0x332630d89e70aa1) (w 0x332e2e587250831 0x25c43928abb1161 0xd9a666c5a7078a 0x1d7c3914ccf8166))) (q (q (w 0x334e3b189d899a3 0x11da66ac5150dc1 0x335e2b3856509e6 0x336635284570c8d) (w 0x5ba66dc6a30e8d 0x332266ec169008a 0x338655e8cdf8dfe 0x145456fcadf0e75)) (q (w 0x33962dc875899c7 0xf346664ce78ec6 0x2dee5bd896499d3 0x196a675c7630eb1) (w 0x187a676c6590166 0x25c2677c1e30b8a 0xb845d14cf18e1a 0x33ce27c86c69747)))))) (q (q (q (q (q (w 0x33d634684fd0ddd 0xd9267bc05104c1 0xffc67cc7590ab6 0x3dc080878299f7) (w 0x2c9c25488a319fb 0x115427284ea99ff 0x13964d589870d52 0x191a275c58b0e45)) (q (w 0x340e2a78d0193ba 0x110a549c70b1525 0x192a682c213062e 0x285c36c4d0793ba) (w 0x34263518a93142f 0x10f43ad82d71699 0x342e58181fd080a 0xc5e10383170871))) (q (q (w 0x2a164c38a391509 0x1bca686c8290919 0x2b043a14d0f8a5e 0x18cc332863a9a23) (w 0x16ec29e8cc89a27 0x265439d4d158b3a 0x168c34a8a25132b 0xef45f8842c9a2f)) (q (w 0x3466297862e97e3 0x40c2a94d1b8aee 0x347e19383409a3b 0x18aa690c3bb10c1) (w 0x20c53c4d238ede 0x34960f4862094f3 0x54a693c0e302a5 0x3322694c37503ea)))) (q (q (q (w 0x18a2695c5c503ae 0x18b2696c52f0aee 0x17b43ad4d2f8a6a 0x1af42fd875a9a63) (w 0x32366408c8c9a67 0x21ba69ac51f0c5d 0x13cc2b34d379642 0x8740b44d398aca)) (q (w 0x29d269dc3910b0e 0x15e44874a758402 0x34fe1b883509a7b 0x5926a0c32701f6) (w 0x109a6a1c2010112 0x83c0b44d4598fe 0x77430d4d478722 0x11ac33e84c29a93))) (q (q (w 0x28063928a009a97 0x161c1c8876f0e45 0x353e1dd8b6a9a9b 0x18ba6a8c3eb1a81) (w 0x14c2b24d538412 0x1f043fe4d558ac2 0x355e239865e8f83 0x3566028857d0acd)) (q (w 0x35526adc0510acd 0x25f436c4d5d8bca 0x2e6c644497d8c72 0x357e003867d08de) (w 0x1d626b0c06d02ad 0x2802647c755191e 0x1c945494d638b86 0xc9c1b683409acb))))) (q (q (q (q (w 0x35a60f988669acf 0xd426b5c4010871 0x109a3e0c1b30f82 0x17943144d6d83b6) (w 0x68e04f81a29adf 0x354a6b8c3d906a1 0xbf436f4d538bda 0x322c6ac865e9ae7)) (q (w 0x1d1a6acc67d08d6 0xf644d04d7593a2 0x27c0674d778b86 0x146c378452d8a5a) (w 0x35ee11d828e9af3 0x109a6bec5c50c35 0x14bc2534d7f83c6 0x360e12b82929b03))) (q (q (w 0x49403dc07b02d9 0x11e09280469b0b 0x5aa6c3c25706cd 0x2e0a013c027005a) (w 0x23c0b64b838092 0x362e3e3824e9b13 0x11426c6c3bb084d 0x363e24e8c810996)) (q (w 0x1d94255851d192d 0x36464d18352992f 0xd4c1e780d31561 0x2aaa6c9c34f1946) (w 0x1c945418a810c1a 0xb5c3644d9587b2 0x28361838a0c9b2f 0x129c27a804908f1)))) (q (q (q (w 0x163c2544d99893a 0xfa450d4d9b8982 0xb3c1254d9d87c6 0x278a6cfc6470c96) (w 0x1c946494da18712 0x33663358cd89927 0x12c20c3c3a9030d 0x368e28c85238a46)) (q (w 0x40c38a89a306a1 0xa826d2c9871316 0x7446934da7874a 0x20ee41d83409b53) (w 0x29ba0c3c187038d 0x1cda0e3c725078a 0x78430f4a6f8786 0x15ec2b14dab8a22))) (q (q (w 0xab439d4dad8252 0xb8c27d86c69b5f 0xf0c6d7833e9b63 0x29526d7c993145a) (w 0x153a6d9c3d90b86 0x277622c8a5f13ba 0x36d62d383bf1579 0x54a6dbc25706c5)) (q (w 0x11644c04c339866 0x143c5534db980e2 0x36f6347863a9b77 0x28726dfc3cd0fa5) (w 0x7542134a1d826e 0x27e64fc85509b83 0x19226e1c2030879 0x16e43ad4c37986e)))))))) (q (q (q (q (q (q (q (w 0x1fe43a14dc58d42 0x37262dc8a929b8f 0x372e39285c30e81 0x5626b5c2031ad5) (w 0xffc5294dcd83ca 0x196c27a847494a7 0x222c35086d89b9f 0x35f60ee8d7c9ba3)) (q (w 0xa5a6bcc6bd1af1 0xffc1b24dd3846a 0x375e3b08b569bab 0x1c8a6ecc6b71951) (w 0xe346e14ddb8b0e 0x13be27786309b87 0x303426c86ff158d 0x376633c8dd89bbb))) (q (q (w 0x29de6878a770c61 0x18aa59dc1231675 0x13c43654ddf8bca 0x2e1a6f0c6eb0de6) (w 0xeb42214de38a6a 0x1e4c3f44de585ca 0x352e2be8d4a9bcf 0x22025efc66517bd)) (q (w 0x19c444d48818e2a 0x327e1ba8c9e9137 0x335a60cc5751831 0x15d46584de98016) (w 0x347638a8d1c9963 0x2b9244ac0071129 0x1c445424ae583de 0x306e1528c1a950b)))) (q (q (q (w 0x3642272c5d309c9 0x1c344fc4d918e2a 0x36ce3878db293f3 0x24e04980070129) (w 0x25630084af0c09 0x2f7a300c6691875 0x1c346e546058e16 0x225603e889497bf)) (q (w 0x3222272c50109c9 0x30da016c4a3005a 0x18cc5674c378e16 0xed41e18304959f) (w 0x2cb455788da9877 0x2cb65f4891c955f 0x2fa636085e90ea9 0xe640698bf51561))) (q (q (w 0x9dc1a1833f0592 0x1f5c5908ac906a6 0x90c38983271636 0x9dc153833e9b97) (w 0xc9c3eb8b211b96 0x1fb413b4dcb8486 0x1c4c3348bf705a2 0x1e02300c6010486)) (q (w 0xd4c00d8bf501a6 0x25ec4c583430c7a 0xc9c3e787cd145a 0x19a411687130c66) (w 0x4c1a147ed8486 0x372e1938b211b96 0x5c24084bf0895 0x372c437863d0c76))))) (q (q (q (q (w 0x290c40e87ed04f6 0x1c4c12186690c96 0x8b419386010c66 0x1cbc2a087088c03) (w 0x2c9c402844a8a83 0x1f92397c4bf0e13 0xaac300872f0a82 0x18f431d8481097e)) (q (w 0x9dc5e28dcb10de 0x19a4325827b0072 0xaae31987130486 0x9ea240c2330685) (w 0x34ba2a0c24500b6 0x261c6c8472f8eca 0x3dc2a947e59316 0x11642b987ed8a7e))) (q (q (w 0xb9467a4bc58e22 0xd0c69b863c99eb 0x364620887589a5f 0xe6e1cc839b069d) (w 0x2b7a591cb230c91 0x191a6e5c50f0d1e 0x37b63198deb88b2 0x15426f7c10302a9)) (q (w 0x2ec442c4df181ee 0x3ba6f9c68f144a 0x1762005c00b000e 0x154a077c80110a2) (w 0x18e26fac71108b2 0x37de38184470d22 0x1c5452f8c5d06a5 0x42419783529bf3)))) (q (q (q (w 0x37ee16786b4865f 0x37f62e585c512a5 0x37f448285c31219 0x279e4f3854e9bfb) (w 0x23a26ffcac516d5 0x22f2700c8bf03da 0x380670081d703c2 0x380e28a85111281)) (q (w 0x3652702c3871b0d 0x18aa6cac3270776 0x16bc31644ef89de 0xb3c36f4e078a52) (w 0x10145ab4e09858e 0x20964bd88249c17 0x1092706c9d11525 0x1c3c1938c7f98fe))) (q (q (w 0xafc6d34e0f87b2 0x28440cf81a105be 0xf408a419f8392 0x159208ac351069e) (w 0x1a4c50d41c9825a 0x284631e863b097e 0x1d026d3c46b15f9 0x1542708c72b0b9a)) (q (w 0x1192709c0fd0b9e 0x174c50d4827904e 0x20542124e158b9a 0x76c0ab4e179156) (w 0x12dc30d4e1981fa 0x13fc50d4e1b8c3e 0x35b61ef8d6c9c3b 0x2d0a70fc1351a79)))))) (q (q (q (q (q (w 0x160446e4b438df6 0x1f241264e21928a 0x1a144a54e238f02 0x1ac43be887e9c4b) (w 0x259456384e308b6 0x145c17b8a1a90ff 0x389e1ef897085ef 0x4a47024e298b96)) (q (w 0x252433f8cec9c57 0x1d1c3508e290e16 0x244a714c3df0b96 0x2bfc2fe8e2d845a) (w 0x172c1ef8b431c52 0x23c14b4e2983c6 0x2241464e2f8d12 0x11fc31e4e318476))) (q (q (w 0x109a719c6330c0a 0x38a445c88151362 0x38ca4d8c1e307be 0x22cc43a88b112f6) (w 0x38ce4a582250cc6 0x1a8c4638e311749 0x1c2c7198e250602 0xb9445988751292)) (q (w 0x38c633f86850cc6 0x38c430f850f1c49 0x10a445b89ed0b96 0x20542138aff06d6) (w 0x78c1ef8e291172 0xd140bc881e9c4b 0x1a4439683290fb2 0x1f1431d863d0fb6)))) (q (q (q (w 0x104146824b044a 0x1a8c0448ba50476 0x18cc30282ef05f2 0x24fc4a088af0e16) (w 0x22c44bd8b211c4a 0x10a417288b310ea 0x198c1bc836d06d6 0x2bfc344867f0d0a)) (q (w 0x38a445c8815084e 0xdec46e81e307be 0x38a445c8815084e 0x23720bcc1e307be) (w 0x22e440a842706f6 0x22be0f18e2907be 0x114452684cb0dd9 0x1dcc12b8251005e))) (q (q (w 0x1c8c14a84a7094a 0x38962c4808f1c5e 0xa5406684fb11a9 0x231c3768089041a) (w 0x1a3436a85111296 0x106439a88ef1276 0x187c27e8e250e4a 0x2bfc303873d083a)) (q (w 0x22dc4f6842905ca 0x6a42e588b11326 0x109c1b58179115e 0xf7c71488b9102a) (w 0x335a718c9b103c6 0x25140948a1d1c0a 0x28762b6893b0ade 0x6cc04a81710b31))))) (q (q (q (q (w 0x2a440b580f10252 0x146c29282550962 0x28740478e25052a 0x1c8c3b985a711de) (w 0x166c4578e310ada 0x10744d88179176a 0x172c30381a90e7a 0xb9445889930f86)) (q (w 0x109c57f836b0852 0xf7c71488b9102a 0xac4376409583c6 0x199461b4179857a) (w 0x1e520d9c6330d46 0x92a039c0730eea 0x1b7a125c7dd0f8e 0x1e0c25447958a1e))) (q (q (w 0x10b41e78c10915f 0x7bc63b49b1884e 0x281e5a68a06986f 0x1abc1f48dc71591) (w 0x4bc2b246af848e 0xa54012828e98ef 0x7640f288e8804b 0x371e07188ee99af)) (q (w 0x16aa5bbcb770c71 0x10fa2d5c7df109e 0x44a15bc2c1056e 0x9646ab41138ef2) (w 0x17042dd8b2684b3 0x213e3868bbe8fbf 0x258a6abc38906c9 0x38961eb83510f42)))) (q (q (q (w 0xd42714cab31165 0xc9c38a83710206 0x38ce116827e9c63 0x1196593881b08c9) (w 0x3560b680d502dd 0xd3271ac2431591 0x267271bc24301f6 0x17445bc499d8e4a)) (q (w 0x19322e8c74312e2 0x1d8c3ab4c5198a2 0x38ee08e81689c73 0xcfc1f182af0c01) (w 0x28b438583271c6a 0x18ec3e68a391316 0x18cc11687cf12f6 0x33dc1b24e3d8cd2))) (q (q (w 0x1ebc6d44cf786c6 0x390671e82769c7f 0x18c2721c4590911 0x29cc19f4e45843e) (w 0x391e116832704fe 0x153a724c1030fc9 0x1e0c4134e4b8206 0x39360768164904f)) (q (w 0x244a727c1090aa1 0x27d42124e51814e 0x32f63328cbc93eb 0x19a4121822d1c81) (w 0xca41958bba9c83 0x39561de8a1a9ca7 0x10aa5bdc45916f5 0x4646a14e5783ea))))))) (q (q (q (q (q (q (w 0x10445ab4d4381d6 0x396e09a856a9cb3 0x356a72ec07104fd 0x28e45bd4d5b80aa) (w 0x1a9c50d4b7b930e 0x398619e842c9cbf 0x2e924b4c37f12d1 0x1802731cad90ef6)) (q (w 0xed41168d131476 0x28ee34788610786 0x1d1a531ca631c61 0xf646bb89a3111a) (w 0x39962e185710206 0x399e1b287510ac9 0x22c44c987251a9d 0x1f226a7c3d9133a))) (q (q (w 0x3242734cd9f0f02 0x22944538a39171e 0x37aa648c633113e 0x290443a89650e06) (w 0x1c2c2e18bdf1166 0x172c0ee8e0c9cd7 0x1b6c20f8a7c9c1b 0x264c44288b516d6)) (q (w 0x1a3c4398a3910ee 0x1222736c7250d46 0x259259bc639166e 0x1a4450d4e6f8e0e) (w 0x2a143d346938d26 0x22364d1888c9ce3 0xf640818a011342 0x2a6c5494e738e1a)))) (q (q (q (w 0x21d46f54a9b8e16 0x2a4c54d88b30e06 0x37ae22c86a30e16 0x9fa73ac22d067d) (w 0x353a504c42d1412 0x385c5b54d4f8e16 0x13e02784769c2f 0x36f6319822d1b79)) (q (w 0x1f7273bc0df1949 0x170c7254e79977a 0x39ee06f88ae9c97 0xc1473ec329067d) (w 0x1ab43a04c3b9876 0x306c5584e7f8b8e 0x8a4178827e9d03 0x123c25e86209d07))) (q (q (w 0x1c42474e858a0e 0x1f74120877c9d0f 0x3a2e29f877c9d13 0x3a36393858f0e65) (w 0x186c30f859d1781 0x1ca41da87349d1f 0x3632749ca1b1d23 0x169c5a54d8d83ea)) (q (w 0x3a561c084409697 0x3a5e12687db0f89 0x3a661ee83d31485 0x1bba74ac3fd1d29) (w 0x1bf43244e9b8a6a 0x3a7e3518a931d3b 0x3932750c59d1435 0x268c4404e4d8106))))) (q (q (q (q (w 0x1df2751c5c5021e 0xb443244ea58222 0x99c19f4ea7859a 0x2c6c59084251592) (w 0x1e8c08a4ea9902a 0x1e8e2878616822b 0x1b7a755c57f1b11 0x1cd2756c4e709b6)) (q (w 0xb1c1274eaf8d36 0x12c2127c27b04fe 0x3ace2d68eb18b5e 0x197a75ac06b04fd) (w 0x1ca439a4eb78476 0x7f410b89069d73 0x8b41dc83469d77 0xedc11883469d7b))) (q (q (w 0x3abe1de8eae9d7f 0x1f72133c2671749 0xe0c6ea4ec19b16 0x3a7c5d58cda9bab) (w 0xfd41fd82a09d87 0x3072763c3651d8b 0x6413f4c1d8026 0x1f141274ec98026)) (q (w 0x136427186d89d97 0xba617487dc9d9b 0x12a2396c72d17c1 0xbac3ee4be18e56) (w 0xbcc1744ecf85ea 0xbce1da8e7c85d3 0x39f61e883db0fb9 0xd3e1a7839f1125)))) (q (q (q (w 0x1b821cfc7010e65 0x12fe5e084a9097e 0x1932768c3ff0eb1 0xe0c5c44ed38486) (w 0x3b5617d88ba8707 0xd3a5e9c10917a5 0x34c089434f865a 0x3b5e17e86e08227)) (q (w 0x3ba76cc3d51485 0x3b6e6ce8a1b07c2 0x1bc276ec31f1d29 0x82c4744edf8d42) (w 0x25d2479cebb11e6 0x3aee21e84430622 0x1102770ca0d0871 0x2812771c975141a))) (q (q (w 0xfd45064a058406 0x18ea506c443087a 0x2fd46cf4ee58c66 0x3ba61dd873a9dcf) (w 0x290a775c701067d 0x154a776c3af076e 0x22f2777c11108b6 0x22fa778c1f90402)) (q (w 0x3bc677888e9041a 0x343a779c08902dd 0x1a3c3204ef58d0e 0xf1c1e48ee28c83) (w 0x55a771c7691d76 0x3f46d44ef780b2 0x103420382a09df3 0x60e0c18ee09df7)))))) (q (q (q (q (q (w 0x13cc770c4f50ea9 0x1afc3784efd88f2 0x67e0c0819e9dff 0x1bc2513c2e5144d) (w 0xcfa343c52f0d0e 0x2b22780c3b70462 0x1ad635a8dfb07aa 0x93236fc6a70dbd)) (q (w 0xcbc5e98dfb859a 0x67e08c819e9e07 0x110c782c3110801 0xab419f4dc39b86) (w 0x3c1e3b88ae0855b 0x2c3677d8b0d0541 0x2c0a0c1cb4d0305 0x1b6a784c771063e))) (q (q (w 0x8e41474f0b8d56 0x146c3654f0d804a 0x122625b84889e1f 0x2e2c788c3071699) (w 0x8140b44a0d941a 0x373c32f4f138242 0x2dd432d4dcf8cfe 0x373c5b1865e9e2b)) (q (w 0x3c662c189e29e2f 0x283610b876f1419 0x362278dc7611e31 0x26cc5b54d898b12) (w 0x2b065608ba49367 0x332278ecd071a39 0x312664c5c503c6 0x84c21c407580ea)))) (q (q (q (w 0x3c7e3b58722818b 0x2c945564f218d0a 0x19fc3618ca8964b 0x13b422884a69e47) (w 0x373a792cc890956 0x20544484f2780f2 0x2fbe5f78f0a9e53 0x1faa03ac31300e9)) (q (w 0xc4e2e0850308be 0x3c2e35382470c91 0xac46e780070471 0x10aa795c293052a) (w 0x1bf45084f2d9e52 0x3cbe01b8e229423 0x102a61fcc3f02ad 0x161c7904c5f98be))) (q (q (w 0x3cce51c89c09e63 0x302279ac58913c5 0x95c78b4c09811a 0xf2435f8b0a9e2f) (w 0x1740aa4f37969a 0x3c9e7938f2a9e73 0x128c25384ed08f1 0x3cee350865c9e57)) (q (w 0x340a79ec4590c09 0x3cfe38685d308be 0x1d727a0c6d11955 0x22ba6d8c1cd1b62) (w 0x95c6e74f4388b6 0x3d1e77d8d569e8b 0x54a7a4c6f51579 0x3d361a38f4b9666))))) (q (q (q (q (w 0x129a688cd111749 0x11e479284ed004e 0x3d3e5188362804f 0x3ba2169c2d304c5) (w 0x2a146864f518d1e 0xfc27a9c6a308b2 0x10cc4b24f55859a 0x1bf468044338a1e)) (q (w 0x3d5e3be8e7c9a03 0x3d665da89ad1ac5 0x3462798c3931e61 0x76c0a94d198b06) (w 0x3d766c78d0e9eb7 0x249a7afc67f0e45 0x3c5a7b0c7110e2a 0x1f4a78bc67f0712))) (q (q (w 0xe4c79a4f638822 0x3d561e18f549e6b 0x3b8a788cf111605 0xb845854ee3842e) (w 0x3d9e5a68eba9ecb 0x3da61078b4d0885 0x1f7a7b3c20f1ecd 0xc1c2204f6b8f8e)) (q (w 0x33ca7b3cf670806 0x2e247688b5104a2 0x38e46798cea9edb 0x33ce188830712ea) (w 0xd4a7b2c29b1ec9 0x9411c4eb79d6e 0x27ac24b82949edf 0x83c7b34f7184ae)))) (q (q (q (w 0x118422f88ae9ecf 0x7fc2f68d189ee7 0x3dde4d68aac9eeb 0x122a79dc4531e75) (w 0x1e44212448b802a 0xf3c1ea8ab09ef3 0xc9c1b68d709ef7 0x3df60f088669ae3)) (q (w 0xa5a76cc3cf1db1 0xe246c34f7f811a 0x139444286d89f03 0x3e162c3862e9f07) (w 0x116454d8d010a99 0x3d6a54dc70d0d46 0x3c1421e4d0181fa 0x3d6e0fe8b031e0b))) (q (q (w 0x3c161058f050885 0x15427c3ca390555 0x25ac13f4aef95de 0x15440788ec29f13) (w 0x1c344c38a391356 0x21943eb8f869d87 0x18cc116863b10de 0x1b946224f87864e)) (q (w 0xd3e4c5834e8dcb 0x2c42622c88b0f29 0x14cc3794b1183e6 0x3e361be89129f17) (w 0x93c13f87c71d9d 0xd8c5838cf69d9f 0x3e3e3508cec960f 0x19727c8c2dd0d8d)))))))))) (q (q (q (w 0x2ccc0aa4f938d72 0x10fc5a28c789f2b 0x4441208aee968b 0x1aac3548a109f2f) (w 0x284639687470e8a 0x3a7a7ccc0510cbd 0x197a7cdca391356 0x9447864f159e2a)) (q (w 0x2ccc1a34f9d8702 0x3e4e2348f929f3f 0x2d0a772c6691dc9 0x8ec79d4fa19406) (w 0x1d041e98b789e77 0x3bec3e94fa38e8a 0x3e9e77d81cc9f4b 0x5b27d4cefb06c9))) (q (q (w 0x3bb27d5c38b0242 0x22b447e4fad8f02 0x3ebe02d8156915b 0x18c259ec1f51679) (w 0x2ee27d8c5870422 0xbbc7764bb98e22 0xf6c6c58e7c9f67 0x397e3528e5e9b17)) (q (w 0x9fc1db80371b15 0x1f5c216842b1672 0x19cc11682fd102a 0x27c64f8842c9b17) (w 0x89c19f4e7d83ee 0x2d0e4d58b429f6b 0x9f27d0cfa115d1 0x5f80be)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(5,10470203527),(15,126033025614159698469126149),(17,7969822190145161576581),(18,8560118009301034123397),(19,315820256189040083906797643002833636753542),(22,8560262138234951344264),(35,7969822202789545279623),(39,1035941177416278159),(47,732891938021731965830582026247),(57,21762140573662811898560516),(58,52292277418492987725455495),(61,65289410679057909309161607),(64,8560262140434175893637),(73,900812294652559497),(74,572010483352567839),(83,15099961385),(84,70427898954367079189643417),(85,47521807583999111658370392702410997777),(87,72845455265533977341075596),(89,127006949040225),(97,127004733988935),(98,58337681405931764137042065),(106,7969822190145161552008),(107,127006949040254),(109,111527244034444843116969992),(119,38084705520614419095715870),(137,16321605477540953281576964),(138,3456776133339891872641972057149234950594150404),(143,28413003779752412666183705),(153,8191327264457543114887),(159,14564270176),(185,132506252288184),(187,23576857594774246954082331),(188,8892402627796626940069),(191,1270082716897075218),(193,3914975526336708766733182753284251),(195,4503234731599910820776388678795406),(196,5192853989889966027088791220682898),(198,2393557092255002152541731372056595),(205,77380661344279578776371383),(207,549711874266461908909560070291),(209,66498484090639526938230929),(210,208915397484589),(217,4685981958111276548134),(223,1400652473219563540),(227,208915732897821),(228,999917878961758355),(293,17531416839961858464342022),(295,49187399129987718734583325122975825926),(300,1044962121572753543),(307,886400735498763035593912164389),(308,107598382910840814178697225),(309,9445881511752878506183),(314,11437512786193770922015),(316,1153054011261911224),(320,833265998501306502),(321,1785012995462407642489164067422228),(332,220455974060076),(341,7261835529742461095034283008229380),(342,11363685274753574518829),(346,572019281995726886),(347,9445800424966601416864),(361,1035927981732978822),(365,67102172214685994126139542),(372,1783457341564592145),(377,169328750559268),(379,18611017558423014092934938014148599854),(386,33852284393686771224117264),(391,1153061708514058399),(393,279805582297415733729370046486),(395,58337681405932864185557137),(407,93696104843579114092019731),(422,11437260579666835849238),(423,1022574139377333904683198504998),(426,6715326459403781218327),(428,62870636653085369849487502),(449,1148524020133839001),(461,93696104726487173115076646),(463,208914457788467),(464,208913383784499),(465,126941712344346214680379418),(467,11806208971939439157273),(472,11806488200064876871712),(504,38083524784862568542208030),(505,120897230824728158263427102),(512,106115691282591),(516,36876222287734175758221344),(517,9445881505701738938527),(521,1144046262788169902),(523,38387564223371075929227312),(524,4501442454831937871901),(537,2292167330180651074162833566089289),(561,12027664488512367419431),(562,30830929165428868883472390),(566,8191327264457543311495),(576,1387139474911297541),(579,170982246285372),(580,812120101274010197505650245700),(581,812120101089475198925517660165),(585,2576168112700828905866535981408297),(591,65289410679057909577621637),(596,224306412503116),(607,8276134276314787336632057165553712),(609,8560262140434176327816),(611,9445818464106941358256),(614,887303695062114436),(626,124826276857160326758129737),(628,968384434159108228),(629,77379812753510446111588504),(631,9445746396616225054880),(651,33853243727977340482420752),(657,1013429776953229513),(662,72845344589573134576918664),(667,1927591222076440596),(672,732891939128536606404528775175),(679,12617996333166656798742),(682,10367493556174091501590),(684,7416352313389977116820),(692,8191327264457341788313),(713,1040450275608436886),(715,4501419918139956019236),(725,3542193746400837730332),(728,1720444882482896927),(729,15034196124),(731,1085495068042207416),(744,63473212966842433390983633909940846623),(749,38084668604606074516504606),(766,19647332235249631396921376),(768,108202661146028063708250153),(770,1612358493171146822),(800,1603343596730744868),(808,1076488417469587590),(809,3481957),(810,140754602934335),(816,633883637647928664974412718225),(835,77380144857960215047700649),(841,4169455102501000265774),(855,38387896309799846064611375),(857,14462814868921438027822),(858,60818468666133590510411651901785833527),(871,905316444572688532),(879,111225344837137533896097839),(882,1148550411768570033),(900,3320765255824928448516),(908,86867257516055),(918,14093884494344268242975),(919,77077913344508114605703313),(924,1711434934784729148),(931,1720444884026638398),(932,1445725306757038142),(954,213856219611140),(955,15347983836291233349664),(956,216055242866692),(957,2941225),(958,218254266122244),(959,213858904293420),(960,222652312633348),(961,224851335888900),(962,14130642861308592717904),(963,124826092160020613624643610),(964,1878051626175365140),(965,8892402627796626415665),(966,9445602261634255134750),(967,1265544484398448660),(968,11843318661460032880688),(969,124825944559043676800860182),(970,111225344864159682557190192),(971,38387896309802597393875004),(972,3481873),(973,3514641),(975,3350805),(976,2629943),(977,106389641527148872808988745),(978,153387912511564),(981,3449113),(983,3514649),(984,3547417),(985,3219739),(988,3514653),(989,15637282888),(992,19608019637851744244579809760379093014),(993,3547423),(995,3252519),(997,3350823),(1000,38387564173825981463207965),(1001,104465886863513),(1003,3547433),(1004,126035017979635242799349786),(1005,216057927548972),(1006,217707194990636),(1007,1783478785128718412),(1008,69520245219352135804977305),(1009,224854020571180),(1010,1022566885453503851782761398294),(1013,240188780625143531241661005846),(1014,103367511405016790553796627),(1017,14056905430104797380628),(1018,76775644946564615068459096),(1020,3137847),(1023,33854018585804027250196524),(1024,216060075294796),(1025,222657145061452),(1026,3252549),(1028,1967611635298214606485459403325471),(1034,3547457),(1035,767600205018230451037509443606),(1037,3252551),(1038,3318085),(1039,2804229396311583113222),(1041,3318087),(1042,126041880375620434666004500),(1043,30830486416546749686530052),(1046,2576145825245727450618361171550216),(1047,3481929),(1048,99437395542479395497361416),(1050,1603340847951675433),(1051,15385052969222434914345),(1052,3210026235790281138196),(1053,762589200153330994804407975940),(1054,762589200153330994805817376774),(1055,1878060425221521444),(1056,767558489734897463724165423142),(1057,1085494518890561720),(1059,101167350997015),(1061,999917878961954969),(1063,14093884482799195054142),(1066,732891938021731965830582009873),(1071,1603340847951536164),(1072,62126433959977),(1075,106389641527148872540094481),(1076,9445602261634725044384),(1077,9445602263833815277713),(1078,107899876279781799720288264),(1080,101167351193623),(1082,3449191),(1083,3481959),(1086,106389051190798420002734111),(1087,31241013747733101957821689037925044109031157940228),(1088,93694961046367352297766943),(1092,77380144655277889710121120),(1093,3481969),(1094,63643727174469558561684245861741551638),(1097,15237560108916392214578),(1098,1040442027190591623),(1099,1148519072331563158),(1100,12685009052),(1101,1657386790178791441),(1102,7220795340050169375826743036067876),(1104,127558852329543),(1105,8052963399303364421297108674592772),(1110,9371765731442414837814),(1111,3320765255821304053764),(1122,10957874945921974403120),(1130,113260906135695),(1145,869283245211238428),(1159,1013428677843869846),(1165,18777130473263230519975806581998821396),(1200,8523404687681248616600),(1201,96716463916146683877253149),(1202,103366958043230825345597513),(1203,103366958043227526810714191),(1204,732891938021772498227228360729),(1205,2892073),(1206,2892057),(1207,1967626492090138412927181306101768),(1208,1720444884563509310),(1209,1720444882952577055),(1210,140200686117036),(1211,1720444882952806462),(1212,33854018585810625662386222),(1213,3416421),(1214,34156213174255431224787012),(1215,1906764406486890619787100750528520),(1216,29319661174406345270697992),(1217,12618009843414641926169),(1218,1148536666665377990),(1219,3383639),(1220,2810185),(1221,3383607),(1222,2547993),(1223,2393542229418227824032738944663572),(1224,1720444883153903647),(1225,3416445),(1226,194071050813500),(1227,36876222431866958167867472),(1228,36876222431866958167867424),(1229,4501442454831938248736),(1230,14093884494345543671870),(1231,84931392682915844300881942),(1232,103670074928321627548999702),(1233,12617996333166656643094),(1234,140202833862860),(1235,11437373172956122243103),(1236,999917878961758361),(1237,3383679),(1238,3137917),(1239,127558851551271),(1240,1000352268206503408802369708064),(1241,202868083531836),(1242,36876406957862187805933648),(1243,11363464596172407283737),(1244,1387154319324979225),(1245,68010047175512486482985096),(1246,65287639638491245748486172),(1247,65289115531152180200521864),(1248,13208400242012188368966),(1249,14563876936),(1250,14563213336),(1251,3121473),(1252,9445777919610364362792),(1253,96716463916146682937737233),(1254,2292179711696774630600197338767377),(1255,3137889),(1256,14130642861308324216864),(1257,77077323035185857238147232),(1258,3449141),(1259,72845455256526777146785932),(1260,1153061707239137439),(1261,1153061706769375391),(1262,31133308239327159508058134),(1263,2548021),(1264,9408668240539762811030),(1265,1153040265353035945),(1266,1148519072331456662),(1267,13023824702788266934294),(1268,2393564522011669832017055712854048),(1269,1044962120432017577),(1270,3514721),(1271,1967626492090138453476072975958048),(1272,1967626490880917485955164668297248),(1273,1967626490880917485956264448360480),(1274,11400380605617169432624),(1275,15827743316089871400992),(1276,945889557857576023181557948438),(1277,101167351906367),(1278,208915733028924),(1279,9408812373322373521543),(1280,1720444882952658999),(1281,3137857),(1282,869283249036443676),(1283,77379554359465331444269213),(1284,2109531549120834369277268628602888),(1285,1720444882482872351),(1286,8301904129064732795037),(1287,106115691282558),(1288,520010609877164608597405863424554338385951),(1289,1387139474911469588),(1290,66498484090646673965162650),(1291,14130714927699797540944),(1292,3023207),(1293,3320765255823988736044),(1294,60453080206802234660102233),(1295,77380661164109754017243289),(1296,118210990096519),(1297,105563585773629),(1298,106389641527147772021833753),(1299,11806776492014082392096),(1300,1148536666664984729),(1301,105015844151461),(1302,3416373),(1303,38387748713333109763326000),(1304,140200551833772),(1305,19647258430255639380131872),(1306,88520954478656),(1307,72846340790327503502999688),(1308,3383655),(1309,508963386500243497),(1310,14093884494344268505150),(1311,107900983300638041969311782),(1312,3449175),(1313,222105241501740),(1314,77380661308242536426627225),(1315,103367843513964111937658905),(1316,77380661164109754017374368),(1317,108203214782563847118676038),(1318,1144045712428294318),(1319,77380144857964063808397509),(1320,77379554463061318557016224),(1321,633902378027315072781677568160),(1322,7748727257969557929808502066757654),(1323,93393873276085466114179094),(1324,85837312131222542831747084),(1325,84122774044702),(1326,633898146676301985933656662152),(1327,1612345297286537254),(1328,72845197092194933510815880),(1329,215421214167891417464180047897),(1330,3121461),(1331,4501442433938666790937),(1332,3121509),(1333,169882734526524),(1334,4501419918139955904532),(1335,208915397312557),(1336,125731532119097580047204360),(1337,2531625),(1338,65289410566464070132859025),(1339,29232887570074888927572314586964311839036055978040),(1340,65288783422205409042309253),(1341,15348200035464847687728),(1342,14093884496544566927422),(1343,4501491978482773000224),(1344,314464577670684702645296709670),(1345,314456417236916848212670988320),(1346,1022571721747150195846537592854),(1347,12415582232),(1348,1148519072331456665),(1349,15200409884801337065504),(1350,77380661164111953577377937),(1351,707149264137011332),(1352,86321931657350),(1353,14093884496544566927454),(1354,17248010304),(1355,12416393256),(1356,38386789266442103520952352),(1357,2576145825548512402429720148983881),(1358,7969822186295728988181),(1359,96718751334929821528752159),(1360,3449161),(1361,10920801285197929955353),(1362,2109610787560398836092709978243080),(1363,2109610786955935926285395525107720),(1364,2109610787560398836092710112460808),(1365,314473645684251975838515740710),(1366,208915397484636),(1367,900803498021822473),(1368,2140029502323630850052),(1369,3449129),(1370,3023145),(1371,111527244034444843116970020),(1372,314472437459624835183314337840),(1373,229256362426428),(1374,36875816589985437895327776),(1375,36875816580976039080460320),(1376,14130737445697665949734),(1377,1387141674337493028),(1378,1603349094557614116),(1379,103367843486943064869191750),(1380,11437512784544570728486),(1381,11437512786194240823334),(1382,1785067471473744751977227037753366),(1383,1603338648861311017),(1384,99135164195684672269000712),(1385,3121495),(1386,3514711),(1387,2810167),(1388,10920940896786848227366),(1389,963857191877664901),(1390,38386973693346595008200735),(1391,32644576212324836968988704),(1392,77380144655275690619568285),(1393,131953610039350),(1394,4501442438887274643485),(1395,5192891141994123632034088530215056),(1396,19647332235249631396888596),(1397,106389641527147772022104089),(1398,2292152473993263901433432765628438),(1399,19608019702233996458672811654976421910),(1400,196271013724220),(1401,1013428677844263110),(1402,11474298200596664598550),(1403,10920801285197929955336),(1404,3514697),(1405,9445818464106941382860),(1406,1013430327178879174),(1407,11274821689),(1408,12886278201),(1409,9445602261634255151261),(1410,986407080079646870),(1411,633894820470041541673427067048),(1412,122060287426646),(1413,9445818464106941120684),(1414,549700692219197856098387468438),(1415,131954817998920),(1416,693275741697817789794676293649),(1417,534855084150508445653827526803),(1418,77378373745326616365760657),(1419,292173496603584994507925798944),(1420,1711434934784729157),(1421,3547447),(1422,812122821504678280811744927752),(1423,99136086609449551411879961),(1424,3547445),(1425,59489240650539215899052608955766726694),(1426,114861087454136391298678852),(1427,217709342736460),(1428,176478864769084),(1429,13023910282177444184112),(1430,7932964725840985636894),(1431,2548009),(1432,1148538865956675741),(1433,2531609),(1434,93392766444406249623814152),(1435,267426484172910318936398544964),(1436,1333127616471048230),(1437,65289927187891423689253012),(1438,18777313052093003310069228058712416276),(1439,900799097895395409),(1440,1967621539120760303886273182072840),(1441,1860056471401119795),(1442,633898145016045481902046699677),(1443,3481897),(1444,89765988985562362099712008),(1445,12986944728738331598873),(1446,106115557081245),(1447,104465954168855),(1448,1153061708312879287),(1449,58337681405931764137058449),(1450,97019543903250137147949064),(1451,1153061707440439455),(1452,130869466744369514490789896),(1453,63473212966842433723142138420552802348),(1454,1265542284972425236),(1455,11437512781245968597014),(1456,86869942214751),(1457,109413756493959),(1458,103367511405016790554009622),(1459,1785012995462407642489164067422216),(1460,38386789266441003740880928),(1461,208915397484604),(1462,208923316404284),(1463,141299996352662),(1464,84628054252200188107096069),(1465,633893310382804295846452625564),(1466,1144046262788087982),(1467,267426484172910315087906504712),(1468,38387490413869084560539692),(1469,8376927351593283010995480424947750),(1470,77380144655277889709932703),(1471,69521204589656107308613785),(1472,886420685468218485570179760231),(1473,7969961814377993674887),(1474,569520428118450452135226318998),(1475,77379554463065167451390111),(1476,1148524020201087142),(1477,77378373727311667630702749),(1478,111225861386506744800010288),(1479,3449189),(1480,36876074862416866459361321),(1481,77379554463061318959366301),(1482,77379554476576516559077533),(1483,131956831412335),(1484,8855401035659521876039),(1485,127558852092039),(1486,38387564223371075190915120),(1487,9445602261633180622909),(1488,633902378027301561982795448454),(1489,131403989049519),(1490,13208400242012188368934),(1491,1148541614534877334),(1492,963870386419851397),(1493,828762946816958503),(1494,38386604799000266108305439),(1495,77378373727311667563593878),(1496,1878060425221472292),(1497,812122821762973238486863740936),(1498,208915732856892),(1499,131951059410985),(1500,103366958029716727928602697),(1501,31131979875570177766735876),(1502,1787959290313760772),(1503,14093884494344469831742),(1504,1837530776884428881),(1505,13577312605488242360397),(1506,12618036865012607426579),(1507,106389051208818866430148639),(1508,140754602025055),(1509,96718234826097957221507104),(1510,3023129),(1511,25993897505195122300600324),(1512,314472436869256960633098190880),(1513,93696104843582412694151187),(1514,869295895434485910),(1515,108202698242201285109932073),(1516,1148536666665377993),(1517,767558489734897463723628347399),(1518,62871559003799304453365893),(1519,1720444884026662999),(1520,1837538475210555468),(1521,1076455979057537158),(1522,111225344855152483168288847),(1523,693273021061321334668216442902),(1524,1153061707843379407),(1525,7969961827575153287318),(1526,208913383784507),(1527,7748791630851748451635522859499567),(1528,114859759193963849314574368),(1529,208913383825467),(1530,108203214755541699262603271),(1531,13208400238713585934383),(1532,886400735277397600364078424137),(1533,59490092511740755843565005894603890720),(1534,1459210814321369092),(1535,77380661380308928101482672),(1536,1603340847951962180),(1537,77380661164111953577566384),(1538,13208400238713585721351),(1539,8228216230858358964254),(1540,72846340826363998915338385),(1541,812120101089506725772310945817),(1542,7748752016770491319457928652120096),(1543,208915396960301),(1544,1819489987478298665),(1545,14021128836867210903612),(1546,812120101421584151194838286344),(1547,11806208973589243494431),(1548,99135754568056224505602065),(1549,1711563578450255917),(1550,89464347826474012186419205),(1551,17281748935912820717339926705188536328),(1552,968378385771577503),(1553,14610325770565971460142),(1554,115457101795695840645996606),(1555,14093884494345342009403),(1556,767558489734897463723427094553),(1557,1148550411030372511),(1558,140754603065407),(1559,63473212942076378570752009616767696940),(1560,972895730502393991),(1561,1785012996067018162277865350152212),(1562,314470018906806646048475709472),(1563,12986944728738331893789),(1564,130869466852459754039721992),(1565,6247259475838393785629326526677008),(1566,1148550411030372524),(1567,17281748995341499385625023305551626248),(1568,114861087431616193333002276),(1569,1878058225392558125),(1570,128452537793668148296753200),(1571,99135754527523827993346053),(1572,15237582629114894598206),(1573,4169432588901849530433),(1574,77380144655278989489987729),(1575,129660541032845124865015816),(1576,59487456041162078251922754660907933734),(1577,9445602261634254364733),(1578,1400689309610598431),(1579,140203907670238),(1580,38386973864503724363710496),(1581,38386973855494324206436383),(1582,2941239),(1583,1153061707238965407),(1584,1824027674583752780),(1585,1785005566613209172068741805162504),(1586,1783495277937418316),(1587,89765140462371964467937312),(1588,14093884496544365264951),(1589,122609975935006),(1590,1445725307293909054),(1591,129659360333134167904780296),(1592,93996048654502607250948104),(1593,1148536114828992671),(1594,1657386792259289136),(1595,999917878961954963),(1596,132504104681649),(1597,1967626490880917445407372778569736),(1598,981902929958609095),(1599,2393485284176568275008928950386710),(1600,8560262142083443769477),(1601,208914457788507),(1602,32644391623271515160969248),(1603,14056711751131564736544),(1604,8560262138234951237764),(1605,8560329690579020873862),(1606,8560262142083645120710),(1607,9445881515601102094542),(1608,943345977416598017031763976233),(1609,314472437348885818448208920608),(1610,1720444884563640414),(1611,1148550411701723343),(1612,7140220300586809573380627290947616),(1613,693273021061321329719944331271),(1614,1603338648525840457),(1615,93696104744499372198453273),(1616,122060287959111),(1617,93695551342177711003418671),(1618,421967249968927848407219898209318868238340),(1619,108203214755541699263078479),(1620,140203706351847),(1621,208915397443649),(1622,122608969900183),(1623,1085486270942552248),(1624,12986944728737324933137),(1625,77379554490087314904653984),(1626,38387564223371075929210960),(1627,229256362598460),(1628,210564664926268),(1629,1035950524204638342),(1630,4686004481607575519280),(1631,14021128839615989973057),(1632,1148550411634352305),(1633,1035941177416278153),(1634,123709487833241),(1635,1950091627355996180),(1636,2393564521407059343750801901477910),(1637,572010484895834141),(1638,4686004472810878517277),(1639,8523292079547011481697),(1640,1148550411701649592),(1641,140202632290463),(1642,111225344855152483302244369),(1643,711654505246302225),(1644,108203214796074095909396553),(1645,14093884491596093440062),(1646,7969822190145161560199),(1647,2495028564418346339810553052266518),(1648,2393564522011669832017054236147734),(1649,279807093454708266962828656657),(1650,140754602672223),(1651,140200686108767),(1652,7047228258187421138973),(1653,140202632290494),(1654,130857454854241),(1655,106389051190802268360810527),(1656,1720444882952839230),(1657,9408920467959230898345),(1658,9445818464098685952049),(1659,8486358059002946240680),(1660,77380661272213188444094647),(1661,77380661272213188645421239),(1662,1842020078028251140),(1663,465525885967551004076928298734546093023236),(1664,693273021577870709375000322068),(1665,19608344260406572436277187413438677014),(1666,77378373745327715944472721),(1667,103669742931986839857840166),(1668,314473646385435442613838397520),(1669,77380661294719091550183581),(1670,124523196739434889154707464),(1671,77380144848956865694474416),(1672,314473646569911890550188392486),(1673,1603343596999467044),(1674,35666890756857810747916310),(1675,34155733419280881347199001),(1676,9445818456959444656288),(1677,77380144799411771564171424),(1678,103366404595866019574505497),(1679,1387141674337493012),(1680,62126769504297),(1681,8302034753247350628512),(1682,106389051208817216625811481),(1683,84628054252200188375670806),(1684,693275741697858329887904022548),(1685,2393564521407059343750799619760150),(1686,77380144799411771899830473),(1687,31435687178094369956986900),(1688,9445881514501254660255),(1689,9445881516149314142367),(1690,77379554490087314904318097),(1691,2924853),(1692,118761685901462),(1693,1013416029299327124),(1694,123709487833238),(1695,93696104730988573316292630),(1696,11437512784544503423001),(1697,55616823417928518548480145),(1698,2393485284176568275008928950255638),(1699,7969862720892540469396),(1700,106389051217826615440695321),(1701,1040449725181534344),(1702,127558449897625),(1703,572019281995767863),(1704,11437553347727475335193),(1705,77380661308242536426627217),(1706,122060287959175),(1707,104465886945430),(1708,1040449724912943272),(1709,118761685573767),(1710,1148541614534877319),(1711,127008090169479),(1712,693273021061321329719944331281),(1713,14093884482798926438455),(1714,1720444884228038750),(1715,1387144423384997908),(1716,106389641527148872540037137),(1717,58337607600936672474423449),(1718,96718751334932021088870425),(1719,77380661308244735987212496),(1720,11437553347728146620438),(1721,111225344864159681416273961),(1722,314470019017617729175188652064),(1723,849265253923603832262216835094),(1724,77380661380308926490812592),(1725,8560118009301034106919),(1726,106389051208817217095589913),(1727,96717644530288698296041503),(1728,72846340934460285912645768),(1729,70126220762173494038659208),(1730,65289410679070554162667655),(1731,1040432681274646678),(1732,7416419872882147139734),(1733,8782563163660058518645181904060447),(1734,11806353092076257083417),(1735,8744801644813093511366),(1736,1153061707239055519),(1737,3456776136164562210913729242144154887009648644),(1738,4685909879623967498278),(1739,1144046262788145329),(1740,591805464962424588981524570308),(1741,1837528577726980174),(1742,38386715538020300621275180),(1743,59488916131983744046680402108340305926),(1744,1153040265353027753),(1745,123709689569481),(1746,1022566885453503855081363529753),(1747,8523409192380991725769),(1748,84628054252199638619856918),(1749,106389051217824415410806801),(1750,8302034750497363517593),(1751,1878051625906880557),(1752,631421964071222995437049077910),(1753,7748727257968783139535257269100566),(1754,36875816589983237328338973),(1755,1040435979876753577),(1756,255044967753976253774043537433),(1757,2292169806060655839924442538180616),(1758,1603343596731031593),(1759,100615985504319),(1760,96716463925156082222358557),(1761,633883637721715633571730022553),(1762,1153061705090981983),(1763,10469187605),(1764,14094316844858177626215),(1765,34155733486843122967609376),(1766,693273020434010430175254290440),(1767,8523359642336575668358),(1768,15680808885093716000848),(1769,70124486732196270763475077),(1770,1148524020133732502),(1771,140202833592479),(1772,17114734823),(1773,1153049063056670873),(1774,520009949623907065356184682592640187359264),(1775,77380661308244735987212448),(1776,633902075796053850299794063534),(1777,633898146196754211053176610961),(1778,9445602261633180606513),(1779,93393873249063318258499606),(1780,8486475169636828758163),(1781,2576168111189339567431426643779657),(1782,108203214782563847118708809),(1783,693273021577830176428195479560),(1784,846786653651262990050518048787),(1785,279805884528888644085706129433),(1786,103366958002694580072947734),(1787,13134590744419268927561),(1788,255041944922841821394422251542),(1789,10847144917140509089798),(1790,1144031963700273247),(1791,114861087454136391298416676),(1792,711654512695975969),(1793,1080973868241920017),(1794,1040432130579177622),(1795,77380144799411770892746909),(1796,13577312602188096593959),(1797,1153061707440464031),(1798,2576168111189302646918382388240409),(1799,38385793119740826197819414),(1800,14093884494345342246999),(1801,846786653540582525608260788249),(1802,38386900045993434027507756),(1803,36876406755174912853737520),(1804,693273021577870709375000322056),(1805,12986944728738331992096),(1806,240187571441019956135555612716),(1807,123709488029855),(1808,14563328024),(1809,30829305680793252013326340),(1810,2393485283571957786742675004956694),(1811,14093884494344268292127),(1812,3137833),(1813,1040449723704877209),(1814,1376293),(1815,7416419876731041906841),(1816,1396163717401862169),(1817,10920940896786848227336),(1818,93696104915640006732079145),(1819,767553956484439344097144332313),(1820,140203706032318),(1821,65289927187891973176590483),(1822,10957937993564757090345),(1823,129660541032844575377661974),(1824,4685936896273862230057),(1825,812120101642945084477869203524),(1826,77379554481080115716956305),(1827,31434285171501022612627464),(1828,1022566885453503851782761398297),(1829,846789373845037587407613386777),(1830,55616823422432118175875205),(1831,846786653651262990050518294547),(1832,15100870713),(1833,3800258986957171122180),(1834,27203708975713965023117358),(1835,96717644530288698027540505),(1836,1153061707440382111),(1837,999917328065290399),(1838,732891938021731965830582009881),(1839,34156250045217882449068076),(1840,96716463898127886113308693),(1841,292187098568775816061250773030),(1842,2576158206762072593187684531757081),(1843,77682892722613245707739286),(1844,487303957653347351237809649368680003321860),(1845,38387453524891685003911241),(1846,13245334264205521248321),(1847,103366958043230825345523763),(1848,695755551375809803273168797718),(1849,314465182982266339488331915289),(1850,1387141674337452073),(1851,421967249968927848407219898209318868262916),(1852,17531453733450004876681220),(1853,27203708975691972105781252),(1854,1967626490880917485955164668297233),(1855,115457101795695841048797263),(1856,7708197094129817304850264232083460),(1857,89464347867014655639887880),(1858,7140220300586809573379527779024904),(1859,812120101089506725772176728089),(1860,143617668984422448746939432964),(1861,1787976886391980036),(1862,208914457813083),(1863,123323420617480157860134944),(1864,25502253115),(1865,114851937765476545377714220),(1866,77378373722804219242872991),(1867,30829748429675369062522886),(1868,1819524072808636460),(1869,77380144857966263972266129),(1870,108203399286036679835312166),(1871,7748766872050815147554488925798438),(1872,29319882571375023732670508),(1873,6937351636592926365221033232228383),(1874,14647106637931078631428),(1875,108203214755541699262930991),(1876,8782575531877776878563667732742185),(1877,64987179224159200287596694),(1878,13577312602189103489072),(1879,208915397091373),(1880,1013431426824650909),(1881,123709890871453),(1882,732891937394506634678811959313),(1883,6288121451133017772724770960719894),(1884,208914457526331),(1885,77380661164111953577451680),(1886,11363487114169940156436),(1887,1387144423116480532),(1888,30829748465705265861550086),(1889,562177046109288823100797604014889240289362),(1890,106115691372716),(1891,869295895434592406),(1892,89464347826477860678443013),(1893,65138175644225916512769857740842532870),(1894,13577312604388730724423),(1895,402913099889454758756618906105834362699782),(1896,1153061707239137463),(1897,886400735498763035595321565225),(1898,5608458752491461615640),(1899,111225344855152482161532969),(1900,1819489987813892140),(1901,1947346557761733558664032065798188),(1902,77380144655275139924230303),(1903,9445818460806795624559),(1904,1153061707239252167),(1905,9408852893623251181725),(1906,1603340847884345380),(1907,59488916131983744046680402108340305943),(1908,208914457788481),(1909,1387176309222211620),(1910,222105711386670),(1911,846786653429897554816993255431),(1912,725163654659670032),(1913,65288783422205408773832849),(1914,77380144848953015792959657),(1915,693273020434023940974270619655),(1916,84628054391824971097939993),(1917,105015642783903),(1918,9445881510102470025350),(1919,77380661380308926557716655),(1920,1387144423116521517),(1921,51513548157273643755862782641738768390),(1922,77379554359467531004354719),(1923,72846082535910472508768413),(1924,72846082535910471569236125),(1925,886400735609443500039457923119),(1926,8560118009301235474598),(1927,76775681952659249403863214),(1928,77378373749830215053598877),(1929,68010047175525681025196180),(1930,9372026980913873535142),(1931,1040449175090028713),(1932,1153045213155360937),(1933,1148541613527990441),(1934,160630559239959010684460686724348699263001),(1935,1085495068646375608),(1936,1085491219751436457),(1937,140203236122793),(1938,8560262141533687447684),(1939,574474001590606477027607625881),(1940,3023169),(1941,574473699433001609407595872390),(1942,13613989894462047125536),(1943,30829305680793252013350916),(1944,132506252026009),(1945,15237542090120239046726),(1946,140750978621593),(1947,633902378027490718115350053021),(1948,693273021061321325871452291079),(1949,1044962114592628775),(1950,13208440776058034905161),(1951,2576138397908276708162469263695894),(1952,14020074997303655014449),(1953,222855504085979456873701720068),(1954,8523359642337515217030),(1955,824253301151490198),(1956,35969122225274466014298144),(1957,93392766444406249623830548),(1958,217895582867718631255785521172),(1959,1148519072331563174),(1960,208914793332801),(1961,21103786602893413379338831127438868488),(1962,4648867771589668954142),(1963,19647369056666438735020036),(1964,38386973855493774786396215),(1965,77378373745326615426228381),(1966,5192893615759762727196541350101168),(1967,1153048512696877225),(1968,126456051982423),(1969,140200014766233),(1970,9445818460805654773935),(1971,77380661164109753547464857),(1972,77378373727307819205763225),(1973,1328615222764298316),(1974,633902377990588222768340721833),(1975,70124486732195721007906981),(1976,574474001701291445070431912105),(1977,31133160660864922755940356),(1978,77380661380305077797118109),(1979,210564664926300),(1980,2292179711696147481845634343305264),(1981,19647369106213181461676036),(1982,106389641527148872540086289),(1983,70125113957525223174865041),(1984,127005875314838),(1985,21103786617750205598338230519790690377),(1986,9445746397715199426713),(1987,32644834516263870939865092),(1988,106691540755986326418128904),(1989,77380144848956864083656849),(1990,11274756121),(1991,127558851879009),(1992,1080995317645164711),(1993,8892375605649040023718),(1994,93392766444402401131790344),(1995,19608019702233996458672811654976446471),(1996,1044962120431755399),(1997,1022576860198437436877838204966),(1998,70124818805116444597387433),(1999,1265544484398333972),(2000,6510967947954319809606425891831828),(2001,63473212966842433391064714097604436012),(2002,100616857968793),(2003,67102135271650004401569934),(2004,828762948294140054),(2005,7969817686545936883848),(2006,2398351474449486757892),(2007,693273020434064477219409018887),(2008,9445746396615687774361),(2009,1819516376227225649),(2010,11363464596172407414825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2351709,get4 s2351709 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2351709 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9c1ec89f50681 0xa601484cc84fb 0x3e4a266c5771b4d 0x12f440f4da78cf6) (w 0x2b3e3348ace9f27 0x37da708c70d1c21 0x1da47054df78ce2 0xcbe38a832e9c17)) (q (w 0x2f4a717c3931c5d 0x1c3c6b84bd38e2a 0x36261c98d889ae3 0x35f268cc76b1a31) (w 0x14f47094d7d8ae2 0x37b63888dec9c27 0x32f26cac36d1b29 0x19947364cbd8e16))) (q (q (w 0x2676385899c9cdb 0x38d271bc3771c6d 0xdbc7204e358e26 0x3b4e3898ed29c83) (w 0x36f2725c5711c95 0x1c2c73f4dbd8cca 0x28361c28a0c9cff 0x294a783c2171e0d)) (q (w 0x1c547774a538ece 0x3dd63b58f749ddf 0x3d9a785c7131e15 0x172c7be4f67871a) (w 0x18061b786009efb 0x2dea707c36d1c1d 0xdbc51d4b7b8e22 0x38f61b78e3c9477)))) (q (q (q (w 0x3632357c70f0d5d 0x80c6e14d8d86f6 0x3db61c08f6c9b87 0x33ca7b8c6811ee1) (w 0x1c2c7cd4cf3863e 0x340e3888d029f37 0x3992531c37114c5 0xdd47394e6586ea)) (q (w 0x398e3348e629ce7 0x3a7a4d8c3731361 0x19ac6f54e9f8e16 0x60e0fe81829bd7) (w 0x3e1a781c0031e05 0x15bc2194f878cd2 0x2a6e3358a9a8867 0x3e5a577c71515dd))) (q (q (w 0xdb413e4f978e2a 0xaae11682aa84fb 0x32426f9c6711be5 0xe1c50e4c918cda) (w 0x1ad61b686b4943b 0x2aa79bc7671e6d 0x1c2c7d140ab83a6 0x33fe2b98cfe83a7)) (q (w 0x37b26c9c7131b25 0xde46904ded8cce 0x38d61b78e349a43 0x1d2529c38114a5) (w 0x3ac0cf407583f6 0x370e1c68dc2833f 0x3c0a732c70f1cc9 0xdbc1554f038e2a))))) (q (q (q (q (w 0x37be0388dee8557 0x256a7d1c5890e45 0x235a7dbc6770cde 0x376a7dcc3930712) (w 0x36643744ddb8726 0x3eee77284450d1a 0x3ef651c8b470555 0x54a7dfcc5d0c95)) (q (w 0x1e4c3d34fc183ce 0x3f1611583429f87 0x109a2f4c5e91965 0x1c145664fa19f42) (w 0x3c7608187151e3a 0x3f1e17c82ef0fc5 0x3d3a7e4cb1b1ae1 0x267c0a94fcb84ae))) (q (q (w 0x3dc7a58342933f 0x30345ad4f4b8656 0x14fc07b899e981b 0x15562aa8152933f) (w 0x3afc1a382331075 0x209651688249077 0x10aa75fc96d02a5 0x209a7d9c4271f66)) (q (w 0x14c4f54fcd89c2 0x8e27a2c67f1e8a 0x3f3e1478025057a 0xa821f9c29907e5) (w 0x142436c4fd185aa 0x197623a865c8a13 0x360a7e9ca030859 0x341ad8efb046a)))) (q (q (q (w 0xa827eac1310256 0x1a442844fd78572 0x290a284ce110952 0x2c9a1d9c3b30782) (w 0x1544451853d1bee 0x1a4619483408783 0x26ac2a780c313f1 0x14c425340c3930e)) (q (w 0x3f6e29f8e229fb3 0x392c3f28f3b13f1 0x147e28f84b09e77 0x1f942a883e91fb5) (w 0x40c38a89871b4a 0xd1c152842c9fb7 0x26ac79d43b7876e 0x3cee2e18103130e))) (q (q (w 0x3f761eb81db14c5 0x3d0a35ac8830d69 0x123e247848d088e 0x27e445184e31845) (w 0x25fa271c70d0a9e 0x209a611c05d08b6 0xf7443f40398072 0x33fc29e8e11109e)) (q (w 0x170c2b8870d09fe 0x213e3bc8eca904f 0x69c04c81810019 0x4047d740998342) (w 0x21fe0808c228343 0x27e42a882d112ed 0x36ca271c70d09c6 0x153a611c1030ae2)))))) (q (q (q (q (q (w 0x1f947ed8db38082 0x9fa765c9870206 0x2d1c4098e619cc2 0xbf40ab87ad0f5e) (w 0x19d433989409e87 0x29563868a549f5f 0xf646b88d770ff2 0x26ac2714d778b86)) (q (w 0x7c46b044e3930e 0x3a1e33b8e869ac3 0x10b421383d31821 0x3f7e29584b09fb7) (w 0x3d0e03886771e85 0x15442a985c10071 0xd5608183548073 0x398640a87d71cc1))) (q (q (w 0x218c58f854b0c3d 0xbf47a18e611066 0x19dc038850f03ea 0x12ac25685fe9e87) (w 0x1cfc34986da8bff 0x1cfe1ee83d30842 0x3a27f0c53d0aa1 0x228a3cec7750f3a)) (q (w 0x393a086c77d021a 0x14fc2a84e4f8a7e 0x2b22089c79d0226 0x27c2564c3e9047a) (w 0x361a4f8c50f05fa 0x31a1c3c3870236 0x4445ed40ad815a 0x8b442f8e74818f)))) (q (q (q (w 0x384073878097b7 0x3f9653983469fc7 0x39d21d9cfe30765 0xc9c73a49f593ea) (w 0xd1c195881e9fc7 0x1e3e3c781529fcf 0x28b44c389a30681 0x3fa60a987a90f4e)) (q (w 0x38c41b88e3f0ff9 0x2bd44d34e3f821e 0x22027f5c3eb021e 0xc9c1b6810f15ea) (w 0x2bd60818b109103 0x3a8e4c589871d45 0x106e14d829d0835 0x244a052c0a50191))) (q (q (w 0xa7420a4fed86de 0x307450944158536 0x3b9443787d71642 0xc9c334822d1f0e) (w 0x2ccc5094c1d8486 0x2b1a7c3c0e31b52 0x2c844c38e750e0e 0x2772563c86f10ca)) (q (w 0xd8c1b2823b01e2 0x3e1c4c389a29fdf 0x3e1e77c80fd0f4e 0x2bda7f8c2c70609) (w 0x23627f9ca5f0ef6 0x5627facf8d15fe 0xee40718f9f9f3e 0x20c6418848c9fef))))) (q (q (q (q (w 0x2b341a987031f7d 0x3c7678e87071f7f 0x297a7fccd37068d 0xa40644ffb8486) (w 0x8bc224863c8053 0x297a7fec675045f 0x261c51c854f108e 0x175c7f5484788b2)) (q (w 0x3ffe07e8fe89fd7 0x116478ec1031e39 0x6fc71850018486 0x2d765ae8dee837f) (w 0x79c1bf822d1fed 0x2504336893e9fef 0x19ac49a4fb79f6e 0x300a801c937125a))) (q (q (w 0x1b1c71c4c038702 0x401e3838df4a00b 0x40062b987152001 0x4002804c3210529) (w 0xf346e250018cde 0x23d40f488e29b8b 0x16962d28620a017 0xb9c215500d8a0e)) (q (w 0x403e3468ee48857 0x22364d0888d14a9 0x10aa52ac3eb021e 0x7b445d442b87ba) (w 0x3741a348bb91a2 0x4046727879c91a3 0x3b0e54986ff1d85 0x2a6e6f586ff1535)))) (q (q (q (w 0x3b626f5c2431f35 0x3e6e216842705f2 0x4322d2c50b0b49 0x20da086c8a3020e) (w 0x3f9e1168e751fce 0x404e03484491765 0x2dc280ac06519f9 0x117c4e0501780ca)) (q (w 0x207c50950198d4a 0x1d0416886b0903f 0x1c0c773854e8d63 0x2ee23a0cbb908b2) (w 0x73c220497792ee 0x186c2cf8bc0a037 0x141c254459f8c3e 0x407e3518e10a03b))) (q (q (w 0xf02810c0190f39 0x26ac4bb43c188aa 0x4247524977930e 0x200416786b29d4b) (w 0x1bca359cded14be 0x152c75b502385ca 0x40c693454b88a6 0x39406f87829a4f)) (q (w 0x3b0e4d58ec29d6f 0x3702812c1031ae1 0x37c4cf4dc18772 0x409e29284b0933f) (w 0x19c623451b8a36 0x40a60728780988f 0x40ae08084610a9d 0x39a26f8c53f1be1))))))) (q (q (q (q (q (q (w 0x1932734c459178a 0x193651c8a850696 0x17403387031cd1 0x40b607e8e191bea) (w 0x40be07e81d102ad 0x2d4a75ac2ff1d69 0xf042a74b53863a 0x40c6069879c8783)) (q (w 0xece50983b31ce9 0x39a2819cc1d12b9 0x215c734c9871472 0x2aa430f805d00ce) (w 0x40d622c87110ade 0x9fa7a1cf431679 0x1dee17e8f3d0ef6 0x25fa7a1c56f1e85))) (q (q (w 0x40de080805b08c2 0x3fbc42383cd1515 0x1bc7c4861e9517 0x33bc6c588629f13) (w 0x14447c44d8b83c6 0x30ba7c4c1f705f6 0x17f25adcb5b0e56 0xbc46088e990652)) (q (w 0x26ac2158b5aa073 0x215c2238455102a 0x187c5528aa910c6 0x236a5adc5c30cea) (w 0x284281dc56f0ae2 0x20dc3bb4a11947a 0x28f62eb8a548eef 0x39c04b8063003d)))) (q (q (q (w 0xcfa00fc2330892 0x1f1411987db075e 0x444780824d1c46 0x2c845658bd306a2) (w 0x18e1b683271636 0xffc3b386b70ead 0xebe5a6843a849b 0x1a0623586810cbd)) (q (w 0x159a52ac3bb0811 0xd6c3ac4bd38b02 0x40f62bc85e50e46 0x13d432886830d8d) (w 0x35543ac8755081e 0x17943b087230ac2 0x16e43a3440f8af2 0x19461b08565079a))) (q (q (w 0x295281fc2171a45 0x2f5252ac1db07be 0x410609a8bd5870a 0x16da821c67d0cb1) (w 0x3943be45b7870a 0xec05b8b2702a2 0x260c6f8861f09be 0x29044f6803b836a)) (q (w 0x22dc46387b10f86 0x345433088b91166 0x1c944cd88ef0e8a 0x3f40ee8ccb0e1a) (w 0xfd44818dfd129a 0x2f541e683ff07f6 0x2de4a2838506ca 0x266c68a803b118d))))) (q (q (q (q (w 0x1ec43e18a4113da 0x22cc45b81dd0cc2 0x1d1448188ef1172 0xfec1fe83f5199a) (w 0x1c9438685c3079a 0x1647c681568077 0x3dcc4a4846513d6 0x260c30f845309b2)) (q (w 0x22dc3d88a4113da 0x1cd20dac8b91166 0xf0c34d898315a6 0x33b44a48b791ee6) (w 0x6d45ef872d0d42 0x266c68a8903118e 0x2b840e781fd0426 0x39407180df11de))) (q (q (w 0x1db42db89c50ada 0x1c9438685c3070a 0x169c1e28abc836b 0xeba822c1e909b3) (w 0x31e21d7c251063e 0x3fa41d6843b0756 0x4ec06c83af1f1a 0x23bc57081cf03fa)) (q (w 0xd8c02881b5208a 0x25142e187250076 0x27141c280b701e2 0x3663b685b70ada) (w 0x17fc11184511811 0xebc52981bb15b6 0x1afc028847919ee 0x3b4471c8b890d7a)))) (q (q (q (w 0x3644a68dd907fe 0x16244e28947016e 0x16dc0b9856d0afa 0x11ec49783850eda) (w 0x1b2c0bc40d98d06 0x6d614d84ab0a4a 0x3a221d5c5c90c39 0x16843ce45ff847a)) (q (w 0x1d0a604c77d164e 0x2c844d588ab1e82 0xc9c1a0827d0fd2 0x3b7213ec70f0e4a) (w 0x71c4a34e898ee2 0xc044a58f311dbb 0x7ac405889f0852 0x287431050458772))) (q (q (w 0x12c2823c93b0a22 0x3c940de81b70b32 0x23c7028235036a 0x411c2c48e2f1b12) (w 0x71c2d388a913da 0x1cf434283150b66 0x4847a389470316 0x20344c981c6836b)) (q (w 0x6d44a583010852 0x251c04a890303de 0x333447741b58772 0x1c2c7d581f9036f) (w 0x170c0908e051292 0x24bc0fb861e837b 0x14444bb8bd510ae 0x23c044893b118e)))))) (q (q (q (q (q (w 0x38144a485c3037a 0x37a400641bd8242 0x10a6041808f00f2 0x15942b385f708ed) (w 0x23bc0da83648b67 0x8040fc892f118e 0x25142148fab137e 0x38144a38389037a)) (q (w 0x4846ab41bd8242 0x36241e681b49b13 0x231c4df892f1376 0x7e41c488ef0402) (w 0x25320dac1211f56 0xe240da89bb93ca 0x18240de41b58242 0x3cc439b8cf1128e))) (q (q (w 0x21dc4a58993116a 0x1c941dd82b510e6 0x25341e6823b14be 0x27943e98367125e) (w 0x10a449d894517aa 0x38144a481b5011e 0x252a0dac3890242 0x253454a875f1136)) (q (w 0x21dc44288b51416 0xf343918a5f1472 0xd944a2823b0512 0x46c6f4894906ce) (w 0x3449d88c7070e 0x20c047808900f2 0x6f60da89030712 0x372a144c68519a1)))) (q (q (q (w 0x24ec50e83878b4e 0x297c50c889a8853 0x103c10d8945118e 0x25241c48429128e) (w 0x23bc1dd893b039e 0xd9c11d82551522 0x24bc0de816b02da 0xe24144894b1baa)) (q (w 0x8c472f44299c0a 0x25ec43b8d131bda 0x1c9c2a988451092 0x1a3c39a8eb90dfe) (w 0x2a12304c4590e22 0x287622c88471792 0x227c4328c9d0c11 0x25243198a1d0c13))) (q (q (w 0x1d8469089131e2e 0x2a1c4a2893b0ce2 0x27f250ec1430692 0x36262d88cd1935a) (w 0xb9404483930519 0x89476b86e11226 0x3004689823b0906 0x2e3c44f8a3914be)) (q (w 0x231c338868f114a 0x2374453888b1136 0x2d8c23a4e058ae6 0x197c1b386b90aba) (w 0x2ef41a94b638cb6 0xc9c06f80e50bfe 0x91c6884e2f86e2 0x97a688c70f07d2))))) (q (q (q (q (w 0x97e32d865900aa 0x11da6a8c70f1aa1 0xd40ac4f259aaa 0x7c40ed88bea08f) (w 0x23fc0ec88c2917f 0x1b449d41d9917e 0x38c7ff406d918e 0x2bdc163827e917f)) (q (w 0x32ca7ffc22d00e2 0x34d2824c5770bc6 0x1aa43a34d358bc6 0x19ac72147478b8e) (w 0x4be097800c9c87 0x4c0a94137826e 0x118478e504b82ae 0x282278ec7150492))) (q (q (w 0x7d417883bd06fe 0x413618d80ce9413 0x31fe1b68ed918fd 0x25ec43a82670c75) (w 0x1a8c20b88b11166 0x99e34786331aca 0x44a7dac3c31f69 0xbbc28b4113a022)) (q (w 0x8246f142ed85da 0xf643928e169bc7 0x2f0e2858bc29c2f 0x27ca808c5c31535) (w 0x24bc28783b905fa 0x25346ec8dd51296 0xf342e281d71996 0xe2c6c3891306ca)))) (q (q (q (w 0x50c71089c50ada 0x202a827c587128e 0x170c7d04c499892 0x2c044a683b903de) (w 0x240c5ea8f63125e 0x161c7108947209e 0xd941e68d870286 0x210c76e4fa18716)) (q (w 0x2d1c4558b391296 0x253475e87ef1642 0x2f547b1892f1602 0x361c48983670476) (w 0x25276ec38b1f42 0x1bec663504f8772 0xf140e38ccd1156 0x34844a546fb8b96))) (q (q (w 0x41466ec892f198f 0xf1443050539baa 0x3944421894b20ab 0x414c4a686fb128e) (w 0x3e841168edd1206 0x9744898a9111de 0xd941b38d87079a 0x27f237dc0dd0716)) (q (w 0x3b761e2834514ca 0x348454a819b125d 0x19e44a5838b129a 0x18ea7d0c67f1226) (w 0x3b744528705171e 0x1c9434783c516d6 0x251c827892e9dbb 0x8b476e8fa0a09f)))))))) (q (q (q (q (q (q (q (w 0x19e433f894b1226 0x2a4447780dd0cc6 0x3b72829c6fb024a 0x413a76ec22d0ce6) (w 0x3b744a588430eda 0x413e6ec8cc69dbb 0x244c76e894d152a 0xac82987231b06)) (q (w 0x240c548800d11de 0x49408d815d02b6 0xe2c06e86fb0242 0x1d3c6db891282b7) (w 0x1c8c54a8ca91a42 0x25346ec894b1f42 0x160478b415d8716 0x23ba37dc15d0b12))) (q (q (w 0x10f42d38edd969a 0x37541ff8bb102c2 0x348436c892f110e 0x1a845d1822d0d1e) (w 0x251c28787171952 0x1bec48986770b0e 0x252c0a1815d138a 0x3e861c5894d1bb2)) (q (w 0x66c4978b011b15 0x190c1a481211206 0x244a6c5c9130ada 0x375449750539a42) (w 0x362c82cd05320af 0x143c37d8fa10e3a 0x161c4e28e21128e 0x25346ec894b02ba)))) (q (q (q (w 0x231a0aec38b0286 0x73c0f0816500fe 0x28441f687dc8df7 0x261c4d5810d0e5a) (w 0x187c42c885712f6 0x143c2e1870d0df6 0x2440b2410d801e 0x332c4778661041e)) (q (w 0x2f5412e8903021a 0xa6c14e82a306ce 0x5740ad838b1d8e 0x24ec33c894b0cc6) (w 0x19fc489822d0cfa 0x251c0a18e210ada 0x3df446340918b0e 0x30c47788570cc2))) (q (q (w 0xd7c1fa83fb1996 0x19e44a5856d0716 0x5742c389470b86 0x240c07881431c42) (w 0x1fd2061c0910242 0x10f41b1825b169a 0x251c04881610186 0xe2c2b685810b0e)) (q (w 0x19e433e815d0e7a 0x845a681a68123 0x46c0b78869001a 0x265c6a3820f0b36) (w 0x170c287856f0fea 0x1a3c33e893b0e7a 0x57439286791296 0x2a44a2815b008e))))) (q (q (q (q (w 0x86048867f0716 0x10f447781891d89 0x218408d83ad078a 0x28d47288d3b1e26) (w 0xe2c0488021128e 0x244c33c894b02b6 0x3df2010c92f0cfe 0x1fc4638bb71656)) (q (w 0x15bc3fa820f02de 0x46c4a28903001a 0x1cf40948121024a 0x24ec4a5850f0d1e) (w 0x2edc2d38b9c808f 0x5a46a3821911de 0x251c347850f008e 0x24bc010871d0ede))) (q (q (w 0x198c0ae815b0716 0x19fc48986791296 0x244c690867d1276 0x8633c867f1296) (w 0x2f0c24983b51d41 0x19cc4fe8733034a 0x22d448989931116 0x2f7c26b89eb1162)) (q (w 0x2e8c3648b750d1e 0x1c343928ced0d42 0x4a409089451bfa 0x1b34010873d0716) (w 0x83c1ac404782ba 0x24bc1728bb71d8e 0x348433984fb145e 0x1a843648413079a)))) (q (q (q (w 0x841c58ced06ca 0x3e04489870d0d9a 0x246023815d0e7a 0x244054c25b06cd) (w 0x3252048c38b008e 0x71c44f89ab1f1e 0x1c34010809111de 0x2f4a048c15d0b86)) (q (w 0x11c0488945199e 0x38ac4a240478716 0xeec6908d891226 0x3534789892f1206) (w 0xe2c02389470b0e 0x11e010815d02b6 0x23ba048c5871085 0x2c041e681f915ca))) (q (q (w 0x4840da87d302d2 0x24bc1dd80951206 0x1c94010815b0b6e 0x252c048894702ba) (w 0x2bda061c38b008e 0x3bc43eb816500ae 0x2f7c5728f891172 0x8ec1e6822d0cea)) (q (w 0x33b45b183650d42 0x15b4392802102b6 0x50c71085c3138a 0x16246c38aff1226) (w 0x251c1dd80950186 0xe2c023894b0122 0x33a4477402182ba 0x3b1c18c8f6906ca)))))) (q (q (q (q (q (w 0x2a4010892f0eda 0x30c71085c30e1a 0x2444a3815d0286 0x861c580471296) (w 0x252054c76d15c1 0x56e497810d8776 0x240c66588ef0152 0x15b4010812102c2)) (q (w 0x252c04889470186 0x861c5815d008e 0x153c56a88b70b61 0x2fec35940478b8a) (w 0x199c3198c9d1a2a 0x25ec43b8857008e 0x153c4228849130e 0x251c22c85c503c6))) (q (q (w 0x50c2b68587138a 0x48448180f10d9a 0x252409489450e22 0xf3463340478042) (w 0x1d7c1168ba104fe 0x77c17d8bad129a 0x1fc49d866f118e 0x127c4898b0100ae)) (q (w 0x844a48a7902de 0x4844818129128a 0x2a4420e811b001a 0x11c1dd812511de) (w 0x15bc54540c38716 0xa243918b010f76 0x171404a894d0ebe 0x30c0e78211128e)))) (q (q (q (w 0xe2c47780470776 0x251436680211292 0x107409089030252 0x169c2b789ee808f) (w 0x9fa061c1d50b8a 0x57617d806f18ce 0x86c03f809b2099 0x251c0ae88c70a6a)) (q (w 0x2e841e68a310186 0x2c0433187bb045a 0x1b3414487231226 0x4940068129128a) (w 0x7541dc841d0236 0x1d7c0908903008e 0x279c61b407f8716 0x27144a384590b8a))) (q (q (w 0x50c03f856d0b0e 0x251407880211292 0x11c09089030252 0x22e440a8dc080ff) (w 0x251c7988e510b62 0x1fc4a683df012a 0x4a44a280470772 0x1e1a023c1211206)) (q (w 0x8fc5dd86ad02ee 0x194c32589c1193a 0x39d43f487ef1472 0x1fe31983c50e4a) (w 0x1c1c7298d070aad 0xf3476282a300fe 0x18cc1168cf7031a 0x244c44483c51132))))) (q (q (q (q (w 0x394410e88ef0cc6 0xe2c7838d4d1e62 0x34007871101e2 0x24bc3b6811b024a) (w 0x11c06c893b08b2 0x25142eb80211292 0x1fe09089030252 0x26e1c5820f0151)) (q (w 0x1fc4a3856f0831 0x4a44a285d70e4a 0x36449d81211206 0x11c497809b11de) (w 0x22645298cf680ff 0x3fba054c3ff1112 0x2a451a85c50ade 0xe2c03f894d07fe))) (q (q (w 0x4a44a280211292 0x24ec3b681211206 0x11c497809b01b2 0x170c544894c808f) (w 0x39d45208e6e80ff 0x25dc4b887e91166 0x15bc3888f63129a 0x36fc1dd826515fe)) (q (w 0x1fa061c0211292 0x30e061807f8716 0xff47d283190881 0x30c497876d0406) (w 0x144468640c38716 0x8ec4638b7b00de 0xffc05483610432 0x26c4778ccb129a)))) (q (q (q (w 0x1164023838b0eda 0x844a4866f0ade 0x58606189030b8a 0x2c041dd81e31515) (w 0x240c2e28161125e 0x25241c582650186 0xd92061c56f0042 0x240a0b0c0470716)) (q (w 0x2f8a03fc5c500fe 0xaec06780c90402 0x231c044829702f2 0x215a064c4fd0a22) (w 0x844a4861f108e 0x944064807f0ade 0x1a14023836704aa 0x3261c580c31226))) (q (q (w 0x23bc4818d43118d 0x5960f781e303ee 0x3d1c4a680951205 0x320bbc38b112e) (w 0x7bc0b288ef1c9a 0xc540644165839e 0x9541dd817702ca 0x244c1c5804706ce)) (q (w 0x332c4a640c38186 0x2f541ff88ef1206 0x584061892f0136 0x2e1204dc0470ade) (w 0x30e1c585871e62 0x6d40fc8d8504c1 0x254666890311de 0xd9c4a683cd05b2))))))) (q (q (q (q (q (q (w 0x1c8c1dd875f16de 0x24ec4e287bb01b2 0x50c388807f0136 0x251c36689490716) (w 0x1fe01080470186 0x2514010838b16fd 0x26e0a1807f1c42 0x16dc4a6815b1205)) (q (w 0x26c3428289036a 0x30c4a3807f1c42 0x841c58143008e 0x954013802c808f) (w 0x1d442b283670852 0x5ac010872316de 0x10a2013c38b037a 0x2544a680270d12))) (q (q (w 0x26b454940278776 0x253439285cb038e 0x9c49789bd1baa 0x11c4a580211292) (w 0x4112013c1bd04ca 0x2e5c1ef87431356 0x844a4870b0e4a 0x3c6c214407f808e)) (q (w 0x23bc463807f129a 0x251c51a82110436 0xe2c0de816d004e 0x1ca43938692804f) (w 0x26e690892e80ff 0x11c4a5802720b1 0x16e42eb8b088193 0x56e336826681b3)))) (q (q (q (w 0x2524385894b1226 0x3244a680d9008e 0x240a013c021004e 0x26c01380c997aa) (w 0x9c48181b51226 0x215a013c0471296 0x26e67785c516f6 0x8ec04d8f631205)) (q (w 0x40444a6850f0cd6 0x15b401089491c42 0x11c4a58143138a 0x3660138587128e) (w 0x1f1425f82fd0e81 0x5c66c87790f06 0x2ee472187030a7a 0x2a844458037020e))) (q (q (w 0x2aa43f589871472 0x26c42b885b10ba 0x240c67785c503c6 0xe2c1a480d913c2) (w 0x143c22c87110cd6 0x25247109011129a 0x15b4023894b0042 0x161c4a38143138a)) (q (w 0x40444a69057004e 0x161c4e28e21128e 0x25240a180270ada 0x9e023894b0042) (w 0x844a4856f13b9 0x25142e2823b01e2 0x9c09089030252 0x2d445d182608137))))) (q (q (q (q (w 0xe2c4a68a951e6a 0x9c49781250042 0x2b045ef40d99276 0x26c33280d9172e) (w 0x251438880471296 0x844a480270252 0xa143f0409b8476 0x28d43b78d4d0882)) (q (w 0xe2c1af809b128e 0x26e49780270042 0x244c0de82350519 0x175c20b826705ca) (w 0xe0c762894d0d1e 0x161c6a6866306c6 0x240c023894b0716 0x46c092800d0242))) (q (q (w 0x9c09489450e22 0x26c49780211292 0x40441c1894c81b3 0x4a44a28143138a) (w 0xb941078b8a820f 0x1a3c666841711de 0xd8c1c183cd129a 0x252c1c587230cc6)) (q (w 0x844a48711008e 0x251c2e2809b125e 0x240c094894501b2 0x41a0b0c0270242) (w 0x844a481610ada 0x24bc01380471296 0x26e06c89470136 0x50c49d89c5093d)))) (q (q (q (w 0x5862b79010820f 0x71c477820f020e 0x2e5c5ef88b11326 0x3644a3809b152a) (w 0x844a4838b125e 0x4a44a280471296 0x9c08d8125001a 0x154437f8caa8137)) (q (w 0xf444c989870d26 0x27cc42c885707b6 0x171418085150c3e 0x3660f18d150776) (w 0x23bc2d38cdf0831 0x3c406c88c7041a 0x2bb206cc1e30b8a 0x23bc2d181071ee6))) (q (q (w 0x1bfc29f8419157a 0x1c4468a85c5001e 0x33bc287810682cb 0x261c2d3885711de) (w 0xeec0b285511992 0x3640f185c50e22 0x78c38880f10626 0x25ec1728a7a81b3)) (q (w 0x312c60082970c22 0x1a247958445005e 0x19943478d211226 0x15bc49d80850c66) (w 0x25241c580d90ada 0x2514023894b0042 0x3409089030252 0x26c013811b024a)))))) (q (q (q (q (q (w 0x253478d8912805f 0x3661dd8d891a42 0x28e42ab8bc91bd9 0x41e22c8711130e) (w 0x8c408dce5f0db1 0x327465f863b0906 0x1c9c0838865110a 0x2dac75c87610dfe)) (q (w 0x18cc3478e05129a 0x49633583bb1b12 0x36240928a1d1299 0x251c1dd80d91276) (w 0x2514481809b005e 0x9c07881290242 0x844a480471296 0x18cc30440218716))) (q (q (w 0x32dc3d440278cce 0x28e46fa902d0dfe 0xeec6908027130e 0xdec38886670ae6) (w 0xbe01088dd0692 0x1a841dd8a85004d 0x240c20885ed0eb6 0x8446e8573005e)) (q (w 0xbe22c86670ec2 0x23742b98ce71fdd 0x24bc1ff83850042 0x8bc729402f805e) (w 0x1fa44328e831cea 0x11e33386330f9a 0x261c5428bc90a9d 0x325c46a82948137)))) (q (q (q (w 0x8543428389019a 0x23bc48983210a6a 0x36a402b807100da 0x1e9c72c89031c32) (w 0x199c2b9847b0136 0x1d84017894b08b2 0x26e01088dd06f6 0x87c43d806d16b1)) (q (w 0x2a452f80e3039e 0x2e24783823b11de 0x11ec04d892f070a 0x190c01088dd0ae6) (w 0xbe3b0802f1296 0x32746fa85910d65 0x136c4bd89871472 0x55c41887a90f4e))) (q (q (w 0x199c319857312fe 0x3964481409b88b2 0x8446e802f01fa 0x1d8472c402f8ec2) (w 0x3665a6843c8153 0x24bc1c28121842e 0x3e1c4a588ef1a42 0x1d5c2dc86b70d86)) (q (w 0x29c3b088dd0eb2 0x49601080a91206 0x1adc29a831b0de1 0x5744a588c70cf2) (w 0x24bc1dd8d2103b6 0x23741e683ff1462 0x19d405387610042 0x4940548903045a))))) (q (q (q (q (w 0x244c01088dd0ae6 0x11ec01789491e2e 0xe14828402f8a86 0x244c010858b0e46) (w 0x84c47741259e2e 0x24bc1c2819a82cb 0x49433c894b1a42 0x150c23d8f171226)) (q (w 0x348478b8912824b 0x4943af8a951296 0x150c23d873d1292 0x17451c8d9e824b) (w 0xdec1dd8831004e 0x1c4433386330ae6 0x12a43e38cfd08b2 0x111c2e085bb0fbe))) (q (q (w 0x348459b90350892 0x252c0fa868f0a1e 0x15cc1a4875f152a 0x18cc39e802111ba) (w 0x240a0bbc4590cce 0x16e42e287590822 0x24bc28781f5206a 0xe241448f6d1296)) (q (w 0x251c46e83491226 0x842a1847b0b16 0xe1449741798c86 0x1b343458f430e46) (w 0xdf413284590c86 0x2374319866702f2 0x162c4a3812502ee 0x842a1847b005e)))) (q (q (q (w 0x6361c283628313 0x23741b480f10135 0x24bc0fa873d0042 0x8ec2088189031a) (w 0xdf44c08ff31206 0x11640bb817900e2 0x251c09286330cce 0xbe01088dd005e)) (q (w 0x261c4d5822f104d 0x40443198047158e 0x3dc3338aa90a0e 0x170c22c807112fe) (w 0x3fcc1bf857303ea 0x2a2c1c4891300e2 0x15cc0fa837b0776 0x26e2e1802111ba))) (q (q (w 0x2dc7f780f10075 0x26c49783850eda 0x15cc2a190111296 0x25342e1802111ba) (w 0x77461c403b805e 0x25c448188b901fa 0x170c38683cd07fa 0xe6464e8a1a8137)) (q (w 0x3ed4381853d05a2 0x27e43a284551cea 0x26ac2a789a30aa2 0x1f34516897b130e) (w 0x8ec0788af70f9e 0xe1404d836306ca 0x1c942e1870d0ae6 0x19d401088dd00e2))))))))) (q (q (q (q (q (q (q (q (w 0x40e474c8c348137 0x13fc67688030d42 0x2af45ad86790b3a 0xeec504899b1296) (w 0x26c49781f51a42 0x3e340388675045a 0x11ec78b87251226 0x8446e85730a86)) (q (w 0xec4a485c30e1a 0x282a01dc02f129a 0xb94481827f1c52 0x10f45c583cd07fa) (w 0xeb41e288ef042e 0x26e053822d10c2 0x325205bc1f11395 0x1ba431686a10b72))) (q (q (w 0x7fc05b88c70a6a 0x16c4346859b1206 0x26ac4088bdb176a 0x2d1c516897b1326) (w 0x29c38687cf0f9a 0x496690894b0776 0x22945908b8f17b5 0x1bcc3468cab1156)) (q (w 0xb9417d88c70a6a 0x8b4053812504fe 0x34844a583bb0e4a 0x34844a586790ed6) (w 0x3fdc477412591ba 0x2bda092c8dd024a 0x8ec07183c51fca 0x3c1c4218b6311de)))) (q (q (q (w 0x1dbc04d894b0cf2 0x8b4092892f070a 0xbc4a6857308f6 0x29c01088dd00e2) (w 0x49633a803b128e 0x302c77286a119e9 0x20bc3298ded04fe 0x1fa43f78a39168e)) (q (w 0x38c1e2894b068e 0x1c42b9822d0136 0x23bc22c8675014e 0x2524017894d11ba) (w 0x251c3b78385024a 0x252a0bbc0210076 0x1dbc0bb8f070136 0x251c017894d070a))) (q (q (w 0x8446e80710076 0x19d43bd409b8cea 0x14f42e68bb882ef 0x111c3c186ad0952) (w 0x2b3c1178bc51bda 0x1f344bd89871472 0x18cc33a85730f9e 0x6265e28fac82f3)) (q (w 0x394c59089871cea 0x3b94224886f10ca 0x18cc33a857316ee 0x8fc122822d08b2) (w 0x6220c6c0711fe6 0x25ec56a8047045e 0x37b443988791472 0x63434686ef0d42))))) (q (q (q (q (w 0xb9417d88c70a6a 0x1dac0bc8e8304fe 0x91411f81771296 0x29c038822d1fe6) (w 0x26c49786330cea 0x8446e81251292 0xec4a3802f129a 0xe2433f8d82808f)) (q (w 0x2e5c34282928137 0x18cc4ee8d030476 0x4964a484590cce 0x1b41bd81f102ad) (w 0xc7c190892f118e 0x3cf4736892e82ef 0x5e63b5894b0ede 0x9c49783ad1e09))) (q (q (w 0x2e5c79e8a851cda 0x252422c86671296 0x6261058e88804f 0x17342e989b90b55) (w 0x32745da854f1bea 0x2c844bd899315aa 0x15cc43d887310f2 0xeec22c86670c66)) (q (w 0x9418a8efa831b 0x63452f823b06c6 0x5e40138189125e 0x251c01088dd0ae6) (w 0x55a013c9490712 0x5e61bd8a7d0e7e 0x24bc3b7831d1d29 0x144c463820902f2)))) (q (q (q (w 0x1e0c02e81799ea6 0x37d437f8df70952 0x221456a88b5178a 0x21dc2e687a710ca) (w 0x340c79f8a8510f2 0x1a144a58b971e7a 0x150c0078adb004e 0x251c01088dd0ae6)) (q (w 0x1164333863301e2 0x1a1414a419b9292 0x340c11c8b97062a 0x11448185d7024a) (w 0x66c00682550262 0x2524319866708b2 0x253401088dd0ae6 0x244c1c4803b005e))) (q (q (w 0x11ec78b80f1008e 0x11602389130a86 0x22d42e6866702f1 0x1bfc2eb890310ee) (w 0x3cf443c8ad51bea 0x49601088dd0ae6 0x494033805d0f05 0x2f146fa8df70952)) (q (w 0x1e9c432888515aa 0x3cfc54288790b9a 0x252c5cb8f3d1a06 0x18cc01088dd0ae6) (w 0x4964a484590cce 0x342eb80271205 0xd9c11d825513ba 0x23742b981250d0a)))))) (q (q (q (q (q (w 0x25241c489470042 0x25c42e98d9a804f 0x1e0c0bcccab176a 0x21dc0078993116a) (w 0x95452f800d10e6 0x1c941dd83cd0476 0x624497836506ce 0x14220cdc3890e1a)) (q (w 0x311c54d87830ba6 0x21dc57c8885116a 0x2e5c79e88791472 0x3f4481819b1296) (w 0x116401380f70202 0x1147c089490cce 0x253401088dd0ae6 0x244c01d8947005e))) (q (q (w 0xeec0bc4027808e 0x21dc4c988b50e4a 0xf3411d8a5f10e6 0x2f541b28367125e) (w 0x1161c4870d0256 0x5dc0bccfcf0dd5 0x8ec35081778f4e 0x340c423876b0d0a)) (q (w 0x3f42eb812513ba 0x18cc22c80451206 0x23742b9847b0c86 0x251c017894d0042) (w 0x11c48983890076 0x150c78b4045804e 0x21e457c8c468337 0x49479e8cfd034f)))) (q (q (q (w 0x8446e85731296 0x4964a484590cce 0x15cc67e81a71dcd 0x1f2c22c86670c66) (w 0x291c0c48902834f 0x21e40c68ad5125e 0x211c0bb4189928e 0xd9c09589030bae)) (q (w 0x297c6f6823b0d42 0x1dac34281a70312 0x25243338045024a 0x244c1c480270336) (w 0x1c3401d8947008e 0xd242b9802f129a 0x9e23d802111ba 0x6fa017c5791e41))) (q (q (w 0x26e46fa403b864e 0x1ea43d38a2d130e 0xdec2b980e31f82 0x11e3428a36808b) (w 0x1d7c092c6831f45 0x38d462e8ffa82ef 0x6361dd84248313 0x1164287856f0fd5)) (q (w 0x69e25e84888337 0x71a0dac4e11435 0x16e465041bd94ca 0x77e2768476837f) (w 0x8261c8876d0249 0x185a10cc2e5145d 0x3cb43ca422f8b92 0x96e5f28a1a848b))))) (q (q (q (q (w 0x191a12ec3e3184d 0x320a133c64908c6 0x217c24042858b3a 0xa361198a2d12f6) (w 0xc9c3f48fbd0fdd 0x1dbc1c78f188577 0xd661e6899c8637 0x18aa1c1c20b170d)) (q (w 0x26cc36d4399898a 0x1a3c33286a30e4a 0xc040f8842c87db 0x104e2bc856087f7) (w 0xeec6a244258bca 0x11f431c4429864e 0x11f666c8a1a88c7 0x197c32c82dd0d91))) (q (q (w 0x12263368dea8907 0x2c6c43b88b91d3d 0xc9c69f44bf8ff6 0xf0c1188eea898b) (w 0x17746aa4509834a 0x16ae10e89d28b23 0x182637a86ff0aa5 0x18e63b885351c89)) (q (w 0x1de2325c0fb1621 0x177c291466181be 0x1d8431584ef0c62 0x1d842f446fb8b06) (w 0x16bc2d6894d0962 0x1dc05645e98b06 0x19f42348c8c80ef 0x264c1d08e74815b)))) (q (q (q (w 0x7dc4e543a1945a 0x3c0c7b58e4e8e7f 0x18cc3348bfa8e83 0x3e341168f4a8ea3) (w 0x1c44734477981be 0x2d9a3bdc06700ba 0x2d2413f437586ea 0x1f4e2d186208f2b)) (q (w 0xaf46f047e18a0e 0x2d7a3fac29b0562 0xc9c5ae48278486 0x2b0c5998156908f) (w 0xc2c5a6485b8206 0x17f61dd85fc90bf 0x21a62e084ff0fd5 0x1741248fc302ad))) (q (q (w 0x225e3808b6a9113 0x194c59088a7067e 0x23563478d1310de 0x15824c0c2e50885) (w 0x158a4d9c65909f2 0x55a4dcc4f509f2 0x322a4dec05d007a 0x2d2457b49cb9f32)) (q (w 0x11c457949d380e2 0x38c1e2834693c3 0x27ce1da85fe93cf 0xc0a232c4e108c9) (w 0x1e043f381011dee 0x109c1648a430fb6 0x7e40cf4a11885a 0xefc0f5842c833f))))))) (q (q (q (q (q (q (w 0x28762ee856483d7 0x147628e876b0c51 0xd12517c57517cd 0x194c59088a7112e) (w 0xd163478d1310de 0x18cc5678243147d 0x112415d48978cd2 0x1c4c1938e75112e)) (q (w 0x79c0718ae8912f 0x1d0a51bc32706da 0x26ac6048a0109ce 0x202c00c80e1007a) (w 0x17f45748d450b52 0xdb45418b69084e 0x28dc3878725064e 0x269a51bc3bf07b2))) (q (q (w 0x2ffa51fc3d706da 0x40f45d34a478eca 0x1d641ad856494a7 0x29ee2e18c5886b7) (w 0x120c25584f10159 0x25b45174a7da086 0x26bc2a7496d8c3e 0x26be08189871c92)) (q (w 0x2a0e1f68b9f1979 0xf3439a89ad1339 0xb942218441075a 0x2a0e392868f1506) (w 0x59a544c6a11a61 0xb8c05a40ed81da 0x2a2e59481ea82cf 0x25ca54dc3df1531)))) (q (q (q (w 0x1d5a560c7251eee 0xeec65c4ac795ce 0x30a573c7251402 0x39b430240918122) (w 0x2bb617082a08187 0x2004632872b1525 0xda2395c8211036 0x32400c6490476)) (q (w 0x21d4591481b825a 0x11ac64748219636 0x1d842f2856108ce 0x11ac53e4af38aee) (w 0x2a7e0ed8a9e9603 0x3d7a584c1350ac9 0xb045764b23871e 0x2bb61d286f30de2))) (q (q (w 0x1ba6374830d0d95 0x28e45c784631381 0x118e319889f114a 0x33b2594c7631da1) (w 0xff42204b2b8cf2 0x19946004b498646 0x17fa5aec68f16b7 0x29247b44b5f865a)) (q (w 0x15f44f14a49841e 0x2dde7c78bde96cf 0x22ca374c6e90de5 0x1c3c3a188b91042) (w 0x2dee28786d89043 0x3c3213cc76d04f1 0x1cac1334b7f8536 0x2e1651c89ab0e57))))) (q (q (q (q (w 0x2d341e486bb1615 0x2236386888c8d77 0x2df65be830d1699 0x1b825cfcb0303fa) (w 0x26d25d0c67705ea 0x40c4464bad8ce2 0x217c58a4bbb8b86 0x154140485f9716)) (q (w 0x2d7a140c6590cb6 0x10041a8834d0546 0x19f43914b5f879a 0x13ec0b34bc98b06) (w 0x19c02e877c82cf 0x212e2bf884a97a7 0x31a25eac4ed1309 0x16044d44bdb87b2))) (q (q (w 0x2f8e1588fca9353 0x29d24b3c9671435 0x77430f4be58246 0x114c3234be78b96) (w 0x354a5fdc7030ac2 0x28426a4bff8a62 0x1ac43a24c09889a 0x171c27f86168d63)) (q (w 0x309e2eb8ac09817 0x3a6a61ac4730acd 0x2c9a61bc3230ee2 0x170c35689651d16) (w 0x311e2df8a1a92cb 0x352262cca190db1 0x2eac74f4c678b96 0xf6c72a4bab99b6)))) (q (q (q (w 0x7d460b8e57085a 0x96e177825a98d3 0x2d243ec4ff10f9 0x1c9426c42df85be) (w 0xea61d48fd089b3 0x304e4bd89931825 0x1a3c33886d9110e 0x328617086c89907)) (q (w 0x174c74c84c11005 0x32543a187350e6e 0x2c844d588ab1c22 0x32de392870d0fd2) (w 0x26fa330c0e50cc1 0x1c346ee49bf8246 0x170c30f89ab130e 0xe941598fd09973))) (q (q (w 0x159c24c8cc28567 0x149c03b44999a72 0x237c07188f080ef 0x32f60f78db48a4f) (w 0x112429e8c0512c9 0x327431e8bb90a9e 0x22cc4bd8a4110ea 0x18cc2e1870b1162)) (q (w 0x30163338e6b08b2 0x14f44b284490915 0x37b42a78c9d007a 0x30143338a5f1772) (w 0x22c44bd85c308b2 0x22cc43a8aa11482 0x122e2b689c50c66 0x259604483932011)))))) (q (q (q (q (q (w 0x19fc2c485811e4d 0x32fe09a8d86980b 0x3d5a661c0170895 0x1df2664c0f301f2) (w 0x1dfa665c0f301f2 0x2f2a3bfc3db07a2 0xbe41f94b5596aa 0xdfc5aa4ccf85de)) (q (w 0x336e0f1824496ab 0x1cec16484b91435 0x2fc45f9842d084e 0x2fce10f8d3497e3) (w 0x2bd2674c0e31b99 0x8543974af586ee 0x187c2ce8e1c8e5f 0xd4a67ace1b0c36))) (q (q (w 0x3252683c3511bf6 0x26a2168ccf105a2 0xdbc60e49a98be2 0x34361bb9000983b) (w 0x164a023c38f008d 0x1c3c12e4d318afa 0x2596342896484bb 0x31a564c36f1591)) (q (w 0xde475e40c78e2a 0x34fe38890189a77 0x2da51ec70d1479 0x11c44d940b786fe) (w 0xace1598aec9367 0xaaa576c57115e9 0xa6c7ce42ab864e 0x350e1bb8dee95eb)))) (q (q (q (w 0x40ca6a4c36f1c8d 0x19d48094d5386de 0x349e1b88d269b07 0x3ffa01dc3710075) (w 0xddc3254d8586fa 0x2b625580ac86ef 0x21a2325c36f112d 0x15d459e486988aa)) (q (w 0x27d61bc89f4912f 0x26259ec0df1e95 0x1c4c326409983f6 0xebe1c083ae8c9b) (w 0x2a2a231c66708c5 0x1be45fd4a8b877e 0x2fee1bc8e608df3 0x3efa6c4c5711e75))) (q (q (w 0x15d44b64d8b8e22 0x216e1b8885a92db 0x1dea444c0ff1111 0x15242a5477b80e2) (w 0x152e5168fe68a93 0x18a176c2ed05ed 0x161425240638e2a 0x1b1c3ae42f7811e)) (q (w 0xc7c1c0828e9b3f 0x293e5278afa9b53 0x1ac2523ccc1148d 0x2f8444184a90b9a) (w 0x220e3b28a448d63 0x2f86393858f0e6d 0x16c62d88a031ad9 0x28e051869d09a9))))) (q (q (q (q (w 0x135619383710681 0x9da660c7251559 0xf144db42779082 0x26de093800c9083) (w 0x24203bc09f00ed 0x4c69740918716 0x2b0c13d82bb002e 0x18cc19382431c7a)) (q (w 0xe145704013845a 0x13841668eda9a5f 0x347471883530aa2 0x1c54193898b130e) (w 0x11942a844e18206 0x119608187151a3a 0x2e1e2f38399170d 0x2ce26dac31d1efd))) (q (q (w 0x36fe71e8b398486 0x294a637cc6f0fe1 0x2ba2529c7610af2 0x3c942b04dc186da) (w 0x3f541c48db69b9b 0x4f60048adb027a 0x3bca56dc2e5051d 0xc9c6e0421b8436)) (q (w 0x370633a8e329b6f 0x3232042c08501d9 0xaaa076c49d0992 0x1fdc5168a1301ca) (w 0xaae3fd8877168e 0x15cc4234dd586a6 0x160c3b08bfe908f 0x2e363368b8c97ff)))) (q (q (q (w 0x1662487c135121d 0x27e20c2c1850b5a 0x15fc5f24ddd8c8a 0x90c3898e6297cb) (w 0x374e0438dd29bc3 0x37ae12b8f7116c5 0x36a401287f50471 0x32e26d4c31f1712)) (q (w 0x37be3d387b110c6 0xe3618f838d0881 0x224235bc6b719d9 0xffc5634c399872) (w 0x38162f987589bf7 0x3eaa708c22b0f05 0xdb46bb4e1d8b12 0x370e7888dc29aef))) (q (q (w 0x3a8a2cfc7df0b3d 0x15fc03d4e298ade 0x1c44b7407b824e 0x40540ac41278aea) (w 0x1a6c642496f82a6 0x1f4a642c2f1077a 0x17042dd84a91782 0x38ae2b887d39d1e)) (q (w 0x1a7a441c52f1105 0xb42161c2c309a6 0xc040f542d18b86 0x354029800c83d7) (w 0x2ff2269c16d093e 0x2f0240eca43103a 0x30525e0c68f050a 0x170c739445588aa)))))))) (q (q (q (q (q (q (w 0x2d941a84bfd8ae2 0x2d9638a898b130e 0x2e4a60ac28b1de9 0x30546c04b9383fe) (w 0xec260ac4c9099e 0x30bc50d88b9102a 0xbc46438eae8763 0x27b465c43bd877a)) (q (w 0x8e2617c80b1026 0xa5414982b10056 0xae344802d0166 0xb60f783bf070d) (w 0xac642c86ff1575 0x2aee2dd853d13d1 0x275a3bdc77b10ad 0x169c69249d7813a))) (q (q (w 0x34968258f72990f 0x168c30b84b90e65 0x3f46f88d248973 0x34962e281dd1306) (w 0x1da4771885f1bf5 0x37ee34b8ba08ed3 0x3ce2719c59d12f1 0x12bc6474e4381fe)) (q (w 0x13e27b804e9c8b 0x8f458d87d704ed 0x101471b890484ef 0x19ec52344f7879a) (w 0x31c427b4a478a5e 0x13de1ff892300d6 0x1c2225ec4bd1631 0x42c3ce4b198036)))) (q (q (q (w 0x42e6a28019020a 0x34aa638c1f7084d 0x106438a810f0dfe 0x23bc2e289210b4e) (w 0x2c0a20cc9030042 0x8244a54b7d96fa 0x10dc05982949a57 0xe44015816f14fa)) (q (w 0x24ea104c6890412 0x32cc25844379a56 0x26962d785ad134a 0x2f2423583851915) (w 0x1dbc18d867d1abe 0xe3c5b34cb38b06 0x34ae2fc8cd296cf 0x9ec564806b0609))) (q (q (w 0x3904155839b055e 0xabe60e80131c7a 0x298402382d91fad 0x110c1d282b30936) (w 0xe3c18f89e30882 0x1e5a1cdc6830eda 0x283c38687978e4a 0x37f4375868d128a)) (q (w 0x25d4150840105c2 0xe961d683a5079a 0x38de6ba81f3118d 0xf3471b85c31289) (w 0x391e202894c9c6f 0x13da726c5c51205 0x248c4a7852701f6 0x39344648915120a))))) (q (q (q (q (w 0x3e346fe8dd907fe 0x22fc47744f79c02 0x380427b89451206 0x1bac3508e371c8e) (w 0x14cc1d283c90582 0x110c1d682b309fa 0xe6c7c686830882 0xace657857d0eda)) (q (w 0x240c46383771225 0x37f44908da50f4e 0xfd41fc83f7128a 0x13621bbcf8d079a) (w 0x231c47785c303e6 0x378449043a5928a 0x33dc4a486a107eb 0x25344898dd91c72))) (q (q (w 0xddc21e83c7074a 0xb941868c790646 0x1db41cd8f8d0566 0x2522159ccaf0afa) (w 0x40c3f28d890486 0x1fa473a43778b86 0x251419383ad06ee 0x313458888c6874b)) (q (w 0xddc1e689030f4e 0x170c081888d147a 0xf1e1218dd486ef 0xdde4a283a506ed) (w 0x231c1a9898d15d9 0x10fc4a483230486 0x1c54081876d0d6e 0x67404e88c6874b)))) (q (q (q (w 0x23bc0b88b1101ba 0x38fc3e087af02a6 0x240c3fe81dd0b8a 0xf344ba84051c62) (w 0x244c7c68683074a 0x1c5408183270736 0x2d342998efe813b 0x210458888ef118e)) (q (w 0x1fdc3fe8a2d0f5e 0x1adc4a4824306a6 0xddc4a6809d086a 0x248419381030e2a) (w 0x1a0c3b689451226 0xacc1c2839b1f1a 0x9fc7da8c3a813b 0x1ec43eb8b211622))) (q (q (w 0x6763468f8a82e3 0x27621b809d1295 0x1c2c1168669055d 0x1074157c243064e) (w 0xfde3f98732874b 0xfd21d2c3a51241 0x409c37943f585ca 0x38e42f786a107ea)) (q (w 0x1a0c3b68bd90eb2 0xaac71a43f58afa 0xf3449083f9864e 0x248227bc38507ea) (w 0x253427b868d183a 0xacc1c28f8d074a 0xe146ac89490736 0x274489839b0566)))))) (q (q (q (q (q (w 0x2764a584370736 0x33a2159c4350d75 0x31921d2c8411666 0x27449d4435977a) (w 0xaac6148902813b 0x251469587130486 0x3e346ec89131292 0x35644a242ab864e)) (q (w 0xabc4a644f79292 0x13dc7c6841d0556 0x1a0c489856d0b6e 0x16dc49082ab8ae2) (w 0x15b449d86830736 0x29ba04ec94b013a 0x2372293cfb514ca 0x360204ec437013a))) (q (q (w 0x14bc5288cbb0092 0x1aee6ec894c8093 0x18c40768d190092 0x25323e0c6830a5e) (w 0x251c68c87c10bca 0x27449d813f0eda 0x5cc4a3413f9296 0x252c04e8921070a)) (q (w 0x12c427c8afa8f83 0x14bc31885950d06 0x1f9668c85830eda 0x38c0f28c6f1081) (w 0x15c19188c711de 0x13242678d810de6 0x1a0c08187e50b5e 0x18c4193839b1f1a)))) (q (q (q (w 0x25142c1876d0a5e 0x1ba42678c7c8647 0xc8c8248cb301da 0x14bc68c86310b2a) (w 0x1a0c39e876d0b06 0x27446e87c1128e 0x24ec09f84371296 0x4fe62a8d50813b)) (q (w 0x38c1e283eb0075 0x85c10588ef1206 0xc8e4a38921129a 0xc8c49083771299) (w 0x24ec341876d013a 0x291c35b894686ef 0xe6e3418949129a 0x84c4a38aed118d))) (q (q (w 0x1fa442088ef042e 0xdda264c3270f4e 0xe6c39e83230556 0x13244c583530486) (w 0x3e3419381030e2a 0x248404e893b128a 0x1a341fa894c8557 0x3e3420e8c1d055e)) (q (w 0x13dc2be8caf0862 0x24ec15589210a86 0x322155c913013a 0x2432064c0f101fa) (w 0x170c2e281fd1da2 0x279c4d188ef0b72 0x1e9c51689871426 0x8b40e781530f52))))) (q (q (q (q (w 0xffc1268b0686ef 0xb445bc87fe849b 0x2f7c709899b1bde 0x9344a687250e1a) (w 0x268c73a8fb5075a 0x28b44c389ab05e6 0x171458887a90f4e 0x7f41098903118e)) (q (w 0x3241bb80e311de 0x244c4a28947045a 0x16dc0b9856d0afa 0x1db40e782ab070a) (w 0x27449d8f8d0d06 0x2c8426a8922849b 0x71c2d388ab14f6 0x73c07183c5128e))) (q (q (w 0xdde51e89028557 0x24841b888ef03fa 0x3dca155c2ab128a 0x15c4c1815101ca) (w 0x11c3d88a4101a2 0x1fd445c88b3001a 0xf347628a0b1ba6 0xebc68a899b1206)) (q (w 0x23bc06485c303fa 0x73c38689471292 0x278c2b6831f0636 0x36a412a87250e7a) (w 0x25143b6838f0d06 0x1baa064c76d16ce 0x1a7a12ac6f31e1e 0x149424d86e314ba)))) (q (q (q (w 0x36d41fe82228737 0x1a7c16087f50876 0xe6c37886cb0956 0xc6c064818b04aa) (w 0x1cf43b6838f13c6 0x3dc4341831f15ea 0x2d9c18f831b0556 0x1db41c789e30ada)) (q (w 0x1f411c80468193 0x10dc0644255800e 0x32649d824d013a 0x2d346ab81bb0445) (w 0x98c60183ff1da2 0x1f618d808d00fa 0x95465d84cb0941 0x11c15e8c3d0d3e))) (q (w 0x3f3c37882dd00fa 0x2d9c341831f0736 0xe3c6ec876d13c6 0x2d34702822280fb) (w 0x14cc4ba843b0a36 0x377 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289377796),(5,10470203527),(9,38387232159435558610198569),(15,1878041178734206981),(16,1499289),(17,7969822190145161576581),(18,8560118009301034123397),(19,12281634889),(20,515042602433362833698198765704),(21,571993587560524749860238327905),(22,4169401058205624705053),(23,1085491219684327593),(28,3813588059175547798050338205386086438236397572),(29,3210012724991398977556),(34,31133049917344035582976022),(35,1085473624411111560),(36,348489191426502555652731212554983773364384),(39,126457260597391),(47,732891938021731965830582026247),(49,1072086904839565727996389474344),(54,109960826658825),(57,21762140573662811898560516),(58,6383334645262242160775),(59,61964864567030738534408327),(61,7933005276386017091719),(62,631422266560837742183973134488),(63,554004883889045550),(64,8560262140434175893637),(66,65289410570969868984828037),(72,1085491217536589974),(73,900812294652559497),(74,572010483352567839),(76,66497856770734981748236422),(77,1040432130579267720),(78,106113610416200),(81,72845898136035275568423069),(82,4219246330294658328979492876386436),(83,15099961385),(84,140202833535135),(85,5801001902343641559859117187842065),(86,1040450275138724041),(87,72845455265533977341075596),(89,127006949040225),(91,11806208974137992618001),(97,572019281995808833),(98,58337681405931764137042065),(99,93694961005834405560000519),(100,8892199908082591531033),(106,7969822190145161552008),(107,127006949040254),(108,77378373754333815016521885),(109,111527244034444843116969992),(118,8560284664480096919750),(119,38084705520614419095715870),(131,1022615853110482839521607622678),(133,10779299433934358609316527681843013485578617552917),(134,69825498456095),(137,465525885967546052012436548276814153302020),(138,3456776133339891872641972057149234950594150404),(141,61146779985817827149719797685241200684),(143,28413003779752412666183705),(144,77379554359468630516023453),(146,1153054009248383129),(147,1967626492089585010609918291681300),(151,968374535333134468),(153,8191327264457543114887),(155,118209782145156),(158,4706091021029104417552505985089669),(159,572010482681241625),(173,4686004481607575781417),(174,17281444722055918590855415388765945873),(176,4685981958111478079561),(178,106113677795356),(179,131402243891334),(184,324019298660943964179275432464485212674083636392411144),(185,132506252288184),(187,1148550409621012633),(188,633898146676441597522306474150),(191,1270082716897075218),(193,477902285929774019376542097563),(194,1013431976647188637),(195,4503234731599910820776388678795406),(196,3800421132488084480041),(198,1441187619047669808),(205,279805582297442755326731616278),(206,77380144830925421465968749),(207,8191345248066774179987),(208,693273021577830168732083888135),(209,66498484090639526938230929),(210,208915397484589),(211,99135754550050072937701446),(217,4685981958111276548134),(218,28715308972093318854197292),(219,5755956173027752525886),(221,23386869870376683680897476947126551572170572832920),(222,169883070111773),(223,118761684983879),(227,208915732897821),(228,999917878961758355),(233,7748194942240954539450896461865004),(236,864777999537676313),(239,1035942826683719814),(245,11806425149669892136977),(260,42706601668623337501887766670485815393),(268,53499653522428949026373694),(269,68010047175517984041107601),(279,106389051208817216626221087),(290,18777576763039185704515063686598361120),(293,17531416839961858464342022),(294,8892199930622579900441),(295,49187399129987718734583325122975825926),(300,1044962121572753543),(301,4103490942106170471159012912400285994743898156),(302,1720444884026351671),(303,8781695141205104771240),(307,59489565169092874325779411905010057288),(308,107598382910840814178697225),(309,9445881511752878506183),(314,11437512786193770922015),(315,8782575543664582236356120462827556),(316,1085494518286393528),(318,314470924531246688846809063444),(320,8781695141205306163377),(321,1785012995462407642489164067422228),(322,208914457829467),(324,1148550410627645609),(326,15385071003411884965893),(332,220455974060076),(342,11363685274753574518829),(343,314470623701753339791605571609),(344,194069976997948),(345,633898146455076169986839355549),(346,572019281995726886),(347,9445800424966601416864),(349,1391668913397637124),(353,1941645),(360,14093884494344469798959),(361,1035927981732978822),(365,67102172214685994126139542),(367,927846537203146886),(372,1783457341564592145),(374,2271852729299684337516471925555249),(377,169328750559268),(379,70125999509340898131779737),(386,33852284393686771224117264),(391,1153061708514058399),(393,279805582297415733729370046486),(395,58337681405932864185557137),(397,123708548587689),(401,76773910808485053791395865),(407,11437373169657520111635),(418,508963386768523284),(422,11437260579666835849238),(423,1022574139377333904683198504998),(426,819741999438700567),(428,1720480069539733607),(429,77380661294731738014490807),(442,1785012995462370749001016648318984),(443,5829743132829244915767),(449,77379554463065167451660447),(451,34155733468820477248274461),(454,77380144655278988214927513),(460,77379554490087315038904480),(463,208914457788467),(464,1878051626175365161),(465,126941712344346214680379418),(466,26598434292054023278305288),(467,11806208971939439157273),(468,105015240130715),(469,106389051208812818512216095),(472,172882053494547083788801022523943590133792),(473,93089354370867974809821190),(475,96725429056284504185110548),(478,4501298318750255489056),(480,59157582688701210109642512751053160452),(483,292184981177487883302959521814),(502,572019281995726896),(504,38083524784862568542208030),(505,38083487868852574695555102),(507,36876222463391053631488020),(508,3800308533151081504793),(509,96718234826097957221376017),(512,106115691282591),(516,36876222287734175758221344),(517,9445881505701738938527),(519,9408875429215654576311),(521,123709958054086),(522,864796144030818462),(523,38387564223371075929227312),(524,5829873772953237913687),(525,1144019320927789214),(530,140202833797318),(532,35665710034615109809340438),(533,96718751334929821461717024),(537,279805582297442758076450619465),(538,314466089934835922396606816260),(539,106113140654152),(554,812120101421584155593287475208),(561,115154538245350163896475721),(562,465523227430424843768002736549743055544326),(566,8191327264457543311495),(574,487303957835889037671412652044490075652140),(576,1387139474911297541),(577,9372026980913873797318),(579,170982246285372),(580,124826276857168573564903465),(581,115762653687042517458673688),(583,446467747189851236042948206516780794970116),(585,2576168112700828905866535981408297),(588,8597218685024631701641),(591,65289410679057909577621637),(596,224306412503116),(604,114860939920710150283526221),(606,208915397189701),(607,93998668456996079970009126),(609,8560262140434176327816),(610,11437512784544503373846),(611,9445818464106941358256),(614,1040455223679312073),(617,534850852836352805511755931784),(618,1387141674270138388),(620,4685909895569033396253),(624,562162422714974528704696447196273924472857),(625,68623971425745345577512485867504189444),(626,124826276857160326758129737),(628,968384434159108228),(629,77379812753510446111588504),(631,9445746396616225054880),(644,1711537190775226413),(651,33853243727977340482420752),(653,132505782591689),(654,8892344075504718643407),(655,1013429776953213073),(657,1013429776953229513),(659,4501419915940530069545),(662,72845344589573134576918664),(667,1927591222076440596),(672,732891939128536606404528775175),(676,6288121451129217603842244748959794),(677,1032473427639546520990541750278),(679,12617996333166656798742),(682,1906764406486890619787100750528532),(684,7416352313389977116820),(692,8191327264457341788313),(712,1013430327178879111),(713,1040450275608436886),(715,4501419918139956019236),(719,67798660490777698969958584889693700125),(722,106389641527145573267013661),(725,77077323035185857238147225),(728,38386604799000266645168153),(729,69521204589664901790875782),(731,1085495068042207415),(744,63473212966842433390983633909940846623),(749,38084668604606074516504606),(756,8302030239198604402814),(766,2398355983548819996704),(767,17531453724441157293981700),(768,13208332659427186671657),(770,1612358493171146822),(772,12618126937555850543126),(796,8892344074404938391697),(800,1603343596730744868),(805,3800358080443899633705),(806,8376907544552654404374835960995895),(808,7748415323678461416582051009650798),(809,3481957),(810,140754602934335),(814,589329584920738304981307015302),(816,216055712751622),(832,1040449724912836774),(835,77380144857960215047700649),(840,1387141674538827796),(841,4169455102501000265774),(855,4686022490505372688431),(856,8276168942867644272325612404326476),(857,7261414632850921311462992053370953),(858,8275990679199755718158769405304887),(859,1148550411701772385),(861,16175128702),(871,905316444572688532),(879,111225344837137533896097839),(882,1148550411768570033),(892,886432171481282662989499785299),(893,1148541614803198112),(900,3320765255824928448516),(908,86867257516055),(917,285879038751120547468202317253386363802647161731645512),(918,14093884494344268242975),(919,77077913344508114605678737),(924,1711434934784729148),(927,96717644530287598515855377),(928,3813849398691900504691351204321550328303779859),(931,14093884491595690663998),(932,1445725306757038142),(936,7261974183562067064294937433808928),(948,631421963886624947013768446109),(954,213856219611140),(955,257512082308639522224418922528),(956,50778131442607107936034835),(957,7159948112750666827519010422333449),(958,218254266122244),(959,1751935993403244575),(960,222652312633348),(961,224851335888900),(962,14130642861308592717904),(963,124826092160020613624643610),(964,1878051626175365140),(965,8892402627796626415665),(966,9445602261634255134750),(967,217895582867781681650568708116),(968,11843318661460032880688),(969,124825944559043676800860182),(970,17281748935912820717339926705188552712),(971,4686004478858192470076),(972,3481873),(973,3514641),(974,1033125766064871882756),(975,3350805),(976,2629943),(977,106389641527148872808988745),(978,153387912511564),(981,3449113),(983,3514649),(984,3547417),(985,3219739),(988,3514653),(989,15637282888),(993,3547423),(995,3252519),(997,3350823),(1000,38387564173825981463207965),(1001,123323420617480157457473568),(1003,3547433),(1004,126035017979635242799349786),(1005,216057927548972),(1006,217707194990636),(1007,1783478785128718412),(1008,12986944725439058878496),(1009,224854020571180),(1013,240188780625143531241661005846),(1014,103367511405016790553796627),(1017,14056905430104797380628),(1020,3137847),(1023,33854018585804027250196524),(1024,7261573110636117258354211385303138),(1025,222657145061452),(1026,3252549),(1028,1967611635298214606485459403325471),(1034,3547457),(1035,767600205018230451037509443606),(1037,968361341193601156),(1038,24483404489123118176370692),(1039,6247170346573896524352104800862214),(1040,2576168110282645202702860428959782),(1041,3318087),(1042,15385071003411885137940),(1043,93696104915636708129972246),(1046,2576145825245727450618361171550216),(1047,3481929),(1048,17281748995341499459411999600389832712),(1050,1603340847951675433),(1051,15385052969222434914345),(1052,3210026235790281138196),(1053,93089686457302795749064710),(1054,762589200153330994805817376774),(1055,1878060425221521444),(1056,1387139474911371289),(1057,1085494518890561720),(1059,215423631798147191592265654292),(1061,999917328266616985),(1063,402911604467280789825864990475426308603908),(1066,732891938021731965830582009873),(1069,217903743264660553184804282376),(1071,77378373727311666556936337),(1072,62126433959977),(1075,106389641527148872540094481),(1076,29319698144468333557448726),(1077,9445602263833815277713),(1078,107899876279781799720288264),(1080,101167351193623),(1082,3449191),(1083,3481959),(1086,106389051190797869844267039),(1087,232759326963745275909612183559),(1088,28413003779752413337411615),(1089,77077913344504814795743385),(1092,19608202243916197124102777795615334407),(1093,3481969),(1094,314465182982266337839064473622),(1097,15237560108916392214578),(1098,1040442027190591623),(1099,2292152467645739166581436457361428),(1100,12685009052),(1101,1657386790178791441),(1102,7220795340050169375826743036067876),(1104,127558852329543),(1105,8052963399303364421297108674592772),(1110,9371765731442414837814),(1111,3320765255821304053764),(1117,5756068777312087449624),(1122,10957874945921974403120),(1128,1387190602873372708),(1130,508963386768687140),(1145,869283245211238428),(1159,1013428677844066463),(1165,18777130473263230519975806581998821396),(1200,8523404687681248616600),(1201,96716463916146683877253149),(1202,1085460430070161553),(1203,465523393725906136170621633382547324256300),(1204,732891938021772498227228360729),(1205,2892073),(1206,1967626488462807551766030767562774),(1207,8296198800915111033563157859868692),(1208,1720444884563509310),(1209,1720444882952577055),(1210,140200686117036),(1211,1022576859644949537476464681022),(1212,33854018585810625662386222),(1213,3416421),(1214,34156213174255431224787012),(1215,1906764406486890619787100750528520),(1216,9445602263833815285809),(1217,12618009843414641926169),(1218,1148536666665377990),(1219,3383639),(1220,2810185),(1221,3383607),(1222,2547993),(1223,2393542229418227824032738944663572),(1224,1720444883153903647),(1225,3416445),(1226,194071050813500),(1227,36876222431866958167867472),(1228,36876222431866958167867424),(1229,4501442454831938248736),(1230,1720444884228038718),(1231,292182262275129489590734495763),(1232,103670074928321627548999702),(1233,12617996333166656643094),(1234,633902377437145380805932220573),(1235,11437373172956122243103),(1236,120410952949913),(1237,3383679),(1238,3137917),(1239,8377209640305302768533059932708889),(1240,122113313990051685577596960),(1241,1044962121640239311),(1242,36876406957862187805933648),(1243,968358042658816132),(1244,1076479072627450006),(1245,828762947421651070),(1246,693273021061321333568704815111),(1247,65289927228437564365152392),(1248,13208400242012188368966),(1249,14563876936),(1250,14563213336),(1251,3121473),(1252,9445777919610364362792),(1253,8560329690579020873879),(1254,2292179711696774630600197338767377),(1255,3137889),(1256,14130642861308324216864),(1257,217899511876654900097744838678),(1258,3449141),(1259,72845455256526777952116878),(1260,1153061707239137439),(1261,1153061706769375391),(1262,31133308239327159508058134),(1263,2548021),(1264,1040455223477985487),(1265,1153040265353035945),(1266,1148519072331456662),(1267,1387139473971847193),(1268,2393564522011669832017055712854048),(1269,1044962120432017577),(1270,3514721),(1271,1967626492090138453476072975958048),(1272,18777313066952817363997812859194384416),(1273,18438148089152129175011332),(1274,2398355985747843350569),(1275,15827743316089871400992),(1276,945889557857576023181557948438),(1277,101167351906367),(1278,208915733028924),(1279,9408812373322373521543),(1280,1720444882952658999),(1281,3137857),(1282,869283249036443676),(1283,77379554359465331444269213),(1284,257520847020764166044382339080),(1286,1013416031312748701),(1287,106115691282558),(1288,1961803823414558309475158532894567278947666228599498883076),(1289,1387139474911469588),(1290,66498484090646673965162650),(1291,14130714927699797540944),(1292,3023207),(1293,3320765255823988736044),(1294,1013430327178879126),(1295,77380661164109754017243289),(1296,118210990096519),(1297,105563585773629),(1298,106389641527147772021833753),(1299,11806776492014082392096),(1300,1148536666664984729),(1301,105015844151461),(1302,3416373),(1303,693275741144415467583859531798),(1304,140200551833772),(1305,19647258430255639380131872),(1306,88520954478656),(1307,571992890495205405),(1308,3383655),(1309,62129319632937),(1310,4685869359321949069343),(1311,1396163717603188767),(1312,3449175),(1313,222105241501740),(1314,77380661308242536426627225),(1316,77380661164109754017226905),(1317,108203214782563847118676038),(1318,1144045712428294318),(1319,9445818464106941382853),(1320,77379554463061318557016224),(1321,1148545463429554359),(1322,38387896264742959069782041),(1323,93393873276085466114179094),(1324,85837312131222542831747084),(1325,84122774044702),(1327,1612345297286537254),(1328,72845197092194933510815880),(1329,26296534932603932728623129),(1330,3121461),(1331,4501442433938666790937),(1332,3121509),(1333,169882734526524),(1334,4501419918139955904532),(1336,125731532119097580047204360),(1337,2531625),(1338,65289410566464070132859025),(1339,29232887570074888927572314586964311839036055978040),(1340,65288783422205409042309253),(1341,38386973855494326018605088),(1342,76775645027646454818742470),(1343,4501491978482773000224),(1344,314464577670684702645296709670),(1345,77378373727299019958263911),(1346,1022571721747150195846537592854),(1347,12415582232),(1348,9445881507352080015471),(1349,32644391623269315600687121),(1350,77380661164111953577377937),(1351,707149264137011332),(1352,86321931657350),(1353,14093884496544566927454),(1354,17248010304),(1355,12416393256),(1356,38386789266442103520952352),(1357,38386789266441003740692511),(1358,7969822186295728988181),(1359,96718751334929821528743961),(1360,3449161),(1361,10920801285197929955353),(1362,2109610787560398836092709978243080),(1363,2109610786955935926285395525107720),(1364,2109610787560398836092710112460808),(1365,314473645684251975838515740710),(1366,208915397484636),(1367,900803498021822473),(1368,2140029502323630850052),(1369,3449129),(1370,3023145),(1371,111527244034444843116970020),(1372,314472437459624835183314337840),(1373,292183169117086185146678820896),(1374,36875816589985437895327776),(1375,36875816580976039080460320),(1376,4685981953163339948063),(1377,1387141674337493028),(1378,1603349094557614116),(1379,5192928280497533648345992797618320),(1380,11437553347727475466281),(1381,11437512786194240823334),(1382,1785067471473744751977227037753366),(1383,195719982514217),(1384,99135164195684672269000712),(1385,3121495),(1386,3514711),(1387,2810167),(1388,10920940896786848227366),(1389,8560118005452542083121),(1390,38386973693346595008200735),(1391,32644576212324836968988704),(1392,77380144655275690619568285),(1393,131953610039350),(1394,4501442438887274643485),(1395,572019281391788087),(1396,19647332235249631396888596),(1397,106389641527147772022104089),(1399,1906764406487333341657515841339414),(1400,196271013724220),(1401,1148549861476065481),(1403,10920801285197929955336),(1404,3514697),(1405,9445818464106941382860),(1406,1013430327178879174),(1407,11274821689),(1408,76775645027646454818857161),(1409,9445602261634255151261),(1410,986407080079646870),(1412,999917878961954975),(1413,9445818464106941120684),(1414,549700692219197856098387468438),(1415,131954817998920),(1417,534855084150508445653827526803),(1418,77378373745326616365760657),(1419,292173496603584994507925798944),(1420,3320765255824928448533),(1421,3547447),(1422,812122821504678280811744927752),(1423,99136086609449551411879961),(1424,3547445),(1425,1153048512696950953),(1426,114861087454136391298678852),(1427,217709342736460),(1428,140202632290487),(1429,132507124949089),(1430,7932964725840985636894),(1431,2548009),(1432,1148538865956675741),(1433,2531609),(1434,93392766444406249623814152),(1435,267426484172910318936398544964),(1436,10920981455023158779945),(1437,65289927187891423689253012),(1438,26599578017212039795253267),(1439,900799097895395409),(1440,1967621539120760303886273182072840),(1441,1860056471401119795),(1442,633898145016045481902046699677),(1443,3481897),(1444,633898145016018457555503407249),(1445,12986944728738331598873),(1446,106115557081245),(1447,104465954168855),(1448,1153061708312879287),(1449,58337681405931763667296401),(1450,2292130182306811347526169462489096),(1451,1153061707440439455),(1452,130869466744369514490789896),(1453,1603343596999467076),(1454,195720653889604),(1455,421982206481695940685358081150401856552964),(1456,86869942214751),(1457,596757225156464094129975386278),(1458,1022565072027804383796517068822),(1459,1153039715597295785),(1460,38386789266441003740880928),(1461,208915397484604),(1462,208923316404284),(1463,141299996352662),(1464,84628054252200188107096069),(1465,633893310382804295846452625564),(1466,1144046262788087982),(1467,14094357434429764018263),(1468,38387490413869084560539692),(1469,111225344864161882050404425),(1470,77380144655275689076056221),(1471,8560118009301436801190),(1472,886420685468218485570179760231),(1473,7969961814377993674887),(1474,37726427271556093034148098017327909141318514344008),(1475,77379554463065167250063519),(1476,1148524020201087142),(1477,77378373727311667630702749),(1478,111225861386506744732450857),(1479,3449189),(1480,36876074862416866459361321),(1481,77379554463061318959358109),(1482,77379554476576516559077533),(1483,131956831412335),(1484,8855401035659521876039),(1485,127558852092039),(1486,38387564223371075190915120),(1487,9445818439364708130973),(1488,111225344855139287552073769),(1489,131403989049519),(1490,13208400242012188368934),(1491,1148541614534877334),(1492,963870386419851397),(1493,63477898356985088577031112086896042078),(1494,36876406957862187000528969),(1495,77378373727311667563593878),(1496,1878060425221472292),(1497,812122821762973238486863740936),(1498,208915732856892),(1499,131951059410985),(1500,103366958029716727928602697),(1501,314466089676631048810945503257),(1502,1787959290313760772),(1503,14093884494344469831742),(1504,1837677562760536145),(1505,13577312605488242499661),(1506,12618036865012607426579),(1507,106389051208818866430148639),(1508,1153048513300996280),(1509,96718234826097957221507104),(1510,3023129),(1511,25993897505195122300600324),(1512,314472436869256960633098190880),(1513,1787969185918369801),(1514,1148536666665394383),(1515,108202698242201285109932073),(1516,1148536666665377993),(1517,14093884496544365289527),(1518,62871559003799304453365893),(1519,1720444884026662999),(1520,208913585365052),(1521,77077544224957612330131621),(1522,7933005262641651941521),(1523,106390158035979637335777305),(1524,1153061707843379407),(1525,7969961827575153287318),(1526,208913383784507),(1527,7748791630851748451635522859499567),(1528,63144820398664843545641654671634792480),(1529,77379554463065167384551569),(1530,108203214755541699262603271),(1531,13208400238713585934383),(1532,886400735277397600364078424137),(1533,1072087508490742223327675457544),(1534,4685909891719199383577),(1535,1148541613527785617),(1536,1603340847951962180),(1537,77380661164111953510400169),(1538,8523373144339364757657),(1539,8228216230858358964254),(1540,71334740861516989435453573),(1541,106390158035981836896297033),(1542,34897276695313964078160007704857853956362479173664),(1543,208915396960301),(1544,1819489987478298665),(1545,1878060425221275708),(1546,42540184500303976445697538473367904425),(1547,11806208973589243494431),(1548,99135754568056224505602065),(1549,1711563578450255917),(1550,59380540563497),(1551,17281748935912820717339926705188536328),(1552,968378385771577503),(1553,945889557857517472536567668761),(1554,115457101795695840645996606),(1555,4685981952063492775967),(1556,767558489734897463723427094553),(1557,1148550411030372511),(1558,140754603065407),(1559,97020982933966261701959712),(1560,972895730502393991),(1561,1785012996067018162277865350152212),(1562,1040450275608019079),(1563,8892402629996791210129),(1564,111526653738625687244423176),(1567,17281748995341499385625023305551626248),(1568,114861087431616193333002276),(1569,1878058225392558125),(1570,128452537793668148296753200),(1571,240189082487614001732624154655),(1572,11843381719552337100862),(1573,4169432588901849530433),(1575,129660541032845124865015816),(1576,59487456041162078251922754660907933734),(1577,9445602261634254364733),(1579,140203907670238),(1580,13245271212161739063376),(1581,38386973855494324206436383),(1582,2941239),(1583,1153061707238965407),(1584,1824027674583752780),(1585,1785005566613209172068741805162504),(1586,1783495277937418316),(1587,106390158035981836895903769),(1588,53171087447980973057232204014515642393),(1589,122609975935006),(1590,1445725307293909054),(1592,96717644530288698296041489),(1593,1148536114828992671),(1594,1657386792259289136),(1595,999917878961954963),(1597,1967626490880917445407372778569736),(1598,981902929958609095),(1599,8194385653371804626771605465694230),(1600,8560262142083443769477),(1601,4169459600602734035004),(1602,3394493674327682392096),(1603,12986944725439259844633),(1604,8560262138234951237764),(1605,8560329690579020873862),(1606,8560262142083645120710),(1607,9445881515601102094542),(1608,115154538258862062625939497),(1609,314472437348885818448208920608),(1610,1720444884563640414),(1611,1148550411701723343),(1612,7140220300586809573380627290947616),(1613,693273021061321329719944331271),(1614,1603338648525840457),(1615,93696104744499372198453273),(1616,1144046262788145343),(1617,93695551342177711003418671),(1618,421967249968927848407219898209318868238340),(1619,108203214755541699263078479),(1620,140203706351847),(1621,208915397443649),(1622,122608969900183),(1623,1085486270942552248),(1624,12986944728737324933137),(1625,1040455223410761921),(1626,38387564223371075929210960),(1627,93394205533668618101293100),(1628,1022644862607760086704482541600),(1630,4501442454831938150429),(1631,8523364137141049565343),(1632,208915733028956),(1633,1459208065542299657),(1634,123709487833241),(1635,16106659881),(1636,19647369056666439204921348),(1637,1787946096174227460),(1638,4686004472810878517277),(1639,311995044452680430796992290846),(1640,210565000470588),(1641,140202632290463),(1642,111225344855152483302244369),(1643,711654505246302225),(1644,108203214796074095909396553),(1645,18777576763039185704515063686598361119),(1646,7969822190145161560199),(1647,2495028564418346339810553052266518),(1648,2393564522011669832017054236147734),(1649,279807093454708266962828656657),(1650,140754602672223),(1651,140200686108767),(1653,140202632290494),(1654,130857454854241),(1655,106389051190802268360810527),(1656,1720444882952839230),(1657,1148544361770131625),(1658,7139648369266013069698183092076576),(1660,77380661272213188444094647),(1661,77380661272213188645421239),(1662,1842020078028251140),(1663,56826890376898315890425389822840610820),(1664,693273021577870709375000322068),(1665,2231322579063310946033274303594518),(1666,77378373745327715944472721),(1667,51513548157273642612160143723340152838),(1668,314473646385435442613838397520),(1669,77380661294719091550183581),(1670,3800421132487614603289),(1671,77380144848956865694474416),(1672,38387896273771601955577903),(1673,1603343596999467044),(1674,35666890756857810747916310),(1675,34155733419280881347199001),(1676,1085491220154228896),(1677,77380144799411771564171424),(1678,103366404595866019574505497),(1679,1387141674337493012),(1680,7583834153),(1681,8302034753247350628512),(1682,3813808564807890274485943750891928516460535833),(1683,84628054391824421409234969),(1684,693275741697858329887904022548),(1685,140202162528415),(1686,77380144799411771899830473),(1687,9445818439364641030301),(1688,127008023060630),(1689,9445881516149314142367),(1690,77379554463065167384281233),(1691,2924853),(1692,118761685901462),(1693,1387144422109716500),(1694,123709487833238),(1695,13208377720715449393231),(1696,11437512784544503423001),(1697,693273021577906737622934560788),(1698,2393485284176568275008928950255638),(1699,7969862720892540469396),(1700,3837193013549020291080),(1701,1040449725181534344),(1702,127558449897625),(1703,572019281995767863),(1704,1396185707164459033),(1705,9371981886635228192809),(1706,122060287959175),(1708,1040449724912943272),(1709,118761685573767),(1710,1148541614534877319),(1711,127008090169479),(1712,693273021061361875310730199057),(1713,14093884482798926438455),(1714,1720444884228038750),(1715,1387144423384997908),(1716,106389641527148872540037137),(1717,58337607600936672474423449),(1718,96718751334932021088870425),(1719,77380661308244735987212496),(1720,1396185707835744278),(1721,111225344864159681416273961),(1722,314470019017617729175188652064),(1723,38386973837479376276873238),(1724,77380661380308926490812592),(1725,8560118009301034106919),(1726,12986944727638752878617),(1727,96717644530288698296041503),(1728,72846340934460285912645768),(1729,99136086609457797950414853),(1730,10920940906132629954585),(1731,1040432681274646678),(1732,8377209640306520294174321409450009),(1733,17282053251296826103403107055718154262),(1734,1441205211435089945),(1735,8744801644813093511366),(1736,1153061707239055519),(1737,421967250110904715632781582166451569082372),(1738,572010483352526886),(1739,1144046262788145329),(1740,591805464962424588981524570308),(1741,1837528577726980174),(1742,38386715538020300621275180),(1743,77077876473537964384174254),(1744,1153040265353027753),(1745,123709689569481),(1747,1085494517682479270),(1749,106389051217824415410806801),(1750,8302034750497363517593),(1751,1878051625906880557),(1752,631421964071222995437049077910),(1753,103366625961301250414919687),(1755,2398355985748178763796),(1756,255044967753976253774043537433),(1757,2292169806060655839924442538180616),(1758,195720653889577),(1759,4685981958109330333737),(1760,10920801285198399741960),(1761,77378373727303969908433049),(1762,1153061699789250623),(1763,10469187605),(1764,14094316844858177626215),(1765,34155733486843122967609376),(1766,8486502191785355886792),(1767,8523359642336575668358),(1768,15680808885093716000848),(1771,140202833592479),(1772,17114734823),(1773,1153049063056547993),(1774,63477573697282085089167694072077672470),(1775,77380661308244735987212448),(1777,77380144799408473028944017),(1778,9445602261633180606513),(1779,93393873249063318258499606),(1780,8486475169636828758163),(1781,596757225156464085333815197865),(1782,1612349146651091017),(1783,84931724737819969954897952),(1784,103367511432038939214684179),(1785,34155733486834874147143705),(1786,103366958002694580072947734),(1787,1603343595321532489),(1788,255041944922841821394422251542),(1789,13577312588993487282217),(1791,114861087454136391298416676),(1793,1080973868241920017),(1794,1153061707037786271),(1795,77380144799411770892746909),(1796,13577312602188096593959),(1797,140202833617055),(1798,2576168111189302646918382388240409),(1799,4685765761687045406742),(1800,1841994790066077702),(1801,103367511418528140332621849),(1802,38386900045993434027507756),(1803,38387564029692099542048816),(1804,693273021577870709375000322056),(1805,12986944728738331992096),(1806,7416415364334650335368),(1807,123709488029855),(1808,14563328024),(1809,30829305680793252013326340),(1810,2393485283571957786742675004956694),(1811,14093884494344268292127),(1812,1022567792110912029160309710879),(1813,123323420617480157389914137),(1814,1376293),(1815,8052884171139521842743778692243477),(1816,1396163717401862169),(1817,277332120254992178870131195950),(1818,1396172513494884393),(1820,140203706032318),(1821,65289927187891973176590483),(1822,1337638915230064681),(1824,572013781216264233),(1825,693273021061321342364328034311),(1826,9445881515601102094555),(1828,1022566885453503851782761398297),(1829,103367843486942513972305945),(1830,86867928932439),(1832,15100870713),(1833,3800258986957171122180),(1837,999917328065290399),(1838,732891938021731965830582009881),(1839,34156250045217882449068076),(1842,38387453493357689371549721),(1843,77682892722613245707739286),(1845,38387453524891685003911241),(1846,1616862092798517313),(1848,695755551375809803273168797718),(1849,38386863157014934019563545),(1850,1387141674337452073),(1851,421967249968927848407219898209318868262916),(1852,17531453733450004876681220),(1853,27203708975691972105781252),(1854,1967626490880917485955164668297233),(1855,14093884496543895789647),(1856,7708197094129817304850264232083460),(1857,89464347867014655639887880),(1858,7140220300586809573379527779024904),(1859,812122821172600858687819816985),(1862,208914457813083),(1864,25502253115),(1865,114851937765476545377714220),(1867,30829748429675369062522886),(1868,1819524072808636460),(1870,108203399286036679835312166),(1872,29319882571375023732670508),(1874,1787976884513071108),(1875,108203214755541699262930991),(1876,8782575531877776878563667732742185),(1877,64987179224159200287596694),(1878,13577312602189103489072),(1879,208915397091373),(1880,1013431426824650909),(1881,123709890871453),(1882,732894659248524227467590967313),(1883,224851805773830),(1885,77380661164111953577451680),(1887,106690950460167170545598484),(1888,30829748465705265861550086),(1889,68625127698887795788671582521348784215),(1890,106115691372716),(1891,869295895434592406),(1892,89464347826477860678443013),(1893,562167573716861966080411251371149394911236),(1894,13577312604388730724423),(1895,402913099889454758756618906105834362699782),(1896,1153061707239137463),(1897,108202919607636518030991401),(1898,5608458752491461615640),(1899,111225344855152482161532969),(1900,1819489987813892140),(1902,106115557081116),(1903,9445818460806795624559),(1904,1153061707239252167),(1906,1603340847884345380),(1908,208914457788481),(1910,222105711386670),(1911,103366404595866019775832071),(1916,84628054391824971097939993),(1917,105015642783903),(1918,9445881510102470025350),(1920,1387144423116521517),(1921,767611684168205080676144578579),(1922,77379554359467531004354719),(1923,8892344059559383851165),(1924,72846082535910471569236125),(1925,108203030288100962167349295),(1930,9372026980913873535142),(1932,1153045213155360937),(1934,257522661258232974810745610247),(1935,1085495068646375608),(1936,1085491219751436457),(1937,140203236122793),(1940,3023169),(1943,30829305680793252013350916),(1944,132506252026009),(1945,15237542090120239046726),(1946,140750978621593),(1947,77077913376017366998450333),(1952,14020074997303655014449),(1954,8523359642337515217047),(1956,35969122225274466014298144),(1958,217895582867718631255785521172),(1959,1148519072331563174),(1960,208914793332801),(1962,4648867771589668954142),(1964,38386973855493774786396215),(1965,77378373745326615426228381),(1966,5192893615759762727196541350101168),(1968,126456051982423),(1970,9445818460805654773935),(1971,9445881489758484668569),(1972,77378373727307819205763225),(1975,70124486732195721007906981),(1976,69823472874997517238272169),(1977,31133160660864922755940356),(1978,9408924968810615922845),(1980,2292179711696147481845634343305264),(1981,19647369106213181461676036),(1985,21103786617750205598338230519790690377),(1986,9445746397715199426713),(1990,11274756121),(1991,127558851879009),(1992,1080995317645164711),(1993,3431418694817707868166),(1994,93392766444402401131790344),(1995,1906764406487333341657515841363975),(1997,1000352269977413360075713994784),(1999,217895582867718631255785504776),(2003,67102135271650004401569934),(2004,828762948294140054),(2007,131954817966121),(2008,9445746396615687774361),(2009,122113314206227216940335136),(2010,1387139474911502377),(2011,1080990367828746281),(2012,101716167409688),(2013,32521266254068755838945609060945110130692769259556),(2016,693273020766173422891324063764),(2018,11363446578474758864901),(2019,1842034374364053553),(2020,1950128462002315286),(2022,30831113605845255811284996),(2025,14130498727426402943008),(2028,70125999545369695016329352),(2029,1000352270493922194139581325344),(2030,3210026235790281138201),(2031,1013429776953229457),(2032,103367511432040588549742614),(2033,1387141674337493033),(2034,1337602078436261908),(2036,1906764406486521684905626559496212),(2037,38386641791573103424757791),(2038,11274756151),(2040,33852284393686771089858576),(2041,31133049917339088586063880),(2042,105564391800889),(2044,1607818056078491668),(2045,13208332675371313324073),(2046,1603335348312940549),(2049,8855473093258928529472),(2050,77077876473529167418736814),(2051,103366958002694579468787734),(2053,8486204919017993150497),(2054,106389051190796770332639261),(2055,1603411766384336932),(2059,84628054252205136379322373),(2061,9445602264933327044641),(2062,15052980062794308763721),(2063,14093884491596093415511),(2064,1365185175439622160390),(2065,9445818463007429754929),(2066,11437553330685716389913),(2068,1823971594389831686),(2069,103366958029716727928135687),(2071,693273021577830163234324422664),(2072,1033125767164584837124),(2075,2089320948503085722373036492136455),(2077,900803494868099159),(2079,8302034753247350628509),(2080,118210453495967),(2081,130857387499718),(2083,693273020434023940974337753095),(2085,84628054252200188107210757),(2087,140203235221545),(2089,11275214913),(2090,62126165401629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2351709 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1847b985a30c31 0x318c08f8b3d10ae 0x231c2e283711c92 0x240c4a389491242) (w 0x16344a283cd06aa 0x300c21d84050962 0x8ec11281bb0572 0x126c35f8a61008e)) (q (w 0x1bac27e85330a4a 0x37646bc807d0de6 0x278c2b680c9129a 0xc6c1c7831f16ce) (w 0x10dc49d8683049a 0x23743b6809d039e 0x1864a58047886e 0xf1a03ec1bd13cd))) (q (q (w 0x27619383710e26 0x25ca064c5e10309 0x320c2cd510ff2 0x1ec75580231626) (w 0x320203dc1290afe 0x22f20ddc67b08d6 0x3f4817815719ae 0x18bc2ca8630837b)) (q (w 0x9362ee8d2c8447 0x3d3212ac5a711dd 0x37c7c942ab9b8e 0x1db43b186c88573) (w 0x11cc4e58c34857b 0xebe0728e7a8737 0xf1e2158eed1fb5 0x159a1fac02111b9)))) (q (q (q (w 0x1c04655443186ba 0x126e2d8890288e7 0x32aa264c5df0eb1 0x126c4a644f794ca) (w 0x26a24dc8dd128a 0x13d424b8d9717c6 0x19fc4f5865b1ee2 0x32822cac2570712)) (q (w 0x165427a89e30e9e 0x19fc1b189eb0cb6 0x1c8a2cac2570712 0x3d14650855d0e9e) (w 0x27ac32d8d8709ea 0x95c1c4867f06c6 0x9e013893a89eb 0x13d6490859509e9))) (q (q (w 0x372a2aec5b919a5 0x2eca2cac3bb03ea 0x1124072828d1056 0x3ad22eec67100ce) (w 0x2c7a33dc2ff118a 0x20ac57b8ecf0082 0x8b403886730f9e 0x1b8e23889848d93)) (q (w 0x2f22374c52b0c61 0x285c5ef474f8ede 0xe2c1c288d88f83 0x1fd61fa89208fcb) (w 0x1c1c37f84f70681 0x11cc1a044f78776 0x1d3e1c2874e88e7 0x24ba3b4c2170ed1))))) (q (q (q (q (w 0x19ea45fc4f520a6 0x217c49d88c70a26 0xe143b782170e9e 0x3944339822d117e) (w 0x13d449087f50d1e 0x244a289c4f51226 0x144c4778e5120aa 0x123a289c94b09ea)) (q (w 0x2c9a22ac56f08aa 0x37c0a38bd310d2 0x1e0c71541478ade 0x19f42be8b008e9f) (w 0x114c2dc8aa8918b 0x20c2464c5670aca 0x2324078896d037e 0x252a0dfc0710aea))) (q (q (w 0x24841c288bf917e 0x1c8c3a688c4920b 0x15f42358ced0ac2 0x13d448948c58cfa) (w 0x245659a8a12921b 0x253457b896b17cd 0xd941b383ff0476 0x1c4287856d1f1a)) (q (w 0x41044818d311276 0x252c482890d0fea 0x23224b5c4f51242 0x143c2ba807103ba) (w 0x25ac820893b1206 0x3ebc3fa894b1242 0x22fe45f890d1a62 0x1e5416380411d81)))) (q (q (q (w 0x15d4038883113a6 0x24ec464c22d0a1e 0xed41e180f10c86 0x3ebc27a8f8d10c2) (w 0x252c48687f5118a 0x240a486c905117e 0x4d4486896b83ba 0x22fe3fa8921117e)) (q (w 0x264c57c828508a9 0x1f2412787cf0faa 0x1c407b81010f02 0x143c45f8643128a) (w 0x8b434785750bba 0x93e27a8f8d1296 0xf02486c8bf1289 0x37c37b84551312))) (q (q (w 0x2094306863b050a 0x23244bd89931762 0x1c4287822d0d92 0xf0c2ba868f0bba) (w 0x93c4868861076a 0x252c27a8f8d0c86 0xfbc678424f9f5e 0x21644588bc117ce)) (q (w 0x15c411688250fe6 0x124c14c88070fc6 0x1c342e1868f0e4a 0xa6643083c3076a) (w 0x24841fa824f1275 0x200c3548f82849f 0x265c52185a30b3a 0x143c38687250926)))))) (q (q (q (q (q (w 0x12f422543ef8ade 0x11564bd89930c82 0x1f3c4228db304f5 0x1df402d810108aa) (w 0xf0c1da87dd100a 0xa6443080e501be 0x124c1fa8f8d0ae2 0x1c34690868f0e4a)) (q (w 0x11ec11685c30ce6 0x13d4490894b049e 0x10f2127c8bf128a 0x231c1d683c502ca) (w 0x3e344e683ff10c2 0xfd4497894d152a 0x8b43398d210d1e 0x13d4490894b120a))) (q (q (w 0x2dd453e4165849e 0x594489424f8cfa 0x264c6ff416589ea 0x155a14cc68f12f6) (w 0x5944a3445588fe 0x80470e41658a26 0x1a843c544938116 0x22ac65b83a71956)) (q (w 0x28b459083bd101a 0x2bfc0718d3b03ce 0x12f639283bb04ca 0x15e4013c0271289) (w 0x59427ac84302e6 0x2e5470384b08a27 0x10b40ab8ed48d93 0x24ea37bc8150f62)))) (q (q (q (w 0x166c31484fd15a2 0x1bdc41988ab176a 0x1b240e78215155e 0x197c4d98453195a) (w 0x24bc1dd80270af2 0x19e43b580a701e2 0xd741c2838b02ca 0x2e4c25846f78a26)) (q (w 0x6ec09d878b8192 0x1dac29785831b4e 0x57209dc0070012 0x240c463867507be) (w 0x65401882251276 0x113c2588599032e 0x24c75986290a52 0x1b2409a81cf042a))) (q (q (w 0x197c35c8cad08ea 0x1bdc1dd856d0cb6 0x994003813b125e 0x59433c876b014e) (w 0x144c1ae83850716 0xfd405b88c68127 0x166c39b88ab102a 0x24bc1dd82210c56)) (q (w 0x2a641ef89028277 0x18a4317859b039e 0x197c656813b0a6a 0x1c940538579026a) (w 0x19e43b5892f0776 0x23ba09dc02702ca 0x25141fa892f097a 0x4ec29785830376))))) (q (q (q (q (w 0xe2c1c2835d0126 0x24840b286790a26 0x4ee1c489128127 0x24840b284f50126) (w 0x592049c1650d76 0xeec24d415d8d76 0x3439e812b125e 0x14c1c2838b06d6)) (q (w 0x24c32f8053025e 0xd740b2867902ba 0x251c0b2892109ea 0x59427a89468127) (w 0x166c3468a76825f 0x20344558bb51956 0x1c942978a2d1642 0x1e2c24d415d8776))) (q (q (w 0xd1a0cac3bb1b8e 0xeec0ae81951c5a 0x2b41b5892f0a5e 0x160c6ec86790a5e) (w 0x37644a681650ed6 0x251c0498091004e 0x4bc1c4838502ca 0x202c5a185fc8123)) (q (w 0x8b40ed8d6d07be 0xeec489894d1206 0x159469e892f0b72 0x24c048857914a6) (w 0xdac0b28679128e 0xfd40978389070a 0x266c71940919242 0x2f7c1688cb90c36)))) (q (q (q (w 0x26ac39285c30e1a 0x24e45489ed113e 0xc5404d813d0471 0x361c029846b092e) (w 0x301432f8deb16c6 0x24841c482570e46 0x2f7a029c1650cf2 0x25140fa83bb1fa6)) (q (w 0x32aa04dc92f129a 0xbec04988c7033a 0x251448981f50e4a 0x26c172892f129a) (w 0x11ec0308ff5138a 0x181c366864309d6 0x33b43508dd900a6 0x19e4391856d0122))) (q (q (w 0x26e490802102ca 0xf1c0d09029068d 0x1de440a87b11642 0x7d41dd822d1172) (w 0x24bc489857117be 0xe141fa894d128a 0x14c490809b06d6 0x24467686a11bb2)) (q (w 0x318204dc1650cf2 0xf1c2158cf51d0a 0x2b603881f51412 0x84c2e58dab118d) (w 0x24bc8208ae11206 0x279c17988ef015a 0x28b457c89ed1022 0x9ec3e787d5168e))))))) (q (q (q (q (q (q (w 0x3e3433a8071045a 0xfd44a689131276 0x15b42be8b630476 0x19e449080910e46) (w 0x26c0b28dd900a6 0x244059843080a7 0x1d246c640b39242 0x16e41e683f5129a)) (q (w 0x240a097c56506d2 0x6564a6813d821a 0x2cc497812f026a 0x248402983850e36) (w 0x24467686a11bb2 0x14e04d81650cf2 0x286c67a85c907e5 0x16746c28d8d015a))) (q (q (w 0x204c43182f30b46 0x28b41d08b47105e 0x1ea43d687af0f62 0x1c450481f50776) (w 0x26f4427409b8cea 0x2ce038867515ee 0x4be42c88b11819 0x594029876d125d)) (q (w 0x1ea43e780b2832f 0x2044056419d845a 0x1f545a38af913da 0x28b4179809b0166) (w 0x3e7c06f80e5033a 0x15d40fa8675045a 0x190c1dd807106fe 0xfd44898091032e)))) (q (q (q (w 0x2482056c93b1242 0x32fc48140b3804e 0x2441c4810d0166 0x2b605681971242) (w 0x33c2012c2e50049 0x6762e18d8d1406 0x37c3c081a11421 0x20ea11cc37b01ca)) (q (w 0x8e40ac8fe9006a 0x3a641d88c2f1bde 0x28b40ce83dd07a6 0x2af4757859d025e) (w 0x15c41bd899b0126 0xfd42e1870d03ea 0xd61dd8725128a 0xd42c981bb026d))) (q (q (w 0x2b438b8ced0dce 0x19e43668643032e 0x59402989210122 0x594029875f129a) (w 0x14e3b78b22806b 0x16ec7f040918af2 0x94c183828e8127 0xc9c13b8170815b)) (q (w 0x284c69b8640825f 0x264c5924165845a 0x350a0b8c68f12f6 0x1bf439b41978ae6) (w 0x6ee76c8d44833b 0x8e634783c51881 0x261c4178741091d 0x1e9c3d684471316))))) (q (q (q (q (w 0x21a468a8157187e 0xd212bc1030e2a 0x263468342d186e2 0x200c0a387c902a6) (w 0x40c43483270e2a 0xd020a3c05d0ae2 0x1fc471883531eaa 0xc9c08187150ffa)) (q (w 0x1f8c3e98a1086bb 0x202c19f842d054a 0x262c51687af13da 0x7d42b887f70ffa) (w 0xec61dd80e501be 0x1f8c6558d9b0e6d 0x17044c989870c12 0x25fc3d487a7054a))) (q (q (w 0x1040ab885b06ea 0xec41a98e23006e 0xeec53183d5079e 0x7d42b881030e2a) (w 0x190c07280df064e 0x24bc168803504ca 0x28b41dd84d486eb 0x40c1ba8d290f52)) (q (w 0xdd64978571006a 0xec6714885719dd 0x349c6be87af06b9 0x10ae2b885a701c6) (w 0x240c46385c510cd 0x2d3475d8f5b0426 0x15c420e842b11de 0x7a476e8eba8857)))) (q (q (q (w 0xb347974431839e 0xd4c0ab904b0fda 0x261c4d78e310a92 0x218c42b8b1b0f62) (w 0x11ec03084310856 0xe3c2758f23064e 0x15c416883750ec6 0x190c4a681430206)) (q (w 0x150c303867f04ca 0x2dea168c0350e2a 0x10ae4e2868f0ce2 0x1d8c591885d1116) (w 0x113e33f8ced0d42 0x95420c855d0c2d 0x23744e28f670a1e 0x1d8c591856d089e))) (q (q (w 0x39f2227cdd91296 0xbbc03144758602 0x116c2a740638842 0x1ca43c3448f8222) (w 0x3c0c074449782f6 0x1b72074c7cb0f3e 0x18c074888b0d6a 0x2b7c77481ef114e)) (q (w 0x2c6c38a85a30d2a 0x2c841a0833f0032 0x18e1b683bb064e 0x12a47cd81ef01d1) (w 0x17042dd80631006 0xcfc00c8b1b102a 0xeec1938b210682 0x1a845ed406386da)))))) (q (q (q (q (q (w 0x227c11d89ab0cb6 0x3a63928bb51502 0x231a1c9c39311b9 0x385c06e83010436) (w 0x10744a5877304fa 0xd41ec873d06da 0x86e1c983bb11ba 0x9544818a911675)) (q (w 0x86c3b58947021a 0x2514710825901d2 0x237401a836d064e 0x126e33f83930776) (w 0x259440a8c71118d 0x36546b1823b1172 0xeec1b6876b128e 0x161c10d44bd87b2))) (q (q (w 0xd424d84bd0ee6 0x86e39e88dd083a 0x30144a3823b1b29 0xd410d87231bb6) (w 0x86e33f839311ba 0x261c1a0848f0225 0x22444428b2100c6 0x320c21580638892)) (q (w 0x1c5428786a11012 0x251c654823b005a 0x30142b68e21138a 0x99432187231bb6) (w 0x252c01a836d064e 0x237410d894d1bb2 0x44e33f83930776 0x3b6408880190f01)))) (q (q (q (w 0xcbc19f83411e02 0x2c6c5908acb06a6 0xcbe38a836d064e 0x1b62215c7170225) (w 0xb41d88c8300c6 0xdb4193850f0ce2 0x18e38a868f0776 0x80412a8ce3118d)) (q (w 0x35141eb89030ab2 0x5ac36780f1039e 0x18c49d808f0056 0xdb419382650c86) (w 0x1d844a38ced0d42 0x2374215868f0226 0x25346ec894b0776 0x1c5433f83930436))) (q (q (w 0xc045454063806a 0x8044778255118e 0x35141eb89030ab2 0x5ac36780f1039e) (w 0x15bc49d808f0056 0xdb4193871500c6 0x44c3b08947006a 0xeec46e842b0d1e)) (q (w 0x86c4a68dd91296 0x94006402b8726 0x35c33883d719b6 0x158449d8903023a) (w 0x231412c8a290aca 0x1a843a6802b128a 0x1d844a3842b19da 0x25346ec894b0226))))) (q (q (q (q (w 0xd41b688dd0436 0x3a4a012c3930cfe 0x3e3c3e0402b834a 0x18e347850f0ce2) (w 0x24ec06bc08f0411 0x1db44a580631386 0x113c4a683931b86 0x19fc6a68947128a)) (q (w 0x44e012892f11ba 0x270c49d80d71391 0x35344a3826500c6 0x35e4a6867f125e) (w 0x35c4a58c0504f1 0x22e458d83570476 0x240c4b9810f07d6 0x113c4a685c30226))) (q (q (w 0x251c1c989450e2a 0x19fc012892f1a9a 0x35e01a832711ba 0x9640068a911c75) (w 0x35c33f858114f2 0x24bc46e8393041e 0x26ac5bb40d7804a 0x113c4a681c7113e)) (q (w 0x251c06b88ef128a 0x19fc012892f1a9a 0x143c5d6411391ba 0x252c392868f1276) (w 0x9e454a88c50d42 0x44c2c089c919da 0x35344a380d704aa 0x19fc13288dd125e)))) (q (q (q (w 0x3512012c0250726 0x22ac7a840d787ae 0x365c32b8b7e8227 0x86e241820996ea) (w 0x330212cc11d0ac9 0x26046e0435794d2 0x5bc73a8057075a 0x21bc06e87d71642)) (q (w 0x596116864102ca 0x9ae2f2826b0849 0x16ac7c285af0a71 0x251c6a688dc8727) (w 0x110c1e682188763 0x86643083ad087a 0x10f454687530725 0x161c1c8876f169a))) (q (q (w 0x3f7c3184393843a 0xf342cd84c9158e 0x194c45583510472 0x1fa43f78b211316) (w 0x240c1e2810f1cea 0x1b0c1c98e0b11de 0x1a8410c894d17d2 0x8b4193821d1ca2)) (q (w 0x1dbc1c889130b0e 0x11521c9c0350e2a 0x2b5431d83c10e06 0x269c3fb87fd12f6) (w 0x240c1e685b9021e 0x1dbc7058e390eaa 0x10ae01a87150892 0x26842ab847f1119)))))))) (q (q (q (q (q (q (q (w 0x3854752853d079a 0xed43ee8a1b087a 0x1aac35483ad0786 0x10ac4a6821910c2) (w 0x8b434787150726 0x8740b284470892 0x161c1938e511226 0x1dbc1c8893b006a)) (q (w 0xea42d781a28727 0x106c16a84b1064a 0x10f422188ef0b1a 0xf0c1e283b51436) (w 0x218435586a9075a 0x9ac4a6870f0432 0xe4c4a28cc513c2 0x24ec1938165088e))) (q (q (w 0xe442c3821d1226 0x19e433180350692 0x2374728876f0cfa 0x19e44a58947004a) (w 0xf6449741658762 0x3e120d1c035129a 0x226a10cc5870732 0x242a0f5c1eb1e52)) (q (w 0x1d642f688fb1a42 0x1d846ec892f07ae 0x255a10ec3cd006a 0x24cc48b8dd91a42) (w 0x5940d1821d04d7 0x59413541a3804a 0xeec499421d804a 0xdcc17e8e1702ca)))) (q (q (q (w 0x24cc01a8025122e 0x9ae10e894d02ca 0xb5619383731d51 0x139c4bc82e713e9) (w 0x28043a1858f0982 0x22ac45c8bb50e6a 0x190c193832585aa 0x1c3c01289170346)) (q (w 0x5944998725006a 0xeec135821d129a 0xc9210ec1651266 0xeec193870f0e4a) (w 0x25346ec894a84d7 0xd40d1826b064b 0x68e01289130c86 0x244a1c9c9b70ac9))) (q (q (w 0x68c1dd839990c2 0x24bc10e80251ca2 0xa6c585416582ca 0xeca0d1c28104be) (w 0x2c6c5908277018e 0x27ca10ec22d064e 0xd246ac425f8786 0x9641c94281806a)) (q (w 0xe4e35b894c84b3 0x284c06e8d4711dd 0x2c6c1a880f11642 0xea648983270e1e) (w 0x172c1f588b9199a 0xece38785811322 0x71444c819902d1 0xa6c1018d6b0246))))) (q (q (q (q (w 0x365c17183b31206 0x33b44d982bd1942 0x9401a81650e46 0x1cf41c8858104f2) (w 0xf1450284388333 0x23ec0e2c861075a 0x27f44a542e39216 0xc9c1a08b211156)) (q (w 0x10e40b483ad01ba 0xd417182030246 0xe442c08279004a 0xc9c509891285c7) (w 0x1c3c4b888b91642 0x5a412c80dd0b72 0xece10181230046 0x160401283cd1206))) (q (q (w 0xaa20dc0350722 0x1aa42ce85a31326 0x1b8455c8b9d110e 0x24ea215c68f0e4a) (w 0x252c172842b0a1e 0x8c1f482590b72 0x240c10181230766 0xd246ac841b05c6)) (q (w 0xe442c08279004a 0x198c0b280350e1e 0x48c5f541998332 0x942d383a884b3) (w 0x264445c83eb0b02 0xb8e01a81650332 0x172c1718ac11295 0xe442c082790332)))) (q (q (q (w 0xd47f68165006a 0x2cfc3704199804a 0x83c5248a8d05ca 0xeb41e2888711da) (w 0x2c3c11688611762 0xb9452442e39222 0xf1444388ef0dc2 0x8b434788611762)) (q (w 0x3564171850f1226 0xd47f6894b0692 0x25343b187230cc6 0xe442c082790332) (w 0x2152171c165004a 0x2a3444888c70fae 0x143c17283ad0dc2 0x2924116868f10c2))) (q (q (w 0x95449d8913041e 0x198c7f6894b05c6 0x6644a687630e46 0xd41a48d5902ca) (w 0xe442c08279004a 0x1c547f6821c8333 0xb8e0cc8944843b 0x80c5be821d11dd)) (q (w 0x244c48188b90cea 0x3fb43508a3d17be 0x1db46ec8b2b129a 0xe440b28025006a) (w 0x252c10ec2e30ada 0x253454a8a8c8753 0x1a3c2e183ee8767 0x2ad46e043ef8ce2)))))) (q (q (q (q (q (w 0x231c5db806f0dc2 0xf0c1da83ef0766 0xe444898861075a 0x3fb40b2850f125e) (w 0x19c43478035004a 0x80c10784188767 0x15b40b283b307df 0x24bc1d4821d05c6)) (q (w 0x18443e0421d9386 0x1a3c3398c271fd6 0x3fb44898945038a 0x29f416b82e108a6) (w 0x1d8c350824f129a 0x24ec33e872319da 0x594012803500c2 0x7161c882790332))) (q (q (w 0x252c1d9856f07dd 0x9e40cc8165128a 0x24bc10e81c50722 0x222c7c786d88333) (w 0x66446e41c58ff6 0x8b434783f68333 0x19e435b8164843b 0xb861ec826a849f)) (q (w 0x8b42fe42e3929a 0xf5c0f183a9864e 0xd41ec83928767 0x59633c819902ca) (w 0x941c9d0531295 0x2b1465543ef8332 0x106e76c835087ef 0x244a215c6cd07dd)))) (q (q (q (w 0x190c127894d04d6 0x5942158025006a 0x1e5a012c3ef0332 0x253438783d90d1e) (w 0x6666d18c8082cb 0x93e2378b9b0945 0x12c2135c2150dd1 0x8541358b951a6a)) (q (w 0x7ae0f588ee87df 0x10ae7d786711231 0x113e23889cb1371 0x2f6a22ac5751275) (w 0x15e4498446f8ff2 0x8a472e44719266 0x313a247c2f50453 0xd4422187fd039e))) (q (q (w 0x233224dc3cd1456 0x2ad45d044bd9c06 0x265a247c677091e 0x13062dd859d0e4e) (w 0x8a633a8c0f0451 0x24ec264c57d1289 0xb1c167824489cf 0x2dc45998480848b)) (q (w 0x1c448a42cf80ce 0xb3e07282ce8903 0xdc407f824113a5 0x284c0a2835289eb) (w 0x1f3c3e68a2d1316 0x1c41b8832715ee 0x1df42238b268a27 0x2efc3a38d831d0e))))) (q (q (q (q (w 0x1fa43f789ab105e 0x3d40a2834b1426 0x144c2878371064e 0x3e5450945498e1e) (w 0x15761b8898e8ab3 0x25344a28e65125d 0x25122c6c025006a 0xdd64a3802506ea)) (q (w 0x19f482186e71919 0x2c8c6af8c8a8b1f 0xb7401a8349057a 0xaf6821867d0cbe) (w 0x93e0038451049d 0x234391858f0a75 0x3234278865f050e 0xd241278c8b2086))) (q (q (w 0x4e216ec67d006a 0xdd42c985610be2 0xb7464480090962 0x323427882bd1916) (w 0x50c01a83492086 0x93e33e824f004a 0x244a16ecced128d 0x10741ba858d209e)) (q (w 0x114633e82dd0d42 0x20945d882b90c81 0x2b34422824112f6 0x1c541b883270aa6) (w 0x8b4339868f0206 0x260c6c483f08573 0x219413b898716ca 0xae4381863b10de)))) (q (q (q (w 0x19cc11688610786 0x40c38a8371064e 0x82215cc68f0ae2 0x244c1c78b230ec6) (w 0x24bc03086cd0572 0xb74234847b08a2 0x114c23589470cfa 0x2514104c035004a)) (q (w 0x9ea127c24f08d6 0x1d8c10d42b98ce6 0xe3c59186cd19da 0x12ac33e847b00c2) (w 0x206c30142dd849e 0x23142b080871bb2 0xdd42c9846b1a96 0x93c25684ab112a))) (q (q (w 0xa1c6a543f185ba 0xb7412783750d02 0x11bc6b842dd87e2 0xb744a343758e4a) (w 0x12ac10482bc85bb 0xb741408945049e 0x356422889468413 0x24bc16e80350692)) (q (w 0x1dac34342098412 0x1a84172894b1226 0x9408183751c1e 0x190c01a82e10776) (w 0x93e1928209128a 0xf341ec8dd71299 0x3d041ba4281806a 0x6345ff894d0e4a))))))) (q (q (q (q (q (q (w 0x7c44c9880b118e 0x38c453187f71316 0x40c7ee89030502 0xeec012803506e2) (w 0x24bc12789450412 0xa1c0178482831b 0x356432f89b3084a 0x11ac26681991912)) (q (w 0x19f401a8349031a 0xc8c4a2418d8412 0x175c4a241998c0e 0x148c318424f830a) (w 0xf144778eb30192 0x93c481891310c2 0x941b8894d0332 0x11a423d80611966))) (q (q (w 0xd41a48d5f1916 0x8240c6876f00a6 0x3acc37d40c98cfa 0x87c37d4199842e) (w 0x3ad411c88c70b36 0x2d1c064822d0ce6 0x2c8445587ef0ca6 0xd41b883271082)) (q (w 0x6340308209004a 0x634029891308f6 0x3240cc88ef0412 0x14c6af8c8b08d2) (w 0xd41a48209031a 0x1a6466140c98cfa 0x2064137863d0c76 0x262c329877506a6)))) (q (q (q (w 0x1fa43f7805b00ca 0xdc41938a130ab2 0x168c39c405b845a 0x666030892e831b) (w 0x18fc34d868f1db2 0x97c40c818d0896 0x31c1a987810eea 0x262c32988ab1c62)) (q (w 0xc9c3f487ef1642 0x160c4a3822d06e2 0x14fc02d80e50dfe 0x139c38a81030e06) (w 0xd423d80c90ada 0x19cc41f4209804a 0xd4c03087f70d1e 0xcfc1dd825f125e))) (q (q (w 0x14fc02d80e50412 0x15b41b883270e06 0x139c0818715045a 0xd4012847b0192) (w 0x252c01c82b880b7 0xd0c62b80df01ca 0x28b45a38ad5129a 0x1fec3fe85b90b86)) (q (w 0x190c1a98aef0fee 0x8b42b68371064e 0x40c38a8583128e 0x9423d80c909ce) (w 0x154201cc05b006a 0x1fa44c385531f9a 0x90438a825f1fc6 0x39403285588413))))) (q (q (q (q (w 0x20d425a86e0849f 0x222c04984650d1e 0x9b403089870ca6 0x24bc3f487ef04de) (w 0x37c0fa8a130ab2 0x90412782090ef2 0x1c54081805b0072 0x190c13284e7128e)) (q (w 0x9401a8371064e 0x11ec06485830ada 0x19f445085528073 0x1c5411d80c90ada) (w 0x16e01a80250206 0x135411883b51d2d 0xb343e286610686 0x2c6c5908e311a0e))) (q (q (w 0xc9c321805b109a 0x40c38a803906e2 0xb4202dc035004a 0x2b5448988b716ee) (w 0x19f401289471a3a 0xe406485830ada 0x10402d4093806a 0x1324064405b8126)) (q (w 0x244c2e182d08127 0x40c02d8aef128e 0xd41b883270126 0x3242c1856d004a) (w 0x2d4c463405b8072 0xe3c5b58d69075a 0x215c1e6890300c2 0x2eec51e892f113e)))) (q (q (q (w 0xb445fe8d890b86 0x1bfc04989471226 0xd41b8803900b6 0x160c2b6867d004a) (w 0x299a01cc47b0192 0x4400287b702fe 0x64407d80f501fe 0x1ee40ac815314b2)) (q (w 0xf142d387f10f5e 0xd41b883271082 0x115401281e901c6 0x12c202dc0250072) (w 0x28743b78b8717e6 0x251448188c70af2 0x73c0f3892f128e 0x5540ac80f101f6))) (q (q (w 0x1fc43d780e3074a 0xdc4193805b1082 0x240a049c025006a 0x32607880fb1a7a) (w 0x244c048892f1f82 0x251c4a2893b00e2 0x1ebc07180390126 0xc9c02d88410fe2)) (q (w 0x24e012803506e2 0x17946ec881716d9 0x24bc6b8894d0ec2 0x24ec03889130122) (w 0xd41b88947128a 0xf1401281490072 0x2c8445587e91316 0xdc4193805b1082)))))) (q (q (q (q (q (w 0x2460498025006a 0x32601a80c90049 0x8b44a5859b0471 0x244c29a862b0cea) (w 0x1dbc02983830bce 0x7944978903118e 0x53c0e781e703a2 0x251c4a2893b0192)) (q (w 0x22ac049856d0122 0x1fc459086530f5e 0xc9c02d88410fde 0x38c01c803506e2) (w 0x26cc10d4053804a 0x7f43b68b7c80b7 0x37c5048f7a8123 0x120411683a909ea))) (q (q (w 0x7d416780710cea 0xfda049c32706e2 0x1fbc59086531156 0x341a064c3bb067e) (w 0x224458d87b11936 0x1bd43ae86a10db2 0x55c06f8bd28293 0x22ac3d88d2902ff)) (q (w 0x1f1c5de814916d6 0x1a3c06482310fba 0x1adc4a5850f0ce2 0xf541eb894d18d6) (w 0x190c1e683cf07b2 0xdc40fa82cf0776 0x115449d8093064e 0x32601a80250072)))) (q (q (q (w 0x187c748828504b5 0x143c3478d171ef2 0x20344c983bb03ea 0x204c4f688111116) (w 0x31ac62b41499b1a 0x1bd43928c9f129a 0x82601a8327004a 0x1e0c5de89bd0699)) (q (w 0x167464c84a9164e 0x10240c687370c6e 0xb3c0a4894b0412 0x8c401c893b08aa) (w 0xdc457480df0bfa 0xd419381f50776 0x20344c9880b1316 0x27b440787ab1542))) (q (q (w 0x5260128d8d1026 0x18d44a582090811 0x202c4c581490ce2 0xdc41938d8d0bfa) (w 0xeec01281f5006a 0x3220a4c0391276 0x24c48981490cfe 0x9401a84551276)) (q (w 0x1562064c92f0072 0x31ac4ec414980e2 0x63620e894d152a 0x97c2a480df0291) (w 0x1c3c104c5130482 0x244c43081bf031a 0xdc4193850f0ce2 0x240c0128455006a))))) (q (q (q (q (w 0x7740df42398072 0x244c338850f0472 0xd41b880391276 0x37c12f4239804a) (w 0x3ec0ee814913a6 0x26212dc371064e 0x37cc240859b01ba 0x19ec4638861075a)) (q (w 0x19c4287868f045a 0x240c0c6870f0412 0x23bc489886104b6 0xd41b883271276) (w 0x1c012803908aa 0xbcc73c4099801e 0x22e45908277025e 0xf3420087430546))) (q (q (w 0x2d1438787250d42 0x7f4159894d0346 0x19e43b682791bb2 0x8b4477894b1206) (w 0xc9c1a480710cea 0x115420e803506e2 0x18400780250072 0x28b47f1412f9226)) (q (w 0x63651787a904b6 0x4bc07d81dd1226 0xd41b8809900c2 0x3c012803908aa) (w 0x26601c893a801f 0x115434785dd0471 0xd41b880990072 0x2854200412f804a)))) (q (q (q (w 0x2c145a281810962 0xb120c0c12d03fa 0x100421784cf09a2 0x2c145a281810962) (w 0x4fc481812d03fa 0x68c227839b001a 0x9e46ec82b3129a 0x4bc4a586790eda)) (q (w 0x9401a834911de 0x16a007c00f046e 0x2c8c13c8ced0ec6 0x3e007867f071e) (w 0x240c0c181fd0395 0x22e43a183cd11de 0x4fc392870f1636 0xd4c078856a80b7))) (q (q (w 0x1b1432f823b00b6 0x86c4b084f909f6 0x181c1b883270286 0x2b202dc6a10e1e) (w 0x16c01a40ad9ede 0x19fc4a6800f004a 0xc1c056405b871e 0x1352056c29b04a6)) (q (w 0x4b61d68b4d1b8e 0x16e33f805b19d9 0x1db418f878d11dd 0x253409f838f00b6) (w 0x240a02dc035004a 0x9401a813f0122 0x38bc5de8148825f 0x7140c0cac90fba))))))))) (q (q (q (q (q (q (q (q (w 0xed4463886b0e3a 0x17744e6848f075a 0x1a3c116850f10c2 0x4bc21589131296) (w 0x1c3c22a8371064e 0xe401a813f1206 0x602097c099004a 0x17740e2848f076a)) (q (w 0x252c347850f10c2 0xdc4193842b1226 0x1c3c012803908aa 0xed439b4181806a) (w 0x1d0c114860d0ffe 0x2d1c4558971184a 0x2c8411e834b1356 0x284c28987e90fde))) (q (q (w 0xdc419381490902 0x5ea0c1c7250e1e 0x27541d189ab177e 0xed417983e30fd2) (w 0x68e392870f064e 0x30943a18c1b0ffd 0x194c45583cd1592 0x2c8421f898b1356)) (q (w 0x3f8c17287e90fde 0x716392870f1a92 0x1f7457b8b2f1591 0x68c0e283c304be) (w 0x19d4116870f0f6a 0x90428984f48347 0x37c07281a30efa 0xdc448980710306)))) (q (q (q (w 0x1b34159813f0e1e 0x4bc38f87210302 0x240c47781fd0132 0x190c4a6813f00b6) (w 0x9401c8455006a 0xe3c75d400f801e 0x1b461c405b8ec6 0x1a8410980fb0db2)) (q (w 0x143c338868f1206 0x252c6958ca900b6 0x2b46ec8431169a 0x23bc489867f071e) (w 0xe422a803506e2 0x24ec0078763004a 0x93c0c6412f8072 0xdc419380fb03ba))) (q (q (w 0x60469589028303 0xd4007812f0132 0x324012803908aa 0x6144a6400f80a6) (w 0x40fc48185b90bca 0x278425885af170e 0x9401a8217172a 0x251c477876f0af2)) (q (w 0x166c0e7862a8193 0xeec1ec80e90852 0x3c4497870f064e 0x240a074c3710aca) (w 0x3a42dc85e7030a 0x9401a86790ed6 0x5147e440e98af2 0x9f44fe84091156))))) (q (q (q (q (w 0xeec1ec894b0d1e 0xdc439280e9125e 0x3a60648025006a 0x252c463888b1135) (w 0xeec21388111276 0xfbc1e681cf125e 0x376475987590c56 0x25343b085e50dc6)) (q (w 0x9401a837101d2 0x32447785790072 0x2514029800f128e 0x1cd453284d4801f) (w 0x1e9c020879280a7 0x3fc02e81571062 0x1b841658a428193 0x222c2848e910db2))) (q (q (w 0x1fdc3fd8a2d1326 0x2f4c0ab40e98d1e 0xb3c0a3825681ff 0x1c5468a832706e2) (w 0x2162097c5730206 0x168c2238a2502e2 0x190c09741478ce2 0x143c338800f006a)) (q (w 0x27ca097c025028e 0x218424789d30ef2 0x40c287812f04ca 0x3c2b982cf0d1e) (w 0x9401a832706e2 0x274c3bc825e825f 0xb3c081826510c2 0x51e19383710ae6)))) (q (q (q (w 0x1fdc07484851825 0x19843c087c51a0e 0x1a3c0ab815300ba 0xc9c1b882cf0ce2) (w 0x1bfc39384e082e3 0x304c2848b6b088e 0x1ea43d38a2d1326 0x19c42b9868f06e2)) (q (w 0x54c06f81708307 0x40c38a83710306 0x3a5a0b8c1470ae6 0x1e9c4c58353059a) (w 0xc06f855d02a6 0xaa001c371064e 0x3243048df70a02 0x3a34711845b1dde))) (q (q (w 0x38c41a983c1059a 0x25ec4c9898b130e 0x40c38a87a90f4e 0x15cc16786710d1e) (w 0x3260a3832706e2 0x1fdc074897b04d1 0x19843c087c51a0e 0x55c0a9805d067a)) (q (w 0xf0c1da80030192 0xb3c097814702e2 0xc9c32185730ce2 0x3c081871506e2) (w 0x2643478035004a 0x54c59984d48007 0x8b442340c986e2 0xd4c11e87dd1c5e)))))) (q (q (q (q (q (w 0xc9c08187151316 0x29cc72e412f86e2 0x19dc17a82271f6a 0xdd43688486828f) (w 0x40c1dd8e0f204a 0x18c16841718e4a 0x240a031c00f004a 0x382c0c1806d037a)) (q (w 0x3c541d68b4d063a 0xf3411d843d0882 0xdc41938e3106a6 0x15cc36681030e2a) (w 0xddc4a64183815a 0x28b4096805b1e0a 0x1dbc05681830fee 0xe401a8371071e))) (q (q (w 0x3c2b98003039e 0x224202dc947004a 0x13f411d86d9065e 0x3acc03a862d1b9e) (w 0x1b043b0840b0d42 0x25342f68ca91e46 0x5c448188ef118e 0xeec7ee81e703e2)) (q (w 0x9401a805b125e 0x73c00785430072 0x251c338868f0006 0x14a02dc91300c6) (w 0x19fc4894053878a 0x14a02dc05b00c7 0x37c2ff405381c6 0x51c1278149076a)))) (q (q (q (w 0x15cc02d88610a26 0x40c38a8371064e 0xc01a8025001e 0x74406440038132) (w 0x240c03ac3c500b7 0x228a04ccdc711de 0x1c543ee8e2f15ae 0x2b60cb80e50206)) (q (w 0x3c2b8800300c2 0x24b2096c025006a 0x1fa47da812d015a 0xe41b883270f4e) (w 0x940078571006a 0x250412784e2815b 0x190c0568d890cf2 0xc0818039064e))) (q (q (w 0xfa41f185c317fa 0xdc400785711776 0x341a056c035004a 0x19c02e88a315ae) (w 0x197202ec1030e2a 0x1ac411d86a109ae 0x116c45b811f17be 0x228c3be8ad50066)) (q (w 0x150c32187e30fba 0xfa41f181030e2a 0x15c444f84b91776 0x362442b85c30e4a) (w 0xce07280df06e2 0x4b61e182ad0e69 0x190c019805d02a9 0x1f743d385c30206))))) (q (q (q (q (w 0x1fa409687db0f8a 0xc9c3928d89113e 0x15c45dd83e307d2 0x2ff4496803386e2) (w 0x174019806080bb 0x9401a80ad00c6 0xce001800f0072 0x14d437982c3019d)) (q (w 0x94489806d0642 0x17602b876b0072 0x65c0aa8153039e 0x15cc01a810306e2) (w 0x172031c025001e 0x946e381ff00e2 0x2b61c78f0880bb 0xdd417285351dbd))) (q (q (w 0xeec0f88e0f118e 0x262c5af843e828f 0x3f8c6a487e905ca 0x144a0a4c2b30cea) (w 0x2b4489814904be 0x55c0a3892f0122 0x3946e381ff00ba 0x1c541b8806301be)) (q (w 0x942b980350206 0x1763b5800f129a 0xdc41938fb5025d 0x24bc056891280c7) (w 0x40941f1806311de 0x28b44c588411c62 0xc9c02e87a90f4e 0x2534012803506e2)))) (q (q (q (w 0x25340198947001e 0x176001894a8067 0x19e44a540338066 0x24ec001803300c7) (w 0x1a8432c40338072 0x2c6c22988b90e96 0x35441f585d71fd6 0x1c942b987151206)) (q (w 0xcc1b880391276 0xd4012800f129a 0x9609f8902801f 0x18c0074033928e) (w 0x376402e40038006 0x15414840038006 0x36646c784911dfa 0x89417286871a1e))) (q (q (w 0x28b4405833f0846 0x28fc1eb87f71316 0x14bc2a1832703b6 0x371c1e6803a801f) (w 0x3c4818f7516ae 0x24ec49785830776 0x1b3403087610006 0x23419080a4801f)) (q (w 0x88420a80b50012 0x2e9c75981b90272 0x305435f87591aba 0x346c3148755192e) (w 0x24b423885e50a5e 0x1d846ed86071262 0x261c486cd00c2 0xf340788a5709a9))))))) (q (q (q (q (q (q (w 0x3acc3ac8ba71b8e 0x1c4c2f28d2d192e 0x25244a284e71276 0xc9c00780090776) (w 0x24841b587610006 0x1d846ed88dd0712 0x2478c893a8013 0x7c421440098ec2)) (q (w 0x2ffc5ab88c7079a 0x23740818fdd1206 0xdac4a28f610776 0xc6ed800915e6) (w 0x1d8449d8f190712 0x1d844d286fa8013 0x24497400f8b06 0xe24490893b0636))) (q (q (w 0x263b0893b1e32 0x2600486891275 0xd62b08ee11b99 0xd201cc36d0851) (w 0x18e2bc805d8bca 0x1d5425584f116e5 0x27f2052ce45191e 0x244a180ad878a)) (q (w 0x7600e8708816b 0x2a4c45889930169 0x250400489430e4a 0x23b42dc8003127e) (w 0x2b6056894c816b 0x233c097c37b07f5 0x129c047808d11ce 0x1a3c3128b5b088a)))) (q (q (q (w 0x24ac49c8da1077e 0xc6c344800312ba 0x4bc46541398b06 0x4be047808d11c6) (w 0x2e3c09c8d651291 0x227c45288151356 0x16e405a80ad1156 0x2b64a580030012)) (q (w 0xeec09cccd11ac9 0x23dc47588f511f2 0x16e40048003015a 0x3342056c0b50636) (w 0x23ac0a3cd65078a 0xc6c0018ae7126a 0x253405680b50b72 0x63c1a041498012))) (q (q (w 0xc9c1b68a37176a 0x22c45908993077e 0x257c47b8a011172 0xc6c0568149126e) (w 0x2b62dc8009016a 0x11e205accd11295 0x12c446584a500ee 0x17ac2f083fb025e)) (q (w 0x22ac48488150bce 0x2a4c34789fd14aa 0x16e4001837b016a 0x160c344894b015a) (w 0x1c9478c86270c4a 0x104163824a816b 0x2405a894c825f 0x249c09c892a816b))))) (q (q (q (q (w 0x16e400180b50712 0x250a05ac0091296 0x24001893f0272 0x134c17b41498b72) (w 0x4e44734171811e 0x1894313817111c6 0x160c05a8fb91e32 0x2400181490d12)) (q (w 0xeec4a580ad0b72 0x247c506892c816b 0x2e9409784168293 0x19940d28e910c0a) (w 0x22cc4c988750d1e 0x1c2c3518d651162 0x24d449c812f8e4a 0xc05a81490636))) (q (q (w 0x2b42dc800904ca 0x8cc40e40b59296 0x34446848b5b1d22 0x25ec351868f1a26) (w 0x22c44c98725034a 0x16e40a4c6651aca 0xc49a80b51296 0x5c6004831b1272)) (q (w 0x1b6c37084b71cbd 0x5c41dd81648307 0x2d44a585b90012 0x24fc6a780b482cb) (w 0x240b289430006 0x85c54140b59296 0x2d4496876f071e 0x250c001893f015a)))) (q (q (q (w 0x2b64a5800902ca 0x323205ac72514fd 0x59629784ab09e6 0x30540768c7d0091) (w 0x12629786310446 0xb5c14d869f1a1d 0x14bc6468afb149a 0x10241ec88ac81db)) (q (w 0x36841dd894d0e4a 0x1240e7800906d6 0x1a143b5858302e6 0x179c4978003015a) (w 0x343c34684cb1b32 0x1840768a4d05ae 0xc004876b0d9a 0x2b429785830d0a))) (q (q (w 0x293c1458d808093 0x3d720b8c52f0de2 0x5c436582d70092 0x1dac342800302ca) (w 0x2b429781730b06 0x3a62024c93b0012 0x344c36d8823054a 0x2e3c4458267133a)) (q (w 0x22944538ca71356 0x1c2c66089b5113e 0x1a3c3518e6d0c66 0x25f2056c7250cca) (w 0xbdc25184fd088a 0x353c4714165811e 0x26ac1ac41718006 0x2dac11d889f06c6)))))) (q (q (q (q (q (w 0x3ee446b83bb056a 0x1c9400188e302e2 0x30c229816482e3 0x1a8c319868f0cca) (w 0x252449d85830d12 0x24ba061c00302e2 0x30e061893b0636 0x59649b8f3111b1)) (q (w 0x2a620b8cf311295 0x18a41ec859b0776 0x14bc0e7836b1f72 0x23943b58d191e42) (w 0x124061816502e2 0x30e49d85830636 0x59631986651895 0x30e00480c31299))) (q (q (w 0x2b6a0b8c0091299 0x61615a83ed0476 0x14bc0768c150c51 0x1a24001876b1e42) (w 0x280c4ce418d8b06 0x26720c7c3df1ada 0x35441f58b1b1172 0x235411281848347)) (q (w 0x10a20c2c6890776 0x353c4a541b987b2 0x24bc6d08921031a 0x160c00189490636) (w 0x24841c48184831b 0x6343b5894b1a9e 0x24001892f1292 0x5c449d831b0092)))) (q (q (q (w 0xc9c1ec8ae88013 0x241bd892e8093 0x2649d831b0186 0x26d444f850b1709) (w 0x1a8c3478665155a 0x5c639286330e16 0x168c3058c590e55 0x1c2c6b28e7f02e2)) (q (w 0x1a3c39286650c66 0x3b345fb802a82e3 0xa143028bc30db6 0x22d44c988751116) (w 0x251c0b888b11166 0x2524332870b0012 0x61634787250006 0x2d6c68982850039))) (q (q (w 0x142c281897b1326 0x6145ef87c11162 0x2e5c4a386650d1e 0x18400480031292) (w 0x76497838f195e 0x1c8a0b8c6a302e1 0x61637280030d16 0x18a0c6c5af04d5)) (q (w 0x1afc71c40638006 0xc2ef8e44837b 0x72e3c28d64838b 0x91c7858c5d1851) (w 0x26b466042098e26 0x3afc310417182e2 0x8a623382588437 0x147211bcbe117e1))))) (q (q (q (q (w 0x17e462f42398bc6 0x9062ce8aba847b 0x259a127cbd316e1 0x10b438383290592) (w 0xd041db859d1b1a 0x28b43c489871026 0xeec3d487a70f5e 0x1e22129c57103ea)) (q (w 0x95e3d482530b46 0x966285869515bd 0x94e0fa825302b1 0x96e393859d1579) (w 0x97e34c850d15bd 0x71a133c75f1a65 0x2ba2134cd65135a 0xee457281ef0e02))) (q (q (w 0x9b62088e0484d7 0x2522137c52b0a3d 0x58c31642798006 0x70416f41638c52) (w 0x9f60058cdc8383 0xd1a06ccbaf01b1 0x3947e24281844e 0xa2e3928a66850f)) (q (w 0x279a156cc910e65 0xe4c49742b39a6e 0x1b1a004c47b0012 0x133472242b59746) (w 0x17943178d1b1b46 0xaf637a8e9c8573 0x15a2161c5711a49 0x17c3c042c58bf2)))) (q (q (q (w 0x8c446a405f8bfe 0x168c12c42c78786 0x177c2d6872e84b3 0xb5e37f8cbc85a3) (w 0xb76516899308e5 0x24da16fc7250ba1 0x7fc70342f780c2 0xd5403a892083ff)) (q (w 0x9c4778dc71206 0x15e45038e0b128a 0x1d62b689470762 0xf34631849b1af5) (w 0xf24682843b00da 0x10c41b880fb0132 0x6a4193829d0536 0x8ec35081788637))) (q (q (w 0x11642e289dd1a06 0x15b418d8e21021e 0xa6c03a86670c66 0xc7c1c786850512) (w 0x1d9c366804708f6 0x13aa03ac2790e26 0x9a0bcca1f1a56 0xffc76883650ab6)) (q (w 0x283c79b843a8537 0x240c07d80750132 0xc7c2a18d2b1c42 0xa6c490856d0d0a) (w 0x11c23d838f0512 0xc6e4a687670d9a 0x188c68181790e31 0x1d5c22085b90d42)))))))) (q (q (q (q (w 0x240a0bcc56d19d6 0x5e4202897500ea 0x248418d894508b2 0xa2431986670536) (w 0x1d9c18f838f0d0a 0x11c23d894d04f2 0x194c7fe40758d9a 0xf147f187ef0576)) (q (w 0x1c8c3728a4911de 0x11c1c885811fda 0x2524319876d0d9a 0x2720bcc2650006) (w 0xa26001894901f6 0x4c7208a351bc9 0x3fb4193894d15ba 0xa2446e839102f2))) (q (q (w 0x1db420e82650486 0x252436680470cce 0xcc71040478006 0x1a1403a802f0e46) (w 0xbe2a1876d071e 0x6a401780471225 0x25346358c2a805f 0x16d427740339206)) (q (w 0x122023c4ab095e 0xee46a2404986da 0x90c6ca4179864e 0xa6e179889c8513) (w 0xc363b3830d0875 0x5e13d8017159d 0x1c2c3518e6d1701 0x208443b82bc8637)))) (w 0x3238ff6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,231),(2,220453289377796),(4,131956496474304),(5,10470203527),(7,1148541613527793821),(9,38387232159435558610198569),(11,7221270710839123207531626120904709),(14,7969898756284883730496),(15,1878041178734206981),(16,1499289),(17,7969822190145161576581),(18,711638566622912537),(19,14362935479),(20,515042602433362833698198765704),(21,940871306263837854014535991342),(22,4169401058205624705053),(23,1085485720648736799),(25,1085485720649318430),(26,77380661330763833635692744),(28,4353724369459784974358),(29,3210012724991398977556),(34,31133049917344035582976022),(35,9445746394416597434524),(36,4685765761687045275668),(39,126457260597391),(41,549498531858325529),(45,217895582830802623460962123796),(46,77380661330765482903134408),(47,4516303814306330282024668053373694130427936772),(48,12952928328),(49,1153061707440644296),(54,109960826658825),(57,21762140573662811898560516),(58,132504104542334),(59,61964864567030738534408327),(61,7933005276387560652953),(62,4685909874674822783001),(63,554004883889045550),(64,8560262140434175893637),(66,65289410570969868984828037),(72,1085473625417703581),(73,29319698081410240984981529),(74,572010483352567839),(76,5829873737216290922518),(77,46691100963576236456541202091346264089),(78,463901000940593174),(81,72845898136035275568423069),(82,633902377990588240363077173404),(83,15099961385),(84,140202833535135),(85,5801001902343641559859117187842065),(86,38387564200846479581577281),(87,72845455265533977341075596),(89,14362935350),(90,4685959419219868516384),(91,11806208974137992618001),(97,123706400112664),(98,58337681405931764137042065),(99,93694961005834405560000519),(100,26598581888526260359053332),(106,7969822190145161552008),(107,2393485283571957786742675072081942),(108,633883637795502617563149607062),(109,111527244034444843116969992),(116,14906369893170816876600),(118,5192925804921125558693377942847689),(119,38084705520614419095715870),(127,8052809885670774479636778704879634),(131,1022615853110482839521607622678),(133,10779299433934358609316527681843013485578617552917),(134,69825498456095),(137,237502095654977),(138,3456776133339891872641972057149234950594150404),(141,61146779985817827149719797685241200684),(143,28413003779752412666183705),(144,77379554359468630516023453),(146,1153054009248383129),(147,1967626492089585010609918291681300),(150,14020912671778457141293),(151,4685981958111276482600),(153,8191327264457543114887),(155,118209782145156),(156,572019281996005436),(157,12416639016),(158,86869942214721),(159,572010482681241625),(163,572019281996005405),(164,4685981958111276630071),(173,4686004481607575781417),(174,51346624230808135353636740391420567608),(176,4685981958111478079561),(177,77379554490089513994887321),(178,508963388916269121),(179,131402243891334),(184,38387564200849228763414600),(185,132506252288184),(187,1148550409621012633),(188,292173496603566979558116925462),(191,8052809885670774479636778704879637),(192,29319698081404742487236633),(193,61146779985817827149733313980473409580),(194,5192928278382762059288727531167912),(195,4503234731599910820776388678795406),(196,3800421132488084480041),(198,9445746394416463192209),(199,314470925933212749247616901145),(202,139648580722753),(203,84628017435285879810891796),(204,7516782656),(205,279805582297442755326731616278),(206,208913853808700),(207,8191345248066774179987),(208,693273021577830168732083888135),(209,4685981958108659048473),(210,208915397484589),(211,99135754550050072937701446),(217,4685981958111276548134),(218,28715308972093318854197292),(219,5755956173027752525886),(220,38387748497130637547012118),(221,67128407272421823539428999220034797590),(222,1148550409084190895),(223,35893516861778361251836536578503868441),(224,927846536733384838),(226,1153061708447359195),(227,208915732897821),(228,999917878961758355),(229,314470925933356883129806815312),(233,7748194942240954539450896461865004),(236,864777999537676313),(239,1035942826683719814),(245,5755893097891809918993),(255,77380144799411770892738717),(260,18777455066105985320142322010513727513),(268,9445746397714998100121),(269,1967621539120760303886273182089236),(270,36876406930831790727045140),(273,9445746396066469249184),(276,7969961827575354613913),(279,106389051208817216626221087),(283,63144820406093088244263743635616890912),(284,8892344074404938571983),(286,1153061706769203359),(288,35666890756857810748227616),(290,18777455051243149394418089102080794656),(293,17531416839961858464342022),(294,77380144799410672321093833),(295,8052809885670774479636778704846853),(297,17115778057366089930669049318914293768),(298,10469777501),(299,5699612143593873329356354665783316),(300,4169401058205893099552),(301,3579091738698310975520),(302,1720444884026351671),(303,29319845722923422477189137),(307,1148550410023714975),(308,4685981958111478136861),(309,3578961118364050890772),(310,1153061707037728927),(311,123709689569425),(314,11437512786193770922015),(315,8782575543664582236356120462827556),(316,102),(318,7969822190145362927751),(320,11363464596172071837716),(321,1785012995462407642489164067422228),(322,208914457829467),(323,11363446578474758905861),(324,4685936918814521745449),(325,4685909874675762307097),(326,15385071003411884965893),(332,1878063174000279588),(333,59156893052107831233414890357938044964),(341,386263890838931677828006223894),(342,302093037066771034633950429225),(343,314470623701753339791605571609),(344,194069976997948),(345,1607815855713001497),(346,8855513642149189451959),(347,9445800424966601416864),(348,77380661308242536896733344),(349,1391668913397637124),(350,13208422760010325221414),(353,465552803321275668272209926019151584026649),(354,9408812373322172194969),(355,62129319641133),(359,26599061508385672509202437),(360,9408924968811823866001),(361,1035927981732978822),(362,130870573697653068282650665),(363,3579091737048708030493),(365,67102172214685994126139542),(366,15385070981971676954644),(367,7748194941032028638756079623569439),(368,4685977453959947149353),(369,9371450448682173259817),(372,1783457341564592145),(374,2271852729299684337516471925555249),(377,169328750559268),(379,131948912115776),(386,33852284393686771224117264),(390,77077913200375332196516015),(391,1153061708514058399),(393,279805582297415733729370046486),(395,58337681405932864185557137),(397,455617248347862551842549194817),(401,6308143856754945414511903656828966),(407,15975272216738207817766),(418,508963386768523284),(423,1022574139377333904683198504998),(427,196271349309532),(429,77380661294731738014490807),(430,8681183297549312869370135218167828),(442,572017630178107414),(451,34155733468820477248274461),(454,77380144655278988214927513),(460,92366560526392),(463,208914457788467),(464,1878051626175365161),(467,11806208971939439157273),(469,106389051208812818512216095),(471,3320765255821773938694),(473,3578961115065448996895),(475,96725429056284504185110548),(478,4501298318750255489056),(483,122113314269277611320746016),(503,77379554481080116186423441),(505,38083487868852574695555102),(506,1499160),(508,3800308533151081504793),(509,96718234826097957221376017),(512,106115691282591),(517,9445881505701738938527),(519,9408875429215654576311),(521,123709958054086),(522,864796144030818462),(524,5829873772953237913687),(525,8194861038365341794638088930426902),(537,279805582297442758076450619465),(538,314466089934835922396606816260),(539,106113140654152),(554,109957673066521),(561,115154538245350163896475721),(566,8191327264457543311495),(570,2292152473993263869903836656631825),(574,487303957835889037671412652044490075652140),(576,217899511876695434143658614804),(580,124826276857168573564903465),(581,115762653687042517458673688),(585,905324141086974097),(587,68627115144752459345166097558850994194),(588,8597218685024631701641),(591,65289410679057909577621637),(596,224306412503116),(606,8855337954478413062225),(607,93998668456996079970009126),(608,3984933619118803443792),(609,8560262140434176327816),(610,11437512784544503373846),(611,9445818464106941358256),(618,1387141674270138388),(620,4685909895569033396253),(626,124826276857160326758129737),(628,968384434159108228),(629,77379812753510446111588504),(635,486434393851101204),(651,33853243727977340482420752),(653,132505782591689),(654,8892344075504718643407),(659,4501419915940530069545),(662,72845344589573134576918664),(667,1927591222076440596),(672,732891939128536606404528775175),(677,1032473427639546520990541750278),(679,12617996333166656798742),(682,1906764406486890619787100750528532),(686,292180447927025247431390576660),(712,1013430327178879111),(714,34155733486843122967650329),(715,4501419918139956019236),(719,67798660490777698969958584889693700125),(722,106389641527145573267013661),(728,38386604799000266645168153),(729,69521204589664901790875782),(731,1085495068042207415),(749,38084668604606074516504606),(750,279807093454690244317713473541),(756,8302030239198604402814),(766,2398355983548819996704),(767,17531453724441157293981700),(768,13208332659427186671657),(772,12618126937555850543126),(796,8892344074404938391697),(805,3800358080443899633705),(806,8376907544552654404374835960995895),(808,7748415323678461416582051009650798),(809,3481957),(810,140754602934335),(816,216055712751622),(840,1387141674538827796),(841,4169455102501000265774),(855,4686022490505372688431),(857,7261414632850921311462992053370953),(879,111225344837137533896097839),(892,886432171481282662989499785299),(900,3320765255824928448516),(918,14093884494344268242975),(927,96717644530287598515855377),(935,7139687984253927488424075782569988),(936,7261974183562067064294937433808928),(948,77077876451004021852266653),(955,257512082308639522224418922528),(957,7159948112750666827519010422333449),(958,218254266122244),(959,1751935993403244575),(960,222652312633348),(961,224851335888900),(964,1878051626175365140),(967,217895582867781681650568708116),(968,11843318661460032880688),(970,17281748935912820717339926705188552712),(972,3481873),(973,3514641),(974,1033125766064871882756),(976,2629943),(977,106389641527148872808988745),(978,153387912511564),(981,3449113),(983,3514649),(984,3547417),(985,3219739),(988,3514653),(989,15637282888),(993,3547423),(1000,38387564173825981463207965),(1003,3547433),(1004,126035017979635242799349786),(1005,216057927548972),(1006,217707194990636),(1007,1783478785128718412),(1008,12986944725439058878496),(1010,101717107015704),(1013,240188780625143531241661005846),(1017,14056905430104797380628),(1018,442392),(1024,7261573110636117258354211385303138),(1025,222657145061452),(1026,3252549),(1034,3547457),(1035,767600205018230451037509443606),(1039,6247170346573896524352104800862214),(1043,93696104915636708129972246),(1046,2576145825245727450618361171550216),(1047,3481929),(1048,17281748995341499459411999600389832712),(1051,15385052969222434914345),(1052,3210026235790281138196),(1054,762589200153330994805817376774),(1056,1387139474911371289),(1061,999917328266616985),(1063,402911604467280789825864990475426308603908),(1071,77378373727311666556936337),(1076,29319698144468333557448726),(1078,107899876279781799720288264),(1080,101167351193623),(1082,3449191),(1083,3481959),(1086,106389051190797869844267039),(1087,232759326963745275909612183559),(1088,28413003779752413337411615),(1089,77077913344504814795743385),(1092,19608202243916197124102777795615334407),(1093,3481969),(1097,15237560108916392214578),(1099,2292152467645739166581436457361428),(1111,3320765255821304053764),(1117,5756068777312087449624),(1128,1387190602873372708),(1130,508963386768687140),(1145,869283245211238428),(1159,1013428677844066463),(1165,18777130473263230519975806581998821396),(1201,96716463916146683877253149),(1204,732891938021772498227228360729),(1205,86867928424473),(1206,1967626488462807551766030767562774),(1207,8296198800915111033563157859868692),(1208,1720444884563509310),(1210,140200686117036),(1211,1022576859644949537476464681022),(1213,3416421),(1214,34156213174255431224787012),(1215,1906764406486890619787100750528520),(1217,12618009843414641926169),(1218,1148536666665377990),(1219,3383639),(1221,3383607),(1225,3416445),(1226,194071050813500),(1228,36876222431866958167867424),(1229,4501442454831938248736),(1230,1720444884228038718),(1231,292182262275129489590734495763),(1233,12617996333166656643094),(1236,120410952949913),(1237,3383679),(1238,3137917),(1240,122113313990051685577596960),(1245,828762947421651070),(1247,65289927228437564365152392),(1248,13208400242012188368966),(1250,14563213336),(1251,3121473),(1252,9445777919610364362792),(1255,3137889),(1256,14130642861308324216864),(1259,72845455256526777952116878),(1261,1153061706769375391),(1263,2548021),(1266,1148519072331456662),(1267,1387139473971847193),(1268,2393564522011669832017055712854048),(1270,3514721),(1271,1967626492090138453476072975958048),(1272,18777313066952817363997812859194384416),(1275,15827743316089871400992),(1276,945889557857576023181557948438),(1277,101167351906367),(1279,9408812373322373521543),(1280,1720444882952658999),(1283,77379554359465331444269213),(1284,257520847020764166044382339080),(1287,106115691282558),(1291,14130714927699797540944),(1292,3023207),(1293,3320765255823988736044),(1294,1013430327178879126),(1295,77380661164109754017243289),(1296,118210990096519),(1297,105563585773629),(1298,106389641527147772021833753),(1299,11806776492014082392096),(1300,1148536666664984729),(1302,3416373),(1303,693275741144415467583859531798),(1304,140200551833772),(1305,19647258430255639380131872),(1306,88520954478656),(1307,571992890495205405),(1308,3383655),(1309,62129319632937),(1311,1396163717603188767),(1312,3449175),(1313,222105241501740),(1314,77380661308242536426627225),(1317,108203214782563847118676038),(1318,1144045712428294318),(1320,77379554463061318557016224),(1321,1148545463429554359),(1324,85837312131222542831747084),(1325,84122774044702),(1327,1612345297286537254),(1329,26296534932603932728623129),(1333,169882734526524),(1334,4501419918139955904532),(1336,125731532119097580047204360),(1338,65289410566464070132859025),(1341,38386973855494326018605088),(1344,314464577670684702645296709670),(1345,77378373727299019958263911),(1346,1022571721747150195846537592854),(1347,12415582232),(1348,9445881507352080015471),(1350,77380661164111953577377937),(1351,707149264137011332),(1353,14093884496544566927454),(1354,17248010304),(1355,12416393256),(1356,38386789266442103520952352),(1357,38386789266441003740692511),(1358,7969822186295728988181),(1359,96718751334929821528743961),(1360,3449161),(1361,10920801285197929955353),(1362,2109610787560398836092709978243080),(1363,2109610786955935926285395525107720),(1364,2109610787560398836092710112460808),(1365,314473645684251975838515740710),(1367,900803498021822473),(1368,2140029502323630850052),(1369,3449129),(1371,111527244034444843116970020),(1372,314472437459624835183314337840),(1373,292183169117086185146678820896),(1374,36875816589985437895327776),(1375,36875816580976039080460320),(1377,1387141674337493028),(1383,195719982514217),(1385,3121495),(1386,3514711),(1388,10920940896786848227366),(1390,38386973693346595008200735),(1392,77380144655275690619568285),(1393,131953610039350),(1394,4501442438887274643485),(1396,19647332235249631396888596),(1397,106389641527147772022104089),(1399,1906764406487333341657515841339414),(1400,196271013724220),(1401,1148549861476065481),(1404,3514697),(1406,1013430327178879174),(1409,9445602261634255151261),(1410,986407080079646870),(1412,999917878961954975),(1413,9445818464106941120684),(1414,549700692219197856098387468438),(1415,131954817998920),(1418,77378373745326616365760657),(1419,292173496603584994507925798944),(1420,3320765255824928448533),(1421,3547447),(1422,812122821504678280811744927752),(1423,99136086609449551411879961),(1424,3547445),(1427,217709342736460),(1428,140202632290487),(1430,7932964725840985636894),(1432,1148538865956675741),(1435,267426484172910318936398544964),(1436,10920981455023158779945),(1438,26599578017212039795253267),(1439,900799097895395409),(1440,1967621539120760303886273182072840),(1443,3481897),(1444,633898145016018457555503407249),(1445,12986944728738331598873),(1446,106115557081245),(1447,104465954168855),(1448,1153061708312879287),(1450,2292130182306811347526169462489096),(1452,130869466744369514490789896),(1454,195720653889604),(1456,86869942214751),(1458,1022565072027804383796517068822),(1460,38386789266441003740880928),(1461,208915397484604),(1463,141299996352662),(1464,84628054252200188107096069),(1468,38387490413869084560539692),(1473,7969961814377993674887),(1476,1148524020201087142),(1477,77378373727311667630702749),(1478,111225861386506744732450857),(1479,3449189),(1480,36876074862416866459361321),(1481,77379554463061318959358109),(1482,77379554476576516559077533),(1483,131956831412335),(1484,8855401035659521876039),(1487,9445818439364708130973),(1491,1148541614534877334),(1492,963870386419851397),(1493,63477898356985088577031112086896042078),(1496,1878060425221472292),(1498,208915732856892),(1499,131951059410985),(1500,103366958029716727928602697),(1501,314466089676631048810945503257),(1502,1787959290313760772),(1506,12618036865012607426579),(1507,106389051208818866430148639),(1509,96718234826097957221507104),(1510,3023129),(1511,25993897505195122300600324),(1512,314472436869256960633098190880),(1513,1787969185918369801),(1514,1148536666665394383),(1515,108202698242201285109932073),(1516,1148536666665377993),(1518,62871559003799304453365893),(1519,1720444884026662999),(1520,208913585365052),(1522,7933005262641651941521),(1526,208913383784507),(1527,7748791630851748451635522859499567),(1530,108203214755541699262603271),(1532,886400735277397600364078424137),(1533,1072087508490742223327675457544),(1536,1603340847951962180),(1539,8228216230858358964254),(1540,71334740861516989435453573),(1541,106390158035981836896297033),(1544,1819489987478298665),(1547,11806208973589243494431),(1548,99135754568056224505602065),(1549,1711563578450255917),(1550,59380540563497),(1551,17281748935912820717339926705188536328),(1552,968378385771577503),(1553,945889557857517472536567668761),(1557,1148550411030372511),(1558,140754603065407),(1559,97020982933966261701959712),(1560,972895730502393991),(1561,1785012996067018162277865350152212),(1563,8892402629996791210129),(1569,1878058225392558125),(1570,128452537793668148296753200),(1571,240189082487614001732624154655),(1572,11843381719552337100862),(1576,59487456041162078251922754660907933734),(1577,9445602261634254364733),(1581,38386973855494324206436383),(1582,2941239),(1584,1824027674583752780),(1585,1785005566613209172068741805162504),(1586,1783495277937418316),(1587,106390158035981836895903769),(1588,53171087447980973057232204014515642393),(1589,122609975935006),(1590,1445725307293909054),(1593,1148536114828992671),(1594,1657386792259289136),(1595,999917878961954963),(1597,1967626490880917445407372778569736),(1598,981902929958609095),(1599,8194385653371804626771605465694230),(1602,3394493674327682392096),(1603,12986944725439259844633),(1607,9445881515601102094542),(1609,314472437348885818448208920608),(1610,1720444884563640414),(1614,1603338648525840457),(1615,93696104744499372198453273),(1617,93695551342177711003418671),(1618,421967249968927848407219898209318868238340),(1621,208915397443649),(1624,12986944728737324933137),(1626,38387564223371075929210960),(1632,208915733028956),(1633,1459208065542299657),(1634,123709487833241),(1635,16106659881),(1636,19647369056666439204921348),(1637,1787946096174227460),(1639,311995044452680430796992290846),(1642,111225344855152483302244369),(1644,108203214796074095909396553),(1646,7969822190145161560199),(1647,2495028564418346339810553052266518),(1648,2393564522011669832017054236147734),(1650,140754602672223),(1651,140200686108767),(1653,140202632290494),(1657,1148544361770131625),(1658,7139648369266013069698183092076576),(1660,77380661272213188444094647),(1661,77380661272213188645421239),(1662,1842020078028251140),(1663,56826890376898315890425389822840610820),(1664,693273021577870709375000322068),(1665,2231322579063310946033274303594518),(1668,314473646385435442613838397520),(1669,77380661294719091550183581),(1670,3800421132487614603289),(1671,77380144848956865694474416),(1673,1603343596999467044),(1674,35666890756857810747916310),(1676,1085491220154228896),(1677,77380144799411771564171424),(1679,1387141674337493012),(1680,7583834153),(1681,8302034753247350628512),(1683,84628054391824421409234969),(1685,140202162528415),(1686,77380144799411771899830473),(1687,9445818439364641030301),(1692,118761685901462),(1693,1387144422109716500),(1695,13208377720715449393231),(1696,11437512784544503423001),(1698,2393485284176568275008928950255638),(1702,127558449897625),(1703,572019281995767863),(1705,9371981886635228192809),(1706,122060287959175),(1709,118761685573767),(1712,693273021061361875310730199057),(1714,1720444884228038750),(1715,1387144423384997908),(1716,106389641527148872540037137),(1718,96718751334932021088870425),(1719,77380661308244735987212496),(1721,111225344864159681416273961),(1722,314470019017617729175188652064),(1723,38386973837479376276873238),(1727,96717644530288698296041503),(1728,72846340934460285912645768),(1730,10920940906132629954585),(1733,17282053251296826103403107055718154262),(1734,1441205211435089945),(1735,8744801644813093511366),(1736,1153061707239055519),(1737,421967250110904715632781582166451569082372),(1740,591805464962424588981524570308),(1742,38386715538020300621275180),(1743,77077876473537964384174254),(1745,123709689569481),(1750,8302034750497363517593),(1751,1878051625906880557),(1752,631421964071222995437049077910),(1755,2398355985748178763796),(1756,255044967753976253774043537433),(1757,2292169806060655839924442538180616),(1758,195720653889577),(1759,4685981958109330333737),(1760,10920801285198399741960),(1762,1153061699789250623),(1763,10469187605),(1764,14094316844858177626215),(1765,34155733486843122967609376),(1766,8486502191785355886792),(1768,15680808885093716000848),(1774,63477573697282085089167694072077672470),(1775,77380661308244735987212448),(1777,77380144799408473028944017),(1779,93393873249063318258499606),(1780,8486475169636828758163),(1782,1612349146651091017),(1784,103367511432038939214684179),(1785,34155733486834874147143705),(1786,103366958002694580072947734),(1788,255041944922841821394422251542),(1789,13577312588993487282217),(1794,1153061707037786271),(1796,13577312602188096593959),(1798,2576168111189302646918382388240409),(1799,4685765761687045406742),(1800,1841994790066077702),(1801,103367511418528140332621849),(1804,693273021577870709375000322056),(1805,12986944728738331992096),(1807,123709488029855),(1808,14563328024),(1810,2393485283571957786742675004956694),(1811,14093884494344268292127),(1813,123323420617480157389914137),(1816,1396163717401862169),(1818,1396172513494884393),(1822,1337638915230064681),(1824,572013781216264233),(1825,693273021061321342364328034311),(1828,1022566885453503851782761398297),(1829,103367843486942513972305945),(1830,86867928932439),(1832,15100870713),(1833,3800258986957171122180),(1837,999917328065290399),(1839,34156250045217882449068076),(1843,77682892722613245707739286),(1845,38387453524891685003911241),(1848,695755551375809803273168797718),(1849,38386863157014934019563545),(1850,1387141674337452073),(1851,421967249968927848407219898209318868262916),(1855,14093884496543895789647),(1856,7708197094129817304850264232083460),(1857,89464347867014655639887880),(1864,25502253115),(1872,29319882571375023732670508),(1874,1787976884513071108),(1875,108203214755541699262930991),(1878,13577312602189103489072),(1880,1013431426824650909),(1881,123709890871453),(1883,224851805773830),(1889,68625127698887795788671582521348784215),(1890,106115691372716),(1891,869295895434592406),(1892,89464347826477860678443013),(1893,562167573716861966080411251371149394911236),(1896,1153061707239137463),(1897,108202919607636518030991401),(1899,111225344855152482161532969),(1900,1819489987813892140),(1906,1603340847884345380),(1908,208914457788481),(1916,84628054391824971097939993),(1917,105015642783903),(1918,9445881510102470025350),(1923,8892344059559383851165),(1934,257522661258232974810745610247),(1935,1085495068646375608),(1944,132506252026009),(1945,15237542090120239046726),(1946,140750978621593),(1947,77077913376017366998450333),(1956,35969122225274466014298144),(1959,1148519072331563174),(1964,38386973855493774786396215),(1968,126456051982423),(1970,9445818460805654773935),(1971,9445881489758484668569),(1972,77378373727307819205763225),(1977,31133160660864922755940356),(1978,9408924968810615922845),(1981,19647369106213181461676036),(1992,1080995317645164711),(1995,1906764406487333341657515841363975),(1997,1000352269977413360075713994784),(1999,217895582867718631255785504776),(2003,67102135271650004401569934),(2004,828762948294140054),(2008,9445746396615687774361),(2009,122113314206227216940335136),(2010,1387139474911502377),(2011,1080990367828746281),(2013,32521266254068755838945609060945110130692769259556),(2019,1842034374364053553),(2028,70125999545369695016329352),(2030,3210026235790281138201),(2033,1387141674337493033),(2034,1337602078436261908),(2036,1906764406486521684905626559496212),(2037,38386641791573103424757791),(2038,11274756151),(2040,33852284393686771089858576),(2041,31133049917339088586063880),(2044,1607818056078491668),(2045,13208332675371313324073),(2049,8855473093258928529472),(2050,77077876473529167418736814),(2051,103366958002694579468787734),(2053,8486204919017993150497),(2054,106389051190796770332639261),(2055,1603411766384336932),(2059,84628054252205136379322373),(2061,9445602264933327044641),(2062,15052980062794308763721),(2063,14093884491596093415511),(2064,1365185175439622160390),(2065,9445818463007429754929),(2066,11437553330685716389913),(2069,103366958029716727928135687),(2072,1033125767164584837124),(2075,2089320948503085722373036492136455),(2077,900803494868099159),(2079,8302034753247350628509),(2080,118210453495967),(2083,693273020434023940974337753095),(2085,84628054252200188107210757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2351709 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d64b187a104e9 0x83c7b48f650719 0x1a144e4420f863e 0xc9620e82650eda) (w 0x248a19fcba90045 0xeec58b43439476 0x90c1918e348697 0xd3617586de8647)) (q (w 0xd561e285a70f11 0x3b2a1acc1030191 0x40c7248e4b1bba 0xdde4d589870b86) (w 0xd621c1ca310ead 0xe260f483c501c6 0xe364c389ab13f1 0xe4e2e186a31925))) (q (q (w 0x6864b781a11d6d 0xb0e2b88e130585 0x261c51c8a4b0a99 0xe6e2e086a508be) (w 0x1ebc4f6904b0e9d 0x15c456a902b0ae2 0x170c351838c8747 0xe962e5872c871b)) (q (w 0x5e61eb810f02f1 0x2b0a125c0410495 0x140436c42a5854a 0x2bf42c884768753) (w 0xec600184af0af2 0x8da1dfcea708f9 0x1be211bc4db0776 0xf0635186ff1b92)))) (q (q (q (w 0x10b21e4cc7d1309 0x237205ec0bd017e 0x17c52143eb9b8e 0xfb6081855480bf) (w 0xdb438a81d502f1 0x405c3c083c682f3 0x8ec0d943f186fe 0x33d443e8c468367)) (q (w 0x3940328f9e87ef 0x1f5c2a083f080cb 0xfc61bf88150f62 0x5643228c450f59) (w 0x19b403888971236 0xdfe0fa837f05fa 0x22ba204ca170e85 0xa5c48944178492))) (q (q (w 0x109659f84bc852f 0x10a601180790019 0x24ea215ce4d128d 0x10be5cb82791cd6) (w 0x61203cc0791225 0x1d8c1c88d4d0b0e 0xe4a0c2c00319e6 0x37a421443938e22)) (q (w 0xc1018123137e 0x37a2101c5810722 0x4762c08003023a 0xc0918499137d) (w 0xada214c5810722 0x1bac58583cd039e 0x170c350897109b2 0x251c735848b11de))))) (q (q (q (q (w 0xc7c2b68e21041e 0x1d419286851e62 0x248438981430722 0x199c4a5876d0042) (w 0x17a03ac43704f2 0xed43eb8277060a 0x21ec084806900de 0x3fec6fc8ff30c96)) (q (w 0x199c389832708b2 0x307434d822d0486 0x1c8c214890280bf 0x50c4a28e21005e) (w 0x1db401089210722 0x244c7f6805e80d3 0x248413c841d00ea 0x252c03484370042))) (q (q (w 0x34fc29e841680bf 0x290443a855714be 0x2ac3de87bf003e 0x34406a8089118e) (w 0x43c00682a30966 0xf3450784b10b72 0x11c0528903067e 0x287c22088ef04fa)) (q (w 0x25340c28f67038a 0x28d44a38a830b0e 0x1c4c0018391083a 0x11642a186650d9a) (w 0x30744898f351276 0x84490805f0d1e 0x7b4463401f84f2 0xf1450f8dcb063a)))) (q (q (q (w 0x3d9c12a88ef0832 0x7c2b78161129a 0x244c79a893b0722 0x248402f868f183a) (w 0x187200fc2790042 0x16e41e281d7132a 0x3d9c01a825511de 0x240c0a18e210006)) (q (w 0x143c00f89450406 0x30744898f351276 0x9e401089210d1e 0x172c684403580be) (w 0x143c01a894d0e4a 0x80c481893b0cca 0x244c79a801f128a 0x248402f868f183a))) (q (q (w 0x253201ac2790042 0x28d44a38a8300ba 0x7c4a28e21006a 0xc0a1841d1e6a) (w 0x1a3c60e89130722 0x9e4010892100be 0x34241018b60803f 0x24ec217850f128a)) (q (w 0x244c33286cd0006 0x248402f868f183a 0x1dbc4a382790042 0x107400f8a950e4a) (w 0x11ec2c4801c806b 0x244c00f8a95006a 0x248402f868f183a 0x7620e82790042)))))) (q (q (q (q (q (w 0x7e0618e510731 0xd61168fe51b81 0x131a02fc2931225 0x109a034c757144e) (w 0x2afa037c3bb06da 0x267203ac5a703d2 0x26ac74881a5077e 0x221c44289931472)) (q (w 0x32d436c85a30b3a 0x143c392868f0c66 0x29633586a30e16 0x2ae34a85a31969) (w 0x23a2061c0192061 0x12c206ac1ef03c6 0x35ba0c2c5ef0bea 0x2f8412d42038eca))) (q (q (w 0x12e02581c0841f 0x8a20e0c45511b9 0x1d840e242298afe 0x9de3328d3e838b) (w 0x220a13ec003081d 0x7ec03b42938b0a 0xade1b78fe280ef 0xc3215cc5770571)) (q (w 0x100c0de430d8806 0xc960018c8e837b 0x361219fc57310fd 0x1c2c0ad43918cea) (w 0xe66109885e82b7 0x34ba1dfc56f10d1 0xdf4551440f8eda 0xa1e1be8286882f)))) (q (q (q (w 0xd3220cc37d202d 0x15c45dd434d8cda 0x6e61b681b88853 0xb721cdc7110735) (w 0x15d41bf42dd8776 0x10be389888886ff 0x1652009c6690025 0xde41e344318aea)) (q (w 0x10de28a8474878f 0x120221fc5750bb9 0xb34122444b86fa 0xb361b78322848b) (w 0x2da2191c36d0695 0xdf40d0434b86e6 0x9d61b682748343 0x1dda157c36f055d))) (q (q (w 0x15d4049437386f2 0x6062ba81808127 0xc6a161c7110585 0xc9c63f431b8cca) (w 0xd761b8835c889f 0x244a228ca970e45 0xc44489445b8d0a 0xc5618a89128623)) (q (w 0x244a11ac2351225 0xc744894307860e 0xc7e18f8912863b 0x244a232c6891225) (w 0xe04489438f871e 0xc8619089128703 0x244a184c3091225 0x23448940898112))))) (q (q (q (q (w 0x23e0478912811b 0x244a041c0831225 0x21c489425184a2 0xa3e1478912810f) (w 0x244a14ac2951225 0x99413042918522 0x119e132868a84c3 0xb7a132c2650729)) (q (w 0xeec12b42df8e16 0x26e1bd809a84af 0x2f1a129c37b04a5 0x23c25143958b3a) (w 0x2c8456144698afe 0x116c2c38f1e88d7 0xf4740446f952e 0x105c1c88dc105e6))) (q (q (w 0x3fc201ec071045a 0x11c613f827b1836 0x10e4239c2511699 0xe0409a83fd06c2) (w 0x116c1c784ea8873 0x7449a44758eda 0xa8223bc00311c6 0x36c2150c3150612)) (q (w 0xc260fc81230bf2 0x359a1d5c5030755 0x2fd40a7447d8776 0x18bc68d81de8903) (w 0x158407881b9039e 0x28042dc8d550aca 0x15e43b580030e1e 0x8e62bc823883bf)))) (q (q (q (w 0x120e4a285e71205 0x32a1d4c6a50751 0x2a3a021c0cf0086 0x4a40b681691706) (w 0xf641fc40238046 0xa8437640cf855e 0xfe61eb8db68543 0x2d445c48bd91f21)) (q (w 0x1843b183850d9a 0x2f5a242c47b0006 0x262c51c83530a8a 0x113a1a9c2430e22) (w 0x113e59388031d4a 0x1cdc39d87270d2a 0xd4c3f444878776 0x19a43198327056e))) (q (q (w 0x1fbc5a38b3886a7 0x22ac0ce8bd68917 0x6763f48b211472 0x116c247c75f08a1) (w 0x126e6ad82628933 0x92a04ec1030139 0x19244ce8bef07ca 0x21cc44388b10c8e)) (q (w 0x92e392870b0d46 0x28e44d583c11125 0x8ec62843c18e16 0x26ac5d586510b72) (w 0x11f211dc6a31472 0xb6413043e581ba 0x3bec0e189d685b3 0xa5c169805e8387))))))) (q (q (q (q (q (q (w 0x21ec3eb8ad885a7 0x6247fd864b083e 0xde422c866f0486 0x107e1da86908313) (w 0x1a541798e110951 0x2f145e944ab8d26 0x325475381b4895b 0x18cc5bc87431382)) (q (w 0x18ea0dac7250e16 0x2bc4118c69b0462 0x982257c3c30d36 0xc647a78ec700a2) (w 0xffc21d830d063e 0xa42186c38100a3 0x17b44814235846a 0x14a434e86ee8633))) (q (q (w 0x14f41438cfe896b 0x3225bcbb90e0e 0x3642041c0790106 0x3f1c25444b98bf2) (w 0xc261e68308897b 0x12c2117c4ff045d 0xcb43ec44c78162 0x1ecc3ed817b0e52)) (q (w 0x19320bdc3030fce 0x46a196c3cd1512 0x13262ce85a30e62 0x60a266c68f0751) (w 0x1a3c5b58ee90e4e 0x12c20c1c3cf0776 0x16bc2d683c98792 0x17943b28d2d0aee)))) (q (q (q (w 0x17c02a82d2899f 0x31618e80c485a7 0x23406284730529 0x482239c381063a) (w 0x48610b8441060e 0x10ac0ee8e1b0585 0x12c2268c9471206 0x46404144d38a52)) (q (w 0x1f841fb411982de 0x135e0d08e2a82df 0x60008ec91079 0x30aa026c04d04c1) (w 0x1cf448e88fd180e 0x13861938fb489b7 0x165a271c3b517d9 0xf441fb44e78776))) (q (q (w 0xb561dd82d487ef 0x2392264c88b0991 0x13be47088db1b96 0x23fa278c3bb1445) (w 0x35606a88eb03ae 0x7ec29684c70199 0x33429084b0819b 0x3e9a066c3210a5a)) (q (w 0x148405889d70bee 0x5b2058c1fb026a 0x20c263c1f90246 0x131a279ca97023a) (w 0xeda27aca970112 0x3321dbc8151642 0x1ab46ba40cd83f6 0x411a27dc5c709fe))))) (q (q (q (q (w 0xcac40781170f56 0xdec57484271866 0x45e04a84fb0f4a 0xcae2b684f30381) (w 0x240a27dca97098d 0x231c46e8e2109ea 0x150c0fb81f503c6 0x1c4c08585fc89eb)) (q (w 0xc9c1b683f907ae 0x3ec06b410b8776 0xdec0bf8c3281af 0x3cc1278cca82ff) (w 0x27b443e8b2702fe 0x363440788130f56 0x5fe1bd81f50776 0x10d2127cc6d1b19))) (q (q (w 0x1240dc824f01ca 0x7d41dd83d90e1e 0x10b426684bc886b 0x218c42e88151116) (w 0x15d40bf861f07a2 0x19ac28783bb06f6 0xfd40858920899b 0x1a4c3c88c688a13)) (q (w 0x17241ed83d1097a 0xdec2ba84cd02fe 0x62c284866b0a1e 0x9e42ce85a304aa) (w 0x133609d8c72897b 0xf3c17c80191ced 0x10b46518ac308fa 0x205458d8b211b1a)))) (q (q (q (w 0x142e1bd83270776 0x187c2ed863317f1 0x19ac287886310f6 0x109c18488dc8a1b) (w 0x14341b688150a16 0x253426689210e26 0x168c1dd80030a86 0x240c19582790b3a)) (q (w 0x252c27a893b097a 0x9e449d80a504aa 0x21c26143099296 0x1c8c73381370abe) (w 0x6142be84650276 0xc9c38980d6830b 0xd7c6cf44bd86f6 0x21c112805f04a2))) (q (q (w 0x399c5ec813711aa 0x248409d81850e46 0xeec001837b097a 0x17e2be84651296) (w 0x62c04a894d0a12 0x95427a82790776 0xf9401840958612 0x28cc4068225145a)) (q (w 0x1134463830107f6 0xc9c1dd80810142 0x2cc41e4403186da 0x2372018c94b0062) (w 0x34043803109f6 0x27fc26689210392 0x13d42cd894d18d6 0x240c2be846504aa)))))) (q (q (q (q (q (w 0x248409d87228063 0x1cf46a787730143 0x11942be80950062 0x107413c894b0612) (w 0xf3467c40318c0e 0x1c8c639890302fe 0x15d43af845b0276 0x32943da8496812b)) (q (w 0x64123898b177a 0xc8c574880b01ea 0xdec03780390bfa 0xeec25e8713064e) (w 0x8f415186550033 0x248425e890318d6 0x168c1dd809500df 0x95427a893b0b3a))) (q (q (w 0x4de2d3894d0ebe 0x4dc46e8e21091d 0x116c2a18279129a 0x27ec12741378062) (w 0x199c24642518e16 0x2f4c3be8aa108ba 0x363407280df101e 0x182c63289fb022e)) (q (w 0x248409d813504a2 0x168c1dd8543086a 0x45e08689030b3a 0x45c46e8e2109e5) (w 0x24ec48184f50656 0x4dc086825504f2 0x4ec03741178a86 0x1d7c247872311ba)))) (q (q (q (w 0x95413c894d09ea 0xeec2d3803108b6 0xc608b857d0b3a 0xd942dc83cd049d) (w 0x248409d81350aca 0x434481857d086a 0x2a5c04784c680df 0x240c385806f11ba)) (q (w 0xc4086825504f2 0xc62d181170afa 0x149434e8a4d0541 0x12c420684071df6) (w 0x159c69c8b0506ca 0x116c001813b026a 0x37c255406f8afa 0x1b84756803f1c12))) (q (q (w 0x222c58e896902b2 0x28b45508ab30f56 0x27c4406880f1022 0xbf42878b551796) (w 0x1c41dd83790cee 0x1064664403f83ea 0x13fc2e487b112da 0xde41fb8a1b10c6)) (q (w 0x5fc1e883db03ea 0x4de1138a08822f 0x9461168ff9159d 0x19bc0388137022d) (w 0x9e449d84551206 0x4de3af8d90822f 0x31ac09b80931241 0xfc4a581a9129a))))) (q (q (q (q (w 0xfe2ce893b08aa 0x2f3c1f8887b17e9 0x3e7c0328a2f01be 0x1c2c11686330136) (w 0x19bc038803f086a 0x6a413c893b08aa 0xeec1bc8543022e 0x7d401885a30b3a)) (q (w 0x132c8118372807f 0xd6c3914093888a 0xda435f82608137 0x28c41c1855f022f) (w 0x149404980a3093a 0x30c404d85ef0962 0x1eec4a5875f17b2 0xc1dd8d210cd2))) (q (q (w 0x2534490857d08f6 0x9541dd810d097a 0x992051c59b03ea 0x1a0c3af87230136) (w 0x15f420e85f9198e 0x21d440042a19206 0xef40e98b791166 0x1c2c39286690c66)) (q (w 0x16e412783cd07a6 0x4d438581f506f2 0x2d20e9c4351242 0x3024463868d05f6) (w 0x3463e80810a36 0x74c09981c90ac6 0x4d45828cc70d06 0xa844a684351242)))) (q (q (q (w 0x95413c80a31206 0x50c0fa803f0afa 0xc42d1859d06f2 0x78c085403f8b36) (w 0x114c325893a8147 0x2d404284e8816b 0x7e409182c5033e 0x2534051890318d6)) (q (w 0x23741fa89210512 0xfc710825504f2 0x166c2a185a70776 0x2fec43140318062) (w 0x16041c58022807f 0x2162fc81368047 0x2d63b5824d0761 0x25345a38811153d))) (q (q (w 0xbec101806b04fe 0x2e4c0c68903118e 0x19a405a84b10a52 0x15e411c876b045a) (w 0xde413c894711ba 0x4ce05a84d28217 0x251c11c876b1f62 0x253407d81b8826f)) (q (w 0x80c48181d90e26 0x14a45c9818d1242 0x2d439184b10276 0x23742bc82390ed6) (w 0x42c22d8279128e 0x240a085c41d026e 0x63c49084831612 0xeec2a18d4f026f)))))))) (q (q (q (q (q (q (q (w 0xc920c6c37b0af2 0x1d842f2862917aa 0x15e40c6894d033f 0x9e44a5894711ba) (w 0x1d846ef418d8216 0x24841088d4f129a 0x8413c894b128e 0x166c085818d0b02)) (q (w 0x70c610410b8062 0x2bc130800d18ee 0x12c404f808100ee 0x2c1429980b103f6) (w 0x1de3418003026a 0x20609d81350635 0x109a04fc2e5052d 0x15e40cf40af9892))) (q (q (w 0x120c3858e268163 0x18a44d5894d0b72 0x34ec29487e90406 0x8e43b580b50962) (w 0x4da0c6c5790a86 0x252c058894d0092 0x15e41dd8543031a 0x2532024c37b03ce)) (q (w 0x14a44908203146e 0x2d439184b10276 0x15e422d82390ed6 0x24840408902826f) (w 0x2c44a68a37031e 0x371c02481371296 0x23bc46e81e706f6 0x1261dd8279128e)))) (q (q (q (w 0x2c4314851d0265 0x2062bc87610bca 0x42c018859b0091 0x2c61ef84828093) (w 0x2c4057870b1291 0x18a431885b9039e 0x1dac05a84b10a52 0x160400185430472)) (q (w 0x42e01089208163 0x1c94058894b1b7e 0xc1dd894906f2 0x251c040894d128e) (w 0x4ce237894a8163 0x844908d4f1299 0x204058813304f2 0xc42cd8049128e))) (q (q (w 0xdf428881be8063 0xe6422d81cf118e 0x1841c285b7081e 0x2e7a024c76d0d9a) (w 0x4fc1578903071e 0x1db433380491242 0x9e44a388dd00c2 0x1b3401888ef125e)) (q (w 0x62c12a89468093 0xe3c39140498092 0x4ce3b6845b0163 0x2c844bd89930079) (w 0x216407280df0fae 0x32c463d896d10c6 0x6c457403d8a22 0x31ec22b845d01a6))))) (q (q (q (q (w 0x172c554896d154a 0x73c46389030a22 0xe1457083990122 0x168c2ce82af1242) (w 0xdf4038866f04aa 0x15b47108279128e 0x24bc3b686cd00c2 0x26ac1d281b48037)) (q (w 0x231c65888571472 0xbc2e589210732 0x18cc25780911206 0x199c12a85a30b3a) (w 0x9e44a387250e16 0x1b3403085431c42 0xe3c018892f0eda 0x150c024892f0036))) (q (q (w 0x1a8c204401b8062 0x2adc5c640498e16 0xb346ce82f5044e 0x1a8c336836f0486) (w 0x4de018892e81a7 0xff409a81fd01b1 0x168c34980d281b3 0x19b416683e907c6)) (q (w 0x1340e640d38d46 0x4d40fe836105b6 0x9542dc8b6107fa 0xc4a4838502b6) (w 0x13841438ca4809b 0x12fc3f4882701ea 0xc9c1be870b0912 0xb341f483e30486)))) (q (q (q (w 0x34a09fc6a30cda 0x248409f85bd0b8e 0x1360018949009a 0x11cc14a83cd0365) (w 0x2522069c08d063a 0xd244a58003025e 0xb6c1888b0c825f 0x2d8409a81fd0872)) (q (w 0xe3c12a812f0b72 0x252c0528148825f 0x4fe49080031292 0xb1c3478d9d0091) (w 0x171c39285a30cca 0xdc409f85bd0c16 0x2374026812f1242 0x126001894b1292))) (q (q (w 0x251a026c3c30501 0x6e00d81370092 0xdf4567807110d9 0x1440de8b4c8093) (w 0x9540018385129a 0xbc01940518eda 0x14602880339242 0x156c391848508cd)) (q (w 0xe141ff8b2906ca 0x31ea097c7630006 0x4fe2dc8c6b03ba 0x52622b845d075d) (w 0x4bc0c6ca3b1241 0x25244a680511296 0xc3401940518006 0x95422d831f1e6e)))))) (q (q (q (q (q (w 0xce4a687630006 0x4fc3d68dd10eb5 0x2d3c418413f82b2 0x2d6209fc13f0292) (w 0x187c1b2886301e2 0x2f3436c418f8b72 0x1d6c07886a102a2 0x20aa0a8c18f06ca)) (q (w 0x52419d848d0532 0x1b409f81510672 0x231c28a81c11276 0x121209fc6650d1e) (w 0x77409f41518afa 0x252448185a30b3a 0x5444a5894d0006 0x9541cc80d907fe))) (q (q (w 0xe3c4a687630066 0x31ac685890281b3 0xed426487ac827f 0x5461b880c902a6) (w 0x3a452183e11a81 0x10bc0a880df0f02 0x70449d850f087e 0x774163868f0e26)) (q (w 0x18cc332820901f6 0x1c8a0a8c32706e2 0x4fa0c7c57d08ca 0x63c4a6825502a2) (w 0xcc4a580d91242 0xe3c4a4894d0ec6 0x2374001892f00a2 0x6e4a3801b0062)))) (q (q (q (w 0xce27f89d11cfd 0xf2028c1fd0871 0xf603581f30cea 0x264c5a382f308e1) (w 0x1ea43d68a2d12f6 0xed41f38a1a81b3 0x12a475b80c90aba 0xf0c064413f81f6)) (q (w 0x3ec254813f1d6e 0x2de44bd8230827f 0xf2c0a783970f52 0x3b14763843b01e2) (w 0x12cc3b886a1096a 0x13b46e641518c66 0x15e400184130c52 0x252c0a388ee833f))) (q (q (w 0x252a0a3c94d04f2 0x6ce4a682791506 0x6d65c583111d89 0x16e40a382170365) (w 0x1dbc1c7818f033e 0x24bc2cd801b0102 0x68c49041b38062 0x68e4a682791296)) (q (w 0x1c8c2b08495033d 0x82c48181a3070a 0x2042bc862b0c52 0x6c2cd88dd0ede) (w 0x67c2dc8146833f 0x51e00d859b0102 0x2e5c5db870b1571 0x67e4a682791296))))) (q (q (q (q (w 0xc1c284670e45 0x368c7db819e837b 0x18c45ca85b909fa 0x51c10b903f07de) (w 0x2042bc80030ede 0x51e00d81b30b36 0x24ba0adc5b902b5 0x3cca0a3c031028e)) (q (w 0xb943f4847f02a2 0xd44f38f9f070a 0x1684116892104a2 0xbc337870b078a) (w 0x2044a6827911de 0x11ec55780a7039e 0x18e409986cd00c2 0x371c31485e71206))) (q (q (w 0x14a4318821711ba 0x15e411c80b50962 0x166c00d81470ed6 0x4da00dc031125e) (w 0x24ba00dc01b003a 0xc447d44031803a 0x1461c08051026a 0x286c4ce89ad09c5)) (q (w 0x2d6142811a8103 0x8d208dca6b09a9 0xf0c3ee4135810e 0x3b647d94137876a) (w 0x390c07a80670f02 0x7d410d83b702b2 0x218c3d888150a1e 0xeec5b4414795d6)))) (q (q (q (w 0x186c11b862082a3 0x1ec44c9881310c6 0x3fa0d9c7a90f5e 0xe540bf8b27035e) (w 0x6cc30d87e1045e 0xe4450d40ff83ea 0x218c026841f0fc2 0x1eb43d88a2d168e)) (q (w 0x5642de85c70f52 0x362026c071024e 0xe4409b40d9845a 0x1ec43eb8a2f1996) (w 0x3946338c5b10c6 0xf9c631412783ba 0x218c271816f0bfe 0x1ea43d889931b5e))) (q (q (w 0x39419380fb145e 0x3ee0ee807101be 0x332c0d582e90181 0x5d40358097029e) (w 0x1df4020848c812f 0x310c18287dd0a22 0xbcc1c88dc1082e 0x1eb45168b47105e)) (q (w 0x19d411680710f52 0x3040d686188083 0x37043ea879b13da 0x16fc0a440c18a22) (w 0x30642468619088e 0x2d1c41789ed109e 0xba417987ef0fe2 0x77403885110182))))))) (q (q (q (q (q (q (w 0x60433a822d01be 0x3060728ccb01f2 0x30da09bc04f1cb5 0xb0402180cb02ce) (w 0x11041fe8ec5057e 0x1dc429a821f162a 0x64c05c80968087 0x1e643d787b90322)) (q (w 0xd44f387ef0fe2 0xf140718071045a 0x2e609b81cc812f 0x41407387291561) (w 0xfe45728249048a 0x7bc1eb82751c4a 0x1c4c1b683270772 0x4162bf8a288197))) (q (q (w 0x287410281870171 0x13c2bd8c770252 0x1e4131404f9b5a 0x45203cc28f052e) (w 0x11f419380e101ce 0x22ac1248b1b1642 0x28dc5da8a8103aa 0xdb419383b907b2)) (q (w 0x100421e40b98e26 0x5a4075808281c3 0x273c60540e782da 0x16fc34940eb9cfe) (w 0x33541d5834d0c3a 0x19b40f082ff0a2a 0x90c1eb8322822b 0xc4407041378e26)))) (q (q (q (w 0x1d2070cb0303fa 0x1abc0404075878a 0x14449083711b3a 0x16f4481807511de) (w 0x72c70680eb0d2e 0x143c39280ab196a 0x24bc4a5893b0cd6 0x36a028c8dd1292)) (q (w 0x2061a682eb047e 0x25244a580a51275 0x15e44a380ab8006 0x51c49040db929a) (w 0x51e1c7813b125e 0x7d448189db125d 0x84c546414983ba 0xeb41dd892f152a))) (q (q (w 0x1b41aa878911de 0x1cf45128b4110b2 0x2a54685406d8a1e 0x240c63588ef125e) (w 0x1b40ee81e903ea 0x37ca036c73d028e 0x240c0ee8dcb066e 0xdec4908a950972)) (q (w 0x1cf44a5806d06e2 0x36c2b6801b00db 0x37cc19e8dca828f 0x2a541c78d0a82cf) (w 0x7d44818c6b125e 0x371c4a5816703ba 0x1cf42b6801b028e 0x24ec2a18e2101b6))))) (q (q (q (q (w 0xfa0a3c579128e 0x252a01fc37f05fa 0x4bc0018949031a 0x2bac0fa803e82d3) (w 0x252c0388949125e 0x150c0b48e21007f 0x251c49d80031f6e 0x6c2bc80db028e)) (q (w 0xc028894c81b7 0x14600d8575083a 0x238c47280a511cd 0x1460018051028f) (w 0x252c05284311271 0x51c028801b04f2 0x15d403640518006 0x15d40a4816680db))) (q (q (w 0x14400d876300da 0x222c64e80b4814b 0xed41e1897b1326 0x28946e5885910ba) (w 0x1a3c319850f0aea 0x7d40b3806c816b 0x14400d80a5125e 0x14646e894b0aea)) (q (w 0x2d02036c0ab1299 0x1c41be857512d6 0x3ec48140a58a1e 0x4bc4ed80a51242) (w 0x3edc036803f0ec6 0x252c1be85750006 0x24ec00d805111ba 0x336403f8ee8807f)))) (q (q (q (w 0x1fdc43988ab1946 0x46c3c48b210dfa 0x1c4c1dd832708fa 0x1c2c2318cb480a3) (w 0x1b63478cc10d46 0x1fe10b81b50241 0x19c44a4806d1299 0x252c00d800300db)) (q (w 0x1763b0805c814b 0x36c0528003128e 0x351201fc93b007e 0x7ac46340a5953a) (w 0x48c263816d0402 0xb1c06580a28157 0xdb4055836d1206 0x24bc4a4810b0286))) (q (q (w 0x47404180030ce2 0x252c54b8581003a 0x252a055c03f128e 0x2ac02e800300da) (w 0xfc2c080030036 0x36fc4a6406d9276 0x2ae085803104f2 0xeec16a88ab1769)) (q (w 0x13a065c3d90e1e 0xc2f382050046 0x2ac036404f8252 0xa244ad40ab807e) (w 0x36e00e89370006 0x255c06d80211251 0x32c49b40db92be 0x257c036801b003a)))))) (q (q (q (q (q (w 0x8c47b40fb807e 0xeec54d81cf03aa 0x24a4094804f1216 0x24dc1bc80db01f6) (w 0x7400d80ab12be 0xc2011c06d007e 0x78c09b404f9a42 0x2ac514890a8157)) (q (w 0x399c39140db92b6 0xc094838b08ce 0x36c4ab40fb8b02 0x7449b85810006) (w 0x17402780fb1252 0xfc2c080030046 0x5c44a6402380da 0x33041e0889e807f))) (q (q (w 0x13e39286650c66 0x150c01f405d864e 0x2562036c27908f6 0xc9c0368955009e) (w 0x92a06dc57d0006 0xfc13c40fb9326 0x4ec0c7403f8a86 0x241a09bc773123a)) (q (w 0x330434784af01f6 0x1c9482086650c66 0x1b44aa8959124a 0x1b600180db026e) (w 0x36e1c7876f031d 0x15f4001805d1269 0x2cb411d405d81b6 0x12bc44f89930496)))) (q (q (q (w 0x19943198cc10d1e 0x1c9402e891d0276 0x36c49c89350e16 0x1762be800300da) (w 0x3f62036cd4f1291 0x2b44a440db811a 0x1744a6847b0006 0x252c011801b0a86)) (q (w 0x2a541c7818e80bb 0x174056c73d125e 0x142c08940fb8046 0x251c00181f51292) (w 0x6c07d88dd15e6 0x240a07dc02300ba 0x2524490805f099a 0x2bcc4a3800303ea))) (q (q (w 0x31d4112809e80bf 0x2e3c44584fd0c76 0x111445288a7094e 0x1a3c0b280871dd2) (w 0x31dc00686650c66 0x235c09d818508da 0x1194001805f11c6 0x6c07d80ad0afa)) (q (w 0x1764a5802300ba 0xbdc02fca3b04f1 0x27e011805d08f6 0xfe23d803f05ed) (w 0x87207dcae30559 0x2a0a089c66d06fa 0x371c4a382170ede 0x24bc39283850226))))) (q (q (q (q (w 0x9e438586a301f6 0x2534392847b05ee 0xd5c6de403f807e 0x27c01f88e311ce) (w 0x11ec001801b05ee 0x17201fc05d0046 0xfe4a5803f1a42 0xbdc001818d1291)) (q (w 0x4bc497409f88f6 0x17401f8cc7013e 0xccc3f9403f8046 0x7c3478331066a) (w 0x11dc332804f1982 0x7a027c2f71272 0xdb41a8401f8776 0x159449480f1064e))) (q (q (w 0x26ac3a285b91096 0xf7c455889f1636 0x242c3858725176a 0xeec00f895b12be) (w 0xc3b98cc5009e 0x63c00e814308f6 0x11a200fca970afa 0x344c222822505a6)) (q (w 0x176347808f16ba 0x7a04fc1851095 0x2941fc40ad815a 0x1c4c1eb836d064e) (w 0xf5c6bf40a583c6 0x174493890906da 0x22ac4528815171e 0x3ee1dd868f1dd2)))) (q (q (q (w 0x1a3c32988a71dd1 0x17607d895500ba 0x255c48580a51251 0x2b41dd805d12b6) (w 0x7c5798a29013e 0xc0478a9708ca 0x5c4499401f8afa 0x15f42a18939009e)) (q (w 0x50c23b847b05ee 0x834461404f803a 0x138c39d84f1022a 0x19b45d88859110e) (w 0x194c453868f045a 0x9f447f89331b7a 0x24741c5810500f6 0xbdc23b804f1476))) (q (q (w 0x7c00e814308f6 0x8c01f801f1a42 0x180200fc94b0036 0x1a6c011c8730e52) (w 0x30741dd83a109ce 0x13e1c7892e807f 0x3884193828b11dd 0x1741b88e2080bb)) (q (w 0x4cc3b68b03129a 0x150c027892f063e 0x94710404f803e 0x9446c405d8266) (w 0x150c027894d00ba 0x41044904025803e 0x316c6298bd0809f 0x388448181dd0b96))))))))) (q (q (q (q (q (q (q (q (w 0x13c4a6856d0e16 0xe3c18f81330eda 0x9413c892f0a86 0x251a012c01b003e) (w 0x9449781330af2 0xbc4814025803e 0x33ec490402f9a56 0x1d7c1c78133005e)) (q (w 0x9600f8025125e 0x13e1b780cf1299 0x2d1c20b405d91ba 0x112415387ad1ca6) (w 0x3e7c60f81590896 0x1c41be822d0092 0x240c093804c8093 0x23bc2078b9f039e))) (q (q (w 0x24844a6838500fa 0x1843b6822d06fa 0x9e2026c8dd0d9a 0x70402686cd00ba) (w 0x13600f80250036 0x13e366804f04f1 0xd446382e50085 0x23bc0e883c5012e)) (q (w 0x243c783890307d6 0x1c41be8921070a 0x251c2bc86cd00c2 0x6c02688dd009e) (w 0xd64978025003e 0x136a021c1dd0091 0x240a024c1a9010a 0x28ba021c66f0086)))) (q (q (q (w 0xe640ee88c70182 0x371c06f89030082 0x24841c2804301ca 0xdf413c802f0092) (w 0x70436680610ebe 0xd4012801b11ba 0x1d7c0314025803e 0x7c012802f928e)) (q (w 0x286a012c92f006a 0xf4c1ee85070b7a 0x3ac55f8abd095e 0x199c1dd87251532) (w 0x7d41bd82790c66 0xd60e0893b129a 0x15e43b581df0141 0x227c4d5845b128e))) (q (q (w 0x1064a683bb176a 0x92021c8dd006a 0x240a01ac01b006a 0x15e43b588c71bc6) (w 0x205405b8d6d128e 0x25341dd8bb51156 0x7c0218379006a 0xd646e80250036)) (q (w 0xdec48183bb01ad 0x3dea021c32703ea 0xdec0648ae901ea 0x2f82024c3bb064e) (w 0x27bc00c880d1326 0x37c3c08ed91b1a 0xb3c1dd804901c6 0x7d4193837b085e))))) (q (q (q (q (w 0x64151823c8033 0x70449087130086 0x3cc07f40199276 0xeec3c4815310b2) (w 0x1260fa837b0366 0x264c64e820f0129 0x37c07f885912f6 0x18cc33383bb0092)) (q (w 0x25240fa837b1206 0x252400c80850006 0x7043af80031276 0x2fec60b8c10809b) (w 0x3e44318781102a 0x39406f8a2f01fe 0xdec48180490366 0x64042807103ea))) (q (q (w 0x13449d89490cde 0xd43af80030382 0xbc00d801f004a 0x6646e801f006a) (w 0x11ec00f86cd0331 0x5444a640258032 0x652017c1f506f6 0x104017892100de)) (q (w 0x9cc3828480806b 0x29b41a0883d04e2 0x231c178807707d6 0x2c8451c80b7085a) (w 0x227c1ee88150f62 0x1c9454c870b1156 0x15f41dd894d176a 0x25240fa803506f6)))) (q (q (q (w 0x65401789210006 0x20546b68902805f 0xeec1bd8bb51156 0x5cc1328e1f129a) (w 0x9401a802f128e 0x6423d80610036 0xbe46e801f0d9a 0x99400683150269)) (q (w 0xc3c04d81c90936 0xc11e85f913fe 0x1c8c366847b00c2 0xd62be86830ebe) (w 0x45a020c7130085 0x3634034855f079a 0xe84049880d093a 0x12c429283bb0cd2))) (q (q (w 0x4ec618809b0bde 0x7d44a480411242 0xdac001801b004a 0x2f64341875f0e46) (w 0x6401780350afa 0xa406d4025803e 0x12c20a808d0642 0x2e9c3ac822104ca)) (q (w 0x14bc2f282b914a6 0x1b3423d8061099e 0x2f64341875f0e46 0x251a014c0350afa) (w 0x640178029004a 0x5aa00cc8dd003e 0x48c26385b30016 0xdbc1218adc8017)))))) (q (q (q (q (q (w 0x960018935064e 0x2a5c041800b0329 0xc408e85810006 0x248414482e08017) (w 0xc400586cd129a 0x11bc4a3400b8042 0x42a005c00b0053 0x253400580310196)) (q (w 0x249c1d989088017 0xc9c116803e805f 0x2c24c803106f2 0x2e08582790b02) (w 0x2e409e84c711dd 0x25240a18543129a 0x2c54b808f0006 0xd608580310b02))) (q (q (w 0x2fc43c8c6113ed 0x9ec3008a430176 0x390471e83b5060a 0x12cc11686690026) (w 0x23fc11489a90962 0x9412186af0a4e 0x24d401a832706de 0x7449c87250006)) (q (w 0xd9a009c00b0d9a 0x4945108b6f05b2 0x9600181290716 0x9400e80131239) (w 0x139a009c00b006a 0x1a6c11683a10046 0xeec065895d1aa6 0x8e1bc8003064e)))) (q (q (q (w 0x234201fc0350026 0x1cfc4608be5045a 0x23f445588151642 0x1c9408683bb0e6e) (w 0x4c1bc803f1256 0x4e0058035004a 0x8c01840298052 0xf7c16f40238052)) (q (w 0x22c447e82f31722 0x331411686690c66 0x3b40ae83a10966 0x24ac493876b0e4a) (w 0x941bc8023124a 0x4c01883bb0052 0x2c34185810006 0x8e05589028027))) (q (q (w 0x17bc25380930961 0x23043ac808b0a66 0x2034213873f079a 0xeec33483a103c6) (w 0x8e017802311fa 0x251c15c815f174d 0x2f64514892f0046 0x1d7c24c836b0716)) (q (w 0x2c341801302ee 0x7c00c8581003a 0x3672005c01b0006 0xec3f4869709ca) (w 0x16842d4884100a6 0xdc4193872501c6 0x38c02d4013878a 0x7740a5835c8033))))) (q (q (q (q (w 0x1164287819b091a 0x4fa00dc1030cd6 0x40c38881dd0626 0x337c4cc401f8ae2) (w 0xa343848b5c8047 0x1a3c0a987a912f6 0x229c394802a804b 0x25f432986a71cbe)) (q (w 0xa6319868f1802 0x330c14687a916e1 0xb1c0148b190e12 0xc4c01240298d1e) (w 0x12a475b8fe8804b 0xbe19f8571077e 0x94a01ac25702a5 0x1f7c2548bd31d6e))) (q (q (w 0x1c442b882410b82 0x37d201fc45903ea 0x10629e8be115a6 0x14416e882b034d) (w 0x3bc42886950cc2 0x3f7408180410bb2 0x11641bd8f1d0776 0xa0c1948cce8083)) (q (w 0x1261bd878f1866 0x1e043fe8ad52055 0x1fa40968a43194a 0x39406f8377113e) (w 0x170c3928571064e 0xdc421483e307d2 0x1361e684288097 0x40ac4d18699103d)))) (q (q (q (w 0x25ec4c38acf1dca 0x8b43d487a7145a 0x661e28018809f 0x3adc033825716e1) (w 0x168c254802f19fa 0x170c53d8033067e 0xeec0fa837b0e4a 0x7d41bd8034805f)) (q (w 0x169c0d98158806b 0x1460fa837b01c6 0x264c06f812d02f5 0x1fdc01d82cb145a) (w 0x40941ec8e0f06ea 0xeec1bd83270206 0x401c1a040538e4a 0x1ea43d38a2d130e))) (q (q (w 0x12ec28b405b82aa 0x203452c8c87017a 0x14dc3c487b913da 0x16ec2e085a700a2) (w 0x38c1dc837b0ae2 0x12a42d1825e80bb 0x187a02cc0591d6e 0x28b44f6880d017a)) (q (w 0x205405e40638fe2 0x1fac282805880cf 0x1662b8825b12fe 0xc9c1b782431b15) (w 0x3841838b4c80d3 0x3d24670406f9606 0x1ee1b7835280ef 0x143c30b82b10865))))))) (q (q (q (q (q (q (w 0xadc334819c80fb 0x151c1a786008107 0x20c3f488730d36 0xadc1d08c1d0c66) (w 0x19bc55440838486 0x3174413408588b2 0x27a2045c36f0c02 0x2360f785a705ae)) (q (w 0x36bc1ea8001090d 0x1f5c59082d51326 0xbf41bc8891110e 0x332000c3270776) (w 0x30c0dd40898112 0x31c270847d1586 0x202c406898b145a 0xeec1b683271362))) (q (q (w 0x10b44e384868127 0x2afa04ac3bb06da 0x23b204bc3c50b4e 0x23dc47a88f902c2) (w 0x23c43e8893c8137 0x24b204fc95112a6 0x28649b893502c2 0x250a052c1030089)) (q (w 0x13644ae895f00fa 0x27c04d83c50b4e 0x25a055c0030016 0x2544478893d0a1e) (w 0x254c04f85c30e4a 0x25c2e180aa812f 0x169c05a409f8016 0x25744af89430cd6)))) (q (q (q (w 0x25c04d809f11ce 0x237a055c0030016 0x2b681d893d0aea 0x24e2055c00b0156) (w 0x27c4af8943005a 0x24ea04fc0030136 0xfb204fc09f0ade 0x40c73840b586e2)) (q (w 0x7a404b40b79a4e 0x25e05688f111be 0x2b66dd86fd0ef5 0x239446d816111cd) (w 0x26c05581e92016 0x25e001800b012e 0xf1407180130235 0x25c4a340138e4a))) (q (q (w 0x2860508938812f 0x26c05081ef013d 0x25c00e8945128e 0x251204bc0030016) (w 0xe24471409b8016 0x2d46e2855c813f 0x2860718103016e 0x2841e285a709dd)) (q (w 0x27c33584590ec6 0xe2204fc0030ade 0xb446c40a18ade 0x27e2b7809f0142) (w 0xc2050c02d08ed 0x27e04f856f005a 0x101403ecce700f9 0x236446983c50b4e))))) (q (q (q (q (w 0x75c018856f0142 0x25c04f81e903de 0x252c001809b1ec2 0x321c0568074813f) (w 0x1164287856f03d2 0x247203ac5a70cd6 0x1d446b801d005a 0x15bc04f8929124e)) (q (w 0xe1a016c0030136 0x1f203ac56f078a 0x23641e285a707fe 0x1d40f481ef2016) (w 0x321a03ac56f0006 0x169c2b78aa70ef6 0x260c485407d83d2 0x110443c820715aa))) (q (q (w 0x141c27f831d0d66 0x1cf4319807d084a 0xc4ad87111576 0x1d8c2b781e90b4e) (w 0x1c41aa8a7080fb 0x27e0f480e306fa 0xffc275866300f9 0x256c5cc83490ec6)) (q (w 0x1f609d88e50006 0x40442c900d007d 0x114046835501ee 0x27c03e893706f6) (w 0x1c440058b990ade 0x7a4071800312b6 0xb404b807511ca 0xb41a4810b0136)))) (q (q (q (w 0xb64a3893b11de 0xfe1be822b00c9 0x15c40a9838d0f4d 0x24e400e88e680cb) (w 0x235c00e891c80eb 0x33f43be859e80fb 0x15c42d2810101ee 0x236424988c2812f)) (q (w 0x29ec495409f81aa 0x169c1e285710712 0x2ae2e182688143 0x2b62b883891241) (w 0x2b4018c03111b9 0x239c51b88d6815b 0x16242328450816f 0x264c0e3894c8173))) (q (q (w 0xde41e28bcb101a 0x257c1a589288177 0x1dcc05b80b90176 0x10742d383c50142) (w 0x296400880968143 0x21643dc89290092 0xe240d980511a02 0x15c41bd83550a6e)) (q (w 0x462d383c501c6 0x111411282d30945 0x2a5c047816511aa 0x252449088dd06da) (w 0xf1423d8003138a 0x444a584650b4e 0x22a008c0ad0e7a 0xf3c1bc8083190a)))))) (q (q (q (q (q (w 0x256c49482430646 0x2b405080111a42 0x3d842d383c5005a 0xc2008c0030136) (w 0x4600881e903de 0x169c2b88a7b1299 0x13e415a4049878a 0x24bc54a8b511da2)) (q (w 0x20e09d80518006 0xd543d4885909ad 0xbdc024808306fa 0x15c453d80e308f6) (w 0xfca024c3c50b4e 0x64416482a9073a 0x1ee41d38ef914b2 0x14dc135880d0f52))) (q (q (w 0x29ec024837b06aa 0x169c1e280e30ae2 0x26c01683f50692 0xc2c80240498022) (w 0x22ec46984410bf6 0x743b183ff19d6 0x1f940558075013e 0x7b40eb82f708ee)) (q (w 0x1240e781e903de 0x11ec001809b0022 0x11940584011805a 0x1264f684d6805b) (w 0x464a3801111dd 0x214c29e86a50bb1 0x193400c80130a9e 0x116402d84ad1bea)))) (q (q (q (w 0x24b480189350ae6 0x261c01d810306e2 0xf1407184d50fd2 0x4c196894c8033) (w 0x15cc22c866b0132 0x643b7893b1292 0x40c26a803b0fd2 0xf1407186070006)) (q (w 0x65c49f40139242 0x1fc44c587af104e 0x248408184d50fd2 0x26c7b080e3014e) (w 0x233200cc3c50006 0x73c0f28441063a 0x1dbc1c78359079a 0x24a449b85730076))) (q (q (w 0xf1400c801305ee 0x4e008809b01c6 0x4c00cc00b004d 0x4c00e88dc8027) (w 0x1cd42e986928027 0x22ac6b2901f04ba 0xd043f48b211356 0x1c9435183270d5e)) (q (w 0x4e009892e803b 0x24fc493857306b1 0x15cc1ac892080b7 0x1d60f380e30772) (w 0x17b440b8b0f1955 0x24044c588ab0ec2 0x5e43f48b211286 0x247c08184d51a9e))))) (q (q (q (q (w 0xc04d805b00ea 0x79c07183b90022 0x24a202dc01306f6 0x256c4a88941014a) (w 0x4c001800b00b6 0x353c490405b8032 0x864137853880eb 0x7142f68a45008e)) (q (w 0x253410285870ec2 0x24840bc890311ba 0x4c008827900ea 0xfd4005805b128a) (w 0xb2009c94b00b6 0x24bc016c5830ede 0x2c1a1894e808f 0x40c6f3405b8006))) (q (q (w 0x1d619382431a3e 0x22e11682b31b79 0x38c4a480751241 0xc7b080a7078a) (w 0x1f451d847680eb 0xbdc023805b00ea 0x22c13c405b88f6 0x16c02383f5014e)) (q (w 0x44009847b05ee 0x2620e8008808f 0x4602380130022 0x135401d832d0fd1) (w 0x4600888ee8027 0x11e0fc811901cd 0x212456a882f0035 0x11642b881030a9e)))) (q (q (q (w 0x37c815874e8037 0xd64426886301ca 0x16e0fa83bb0a16 0xbe41f9872916d5) (w 0x363421682c30592 0x20543d88993130e 0xdec431885910ae 0x16c1dd81f504b2)) (q (w 0x9dc50c83a880b7 0x52c24640758cd6 0x2a143f4882908fa 0x40c02085010d4a) (w 0x10633584591a9e 0x131421082c70305 0x212458d89931116 0x40c2a7884d108a))) (q (q (w 0x19ac22c871106f6 0x1fac75b901c80fb 0x40c05a842f077e 0x22e2b8832706e2) (w 0x182414381010ef9 0x1f743498733073e 0x15c426b860d09c6 0x168c25b408f8b76)) (q (w 0x2f146fd808f0f46 0x261c1cd888f10ba 0x20bc3d88b211326 0x20cc415882915f2) (w 0x143c0388b1f0102 0x3edc2b8837d08b2 0x153a040c7110006 0x12ac41e845f028a)))))))) (q (q (q (q (q (w 0x135c2ce8615069a 0x1cd439b8df12056 0x290444589ed034a 0x22dc3d88b211326) (w 0x22e445888b3116a 0x15c41be87251aca 0x4c4130408f8e22 0x1ebc024409786c6)) (q (w 0x68480e40498ae2 0x15c438880850482 0x1d44254408580e2 0x1ea442c88730342) (w 0x24a04cc5710e22 0x24e1dd82591006 0x22ac58d80c71b25 0x30c577409f890e))) (q (q (w 0x168c75040a19f2e 0xc8c04a83cf07aa 0x254309809e812b 0x138423e8ac30456) (w 0xeec19382430916 0x25638882fd06f2 0x27e3b7838f0241 0x6e42e681f100a5)) (q (w 0xdec1dd85b11ce6 0x5844a340538206 0x10aa052c9491276 0x2a5400d838f00de) (w 0x2c0598947125e 0x26c4a480a50022 0x6e018893b0006 0x247a040c081128d)))) (q (q (q (w 0x30740408763037a 0x2944a4892f129a 0x50c2c5809b0d1e 0xc400d80030016) (w 0x3a4163841a8037 0x200c193836d1d4a 0x11242238921164e 0x1d459b84c1004e)) (q (w 0x2c22c850f0ade 0x1994319868f0e22 0x251c00d82791276 0x3ea200dc00b128a) (w 0xc5c14e829f012e 0x314463407587fa 0x1941d683cd03e6 0x40c1b8801d0852))) (q (q (w 0x240c0ee8024803b 0x7454a806f0cca 0x24bc1c782790ae2 0x16742d1810306e2) (w 0x240c78e801e804b 0x12c54a806f0cca 0x15c42d1859d004a 0xdc4497838f04f2)) (q (w 0x10ac0ee8022803f 0x2a54037868f1206 0xe3c13c87110ae2 0x72011c103125e) (w 0x9e400f80230096 0x231a00ec92f071e 0x22dc4f68d6901a6 0x15c439285c31526))))) (q (q (q (q (w 0x7c041894c803f 0x24bc1c7801d1242 0x4413c846508f6 0x231a00ec09b0036) (w 0x29046b484d100ea 0x22cc1d687a710ae 0x170c5ef808f1d86 0x19b41be85710d46)) (q (w 0x1444a6401f9292 0x17c4908385003e 0x26c00e8003125e 0x26ea00ec031128e) (w 0xd64490813b0b86 0x541a2401f8ae2 0x240c00f843700e6 0x3c407b810101fa))) (q (q (w 0xdec23d803504a6 0xeec2b881f504b2 0x2794095800c802b 0x20143328028803f) (w 0x11ec2e087df0c16 0x15c40fa825906f6 0xc4a4801b0776 0x167400e800b128a)) (q (w 0x1b5c15e802a8047 0x10b417786d30daa 0x204c4548879006e 0x3adc28183a312fe) (w 0x16c715861f19fa 0x16747b980230272 0x15c40fa825906f6 0x5406f80e50776)))) (q (q (q (w 0x251400189490036 0x592011c01d0016 0x11ec2dd85c11632 0x6c00a83bb04b2) (w 0x15c400189490046 0x740fa800b128a 0x5402d861a802b 0xc4a480230726)) (q (w 0x2c4a2857103ea 0x204c5e54015803a 0xeec0fa80150092 0x2c00e894506f6) (w 0x127c52d4015928e 0x240c0fc8a9701ce 0x1a540008ed68047 0x24c227860d0c1e))) (q (q (w 0xbf41dd85bb0b82 0x3c423080688003 0x231c29f8a750f3a 0x237400084370142) (w 0x28c48183270e22 0x37427082430cda 0x122c561822b08fa 0x3b4a000c3bb06da)) (q (w 0x1a9422f8d731432 0x19b400080950a06 0x271449080a30046 0xc4a483f511ba) (w 0x251423d80110316 0x18016 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8855342441034603307032),(1,231),(2,220453289377796),(4,131956496474177),(5,215),(7,1148541613527793821),(8,1966236),(9,23386869848587810090595986474995993537275010162708),(10,131956428644377),(11,7221270710839123207531626120904709),(12,1638583),(13,131956429357169),(14,131956428644416),(15,9408668240539292844164),(16,1499289),(17,7969898749689558532126),(19,14362935479),(22,123708548587560),(23,2576121064631626868130556202721305),(24,524312),(25,2576168108166766723442125987979296),(26,255044967790932797262974337044),(28,4353724369459784974358),(29,3210012724991398977556),(30,240188780625080467650792071185),(31,3246897195492659372037),(32,153824745606056473434911635815405220798489),(33,5829702605378924503065),(34,31133049917344035582976022),(35,65288783377167763232686120),(38,57730893796490261687623705),(39,382494496136344970211661102037551970172946),(41,21103888034743938757440899317344993305),(44,132045178559017561844444721223007637512209),(46,2271870064691806724866600381685785),(48,12952928328),(49,51343398963683255954970660457939083273),(51,130869208638590513995456521),(54,1035897740867412023),(55,9445602261633114284072),(57,21762140573662811898560516),(59,240188780772721991278584397846),(60,4706088536082561923127191144701992),(61,3800430147383786397737),(62,18777434761410439790565222152300404761),(63,77379554359465331913891880),(66,381133366729523300449455476948987613020185),(67,110510113595432),(68,72845824128356207824085032),(69,17115778072222277502322729706808672281),(70,292183169190859650091738210333),(72,1085473625417703581),(76,8437737440086959616141662735302681),(77,86),(78,463918594066292761),(79,1013416031782412328),(84,140202833535135),(87,2576168112700127735913859015704608),(89,14362935350),(100,26598581888526260359053332),(101,572007734573457449),(108,695756155838543952607015206920),(115,65288783381671362860073000),(118,5192925804921125558693377942847689),(131,1022615853110482839521607622678),(134,69825498456095),(143,28413003779752412666183705),(157,12416639016),(173,1004372543476129833),(174,51346624230808135353636740391420567608),(177,77379554490089513994887321),(185,132506252288184),(187,1148550409621012633),(196,3800421132488285806633),(204,7516782656),(207,628946083992300906832886104105),(209,1144046258961506329),(219,5755956173027752525886),(220,4686004455216074981398),(255,77380144799411770892738717),(273,9445746396066469249184),(280,195720049868845),(288,35666890756857810748227616),(295,38387748641266717015130137),(296,3800335556947936092180),(301,3579091738698310975520),(307,1148550410023714975),(310,1153061707037728927),(316,102),(324,4685936918814521745449),(328,8560081975006121230376),(329,9408924968810615922841),(333,59156893052107831233414890357938044964),(338,11363464596172742991917),(341,386263890838931677828006223894),(347,169328817659945),(349,1391668913397637124),(360,9408924968811823866001),(369,9371450448682173259817),(374,2271852729299684337516471925555249),(391,1153061708514058399),(392,106114751766568),(394,132503030833192),(396,140202833862686),(399,132504104607784),(400,132503030603816),(406,4605452375014007021215095758040686520902869047),(407,15975272216738207817766),(426,1878054374685777940),(428,26599578035236883665199124),(455,12953526312),(460,9445602261634724896913),(483,14906410433261427040288),(506,1499160),(517,9445881505701738938527),(519,1085473625350602909),(533,123155906289751),(535,2089306088687998771623656480251911),(557,16175145000),(565,1950091627758805028),(567,132506251894824),(570,72846045737006714028490792),(574,169329153204244),(588,1148550410627391528),(596,224306412503116),(620,4685909895569033396253),(635,486434393851101204),(651,33853243727977340482420752),(653,132505782591689),(677,1032473427639546520990541750278),(679,12617996333166656798742),(728,38386604799000266645168153),(756,8302030239198604402814),(809,3481957),(816,216055712751622),(948,77077876451004021852266653),(959,1751935993403244575),(960,222652312633348),(961,224851335888900),(970,17281748935912820717339926705188552712),(974,1033125766064871882756),(983,3514649),(989,15637282888),(993,3547423),(1003,3547433),(1013,240188780625143531241661005846),(1018,442392),(1034,3547457),(1046,2576145825245727450618361171550216),(1051,15385052969222434914345),(1052,3210026235790281138196),(1080,101167351193623),(1083,3481959),(1088,28413003779752413337411615),(1130,508963386768687140),(1145,869283245211238428),(1210,140200686117036),(1211,1022576859644949537476464681022),(1213,3416421),(1215,1906764406486890619787100750528520),(1217,12618009843414641926169),(1221,3383607),(1229,4501442454831938248736),(1231,292182262275129489590734495763),(1250,14563213336),(1263,2548021),(1266,1148519072331456662),(1267,1387139473971847193),(1283,77379554359465331444269213),(1302,3416373),(1311,1396163717603188767),(1320,77379554463061318557016224),(1327,1612345297286537254),(1329,26296534932603932728623129),(1341,38386973855494326018605088),(1347,12415582232),(1355,12416393256),(1364,2109610787560398836092710112460808),(1365,314473645684251975838515740710),(1377,1387141674337493028),(1386,3514711),(1420,3320765255824928448533),(1421,3547447),(1424,3547445),(1438,26599578017212039795253267),(1443,3481897),(1444,633898145016018457555503407249),(1445,12986944728738331598873),(1458,1022565072027804383796517068822),(1481,77379554463061318959358109),(1499,131951059410985),(1518,62871559003799304453365893),(1547,11806208973589243494431),(1553,945889557857517472536567668761),(1558,140754603065407),(1559,97020982933966261701959712),(1615,93696104744499372198453273),(1633,1459208065542299657),(1646,7969822190145161560199),(1650,140754602672223),(1662,1842020078028251140),(1665,2231322579063310946033274303594518),(1670,3800421132487614603289),(1671,77380144848956865694474416),(1674,35666890756857810747916310),(1676,1085491220154228896),(1680,7583834153),(1681,8302034753247350628512),(1703,572019281995767863),(1712,693273021061361875310730199057),(1723,38386973837479376276873238),(1728,72846340934460285912645768),(1735,8744801644813093511366),(1740,591805464962424588981524570308),(1756,255044967753976253774043537433),(1763,10469187605),(1782,1612349146651091017),(1788,255041944922841821394422251542),(1794,1153061707037786271),(1804,693273021577870709375000322056),(1816,1396163717401862169),(1833,3800258986957171122180),(1850,1387141674337452073),(1855,14093884496543895789647),(1857,89464347867014655639887880),(1880,1013431426824650909),(1881,123709890871453),(1900,1819489987813892140),(1906,1603340847884345380),(1918,9445881510102470025350),(1934,257522661258232974810745610247),(1964,38386973855493774786396215),(1968,126456051982423),(1977,31133160660864922755940356),(1978,9408924968810615922845),(1997,1000352269977413360075713994784),(2013,32521266254068755838945609060945110130692769259556),(2030,3210026235790281138201),(2036,1906764406486521684905626559496212),(2037,38386641791573103424757791),(2055,1603411766384336932),(2061,9445602264933327044641),(2064,1365185175439622160390),(2066,11437553330685716389913),(2075,2089320948503085722373036492136455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2351709 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x7e4f28131003d 0x7400a8001128d 0x281a000c94b0036 0x564ba84030622) (w 0x1bc03f89030346 0x1dbc008838f013e 0x20b44a6401b8002 0xe643b488c7176e)) (q (w 0x34340388921070a 0xc4a484590ae6 0x14c40cf401d8ede 0x348c31885b909fa) (w 0x962c1876f0006 0x3acc28c815b0c5d 0x160c007894d004a 0x6c00e866d1276))) (q (q (w 0xc449782170ede 0xc00589451292 0x1f2007c0010022 0x202a00dc5730082) (w 0x6c5318f9b065a 0x4c07280df0f02 0x3c744a689030ec2 0xeec303806d1fba)) (q (w 0x252422c866b06f6 0x24ec05985730006 0x26c00780010016 0x13dc08387e88027) (w 0x50200dc36d08fa 0x1e740238cdd01a2 0x924119801b01ba 0x1d843478df911aa)))) (q (q (q (w 0xdb46a780f1129a 0x84454b80e7064e 0x237449d89210b0e 0xc005894907ea) (w 0xeec00080110316 0x24009809b001e 0x3c690800f0002 0xe3c00a809e8003)) (q (w 0x44a540098ede 0x3e2e380328003 0x24ba008c38f0121 0x50c005847b08ea) (w 0xf3480d40138002 0x23ca00ac03b06b2 0xf14221843b009a 0x4c0cc401b875a))) (q (q (w 0x371a009c0010d9a 0x6c48180150022 0xe3c18f83711fd6 0xc4a484590ae6) (w 0x436680610136 0x23bc1e280148023 0x444a680091b8e 0xb42b980271242)) (q (w 0x2c030831f071e 0x43b5809b0d9a 0x251a004c013125e 0x2c6c56a88b91846) (w 0x26c00490250ffa 0x297c12383028023 0x1e9c43b84231ac2 0x38c45b287fb1016))))) (q (q (q (q (w 0xdec22c81031db2 0x213403380728027 0x25fc04587eb0492 0x3dcc672811f0a9e) (w 0x99c70284b10966 0x345407280df079a 0x10c0fa80350072 0xeec4a48947129a)) (q (w 0x40c004837b0002 0xc04d8f610022 0x562b889468023 0x26c00a80111241) (w 0x1fa415284228023 0x1d6200dcb651016 0xf341eb801d8632 0x1e043f380130036))) (q (q (w 0x32407280df0cc2 0xc9c1bd86cd085e 0x4e22c83bb0206 0xb4437886bd0961) (w 0x17b40ff85350642 0x76c0f88903118e 0x14c477894d0026 0x116c3668949008a)) (q (w 0xc7b080090002 0x4e04d81030022 0x6e14880551df9 0x89402b82e5094a) (w 0x202c5618e190846 0x1ff44c58a2d0f5e 0x240c64f83d70fee 0x3244a68dc71eea)))) (q (q (q (w 0xdec22d800b0372 0x40c19380031ec2 0x160c00483bb0136 0x44009893b0a5e) (w 0x17a447740258002 0x73c0f3863100a6 0x24ec2c1852f004a 0x2400086cd0026)) (q (w 0x44001809b1ec2 0x20e41e6801c8027 0x124400d401d8076 0x343c3788d8f1b32) (w 0x2b0c211822505ca 0x1fdc4c58a2d1016 0x3dd44818c9f07ae 0x6e44a6801d1b8e))) (q (q (w 0x3d841bd845b0016 0x15b408183270006 0x24ec29780090776 0x4404d80130ae6) (w 0x17ac758401b8002 0x18c411188ef1206 0x73c0f381db1a32 0x15cc49d852f0036)) (q (w 0x26c00080130ada 0x4649080110012 0x13f4463832117b9 0x37c7b987eb00b2) (w 0x4c47f4800d01ca 0xf341b280f10256 0x93c12d899b11de 0x170c26c87251206)))))) (q (q (q (q (q (w 0x1c441dd837b021a 0x1134250400d83ea 0x1c04384b108f2 0x104400f851b04ce) (w 0x4ec22d800304da 0xdc26e864e800f 0x2124039851710ee 0x153c4bf87eb00b2)) (q (w 0x168c07280df1ee6 0x3f412d80771fd2 0x253400389030856 0x160c4a381f5001a) (w 0x18cc1dd871108f6 0x1c8c2b68949004e 0xc00580110276 0x422d809b0d9a))) (q (q (w 0x6e2003c00906f6 0x904017400d8206 0x34490401188b2 0x2404d80031ec2) (w 0x79c0298924801b 0x24366800d03ea 0x4003876b002a 0x2534001809b1ec2)) (q (w 0x3600080070ebe 0x2c009c47b0165 0xbb200dc00d0692 0x205445b842d1cfe) (w 0x1fac2a7884d15aa 0xd407280df1ee6 0x168c12d872506f6 0x93c1e983bb14f6)))) (q (q (q (w 0x21c400ec70d0b86 0x5436685c3049e 0x9e404d870d0276 0x1c3b5800d0036) (w 0x1dac4a380090002 0x4a006c001000e 0x7d44a340138692 0x4003876b001a)) (q (w 0x1c3af894d0012 0x27404d40078002 0x264908279000e 0x12a43c08c2f078d) (w 0x3640078084801b 0x19bc2b98725007a 0xdf403884590b86 0x22f45a488e8801f))) (q (q (w 0x73c0f981e9081e 0x1b343b68385001e 0xdf46dc80090002 0x42007c09b000e) (w 0x462b9870d03ea 0x8b459e804f02ad 0x33f4006401b86fa 0xfc07b81010b46)) (q (w 0xeec00e8a7b04b6 0x362e1857103ea 0x3e13c800f125d 0xc00780111291) (w 0x1b340cc800f8136 0x344a440118002 0x1b34001800f0022 0x3604d80070002))))) (q (q (q (q (w 0x3e00580130011 0x4600086cd0332 0x23ba009c0190011 0x16c44f389031726) (w 0x3b411683bb02ba 0x251c297876b0b06 0x1b34001893b0f76 0x1c1be809b0002)) (q (w 0x3c008800d0e7a 0x3a0c7298e74801b 0x253200cc7d71642 0x21645a5401d801a) (w 0x7d4071805d06aa 0x962dd825a803f 0x1f0c0d88c1702f9 0x1fac42684df102a))) (q (q (w 0x3dcc25487b71306 0xd1a002c5a3000a 0x20dc81b85c11632 0x19a404c8a2d0a96) (w 0x99c25884b3045a 0x2413c841104da 0xeec012801d0ebe 0xdf4008800f03ea)) (q (w 0x76000809b000e 0x267c03b87830009 0x240c21580fd206e 0x9401f801f003a) (w 0x1b3430381f50776 0x1c44008800706fa 0x26c000800f04f2 0x28b44bd829a800b)))) (q (q (q (w 0x1ea42ea85cf05ce 0xdf470c801b0f2a 0x3f43198669045a 0x854528401b83b6) (w 0x1ac6c084a5118e 0x76c155801b00ae 0x2a41dd890301fa 0x1d7c2c1852f045a)) (q (w 0x25343dd893b128e 0x43668279000a 0x24003837d0136 0x160078011001a) (w 0x330c40c877f084d 0x3b94118814f0d32 0x28b432987af101a 0x9441a387ef0fe2))) (q (q (w 0x19a411681db06fa 0x20da007c3bb0c66 0xdf4001897b1f76 0x9e4334822d0a5e) (w 0x543b583bb000e 0x15b400986830016 0x44000809b000a 0x343c437900e8037)) (q (w 0x9fc13d82e50032 0x3940a6801b0f9e 0x19a41dd80fd001e 0x4c3418903045a) (w 0x9e43b5894d0152 0x440028573002a 0x1c1be8009001a 0xc4002c0010136))))))) (q (q (q (q (q (w 0xd048108ac2800f 0x4443f48009864e 0xf646bb89770212 0x1c442e1808d0776) (w 0x2c002894508b2 0x9e4003894d0fea 0xdb43fa400d800a 0x36002800d000e)) (q (w 0x1a8458d8c2d06a1 0x1d7c2a78d03109a 0x251422c87110002 0x3e31983270016) (w 0x37b4112846b10f5 0x1d5418a86a100f2 0x2c4a280030816 0x2a5c3af830f08b6))) (q (q (w 0x18c55440118002 0x231c00481f70a22 0x3c04481090222 0x16e42f9808d11de) (w 0x251422c87110022 0x199c3fa836d07ea 0x2c46e83bb04f2 0x4002800d0062)) (q (w 0x10ac44089028013 0x9e422c87f50012 0x2c00289450062 0x6243fa40098c0e) (w 0x24006c00704f2 0x260058005128a 0x35dc0878023036d 0x23743fa85c307b2)))) (q (q (q (w 0x1844a6892f1276 0x1c444e280010d9a 0x144a2800904f2 0x126446e400f8016) (w 0x244e28001001e 0x1b34171400f800a 0xa244a640118002 0xc4a480050fea)) (q (w 0x21bc5a380168027 0x2b0c19787ef0576 0x90c11686690776 0x24bc4a487f506f2) (w 0xc0048061001e 0x144a280010d9a 0x277c51f40098016 0xc48482b7001f))) (q (q (w 0x251200ac00b128a 0x2374237800b001a 0x58a006c001000a 0x1c942cd8aab0b72) (w 0xc9c1b683d90196 0xadc0078902802f 0x14bc00b894d0526 0x343dd893b0e46)) (q (w 0x161c23782430776 0x252401888dd0fea 0xc00489470ed6 0x144a280010d9a) (w 0x184c05740098016 0x3e39283bb1eb2 0x3a00cc00511b9 0x1c004836d07b2))))) (q (q (q (w 0x423789470b86 0x1fd400589450e1a 0x3e0028019129a 0x4e0078013000d) (w 0x4c006c00d128d 0x5cc29780168037 0x44121894d1276 0x251c3b58019001e)) (q (w 0x1c00d80010026 0x247a007c0050fea 0x842b6849900f6 0x25142b782790032) (w 0x400780090016 0x2a1a008c0070776 0xeec008817700f6 0x2c002894504f2))) (q (q (w 0x15b400c8499000e 0x46000800f0012 0xa4c00a400d801a 0x15b424c8003127e) (w 0x1c1dd800d0012 0x640078011128e 0x25141dd807b0002 0x242b68499000e)) (q (w 0x400c800f0016 0x50fea 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h42 h50 h62 h64 h122 h124
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u26 := (R (R (R Z4039 u42 42) u90 90) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2351709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R u1 Z3 1),(R u1 Z3 1)⟩,Z808,Z1587,Z2431⟩,⟨⟨Z180,Z3823,Z180,Z180⟩,Z1020,Z1822,Z2683⟩,⟨⟨Z521,Z3969,Z521,Z521⟩,Z1202,Z2017,(R u57 Z2925 57)⟩,⟨Z645,Z1425,(R u124 Z2259 124),Z3325⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,Z824,Z1614,(R Z2461 u64 64)⟩,⟨⟨Z291,Z3874,Z291,Z291⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1867,Z2806⟩,⟨⟨Z544,(R (R Z4054 u42 42) u106 106),Z544,Z544⟩,Z1227,Z2047,(R u124 Z3098 124)⟩,⟨Z720,(R u21 Z1467 21),(R u62 Z2339 62),Z3424⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,(R u1 Z104 1),(R u1 Z104 1)⟩,Z944,Z1657,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z378,Z3902,Z378,Z378⟩,(R u85 Z1111 85),(R u37 Z1913 37),Z2849⟩,⟨⟨Z564,Z4110,Z564,Z564⟩,(R (R u26 Z1311 26) u58 58),(R u57 Z2083 57),(R Z3232 u64 64)⟩,⟨Z767,(R u26 Z1517 26),Z2387,Z3465⟩⟩,⟨⟨⟨Z152,Z3763,Z152,Z152⟩,(R Z985 u81 81),Z1785,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u26 Z465 26),Z3931,(R u26 Z465 26),(R u26 Z465 26)⟩,(R u85 Z1170 85),(R u37 Z1969 37),(R Z2885 u64 64)⟩,⟨Z598,(R Z1388 u89 89),(R (R Z2217 u105 105) u123 123),(R u124 Z3296 124)⟩,⟨Z786,Z1565,Z2412,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,Z812,Z1592,Z2436⟩,⟨⟨Z184,Z3828,Z184,Z184⟩,Z1025,Z1839,(R u124 Z2693 124)⟩,⟨⟨Z528,Z3974,Z528,Z528⟩,Z1215,Z2023,(R (R u57 Z2929 57) u58 58)⟩,⟨(R Z670 u69 69),(R u124 Z1429 124),(R u124 Z2269 124),Z3331⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3652,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u50 Z896 50),(R Z1630 u64 64),Z2482⟩,⟨⟨Z308,Z3878,Z308,Z308⟩,(R u21 Z1079 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2814⟩,⟨⟨Z548,Z4061,Z548,Z548⟩,(R u57 (R u26 Z1242 26) 57),Z2051,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z724,(R u85 Z1487 85),(R u62 Z2349 62),Z3433⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,(R u65 Z118 65),(R u65 Z118 65)⟩,Z956,(R u50 Z1728 50),Z2616⟩,⟨⟨Z402,Z3908,Z402,Z402⟩,(R u21 Z1131 21),(R u101 Z1936 101),(R Z2856 u117 117)⟩,⟨⟨Z574,(R (R Z4117 u42 42) u106 106),Z574,Z574⟩,Z1341,Z2187,(R Z3236 u64 64)⟩,⟨Z773,Z1540,Z2391,Z3505⟩⟩,⟨⟨⟨Z157,Z3778,Z157,Z157⟩,Z991,Z1797,(R u50 Z2651 50)⟩,⟨⟨(R Z481 u42 42),Z3940,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1188,(R u37 Z1974 37),Z2906⟩,⟨Z614,(R (R Z1393 u89 89) u123 123),(R Z2221 u123 123),Z3300⟩,⟨Z790,Z1571,Z2416,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3617,(R u1 Z36 1),(R u1 Z36 1)⟩,Z816,Z1598,Z2446⟩,⟨⟨Z190,Z3832,Z190,Z190⟩,Z1038,Z1848,(R u50 Z2765 50)⟩,⟨⟨Z532,Z4022,Z532,Z532⟩,Z1219,Z2029,(R u57 Z3013 57)⟩,⟨Z694,(R u124 Z1439 124),(R u37 Z2287 37),Z3339⟩⟩,⟨⟨⟨Z87,Z3658,Z87,Z87⟩,(R u50 (R u26 Z901 26) 50),Z1638,Z2487⟩,⟨⟨Z335,Z3882,Z335,Z335⟩,(R u85 Z1103 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2829 u53 53)⟩,⟨⟨Z555,Z4069,Z555,Z555⟩,(R u26 Z1289 26),Z2055,(R u62 Z3178 62)⟩,⟨Z746,(R u62 Z1504 62),(R (R Z2376 u106 106) u126 126),Z3439⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3752,(R u65 Z128 65),(R u65 Z128 65)⟩,Z967,(R (R (R Z1763 u97 97) u106 106) u114 114),Z2626⟩,⟨⟨Z406,Z3918,Z406,Z406⟩,(R u21 Z1144 21),(R u101 Z1940 101),Z2863⟩,⟨⟨Z587,Z4129,Z587,Z587⟩,Z1364,Z2193,Z3247⟩,⟨Z778,Z1556,Z2398,Z3510⟩⟩,⟨⟨⟨Z161,Z3784,Z161,Z161⟩,Z1001,Z1808,(R u50 Z2659 50)⟩,⟨⟨Z512,Z3951,Z512,Z512⟩,Z1193,(R u101 Z1987 101),Z2910⟩,⟨Z618,(R u26 Z1397 26),Z2230,Z3310⟩,⟨Z794,Z1577,Z2421,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,Z820,Z1603,Z2457⟩,⟨⟨Z284,Z3861,Z284,Z284⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1854,(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨Z539,Z4030,Z539,Z539⟩,Z1223,Z2042,(R u124 (R u122 Z3091 122) 124)⟩,⟨Z703,(R u21 Z1449 21),(R (R Z2325 u105 105) u125 125),Z3395⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z934 u81 81) u90 90) u114 114),Z1653,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨Z369,Z3886,Z369,Z369⟩,(R u85 Z1107 85),(R u37 Z1908 37),Z2838⟩,⟨⟨Z559,Z4078,Z559,Z559⟩,(R u26 Z1300 26),Z2060,(R u62 (R Z3183 u58 58) 62)⟩,⟨Z756,(R u26 Z1512 26),Z2382,Z3456⟩⟩,⟨⟨⟨Z146,Z3759,Z146,Z146⟩,Z972,Z1773,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u65 Z443 65),Z3925,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1166 85),(R u37 Z1959 37),(R Z2880 u64 64)⟩,⟨⟨Z591,Z4140,Z591,Z591⟩,Z1372,Z2201,(R (R Z3260 u123 123) u125 125)⟩,⟨Z782,Z1560,Z2406,Z3517⟩⟩,⟨⟨⟨Z175,Z3791,Z175,Z175⟩,Z1012,(R Z1817 u97 97),(R u124 Z2678 124)⟩,⟨⟨Z517,Z3960,Z517,Z517⟩,Z1197,(R u101 Z1998 101),(R u57 Z2921 57)⟩,⟨Z630,(R u26 Z1405 26),(R u124 Z2255 124),Z3319⟩,⟨Z804,Z1583,Z2427,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R u1 Z9 1),(R u1 Z9 1)⟩,Z809,Z1588,Z2432⟩,⟨⟨Z181,Z3825,Z181,Z181⟩,Z1021,Z1829,(R u124 Z2690 124)⟩,⟨⟨Z522,(R (R Z3970 u42 42) u106 106),Z522,Z522⟩,Z1205,Z2019,(R u57 Z2926 57)⟩,⟨Z647,Z1426,(R u124 Z2266 124),Z3327⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R u65 Z63 65),(R u65 Z63 65)⟩,Z825,Z1627,Z2468⟩,⟨⟨Z293,Z3875,Z293,Z293⟩,Z1076,Z1868,Z2811⟩,⟨⟨Z545,Z4055,Z545,Z545⟩,Z1228,Z2048,(R u124 (R Z3103 u123 123) 124)⟩,⟨Z721,Z1470,(R u62 Z2343 62),Z3427⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,Z945,Z1658,Z2594⟩,⟨⟨Z379,Z3903,Z379,Z379⟩,(R u85 Z1112 85),(R u101 Z1932 101),Z2850⟩,⟨⟨Z565,Z4113,Z565,Z565⟩,(R (R u26 Z1312 26) u58 58),Z2170,(R Z3233 u64 64)⟩,⟨Z770,(R u62 (R u26 Z1518 26) 62),Z2388,Z3467⟩⟩,⟨⟨⟨Z154,Z3764,Z154,Z154⟩,(R Z988 u81 81),(R Z1787 u33 33),Z2647⟩,⟨⟨(R u26 Z471 26),Z3933,(R u26 Z471 26),(R u26 Z471 26)⟩,(R u85 Z1171 85),(R u37 Z1970 37),Z2888⟩,⟨Z610,(R (R Z1389 u89 89) u123 123),(R Z2218 u105 105),(R u124 Z3297 124)⟩,⟨Z787,Z1566,Z2413,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,Z813,Z1595,Z2437⟩,⟨⟨Z185,Z3829,Z185,Z185⟩,Z1032,Z1842,(R Z2696 u114 114)⟩,⟨⟨Z529,Z3977,Z529,Z529⟩,Z1216,Z2025,(R u57 Z3010 57)⟩,⟨Z671,(R u124 Z1430 124),(R Z2271 u106 106),Z3333⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u26 Z897 26),(R Z1631 u64 64),Z2484⟩,⟨⟨Z309,Z3879,Z309,Z309⟩,(R u21 Z1080 21),(R u101 Z1889 101),Z2815⟩,⟨⟨Z550,Z4064,Z550,Z550⟩,(R u57 (R u26 Z1245 26) 57),Z2052,(R u57 Z3117 57)⟩,⟨Z735,(R (R Z1496 u89 89) u125 125),(R Z2351 u42 42),Z3434⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z957 u17 17),(R (R Z1734 u33 33) u42 42),Z2618⟩,⟨⟨Z403,Z3911,Z403,Z403⟩,(R u21 Z1133 21),(R u101 Z1937 101),(R Z2858 u117 117)⟩,⟨⟨Z576,(R (R Z4120 u42 42) u106 106),Z576,Z576⟩,Z1358,Z2188,Z3237⟩,⟨Z774,(R (R Z1551 u90 90) u126 126),Z2392,Z3506⟩⟩,⟨⟨⟨Z158,Z3780,Z158,Z158⟩,Z994,Z1799,Z2653⟩,⟨⟨Z486,Z3946,Z486,Z486⟩,Z1189,Z1983,Z2907⟩,⟨Z615,Z1394,(R (R Z2222 u105 105) u123 123),(R u124 Z3307 124)⟩,⟨Z791,Z1572,Z2417,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,Z817,Z1599,Z2448⟩,⟨⟨Z192,Z3833,Z192,Z192⟩,Z1039,Z1849,(R u50 Z2766 50)⟩,⟨⟨Z533,(R (R Z4023 u42 42) u106 106),Z533,Z533⟩,Z1220,Z2030,(R u57 Z3014 57)⟩,⟨Z697,(R u124 Z1440 124),(R u37 Z2296 37),Z3341⟩⟩,⟨⟨⟨Z88,Z3660,Z88,Z88⟩,(R u50 (R u26 Z903 26) 50),Z1642,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R Z349 u69 69),Z3883,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1104 85),Z1905,(R Z2830 u53 53)⟩,⟨⟨Z556,Z4070,Z556,Z556⟩,(R u26 Z1293 26),Z2056,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨Z747,(R u26 Z1506 26),(R (R Z2378 u106 106) u126 126),Z3443⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3753,(R u65 Z129 65),(R u65 Z129 65)⟩,Z969,Z1765,Z2627⟩,⟨⟨(R u1 Z408 1),Z3919,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1156 85),(R u101 Z1941 101),Z2869⟩,⟨⟨Z588,Z4132,Z588,Z588⟩,Z1365,Z2194,Z3257⟩,⟨Z779,Z1557,Z2399,Z3512⟩⟩,⟨⟨⟨Z164,Z3786,Z164,Z164⟩,Z1002,Z1811,(R u50 Z2660 50)⟩,⟨⟨Z513,Z3952,Z513,Z513⟩,Z1194,(R u101 Z1995 101),Z2911⟩,⟨Z619,Z1399,Z2232,(R Z3314 u126 126)⟩,⟨Z795,Z1579,Z2424,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3635,(R u1 Z44 1),(R u1 Z44 1)⟩,Z821,Z1605,(R Z2458 u64 64)⟩,⟨⟨Z285,Z3866,Z285,Z285⟩,(R u85 Z1060 85),Z1862,(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨Z541,Z4033,Z541,Z541⟩,Z1224,Z2043,(R u124 (R u122 Z3094 122) 124)⟩,⟨Z716,(R u21 Z1452 21),Z2329,Z3397⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3668,(R u1 Z101 1),(R u1 Z101 1)⟩,Z936,Z1654,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨Z370,Z3895,Z370,Z370⟩,(R u85 Z1108 85),(R u37 Z1909 37),Z2839⟩,⟨⟨Z560,(R (R Z4103 u42 42) u106 106),Z560,Z560⟩,(R u26 Z1302 26),Z2061,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨Z757,(R u62 (R u26 Z1513 26) 62),Z2383,Z3460⟩⟩,⟨⟨⟨Z149,Z3760,Z149,Z149⟩,Z980,Z1774,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3928,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1167 85),(R u37 Z1960 37),(R Z2881 u64 64)⟩,⟨⟨Z593,Z4150,Z593,Z593⟩,Z1373,Z2203,(R Z3261 u125 125)⟩,⟨Z783,Z1561,Z2408,Z3519⟩⟩,⟨⟨⟨Z176,Z3792,Z176,Z176⟩,Z1013,Z1818,Z2679⟩,⟨⟨Z518,Z3963,Z518,Z518⟩,Z1199,(R u101 Z2000 101),(R u57 Z2922 57)⟩,⟨(R Z640 u5 5),(R u26 Z1406 26),Z2256,Z3321⟩,⟨Z805,Z1584,Z2428,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3593,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z810,Z1589,Z2433⟩,⟨⟨Z182,Z3826,Z182,Z182⟩,Z1022,Z1831,(R u124 Z2691 124)⟩,⟨⟨Z524,Z3971,Z524,Z524⟩,Z1206,Z2020,(R u57 Z2927 57)⟩,⟨Z648,(R u124 Z1427 124),Z2267,Z3328⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R u65 Z64 65),(R u65 Z64 65)⟩,Z883,(R Z1628 u64 64),Z2469⟩,⟨⟨(R Z298 u69 69),Z3876,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1077 21),Z1869,Z2812⟩,⟨⟨Z546,Z4056,Z546,Z546⟩,Z1231,Z2049,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z722,(R u85 Z1475 85),Z2344,Z3430⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R u65 Z116 65),(R u65 Z116 65)⟩,Z946,Z1712,Z2613⟩,⟨⟨Z400,Z3906,Z400,Z400⟩,Z1128,(R u101 Z1933 101),Z2851⟩,⟨⟨Z566,(R (R Z4114 u42 42) u106 106),Z566,Z566⟩,(R (R u26 Z1313 26) u58 58),Z2179,(R Z3234 u64 64)⟩,⟨Z771,(R u62 (R u26 Z1519 26) 62),Z2389,Z3500⟩⟩,⟨⟨⟨Z155,Z3775,Z155,Z155⟩,Z989,(R Z1788 u33 33),(R u50 Z2648 50)⟩,⟨⟨(R u26 Z473 26),Z3936,(R u26 Z473 26),(R u26 Z473 26)⟩,Z1182,(R u37 Z1971 37),Z2892⟩,⟨Z612,(R (R Z1390 u89 89) u123 123),(R (R Z2219 u105 105) u123 123),Z3298⟩,⟨Z788,Z1569,Z2414,Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3615,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z814,Z1596,Z2439⟩,⟨⟨Z186,Z3830,Z186,Z186⟩,Z1036,Z1843,Z2753⟩,⟨⟨Z530,Z3980,Z530,Z530⟩,Z1217,Z2026,(R u57 Z3011 57)⟩,⟨Z680,Z1437,Z2276,Z3335⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u50 (R u26 Z898 26) 50),(R Z1632 u64 64),Z2485⟩,⟨⟨Z331,Z3880,Z331,Z331⟩,(R u21 Z1083 21),(R u101 Z1891 101),Z2823⟩,⟨⟨Z551,Z4067,Z551,Z551⟩,(R u57 Z1248 57),Z2053,(R u57 Z3118 57)⟩,⟨Z742,Z1500,Z2359,Z3436⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z959 u17 17),Z1751,Z2619⟩,⟨⟨Z404,Z3914,Z404,Z404⟩,(R u21 Z1140 21),(R u101 Z1938 101),Z2859⟩,⟨⟨Z580,(R (R Z4123 u42 42) u106 106),Z580,Z580⟩,Z1362,Z2191,Z3245⟩,⟨Z775,Z1553,Z2394,Z3508⟩⟩,⟨⟨⟨Z159,Z3782,Z159,Z159⟩,Z995,Z1800,Z2654⟩,⟨⟨Z496,Z3949,Z496,Z496⟩,Z1190,(R u101 Z1985 101),Z2908⟩,⟨Z616,(R u26 Z1395 26),Z2223,(R u124 Z3308 124)⟩,⟨Z792,Z1573,Z2418,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,Z818,Z1600,Z2450⟩,⟨⟨Z193,Z3841,Z193,Z193⟩,Z1040,Z1850,(R u62 Z2767 62)⟩,⟨⟨Z534,Z4024,Z534,Z534⟩,Z1221,Z2031,(R u57 Z3015 57)⟩,⟨Z698,(R Z1441 u90 90),(R u101 Z2304 101),Z3351⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,(R u1 Z90 1),(R u1 Z90 1)⟩,Z921,Z1643,(R u50 Z2554 50)⟩,⟨⟨(R Z352 u69 69),Z3884,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1105 85),(R u37 Z1906 37),(R Z2832 u53 53)⟩,⟨⟨Z557,Z4072,Z557,Z557⟩,(R u26 Z1294 26),Z2057,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨Z749,(R u62 (R u26 Z1507 26) 62),(R (R Z2380 u106 106) u126 126),Z3445⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,Z970,Z1770,Z2630⟩,⟨⟨(R u65 Z434 65),Z3922,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1157 85),Z1957,Z2875⟩,⟨⟨Z589,Z4134,Z589,Z589⟩,Z1366,Z2195,(R (R Z3258 u123 123) u125 125)⟩,⟨Z780,Z1558,Z2400,Z3514⟩⟩,⟨⟨⟨Z173,Z3787,Z173,Z173⟩,Z1010,(R Z1813 u97 97),(R u50 Z2663 50)⟩,⟨⟨Z515,Z3954,Z515,Z515⟩,Z1195,(R u101 Z1996 101),(R u57 Z2919 57)⟩,⟨Z621,Z1400,Z2241,Z3317⟩,⟨Z796,Z1580,Z2425,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3639,(R u1 Z45 1),(R u1 Z45 1)⟩,Z822,Z1606,(R Z2459 u64 64)⟩,⟨⟨Z287,Z3868,Z287,Z287⟩,(R u85 Z1062 85),Z1865,Z2795⟩,⟨⟨Z542,Z4050,Z542,Z542⟩,Z1225,Z2045,(R u124 Z3095 124)⟩,⟨Z718,(R u21 Z1461 21),(R u62 Z2332 62),Z3412⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3670,(R u1 Z102 1),(R u1 Z102 1)⟩,Z941,Z1655,(R (R u50 Z2565 50) u58 58)⟩,⟨⟨Z371,Z3896,Z371,Z371⟩,(R u85 Z1109 85),(R u37 Z1910 37),Z2840⟩,⟨⟨Z562,Z4104,Z562,Z562⟩,(R u26 Z1305 26),(R u57 Z2076 57),Z3211⟩,⟨Z760,(R u62 Z1515 62),Z2385,Z3462⟩⟩,⟨⟨⟨Z150,Z3761,Z150,Z150⟩,Z982,Z1775,(R Z2643 u113 113)⟩,⟨⟨Z459,(R (R Z3929 u42 42) u106 106),Z459,Z459⟩,(R u85 Z1168 85),(R u37 Z1961 37),(R Z2883 u64 64)⟩,⟨⟨Z595,Z4153,Z595,Z595⟩,Z1375,Z2205,(R (R Z3263 u123 123) u125 125)⟩,⟨Z784,Z1562,Z2409,Z3521⟩⟩,⟨⟨⟨Z177,Z3820,Z177,Z177⟩,Z1014,Z1819,(R u124 Z2681 124)⟩,⟨⟨Z519,Z3965,Z519,Z519⟩,Z1200,Z2011,(R u57 Z2923 57)⟩,⟨(R Z643 u5 5),(R u26 Z1408 26),(R u124 Z2257 124),Z3322⟩,⟨Z806,Z1585,Z2429,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3610,(R u65 Z19 65),(R u65 Z19 65)⟩,Z811,Z1591,Z2435⟩,⟨⟨Z183,Z3827,Z183,Z183⟩,Z1023,Z1833,Z2692⟩,⟨⟨Z525,Z3972,Z525,Z525⟩,Z1213,Z2022,(R u57 Z2928 57)⟩,⟨(R Z669 u69 69),Z1428,(R u124 Z2268 124),Z3330⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u26 Z894 26),(R Z1629 u64 64),Z2471⟩,⟨⟨Z305,Z3877,Z305,Z305⟩,(R u21 Z1078 21),Z1870,Z2813⟩,⟨⟨Z547,Z4058,Z547,Z547⟩,(R u57 (R u26 Z1239 26) 57),Z2050,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z723,(R u85 Z1481 85),(R u62 Z2345 62),Z3432⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,Z954,(R u50 Z1724 50),Z2615⟩,⟨⟨Z401,(R (R Z3907 u42 42) u106 106),Z401,Z401⟩,(R u21 Z1130 21),(R u101 Z1934 101),(R Z2855 u117 117)⟩,⟨⟨Z567,(R (R Z4115 u42 42) u106 106),Z567,Z567⟩,(R (R u26 Z1314 26) u58 58),Z2185,(R Z3235 u64 64)⟩,⟨Z772,Z1529,Z2390,Z3501⟩⟩,⟨⟨⟨Z156,Z3776,Z156,Z156⟩,Z990,Z1796,(R u50 Z2650 50)⟩,⟨⟨(R u26 Z476 26),Z3939,(R u26 Z476 26),(R u26 Z476 26)⟩,Z1187,(R u37 Z1972 37),Z2893⟩,⟨Z613,(R (R Z1391 u89 89) u123 123),(R (R Z2220 u105 105) u123 123),Z3299⟩,⟨Z789,Z1570,Z2415,Z3546⟩⟩⟩,⟨⟨⟨⟨Z35,Z3616,Z35,Z35⟩,Z815,Z1597,Z2444⟩,⟨⟨Z187,Z3831,Z187,Z187⟩,Z1037,Z1844,(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨Z531,Z4019,Z531,Z531⟩,Z1218,Z2028,(R u57 Z3012 57)⟩,⟨Z684,(R u124 Z1438 124),(R u37 Z2278 37),Z3337⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u50 Z899 50),Z1637,Z2486⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,(R u21 Z1085 21),(R u101 Z1895 101),Z2824⟩,⟨⟨Z554,(R (R Z4068 u42 42) u106 106),Z554,Z554⟩,(R u57 Z1251 57),Z2054,(R u57 Z3124 57)⟩,⟨Z743,(R u26 Z1501 26),Z2370,Z3437⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z962 u17 17),(R (R (R Z1759 u97 97) u106 106) u114 114),Z2620⟩,⟨⟨Z405,Z3917,Z405,Z405⟩,(R u21 Z1142 21),(R u101 Z1939 101),Z2862⟩,⟨⟨Z586,Z4126,Z586,Z586⟩,Z1363,Z2192,Z3246⟩,⟨Z777,Z1554,Z2395,Z3509⟩⟩,⟨⟨⟨Z160,Z3783,Z160,Z160⟩,Z999,Z1801,Z2657⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z3950 u42 42) u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,Z1191,(R u101 Z1986 101),Z2909⟩,⟨Z617,(R u26 Z1396 26),Z2228,(R u124 Z3309 124)⟩,⟨Z793,Z1574,Z2420,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,Z819,Z1601,(R Z2456 u64 64)⟩,⟨⟨Z258,Z3854,Z258,Z258⟩,Z1041,Z1853,(R u62 Z2768 62)⟩,⟨⟨Z538,Z4025,Z538,Z538⟩,Z1222,Z2034,(R u124 (R u122 Z3090 122) 124)⟩,⟨Z699,Z1447,(R u101 Z2317 101),Z3392⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z933 u81 81) u90 90) u114 114),Z1652,(R u50 Z2560 50)⟩,⟨⟨Z360,Z3885,Z360,Z360⟩,(R u85 Z1106 85),(R u37 Z1907 37),Z2837⟩,⟨⟨Z558,Z4075,Z558,Z558⟩,(R u26 Z1299 26),Z2058,(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨Z753,(R u26 Z1511 26),(R (R Z2381 u106 106) u126 126),Z3446⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,Z971,Z1771,Z2639⟩,⟨⟨(R u65 Z437 65),Z3924,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1159 85),Z1958,Z2878⟩,⟨⟨Z590,Z4137,Z590,Z590⟩,Z1367,Z2196,(R (R Z3259 u123 123) u125 125)⟩,⟨Z781,Z1559,Z2401,Z3515⟩⟩,⟨⟨⟨Z174,Z3789,Z174,Z174⟩,Z1011,(R Z1814 u97 97),Z2666⟩,⟨⟨Z516,Z3957,Z516,Z516⟩,Z1196,(R u101 Z1997 101),(R u57 Z2920 57)⟩,⟨Z622,Z1402,Z2254,Z3318⟩,⟨Z797,Z1582,Z2426,Z3574⟩⟩⟩,⟨⟨⟨⟨Z61,Z3641,Z61,Z61⟩,Z823,Z1608,(R Z2460 u64 64)⟩,⟨⟨Z288,Z3873,Z288,Z288⟩,(R u85 Z1066 85),Z1866,(R (R (R Z2804 u114 114) u117 117) u126 126)⟩,⟨⟨Z543,Z4053,Z543,Z543⟩,Z1226,Z2046,(R u124 Z3097 124)⟩,⟨Z719,(R u21 Z1462 21),Z2333,Z3420⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3680,(R u1 Z103 1),(R u1 Z103 1)⟩,Z943,Z1656,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z372,Z3897,Z372,Z372⟩,(R u85 Z1110 85),(R u37 Z1911 37),Z2841⟩,⟨⟨Z563,Z4107,Z563,Z563⟩,(R (R u26 Z1310 26) u58 58),(R u57 Z2080 57),Z3231⟩,⟨Z764,(R u62 Z1516 62),Z2386,Z3463⟩⟩,⟨⟨⟨Z151,Z3762,Z151,Z151⟩,(R Z983 u81 81),Z1782,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u26 Z462 26),Z3930,(R u26 Z462 26),(R u26 Z462 26)⟩,(R u85 Z1169 85),(R u37 Z1962 37),(R Z2884 u64 64)⟩,⟨⟨Z597,Z4164,Z597,Z597⟩,Z1384,Z2214,(R u124 Z3295 124)⟩,⟨Z785,Z1563,Z2411,Z3522⟩⟩,⟨⟨⟨Z178,Z3821,Z178,Z178⟩,Z1015,Z1820,(R u124 Z2682 124)⟩,⟨⟨Z520,Z3966,Z520,Z520⟩,Z1201,Z2016,(R u57 Z2924 57)⟩,⟨(R Z644 u5 5),Z1411,Z2258,Z3323⟩,⟨Z807,Z1586,Z2430,Z3579⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
