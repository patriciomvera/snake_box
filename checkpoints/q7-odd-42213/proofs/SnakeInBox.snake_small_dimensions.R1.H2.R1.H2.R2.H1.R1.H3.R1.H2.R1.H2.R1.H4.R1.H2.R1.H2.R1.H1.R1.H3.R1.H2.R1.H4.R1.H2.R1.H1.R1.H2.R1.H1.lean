import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2569932 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 11274838056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 94569074278532) (lf 14832771277) (lf 8523620417)) (node (node (lf 24740957921293) (lf 1925315) (lf 24740957921293) (lf 24740957921293)) (lf 4228243495) (lf 53332287348821) (lf 3424565)) (node (lf 100615985504407) (lf 35737953443865) (lf 140202699579599) (lf 3482023)) (node (lf 52231030431767) (lf 680003) (lf 69826572574823) (lf 92369446043676))) (node (node (node (lf 2483134469) (lf 13422362676) (lf 2483134469) (lf 2483134469)) (lf 127005875364007) (lf 16040845519) (lf 3416479)) (node (node (lf 114910844559497) (lf 819284) (lf 114910844559497) (lf 114910844559497)) (lf 62125695672361) (lf 15101272265) (lf 3293509)) (node (lf 84628054144109948558278664) (lf 33538661785629) (lf 55531981545509) (lf 3506557)) (node (lf 18144022437905) (lf 56630151028807) (lf 111225344864161882050265136) (lf 10603487262))) (node (node (node (lf 10134560903) (lf 123157516910646) (lf 10134560903) (lf 10134560903)) (lf 128104984289447) (lf 5839167571) (lf 3244315)) (node (node (lf 15944596496389) (lf 15772418144) (lf 15944596496389) (lf 15944596496389)) (lf 3691405331) (lf 6241869909) (lf 3424597)) (node (lf 10404369013426501148690) (lf 34638307647519) (lf 131407143297191) (lf 13087408144)) (node (lf 106113677910173) (lf 48933166964805) (lf 7986798647) (lf 139648580960286))) (node (node (node (lf 22541666230281) (lf 15772155968) (lf 22541666230281) (lf 22541666230281)) (lf 1532067) (lf 103367511432038939215151174) (lf 3309863)) (node (node (lf 17044108140551) (lf 17046683760) (lf 17044108140551) (lf 17044108140551)) (lf 93696104730989123407757334) (lf 69825364451415) (lf 3375461)) (node (lf 121506840682651) (lf 140200551833759) (lf 15638257865) (lf 105563317338136)) (node (lf 1335331) (lf 1695949) (lf 761917) (lf 15033172003)))) (node (node (node (node (lf 1597573) (lf 117659019165736) (lf 1597573) (lf 1597573)) (lf 30239321546759) (lf 1695823) (lf 7584096321)) (node (node (lf 112710479093893) (lf 17047249022) (lf 112710479093893) (lf 112710479093893)) (lf 7449600047) (lf 53332287348761) (lf 3359031)) (node (lf 118209782161559) (lf 4228341787) (lf 9371950412022486253726) (lf 3424627)) (node (lf 105014166282395) (lf 55530505183301) (lf 69826438291503) (lf 10469531676))) (node (node (node (lf 78582687194285503361908741) (lf 819252) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1384489) (lf 53331750412361) (lf 3227913)) (node (node (lf 1204243) (lf 917588) (lf 1204243) (lf 1204243)) (lf 91882494649641645491191824) (lf 1008925627905540248) (lf 3375433)) (node (lf 84628054252200188107194376) (lf 106115557187741) (lf 13134550210374361710628) (lf 3506559)) (node (lf 53328528793617) (lf 56630687883271) (lf 974899) (lf 100066161770526))) (node (node (node (lf 13355835527) (lf 15772074038) (lf 13355835527) (lf 13355835527)) (lf 1044931881915957412) (lf 5839151123) (lf 3440925)) (node (node (lf 46730922074117) (lf 876644) (lf 46730922074117) (lf 46730922074117)) (lf 11363464596172608782372) (lf 6510321693) (lf 3359063)) (node (lf 120407194820755) (lf 96114251527134608856825886) (lf 130857387475110) (lf 123154966773776)) (node (lf 106113677910161) (lf 99135754491495030974873608) (lf 1040507) (lf 1335348))) (node (node (node (lf 79791760605864921497911300) (lf 13423370312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094042157) (lf 103367511432038939215052822) (lf 3506473)) (node (lf 47830433718279) (lf 12752183462) (lf 69825364418591) (lf 3506533)) (node (lf 6936696433977169445004) (lf 96716463925156082222497824) (lf 128108541313192) (lf 10201235480)) (node (lf 811043) (lf 1695939) (lf 8523735135) (lf 15435874339)))) (node (node (node (node (lf 1335443) (lf 11275165736) (lf 1335443) (lf 1335443)) (lf 56628540137479) (lf 6375989319) (lf 3227907)) (node (node (lf 17043571204103) (lf 13422592072) (lf 17043571204103) (lf 17043571204103)) (lf 16040468655) (lf 48933972287513) (lf 3506487)) (node (lf 118209782145159) (lf 12819325083) (lf 1013431976714764496) (lf 3252619)) (node (lf 8191075032088930599054) (lf 55531042086981) (lf 140203773452463) (lf 117658213859356))) (node (node (node (lf 10000375941) (lf 917556) (lf 10000375941) (lf 10000375941)) (lf 31339370061861) (lf 62127843385361) (lf 3490067)) (node (node (lf 10134659219) (lf 126458199326806) (lf 10134659219) (lf 10134659219)) (lf 106114751766673) (lf 6376087579) (lf 3539273)) (node (lf 972861642219094152) (lf 35738356244535) (lf 57731273252903) (lf 86871082516496)) (node (lf 53328528777241) (lf 118210990497927) (lf 811091) (lf 109961766567966))) (node (node (node (lf 1122313) (lf 13087801408) (lf 1122313) (lf 1122313)) (lf 483375) (lf 12544200349672429731908) (lf 3408159)) (node (node (lf 46732801122309) (lf 15435915366) (lf 46732801122309) (lf 46732801122309)) (lf 11363464596172608667668) (lf 123709890863261) (lf 3490135)) (node (lf 981886983818403986) (lf 106115691372719) (lf 57731273498665) (lf 139647641436176)) (node (lf 123705863938201) (lf 128107132035271) (lf 1007725) (lf 12886237248))) (node (node (node (lf 84122371432581) (lf 14362894422) (lf 84122371432581) (lf 84122371432581)) (lf 7315234829) (lf 119311441649815) (lf 3244331)) (node (lf 47832446984211) (lf 31339772813353) (lf 123710025195679) (lf 3424615)) (node (lf 8117414157133615890572) (lf 106115624304816) (lf 1007723) (lf 126454038577176)) (node (lf 29140078370853) (lf 1925339) (lf 17114710238) (lf 1925283)))) (node (node (node (node (lf 872488965) (lf 12214255668) (lf 872488965) (lf 872488965)) (lf 100617059377319) (lf 14966989007) (lf 3318163)) (node (node (lf 927837191354310790) (lf 13422690376) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040583343) (lf 123709622509721) (lf 3440961)) (node (lf 13745439023113) (lf 4094124061) (lf 1013431976446263456) (lf 3375485)) (node (lf 1318945) (lf 112713432342661) (lf 7584211053) (lf 10469859356))) (node (node (node (lf 4764803079) (lf 13087719478) (lf 4764803079) (lf 4764803079)) (lf 89464347790445215167578120) (lf 123709085556937) (lf 3424537)) (node (node (lf 29138736029715) (lf 139652339056726) (lf 29138736029715) (lf 29138736029715)) (lf 3691421747) (lf 14832853147) (lf 3293515)) (node (lf 17044376608787) (lf 69823350956087) (lf 108203214782563847118569510) (lf 9664102416)) (node (lf 53328528744465) (lf 7896134315035445444742) (lf 8523800679) (lf 10604019742))) (node (node (node (lf 40134925950983) (lf 123158187999296) (lf 40134925950983) (lf 40134925950983)) (lf 1925293) (lf 12544200349672429617172) (lf 3178789)) (node (node (lf 1237015) (lf 917611) (lf 1237015) (lf 1237015)) (lf 93694038668630720082395158) (lf 53332690001999) (lf 3211615)) (node (lf 85837127663781805736280084) (lf 140200686117039) (lf 62129454227529) (lf 10939990040)) (node (lf 106113677861009) (lf 7969930299079227113608) (lf 8255283261) (lf 688163))) (node (node (node (lf 110511187435657) (lf 1597540) (lf 110511187435657) (lf 110511187435657)) (lf 12684992677) (lf 122060287959190) (lf 3457327)) (node (lf 87421443301523) (lf 31339772715033) (lf 140202833862863) (lf 3211631)) (node (lf 52231030448159) (lf 106115489988768) (lf 7584194605) (lf 139648178307096)) (node (lf 55528088969221) (lf 7315497029) (lf 1040497) (lf 17046986878))))) (node (node (node (node (node (lf 1106053) (lf 13087604776) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 14027432077) (lf 925793)) (node (node (lf 42333143965709) (lf 917571) (lf 42333143965709) (lf 42333143965709)) (lf 3154436111) (lf 48934106603593) (lf 3473717)) (node (lf 118208171548823) (lf 1531963) (lf 122609976598687) (lf 3539313)) (node (lf 86441664369572614550798358) (lf 811075) (lf 62129856897103) (lf 10469408796))) (node (node (node (lf 2483200005) (lf 688180) (lf 2483200005) (lf 2483200005)) (lf 6715398561535624495238) (lf 14966972559) (lf 3514795)) (node (node (lf 7674566190327676371080) (lf 15435874388) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416572945) (lf 123709622395033) (lf 3227975)) (node (lf 84628054252200188107210772) (lf 4094074925) (lf 57731139018789) (lf 3539325)) (node (lf 35736342749209) (lf 56630687899719) (lf 1007735) (lf 10940039198))) (node (node (node (lf 11208302727) (lf 12214632502) (lf 11208302727) (lf 11208302727)) (lf 128104447402121) (lf 6107603027) (lf 3277083)) (node (node (lf 29139004497941) (lf 15033303136) (lf 29139004497941) (lf 29139004497941)) (lf 29140480991253) (lf 6510321749) (lf 3473749)) (node (lf 102815008792731) (lf 69823216672815) (lf 130857454854342) (lf 109960827043856)) (node (lf 123705863954589) (lf 40136939708425) (lf 7986667575) (lf 11274616867))) (node (node (node (lf 40133852274697) (lf 12885819456) (lf 40133852274697) (lf 40133852274697)) (lf 1925307) (lf 103366625961301253300994070) (lf 3375401)) (node (lf 30238650343447) (lf 93696104730988573316399126) (lf 52232909938719) (lf 3391845)) (node (lf 103914386186389) (lf 7084410014100092207262) (lf 15638257833) (lf 10201096216)) (node (lf 303139) (lf 1679555) (lf 7315628093) (lf 15033720928)))) (node (node (node (node (lf 1204359) (lf 123156577386536) (lf 1204359) (lf 1204359)) (lf 56628540153895) (lf 5436465223) (lf 3162371)) (node (node (lf 918828891648401540) (lf 13422461000) (lf 918828891648401540) (lf 918828891648401540)) (lf 91277957943850287122137102) (lf 48934106505241) (lf 3408183)) (node (lf 118209782145171) (lf 8254873627) (lf 1843297) (lf 3473779)) (node (lf 105014032031895) (lf 55531042054213) (lf 110620845065368920025317422) (lf 13087506460))) (node (node (node (lf 9463472261) (lf 15435874356) (lf 9463472261) (lf 9463472261)) (lf 22542605918217) (lf 62127843434569) (lf 3178765)) (node (node (lf 1543675923) (lf 17046683732) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 1794139) (lf 3408201)) (node (lf 119307817394327) (lf 106115557073053) (lf 13134568224772871192612) (lf 3539327)) (node (lf 53330676293663) (lf 98531217785703672605851654) (lf 1007715) (lf 105563719991326))) (node (node (node (lf 11208417415) (lf 12214730806) (lf 11208417415) (lf 11208417415)) (lf 1044928033423917192) (lf 6107586579) (lf 3490077)) (node (node (lf 46732801155093) (lf 1925220) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608782356) (lf 6241820749) (lf 3408215)) (node (lf 120409073901723) (lf 106115691405495) (lf 1908841) (lf 126453501706256)) (node (lf 123705863954577) (lf 99135754527523827993837576) (lf 1007707) (lf 12214255651))) (node (node (node (lf 84122371432583) (lf 688195) (lf 84122371432583) (lf 84122371432583)) (lf 7315267629) (lf 103367511432038389123694614) (lf 3522857)) (node (lf 47832447000599) (lf 12752183446) (lf 105785658228184424664121374) (lf 3539301)) (node (lf 8117288054694580748428) (lf 106115691421873) (lf 893035) (lf 117657945423896)) (node (lf 1351843) (lf 1794255) (lf 8523604031) (lf 15436374118)))) (node (node (node (node (lf 1597587) (lf 15771959336) (lf 1597587) (lf 1597587)) (lf 88858040197222780681601030) (lf 7449731143) (lf 3252619)) (node (node (lf 25840603766799) (lf 126457259802696) (lf 25840603766799) (lf 25840603766799)) (lf 12819226791) (lf 53332287234073) (lf 3522871)) (node (lf 6715326495144419672198) (lf 104466222637210) (lf 8302034753247350751392) (lf 3449251)) (node (lf 8191210140627843104918) (lf 55531042021381) (lf 1144045712696983758) (lf 123155772080156))) (node (node (node (lf 11074183301) (lf 17046683700) (lf 11074183301) (lf 11074183301)) (lf 57728186064937) (lf 62128917192721) (lf 3522835)) (node (node (lf 10403094675) (lf 14362173526) (lf 10403094675) (lf 10403094675)) (lf 106114751733905) (lf 8255135771) (lf 3162443)) (node (lf 972865490711134344) (lf 35738356244511) (lf 108203214782563847118798918) (lf 9663963152)) (node (lf 35736342732817) (lf 127007083520135) (lf 811059) (lf 10603888670))) (node (node (node (lf 40133315338247) (lf 109964048269376) (lf 40133315338247) (lf 40133315338247)) (lf 10994736881380318609442) (lf 12544200349672429731860) (lf 3440927)) (node (node (lf 86321931657363) (lf 15772467302) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 121510666272924) (lf 3539287)) (node (lf 981886983952621714) (lf 106115691372703) (lf 62129454243913) (lf 85772107743256)) (node (lf 106113677893777) (lf 119310502125705) (lf 1007709) (lf 1335363))) (node (node (node (lf 92919001325701) (lf 15033172035) (lf 92919001325701) (lf 92919001325701)) (lf 11879686309) (lf 122609976533143) (lf 3260715)) (node (lf 30238650327047) (lf 31339772813337) (lf 123710025162959) (lf 3457383)) (node (lf 1302559) (lf 106115624304800) (lf 1958123) (lf 10201423896)) (node (lf 55528357437477) (lf 1053962173398220994) (lf 17114710206) (lf 917539)))) (node (node (node (node (lf 1409359877) (lf 12885426228) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 16040730831) (lf 3326211)) (node (node (lf 1187857) (lf 139651399532616) (lf 1187857) (lf 1187857)) (lf 16040452239) (lf 14564384969) (lf 3547567)) (node (lf 18143619768329) (lf 35738221977629) (lf 1013430876934635680) (lf 3416479)) (node (lf 18144022470681) (lf 112163408068740) (lf 62129856946257) (lf 15771861020))) (node (node (node (lf 2617434119) (lf 109963377180726) (lf 2617434119) (lf 2617434119)) (lf 89464347826474012186542088) (lf 123709085556881) (lf 3473689)) (node (node (lf 46730922074131) (lf 15033204832) (lf 46730922074131) (lf 46730922074131)) (lf 3959857203) (lf 14967070875) (lf 3342667)) (node (lf 32437673631771) (lf 35738356146207) (lf 131407277777095) (lf 100065222246416)) (node (lf 53330676293657) (lf 8486430125394151096454) (lf 8523800663) (lf 126454441230366))) (node (node (node (lf 40133315338245) (lf 12885721152) (lf 40133315338245) (lf 40133315338245)) (lf 1433763) (lf 1761367) (lf 3227941)) (node (node (lf 17044108140563) (lf 1925232) (lf 17044108140563) (lf 17044108140563)) (lf 93696104730989123407855654) (lf 69825498701911) (lf 3318163)) (node (lf 85837127663780156267462668) (lf 140200686117023) (lf 62129454227497) (lf 92369177608216)) (node (lf 123705863905425) (lf 8560262138234951729288) (lf 8255152189) (lf 1335380))) (node (node (node (lf 110512261243017) (lf 15435874371) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 118761685827734) (lf 3178801)) (node (lf 100615582834835) (lf 35737953542185) (lf 123710025097375) (lf 3285391)) (node (lf 34636696870935) (lf 1597507) (lf 7315693645) (lf 86871887822876)) (node (lf 55528894341157) (lf 5167947789) (lf 1040481) (lf 11274715176))))) (node (node (node (node (node (lf 1204357) (lf 109962437656616) (lf 1204357) (lf 1204357)) (lf 30239724216359) (lf 14832738501) (lf 925761)) (node (node (lf 9887797121270329483268) (lf 1597552) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449468967) (lf 48934106603545) (lf 3506485)) (node (lf 100615582834823) (lf 4228358203) (lf 140202699579551) (lf 3359091)) (node (lf 86441664369572614550765582) (lf 1614019) (lf 62129856897071) (lf 100066027552796))) (node (node (node (lf 4630683653) (lf 14362001460) (lf 4630683653) (lf 4630683653)) (lf 8486285992611741450374) (lf 16040714383) (lf 3547567)) (node (node (lf 7674638256168252850312) (lf 876628) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446953) (lf 15101272217) (lf 3293511)) (node (lf 84628054252196339615170568) (lf 4094074909) (lf 13134568226422340206660) (lf 3383707)) (node (lf 53328528793625) (lf 47833655336967) (lf 974947) (lf 92369580261406))) (node (node (node (lf 13355786375) (lf 126456051843126) (lf 13355786375) (lf 13355786375)) (lf 128104984289417) (lf 5704933395) (lf 3293467)) (node (node (lf 46731190542357) (lf 139653010145376) (lf 46731190542357) (lf 46731190542357)) (lf 33538930286629) (lf 53332555767837) (lf 3490133)) (node (lf 120407194837147) (lf 69823216672799) (lf 130857454854310) (lf 9664364560)) (node (lf 106113677910169) (lf 99135754527527676485877828) (lf 1908953) (lf 11275624488))) (node (node (node (lf 40134926016521) (lf 139650862661696) (lf 40134926016521) (lf 40134926016521)) (lf 1053944579064430754) (lf 103367511432038939215151126) (lf 3408169)) (node (lf 47830836387863) (lf 105015642742935) (lf 69825364418639) (lf 3424613)) (node (lf 121506572181645) (lf 9371806279240076607646) (lf 128108608430249) (lf 13087473688)) (node (lf 319523) (lf 1794253) (lf 1711434935858593852) (lf 819235)))) (node (node (node (node (lf 1335431) (lf 11275108392) (lf 1335431) (lf 1335431)) (lf 56627600613383) (lf 6376005711) (lf 3187075)) (node (node (lf 918828892453707908) (lf 117661166649416) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 53332287332425) (lf 3424567)) (node (lf 118208171532423) (lf 12819341499) (lf 106389051217826615441096736) (lf 3506547)) (node (lf 122608365592731) (lf 46734143692805) (lf 110621361578709332567638062) (lf 109961632350236))) (node (node (node (lf 10000343173) (lf 876596) (lf 10000343173) (lf 10000343173)) (lf 31338833174537) (lf 62128917192777) (lf 3244301)) (node (node (lf 5570224147) (lf 123159664394326) (lf 5570224147) (lf 5570224147)) (lf 106114751783057) (lf 6376104027) (lf 3457353)) (node (lf 720660063086346376) (lf 103916332482716) (lf 13134568226422339960868) (lf 83572547584016)) (node (lf 18143888220177) (lf 118211393167559) (lf 1007699) (lf 10603749406))) (node (node (node (lf 13355901063) (lf 139650191573046) (lf 13355901063) (lf 13355901063)) (lf 1044931881915957384) (lf 51133264076869) (lf 3522845)) (node (node (lf 29139004465157) (lf 917604) (lf 29139004465157) (lf 29139004465157)) (lf 11363446580124630417428) (lf 6241820701) (lf 3424599)) (node (lf 837756402579759250) (lf 106115691405471) (lf 62129454243941) (lf 15771762704)) (node (lf 123708011454623) (lf 99135754527527676485877768) (lf 1007675) (lf 12215148598))) (node (node (node (lf 92919001325703) (lf 1597524) (lf 92919001325703) (lf 92919001325703)) (lf 4094009381) (lf 122610110881991) (lf 3162411)) (node (lf 30238650327059) (lf 12282282134) (lf 123710025195735) (lf 3359079)) (node (lf 8117414157133615939732) (lf 106115691323553) (lf 909419) (lf 123155503644696)) (node (lf 1368227) (lf 1925327) (lf 115457101795695841518534718) (lf 1925155)))) (node (node (node (node (lf 873787397950718084) (lf 11275206696) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811084653856798556166) (lf 7449862223) (lf 3260675)) (node (node (lf 43432789811215) (lf 13422649416) (lf 43432789811215) (lf 43432789811215)) (lf 16040452263) (lf 123709622509769) (lf 3277119)) (node (lf 7896026205551422750854) (lf 1548349) (lf 1013431976714764448) (lf 3187075)) (node (lf 8191210140627843104910) (lf 97926090784102505085681668) (lf 1076488969238724782) (lf 10469802012))) (node (node (node (lf 13221666949) (lf 105565330604086) (lf 13221666949) (lf 13221666949)) (lf 89462576903014139050622984) (lf 123709085573321) (lf 3375385)) (node (node (lf 10403111059) (lf 15772336214) (lf 10403111059) (lf 10403111059)) (lf 864788446912544936) (lf 104576584825608357357961242) (lf 3195211)) (node (lf 972865490711117960) (lf 35738356211759) (lf 108203214782563847118798886) (lf 10939924496)) (node (lf 53330676293661) (lf 127008023109831) (lf 679987) (lf 117658348077086))) (node (node (node (lf 22541666164743) (lf 12885590080) (lf 22541666164743) (lf 22541666164743)) (lf 1433773) (lf 12544182333624451366932) (lf 3490079)) (node (node (lf 86321931657349) (lf 15435956326) (lf 86321931657349) (lf 86321931657349)) (lf 31339772698647) (lf 1826911) (lf 3391835)) (node (lf 1286173) (lf 140200686117047) (lf 62129454243881) (lf 86871619387416)) (node (lf 123705863938193) (lf 128106595147913) (lf 1007677) (lf 13422362659))) (node (node (node (lf 110511187370117) (lf 15033983072) (lf 110511187370117) (lf 110511187370117)) (lf 12685025453) (lf 122060287959238) (lf 3309867)) (node (lf 47832447049751) (lf 35737953558569) (lf 140202833862871) (lf 3506535)) (node (lf 18144022454295) (lf 869299194305052832) (lf 7584194661) (lf 15771828248)) (node (lf 29139809902597) (lf 1679437) (lf 17114579134) (lf 1335408)))) (node (node (node (node (lf 2483101701) (lf 548916) (lf 2483101701) (lf 2483101701)) (lf 127005875314855) (lf 14966972615) (lf 3350935)) (node (node (lf 26939175837705) (lf 14362001492) (lf 26939175837705) (lf 26939175837705)) (lf 1450033) (lf 119311441666201) (lf 3178821)) (node (lf 31337759285257) (lf 4362575925) (lf 6913040483) (lf 3441021)) (node (lf 18144022470673) (lf 1630279) (lf 7584194609) (lf 10469900316))) (node (node (node (lf 4764917767) (lf 12214501430) (lf 4764917767) (lf 4764917767)) (lf 89464347826477860678582280) (lf 123709085524113) (lf 3490073)) (node (node (lf 29139004465171) (lf 126458870415456) (lf 29139004465171) (lf 29139004465171)) (lf 3557187603) (lf 122060556427418) (lf 3375445)) (node (lf 50029859676187) (lf 34638576148511) (lf 131407277777063) (lf 105562780467216)) (node (lf 88521357631641) (lf 8486466157489704943750) (lf 8523800631) (lf 15771877406))) (node (node (node (lf 22541666164741) (lf 126456722931776) (lf 22541666164741) (lf 22541666164741)) (lf 1532079) (lf 65427317907527) (lf 3211559)) (node (node (lf 30238247673875) (lf 17046683755) (lf 30238247673875) (lf 30238247673875)) (lf 93696104730989123407855638) (lf 53332690001951) (lf 3408225)) (node (lf 85837127663781805736230924) (lf 140200551866551) (lf 57731139051561) (lf 10200973336)) (node (lf 123708011454617) (lf 8560262142083443769480) (lf 893021) (lf 14362001443))) (node (node (node (lf 7379454313395251101828) (lf 15436636262) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228259887) (lf 122060220711062) (lf 3375413)) (node (lf 118207768879251) (lf 35737953542169) (lf 140202833862815) (lf 3408241)) (node (lf 52228882915351) (lf 565315) (lf 7315693613) (lf 10469269532)) (node (lf 55528894275589) (lf 7315496973) (lf 1040449) (lf 100066832859176))))) (node (node (node (node (node (lf 1335429) (lf 11274977320) (lf 1335429) (lf 1335429)) (lf 56628003282983) (lf 14832738445) (lf 794689)) (node (node (lf 112710479126669) (lf 17046683715) (lf 112710479126669) (lf 112710479126669)) (lf 4228243471) (lf 53332287348809) (lf 3522869)) (node (lf 118207768879239) (lf 4094124083) (lf 8265145767599913156766) (lf 3391859)) (node (lf 88521357615255) (lf 1630403) (lf 69826438291535) (lf 105563585773596))) (node (node (node (lf 4630814725) (lf 15033172020) (lf 4630814725) (lf 4630814725)) (lf 8486322024707295297670) (lf 1712209) (lf 3383707)) (node (node (lf 7674638256168252833928) (lf 1925204) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695639569) (lf 14564270233) (lf 3342663)) (node (lf 84628054252200188107210760) (lf 4094009373) (lf 13134568226422340206628) (lf 3441023)) (node (lf 35736342749201) (lf 56630687948871) (lf 974931) (lf 10603626526))) (node (node (node (lf 10134610055) (lf 12214689846) (lf 10134610055) (lf 10134610055)) (lf 792726454291169416) (lf 6107619411) (lf 3391773)) (node (node (lf 29138736029701) (lf 15435874404) (lf 29138736029701) (lf 29138736029701)) (lf 31339638464533) (lf 6510321741) (lf 3539285)) (node (lf 120407060603027) (lf 69823216607263) (lf 127558852591782) (lf 117657408552976)) (node (lf 123705863954585) (lf 99135164195684672269221896) (lf 1900760) (lf 426019))) (node (node (node (lf 40134926082057) (lf 13422362691) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 103367511405016791359471638) (lf 3457321)) (node (lf 30238247673863) (lf 104465886920854) (lf 52232641437727) (lf 3457381)) (node (lf 121508719730837) (lf 1581121) (lf 15638012073) (lf 109961363914776)) (node (lf 417827) (lf 1925325) (lf 2089087) (lf 1335396)))) (node (node (node (node (lf 1597575) (lf 126455112319016) (lf 1597575) (lf 1597575)) (lf 56628540203047) (lf 7449747535) (lf 3195139)) (node (node (lf 1171471) (lf 123158724870216) (lf 1171471) (lf 1171471)) (lf 12819243183) (lf 53332287332377) (lf 3473719)) (node (lf 118209782210711) (lf 12685107355) (lf 123710025212065) (lf 3539315)) (node (lf 7010483411371519295630) (lf 55530236715013) (lf 140203773452495) (lf 10469670940))) (node (node (node (lf 11074084997) (lf 1925172) (lf 11074084997) (lf 11074084997)) (lf 57727112241161) (lf 53331750363153) (lf 3358995)) (node (node (lf 82814444134824463330082835) (lf 14362116182) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751766697) (lf 6376087635) (lf 3490121)) (node (lf 972865490711134356) (lf 1564735) (lf 1892455) (lf 85771570872336)) (node (lf 35736342732825) (lf 127008023060679) (lf 1007667) (lf 13087522846))) (node (node (node (lf 13356032135) (lf 12885450816) (lf 13356032135) (lf 13356032135)) (lf 1044931881915941000) (lf 48933972254741) (lf 3359007)) (node (node (lf 46732801187861) (lf 17046683748) (lf 46732801187861) (lf 46732801187861)) (lf 11363464594523139899412) (lf 123709890977949) (lf 3473751)) (node (lf 981871590655615122) (lf 140200686117051) (lf 57731273498697) (lf 9664593936)) (node (lf 106113677893785) (lf 99135754527527676485861384) (lf 8255135803) (lf 12885426211))) (node (node (node (lf 110511187370119) (lf 14362001475) (lf 110511187370119) (lf 110511187370119)) (lf 7315365933) (lf 122610110881943) (lf 3195179)) (node (lf 47830836371475) (lf 35737953558581) (lf 140202833862875) (lf 3408231)) (node (lf 8117414157133615939724) (lf 869299194305052832) (lf 876643) (lf 10201366552)) (node (lf 1351717) (lf 1794243) (lf 140203773386943) (lf 1335403)))) (node (node (node (node (lf 1089541) (lf 139649252048936) (lf 1089541) (lf 1089541)) (lf 88859811120685952352403462) (lf 14027448519) (lf 3293443)) (node (node (lf 927837190414786694) (lf 15772221512) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 15101272279) (lf 3408193)) (node (lf 1253401) (lf 4094124085) (lf 1013431976714698912) (lf 3219847)) (node (lf 8191210140627843072142) (lf 97926681079912863791333380) (lf 1144045712696787118) (lf 126454307012636))) (node (node (node (lf 2617319431) (lf 12214362166) (lf 2617319431) (lf 2617319431)) (lf 89464347826477860678582308) (lf 123709085573265) (lf 3408153)) (node (node (lf 1220629) (lf 14362214486) (lf 1220629) (lf 1220629)) (lf 797232803100295312) (lf 14967087323) (lf 3244363)) (node (lf 1269787) (lf 35738356211743) (lf 108203214755541699262988326) (lf 92368640737296)) (node (lf 35736342700049) (lf 127008023044231) (lf 13651140118577370775602) (lf 123155906297886))) (node (node (node (lf 40133852209159) (lf 117660629778496) (lf 40133852209159) (lf 40133852209159)) (lf 1532077) (lf 12544200348022960848916) (lf 3522847)) (node (node (lf 85771907383428) (lf 139653412798566) (lf 85771907383428) (lf 85771907383428)) (lf 34638307581975) (lf 53332690034775) (lf 3440987)) (node (lf 51129237069845) (lf 106115691307167) (lf 57731273269289) (lf 10200834072)) (node (lf 123708011454621) (lf 128107132035209) (lf 8255283293) (lf 13423108168))) (node (node (node (lf 92919001391241) (lf 819267) (lf 92919001391241) (lf 92919001391241)) (lf 11879686285) (lf 999917878962077846) (lf 3408175)) (node (lf 47832446984199) (lf 35737953558553) (lf 123710025162911) (lf 3539303)) (node (lf 34636831121435) (lf 106115624206496) (lf 62129722662989) (lf 10201464856)) (node (lf 55528894308389) (lf 6241755205) (lf 140203706269886) (lf 17046683683)))) (node (node (node (node (lf 4630585349) (lf 1597492) (lf 4630585349) (lf 4630585349)) (lf 127004935774343) (lf 16040714439) (lf 3391749)) (node (node (lf 97316511015049) (lf 15033172052) (lf 97316511015049) (lf 97316511015049)) (lf 62125695688745) (lf 14564384921) (lf 3227973)) (node (lf 84626873552489231146975240) (lf 4362575901) (lf 59930162520101) (lf 3473789)) (node (lf 35736342749213) (lf 47834058006599) (lf 7583965233) (lf 139648446742556))) (node (node (node (lf 4765048839) (lf 117659958689846) (lf 4765048839) (lf 4765048839)) (lf 89464347826477860678565896) (lf 941365585509941392) (lf 3522841)) (node (node (lf 46732801122323) (lf 15033262176) (lf 46732801122323) (lf 46732801122323)) (lf 3959873587) (lf 1810525) (lf 3391829)) (node (lf 10404369013426501156891) (lf 69823216705591) (lf 128108608413863) (lf 9664225296)) (node (lf 88521357631633) (lf 1646665) (lf 7986798679) (lf 10604118046))) (node (node (node (lf 40133852209157) (lf 12885778496) (lf 40133852209157) (lf 40133852209157)) (lf 1925295) (lf 52232641372183) (lf 3227943)) (node (node (lf 47830433718291) (lf 17047576702) (lf 47830433718291) (lf 47830433718291)) (lf 93696104703966975552176150) (lf 69825498701855) (lf 3514795)) (node (lf 88521223397525) (lf 140200551833775) (lf 62129453998121) (lf 100065759117336)) (node (lf 123708011454609) (lf 12175328519692063703106) (lf 892989) (lf 14362632278))) (node (node (node (lf 15944059559941) (lf 1925187) (lf 15944059559941) (lf 15944059559941)) (lf 7449485359) (lf 1777753) (lf 3391797)) (node (lf 87421443301511) (lf 31339638497305) (lf 140202699612375) (lf 3457393)) (node (lf 52231030431771) (lf 581699) (lf 1957999) (lf 10940022812)) (node (lf 88255274378863047984037892) (lf 14027432133) (lf 8523751521) (lf 105564391079976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238e1d1848708c1 0x23961d384d908c1 0x239e03580710029 0x992474c44108c9) (w 0x52475c34f06b2 0x1b8a476c06f00ea 0x169c23148ef8e36 0x189c364846388d2)) (q (w 0x137424481270c6a 0x1374244846288d3 0xae406582ca91e3 0x23d6280847491e7) (w 0x1aa447bc7250d91 0x23ee392868891f3 0x48c16e88fd8c6a 0x240606588ff8572))) (q (q (w 0x240e07584850245 0x5ac0b8830f02a5 0x241e47b8634920b 0x16d4232490988ca) (w 0x13bc1f9490b8b52 0xae416e490d89f2 0x120c229490f81ea 0x3fc00a49118882)) (q (w 0x3d4233491381f2 0x245622085c30906 0x245e0d780c5023d 0xc6c48cc0c30595) (w 0x23c248dc5b505fa 0x71c09948f181ca 0xd341ab8264923b 0x247e0e28132869b)))) (q (q (q (w 0x223a490c51d0a65 0x1db2491c4a7094a 0x249649187670942 0x1af2323c71b0c8d) (w 0x1eda493c6c90e4a 0x4cc494c1dd038a 0x24b61ad818e9257 0x16da497c92708a9)) (q (w 0x1a02498c6270e0a 0x24ac42c46818e26 0x7740e387aa9257 0x17d2495c1331256) (w 0x24d6282893386b6 0x1bcc49bc7010d9d 0x24ee47d867c9273 0x20ec49ec5670b8d))) (q (q (w 0x25062d88528927f 0x1afa4a1c36105d5 0x189c33e49458e36 0x252610e8546928f) (w 0xc2e259830b0281 0x12ce43289431069 0x252e310867f0599 0x1b024a6c3af08f5)) (q (w 0x13dc23c494f8e26 0x24b60e2892c92a3 0xb420c7c1bd031d 0x1a661b486990d02) (w 0x22aa4a9c2af04c9 0x25563ed88a711d6 0xa0e143828305b5 0x192a143c68905b5))))) (q (q (q (q (w 0x1b6c35c464b8c46 0x255e12983df0cea 0xdda4acc5af059d 0x65a4adc1c506b6) (w 0x16cc294495d86b6 0xf6c1ff83dc92bf 0xffe38d867e87bb 0x258636286df0d09)) (q (w 0x259622a8963859a 0x259e37387010d85 0xb9a4b4c52908aa 0xd74132496b8432) (w 0xb3c2da845686bb 0x25be36f86c492db 0x25c641381dd1035 0x25ce44f81dd10a9))) (q (q (w 0x25d60e881cf10b1 0x25de0e881bd0f6d 0x25e60f581ed0495 0x1b844bdc7250dd9) (w 0x25fe2da845492fb 0x186433ac67504a5 0x2606268890c8c33 0x260e0e384fd0a31)) (q (w 0x17c42fa82990b29 0x261621a8439121a 0x25720a3c1470979 0x524aec1cd09fa) (w 0x3f43d7c7a30f5e 0x1ed24c3c103020e 0x261c3ef88711226 0x261e264815c9227)))) (q (q (q (w 0x26260f682ed0f99 0x262e08280fb0029 0x1c724c6c889109a 0x1c4c38e498f8d02) (w 0x264e30388569323 0x171a4cac0790265 0x524cbc47f0a7e 0x171a4ccc0d501a6)) (q (w 0x1c6c332499b88fe 0xb2411b899d8cfe 0x267e0fb82a50ab6 0x23b44d0c0d50269) (w 0x23b24d1c0fb1316 0x268c099812f01a6 0x11ac31286d29347 0x16d416549a58d26))) (q (q (w 0x26a638986cc934f 0x1cb2346c7130d19 0x1c4430849ab80ca 0x26be0008671135b) (w 0xf7c00089ad0d6d 0x26c615c82c8935b 0x11824d9c7110d6d 0x26de2dd89b589b6)) (q (w 0x26e635f871b0d55 0xbbc4ddc2b905b5 0x26fe0fb8528937b 0x1aca30dc61d0c35) (w 0x18761ef862b0e2a 0x1144359c5b10a49 0x188631086bf0dc6 0x1a444e0c6df0da1)))))) (q (q (q (q (q (w 0x27160fb82369387 0x33c22949c78ab6 0x157429449c9898a 0x180c3bb49cb83ee) (w 0x273e3018830939b 0x214a4e8c46d0b8d 0x20d24e9c85b0716 0x14fc4e849d58c0e)) (q (w 0x215c1ad87b493a3 0xb642e1831d01c6 0xbcc15c82db11e6 0x1af43138689065e) (w 0x188e36286230d0a 0x23c43d4835b13a9 0x189c3648623107e 0xf4c12746238d7a))) (q (q (w 0x215c47582af0b8e 0x23cc166831d03de 0xb6c34486270cfa 0x110445a883f05e6) (w 0x188c22985a70b6a 0x130c1ce83870772 0x2744065832f083a 0x7b41498223139e)) (q (w 0x265c29f804f0406 0x188e2e18460849f 0x23c642185751095 0x17ca311c4410c45) (w 0x17c44e68541049e 0x1104229424f8a82 0x27463038862932f 0x17cc1aa89d58c06)))) (q (q (q (w 0x17c2127c541049e 0x118a236c5c708da 0x170c48749d79386 0x22a24ecc2f3121f) (w 0x93e12789db8c06 0x118c4e1c9c305bd 0x11a24eec0eb0572 0x1b7c357446981ca)) (q (w 0xf344efc6690d5f 0x189431f49e1847a 0xddc195834c8c7f 0x11424f1c1c106f2) (w 0x3143c149e58716 0x253e4a7871c93cf 0x184e30986110001 0x2382143c627050d))) (q (q (w 0x27ae2fd89e98c06 0x233a4f6c1f7119d 0xb324f7c89b0716 0x26e41e349ed93da) (w 0x93c4f443c788b2 0x27a60fb88ae849f 0x16ec22989271369 0x17ec12749b58882)) (q (w 0x27c62ae83ca849f 0x27ce44885751131 0x27c24fac061024d 0xe2c41449f180ce) (w 0xe2c41d49f79042 0x189433549f99086 0x1a4e31286928cd7 0x27ee44c89cb1029))))) (q (q (q (q (w 0x32c17982b90599 0x1896312868693fb 0x22424ffc2b3014d 0x94a500c393071a) (w 0x10b41e249af935e 0x19c633882529407 0x2332502c5b305b5 0x1adc1ef4a078aba)) (q (w 0x282e38086fe9413 0x28361c585590789 0x19fe33f871b0c6d 0x1992507c8ef0d55) (w 0xbdc40c4a1191de 0xbcc40d4a1385fa 0xb32509ca13106a 0xd144804a158196))) (q (q (w 0x1ab250bc5bd01c6 0x286e31d8a198e02 0x11524f3c0cb13cd 0x18c39b4a1d9372) (w 0x251431b4a1f80ce 0x183430580009443 0x183647b867c8c17 0x18ec333c7010ccd)) (q (w 0x289648384669447 0x11042e180eb1206 0x28a64e18466944f 0x28ae2e180eb0572) (w 0x2852516c3550be5 0x28840914a2f8c4a 0x28842294a3188a6 0x78c0f38a149467)))) (q (q (q (w 0x28d61798832942b 0x11a251bc2ff1065 0x1c4c31c4469834a 0xb842d482d88c73) (w 0xb8607287a885b3 0xb7a51cc67f0599 0x170c4ee4a3b8572 0x7dc2ae823a93bb)) (q (w 0x189c34482de947b 0x28fe50d81268c4f 0x28f2520c0e50f61 0x277e03389f113be) (w 0x290e40482fb10ad 0x291642a82fb100d 0x291e36f86e90a59 0x1a24524c7250cc5))) (q (q (w 0x28a62e18a288d13 0xf32525c49f0b8d 0x129c4d14a4d80a2 0x294635483c4949f) (w 0x27aa529c1011285 0x129c1dc841d0be2 0x13c1c385c7093e 0x93e12785410a7e)) (q (w 0x231452ac4a50b8d 0x17c420e83b894af 0xe1c2e3846d094e 0x28aa52cc04f14ae) (w 0x12144124a2b8882 0xb2a52dc75d1046 0x12444474a5d9276 0x13d42f84a5f913e))))))) (q (q (q (q (q (q (w 0x1a6415288c294c3 0xbfc0fb831d0346 0xd8440588590f6e 0x298e197821d06aa) (w 0x298c42082f313b9 0x209c44f88bb0196 0xefc2508925115a 0x17c426a841d0772)) (q (w 0x171c236847f0be6 0x13c1c3839d0406 0x11b612785410a7e 0x22aa4eec4a10b8d) (w 0x11fc24b88b91456 0x2134419839d0b8e 0x11b41018779118a 0x14fc2a0824f14b2))) (q (q (w 0x11b43bc884d146a 0x14fc2a0824f14b2 0x226c1c589de9457 0x11fc25088cf1156) (w 0x205c4198a370b8e 0x1de44628a2b043a 0xe741018a5908da 0x11b612785410a7e)) (q (w 0x1b822a0c66b046d 0x40417549df8e4a 0xb342d985269457 0x1c4c34386e5146b) (w 0x1a1e391871d0d36 0x8f2513c485144d 0x206251bc55f00ce 0x20c252cc2f905fe)))) (q (q (q (w 0x29964198a638bf2 0x11d44124a6786aa 0x29ae114856894d3 0x29b629985ab0bd9) (w 0x29be23385b10a65 0x314538c4cd1221 0xde415888ea94e7 0x13342294a7586e6)) (q (w 0x4ec09e895694ef 0x29ee510812094f3 0x29f61bb827506e5 0xdcc1488275056d) (w 0x1aac1e74a7f86ee 0x26e64dc83ce9503 0x66c0628a7b08a9 0x26464c886e494f7))) (q (q (w 0xcb2541c4f308e9 0x2992542c37703ae 0x13b423a4a8789ea 0x2a2e085847a9513) (w 0x2a361aa84f50be9 0x2a3e474892708a5 0x2a4603380610e85 0x133439286bd08a5)) (q (w 0x110447489e70d92 0x116c08b882314b6 0x13a41958a938f06 0x20cc13280e50b76) (w 0xd4c1aa834b0f4e 0xcac1324a95905e 0x17d44194a978652 0x20c254cc4d509d2))))) (q (q (q (q (w 0x168c38e85e50aea 0x2a643608a930e26 0x11044f384cd08a6 0x45c414882314b6) (w 0x2a5c3c1831508b6 0x168e06c81ed105e 0x186254cc4fd0be9 0xf7c04786b90516)) (q (w 0x17ac2bd857d032a 0x135427084e50bd2 0x19dc38e8a930bca 0x1afc360871b0e26) (w 0x11044f384cd08a6 0x45c414882314b6 0x20b440e87c708b6 0x20cc2e485bb0f06))) (q (q (w 0x994181830f1532 0x1e9c0e6837704ea 0x80c17580d90b46 0x20bc54b8a95062a) (w 0x2a12047c2ff03da 0x95412e828d0526 0x133c0a9408f811e 0xde413b816902e2)) (q (w 0x28cc090416983ae 0x133422089e7032b 0x394030882314b6 0x77c3c187a70e72) (w 0xdcc0cc81d7039a 0xbfc08b808f14ce 0x274c22a408f88b6 0x39425987aa8607)))) (q (q (q (w 0x75c1bc44b381b2 0x1396546882489c3 0xd54272808f05d1 0x23e17f8a591066) (w 0x1396356893708cd 0x13e026804f05d9 0xf2a2d1c4d30a21 0x16244ab45eb941e)) (q (w 0x298c04745878b0e 0x13941e5408f85fe 0x186624b85c689cb 0x139233bc8f90795) (w 0x13961df844113a6 0x23e17f808f1035 0x206a356c2930449 0x14d235cc83505e2))) (q (q (w 0x10c09949378406 0x2966084847a9467 0xbb4175804f0d59 0x35a356c10908f6) (w 0x10c099813103a2 0xa4c112800b0006 0x119a549c2ed05d6 0xe8c2418911124e)) (q (w 0x179254ac4410b7e 0x1c74341895992b2 0x1b9c54dc7130e02 0x218c2ba85270dca) (w 0x152c0678325099a 0x120c2724a9d8a3a 0x4d442980510746 0x1e1c0e88999149e)))))) (q (q (q (q (q (w 0x2a4c06c8105153a 0x20d435688570b7e 0x215440d82f103ee 0x1f44428822910b6) (w 0x23c3b084a510ba 0x16d423544e58a96 0x2a7634786cf05c6 0x295254fc5af05c5)) (q (w 0x1396047876109ca 0x1bbc1e5822d0a6d 0x272c371871b0d56 0x1dbc3ae851d0716) (w 0x1da42ab83a30b7e 0x129424b89250ed6 0x8b628585c708fe 0xd54550c5f90ef1))) (q (q (w 0x28b2551c20305d2 0x17e429a87790afe 0x1b8c38d86ef1546 0x16fc3bb85750a4e) (w 0x1dbc0fb851d0a96 0x2a8e3ae82f10ebe 0x33c19284cd12d9 0xde41a88a9692db)) (q (w 0x17e43bb4aa586ee 0x2a34554c779154f 0xbc43af8aa30ed6 0x12d2546c22d0eba) (w 0x253c2f244b5827a 0x15ec555c4571547 0x26442934aad8722 0x2abe2be81f30bca)))) (q (q (q (w 0x149c1c881f312ad 0x2ac636086e508ae 0x1bca559c9670a49 0x133454a4ab58e02) (w 0x2ae627b8518956f 0x2622557c327155d 0x2aee35689898212 0x2af627684cf0a29)) (q (w 0xb3a524ca490dd9 0xaf405e846b0c1a 0xaec2c34abf8892 0x12d453685b70af6) (w 0x1c9c37a870d0bca 0x1c4c36f87190dae 0x1b2436686d10e4a 0x17242df851d08d6))) (q (q (w 0x251c38246d189d2 0x415e85b7059e 0xf7c35b87110c22 0x10d421c83f30956) (w 0xe741d383a907b2 0x17241338aad0da2 0xd2c1a888e104ca 0x22143fa832f06aa)) (q (w 0x147444187f311b2 0x133419284410b7e 0xa341124611819e 0xd4308837705d2) (w 0x1efc4768017026a 0x3ec4c581050f3a 0x268c45b80d90202 0x7dc42586ad1526))))) (q (q (q (q (w 0x20c4466856905e2 0x236c45487f5110a 0x12940ee854b0452 0xa3408282248c23) (w 0x1ab617482eb03da 0xc1ec84730779 0x35c1f083e30732 0x12dc058816709a6)) (q (w 0x146428d8133026a 0x26821ccc43d00f2 0xbc441946b780ea 0xbc441446d1909a) (w 0x17e436846d79086 0xadc14885f30deb 0xdcc13a86ad0732 0x12940ee822906ee))) (q (q (w 0xafc25a8ab08e0b 0xb8c232844f0b5e 0x1a4436a86cd0a4a 0x1b7c38d87130dc2) (w 0x195432886530e4a 0x160c53c81830c9e 0x1104105851d0b0a 0x24c53c444f81ea)) (q (w 0x6140c183a7096b 0x1c4c3808653153a 0x113c29a86f10de6 0x134407a8783033a) (w 0x243425f882507ea 0x146c39c84d509ea 0x261413382b10a32 0x207441687a711d6)))) (q (q (q (w 0x1f2440f882f0f8e 0x1474197820b05e2 0x33c4ac464f86b6 0x1c743418785064a) (w 0x12fc389870109a2 0x146c37286e7121a 0x7dc4c285270a32 0x1b5640c88391092)) (q (w 0x1b4436a85c10c9d 0x1b5c28e85750bf2 0x13340678a9a8c9f 0x1e7c37286e7064a) (w 0x1fe40fb8a4f0a4e 0x15d42fc88331112 0x17e446746e58a3a 0x26ba393c6e50e3b))) (q (q (w 0x4ec09c80910126 0x2460ce8183030a 0x77432783550e4d 0x233a327c705094a) (w 0x1792372c6d10dca 0x1c0438c868f153e 0x14d437686f30e4a 0x14740ce844f01ea)) (q (w 0x113e2e0820b0aea 0xfd4227835b0f4d 0x13d448684bf104a 0x146428d878309aa) (w 0x23ac4c28a9704ce 0x1f1c40e882d0e72 0xbc43e4881f105e 0x1b5c28e85750daa)))))))) (q (q (q (q (q (q (q (w 0x17e4372835506b2 0x193c1bc83150732 0x1c1419784a503ba 0x20f41aa88aa889f) (w 0x113c41182f10bf2 0x2a3430885690e0a 0x23c114822d0a96 0x17e446b422d89ca)) (q (w 0xbc44228355089f 0x1142327c8d51056 0x1b9647486d5924e 0xbc442246ed899a) (w 0x193c1bb86ad1056 0x8b43b881dd0452 0x1522116c08f09ca 0xf24101857f073a))) (q (q (w 0x19421882390b42 0x14644c0851a89cb 0x1bce2bf85f08c9f 0x109c21d85a1121a) (w 0x1cec2fc86d10c9e 0x1a0c4b6878509ca 0x199435586fd0d86 0x1b8c373871b0e02)) (q (w 0x21244fc88f10a5a 0x20f4425883b1072 0x193e36b82f103ee 0x170c1e788f908c9) (w 0x1e9c220848301ea 0x135427a84fd104a 0x100439c851500ca 0x1b0c22847058876)))) (q (q (q (w 0x209438084410906 0x14ec2d084750dfe 0x14542f884bf0afe 0x12fc36a46ff8a96) (w 0x3d42e1851b08ca 0x1c143d384410906 0x13d448684fd104a 0x207c2a586ff09aa)) (q (w 0x1b5640c86f5105e 0x120c07a85c30dc9 0x13d43d388250882 0x12fc2fc86d11306) (w 0x109c28c851b09aa 0x20844fb85750daa 0x193c41188311032 0x15842a581dd0dae))) (q (q (w 0xba2327c4a50b8e 0x14f61aa85f30a7a 0x244236ac5f91065 0x2dc26687010d86) (w 0x14b409a879f0dce 0xe2c2ba88e7152e 0x222446f88b903ee 0x1e72372c5f9119e)) (q (w 0x110424185bb0dda 0x22dc4708a970716 0x1b9637288db119a 0x2264376c5f91135) (w 0x22aa372c6e50deb 0x1c1645486ff8bf2 0x17e43df46e58dca 0x22da476c4e90e4f))))) (q (q (q (q (w 0x23b647688f98bf2 0x15d4486ca470d89 0x22e448881f70716 0x2384455889b119e) (w 0x12fc09a80b711da 0x135428c85150142 0x42415b8a650dca 0x7b411080d901f6)) (q (w 0x28ac17482eb04ea 0x774114837706e6 0x193c29e85610a96 0x2a92372c4a50b8e) (w 0x1d443cf88ed8562 0x1b0c34184e512da 0x1c0433286ab0dfa 0x14b437186e70e36))) (q (q (w 0x7dc1c5857504ca 0x226c46787f911be 0x9924a3c8e11156 0x17e446d48ed91da) (w 0x1b0c341896c92b3 0x26164b084569303 0x27ec2d985b1059e 0x33c4c087010dce)) (q (w 0xe2c2fc879d099a 0xbb24d1c22903ee 0x42429fc47b0a7e 0x28ae2fc88cc93f7) (w 0x268e3ce83251345 0x23b64ac85f911da 0x23b4523c5f91131 0x17e445448ed9456)))) (q (q (q (w 0x1fd2476c8ed149f 0x3641764a6d8bf2 0xb403e4a8d8406 0x4cc09782ed0086) (w 0x17e44d188989537 0x165c2a449a3949e 0x2a7644083e9070e 0x2a7e1328a9702d1)) (q (w 0x2a7a4d1c9a31455 0x2a744ac89a31332 0x2a6c07d810505ca 0x8a44a38a6d11da) (w 0xd441a5835303ba 0x1b9429e85610a96 0x299425285c70c9e 0x12942e3864f0a7a))) (q (q (w 0x4bc07d88e68c9f 0x1cf405b81d1026a 0x260427284550f0e 0x199435586fd0d86) (w 0x1b8c373871b0e02 0x15d429684410906 0x206c0fb838b10ae 0x216c42989fb10aa)) (q (w 0x12942e3854b0ac2 0x8b432787d110a2 0x239e38086e68dcb 0xb409748ed9302) (w 0x1b94431402d8266 0x193c35c822d0c9e 0xa341bb464f845a 0xde4158834c8d73)))))) (q (q (q (q (q (w 0xc4413246e586e6 0x1d7c29e8aa8928f 0x251a4d1c75d05e2 0x5b41588373051e) (w 0x12fc05b81d7154a 0x114422a87530e5a 0x1bf4361898109ca 0x1c6c38086650d56)) (q (w 0x15d429686e30dce 0x15740fb87750eb2 0xe742a3416d8716 0x1dda272c203051f) (w 0x24943b5844102da 0x268c2e3847f092e 0x1d7c285876f0ed2 0xb3a0b6c75d05e2))) (q (q (w 0x272c36f85b30d0a 0x1c0422886e70d8a 0xe2c4c084cd019e 0x88417446c583ee) (w 0x2a9454b836b0dc7 0x1104362875303ae 0x11fc24b89250ed6 0x268c3b787690b8e)) (q (w 0x1d7c3ba87590a16 0x5b418a875d05e2 0x23c116864f0ec2 0x8b61a5826482db) (w 0xba20a1c1430625 0xe8c44c431386aa 0x277c36446fd916e 0xe2c2338529128f)))) (q (q (q (w 0x151a4d1c51d0746 0x10c41e749df808a 0xddc14885f29537 0x186c0004a9d91d6) (w 0x5740408a788c37 0x2a52040c19d02b2 0xc9c0404a9f81ea 0x60c04a809314f2)) (q (w 0x6743248653030a 0xc9e03283ce8127 0x2ac618a832f06e5 0x1ae61a886b905d1) (w 0x2b0647082a70ea1 0x2b0e42580f50f7d 0x1924230817d02b1 0x1b0438d87130d96))) (q (q (w 0xd7c1ae417d8d7e 0x11440ab818286bb 0x1c4c35e865308aa 0x119436486cd0e4a) (w 0x55e22084830716 0x14d2324c29505d1 0x13d423c46bf8a3a 0x1400181148d83)) (q (w 0x1b3650e83ca8d93 0xa9615282a30e9d 0x14da146c28d05cd 0x28762df83a30a3a) (w 0x2b1639682a70eed 0x2b1e46a82a70e95 0x1152564c48311d1 0x1c4c3784acb8786))))) (q (q (q (q (w 0x1cb6218872c8de3 0x29da566c4d50a29 0x9741964acf819e 0xa341bb432d84aa) (w 0x1104547428d86a2 0x2b461d18460951f 0x206c569c6051061 0x2b5e153886295ab)) (q (w 0xbec3278ad98e7a 0x2b6e0ee81db15aa 0x10f442984830d89 0xc43c380a7064a) (w 0x1104038813501aa 0x2b7619286c4814f 0x266442987870906 0x4cc176804300f2))) (q (q (w 0x1cf4053898b025e 0x110414e8863054e 0x2914327885110b6 0x2b6c1148ad505f6) (w 0x299c1bb40a7894a 0xd9c327829d1317 0x18424cccadb014e 0xe645638ac10bf2)) (q (w 0xde425285c70ac2 0x18461b3864f053a 0x2a9424186c50f39 0xc5446d8899119a) (w 0x1bb2522c44106f2 0x1c72533c37706aa 0x17e43cf46c58d8a 0x2b1e2fc88de9583)))) (q (q (q (w 0x120c3628ac1154a 0x11043088a4514ce 0xde418a837706aa 0x29c1b3864f053a) (w 0x195a308c99915b6 0x184438246578d36 0x193c14e837706aa 0x29e56d80a706ce)) (q (w 0xb4c2e389fb1575 0x8a44128611894a 0x184452146c5814e 0x1b1605382290d8a) (w 0xd544ccc8f91171 0x193c308829d06ee 0x29c362836703ba 0x15841cc40a78452))) (q (q (w 0xe6625285c706f2 0x13342ba890d08a1 0xcac3c186d713ee 0x120c2fc86d111d6) (w 0x20bc22083991042 0xa741bc83770462 0x20c415387391036 0x193c28589710466)) (q (w 0x208c053881905ea 0x243629d85f08d8b 0x1b4427a89fb88ea 0x1ce41cc85690bf2) (w 0x1b144128831054e 0x25c440d829d0b8e 0x142c40c82f50c9e 0xbd605384a50452))))))) (q (q (q (q (q (q (w 0x1e12362c4bf1599 0x1c0447589810656 0x14b42fc86e70da2 0x23c441e839913f2) (w 0x212c153873b0dae 0x8cc0ee837706f2 0x20d4424829d0462 0xbd417d82f10c9e)) (q (w 0xa9c41840a7814e 0x206c04781df0e72 0x262c40c42318602 0x206c047829d05f2) (w 0x8c4053875d0602 0x11ea047c0a70eba 0x77c5624231873a 0xbfc17d876102da))) (q (q (w 0x2aa2119c0a7011e 0x8cc1bb82f586aa 0xbc43af816d053a 0x29c17f82fb0ec2) (w 0x29b43fc408f811e 0x1f443e68313014f 0x7b43e482fb05e2 0x26cc34f408f811e)) (q (w 0x17d20b6c39707be 0x15cc2c9423386b2 0xe661c383bc8603 0xeea1dec5730b29) (w 0xe1c1dc43bb870e 0xe161c2839a8773 0x89a111c1ed0445 0x7b4112422783da)))) (q (q (q (w 0xe6e2b98596844b 0x84a100c1eb0401 0x79410b421383ca 0x8560f28214842f) (w 0xeaa1cbc37d072d 0x15b42c643ab86fe 0xe561be83948b1b 0x7fa2c5c56d0b15)) (q (w 0xbcc47941ff83c6 0x16563fc898c8b27 0x238a2cbc54f1439 0x16fc472464f8b7e) (w 0x238e24089b48dcf 0x12ca472c2f3142d 0x72437244b381d6 0x23ce2658aac8dcb))) (q (q (w 0x267a480c2f31201 0x15b42c3498b85f6 0x5a612b81688b0f 0x268a4c6c2d31575) (w 0x185c000499f8b7e 0x183e30780008c2f 0xa2000c6150001 0x18bc05740298c3e)) (q (w 0x187e31880ae8c2b 0x94a057c633015d 0x19bc129462f8cda 0x94e33982528c63) (w 0xf7a145c6790515 0x1aec1ef46338d6a 0x19b638385b687bf 0x16da337c7090b6d))))) (q (q (q (q (w 0x1c342db46738e1e 0x16de38585b68cf3 0xa230ac7250c29 0x1c6c33640298e36) (w 0xa2e380828a8cdb 0x18f2337c7130cdd 0x1b7c32a463d8dbe 0x187e36f861e8cab)) (q (w 0x2ba326c69b0c99 0x1c5431740af8d36 0x183e38b860e8c5f 0x18ca318c7170c61) (w 0x1c4431446338e2e 0x196e388865a8c53 0x1a7a32fc7110cbd 0x1c44351469b8e22))) (q (q (w 0x637d80008d3f 0x1912129c6fb04a5 0x1b6c35046458db6 0x1a8e36d86a48d43) (w 0x5230bc6db0c2d 0xfa400a46a59102 0xdee1bd801487d3 0x521c3c3870029)) (q (w 0xfbc00a43e387c6 0x1ad6401801487df 0x5235dc8790029 0x21b400a46db90d2) (w 0x1bee42880148dbf 0x52380c8890029 0x21c400a4707910a 0x1c2e41c80148e13)))) (q (q (q (w 0x52386c87d0029 0x21d400a470f8eca 0x1c4e40f80148e23 0x5238ac7410029) (w 0x4c1f940158f16 0x2600483f28027 0x1a92007c00f07e5 0x1f4c1bd43f38fe2)) (q (w 0x1a963e286b486f7 0x1b6a35ac7e70d75 0x1f6c36f46bb8fae 0x1b7e3e886fa8db7) (w 0x1c1a37dc7f90e01 0x1f7c38447018fea 0x1c263e6870a8e0f 0x1c3a385c7eb0e19))) (q (q (w 0x1f8c388470d8eb2 0x1c463e487128e1f 0x52389c7350e29 0xcac0b440158efe) (w 0x1c562a7899e82d3 0x1b7a38bc1f71469 0x14b238dc10501f6 0x257c164472583ee)) (q (w 0xaec4d7473583ee 0xb2c0fa8741857a 0x23bc39a476585a2 0x23bc293473587fe) (w 0x1f4634982dc8f17 0xc94567817d1529 0x13341d18441019e 0x13bc27c800e82fb)))))) (q (q (q (q (q (w 0x9ac1fc89568fe3 0x200e29385290ad6 0x207e41083a31055 0x118c22483a50c25) (w 0xcdc41d483988ca 0x4e430a48518f62 0x16fc0be4869857a 0x12d40c2417d8906)) (q (w 0x2560c280950306 0x61615c8a5d121d 0x1a9225ac33705de 0x149a436c10501f6) (w 0x16ac438c68311ce 0x21e61ac837690eb 0xdcc15682b10459 0x1a741ca422d86f2))) (q (q (w 0x111422189ac90fb 0x221651084589103 0x131406288898252 0x25144bf82ca92bf) (w 0x8344d7497f87fe 0xab4132499f840e 0x37430942b18562 0x30606081289347)) (q (w 0x17c24d6c20b0d7d 0x8da4d9c57f09aa 0x1c0a4dac1e503c6 0x74c3c247038c7e) (w 0xb0416e4a178e76 0x28d61a982ea943b 0x1ea2521c5210cd9 0x1f02522c84d06b6)))) (q (q (q (w 0x2916522835306aa 0x6fe39e81bf0f0d 0x23d2533c20b0a6d 0x1c0c2d04aad875a) (w 0x3c00986de8e07 0x82416f4abb8012 0x14742c08532959b 0x7a429387e495ab)) (q (w 0x39c4d14adb83c6 0x2b7e03381269347 0x2b860e981c10e61 0x60a571c0e305b9) (w 0x15d42924ae58cae 0x2b9e1be838310ee 0xc141a482530d29 0xe041be845084a7))) (q (q (w 0xaa4317867a8693 0x19ee13e82da8553 0x1a562bd83910c41 0x1afa01ec03d0a6d) (w 0x2202574c27f04f6 0xd2422984590722 0x105620a853295d7 0x149201dc03b0079)) (q (w 0x10bc1e7403d8a3a 0x8e011823a95db 0x2b605d80ad08a5 0x24009800f0d69) (w 0x2bc6511823e95df 0x218455d4af38252 0x15ac2b785249577 0x2bde07182de95eb))))) (q (q (q (q (w 0x4c004800f0e0d 0x44423d4af9916a 0x110c22843b18762 0x2bf62e089ac95f7) (w 0x2bfe31d8a19079d 0x2c0629385ab0bc9 0x14da581c20b0475 0x14742a889ad0826)) (q (w 0x44a209c20b0b82 0x1bda4d6c475009a 0x23f416c46f78d26 0xa1c33148fd824e) (w 0x2c1649886bc850f 0x2c1e44385050f59 0x49a503c55f140d 0x2c2611e8a239446))) (q (q (w 0x2c2e2b985f111bd 0x1492586c1d306f1 0x3c3804b0f91de 0xf6a588c8db0026) (w 0x88a1edc3dd070a 0x88e2a38543052a 0x218a151c2a315ad 0xa641de43dd8c06)) (q (w 0x26b64d6847895af 0x2bb2589c0e30f69 0x31453b4aed80c6 0x10561d08414962b) (w 0x2c5e1c4857b0a49 0xb7258cc34910d5 0x114258dc0e3066e 0xb7a58ec6e912de)))) (q (q (q (w 0x185c4d18b1f8422 0x14ca590c6750ce2 0x1632205c40f0816 0x1704590440f8df2) (w 0x150c23685448b1b 0x107c1dd446d8bce 0x54a591c53b1643 0xf5c28d4b25816a)) (q (w 0x10d428c4b278b8e 0x205a595c4fb1653 0x13c4596c5f91266 0xe641ec84390012) (w 0x1ffc2e385611656 0x4d401a87fb05de 0x40c35287fd00ea 0x204c07c80ff0202))) (q (q (w 0x25a597c815094a 0x6460c98191052e 0x10e40098b3189e2 0xfac5984b33886a) (w 0x13ec26985129663 0x17e440a44fb8026 0x13f459bc817166b 0x2cc427d83e10322)) (q (w 0x1a9405980d31666 0x4bc099806f00f2 0x128c4098b2f005a 0x17e42f988168323) (w 0x9d440a82b70522 0x17ca27dc37306ee 0x205c27c8b2f877a 0x205427d82ad0bf2))))))))) (q (q (q (q (q (q (q (q (w 0x13ee2e3856106ee 0xadc09a81670659 0x146428a843d07ae 0x171c1bb827509f6) (w 0x17ca0b3c4a306e6 0x17e41128817052a 0x158417482eb0096 0x1ffc17787fd0b8e)) (q (w 0x1fec40a84a302ce 0xe14202851a82cf 0x181440a427587b2 0x2cc62fc881689f7) (w 0x11c04c4b3386b2 0x232023c423052e 0x9dc018840702ca 0x4cc02380a3014a))) (q (q (w 0x1e428c851b026a 0xe62023c4a3087a 0xd41ec8473083a 0x9d2046c0b10d4a) (w 0x4cc0468003009a 0x255a046c4a3026a 0x172c2e683a7041e 0x1a34337846b05c6)) (q (w 0x1e0406780931352 0x99c00983f509a2 0x17e440b88eb09f2 0x1f0c40987fb0572) (w 0xcbc3e288111002 0x12dc25f84d50a3a 0xde204cc4410b82 0x29612b830d056e)))) (q (q (q (w 0x5963e2886d1525 0x202440380f50131 0x5943fe836509ea 0x23403a806f0d4a) (w 0x1e9440a85190a36 0x171c4068561101e 0x11c05287370946 0x1fc427a8114808f)) (q (w 0x2c459883550be2 0xf5c1de81350266 0x204c02384350872 0x128c2e38561102a) (w 0x59c27d87ff1666 0x2a2a023c8150322 0x1ffa046c98d075e 0x2960ee809989f6))) (q (q (w 0x14fc4c64047808e 0x17920b3c10902cb 0x16ac16288e90d8a 0x1c84292852d0b4a) (w 0x1b0c4b788f711ce 0x110424184550d7a 0x16c455541918716 0x16b42f242578b56)) (q (w 0x239c4b7871f08ae 0x95c13ac5250dd2 0x3543c08325099a 0x64440481070d4a) (w 0x2dc05880d90ff6 0x29425281350266 0x20341c588150aea 0x115a13bc047100a))))) (q (q (q (q (w 0x16b4374829792de 0xc3612b85e50a4a 0x295213bc277100d 0x9de13b83658a96) (w 0xf5e23a8b230be1 0xeea211c57b0bc9 0x40c4a846c5808a 0x1c421f471f8932)) (q (w 0x100420b80fd0d4a 0x11d428c8479009a 0x277a436c4990a2a 0x23bc29649df8086) (w 0xf3c0c886ab058e 0x1cdc3d2843101ea 0x204c1b98a7506b6 0x15d41c584830f8a))) (q (q (w 0x6440678780858f 0x1e942c880f5152e 0x1f144098a990be6 0x3d406781909517) (w 0xd6c54b87a50f02 0x1ff41638a8b06b2 0x20542b485750a7a 0x203440287c51026)) (q (w 0x11c2528a550ff6 0x1ffc13b8051014a 0x2cd440b836509f6 0x202427a886c8323) (w 0x11c59a88170322 0x11e4038277014a 0x118c2d882d50a6d 0x29647b897b08c2)))) (q (q (q (w 0x64617680430261 0x89213bc6031029 0xba429e8105052a 0xb1e51685c705d6) (w 0x11c1b2c2771015 0x107c29d83bc808f 0x8ce23a82330be2 0x13ee1958a9d152d)) (q (w 0xeea04fc09f06ed 0x21b623d8479083a 0x4d2545c0ff0265 0x14ca020c12f0082) (w 0x2a4e1d1864f1366 0xe5e305869d072d 0xbaa54ec4d50be9 0x23dc5644aab8212))) (q (q (w 0x150c12785449647 0x193c49389e49667 0xa6614c86488c9f 0x1fea324c5bf11d1) (w 0x10841de4b3985fa 0x88611083129677 0xa6459ec04b0449 0x28b41898b3f85d6)) (q (w 0x2cfa5a1c3551683 0xd5451683130a7a 0x1d6c3fd82f30ffa 0xac44f14b3f808e) (w 0xe2c4034b458652 0x2d2625485c6968f 0x2d2e0e982b106f1 0x2a3a5a6c9390a6d)))))) (q (q (q (q (q (w 0x2d143724b4f8b76 0x17dc1488a96968b 0x278c0e0835b06e6 0x2ce659c87fe96a3) (w 0xac60e482b106dd 0x29ba1b7c0631535 0xf32537c8f712f6 0xd5459b4b538d52)) (q (w 0x1d6c3fd82f30ffa 0x2acc22a4b37808e 0x171c59f8b3096ab 0x13544744b3f902a) (w 0x205c29285f50b4a 0x1b0c2fc88f711ce 0x15d42ac84550d7a 0xbac40680d90716))) (q (q (w 0x201423f8b370196 0x125c40484410942 0x202c17987fd100e 0x11c3ad87fb04ee) (w 0xc3213bcb3f102a 0x253e2668a77129e 0x11c3ad82771671 0x12341c58458808f)) (q (w 0x14742a6852684ef 0x12b42578452966f 0x2ce60758466895f 0x75409380630e7d) (w 0x17c44434b3f8332 0x2d6615c82ca96af 0x21da5adc51510e5 0x49c31d8a1913e2)))) (q (q (q (w 0x5143d680e3034a 0x11fc41b837d06fe 0x219c033849710e6 0x18ee24f87630936) (w 0x1e244afc1b112bd 0x1d8c43580670c76 0x125c24f886710e6 0x18ee1be847f0936)) (q (w 0x123c442c8850245 0x2d6c06281b1098a 0x44c0c381450f12 0x21ac06c837d022e) (w 0x12e425d8479016a 0x2d6e2fe888693e3 0x77428a4b5d8bea 0x2d761888b5c96bf))) (q (q (w 0x2d8625d8155029a 0x1e245b1c1d10a29 0x12ec5af884f16c2 0x8cc2e34b658972) (w 0x8cc2fd88868467 0x2d944398607109e 0x2d44f887630206 0x18ee25d863b08f2)) (q (w 0x20dc31d82f11039 0x268603989a08c77 0x2d9e3b182f31039 0x2d7c28a81870225) (w 0x11e405a85fb10e6 0x1cfa0c3c4b90976 0x56403183150562 0x1b1c31f864d0242))))) (q (q (q (q (w 0x3140d884c508b2 0x5140a5818b0f12 0x1f4c06c80b50226 0x1d8c09b837d10fe) (w 0x61c24f8b668297 0xacc39f4187906e 0xac60288063049a 0x60c09386390ca5)) (q (w 0x38c1a284df034a 0x257c3c481450f5a 0xeec2b1824f0562 0x1d8c435814b08fa) (w 0x125c24f886710e6 0x20dc1be847f0936 0x200425d83eb026e 0x21ca0a5c1870c76))) (q (q (w 0x27c43b18b5f0bf6 0x12e425d81870296 0x52c300884e8297 0x20dc17b89f0830f) (w 0x21cc24b814b109e 0x1c7c5b2414b830e 0x11e405a814b0ec6 0x12ec0c38873092e)) (q (w 0x159c2b183ba8297 0x127c23a85c7030f 0x18ec40084bb07d6 0x8cc17b884e8563) (w 0x221c25d883713e2 0x52e15887630296 0x21dc3618a191419 0xdfc40e80cb08aa)))) (q (q (q (w 0x220c216837d0702 0x219c23f82b10ec6 0x21ac24b88730936 0x130c1a4414b8296) (w 0x1e240a287ac8467 0x11f606181228563 0x21aa262c0cb10d5 0x251440e84c508aa)) (q (w 0x219c2458b390d96 0x170c1be838106fe 0x66428a44c590de 0x128428a46018942) (w 0x207231cc4bb0972 0x5143d683371202 0x121451380c50f12 0x3ac2e1837f10d6))) (q (q (w 0xbdc25d84b90c02 0x257e49e88008c77 0x21ac0628a2705f2 0x18ec42781d70f12) (w 0xdfc25086010c72 0x21aa300c4b90976 0x2ce436589450466 0x180443984890c73)) (q (w 0x170c1c0837f098a 0x10b444144c590de 0x152c31dc3c50c03 0x27c650c837d06fe) (w 0x6d418f80cf02b1 0x5141ad8789109e 0x3d444387ad0bea 0x193447b8467136e))))))) (q (q (q (q (q (q (w 0x8cc26186c70d7a 0xdfc40e886b0902 0x170c25d81370702 0x51641b814b10de) (w 0x13143b184a510e6 0x12d218fc8370296 0x5243c487ad019e 0x51e25c84bb028e)) (q (w 0x1e245b081c70a29 0x12ec25c8b5f109e 0x207418e814716c6 0x5144398b5f109e) (w 0x13143b1886b063e 0x21bc25c84bb106e 0x121459c41458296 0x51e2e1838106fe))) (q (q (w 0x2d7a0a4c4cd0691 0x2584165414b894a 0x131659c886e863f 0x6ae0d581b50561) (w 0x24120dacae50da5 0x71c0a740898112 0x6d423542b183a2 0x17da0dac38106fe)) (q (w 0x241bd490589f2 0x33c1654a278026 0x73c0e2814e95cb 0x2d960e2812e96c3) (w 0x299e1c1837f14cd 0x1b4a5b3c4fd0bed 0x13740da47d18fa2 0xdf44df4b6981ea)))) (q (q (q (w 0x239c43b8b6b8706 0xdf41c084510d86 0x15043754b6d8a96 0x2dbe21b85188a83) (w 0xb345b8c6250dd5 0x2dd6483812296e7 0x2dde23c841d08f5 0x2de625281dd025d)) (q (w 0xe041bf85c308cd 0x2da62e18b6896f7 0x2df6498867d0595 0xb725bfc49712a1) (w 0xae40718b8185e6 0x33c4c282ca9707 0x8fa4c2c37d0702 0x2dc41644b858cca))) (q (q (w 0x17042ab8a66970f 0x2e2e15c89309713 0x220a5c6c41f0be1 0x24cc4274b8f8c06) (w 0x17d25c9c6071723 0x2e3c4394b958622 0x2e5e0e7812e971f 0x152c5cccae71105)) (q (w 0x2e762a788769737 0x26925cfc6051105 0xcdc07a890f0b86 0x13f427a87ad10de) (w 0x2d6c26a838106fe 0x2e862a6887696b7 0x2e625d1c2ef16b5 0x170c23586cb11de))))) (q (q (q (q (w 0x13d43d6886f01ea 0xe041bf84d509fa 0x54c0598b789733 0x17d45ca835b164a) (w 0x2ce52a854b1732 0x2b9c40e8b8b0dc1 0x220c592c3830702 0x221c2de85c91717)) (q (w 0x213c52a854b0166 0x2e3c0a28837173e 0x51615c866c8167 0x2e7e1a284e90369) (w 0x11aa592c5c91649 0x125c2624ba581d6 0x23bc57344c588fe 0x20dc2de8b8a974f))) (q (q (w 0x156c43b4ba98b92 0xdfc2624bab9002 0xdfc5d244c58702 0xd145c14ba58702) (w 0x21bc27b87ad175b 0x19cc4e08693174a 0xe0c1c082b90cf2 0x2ebe26a85c90b7a)) (q (w 0x19e228bc1d70a2d 0x16f41c183810572 0x270440e8bb18b92 0x2ecc26285c69767) (w 0x20dc2de8ba90a96 0x13160598763171e 0x2d42fa818b0225 0x24ba089c6c109ea)))) (q (q (q (w 0x44c4378147090a 0xdf41c0886b0196 0x221c0598763106e 0x24ba089cb8f098a) (w 0x21bc43581470196 0xdf41c0847f092e 0x13164be8a668317 0x14ca4bec80115ce)) (q (w 0xe0c1bf897b0de6 0x2dac0fb8b728de7 0x20740c5811296e7 0x2e3c0598763106e) (w 0x19c24885ea8167 0x1584441886715ce 0x44e2a5837d06fe 0x26b20c5c1cb0a31))) (q (q (w 0x2c27a86c1021a 0x43624b81170166 0x1b0623a804d08f1 0x221c2e4854b1715) (w 0x1b0a086c837021a 0x2db440e49ad93e2 0x21cc43584c3091e 0x13d428c410d821a)) (q (w 0x4744398b3f092e 0x8cc21387890232 0x28340a484550796 0x2b54443886b0922) (w 0x18fc4bd86af12de 0x2b9c37586e10dd2 0x21dc433887b1106 0x43440085670ac6)))))) (q (q (q (q (q (w 0x152c1be838106fe 0x12344d68348821b 0x127c36041198986 0x221c2fc8882823b) (w 0x220a4d6c4f50693 0x464433856712fa 0x21ac2a589ad10e6 0x17e4443497d823a)) (q (w 0x46443984f5135b 0x21ec2b0888310ce 0x1d8c08e886b12fa 0x4360598837021a) (w 0xbe415c80cb16e5 0x21dc24f8763103a 0xdfc2468a028233 0x1bcc443411d86fa))) (q (q (w 0x207443b8bb10a9e 0x219c11986bd12de 0x11fc24b849b10e6 0x1a424bec86b0d82) (w 0x27c619b81830caa 0x21dc2a884c516d5 0x27c458d44c5903a 0x2c1a4f8c2f701c6)) (q (w 0x21cc0dd89f10bfa 0xbdc26a82b916b6 0x57c06b49f1903a 0x127c03681310266) (w 0x20044f88763020e 0xc0058137098a 0x11423d415f92fa 0x41c24f8b610266)))) (q (q (q (w 0x176429244c58016 0x164c15c854f1262 0x1894473881d10ee 0x8cc36386bd0d86) (w 0x126c439886b10ce 0x1d8c2e3847f092e 0xe040af884f098a 0x25f425d838306fa)) (q (w 0x57e08680b3106e 0x2eaa262c3b70a8d 0x131644184c5043e 0x25f6025849b08f5) (w 0x200423d811910d5 0x13142a3804b043e 0x57c43d8119876e 0x4360598837021a))) (q (q (w 0x4740afcba70d55 0x1584441886710d6 0x1b0208cc1190a96 0x464439849709ea) (w 0x17042de887b110e 0x4360598837021a 0x1344007858f0be1 0x21fc0a881c30a2a)) (q (w 0x145208ccb950016 0x46425c85f50312 0x16440eb83628233 0x12e42f885f50a2a) (w 0x2e5408c8153029a 0x213a08cc0b30016 0x6640eb81b5066e 0x60a08ec0f50b86))))) (q (q (q (q (w 0x213a0a8c337034e 0x10ec39f815106e6 0x1b4c32b811d0a36 0x3d4187831108d6) (w 0x1eb40a9814f09a2 0x135425d84fd0fe2 0x4dc1c0887f06fe 0x20dc08c85c30016)) (q (w 0x466086886f0166 0x1cfc2c88a9714e9 0x6ac0d485f1109e 0x54c0a68b690332) (w 0x17d45c9832f0f5a 0x20dc43f87d3172a 0x21bc059800b026e 0x54608c8873021a))) (q (q (w 0x120431189270465 0x13540c1c37f10d6 0x20dc08c887302a2 0x2c9208cc10d10de) (w 0xf6a0a8c5c70a96 0xc2b083b313be 0x6ae0e18514834f 0x1e2425f84d50f5a)) (q (w 0x5242288623122a 0x2ec4439896f1382 0x207443585fb0906 0x46444381a710ce) (w 0x20dc1be838106fe 0x466086886f0166 0xdf41c080cb08a9 0x15644738ae68293)))) (q (q (q (w 0x21dc11988830d86 0x1294435886710e6 0x21aa0d3c47f094e 0x2ce436589450292) (w 0xdfc40e81a70ec6 0x11fc43785c30702 0x15640af83c4834f 0x6d61be837f10ee)) (q (w 0x20dc08681a70231 0x129c31c87628233 0x5260a4881c834f 0x51c1b1c6cb128a) (w 0x11fc252886b0ec6 0x1b448e43b390e6 0x1d8c3d680d91002 0x51c48a8b7b1712))) (q (q (w 0x2c6435e88f712f6 0xecc439837f0906 0xbdc0318126828f 0x7340e5884f0e7e) (w 0x2e741e241cb8332 0x12fc0a3886a85ef 0xbde21382f6828f 0x18fc50c81cb0a36)) (q (w 0x122c59c86d30d9e 0xdf41c0837f01d6 0x13f41a441cb8b86 0x72c3b181c70a2a) (w 0x9741888b2e8397 0x12ec20c81530a12 0x97600585150a36 0x12ec0a68b5d109d)))))))) (q (q (q (q (q (q (q (w 0x53615881d103ba 0x135425d811d029d 0x144208ec7ad026e 0x1b3c50c811d05ee) (w 0x5343b1848b1672 0xdfc0a381cb04ba 0x170c005837d0702 0x21bc43d83b310e6)) (q (w 0x17c456b85f4828f 0x5345cf8886829b 0x66408e8511086a 0x170c005813704ba) (w 0x51c43383b310e6 0x47643787ad01ea 0x1fc42358bb3110d 0x3c21a851909aa))) (q (q (w 0x12e40a784d102c2 0xe0443f837f023a 0xecc43985c30016 0x1eb407a814710ce) (w 0x152c2e3411d90de 0x220c2c08533026f 0xdfc15c85b7156a 0x20742e483830702)) (q (w 0x46443d83b30b86 0x53e41b810d10de 0x6240b0cb2b0299 0x53c44384fd1532) (w 0xecc0a38867023a 0x43443780b310e6 0x2e42059c119106e 0x220c0c1860909aa)))) (q (q (q (w 0x43443785fb110e 0x299a08ec0b3106e 0x11ac3678ab5026e 0x3d41bf838109ba) (w 0x4743d6895f0b86 0x21ec41b810d10de 0x69a08ec0b30232 0xe041bf811d08fe)) (q (w 0x20dc086886f0b86 0x25ec549411d8166 0x18045ce83c50d52 0xe041bf89b7110e) (w 0x121c2e1838306fa 0xdf41bf863a828f 0x51c3678a19173a 0x21bc08e8867090e))) (q (q (w 0x46443d8837021a 0x10e428940b38166 0x46625f8b18821b 0x289a08ec14910d5) (w 0xa4c1bb4147801e 0x21fc0a341498492 0x53e18f8454828f 0x60e27684f3028d)) (q (w 0x62620c841b0bed 0x1e240d3c3251309 0x97625f84d10397 0xbbc42781dd0a31) (w 0x1e2440e82b9034e 0x144425f84d110d6 0x171c4738b9a834f 0xe0406784570d86))))) (q (q (q (q (w 0x21ac3c4881d06fa 0x213a158c4bf09a2 0x207428d81dd1746 0x4720d3c1a70562) (w 0x1b2c4a2886b090a 0x13d443785c3174a 0x20dc26a8baf110e 0x97612e886a823b)) (q (w 0xbcc12e811d0a21 0x20dc0d387630572 0x2e64379411d903a 0xdfc2e08ad5110e) (w 0x21ba0d3c87712f6 0x146c0c181190906 0x1d8c3c481d10a32 0x23c5b98113019e))) (q (q (w 0x15842b188671002 0x1ba44b781a710f6 0x21ac57388770572 0x152c08e8837103a) (w 0x46619c82dc8227 0x47625f84cf0395 0x2b9a089c1130b8d 0x13f40c541a79742)) (q (w 0x44c37081a68317 0x20044e5881c834f 0x15842b1886710ee 0x1b842e381a710f6) (w 0x44e1c1837d0226 0xd1407a89a5121d 0x13bc27888870f5a 0x69e26a838106fe)))) (q (q (q (w 0xf22089c1131105 0x157c0afc06502be 0x220c433873f0397 0xdfc0a38435086e) (w 0x47212ec42706fa 0x12f440e886b0572 0x44c059883704ba 0x69c40e40b3811e)) (q (w 0x106443781470b86 0x20dc04780b30306 0x54444140b38226 0x13bc43788870b86) (w 0x5344d6411d8306 0x220c1f585c70ac6 0x2cc4008837023a 0x17040a88b56823b))) (q (q (w 0x60e2e3856310f6 0x51c20c841b1106 0x20040898837023a 0x54444340b38166) (w 0x158c43d8b990b82 0x220c41b85c70a96 0x4740e58800823b 0x219c213837d06fe)) (q (w 0x10ec39f88830872 0x57a08ec1130166 0xc020a3c37d06fe 0x60c2e38563029a) (w 0x157c0a341519106 0x20dc08e81511002 0x10e443383e1084e 0x2cc21d873f1106)))))) (q (q (q (q (q (w 0xd8c59c40b38226 0x21bc43587630b86 0x2cc23f8497094a 0x2ce41b838106fe) (w 0x2ce059860310e5 0x151a089c31d0591 0x15841d7822312fa 0x51e5108124823b)) (q (w 0x1b2a059c0b31105 0x8741254151961e 0x60e037813282bf 0x4140c841a7820a) (w 0x120421681b48323 0x2b9c4b38232836b 0x219c25381370902 0x19b209bc86b036a))) (q (q (w 0x129c49e41b58586 0x4de09b88828397 0x892119caab0165 0x13c12783bb127a) (w 0x42423c847b083a 0x8cc14980b3093e 0x424176813710de 0x4de09b886f0166)) (q (w 0x8ce09b8a5510e5 0x13c119818702c9 0x129423c847b09e6 0x2cc084813710e6) (w 0x744593813282cb 0x1334241878910ce 0xe0422b8455097e 0x1e220c3c4a506fa)))) (q (q (q (w 0x2dc067812f03a2 0xf2a0c3c4a5030e 0x1adc02888670906 0xdf41bf81d1026a) (w 0x33c26684568467 0x8ca127c37d0702 0xdec127878901aa 0x25bc0c3810501f6)) (q (w 0x152c5cd86e90d5e 0x2cc09b8873094a 0x21ac40e816510de 0x4dc43984a50b8e) (w 0x59610e82ec826f 0x171a0c3c04514b1 0x1ec09942338ac2 0x22bc2df88c6849f))) (q (q (w 0xac6302885484bb 0xb7a161c0cb1205 0x4c36d42f79216 0xc06453800f0012) (w 0x21e268808702d5 0x254a0b5c2910735 0xd41c243118556 0xe8c11583ca806b)) (q (w 0xd0c4ab43498b2e 0xa141094363867e 0x186a109c5330a6e 0x1c321bdc0bf01a2) (w 0x1dd4004800f0026 0x10d421c800e8707 0x236c0048b10870b 0xece0cd847c8737))))) (q (q (q (q (w 0x7fa1dbc7410595 0x185c32d80f7159a 0xef21edc6750ce2 0x44a14dc29b084a) (w 0x2b22089c1e303ce 0x243c07a86911382 0x1b443644258b86 0x1c5225cc07b0ac6)) (q (w 0x24e423144bb8882 0x14da25ec3a30b2e 0x7a40f285bf0746 0x13c62ba8526898b) (w 0x14a2289c5810a69 0x7a40f186018716 0x18e615389b48c13 0x4ca31dc0610251))) (q (q (w 0x24743d04657830e 0xdca32dc0d901ea 0x1b2c59c46f3838a 0x79428947158cda) (w 0x130c4cb451383d2 0x1f942ba8ada8e7f 0x1e860d681288e83 0xde23d6c0610e65)) (q (w 0x199c11a8837853a 0x36402882df0d1e 0x79c0f2812f026a 0x107c1dc423583c6) (w 0x15d43f9484f8a8a 0x152c435c7e515b6 0x1f1c17d811290ff 0x254e1aa82ea923b)))) (q (q (q (w 0x29544afc6030fc1 0x23bc3a0497d8fe6 0x196a4c2c7f30a96 0xbc411d82df00a2) (w 0x13143f485630f86 0x7944c286650dde 0x152c3e381e303ce 0x8d232dc4a512fa)) (q (w 0x1f3c05b831503ba 0x181431282cd0592 0x1d043e186eb05e2 0x129432d87d50ace) (w 0x1fcc2a581e303ce 0x1fcc4af87c712fa 0x1a2c477886a846b 0x152c4be4235846a))) (q (q (w 0x25ec2624235846a 0x158c37087d50fd2 0x13162a5887f0ace 0x14f4356465b92fa) (w 0x1fdc0ee835506ee 0x1fcc30185f90fc2 0x8d43e5865b12fa 0x1f0c4c587e4846b)) (q (w 0x7942e384c50fe6 0x196e3e3831d03ce 0x12943f086030fe5 0x8d611a87cf0cb6) (w 0x24c44b785d308a5 0xbfc50a867d0d0a 0x1f1c06581e903ce 0xb3c2ec852a8ba7))))))) (q (q (q (q (q (w 0x1b0c312893111ce 0x79c22a86c70d7a 0x196e3e381e903c6 0x7a40f385d51261) (w 0x189416787d90882 0x130c22986c70d7a 0xe2c3ea89dd0fc2 0x174c3e184c50cb6)) (q (w 0x11040f181e70fca 0x1d5c24287c70196 0x146a11ac7d9046a 0x1eb43ab44c58832) (w 0xa7409581d30472 0x1df454b837106e6 0x1ba4335896f159e 0x11fc2ad87410dd6))) (q (q (w 0x1f9410e85c70f86 0xbac174853d0fb2 0x78c3f681e103ca 0xd5411085a70f8e) (w 0x16ec3fb85c30f96 0x1fcc11a85bf0fd2 0x4ac30287ce8257 0xbfc50a412b8fe6)) (q (w 0x156430442218f8e 0x1f943ea87d90fe6 0x4ac3ee85c70936 0x8d634188e710fe) (w 0x1f643e382fd1429 0x12e40984239846a 0x1f0c3e580b70212 0xc7448e82ef059e)))) (q (q (q (w 0x8e43ab849f0226 0x4ac3ee81e303ce 0xde2089c2350f8e 0x1fdc09a84fb048a) (w 0x79c16785f9016e 0x1df40e787ed03c2 0x159c3ea838b12da 0x1d04374896f0fca)) (q (w 0x78c11a854b0fe6 0x1f1c09587dd093e 0x4c608987cf0fb2 0xc442fc834f0fed) (w 0x4c418a837906e6 0xe2c4b6877d039e 0x1fb40f085670faa 0x8d43ec87c703c6))) (q (q (w 0x1d04374896f0fca 0x44c3e7854b0fe6 0x1ccc0ec83788263 0x8dc31c8315053a) (w 0x59c3e582f10592 0x1bac33581310f86 0x79c0f2849f0e82 0x1fcc09587dd03c6)) (q (w 0x1f3c2a582350f8e 0x28b43fb41318226 0x169c29a85130afe 0x25bc248838b08aa) (w 0x1f943ea87e912f6 0x159c2b186e10dd2 0xbcc3e187cb10fe 0x1d5c0658a150442))))) (q (q (q (w 0x152c08987cf0262 0x1f643f981e903ca 0x257a089c2350f8e 0x4ac3ee85c7092e) (w 0x4d2089c1130fe6 0x189c33e412b80e6 0x4de09b87628263 0x21a01ac4050069)) (q (w 0x2f4434408783aa 0x7862a68ad4817b 0x21b20f1c49315d9 0x170c59c41e58016) (w 0x7a617982c283cf 0x522110c4830975 0x16fc53741498556 0x2962e080a4846b))) (q (q (w 0x2bf211cc5c305ed 0x16e40f042c38aa2 0xbde265869483c3 0x1d9a25cc51d137d) (w 0x115225dca911356 0x26cc23044fb836a 0x1bbc36583a30a66 0x163c27c85f08a27)) (q (w 0x2ac01d89ae8ba7 0xb34164827d060a 0x18944dd82df046e 0x170415c86930cd6) (w 0x2eac1130416 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(17,732891937394475107831146151941),(20,126033025614159698469126149),(22,972865490711134341),(26,14832672917),(29,108203214755541699262603271),(30,13134568226422474448964),(32,972865490711117959),(35,11274756136),(39,13356163207),(64,25942836127355921462632720756362311845709443399697),(67,8301958157414907936913),(68,4462669916623847844076646281920645),(70,65289927264465812232282259),(71,15099961385),(72,3189150858733221330172583010611119795462086660),(73,38365600047393181351724173748955470472241200922641),(74,26125523834744210752942738446213621525698821931025),(76,12886278184),(79,7121298984351749496969),(82,8376892688969619483514553105850423),(83,2080931),(86,102762089264516540538216467),(87,130869245464505973024653331),(89,1491011),(94,124824616379946375282081811),(96,693273020434023943173495128069),(134,68010268698602297154412704),(137,35),(140,767561212105432901075004178454),(142,1040449724912943272),(149,7969754636150751002757),(152,93393873249063318258499606),(155,548888),(161,855787295844065437),(162,126035018231857714196570165),(163,103064173001319434529439752),(164,8560158541147924627616),(165,1013431976714576025),(166,140203169398990),(167,1785062519713513841494781069770772),(168,12654952880505891864644),(171,160630060596891669320068071977207424327702),(175,8560329682331811217544),(176,631418941572206532423419429023),(178,127005875314838),(179,8597155634077945364633),(180,68009198575744950455140498),(181,139654017433777),(182,2150183033198643116711202311913476),(190,255041945365640239256397144093),(193,7969898751338826875015),(194,215420307399721715249061290004),(195,7969961814377993674887),(196,140201759989950),(197,9408852906269245431953),(199,57429843203460139597349006),(200,972878135094837383),(202,1866199586675566982899421140910088),(211,7969898763983680381063),(213,8302034753247350349981),(218,1032478869355378394698168442901),(223,7084274891259944075280),(229,13490266265),(240,13208440776058035019846),(241,99135754568056224505602065),(242,8486475169636828758163),(243,103366404595866019574505497),(244,84628017489329076144701465),(255,10773348923201055662084),(256,11544076420),(265,59488916131983744046680402108340305926),(266,10847144907794660253702),(267,10847144912193109417990),(272,31133566489239492302766102),(273,8560329690579020873862),(274,1035923583082487942),(275,1035927981531652230),(278,70729281737445604739776657),(280,118761685434439),(281,15503917257),(282,1022571721747150195846537592854),(284,6937351635686232000505113481625622),(295,7969898756287098986646),(297,2555846072693576652367855465283614),(299,32644649999299481734447124),(302,126458199466084),(314,2190757759251544686369215416336404),(315,102762421346446116274118676),(321,93696104703966975552249871),(323,89767095817241578590060582),(325,128452426897000134244352014),(326,869295345141809302),(327,127558852329543),(331,15827720793143261036564),(332,16040517807),(333,16040902799),(337,105556404936721),(338,79169199677481),(340,2271892338242268744948661323317264),(344,12885827668),(353,13208364209366676987945),(355,77076990863171646383259801),(364,11437260579666835849238),(368,6715326459403781218327),(378,869299743725125656),(379,15385052987366256058445),(384,119860593524820),(385,841859680088985406196563836948),(389,1270082716897075218),(390,7707583075871918369900481097465876),(392,8633945523490613698722),(393,140200686051494),(399,12580949705037439189012),(403,812120101089506725772176728081),(406,12685009052),(420,487338849888236706186831970438570788069413),(422,8633945526239057166495),(430,9408893424920318804130),(433,21103644591356310488466181658901839906),(434,15033761832),(439,812122821762932697843544301585),(445,123615801299355078483943430),(449,981897982155882520),(450,8634089656273023344775),(451,896305396087570564),(458,11953868503918762827780),(459,2028429149014349121198275170451460),(460,1035945575865442438),(461,119860593524848),(469,12027736546106405347334),(472,972895730502393991),(473,693273020434118519865450110998),(475,3434459051264638490172088500874360307222364164),(476,963883583378350214),(477,1035941177416278150),(478,131407076245678),(483,1866199586675493380595453123526664),(491,77077618183088837500665990),(493,15567935720982009210482244548329138907371337647330653942988804),(494,12885696576),(495,15053020595190753755202),(497,923326993851793540),(500,932334193106534532),(503,986377388634980484),(505,129202415255684),(511,3416373),(517,108203214755541699263078479),(519,14462814868921438027822),(521,13208332683068297371689),(522,886400735277397600364078424137),(529,14020074990705310277692),(530,1906761930002459846718472539512863),(551,139653412692070),(561,12617996333166656798742),(564,29319661174406345270697992),(566,140203706351847),(574,693273020434118520415205924886),(599,12544213862120780636180),(601,7084117225690567483415),(602,26296534923593984560586772),(604,107598235332395619655786537),(605,900803498021822473),(606,255046176938117856474140295190),(610,8302039256846978113696),(624,1013416031648350365),(626,127558851551271),(632,13134590744420477059108),(637,567647482688692371098211988829132670017573),(649,69125028087449841710086479250392236105),(651,8302034753246813757597),(670,1148546013587841207),(671,8597223188624259342486),(672,107900466575600955592851492),(707,2576140873485644109582156943425570),(709,13503521126143398363182),(710,231979223474086450316355096171151171724534633090662404),(713,11363577188362450542617),(714,9371635123209427206198),(715,13208332683068834390054),(721,68010268689595098101022876),(731,15643388478538002350130),(745,140203236532431),(746,324041769270928202409439342321156843308688105105817604),(757,107900466719729889510457352),(768,107598235323386772274618404),(773,14351864145614343290884),(774,2810165),(775,14499438098204019703812),(776,1013428125940646041),(777,14647012050793696116740),(778,124824616366432827151122451),(779,14942159955973048942596),(780,15571099863),(781,15089733908562725355524),(782,9924825742699498405954),(783,129660319644891343849947155),(784,1032474637598514425730978979908),(785,103366625961301253502320695),(786,3547445),(787,124825944559043676800860182),(788,3252489),(791,14352044302795457003554),(792,14499618255385133416482),(793,14499618272979467206722),(797,693273020434064477219409002513),(798,3514649),(799,3547417),(802,3318043),(803,3416349),(804,103366958029716727928627222),(805,3514653),(806,3547421),(807,17115859209289541455071325853751853129),(810,3514655),(811,65289927183388373549236359),(815,3252519),(819,3481897),(821,3547433),(822,15385134061506068627506),(823,15532708014095745040434),(824,14610298719827390726178),(825,15938536383717355175986),(826,14905446625006743552034),(827,103669226351078687398985736),(828,15790962431127678763058),(829,767558489734897463724165423142),(831,2531609),(832,3449141),(835,943342954769967026144683524116),(836,2548009),(838,3449143),(841,3547447),(844,1318510146938183532983522861252628),(845,3252549),(847,3252551),(848,3318085),(849,3318087),(850,756685010740740136),(854,8486358058452787724441),(855,3514697),(857,13134568226422340083780),(858,80273342496868),(859,7969898751339095335045),(860,106115154436256),(861,900800198816596040),(863,108203214782563847118823462),(864,122060287959175),(866,1035941177416278153),(868,963870386419851397),(870,2109588501919387212659114977165320),(872,1144014369366417449),(874,17046577204),(875,100062269481001),(877,80273342496852),(879,864771401797632064),(881,127006345191599),(882,8633945524589118611601),(883,103366958043227526810714191),(886,139651399426120),(888,3449191),(889,869299194304913561),(890,17047289928),(891,2941239),(893,1143994578694602878),(894,963880278937100359),(895,17046577236),(896,80273342496880),(897,84931208287543697500405808),(898,2080852),(899,963850593599782998),(900,819735405523927094),(901,1035908187637710950),(902,684627416702812184),(903,1008886589873487968),(904,80273342496820),(905,657604719426961424),(906,20273120502716045236961941648503619609),(907,7221300422609028972431230869250068),(909,7084373967159050666048),(910,17046577252),(911,123709487833241),(914,107598382910851808959569961),(915,10604240926),(918,5608458778881888428056),(922,1032473428561865710277509947433),(927,12544222867670700826644),(946,3434459051264638490172088500874364156452700166),(965,15385071003414905503780),(976,693273020434010430175254290440),(983,711649014467035166),(1000,103669742742809814099181590),(1016,9408893443614701092999),(1025,3969674219586581375372662935562599130225475618),(1039,1035937871297044532),(1051,106115489857585),(1052,540425225560827177691266369660657860788228),(1063,70126220897290830721892486),(1064,7379517371482253041727),(1080,11400574283493642354724),(1082,11400641839687277518884),(1084,1148524019664150688),(1086,14315051745353585434628),(1088,2150145892881844370974053398265860),(1090,1866199586675050582155596822396948),(1092,1866199586675050582155596822380552),(1137,38386973855493776128655380),(1138,314463369482712331315556114457),(1139,3481957),(1140,103367511432038939215175702),(1141,9408893426020367302818),(1142,13171358111983898755101),(1143,3416421),(1144,12214706230),(1145,36875964123400132629069844),(1146,1148536666665377990),(1147,3383639),(1148,14362337366),(1149,3383607),(1150,1785005566613209172068741805162504),(1151,19607897943394122334570776875350802452),(1152,2393542236369772647757286555721750),(1153,693272719272588296476533399572),(1154,1148548761964372158),(1155,2810137),(1156,84931392682915844300881942),(1157,12617996333166656643094),(1158,1148546013588078791),(1159,93694961032856553415680031),(1160,12544200349122673844244),(1161,689133764974657566),(1162,103366367693365725098336287),(1163,693272114071808711919443034120),(1164,93089501971846011145134105),(1165,11363568183911840456729),(1167,7969862721992052097160),(1168,108203214782563847118823494),(1169,119307280056392),(1170,119303454654488),(1171,2810197),(1172,869283249036984350),(1173,65287639638491247896166430),(1174,77076142159802075190575246),(1175,12654862798066708676628),(1176,15237560108916392214578),(1177,140202632290463),(1178,140202162528415),(1179,108205022599515166275854434),(1180,2941271),(1181,2548021),(1182,14497161385),(1183,972877586412142646),(1184,13134550210373355077668),(1185,140200014766230),(1186,3416405),(1187,2924887),(1188,1044962120432017577),(1189,15384836788193312669716),(1190,1040450275608436886),(1191,17946687563785631497919648286875295764),(1192,1013428677843869846),(1193,140200686051478),(1194,869299742986715220),(1195,2150158270771006118241827568320546),(1196,1925247),(1197,1148524019664019609),(1198,9408852893621573304462),(1200,2793781),(1201,12580931688989460824084),(1202,1785062519713513823478733091405844),(1203,2924885),(1204,2109620692289638961272484285153300),(1205,855784546259771542),(1207,3514709),(1208,725163659089150004),(1209,725163659089313856),(1210,725165861937872960),(1211,725165861937872926),(1212,127554691555464),(1213,3383655),(1215,1032468592268291441402105470996),(1216,15643221817860978671645),(1217,9408852906269245431961),(1219,85837312131222542831747084),(1220,968374536138596406),(1222,8486475169635688054937),(1223,3121461),(1224,3121509),(1225,117660629868630),(1226,7969898751338826875025),(1228,17047404630),(1229,1900633),(1230,2531625),(1231,17614360195764927671581866039235985412),(1232,7969754636151019479173),(1233,119988322814686348131360772),(1235,11363568181163262910484),(1236,3449175),(1240,11363464596172743024676),(1244,103064763441275221303656456),(1245,93696104730989123407880230),(1246,93696104744503220824875046),(1248,3514711),(1249,103669742715787666243502102),(1250,732891939054749636707565772838),(1251,732894659137843769623208861734),(1252,102762273731957281459183645),(1253,107598124629397786098835497),(1254,10201341976),(1255,794676),(1256,12885819489),(1257,900825484295184448),(1258,1572961),(1259,11474298200596664598550),(1260,93694961032856003525468185),(1261,794708),(1264,17281748995341499459412008397556727816),(1265,8633945517992048844957),(1266,102762421323925919114084425),(1267,85767611424789),(1268,963817602814386213),(1269,2080865),(1270,762647835638171515584808034324),(1271,1144024264971296837),(1273,13422665800),(1274,693273020434064477219409018897),(1275,109956867596340),(1276,900819986737045558),(1277,9408888943313541595351),(1278,11363577185613537116185),(1279,62871263824369476659413128),(1280,109956867596293),(1282,93696104897625608222597158),(1283,7047028777),(1284,14610298737421724516418),(1285,3481969),(1286,812122821652252239999162458182),(1287,2924873),(1288,2924841),(1289,105565330546713),(1291,7121262956098378498064),(1292,3481929),(1293,2695449),(1294,93696104730989123407626259),(1295,756683907134595081),(1296,2793753),(1297,89765988985562362099712008),(1298,84931392655893696445202454),(1300,1785067471473744751977227037753366),(1301,1040484),(1302,140203706032311),(1303,130869356172006858332340249),(1304,1866199586675567090989660689842196),(1305,7969745628951496278151),(1306,106115154305174),(1307,732894658104826098746225115161),(1308,10367322400144314630164),(1309,93696104703966975753502742),(1310,732891031327367257607480066056),(1311,99437395542479395497361416),(1312,7379409246058533036055),(1313,1032478869355391905498124402725),(1314,869299739899117598),(1315,13422813256),(1316,2941225),(1317,15571017881),(1318,99136972084698533870510150),(1319,1040468),(1320,124523196739434889154707524),(1321,140200014766233),(1322,15571099801),(1323,1144041858969616480),(1324,972895730301067417),(1325,117657945448500),(1326,11474145060614866092052),(1327,1008916274136948761),(1328,140203706294487),(1329,1040436),(1330,2080820),(1332,999917877820309556),(1333,128108541313065),(1334,1335423),(1336,12544177830024219697172),(1337,12544177830024219697177),(1338,77077654945957199006138513),(1339,12544182333624451047444),(1340,17613853160286055090968586459025743899),(1341,1785062519713513710875546589773832),(1342,106115624181920),(1343,8818412966426128416912),(1344,125732122559049518329397256),(1345,1013428677844263110),(1346,68009198652323188497055916),(1347,123710025162804),(1348,1013430327178879174),(1349,7969714103204348756103),(1350,12281241623),(1351,292182262422707962826025254932),(1354,31133234447846165530722324),(1355,8633945525139679756445),(1356,140202833592479),(1357,812122821762932697843544236040),(1358,17114316895),(1359,255043456596755788029891960852),(1360,139648178200600),(1361,1535794550391144508),(1362,70729281714923758312226973),(1363,10201587736),(1364,17046896664),(1366,1148536666665377993),(1367,302088805383626473667295518749),(1368,106113610014781),(1369,12581165904211053658180),(1370,3481959),(1371,31133049971391629157908500),(1372,8302007728900270194847),(1373,981897982156210240),(1374,8302021240249377882269),(1375,19608019699752977633698428442313408531),(1376,139648446636060),(1377,819742001116930071),(1378,684626311486185496),(1379,17047576689),(1380,103367511432038389325045782),(1381,841825826218405936610255470601),(1382,767558489734897463723628347399),(1383,12544182333624451244061),(1384,846786653983331405525146026057),(1385,532532),(1387,131407076245695),(1388,864770297587703849),(1390,250090487439994165207266304029),(1391,693273021061321334668216442902),(1392,869283249304879120),(1393,767558489956262898957153460249),(1394,93090424327065744601137181),(1396,108203214755541699464142895),(1397,462801633332171637981056993653843742998532),(1399,1053962173398220900),(1400,84930876002923001273417736),(1401,17281748935912820717339926705188536328),(1402,1603340298196131908),(1403,767558489734897463723427094553),(1404,981902380337037398),(1405,12544200351321898524740),(1407,84930876147055783683063816),(1408,940942028239799860733904650276),(1409,732891939128536614101445804040),(1410,12581228962302216781874),(1412,17281748935912820717348933904443293704),(1413,15772401790),(1414,869298093987963025),(1415,15385071003414905503812),(1417,7895918079571503816727),(1418,12544182333624451047449),(1419,13134550210374361784393),(1422,13171389648178554486852),(1423,767558491468895913001336619015),(1424,1076486768202145926),(1425,124825944730198057176080406),(1428,8302034751047723458720),(1429,8302007724501753921695),(1430,8191223655824771391528),(1432,139649251942440),(1433,130857454854241),(1434,11275329576),(1435,13134590746619634556964),(1437,131407076384942),(1438,1035923583082487959),(1440,9408875411621790802088),(1441,1148544361770180776),(1442,8633945510295266107537),(1443,756660267634958376),(1444,1044958273215201432),(1445,70729281737447254007193745),(1446,103669742931986839857840166),(1447,314465183129844807774209490964),(1448,77077655076564336978944157),(1449,124523196739434889154707464),(1450,2190757759251544668354817846444052),(1452,11363464596172743024660),(1455,8302034753247350628505),(1457,8302034753247350333593),(1458,7969862721992052097172),(1459,1148548761964232863),(1463,8302034751047723122833),(1464,2924853),(1466,103668635911130597608833044),(1467,118761685901462),(1468,1013416029299327124),(1470,2474746155116483258299711521964052),(1471,123709487833238),(1472,767558489956258394258014412822),(1473,93696104730988573517668377),(1474,125732122414916735919751176),(1475,13171245515396144840740),(1478,140202632405191),(1483,7969862720892540469396),(1494,93696437024583479422345241)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569932,get4 s2569932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x175411b82690591 0x82c15c866b0c4a 0xa24143823684d3 0x82c2e0855115d2) (w 0x2ac30b42878586 0x14a416f80250076 0xffc47788fb059a 0x2cc15c86650cc6)) (q (w 0x7dc2e0851d05a6 0x96089820b0aa2 0x1894134801b0599 0x2ae16980b30572) (w 0xe542e584450ce5 0x7c1e183f90c2e 0x1bac29485271006 0x8ec11b80390156))) (q (q (w 0x2cc33a86a1004a 0x154429b841305a6 0xa1c28e85c10416 0xb0c2b681f70572) (w 0x112c33940258226 0x220433942698b9e 0x282434d85cd072a 0x21f2143c11307f2)) (q (w 0x9a4339860b0886 0x9ac01282870b9e 0x14a429383c307f2 0xb4c05980ab0dd6) (w 0x8dc161856d0826 0x154429b823b0072 0x44c28e85c10416 0x9a64dc84508157)))) (q (q (q (w 0xa1e22084830716 0x83610680550475 0x14a2144c113072d 0x25ec50c88e70692) (w 0x11044f286bd0d86 0x8e21cbc51d0906 0x119a11cc8fb11ee 0xe8c245844901be)) (q (w 0x2dc429443f98b7e 0x241c4744413859a 0x3ac54a444b8246 0xc1418382da8b9f) (w 0x9f4502853485b7 0xe8c299427d84fe 0x3ac09243058a3a 0x14ce4658aee860f))) (q (q (w 0x175608380fd0df5 0x2e005800301ad 0x13ae31986d909d5 0x18262df83a308cd) (w 0xe242bbc5770a49 0xb0416f46398b62 0x137445c465b81e2 0x136c3e044df89be)) (q (w 0x145226fc4df0f6a 0xd4c17344c5898a 0x1a561ad8a9885cf 0x1c5a34dc21d0625) (w 0xebc54446a191de 0x1a9e35383aa8db3 0x1cce21d84370011 0x29e2048c1130121))))) (q (q (q (q (w 0x44c04947418226 0x20608980808127 0x1d922c3c1130b0d 0x44c4cf47578226) (w 0x182e089860a8ec7 0x183a000c1130001 0x44c440460f8226 0x186e089861a8ecb)) (q (w 0x185a309c1130c25 0x44c33a46178226 0x25608980948ceb 0x18ba338c1130ce1) (w 0x44c318462f8226 0x1df608988388c63 0x255a3d6c11315d5 0x44c15447c38226))) (q (q (w 0x94e08982528553 0x16323e3c1131345 0x44c1b1458d8226 0xede08983b686c7) (w 0xf6a1bdc11306f5 0x158c46341138226 0x227424f876887b7 0x185c33082148f97)) (q (w 0x1f5630b86748f9f 0x4ca3ecc077048d 0x3c38747dd80da 0x1f8646080130012) (w 0xf123f2c61b07bd 0x2a5c27047e9873e 0xb3c28f825689c3 0x1b1c35e86251262)))) (q (q (q (w 0x7dc166451f88ae 0x93401782488fdb 0x1ddc3968766805f 0x201c24888048e5b) (w 0x32c061878e8fe7 0x77424c851a8fef 0x17ae2f585248933 0x112a401c48511d1)) (q (w 0x282241cc1a301ca 0x162a434c4d909ae 0x3ac16e427f84fe 0x162e15c85c305e6) (w 0x16ec27480e508c9 0xd4c46f87bd10d7 0x23dc2c5884906aa 0xcbc36386bd0d26))) (q (q (w 0x11541c588ca90db 0x225c1c180cb10da 0xfb41f384a1094a 0x21b6220847f07e2) (w 0x21f62b985c51665 0x230424b886d1169 0x21b641788a710fa 0x354069804d07e5)) (q (w 0x15243ba81350266 0x1e6c101805100ce 0x19ac4c089c7047e 0x230437588e7011e) (w 0xe2c0fb86030e4a 0x236c44b88130aea 0x152c2b08563114e 0x20bc43685c70a66)))))) (q (q (q (q (q (w 0xfb41f38573053a 0x237a436c36d07e2 0xee243ec84906aa 0x7dc11f4045808a) (w 0x282434f83aa8773 0x2c2c1ad850690ff 0x141e1f883ed11be 0x2c609980b10269)) (q (w 0x82c4dd86890479 0x144122881305e2 0x1a262e0854b053a 0x225c0b784bf1529) (w 0x96415985670116 0x234c1b5836d07ce 0x24ec166408b90da 0x204c17881f705ba))) (q (q (w 0x229c06b85330116 0x3fc0838153116a 0x2c406c80b707e6 0x17043448133026a) (w 0xfb41f382630572 0x234c1b6832f07e2 0x22e2e3882f10da 0x54e07d810507e5)) (q (w 0xbb402182450449 0x22c42481530266 0x21b41b6825f0b8e 0x22e4ac88de8087) (w 0x15d413a415386aa 0x14740b7c325099a 0x24f444b85330716 0x152c1f883ed07ce)))) (q (q (q (w 0x2dc019824b114e 0x1cc46d879b026a 0x97c113836d1342 0x54c41780430006) (w 0x232a122c86d11a6 0xa742a5823703ee 0xb7434786670416 0x3642e082b905e2)) (q (w 0x91440985c7005a 0xcbc02181531092 0x20bc43688d306da 0x54e10589ba8087) (w 0x127c3f085ff0a0d 0xfc41f683e7094a 0x10e02188db048b 0x9d610580e305b1))) (q (q (w 0x1c5c3a682b31025 0x24041ff88ef0342 0xbcc5c1868b0196 0x10c1c180e3065e) (w 0x20bc1f383ed07e2 0xd6c3de83551092 0x13d4460436b91be 0xdac242848f15f2)) (q (w 0xf9c1f880430706 0xfb443688df029a 0x10e2ba85f9114e 0xdae2e085b910f9) (w 0x234c1b5804311b5 0x153446d404390da 0x232c43688d30086 0xdb60d081268087))))) (q (q (q (q (w 0x4921c1c0cb0249 0x15cc2f943e78c7e 0x9bc01240438086 0xae40a982c9067e) (w 0x25ec47d83ff0b72 0x199447785270cc6 0x962a8851d03ee 0x9be1748b3d05d5)) (q (w 0xeca1f8c5410a4d 0x9411b43f38c7a 0x10e021808a8a0f 0xae411f899d0591) (w 0x1864460454183ee 0x8e607582388cc7 0x11a344c61b0d4d 0x12c51946a7811e))) (q (q (w 0x97c12c82b48097 0x17f446f474d8086 0x21842b1857308da 0xe623a6c74d0086) (w 0x15cc530486d809a 0x10c303886090fb 0x1dd406588389103 0x22d43de85c7094a)) (q (w 0x229c41784d509fa 0x220446085f110fa 0x20e602188610ae6 0x20e2480c6071181) (w 0x220433148399336 0x234c41c85bf116a 0xbf43ba46638e9a 0x21842e384a5105e)))) (q (q (q (w 0x10c43086631202 0x10c2fe88608cc7 0x141a331c66311be 0x141e2a8820b03ee) (w 0x20e615d82bd0ec5 0xc12480c3611531 0x2ad42928a0d0b36 0x1b2c36788ef1432)) (q (w 0xe2c241844108c2 0x236c453851d0746 0x152c2b388cb112e 0xad43a688d30b7e) (w 0x21f445a85f109aa 0x15cc12c88811182 0x22c331804304be 0x22e2ab83968087))) (q (q (w 0x97e4e28a490d7d 0xad62b984fd0be1 0x237a1cbc6e10a49 0x230412285ff0be6) (w 0x171c2b988db14aa 0x225c21288a6848b 0xcbc45a87bd105e 0x21f415a84a109aa)) (q (w 0x237c46085f10be6 0x15cc46d85f90c06 0x181443042b58b8e 0x198e51688de8b37) (w 0x212430285f910c2 0xad62b988db056a 0xad615a82f3105d 0xad42fc86631091))))))) (q (q (q (q (q (q (w 0x15cc46d82450eea 0x1982122c8db0b36 0x236a15ac2130c2e 0x28b4424459b8c06) (w 0x17e416488df0572 0x1e6c0eb8379062a 0x1bac47386251302 0x7dc1c585750a5a)) (q (w 0x1584409889711b6 0x152c02185730ac6 0x166c46088a7048a 0x78446f4663905e) (w 0x110424183a30a26 0x21f4563474d8a3a 0x23bc1b5874d116a 0xe2c29286e112f6))) (q (q (w 0xdc23a6c51d0aea 0x10c1318259150a 0x21241aa8ac684b3 0x2cdc375869302a6) (w 0x225c2b3881303ee 0x964197836b0e9a 0x198c46988db0aea 0x166c46088a7105e)) (q (w 0x96646582450a96 0x98e353859b1181 0xdae12c82450ac6 0x234c2a5874d114d) (w 0x225c46588db06d6 0x7741bb82450ace 0x10e021859b1182 0x122c1c580a5072d)))) (q (q (q (w 0x22d445388490746 0x17cc43e84d506aa 0x152c1f68573029a 0x14742b3889704b2) (w 0x166c460836b11a6 0x232c2ba80430eea 0x236c56388db048a 0xf12021c25904c6)) (q (w 0x4ca052c525141e 0x181446d406b80d6 0xb22021c04310c2 0x7dc278424583ee) (w 0xcbc2c542598a3a 0xdae3e3867084c7 0xb221cbc0dd0245 0xe2c4bf43ed8576))) (q (q (w 0x130457d44f18196 0xe4c29445738716 0x824309459b83f2 0x3a430d46638ce2) (w 0x18c432e474d81be 0x12741274631842a 0x1e6e1c589408eeb 0x4923dec0d10c25)) (q (w 0x119a409c05501d2 0x1d363a6861b0752 0x8ec11f827b042d 0x133c2688aba842f) (w 0x20be030823e84f7 0x1eda424c2030a8d 0x5b2430c1c103ae 0x494208801f0786))))) (q (q (q (q (w 0xfdc40184af08ce 0x5b6220845308aa 0xc6e0fb831b05a1 0x9921e1c4390735) (w 0xbb41a5835103da 0x8a43ec04305d6 0x15bc49840238036 0xa7c33848818ae2)) (q (w 0x1304504429f8542 0xc5c1f642a18996 0x173418c85e487db 0x225e0e3877a8633) (w 0xb42453c7630a69 0x17d2190c1f10642 0x1641e548b586aa 0x82c29c48c1874a))) (q (q (w 0x4e4077861e9197 0x187e0788a1c81df 0x992469c04311d5 0x10c1a642658086) (w 0x236e02189e2869b 0x2a9246fc043152d 0x10c1ae48eb8086 0x1b9602186e486bb)) (q (w 0x8b2004c0430011 0x10c53a422d8086 0x3e021800e923b 0x1fc2009c0430025) (w 0x10c5a247f18086 0x255e0218b509283 0xc424acc0431695 0x10c1c243118086)))) (q (q (q (w 0x1cce0218732870b 0x24c2021c04309c1 0x8da15fc5cd057e 0x1ae413744e1853a) (w 0x7743c9495f86aa 0x24388496d839e 0xcd619a867492fb 0xdda4c2c3130e11)) (q (w 0xcf4275498b853a 0x1c221b1c3630f86 0x1cba4cbc0090026 0x6fe0df81c90382) (w 0x24da397c139015d 0x10341e249378afe 0x249c304440d8822 0x1e4c0e6877a9337))) (q (q (w 0x3c4be486190c2 0xabc469499f8026 0x26124d1c37306f2 0x44003800d03da) (w 0x105620a84ea930b 0x269600480130d49 0x26ae469831106ed 0xde41b9834b0621)) (q (w 0x26be28e8526935b 0x26ce40c80cb0ebd 0x209a109c03b0425 0x119a4dac76d0196) (w 0x147429449b7874a 0x17dc14d81969373 0x26fe2138a4c832f 0x271e3bb80cb1061)))))) (q (q (q (q (q (w 0x279c3a980cf0eb9 0x20a4065876e93bb 0x26de07b89b693bf 0x225e4bb88970f25) (w 0x25de3c281e70ea5 0x26aa4f1c5750a59 0x26ae4d183290656 0xe2c1c9803900d1)) (q (w 0x5b423381250342 0x13ac31480e50246 0x132c26184ad0542 0x1c3a034c44108aa) (w 0xeca275c0d301aa 0x75c3d5462981ca 0x26ac41a470f8386 0x1f363e687fd0f0a))) (q (q (w 0x27c60ee81d10f0d 0x1f32501c0d3025d 0x554420883503ae 0x281621383ce8f9b) (w 0x1e12397c2bd0e5d 0x291417547cd8f9a 0x12ce07280d90966 0x265a4d2c00f1349)) (q (w 0xd2c1324997801e 0xd2e140821484cb 0xde4506c2af0699 0xd441324a0f8de6) (w 0x128e25181a684cb 0x2ee05d80c90c35 0x285622a838b02d9 0x2dc06788970259)))) (q (q (q (w 0x2fc06887d4825b 0x287632f8a08912f 0x237a136c26d03fd 0x289e4d688eb0556) (w 0xc945514a33839e 0x4ba526cacf099a 0x71c0974a67894a 0x24e42cb4a6f8202)) (q (w 0x213c2a349398c12 0xf2a53ac563109f 0x13c2a343cb8d56 0x128449e454794ea) (w 0x14740a8860894f3 0x74453341518aea 0x2a160eb8a2694cf 0x209c22a8a7913ed))) (q (q (w 0x2a3c36584c3128a 0x2a4622085bf0c92 0x2a42127c4a7049d 0xbac26a882b01b2) (w 0x2a461aa85f50d36 0x110422a8a211205 0x2a4e5a681e69207 0x2792310c6210d95)) (q (w 0x5b24cdc4411336 0x1a444a2863d1382 0x16442364a978d16 0x1b453a446d8ac6) (w 0x2a9658e85289547 0x16ec3bb85c90e29 0x1bbc2e4866c8e2b 0x14742dd871503c2))))) (q (q (q (q (w 0x1c56101824a83c3 0x28c21f3c3e70da5 0x83c29a4aab8986 0x76c39c4ac78b0a) (w 0x14405b8431026a 0x14742f58b55014a 0x2084220882b103e 0x29625289f71052)) (q (w 0x158c41881511055 0x29d4001820082a3 0x19dc304400384e6 0x19de410882b103e) (w 0x88449c81ef0e29 0xc12647158882 0x134400940038496 0x2acc228424b899e))) (q (q (w 0x24e649987a6903f 0x7622a801d028d 0x11044f28927136d 0x249e57f8126828f) (w 0x1dda4dbc6051185 0x17e446a4ab38c0a 0x2b6e2fc88c295ab 0x29ea573c38b103d)) (q (w 0x8742a34ae980c6 0x19dc02887148a8f 0x20a441084411056 0x158c052467793ee) (w 0x296410848314aa 0x1f2454289e71521 0x1c5653c88210906 0x237c3c189e7129d)))) (q (q (q (w 0x1ce24f3c7c9062a 0x75c0ef878315d2 0x11b43d389e71346 0x3ac0a886770d2a) (w 0x2943ae87151032 0x20c430285751036 0x20a44fb88210906 0x20cc3e4844114f2)) (q (w 0x137449c40a594c6 0x273c413415189aa 0x25f2052c0a50cef 0x1344267824b0fe2) (w 0x1b2c4a284fa8e2b 0x120c22086090442 0x162a110c51d0716 0x212c19c85931276))) (q (q (w 0xa27dc8e10eee 0x3ec35a40039546 0x7444d08a670082 0x33c4ef8795094a) (w 0x67c0be47f1816e 0x24e61d287e482fb 0x23dc31e896f02d9 0x164c0b6c67d0d0a)) (q (w 0x273e10e8a7492fb 0x224a4bec0eb12f9 0x48a4efc5630ace 0x104403449e78cfe) (w 0x193e220864e80d3 0x2d4a1aec35d05d1 0x16062c083a3046a 0x1f0a531c57516a9)))))))) (q (q (q (q (q (q (q (w 0x72548c4cb0982 0x18bc32c81ff004e 0x9e1408252803b 0x8844cd85d70a49) (w 0x1b2c477851d0716 0x28c20ffc4410c12 0x18c0ca42218336 0x1a4c4ec4195899a)) (q (w 0x2a3c51886c702f2 0x394065844108a6 0x2a8e2fe885293b3 0x79c401806908a5) (w 0x1a1447b863d12de 0x68c09140698cfa 0x7fc31b87bb15d3 0xbf418e80cb09e2))) (q (q (w 0x68c5ba860895d7 0x110457587b9118e 0x165a575c2fd0196 0x1eec10184f10dde) (w 0x36407282ed0f72 0x9741c5814e95db 0x116c5768aeb0b52 0xbf418e80cb0882)) (q (w 0xe4c15e874c84bb 0x25fc47b83df0596 0x132c26084e707fe 0x28c422586370c6a) (w 0x3940d185bf0246 0x219c3d888911126 0x110418e82fd04ba 0x238212ec0a50196)))) (q (q (q (w 0x2bae2fe897f8c0a 0x2194576c5f910c5 0x171a57dcaeb15df 0x7fc3854afd8ac6) (w 0x4d406c80fb00e6 0x18143ce4aff825e 0x2dc57f81d1160f 0x1aea57fc0a5019e)) (q (w 0x299c0e889a101f6 0x158c0c88aff0f1a 0x1fc455984a50b8e 0x29453c80b7019e) (w 0x235428e851295ff 0xe2c22a89450c0a 0x41435a4b0b8882 0xbb2588c1330162))) (q (q (w 0x1b412186b501f6 0x1e540e889a11622 0x2c2c3dc83db02fa 0x2c4625285c70ac6) (w 0x2c6607d81050d75 0x2c6e099824305d9 0x2c4458ec6051131 0x240457f8ab314f2)) (q (w 0x3ec3854aff814a 0x1e5c0e889a114ce 0x12942e385630322 0x64605b80cf1566) (w 0x2354531c38b14c5 0x2c462b189df07b6 0x24943bb8a630edd 0x64458885c7094a))))) (q (q (q (q (w 0x110457f85a50b7e 0x144a0c8c50b014a 0x21742df851d161e 0x12942ba85c70ac6) (w 0x218c429885b13a6 0x29e457d81910ec2 0x36453341918882 0x2dc46a879d03fe)) (q (w 0x144e58e8605019e 0x144c531c6051199 0x170c4224513814a 0x2c2c5314aff8b7e) (w 0x158c57f8513163a 0x2acc2528a790b8e 0x144096451395d6 0x3d4096cb550bd6))) (q (q (w 0xe8c0ff851d01b2 0x216c42e89d30aea 0x170c42985c70ac6 0x218c41a8a79094a) (w 0x11040c885130ec2 0x7fa0c8c50b014a 0x97446a894301b2 0x2522289c0a5119a)) (q (w 0x158c2e9815f008a 0x16cc4b481ef0a26 0x116c466838b029e 0xc7453c80cb0882) (w 0x2bac30280a505fa 0x11653c8b1d0322 0x27bc2a3890104b9 0x16ec2df814f1622)))) (q (q (q (w 0xbf402285a90b4a 0x32c220845b063a 0x11653c80a50322 0x21740a7c5630a8d) (w 0x274c2ba8b550a3a 0x29e4022886310b6 0x644065844108b6 0x98c54c4045814a)) (q (w 0x12d433e87bf11f6 0x45c27d884b0b26 0x13f40d541ef8196 0xc7430281ee8357) (w 0x32c4be41ef814a 0xb7c27281e684bb 0x1af42b1869311ee 0x7fc181885d0d8e))) (q (q (w 0x170c0658441077e 0x1a2131c0eb0572 0x1a607585c30882 0x12840e184fd02c1) (w 0x162c0bc88e882c3 0x18d434986cb03d2 0x176c49886730cda 0x14740b087ab13b2)) (q (w 0xae42e1844110ba 0x586192878701d6 0x146c27784391575 0x290c31b41c38a2a) (w 0x70c0cc81e91206 0x6ac3d589d90bb6 0x1e1c0b085d304f6 0x1a42c989fd064a)))))) (q (q (q (q (q (w 0x219413188530942 0x32c11484410bf2 0xae42e188630166 0x64450981ef106a) (w 0x720b0c0a5008a 0x27f42c582df0502 0x5b454b83170646 0xae4075816104ba)) (q (w 0x284c0f788350b86 0x8a422080450166 0x7605281910196 0x2872022c607136d) (w 0x136426b8213162e 0x1dbc0e5889082c3 0x64600e804482db 0x3c443481fd0c25))) (q (q (w 0x7fc3278b17154a 0x170c0a3838b0a3a 0x130c4f286c311ce 0xf7442c40f18882) (w 0x760c8801d028f 0x253a0c8c323004d 0xc541c58575019e 0x26b444988d50f2e)) (q (w 0x1fac0ee8a79150a 0x2c6a0e1c8bd0ee2 0x7be52a84a503ba 0x27743a9816f0eed) (w 0x14740f78759150a 0x84e0ff80d90716 0x1f8c4b68a270f25 0x33c0b788c284bb)))) (q (q (q (w 0xe2c109876d04ba 0x135445a42138a3a 0x17e4547889b04bb 0x4d43c680b7099a) (w 0x36458c80731342 0x1d9c0ee81ef1132 0x98e492893d111e 0xefc109814f0385)) (q (w 0x84e220845b04c6 0x53c2e383bf1249 0x84c2df81c30ac6 0x2c420e1c44108b6) (w 0x1e5c06784cd04ae 0x235c4d189ab062a 0x77446a857515aa 0x22f43b887eb14aa))) (q (q (w 0xc9428f42138882 0x98e4ee8753099a 0xc441a683290285 0x26aa0a1c8db055e) (w 0x16ac0b7430383ae 0xc0c4ee875304c6 0xae455387790eee 0x110452a87590ebe)) (q (w 0x268a131c5630716 0xd9c4ba84b591be 0x95e12b816e89f7 0x1e4c06784cd064a) (w 0x11b4461857509f6 0x1f8c3b68adb118a 0x98e1c581c304c6 0x170c4208a550ebd))))) (q (q (q (q (w 0xe2c109856304c6 0x277c2e342138386 0x1b32109c213124a 0x2de409980b700a2) (w 0x2772131c4a503ba 0x15d43bc8b550606 0x1474220877703c2 0x7863ac83a30716)) (q (w 0x78227dc4cd0ea5 0x1104131875f0572 0x3641d1838b0386 0x78610985bf03fe) (w 0x230a096c38b0259 0x210407a812d0aea 0x7fc06c81e10eda 0x16fc0e184410746))) (q (q (w 0x1922096c2130a3a 0x2de447b84d501b2 0x12fc05b86e10296 0x110440f8b550a4a) (w 0x26ac37641e18a3a 0x1e3403986bb0022 0x2dc06781350082 0x7ec3e1426383ba)) (q (w 0x2a3c1678ac709ce 0x173407a862512f6 0x1ec436386bd0b96 0x1a5456784cd149a) (w 0xc0c4d1878d062a 0x16fc2208a471136 0xe440ee82b90a3a 0x226413189f303c2)))) (q (q (q (w 0x1f5c052801d127a 0x24f449f888f0ece 0x70c109812d124a 0x4b609b801d014a) (w 0x70e22d814f11a9 0xde20f0c56311a9 0x12d2109c1cf11be 0x174428f4263839e)) (q (w 0x1e740678325061a 0x17ec470846d04c6 0x212c3fa85c30572 0x7405281c311aa) (w 0x27944b78721077e 0x4b4301838b0986 0x58432741c38882 0x147407883a303fe))) (q (q (w 0x25ec05282290b7e 0x279436188e70d7a 0x2d22078c4c30882 0x180c07881e10386) (w 0x142c09b845b077e 0x180c44c40f1825a 0xd64155837682c3 0x72c0b041c384c6)) (q (w 0x28b410c8b3a84c7 0x17d210cc313116a 0xaac46985f31676 0x98c4e642cf855e) (w 0xb7a078c12d01e2 0xbcc1ce812d9092 0x1e5c4bb82b901d6 0x1b1c34981170f0a))))))) (q (q (q (q (q (q (w 0x235a131c6bd11ee 0x1e5c18184b595aa 0x1fac2ba85ab149a 0x110445e88d51622) (w 0x29400e80f10196 0xb9c3df45138ac6 0x394101857511e2 0x165c5aa81e701b2)) (q (w 0x16fc28e83a303fe 0x115435e897b11ee 0x7fe06584410716 0x116c0a782190969) (w 0x12d62fc884a85cf 0xca41b9832f0b16 0xbe01782008653 0xddc12a82930292))) (q (q (w 0x75c19483110086 0x17e42c9884a8293 0x16ec0a48263064a 0x1b1c31286930882) (w 0x5e419182528293 0x164c40182df0502 0x3ac179858b03d2 0x18fc34985c30572)) (q (w 0x1af447b86c70c4a 0x14942d58a4c8403 0x80442688f10f9a 0x115436188e70452) (w 0x98e05280cb0882 0x340f68a750fd5 0x12a417382630292 0x11540ff85130b8e)))) (q (q (q (w 0x110422d83bf0716 0x32c08b801d06ce 0x9320a4c0a501e2 0x7fe10e894907a6) (w 0x22642fc82191135 0xca622d814f05cf 0x8041818acf0f19 0xca441d8a471136)) (q (w 0x294220888f0fae 0x524078801d06ce 0xca634d82188293 0x7a2254cadb118a) (w 0x268c49881990c6a 0x114c18a85210bb6 0x804131859313fa 0xbcc56d8069118a))) (q (q (w 0x12a442085c30572 0x52453c87e310e6 0x741b382290882 0x1a605280f10196) (w 0x8040a4c6031095 0x114c2fd89eb0652 0x3c406580690986 0x741b380a50882)) (q (w 0xf6c06c8ab680d3 0x2a1452a81ef0f2a 0x1dbc3f3816d0fe2 0x29543b740f19176) (w 0x1a451541ef9176 0x133454f87b884c7 0xc0c3ca8695019e 0x210c45d87e7119e))))) (q (q (q (q (w 0x98c0f780f107b6 0x1a400e80a502da 0xf6e30188cc81e3 0x2242078c0f100d2) (w 0x20ea254c8bb14f2 0x1822289c84114f2 0x210c0a788c70966 0x2b3c35e820111ee)) (q (w 0x1f9c46783030f2a 0xd9c220845b1176 0x29413184a9077e 0x98e0788069003a) (w 0x80446783291085 0x98c26184530bf6 0x110403480f10196 0x7600e8367014a))) (q (q (w 0x1f92034c1cf0385 0x2c72078c3a9074e 0x7423f8483127a 0x120c23f893d10a6) (w 0x158c17341c3803a 0x1f52100c93d0b8e 0xafc1718ac70422 0x1c64349872f12f6)) (q (w 0x1aea131c2b90e46 0x1cc03686170152 0x83c10882470cea 0x3c429b42bf8406) (w 0x1a3c3488ab501de 0xc642e582bf05c6 0x99c13c82630bca 0x280407a832f11a6)))) (q (q (q (w 0x5bc3d883770722 0x1a5416780cf099a 0xc0c4d1878d062a 0x144c15c8a471136) (w 0x22642df851d0402 0x158c4ef81dd13e6 0x70c44787670fae 0x110449e85c702da)) (q (w 0x120c240847f014a 0x7600e8485026e 0xf12077c7d111d1 0xea4514416d884e) (w 0xbbc08c41c38422 0xcc419a41198572 0x98e18a81708403 0x3fe07c80ff0dbd))) (q (q (w 0x224a13cc4a50a31 0x2ba215fc7710396 0x33c3cf42e781ca 0xcc650683728633) (w 0xde219ac1c111b6 0x2aa198c1cd0662 0x270c23244a992f6 0x70e07b81c28a27)) (q (w 0x147e0fb896308a5 0x148610483a51451 0xc9a2a3c0651535 0x19ac2544327885e) (w 0x7dc29386eb0dc2 0x1c92254c2b90a3a 0x19439e45cd92ce 0x176e0dc89f48ba3)))))) (q (q (q (q (q (w 0x11a0dcc1b90c75 0xf9c474463b85fe 0x8fc32f829e87cf 0x2bc40924217842e) (w 0x13a40cd844a8cbf 0x3ba366c5bb01ca 0x1c5a077c4e9068a 0x1b1c361862511ce)) (q (w 0xc8619087568e2f 0x115214ac2950779 0x148e4a289fd0a46 0x1c6642084a11075) (w 0x3ba397c67f0249 0x1d5e15c80ef81ea 0x1f364bc83110499 0x1d643eb807b12f1))) (q (q (w 0x2ad42cd80aa8fa3 0x1a2c34788ef0cce 0x1fc615c81f70a3a 0x20240fc2910779) (w 0x1aea040c15d0106 0x20e0098009001e 0x19644fe826d0b25 0x5160a2882c84db)) (q (w 0x26ba32cc7f102a5 0x165450148498aa2 0x213435b81a70df6 0x12940e8851a90d3) (w 0x24fe2df8ad09207 0x4fa4a7c203146d 0x7c4164413f8962 0x148607b85208963)))) (q (q (q (w 0x12e236cc4950db1 0x156431c44b98aa2 0x196e2e1865a8c73 0x46230fc5c30c3d) (w 0xe043b241198b7a 0xc162df83048ecb 0x9d2144c37d0511 0x17040a9427585f2)) (q (w 0xdf6178850682a7 0x232a283c37f0d11 0x153412c46898b82 0x232e241899a84b3) (w 0x922a3c55f0a8d 0xdfc43f402585e2 0x13c624884f090ff 0x193a4b1c1c5141d))) (q (q (w 0x15940ff464f8902 0x3c61bf80f083ff 0x3ba2b2c4850d99 0x16ec3ab40ef8b86) (w 0x1b3617887f08b77 0x9f2225c4850895 0x33c0b7427d841e 0x97e2a8825e82df)) (q (w 0x12a2259c2d30965 0x123c55544a98aa2 0x144e2e185128eaf 0x2aa1a4c54f0691) (w 0x16fc3a640ab83ee 0x2560ce80948e9b 0xc12089c5c30225 0xbc40a943058a9e))))) (q (q (q (q (w 0x22e1c5808a82a7 0x1b322b2c0c50ac9 0x170413e46cd8aa2 0x12ce2f384b284fb) (w 0xc1a055c2f10155 0xe2c22a430780ce 0x157c2ab88d48fe3 0x25de2a6801c8abf)) (q (w 0x4a24bcc5590039 0x2aa4bec1b700c6 0x14da4cdc97b0cce 0x1bdc29b40f181e2) (w 0x26b60d781229357 0xd609a803507b1 0x28a24d7c4f91651 0x3ac2e18a930b66))) (q (q (w 0x1214240876c9387 0x1cd639a866493b3 0x20644efc0cf0f09 0x1e34067882093eb) (w 0xc6618c88329407 0xe6a1aec21d06b9 0x3944844a0d89de 0x279c16642e785ce)) (q (w 0x1a8206fc2bd01be 0x104428346a187fe 0x273c02689489213 0x18e4504404d8ac6) (w 0x18e6232877d088e 0x1e1a4e7c2bb0595 0xe2449c49e78e1e 0x141a1c4c3cf079a)))) (q (q (q (w 0x7c408945078072 0x156c448411383ee 0x44a49cca071132 0x44e16980b30572) (w 0xc02507c32f121d 0x13642834a138876 0xb82283c46508ce 0x8144dd42e181d6)) (q (w 0x19411e4a1d8686 0x3de07b8acc847b 0x267611f899d05a1 0xfc2513c2b90489) (w 0x14740fb825f0b32 0x1fb406680aa84bf 0x1a3c1ff8667156a 0x28de17882b90d16))) (q (q (w 0xb9c31b83ff1235 0xb2a173c0c30c52 0x18d41ff88f71216 0x1a42521c1230c6e) (w 0x3d42c582f307e6 0x3d44eb890e87e7 0x1c0c2ed49d7868a 0x11a219c433054e)) (q (w 0x3ac3aa45db85e2 0x8c3f6470381ea 0x2124375866b0c4a 0xae42a881f70952) (w 0x19fc3f640238416 0x12f21d9c0c30766 0xba4175820301b2 0xecc47b890a8953))))))))) (q (q (q (q (q (q (q (q (w 0xece31480e50c6a 0x18a62cb8a491479 0x292642682f30ef1 0x97a51fca3f0799) (w 0x97e10580230b3a 0x28a416f85b11355 0x270e4e185b51357 0xb42161c6f70585)) (q (w 0x4ec33846f796e2 0x118c546859694c7 0x2a161d188f712f6 0x290a4ebc4e913ad) (w 0x3ac4e14a4381ca 0x162a4e1c20b0746 0x28e41834a5d94ba 0x22642aa88929473))) (q (q (w 0x1845c24a938abe 0x1822552c2a7153f 0x170c4e14aa78b6a 0x97a4e1c5570916) (w 0x146212fc55b0bb6 0xe042304aab89f2 0x174060437f86fe 0x160c1d389208183)) (q (w 0x11861cf86388703 0x7ac0f687d90e25 0x160e0088007001a 0x15b62b6830511a1) (w 0x165c3198285081d 0x4b2142c56d060a 0x11f2096c39d08be 0x2e430d440f81d6)))) (q (q (q (w 0x1a8c330445f818e 0x466075811888fb 0xad61d183f90569 0x25ec11a82d70a71) (w 0xb5e27c8a0c846b 0x118a1fcc2a7105d 0x8c467446188c2 0x25ec15a453991ae)) (q (w 0x16c01442b591ee 0x7f41c780cd00fe 0x1dcc06588a48053 0x254c42f407f8212) (w 0x1fc066c8d90c0a 0x237442388b3105a 0x104c2da896880ff 0x15b60fb855d0716))) (q (q (w 0x18ce46e80cd108d 0x125c27a83d70b8d 0x25bc22c84c3117e 0x22941c58af50dd2) (w 0xf5e44a88d90ab2 0xf5c2b0849b0b8d 0x211c31981111192 0x2344459807f11ba)) (q (w 0x22cc08480cc80ff 0x225424888a4819b 0x11fc27a8475075e 0x22fc24788a48223) (w 0x1fc06687730222 0x2374459884711a2 0xd7c20f83bc80ff 0x33623a85f50be2))))) (q (q (q (q (w 0x28b414c821904dd 0x181c42f811186aa 0xf5e4b3803c86bf 0x14bc46e835f108d) (w 0xe2c1eb87f086bf 0x125c27a80cc87af 0x3341af88be819b 0x14bc46e88b3108e)) (q (w 0x17e446c407f80fe 0x18ce20b847486bf 0x48a31cc1d70a29 0x5ba0bcc1790302) (w 0x269c22941818716 0x123c06581228cc3 0x1fe1af807e8d47 0x2121afc2050cc5))) (q (q (w 0x254c158408587fa 0x1f1c16f43fd9152 0xae405c80c706be 0x263c2f2466385e6) (w 0xc9406784cd0596 0x20be2de8bac8fb3 0x18f44b789c11429 0x2b3a490c4830882)) (q (w 0x255a18fc0cf063e 0x156c296498f89fa 0x269e36083ba8a5b 0x6de0db81a30e61) (w 0x6dc3d581a10e79 0x17ae1c585ea836f 0x1fb2398c38b0079 0x16a42d2887190e2)))) (q (q (q (w 0x287c25d88048b53 0x12542798b28941b 0xdb6030836c942b 0x24fa55bc4f316dd) (w 0x11042418731128e 0x1ce403c8820958f 0x12c619184b0959b 0x2154567c6051151)) (q (w 0x181429e885495a3 0x171c45488ab15d3 0x1294301889e95e3 0x22a42fc88a915e2) (w 0xff61fe870495e3 0x228c24384bd1141 0x137410180d915e2 0x4043d98109113a))) (q (q (w 0xa6411244bd87fa 0x2bc445581cb145a 0x222c1fe8855020a 0x1ab214cc4bd0bf6) (w 0x25cc52a83770482 0x2bc41728299113e 0x1bfa120c85507fa 0x90442a88a90626)) (q (w 0x12a2120c8a90c0a 0x1da42458299953a 0x181442a83550482 0xdca172c8a91142) (w 0x12f60eb83fd91be 0x22a43c7860510aa 0x17cc26a85910766 0x23c3b487db0bea)))))) (q (q (q (q (q (w 0xece12089010f66 0x122c1d9835515a1 0x201c41182410ed2 0xefc17288a3029e) (w 0x2d22172c45b1142 0x2ba445443b38482 0x228c22d83bf0766 0x201c10c89d48767)) (q (w 0xba2356c52f113e 0x18a43d9820306c2 0x1ab403382ff08d2 0x227c1d983a31046) (w 0x2284120876905ca 0x158c0af42e58e0a 0xece2fe885482bf 0x1822234c2b914b9))) (q (q (w 0x18d41ff88f71236 0x122c06189ad0c6e 0x1104518462985fa 0x1ab608b89d9099a) (w 0x246e2b685b10fe1 0x1c2252ec6050fe9 0x3400380111312 0x4452e86de9313)) (q (w 0x1b7a52ec00d000e 0x344274ad18c0a 0xe841e2484f83da 0x4321e2c40b0743) (w 0x2fc3de410d89a2 0x58c04f818e8817 0x4bc06b813306e6 0x443ac8a5d038a)))) (q (q (q (w 0x140c04b409f800e 0x96c006818f0326 0x63c0b18372831f 0x127c09780d7013e) (w 0x29743d181c5065e 0x244c00680110e0e 0x1d6204fc759000e 0x11e20c9ca5d0de6)) (q (w 0x35c0b18193031a 0x1f8a0b1c0070022 0x1c1c3d185fb16fe 0x1c489800d0022) (w 0x63c1ad87f90eb2 0x1e8c0e2870702c6 0x343ac891314ba 0x127c003801101ae))) (q (q (w 0x1c00887590e0e 0x127c5b240d7801a 0x29743d1870701ae 0x3400387591226) (w 0xacc2c140d78022 0x1f1406b809b02c7 0x29743ac809f02a6 0x14411883cc813f)) (q (w 0x154c218849f0266 0x1d643ba86bb0fea 0x35e008800d000e 0x4406b81630e25) (w 0x29743ac800d000e 0x58e36687e681af 0x1a3c50c80d70d4a 0x29743d181c5013e))))) (q (q (q (q (w 0x244c00680110e0e 0x4436d8759000e 0xb7a04fc00d000e 0x82c15c85c102c6) (w 0x1fd42ba802281af 0x1c00886a50d6a 0x159c3e84163801a 0xa1c3f3418d877e)) (q (w 0x1fd42618553085a 0x29543e687e300a2 0x29743ac826103da 0x34003818d0d76) (w 0x152c00e418f8022 0x63e3f7818f0327 0x27c0c785db02c5 0x176c06b409f8fb6))) (q (q (w 0x3400380110d4a 0x1fd206bc0f5031e 0x7743f181638c06 0x1c4a0c7c75914ba) (w 0x4402880771536 0x1d92118c00d000e 0x2a6c265805b00a6 0x2dc38987f108b2)) (q (w 0x8c412381350566 0x1cc437486af12de 0x1fd435a85750716 0x58c3f18a550a96) (w 0x7ac0c686bb031e 0x127c52e87ef03da 0x1c04f80d70e0e 0x14e3ac800d0022)))) (q (q (q (w 0x1ad401185750e01 0x4402986a50bb6 0x4436d800d000e 0xeea029c00d000e) (w 0x97c3fa405b882e 0x1c008818d0d4a 0x11d204fc5c1001a 0x77427a827900b6)) (q (w 0x123424187e30e0e 0x1f6c35a809f0d76 0x44029847f014e 0x29743ac800d000e) (w 0x261405340538a5e 0x1f24029805b94ba 0x13d456387de80a7 0x1fd40a6857509aa))) (q (q (w 0x29b437d86b50fb6 0x14bc00680070022 0x29542a580530812 0x14e0b187e30eb2) (w 0x1ad42ba80230f91 0x6343fa86a50d4e 0x4402d80530fae 0x58c3f1800d000e)) (q (w 0x16e065891a80a7 0xae433e899b0d05 0x29e30681e6813f 0xc4c06bc5f90ff1) (w 0x1a940f680230e12 0x1c2c2ba8a790d4e 0x1f8c25085c70ac2 0x3400380110c06))))))) (q (q (q (q (q (q (w 0xe8c2f541638f92 0x11fc24b87df0fb6 0x14742b480670b8e 0x1ad435d852f00a6) (w 0x8a400680070022 0x63e30c884e831b 0xf3a02dc49100b5 0x4d4028823f0b3e)) (q (w 0x19ac0fb891b016e 0x16c3ac86af0dd6 0x15d439286e912de 0x1f8c047838b0ab2) (w 0xd7c27041eb8c06 0xc5c06880bf06f2 0x26c416684b1062a 0x120c38389890572))) (q (q (w 0x75c02d875903d6 0x18944b789810efe 0x1bac37488e70cd6 0x171438881f70e4a) (w 0x1fac3ed838b031e 0x1fbc3e9808f031a 0x15d40b186bb0ab2 0x4435a86030fc6)) (q (w 0x1b6a0c6c00d000e 0x158c38580530922 0x1c008847f0b8e 0xf5c385418f801a) (w 0x11040528a750196 0x1c35d81ed08b6 0x35a0f5c011001a 0x116425f851509ea)))) (q (q (q (w 0x1ba43bf896f03ae 0x32c28e873102de 0x171c2b187110e16 0x15640f58707092e) (w 0x63c3ed838b0aea 0x58c35d86030fc6 0x35e008800d000e 0x14c52a85630fd5)) (q (w 0x6343e280d70eb2 0x4435a86030fc6 0x27f206bc00d000e 0x58e0fb805b12c2) (w 0x2b420c6c4010a29 0x34003801101ae 0x3624b8474800f 0x35e1c3801189ea))) (q (q (w 0xe0a0c7ca590e11 0xae45c041eb80ce 0x8c60d286a283db 0xfa406b86030fc1) (w 0x1bec00383e307de 0x3140ca40d78bf2 0x75c0ef80150e26 0xfcc00a41958332)) (q (w 0x1c4212dc3030e22 0x1a9435386b502c6 0x1b6c242870904b6 0x88a0b1c6950f5e) (w 0x58c0418a790ac2 0xe1c2fa814d065e 0x180c3f086051576 0x35c57c85f90df6))))) (q (q (q (q (w 0x1c1f783e307d2 0x1bec3028abb116a 0xfbc1f183e90bf2 0x19220b1c70d000e) (w 0x1c443858259128e 0x171c36d8561090a 0x29e425086b50d4a 0x13f43d780e509aa)) (q (w 0x1f842fc86fb02c6 0x35c57c870d0c06 0x1c1f783e307d2 0x242c2f082ca8447) (w 0xffc4a288f708a6 0x19c09286370c6a 0x32c220848b011e 0xe2c266825684b7))) (q (q (w 0xc5412fc5750ab2 0xc0c4d186b5002a 0x1354065825b0d4a 0x1aec2458441032a) (w 0x1ebc07286db0446 0x17e437d816309fa 0x2aec30187e10e1a 0xfa406b8af90c0a)) (q (w 0x1c4400383ef07c6 0x1fc405b8b7882c7 0x1ba429e896f022a 0x152c11487250ad2) (w 0xe2c1df869514aa 0x13340678256832b 0x1a44d18015062a 0x120c1c581950d4a)))) (q (q (q (w 0x110452a854b03ba 0x1ad42ba87110db6 0x180c3f086051576 0x2be42fc86fb02c6) (w 0xfbc1f183e901ae 0x257c3844015800e 0x1a94353870b0046 0x540418a790ac2)) (q (w 0x295435a87110aea 0x1bec3f0816303ba 0x18142fc86031576 0x1c1f783e307d2) (w 0xe7c2068622802b 0x35e17f81ea8107 0x2b9a0b1c4ed0d81 0x183a0cac5ad0b56))) (q (q (w 0x2400a41eb8172 0xe1400980098736 0x146c27782238872 0x95e2508515098a) (w 0x121422080a70b25 0x12140658a42814f 0x986192831e84b7 0x37a18fc4410906)) (q (w 0x37e05c863b03ee 0x2514477879b08a1 0x15c2df82b48707 0x14741f842b580be) (w 0x82c51d43858416 0x28e21f1c0eb07af 0xab446f43e98572 0x82c1d189aa855b)))))) (q (q (q (q (q (w 0x19c58143ef8b86 0x19c5118a3c87e3 0x10261da8a8287e7 0xb42206c51d0825) (w 0xd7a270c0c3064a 0x104443f4503862e 0x10360fb840c8b07 0x2b7a2cfc4ed08f1)) (q (w 0x16d452645c58926 0xfec14445af8b5e 0x1164056805500ce 0x48c060812902ba) (w 0x31431e864b12de 0x125c4fd80cc815b 0x11ea060c61909ea 0x10044cf40cd81fa))) (q (q (w 0x118a1fdc4b70832 0x3ac47b823909ca 0x1066302881a8473 0x118e21d8437133d) (w 0x222272c57f16cd 0x25c2044c3e509a2 0x146a1f2c50b0c0a 0x208a2f5c1db08c6)) (q (w 0x2c8c354460d814a 0x20641e785c301ea 0x109c29e80650906 0x208c410856913ee) (w 0x206c4b882570a36 0x18343fd84a50a16 0x17ac39c8ad30a96 0x209441984a514aa)))) (q (q (q (w 0x1a4432a8094879f 0x82c1c282d903e6 0x55c41085611056 0x6742a5882d103a) (w 0x17ca0abc0f50b86 0x55c40c41f394fe 0x206c0f9832f06aa 0x20c42ba82a70c0a)) (q (w 0x26c04782291052 0x24720abc3f50f06 0x179440d82d9862a 0x6544b787210c0a) (w 0x11043e4848313ca 0x1241cc43858aea 0x2b342b083d90146 0x1ce441883851042))) (q (q (w 0x20a4252854b02ae 0x12625285c7104a 0x1fec52a854b0149 0x101420388230092) (w 0x12fc1fd850f09a2 0x1e9c4cf8825079e 0x13f427784f509f2 0x208a024c4d51066)) (q (w 0x133441140a3850e 0x20c42fc804882af 0x1240a584188093 0x158421f42879062) (w 0x17c42fa841b15ae 0x100436a84a50b8e 0x12441883e504f2 0x14ec5344399850e))))) (q (q (q (q (w 0x20a40a685f1070a 0x12942e3854b1046 0xe6421e8821086e 0xa1c25f83e504f2) (w 0x20c436a80491062 0xa1e0698a668093 0x7e60fc80c915e5 0x145428d84ed08c5)) (q (w 0x2adc268899e870b 0xe160ea8385099e 0x1b520abc1570f05 0x12fc0ab863909ea) (w 0x18cc21f41579062 0x2a1c28c863909a2 0xe161df81d7070a 0x10c428c81df0e71))) (q (q (w 0x12fc0514399884e 0xf3e0ef85150147 0x13bc23180a30a35 0x249a051c1df079e) (w 0x146a1e7c4310342 0x28c21383990e2a 0x1e0c0eb83cf0e72 0x1a543d380e514f6)) (q (w 0x124441885590ba6 0x19c04788290716 0x208c22080490eba 0xf1a051c8310832) (w 0xe140ab839913ba 0x34302839d1036 0x19c051882509ea 0x1243ae84911062)))) (q (q (q (w 0x28e41488230716 0x28e0518afd0ff5 0x11d41d683af0299 0x2c820abc49509ea) (w 0x208405184750d82 0x28e24b8a6109ea 0x1e9c41582c304e9 0x17d434a811d065e)) (q (w 0x206427a80490eba 0x20a4530857f0182 0x28e0518a790ff6 0x29e4052854f1041) (w 0x1a9a13ac8291046 0x183441242c394f2 0x15644144385892e 0x28c13a88248733))) (q (q (w 0x9d65328afd1056 0x9d41c283991061 0x180c41342758d4e 0x9d64188275070b) (w 0xe6626d8481169d 0xeb62ba854d0079 0xebe2f9881f06e1 0x9d441082c30709)) (q (w 0x3ac259881884eb 0x9d613a8830878f 0xddc30181d7104d 0xd642f982911062) (w 0x2a3c30189c68523 0x208c52d88270986 0x20941b3875d078e 0x1e9c1b6873887b3)))))))) (q (q (q (q (q (q (q (w 0x75c4c787fb123a 0x1b4c31f83d90606 0x237c41182751006 0xf1c52d87c90522) (w 0xf661b388250eba 0x74c41384330e71 0x15fc2ba855b03ae 0x28b441883730ff6)) (q (w 0x20ac40c83550d36 0x20a413a85bf0b86 0xf1c3e4829111be 0x187c30d43e586ce) (w 0xbdc47d820907be 0x18dc31a88fd03f2 0x6841b680610ab6 0x1fec14e87391062))) (q (q (w 0x10c4ac84e709c6 0xcbc1a787a70606 0x17d44ab88271032 0xf6426a8151116a) (w 0x1d7452d83c707ca 0x9d41b3882d103a 0xa4446f88231052 0x19da0a8c7c9104a)) (q (w 0x84a0a8c1510092 0xe120fcc1cf10f2 0x54641881510146 0x19da109c49b1279) (w 0x277411040a38146 0x296c3d384cd0882 0x1e0c13a86951046 0x1d74051882502a2)))) (q (q (q (w 0x1243ae83c70092 0x28c4128367104e 0x8b2024c8310c06 0x1b52051c8eb055a) (w 0x128411940498092 0x126024883082a3 0x8861838a211221 0xd72116c41711e9)) (q (w 0xec58f427384e6 0x62e21e818a8077 0x27fa13ac10b05d9 0x354044429183be) (w 0x1fc2002c1d1000a 0x25141c585750d66 0x31c0f5408991de 0xab6081891e83d7))) (q (q (w 0x2ddc23d83d50d89 0xd3e506812485ef 0xd763b580c30f21 0xa142c52f0509) (w 0xe2b184a7093e 0x184a1c2c01f0729 0xa2206dc0db01c2 0x38622a845307ee)) (q (w 0x1c02144c5b10825 0x1c3fa43c7802a 0xf561528ad8800f 0x22dc1ecc44104c1) (w 0xd2a1f2c8a90f3a 0x2ada1fdc3ab08fa 0x30c3d0440583be 0xb741a582de880f))))) (q (q (q (q (w 0x21613880848697 0x8a138c35112d5 0xbe44e1402385e2 0x10ce24d894c8833) (w 0x3da22ac2f11439 0xbec18d40f78b86 0xc6e2df838085f7 0x35a02dc2ff00b5)) (q (w 0x41432b40d78922 0xfee01f83fa8703 0xc1a055c2b90155 0xbc42a0430785f2) (w 0x11f6178853888c7 0x11a2207c2f3081d 0x155c1f8446985e6 0xe0e1c5838287e3))) (q (q (w 0x1df2206c5510819 0x154c2c044e386fe 0x14e62e086588a1f 0x8d2173c2fd05cd) (w 0x155c1f742358b82 0xee2e0803a87df 0x26aa1a7c117069d 0x314356453b8b7e)) (q (w 0xf3e03183ce818b 0x88215ac0670569 0x6740404221890a 0x44e17881128103) (w 0x2a5a096c45d0259 0xdfc230445d890a 0x15bc0a2884686ff 0x117416f41458ae2)))) (q (q (q (w 0x16bc13044618572 0x155e1f084d28a83 0x2ea0c7c387031d 0xe1e094812701ce) (w 0x15c30d80bb072d 0xb2a02fc38700be 0x8da05dc2b905e6 0xc9448c43878cf6)) (q (w 0x15c62678b62872f 0x27c00f801b0825 0x82c01289b10476 0x6e0fb851d0572) (w 0x1194208828106c5 0x23dc0f3858b05be 0x3ac2e182b911f6 0x1304105858286c7))) (q (q (w 0xb7c0f384650996 0x23ec47b845301ee 0x110431b8635128a 0xae407585c3090a) (w 0xa843d644138196 0x1a1434f889112de 0x8ac20889fd0756 0xb7c0f384650416)) (q (w 0x110443388fb11ee 0x17440982b90b86 0x3ac44a8413024a 0x196a1d5c4850196) (w 0x1fb4070822b08ba 0xeac33e86bd13fa 0x104c409812500ba 0x219c44a82b90196)))))) (q (q (q (q (q (w 0x3ac2e184850882 0x79c2c1846481c3 0x20821d5c0eb0b86 0x13641fd441181c2) (w 0x3ac2e181e708ca 0x114c065882087f7 0xfec2c0c6cb128a 0x223c26184850882)) (q (w 0x1214220858087f7 0x722c0c88f0986 0x22542c081e70a62 0xfec40284850882) (w 0x3ac16e82df0822 0x984410401d8b86 0x11043eb83030f1a 0x214454c889a83cf))) (q (q (w 0xfee19782d30672 0xfec42981e70de9 0xb742088805003a 0x7607584850b86) (w 0x7600e82b91041 0x32602e80c90249 0x226c34a8b1d10a5 0x63455c43fb948e)) (q (w 0x14e446a441189ee 0x14c642588cd102a 0xae416e8ab10595 0xbb429f82248b03) (w 0x492027c473009e 0x14fe031836f1436 0x160e220892f0c11 0x2bf22f5c9a708e9)))) (q (q (q (w 0x120c3f8460d892e 0x32c3f8461b8882 0xee62ae83b88c3f 0x21b2311c1011469) (w 0x4cc01a8473083a 0x10f403c82790a36 0xd60a884a503b6 0x146c25b85570a11)) (q (w 0xa5a03cc4a504f2 0x31c05542978b62 0x199c34583ff0fda 0xfa2055c68f156a) (w 0x241c06b43e98916 0x28ba20ec4410c12 0x16c2b686c70b66 0x16e24880cb03ee))) (q (q (w 0x11ce4b285b312d1 0x13a0c5c4a10315 0x13e23d887d04aa 0x1182087c10f12a1) (w 0x11862df80eb0416 0x1894092822b13f9 0x23a428986d30c7e 0x170c22080eb0196)) (q (w 0xe4c04f422b8572 0x14261aa81f2896f 0x112a2abc2ff1461 0x91a225c0cb01ca) (w 0x12740c14227844e 0x18ec02d4183820e 0x16c44f242478452 0x192658b84cb0c67))))) (q (q (q (q (w 0x265232ac2471049 0x12440d465783b2 0x81c29a40498c0a 0x12441845358b0a) (w 0x142605185088093 0xfac0a645858606 0x1a4c33583868cb3 0x195444e4387840a)) (q (w 0x162c075845c8cab 0xd5c46f445d85e6 0x10b42ba85a086af 0x22da216c815101a) (w 0x17ec47045a18c06 0x4244a989ea8cb7 0xd5416346778b42 0x19ee2538898858f))) (q (q (w 0xebc1de81cf0659 0x17d432b842103e6 0xb7c19780d90be6 0x170410586cd0a62) (w 0x235442582b90bb6 0x158440a82c70092 0x72c45488cd0a96 0xebe44c867b0b8e)) (q (w 0xcbc3ce8a371375 0xa741bc8371039e 0x82c00d837d062a 0x233440a85db11aa) (w 0x171c0e5854b0ac2 0x19ec1d788e10b7a 0x2a2a1b8c8991096 0x3e41e3406f80de)))) (q (q (q (w 0xdc4024406f80de 0xde62fd88c286e3 0xef61d788e103ba 0x8942b08a5506f1) (w 0x93c17582ed06a2 0xef40d383af11c2 0x93e33d83711132 0x1a04137832f0125)) (q (w 0x1d3c0fb82d10d72 0x29e401a881502a2 0x133446188f30586 0x2dc45485fb0882) (w 0x1d43ce8135064a 0x22dc1e384e90d6e 0x40408480fb0f7e 0x45c09b824f01b2))) (q (q (w 0x23842e488cd11b2 0x22641de81a7075e 0x1d6024867b06e2 0x3640728a350f7d) (w 0x22a424283e48203 0x69e22d87770572 0x159413783530f7d 0x212c0a888a90d72)) (q (w 0x1ddc024879d034e 0x226453c82c300ea 0x32c242865e849f 0xa74080806103ee) (w 0x1d3c466854b1152 0x12405185c711d6 0xb0c03a8777000e 0x226453c88150942))))))) (q (q (q (q (w 0xde6267839a86e3 0x13545958515021a 0x1214077822b0f7e 0xdc442588a90572) (w 0x1d43bb8049049e 0x29e440a84a10586 0x2ca41cd410d9132 0x93e26884cf05ae)) (q (w 0x212c1aa81511681 0x238412b824f034e 0xb0c0248075021a 0x43644c8a790942) (w 0x13b428c83d10b8d 0x1afa0d3c4a11512 0x4e409e85870ec6 0x192c2cd81590276))) (q (q (w 0x1a0c342897b11ce 0x13840cd8aaf0cfa 0x1efc45485c9064a 0x69c1cd83f50822) (w 0x23642dc851d0aa2 0x285425082c31106 0x29e440a88cd03ee 0x12fc061815711c2)) (q (w 0x146c27683c28273 0xde209dca150a2a 0x4ec09c879d09a2 0x22dc50a815111aa) (w 0x226402484a1021a 0x1032086c0750eee 0x4e615c87ed096e 0x2ac57b89350f7d)))) (q (q (q (w 0xbcc15c85c10416 0x4ec5a1884a8277 0xaa20d3c52f102a 0x69c32d424f80c2) (w 0x69c11988d4834f 0x2a3a0d3c8cd0426 0x16fc1a9835509be 0x130c46a826f0196)) (q (w 0x158435c81011152 0x69c45b84890b8e 0x1104261851e84df 0xae445488cd0196) (w 0x205431d826f1096 0x1ddc0d388b70912 0x3ac2c041a7927a 0x196a137c2f30b86))) (q (q (w 0xaa6137884b0652 0x1e740d881010189 0x1c137884b0146 0x114c36386250d26) (w 0x22dc22088c30986 0x6e43a788a90196 0x189415488150c76 0x114c36386930c7e)) (w 0x22a406584410986 0x69c23f849b116e 0x62c8c30eee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(1,1040450822276956313),(2,8301958157964865118341),(3,163),(4,981897982155833478),(5,10470203527),(6,123709958054086),(7,119860593524871),(8,140202833797318),(9,119860593524883),(10,80273342496881),(13,2576123542325499870564838168502313),(14,767583273858032816276157947929),(17,3984960646211910934569),(18,89767428043307229095829545),(19,311992928795602618697113722910),(20,126034243265919892595023877),(22,972865490711134341),(23,8560081978304991903909),(26,123708548259985),(29,7261870192367526728186649626689543),(30,13134568226422474448964),(32,972865490711117959),(33,8301904124666082246813),(34,1835073),(35,11274756136),(36,52),(37,972869339471618183),(38,8523359642337515217047),(39,576947463891392543557047091350),(41,10939588632),(45,30528513220555479965835289),(47,67962460577095985751341483566418886681),(52,9408708765239559299225),(53,7969714099905612619911),(55,65289410570970968496464004),(58,106113140654152),(60,628941549930469802781548183705),(63,7181353014),(64,386578382959305066761281567924922548912145),(65,56831149707673279064043743775665193015),(66,1207024624592855044),(67,8301958157414907936913),(68,1032476148755788941818222682132),(69,31133566511758590756855849),(70,65289927264465812232282259),(71,15099961385),(72,389300641935207681905832873525591345864708),(73,4683300787035300457974142303325778930267488273),(74,389300641935232441916208542080267184160785),(76,12886278184),(79,93393320049403090404974596),(81,7121267460254876278929),(82,761165517469425716),(83,26297272838395678129823769),(85,6308084432911205518516986419945497),(86,583941158852477301426317558196533496881177),(87,130869245464505973024653331),(88,972865490711109768),(89,1491011),(93,11363464595622852763668),(94,124824616379946375282081811),(96,140202833797303),(98,67707262358819564237488181),(100,693273021504043192436775895045),(102,972895730300821651),(107,84627943648308485461057558),(109,14647012049144898576388),(111,3407694903900994281742657531355155),(112,4056697347989499991146586102374425),(119,314463369556634417250026536991),(120,3991994021428548795083833469492981830307168260),(123,93694961005834405560000519),(127,7084265880767993774144),(134,1013416029768777800),(135,1013428677844066463),(136,140203169161399),(137,421967749017621098016838501415330152333316),(140,93696436884977388666396697),(142,1040449724912943272),(149,7969754636150751002757),(150,6288121451129217603842244748959794),(152,93393873249063318258499606),(155,548888),(156,255046176605932330365764313108),(157,42373503561587687445540167420075122713),(159,10404391531424638009371),(161,869287647687991453),(162,1878101108091347026),(163,15033958464),(164,12214607926),(165,1013431976714576025),(166,140203169398990),(167,1040449175090028713),(168,15503990985),(169,11437445230550093045801),(171,140202833797321),(175,1040432130579267720),(176,13422567496),(177,1013430327178879111),(178,127005875314838),(179,8597155634077945364633),(180,68009198575744950455140498),(181,139654017433777),(182,99139628415845147576156228),(183,279805884676489624872364187677),(188,693275137234939515924220420116),(190,255041945365640245854876196893),(192,279805884676489624872699731997),(193,968384431541919879),(194,215420307399721715249061290004),(195,7969961814377993674887),(196,140201759989950),(197,1148541613527785617),(198,8302034751047857709216),(199,534855082711522775972787028022),(200,311992928795602618697717702686),(201,1049431629024125013),(202,304565894498710824090293936201),(203,77077507502610097900871830),(213,9408852908468805558429),(218,1032478869355378394698168442901),(219,864777999537676313),(220,693275741697817789794676277265),(223,725166955476254736),(225,255042247670922653255986462727),(229,13490266265),(240,128104446951526),(241,99135754568056224505602065),(242,8486475169636828758163),(243,347125402853698500157428658264492449660978),(244,84628017489329076144701465),(245,14499438108649850052614),(246,93696104730988573517619222),(247,127550060494872),(249,9408708776784834068624),(252,9408708769087849996441),(255,8523373153686153199785),(256,14905446628856175190060),(262,732891939128536606404528775175),(265,14430052521),(266,10847144907794660253702),(267,3300664114626761056438986344254592105171714054),(268,1148544361770180777),(272,1866197110795156478848429577150484),(273,1013429776953229513),(274,1035923583082487942),(275,569507430690105025281710424198),(277,1906764406487444022121958300000281),(278,1148536666665394383),(280,693275741587137331949891428374),(281,15503917257),(282,8376907544552654404374835960995895),(284,8377209640305302768533059932708889),(286,732891938021731965830582026257),(288,12282175572),(290,93091014622876103306788905),(291,3726625148993387438105),(293,1013431426018943123),(295,18611342034880665558619433561084862473),(297,311992928795602618697247981598),(299,1148541614803198112),(300,13134590743870720876585),(301,1906761930001980204349307515822105),(302,140200686051423),(303,279804977391716499806191067156),(304,26599504347340331794448413),(305,8117288054694178029629),(306,869299743725289634),(308,2109598406346506581414622848909320),(310,7870337527507329603326250598998020),(311,6288309606532791772025838203248660),(312,869295345141883030),(313,77077544220450713630974114),(314,118209782268051),(315,102762421346446116274118676),(316,1013431975908999321),(317,8302030241949530955840),(318,886458763716739079472035536943),(319,13503521126143398363185),(321,93696104703966975552249871),(322,487305287043602413890328299680920874065986),(323,1013396238090027155),(324,2109620687755429137334343177633812),(325,128452426897000134244352014),(326,869295345141809302),(327,127558852329543),(328,68009752068145200797679752),(330,131407076245671),(331,15827752322189144653844),(332,631406850763947892354910445641),(333,16040902799),(335,14610330271413866733609),(336,14610298739071461736514),(337,105556404936721),(338,79169199677481),(342,7969961819875954598024),(344,12885827668),(346,68623504908040331697814292930874253321),(351,1035920829873455128),(353,15101141049),(355,9408812361226537730201),(359,9408875411620918272162),(363,1148541615004549232),(364,9408708761391134285885),(365,93696104726487173115076646),(368,819741999438700567),(370,100611153100873),(371,2393557092557860819271238910451737),(378,869299743725125656),(379,8597218685024631701641),(381,93091014645392451370721300),(384,119860593524820),(385,9408852893622244491421),(386,13208364209366677250121),(387,693273021577906737622934560788),(389,1270082716897075218),(390,7707583075871918369900481097465876),(392,869296994543542434),(393,140200686051494),(396,1144000075715485717),(397,108203030288100962368938063),(399,26297272851904277854437405),(400,419245489656327940694835022077740082954246),(403,812120101421584147895967621137),(404,140200686051497),(406,12685009052),(408,8301904131262816469151),(410,7121289982101438062749),(420,59489605696771159777096836939048624165),(421,51513548157273642612160143723340152838),(422,869299742987010207),(423,5679569915818379353270398910382100),(427,7121303503895436451997),(430,7895909108658213396501),(431,2150098843603716459575852614696964),(433,309052973742349010508345654354163145391420541845733401),(434,15033761832),(437,2150098843603716468584700197396484),(438,693273020434064476669653205009),(439,812122821762932697843544301585),(445,15089819494550180372486),(446,38387195256937462955900969),(447,3969998171224803875597914686913573309043097604),(448,7969961814378463568007),(449,1032473428561973812063675949092),(450,11953868503918762827785),(451,8782575543664582236356120462827556),(452,245448422574926069058715598029328151317532899547348996),(458,11953868503918762827780),(459,11363446580124630360089),(460,38386973855493776128262164),(461,119860593524848),(464,812120101642945080629511397444),(469,3813571725621793616136866401730003971386580998),(470,1603343596663906372),(472,972895730502393991),(473,12885942356),(475,419245489656327940694835022079388746301444),(476,732891031327367257607949852680),(477,1035941177416278150),(482,59489605733910268203474826212166672452),(483,9798992004),(485,125732122559045669837373448),(487,18777455028960228797934673253017763857),(490,105562780344361),(491,767558491468895913001538101270),(492,26599578147827425514766365),(493,819297),(494,12885696576),(495,15053020595190753755202),(497,6287839162114339021945870062264345),(498,64683287237985198762532914),(499,19608019702233996569353259602680119304),(500,1764750391690421847569785285713940),(502,1387141124581662756),(503,2089306092919866334079714331009046),(504,732891635790277066021579030553),(505,16783288479585856895087536728673820694),(508,732894659248524227467590967313),(509,123708481200200),(510,7121298992049471881373),(511,3416373),(514,8302007728900203356305),(515,693273020434118518765669982216),(516,1040455223477985487),(517,14647097636781151133702),(519,693273021577825671729526317081),(520,8302007728900068868255),(521,46691283502790416278717518536828592153),(522,267898914757487425874477988433085196714621089008336926),(524,3800421132487614603289),(526,2089306092920309132497576909807638),(529,14020074990705310277692),(530,1906761930002459846718472539512863),(534,911174647857215820659654262824),(537,127008023060630),(549,2393557092255555536858890199359513),(551,139653412692070),(554,93696437024583479422476329),(558,160630891486083492514140404995917533618196),(559,15089733919008555704326),(560,1182079708474409180565062106234448201705005076),(561,257522055762161382530610438152),(564,26296424243129542303227924),(566,140203236122793),(569,17282012686477014779928353361143037972),(574,76775275615315789355589673),(588,8302025743298779947161),(593,8301940157310452310151),(596,470472527085176068175894863945),(599,12544213862120780636180),(600,11363446580124630491177),(601,9408663684156731105303),(602,12214853686),(604,13134545706772720951337),(605,900803498021822473),(606,8301904132362663641245),(610,1013430876934627488),(624,11363446580123690835993),(625,8052963399303364421297108674592772),(626,1148541612789588079),(629,8264848494286016135264),(632,1032472521277227706945060118553),(637,702645110995329048),(641,17613609734229285804612571495567343620),(643,3813588059175547798050338205386086438236397572),(644,77076142267896163432923293),(647,2576145825245727513674255190638600),(649,1906764406487333341657515841339414),(651,8302034753246813757597),(656,1785067471473855432441669295087623),(657,567642165431866175188881030437783216529428),(662,107598567396306944564469796),(665,119860593524836),(666,886400735609443500039457857577),(668,2109625644956379683443027552411689),(669,17282053251296826103403107055718154262),(670,1148546013587841207),(671,18777455028960228797934669954281537553),(672,32644244139403012659912733),(675,99136086568917154631327761),(683,15287907014046245498747372174068334612),(687,126450884223017),(694,2048766032816022954160487756275732),(696,8302034752697594519705),(697,12544240883718544859209),(699,107598567378292548068548676),(704,51513832296716631340138303832023285780),(705,255042247670936173401589596180),(706,77077322904561123455139997),(707,314470321470415540720478142508),(709,11437373172956055117849),(710,28317776302989068642133190450579977017154502541316),(713,11363577188362450542617),(714,9371635123209427206198),(715,13208332683068834390054),(719,1013430327178879126),(720,14362091606),(721,68010268689595098101022876),(724,2413874169318832227103067928297492),(727,3984893083421273120797),(731,15643388478538002350130),(733,314463369556634417250026561567),(738,693275741144415467583859531798),(742,103064911087296949554421801),(743,255043456596755788029891911700),(744,7084198282787278888969),(745,140203236532431),(746,9371914347487110922366),(749,92362802389045),(757,8486502191785355886792),(768,107598235323386772274618404),(772,103366958002694580072947734),(773,1751936540138848260),(774,127008694263977),(775,1769950938648330244),(776,1013428125940646041),(777,1787965337157812228),(778,124824616366432827151122451),(779,1823994134176776196),(780,15571099863),(781,12544240881519320178708),(782,9924825742699498405954),(783,841829755338013664344149499929),(784,849259511784278145045908594756),(785,106115154305177),(786,3547445),(787,124825944559043676800860182),(788,255041944922882352690147565590),(791,1751958533056086060),(792,262474118076930293647676858374),(793,102762421355453315730284617),(796,8302034753247350628509),(797,92362802372633),(798,3514649),(799,3547417),(802,3318043),(803,3416349),(804,881516070503235678486194135113),(805,3514653),(806,3547421),(807,255046177048825345263880806473),(810,7895661374393951789081),(812,140203169399003),(815,17281748935912820717339922856696512520),(816,6896781864114308599323804630949908),(817,4427119891651573693960647503465179189317148693),(819,3481897),(821,3547433),(822,15385134061506068627506),(823,15532708014095745040434),(824,1783483730447679532),(825,15938536383717355175986),(826,1819512527466643500),(827,869295343664898134),(828,15790962431127678763058),(831,2531609),(835,943342954769967026144683524116),(836,108202919607636518030991401),(838,3449143),(841,3547447),(842,140202833617055),(844,1318510146938183532983522861252628),(848,1032474637598514405937420509204),(849,693275741587137331949958537238),(851,15100870713),(855,3514697),(859,7969898751339095335045),(860,106115154436256),(868,963870386419851397),(870,93997782959226897801060393),(872,1144014369366417449),(875,100062269481001),(876,1040455223679312073),(879,864771401797632064),(881,127006345191599),(882,869298093048455313),(883,103366958043227526810714191),(886,139651399426120),(888,3449191),(890,17047289928),(891,13171245515396144726036),(893,1143994578694602878),(894,963880278937100359),(895,17046577236),(897,711652309847171095),(898,2080852),(903,1013398437381013534),(907,844307751627136604152753627156),(908,977381181140566070),(909,7084373967159050666048),(910,17046577252),(911,123709487833241),(914,107598382910851808959569961),(915,10604240926),(918,900803498022150168),(919,93392766444402401131790344),(920,107598382910852910686052425),(921,1013429776952729733),(922,735367819133374444301720133673),(927,12544222867670700826644),(928,2150128559605231334346751075393563),(934,67963718123630520544414784668303507460),(939,240186060320548831461755764756),(945,2150190453584585897409895756611588),(946,32039670540121858879045636),(954,7933005268139679883414),(965,15385071003414905503780),(993,262470492037476332793191841836),(995,14647012062339038109700),(997,119302783664152),(999,252559716987521837668862312452),(1002,262463237744553761983627837444),(1004,36876222377802869300936733),(1006,7969754636150751019143),(1010,262470492037476332790507159556),(1012,812120101089538254818597478468),(1014,93091014604860055328464916),(1017,900812290423848985),(1019,85765463941141),(1025,103367511432038389324652566),(1033,693273021577830168731614085127),(1047,11437553313092724842521),(1051,106115489857585),(1052,2150190453584401461496005454520324),(1060,13134568225872583925796),(1063,1044962121505898659),(1072,869283245211238428),(1076,628938829367544149517739737142),(1077,103367843446410118131081241),(1080,17946687563788652742426914298584662036),(1082,11400641839687277518884),(1086,106115154411670),(1088,1860051524471373874),(1090,1866199586675050582155596822396948),(1092,1866199586675050582155596822380552),(1099,2150145887743171664255145149112326),(1107,32702415028987521927355516847590045967915260461060),(1114,140202632290487),(1120,812120101089538250969568321543),(1125,31133566511758590756855830),(1129,1148524020670759074),(1133,869291495978688669),(1135,869298643609600157),(1137,38386973855493776128655380),(1138,314463369482712331315556114457),(1139,3481957),(1140,103367511432038939215175702),(1141,7121267467951591915677),(1142,13171358111983898755101),(1143,3416421),(1144,12214706230),(1146,1148536666665377990),(1147,3383639),(1148,14362337366),(1149,3383607),(1150,1785005566613209172068741805162504),(1151,19607897943394122334570776875350802452),(1152,140202833535135),(1153,1013430876397346969),(1154,1148548761964372158),(1156,30831113605845255811284996),(1158,1148546013588078791),(1159,93694961032856553415680031),(1162,103366367693365725098336287),(1163,693272114071808711919443034120),(1166,9408708775684919787665),(1168,583944149899419076058556067327289436848148),(1169,119307280056392),(1170,119303454654488),(1171,17281748995341499385625023305551626248),(1172,869283249036984350),(1173,65287639638491247896166430),(1174,77076142159802075190575246),(1176,15237560108916392214578),(1177,140202632290463),(1178,140202162528415),(1179,108207679151342560238952546),(1180,13422633001),(1181,2548021),(1182,14497161385),(1183,103366958029716727928602697),(1184,869283799195951249),(1185,140200014766230),(1186,3416405),(1188,1044962120432017577),(1189,15384836788193312669716),(1191,732910980079206987729029373977),(1193,140200686051478),(1194,869299742986715220),(1197,1148524019664019609),(1198,9408852893621573304462),(1201,7121289982101438062745),(1202,1785062519713513823478733091405844),(1203,2924885),(1204,2109620692289638961272484285153300),(1206,869283249036984348),(1207,3514709),(1209,725163659089313856),(1210,725165861937872960),(1211,51081285320316933118812245),(1212,51081285320315832667643977),(1213,3383655),(1214,693273021061361875310730182673),(1215,17046683713),(1216,15643221817860978671645),(1217,9408852906269245431961),(1219,85837312131222542831747084),(1221,106115624075313),(1222,8486475169635688054937),(1223,9408852893621774704797),(1224,3121509),(1225,117660629868630),(1227,981897982156128310),(1228,17047404630),(1230,2109519168511405015395448205246472),(1232,7969754636151019479173),(1233,9408708775685389566112),(1234,981897982156013608),(1236,3449175),(1238,693273020766173422891324063764),(1239,9408852906269178667168),(1241,819738700769837077),(1242,1008889885857849365),(1243,15033172033),(1244,13134550211474074664996),(1245,93696104730989123407880230),(1246,93696104744503220824875046),(1247,99139628564472732379062342),(1248,3514711),(1250,732891939054749636707565772838),(1252,102762273731957281459183645),(1253,107598124629397786098835497),(1254,10201341976),(1255,11363464597822077575188),(1256,12885819489),(1257,900825484295184448),(1258,1572961),(1259,314463369556566863255616004127),(1260,1008889885388103765),(1261,794708),(1262,85772108210197),(1263,6715317451105015078933),(1264,17281748995341499459412008397556727816),(1265,13134590744420476813348),(1266,102762421323925919114084425),(1267,8301899612812734611484),(1268,963817602814386213),(1269,2080865),(1270,762647835638171515584808034324),(1271,1144024264971296837),(1272,1013398437112578076),(1273,13422665800),(1274,819740899793092629),(1276,900819986737045558),(1278,11363577185613537116185),(1280,109956867596293),(1281,900805693085909013),(1282,99139628415845147576139784),(1283,7047028777),(1284,14610298737421724516418),(1285,3481969),(1287,93698798068213875686678559),(1288,2924841),(1289,8302016732800855711828),(1291,7121262956098378498064),(1292,3481929),(1295,756683907134595081),(1298,84931392655893696445202454),(1299,93091014622876103441031209),(1300,1785067471473744751977227037753366),(1301,1040484),(1302,140203706032311),(1304,1866199586675567090989660689842196),(1305,7121267464103301193881),(1310,732891031327367257607480066056),(1311,17281748995341499459411999600389832712),(1312,7379409246058533036055),(1314,869299739899117598),(1316,9371765728147973546037),(1317,15571017881),(1318,36876222391329613047832605),(1319,1040468),(1320,124523196739434889154707524),(1321,140200014766233),(1322,15571099801),(1323,1144041858969616480),(1327,1008916274136948761),(1329,119687567058781688916320283),(1331,1013396238090027156),(1333,128108541313065),(1335,8302007711304795758740),(1336,12544177830024219697172),(1337,12544177830024219697177),(1339,12544182333624451047444),(1340,15101141161),(1342,106115624181920),(1344,125732122559049518329397256),(1346,1022593784606455670780904267849),(1348,1013430327178879174),(1350,12281241623),(1351,292182262422707962826025254932),(1352,262471398990104467996261335084),(1353,126457259827241),(1354,31133234447846165530722324),(1357,812122821762932697843544236040),(1358,17114316895),(1359,1029997546822997900654601773073),(1360,139648178200600),(1361,109964048719944),(1362,1030000268677015493443380781073),(1363,103366958002694579468787734),(1364,17046896664),(1365,9408852906269245825184),(1366,1148536666665377993),(1369,10201079832),(1370,3481959),(1371,8302007728900203085969),(1372,8302007728900270194847),(1373,981897982156210240),(1374,8302021240249377882269),(1375,19608019699752977633698428442313408531),(1376,139648446636060),(1377,819742001116930071),(1378,684626311486185496),(1379,267426484357436314166170918985),(1380,103367511432038389325045782),(1381,841825826218405936610255470601),(1383,688193),(1386,15436079206),(1389,15033426016),(1390,250090487439994165207266304029),(1392,869283249304879120),(1393,767558489956262898957153460249),(1394,93090424327065744601137181),(1397,2080833),(1398,12885942336),(1399,17047224384),(1405,2080960),(1406,15503917225),(1407,126456051982423),(1408,940942028239799860733904650276),(1410,12581228962302216781874),(1411,10469515292),(1412,17281748935912820717348933904443293704),(1414,869298093987963025),(1417,7895918079571503816727),(1418,12544182333624451047449),(1419,13134550210374361784393),(1422,13422362689),(1430,8191223655824771391528),(1432,139649251942440),(1433,130857454854241),(1434,11275329576),(1441,1148544361770180776),(1443,756660267634958376),(1444,1044958273215201432),(1447,314465183129844807774209490964),(1452,11363464596172743024660),(1455,8302034753247350628505),(1459,1148548761964232863),(1464,2924853),(1468,1013416029299327124),(1470,2474746155116483258299711521964052),(1471,123709487833238),(1475,13171245515396144840740),(1478,140202632405191),(1483,7969862720892540469396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569932 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a2080c4c308a5 0x123c45441a78986 0x226408680c48553 0x9a062c04900ea) (w 0xb7c232888102f2 0x170c2c583230732 0x130c15c80bb01d6 0x189431f86930882)) (q (w 0x1cfc35e88f70d8e 0xb6c12740278196 0x8ec2b5826b08aa 0xdf401280ab0036) (w 0x16e40fb85510046 0x4e200dc20b0572 0x17ec44d40258196 0xe5c33f84068157))) (q (q (w 0x17641c38672821b 0x27c07a824504a6 0x14e42be80d105be 0x154401181390d9a) (w 0x11040fb820b0a3a 0x2d3a04fc5c30572 0x47a127c0cb090a 0x199c31e823b151a)) (q (w 0x201a129c6830d0a 0x202c40487fd004e 0x2204209426b8c76 0x170c15c844103d2) (w 0x1e020f4c1e90c6a 0x1214135826103ae 0x18ec1b388090882 0x9ae3fe82b9100e)))) (q (q (q (w 0x1d5c31b85b51295 0x27a16dc0cb0d46 0x2d0c3af409f8bb6 0x1d3c0e487be86e3) (w 0x18ec2ab81b901ca 0x1b1c31f8329102a 0x130c2fd873f11c2 0x12240cc80cb0882)) (q (w 0x1d43bb80c51152 0x12142ab41b98092 0x30c07284cd0882 0x20543ce87bf1152) (w 0x230c53c81d7039a 0x226406281990372 0x6e602480750eee 0x30c270806104a5))) (q (q (w 0x171c3ce874f0a96 0x7260cc81d703be 0x126c2e3804f08f1 0x36416d88a8809f) (w 0x7dc0e488c3009e 0x126c0cc88150c76 0x6e445b8213119a 0x1d43bb8899018a)) (q (w 0x9c454404f8092 0x230c1548213116e 0x6e6179836714f2 0xbcc0cc81e91151) (w 0x13c42581b9102a 0x226403a87770092 0x6c47040c5818a 0x233408e88d50276))))) (q (q (q (q (w 0x6e440a80c5116e 0x124027884b05e6 0xd9c03a88990eee 0x83c13e828a8037) (w 0x13e1a182830b12 0x1dd4016808d078d 0x236084849d0306 0x2312062c7f70091)) (q (w 0x6e6470813b8c06 0x15d41c585590b99 0x22b445d880b0c36 0xffc29141c9911e) (w 0x1214179801d0d16 0x29540a787671076 0x153444688930882 0x1da200ec54b0ab2))) (q (q (w 0x32c39f414f8482 0x12142a042538912 0x17d213ec8070f02 0x9cc0af428389de) (w 0x7fc20f83d302d6 0x158c00389490a8a 0x171a0afc93d043a 0x25240b2804d08e2)) (q (w 0xb94445404d8ac6 0x1360af804c82cb 0x57e02681491081 0x1c6441e8979107d) (w 0x211c0af850b092e 0x2bf4026884b1086 0x57e2048996809b 0x146a0b5c3b511e9)))) (q (q (q (w 0x77c16c41ff8876 0x2134390873b0bca 0x9a42fc896f0862 0xe2c2ba89e5032a) (w 0xdba10ec6031082 0x91c02442698d56 0x1c5a139c8430ffa 0x1244d982530c76)) (q (w 0x47441f81170ffa 0x9cc41d81511082 0x1343fe855b0aea 0x2812129c8431096) (w 0x12fc37489030d5e 0x27e4241821d0e4a 0x4d40a880511076 0x27d43028975106a))) (q (q (w 0x15d4220855b0092 0x180c42084a51086 0x1343fe8007016e 0x876129875f1096) (w 0x1c5c30d81511075 0x2104353821d0092 0x1ff42ad85750c06 0x876421884b009a)) (q (w 0xb442da85e108ad 0x1c9437586250fda 0x15d42ad81f70e2e 0x210c35387fd0092) (w 0x2af4002815e84e7 0x299c02080fd031e 0x2dc4fa860512ea 0x1c285871f04e6)))))) (q (q (q (q (q (w 0x94c3af849f1096 0x87441f811d13f2 0x180c420415f809a 0x57e425815f043b) (w 0x137442689330f51 0x20f2129c4d509b6 0x1c5c30d415f82be 0x9ce3ff88530ab6)) (q (w 0x1c4758169056d 0xa2c13286e28517 0x85a0b4c00702d2 0x4d41f688c100a2) (w 0x27c433586250d5e 0x1c9406786eb0dd2 0x274c13981f70906 0x1a9c3ff885f10a6))) (q (q (w 0x5a418c42178aea 0x7dc241807108e6 0x226c09a80fb0b2a 0x7745bc881713de) (w 0x14bc5378217058e 0x110402686a702be 0x120c23942178092 0x205c4f7889b03ee)) (q (w 0x85c05b8273058e 0x17e42e380490a96 0x18142ba804d0d4e 0x85e0af814f0882) (w 0x1adc36f871b050d 0x85e0a8821684e7 0x1d842e3853d1541 0x85e0af8605042e)))) (q (q (q (w 0x4cc1438187031d 0x4244f88787005a 0x7dc4768724830f 0x274c0c38049031f) (w 0x215c2ad81090866 0x13400387ff0ec2 0x181410b814f0aea 0x17e445c418782be)) (q (w 0x8fa0b3c167050f 0x75c05184bb158a 0x63c37587530cd6 0x1d9c0fb838b13c6) (w 0x152c29e81670eb6 0x61c0a885c70092 0x1c2ba814f042e 0x59e02686a702be))) (q (q (w 0x61e3b782c70e39 0x59c0c3860510b5 0x1220b3c04d02be 0x13423f86a70a82) (w 0x1dac220876f0aea 0x59c0a784a5092e 0x2b141dc418782be 0x75c051866b0976)) (q (w 0x181439287610dd6 0x156c35380070092 0x1d4c1c585750eb6 0x12940a7876f030e) (w 0x1340b384a1124a 0x1c720b3c50b02be 0x1c42d81d70b0a 0x75c05141878c0a))))) (q (q (q (q (w 0xfe40a888530e86 0x7dc12386a10cca 0x1a9c0af80070ab6 0x161210bc0cb009a) (w 0x1ffc40b823f83ae 0x17e410b828b800e 0x59c0c385750c0a 0xac40c3c04d02be)) (q (w 0x75c2c286fe842f 0x61c0af8007042e 0x18143c341878092 0xaa643a85e4842f) (w 0x7dc26684e10d0e 0x216c42a85750ab6 0x262a15bc3250ffe 0xd5403383b903be))) (q (q (w 0x1f64455888b0e8a 0x239c29385b30b56 0x17e4332868307f2 0x15d40fb86a109c2) (w 0x66c48087b883bf 0x253a056c491015a 0xb2c2d783130b3a 0x233c05686690d0a)) (q (w 0x228424884cd0bf2 0xc9449c81df1122 0x201c12f8804815b 0x1a9c0a880ad101a) (w 0x181415b40ad864a 0x1e32056c6a7015a 0x1e043c7824702a2 0x12406280ad0f2a)))) (q (q (q (w 0x57c0268167030e 0x21541238852815b 0x1cd41dc416790b6 0x1d3c43182a3063a) (w 0x1441e3807102d2 0x299c020813501f6 0x1e7405b81d114de 0x11042418add08e6)) (q (w 0x1ddc2528611116e 0x226449c82470716 0x233402481f70d4e 0x2b44548151102a) (w 0x1b8a056c15f009a 0x91c45440fb86a2 0x230c30388630036 0x205446680ad0092))) (q (q (w 0x73c1fe4169809a 0x2b740dc879d06aa 0x1c45484410bf6 0x6c2438815119a) (w 0x1ddc02480fb1186 0x2b4461816913aa 0x1efa07dc04d02be 0x136c26e88e11266)) (q (w 0x18cc300416989aa 0x1a0c47384c3091a 0x230a0c3c68512de 0x1dda0efc0ad13aa) (w 0x6c45482470cee 0x12446180fb03be 0x2054466815f015a 0x91c3ca40fb809a))))))) (q (q (q (q (q (q (w 0x180c07d41df8f1a 0x15b42d8847284bf 0xe042758b968547 0x25b43c9849f0212) (w 0xf7c21587e885b3 0x11442b9837b0996 0x72422084831182 0x1abc4b782d9115a)) (q (w 0xe2c0c789e30dd2 0x156c45f8873077e 0x181442c857503ee 0x8ca0e4c8bb1016) (w 0x1240e4888f1246 0x138426682a88393 0x74c05142a9864a 0x1d2415487930147))) (q (q (w 0x1a84343866507f2 0x7243b689b50c76 0x1c302857510b2 0x22ec02481f70ab6) (w 0xf0423541c99016 0x57c0e4889e83a7 0x134056825f01f6 0x2b63028858809b)) (q (w 0x227207dc1670ec1 0x91c3b5415f82ca 0x272a0b2c8af111a 0xb444738685052e) (w 0x7dc19280cf1302 0x91c3bc4167899a 0x72640b88cf1136 0x1ec207dc0fb0ffd)))) (q (q (q (w 0x1ee4123c7a5048e 0x15740fb82a284bf 0x292401342978716 0xa8e3bc82d30c0e) (w 0x128425388c50092 0x9ba16cc47f009a 0x164c18e886503ae 0x24843cf86910d0a)) (q (w 0x292407580cb063e 0xb4c05984a50ef2 0x6e415c85c311ba 0x13416c889b0092) (w 0xd8a16ccafd1172 0x18d40f884cb0982 0x2cc06b83e90442 0x3ac242844105a6))) (q (q (w 0x10f428c42db8196 0x4940cc80610ea2 0x226c20981e90942 0x8ac46284d505b6) (w 0x121407580cb0546 0x12445c88dd0ef2 0xb4c16c88170da2 0xae44f641e9809a)) (q (w 0x120408042a3809a 0x1a144b78a570882 0x12445c85610546 0xb4c16c88170da2) (w 0x233a080c1e9009a 0x40444d8483052e 0xb6440b86d11172 0x406026804905a6))))) (q (q (q (q (w 0x1b1c25883870ce1 0x7dc4f2818707da 0x233c151c2b90aba 0x2cc44d85210816) (w 0x1b4422085c311ba 0xae416982d9102e 0x1204080804d0092 0x6a172c8b90986)) (q (w 0x181c43283198c06 0x2952172c2e5077e 0x278c470431f8ac2 0x19c41c386eb0653) (w 0xae446e84b107da 0x28221a1c1f7009a 0x25bc32485730106 0x1a1447b8a1911ce))) (q (q (w 0x15741a1867d0d06 0x148446789ef0816 0x231418f889b0906 0xae40f4810105ca) (w 0xb6440b80490da2 0x2cc45c85c30882 0x20e46e804d05a6 0xe2c34188e70651)) (q (w 0x278c5088a3c8203 0x73c09a88e100a2 0x34418e835f10ca 0x12c41f680b7017e) (w 0x1e7c08087ed048a 0x7dc0e48167093e 0xb4c059855d0716 0xae444d808311ba)))) (q (q (q (w 0x233c02682f10452 0x205c30680828203 0x406470813b0202 0x12209dc0e3079d) (w 0x20c10981018202 0x40402682d3023a 0x922041c8ab0106 0x278a080c21b0556)) (q (w 0x7260fb87ed16e2 0x2c020f4c48b060d 0xeaa109c575064a 0xbcc02440398072) (w 0x9c0244249809a 0x924244804d10aa 0xb7c0c882ca8493 0x170c34886850b16))) (q (q (w 0x9220c8c2b901d6 0xefc18c42498c0e 0x158c08b82491692 0x24b2124c45b0a16) (w 0xacc1888097061e 0x364561896312b6 0x87c3ce80cf151e 0x22a400180690986)) (q (w 0x163c301877702d2 0x124599846d08fe 0x158c00382d315fa 0x2754001c04d0b86) (w 0x5a62fd8082812f 0x295444f889d0006 0x1da42b18acf10aa 0x87e2b187691496)))))) (q (q (q (q (q (w 0x5a43018003116d 0x1dac52a88ac8007 0xb9652a88c285b3 0x17e4183c7770ac6) (w 0x2932187c0030106 0x15642ba84cd032a 0x1db40348792832b 0x295418187528623)) (q (w 0x1dda188c0070622 0x2494188819505ca 0x2bf402481ef08fe 0xc16c8441061e) (w 0x2b4001c21f0ac6 0x1814183421f860e 0xc1e252876e85cb 0x87c1728a550ec1))) (q (q (w 0x20a10fc0030ac6 0x264c10f85fb012e 0x1db2001c21f0006 0x1ddc001860d0c06) (w 0xe2b180031496 0xfb4028835f1479 0x19ac31281350962 0x25b405b80bf01a2)) (q (w 0x1c940c781c90dd6 0x12415c85db03ee 0x223c461838b0aea 0x2cc45d88bf1016) (w 0x25e02682d3023a 0x14418a88370771 0x19ac3128135048a 0x278c0e486eb016e)))) (q (q (q (w 0x3441af411d83ee 0x1fb425883ed01da 0x1a4c31289bb05ba 0x7dc15c82d30166) (w 0x11ec08383c681db 0x1ac41e4839d019a 0x16f41a2806501da 0x109c21d80830e9e)) (q (w 0x140a5849909ea 0x1efc55e839b09a2 0x59c08e88d90f3a 0xae40ee871f0716) (w 0x16204804d0092 0x4627a890d0021 0x28ac00285f90035 0x1a9c0088083166a))) (q (q (w 0xc2e3854b012e 0x164205829e800b 0xfb41af8a3d138a 0x1bac33586250962) (w 0x72429680bf01a2 0xae416980b30aea 0x1662ae81f70716 0x1243b3876f0eee)) (q (w 0x1d6c3b6808f02a2 0xc02680050ee6 0x127c24b876c800b 0x176c02c4005800a) (w 0x22fc4058049012f 0x249400188c3009a 0x25c44740bf9176 0x230c2e385610092))))) (q (q (q (q (w 0x22fc40580bf1176 0x47205fc003009a 0xfb444b40cd8716 0x18941c380f70962) (w 0x1c940e486eb0d26 0xae42ba82d30166 0x146a068c5c303ee 0x45403e824b0142)) (q (w 0x263c2e981f90d92 0x10409a85f90106 0x2dc50180a196f2 0x774066800705a6) (w 0x171c2a580490572 0x3b60a8804d0d4e 0x1ec42fc86950105 0x52c26a88e901ea))) (q (q (w 0x1342e18453097e 0x283c3d8418f8882 0x20c18a898f06e6 0x63c22685f90bca) (w 0x149c2d587d90f1a 0x1a0c34586cb11ce 0x1c5c3f686870d42 0x223444a80d101da)) (q (w 0x15d435381f7019a 0x171c2a58151000e 0x77402680490572 0x14454d8736819b) (w 0xc5449587a50dca 0x160416580d901ea 0x1b1c34586ab0c4a 0x1c1b3861b0112)))) (q (q (q (w 0x120c2e1838b0572 0x3b62fc808281a3 0x1e0406880b70141 0x2024220848304c2) (w 0xb4c0ee80cd100a 0x152c0a880070d4e 0x13402482b90b8e 0x1d6c02c87668143)) (q (w 0x54402480a10ee6 0x2fc3538005009a 0x12fc1c140a18006 0xac332831502e2) (w 0xa7403e83b908c6 0x7dc1df88db1282 0xae0288297016e 0xb5c2e985710735))) (q (q (w 0x2d42dd80870106 0x1b2408a87bf00fa 0x2de402081350056 0x77414b83e5016e) (w 0x1ddc40a8a070906 0xb4c15c8007116e 0xefc00186a7009a 0x1405080490036)) (q (w 0x164024402b817e 0x24943b9875b0eee 0x1a9c026802b094a 0x17ca015c003017e) (w 0x237c076859111a6 0x9843ca80070656 0x1104241804d0572 0x9e4268843e80fb)))))))) (q (q (q (q (q (q (q (w 0x109426a808796be 0x263c2e9891d0f72 0xdcc19785f90106 0xae4130879500fa) (w 0x158444884830092 0x22bc0f781dd0882 0x13400383070ede 0xc05f86a7000a)) (q (w 0x1601588cd0056 0xae44f8a550ed1 0xdcc48e85ef010d 0x774252800711be) (w 0x7cc509851a80fb 0x84c19784bf0506 0x23ec473872305ba 0x91433e86830c4a))) (q (q (w 0x1e3c3d9832501ea 0x174c2c8807d0d2a 0x77435385f90106 0x129402481f70572) (w 0x1f602685c3100e 0x149c1bf85b103a5 0x1a2c34888ef1382 0xcbc26a80f5121e)) (q (w 0x1a542f985f10f66 0x1342e1838f114a 0x7dc2ba807d01da 0x1a9c40381dd023a) (w 0x13425280490572 0x44076407d9116 0x152c450807d113a 0x227c00187690ac2)))) (q (q (q (w 0x16002802b1152 0x460028ab30ec1 0x20c19c8aed0105 0x100455d402b809a) (w 0x13f44c185150312 0x63413c407d838e 0x28642a34087894a 0x2b244e984830d9e)) (q (w 0x1cf4050c85510a6 0x13543ff84390876 0x2d627a88570b86 0x274c56484830c41) (w 0x15d40a8885b10a6 0x2d428d84bf10aa 0x13d442b85c301ea 0x13455d808709aa))) (q (q (w 0x1294431885b0ab6 0x163c48240b58ffe 0x170c05087fe817f 0x13d442b80f502a2) (w 0x76c39e85f509aa 0x218c03e87ab016a 0x2fc2528283009a 0x13f430287be80fb)) (q (w 0x13403e83370bea 0x26dc42c407d865e 0x44015807d0143 0x282015c003000a) (w 0xa941b4407d800a 0x1522066c19903b6 0x22a2068c58f082e 0x55c49c88990c02))))) (q (q (q (q (w 0x23342d285c3116e 0x1d3c0c583fa822b 0x22dc0d984831586 0x167c3ce83e51152) (w 0x21c068839b0ae2 0xc35382d304f2 0x1f4252804d0572 0x22da08ec0d90022)) (q (w 0x54627a84fd1586 0x22a445b84831131 0x15c42cf843d07ca 0x3441b4839b054a) (w 0x54413c8087023a 0x26f416e820301b2 0x239c34b80cd022a 0x19f434183ff11f6))) (q (q (w 0xb4c46681f7144e 0x20c18e82b90d4e 0x13401580030bfa 0x2054008807d094a) (w 0xae30280490006 0x10d442a809710a5 0x129428a827904f6 0x27c43c3885f0ffe)) (q (w 0x13f405a87aa810f 0x27c404384f909de 0x1f6442a4087809a 0x1a9c02682b9010e) (w 0xac2ba801100fa 0x218c0768003000a 0xac42d80050056 0xc945c34097800a)))) (q (q (q (w 0x156c04381f70a4e 0x20c431885b0aea 0xae404b85ab0b92 0x4403e86a7009a) (w 0xc002802b0ffe 0xc8c28140058092 0xb24008c2d30166 0x1f61ee80048057)) (q (w 0xa5c290840b0545 0x170c15c82d30166 0x21e26184810882 0x1d3a04bc5fb0009) (w 0x1e7419381cf123a 0xe0c0b383150d56 0x12341c581870592 0x233445481f70986))) (q (q (w 0x180c003801b102a 0x1242a582b90bb6 0x1404b80830b8e 0x25e24f8003009a) (w 0x176c4578059116d 0x2024459889d0092 0x16604b8003009a 0x233402485db010d)) (q (w 0x13445488d9102a 0xe02c80050006 0xa02cc6030009 0xc6403e80050c06) (w 0x1dda001c07d000a 0x12001c00300b2 0x2012001c0030c0e 0x3ac5894005968e)))))) (q (q (q (q (q (w 0x1f62fe8aec80b3 0x133c004c00f0011 0x22ba007c4d10496 0x4c00440878caa) (w 0x4e0ea81fe8013 0x4c55e8ab70011 0x239c2db409783aa 0x156440640b58a4a)) (q (w 0x222a066c939102a 0x2272076c48f0926 0x202a08ac88b0936 0xa244b2411d80b6) (w 0x16c40a415183fa 0x18f40924167919a 0x1cbc3f641718d22 0x62617988fe830f))) (q (q (w 0x47645d811d111d 0x1fb414080370c61 0x18fc31281ed024a 0xc8c18b86d30d26) (w 0x121405384671452 0x170c07580cb0882 0x22b445f88bb113e 0x9a0c5c2f30572)) (q (w 0xc6442a40278c0e 0x181c18c8856831b 0x71e2ad823a831f 0x19f447d812d0471) (w 0xbcc15c80a70b26 0x1a1c154412d890a 0x201c05388088393 0x114c1fb83aa839f)))) (q (q (q (w 0x3dc25788bf12ca 0xae411580270882 0x23dc47d80cb05e6 0x27f4342896f0cfa) (w 0x63e0c788ac83a7 0xc026852f03a6 0x8cc24d84a108fe 0x74e02481f7077e)) (q (w 0x14a4293857b0709 0x182c16f869d045e 0x15402e88fb11ce 0x1fb40c3867d0d06) (w 0xbcc15c82d30166 0x131c211405583ee 0x80400d885483b7 0xe54295857d0aea))) (q (q (w 0x182c008869d03b6 0x162c07b82df0c2e 0x189447d88e70e46 0xb4c059867d0d06) (w 0x227c0fb82f30572 0x31c2d688a50942 0x3ac2d8844900aa 0x11fc0e981150b86)) (q (w 0x12402683bf0466 0x156c3c540f78006 0xb7c00d868b0aea 0xb2418e801110aa) (w 0x112402a80c701ee 0x11fc17982b90b62 0x170c452804903ee 0x8cc0e9811501d6))))) (q (q (q (q (w 0x1560268003077e 0x31c4548507038d 0x199c4e082cd0172 0x1a2c347869107fe) (w 0xbcc15c852f05be 0x227c02481f708fe 0x45407585c30942 0xc1df823303a6)) (q (w 0x119207bc055009a 0x19f447b84671212 0x8242e18011144e 0x31c02e8186838f) (w 0x37c0dd818c83b7 0x15407b81db038e 0x45444f88a501d6 0xae4297822903a6))) (q (q (w 0x11fc001804d05e6 0x1241df82330942 0x1584147846680ab 0x170c101823308fe) (w 0x37e026800301d6 0x2ec0fd83170c61 0xa0432e81eb059a 0x1a4c312858b0696)) (q (w 0x2cc29780df0da6 0x12417982b905a6 0xc07585c300aa 0x92440340f7809a) (w 0x14bc0c58027022b 0x128423f800305e6 0x15402482330936 0x514365418b809a)))) (q (q (q (w 0x62c01f80df01ee 0x37e02682d30b86 0x8cc24d84a1031d 0x132c01c40f7877e) (w 0x114c2578145024a 0x170c17982d30196 0x227a01cc94501d6 0x270401c8115822a)) (q (w 0x144c34586910c7a 0x3ac0c580df05be 0xae429780f70b86 0xc026804905e6) (w 0xefc11984a108fe 0x110408a403980aa 0xc02a803901ee 0x228401cc2330942))) (q (q (w 0x15401388ba80ab 0x11fc001804d05e6 0xe402482330942 0xe4119849b115e) (w 0x189401582de8073 0x214a015c2b90d26 0x181c04280630036 0x18ac18585e50c06)) (q (w 0x64000860b0c86 0x56407180dd01ce 0x1c8c0948123130e 0x1a14312863d0c96) (w 0x2cc1cb83250992 0x13417982b905a6 0x6c402480c30072 0xc01c80ed0006))))))) (q (q (q (q (q (q (w 0x104420283008003 0x1ecc3a284970b3e 0x6642a889f113a 0x59408e8b7f04bd) (w 0xc244dd82150452 0x2140ad814104a2 0x183c31686410cba 0x110c3ec8a010f8e)) (q (w 0x98422c85a70b5a 0x6640d78019099a 0x36407180dd01ce 0x14bc08681250252) (w 0xe408b82d30166 0x19f447d83250186 0x1a144b7864b0c7a 0xbcc15c8001072e))) (q (q (w 0x66001804d0092 0xc2403087cf1375 0x19040a0808504a2 0x1f1c0ac815d0c5a) (w 0x2cc07180e70236 0x23ec19280c305a6 0xe5c342864b0cfa 0x6a02ac2f30572)) (q (w 0x1f3c03388910aea 0x7b44e980370502 0x1f6402a89ad05be 0x16b42218445003e) (w 0x133413084590b4e 0xe416980b30a5e 0x18f433e88fb0186 0xae41cb868512de)))) (q (q (q (w 0xc026804905e6 0x38c5bf87b2803f 0x1834403403781b2 0x227c44e888b00ce) (w 0x401c8019003e 0x18343f940198006 0x227c44e888b00ce 0x2c7200fc0030072)) (q (w 0x7dc10940558072 0x37600d88911272 0x1834402805510a6 0x1334248888d111e) (w 0x1a0c4738039003e 0x41cb86250e46 0x13402482f30572 0x201200fc0190006))) (q (q (w 0x245c306885301ba 0x18f434188e70072 0xe5c31287230d0a 0x13402482f30572) (w 0x1ec202ac4cd0006 0x15406c80e316fe 0xe4248888d111e 0x64001804d0002)) (q (w 0xdc0014055803e 0x12fc1094037809a 0x228450381f71152 0x2bf427b88070a2a) (w 0x47c0cc819b0f66 0x227c44e888b006e 0x6423f801f00aa 0x1894473863d0e46))))) (q (q (q (q (w 0x41cb86830d0a 0xe402682f30572 0x602480030186 0x4200cc067030d) (w 0x69400c83f30172 0x4617982b901c6 0x18dc00883ff144d 0xaac01781008023)) (q (w 0x1eca00fc2550436 0x6fc3bd402f84be 0x4a4071806315c2 0xde1b381990246) (w 0x33414e857f0859 0xd6c28283750bee 0x15600389a30072 0x91c07181a51109))) (q (q (w 0xc5401b89a300aa 0x18fc3128a0b0176 0xe2c13b86c70d86 0x12417980cb0986) (w 0xc01c80ed009a 0x276c1ed8169000e 0x442e240558632 0xae407181a503b6)) (q (w 0x24d4017401185e6 0xc6402d88a50022 0x5a41ed80550452 0x3b4026804905e6) (w 0x44ea80030072 0x101400780968023 0x1a8433283f90e86 0x24e44f9889103ee)))) (q (q (q (w 0x6c24b8afd100a 0x124179888f0f1a 0x15601c8003009a 0x2ae423b84170a65) (w 0x38c3dc84f70822 0x20bc04140dd81b2 0x104431c87b909ea 0x23ec204853309a2)) (q (w 0x16c06e80d70c6a 0xc024804d05e6 0x35e0eb8497157a 0x38c0d080cd124d) (w 0x91c50f8737084e 0x134420880130a36 0x20341c5849105e6 0x37420489a481bb))) (q (q (w 0x1340eb8abd01ae 0x125c00180490072 0x35c0ef878081af 0xe402682f3023a) (w 0x12400180cb00aa 0x3761598b0c81af 0x222431b85e109e1 0x1d2403181a1024a)) (q (w 0xcd43db80e301ba 0x1e4c45d88df0716 0x158c3068007003e 0x124402682f301ae) (w 0xc02480cb00aa 0x20a06bc89f00ab 0x134431c84f5149e 0x75c55e84090602)))))) (q (q (q (q (q (w 0x15406b878f092e 0x35e583878680ab 0x14540cc88e513cd 0x239400981b681bb) (w 0x13dc27687ab1576 0x9ec24880dd04f6 0x10242fe885310aa 0xe40248003009a)) (q (w 0x37602a80d7092e 0x12441c585590275 0x215443187ab0e7a 0x25f206fc85310b6) (w 0x124427880cb0c6e 0x226446688a90e9e 0x25c06f831d0c0a 0x20c0b5800f0356))) (q (q (w 0x13402482f301ba 0x35c24b80390006 0x4402a80a100aa 0x1a8455240118002) (w 0x1642ac853e80ab 0xacc19a8747116e 0x158c00f804311be 0x22bc043838b1012)) (q (w 0x1e443ef804d05e6 0x124402480cb0002 0x444468003113a 0x181445b40018072) (w 0x440008857010f 0x25e2d088ac8003 0x189a000c0110002 0x49c51f8635007e)))) (q (q (q (w 0x222a008c0e700ae 0x2ea01fc80501c2 0x15e17981230cfe 0x112430a817f027d) (w 0xfa40fa811309c6 0x19c433a86630c8a 0x23dc24582d30166 0x23ec16f82050b16)) (q (w 0xbcc15c80eb0b86 0x30c397839681af 0x7c46f833081bb 0x13bc004401f8ac6) (w 0x37e0098515098a 0x2bf423f81e71115 0xe402482f30572 0xfc02680030002))) (q (q (w 0x124179888f10a6 0x401c8003009a 0x17e404186050c06 0x23ec31882de807f) (w 0x18d419e83410646 0xd3c008818900ae 0xae404d84310342 0x1e9439b881105e6)) (q (w 0x1a8446480d68023 0xc8c18b85df0022 0x18dc31a83ff0176 0x287c06e85c3069e) (w 0xae417980eb0916 0x32c0d087448023 0x80c50f801111fa 0xbcc29780d1086e))))) (q (q (q (q (w 0xcbc066848b01d6 0x3ec05f835b005e 0x20a008c1170c0a 0x201a017c5f90ba6) (w 0x1e0200cc8a10032 0x64220822104c2 0x12fc017800f018a 0x13407582f30572)) (q (w 0x401f848b0092 0x232416d402f8006 0x200a02dc2f300b6 0x1b2c0c8858b02f2) (w 0x224490868b0c6e 0x16c40688110137 0xae416980b30032 0x122c07585c305e6))) (q (q (w 0x179420182628033 0xe2425584ad0012 0x119c2138011073e 0x13542d585b10a2e) (w 0x1bac391837f0a4e 0x7dc01586b10da6 0x22940eb857500ce 0x31c06288a1100e)) (q (w 0x6405b80cb0172 0xb4c05980cd01f6 0x3ac2e182f3022e 0x122c2fc86050c06) (w 0xe4001804d005e 0x17e404180490002 0x7404d4011807e 0xac442d885f0196)))) (q (q (q (w 0x116c17982d30166 0x17e430280eb0b86 0xdc4d140198916 0x22413083150c6e) (w 0xbcc15c8441025a 0xc0c06285630916 0x17e400c80070106 0x13401c80010022)) (q (w 0xfc2ac80490006 0xc940cd8056803b 0xae062878f0f66 0x110400e82610f29) (w 0x6418186950056 0x12417982b90022 0x1c02680eb0072 0xfc24585f90106))) (q (q (w 0x2d22008c0030002 0xe400181170ac6 0x227a00cc00108b6 0x22fc00c880b05b6) (w 0xbcc301803f0022 0x4001804d0092 0x49456584668023 0x19e431f86cb12de)) (q (w 0x32c22086730cda 0xbcc15c856f114a 0x12402680eb0b86 0x7600180010916) (w 0x12417982db1151 0x740008003009a 0xf92017c0110b92 0x12417982b9003e))))))))) (q (q (q (q (q (q (q (q (w 0x213c0088003009a 0x1f4000845b0072 0x44461802f102a 0x424580830bf6) (w 0x59c454401f8006 0xbcc00f8563005f 0x4402680030092 0xde00d8aa2803f)) (q (w 0x20c0088039003e 0x222c24280ee803f 0x4643d5403f8f62 0x32c49080ef0d22) (w 0xbcc15c82d30166 0xecc24580eb0b86 0x17b42bf854280b7 0x275c349839d0e56))) (q (q (w 0x1ecc417834509d2 0xfc2e4848b0b86 0x7c15c82f30072 0xc02480010106) (w 0x2184137409b809a 0x3bc13086910d0a 0x26c06584411242 0xfc245801d00b6)) (q (w 0xae416980b30a16 0x3ac2e1803905e6 0x12402680030002 0x7600f80830b92) (w 0x1be413f83b91175 0x19c0f485ed03d6 0x202c333863d0e56 0x1a4434983a5073e)))) (q (q (q (w 0x13a44eb80190d1e 0x17ec3db882f068a 0xb4c059852f0916 0x170c001804905e6) (w 0x1724008804d0002 0xdc00e801f0106 0x6604180110072 0x642b1802f1131)) (q (w 0xc01c804905e6 0x22a200cc011009a 0x12417980270022 0x4001848b009a) (w 0xc741818862803b 0x248440a86850b26 0x22a41f280cb05b6 0x122c00e88d91186))) (q (q (w 0xbcc15c82d30166 0x407585c308b6 0x124008804d0006 0x4444c8019000e) (w 0x25dc44640018072 0x224c44a86191122 0xe44c888b0002 0x128412b89af001d)) (q (w 0xe53c80028023 0x222c2b388950325 0x17aa00cc0030ace 0x13d400ec475171a) (w 0x644468497003f 0xe00185670002 0x17c41f0841b0b45 0x1bd200cc659029a))))) (q (q (q (q (w 0x1e72001ca790006 0x17e4426402f9582 0xe60e88010806f 0xfe00085690b8d) (w 0x21f2009c4d10025 0x9b2026c35314fa 0x141c686850c5e 0x28a42c18921041e)) (q (w 0x110406583170646 0x11c4008807039e 0xae42e083bf1022 0x12440483a301d6) (w 0x16e5968814800b 0x205402d84fd1661 0x4277865880b7 0x161400287fc8107))) (q (q (w 0x2514539878103ae 0xe8c22084670d96 0x1d6c40480e50b7e 0xfc23f84a5092e) (w 0x440787c5100a 0x16403805b0f4a 0x11c135801104f9 0x2054002880d0aea)) (q (w 0x26e40388090882 0xc94067832f0309 0x7743c081f3017f 0x26c3ad8039006a) (w 0x16c3d280471012 0xb4c0028049100e 0x2ab427a814c8073 0xa2c13e875a80b7)))) (q (q (q (w 0xe422087fd058e 0x11c024805b1012 0x179c403800106ce 0x1440685750942) (w 0xd9440a8b31102a 0x3d41f740058132 0x11e00088a28073 0x2b9204dc0770521)) (q (w 0x2c02040c58572 0x10614683fc8017 0xdaa063c1f105a1 0x33615c82df08aa) (w 0x2272068c17105bd 0xcfc06640d793fa 0x7d40f882f31376 0x35e4f480d6819b))) (q (q (w 0xbb402582430449 0x8644cc404b8266 0xb1c4cc40dd8002 0x37645684a501ba) (w 0x1dc4024802306e1 0xefc001875b0002 0x18143b040e78ede 0x1dbc3bb857501ce)) (q (w 0x3b65b884e081cf 0x62077c4350445 0xada07bc4a10002 0x3ee3fb8217035e) (w 0x3ec3df81a310c5 0x1efc12d88a881f7 0x40618e8605116e 0x1fdc43182b70f0d)))))) (q (q (q (q (q (w 0x13f427a80fb0202 0x1a9c02480f709aa 0x3de07383bf0006 0x12406581f700a9) (w 0x216c39e854d0aea 0x1ffc42e886310aa 0xefc00186a70002 0x1544030899c80ab)) (q (w 0x233446a874f03ee 0x32c18e83d50c0a 0x1540248acf0132 0x1a9c07b801103aa) (w 0x39c1df80010006 0x12142208b1480ab 0x3bc36c86588133 0xc32073c4f50a32))) (q (q (w 0x218a01ec03d1322 0x251433040f78036 0x5dc16e40fb87fe 0x3cc16f410182ea) (w 0x134c26240f38412 0x22c2086c3e107d6 0x5bc45b41138002 0x154c28e8180822b)) (q (w 0x46e44e88af0233 0xc0c1c581150f21 0x22c428e87df0006 0x142c16c854b0002) (w 0xd0444b4115822e 0x3cc09c857d067a 0x1a9c01186cd0a72 0x1a543da81151012)))) (q (q (q (w 0x22e402482b9113a 0x20fc2a585c111f2 0x21c42b80dd05b2 0x45c43788b3115e) (w 0x21e28580011162 0x25a06ec8e71371 0x180c4564087810e 0x3ce364802c812f)) (q (w 0x187a08ac94504ed 0xc943c2411d8eca 0xb8402c883e823f 0x49e07580568247) (w 0x4a60d883250186 0xeea096c2070641 0xfac24b8a8902c6 0x178c22c413b8002))) (q (q (w 0x20140128892827f 0x4179888b0006 0x1fdc4ee8768804b 0x153c06e86c28283) (w 0x1cc206ec2770716 0x8443f2415b8a9e 0x14e02987ea82c7 0x596016806d078d)) (q (w 0x1eda035c1d900d5 0x120b3c4d909ce 0x180c46a406d80da 0x120b5c00102d3) (w 0x231c56e819503c2 0x1240b588bd14aa 0x5ae24184410002 0x22f20b7c4a5007d))))) (q (q (q (q (w 0xefc034816f02d2 0x45c029816b0f2e 0x2fc3cb41698002 0x1a5400881f30f76) (w 0x180c45e81dd006a 0x129c16388450bb6 0x5a403a8893057e 0x5a60008049022e)) (q (w 0x277c08f80810f09 0x4425f873b0f52 0x77412b80350d2a 0x2104423831b0a6a) (w 0x1b84011864d12f6 0x147412c85750dd6 0x16fc0248117026e 0x2fc3ca408182d2))) (q (q (w 0x1a5400881f30f72 0x22ec36b81dd006a 0xfc16380811086 0x171c2a58049000a) (w 0xc0e5888e8103 0x1d44918081017f 0x1efa040c0750c06 0x24fa08fc60306b6)) (q (w 0x29dc35e88f7153a 0x120c0b48441019e 0x23320b5c0490102 0x47c2fa84d50c9e) (w 0x180c261808102d2 0x142ed83ee823f 0x1a43ca41718572 0x2a54067817102eb)))) (q (q (q (w 0x47c26e80f50c9e 0x12408b800100a6 0x130c040848302d2 0x40298174823f) (w 0x22d43c24175822e 0x193c00284d500d2 0x402988cd0116 0x22d41294177822e)) (q (w 0x1af447b893f09aa 0x47c0bb80cf14ee 0x110402484c30c06 0x47e040848302d2) (w 0x9e42a589f902d9 0xefc42081dd14aa 0xd6c2cb87b882db 0x3d4062816b05aa))) (q (q (w 0x24fc26a88b502da 0x189447b897b1432 0x2a5436386bd0d86 0xc9406784cd14ee) (w 0x5a41d184410092 0x5ae08f80810906 0x1ee4034808b0009 0x5d40b8408b8ef6)) (q (w 0x12404580f51196 0x120c08b800100a6 0x3d403481708117 0x5b602487b70f26) (w 0x5b40a584bf0115 0x402985f506b6 0x1e72045c483022e 0x1a40ba838b075a))))))) (q (q (q (q (q (q (w 0x1241978153000a 0x1a4c08b800100a6 0x24fc36588ef0da6 0x47c0b5808b09aa) (w 0x204241844102d2 0x14c167816e8297 0x8f20b8c1170002 0x176c3a4855f0416)) (q (w 0x5b40348941000a 0xddc14e81710f26 0x24fc369866b0296 0x14c024808b09aa) (w 0x5a422081170002 0x25b40408483077e 0x1422045c11f02d6 0x14c42087931466))) (q (q (w 0x52e4b681170002 0x7e41bb83550f09 0x25b4045814b02e2 0x2041df811f02d6) (w 0x20608b800100a6 0x1e541c58a8514a1 0x1e43bd842709d2 0x1e7c1d184830c46)) (q (w 0x43cb878d0f0a 0x1e652a854b08b6 0x22e04084b51099 0x1e40458a33007d) (w 0x20408b800100a6 0x17e44344079894a 0x1e41df80751582 0x231203cc081094a)))) (q (q (q (w 0x25b403c808b95b6 0x2044f540798102 0x1bda03cc079023f 0x140a5c25903ee) (w 0x46444d80030586 0x17e446288d7119e 0x33c19280810002 0x4ca0b4c04900f2)) (q (w 0x129413c854b137e 0x24a418288bb14aa 0x36426a84e90bd2 0x11041d18a95127e) (w 0x286447088d50906 0x1af436188f712f6 0x40b4807514e2 0x133402480cf0102))) (q (q (w 0x15ec398416980f2 0x135c467854f050a 0x45c09b8075127e 0x1b9c36188e712f6) (w 0x20400085fb11ae 0x1e44e486bd11ee 0x5a424084410092 0x233a03cc1690c06)) (q (w 0xb0c44d88e1032a 0x1e415c844104c2 0x20408f88c50092 0x233c04f800482d3) (w 0x237400088d70006 0x19410589e0813f 0x1d4400285db0862 0x25040a188e1053a))))) (q (q (q (q (w 0x15d4398416b91b6 0x1b2c47788e1119e 0x1e7c0b587c1122a 0x27c24183a302d2) (w 0x231446b8a550a96 0x4029804906ce 0x47c03c8081022e 0x2d204fc5f90103)) (q (w 0x1474465838b0bba 0x110404f88cd1586 0x170c02482b905a6 0x152c04085c900f2) (w 0x1474582409f94aa 0x1e7446680cf14e2 0x27c0a185f90882 0xae408b800100a6))) (q (q (w 0x2042e485c30092 0x2040008ad500f2 0x2fc040811f15b6 0x47c56d4079823e) (w 0x1e41df816f0102 0x1e42fc807480f3 0x180c44740798102 0x8a040c1cb00ea)) (q (w 0x22ec45e809f8aea 0x1d400080490c06 0x2c2040c081000a 0x11f205ac0fd05ee) (w 0x2fe2fc88cf0aea 0xc01f80e7000a 0x124000808103ba 0x1d403c8087093e)))) (q (q (q (w 0x226c046884c8007 0x20ec02d821c8103 0x2c00a802d0212 0x171c05a800300ea) (w 0x403c8087093e 0x60c35b801480b7 0x2d402d8069007e 0x45c00080530b8e)) (q (w 0x1d403c8087093e 0x542fc8080802b 0x1e404380750006 0x4244a980aa802b) (w 0x263202dc83b111e 0x16c24f8001127a 0x21c001801503ba 0x540ee821d00f2))) (q (q (w 0x452001c0750006 0x14343ce86dd019e 0xfc46681a900d2 0x7449a84d50f7e) (w 0x14c024842f11c2 0x21c24f81170002 0xc24683bf00f2 0x180c3a786030986)) (q (w 0xfc034879c802b 0x127c08b800100a6 0xc1df8079010e 0x1ac1e3405b91c2) (w 0x127c00081e5005a 0x180c02d406b83b2 0xcb4167822680b7 0x180c470891d007e)))))) (q (q (q (q (q (w 0xf1c03881350066 0x14c035810901fa 0xc1df81170002 0x76402d81550016) (w 0x1e4043849f002a 0xf1c2ea87dc802b 0x46405a879f1342 0x231447088cf03ba)) (q (w 0x171c000804911ae 0x21c24f8015007e 0xce00183bf00f2 0x1e4c45d81191185) (w 0xcc00f8069117a 0x40298049007e 0xc1df849f022e 0x5603c8087002a))) (q (q (w 0x127c019c229007d 0xc1df8079010e 0x16e2fd8014807f 0x40c15681e502c9) (w 0x1ae24f8001038a 0x127c00080fd03c9 0x1d608387dc80e3 0x562040c7330135)) (q (w 0x83c108861314c6 0x194417184450c8e 0x674048868d0cde 0x15f4040874f0126) (w 0x2401e84d507ea 0xc419284cd0bd6 0x3643ce810d016e 0x5c01689a10256)))) (q (q (q (w 0x14742a78075078e 0x235446c81dd0276 0x408b81371186 0xe2c03885c9093e) (w 0xd142de80490572 0x14035805b0e4e 0x21c00183bf007e 0x52001c01500f2)) (q (w 0x17e4001402d8bf2 0x12c52a4003802a 0x9c42fd88c303ba 0xc016884b0212) (w 0x127c000803f000a 0x233400a8079010e 0x231a001c0150bf2 0xc45440158002))) (q (q (w 0xc6c2238162805b 0x26a4378846b0b2e 0x25432886530052 0x2a405880770e8a) (w 0x3d41e3826707ea 0xcbc4aa800909aa 0x43400c87b301e6 0x256c1bb878f0016)) (q (w 0x22ac0b880690106 0x25cc44f85f9094a 0x4029813706ce 0x15342e088a5022e) (w 0x72c44583a308b6 0xb42ba8023000a 0x22840248241107a 0xc4ed8003008e))))) (q (q (q (q (w 0xa6301802c8017 0x227c2fc801f1155 0x2c04387cb0052 0x1400081170396) (w 0x20f401685750046 0x11c45080490482 0x170408940038006 0x13fc28080088017)) (q (w 0x2e2e1800a8053 0x39a016c54d0635 0x40a64031892a 0xfe2a78ac6807b) (w 0x14d2023c2f907e1 0xbc409c404b8aaa 0x16e178822a80a7 0x160a034c48b0839))) (q (q (w 0x1214013406b8906 0x1c60ea80de804f 0x38202fc49100bd 0x32c2ab407585f2) (w 0x1e617882da80ef 0x13a040c0cb08b9 0xbc4230404f8b72 0x56c2eb81b4811b)) (q (w 0x29428e85bf1196 0x2ad450c8349000a 0x23bc4dc806b0d9e 0x110424186090d96) (w 0x12035c38b0a9e 0xaac0024091855e 0x25615980048127 0x1204dc5670009)))) (q (q (q (w 0x1cc002407b80f6 0x16126800480e7 0x13c2052c2290449 0x32c1c5815b027e) (w 0xf2a054c8ef128a 0x16a2055c6bd056a 0x16c443840b583ee 0x7dc38b84530b6a)) (q (w 0x1dc4001885c81bf 0x4141e340e18002 0x1d9a058c0b10266 0xaf416640e79482) (w 0xc05640b98172 0x26c2e340ad9186 0xc4c556829481e7 0x28407ec001145a))) (q (q (w 0x171c011809a8207 0x216400d85750092 0x22ec0818841136e 0x11fc1df8001117a) (w 0x6e056876d14be 0x6c45689d9113d 0x14c45d401b815a 0x1d040ac40539082)) (q (w 0x6c0454103833e 0x1610180048037 0x9d417582930149 0xc5c4e740a58216) (w 0xaf441c80f0820b 0x15f426085d716fa 0x239c4b7884908a6 0x19f4341868512f6)))))))) (q (q (q (q (w 0x25a416883910726 0x16fc28e855103ee 0x289440940f18882 0x41e2df80e90752) (w 0x17602e81f51339 0x4262be81fb0a4d 0x4f4010861d0109 0x572010c15902ba)) (q (w 0x8ec11b85df013a 0x2541bb40858a4e 0x31619280c4813b 0x1b60368073078d) (w 0x1ce19784e50469 0x2c603d86b70161 0x12f2085c3910aed 0x4360eb83770126))) (q (q (w 0x1db2089c0e30461 0x3e403640ad815a 0x111449840f9826a 0x29437d41158582) (w 0x47e1c98150814b 0x4ae0fb86f70971 0x13d4288822d0079 0x10dc21d8008807b)) (q (w 0xf624b803c826f 0x12fc02285fd12fe 0x21542618858808b 0x199c06680468273) (w 0x16e433e868311f6 0x11409c40478416 0x4e62ff81a6819b 0x2b6a063c323018d)))) (q (q (q (w 0x3f453541398272 0x22d4175846f0b8e 0x17da07ec00106aa 0x180c0d3413f8536) (w 0x53624d80f28287 0x445e80fd00a5 0x9a2029c76d0196 0x28c3a488c30112)) (q (w 0xe2c00088bd0a9e 0x2ba0a8c0071176 0x184c02f86c70202 0x1d9408e87b70f8e) (w 0xf1449a82a107be 0x18dc35586ef0076 0x170408f80a90d16 0x54442082b905e6))) (q (w 0x223c28e854f0716 0x1e4c029814d1176 0x32c26684c10996 0x1db445e88c5113e) (w 0x216400d88bf10e6 0x11400081390286 0x77 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,1581209),(2,1044931879700332583),(3,163),(4,14631420108),(5,14362271799),(6,123709958054086),(7,123709890871453),(8,1148541613527793821),(9,1013428677172764817),(10,835684),(12,9408875429216124600476),(13,15033172057),(14,9408875427566454497480),(15,9408875429215721939144),(16,212523987742980980700956184073507477238047535863595024),(17,3984960646211910934569),(18,68009456505855523372310553),(19,29319661241960341292097561),(20,140202699579596),(21,391236203768150426987643740182),(22,13208377720165559361615),(23,17046929436),(24,1148541614467653792),(25,14497153065),(26,123708548259985),(27,139650191466550),(28,2089306092919866334079714331009055),(29,1008924524232286261),(30,140202833838295),(31,32644797613789417134792777),(32,58337681383401670298542230),(33,8301904124666082246813),(34,14429167681),(35,51344007465686460214930986561232511001),(36,52),(37,108203214796074095909134377),(38,869295344135168150),(39,70622499146272974635121726990330511407),(42,1148541613528055960),(43,217895582830901704302031716372),(44,963857185367072791),(45,232759326963799318556794232857),(46,2109519168511405015395447467048965),(52,255041945365640239257001074710),(53,3800484190580992712726),(54,84122438541352),(55,65289410570970968496464004),(56,9408852908468805542033),(57,562188843859691843024933992267020354707511),(58,495202312986999510088120868889),(59,1866199586675567077483810079842326),(60,2150173128771892709854917366718489),(61,110511187370024),(62,1572991),(63,7181353014),(64,19608263120859801332292529906728214553),(65,17114603739),(66,2182495169631980346165557307152423405553301099159612456977),(67,14362550358),(68,1032476148755788941818222682132),(69,17047486560),(70,144296839413380026924446053385247345811476),(71,15099961385),(72,106114751766568),(73,106114751782952),(74,106114751537192),(75,123159664533590),(76,1531271707766267929),(77,15638011944),(78,869299192425750568),(79,4169428086949006450729),(80,15033958496),(81,869295344269369489),(82,628943061124525204929355169833),(83,26297272838395678129823769),(84,8458019850899463310195096807710745),(85,38002844989234405781991613984824363281728458375193),(86,15033171992),(88,65289410674554309950251048),(89,1491011),(90,294662374184427762097542471700),(92,11363446580123690803219),(93,11363464595622852763668),(94,124824616379946375282081811),(95,9371981879484845826089),(96,140202833797303),(98,11363577186163427287069),(99,11363446580124294914068),(100,693273021504043192436775895045),(102,123159732289629),(104,19607897928538539447156311339269521416),(107,93095183704129802221199385),(109,14647012049144898576388),(110,255046177048816334215395442708),(111,17946687563786840534433231559649992724),(112,6845628440),(115,7379409281793667956759),(118,13171227499347226894361),(119,123709689569481),(120,1182079708640582967405283165759939742068449300),(121,14497161256),(123,7516782656),(124,65287897933450026016735272),(125,1032469801304868081667202785300),(126,1148536115432972329),(127,7084265880767993774144),(129,25942836127355921462632722268036149248402267545620),(130,1387141124581662740),(131,2089306092920198375465342843650055),(132,13134550210374361587757),(133,107598567378292548068614221),(134,8301904132361858293800),(135,1013428677844066463),(136,140203169161399),(137,693275741587137333050879500313),(138,124826092412243085223190547),(140,34155954888302754861064221),(141,64681700777461364723982365),(145,963870386418819095),(147,217903743264660562530653118484),(148,29319698144455138075713561),(149,255046175978761046807904854036),(150,3434459057412439675039373589965673798035472390),(152,93393873249063318258499606),(155,123709689569425),(157,123709756727496),(159,1148544363716395151),(160,85772107948053),(162,1878101108091347026),(163,15033958464),(164,12214607926),(165,279805582444863568485305098260),(166,14430052392),(167,12281610264),(169,11437445230550093045801),(171,140202833797321),(173,13134568225872584286281),(175,117661167444052),(176,13422567496),(179,1008893184325640271),(190,255041945365640245854876196893),(194,215420307399721715249061290004),(196,2393542229418190921537392270819348),(202,279804977502451019539947102237),(203,77077507502610097900871830),(211,7516987485),(220,17047486590),(225,255042247670922653255986462727),(228,17946687563784723733513159056380076052),(241,99135754568056224505602065),(244,84628017435285879810891796),(262,732891939128536606404528775175),(265,7708197096851597733650432893681693),(267,105563586175004),(287,9408852893623184015517),(295,314465183129840303072923033622),(300,13134590743870720876585),(302,140200686051423),(304,26599504347340331794448413),(306,869299743725289634),(308,1030000268677159626225790165009),(313,37388918879635078670524512126503010368),(315,102762421346446116274118676),(316,1013431975908999321),(323,139652338950230),(331,250090487439953623464771133460),(332,631406850763947892354910445641),(333,16040902799),(338,79169199677481),(340,63140520557542755027839711481365241881),(368,819741999438700567),(371,2393557092557860819271238910451737),(378,869299743725125656),(381,93091014645392451370721300),(422,869299742987010207),(427,7121303503895436451997),(430,7895909108658213396501),(438,693273020434064476669653205009),(459,11363446580124630360089),(464,812120101642945080629511397444),(470,1603343596663906372),(472,972895730502393991),(475,419245489656327940694835022079388746301444),(476,732891031327367257607949852680),(482,59489605733910268203474826212166672452),(490,105562780344361),(491,767558491468895913001538101270),(492,26599578147827425514766365),(495,15053020595190753755202),(497,6287839162114339021945870062264345),(498,64683287237985198762532914),(499,19608019702233996569353259602680119304),(503,2089306092919866334079714331009046),(508,732894659248524227467590967313),(511,3416373),(519,693273021577825671729526317081),(522,267898914757487425874477988433085196714621089008336926),(524,3800421132487614603289),(549,2393557092255555536858890199359513),(551,139653412692070),(559,15089733919008555704326),(564,26296424243129542303227924),(593,8301940157310452310151),(596,470472527085176068175894863945),(601,9408663684156731105303),(602,12214853686),(605,900803498021822473),(606,8301904132362663641245),(624,11363446580123690835993),(637,702645110995329048),(647,2576145825245727513674255190638600),(669,17282053251296826103403107055718154262),(672,32644244139403012659912733),(707,314470321470415540720478142508),(709,11437373172956055117849),(710,28317776302989068642133190450579977017154502541316),(720,14362091606),(733,314463369556634417250026561567),(743,255043456596755788029891911700),(744,7084198282787278888969),(757,8486502191785355886792),(768,107598235323386772274618404),(781,12544240881519320178708),(786,3547445),(788,255041944922882352690147565590),(798,3514649),(799,3547417),(805,3514653),(806,3547421),(815,17281748935912820717339922856696512520),(819,3481897),(821,3547433),(835,943342954769967026144683524116),(836,108202919607636518030991401),(841,3547447),(842,140202833617055),(844,1318510146938183532983522861252628),(848,1032474637598514405937420509204),(859,7969898751339095335045),(860,106115154436256),(886,139651399426120),(890,17047289928),(894,963880278937100359),(895,17046577236),(897,711652309847171095),(898,2080852),(903,1013398437381013534),(918,900803498022150168),(922,735367819133374444301720133673),(934,67963718123630520544414784668303507460),(945,2150190453584585897409895756611588),(993,262470492037476332793191841836),(1002,262463237744553761983627837444),(1072,869283245211238428),(1077,103367843446410118131081241),(1090,1866199586675050582155596822396948),(1107,32702415028987521927355516847590045967915260461060),(1114,140202632290487),(1129,1148524020670759074),(1133,869291495978688669),(1135,869298643609600157),(1137,38386973855493776128655380),(1139,3481957),(1141,7121267467951591915677),(1144,12214706230),(1147,3383639),(1149,3383607),(1152,140202833535135),(1166,9408708775684919787665),(1178,140202162528415),(1179,108207679151342560238952546),(1181,2548021),(1183,103366958029716727928602697),(1185,140200014766230),(1186,3416405),(1193,140200686051478),(1198,9408852893621573304462),(1203,2924885),(1207,3514709),(1213,3383655),(1217,9408852906269245431961),(1223,9408852893621774704797),(1242,1008889885857849365),(1248,3514711),(1254,10201341976),(1256,12885819489),(1258,1572961),(1261,794708),(1269,2080865),(1272,1013398437112578076),(1273,13422665800),(1284,14610298737421724516418),(1291,7121262956098378498064),(1292,3481929),(1301,1040484),(1302,140203706032311),(1304,1866199586675567090989660689842196),(1314,869299739899117598),(1316,9371765728147973546037),(1318,36876222391329613047832605),(1321,140200014766233),(1333,128108541313065),(1344,125732122559049518329397256),(1352,262471398990104467996261335084),(1353,126457259827241),(1354,31133234447846165530722324),(1359,1029997546822997900654601773073),(1360,139648178200600),(1363,103366958002694579468787734),(1364,17046896664),(1365,9408852906269245825184),(1374,8302021240249377882269),(1375,19608019699752977633698428442313408531),(1389,15033426016),(1393,767558489956262898957153460249),(1397,2080833),(1399,17047224384),(1405,2080960),(1407,126456051982423),(1412,17281748935912820717348933904443293704),(1419,13134550210374361784393),(1452,11363464596172743024660),(1459,1148548761964232863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569932 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x62418b83410f85 0x38c1ef845f00ae 0x117c191805680a7 0x14e07183df00a6) (w 0xe2c2a780a91501 0x144420b85ea80af 0x3624b8001001a 0xbe38284cd005d)) (q (w 0x1d2c044838b04d1 0x124400088d5002a 0x15c031874e802b 0x17e2488a2b0bf2) (w 0x1c475809104c9 0x17c17984b4815f 0x2924031805680bf 0x5402f88cf0ea2))) (q (q (w 0x2aa437a80cb0922 0x146c2138705015e 0xbc00981d7021a 0x152c00684f30012) (w 0x125c0a685c70276 0x1c25f803b007a 0xec01e804515de 0x13ec3b44009897e)) (q (w 0x12fc01e802e801b 0x29ac2e340138076 0x2af40778032802b 0x125c00981d70a36) (w 0x2601d8009097e 0x24009c03d15dd 0x2625f803b008a 0xbe00480030199)))) (q (q (q (w 0xba01dc0231069 0x11400480030026 0x15d406f4009897e 0xbe00388d28027) (w 0x236a01ec0070699 0x1c46f4045800e 0x17e00388ea80af 0x263a021c0070085)) (q (w 0x1c05140cd800e 0x40600383568147 0x8fa08ec0071239 0x1c020411f800e) (w 0x436003810c8083 0xf5a003c0070979 0x38c06285c11276 0x38e21483a0818b))) (q (q (w 0x1b201ec03d06e5 0x1b6099812f01a6 0x1140e080910079 0x125c2fd8ada807b) (w 0x212a069c4970372 0x221408980d912a6 0x84051879c8227 0xbcc162812f9096)) (q (w 0x1efc07181a50226 0x56c58b874f126a 0x193450c88e703c6 0x37436386c30c7e) (w 0xe2c2a782770a3a 0x220c46c89d1119a 0x244ed860311aa 0x34e069847f0002))))) (q (q (q (q (w 0x273406980cb13b5 0x259c1d640d382c2 0x22ec099c38b08b2 0x22f44618139936a) (w 0x24069888f113e 0x34e24b847f0002 0xbcc162812f0e9d 0x44c07181e302b6)) (q (w 0x18fc3268a1911ce 0x69436386c307ea 0x9dc06e838b0052 0x22a400e87bf0196) (w 0x23644418493126a 0x274400088d50a9e 0x27ac0048603119a 0x760b089cd01a6))) (q (q (w 0xa606584910265 0x43206ec8ab119e 0x372057c1d7015e 0x2a84000844f0bf2) (w 0x4142c640dd8012 0xae41798115009e 0x25ec06585c90b72 0x282406d8120809f)) (q (w 0x564010813d00c6 0x1efc3ce83250336 0x2364441810f015e 0x7f4027884b00fa) (w 0x18040ad8109162e 0x25ec50c88e7078a 0x1a4c31f86250c9a 0x116436386bd0d86)))) (q (q (q (w 0x23342a7851d0716 0x22a42dc80cb0922 0x230c44188d911c2 0x2406e877711aa) (w 0x8600e80d30002 0x6c45e8139113d 0x2154014885a809f 0x400f804e8053)) (q (w 0x13c00f88c2809f 0x34c00080090042 0x7c37a4009803a 0x34c0008009111e) (w 0x34c0194009803a 0xc4ea40098012 0x7600480030142 0x7400f800315f5))) (q (q (w 0x26004849f0002 0x4c463401d829a 0x2fa009c0010a96 0xefc07b801d0002) (w 0x17e407b401f8012 0x12c3ea4021877e 0x83406381050172 0x5c335862512f6)) (q (w 0x29437586e1016a 0x7dc12c85750a3a 0x22ac46780cb0762 0x235c443884d0aaa) (w 0x126c00082ff0042 0x116c03f83bf01ee 0xefc07b801f1542 0x5e575801d0012)))))) (q (q (q (q (q (w 0x7e1df860301ed 0x3f43af809f0edd 0x3dc00087710ec2 0x3143ca4021877e) (w 0xc40e681d70f72 0x22ec42d88431142 0x1e5a019c2ff118e 0x32c0eb86870552)) (q (w 0x12e45e88a30062 0xc41fc84e1142d 0x1bac420866b0c4a 0xbfc02582590046) (w 0x8e2ba855b03ee 0x15d4011803b10b9 0xefc07b80010066 0x15442c40218042))) (q (q (w 0x8600f802101fa 0x181401040238c0e 0xc402a88c28063 0x5c01083670046) (w 0x219200bc009003a 0xc1df80f70bf2 0x20d40608146803b 0x38400e885b013e)) (q (w 0xc08b83bf01ee 0x86302801d829a 0x2382011c009002e 0x5c00e80230bfa) (w 0x181c00e40238012 0x740ab88c2803b 0x2400b80230042 0xf4080810c8013)))) (q (q (q (w 0x18940968536802f 0x3ec36385b30dde 0xc94266809904c2 0x9a00ec4410196) (w 0x1104526402185e6 0x17841a383b68047 0x31c08285870bda 0x18fc31287290192)) (q (w 0x132c26086d31382 0x1724274824f10d6 0x32c220810701ca 0x23dc55382ca804f) (w 0x49431b863507fe 0xbc4105853a8063 0x24c02b40338572 0x1cd201dc045007a))) (q (q (w 0xf62ae83b90716 0x22a022c0eb0c51 0x242d0404b93d6 0x18e0018854809f) (w 0xc43182ef07c9 0xae430181290eee 0x52402784870012 0x2354243829880fb)) (q (w 0x275446683550002 0x13c03e804b0c06 0x13c301879c809f 0x2743a4404f82c2) (w 0x6640d6832f10b2 0x106409384690c52 0x6c00088bd01d6 0x12a203ec3250186))))) (q (q (q (q (w 0x6c42c88bb06aa 0x1f44208001117a 0x3644a187b680ff 0x6c03f862905ce) (w 0x210400088bd0b7e 0x22d442c407f80fa 0x230c03f84d50c0a 0x22b43c9807d1082)) (q (w 0x12c00480ad111e 0xc3bc404b809e 0xc41a404f90ca 0xc42d407d8ebe) (w 0x18c3b4407f8ede 0x12c303801e80c7 0x251404c889e803f 0x254002408b8c6e))) (q (q (w 0x23ec1eb82df0136 0x1443a483970cfa 0x22c2078125035a 0x6c15c82f301d6) (w 0x445e85bf0186 0x153449b400590b2 0x22ec51682e90a3a 0x1af4462897b06aa)) (q (w 0x16fc44f80990bf2 0x144208001117a 0x22b43c9860510b2 0x12c00f80ad1186) (w 0x46c44640058012 0x400488b71162 0x17e403988aa803f 0x122c1d185530056)))) (q (q (q (w 0x25bc04c888b1146 0x2ec234867d0d0a 0xc94061800101d6 0x20f408c88428057) (w 0x4015883b108a 0xf5c0f488928057 0x19f434288fb0c7a 0x20f2025c0eb0176)) (q (w 0xe8c01880e9003a 0x20ec422848b00ce 0x23c549804b108e 0x7c57f80b30186) (w 0x1d3a00ec3250002 0x6640d68377012a 0x122c2348127065e 0xac07b884b10c6))) (q (q (w 0x7c0618325003a 0x97449f401d800a 0x40ca88c7119e 0x2f43a6402b8882) (w 0x1a541ef87b101ce 0x8c08581fd0b96 0x14742a6802d0426 0x224c44d889113e6)) (q (w 0x1c840158867112a 0x25bc47b897b11ce 0x13342fc86bd0d86 0x57c22084850132) (w 0x8e08b80010012 0x217442a84cd0051 0x7c000802310a6 0x1efc0e6804c8047))))))) (q (q (q (q (q (q (w 0x133454a80d901ca 0x235407b88631152 0x30c00f801d0046 0x1daa00ec0050002) (w 0xd6c09f401f810e 0x364381895d09fa 0x8c2fc8a488047 0x50454a848307b2)) (q (w 0x1d7c15c800d0ed2 0x38400080030ece 0x1400e8009003e 0x15fc5b387aa801b) (w 0xf5c344832f01ea 0x16fc47d897b02a6 0x46403f4029811e 0x3442988550057))) (q (q (w 0x1dda006c01d01c2 0x53a016c8630006 0xc3b3802b8056 0xac429403181c2) (w 0x384016800d0062 0x76302800d803a 0x22dc44c80451095 0x4004801d11aa)) (q (w 0x2404575402b801a 0x235431480e50f7e 0x181445b88990002 0x3400280090056) (w 0x22a424183e48057 0x7444c82b905de 0x34004802b003e 0x1efc52988e08063)))) (q (q (q (w 0x212c454817d0bfa 0x235444c87770062 0x34015801f003a 0x3ca006c0010012) (w 0x12141ec401d8942 0x20fc04f88ae8057 0xc600080091162 0x82c5ac80eb0261)) (q (w 0x3b412c40458572 0xae4015404b83ee 0x1502015c8451146 0x20f4220848511e2) (w 0xc94061802b008a 0xae0008aff011e 0x1f4070809f00fd 0x74018802b008b))) (q (q (w 0x722015c3bf01ee 0x1554457857503ee 0xd74458876b113a 0x23c0008009010e) (w 0x4c2e34031803a 0x445184cd090a 0x4e061808f0942 0x15e4377805d114d)) (q (w 0xaec15e859d0b32 0xf642a080fb0b66 0x232422084cd090a 0x30c19288771142) (w 0x4c02585550b7e 0x52c03f4013811e 0x4c070814f019e 0xac00e808f0062))))) (q (q (q (q (w 0x1400683bf01ee 0xae3028013864a 0xc6002801d0019 0x1d8c0bd83a7157d) (w 0xccc08184d502b2 0x6cc04286990676 0x1d3c1ea87bf0032 0x192c01a89830212)) (q (w 0x1a143bb866711ce 0xe441c984850d06 0x154407882fb0256 0x3bc466851d03ee) (w 0x33c2668aeb0106 0x236445b85bf1152 0x23c01588d51106 0xc9400983670062))) (q (q (w 0x4004800d0942 0x1784053400d800a 0x1052009c3a30b9e 0x132c26085f90dde) (w 0x4cc044803f01ca 0x1e5428e857500d6 0x142c00e878d0aa6 0x1e5c2df87990f12)) (q (w 0xc3a984850002 0xae04f808c8033 0x15d407885e101bd 0x6404785550f2a) (w 0x1d4c3c78141090a 0x1e5c00487910006 0x85c3cc87890002 0x16006879d000a)))) (q (q (q (w 0x360de80f900d9 0x661bb835900ad 0xf8a018c3530be9 0x214a01ac5bf05fe) (w 0xe201fc7670006 0x1eaa01cc2b905e2 0xfbc01c87030006 0xc3aa40398572)) (q (w 0x2404b404b8f56 0x14630180ac809b 0xbcc225816700a5 0x472029c4c10996) (w 0x6843a480950032 0xec3db88c50332 0x640298a308033 0x70c2fc803b0f6e))) (q (q (w 0x21cc15c82f301d6 0x45c4da88bf0036 0x110400088bd0b7e 0x17e408888c48033) (w 0x6600080191082 0x10426a80d907cd 0x5543db88610062 0x445e85bf0036)) (q (w 0x2a4403b403186aa 0x7c410383ff020a 0x197c584863702ce 0x3941b681a107ce) (w 0x184153803102e6 0x17e446280a30e92 0xbfc2aa802b1082 0x26d42df84410032)))))) (q (q (q (q (q (w 0x6c45f889f10b2 0x13430188bd10e6 0x1440028001022e 0x12cc47040198c0a) (w 0x32c471884b152a 0x3dc01683a30042 0x2445b800111aa 0x6446181a71152)) (q (w 0x6600c88c30c0e 0xbc1ac80910085 0x1408687050037 0x47c37f40218032) (w 0x44518419107a 0x222c0088704805f 0x21540eb8021005e 0x14004889d00c6))) (q (q (w 0x2a445740218032 0x2c1798ae30d16 0xcbc41f87b50572 0x124408680af002e) (w 0x22c43b5888d10ae 0x140008009010e 0x222017c0210032 0x162c040868b0ab2)) (q (w 0x2bc1978aff108a 0x21740658485021a 0x21ec46880e11126 0x32c00940318002) (w 0xb8403588428027 0xc400988350076 0x8401780050032 0x394035885a8027)))) (q (q (q (w 0x3406a80fe8077 0x5c3b084a500da 0x1fa006c70f0096 0x12e07a804380d6) (w 0x20d2026c0030ebe 0x10a025c04d0096 0x12944f8806d01b2 0x3402580af0ec2)) (q (w 0x84017803102aa 0x1eaa006c0050032 0x17e401d88651202 0xc40068013015e) (w 0x1400c8021005e 0x20ec0128080801b 0x214c08680af065e 0x3444a8867007e))) (q (q (w 0x1401780310b7e 0x2192006c0210032 0x32009c5f900aa 0x162006c019003a) (w 0x11c06888b9019a 0xae400580d70416 0x21bc00c808f000a 0x19c00088b11166)) (q (w 0x47c143400b8012 0x215c248800b107e 0x640028009111a 0x2e01080cb001a) (w 0x1e4422811f089d 0x142c468889310ba 0xa6c5b3401d8002 0x17e44268a4512ba))))) (q (q (q (q (w 0x20d406c80e50246 0x4004841900d2 0x96010800d0032 0x7401280751075) (w 0x64010800d0016 0xd840cb4025800a 0x2914020402f89fa 0xbc432403185a6)) (q (w 0x1c3c2fc80310f56 0x403480d901ca 0x214c08f86ec805f 0x2c00e8025005e) (w 0x340108019000a 0xcc011804e8017 0x4001875f0bf2 0xf3200ec0e10746))) (q (q (w 0x1aa421381370ba2 0x20c01484fd04f2 0xe42fc89f1009e 0x23c00e88350ec2) (w 0x143a00ec0e10746 0x1cb425d804f01b2 0xbd4051811f0082 0x38401f800303ae)) (q (w 0x1d8425280148007 0xfc241801d0006 0x24549800b003e 0x6400281550002) (w 0xa1a001c00d0042 0x2442b81d70022 0x2e0018019000a 0x145428c84cf01dd)))) (q (q (q (w 0x21140eb805b09aa 0x1214250800110ba 0xd40a2868a802b 0x2cc06584410056) (w 0x75c0088036803b 0x2bfc00a801d106a 0x1a8454f40158002 0x1d2c2a5857503ee)) (q (w 0x28c2e388c7053a 0x442e81d700be 0x197a00ec4a1011e 0x1d440fb80e500c2) (w 0xd4c2fc88cf0f82 0x28c14e86b9000e 0x23c0eb811f00be 0x4c2aa84850196))) (q (q (w 0x45c0658015003a 0xc0068021000a 0x13a003c00b0032 0x9ca005c11f0bf2) (w 0x2c3b089f10946 0xc2508007008a 0x640028155001a 0x2aac00740038c0a)) (q (w 0x1e0ea8071026e 0x212c3df82f30b75 0x2e24280af002e 0x3643df83530081) (w 0x23403480271096 0x220c005808f052e 0x446a85bf11b2 0x75c07b84850196)))))))) (q (q (q (q (w 0x6c086400b90c6 0x23408f884a801b 0x2384006808f052e 0x235407b88630016) (w 0x32c46c88830002 0x22a42fe800b890a 0x140018009116e 0x2ac30d400d8032)) (q (w 0x14741c580a90a9e 0x1bf444c80a7119a 0x32c441800111aa 0x2c17e831d090a) (w 0x1400488b71152 0x45c02a80190006 0x22dc454800b06ce 0x3447080050012))) (q (q (w 0x2332005c0190006 0x446a800d80d6 0x2dc0c287be801f 0x4d403782ef0672) (w 0x2c403d86b71096 0x364016800f1132 0x2262007c77700da 0x3c4708011001a)) (q (w 0x446a806d01b2 0x63bb81d1094a 0xc00585fd0059 0x19401e88cc801b) (w 0x1c44c874f054a 0x3447080830022 0x12940e88001011e 0x2c0168777063a)))) (w 0x6400188b71152 0x248009000a 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h62 h64 h92 h120 h122 h124
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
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
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569932 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4020,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z934 u90 90) u114 114),(R u101 Z1933 101),(R u64 Z3274 64)⟩,⟨⟨Z261,Z4094,Z261,Z261⟩,(R u21 Z1140 21),Z2224,Z3566⟩,⟨Z544,Z1411,Z2425,Z3830⟩,⟨Z743,(R u37 (R u1 Z1677 1) 37),Z2811,Z3943⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4038 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,Z980,(R u101 Z1998 101),Z3331⟩,⟨⟨Z398,(R (R Z4116 u106 106) u114 114),Z398,Z398⟩,Z1195,(R u124 Z2266 124),Z3639⟩,⟨Z587,Z1517,Z2551,Z3878⟩,⟨Z782,Z1771,Z2882,Z3961⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4056,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1022,(R u57 Z2067 57),Z3445⟩,⟨⟨Z470,Z4136,Z470,Z470⟩,(R u57 Z1251 57),(R u62 Z2335 62),Z3710⟩,⟨(R Z644 u5 5),Z1570,Z2639,Z3905⟩,⟨Z806,Z1820,(R u57 Z3014 57),Z3980⟩⟩,⟨⟨⟨Z158,Z4074,Z158,Z158⟩,(R u85 Z1069 85),Z2191,Z3505⟩,⟨⟨Z517,(R Z4164 u120 120),Z517,Z517⟩,Z1366,Z2394,Z3775⟩,⟨Z701,Z1598,(R u124 Z2681 124),Z3925⟩,⟨Z830,(R u101 Z1889 101),(R u64 (R u62 Z3174 62) 64),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4024,(R u65 Z23 65),(R u65 Z23 65)⟩,Z944,Z1958,(R u64 Z3284 64)⟩,⟨⟨Z291,Z4102,Z291,Z291⟩,(R u21 Z1144 21),Z2230,Z3572⟩,⟨Z548,(R u21 Z1461 21),Z2434,Z3837⟩,⟨Z753,Z1724,Z2824,Z3947⟩⟩,⟨⟨⟨Z61,(R (R Z4042 u90 90) u114 114),Z61,Z61⟩,Z989,Z2016,Z3353⟩,⟨⟨Z406,(R (R Z4120 u106 106) u120 120),Z406,Z406⟩,Z1206,(R Z2271 u106 106),Z3652⟩,⟨Z591,Z1529,(R Z2565 u58 58),Z3885⟩,⟨Z786,Z1785,(R u57 Z2922 57),Z3965⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4060,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1037 u92 92),(R u57 Z2080 57),Z3454⟩,⟨⟨Z474,(R Z4142 u114 114),Z474,Z474⟩,(R Z1310 u58 58),(R u62 Z2345 62),Z3716⟩,⟨Z657,Z1577,(R (R Z2646 u113 113) u123 123),Z3909⟩,⟨Z811,Z1841,(R u62 (R u57 Z3106 57) 62),(R Z3984 u90 90)⟩⟩,⟨⟨⟨Z164,Z4080,Z164,Z164⟩,(R u21 Z1078 21),Z2195,Z3514⟩,⟨Z521,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2401,Z3782⟩,⟨Z718,Z1627,(R (R Z2696 u114 114) u120 120),(R Z3929 u106 106)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),(R u64 Z3219 64),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,Z956,(R u37 Z1969 37),Z3321⟩,⟨⟨Z305,(R Z4106 u114 114),Z305,Z305⟩,(R u85 Z1159 85),Z2238,Z3578⟩,⟨Z558,(R u85 Z1487 85),(R Z2482 u128 128),Z3854⟩,⟨Z772,Z1729,Z2850,Z3951⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4046 u90 90) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1000,Z2030,Z3408⟩,⟨⟨(R u65 Z434 65),Z4126,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1222,(R u37 Z2291 37),Z3660⟩,⟨(R Z615 u92 92),Z1554,Z2604,Z3897⟩,⟨Z790,Z1800,(R u57 Z2926 57),Z3969⟩⟩,⟨⟨⟨Z141,Z4066,Z141,Z141⟩,(R u21 Z1050 21),(R Z2138 u58 58),Z3462⟩,⟨⟨Z479,Z4148,Z479,Z479⟩,(R Z1314 u58 58),Z2370,Z3722⟩,⟨(R Z669 u69 69),Z1584,Z2651,Z3917⟩,⟨Z816,Z1850,(R u64 (R u62 Z3160 62) 64),Z3988⟩⟩,⟨⟨⟨Z178,Z4084,Z178,Z178⟩,(R u21 Z1086 21),Z2205,Z3521⟩,⟨Z528,Z1396,Z2412,Z3787⟩,⟨Z723,(R (R Z1654 u92 92) u128 128),(R u37 (R u21 Z2720 21) 37),Z3933⟩,⟨Z894,(R u101 Z1901 101),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4034 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,Z967,(R u101 Z1986 101),Z3326⟩,⟨⟨(R Z352 u69 69),(R Z4110 u120 120),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1170 85),Z2256,Z3616⟩,⟨Z567,(R u62 Z1510 62),(R Z2486 u128 128),Z3873⟩,⟨Z777,Z1751,(R u64 Z2861 64),Z3955⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4052,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1012,Z2048,Z3434⟩,⟨⟨Z462,Z4132,Z462,Z462⟩,(R u57 Z1239 57),(R u101 Z2311 101),Z3668⟩,⟨Z619,Z1560,Z2619,(R Z3901 u90 90)⟩,⟨Z795,Z1813,(R u57 Z3010 57),(R Z3973 u114 114)⟩⟩,⟨⟨⟨Z151,Z4070,Z151,Z151⟩,(R u85 Z1064 85),(R Z2143 u58 58),Z3488⟩,⟨⟨Z512,(R Z4154 u120 120),Z512,Z512⟩,Z1362,Z2387,Z3752⟩,⟨Z694,Z1588,Z2659,Z3921⟩,⟨Z820,Z1866,(R u62 Z3167 62),(R Z3995 u106 106)⟩⟩,⟨⟨⟨Z185,(R Z4088 u114 114),Z185,Z185⟩,(R u85 Z1107 85),(R (R Z2219 u105 105) u123 123),Z3540⟩,⟨Z539,Z1402,Z2416,Z3820⟩,⟨Z734,(R (R Z1658 u92 92) u128 128),(R u62 Z2768 62),Z3939⟩,⟨Z899,(R u37 Z1911 37),(R u64 (R u62 Z3266 62) 64),Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4021,(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,(R u101 Z1935 101),(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z262,(R Z4095 u120 120),Z262,Z262⟩,(R u21 Z1141 21),Z2225,Z3568⟩,⟨Z545,Z1447,Z2426,Z3832⟩,⟨Z747,(R u37 (R u1 Z1678 1) 37),Z2812,(R Z3944 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4039 u90 90) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,Z983,(R u101 Z1999 101),Z3337⟩,⟨⟨Z401,(R Z4117 u106 106),Z401,Z401⟩,Z1199,Z2267,Z3645⟩,⟨Z588,(R u62 Z1518 62),Z2557,Z3879⟩,⟨Z783,Z1773,(R u57 Z2919 57),Z3962⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4057 u114 114),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1025,(R u57 Z2070 57),Z3446⟩,⟨⟨Z471,(R Z4137 u120 120),Z471,Z471⟩,Z1296,(R u62 Z2341 62),Z3712⟩,⟨Z647,Z1571,(R (R Z2641 u113 113) u123 123),Z3906⟩,⟨Z807,Z1822,(R u57 Z3015 57),Z3981⟩⟩,⟨⟨⟨Z159,(R Z4075 u120 120),Z159,Z159⟩,(R u85 Z1073 85),Z2192,Z3508⟩,⟨Z518,Z1367,Z2395,Z3776⟩,⟨Z703,Z1600,(R u124 Z2682 124),Z3926⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),(R u62 Z3178 62),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4025,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,(R u37 Z1959 37),Z3317⟩,⟨⟨(R Z296 u69 69),(R Z4103 u106 106),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1154,Z2232,Z3574⟩,⟨Z554,(R u21 Z1467 21),Z2435,Z3839⟩,⟨Z762,Z1726,Z2829,Z3948⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4043 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,Z992,Z2017,Z3372⟩,⟨⟨(R u1 Z408 1),(R Z4123 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1213,Z2276,Z3653⟩,⟨Z598,Z1540,(R Z2566 u58 58),Z3886⟩,⟨Z787,Z1788,(R u57 Z2923 57),Z3966⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4061 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1039 u92 92),(R u57 Z2083 57),Z3456⟩,⟨⟨Z475,(R Z4143 u114 114),Z475,Z475⟩,(R Z1311 u58 58),(R u62 Z2346 62),Z3718⟩,⟨Z660,Z1580,Z2647,Z3911⟩,⟨Z812,Z1842,(R u62 (R u57 Z3111 57) 62),Z3985⟩⟩,⟨⟨⟨Z172,(R Z4081 u106 106),Z172,Z172⟩,(R u21 Z1080 21),Z2196,Z3515⟩,⟨Z522,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2406,Z3783⟩,⟨Z719,Z1634,(R u37 (R u21 Z2710 21) 37),Z3930⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1895 101),(R u64 Z3221 64),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4029,(R u65 Z32 65),(R u65 Z32 65)⟩,Z957,(R u37 Z1970 37),Z3322⟩,⟨⟨Z308,Z4107,Z308,Z308⟩,(R u85 Z1166 85),Z2241,Z3579⟩,⟨Z559,(R (R Z1496 u89 89) u125 125),Z2483,Z3861⟩,⟨Z773,Z1732,(R Z2853 u120 120),Z3952⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4049 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1007,Z2031,Z3410⟩,⟨⟨(R u65 Z437 65),Z4127,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1225,(R u37 Z2296 37),Z3661⟩,⟨(R Z616 u92 92),Z1556,Z2615,Z3898⟩,⟨Z791,Z1801,(R u57 Z2927 57),(R Z3970 u106 106)⟩⟩,⟨⟨⟨Z148,Z4067,Z148,Z148⟩,(R u21 (R Z1059 u5 5) 21),(R Z2140 u58 58),Z3463⟩,⟨⟨Z486,Z4149,Z486,Z486⟩,Z1341,(R (R Z2380 u106 106) u126 126),Z3724⟩,⟨(R Z670 u69 69),Z1585,Z2653,Z3918⟩,⟨Z817,Z1853,(R u64 (R u62 Z3161 62) 64),Z3991⟩⟩,⟨⟨⟨Z181,Z4085,Z181,Z181⟩,(R u85 Z1103 85),Z2214,Z3522⟩,⟨Z529,Z1397,Z2413,Z3789⟩,⟨Z724,(R (R Z1655 u92 92) u128 128),(R u101 (R u85 Z2742 85) 101),Z3934⟩,⟨Z896,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4009 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4035 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,(R u101 Z1987 101),Z3327⟩,⟨⟨Z353,Z4113,Z353,Z353⟩,(R u85 Z1171 85),(R u124 Z2257 124),Z3620⟩,⟨Z570,Z1512,(R Z2487 u128 128),Z3875⟩,⟨Z778,(R (R Z1763 u106 106) u114 114),Z2862,Z3956⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4053,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1013,Z2052,Z3436⟩,⟨⟨Z463,(R Z4133 u114 114),Z463,Z463⟩,(R u57 Z1242 57),(R u101 Z2317 101),Z3670⟩,⟨Z621,Z1561,Z2626,Z3902⟩,⟨Z796,Z1814,(R u57 Z3011 57),Z3974⟩⟩,⟨⟨⟨Z154,(R Z4071 u114 114),Z154,Z154⟩,(R u85 Z1065 85),Z2170,Z3491⟩,⟨⟨Z513,(R Z4155 u120 120),Z513,Z513⟩,Z1363,Z2388,Z3756⟩,⟨Z696,Z1589,Z2660,Z3922⟩,⟨Z821,Z1868,(R u62 Z3168 62),(R Z3996 u106 106)⟩⟩,⟨⟨⟨Z187,Z4089,Z187,Z187⟩,(R u21 Z1130 21),(R (R Z2220 u105 105) u123 123),Z3545⟩,⟨Z541,Z1405,Z2417,Z3823⟩,⟨Z736,Z1659,(R u62 Z2770 62),Z3940⟩,⟨Z901,(R u37 Z1912 37),(R u64 (R u62 Z3267 62) 64),(R Z4017 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4022,(R u65 Z21 65),(R u65 Z21 65)⟩,Z941,(R u101 Z1936 101),(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R Z270 u5 5),(R Z4096 u120 120),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1142 21),Z2227,Z3569⟩,⟨Z546,(R u21 Z1449 21),Z2427,Z3833⟩,⟨Z749,(R u101 (R u65 Z1692 65) 101),Z2813,Z3945⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4040 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,Z985,(R u101 Z2000 101),Z3339⟩,⟨⟨Z404,(R Z4118 u106 106),Z404,Z404⟩,Z1200,(R u124 Z2268 124),Z3649⟩,⟨Z589,(R u62 Z1519 62),(R Z2562 u58 58),Z3881⟩,⟨Z784,Z1774,(R u57 Z2920 57),Z3963⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4058,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1034,(R u57 Z2074 57),Z3447⟩,⟨⟨Z472,Z4140,Z472,Z472⟩,Z1299,Z2342,Z3713⟩,⟨Z648,Z1572,(R (R Z2642 u113 113) u123 123),(R Z3907 u106 106)⟩,⟨Z809,Z1839,(R u124 (R u122 Z3092 122) 124),Z3982⟩⟩,⟨⟨⟨Z160,Z4078,Z160,Z160⟩,(R u85 (R Z1075 u69 69) 85),Z2193,Z3509⟩,⟨Z519,Z1384,Z2399,Z3778⟩,⟨Z715,Z1605,Z2683,Z3927⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),(R u62 (R Z3183 u58 58) 62),(R Z4001 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4026 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,Z946,(R u37 Z1960 37),Z3318⟩,⟨⟨(R Z298 u69 69),Z4104,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1156 85),Z2234,Z3575⟩,⟨Z556,(R u85 Z1475 85),Z2457,Z3840⟩,⟨Z766,Z1727,Z2830,Z3949⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4044 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,Z997,Z2028,Z3375⟩,⟨⟨(R u1 Z421 1),Z4124,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1216,(R u37 Z2278 37),Z3656⟩,⟨(R Z612 u92 92),(R (R Z1551 u90 90) u126 126),(R Z2567 u58 58),Z3895⟩,⟨Z788,Z1796,(R u57 Z2924 57),Z3967⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4064,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1040 u92 92),Z2128,Z3458⟩,⟨⟨Z476,(R (R Z4144 u114 114) u120 120),Z476,Z476⟩,(R Z1312 u58 58),(R u62 Z2348 62),Z3719⟩,⟨(R Z665 u69 69),Z1582,Z2648,Z3913⟩,⟨Z813,Z1843,(R u62 (R u57 Z3112 57) 62),Z3986⟩⟩,⟨⟨⟨Z175,(R Z4082 u106 106),Z175,Z175⟩,(R u21 Z1081 21),Z2201,Z3517⟩,⟨Z524,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2409,Z3784⟩,⟨Z720,Z1640,(R u37 (R u21 Z2716 21) 37),Z3931⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1896 101),Z3237,Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4030 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z959,(R u37 Z1972 37),Z3323⟩,⟨⟨Z309,Z4108,Z309,Z309⟩,(R u85 Z1168 85),Z2254,Z3610⟩,⟨Z564,Z1500,(R Z2484 u128 128),Z3866⟩,⟨Z774,Z1734,(R Z2855 u120 120),(R Z3953 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4050,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1010,Z2042,Z3432⟩,⟨⟨(R u65 Z443 65),Z4128,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1230 u120 120),Z2299,Z3663⟩,⟨(R Z617 u92 92),Z1558,Z2616,Z3899⟩,⟨Z793,Z1808,(R u57 Z2928 57),Z3971⟩⟩,⟨⟨⟨Z149,(R Z4068 u106 106),Z149,Z149⟩,(R u85 Z1060 85),(R Z2141 u58 58),Z3465⟩,⟨⟨Z496,(R Z4150 u120 120),Z496,Z496⟩,Z1349,Z2382,Z3735⟩,⟨Z671,Z1586,Z2654,Z3919⟩,⟨Z818,Z1854,(R u64 (R u62 Z3162 62) 64),Z3993⟩⟩,⟨⟨⟨Z182,Z4086,Z182,Z182⟩,(R u85 Z1104 85),(R (R Z2217 u105 105) u123 123),Z3524⟩,⟨Z531,Z1399,Z2414,Z3791⟩,⟨Z725,(R Z1656 u128 128),(R u62 Z2764 62),Z3935⟩,⟨Z897,Z1905,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4010 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4036 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,Z971,(R u101 Z1995 101),Z3328⟩,⟨⟨Z365,(R Z4114 u106 106),Z365,Z365⟩,Z1182,Z2258,Z3632⟩,⟨Z579,(R u62 Z1513 62),(R u57 Z2490 57),Z3876⟩,⟨Z779,Z1765,(R u64 Z2874 64),(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4054 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1014,Z2055,Z3437⟩,⟨⟨Z465,Z4134,Z465,Z465⟩,(R u57 Z1245 57),(R (R Z2325 u105 105) u125 125),Z3707⟩,⟨Z622,Z1565,Z2627,Z3903⟩,⟨Z804,Z1817,(R u57 Z3012 57),Z3976⟩⟩,⟨⟨⟨Z155,Z4072,Z155,Z155⟩,(R u85 Z1066 85),Z2187,Z3500⟩,⟨⟨Z515,Z4160,Z515,Z515⟩,Z1364,Z2389,Z3759⟩,⟨Z697,Z1592,Z2663,(R Z3923 u90 90)⟩,⟨Z822,Z1869,(R u64 (R u62 Z3172 62) 64),Z3997⟩⟩,⟨⟨⟨Z190,Z4090,Z190,Z190⟩,(R u21 Z1131 21),(R (R Z2222 u105 105) u123 123),Z3563⟩,⟨Z542,Z1406,Z2418,Z3827⟩,⟨Z737,(R u37 (R u1 Z1666 1) 37),(R u62 Z2771 62),Z3941⟩,⟨Z903,(R u37 Z1915 37),(R u64 (R u62 Z3268 62) 64),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4023 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,Z943,(R u101 Z1940 101),(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z288,Z4101,Z288,Z288⟩,(R u21 Z1143 21),Z2228,Z3570⟩,⟨Z547,(R u21 Z1452 21),Z2430,Z3835⟩,⟨Z751,(R u101 (R u65 Z1698 65) 101),Z2823,Z3946⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4041 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,Z988,Z2011,Z3341⟩,⟨⟨Z405,(R Z4119 u106 106),Z405,Z405⟩,Z1201,(R u124 Z2269 124),Z3651⟩,⟨Z590,(R u62 Z1520 62),(R Z2563 u58 58),Z3883⟩,⟨Z785,Z1782,(R u57 Z2921 57),(R Z3964 u90 90)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4059,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1036 u92 92),(R u57 Z2076 57),Z3452⟩,⟨⟨Z473,(R Z4141 u114 114),Z473,Z473⟩,Z1302,(R u62 Z2343 62),Z3715⟩,⟨Z651,Z1573,(R (R Z2644 u113 113) u123 123),Z3908⟩,⟨Z810,Z1840,(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),(R Z3983 u90 90)⟩⟩,⟨⟨⟨Z161,Z4079,Z161,Z161⟩,Z1076,Z2194,Z3512⟩,⟨Z520,(R (R Z1388 u89 89) u92 92),Z2400,Z3780⟩,⟨Z716,Z1606,(R u124 Z2693 124),Z3928⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1892 101),Z3211,(R Z4002 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4027,(R u65 Z27 65),(R u65 Z27 65)⟩,Z954,(R u37 Z1961 37),Z3319⟩,⟨⟨Z300,Z4105,Z300,Z300⟩,(R u85 Z1157 85),Z2236,Z3577⟩,⟨Z557,(R u85 Z1481 85),Z2465,Z3841⟩,⟨Z771,Z1728,Z2849,(R Z3950 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4045 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,Z999,Z2029,Z3401⟩,⟨⟨Z429,(R Z4125 u114 114),Z429,Z429⟩,Z1219,(R u37 Z2287 37),Z3658⟩,⟨(R Z614 u92 92),Z1553,Z2594,Z3896⟩,⟨Z789,Z1799,(R u57 Z2925 57),Z3968⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4065,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1041 u92 92),Z2132,Z3460⟩,⟨⟨Z478,(R Z4147 u114 114),Z478,Z478⟩,(R Z1313 u58 58),Z2359,Z3721⟩,⟨(R Z666 u69 69),Z1583,Z2650,(R Z3914 u120 120)⟩,⟨Z815,Z1844,(R u57 Z3124 57),Z3987⟩⟩,⟨⟨⟨Z176,Z4083,Z176,Z176⟩,(R u21 Z1085 21),Z2203,Z3519⟩,⟨Z525,Z1395,Z2411,Z3786⟩,⟨Z721,(R Z1653 u92 92),(R u37 (R u21 Z2719 21) 37),(R Z3932 u114 114)⟩,⟨Z883,(R u101 Z1898 101),Z3257,Z4007⟩⟩⟩,⟨⟨⟨⟨Z35,Z4033,Z35,Z35⟩,Z962,(R u101 Z1985 101),Z3325⟩,⟨⟨(R Z349 u69 69),Z4109,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),(R u124 Z2255 124),Z3615⟩,⟨Z565,(R u62 Z1507 62),(R Z2485 u128 128),Z3868⟩,⟨Z775,Z1735,(R Z2856 u120 120),Z3954⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4051,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1011,Z2046,Z3433⟩,⟨⟨Z459,(R Z4129 u120 120),Z459,Z459⟩,(R Z1231 u120 120),(R u101 Z2304 101),Z3665⟩,⟨Z618,Z1559,Z2618,Z3900⟩,⟨Z794,Z1811,(R (R u57 Z2929 57) u58 58),Z3972⟩⟩,⟨⟨⟨Z150,Z4069,Z150,Z150⟩,(R u85 Z1062 85),(R Z2142 u58 58),Z3467⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4153,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,Z1358,Z2383,Z3737⟩,⟨Z678,Z1587,Z2657,Z3920⟩,⟨Z819,Z1863,(R u62 Z3166 62),Z3994⟩⟩,⟨⟨⟨Z184,(R Z4087 u114 114),Z184,Z184⟩,(R u85 Z1105 85),(R Z2218 u105 105),Z3538⟩,⟨Z532,Z1400,Z2415,Z3792⟩,⟨Z727,(R (R Z1657 u92 92) u128 128),Z2765,(R Z3936 u120 120)⟩,⟨Z898,(R u37 Z1910 37),(R (R Z3261 u125 125) u128 128),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4037 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,Z972,(R u101 Z1996 101),Z3330⟩,⟨⟨Z385,(R Z4115 u106 106),Z385,Z385⟩,Z1189,(R u124 Z2259 124),Z3635⟩,⟨Z586,(R u62 Z1516 62),Z2548,Z3877⟩,⟨Z780,Z1770,(R u64 Z2879 64),Z3960⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4055,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1015,(R Z2060 u120 120),Z3439⟩,⟨⟨Z469,Z4135,Z469,Z469⟩,(R u57 Z1248 57),Z2329,Z3708⟩,⟨(R Z642 u5 5),Z1566,Z2630,Z3904⟩,⟨Z805,Z1818,(R u57 Z3013 57),(R Z3977 u120 120)⟩⟩,⟨⟨⟨Z156,Z4073,Z156,Z156⟩,(R u85 Z1068 85),Z2188,Z3501⟩,⟨⟨Z516,Z4161,Z516,Z516⟩,Z1365,Z2392,Z3763⟩,⟨Z698,Z1597,Z2666,Z3924⟩,⟨Z823,(R u37 (R Z1888 u5 5) 37),(R u64 (R u62 Z3173 62) 64),Z3998⟩⟩,⟨⟨⟨Z258,Z4092,Z258,Z258⟩,(R u21 Z1133 21),Z2223,Z3564⟩,⟨Z543,Z1408,Z2420,Z3829⟩,⟨Z740,(R u37 (R u1 Z1672 1) 37),Z2806,Z3942⟩,⟨Z906,(R u101 Z1932 101),(R u64 Z3272 64),Z4019⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
