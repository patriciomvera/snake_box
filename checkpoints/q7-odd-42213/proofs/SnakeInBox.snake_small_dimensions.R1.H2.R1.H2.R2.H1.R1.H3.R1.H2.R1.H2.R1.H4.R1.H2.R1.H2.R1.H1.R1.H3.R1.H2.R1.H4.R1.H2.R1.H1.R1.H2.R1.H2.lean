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
private def s2569932 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3408231) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954577) (lf 581699) (lf 59930162520101)) (node (node (lf 7379382255801213173892) (lf 15771828248) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 89464347826474012186542088) (lf 1794253) (lf 16040927441)) (node (node (lf 47830433718291) (lf 13087604776) (lf 47830433718291) (lf 47830433718291)) (lf 35737416605713) (lf 5839151123) (lf 3350935)) (node (node (lf 981886983952621714) (lf 123158724870216) (lf 981886983952621714) (lf 981886983952621714)) (lf 94905178124558541550665754) (lf 6241869853) (lf 3522869))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (lf 811043) (lf 109964384813188) (lf 131407277777095)) (node (node (lf 43433863667727) (lf 10469859356) (lf 43433863667727) (lf 43433863667727)) (lf 1417379) (lf 14832738501) (lf 811059)) (node (node (lf 87421443301511) (lf 14362001460) (lf 87421443301511) (lf 87421443301511)) (lf 11879653521) (lf 103367511432038939215151126) (lf 3358995)) (node (node (lf 34636831121435) (lf 14362173526) (lf 34636831121435) (lf 34636831121435)) (lf 106115557187741) (lf 69825498701911) (lf 3293509))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 11208351879) (lf 11208351879)) (lf 30239724216359) (lf 127008023109831) (lf 15638257865)) (node (node (lf 6493974569610265067656) (lf 10604077086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315234829) (lf 14027448463) (lf 1007709)) (node (node (lf 1253401) (lf 12214689846) (lf 1253401) (lf 1253401)) (lf 11363464596172608667668) (lf 48934106603545) (lf 3408159)) (node (node (lf 7010483411371519295630) (lf 17047576702) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 69823216607263) (lf 140202833862863) (lf 3375445))) (node (node (node (lf 40134926082057) (lf 86871619387416) (lf 40134926082057) (lf 40134926082057)) (lf 127005875298439) (lf 110514274869385) (lf 7315693613)) (node (node (lf 46732801122323) (lf 14362001443) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 123709085573265) (lf 17114579134)) (node (node (lf 119307817394313) (lf 688195) (lf 119307817394313) (lf 119307817394313)) (lf 35737953558581) (lf 15101272217) (lf 3506473)) (node (lf 18143888220177) (lf 140200551833759) (lf 106389051217826615441096736) (lf 3342687)))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (lf 123705863938201) (lf 1630403) (lf 13134568226422340206628)) (node (node (lf 24740957921293) (lf 92369446043676) (lf 24740957921293) (lf 24740957921293)) (lf 128104984289447) (lf 1925339) (lf 130857723297968)) (node (node (lf 30238247673863) (lf 123156577386536) (lf 30238247673863) (lf 30238247673863)) (lf 106114751783081) (lf 51132995510293) (lf 3547567)) (node (node (lf 85837127663781805736280084) (lf 15772221512) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1548349) (lf 6510321693) (lf 3473719))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (lf 29140078370853) (lf 56630151028807) (lf 130857454854342)) (node (node (lf 113810124972175) (lf 92369580261406) (lf 113810124972175) (lf 113810124972175)) (lf 1532079) (lf 15906480269) (lf 8523800663)) (node (node (lf 118207768879239) (lf 876596) (lf 118207768879239) (lf 118207768879239)) (lf 3959857203) (lf 122610110881991) (lf 3375385)) (node (node (lf 52228882915351) (lf 126458870415456) (lf 52228882915351) (lf 52228882915351)) (lf 35738356244535) (lf 69825364451415) (lf 3375433))) (node (node (node (lf 13356032135) (lf 105562780467216) (lf 13356032135) (lf 13356032135)) (lf 56627600613383) (lf 1646665) (lf 1908905)) (node (node (lf 7674638256168252833928) (lf 11275624488) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992677) (lf 16040845519) (lf 8255152189)) (node (node (lf 31337759285257) (lf 13087801408) (lf 31337759285257) (lf 31337759285257)) (lf 93694038668630720082395158) (lf 53332287332425) (lf 3211553)) (node (lf 8191210140627843072142) (lf 140200686117051) (lf 122610245099679) (lf 3490133))) (node (node (node (lf 110510650499207) (lf 10200973336) (lf 110510650499207) (lf 110510650499207)) (lf 1384489) (lf 119311039013001) (lf 69826438291535)) (node (node (lf 46730922074117) (lf 819235) (lf 46730922074117) (lf 46730922074117)) (lf 16040468655) (lf 15101206733) (lf 1040449)) (node (node (lf 972865490711134344) (lf 15033172035) (lf 972865490711134344) (lf 972865490711134344)) (lf 35737953558553) (lf 6376104027) (lf 3244331)) (node (lf 35736342700049) (lf 1581121) (lf 123709890961617) (lf 3490145)))) (node (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (lf 106113677861009) (lf 55531042054213) (lf 1892455)) (node (node (lf 95118293082253) (lf 10469531676) (lf 95118293082253) (lf 95118293082253)) (lf 1044931881915957412) (lf 7315529805) (lf 1007735)) (node (node (lf 47832446984211) (lf 15771959336) (lf 47832446984211) (lf 47832446984211)) (lf 11879702673) (lf 12544182333624451366932) (lf 3178765)) (node (node (lf 6936696433977169445004) (lf 819284) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738221977629) (lf 123709890977949) (lf 3359035))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (lf 55528088969221) (lf 56630687948871) (lf 1908841)) (node (node (lf 26939175837705) (lf 10603749406) (lf 26939175837705) (lf 26939175837705)) (lf 1053944579064430754) (lf 7449747535) (lf 7986667575)) (node (node (lf 100615985488007) (lf 12214362166) (lf 100615985488007) (lf 100615985488007)) (lf 31339638579221) (lf 122060287959238) (lf 3522841)) (node (node (lf 86441664369572614550798358) (lf 15435874404) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823350956087) (lf 69825364418591) (lf 3490121))) (node (node (node (lf 40134925950983) (lf 9664364560) (lf 40134925950983) (lf 40134925950983)) (lf 88859811084653856798556166) (lf 57729259986953) (lf 893035)) (node (node (lf 10134659219) (lf 12215148598) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 53331750412361) (lf 7315628093)) (node (node (lf 84628054144109948558278664) (lf 123158187999296) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 93696104730989123407757334) (lf 123709622509769) (lf 3309861)) (node (lf 35736342749213) (lf 106115691307167) (lf 140202699579551) (lf 3424599))) (node (node (node (lf 84122371432581) (lf 13087473688) (lf 84122371432581) (lf 84122371432581)) (lf 31338833174537) (lf 8560262138234951729288) (lf 13503584176538449985582)) (node (node (lf 46732801122309) (lf 1335403) (lf 46732801122309) (lf 46732801122309)) (lf 12819226767) (lf 123709085524113) (lf 3187075)) (node (node (lf 32437673631771) (lf 15435874371) (lf 32437673631771) (lf 32437673631771)) (lf 31339638497305) (lf 6376087579) (lf 3440943)) (node (lf 87046201075363972919820304) (lf 106115691421873) (lf 1013431976714764448) (lf 3342691)))) (node (node (node (node (lf 872488965) (lf 3539315) (lf 872488965) (lf 872488965)) (lf 8264866511433774596240) (lf 55531042021381) (lf 108203214782563847118798886)) (node (node (lf 1171471) (lf 117658213859356) (lf 1171471) (lf 1171471)) (lf 1044931881915941000) (lf 7315496973) (lf 1007715)) (node (node (lf 47832446984199) (lf 548916) (lf 47832446984199) (lf 47832446984199)) (lf 12953460909) (lf 48934106488855) (lf 3440913)) (node (node (lf 8117414155484147122316) (lf 17046683732) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 33538661785629) (lf 53332690034775) (lf 3522881))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (lf 88255274414894044026257412) (lf 127007486189767) (lf 57731139051561)) (node (node (lf 82209907429036952849055752) (lf 117658348077086) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7315267629) (lf 7449862223) (lf 1007707)) (node (node (lf 7896026205551489900690) (lf 117659958689846) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 11363464596172608782372) (lf 122060220711062) (lf 3440925)) (node (node (lf 105014032031895) (lf 15435915366) (lf 105014032031895) (lf 105014032031895)) (lf 69823216705591) (lf 123710025195679) (lf 3244363))) (node (node (node (lf 40134925950981) (lf 126453501706256) (lf 40134925950981) (lf 40134925950981)) (lf 100616656707719) (lf 99135754491495030974873608) (lf 1941739)) (node (node (lf 29138736029715) (lf 13422362659) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 12396644407632502292496) (lf 8523604031)) (node (node (lf 84628054252200188107194376) (lf 15772155968) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12752183462) (lf 119311441666201) (lf 3375401)) (node (lf 53328528793625) (lf 140200551866551) (lf 1843297) (lf 3391835))) (node (node (node (lf 110512261111941) (lf 123155503644696) (lf 110512261111941) (lf 110512261111941)) (lf 31339370061833) (lf 745549) (lf 17114718415)) (node (node (lf 85771907383428) (lf 11274715176) (lf 85771907383428) (lf 85771907383428)) (lf 35737416622121) (lf 5839167571) (lf 3260675)) (node (node (lf 10404369013426501148690) (lf 17046683715) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228358203) (lf 14967070875) (lf 3391797)) (node (lf 123705863954589) (lf 106115624206496) (lf 6913040483) (lf 3457381))))) (node (node (node (node (node (lf 1106053) (lf 3424615) (lf 1106053) (lf 1106053)) (lf 123708011454623) (lf 680003) (lf 59930430971973)) (node (node (lf 7379454313395251101828) (lf 139648178307096) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 89464347826477860678582280) (lf 1925325) (lf 16040927409)) (node (node (lf 17044108140551) (lf 109962437656616) (lf 17044108140551) (lf 17044108140551)) (lf 35737416572945) (lf 6107586579) (lf 3416479)) (node (node (lf 1286173) (lf 13422592072) (lf 1286173) (lf 1286173)) (lf 12819341499) (lf 6510321749) (lf 3359031))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (lf 1351843) (lf 112163408068740) (lf 131407277777063)) (node (node (lf 9961593105864873598982) (lf 15771861020) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1532077) (lf 15906480325) (lf 679987)) (node (node (lf 100615985504407) (lf 15033172020) (lf 100615985504407) (lf 100615985504407)) (lf 12953460881) (lf 103367511405016791359471638) (lf 3391763)) (node (node (lf 52231030448159) (lf 15772336214) (lf 52231030448159) (lf 52231030448159)) (lf 106115557073053) (lf 53332690001951) (lf 3342661))) (node (node (node (lf 13355835527) (lf 92368640737296) (lf 13355835527) (lf 13355835527)) (lf 56628003282983) (lf 7896134315035445444742) (lf 15638257833)) (node (node (lf 7674566190327676371080) (lf 15771877406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686309) (lf 14966972615) (lf 1007677)) (node (node (lf 18143619768329) (lf 15772074038) (lf 18143619768329) (lf 18143619768329)) (lf 1499191) (lf 53332287348809) (lf 3440927)) (node (lf 8191075032088930599054) (lf 96114251527134608856825886) (lf 123710025097375) (lf 3391829))) (node (node (node (lf 79791760605864921497911300) (lf 10200834072) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 6715398561535624495238) (lf 119311039013063) (lf 15906480301)) (node (node (lf 29139004497941) (lf 14362632278) (lf 29139004497941) (lf 29139004497941)) (lf 91277957943850287122137102) (lf 14027448465) (lf 140203706269886)) (node (node (lf 720660063086346376) (lf 1597524) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772813353) (lf 14564270233) (lf 3522857)) (node (lf 35736342732825) (lf 140200551768223) (lf 123710025212065) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (lf 106113677893777) (lf 1613893) (lf 13134550210374361710628)) (node (node (lf 9887797121270329483268) (lf 10469408796) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128104447402121) (lf 1053962173398220994) (lf 130857723101360)) (node (node (lf 47830433718279) (lf 11275108392) (lf 47830433718279) (lf 47830433718279)) (lf 11879702697) (lf 12544200349672429731908) (lf 3383707)) (node (node (lf 85837127663780156267462668) (lf 139651399532616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 35738222026805) (lf 6241820749) (lf 3506487))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (lf 55528357437477) (lf 56630687899719) (lf 130857454854310)) (node (node (lf 927837190414786694) (lf 10603626526) (lf 927837190414786694) (lf 927837190414786694)) (lf 1925295) (lf 1695823) (lf 8523800631)) (node (node (lf 118209782161559) (lf 1925172) (lf 118209782161559) (lf 118209782161559)) (lf 3557187603) (lf 122610110881943) (lf 3408153)) (node (node (lf 52231030431771) (lf 15033262176) (lf 52231030431771) (lf 52231030431771)) (lf 35738356244511) (lf 52232909938719) (lf 3408201))) (node (node (node (lf 1122313) (lf 9664225296) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 44535120453701) (lf 15638012073)) (node (node (lf 1204243) (lf 426019) (lf 1204243) (lf 1204243)) (lf 11611185293) (lf 14966972559) (lf 893021)) (node (node (lf 48929945329673) (lf 109964048269376) (lf 48929945329673) (lf 48929945329673)) (lf 93696104730989123407855654) (lf 53332287332377) (lf 3244321)) (node (lf 1318945) (lf 106115691372719) (lf 140202699612319) (lf 3539285))) (node (node (node (lf 92919001325703) (lf 100065759117336) (lf 92919001325703) (lf 92919001325703)) (lf 31338833174565) (lf 128107132035209) (lf 69826438291503)) (node (node (lf 46732801155093) (lf 1335396) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 123709085556881) (lf 8523620417)) (node (node (lf 972865490711117960) (lf 15033983072) (lf 972865490711117960) (lf 972865490711117960)) (lf 31339772715033) (lf 6241869851) (lf 3260715)) (node (lf 53328528744465) (lf 35738356260913) (lf 123709890896033) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (lf 123705863905425) (lf 46734143692805) (lf 57731273482279)) (node (node (lf 112710479126669) (lf 13087506460) (lf 112710479126669) (lf 112710479126669)) (lf 8560081976655523119240) (lf 6241755205) (lf 974947)) (node (node (lf 30238650327047) (lf 139649252048936) (lf 30238650327047) (lf 30238650327047)) (lf 106114751766697) (lf 12544200348022960848916) (lf 3244301)) (node (node (lf 8117288054694580748428) (lf 15435874388) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4362575925) (lf 123709890863261) (lf 3277119))) (node (node (node (lf 2617434119) (lf 3408255) (lf 2617434119) (lf 2617434119)) (lf 55528894341157) (lf 56630687883271) (lf 57731273498697)) (node (node (lf 44533509398541) (lf 13087522846) (lf 44533509398541) (lf 44533509398541)) (lf 1417261) (lf 5436465167) (lf 1908953)) (node (node (lf 118209782210711) (lf 13087719478) (lf 118209782210711) (lf 118209782210711)) (lf 29140480991253) (lf 999917878962077846) (lf 3244315)) (node (node (lf 86441664369572614550765582) (lf 876644) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738356146207) (lf 105785658228184424664121374) (lf 3539273))) (node (node (node (lf 13745036271621) (lf 117657408552976) (lf 13745036271621) (lf 13745036271621)) (lf 88859811120685952352403462) (lf 48933166948361) (lf 909419)) (node (node (lf 10403111059) (lf 12885426211) (lf 10403111059) (lf 10403111059)) (lf 15906218125) (lf 44535523123217) (lf 1711434935858593852)) (node (node (lf 84628054252200188107210772) (lf 12885721152) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93696104730988573316399126) (lf 15101272279) (lf 3211559)) (node (lf 53328528793629) (lf 140200686117039) (lf 140202699514015) (lf 3473751))) (node (node (node (lf 110510650499205) (lf 109961363914776) (lf 110510650499205) (lf 110510650499205)) (lf 57727112241161) (lf 8560262142083443769480) (lf 17114718439)) (node (node (lf 83418980732527781374738436) (lf 1925283) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040583343) (lf 14027399313) (lf 3195139)) (node (node (lf 50029859676187) (lf 15436636262) (lf 50029859676187) (lf 50029859676187)) (lf 35737953443865) (lf 8255135771) (lf 3178801)) (node (lf 88521357631641) (lf 106115691323553) (lf 1013431976714698912) (lf 3375461)))) (node (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (lf 303139) (lf 97926090784102505085681668) (lf 108202919607636519910162470)) (node (node (lf 17043571204103) (lf 123155772080156) (lf 17043571204103) (lf 17043571204103)) (lf 483375) (lf 14027432133) (lf 1007699)) (node (node (lf 87421443301523) (lf 1597492) (lf 87421443301523) (lf 87421443301523)) (lf 11879686289) (lf 52232641372183) (lf 3457297)) (node (node (lf 8117414157133615890572) (lf 123159664394326) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4094074925) (lf 69825498701915) (lf 3547567))) (node (node (node (lf 10134560903) (lf 83572547584016) (lf 10134560903) (lf 10134560903)) (lf 95119098552453) (lf 127008023060679) (lf 1908967)) (node (node (lf 97316511015049) (lf 123155906297886) (lf 97316511015049) (lf 97316511015049)) (lf 4094009381) (lf 14027448519) (lf 1007675)) (node (node (lf 7896026202252887867526) (lf 123157516910646) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11363464596172608782356) (lf 1777753) (lf 3490077)) (node (node (lf 122608365592731) (lf 15772467302) (lf 122608365592731) (lf 122608365592731)) (lf 34638307647519) (lf 123710025162959) (lf 3293515))) (node (node (node (lf 22541666230281) (lf 15771762704) (lf 22541666230281) (lf 22541666230281)) (lf 127005875314855) (lf 99135754527523827993837576) (lf 1958123)) (node (node (lf 46730922074131) (lf 13423108168) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 123709085573321) (lf 115457101795695841518534718)) (node (node (lf 119307817394327) (lf 139650862661696) (lf 119307817394327) (lf 119307817394327)) (lf 12752183446) (lf 14564384921) (lf 3408169)) (node (lf 35736342749201) (lf 140200551866527) (lf 53332690051153) (lf 3440987))) (node (node (node (lf 92919001391241) (lf 10201366552) (lf 92919001391241) (lf 92919001391241)) (lf 57728186064937) (lf 12175328519692063703106) (lf 17114718383)) (node (node (lf 1237015) (lf 100066832859176) (lf 1237015) (lf 1237015)) (lf 26941189333009) (lf 6107603027) (lf 3293443)) (node (node (lf 87421711769747) (lf 17047249022) (lf 87421711769747) (lf 87421711769747)) (lf 4094124083) (lf 122060556427418) (lf 3424565)) (node (lf 106113677910169) (lf 106115489988768) (lf 106993846205060452603936802) (lf 3506533))))) (node (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (lf 88521223381137) (lf 811075) (lf 57731139018789)) (node (node (lf 1155085) (lf 86871887822876) (lf 1155085) (lf 1155085)) (lf 89464347826477860678565896) (lf 1794255) (lf 15638077617)) (node (node (lf 30238650343447) (lf 11274977320) (lf 30238650343447) (lf 30238650343447)) (lf 11215841098488869093392) (lf 48933972369429) (lf 3482023)) (node (node (lf 51129505521691) (lf 126457259802696) (lf 51129505521691) (lf 51129505521691)) (lf 12685107355) (lf 53332555767837) (lf 3408183))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (lf 1368227) (lf 1630279) (lf 128108608413863)) (node (node (lf 87420906365063) (lf 139648446742556) (lf 87420906365063) (lf 87420906365063)) (lf 1925293) (lf 15906611405) (lf 13651140118577370775602)) (node (node (lf 118208171548823) (lf 819252) (lf 118208171548823) (lf 118208171548823)) (lf 7084346957107568115856) (lf 103367511432038939215052822) (lf 3522835)) (node (node (lf 17044242358287) (lf 139652339056726) (lf 17044242358287) (lf 17044242358287)) (lf 103916332482716) (lf 69825498701903) (lf 3227975))) (node (node (node (lf 11208417415) (lf 9664102416) (lf 11208417415) (lf 11208417415)) (lf 30239321546759) (lf 8486430125394151096454) (lf 128108608430249)) (node (node (lf 7674638256168252850316) (lf 139648580960286) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685025453) (lf 16040714439) (lf 8255283293)) (node (node (lf 31337759301641) (lf 139650191573046) (lf 31337759301641) (lf 31337759301641)) (lf 31339772698647) (lf 53332287348761) (lf 3490079)) (node (lf 8191210140627843104918) (lf 106115691405495) (lf 140202833862815) (lf 3424597))) (node (node (node (lf 84122371432583) (lf 10939990040) (lf 84122371432583) (lf 84122371432583)) (lf 8486285992611741450374) (lf 119310502125705) (lf 130307833036972)) (node (node (lf 46731190542357) (lf 15033172003) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 14027432137) (lf 140203706269886)) (node (node (lf 972865490711134356) (lf 14362001475) (lf 972865490711134356) (lf 972865490711134356)) (lf 31339772813337) (lf 1008925627905540248) (lf 3162411)) (node (lf 53328528777241) (lf 9371810785588751483038) (lf 123710025179345) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 123705863938193) (lf 46734412161093) (lf 13134568224772871192612)) (node (node (lf 86321394720901) (lf 100066027552796) (lf 86321394720901) (lf 86321394720901)) (lf 128104984289417) (lf 1679437) (lf 130857454665904)) (node (node (lf 47832447000599) (lf 126455112319016) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783057) (lf 102762089264516544363790356) (lf 3178761)) (node (node (lf 85837127663781805736230924) (lf 14362001492) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 4094124085) (lf 6241820701) (lf 3522871))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (lf 29139809902597) (lf 47833655336967) (lf 1071984270166769830)) (node (node (lf 927837191354310790) (lf 100066161770526) (lf 927837191354310790) (lf 927837191354310790)) (lf 1532067) (lf 5436465223) (lf 7986798679)) (node (node (lf 100615985488019) (lf 17046683700) (lf 100615985488019) (lf 100615985488019)) (lf 3959873587) (lf 119311441649815) (lf 3473689)) (node (node (lf 52228882882575) (lf 15772418144) (lf 52228882882575) (lf 52228882882575)) (lf 35738356211759) (lf 69825364418639) (lf 3424585))) (node (node (node (lf 22541666164743) (lf 13087408144) (lf 22541666164743) (lf 22541666164743)) (lf 56628540137479) (lf 48933166964805) (lf 15638012073)) (node (node (lf 1543675923) (lf 1335348) (lf 1543675923) (lf 1543675923)) (lf 15906218149) (lf 16040714383) (lf 892989)) (node (node (lf 31338296188937) (lf 12885590080) (lf 31338296188937) (lf 31338296188937)) (lf 93696104730989123407855638) (lf 48933972287513) (lf 3178789)) (node (lf 18144022470681) (lf 106115691372703) (lf 140202699579599) (lf 3359063))) (node (node (node (lf 110511187370119) (lf 105563317338136) (lf 110511187370119) (lf 110511187370119)) (lf 22542605918217) (lf 8560262142083443769540) (lf 61029808201775)) (node (node (lf 29139004465157) (lf 15435874339) (lf 29139004465157) (lf 29139004465157)) (lf 11745419407) (lf 14027432081) (lf 794689)) (node (node (lf 1269787) (lf 819267) (lf 1269787) (lf 1269787)) (lf 35737953542185) (lf 6376087635) (lf 3309867)) (node (lf 53330676293657) (lf 4362592289) (lf 123709622460577) (lf 3539297)))) (node (node (node (node (lf 873787397950718084) (lf 3424627) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454617) (lf 55530236715013) (lf 61029808365607)) (node (node (lf 112710479093893) (lf 109961632350236) (lf 112710479093893) (lf 112710479093893)) (lf 1044928033423917192) (lf 7315497029) (lf 974931)) (node (node (lf 47830836371463) (lf 12214255668) (lf 47830836371463) (lf 47830836371463)) (lf 11879686313) (lf 12544200349672429617172) (lf 3244303)) (node (node (lf 8117414157133615939732) (lf 876628) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362575917) (lf 121510666272924) (lf 3375425))) (node (node (node (lf 4764917767) (lf 3441023) (lf 4764917767) (lf 4764917767)) (lf 55528894275589) (lf 98531217785703672605851654) (lf 57731273498665)) (node (node (lf 82208726765350394861289480) (lf 109961766567966) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 3288703013) (lf 6375989319) (lf 1900760)) (node (node (lf 118209782145159) (lf 109963377180726) (lf 118209782145159) (lf 118209782145159)) (lf 33538930286629) (lf 122060287959190) (lf 3277083)) (node (node (lf 88521357615255) (lf 1925220) (lf 88521357615255) (lf 88521357615255)) (lf 69823350956063) (lf 123710025195735) (lf 3162443))) (node (node (node (lf 22541666164741) (lf 123154966773776) (lf 22541666164741) (lf 22541666164741)) (lf 100617059377319) (lf 99135754527527676485877828) (lf 876643)) (node (node (lf 84672462880915) (lf 12886237248) (lf 84672462880915) (lf 84672462880915)) (lf 8707709976289488437388) (lf 53331750395977) (lf 2089087)) (node (node (lf 84628054252196339615170568) (lf 126456722931776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105015642742935) (lf 123709622509721) (lf 3227943)) (node (lf 18144022437905) (lf 140200686117023) (lf 8265145767599913156766) (lf 3490135))) (node (node (node (lf 92919001325701) (lf 10201235480) (lf 92919001325701) (lf 92919001325701)) (lf 31339370061861) (lf 8560262142083443753096) (lf 16040911055)) (node (node (lf 86321931657363) (lf 17046683683) (lf 86321931657363) (lf 86321931657363)) (lf 16040452239) (lf 15101206673) (lf 3227907)) (node (node (lf 50031738740763) (lf 1925187) (lf 50031738740763) (lf 50031738740763)) (lf 11511056563710617518104) (lf 104576584825608357357961242) (lf 3211569)) (node (lf 88521357631633) (lf 106115624304816) (lf 1013431976446263456) (lf 3391845)))) (node (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (lf 319523) (lf 97926681079912863791333380) (lf 108203214755541699262988326)) (node (node (lf 25840603766799) (lf 10469802012) (lf 25840603766799) (lf 25840603766799)) (lf 10994736881380318609442) (lf 14832771277) (lf 1007667)) (node (node (lf 100615582834835) (lf 13422362676) (lf 100615582834835) (lf 100615582834835)) (lf 106114751733905) (lf 103367511432038939215151174) (lf 3490065)) (node (node (lf 1302559) (lf 14362116182) (lf 1302559) (lf 1302559)) (lf 4094074909) (lf 53332690034719) (lf 3178821))) (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (lf 94569074278532) (lf 118210990497927) (lf 15638257865)) (node (node (lf 97317584773257) (lf 10604019742) (lf 97317584773257) (lf 97317584773257)) (lf 3020201997) (lf 14966989007) (lf 8255135803)) (node (node (lf 7896026205551489900678) (lf 12214632502) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11363446580124630417428) (lf 53332287348821) (lf 3522845)) (node (node (lf 105014031999119) (lf 139653412798566) (lf 105014031999119) (lf 105014031999119)) (lf 69823216672815) (lf 140202833862871) (lf 3342667))) (node (node (node (lf 40133852274697) (lf 139647641436176) (lf 40133852274697) (lf 40133852274697)) (lf 127004935774343) (lf 99135754527527676485877768) (lf 1941613)) (node (node (lf 29139004465171) (lf 688163) (lf 29139004465171) (lf 29139004465171)) (lf 4228243495) (lf 14027448521) (lf 17114710238)) (node (node (lf 119307280507017) (lf 13422362691) (lf 119307280507017) (lf 119307280507017)) (lf 12282282134) (lf 15101272265) (lf 3424553)) (node (lf 53328528793617) (lf 105015642808479) (lf 6510338129) (lf 3211615))) (node (node (node (lf 110512261177481) (lf 126454038577176) (lf 110512261177481) (lf 110512261177481)) (lf 89464347826477860678582308) (lf 1695949) (lf 9372022478413690945710)) (node (node (lf 17044108140563) (lf 105564391079976) (lf 17044108140563) (lf 17044108140563)) (lf 35737416605737) (lf 5704933395) (lf 3318163)) (node (node (lf 102815008792731) (lf 13422461000) (lf 102815008792731) (lf 102815008792731)) (lf 4228341787) (lf 1810525) (lf 3473717)) (node (lf 123705863954585) (lf 1597507) (lf 57731139264549) (lf 3539301))))) (node (node (node (node (node (lf 1335429) (lf 3506535) (lf 1335429) (lf 1335429)) (lf 106113677893785) (lf 1614019) (lf 13134568226422340206660)) (node (node (lf 15944059559941) (lf 10940022812) (lf 15944059559941) (lf 15944059559941)) (lf 92919941079177) (lf 1925327) (lf 130857723298000)) (node (node (lf 47830836387863) (lf 117659019165736) (lf 47830836387863) (lf 47830836387863)) (lf 11215908654132681342992) (lf 51133264076869) (lf 3514795)) (node (node (lf 51129237069837) (lf 13422649416) (lf 51129237069837) (lf 51129237069837)) (lf 104466222637210) (lf 6510321741) (lf 3424567))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (lf 1351717) (lf 47834058006599) (lf 131407143297191)) (node (node (lf 96217938927759) (lf 10940039198) (lf 96217938927759) (lf 96217938927759)) (lf 1433763) (lf 14832738445) (lf 8523800679)) (node (node (lf 100615582834823) (lf 15435874356) (lf 100615582834823) (lf 100615582834823)) (lf 3691421747) (lf 103367511432038389123694614) (lf 3178773)) (node (node (lf 34636696870935) (lf 15033204832) (lf 34636696870935) (lf 34636696870935)) (lf 1564735) (lf 69825498701855) (lf 3342663))) (node (node (node (lf 13355901063) (lf 100065222246416) (lf 13355901063) (lf 13355901063)) (lf 56628540153895) (lf 8486466157489704943750) (lf 1908937)) (node (node (lf 7674638256168252850312) (lf 11274616867) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906250925) (lf 13893165199) (lf 8255283261)) (node (node (lf 31338296188949) (lf 12885450816) (lf 31338296188949) (lf 31338296188949)) (lf 30239992635415) (lf 48934106505241) (lf 3522847)) (node (lf 8191210140627843104910) (lf 106115691405471) (lf 140202699612375) (lf 3473749))) (node (node (node (lf 92918464454791) (lf 92369177608216) (lf 92918464454791) (lf 92918464454791)) (lf 8486322024707295297670) (lf 128106595147913) (lf 1957999)) (node (node (lf 29138736029701) (lf 15033720928) (lf 29138736029701) (lf 29138736029701)) (lf 12819243183) (lf 114912724066449) (lf 1040481)) (node (node (lf 972861642219094152) (lf 14362894422) (lf 972861642219094152) (lf 972861642219094152)) (lf 35737953558569) (lf 1794139) (lf 3195179)) (node (lf 53328528777233) (lf 9371806279240076607646) (lf 123710025179297) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (lf 123708011454621) (lf 55530505183301) (lf 13134568226422339960868)) (node (node (lf 95117487743109) (lf 105563585773596) (lf 95117487743109) (lf 95117487743109)) (lf 792726454291169416) (lf 6241787981) (lf 129757943038128)) (node (node (lf 47830836371475) (lf 11275165736) (lf 47830836371475) (lf 47830836371475)) (lf 12953460911) (lf 12544200349672429731860) (lf 3227913)) (node (node (lf 103914386186389) (lf 15033172052) (lf 103914386186389) (lf 103914386186389)) (lf 35738221977645) (lf 6241755165) (lf 3211577))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (lf 55528894308389) (lf 56629748359175) (lf 127558852591782)) (node (node (lf 1187857) (lf 105563719991326) (lf 1187857) (lf 1187857)) (lf 1925307) (lf 6376005711) (lf 7986798647)) (node (node (lf 118209782145171) (lf 105565330604086) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 122609976533143) (lf 3490073)) (node (node (lf 52231030431767) (lf 139653010145376) (lf 52231030431767) (lf 52231030431767)) (lf 35738356211743) (lf 52232641437727) (lf 3457353))) (node (node (node (lf 40133852209159) (lf 109960827043856) (lf 40133852209159) (lf 40133852209159)) (lf 88858040197222780681601030) (lf 40136939708425) (lf 1925227)) (node (node (lf 82814444134824463330082835) (lf 12214255651) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12684992653) (lf 1712209) (lf 761917)) (node (node (lf 84626873552489231146975240) (lf 117660629778496) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 93696104703966975552176150) (lf 53332287234073) (lf 3227941)) (node (lf 18144022470673) (lf 140200686117047) (lf 122609976598687) (lf 3408215))) (node (node (node (lf 110512261111943) (lf 10201096216) (lf 110512261111943) (lf 110512261111943)) (lf 31339370061863) (lf 8560226109437932765320) (lf 13503516619794991923246)) (node (node (lf 46732801187861) (lf 15436374118) (lf 46732801187861) (lf 46732801187861)) (lf 16040452263) (lf 15101206729) (lf 3162371)) (node (node (lf 17044376608787) (lf 1597540) (lf 17044376608787) (lf 17044376608787)) (lf 35737953542169) (lf 8255168603) (lf 3408175)) (node (lf 53330676293649) (lf 96716463925156082222497824) (lf 1013431976714764496) (lf 3228003)))) (node (node (node (node (lf 1089541) (lf 3506547) (lf 1089541) (lf 1089541)) (lf 123708011454609) (lf 55531042086981) (lf 108203214782563847118798918)) (node (node (lf 918828891648401540) (lf 10469670940) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044931881915957384) (lf 7315628109) (lf 974899)) (node (node (lf 47832447049751) (lf 12885426228) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766673) (lf 1761367) (lf 3375377)) (node (node (lf 8117414157133615939724) (lf 1925204) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4362575901) (lf 1826911) (lf 3440961))) (node (node (node (lf 4765048839) (lf 3506559) (lf 4765048839) (lf 4765048839)) (lf 88255274378863047984037892) (lf 118211393167559) (lf 57731273269289)) (node (node (lf 82209907429036952849072136) (lf 10603888670) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4094042157) (lf 7449731143) (lf 1040507)) (node (node (lf 7895918115861830975622) (lf 12214501430) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339638464533) (lf 118761685827734) (lf 3293467)) (node (node (lf 122606352326807) (lf 17046683748) (lf 122606352326807) (lf 122606352326807)) (lf 34638576148511) (lf 140202833862875) (lf 3195211))) (node (node (node (lf 40133852209157) (lf 9664495632) (lf 40133852209157) (lf 40133852209157)) (lf 127005338443943) (lf 99135164195684672269221896) (lf 1007723)) (node (node (lf 1220629) (lf 1335363) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 53331750363153) (lf 8523735135)) (node (node (lf 84628054252200188107210760) (lf 12885778496) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 104465886920854) (lf 14564384969) (lf 3309863)) (node (lf 35736342749209) (lf 105015911309471) (lf 9371950412022486253726) (lf 3539287))) (node (node (node (lf 110511187370117) (lf 117657945423896) (lf 110511187370117) (lf 110511187370117)) (lf 31338833158153) (lf 647245) (lf 16040911023)) (node (node (lf 86321931657349) (lf 17046986878) (lf 86321931657349) (lf 86321931657349)) (lf 1450033) (lf 8265082710607389065360) (lf 3252619)) (node (node (lf 10404369013426501156891) (lf 1925315) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1531963) (lf 14967087323) (lf 3375413)) (node (lf 106113677910173) (lf 106115624304800) (lf 1013430876934635680) (lf 3424613)))) (node (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (lf 417827) (lf 112713432342661) (lf 108203214782563847118569510)) (node (node (lf 43432789811215) (lf 126454307012636) (lf 43432789811215) (lf 43432789811215)) (lf 1433773) (lf 15906513101) (lf 811091)) (node (node (lf 118207768879251) (lf 688180) (lf 118207768879251) (lf 118207768879251)) (lf 12953460905) (lf 103366625961301253300994070) (lf 3522833)) (node (node (lf 18144022454295) (lf 126458199326806) (lf 18144022454295) (lf 18144022454295)) (lf 4094009373) (lf 53332690001999) (lf 3227973))) (node (node (node (lf 13355786375) (lf 86871082516496) (lf 13355786375) (lf 13355786375)) (lf 1368103) (lf 127007083520135) (lf 15638257833)) (node (node (lf 114909770817673) (lf 126454441230366) (lf 114909770817673) (lf 114909770817673)) (lf 7315365933) (lf 16040730831) (lf 1007725)) (node (node (lf 7896026205551422750854) (lf 126456051843126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11363464594523139899412) (lf 48934106603593) (lf 3359007)) (node (node (lf 122608365592719) (lf 17046683755) (lf 122608365592719) (lf 122608365592719)) (lf 69823216672799) (lf 123710025162911) (lf 3178833))) (node (node (node (lf 40134926016521) (lf 85772107743256) (lf 40134926016521) (lf 40134926016521)) (lf 127005875364007) (lf 99135754527527676485861384) (lf 7315693645)) (node (node (lf 46731190509587) (lf 1335380) (lf 46731190509587) (lf 46731190509587)) (lf 7449468967) (lf 15101206735) (lf 17114710206)) (node (node (lf 119307280490633) (lf 13423370312) (lf 119307280490633) (lf 119307280490633)) (lf 104465886920854) (lf 123709622395033) (lf 3457321)) (node (lf 53330676293663) (lf 140200551833775) (lf 6510338081) (lf 3318163))) (node (node (node (lf 110512261243017) (lf 10201423896) (lf 110512261243017) (lf 110512261243017)) (lf 89464347790445215167578120) (lf 1679555) (lf 16040960209)) (node (node (lf 30238247673875) (lf 11274838056) (lf 30238247673875) (lf 30238247673875)) (lf 26941055115281) (lf 6107619411) (lf 3326211)) (node (node (lf 120407194837147) (lf 117661166649416) (lf 120407194837147) (lf 120407194837147)) (lf 8254873627) (lf 6241869909) (lf 3506485)) (node (lf 106113677910161) (lf 565315) (lf 59930162520133) (lf 3359079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x270e21585430a39 0x2716218859f0a39 0x6424e3c4f90a41 0xac20c8c2c90596) (w 0x52165c3c907a6 0x1fd24e4c06d00ee 0x1a5428f49cb904e 0x1c2c3e6851f8a4a)) (q (w 0x168c2a281570e52 0x168c2a2851e8a4b 0xc9c075833a939b 0x27462e68530939f) (w 0x1ea44e9c8310f99 0x18dc22d851f13ab 0x20c43c149d78856 0xd344edc72913b3))) (q (q (w 0x3ac4eec32702a6 0x2096413882493bf 0xa741de82410695 0x1bdc3a68769046e) (w 0x437786f50de2 0xbd405549e18d56 0x4342a0815293c7 0x66c1c2818093cb)) (q (w 0x274c394419b8326 0x122a4f4c52113cf 0x14824f5c5c30b72 0xd324f6c6970d46) (w 0x143a4f7c117064e 0x14d24f8c4f90a7e 0x20c441749f3824a 0x46c0908014905f)))) (q (q (q (w 0x14fc08b852293eb 0xcea4fbc4f90d62 0xdbc1c889f981c6 0x41c4e649fb8d46) (w 0x27f60fe8168939b 0xf461e383d10561 0x185a4ffc1fb02d1 0x158c4be4a018bf2)) (q (w 0x158c2b089809407 0x21cc2ae8878940b 0x20c43e04a07940a 0x14742868a098f9a) (w 0x7ec45d4a0b89f2 0x28242884a0d842a 0x1c2c40886a4941f 0x284e1f182b09423))) (q (q (w 0x1b823bdc81d0ef5 0x285e2e88a1587aa 0x201450cc80f0fa5 0x28764ec87769437) (w 0x1ad250fc3e106ad 0x1a7c3054a218c9a 0x28961f0835a9447 0x1f94513c8270f85)) (q (w 0x13e429e85e10a1a 0x28a638587768a1b 0x1fa2515c25b0c5d 0xdfc0bc47e98fd6) (w 0x2894497437f8ae6 0x1de419e457392b6 0x10ec29b4a2d8e06 0x28c640e87c4945f))))) (q (q (q (q (w 0x2212519c5bf0a69 0x7cc0e04a35840e 0x28de32386b48383 0x247251cc3130561) (w 0xb2c4cc4a3b8ac6 0xd2a51ec8df132e 0x13bc2fb4a3f8f06 0x1cee383873a9483)) (q (w 0x11ec3b687df0f75 0xf541fc4a43853a 0x1a843054a4583f6 0x27ce2e889f2948f) (w 0x126e238849b08e5 0x1de2524c2c30561 0x1fac3bf4a4b904e 0xcf4527c7c9149b))) (q (q (w 0x156c4bf4a518a22 0x203c3e34a538ac6 0x182c2888a558ff2 0x29661ec82b094af) (w 0x296e19f86a30a25 0x245a52ec7eb0f91 0x253252fc923042a 0x253a530c98f042a)) (q (w 0xa62531c99b042a 0x81c4a84a65863e 0x7cc45d4a678412 0x89414a41f38412) (w 0x20c43ff4a698446 0x1874536c7f314d7 0x29a63258a6894df 0xa72538c6a30a21)))) (q (q (q (w 0x1bf637e8a738eda 0x17da53ac5b50915 0x17142fa4a778afa 0x5fc0e14a7983fa) (w 0x29f6262867c94f7 0x122a53fc4a30d0d 0x17dc26185770942 0xc7c1fc4a818bea)) (q (w 0x229c45980149507 0x494094811f1167 0x259c4fa88b8950b 0x6324faca8511c6) (w 0xd744684a858b12 0xb343444a87844a 0x52544c64b0532 0xa5a545c127023a))) (q (q (w 0x2512546c64b063e 0x20a2547c97b1516 0x20744144a918ef6 0x2a56376894e9527) (w 0x2a5e29d86250d69 0x2a6648e8549123d 0x2a6e439854910e9 0x2a7607b80f50029)) (q (w 0x2a7e48185491209 0x1d6a550c53b0d69 0x2a963bc8aa3904e 0x2724553c0f702d5) (w 0x2722554c11d1516 0x2aa40b4816501ea 0x1d7440e87969393 0x1e5e351833a8ebb)))))) (q (q (q (q (q (w 0x1eb20efc1df10c1 0x2aae3f38aa9903a 0x20ea3c3c81d0f0d 0x206c37a4aad80be) (w 0x2ac60008769155f 0x11ec0008aaf0f71 0x2ace1938338955f 0x147255ac81b0f71)) (q (w 0x1eaa55bc6a90b42 0xd2a55cc7c3104e 0x2af61b08abb864e 0x1bfa55fc22f0c15) (w 0x207c3da46ff8e02 0x181a380c47b0e22 0x1f0c3fa850b0d3e 0x1fac3ea47038e06))) (q (q (w 0x9f2561c78b1583 0x3bc2874ac5845e 0x18e43054ac78b0a 0xf141fb4ac9845e) (w 0x2b3637388829597 0x1ad429484630885 0x21b416583190d1a 0x12411284090dda)) (q (w 0x1b7436f84c31102 0x2b3e56686270c4a 0x119416583131511 0xd441b486b5122e) (w 0x14743ea87070f16 0x248427c86b1021a 0x165c21284090886 0x2b4649583a70986)))) (q (q (q (w 0x2b44569c5290d69 0x189c312823f122a 0x8941758263152e 0x10444a54ad18092) (w 0x1bb44974ad592a6 0x2b4e3128ad295af 0x4144a783d51171 0x273c1a486b10726)) (q (w 0xe9c1b283270696 0x1dfc3e0870b0f06 0x2b5a56cc7c90e0e 0x24e44e688ad07aa) (w 0x1f0438587cd15b2 0x1ad4232829895af 0x89c4a782cb0626 0x1ddc4e7833d0726))) (q (q (w 0xd941a587830e16 0x1a8c27c89a31272 0x110c56b850f0d2a 0x130c2c184250812) (w 0x2b4456980eb074e 0x8fc11282eb04c6 0x2b4654b86250092 0x2b4e27c86b10a39)) (q (w 0x2b3c3138ad10dbd 0x143a568c6270dba 0x198c3434ad789f2 0x1a34163868695b3) (w 0x122456ec2b115b7 0xf842b285d508c6 0x1b7c261852907b2 0x2b4412f86b50dba))))) (q (q (q (q (w 0x189c31282250bb2 0x1ad429486dc95a3 0x2b7e561851e8a53 0xd944f7c6b113dd) (w 0x1a1c56d866495c3 0x122435a846315c7 0x130c2ea84430902 0x2b9602484090dba)) (q (w 0x265c1588ad90915 0x172c22186b508c6 0x2b941ed86dd0986 0x8942ec840905d6) (w 0x189436f85170092 0x263256ccad10c4e 0x18945688ad90a52 0x2b0c1a74ad18c4e))) (q (q (w 0x434193851f15b3 0x1496083852495cb 0x1d84573c7eb0f61 0x1cc6384873095d3) (w 0x172429a4aeb82b2 0x2bb637389988b93 0xe8c1e84aef95a2 0x2bc60fb83fb07f2)) (q (w 0x142a579c6e71259 0x3944454af58822 0x2be6518882895ef 0x257dc6ed12b5) (w 0x28fa37bc6f70dea 0x2fc14c4a3f8e16 0x13dc16882cd07f6 0x118c25d849f0cca)))) (q (q (q (w 0x27042ec868d0d12 0x1b9c31386b5063e 0x2fe3738afb0c4a 0x26da57ec22f136d) (w 0x10ec57fc98b0822 0x145428784f9134a 0xcf43bf87070f92 0x2bf419e4b0195fa)) (q (w 0x2c0e395815895fb 0x244c1b880eb1601 0xf140fb81c89603 0x231407d85970156) (w 0x148c28e83230562 0x26943468adb139a 0x262c21d843908c6 0xe7430688a50822))) (q (q (w 0x26dc11783410d9a 0x1ad43e687f90efe 0x97c38587050e0e 0x25143e087c70f92) (w 0x1a8435183270a1e 0x1bb44ad8b010d2e 0x109448989c106e2 0x189c3128049044a)) (q (w 0x2b4405f8583152e 0x2fe5778acf01d6 0x1f0a21cc22f1339 0xb941fa47059546) (w 0x13dc343470785d6 0x2a5e2678686939b 0x199205fc6e7017d 0x2a8e344868d093e))))))) (q (q (q (q (q (q (w 0x712567c63908b5 0x2b44579417d82fa 0x16c0ab40bf817e 0x2b3e0308ace95a3) (w 0x2b6e48e84111249 0x2bbe49e84111269 0x1d8a580c4111215 0x1c243c647638e12)) (q (w 0x2c1612b82b08f1b 0x3ac1b283270679 0x1c263848780960f 0x1e0620c84131305) (w 0x116a558cab10539 0x1da414e4b098286 0x2c36030845a9617 0x11ea587c1cb02b1))) (q (q (w 0x3ec29a4b118f72 0x2c5602581589627 0x1de63bc88270e55 0x272c3d54b1782b2) (w 0x2c6e07288949633 0x245258ec9cb0eb5 0x245a58fc36f06d2 0x2c8658f892f06ca)) (q (w 0x277a591c0eb0679 0x2c963558105077e 0x1cb4593c80f0f5d 0x2bde0758af69653) (w 0x210a595cab90a21 0xd42596c06100ba 0x1caa597c6ab020a 0x1bbc0004b31944e)))) (q (q (q (w 0xefc59746ef8de2 0x2cbe4e987768de3 0x1cb4599c80f0ebd 0x2cde4f38522966b) (w 0x13e4358810d13ca 0x2cee56c85229673 0x2cf6358810d064e 0x2c8a59fc3cf0dbd)) (q (w 0x2cc40a94b418e12 0x2cc42874b438a1e 0x86c10f8b22968b 0x2d261b2892c968f) (w 0x14925a5c3711259 0x13e455b452583b2 0xd4434b8348969b 0xd4608388ac8693))) (q (q (w 0xd3a5a7c7790679 0x1ac45724b51864e 0x2d4e351852295cb 0x2d5611786390501) (w 0x1c2e3858783069d 0xcea5abc0910189 0x55a526c72f149a 0x41c45a4b299652)) (q (w 0x2d6e18d80c496b3 0x244a5aec06116a9 0x2d525afc9070b42 0x2ba60308acf15d2) (w 0x1ea2372c3db0dc9 0xdb44a74b619062 0xdb44824b63920e 0x1c40614b65929a))))) (q (q (q (q (w 0x2da62b186b496cf 0x1e0c5b5c8310eb1 0x2cee3588b3a96db 0x11725b7c55b0d69) (w 0xebc55e4b718096 0x2dd617680aa96e7 0x223a4e4c5631391 0x2b0c2914b77873a)) (q (w 0x2dee358835316f3 0x28925bec7a908a9 0x45c45b4b7f8246 0x2e0e373895a9703) (w 0x10e44834b858dda 0x11f425d8ae28873 0x156c2b18443090e 0x189402484090d6a))) (q (q (w 0x1ad205fc0bf0c4e 0x2e264d78b878ac2 0x158c36e84c30885 0x2e2420486b50a52) (w 0x13e459e4b8b8092 0x247c2a08920967b 0x287419d4b8d90d2 0x263c2a68980971f)) (q (w 0x2e4e2de86dc9723 0xbac11283d915b9 0xd945724add935a 0x248c56e893b15cb) (w 0x118c2ae8a071336 0x165c26184430892 0x14a429d86df0dba 0x1024212823f0d6a)))) (q (q (q (w 0x2fc31386250092 0x14a62ae86b488c7 0x154c4d28b3d1331 0x24b421286b50a76) (w 0x8fc44189af128a 0x189c05f8b8b08c6 0x220c4a28b490c4a 0x189c05f8b8b08c6)) (q (w 0x10445744add8c4a 0x15744db89991316 0x24b45a586b50a76 0x26bc56e825b1226) (w 0x8fc5c584631106 0x2fc3138625084a 0x189e41887f288c7 0x48c1ad47838f06))) (q (q (w 0xcf4350860895bb 0xefc08b8b7a95d3 0x1a3424f8688967b 0x2d2617680ac893f) (w 0x245259cc5411671 0x28da5a5c36b06e2 0x14c44904b8b8aba 0x1b6c2158597172b)) (q (w 0x1eac4198b97959e 0x20d45cb48338d4e 0x200c418881d0f52 0x182c13586190ffe) (w 0xdc441988270fea 0x20ce35385f90c6e 0x21457b83a305a9 0x1c6439680b902a2)))))) (q (q (q (q (q (w 0x1ebc0ea881d101e 0x13d422f88450f5a 0x1974113868b099e 0xc642a686070c16) (w 0x16ec3318a7485ab 0x133c490868b0a62 0x1eac567845f0856 0x199c16a87f5104e)) (q (w 0x246c35983191066 0x1534030892b15b6 0x17e448e8637123e 0xdc435b8927124a) (w 0x24842d889d685ab 0x24b416a86b50aa6 0x15341e788ab0562 0xe9c1e683c50796))) (q (q (w 0x245c493806101f6 0x233448f8adb1256 0xdc448e835d06b2 0x9ac30e42d59716) (w 0x1fac3fd88070c16 0x249422d85f90f62 0x1c6648e863715b6 0x1eb630b86990db5)) (q (w 0x1ec6008800d026d 0x151c21585b10a3d 0x148c34f86169067 0x29d62c689f093af) (w 0xc5c1654acf81ca 0x17ca5cbc3f707f6 0xb5448a4b998afa 0x143a16ac36b06e2)))) (q (q (q (w 0x5cc5214b9b8b1a 0x2cc40a84b9d82e2 0x140018136973f 0x2e8e1ac89149743) (w 0x2e961fc82c507ed 0x117a5d3c7ab08bd 0xf3448a4ba99572 0x2eb61ae89149757)) (q (w 0x7340728b9f0a21 0x1fde54987f6973f 0x18ba549c5bb0a61 0xe9216ac2d50c76) (w 0x2ec61fc8baf841e 0xa7c15482e50e0e 0x1141aa863b04ca 0x24842a985370d6a))) (q (q (w 0xdc41128269122e 0x16d42984bb385aa 0x10445118510976b 0xf3c2de86e0976f) (w 0x271c504850e9773 0x18402d884e9777 0x20c43e0850e977b 0x2efe57b87cd0b1a)) (q (w 0x16c41d185211116 0x22ac49682b1020e 0xf341e783c509f2 0x1ab41ad891f171a) (w 0x5041308045124e 0xdc44958517044a 0x13e45df89c69783 0x145c0a0891f171a))))) (q (q (q (q (w 0x16c41d18bbf9116 0x24b415881070d52 0xf341e783c51156 0xe8c1584bc39256) (w 0x1b844964bc58742 0x1b7a5e3c5970b62 0x1aa44968bc98ce6 0x9a41328bc7177e)) (q (w 0x3ec112892b178a 0x2f2e2e286e0978f 0x2643dd82e30df9 0x197c33081c708f6) (w 0x16a42d686d70db2 0x20a45df86d30b2e 0x1f14413881d0ede 0x2bdc2c6850f0f86))) (q (q (w 0x249448f8b8d09f2 0x246446585170282 0x1adc354888b1252 0xddc1c28bcb125a) (w 0x80c1fc82c50562 0xd6c07d8bc71156 0x2f145e18389047e 0xdc45e082251256)) (q (w 0x1dbe39881508dfb 0xaa417282eb1761 0xfea37ec6fd053e 0x1aa45df820f0632) (w 0x24b415881070b62 0xf341e783c51156 0x2d140a847bb9256 0x2e342c684f915ee)))) (q (q (q (w 0x2114083805b123e 0x80c10b888b1156 0x1eec1fb81cb041e 0xdc40a086fd0e0e) (w 0x144237ec517044a 0x15cc457482995aa 0x245a2b9c0fb020e 0xb541b88bb30dfa)) (q (w 0x2ec610783fa85ab 0xdac1b882d51229 0x2ece5dc892085ab 0xf3c5d986fd06b1) (w 0x2ee61b88b4b125a 0x28663d78a190a45 0x2f06023804906b9 0x116a5e3c5950bdd))) (q (q (w 0x5bc0d84b199632 0x1bd430b80010dae 0x209c40d87411002 0x182414e87f50ed2) (w 0x1a9c13582430492 0x290a135c6350bf2 0x1c623b4c6690cd6 0x2474030891f0a9a)) (q (w 0x249c3538b8b06e2 0xdc416a8bb9084a 0x286650c845a9773 0xf2c4668bc30f75) (w 0x2f0e31d86b48f77 0x1eec4908bcd8aa6 0x154c35a4bcf9746 0x1bf4312892117a3)))))))) (q (q (q (q (q (q (q (w 0x2ee41b882d51696 0xdc45a58bb9179e 0x275422d42d586d6 0x13e456a8a188dfb) (w 0xb5448b4b4b8892 0xbac13242d586e2 0x2f3e01e81689773 0x2ee25e9c12b0a6d)) (q (w 0x14dc1ae835b1782 0x82407c4bb98256 0xc01e816902ce 0xd6c17582650016) (w 0x28242914bd586ba 0x1ab4215853f13e2 0x191c4a54bd789f2 0x2f66077858d17ae))) (q (q (w 0x12c215853f1695 0x2a744e4816b1296 0x49c5ec888f0412 0x253c3568bd501f6) (w 0x245c1b1892f1772 0x23544a48269129a 0xb54436856112aa 0x1a741a949c98c62)) (q (w 0x203c41a87890db6 0x2a764018805103a 0xb5443689c9170d 0x1fac403861c9393) (w 0x18725a5c7d50d42 0x1eac400845b04e2 0x1fd656487f5104e 0x21ec43485f90822)))) (q (q (q (w 0x21d431b842b0d5a 0x15842a98a0710ee 0x2f6e2ec86b50a76 0x17e4208853f0fe9) (w 0x191c43947f58d5a 0x2f76318860b0822 0x3bc1ce858d14b5 0xfec1e58bc494b7)) (q (w 0x2f145654bdf87f2 0x2f7c18c830f0562 0x217c5f0c20f1597 0x191c439841114b6) (w 0x1f1c3be888110ca 0x21ac5ee87f9101e 0x21a42fc8363045e 0x2f765ed887b10ea))) (q (q (w 0x1ab42918b4b16f5 0x2a7654e86189697 0x1b4a2bac1730ae9 0x2dee2898af995f2) (w 0x18225f1c4170cbe 0x198411586d30fee 0x2f9e323898897cb 0x144c32f84fb0ed1)) (q (w 0x1adc41187c10da6 0x2fae3f587fa97d3 0x17d25f6ca550c0d 0x117428e84cf0b2e) (w 0x209c02587ab0f9e 0x27c407d87c302d2 0x14fc27c80ef17ae 0x24ac4f588aa97df))))) (q (q (q (q (w 0xc641e849eb9236 0x20125f8c3f707f6 0x16345eb4805901e 0x2fd626f85f497e7) (w 0x24845fbc5bf0be9 0x1c6422c853f099e 0x1ea43f9860b04ee 0x2b6c30e87ff1062)) (q (w 0x2fe649285f90892 0x10ac49085bf0a61 0x2eac5d14bfb884a 0x24b25d1c23f048e) (w 0x1ab435389151766 0x2e8c5fc4bab8d5e 0x14142ba4ba397f6 0xac41bb8be90ed2))) (q (q (w 0x199c345830f0632 0x164c36d86cd1116 0x24b424586b7077e 0x16d42dd857d122a) (w 0x17dc5dc85970b7a 0x14fc26789210bea 0x197432f871908b2 0x182c30382770456)) (q (w 0x1ea43f987db106a 0x1ffc4018831103a 0x246c466821504d2 0x24a448c88cb1256) (w 0x24942fc844915b6 0x14fc5dc89208a0b 0x9c41238719122a 0x112413485050c3a)))) (q (q (q (w 0x141649285f9119a 0x1d025d9c39f17c9 0x15d40d887d9104e 0x2ecc3b484fb02e6) (w 0xac44228377039e 0x222c18783190646 0x15f42c984a50d16 0x13a454e85f70cce)) (q (w 0x122c35b83bf091a 0x16ec07d8247125a 0x24542cb85bd0b6a 0x24845dc85310a6e) (w 0x22ac28284250856 0x24a42fc8bab1746 0x246c49588cb1232 0x8541348925119a))) (q (q (w 0x10ac3fa45058ac2 0x221c5dc88988e83 0x4ac54347d9911a 0x17d2543cbb90feb) (w 0x122c54ec4df0b76 0x2e8e54389331286 0x238c4d18acb1271 0x2fa62c985f697cb)) (q (w 0x16442f84bf989d2 0x2fe45d18bfb8b6a 0x296c3a087d917ca 0x1fe440787c70efa) (w 0x9a4208822f1592 0x29da3ecc363042a 0xcc422e89f1099e 0x205c30e86a504e2)))))) (q (q (q (q (q (w 0x1fac3d487c1100e 0x148c3e687d51062 0x13e421586a70d6e 0x1a0c1fc42718a7e) (w 0x2e8e1e783318dbe 0x267407d8271136e 0x23ac49e8bb917aa 0x9a410a86310fb2)) (q (w 0xf141ac427186c6 0xc3c18c82650562 0x22742c68bee8fb3 0x49c21587d917be) (w 0x26d45dc8bd5133a 0x1a4c2fc88eb127a 0x18c4282836304e2 0x9c61348561042a))) (q (q (w 0x1d0c05c81870361 0x1f44418881d0e2e 0x1c5a05cc1cf0f9a 0x6c405b873f1062) (w 0xa7423d8171013e 0x1f7c40d876d0f72 0x92400086fb0dea 0x1ffa0c3c1cf0486)) (q (w 0x187413f850596d6 0x2e42938501030e 0x133c27a885100be 0x15f42c785810bee) (w 0x1ab446e8961132a 0x197c13540b98856 0x6c430e8171030e 0x73c2fc873f0ffe)))) (q (q (q (w 0x9fc32f818684d7 0x20c441187590da6 0xcfa0c3c6b704d6 0xcac06e8527165e) (w 0xca43b440dd8a02 0x15d43d686a50cbe 0x20d440388170da6 0x20743f588230fb6)) (q (w 0x1f343e887d51062 0x1adc35685f90a4e 0x132433e426b8b62 0x61a264c5f50d16) (w 0x133c27a885100be 0x37413584ff0992 0xac415982d10172 0xf141e58389112e))) (q (q (w 0xfe41fd8bdf074e 0x22dc00b87d90b62 0x49c4cc86ad0856 0x263407d81231516) (w 0x24dc5dc8bd51746 0x26441b185f9045e 0x26544b088dd123e 0x9c446f8963132e)) (q (w 0x8545ed863104d2 0xb544e48bdd0ac2 0x61e323897c8173 0x1a9419f8a291021) (w 0x206c37a80010656 0x122c2b3847b0f72 0x10c421984df09d2 0xb445f1826b0992))))) (q (q (q (q (w 0xac42c680ef0566 0xf141e58389112a 0xfe41fd8bdf074e 0x22d400b87d90d6e) (w 0x49c4c586ad09f2 0x25fc07d81231516 0x24d45dc8bd51746 0x260c1b185f9045e)) (q (w 0x25744af88d9130e 0x9a4323891d11b6 0x61c5f382150c62 0x49c132426b8ac2) (w 0xd641ad822505ca 0x163e03b8aa68aeb 0x1bd64a283631259 0x1c5e49e83631249))) (q (q (w 0x5bc04d809d1561 0x73c0d881b302e2 0x2f7405c826a8e7f 0x2e64e482d517b6) (w 0x20c42c687c10a15 0x271c5ef87cd113e 0x14fc35485b10632 0x22fc15880fb09f2)) (q (w 0xf2c5ea899f137a 0x2a1c5d183cd078a 0x9a44938363127e 0x261420889bb11de) (w 0x26c410a89930c8e 0x142a3b6c5610d6a 0xd8c49f47b99412 0x1db41fc8575124e)))) (q (q (q (w 0x21f43b6c21504d2 0x2e616a89c90172 0xf3c36f862306b1 0x1ee62c687b88c47) (w 0x1f463e3877d14b5 0x189629b862506b9 0x3ec1ae47d58256 0x15845e147d9847e)) (q (w 0x204640787f88fb7 0x208e0b4802902c9 0xfe241ac7db0171 0xc5c1e849c985ca) (w 0xac2514c3f707f6 0xfec1e283cb0632 0x10943174b6b87ee 0x9fc22d823f1773))) (q (q (w 0x17c407875f0f5e 0x85c42f883b0fa2 0x18e42088b6b041e 0x18ec35a853b140e) (w 0x176443d8875045e 0xd8c435888110ca 0x1dfc19f427f90d2 0x1f2456487eb0d42)) (q (w 0x3bc407850b0ff2 0x8bc20887d10b1a 0xfc412f83588ebf 0x217c1078bdf178a) (w 0x281c43b84f90ebe 0x21d435a853b0aa6 0x21942ec863b10f6 0x21a41b1886b1102))))))) (q (q (q (q (q (q (w 0x20d4436827f0712 0xac205cc2d50172 0xf3c1ac425f878a 0x264c27c899e84ff) (w 0x189e31387cc8f5f 0x10ac20885230c16 0xb9c52447c98bf2 0x1fe601f862e8f9b)) (q (w 0xb2c1fc82e90dbd 0x1bfe37f80009493 0x6240c680891739 0xbcc3454089839e) (w 0x2225edc30f07f2 0x27c04e8b9d073e 0x1ce43a181b30362 0x17c22f4089839e))) (q (q (w 0xe241d383f6873f 0xf2c4e483588e87 0x2f76130835c9393 0x31a30fc42b0c3d) (w 0x19cc1324be5814a 0x2fbe36f83590cf6 0x1ce428e81a90311 0x1f14413881d0f9e)) (q (w 0xf7c52c41a98f86 0x1f1633386de8e73 0x186252cc2ef06b1 0xc09f4bfd8bf2) (w 0x2cac22d413f800a 0x1e663cd879897ff 0x1ab421585f90c39 0x300e5f5872e9803)))) (q (q (q (w 0x1a7c3978beb0c15 0x2e7e0e68b9f02a2 0x4e609e800b0271 0x4f610183d107f1) (w 0x10443ff8b6108b5 0x14fc4e347ff9802 0x2fae227851096c3 0x1fd2401c81d1005)) (q (w 0x165c2f847f58686 0x301e2d888aa980b 0xe92604c0ef1735 0x2eea605c29f0552) (w 0x10ac28e4bbb89f2 0x1ab42158718981b 0x249a607c91d0a7e 0x247402f8c0f1786))) (q (q (w 0x1ad4422891f0c8e 0x2f645e189549823 0x30441b68b65111e 0x84c104826901f6) (w 0x2f662b086b5042a 0x2f64608cbc317a9 0x1f225ecc56104d2 0x1ab4607853f04ee)) (q (w 0x2f0c3238927123a 0x3ec27c89250c62 0x30442b0891f0d6a 0x252a13bc56104d2) (w 0x2f0c32389550e82 0x1d7a607c36d0c62 0x303c4a94c13873a 0x9a413b836d16ca))))) (q (q (q (q (w 0x9aa13bc5610d6a 0x15845e1876d04e2 0x9dc2b086b504d7 0x1d1e3cd87468edb) (w 0x214440480170e7e 0x13d460080fb1516 0x13240c38bd51326 0x258c35a86311786)) (q (w 0x23744b08995132e 0x15844cc85b11322 0xac444b82b305a2 0x1db44cb88b717be) (w 0xe9c1e783cd078a 0xbdc13783f907f6 0x9dc1f489c9106a 0x2a1a137cbd904d2))) (q (q (w 0x15841a186b50faa 0x9bc134892104ef 0x1db413b8b628edb 0x26323b6c26f04d2) (w 0x1db435a827704d6 0x9be134856104de 0x191c49382711239 0x158448b86b51786)) (q (w 0x9bc48a8367123e 0x24d4138893684ef 0x1ad45e18647127e 0x15841b68363125e) (w 0xd9e2be8c0484e3 0x9be137827104ed 0x1f0c5c58acf1239 0x41c0a8872b104e)))) (q (q (q (w 0x83c455888b15ee 0xb5413c81cb0406 0x9c62a08373122e 0xdac48a87bb07f1) (w 0xdcc48b82d505ee 0x247c138826f10d2 0x14da138c26f10d2 0x2eac07d8719084a)) (q (w 0x2b6c493854d173e 0x2bdc5c58bc3123a 0x80c10788ab1116 0xb5413d827504f2) (w 0x154c1b98917123e 0x1241324277924a 0x3ec5e18bad0a6e 0x247456d854d173e))) (q (q (w 0x222c57b88ab0c8e 0xfe45ef89c9079a 0x154c35a892504ee 0x9ec48f82711242) (w 0x245417b827904ea 0xdcc1b582d5122e 0x9bc13488691256 0x21f43a0887a84e3)) (q (w 0x21d405c827b1786 0x9bc1b68b8b10e6 0x21ea13bc27106e2 0x2e2c439853f1826) (w 0x21d427c820f10be 0x9c41b8836d10da 0x1d7c43d427984de 0x2e2c13b88730a76)))))) (q (q (q (q (q (w 0xfec5ef838910be 0xbdc44084f904f2 0xd8c43588750172 0x9bc1b8836d10da) (w 0x2044564427784e2 0x9e620885f90fa2 0x2e2c5e1887310fa 0xb56107827b90be)) (q (w 0x21ec16a8bdf04f5 0x21d413b88770aa6 0x220443582f704ea 0xdc41b1886d0172) (w 0x2e6137827106da 0x158435a826b11bd 0xdb41b888d510ca 0x1e7a05cc0b9119a))) (q (q (w 0x9ae20e847b156a 0x19cc3728a130dc1 0xac41ed86e084df 0x22fc08b893e84e3) (w 0x9de1e986e084eb 0x2d2213dc4cd13c5 0x1045ba42d58082 0x19f632d867c8dcb)) (q (w 0x1112223c409088d 0x102422144458812 0x108e20384228887 0x98a210c4070841) (w 0x8941334263844a 0x996112826484cf 0x8f2332c6590cc9 0x196c53e423d8446)))) (q (q (q (w 0x1d0611187cc8e33 0x94a127c21d049d 0x8741284253843a 0x10761ff841c84a3) (w 0x19c221ac4010869 0xffc20d46718ca6 0x19be329866e8837 0x8da2fdc6550bf5)) (q (w 0x86c11c42378436 0x1d7e1b289ce8473 0x2d323b6c8f7151d 0x18cc60047bb8a7a) (w 0x1f3635689c28f87 0x20ca3eac6ad1389 0xc545444833820e 0x270e2038a80906b))) (q (q (w 0x15ca4e2c3651649 0x7fc5144573821a 0x278e2c58be2939f 0x1eb24efc36513bd) (w 0x194c3b447ad8d4e 0x284e1a18a868ed3 0x27823e4c6ad0f91 0x1bec00049e18436)) (q (w 0x1bce37980008df7 0x33a000c6f90001 0x1c8c06746f98e42 0x33e39280ce8e43) (w 0xa72391c7650539 0x1dac14e47258ece 0xb8e3b882e2853b 0x11ea1c0c7910701))))) (q (q (q (q (w 0x1edc23d47658f6a 0x11ee3de847a8ecf 0x17ea3b5c7ef0bf5 0x204c35245fb8fe2) (w 0x1e4640a86a48ee3 0x1a923dac8190d49 0x20c437c46a5902e 0xe0641883808df3)) (q (w 0x1dc2390c8270e41 0x203c38d4771904e 0x1e4640e87908e37 0x1cba38ec7eb0e39) (w 0x1fac3a2472f8fd6 0x1cf63cd873c8e8b 0x33a38fc79b0e3d 0x207c39140cf8f36))) (q (q (w 0x1d9640f87648e47 0x1c92379c8210de5 0x20843b347259042 0x1c3e40d870e8ecf) (w 0x1d523a7c81b0e9d 0x206c3cf47559036 0x1e7e40d87a48f37 0x23b5c81b0ed5)) (q (w 0x203414e4001901a 0x1cde3ef8736853b 0x1bea3d0c7df0f41 0x25dc00a46fb8fbe) (w 0x101e20380148f4b 0x521fec3fd0029 0x11fc00a44098812 0x1ede480801488ff)))) (q (q (q (w 0x523dec96f0029 0x258c00a47df92be 0x1fbe4a480148fd7 0x523f8c97b0029) (w 0x24cc00a480d92ce 0x204e4b98014901f 0x5240ac8710029 0x246c00a481792d6)) (q (w 0x206e42680149033 0x122a00ac8930029 0x2424540138026 0x3e007848a8013) (w 0xff2245c8f30f49 0x8842fd43fd91ae 0x1dae110876a8bf7 0x1ef23d2c8c90f6d))) (q (q (w 0x236c3ef47b791d6 0x1f7e46f87ea8f7b 0x1fc23f5c8d50fdd 0x238c40647ef91ee) (w 0x2036468880e8fe3 0x2052407c8ef1025 0x239c40b481390ca 0x205e4668818902b)) (q (w 0x5240cc8411035 0x18cc3e44015910e 0x206e1178ae88f93 0x20761178a470671) (w 0x207e19583291561 0x20861a0833b045a 0x207652589cb1039 0x209e1d781170699))))))))) (q (q (q (q (q (q (q (q (w 0x2f5a418c78d0699 0x3bc1ce8c090352 0x6a62c6842b09f2 0xd6a420c73906b5) (w 0x11ca426cbef024e 0x290a438c4ef0c96 0x182c32882b9092a 0x10ac49348878c12)) (q (w 0x10b437b4893923a 0x23ce290851f0a02 0x1704480c4df0bdd 0x14fc35681a89237) (w 0xc9c5c789ee8353 0x1e92499c3af06c2 0x205a4a4c127023a 0xfe24afc127023a))) (q (q (w 0xc5c12f496387a6 0x97e1fd83f7061a 0x2aba4b3c79d0835 0x14524b5c4fd09f6) (w 0x2cc428a496f81ca 0x3944bbc15912e7 0x29c419d497b8b0a 0x2ac2514ca4b144e)) (q (w 0xac2523c2430492 0x1bda18bc317061a 0x91c5fe4a7181fe 0x2a062cb86dc94fb) (w 0x86c13e4a878cce 0xf341ad4a89843a 0x25141ea88ac9517 0xf341e788c4951f)))) (q (q (q (w 0x3f40a94a8f951e 0x1a541a64aaf81b6 0x289c4ec850f0d46 0x4140a9872b0e52) (w 0x2ba6123861c956b 0x1faa592c43713a1 0x2d26004800f0026 0x2d36030841108bd)) (q (w 0x3225b1c245069d 0x2f92046c08d00e6 0x4245384b7580d2 0x2e7e030815694e3) (w 0x1e4a5d5c1350fdd 0xf0e1bc83c3053a 0x1e4e20183ff0a15 0xc1e18387230ee5))) (q (q (w 0x1e8a3b2c7650f7d 0xffc011841b0dfe 0x1e8e32a86088ee7 0xd2a3dfc6a10c39) (w 0x86c1404bad85b2 0x105c3814bd5843a 0xd430e4bd98cbe 0xb6c16b8bfc806b)) (q (w 0x145420b896a97c7 0x185a5f2c7930a1e 0xcc01a44b98972 0x30061d3834a806b) (w 0x181a602c6730d19 0xf3c1fa4c0f8bf2 0x125e24b8606982b 0x11ba60bc5d11159))))) (q (q (q (q (w 0x18422e4c1989e6 0x1e8e32887a29837 0x117a60bcc171289 0x841404c1d89ae) (w 0x4c00787b6983f 0x1cbc0a94c218012 0x56459a82849847 0x309e099835e984b)) (q (w 0x2d25a4c9591691 0xc8c42340a38146 0x30a6191885c816b 0x30ae32886550c0d) (w 0x29ca616c0130811 0x1872617c2f905fa 0x13ec2854c318492 0x117c0828b289867))) (q (q (w 0x30de3578a7c986b 0xa0a61cc2cb0dc1 0x1a643694c3b8a0a 0xae415a82b70c12) (w 0x1b7a412c8251396 0xa0261ec3190596 0x17e4123860b163a 0x31061238280987f)) (q (w 0x18d453e84b70c39 0x12de12386af0bf2 0x1b7253ec72f02ad 0x300c0ac4c438ce6) (w 0x31163c688089807 0xd22623c3e30dc1 0x2c42624c15713b6 0x1d622cdc5a50b36)))) (q (q (q (w 0x1d741f745a5947e 0x2f5458e860a8ebb 0x178251fc21b0442 0x174445b4bd59556) (w 0x17444584c4b9332 0x30ec30e4c4d92f2 0x18d42fc86af048e 0x1e2c397814e9877)) (q (w 0x31460998a24989f 0xa0c59acb3502ad 0xc6418782b098a7 0x315e10583fa98ab) (w 0x316607d84250a71 0xfea62dc9cb0c0d 0x10f46164c5d8646 0xb343324c2d886e))) (q (q (w 0x31863578ae898bf 0x318e273841f08e9 0x11c624d842308e1 0x18bc31482ef04c5) (w 0x1ce0398c6284c7 0xb6239802d08d9 0x2ff224dc42308d9 0x1cc44044c638cce)) (q (w 0xac41ed86de98cb 0x2b8a633c31b0622 0x29c0624c698cf2 0xf8c36f40a78622) (w 0x29406043118cf6 0x319e633868c98d7 0x3072636c1051171 0x3945cd4c1d80ba)))))) (q (q (q (q (q (w 0x12e621484b898df 0x31c6207865f0c0d 0x31ce08283af0699 0x31d63fd8a5d0a15) (w 0x29c463bc24d069d 0x31e65398b0b0df6 0x31ee25884ad0c2d 0x19c263ec42508a9)) (q (w 0x1cac0a946719016 0x32062e3853098ff 0x18aa63cc6af18f1 0x118e36a862908c6) (w 0x1884641c4c50889 0x289c580850a8c43 0x2c0627c89c70f9e 0x17da642c673167d))) (q (q (w 0x17d2235c6b508d6 0x170e2e184db89b6 0x7140e182f10155 0x111a643c4850b72) (w 0x4fc07c4c898986 0x243209fc16b02d2 0x32360d48c8b8c76 0x4ac647c6251425)) (q (w 0x23ec64689071923 0x158435a88f906c2 0x22a40e58b8b1206 0x23f4104888903fa) (w 0x3042646c905042a 0x158446489499292 0x1ab42158a189823 0x14fc2088bc3121a)))) (q (q (q (w 0x18c4482890b09f2 0x28662b0804b0d6a 0x2f5c649cbc31219 0x3dc44489050b1a) (w 0x241c50c816b01ae 0x304441180fb0256 0x158447c836111f6 0x28666468b8b1206)) (q (w 0xcd44e383670da5 0x181c30786930d32 0x29744e988111056 0x14fc28887c10f8e) (w 0x2dea1b3c41109f2 0x1b4a307c6990d3e 0x297428946938d36 0x181c34d87fb16f7))) (q (q (w 0x2e1a608c60f0da6 0x19cc61e4c958c62 0x30f43418b86992f 0x24444648a1911fa) (w 0x14c431086dc9933 0x3e409f80030b7a 0x2e1c0b5816901a2 0xf3c1e98bc50ac2)) (q (w 0x326452283f907f6 0x32345c588c91222 0x241a09fca1911fa 0x4945f9c88917e6) (w 0x232448883e7178a 0x2f5a1f3c0fb0706 0x4a448383670d96 0xf9c60580f70f4a))))) (q (q (q (q (w 0x4fc64a8b8b1206 0x286447e83fb07f2 0x5a406880fb01ae 0xd9e47c8c8d02d6) (w 0xd9c0958bdf17e5 0x35c07d890d1216 0x5ac0b48bc3120a 0x240c46489110ac2)) (q (w 0x286447e8c8d1716 0x92c1268ab086cf 0x296c1a984fd0466 0x28c43bd87870f22) (w 0x2224246808907cf 0x3dc00483bf064e 0x1e9445488f9002e 0x4a409285bb11f6))) (q (q (w 0x15dc5eb89070256 0x17e420885970afa 0x242c2fa85f70d4e 0x2e1c5e18685121a) (w 0x1adc48788ff118e 0x31541bb83231086 0x35c47e88c91222 0x2e2c48180fb01a2)) (q (w 0xd9c09f89131432 0x4fe646816902d6 0x24121b3c65f0da5 0x1b4a09fc561027e) (w 0x117c30084cf14ee 0x2844593882b067e 0x1f043e38a5d0e12 0x242c20885110f96)))) (q (q (q (w 0x2b7447d83270f0f 0x1aa435b83f70712 0x1e1a3c8c4f90a7e 0x14fc35486b70712) (w 0x23ec1938bf109f2 0x23244888791079a 0x35c47c89030096 0x23f46468b8b02ca)) (q (w 0x1e1e2b0813f1432 0x1f3c3b885f91215 0xc9c649842b0a46 0x14fc35486b711f2) (w 0x158427c8b8b1206 0x1e1c09188fb01f6 0x38421686f28f0f 0x289c593851108b6))) (q (q (w 0x3ec4e387cf0fa6 0x13e429f80171046 0x23e448584111292 0x231c47d83750f1e) (w 0x32340a088c911fe 0x15842d886a90096 0x240c09f87871152 0x116a1baca191716)) (q (w 0x242c593842b0822 0x271c5e187d3121a 0x16c42b08375022e 0x1aa429f87871152) (w 0x4fc0258b8b1206 0x1e1e01f844486eb 0x1e3e29a85370b76 0x3154044837707cd))))))) (q (q (q (q (q (q (w 0x22245ed84c901de 0x17dc2be8593094a 0x231c488848d09d2 0x1b54464890f11fe) (w 0x24342fc83270d6e 0x2ed400443e7877e 0xf9c45444c9888a 0x210c54e81250992)) (q (w 0x47c3d2801700e2 0x24443c780fb0076 0x240c48584110aaa 0x15540928a3287cf) (w 0x241c2aa8bc28993 0xf9c47d479186ea 0x32345c587911426 0x23f447c8555027e))) (q (q (w 0xf9e1ba89071432 0x11c25d8bc30889 0x155429885f50a6a 0xf9c353890c9293) (w 0x2e2c4a485970f22 0xdd61ba8907191a 0xdd21f3c03d0ff1 0x1bf44fb4375992a)) (q (w 0x291447d842b1152 0x2f0c64c8ba3121a 0x242c2088561170e 0x32345c589030a7e) (w 0x286447e813f0096 0x4fe1ba8913192a 0x4fc48385bd1291 0x32345c583751226)))) (q (q (q (w 0x89c384833e827f 0x4fe09f890486eb 0x1e461ae803d02cd 0x2324373884d1225) (w 0x49c17782648ff3 0x1ad41ad83590c46 0x1fe44844623967e 0x1b9c48447f9827e)) (q (w 0xf3c489813f109b 0x1bb447e47f98ff2 0x4fc48487f91293 0xf5419886b49433) (w 0x28c637389128663 0xd8447e81fb0662 0x286447d813f1212 0x2c0432389028663))) (q (q (w 0x45c2d185830d6a 0x14f435883311152 0x241409f8909120e 0x2f12198ca1911f6) (w 0x3152524c3a31492 0x296e1fb83fb0792 0x81c46489111492 0x31f42984a499462)) (q (w 0x22a53bc5970bba 0x178426b84d10e02 0x8d4119817314ee 0xcfc542818918e2) (w 0x1cf459388110fca 0x1f2c3e38a270e12 0x243420885f90a2a 0x191c31d8903153e))))) (q (q (q (q (w 0x160c193890f11fe 0xe7448280ef0c62 0xfe2380c90b03a6 0x27cc51840bb8176) (w 0x292444487011152 0xd8447e83310d6a 0x4fc4848a1911f6 0x14d426184448663)) (q (w 0xec0b547018a6e 0xcc447c4a1982ca 0x1bbc3ce841c8663 0x29262b18330883b) (w 0xd6a53bc5970dc1 0x28544544a9f8256 0x4fc48489070b46 0x2c06198855b0b2e))) (q (q (w 0x2424580855b16bd 0x2eea580c331027e 0x22a40778b5f822e 0xc641d18a451112) (w 0x28245634ba38d62 0xe8448688890f9a 0xb2c1fc8c55192e 0x232448885831746)) (q (w 0x241c4828a3109f2 0x4fc48488f90ab6 0x292448183310a76 0x292658087f911f6) (w 0x45c2c280ef1775 0x24242ad8907120a 0x23ec198853b027e 0x81c4448b010ff2)))) (q (q (q (w 0x23e42c2c1fb1152 0x2e8e08b8b609603 0x2fce358855b120d 0x23ec5f98b011491) (w 0x2d82524c3310ff2 0x296c4894b0193a6 0x242446489110dce 0x2fcc2c28a49027e)) (q (w 0xcc43fc88fb11f2 0x144419b860a8663 0x18a405f862a866f 0x289c4e583368b0b) (w 0x1f345048af4866f 0x242419889488ff3 0xbcc52c413f827e 0x4b409887a48663))) (q (q (w 0x296635689c69493 0x219c52dc36f11f1 0x1141ad4bf3827e 0xf3c4648bef04fe) (w 0x1a2a5f9cbf311fa 0x25ba63ec65d099e 0xd9447c496f8822 0x4fc4338bf311f6)) (q (w 0x3236022826497e7 0x2cfc13f835b0662 0x14ac1ad4c93879e 0x2bc264ac3cf0dc2) (w 0x241264cc3a1062e 0x159435a4c9b8822 0x147c50d8616993b 0x82c18b83fa993f)))))) (q (q (q (q (q (w 0x328e50d861c9943 0x2eea518cbf31461 0x32644e74bf38d52 0x1b8c1748bc4939f) (w 0x2bc40fb83d507ee 0x296e52d88fc9933 0x18cc652c41114ad 0x5b40c44ca78bf2)) (q (w 0x274c53589d69953 0x174072815093af 0x85c10788431112 0x242409f88670396) (w 0x16c45804cab9462 0x80c65588a90e52 0x32ae3548a311212 0x1a22656c4ef0d1d))) (q (q (w 0x199c32e87691916 0x1b4c24c817302e2 0x31540c681890db6 0x297439e882f1056) (w 0xe744b787cb0f82 0x231c48881cd0b1a 0x1adc07588c911fe 0x2f844444c8b8a9a)) (q (w 0x28c448489051916 0x22a41e78913074e 0xf1415882b3079a 0xd9447d83cb1222) (w 0x232409f886711f2 0x2f845c5890297c3 0x2f864858a311212 0x322e5188b8b1211)))) (q (q (q (w 0x2a7426f820f178d 0x18ec222847d090a 0x14d429881351916 0x16c448385530d6a) (w 0x28c44848be10b2e 0xf3445483cf1226 0x219c47c836511f6 0x2fb42884135827e)) (q (w 0x241c5e6890c978f 0x244c09a86a90d4e 0x24241b288fb079e 0x23e409f88671462) (w 0x1c1c5d789c8826b 0x18ec132829f0552 0x1ad41ad8359008a 0xd9447d8a311212))) (q (q (w 0x4d409f886711f2 0x116c0a28522975f 0xcdc3d587cf028b 0x10442fc86ad0856) (w 0x18c431d890b121a 0x13e42ae89030a76 0x24244828553120e 0x4fc43388f91462)) (q (w 0x22a413d81c697c3 0x165c2d883850c52 0x31541918265084a 0xfe44e48523138e) (w 0x1aa465589d307ee 0x2fbc28889130f82 0x242c07d80450822 0x24445f0835b06b2))))) (q (q (q (q (w 0x14ec09a80eb1192 0x241c27c855d1206 0xd9447d89050aa6 0x219c47c8a311212) (w 0x51209acbaf027e 0x1f043e389d3164e 0x25ba0a2c4f90a22 0x4d452d427b8a9a)) (q (w 0x145209ac13f10ce 0x25be2a4813f8822 0x143a518c4ef0be9 0xd2a2b6c5690ada) (w 0x148a52dc21d043e 0x7944bd4baf821a 0x25ce4b9815292f7 0x17c25f0c2150be1))) (q (q (w 0x191c3104c8b8412 0x1d45534cab8dba 0x19343218444954f 0x1e4e2c18792995f) (w 0x2582658c0e302a5 0x15845f04cb38f26 0x32d6527833a97c3 0x32de27785510bdd)) (q (w 0x66a65cc4f50be5 0x17043714095812a 0x3bc19d419b8cf2 0x32f60fd81649977) (w 0x2ba6202840115d1 0x174e33c85d30dc5 0x1f5a24dc02d0935 0x274c3dd48319062)))) (q (q (q (w 0x156c28589650f82 0xffc20184010a76 0x10141ff8abe997f 0x138627085f49983) (w 0x54a661c7090ff9 0x130c29b4cc593ce 0x8540b24cc78a6a 0x33142914cc98ac2)) (q (w 0x28443bb833a9997 0x333e2a98a32999b 0x414668c3650699 0x18dc5744cd3864e) (w 0x131436e4ae98d5e 0x335e319896c99ab 0x116a66ccc4312e1 0xc9c3b84cdb964e))) (q (q (w 0x334e1df8cd299bb 0x101420183270d49 0x17d266fc6b70d56 0x11c29a4ce18402) (w 0x192447f4ce38a62 0x339e1c9875e99cb 0x33a602285570a6d 0x1e4a675c0450a6d)) (q (w 0x258429e8ad31412 0xf9c2384ced8802 0xf9e0018641087e 0xffc20180eb0a21) (w 0x11c63398462887f 0x2b4c22a85db0a15 0x1fec4e98ae714ba 0x100456486390fe6)))))))) (q (q (q (q (q (q (q (w 0x176e20283ff0806 0x2462677c63b08e1 0x1f3c5138cf1887e 0x33d602e815699e7) (w 0x100c2008545175d 0xc843464cf78d62 0x133c26b86671096 0xffc20084550c2e)) (q (w 0xcea66bccd7080a 0x258267cc32706c2 0x16f42f74cfb8a7a 0xa4417583f899fb) (w 0x340665a851099ff 0x18ec4ae8ae912e1 0xec41a64d038c8e 0x33862e28ce09a0b))) (q (q (w 0x20044e58ac91231 0x25b447f8ae91a0f 0x1ad45c5864912ba 0x10141ff8bc312e2) (w 0x192435a4d099262 0x1ac46798bae9a17 0x15844b2896110de 0x1004684853b0aa6)) (q (w 0xce2679c9310806 0x282467b4d098726 0x34364b0886f0f26 0x10ec1318ce90c5d) (w 0x155c51b4ce98c82 0x14ec2b18d0c9a1f 0x259467989691262 0x340a686ca371a1e)))) (q (q (q (w 0x34344ae89311a0e 0x25b432488ff080a 0x176c4b64d0387fe 0x340e68186b48bb7) (w 0x25a449885db1231 0x14ec686895d19e6 0x340c4b0855b12ca 0x2c9c66b89708bb7)) (q (w 0x1f043e3847114d6 0x33b42d0879312f2 0x25742ed88ff0c92 0x259435889611a1a) (w 0x14ec67989690ab6 0x33c22edc9311a06 0x25a44ae886f0a9e 0x13b404980c88f27))) (q (q (w 0x289c3c9896099af 0x176c4378cf70f9e 0x24c467989691a1a 0x10fc59881548f27) (w 0x297466f4ced81d6 0x24c44b08919087e 0x21bc67989690a9e 0x337e686895d0bb6)) (q (w 0x29ac6268ae919b1 0x10fc67687c1020a 0x258466f89791232 0x259467989690a9e) (w 0x34344ae80610f26 0x24c42ed886f06d6 0x7b41fd8946887f 0x3ac1c481590396))))) (q (q (q (q (w 0x1cc449883650ebe 0x212c19087cb0e12 0x1f1c593845709ae 0x21bc2a7896119e2) (w 0x257420083ff0bb6 0x23fc67989691a1a 0xa6222bc919087e 0x24645838793844e)) (q (w 0x12c02e884b0642 0x33c43e5870908ae 0x10fc47f864912c2 0x25742ed886f0a9e) (w 0x33cc4b489311a1a 0x115e26e868c887f 0x14c22edc23f0521 0x13bc23a484b888a))) (q (q (w 0x2ba612d82949263 0x22c23c8c1270f21 0x168c07d823f143e 0x1f0465948b192f2) (w 0x32ce1998770989b 0x147429188b10c39 0x31344e98a6b156e 0x10fc20284030802)) (q (w 0x158c51048b18d5a 0x18d44ae88ff156f 0x22c667d88b10c66 0x25e2626cbc312e1) (w 0x31342c18cbf08e2 0x22c44b8863b12c2 0x2a7c21f48b192da 0x11145108264953f)))) (q (q (q (w 0x14dc2618bc1017e 0x10fc2ad812b0a6a 0x22c44b28a9f05d6 0x259421f812b06ba) (w 0x2e1c4b440bf9162 0x32bc64748b1817e 0x14dc2dd8bc11162 0x2fc4b485610a6a)) (q (w 0x5a2458c43f0256 0x22444ae820908d6 0x14442be858d0a7e 0x15841ff84030a26) (w 0x25b46608ce488d7 0x8244484a9f8c62 0x11ac06b80ef02ca 0x14fc22d446b8ac2))) (q (q (w 0x5ac2c7804b12ba 0x31361ff84010412 0x100c077858d0a25 0x3dc6264c8f87fe) (w 0x4741fe8c8f1122 0x2b9c52e846b024e 0x15843188a9f0ff6 0x259421f80bf12d2)) (q (w 0x1ad44b089191162 0x2fe05f89690ac2 0x2f4a235c25b06b9 0x190435a4891807e) (w 0x2a7e03f81689163 0x31364ce86ad1361 0x11b401684a30845 0x279607589e4805b)))))) (q (q (q (q (q (w 0x31a623e84df18d1 0x1f7a647c9ed069d 0x265c00780090026 0x3d407b87de997f) (w 0x28e61848a389983 0x336612b830b052d 0x11d4262803f088d 0x9b422d4cdf88da)) (q (w 0x290a672c7c30856 0x542676c3b9077a 0xb7c1274cf18096 0x77a127c6170c3a) (w 0x3c437f41df83da 0x4c4094cf381c2 0x33de4408009001e 0x43435889ed0699))) (q (q (w 0x32c267dc9d313b2 0x207c19d4d03839a 0x4645b18236903f 0x29cc58586fb0e9e) (w 0x86c10f8d088e9f 0x1e2c5608b609a0f 0x342635889ef022e 0x147a3e4c4f90f91)) (q (w 0x343621587c31436 0x182a688c25b06b1 0x88410d8d138822 0x96406981369a2b) (w 0x345e02d815881a7 0x2b5a68cc1fb07ed 0x7840ac4ad78b06 0x34761e78a829a37)))) (q (q (q (w 0x347e31584c50885 0x341a22bc67908ad 0xd6a683c8cb06da 0x11c447a4d21879e) (w 0x28443e186b711da 0x236457a87c114d6 0x87435a856311d2 0x160c27c8221043e)) (q (w 0x2392238c8dd0a7a 0x3452238c471170e 0x23a447687c314da 0x874323863b11b2) (w 0x87646e84710c62 0x284452e86c10a1d 0xdc45a387770efe 0x232c0758221043e))) (q (q (w 0xcfc363860c88e3 0x1f1c3848a111022 0x87c28887cb0f82 0x1b0646582210436) (w 0x88410f86c31421 0x1c2419f88dd09f2 0x160c28787cb0f82 0x104446c852911ca)) (q (w 0x11c446386490d82 0x13e410d821f11d2 0x218c2a088cb01d6 0xfd210ec8dd043a) (w 0xce41d382f70712 0x1d8c3848a5b1512 0xd8c10d821f0f1a 0x12f42fb44719196))))) (q (q (q (q (w 0x1aa467788f48a53 0x87610e86ad11da 0x1b0610e8bd111c1 0x1b0636086ed11c9) (w 0x231c68a8cc31a0d 0x18c4323864911b2 0x1b0636088e911ba 0x1832361c6391a29)) (q (w 0x1c24408833f0d9a 0x3ac4b787cb0f8e 0x218c46c85830822 0x156c2ab88e911ca) (w 0x192435a88dd0aa6 0x232c110821b043e 0x28fa10dc21d11c2 0x104431c837100c2))) (q (q (w 0x155c474886311b2 0x87447086b50ab6 0x87e465821b118e 0x2d1a110c6af08e1) (w 0x284a238c8cb06e2 0x233c23888630ab6 0x1b0c3fe87090442 0x18ec47488d911da)) (q (w 0x238410f86310c8e 0x231c36088d3043a 0x28ba10dc8dd0436 0x12fc33e421d823e) (w 0x886344868f043f 0x17d2238c04b161d 0xfea360c21309ea 0x218e17b86c38712)))) (q (q (q (w 0x1daa05fc0bf10dd 0x10142fd476b880a 0x8762ac821c880b 0x25ea2acc63f19b1) (w 0x1ac441345fb8a96 0xda61b48c72904f 0x1c02437c54f1839 0x1ac45d747018016)) (q (w 0x232e1b289e4918f 0x1f22467c48718d1 0x18e45a647c98a7e 0x23661848cfe91a7) (w 0x30fa46ec6ad13ad 0x1ac464748e18c6a 0x5162a3814491cb 0x234a474c635186d))) (q (q (w 0x162c5ec48d38a9a 0x23d62fc8abe91db 0x25ee5de8aad10e5 0x14724ebccb30a21) (w 0x1f3c2158617150e 0xd455849e59002 0xce416c8379019a 0x2aec1a7827d067a)) (q (w 0xc9c3c687630e12 0xb6610d82470d5e 0xb6413e82b70671 0x91c19387630e12) (w 0xb842d2827c85b3 0x91c357863517c6 0x33437d42e191d2 0x182c1a78023006a))))))) (q (q (q (q (q (q (w 0x292c4e589d9067a 0x10fc193875b0eb2 0x8bc35785f90686 0x33610d82470c6a) (w 0x1c2416c801b0679 0x16961a1843f064e 0x106c35c84fd0f69 0x7422784950df6)) (q (w 0x1ff43058609110e 0xa0413e80310b4a 0x10fc53987a1019a 0x18d430e84b70686) (w 0xb842fc86af048e 0x23a4329822f064e 0x140c3da40cd8436 0x25ac3da42e18d7a))) (q (q (w 0x2c443cd86bb0836 0x259a281c21b092a 0xb843da86ef09f6 0xae406685030d7a) (w 0x182c304844f092a 0xd0c21f85a50ffa 0x9f44748653096e 0x18d430e82810062)) (q (w 0x86c2fc86af048e 0x12565d4850a85c3 0x140e27c853f0822 0x1aee124804d0501) (w 0x182a20ec21b0839 0x29ac593881119ca 0x13e457a87c10f8e 0x239235ec5f90a7e)))) (q (q (q (w 0x148a3cdc9d913a6 0x10ac2a385010202 0xbdc63e47a18d5a 0xcf4661860a91cb) (w 0x54c4f389c692cf 0x28fe0868bd6945f 0xde61bc837b0695 0x17e41bdc42b0c2d)) (q (w 0x296e08681548c2f 0x1fba544c9b51841 0x3e2556c129023e 0x16ca005c00b0006) (w 0x26fc3eec7670fba 0x10ac2914ab192f2 0x31141a74abf8d5a 0xd3a587c6b10f86))) (q (q (w 0x2692197c111065e 0x23122d3c5a70b46 0x169e2d388b90b42 0x2d1e090811b1029) (w 0x2d3641f81e71109 0x2d340e981dd1079 0x24009881883bb 0x17c25a6c85b001e)) (q (w 0x164c2f945298a52 0xf545e54baf89d2 0x2f6612d827e977b 0xd2240dc9cb1035) (w 0x10d25f1c3bf022e 0x16b452147a78f4e 0x55a60ec21b0b52 0x1cfa610c10703ae))))) (q (q (q (q (w 0x86c5ce473f8436 0x22610d8088973b 0x20823b4c21b0ed1 0x86c52348218436) (w 0x221e10d8886948f 0x2377c21b0ddd 0x86c37940018436 0x25ae10d896a8de7)) (q (w 0x1bda37fc21b0dfd 0x86c37d46f78436 0x29ce10d8a728df7 0x1c8a585c21b1615) (w 0x86c39247238436 0xa7610d829c8e4b 0x2f92479c21b11e5 0x86c5214be58436))) (q (q (w 0x30be10d8c2e9487 0x1dca183c21b060d 0x86c1e147738436 0x29c610d8a708787) (w 0x33b261bc21b18f1 0x86c40f4c3f8436 0x31a610d8cf2903f 0x1a3a10dc21b0e9d)) (q (w 0x156c43a474f899e 0x1d5c1284c73931a 0xdb409a4c798df6 0x323e37d8a7298fb) (w 0xa3a66cc22f1361 0x160c49b428f80f6 0x33ce634847a99db 0x1c3603186ef0e19)))) (q (q (q (w 0x33fe11b86fb0ea1 0x28ba652c5f91949 0x2052683c6b1021a 0x26b40098009001e) (w 0x348e37f847a9a2b 0x183a5d8cbc51761 0x2844307c33f0c02 0x144c3e587c10e12)) (q (w 0x183e350860e8a27 0xcf2692c12f0a69 0x204447a4d27845e 0x34a64b784110f8e) (w 0xae14b802b0521 0x34ae482854d1205 0x34b607580e3112d 0x34be10a85550bed))) (q (q (w 0x18b631682251609 0x271a582cb190c0d 0x8467f4b198a82 0x30267fc3390676) (w 0xc5e0388317011e 0x34c60eb8107145d 0x34ce2cf85991621 0x32ea16dc2db0cdd)) (q (w 0x1034691466f8722 0xd94086834c9a6b 0x148269bc3270d62 0x34e635485b1020e) (w 0xf3c1e689c11186 0x1e344e98d371286 0x34ee1d387cb0f82 0x144469ec4111369)))))) (q (q (q (w 0x262467b80eb1a76 0x121c241855d0ac2 0x34ee27c853b0912 0x34fe32d86b30b09) (w 0x26b42a98d3b1345 0x2f0c49589971a7e 0x34fe18f89109a77 0x35064a183cf1381)) (q (w 0xa126a1c03f0885 0x1243144d45845e 0x10d26a3c65b0c56 0x5aa6a4cb110f3e) (w 0xa0a068c16901a2 0xd8c1238abb16da 0xbdc025828d1222 0x2f5a5b6c6af0c62))) (w 0x25c4c481970afa 0x120c152831d0c9a 0x34ec4dd83f107e6 0x12f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,1053962173398220933),(5,10470203527),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(21,1044931881915957381),(22,8744801644813093511366),(26,108203214755541699262603271),(57,8560262140434175893637),(68,4683300787035300457974142303325778930267488273),(70,62871559003799854209179781),(74,4462669916623847844076646281920645),(75,21468403597842991600481439587534680859663512289300),(81,370272078236985594391291418254612587675654),(83,7674633752569565028492),(90,869294795519344656),(92,15099961385),(93,7121298984351749496969),(95,548888),(102,7261357684282907819923501408944169),(103,130869245464505973024653331),(104,972865490711109768),(105,529893651406141811864989008023),(110,19608019699752977633698428442313408531),(154,11274756136),(156,963870386419859607),(158,70730462351580472668340383),(159,102762421323925919114010644),(162,19608222523853548101918147478410174484),(190,67102393593621030745907350),(195,15637053512),(200,6383316631413488566420),(205,140202833731774),(212,255041945365640239256397144093),(224,57429843203460139597349006),(238,711654512695975969),(239,711652310518341665),(249,725165861937872926),(269,1900382778440186671201445867715959339278727740152667586564),(270,1040449724912705683),(271,1144045712428376238),(272,9372008966515296960686),(283,10773348923201055662084),(284,10773348927599370608644),(286,11544076420),(295,59488916131983744046680402108340305926),(296,10847144907794660253702),(297,10847144912193109417990),(303,70729281737445604739776657),(305,8560329690579020873862),(306,1035923583082487942),(307,1035927981531652230),(309,2150183033198643116711202311913476),(311,77077655117112677214994591),(312,77077655076553892289593503),(314,8486322015906839584791),(315,140202632290479),(316,255046176606008890459112636445),(317,102762421323924269040902169),(319,140200686051494),(327,6494015113553259995281),(334,1806001728584532012),(357,9408893426020367302818),(362,113260906135695),(364,39555880037955102833183513466938091224204889587716),(365,1648378493358686257),(368,487333532955966191557898434356806246760452),(369,126941269622481847775969294),(387,32038895664264827462058000),(392,17114194079),(395,38883833842328280688153713251624009861),(407,93696104843579114092019731),(408,16040517807),(411,69288118900981029514072215501398286389),(420,11437260579666835849238),(424,6715326459403781218327),(435,14020074990705310277692),(436,93696104744499372198453273),(442,15975623494759893843988),(444,93696104726487173115076646),(445,886400735498763035597200875593),(447,1270082716897075218),(448,124826092160020613624643610),(463,812120101089506725772176728081),(481,311992928795602618697247981598),(488,8633945526239057166495),(499,127008090169479),(510,80273342496835),(514,224307217989731),(515,887298196832829572),(516,896305396087570564),(525,11953868503918762827780),(526,247610980104290664207699984388),(528,13423386756),(529,13691822212),(538,12027736546106405347334),(540,963862685005815845),(543,1491011),(545,963883583378350214),(546,1035941177416278150),(547,1035945575865442438),(555,1148545462221480112),(561,140203706351847),(565,127005875314838),(568,84630747841657307924733972),(573,15053020595190753755202),(575,923326993851793540),(581,129202415255684),(586,2109598406346506581414622848909320),(587,107598235323386772811522116),(589,8560262142083645120710),(591,130857454641328),(603,13208332683068297371689),(604,886400735277397600364078424137),(612,123709487833241),(621,8302034751047723458720),(624,8302034751047723122833),(641,257522056942897136030431387656),(642,2941225),(646,1967626492090101650069814245589012),(649,166077403219106974307998601486817737195540),(655,12617996333166656798742),(658,29319661174406345270697992),(660,1013430876934627488),(684,127005338443912),(694,12544213862120780636180),(697,7084117225690567483415),(698,8486358058452787724441),(706,130857454854241),(711,7969898751339095335045),(717,119688342092277903713206338),(722,4828598637445691263816346489817705039756820489),(723,1144031963700273247),(737,8302007724501753921695),(740,986407080079646870),(745,140201625632927),(749,1044931881915940903),(765,29319587378422851043532808),(775,6247232251736958756606273399463956),(779,886400735498763035597402202185),(783,886400735498763035596462563366),(784,1076488417469587590),(785,77076990863171646383259801),(786,8597223188624259342486),(787,2924887),(790,589330189420618157237992784041),(818,15906472108),(823,93090424349583742737989661),(824,1765480330611507246),(830,1144045712428351662),(841,1711427238203383868),(850,15790962431127678763058),(861,732891939128536606404528775175),(862,2109625644956638050465994297081897),(864,1013431976445812881),(865,106114684551229),(882,113260906021007),(887,1751936540138848260),(888,93696436745360301518741529),(889,1769950938648330244),(890,1144014369366417449),(891,1787965337157812228),(892,124824616366432827151122451),(893,1823994134176776196),(894,103669226351078687398985736),(895,1842008532686258180),(896,8486475169636828758163),(897,1032474637598514425730978979908),(898,2793769),(899,106115489980583),(900,3547445),(901,124825944559043676800860182),(902,178283314408939000453610389508),(903,3252489),(907,100062269481001),(908,1144045712428294318),(909,3481873),(910,3514641),(911,3547409),(912,126033542186047456325828627),(913,1751958533056086060),(914,1769972931565568044),(919,3514649),(920,3547417),(923,3318043),(924,9408893424920318804130),(925,3514653),(926,3547421),(927,389300641935207681905832873525591345864708),(928,1053947328648847525),(929,106113610014781),(930,3514655),(931,3547423),(935,129757942775889),(938,3252519),(942,89765140462371964467937312),(943,11363577188362450542617),(945,3547433),(946,12433582936723997425730),(947,14499618272979467206722),(948,314470321470415540720478142508),(949,218259904036963),(950,9371635123209427206198),(951,130869466744369514490789896),(952,15385134061506068627506),(953,25390246441303524251942918),(956,2531609),(957,3449141),(960,109956867596293),(961,2924855),(963,1035941177416278153),(966,3547447),(967,69521536635570077278847113),(968,972878135094837383),(969,1044931881915711525),(971,11363568181163262910484),(972,3547457),(973,1022566885453503851782761398294),(975,3252551),(976,12618036865012607426579),(977,1603340298196131876),(978,756685010740740136),(979,15053002574194771812358),(982,7748766872050519959116362566647870),(983,126458199326803),(984,963859941059395735),(986,15938536383717355175986),(987,80273342496868),(988,12654862798066708676637),(989,12618144956902162473030),(990,900800198816596040),(991,108203214755541697383784486),(993,13208332683068834390054),(994,17114316911),(996,31133566489239492302766102),(998,103366958043230825345597513),(1000,15643221817860978671645),(1002,103366958043227526810714191),(1004,12281241623),(1005,15503990937),(1006,2555846082366163931527589801771038),(1007,80273342496852),(1012,3514721),(1013,864771401797632064),(1015,1143994578694602878),(1016,963850593599782998),(1018,118209782243481),(1019,3121509),(1020,17115859209289541455071325853751853129),(1023,17282053283483569983597810652654387208),(1025,3449191),(1026,3481959),(1030,819735405523927094),(1031,1035908187637710950),(1032,3481957),(1033,684627416702812184),(1034,1008886589873487968),(1035,80273342496820),(1036,657604719426961424),(1037,8458527408431780868292013197697044),(1038,1032473428561865710277509947433),(1039,419245489656327940694835022079388746301444),(1040,419245489656327940694835022079390155702278),(1041,972865490711134341),(1042,15385052987366524198957),(1043,93694961046367352297766943),(1044,841859680088985406196563836948),(1047,3383679),(1048,103669742742809814099181590),(1049,103367843513964111937658905),(1050,1071967223843987592),(1056,9408893420521534013590),(1061,69521425955105635424600198),(1062,123156577640488),(1073,106113609998385),(1079,99135754568056224505602065),(1080,8302007721203017785480),(1091,484579372508127609298420768501293839138852),(1096,7969961814377993674887),(1097,1035937871297044532),(1112,15503917257),(1113,711649014467035166),(1123,103366404595866019574505497),(1125,84628017489329076144701465),(1127,140203303641295),(1129,99135643833552435346219033),(1132,8560158541147924627616),(1134,1022571721747150195846537592854),(1136,255046175978743031858834210824),(1138,130849199235121),(1140,13208364209366676987945),(1142,15385052987366256058445),(1145,65969876167093161339265914265216925700),(1146,107598235332395619655786537),(1152,1013431976714764495),(1165,1148541614803321039),(1176,8560302678878136598664),(1177,26296534923593984560586772),(1188,105564391350312),(1199,824242854582845492),(1201,1148524019664150688),(1203,2109620692288900960889202582781972),(1205,262468981064678267941168398340),(1207,102762421346446116274118676),(1209,1866199586675050582155596822396948),(1211,1866199586675050582155596822380552),(1213,900803498021822473),(1249,70730462455180858096132256),(1250,314463369482712331315556114457),(1251,103367511432038939215175702),(1252,106115154436256),(1253,3416421),(1254,589330793883496443754443243664),(1255,8633945510295266107537),(1256,1148536666665377990),(1257,3383639),(1258,2810185),(1259,567647482688692371098211988829132670017573),(1260,3383607),(1261,2547993),(1262,19607897943394122334570776875350802452),(1263,2393542236369772647757286555721750),(1264,231981141728482844655400983932343267865469223761395716),(1265,36875964123400132629069844),(1266,69125028087449841710086479250392236105),(1267,2810137),(1268,84931392682915844300881942),(1269,1013432525395492894),(1270,12617996333166656643094),(1271,93694961032856553415680031),(1272,12544200349122673844244),(1273,1148536666664984729),(1274,689133764974657566),(1275,103366367693365725098336287),(1276,93089501971846011145134105),(1277,11363568183911840456729),(1278,8302007698110253547656),(1279,7969862721992052097160),(1280,108203214782563847118823494),(1281,119307279958088),(1282,119307280056392),(1283,119303454654488),(1284,2810197),(1285,2393557093766823631470802110021652),(1286,869283249036984350),(1287,12654862798066708676628),(1288,15237560108916392214578),(1289,8486475169635688054937),(1290,140202632290463),(1291,140202162528415),(1292,972865490711117959),(1293,2941271),(1294,2548021),(1295,1148518521434792086),(1296,14497161385),(1297,13134550210373355077668),(1298,140200014766230),(1299,3416405),(1300,1032468592268291441402105470996),(1301,1044962120432017577),(1302,15384836788193312669716),(1303,19608019702233996569353263451172159508),(1304,1013431976446206112),(1305,1013428677843869846),(1306,7121168378863580069916),(1307,1769673),(1308,8633945523490613698722),(1309,119307279859764),(1310,869299742986715220),(1311,255043456596755788029891911700),(1312,1013430876934578336),(1313,262470492037476332793191841836),(1314,1148524019664019609),(1315,2150190453584585897409895756611588),(1316,6752265023136403062824),(1317,3416373),(1318,10367340416192292995092),(1319,2793781),(1320,1785062519713513823478733091405844),(1321,119307279974472),(1322,2924885),(1323,2109620692289638961272484285153300),(1324,103366958029716727928627222),(1325,693273021577830176428195479560),(1326,3514709),(1327,725163659089150004),(1328,725163659089313856),(1329,7895931627206777421888),(1330,1044941227764777096),(1331,725165861937872960),(1332,110512261324936),(1333,3383655),(1334,2941285),(1335,107900983300638041969311782),(1336,14647012062339038109700),(1337,1819512527466643500),(1338,12544177830024219697172),(1339,17114316895),(1340,9408852906269245431961),(1341,67103463383179566070808718),(1342,129660541032845124865015816),(1343,1071984268623323333),(1344,17114710111),(1345,106115624149152),(1346,85837312131222542831747084),(1347,17113669727),(1348,119860593524836),(1349,106115154305174),(1350,905329639316308104),(1351,869299739899117598),(1352,3121461),(1353,1013428677844263110),(1354,117660629868630),(1355,130857723297873),(1356,109957673066548),(1357,900803494868099096),(1358,1013428677844263072),(1359,7969898756287098986646),(1360,1900633),(1361,1071985369745326252),(1362,2531625),(1363,7969754636151019479173),(1364,3449161),(1365,2892105),(1366,9371914347487110922366),(1367,693273021504043187489376247827),(1368,628911624662493794067850821662),(1369,11363464596172743024676),(1370,15287907014040200980392813865637978132),(1371,13490266265),(1372,2793801),(1373,93696104730989123407880230),(1374,93696104744503220824875046),(1375,103366958002694580072947734),(1376,3514711),(1377,2810167),(1378,732891939054749636707565772838),(1379,102762273731957281459183645),(1380,107598124629397786098835497),(1381,8633945521840339550365),(1382,139648178069528),(1383,12544177830024219697177),(1384,693273020434064477219409018897),(1385,103366625961301253502320695),(1386,900825484295184448),(1387,12544222867670700826644),(1388,103669742715787666243502102),(1389,109956867596340),(1390,104465886863513),(1391,11474298200596664598550),(1392,93694961032856003525468185),(1393,1071985369745588428),(1394,232759326963731764562383650841),(1395,3514697),(1396,8560329682331811217544),(1397,130869466852459754039705608),(1398,17046446164),(1399,900819986737045558),(1400,8633945517992048844957),(1401,17046446132),(1402,102762421323925919114084425),(1403,85767611424789),(1404,1535794550391144508),(1405,139650862661729),(1406,762647835638171515584808034324),(1407,1144024264971296837),(1408,124825944730198057176080406),(1409,125731532119097580047204360),(1410,2190757759251544668348219971371016),(1411,11363577185613537116185),(1412,6652887868124980829597840403800087),(1413,1783483730447679532),(1414,812120101089475198925517692953),(1415,2089338279360887753966861708214294),(1416,14610298737421724516418),(1417,122060287959063),(1418,84629862177247794328444948),(1419,93392766444406249623814152),(1420,103367511432038389324652566),(1421,7379400237759766667285),(1422,2924841),(1423,100059920670745),(1424,105565330546713),(1425,93090424309049696622772249),(1426,1148536666665377993),(1427,3481929),(1428,99437395542479395497361416),(1429,12138353964002841231380),(1430,756683907134595081),(1431,2810165),(1432,2793753),(1433,3481897),(1434,89765988985562362099712008),(1435,84931392655893696445202454),(1436,215427259092119380839597547540),(1437,1785067471473744751977227037753366),(1438,2576083923407838528698169916964895),(1439,140203706032311),(1440,130869356172006858332340249),(1441,1866199586675567090989660689842196),(1442,10367484548974702641172),(1443,8264857501485405077600),(1444,981897982156210240),(1445,17282053251296826546188019068156821526),(1446,981897982155816976),(1447,10367322400144314630164),(1448,93696104703966975753502742),(1449,103367511405016790554009622),(1450,732891031327367257607480066056),(1451,62870636653085369849487502),(1452,7379409246058533036055),(1453,7674624745369370738828),(1454,732891031327367257607480066073),(1455,2393557093766823631470801103085588),(1456,103367511432038389325045782),(1457,767558489734897463723628347399),(1458,864783493069479989),(1459,62870046267194771252543621),(1460,15570903193),(1461,8633945524590527922336),(1462,581902244923885733223156080693),(1463,15571017881),(1464,99136972084698533870510150),(1465,93696104744499372399837215),(1466,62871559003799854343397511),(1467,864776894657568821),(1468,93998336303003415255498774),(1469,15827720793143261036564),(1470,124523196739434889154707524),(1471,140200014766233),(1472,711616575517941783),(1473,139650862424128),(1474,17047224417),(1475,15571099801),(1476,1144041858969616480),(1477,1843401),(1478,117657945448500),(1479,11474145060614866092052),(1480,1008916274136948761),(1481,140203706294487),(1482,999917877820309556),(1483,77077654945957199006138513),(1484,1013431975908999261),(1485,12544182333624451047444),(1486,2150128559605231334346751075393563),(1487,693273021061321334668216442902),(1488,963857191877664901),(1489,846786653651258485350775316511),(1490,106115624181920),(1491,125732122559049518329397256),(1492,103064763441275221303656456),(1493,76774722469722402436710526),(1494,767558489734897463724165423142),(1495,1013431975707672733),(1496,70730462351580472802558109),(1497,302088805383626473667295518749),(1498,1013430327178879174),(1499,7221379649562506678158902086107156),(1500,127558852329543),(1501,292182262422707962826025254932),(1502,140202833617055),(1503,47152460819958130486222870),(1504,13356163207),(1505,1892568),(1506,8633945525139679756445),(1507,2190757759251544668354817846444052),(1508,17114652862),(1509,140202833592479),(1510,15503990999),(1511,7969745628951496278151),(1512,15571099863),(1513,972895730301067417),(1514,99437727755042497686536224),(1515,31133234447846165530722324),(1516,1148544911525994665),(1517,1062963874222170272),(1518,127005875159175),(1519,70729281714923758312226973),(1520,1013431976714576025),(1521,93696436884972440863948831),(1522,56494340006368608151984496294695583748),(1523,15772491848),(1524,8302007725051778171037),(1525,841825826218405936610255470601),(1526,12581165904211053658180),(1527,9408695262137661276294),(1528,8633945524589118619807),(1529,314465183129844807774209490964),(1530,1013431976446255264),(1531,8302007728900270194847),(1532,1013428677172789405),(1533,8302021240249377882269),(1534,108203214782563847118823462),(1535,2109588501919387212659114977165320),(1536,93698798207825464135139366),(1537,107899876279781799720288264),(1538,1148545463832150192),(1539,711638566488956980),(1540,12544182333624451244061),(1541,12685009052),(1542,846786653983331405525146026057),(1543,13134568226422474448964),(1544,7707583075871918369900481097465876),(1545,250090487439994165207266304029),(1546,1148524020469522608),(1547,8228216230858358964254),(1548,8560194582591139094664),(1549,812120101089506725772310945817),(1550,2576128491667288936085707345477676),(1551,732891937394475107831146151941),(1552,693273021577870709375000322056),(1553,129660541032845124865015828),(1554,17281748935912820717339926705188536328),(1555,968378385771577503),(1556,1144020420103487504),(1557,1603340298196131908),(1558,579421832775745762476176982148),(1559,14905446628855839596585),(1560,886400735277397600362400391175),(1561,12544200351321898524740),(1562,141572087769837562967040294505719246561288),(1563,28317776302989068642133190450579977017154502541316),(1564,9408893441963420123298),(1565,255046176052530008154142220296),(1566,9408911462958999412898),(1567,2576128490155799620174094440783916),(1568,732891939128536614101445804040),(1569,17114652894),(1570,2941239),(1571,140202632143007),(1572,1785005566613209172068741805162504),(1573,1004420922860011550),(1574,126458199466084),(1575,93996048654502607250948104),(1576,140202162446495),(1577,17281748935912820717348933904443293704),(1578,1053948428160475298),(1579,869298093987963025),(1580,122060219670551),(1581,15385071003414905503812),(1582,106115489857681),(1583,15906472101),(1584,108202698242201285109932073),(1585,108207678930658481849278502),(1586,2941209),(1587,631421359755932186604150710417),(1588,15089819494550180372486),(1589,53198639737299335484866695),(1590,7895918079571503816727),(1591,12544182333624451047449),(1592,13134550210374361784393),(1593,119302783664152),(1594,13171389648178554486852),(1595,767558491468895913001336619015),(1596,252559716987521837668862312452),(1597,108203214755541699263078479),(1598,92363339276341),(1599,125731532119097580047220756),(1600,1148538315999994054),(1601,1076486768202145926),(1602,140203236270263),(1603,557139212270719285252192338054),(1604,1035950524204638342),(1605,8302034753247350333593),(1606,1035923583082487959),(1607,262463237744553761983627837444),(1608,8597155634077945364633),(1609,1148544361770180776),(1610,1148537216421077175),(1611,9408893446911222489250),(1612,77077655076564336978944157),(1613,756660267634958376),(1614,1044958273215201432),(1615,19608344260406572436277187413438677014),(1616,70729281737447254007193745),(1617,103669742931986839857840166),(1618,2109625644956490467504556098224148),(1619,255046176716743414041964478484),(1620,85839452097665674579779604),(1621,1148546012983910534),(1622,1062977070509400240),(1623,1049451976231035014),(1624,693273020434118520415205924886),(1625,1032478869355378394698168442901),(1626,12580949705037439189012),(1627,1013431976714756297),(1628,1013431976714305681),(1629,93090424327065744601137181),(1630,7969862721992052097172),(1631,119860593524820),(1632,707149264137011284),(1633,2924853),(1634,103668635911130597608833044),(1635,118761685901462),(1636,1013416029299327124),(1637,19607898005298982870083118720111263764),(1638,2474746155116483258299711521964052),(1639,123709487833238),(1640,767558489956258394258014412822),(1641,93696437024583479422345241),(1642,140202632405191),(1643,7563957791726800871560),(1644,1035883992945336357),(1645,128452205653178585480462344),(1646,126035018231857714196570165),(1647,591805464962424588981524570308),(1648,9408852906269245431953),(1649,122060287959175),(1650,487338849888236706186831970438570788069413),(1651,11363577191111229612057),(1652,1040449724912943272),(1653,972895730300936327),(1654,100062068449334),(1655,2089191),(1656,84629862177234599719125012),(1657,2150158272886700134584118252052486),(1658,693273021061321329719944331281),(1659,981897982155882520),(1660,11363487116369903132692),(1661,1022566885453503855081363529753),(1662,9408852908468806017232),(1663,419244492735331102007930362238493387800582),(1664,1785062519713513841494781069770772),(1665,693273020434118519865450110998),(1666,767561212105432901075004178454),(1667,1906764406487444022121956890583060),(1668,1906761930002459846718472539512863),(1669,1769641),(1670,255046176938117856474140295190),(1671,1761481),(1672,127006345191593),(1673,107598235323386772274618404),(1674,1008926177124515936),(1675,693273020434064477219409002513),(1676,869299194304913561),(1677,693273020434010430175254290440),(1678,1148524020133863584),(1679,70126220897290830721892486),(1680,140200686051478),(1681,262470492037476332790507159556),(1682,999917878961954963),(1683,93091014604860055328464916),(1684,17282053283486290251159384304252166164),(1685,900812290423848985),(1686,85765463941141),(1687,8302025743298779947161),(1688,19608019702233996569393809042360705044),(1689,119687567288493311217205314),(1690,17614096571487847391846150224063021060),(1691,11437373172956055117849),(1692,103367843446410118131081241),(1693,129208119992511),(1694,129198321115205),(1695,129205569724456),(1696,1058452028122972214),(1697,963883583378350217),(1698,732891939054749636707565772808),(1699,129208187412615),(1700,2150187984958800258232302042628102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569932,get4 s2569932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8bc1a68a1d0679 0x2a2404b891106c6 0x6044d1899701f2 0x35c24581210252) (w 0x5a40b580d101f6 0xabc19386af16da 0xe9c24484870906 0x24ac69d89bb07e6)) (q (w 0x49c24540978d6a 0xa341324197823a 0x65c0b4835d007a 0xaac35a80971286) (w 0x2f9a04bcd3b07e6 0x265c544822f0f92 0x3ec24484870906 0x26220cbc6b51046))) (q (q (w 0x73c4cb8a210352 0xc745538b4d1146 0x230c4d181971222 0x121c24183cd0256) (w 0x24ac69d89bb0912 0x65e1f980971046 0x18c413e822f1369 0x1e24599824705ee)) (q (w 0x1abc1938363069a 0x244435a882301f6 0x25c0cb8943063e 0x34ec4dd83f3074e) (w 0x91c55d40979256 0x196c19189cc832f 0x158432c84870906 0x140a146c0970ac6)))) (q (q (q (w 0x17c544858309ae 0x2f9c4cb8d151346 0x2d3448885610ab6 0x121c2418323063e) (w 0xa3431880970912 0x91c0828348812f 0x1abc3538d40851b 0xd04366860887e3)) (q (w 0xa143ad8a4b1396 0x265c1b8822f01d6 0x2d34488805b1256 0x33dc17b8323063e) (w 0x120c2438489012e 0x25e69d89bb0bf2 0x26ec04b86351a7d 0x55a04bc9b51a76))) (q (q (w 0x3ac0aa43f383aa 0x122e513850a8913 0x1b3604b865b0dbd 0xce41dc82bf0199) (w 0x292c3538327032e 0x18243ac8a6b13b2 0x17e4117875b1396 0x32341ad42bf8c6a)) (q (w 0x25c15588a386b2 0xafc13e40978c22 0x250c1238363139b 0xbdc495822f012e) (w 0x270448889b50c6a 0x26ea04bc31f0d9a 0x17da366c0971162 0x18ec4dd4b4d842e))))) (q (q (q (q (w 0xdc44954b6d812e 0x34ee5e889ac991b 0x18a46a385850886 0x26ec243865b16da) (w 0x15743664b6d812e 0x2db43208585135a 0x25e04b89bb0cb6 0x1e9a366c10d0f35)) (q (w 0x2e409a479b8dfe 0x2db60228bce8f4f 0x16144d684f50d0d 0xa9419286590cb6) (w 0x2f3e31d82ab012e 0x196c23186e91381 0x154c2ae844288c7 0x256432184629a7f))) (q (q (w 0x2e4a231cbcf012e 0x1bb44ac4bcf8cb6 0x3ac6984d41812e 0x230c35a85611102) (w 0x24ac2cb85c51346 0x26b436e8bcf132e 0x25c4ac865b1a82 0x352e37689ac9a8f)) (q (w 0x22026a3caa11a8d 0x34ea6a6c35d0256 0x351c35689a31a82 0x220269dc4631376) (w 0x1ad42b0892b06de 0x256469d8d4b12b2 0x28a44004d3b812e 0x25c37489589a8f)))) (q (q (q (w 0x273269dcd3b1382 0x273631a8247045e 0xcac5234d4f9256 0x1bdc2cd4d518652) (w 0x354e20888f48b37 0x265a6aacd411359 0xf845e54d578a92 0x29ac3df834a9ab3)) (q (w 0x189c6a9434b8f1a 0x14fc27c892b0a3a 0x268c21586ad132e 0x24445f389b50f7f) (w 0x2f3c36e85970c92 0x26ec32d8d41135a 0x2f3e69d863108c6 0x10441008b990d79))) (q (q (w 0x165c2d889971186 0x270431885170f7e 0x1a141928911179e 0x25c1528be7136a) (w 0x118c4dd8d3b0556 0x1efe63e892a8d0b 0x265a342c6851aa9 0xa143ad89cb1aa6)) (q (w 0x3ac4bb48c3845e 0x10440f680611256 0x160c6a68b99936a 0x2f9c4888d57132e) (w 0x256434289a31a76 0x353c4a14d41812e 0x118c4dd82f71a82 0x2f3c4e089b51222)))))) (q (q (q (q (q (w 0x250c09583569a83 0x24ac2df89cd07ca 0x26ec17b82af0d82 0x24445e789c108c6) (w 0x26b42a989b5064a 0xaac15287bf1a82 0x1a144d1809712b2 0x26ec17b88c2855f)) (q (w 0x1efc4da863108c6 0xabc440806112b2 0x34ec04b8be71222 0xabe69d86491256) (w 0x2702342c04919d5 0x274c3dd87cd1502 0x10ac69e850b0f82 0x268c4c4858309f2))) (q (q (w 0x156c2b189ad132e 0x196c35a853b0ac2 0xabc14484631376 0x34f46a387c28d83) (w 0xabc11f84631376 0x25641c989b506de 0x24ac4cb80eb012e 0x352a360c6c11102)) (q (w 0x256436089890aba 0xa2435a853b012e 0x154c6aa46c1855e 0xa2435a86c11346) (w 0x2c745624289855e 0x18c45f389b51aa6 0x8fc23189bb05ee 0xa2463e8911055e)))) (q (q (q (w 0x1af2157c09712b2 0xabc49544638c6e 0x13d46a542af932e 0xa2419282af0d0e) (w 0x196c152809712b2 0x2ff204bc6590556 0x1a22144cac50a0a 0xa9604b86590cb6)) (q (w 0x93c155c6fb0ead 0x1b0631d82a4855f 0x244447a8783032d 0x18c45f386490822) (w 0x250c1d383f1054a 0x196c4e08b3f0dbe 0x24ac4cb86c11376 0xb64509894287e3))) (q (q (w 0x3ac0788a6b1102 0x34a43fe87f31346 0x244447a822f0d7a 0x193c5f386490822) (w 0x17e4152863112ea 0x1b9c1f842d99376 0x22045e989a287e3 0x234c212842b1286)) (q (w 0x17c573845911c2 0x23d4117885b0ff6 0x104448884cf09ea 0x196c5f386490d16) (w 0xa9431880970cb2 0x24ac36089bb08b3 0xfc44d689970d66 0x24aa1f8c9b5054a))))) (q (q (q (q (w 0x193e1e7894306c6 0x244235ecc8d1101 0x13dc10883f90c9e 0x121c32c865b0d16) (w 0x120c1f886490f4e 0x120e04b82a50c8e 0x26b424186e71381 0xfc415286490f4e)) (q (w 0xa9432489110d7a 0x10440a243f187e2 0xdbc0758a288907 0x192415244878a9a) (w 0x354c495464f9222 0x14fc22a87ab1396 0x268c21589970822 0x26ec5f3864f0c62))) (q (q (w 0x133c15289b50c76 0x25c32c865b0d16 0x156c16c892a812f 0x355c2c18b991102) (w 0x9a43df863b17ce 0x265c1f889590c9e 0xb6615289b5012e 0x26b42a984591255)) (q (w 0x25c3df899705b2 0x193c13483f112b2 0xa944da863b1376 0xa961178338812f) (w 0x2c2a021c0430889 0x3fc0a942d994e2 0x182c025879287e3 0x364691445988be)))) (q (q (q (w 0x196619483388c9f 0x196e07584111451 0x1af6208857f1865 0xa12360ca470c39) (w 0x1362115c22b05fa 0x106430542fd8eca 0x91437b44d98462 0x42c37f47579616)) (q (w 0x1c943a947658202 0xf341fc472584a2 0x1eee27a868a8f07 0xa023dfc1190ded) (w 0x169611785f90b4a 0x1bda42dc4111445 0x42c0aa488181e2 0x10cc29148c3809a))) (q (q (w 0x9923b2c7650dfe 0xf840e4804105da 0x142a020c1f9143e 0x102176c417092e) (w 0x171465c40418b8a 0xa1416b8252892f 0x164c5a442538502 0x8fc31748d38b22)) (q (w 0x7dc10788ba9223 0x74227826a9257 0x15b42918155096a 0x143c28884931632) (w 0x2894496426b89f2 0xe441a0444f9156 0x109c6914943845e 0x89415849598826))))))) (q (q (q (q (q (q (w 0xd6c1ae83c50796 0x6c60f4975812e 0x195c32a8a109313 0x94e3a98252932f) (w 0xd0217dc2fb1615 0x27824d1c229071e 0x26b611783270452 0x26d62c5857f1621)) (q (w 0x196217dc2ff05f5 0xecc58542ff871a 0x124c20e43ab8756 0x2b2a32cc50f0a22) (w 0x23dc4528945040e 0x25624ddc0971106 0x31a24acc40d085a 0x256423d8523022a))) (q (q (w 0x270607084f9081a 0x18624f0c1fd1109 0x287e1958329148e 0xa0a511c22506b1) (w 0xe641a04a818096 0xf3c37043998452 0x10b4028845a9733 0xb2e04b82ca979f)) (q (w 0x270a158c0970561 0x25c1e849c3812e 0x2bc604b8af087a3 0x2f12551c0971545) (w 0x25c5714bc5812e 0x2f7e04b8bde95c7 0x9ba5f3c09717e1 0x25c3a0426f812e)))) (q (q (q (w 0x1ce604b87388e83 0x4f25b5c09716d5 0x25c138413d812e 0x210604b884084e3) (w 0x97a004c0970011 0x25c5cb425f812e 0x3e04b800e972f 0x30f2009c0970025)) (q (w 0x25c61c4bf1812e 0x30ce04b8c54983f 0x325a61cc09718cd 0x25c5654c3d812e) (w 0x30b604b8c2c9597 0x32624e7c097139d 0x25c6504c55812e 0x28e604b8a3898cf))) (q (q (w 0x18b25d8c0971761 0x25c18b462d812e 0x21e41018860812f 0x85444d4317941a) (w 0x2440b4c8d840e 0xeb61d68a72992f 0x1f7264cc27f1019 0x30fe61f8a43076e)) (q (w 0x203260ec3bd1839 0x203a650c0090026 0x32e60048013001e 0x2afa675c31f0f05) (w 0x80c4424d299412 0x325a69dc92b1136 0x34f60098c97801e 0xfdc1fd83130595))))) (q (q (q (q (w 0x297c0778c8c9a83 0x352e03582669a8f 0x1c00682251931 0x12e43ee4c998022) (w 0x16ca2b7c6990ade 0x1e9223bc47708f2 0xfe223cc0090026 0x28d22d9c2cb1472)) (q (w 0xf1451c469983f6 0x9c251ac3fb07ee 0x17e430443118622 0xf8e1f182b09473) (w 0x353648a80eb10d5 0xe1c1ac81b501a5 0x22aa069c8410562 0x93a0dac86101d6))) (q (q (w 0xe3c539424f806a 0xe5c444438b8716 0x21e40758922872f 0x355621685229a9f) (w 0x2dc26abc5f90c15 0x3bc4344b71899e 0x21ea6adcaf710be 0x4646aa4d5d81d6)) (q (w 0x7cc4f0889a9abf 0x2234463885e83e7 0x8943d8835c93c3 0xe841d185b28f63) (w 0x289c4f245b39a82 0x106401880629ac3 0x148c0aa81d50822 0x1c3c083815304d6)))) (q (q (q (w 0x160c2b489b50fba 0x18e27c85110b16 0x15a607a80f71029 0x1c3e0fc820f115d) (w 0x223a6b1c2031159 0x35526b2c2150412 0xf5c1584d55822a 0xc4c06943d787ba)) (q (w 0x34e1e783f50612 0xf7622384c319a9 0x223a6b3c0930845 0x133c22f4d698b1a) (w 0x13bc325868c9ad7 0x196601286588c97 0xe3e1c782330671 0x3ec2b98a8f06b5))) (q (q (w 0xc543444d6d820e 0x11e231fc63f0ce6 0x3c6504479801e 0x35be1e282b09943) (w 0x24ea6b8c2dd04a1 0xc4c1e84d639ac6 0x35d668c83fb1ae7 0x2c126b7c3cb1add)) (q (w 0x104c69a4d778cba 0x36c07486fe9a6b 0x1444208826a9af3 0x289c2fc82ec9af7) (w 0x7cc0b142ed9396 0x2bc26bec0d701de 0x1bdc4da4d7f863e 0x144428580e101e2)))))) (q (q (q (q (q (w 0x3840788c8e9b03 0x10ac37e851c991f 0xac11e82909b07 0x1d563aa8b109b0b) (w 0x8da6c3c4dd0cf9 0xc245e242378576 0x81c15dca3517be 0x16341ce8af8946b)) (q (w 0x15840b24af99812 0x48c0fe81649b13 0x2afc50d87c29b17 0x347e68f862e9b1b) (w 0x1eac22d4d8f8c86 0x363c5e0862e9b23 0x36562ae8a209b27 0x2bd26c4c2091b11))) (q (q (w 0x33bc4934d619ac2 0x366610782ba9b2f 0x248c2888d9515b5 0x2eec3e78583144e) (w 0x366e27c86ad14b2 0x2a7a6cecac114b1 0x3ec6cd4a9f8ac6 0x2f641ad8597124e)) (q (w 0x18aa6cfc3cf0dc2 0x168c4e34da18cee 0x328c4634da3822e 0x369e27a85f69b4b) (w 0x34a627c8d2915e9 0x289c3978ac104d5 0x20326d4c7850f16 0x1ac6c7411b8236)))) (q (q (q (w 0x31d663a860a9b57 0x2a5a6d6c23f0529 0x10ac30b84550cce 0x36be6bc847a952f) (w 0x2d2a6d8c2270bb5 0x2d0a5a5c433049a 0xb241fd4db38b06 0x8f26dac203027a)) (q (w 0x36de1618d8f0006 0x249c44986fd157d 0x89c6d64db9923a 0x363627c87c91b1a) (w 0x36b614a8db7052d 0x36de2c885930025 0x22aa5f6cbed0a15 0x28246af4dbb942a))) (q (q (w 0x231a504c4f915ea 0x2f2c45546fd8dfa 0x36fe593845c9b7b 0x2b0440288370f59) (w 0x16b4334851d0fa6 0x13e46b04dc18862 0x15846854d618bf2 0x37165358a009b87)) (q (w 0x35844f286cb18b5 0x316e20884f90bf2 0x17e454b865d17d9 0x2c9c3e08a6b0822) (w 0x2fb627c8af50f8e 0x30626e3c6cb0c0d 0x96c6c94c1980fa 0x16345f689271b27))))) (q (q (q (q (w 0x145c6cc888b124a 0x365448e8649119a 0x36826e4cd0b0a76 0x83c5e283f905d6) (w 0x12c26785029b43 0x36d416882990d1e 0x16342d888ab027a 0x23346d0888b177e)) (q (w 0x4346ca891d063e 0x21a43548dc9122a 0x2efa6e5c649170e 0x1aa41078203180e) (w 0x36e40258d8c980f 0x249448e84f9124e 0x301c1fd4d8d95b6 0xc7c4928d8d1b96))) (q (q (w 0x434685853b1b2a 0x21a43548dc9122a 0x248c48b8649170e 0x316a603c6e70dd2) (w 0x249467789270d5a 0x24b46ca891d0a7e 0xcc45e24c5b980e 0x367c59f80d31ab6)) (q (w 0x363646685171a3a 0x2f141d1867b1545 0x165c2d18dba9b3f 0x29cc0ba847a9b73) (w 0x31ec6bc86fb013a 0x2d2c0d881b30566 0xe9c16585e1108a 0x20143f181d90416)))) (q (q (q (w 0x35041fa874705da 0x1f3c3e989d31156 0x3a45788d9f0fae 0x366c5df8b1901b6) (w 0x363448a810d1b72 0x17e46b08a3b10d2 0x1ad449389250d5a 0x245c18f864919de)) (q (w 0x248c29e86ed0b06 0x233448c84f918b6 0x325a04ecc07125a 0x275a0bac5911b6e) (w 0x2afc3e487cf144e 0x17e4208853f09f2 0x1444199860a85db 0x275e51389cb0ee2))) (q (q (w 0x11ec1138c691949 0x12c63d823f052a 0x116c22a87c3006a 0x10ac4eb87ab1002) (w 0x27427c85f905da 0x34da51dc4110a7e 0x36b2603c75f143a 0x10c464f4c5b9b56)) (q (w 0x6a264bc6a90b5a 0x297413541a983a2 0x1ddc3bf89d30e5e 0x329612d8d8e84d7) (w 0x26ba08dc1210235 0x19344c24d618dd2 0x1de40a94d8d8c86 0x18a6d5c3411b37)))))))) (q (q (q (q (q (q (q (w 0x13e43fc4063896a 0x19be527866e8ff3 0x99a6d6c73906b1 0x15fc5214db785ca) (w 0xb741e14a438b16 0x181e36286069b77 0x17e420882ed1a52 0x13e455f87cf1396)) (q (w 0x27046aa8d8085db 0x16bc2d58a271582 0x27bc68487850f16 0xe4c27c8933075e) (w 0x19bc60449c186c2 0x5f2337c32706c2 0x1974656417d87b6 0x36060fd87829a13))) (q (q (w 0x37263bf8a5d1811 0x2b826e5c4e50d1d 0x2d0c3e581a30f1a 0x3ac27c850f1776) (w 0x4c46c74ae1820e 0x220a6c7c46b04b6 0x25526e6c86d0dd2 0x363c4a389531476)) (q (w 0x145c2c5857f0dd2 0x1adc3548d950c92 0x2fb46c789549b9f 0x3746324851712a6) (w 0x1aa46ca8dcf0dd2 0x374e374894a9b9f 0x26f26e7cd951b9e 0x2f1c32e8a971b1e)))) (q (q (q (w 0x1eac40086970d42 0xe4c1b784871a02 0x256c4db8aff1316 0x3ac32484f90a2e) (w 0x1ba46b48dd09b1f 0x35a604e8d8f0d52 0x15846e68dcf1b1d 0x373e04e8d951a16)) (q (w 0x2c626e8c6e910d9 0xe341cd8d37183a 0x1f04680878d13a6 0x13e44148ad50f96) (w 0x43419380eb0d52 0x34da60ec09d0892 0x1f2c5dd878d0db2 0x43460e858b0a1e))) (q (q (w 0x10fc27c86e9125e 0x27459080eb0d52 0x1b666e78dc31ba2 0x2fca520c55d1481) (w 0x17d42fb85970afa 0x24bc2ae84ef021a 0x3ac36c86e91296 0x373c6e1809d1ba2)) (q (w 0x12d42b68ab08db3 0x274c52e88c71632 0x1ddc3bf826b082e 0xc9c086875f1a02) (w 0x3ac59083930d62 0x1b64441895b128a 0x13e40ce8dcf087e 0x1b666e185d9013a))))) (q (q (q (q (w 0x41c2d88b010f81 0x13e437488af1052 0x37446e980eb0d52 0x121c63f4ab1813a) (w 0xe4c1b7810703ae 0x23144c58aff01d6 0x3654558888312b6 0x1b64558cdc3013a)) (q (w 0x65416781928db3 0x5fc680831101ae 0x21ec67b84110b22 0x17145d78865119e) (w 0xe4c19383610c92 0x3564435866f10be 0x64e6e184f9013a 0x64c4398a071461))) (q (q (w 0x17146e185d910da 0x18fc13741938db2 0x2f1c32e8a97127e 0x1eac40086970d42) (w 0x24f4577865b1a02 0x234422480eb09f2 0x6566ac85c50c92 0x1d7c680841104d5)) (q (w 0x1ac4193810d04d7 0x356421f84f9032a 0x28c20cac09d01d6 0x18c287426f8aba) (w 0x1cbc52e88c71632 0x18e3bb877f13a6 0x24d4358810d0ebe 0x9a427c8393032a)))) (q (q (q (w 0x3ac6ac843f0daa 0x6562e2826f013a 0x1ac407584f904d5 0x2552135c10d064e) (w 0x4344a982ed1886 0x6544a5892f0d62 0x35640c98b2104de 0x64e36c809d0b8a)) (q (w 0x279451d89cb0c0d 0x2fb42fc858b0afe 0x21cc43e84110d5a 0x13e46ca8cef10f6) (w 0x65605f8dc30c92 0x75c0a9463f8db2 0xbb439588bf1463 0xdbc1c980eb0cb6))) (q (q (w 0x75c6628abe9477 0x13e451d88bd1362 0x1f0a51dc36f01d6 0x8fc32d8b019002) (w 0x41c1ae88bd117e 0x10446804c1d81f6 0x307451d8697189a 0xe4c07584f90a2e)) (q (w 0xcac3b24a3b86de 0x274c23d833b0832 0x15fc2d78a4b1452 0x1d9639587290b16) (w 0x1ab40a98b43145e 0x260c4c2810703ae 0xdbc51d895d116a 0x27407584f90726)))))) (q (q (q (q (q (w 0x255435682ec9477 0x15cc60ec9531296 0x2746ca8cef1476 0x18fc0c986d90daa) (w 0x1cac577848698ff 0x22b408381d702a6 0x10fc075844904d6 0x34c42cb826e998b)) (q (w 0x2c6267bc8ad126a 0x9bc4e98597021a 0x24cc3af88b50eee 0x308a67bc0eb19ee) (w 0x22b43bf810703ae 0x33dc34b86b10676 0x308e0758393198a 0x254c1768cef12a9))) (q (q (w 0x33de04e86b1021a 0x15f467b8a411295 0x24bc45786b115c2 0x18fc63f8b211846) (w 0x64e04e86d90326 0x363a31fcdc31b99 0x27431f8d950dd2 0x290637489448db3)) (q (w 0x19bc570c6e91149 0x27427c86d91482 0x252a36cc19303f2 0x232c4978d951ad2) (w 0x223c60487cb0e62 0x27427c81f90db2 0x2ac431f81930396 0x1f2a0cac1950c7f)))) (q (q (q (w 0xe9c1f746d995d6 0x5640c68bcb0162 0x1f2c3cc87310e7a 0x22344238c090b1a) (w 0x1d7a058c39301d6 0x2c4558c8cb0ef2 0x2d0a058c4f90726 0x223c497858d021a)) (q (w 0x7e41008b210162 0x3ac0e584f91ab2 0x36546778a3a8163 0xcec2cb89ec9477) (w 0x15f452589d30bde 0x54c5a1872b0e52 0x41c2ae84ef15d7 0x3ac27c88ad126a))) (q (q (w 0xdbc51d8cc51562 0x307251dc09d0726 0x22bc0838d9519de 0x18fc0ca80b11476) (w 0x2c604e81930396 0x17e454b865d178d 0x65632186b48327 0xa2e0b4828b06b9)) (q (w 0x18fe35686b1127d 0x2f1c582804b1af9 0x27dc56188269477 0x27de3218d92904f) (w 0x43435884f900c5 0x75c1d789de80c7 0x26f42c18bec952f 0x26f2558c6e9135e))))) (q (q (q (q (w 0x2ac655886a90d5a 0x275a561c6ed1351 0x17e44f289cb0c0e 0x2ac456186ad17da) (w 0x145c224841113ee 0x181e324809d09f2 0x8fc52c8a1b17f9 0xd6407d85970cce)) (q (w 0xf8451286e10dbe 0x1bb450349e58d5a 0x181e32486b50c0e 0x181c50dc6ed134d) (w 0x93c63887548c0f 0x20443aac59f0b32 0x17e421587f914d6 0x1f043e386ad05da))) (q (q (w 0x252c4fb8af512aa 0x25444a98ab70b06 0x145c05f860710da 0x2c404e826909f2) (w 0x192464e46078686 0x2ac60a085170892 0x54a5e3c6ed1ac1 0x75c6988b430eca)) (q (w 0x2f1c4f288bb020e 0xe4c07584f90d5a 0x274376896906de 0xf661ec87408ecb) (w 0x119457482971ac2 0x26a412d8a2b06b2 0x26043268a210eca 0x1bb44d386ed1562)))) (q (q (q (w 0x2eec2d188ae8ecb 0xd0c4ad8d6d13ca 0x160c4a986e70d5a 0xf644ad49e592a2) (w 0x11943738ae9052e 0x27dc35a8a2b06b2 0x27944aa864304b6 0x181c075876512a2)) (q (w 0xf66058809d0a2e 0x11dc4eb8a6b0add 0x116c6c187ab0f52 0x31a46be87e10096) (w 0x3ec37481191a02 0xd8419389c10bf2 0x26a420882ed0856 0x13e443c89811276))) (q (q (w 0x18fc04e8393087e 0x1bb443c44778dda 0x358223bc477156e 0x11dc376856f99de) (w 0x2adc4c144779436 0x18c3af460790f6 0x2c84376893b0dd2 0x9a41c9847701d6)) (q (w 0xf6421f80b1013a 0x34cc11a86f688ef 0x1fe46388c750222 0x282420885f905da) (w 0x2bd43e388110d62 0x256a3b2c4f90b06 0x1d944aa86e719de 0xf64497843f013a))))))) (q (q (q (q (q (q (w 0x2adc4a580b112a2 0x11dc4a9847710da 0x36cc2ef8bba8f53 0x1ea40758b21021a) (w 0x24bc4a886b10b06 0x27427c83d908ee 0x370c43e40b18162 0x85414543d99352)) (q (w 0x2fb2145cb870ac2 0x217c23bc58d0c92 0x3ec14588651b32 0xaec44d428b85da) (w 0x21e423b88e7191a 0x281c685428b8516 0xa2c4fb83d88577 0xa2e28b82bb0892))) (q (q (w 0x27dc35a8449140d 0xa2c35683d90c86 0x36841fd428b8a2e 0xe742894477841e) (w 0x356c42f85138b1a 0x1ea618f84768bbf 0x104427c86b70bbe 0x16ca2efc32710ca)) (q (w 0x33bc44145b3841e 0x2e1c43585df0fc3 0xbcc55145df8c86 0xfec1d18bc51383) (w 0x351c44d89d787f2 0x279647383e901de 0x275e1f48a6713ad 0x27944eb85131135)))) (q (q (q (w 0x1adc289c8e7063e 0x275e193841109f2 0x26ba4f2cbc51a81 0x21e449d89d719de) (w 0x177e321828b0bbe 0x24ec4ebcb8710d5 0xf6432185df0d62 0x363435a43d98516)) (q (w 0x2ffa1ecc3d9140e 0x33240b480d70096 0x217a2efc561042a 0x2fb46bf8a098b1a) (w 0x21ac08b88610c92 0xa2c27c85df10ca 0xbb407d842b0822 0x28ea2efc3d90d5a))) (q (q (w 0x1b142894a1b8822 0x45c50d864917da 0x177c43c893b064e 0x104421582ed01f6) (w 0x17e4356828b09f2 0x2c404e82bb07b2 0x34840ad8d1c8517 0x1b9c35a89bd02b7)) (q (w 0xaee28b89f70c92 0x24fc1ecccef1289 0x9d42d18b608a27 0x9d64de8a45117e) (w 0x177e1038bc507f5 0x11643a7c65d0e9d 0xe743078c1108b3 0x23dc2ef88a501de))))) (q (q (q (q (w 0x9d42c28cef0cee 0xc7c37385130d62 0x274c3e587090822 0xaec3e38811164e) (w 0x2bd43e08a5d1056 0x13e432485830892 0xaee10389e484eb 0xa2c05882750139)) (q (w 0xbb43aa87f884eb 0x1ab42fc87650856 0x1f04535809d04d2 0x13e457a87c71022) (w 0x9d464e42ed8b06 0x145c22482ed0c92 0x9d614585d9017e 0x1b9c176ccef1315))) (q (q (w 0x1d9655b8755930a 0x1d9443e86e70fc1 0x1b9c0ad898a8ecb 0x56e32486b5156e) (w 0x22541038d9f07f5 0x168c08b8bbb01de 0x1b9c4c58a45116a 0x192418f815b126a)) (q (w 0x236c3b286ad0b06 0xc241fc415b956e 0x20d215dc2bb07a6 0x1f863468aa308d2) (w 0x2f1407d8d5b1775 0x2e64069835b0b2e 0x279628b8d1d079e 0x23b43b886b908f5)))) (q (q (q (w 0x2d2c21887cf18d2 0xe9c64f8a591776 0x21841fa85a3022e 0x2fc27c8af11b3e) (w 0x21942fc86ad0b06 0x23b619386e71106 0x29ac19f8db117f9 0xe743e587c10e12)) (q (w 0x23b46ad885f0a1e 0x19ec4f2886b064e 0x1f8433386e71106 0x1ab42c184f9063e) (w 0x288432688650eca 0x274145815b10e6 0x11620adc0b104ea 0x16341ce8af90c1e))) (q (q (w 0x204459387cb0e12 0x9d620885110f8e 0x27dc4778d99113d 0x116614f89c08517) (w 0x183e1078bb107f2 0xd942128911069d 0x227c4f08327021a 0x1f2c3c68141111a)) (q (w 0xa423b2c7c113a6 0x1d92476c223044a 0x1aa435b82750516 0x3ac27c84110a22) (w 0x192435a8565063e 0x24460a084490a2e 0x2e6434885971631 0xa2c4de82751ada)))))) (q (q (q (q (q (w 0x274c1f4834313ee 0x13e420885110f82 0x1ad42b2831f01d6 0x50422485170c92) (w 0x1d7c1ce876484eb 0x244413a85130d62 0x104428887cb0e12 0x9d632480eb09f2)) (q (w 0x183c13a86ad0325 0xc7c35a856511da 0x11240a085170c92 0x1f1c59387c114d6) (w 0x3ac27c84110a22 0x9d6015823c8327 0xb740d1839b0785 0x232c3af8b19069e))) (q (q (w 0xc9c08683651a6e 0x1c24398878d0d62 0xa2e3e089d30f96 0x2740ad81930161) (w 0x1a4626f867c8327 0x1d96344868f0662 0x1b5435b8af90cba 0x2e642cb8a589223)) (q (w 0x2614488898b1ada 0x274c3af893513ee 0xe743e587c10e12 0x260430788951812) (w 0x23b41f484f90a2e 0xa5a307c649063e 0x270612d8a2b08ca 0xfec45d81cb1389)))) (q (q (q (w 0x33324f0cbc515e2 0xe7457c8d010bfe 0xc9c1b289e11136 0x1aa435b89c11276) (w 0x13e46778677135e 0xc7c47686b501d6 0x5422ffcd950c92 0x8fc0838bfd18ca)) (q (w 0xa440e5892b0096 0xb3444d8b6b0532 0x19743328af905a2 0x19f423e84dd0d1e) (w 0x3ac27c86d50d6e 0x1ab4333831f11da 0x2f1444d492b9352 0x34744f280d30b1a))) (q (q (w 0x145c198892b135e 0x26a435688ed0282 0x192435a87e10bfe 0xfea495cd95063e) (w 0xe2446589e18396 0x13e45088ccd0e52 0x286e1b2832701d6 0xa2c3af86c90a1d)) (q (w 0xd9450d86b700c6 0x1ab42fc892b1276 0x1f844b485ff1352 0xc7c35a860f1b2a) (w 0xfa413484f90c92 0x2740ad80eb0162 0x317c14840638326 0x11f426e823f0d1e))))) (q (q (q (q (w 0x26f433e85f90c32 0x199c18f88ed13ca 0x1e4c19f41938662 0x34c0a883890096) (w 0x26f468e8d6d0396 0x27040c986970d5a 0x1cc40a083e90a2e 0x1f0453587cb0e12)) (q (w 0x23b427c80eb0a1e 0x1a3a069c31f0fc2 0xa5c11e8469059a 0x186411f82910056) (w 0x34c28986ad0bf2 0xa2c2b287e10cce 0x192418f86e70d6a 0x50405883e90a2e))) (q (q (w 0x143c3e08a6b0bb2 0x56c07580630b06 0x21ea031c09d09f2 0x2272069c9a71b86) (w 0x1f3c5138c09146a 0x22f44d885a30f9a 0x2adc6c0898313ee 0x56e27c851710f6)) (q (w 0x22741038d9f1a81 0x22f408b8bd701de 0x24f44db89b1148a 0x18c04e831f11da) (w 0x145c22485650b06 0x176405886490d6a 0x17fe67789b68327 0x1b9c2ff81930c0d)))) (q (q (q (w 0xc7c47680d302b6 0x18c058809d0c92 0x269c5c3887a81a7 0x192418f891082b7) (w 0x145c4fb8d99113a 0xfda0c9c8eb09f2 0xe741d383bf1a76 0x36a4135834d0712)) (q (w 0x24f4193810d06ca 0x3ac4d3896d0326 0x18c05884490d52 0x260a0c9c09d01a6) (w 0x24d2135c9a71b2a 0x9aa2ffc93b1b2a 0x2afa0c9c0630326 0x24f44fb89b11ada))) (q (q (w 0x30243e0828b13a6 0x23ac4db85b3113a 0xfa427c8517134e 0x2740c9826b0892) (w 0x64e06980630162 0x2cfc626833113c9 0x23ac4db893d17b2 0x160c28786e70516)) (q (w 0x34c0a080eb0326 0x27427c851700c6 0xaea031c0b107d2 0x10c469140b1840e) (w 0x14ec68540d38866 0x1714137406380c6 0x20c44e3419383f2 0xa2e267845484d7))))))))) (q (q (q (q (q (q (q (q (w 0xaee12684331675 0x10c619383611a09 0x2d7a1d4c3a90759 0x19641a043ad8b46) (w 0x181e5258a271452 0x17d2307c07d0531 0x41c51846598ac2 0x1e4e07788a48d93)) (q (w 0x2bc43f0cd7307ed 0x1f841fd483183ee 0x29ac17047e18406 0x259c3bb84191223) (w 0x8bc2fc82bf067a 0x26b2495c363064e 0x2b6429049ad845a 0xaee08c82ba93cb))) (q (q (w 0x286e122842d1675 0x26c2518c4d7073d 0x1d8c4884a3b8c76 0x8bc30487fd0fe6) (w 0x2fc2488c3270bf2 0x7ac56846838d06 0x2ac60f58d1694cf 0x215c45e89cf1139)) (q (w 0xdc409a49cf91d6 0x2b661ff8d3495a3 0x41c2d881cd145d 0xefc1354b4b8d52) (w 0x1c1c4514b5f8b62 0xe64410470786b2 0xdee356837a8733 0x2f1e49d855d1269)))) (q (q (q (w 0x240a5ecc77902a9 0x22a25f6c8670ac6 0x2e2c48e4bfd8406 0x2d7a60ec92317ff) (w 0x308e1938b5f822e 0x2ccc40284d905c1 0x17e43c287891396 0x2ac2626c327045e)) (q (w 0xe1a62fc7cb0e62 0x3c3de43878af2 0x358a632c0130012 0x1d7a63ac10d020e) (w 0x1d3411bcb07046e 0x31fe66e89288e9b 0x3612662c3cd1445 0x1de41a04cf784aa))) (q (q (w 0x28a430283409a03 0xb9617286888c0b 0x28e2682cc4d032d 0xbbc1724a398c6a) (w 0x348e6ce878a85cb 0xf8a56ec3d715b9 0x25ec22d43db87b6 0x7261eb81c887c7)) (q (w 0x3092495c6351255 0xe2a698c05b03d2 0xebc6de438b8df6 0x8242fb4d33874e) (w 0x1ab46064d358ac2 0x15c62b88176981b 0x6026a3c2290671 0x14414141818af2))))) (q (q (q (q (w 0x286e08c8a1a8af3 0x23d208dc1230235 0x1ac419748f58c6a 0x125e1008496865f) (w 0x10c24d1c36d1345 0x100c4b544318d56 0x185e356861692d7 0x354a20ec3ff0839)) (q (w 0xdac1464d538c72 0x65e3578196851b 0x1e6a4e6c3631399 0x83c565479b8802) (w 0x357e3588d5e9ac7 0x36d2694c53f1a51 0xd8c0664d698446 0x341e2a08d06819b))) (q (q (w 0xafa04bc007012d 0x10046a442bf86c6 0x196e2a6865a9a93 0x35d24acc40112b1) (w 0x14f43fc4d7383f6 0x191632289c08ff3 0x2a5a069c40101a5 0x15045a549c1820a)) (q (w 0x2d2e3538dc0952f 0x308a5afc6b116bd 0xd8c6264c238d52 0x327e3568c9e989b) (w 0xa22517c541145d 0xd0c6b642898c6a 0x244631a89109adb 0x27926bac54b1b65)))) (q (q (q (w 0x1ac413549e58d62 0x33963198ce484d7 0x26b2170c22f05c1 0x1ac410d49ad86c6) (w 0x185e31986168437 0x118a0cbc363032d 0x84404b44638822 0x2a5e0728a96812f)) (q (w 0x35b2626c6351899 0xd8c1704d6d8daa 0x296e0308a5a85c3 0x341a6c0c4110a21) (w 0x17dc2f781cb0b2e 0x7a402e81589a0f 0x197466f86869b07 0xb826c2ca390816))) (q (q (w 0x18726c6ca6b1666 0x10645144d8f81a6 0x45c1b0826a9b27 0x1f02135c327075e) (w 0x18721a5c7cb0696 0x78c0a94d99988a 0x1c2e38587289b3b 0x136a6d0c22d0679)) (q (w 0x1a8459d44db8b82 0x369608686b11b4a 0x36c62a0853d10f1 0x36ce29e853f1301) (w 0x222258dcb1b10e5 0x17ca6dac86701ca 0x3bc48e4dbd83f2 0x1e4c4964dc1912a)))))) (q (q (q (q (q (w 0x373e077889e9b9b 0x24926eac0ef1139 0x4c43f74dd78c66 0x15646a1862c9bb3) (w 0x2a154c2a90cee 0x18e449245598412 0x27a40a9462d91f2 0x4046cd833c93d3)) (q (w 0x292c40d4d438656 0x366e1058bde9037 0x1e6a6edc22506b9 0x11c515479b896a) (w 0x8f2652c643194a 0x3776148802b059a 0x1cb2173c2e70561 0x10245154dbf9b7e))) (q (q (w 0xf5c11d8ae89457 0x8ee098812d1456 0x1ec2515c2c90561 0xca419d47b1998a) (w 0x1c3e387888e8653 0x94a662c3030509 0x8a410d42538de6 0x784422421b845e)) (q (w 0x33d60f48cf49bbf 0xd0c21f83270435 0xd4608683508437 0x378623e84810ba9) (w 0x2fc377872701e5 0xef41208aba81e7 0x29605280c28e4f 0x2072061c11916c5)))) (q (q (q (w 0x2a941a04b638712 0x378e19382a4954b 0xb82066ca6d0199 0x2ccc4028d2701da) (w 0xc9c3c287891496 0x29340a940ed86c6 0x274c4f6833a949b 0x54c39587291496)) (q (w 0x216426b89849bcb 0x45c56f89ee9bcf 0x4345334adf877e 0x37ae1b181349bd3) (w 0x37b608b810d10c1 0x1d8c38489891a4d 0x8bc4888a390ffa 0x244612383270c6a))) (q (q (w 0xd6c11f80fb1a19 0x36fc0ac498986b2 0x1f0c2828b549b7f 0x37be68081588a0b) (w 0x37c64a283651105 0x3662594cb2908b9 0x366659d834f0d3e 0x36626f9ccef11dd)) (q (w 0xd026d2cda50d46 0x1846104df59986 0x37e612387c29bef 0x27a62d881cd13d1) (w 0x8c611884150c15 0x1f643e14dfb8c72 0x10ac4e98a6b0a3e 0x2b7e2d88ade9bfb))))) (q (q (q (q (w 0x36926f2c1071bc9 0x3696123842b021a 0x296a5c7cb8f1a6d 0xbdc5404b4f969e) (w 0x37fe33e868a9503 0x18dc2a386b11b49 0x1d8c12385a49b4b 0x331602f8cc48b4b)) (q (w 0x1472700c65d1471 0x349a200c4010806 0x72c1fc47738ee6 0x89414788189c07) (w 0x44003800d0446 0xa3e08887be8447 0x1efe32986171371 0x1f0c3b382df0ce1))) (q (q (w 0x32c2338c7bf0c2e 0x4b46ec4767821a 0x2c362158b0c8f7f 0x10c25fecbfd11f9) (w 0xfc2364431821a 0xaac1274cb188ea 0x137427280088557 0x3766246847a89bb)) (q (w 0x381608584330a3d 0xabe21587a1055d 0x4d41b58deb10d1 0x274c53582ae9c0f) (w 0x382610685f2855f 0x26fa705cbc507e9 0x1a8c52b4e0d99de 0x8bc31c841112ce)))) (q (q (q (w 0x26e2708c9b31c1f 0x338c6554e0d9c1a 0x228a655c6b50a62 0x2cfc35a83310c92) (w 0xcc63768957079e 0x10444b78a55181d 0x3ac32885831366 0x26541988557130e)) (q (w 0x295630889bf1282 0x155c4c386331365 0x26fc52a86110662 0x16f465543319282) (w 0xcc44944a558aa6 0x26fc4d08a551356 0x255a198c87f1c1a 0x26ac0958d210dda))) (q (q (w 0x25044df833114aa 0x130c65743319342 0x324429a85370d0a 0xd742ad812b0d6a) (w 0x261a261c9410256 0x152c2a689ab1716 0x38444944685932a 0x261c48787a71ab6)) (q (w 0x2e2c6858d63132a 0x1b9c4ab89ab0aa6 0x1a1432a88f10dd2 0x1044615468590fe) (w 0x32ae10785f09857 0x68e0d181af02a5 0x1e8a0d7c7970a1d 0x18d41178a0114da))))))) (q (q (q (q (q (q (w 0x3ac0a946538ca6 0x130c34247a38a96 0xcc64a089a10662 0xd6c261c3cf15d9) (w 0x95418f8e0a8d0b 0x8642118c18995f 0x34740db8ba11bc2 0x11422388a3195e)) (q (w 0x1b7c13f86790cf6 0x266467783cf1732 0x158c4c786850dce 0x253435a8b8b0aae) (w 0x1d5a342c64711be 0x160407947578482 0x2fc37b8b11136a 0x306624c808a81e7))) (q (q (w 0x31ec257869f0a39 0x1476373898e895f 0x110a6f0c57b0025 0xd7433a852d1782) (w 0xd3a221c62b0c5e 0x364073875714e2 0x2aa296c365064e 0x7140e084cb0072)) (q (w 0x2a4436944cb82ba 0xe74077858d0676 0x334e3558cd29523 0x2e8e35585b11745) (w 0x104457a86391b8d 0x29745608d7a9b8f 0x35ee29f84f90e5e 0x382e0778cb51811)))) (q (q (q (w 0x294262ac5c518a9 0x1112706c22d0826 0x293c6c04e1199c6 0x1a8c19586069c27) (w 0x7a40eb883e8c0f 0x22bc0ea8848907f 0x1744be483f907e 0x41c4f44e1590a2)) (q (w 0x38c6f249e98d52 0x2d5416b82849c2f 0x303a16bc22f00c2 0x25ec4814e198822) (w 0x16c1f94e1b965a 0x1edc077892a87e7 0x205c00a880f155a 0x47c09487a5101a))) (q (q (w 0x13862dd84e0955b 0x38760ab801b02a5 0x13cc70fc31b0191 0x38643138c0c9c43) (w 0x351a313c4f90a7e 0x2f1444b4d478736 0x389667789989c47 0x389671287db0a39)) (q (w 0x1584713c6ed131d 0xa141d3875c9c53 0x26644c8822f17de 0x21440ed83030dd2) (w 0x12c038897d0c6e 0x5ac2c7890516ca 0x38944c988df154e 0x4743ef8123116e))))) (q (q (q (q (w 0x49c44b8cc107d2 0x163e48f8e290726 0x225c2c782091c4d 0x17c3ae82848b1f) (w 0x23c70f475d8606 0x214427a821300e2 0x1ce4376898f0eba 0x61c1178bef074e)) (q (w 0x1ad44828b650c62 0x49c3ef88df1a16 0x247c1c883e9023a 0x48c45b858f03a2) (w 0x2662047ce291322 0x23e047858f8dd2 0x291c3348b9d0701 0x18745008c710486))) (q (q (w 0x1ddc3be8a6b1022 0x17e41ce86b7054a 0x354465185268703 0x35bc15983810d46) (w 0x8bc45180dd074e 0xe744c88c0b0bf2 0x225c318890516d6 0x2e1c6e187a7042a)) (q (w 0x237c4ca89611ac6 0x1f7c00b86ad01f6 0x10ac4a6811d024e 0x264c047868512fa) (w 0x26342d8891f1c4a 0x37609188b70256 0x14721c0c2071595 0x347445140dd81ba)))) (q (q (q (w 0x149e1e78b6b1816 0x29842d185431311 0x26641e789910a4e 0x2634712899301ba) (w 0x25f409188b70256 0x23c4a683810d0a 0x3761ad808f91be 0x37437684c31299)) (q (w 0x1e442ac8b6c81bb 0xd6c1ae82eb04ca 0x263a261c5611b86 0x389404784c301ba) (w 0x37654588b6811f 0x8ac15282311aa1 0x17e43ac87770fe6 0x2a1c28f45598c66))) (q (q (w 0xa5a342c9d311ba 0x192406388cf05aa 0x241419084f5041a 0x12c0308e15112e) (w 0x356445b8c211a06 0x151c22486850e52 0xdbc21589910c66 0x1dba16ac08f10ea)) (q (w 0x72c10b88091c2a 0x225c29387c301c6 0x253413f8d63047e 0x264422488df05aa) (w 0x184404788750a8e 0x356445b42d5923e 0x23c43a82d5020e 0x149e5e283f685ab)))))) (q (q (q (q (q (w 0xc6c3464685841e 0x214431d867309ea 0x25341c981d70eba 0x237c1d383cf0e72) (w 0x18e405c808f10ea 0x2f246ac88b7045e 0x264c4fb8905123e 0x145c4c8844905aa)) (q (w 0x18ec0478c9c85ab 0x1ce64c985170892 0x11242b28d0b1209 0xd623b7c08f0a2e) (w 0x141445b823f07c2 0x1dbc03083710a4a 0x263c39c842b123e 0x2644047887505aa))) (q (q (w 0x2d521accaed05ab 0x8fc071839d154a 0x358c5e18443112e 0x8bc374894d0c76) (w 0x266422488df123e 0x23c43a806105aa 0x26441ac898f0172 0x28e433388e48a4b)) (q (w 0x204430b82851836 0x1df45358b33164e 0x38c1ce83410eee 0x2e40308547045e) (w 0x225c48f842b0c72 0x14944c988751322 0x358c0478359131e 0x1ce61ac898f11be)))) (q (q (q (w 0x13fe27f85a91819 0x103c37f866908f6 0x23d411887a10c2e 0x1d644e589d314d6) (w 0x17e431c85470eb6 0xe2e3d0838a8edf 0x354438489d3054a 0x28e420a87fd0fe6)) (q (w 0x17e431c8547160a 0x90c124822f0856 0xe2a3c8c0610a0a 0x272c56085590462) (w 0x185c400880714d6 0x1e4432e868b0cce 0xbdc181885109ea 0x90c3b7822b050a))) (q (q (w 0x258411785050492 0x18e405c8061132a 0x1ce44a6891f0bf2 0x21d44c885251326) (w 0x263c16a8999011e 0x190c574423186b2 0x8fc32482948717 0x55a292c9931a1a)) (q (w 0x214470a836f03d2 0x156618f8321129a 0x253239cc20319d5 0x1ce639c876f8dd2) (w 0x145c5d08791931e 0x192414b47a1811e 0x16c4292823d062a 0x964098803b116e))))) (q (q (q (q (w 0x151c4c887a10fbe 0xb544cc808f10ea 0x3ec118890506b2 0x241428b844913ee) (w 0x1e4445b403b8462 0xd7411f8d0d0b62 0x264c04788750a8e 0x41c39c88b6852f)) (q (w 0x264401d846b052e 0xb544cc808f10ea 0x8c44828359131e 0x4b4545876e8077) (w 0xd666ee8688852f 0x8fc33387290ab2 0x343464f8dfd0c92 0xa5c45b81070b62))) (q (q (w 0x264422485f90856 0x266404788750a8e 0x247c118890505aa 0x145c4fb403b8076) (w 0x264c319803a852f 0x11241188905052e 0x154c685403b9322 0xa5e1938b8e8463)) (q (w 0x292c4e989fb157d 0x38c6ce872b0e52 0x2d0a16ac36f0a8e 0x36c42c6852589f2) (w 0x192453245598282 0x383c34f8d808e73 0x10ec112862e8f23 0x171c69e47a191c6)))) (q (q (q (w 0x192447648dd8b9a 0x26263238b6891cb 0x239a476c31f11d9 0x28065c589fb8dd6) (w 0x344a523c6e911ed 0xa9446f8a659986 0x1edc2fc8635045e 0x446858df30f4a)) (q (w 0xd841c9800d000e 0x205c3fa880d064e 0x1fac2ad89890f7a 0x291c00680070022) (w 0x3400380110fd6 0x2a9e6228df8950f 0x370c4fd4ae9832e 0x27ee1d88ae91192))) (q (q (w 0x288c6ed811b07c9 0x340038011101a 0x236a156c2ad054e 0x23dc15689fb1402) (w 0x205c54388e30fd6 0xab60088007001a 0x200433884b91819 0x20742c5857f0f9e)) (q (w 0x18c3d28c7d08c6 0x18cc20884f90a7e 0xe4c4c487bd11be 0x3440b88f111ae) (w 0x1ab43088011000e 0x1fac15686d50bf2 0x1c0068a8711c6 0x37cc52342ad8022)))))))) (q (q (q (q (q (q (q (w 0x1c00687eb055a 0xab643288eb0022 0x896112800d1a3d 0x31ec1f2c42908a9) (w 0x220607088808973 0xfdc0c780bb0381 0x7ec0b280f902d2 0x1c0088865055a)) (q (w 0x7142e780aa8177 0x2ae153800d0382 0x2ec055818f07ed 0xe9c2ad816501f2) (w 0x1fc415688a703f6 0x1c4fa800d0022 0x346443241c190ca 0x6ec29a41c5855a))) (q (q (w 0x4407c818f038a 0x333c473418f800e 0x443f888a70dce 0x219400389f5001a) (w 0x63c05583d511ee 0xab445381fb0fe2 0x3e4006886513ea 0x1fc42ad80070022)) (q (w 0x34003801110ca 0x2ac2ad8cbc8157 0x27d415688a70fe2 0x44006800710ca) (w 0x2bc18e82228157 0x7040cb88c90156 0xab2055c2ad10ca 0x23aa07cc8e5063e)))) (q (q (q (w 0x3e43d2818f989a 0x1c00680110156 0x3400380110fbe 0x1abc0c7834e8157) (w 0x23aa07cc247064e 0x158c3de818f88c6 0x2e1c47385830d6a 0x219400680070022)) (q (w 0x63e2c1818e8377 0x143c05d83a70695 0x20c70686f7136a 0x33242b089fd01ae) (w 0xaec35788f111ae 0x44412384f9064e 0x3e407d81bb0c62 0x219445388df0f4a))) (q (q (w 0x1c3de842b055a 0x20e0558011001a 0x1ef4041818f11cd 0x4400680070f4a) (w 0x6ec32380ab11be 0x3400380110f4a 0xab2041c0ab11be 0x18c403140bb91da)) (q (w 0x2ee47880bb031f 0x2ac05d8deb0105 0x37ac07c408391be 0x3400380110f4a) (w 0x342a055c1170176 0x2ac3f888650ab6 0x3400880070106 0x354c1db80cc8157))))) (q (q (q (q (w 0x33635786371a0a 0x33407cc98911b5 0x37ac3db89110cc2 0x1c00880ab0f4a) (w 0x1f7c4328083001a 0x20e00680070022 0x5aa055c4bb0889 0x12c229896701ae)) (q (w 0x17e415f8b55045e 0x1e946f587b7048e 0x18c44c487bd0c92 0x1c0088b87042a) (w 0xab429d8327001a 0x1b9c47340cd90ca 0x2192066c8f7019a 0x2ac29841bb9312))) (q (q (w 0x1fc410a85bd0cb2 0x1ef42a4853f11ce 0x14ec06688df0376 0x3400380110106) (w 0x20e30882ad10ca 0x1c008853f0fbd 0x17e46e340cd801a 0x2ec27c87b70f4a)) (q (w 0x34003801111be 0x147c3e789cb144e 0xa844ba80fb019a 0xab43fa88e30856) (w 0x22cc2d880f910ca 0x23dc15089750236 0xab43fa88e31932 0x440068007101a)))) (q (q (q (w 0x233404180bb90ca 0x33607c88648107 0x3e625b8a6d1aa5 0x3264066808311d6) (w 0x23b2066c2ad11be 0xab406688c90c92 0x1b9c47b40cd919a 0x370c46440cd819a)) (q (w 0x1edc46f881701f2 0x20c00680070022 0x33447388650176 0x20c5c588da8107) (w 0x1e42041c0cd11ce 0x36343be40bb81d6 0x231a066c3270eee 0x153405d40f9965e))) (q (q (w 0x46e1018bf68177 0x345a0ddc49d0be1 0x2f4c40641c183d2 0x36c07486fa838b) (w 0x2d5438280ba8447 0x1222156c06115a2 0xc9c668445380c2 0x12de0ec87a28913)) (q (w 0x143c4f686cf0675 0x1ca45258a2713a6 0x2e403081550e56 0x147e07584f90a8e) (w 0x13e452d8b311b01 0xdc422947058a7e 0x1e462da8ce288a7 0x299a3d2c4f51699)))))) (q (q (q (q (q (w 0x49c3f847f5820a 0x1943f84127823a 0x364379406580e2 0x266426d8cbe914f) (w 0x136e2ae85930b22 0x1d7a034c0690149 0x2962a084f901f2 0x235e2a080eb1bc9)) (q (w 0x14fc472c39d1c15 0x8bc6a148eb89f2 0x142a478c0d915a2 0x216e51389cb10b6) (w 0x15c02786ad055d 0x27d659a8284855f 0xa7c16182cd0441 0x27ee1238b508587))) (q (q (w 0x2f124fec327169d 0x10ac6cc430d861a 0x55a500c6b1048e 0x1c2e027824d0e16) (w 0x2eaa523c0611881 0x2cd45aa4a87825e 0x11045494b2f80c2 0x2a4e2fc89668883)) (q (w 0x2cd6071839d0681 0x35225a6c38d0ead 0x8bc5494b4f896a 0x2d462da85349527) (w 0x262a5aac54f173d 0x91c5374b659312 0x29be31a85f911ea 0xa9453784150199)))) (q (q (q (w 0x2be2537c6af064e 0x27ba34ec69d0d46 0x372a4f7c3af06c2 0x151c5864b698cc6) (w 0x30b421b8008961b 0x12f424e8d3c886f 0x13a44f544bd8aee 0x24825b6c5f10bee)) (q (w 0x1324492862d0a06 0x7f45b6857d123e 0x17c2678561033a 0x13bc48e84f5108a) (w 0x249a5c7cdc311f2 0x1f6c5cec92508c6 0x2e3c5fb8921183a 0x2db447c891f0afa))) (q (q (w 0x6742b085d91b86 0x164c04a4b8f83fa 0x1ba449640958902 0xbd617a80ac8903) (w 0x1407b809502e9 0x118c3108b94812b 0x24942b0891f0dba 0x23e448e8b870006)) (q (w 0x2e563ed89271b86 0x2e7e48f84631241 0x24b45cacb950b7a 0x1f6c47c89270dd2) (w 0x24742be89251b86 0x24745ca89249757 0x1f6c4938dc311f2 0x2d9c39f8844972b))))) (q (q (q (q (w 0x2f6c3c580ad0e8a 0x129c25283491766 0x34f412383bf1116 0x284c2dd8915012a) (w 0x5c00189291232 0x208c07d8b870c62 0x22ac2b085d914be 0x1e9c47c8917171e)) (q (w 0x1f6c49385f91b86 0x2e5449686b7124a 0x12f42cb857d1756 0x2e7c49240958aee) (w 0x2a7404a884a894f 0x1f6c47c8927094e 0x24742be80031b86 0x15842ec8bab14be))) (q (q (w 0x129e2ba83f8812b 0x2565c386470129 0x247a2bac647170d 0x165c2da89210c4e) (w 0x1d163748a5e8e7f 0x212e69e84e90bee 0x176431389210b76 0x18ec493873f0b2e)) (q (w 0x18c404a8575123a 0x247c2b08925170e 0x249436584628e7f 0x249c6e188f9123a) (w 0x247c39f8b870c76 0x16d442546cb8aea 0x176436589210b76 0x245a365c0950ac2)))) (q (q (q (w 0x1b2c5f0873f8dd2 0x1a0436e46cb812a 0x1634231484b8bde 0x13a469a888b123e) (w 0x16dc2de8d3d1242 0x1b2c496891b1096 0x370c31d88f9124e 0x2e1c04a8575123a)) (q (w 0x130a04ac9250ac2 0x17c61d891512be 0x191c4938893123a 0x23e404a89250c76) (w 0xc0c35a8dc30f4e 0x17dc52f8213108a 0x17646e184e911f2 0x27448f45758ac2))) (q (q (w 0x15d62ba89208d97 0x191c49384631239 0x2484492891b8c76 0x27252fc5610d6a) (w 0x297c47c8b870c62 0x24842ba857d123e 0x16dc2de85c11a7a 0x23e22bac929125a)) (q (w 0x24a448f809d1236 0x2a9c60e4a5f8c62 0x176405c824717c6 0x15f452f8924954f) (w 0x1e3c0b44a5f970e 0x18ec3238aad0f1f 0x2541a185611b86 0x1ad448f85e30daa))))))) (q (q (q (w 0x16ec69e85930aea 0x297c49085610aee 0x189454f878e96cf 0x2d9c48a812b1922) (w 0x178c52f89210d6a 0x163448f45e38ac2 0x1f6c55389268c4b 0x13a469e85b51242)) (q (w 0x15d449285f70a52 0x2e3c4558dc311f2 0x17643a285610bc6 0x1f6c26145758aea) (w 0x15d448a895f0bc7 0x12fc36e4575812a 0x212c4af8aac897f 0x163448d892116a2))) (q (w 0x13a44458d3d123e 0x17c42f789010412 0x23e42ba8095124a 0x158435a87db1b86) (w 0xe8b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(5,10470203527),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(21,1044931881915957381),(22,8744801644813093511366),(26,108203214755541699262603271),(29,100611153100873),(32,631418941572030865646854316182),(33,1035941177416278159),(49,761166618121920597),(50,7895895594564756512854),(52,62871558931741709610090631),(57,8560262140434175893637),(65,10939588632),(68,4683300787035300457974142303325778930267488273),(70,62871559003799854209179781),(71,12282175572),(74,123705326870580),(75,58337533764408135539343493),(78,6235476935654773530676),(81,370272078236985594391291418254612587675654),(82,26297272838395678129823769),(83,7674633752569565028492),(85,1035942826683719814),(88,9408708765239559299225),(90,869294795519344656),(92,15099961385),(93,841829755227279142411370307609),(95,548888),(97,767558490878600102642631122951),(102,93393320049403090404974596),(103,130869245464505973024653331),(104,972865490711109768),(105,262474421489161483201370275844),(110,869295343463464990),(118,93997782959210404992327709),(121,2150165698411241641351949769031684),(124,93392766584045328883179545),(141,8302007728900270465183),(147,7896030706402270937174),(154,11274756136),(156,963870386419859607),(158,8301904124665948029087),(159,102762421323925919114010644),(162,19608222523853548101918147478410174484),(173,127550060494872),(186,8302030241950336262196),(190,77077212197062438848536726),(192,1004404982089474194),(195,15637053512),(199,1049431629024125013),(200,6383316631413488566420),(201,1148541613527785629),(202,15503917225),(203,11437445230550093045801),(205,140202833731774),(209,693275137234939515924220420116),(212,255041945365640245854876196893),(215,6896781864114308599323804630949908),(218,711652309712748565),(221,8302034751047857709216),(224,693273020766173429488393814033),(226,534855084039688349279874744374),(228,549700692145365843807275499662),(238,711654512695975969),(239,711652310518341665),(249,725163659088871452),(269,3456759799952352037430425803351889702669139972),(270,1040449724912705683),(271,1144045712428376238),(272,9372008966515296960686),(273,14942245541958624911366),(274,1044962121505898659),(277,732891939054790170753278222344),(280,15101255849),(283,6247705145133938837241673724141572),(284,10773348927599370608644),(285,4706091014078297540169694620868744),(286,11544076420),(295,59488916131983744046680402108340305943),(296,10847144907794660253702),(297,3300651863796167059305211869282711465090924548),(303,7121289989798019465361),(305,8560329690579020873862),(306,1035923583082487942),(307,1035927981531652230),(309,232759326963799324054486687775),(311,123709957939360),(312,9408839372378203242655),(314,8560081978304991903909),(315,140202632290479),(316,255046176606008890459112636445),(317,102762421323924269040902169),(319,140200686051494),(324,2393596711173106243296563449634854),(325,99139628415845147576156228),(326,93695551328666361425813529),(327,14647106643980540108804),(331,215420307399721715249061240852),(334,1806001728584532012),(338,93091014622876103306788905),(340,574474001590633507421867573417),(341,32702415020820246538978403044664498968936233091076),(342,415978381713108326195998801945),(343,562163752206666397268494687689722889969673),(344,102266259734690),(349,255042247670922653255986462727),(351,89767428043307229095829545),(353,1144041864137384101),(357,1148524020670759074),(362,255041944922882352690147565590),(363,6003850764737136226720432999702553),(364,2150098843603716468584700197396484),(365,1648378493358686257),(368,7261835529744121302002566739337220),(369,126941269622481847775969294),(370,129757942767783),(371,860289795288826018),(374,127007015813192),(378,1076473571243581574),(381,14610298719827592028177),(382,262472305868950137102397882384),(383,1387141124581662756),(387,32038895664264827462058000),(390,7121294490099111927953),(392,1148539962314211487),(395,869283245211238424),(404,11363464597822077575188),(407,11437373169657520111635),(408,7181353014),(411,69288118900981029514072215501398286389),(420,11437260579666835849238),(421,6916593860130362618856494126784550),(424,819741999438700567),(428,1071984266475544742),(435,14020074990705310277692),(436,93696104744499372198453273),(442,15975623494759893843988),(444,93696104726487173115076646),(445,108202919607636519910301769),(447,1270082716897075218),(448,869295344269369497),(451,1004423126179086523),(453,1040432130579267720),(455,93091014645394101443641389),(459,756690503667785768),(460,419245489656327940694835022077740082954246),(463,812120101089506725772176728081),(468,14905446628856175190060),(469,14610298723676822274079),(470,2393564521407059343752450497830932),(481,311992928795602618697247981598),(488,869299742987010207),(491,860288145685758111),(492,127005807853622),(493,1148522919883980959),(494,1148544363179597958),(497,54502404685479578232721733377042448425),(498,812120101642945080629511397444),(499,127008090169479),(504,693273020434127527614192189459),(505,693273020434064476669653205009),(510,80273342496835),(512,12618104422856315822147),(514,224307217989731),(515,887298196832829572),(516,896305396087570564),(525,11953868503918762827780),(526,30225949719762040749342724),(528,13423386756),(529,13691822212),(536,93696436884977388666396697),(538,12027736546106405347334),(539,8043748802220925706402),(540,963862685005815845),(543,1491011),(544,1040455223477985487),(545,8560329701025589420198),(546,1035941177416278150),(547,1035945575865442438),(551,824241203637026846),(553,693273021504119760228584726550),(555,1148545462221480112),(556,127556168057007),(561,31133566511758590756855849),(565,127005875314838),(568,84630747841657307924733972),(571,70126220946826576788734109),(572,981897982156013608),(573,15053020595190753755202),(575,923326993851793540),(576,17046183988),(577,19608222558516474107553972157595983892),(579,1032467685131204875410242707481),(580,93696104730988573517619222),(581,15384998937023700680772),(586,2109598406346506581414622848909320),(587,1148541614802854033),(589,8560262142083645120710),(591,130857454641328),(595,69520355926838175222464665),(599,59489889687644719326815724927789424710),(603,693275741587137331949891428374),(604,59489605733910268203474826212166672452),(606,122610379268148),(607,140202632421583),(609,1035951621635514518),(612,123709487833241),(613,36059163474342033440765002573530923145),(620,107598235323386772274356229),(621,68010231719514967267852372),(622,119860794826885),(624,8302007728900203085969),(639,103367843513966311968006217),(641,257522056942897136030431387656),(642,2089338279360887753965761592606728),(646,1967626492090101650069814245589012),(649,100064014680118),(654,15033426004),(655,4563774919846284348782440356192278),(658,1866199587280140681261417534504980),(659,7121298992049471881373),(660,1013430876934627488),(662,4427119891651573693960647503465179189317148693),(684,4543475178476549677410274840330260),(692,8264848494286016135264),(694,12544213862120780636180),(695,127008626180161),(696,10404391531424638009371),(697,7084117225690567483415),(698,123710024654900),(700,732891938021731965830582026247),(706,130857454854241),(711,17046339649),(717,2576128492272046993798198600974340),(722,71951726636971403119225102427339792425),(723,1144031963700273247),(729,9408852893622244491421),(737,8302007724501753921695),(740,986407080079646870),(745,140201625632927),(749,1044931881915940903),(751,7121235941654688669849),(753,123707340300438),(765,29319587378422851043532808),(767,819748047357018166),(770,69292256522444601463486441816301412372),(771,4649841501463635437129282750597989792340934662),(775,8560194570494699405457),(779,13208364209366677250121),(783,886400735498763035596462563366),(784,1076488417469587590),(785,77076990863171646383259801),(786,6241550365),(787,267426484357436314166170918985),(790,92366023761972),(799,126456051982423),(802,8523373153686153199785),(805,1071980419862626473),(807,17614096554156082120614521895129235460),(809,35667259745789626152296489),(812,1013431975908999321),(813,1032472521277227706945060118553),(818,15906472108),(823,26599504347345279731015709),(824,487322567291501352247799435107966036549698),(830,1144045712428351662),(833,1148546011037573282),(834,8301904132362663641245),(840,9372022476214332170414),(841,1711427238203383868),(844,869283249036443676),(846,3984893083421273120797),(850,15790962431127678763058),(861,732891939128536606404528775175),(862,12544240883718544859209),(864,32702415023542671729326757736682564768141433520132),(865,106114684551229),(868,693273021577870709375000322068),(869,761166618121920564),(870,1022566885453503851782761398297),(876,103064173001323283021463560),(882,113260906021007),(887,1751936540138848260),(888,93696436745360301518741529),(889,1769950938648330244),(890,1144014369366417449),(891,1787965337157812228),(892,124824616366432827151122451),(893,1823994134176776196),(894,17281749012675380203244990994883747848),(895,1842008532686258180),(896,8486475169636828758163),(897,1032474637598514425730978979908),(898,2048738797228021512663954838724628),(899,8486371573100698853544),(900,3547445),(901,160630392782161486840649955701680819585031),(902,178283314408939000453610389508),(903,8301899612812734611484),(907,100062269481001),(908,1144045712428294318),(909,3481873),(910,3514641),(911,3547409),(912,126033542186047456325828627),(913,1751958533056086060),(914,262474118076930293647676858374),(915,767561212105392368128467787817),(919,3514649),(920,3547417),(923,3318043),(924,106114214822024),(925,3514653),(926,3547421),(927,12885942324),(928,105015844151461),(929,106113610014781),(930,123709823328308),(931,3547423),(934,7870337527507329603326250598998020),(935,127555160875089),(938,109958008676424),(939,2150098843603716459575852614696964),(942,17281444722055918590855415388765945873),(943,11363577188362450542617),(945,3547433),(946,76775497453693315990347952),(947,5679292592765584805315171336822809),(948,314470321470415540720478142508),(949,218259904036963),(950,9371635123209427206198),(951,12885942356),(952,15385134061506068627506),(953,3434452248608387620091455703528610695320059910),(956,2531609),(957,3449141),(960,109956867596293),(961,869295345208918175),(963,1035941177416278153),(966,3547447),(968,1013430327178879111),(969,9371648620261259255829),(971,11363568181163262910484),(972,3547457),(973,30831113605845255811284996),(975,3252551),(976,1044962120633180246),(977,693275741587137331949958537238),(978,1013430876934512785),(979,15100870713),(980,70126220946826576318972061),(982,7748766872050519959116362566647870),(983,126458199326803),(984,963876435411624088),(986,15938536383717355175986),(987,80273342496868),(988,12654862798066708676637),(989,1071986468787191953),(990,900800198816596040),(991,9371770235597569949822),(993,13208332683068834390054),(994,17114316911),(996,31133566489239492302766102),(998,103366958043230825345597513),(1000,15643221817860978671645),(1002,103366958043227526810714191),(1004,12281241623),(1005,15503990937),(1006,2555846082366163931527589801771038),(1007,80273342496852),(1008,8301904131262816469151),(1012,3514721),(1013,864771401797632064),(1015,1143994578694602878),(1016,963850593599782998),(1018,5679314875988523397057179677827089),(1019,3121509),(1020,255046177048825345263880806473),(1023,17282053283483569983597810652654387208),(1025,3449191),(1026,3481959),(1030,819735405523927094),(1031,1035908187637710950),(1032,3481957),(1033,684627416702812184),(1034,1008886589873487968),(1035,80273342496820),(1036,657604719426961424),(1037,1032474637598514405937420509204),(1038,1032473428561865710277509947433),(1039,419245489656327940694835022079388746301444),(1040,419245489656327940694835022079390155702278),(1041,972865490711134341),(1042,15385052987366524198957),(1043,1764780107389852886432211284672543),(1044,841859680088985406196563836948),(1047,3383679),(1048,7121289982101438062749),(1049,103367843513964111937658905),(1050,1071967223843987592),(1055,864777999537676313),(1056,1148518521837469846),(1062,123156577640488),(1069,8458022326779689468425633375223844),(1073,106113609998385),(1079,99135754568056224505602065),(1080,8302007721203017785480),(1088,14647097636781151133702),(1091,484579372508127609298420768501293839138852),(1096,7969961814377993674887),(1097,1035937871297044532),(1105,1035932380182200488),(1107,118779396986059571631013892),(1112,15503917257),(1113,711649014467035166),(1121,693273021577830168731614085127),(1123,103366404595866019574505497),(1125,84628017489329076144701465),(1127,140203303641295),(1129,8302030241949530955840),(1131,1906761930001980204349307515822105),(1132,8560158541147924627616),(1134,1148540514956050484),(1136,255046175978743031858834210824),(1138,26599504347340331794448413),(1140,13208364209366676987945),(1141,26297272851904277854437405),(1142,127556302217379),(1144,3407694903900994281742657531355155),(1145,65969876167093161339265914265216925700),(1146,13134545706772720951337),(1152,1013431976714764495),(1160,32644797613768524266119209),(1165,70423655649234038934634537),(1173,314467903544966805623409025044),(1176,8560302678878136598664),(1177,26296534923593984560586772),(1185,762601591975068479025706147860),(1188,105564391350312),(1196,262470492369558262365773406226),(1201,1148524019664150688),(1203,2109620692288900960889202582781972),(1205,32039670540121858879045636),(1207,102762421346446116274118676),(1209,1866199586675050582155596822396948),(1210,106115154411670),(1211,1866199586675050582155596822380552),(1213,900803498021822473),(1220,1646745),(1227,1860051524471373874),(1233,11363487112520941248532),(1238,421971238626495623837783361260723659489286),(1242,14610298739071461736514),(1245,9371815253445391384600),(1248,292180448775620523464566497305),(1249,8302007725051375820960),(1250,314463369482712331315556114457),(1251,103367511432038939215175702),(1252,106115154436256),(1253,3416421),(1254,38387195256937462955900969),(1255,869249705677389840),(1256,1148536666665377990),(1257,3383639),(1258,2810185),(1259,1044958820822335512),(1260,3383607),(1261,2547993),(1262,19607897943394122334570776875350802452),(1263,2393542236369772647757286555721750),(1264,106115489988641),(1265,36875964123400132629069844),(1266,1906764406487333341657515841339414),(1267,2810137),(1268,2576083923407838465634579584851988),(1269,1013432525395492894),(1270,12617996333166656643094),(1271,11437373174605322559519),(1272,12544200349122673844244),(1273,1148536666664984729),(1274,17281748935912820717339926705188552712),(1275,1040449175090028713),(1276,93089501971846011145134105),(1277,767558491468895913001538101270),(1278,14623272704025765023789447448369504276),(1279,7969862721992052097160),(1280,17282053251296826214083571497975488534),(1281,119307279958088),(1282,119307280056392),(1283,119303454654488),(1284,702645110995329048),(1285,2393557093766823631470802110021652),(1286,869283249036984350),(1287,12654862798066708676628),(1288,15237560108916392214578),(1289,8486475169635688054937),(1290,140202632290463),(1291,140202162528415),(1292,972865490711117959),(1293,1785067471473855432441669295087623),(1294,2548021),(1295,32702415028987521927355516847590023453765615820804),(1296,14497161385),(1297,12752183459),(1298,140200014766230),(1299,3416405),(1300,1032468592268291441402105470996),(1301,851282595832701090),(1302,15384836788193312669716),(1303,2393557092255555536847344857432084),(1304,812120101421584147895967621137),(1305,1013428677843869846),(1306,7121267464103301193881),(1307,1769673),(1308,13134568225872583925796),(1309,15637200996),(1310,869299742986715220),(1311,255043456596755788029891911700),(1312,139650191073334),(1313,262471398990104467996261335084),(1314,1148524019664019609),(1315,6003850765341599136528846695989273),(1316,6752265023136403062824),(1317,3416373),(1318,1785000614852978297614542898905108),(1319,2793781),(1320,1785062519713513823478733091405844),(1321,119307279974472),(1322,17114603735),(1323,2109620692289638961272484285153300),(1324,103366958029716727928627222),(1325,5679292592766211999118377204523028),(1326,3514709),(1328,725163659089313856),(1329,7895931627206777421888),(1330,93393356942914879471820836),(1331,693275741697817789794676293649),(1332,110512261324936),(1333,3383655),(1334,2941285),(1335,2089338275129536722866165940396073),(1336,14647012062339038109700),(1337,1819512527466643500),(1338,12544177830024219697172),(1339,17114316895),(1340,9408852906269245431961),(1341,67103463383179566070808718),(1342,129660541032845124865015816),(1343,1071984268623323333),(1344,89467041415934979422363686),(1345,106115624149152),(1346,85837312131222542831747084),(1347,9371914363979785339006),(1348,119860593524836),(1349,106115154305174),(1350,905329639316308104),(1351,869299739899117598),(1352,36876222377802869300936733),(1353,2109625644955752467121274060349460),(1354,117660629868630),(1355,38386604889070058491584537),(1356,109957673066548),(1357,900803494868099096),(1358,1013428677844263072),(1360,1900633),(1361,130857454403756),(1362,10957636226550998532116),(1364,3449161),(1365,2892105),(1367,693273021504043187489376247827),(1368,693275741697817789794676277265),(1369,11363464596172743024676),(1370,15287907014040200980392813865637978132),(1371,13490266265),(1372,2793801),(1373,93696104730989123407880230),(1374,93696104744503220824875046),(1375,103366958002694580072947734),(1376,3514711),(1377,126458870415425),(1378,732891939054749636707565772838),(1379,102762273731957281459183645),(1380,107598124629397786098835497),(1381,869295344269394077),(1382,139648178069528),(1383,12544177830024219697177),(1384,92362802372633),(1385,103366625961301253502320695),(1386,900825484295184448),(1387,12544222867670700826644),(1388,262470492295739760873408970758),(1389,109956867596340),(1390,824253300681728153),(1391,314463369556566863255616004127),(1392,139648446242844),(1393,130857454665932),(1394,232759326963731764562383650841),(1395,3514697),(1396,255046176679795871702692831273),(1397,168384721212021277863879881550584188087940810641948692),(1398,17046446164),(1399,900819986737045558),(1400,869291495978688669),(1401,17046446132),(1402,102762421323925919114084425),(1403,85767611424789),(1404,36876222391329613047832605),(1405,139650862661729),(1406,762647835638171515584808034324),(1407,1144024264971296837),(1408,15348154995619142377510),(1409,125731532119097580047204360),(1410,2190757759251544668348219971371016),(1411,11363577185613537116185),(1412,6652887868124980829597840403800087),(1413,1783483730447679532),(1414,812120101642940573180854870041),(1415,2089338279360887753966861708214294),(1416,14610298737421724516418),(1417,122060287959063),(1418,84629862177247794328444948),(1419,93392766444406249623814152),(1420,103367511432038389324652566),(1421,7379400274594278998037),(1422,2924841),(1423,100059920670745),(1424,105565330546713),(1425,93090424309049696622772249),(1426,1148536666665377993),(1427,3481929),(1428,17281748995341499459411999600389832712),(1429,12138353964002841231380),(1430,756683907134595081),(1431,16783288479585856895087536728673820694),(1432,2793753),(1433,3481897),(1434,11363446580123690835993),(1435,84931392655893696445202454),(1436,215427259092119380839597547540),(1437,1785067471473744751977227037753366),(1438,2576083923407838528698169916964895),(1439,140203706032311),(1440,130869356172006858332340249),(1441,1866199586675567090989660689842196),(1442,10367484548974702641172),(1443,8264857501485405077600),(1444,981897982156210240),(1445,314468205850222213968555532350),(1446,17613609734229285804612571495567343620),(1447,262474119442187531080121769990),(1448,1013430327178879126),(1449,103367511405016790554009622),(1450,693275741144415467583859531798),(1451,62870636653085369849487502),(1452,7379409246058533036055),(1453,7674624745369370738828),(1454,732891031327367257607480066073),(1455,314463369556634417250026536991),(1456,103367511432038389325045782),(1457,1032499118346361608775479500841),(1458,139648245416008),(1460,1044947826982125741),(1461,869298094457766048),(1462,8302025743845313380382),(1463,15571017881),(1464,99139628564472732379062342),(1465,93696104744499372399837215),(1466,62871559003799854343397511),(1467,864776894657568821),(1468,93998336303003415255498774),(1469,15827720793143261036564),(1470,124523196739434889154707524),(1471,140200014766233),(1472,711616575517941783),(1473,139650862424128),(1474,17047224417),(1475,15571099801),(1476,1144041858969616480),(1477,1843401),(1478,117657945448500),(1480,1008916274136948761),(1481,140203706294487),(1483,9408708775684919787665),(1484,140202632290487),(1485,12544182333624451047444),(1486,69516629220610641827889193),(1487,64681331833575989813084201),(1488,963857191877664901),(1489,103367843441905418388299807),(1490,106115624181920),(1491,125732122559049518329397256),(1492,103064763441275221303656456),(1494,767558489734897463724165423142),(1495,1013431975707672733),(1496,8301904124666082246813),(1498,1013430327178879174),(1499,7221379649562506678158902086107156),(1500,127558852329543),(1501,292182262422707962826025254932),(1502,140202833617055),(1503,47152460819958130486222870),(1504,13356163207),(1505,1892568),(1506,869298643609600157),(1507,977381181140566070),(1509,140202833592479),(1510,15503990999),(1511,812120101089538250969568321543),(1512,15571099863),(1514,99437727755042497686536224),(1515,31133234447846165530722324),(1516,93392766444402401131790344),(1517,1062963874222170272),(1518,127005875159175),(1519,7121267467951591915677),(1520,1013431976714576025),(1522,56494340006368608151984496294695583748),(1523,869298093048463519),(1524,8302007725051778171037),(1525,841825826218405936610255470601),(1526,977373482948296728),(1527,9408695262137661276294),(1528,1148548759816642722),(1529,314465183129844807774209490964),(1530,1013431976446255264),(1531,8302007728900270194847),(1532,1013428677172789405),(1533,8302021240249377882269),(1534,8301791526421677801502),(1535,15100084276),(1536,93698798207825464135139366),(1537,107899876279781799720288264),(1538,1148545463832150192),(1539,26297272802366881110859801),(1540,12544182333624451244061),(1541,12685009052),(1542,103366958029716727928602697),(1543,13134568226422474448964),(1544,7707583075871918369900481097465876),(1545,250090487439994165207266304029),(1546,1148524020469522608),(1547,8228216230858358964254),(1548,9887945740058032709636),(1549,812120101089506725772310945817),(1550,6443040820),(1551,1148539963723579554),(1552,693273021577870709375000322056),(1553,314463369556634417250026561567),(1554,17281748935912820717339926705188536328),(1555,968378385771577503),(1556,1144020420103487504),(1557,13134563722822712729673),(1559,14905446628855839596585),(1560,886400735277397600362400391175),(1561,106115355779234),(1562,141572087769837562967040294505719246561288),(1563,28317776302989068642133190450579977017154502541316),(1564,77077802695561169266270353),(1566,1148544911525945506),(1567,144295676237479092629783422816950273032236),(1569,17114652894),(1571,140202632143007),(1572,1785005566613209172068741805162504),(1573,1004420922860011550),(1574,93997782959226897801060393),(1575,93996048654502607250948104),(1576,140202162446495),(1577,17281748935912820717348933904443293704),(1578,9408852893621774704797),(1579,869298093987963025),(1580,122060219670551),(1581,70126220897290828708626585),(1582,106115489857681),(1583,844304426490634183332369432593),(1584,108202698242201285109932073),(1585,108207678930658481849278502),(1586,981897982156275784),(1587,7121289991447286882449),(1588,15089819494550180372486),(1589,53198639737299335484866695),(1590,7895918079571503816727),(1591,12544182333624451047449),(1592,13134550210374361784393),(1593,119302783664152),(1594,58337386136381010359820311),(1595,767558491468895913001336619015),(1596,252559716987521837668862312452),(1598,92363339276341),(1599,126035018231862663072858167),(1600,1148538315999994054),(1601,1076486768202145926),(1602,140203236270263),(1603,557139212270719285252192338054),(1604,1035950524204638342),(1605,8302034753247350333593),(1606,869283249036984348),(1607,2150145887743171664255145149112326),(1609,1148544361770180776),(1610,1148537216421077175),(1611,2576138397908276708162469263695894),(1613,756660267634958376),(1614,1044958273215201432),(1615,2231322579063310946033274303594518),(1616,981897982156128310),(1617,103669742931986839857840166),(1618,8523359642337515217047),(1619,255046176716743414041964478484),(1620,85839452097665674579779604),(1621,8302034753247350628509),(1622,1062977070509400240),(1623,58337681383405519059042461),(1624,8560262142083443753095),(1625,1032478869355378394698168442901),(1626,12580949705037439189012),(1627,1013431976714756297),(1628,1035947774888738918),(1629,93090424327065744601137181),(1631,119860593524820),(1634,732891938021772502625274855441),(1635,118761685901462),(1636,1013416029299327124),(1637,19607898005298982870083118720111263764),(1638,2474746155116483258299711521964052),(1639,123709487833238),(1641,11437553313092724842521),(1642,140202632405191),(1643,7563957791726800871560),(1644,1035883992945336357),(1645,128452205653178585480462344),(1646,126035018231857714196570165),(1647,591805464962424588981524570308),(1648,9408852906269245431953),(1649,122060287959175),(1650,59489605696771159777096836939048624165),(1651,11363577191111229612057),(1652,1040449724912943272),(1654,100062068449334),(1655,2089191),(1656,84629862177234599719125012),(1657,2150158272886700134584118252052486),(1658,693273021061361875310730199057),(1659,8560113505701809455273),(1660,11363487116369903132692),(1661,1022566885453503855081363529753),(1662,9408852908468806017232),(1663,419244492735331102007930362238493387800582),(1664,10367340416192292880404),(1666,19608222563472465505014597166687494185),(1667,37389000046416526616933387022979244052),(1668,1044958822098403437),(1669,1769641),(1670,255046176938117856474140295190),(1671,1761481),(1672,127006345191593),(1673,107598235323386772274618404),(1674,1008926177124515936),(1677,693273020434010430175254290440),(1678,1148524020133863584),(1680,140200686051478),(1681,93997782927703351824654358),(1682,999917878961954963),(1683,93091014604860055328464916),(1684,31133566511758590756855830),(1685,900812290423848985),(1686,85765463941141),(1687,8302025743298779947161),(1688,17281748958198159534392938140816015377),(1689,9408852823246385897524),(1690,1013430876397346969),(1691,11437373172956055117849),(1692,103367843446410118131081241),(1693,869283245211238428),(1694,119860593524788),(1695,1013429226996031622),(1696,9408708775685389566112),(1697,1785067463615099645098992668409875),(1698,732891939054749636707565772808),(1699,11363446580124630491177),(1701,69519950026403262925840521),(1702,819738700769837077),(1703,1008889885857849365),(1704,2150190453584401461496005454520324),(1705,107598198429891477224464425),(1706,846786653429897554816993058823),(1707,13134550211474074664996),(1708,140202833535135),(1709,85772108210197),(1710,684602124646391829),(1711,103366404595866019775832071),(1712,139653009899585),(1713,1013416031312691357),(1714,1013398437112578076),(1715,887295447986708612),(1716,1013416030842953887),(1717,99139628415845147576139784),(1718,9408663684156731105303),(1719,869299743725289634),(1720,10847144917140509089798),(1721,7121289982101438062745),(1722,240186060320548831461755764756),(1723,4807188598122610153037415387267080),(1724,15089819494548301324294),(1725,583944149899419076058556067327289436848148),(1726,378854991757508693059210297365),(1727,869287647687991453),(1728,102762421305909871135760404),(1729,693273021061361875310730182673),(1730,3969848465594639959279380343780892915039281188),(1731,9372022476213258363054),(1732,1013396238090027156),(1733,8302007711304795758740),(1735,3991994021428548795083833469492981830307168260),(1736,125732122559045669837373448),(1737,8458014895210186461862673401413637),(1738,15101141161),(1739,17113595956),(1741,7121267467951591891089),(1742,693273020766173422891324063764),(1743,77077581158981454863286429),(1744,93089354384380972715114501),(1745,846786653761943454492976930847),(1746,31133049917339089525612569),(1747,1013430876934242449),(1748,3467926509262997984477803574276673743448358932),(1749,1785000614852978234564148115718164),(1750,1148518521837502626),(1751,2150158272886700134584116373004294),(1752,1008889885388103765),(1753,1008916273667170389),(1754,6198808653876867432469),(1755,1035927981732978822),(1756,9408708725652643831860),(1757,311992928795602618697113722910),(1758,8302034753246813479069),(1759,17281748995341499459411999600389816328),(1760,900805693085909013),(1761,15100879001),(1762,124825944802264998271033414),(1764,11400484201054459043869),(1766,1144000075715485717),(1767,8486204891529061244949),(1768,105563317854232),(1769,109964048719944),(1770,702616523155873813),(1771,57731273269300),(1772,15053466460350761779266),(1773,12282257558),(1774,1067480666848174246),(1775,648546935858503705),(1776,8191345273908451557523),(1777,93091014622876103441031209),(1779,8486403073003550941265),(1780,5679314875989667099701046549880849),(1781,92362802389045),(1782,711652309847171095),(1783,1785000614852978234564148115701768),(1784,9371765728147973546037),(1786,13171245515396144726036),(1787,5679292592766212039651323606720537),(1788,108202661339699891323461673),(1789,13134536697924534214661),(1790,1022593784606455670780904267849),(1791,76775497444674020832575662),(1792,13135149190224514719780),(1793,106115624206369),(1794,103366958029716727928135687),(1795,92369177747511),(1796,8302034753246813462673),(1798,14623232161494616399212299771600601093),(1799,2048766032816022954160487756275732),(1800,69521425955105635424600263),(1801,93393246203896495031787540),(1802,900799095948648457),(1803,15620214017937585642841472216462499865),(1804,107598382910852910686052425),(1805,7379454317793766481929),(1806,84628054252200188107210757),(1808,7416370328337436999816),(1809,7121294488449843888156),(1811,15033073729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569932 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14d4671811f102d 0x2e7c2ba80950ac2 0x1f6c49387450afa 0x23e449285d9183a) (w 0x1842fd40959b86 0x1d1617982b08aeb 0x31723c7c6a315e9 0x13a469e48178416)) (q (w 0x164c69e484b89be 0x2ebc0ba85f092bf 0x16d44254175953a 0x222a52fc5f10bee) (w 0x16d44af46258c4a 0x83c54e817514be 0x14c46718c8282eb 0x154c5c985bd19de))) (q (q (w 0xf5414688aa92bf 0x13d408d4a5f874e 0x7340f088ab108a 0x356c030854d12ee) (w 0x1e9c56d888b0c4a 0x191c0ba8c1d11f2 0x25443485d90462 0x154c35a891f0aa6)) (q (w 0x16346b1888a82eb 0x24746d28463122a 0x233447c87a71716 0x249448f809510d2) (w 0x274319891c8c4b 0x249448f89291b2a 0x2a9e6b18914953f 0x24844938a9f0c49)))) (q (q (q (w 0x163448d462582ea 0x24546b1888b123e 0x1e9c492891d1b4a 0x2334324864711f2) (w 0x1d12556c09510d2 0xe0c347868d05a2 0x2d9e6ca87a68e8b 0x24a42a986cb1241)) (q (w 0x2e3e0ca86248d97 0x24846778a9f124d 0x377a54fcb8f0aa6 0x1d140a88b9389ea) (w 0x1f8446383f908a2 0x22ac39889d30406 0x2b3c2d887cb0f82 0x11dc4458af7177e))) (q (q (w 0x1aa44fb8915021a 0xc7c54f892d0c4a 0x248448f863109f2 0x2e3c29d85530d96) (w 0x23343d3809510d2 0x1b9c49144518892 0x2bd254fc4510d97 0x200452e86190d2a)) (q (w 0x3864381823f0ff6 0x1a3c333865d1bba 0x1c0e2fc86330d1a 0x1f9422f814d0bc1) (w 0x2f5422f414d8f56 0x289c4b78149028e 0x21a438184cf029a 0x27456d89210ab6))))) (q (q (q (q (w 0x249c48f86330b06 0xc7c6858cef0a76 0x248c22489290c92 0x99a0a3c92508a2) (w 0x367c13b803d182a 0x192418f87390522 0x216c13d82271116 0x18cc30888cd144e)) (q (w 0x2b6c2a48583124a 0x89c689414d8892 0x1ce4381c81104ef 0x5244b787c7171f) (w 0x5343d5845f0096 0x17e431981470b2e 0x248c2a48583124a 0x5262248adb08a2))) (q (q (w 0x14c436e8ce30c41 0x524434855b0d6a 0x1124494809d1242 0x249431981470b2e) (w 0x51c2ee891f1b2e 0x11444918a9f125a 0x19e401c80ac828f 0xb3c34580c50192)) (q (w 0xfe416583d305a2 0xc8c1088a4507f6 0x53660588a28293 0xf3c2eecd9b07ea) (w 0xc8c0a48e07122a 0x233426784d7108a 0x188667784511246 0xf3c67783230bb9)))) (q (q (q (w 0x2f1433d8b3e8bbb 0x33bc1fa814d119a 0xc3c4514a9f879e 0x2a7e48a83cf153e) (w 0xe7a59fccef1c0e 0x524403884515ce 0x2334333868111d2 0x1784555839e900f)) (q (w 0x222c27681d3108a 0xf4c33185df0d16 0x1b7c2cb88dd0596 0x22ac34188070dba) (w 0x1ad450989f3122a 0x2b6c23189210ab6 0x2cfc48f8a990b06 0x249431689270c42))) (q (q (w 0x248c22488cd19de 0x248c57988f908a2 0x2fca0a3c14708a2 0x1b2a228c5a10a7a) (w 0x18860a3891d16ce 0x7dc61983870ba9 0x1b841fb83f50cf2 0x105c6d743878dbe)) (q (w 0x142c2f084b30136 0x1d1c51387e30366 0x159c3eb87cf13a6 0x115c69e8bbb1632) (w 0x30cc4558b6906a2 0xf241ea82cb079e 0x21140f58387074e 0x23344948919102e)))))) (q (q (q (q (q (w 0xe1e49084f91246 0x12ce0868d6d1229 0xe1c5e2830f1b3d 0x36e435684b3177e) (w 0x14ec2ab85831242 0x21a448f8925124e 0x26243238cef146e 0x2d9c4918621125a)) (q (w 0xfa44668147123a 0xf4c33d86de828f 0x2b6c32383868bab 0x249449185830a16) (w 0x23342ea8bc509f2 0x2c643e78a27171a 0xfa443484b3123e 0xfcc42243879242))) (q (q (w 0x315447c8b971156 0x1cc41c385b3041e 0x247c0a38b190fae 0x2e3446685d5178a) (w 0xfa449088690966 0x12ce3568d96870f 0x248c1e48c331761 0xe1c2cb8db90dc2)) (q (w 0x233449085d50966 0xfdc1e48c32870f 0x2f141c382070bbe 0x24921c3c8cd0baa) (w 0x199c339892711d2 0x1ca41d38a6b0dbe 0x41402d8a671892 0x7dc10588ab108a)))) (q (q (q (w 0x295449181470396 0x19ec29344b3870e 0x18462483a70dbe 0x295449181d9028e) (w 0xe1c50b88ab020a 0x23a2293c4b3119a 0x27645358a5f0f8a 0x3246b384748c43)) (q (w 0x12c19184f3011a 0x1ca45338157108a 0x33bc49389250c42 0x149c48e86470aae) (w 0x248c0ec81470966 0x285c455810514aa 0x127c46e44b3870e 0x19cc6218c3d0c76))) (q (q (w 0x152c48f4527919a 0x249c12384b28c43 0x295449186210a4e 0x149c1348a9f070e) (w 0x135c61a44b3870e 0x18cc422891500ba 0x247456d8817182a 0x155c6cf8925123e)) (q (w 0x23e4685831f0c92 0x51c0ec86210966 0x285c4558a551246 0xe1c2938927119a) (w 0x18864b185de8967 0x1b2e10386b50d06 0x233425988690ab6 0x81c3104387870e))))) (q (q (q (q (w 0x18862ab8a208967 0x17ec3e3804b171d 0x17e4319886904f6 0x149c68589270ab6) (w 0x1884492891d15b6 0x29544918589028e 0x17ee48f83871116 0x13b434088dd0db9)) (q (w 0x30020a4c8cd0292 0x1ecc36f86a30f1a 0x17c5188807092a 0x1abc0a4884509ae) (w 0x284c35a8915048e 0x2b6c2ba88690ab6 0x149c49389250c5a 0xe1c4458589028e))) (q (q (w 0x152422485fb11f2 0x52652a8923123e 0x5260a48d0f1239 0x27449286331b2d) (w 0x33bc5ce44959252 0x163448e849511f2 0x248448f83871116 0x113c48a44ed8292)) (q (w 0x156407d810d020e 0x248c4348d5b03ca 0x247c276855d0ac6 0xe1c44586d5028e) (w 0x247a227c1491242 0x342c49288f91236 0xe1c44585890d6a 0xe1e0a48921089e)))) (q (q (q (w 0xe1c4918aad0d69 0x5244908cef124e 0xe1e5798149889e 0x27dc227cdd7124d) (w 0xe8c33b8aa289db 0xc3c5e24527978a 0x2bc40fb857597ce 0x2f7c186825e8bf7)) (q (w 0x27ac137891c861b 0x2efc2be859315ea 0x13e44348b6d124a 0x2e344e387cf144e) (w 0x18b648f80950a2e 0x24745678af11115 0x1f3c513862d0aba 0x1aa443488cd138e))) (q (q (w 0x247c04a8517171a 0xe1c4918149125a 0x1e0c48a462d833a 0x254434862d021a) (w 0x2a9a316c3871246 0x1a061c38923119a 0x1b6c11f86670c55 0x20dc34083bf0de2)) (q (w 0x271c3eb8ac10f1a 0x22ac54b81071116 0x21a435b81470c5a 0x25428b8b8d0d52) (w 0x24b4312863b123e 0x18ae1c389230292 0x2f9a316c6751a79 0x5544558d5b178a))))))) (q (q (q (q (q (q (w 0x271c3eb873107e6 0x2e343548147021a 0x2334187891f0a2e 0x21a4191884500b6) (w 0x23e41c38923012a 0x524496862b063e 0xd6c07d8bbe87e7 0xfcc48a8681078a)) (q (w 0x21a4466862b1866 0xe1c49186a9012a 0x22aa1f9c149125a 0x83c101888b152e) (w 0x21a40a3891f07e6 0x24b41c38923012a 0x5d449143f38292 0x18b45714175870e))) (q (q (w 0x5546ad8baf0b22 0x1cc4593845b0a36 0x133c3e587c70be6 0x13e42cb850315ea) (w 0x21a403089250c72 0x1bf42168d788a37 0x222c23d86810e0a 0x18428d858d0b16)) (q (w 0x51c49489190c72 0x2e342d685a910d2 0x249427c891d012a 0x22ac101826f15b6) (w 0x24841f985970b62 0x189431d891f02ea 0xe1c4918149125a 0x16345c989728a37)))) (q (q (q (w 0x222c57b8745021a 0x1e0c6bf83f9122a 0x146c47c87e1063e 0x21a40a388cd15b6) (w 0x80c1378095171a 0xfcc2cb85b11156 0x18ec48f81751242 0x248c0a4892d0c4a)) (q (w 0x2cc44f84147870e 0x3844640414994b6 0xbd626682f482eb 0xe1e02b804f0ded) (w 0x1a8c27e8757069d 0x13360a3873e87e7 0x1b243d384951839 0x231c48a83e11156))) (q (q (w 0x1cc4491809510d2 0x143c3e089d30f96 0x17ac137449589f2 0x33bc449451b897a) (w 0x2e346ad84950a36 0x15f42c886e1123e 0x2540a38917097a 0x145c49184cd125a)) (q (w 0x22ac1f08914892b 0x34f22f5c107021a 0x127425e8495097e 0x274224ac4cd125a) (w 0x33bc05544bf8976 0x146c48e46258892 0x34f46718c810c4a 0x24b424a8921097e))))) (q (q (q (q (w 0x12f449185e9099a 0x51c48b86ed093a 0xd601a8c76892b 0x17c225ec4f119c1) (w 0xd7224ac5f5092a 0xc8c3dd412f825e 0x84419180c8897f 0x16d42dd8d3c8a37)) (q (w 0x18ae62c845a8c4b 0x2b1a056c2f10159 0x1fb438480ef0f2e 0x229a178c7e5144e) (w 0x4944ff462d81ce 0x12be25684ae8d03 0xb9e1c182c505cd 0x331c29b84670f0d))) (q (q (w 0x1a6273806888cf 0x2262273ce1b02a9 0x1bc6490887701c6 0x316a338c6110ce1) (w 0x1bf632185630ab6 0x1bda382c01d0835 0x107207ec0fd0206 0x1076288850f0926)) (q (w 0x239239fc69f12cd 0x85c270478389f2 0x1e1e0718d1a89c3 0x38223cbc36b1bd1) (w 0x35c41a747bb89ea 0x2de41a447c5869a 0xd2627c810d0a82 0x49a3f0c2c11831)))) (q (q (q (w 0xa8c04b41278256 0x201e1b18910812f 0x1c9a453c36b1b49 0x1ac4061472786c6) (w 0x23361b689428187 0xab205dc3710175 0x18dc58642ad84d2 0x114e2a6845291bb)) (q (w 0x702173c2e70e89 0x15143cb41c186e6 0xb8619382e08e8b 0xd2a3cbc669192d) (w 0xa7c67b434b8d5e 0x24461b58a5a91d3 0xa5a3b3c3650ecd 0xdc416b429786ca))) (q (q (w 0x12be35684ae85af 0x29ba3fac36b0fe9 0x18dc523491b86c6 0x216e208885a9287) (w 0x23ca4b1c6351525 0xc0c69844018802 0x27463578d0491e7 0x350a154c29f0551)) (q (w 0x18dc50049ff81b2 0xd635780349403 0x1692273c14109cd 0x3c470645a58c6a) (w 0x3960728558948f 0xaba2acc1090e15 0x15040a442af80c2 0x86e1b1821a8293)))))) (q (q (q (q (q (w 0xfca385c5411b51 0x31fc4a043f38806 0xa42201c6570caa 0x7e40da4657863e) (w 0x1a7447241b59ab6 0x16442dc8dbc8d3b 0x297e23e859494b7 0x3012537ca7f15c5)) (q (w 0x10240e24a7f987a 0x13a426f8a88838b 0x2a4e2a38d828813 0x5640ab81091af1) (w 0x1bfc6bc83f09533 0xfc654c8057009e 0x2a6619383650675 0x2b6213ecbad04f9))) (q (q (w 0x142c0b9809f0136 0x1d1c51381b10366 0x37c3eb87cf1302 0x45c5f985211312) (w 0x84442a81cb077e 0x226c2c684f91356 0x16c43548207042a 0x27e204dc141062e)) (q (w 0x4a440a409f873a 0x24c03440df823e 0x4a62c88c8a80d3 0x33400e801b12cd) (w 0x91c15f8ab30502 0x6c611785f9064e 0x2c6c27c85411685 0x6ce43981830b1a)))) (q (q (q (w 0x148425a82dd187d 0x274c4638d37069e 0x434358832713b2 0x15fc1238b4e862f) (w 0xd3c46385210b16 0x27644e9850f0186 0x13e43958729144e 0xc9c08686b10a82)) (q (w 0x26d45f2474781d6 0x1dfc3cf898314ba 0x9b425a8b07086a 0xd3c4638521048e) (w 0x13e44ae89d913a6 0x15446183270d62 0x4344c3874702aa 0xcba21ac54101d6))) (q (q (w 0x349c20e826d0e16 0x10d43bb87c1160e 0x1d1c461815500aa 0x25744c3832701d6) (w 0x434358854109f2 0x231c5a78520883b 0x247221ac10d0d62 0x239448e441d883a)) (q (w 0x13e446d85b3112a 0x1540748154896b 0x1e7e10188b48e17 0x27e6481836b0839) (w 0x36aa54fc41d12f9 0x24740758393045e 0x25f42a0898303ae 0x240c3d388b5020e))))) (q (q (q (q (w 0x213c0e781b29547 0x252c6b185dd112a 0x41c54f89351546 0x1e9c48188db0282) (w 0x24d254fc97d116a 0x10763d38903083a 0x262c20e8d59153d 0x41c0e681b2883b)) (q (w 0x6ec5fb41b38282 0xc743074a9f8b7e 0xd343a1833a8c1f 0x12142ca4743864e) (w 0x17c424e85f49547 0x13e45078abe893b 0x2a9e7088530941f 0x2e8409d823b1a21))) (q (q (w 0x154c0ca423b800a 0x13e429f8d809557 0x2b6e0758d80955b 0x2a2a579c6391a89) (w 0x297c2eb41238246 0x158432c85f70aee 0x175e34f8b7a8aef 0x297e23684a10935)) (q (w 0x292c69380e705c1 0x1e244028b330f0a 0x27f258dc34f161b 0x279c22949fd8a8e) (w 0x23724f3c4f9157e 0x2b62595c4f91656 0x2d02598c5a90b5a 0x2ec70787cb0d42)))) (q (q (q (w 0x2ee2a680eb045e 0x2cfe51389cb176d 0x295a5a0c5410d91 0x12f25a7ca510d42) (w 0x4cc51944bd8aba 0x91c35782889467 0x96c32284428513 0xac161823c96cf)) (q (w 0xae18f827f0cae 0x161213fc0911c41 0x9b458345858ce6 0x1f5c398870902aa) (w 0x43407589c713ca 0x195e19386b109f2 0x2d0a339c4190199 0x172c3704b6d86e2))) (q (q (w 0x3ac0838a2e8b97 0x42c0268c5296f3 0x13f456c4b7b8492 0x2e3e28a850f09f6) (w 0x3bc1938deb12c5 0x15fc2c582fc9727 0x9a456880ba972b 0x2e7634f8af4972f)) (q (w 0x29e25cfcb971241 0x12a43324ba189de 0x11145da42d385a6 0x171445544a99a7a) (w 0x12560e581d7092a 0x24b22f5c5eb0dc5 0x51c48b86e919de 0x247c04e844f0dc7)))))))) (q (q (q (q (q (q (q (w 0x12c438444f9252 0x34cc1a48c49084a 0x113c48e855d092a 0x1ac40868b1f123e) (w 0x2e343768923122a 0x51c48b86e9125a 0x249a1a4c5170282 0x23e460e8cef114e)) (q (w 0x1bb4374892d0692 0xd2648a8147122e 0x27644e98b530699 0x2545c648718d62) (w 0x10ac60e4b538a2e 0xfba5c6cd970bb2 0xcb453983950602 0x88c06d870d069a))) (q (q (w 0x2ce40ab8e1d1a66 0x113c48e855d092a 0x1b8c493824d0496 0xd243cc878d0e62) (w 0x24b45c688c70fae 0x2c7c08686b1099a 0x245c48c8929122a 0x2d4c04a8869028e)) (q (w 0x93648f84f904d2 0x9346ca84ed1839 0x1764494891f013a 0x26453d424d8a2e) (w 0x2bdc0da88ab13d6 0x70461080b701f6 0xc0c398871f1652 0x306c42287b303d2)))) (q (q (q (w 0x133c27a84e91096 0x1124449886900c2 0x28a04cc9270c6e 0xa0c11c8243057a) (w 0x28e3b1871f050a 0x24b433c85eb157d 0x23746068ad90b52 0x1c5405187b30fae)) (q (w 0x36c11186f70ea2 0x18448c892901d2 0x12ac31b8b7b09f2 0x28c5a281588147) (w 0x17cc69e857d08c6 0x13e403081f914b6 0x2b3a051c9eb1156 0x21a44458d5b0db2))) (q (q (w 0x2ebc2e2848081b7 0x249c45581f90146 0x7a406d83030132 0x21a40308147122e) (w 0x2d4c12687a711f2 0x2cdc61040a3812a 0x133449640db820e 0x13e406d88ab0b8a)) (q (w 0x112444989270d5a 0x21a40308147122e 0x2d4c12687a711f2 0x118c49240e9812a) (w 0x80407485f30afa 0x36c45580a3108a 0x245c48f84f90132 0x1843d38b53028e))))) (q (q (q (q (w 0x93447c809510d2 0x249c35684491126 0x2fa204acbff0dc6 0x19e436e409983f2) (w 0x164469e84cd125a 0x24842a986250bde 0x2a8c2f740a3812a 0x25449085530c4a)) (q (w 0x2f3425440a38146 0x24842a98d3d0f22 0x28c5c580db812a 0x2a9c2de84808147) (w 0x154c0a38917179a 0x28c23e80951242 0x137c06d40959716 0x25604a84ef09d2))) (q (q (w 0x245c04a86ed1245 0x2445ad4095828e 0xc8c2798b748147 0xf601e826681b7) (w 0x10a02bc05708bd 0x1d8c13e4043898e 0x2fd2074c2410f1a 0xa3445c41478b82)) (q (w 0x29fa0e0c3a707aa 0x702111c4ef0c7a 0xf3c49c805b189e 0x8e65cf898c8383) (w 0x22d2126c6e7136d 0xf3c311427d9312 0xe046e08a02851b 0x348215ec56311b6)))) (q (q (q (w 0xf3c53b89c701f6 0x1f044e986e716ca 0x13e429d82bd0a1e 0x280c5028a530b06) (w 0x2fc43338288857b 0x33bc259898505ee 0x2bc2180c98311b6 0x2d7c45a83038aea)) (q (w 0x2254103830116ca 0x5045f68deb11ca 0x294c27c88db0a76 0xc0619385631406) (w 0x29146e083ad04f9 0xc7c3738b650966 0x236c29d80950602 0x280c50285830ac6))) (q (q (w 0x2612180ca530d62 0x1aa43568b6519de 0x294c1808935057a 0x22442742bd8ac6) (w 0x3ec3bd83a709ea 0x130c1a084a70aee 0x1b9c4c080b9042a 0x9f427c85b113c6)) (q (w 0xe74091897f045e 0x284c48e86b70b1a 0xe045b288951b82 0x50405f808f051a) (w 0x240c5e1898711b6 0xaf435a89830c92 0xbdc36181b08113 0x3b444a427d939a)))))) (q (q (q (q (q (w 0xfec1d382071576 0xbdc0d8838907ea 0x91c35789cd1bd6 0x2f0c4c280951206) (w 0x1ad44c186490c62 0xcfc3c080cc81db 0x22546e0839d1726 0x12cc4be8327045e)) (q (w 0x3b45b28683123a 0x240c4c18089126a 0x2f0c35a89850c92 0x2264c482bd11b6) (w 0xc9c693867312c5 0xaf602d830681db 0xd94358810d0e85 0xd262c1850e8603))) (q (q (w 0x2a3439c82eb1455 0xfec1c182e708d2 0xc7c4768a2107f2 0x7ac4e242eb8c8e) (w 0x22e44c68939134a 0x76446b439590a6 0xe5437388c5147a 0x35bc16583d10b4e)) (q (w 0x301c4cc43ad8712 0x6741ea8a8f134a 0x277c45b43d1874e 0xd4431f85a3151e) (w 0x4140e0444f874e 0x22e449c899f0de2 0xf3c2278853120e 0x77456885a719de)))) (q (q (q (w 0x160c17885e08383 0x2a3a178c98d1132 0xe9c07588d7052e 0x22dc70b88968903) (w 0x7740e082f10902 0xeb41d186e707a2 0xe2417384cf09e6 0x2b4432383f907f6)) (q (w 0x70651b855705d6 0x7ac07585830a49 0x2de2178cc29147a 0x22b449b83ad83b2) (w 0x21443fa890487a3 0x1e2c5608b19116e 0xf4467d8d370e52 0xd442d382f10d52))) (q (q (w 0xf141e483c7072a 0x24da178cad1074e 0x228c4c986670512 0x241467786df1322) (w 0x3b44ce42899332 0x143c56b87af120e 0x2b4454c877f14ba 0x2b5a1cac58301d6)) (q (w 0x2d447d83c798be 0x33bc45183951272 0x2d6075830f15a2 0x269461483c71225) (w 0x1b9c14480eb016a 0xc6417883f70712 0xbdc1878c330646 0x155c1758ad10382))))) (q (q (q (q (w 0x1ec446840b5946e 0x1f2c3c687090602 0x237c47180eb15ae 0x2d651b8557016a) (w 0x14844cb81a31b75 0x34dc1cd8451069e 0xc9c54c810d0d62 0x1cc43c684f90b06)) (q (w 0x1f044e987cb0e12 0x2c6a0d1c0eb15ae 0xde415e41c1848e 0xa0432882b90e4e) (w 0x273415f8b0d0362 0x1a9c1178635100e 0x3b2144c247064e 0x26644a289b701d6))) (q (q (w 0xc9c58681968573 0xbc63518348857b 0x27643af839b186d 0x106439587291496) (w 0x1e8c1dd83b709fa 0x41455a8b4312e6 0x160c075832703b2 0x25404480b486f3)) (q (w 0x1b9c50b898a816b 0xd941bc88b5072b 0x262a1e3c98712ba 0xf4668e83c98dce) (w 0xf4449a83c70ea9 0x260c2ec8649193a 0x3b43aa43c792fa 0xf3c45143d181d6)))) (q (q (q (w 0x2724373898b19de 0x240c56883d1126a 0xf1e4be8983078e 0xf4604f87790f0d) (w 0x25404480b5078d 0xf1e3238aa0816b 0x2d605a854b12fa 0x21ca228c08910f6)) (q (w 0x3a43da4481946e 0x45c15283c30d8e 0x1984078834f019a 0x201c0768c4d13a2) (w 0x8bc12385f90c6a 0xf0e358832709f2 0xfa41e18cef10f9 0x220c175886710fe))) (q (q (w 0x32141e7814c892b 0x129e5658b6b029b 0x129c4358deb0929 0x1b9c17588651106) (w 0x21d4240855710ee 0x22405a887308a2 0x281c51b40b5812a 0xfc498445190e6)) (q (w 0x125627789c31912 0x244c4d285410cad 0xd9424a8cef1332 0x17dc52f826f0b2e) (w 0x26f2254c64709de 0x10ec2de89130572 0x9bc2fb8a5f0952 0x191c1b2834309de))))))) (q (q (q (q (q (q (w 0x26a407689a68573 0x263c4848cef01d6 0xbac1b282b9135e 0x12c13f88548573) (w 0x232c0aa88bb03aa 0x1d1c44d8a15183e 0x13e432b88e50b2e 0x24244cd80eb021a)) (q (w 0x239c4d589af131e 0xae429d855d0aae 0x9fe193836505d6 0x154c4bf84b50839) (w 0x240a15cc98b0a76 0x26144c180ed1a16 0x262c07582b919de 0xd9413f897d1302))) (q (q (w 0x25405a832708a2 0x34740a6427f8112 0x262c49a8acb16d6 0x288c253414d91b6) (w 0x297a15cc2eb079e 0x88c2fb85bd092a 0x23445e384ef04de 0x9be32382b91276)) (q (w 0x5341378b8b135d 0x2cd20a6c0b504fe 0x2b2c27c889b1b92 0x263c484822f1336) (w 0x269c29d855711ce 0x2b4432386b51716 0x2e2c49d426f85d6 0x2d4044845104de)))) (q (q (q (w 0x15045f9427f812a 0x33a44d442b981d6 0x2b441f489a70512 0x2c344d3441d9212) (w 0xc9c5688247069e 0x349a24ac10d1212 0x13e42a0842501f2 0x263c4d3826301d6)) (q (w 0x266c24a89a907ce 0xc9c5688647083a 0x1bca07cc9090d56 0x2343a488150196) (w 0x7c419184f301b6 0x230c0aa805b10aa 0x1d1c44d870b1196 0x3ac27c88bb11ca))) (q (q (w 0x266c4c7810d1846 0x242407c853b0aae 0x9fc1938b8b1356 0xbac568826f087e) (w 0x25405a845107d2 0x2252046c14d0112 0x308c47288b50606 0x154c4be897f09f2)) (q (w 0xc9c1b288db0a76 0x342c4fc897c8197 0x2340a689810196 0x25404480b508a2) (w 0x53c0f0889481b7 0x3ec427897b17f6 0x2a7c66784f518ca 0x1cbc66988b50236))))) (q (q (q (q (w 0x349c3bb877f13b2 0x25fc0758a9d1306 0x342c48180db12fa 0x11441b283270196) (w 0x26040a68089012a 0x1b6a065c0b5011a 0x5cc55387690b2e 0x62454e849902e2)) (q (w 0x1cec4bf818d1472 0x6cc0e6882f1022 0x22d43bb877d0efe 0xf343538b350566) (w 0x261411783a71ade 0x2f0c4818ad11146 0xe244c1895d1a16 0x38c35b8b6b1816))) (q (q (w 0x236c56588950b1a 0x8bc59a40db92fa 0x1a2207cc90315a2 0x19244fb868f0d22) (w 0x197438480f9063e 0x13e46048af90f96 0x36c29d855312fe 0x2254605897d0d6e)) (q (w 0x24d45658b6b1306 0x23446d89810196 0x2d4228814d0daa 0xae2046c089012a) (w 0x25fc4c585b1020e 0x80c1188b99116a 0x25f432486b50bce 0x1b9c64a898a816b)))) (q (q (q (w 0x163405a8981193a 0xe7454c893512fa 0x2d607186490d6a 0x8c445a83951301) (w 0x1d9c0a9897f020a 0x1dfc39780e306ca 0x32e32486b50a76 0x19743018c630d11)) (q (w 0x8fc34a869b0da6 0xac2c685151736 0x24d45b3897d130a 0x2974416839d0196) (w 0x1ddc3bf870914d6 0x14ec18f81cb016a 0x260c07186490d6a 0x27141768984816b))) (q (q (w 0x261c4ae836506f2 0x2f1460a83c88197 0x260c065893511d2 0x14ec18f88db12fa) (w 0x22d432489810d6a 0x2d444a820f03ee 0x6cc3cf40b58396 0x32e4be897f0aca)) (q (w 0x3b457785dd109d 0x1cbc4c288f51562 0x1df43bf8cef1022 0x260c37380f91316) (w 0x236c06585531302 0x14ec05a8ad11206 0x349a065c97d01d6 0x260c5258a2705e2)))))) (q (q (q (q (q (w 0x26044278ab10e56 0x32c44a820f0416 0x240c29d897d01d6 0x53a065c0b515a2) (w 0x2ccc39782810fb2 0x25ec07c877d0efe 0x72c1078217112a 0x36e481822f15a2)) (q (w 0x26043738c931315 0x3ac076893501b6 0x2614318898312fa 0x240c0658bc30d6a) (w 0x22404680b515a2 0x23ec0d18904816b 0x32e5688909120e 0xd4455881ff108d))) (q (q (w 0x13e43e58b6d0e62 0x3ac0d1858315ae 0x251206dc1cb07d2 0x100c69d87470b62) (w 0x54c5b6872b0b1a 0x3ac27c8541145e 0xa5a07ccc750396 0x22dc071839d077e)) (q (w 0x26641078203112e 0x3e607c898f126e 0x23407c80db15d9 0x46e373899a81f3) (w 0x53666988b90406 0x267c0a68cef1349 0x3ac3bb80ed13b2 0x26744c683271646)))) (q (q (q (w 0x53656889390872 0x13e446589970e8d 0x263a0d9c6b1064e 0x264c4cc82230b0a) (w 0x1ca20ffc64711be 0x21420d9c8cb0366 0x83c105898f0e8a 0x1ca43bb809f112e)) (q (w 0xf1c07c4223864e 0xd3c12381ff0daa 0x1ac40d9822313b2 0x2b440e58327021a) (w 0x3e604680b5029a 0x83c0ffc58d1119 0x36c63a893b16da 0x24dc07584f90a82))) (q (q (w 0x2b440e5814d01f2 0x36e05a8d0f011a 0x32c472820f1111 0xfa448384f90a82) (w 0x23ec193890515a2 0x23405a80db1a1e 0x41c54588a88197 0x3ac27c8d7501f6)) (q (w 0x2b444828909120e 0x2a2c37388c481b7 0x35d407d81071ada 0x39207cc4f907d2) (w 0x22ec69d8a8b01f6 0x2e644d7414d8396 0x349c4f685970b62 0x1cac3948a4b13a6))))) (q (q (q (q (w 0x269c0a6810702a6 0x3e607581cb01f2 0x35d439586a31459 0x26920a6c0eb0f46) (w 0xd6c1e782238dce 0x266c0a680fb04df 0x2b440e580f90872 0x3ec08380dc81f3)) (q (w 0x7dc5cc88c481bb 0x225c2cb85a10b46 0x274c6938b3513da 0x54c39587291496) (w 0x1c1a13fc22f0396 0xe2457683cf190a 0x292c4e989ed054a 0x168c533872b0e52))) (q (q (w 0x7dc10588b710a2 0x37413f80e3112e 0x3e44c8898d131e 0x2e2c29d855701b6) (w 0x191c0e580cb0d6a 0x32e04680b515a2 0x31d44c7836501c9 0x1b9c0e585ff1336)) (q (w 0x27140fb88b881b7 0x72c49c898d1132 0x68c4e28d3a81bb 0x14741b281cb07d2) (w 0x39437385fe81cb 0x1ce206dc0db01ba 0x1f5c161873119e2 0x16c46578a591ade)))) (q (q (q (w 0x26a469d889b020e 0x23b40e580eb0dce 0x365428e802b0daa 0x46c3238a210a76) (w 0x1a22015c6211b2a 0x1992072c68f1b0e 0x1394234867f106a 0x183c1e6821881f3)) (q (w 0x199416882c307ea 0x3e4346867d08fa 0x3654015818301ca 0xc7c47486d51442) (w 0x365406d86450c8e 0x288429d8621063e 0x1bc11e87388057 0x22401540db8006))) (q (q (w 0xae05a80cb011a 0x2a3c025810702a1 0xb4416183f50e72 0x1a3433e847d0cca) (w 0x23a45b380e501f2 0x1f2c39888cb128a 0x26644d780eb15ae 0x14ec18f8d95134a)) (q (w 0x39631086471442 0x2f141ad81b70431 0x99c60a83cf1732 0x1be6ca807d00de) (w 0x36c64484a308dd 0x1ce41668c1f0cca 0x377434682ef00de 0x191c476831f01f2))))))))) (q (q (q (q (q (q (q (q (w 0x1be6778a210c42 0x13745e285cb0431 0x13cc165823d07ea 0x160c2278bba81b7) (w 0xe9c07589df0bfe 0x178207cc3510c7e 0x1f8c02980d30b0e 0x1b346248ae513fe)) (q (w 0x24dc42885a306ca 0x22dc4ca898f1326 0x14e1d3835101f2 0x266c4cf836506f1) (w 0x24e44d0899d131a 0x3c2b380531172 0xfd421f826707aa 0x89c06d82c9182a))) (q (q (w 0x19ec5468739047e 0x133c27984e508d2 0x115c037868f0d12 0x14ec01580e519de) (w 0xc7c47686211442 0x2d432380cb1b2a 0xae04681cb0112 0x45c2d18d2306a5)) (q (w 0xe9c1ea832710c2 0xb2460a83f510d6 0x2a3439c823f01b6 0x1a2435684690cf6) (w 0x33bc037887d0d1e 0x21e418f864710ca 0x188443b88751b2a 0x21e45668a210a76)))) (q (q (q (w 0x37ac1e140539b2a 0x1bc649886a80df 0x220c677887b10fa 0x155c50388770dce) (w 0x21fc1f48a3710ea 0x21e205ac86710e6 0x14c05a40cb8dce 0x224046802b10e6)) (q (w 0x1abc0e0402b812a 0x14d2029c32706ca 0x34b404a408d8b8e 0x36e2da8cb6816b) (w 0x37fa072c63d0f41 0x35bc1e58c330cc6 0x225a07cc47d078a 0x36aa08dc5830b12))) (q (q (w 0x39c32741b7816a 0x7de55c85148383 0x2b5a10cc08f10e9 0x1a7213fc54501d6) (w 0xace48288890a82 0x25f2175c4c51a7d 0x2ec4446403b8076 0x13ac2fb42ed95f2)) (q (w 0x251450a88ac85e3 0xd4e2cb85a10b46 0x254c4a68b971295 0x15245ce8d12872b) (w 0x29743be88110b06 0x2e5c44e43c38efe 0x2c5c69343c5912a 0x383c34f8b4e8793))))) (q (q (q (q (w 0xc36105830c8797 0x266c1f3c4f91825 0x21e41c0855b1136 0xac29d898f172e) (w 0x254220ec8e71786 0x24ec20e844f8ade 0xc7c5b3441d934e 0x24242b789511786)) (q (w 0x25449d863b083a 0x11f426f8ae2883b 0x18ec31484519a7e 0xe5443644579786) (w 0xee01d898c872b 0x11a628f8a0917e5 0x11a44ce8b9f10ed 0xe1437281c70b2e))) (q (q (w 0xfe416283a50646 0xe54015820307ee 0x2e2c04a8d5b0dd2 0x358c3748394838f) (w 0x115c33a803b038e 0x154c09b844306aa 0x1f6c5e18b8b0a76 0xc003800501f6)) (q (w 0x21da09bc63b012a 0x71e4ce897f172e 0x22162c2eb08a1 0x2182175c5930b22) (w 0xd5645e88b5172e 0x20443bf85d71591 0xe7407787d10682 0x1ad21c2c58d045e)))) (q (q (q (w 0x18ec09b8263058a 0x23f209bc2690006 0x19740f1868f0646 0x17cc17582b31112) (w 0x2d840e584f50b2e 0x1cc44e9815309ce 0x1aa427c87cb0f82 0x240c48380eb155a)) (q (w 0xec3d3890b10ce 0x14ec2a9867513ee 0x1f6c5e18b8b08ae 0xc07d863b012a) (w 0x1ba44974263826e 0x370c118813a8567 0x1409b826311f6 0x4ee1ec81378006))) (q (q (w 0x96c5e18b8b0885 0x98e31d8cef1226 0x220a09dc13b026e 0x26dc175c98b172e) (w 0x1f6c5c582ea87b3 0x4ec67789b71332 0x1b2209bc137012a 0x256c1c9813b9a02)) (q (w 0x15040758b970056 0x8bc4d28883118a 0x2664543876d0f7e 0x98c67780b9136e) (w 0x244a131c095026e 0x98c28942eb87b2 0x17a46f042638c22 0xb1602382c487b3)))))) (q (q (q (q (q (w 0x98a1ecc4e907b1 0x6e41ec44518566 0xfe440685970d1e 0x97433a82b90cba) (w 0x18bc2c68af9063e 0xb1444688fb0c52 0x2545e18303172e 0x1adc228802b0406)) (q (w 0x24e409c84f90a82 0x2344131813701f6 0x24f420e863b126e 0x107431d8bd110d6) (w 0x374209cc41d0fb6 0x281c609885f1ac6 0x14ec43381b990f6 0xe5447e420389f2))) (q (q (w 0xf144f488bc87b3 0x114607584f9055a 0x11444548a971111 0x1ba41ec802b1ac6) (w 0x11463d38b8b0076 0x29243de82ad0f6d 0x14ec1018451025a 0x80e2a98b8b0076)) (q (w 0x98410181c7120d 0x89401d862f047e 0x2e2c1628553194a 0x4e404a87db1786) (w 0x107431d813704c6 0x2a2c37483d8826f 0x80e5cb88b48273 0x8fc29d813908a1)))) (q (q (q (w 0x11ac17581c70886 0x154c01d8cef1bb6 0x2e2c09b85e31786 0x6e431d841d012a) (w 0xbac29d81c709f2 0xec6778ddb08d6 0x2e2c2f18bc30aa6 0x4e620e8137012a)) (q (w 0x1ba44548a8b07b1 0x1f0441786db0b62 0x240c35480eb155a 0x4e448388671216) (w 0x115c1d386b70cce 0x11ac5ee835b05d6 0x33bc5c585530076 0x25409b85e31786))) (q (q (w 0x80c4544137883a 0x29044974139917a 0x4dc224802b19de 0x13d40f088468373) (w 0xfec29382e7111a 0x78646881cb07f2 0x22340b6858d0311 0xaa46508bb10af6)) (q (w 0x137c27485e90bca 0xbb20b6c31f11a2 0x1a3434786770cba 0x1b0c0b6420391a2) (w 0xc7c0f082030bda 0x2ab43e5873d0566 0x8c449c86b709f2 0x2e5c47d8bc30a26))))) (q (q (q (q (w 0x24f430880951a9a 0x6e449a854d0282 0x107431d8137126e 0x18ec20e813713ae) (w 0x184428986e7026f 0xe2c11d823c82db 0x10ec232831514d2 0x2d9c221846b008e)) (q (w 0x96c35a86fd0c5e 0x2e12023c63b02da 0x176464e84490056 0x6e631d813719de) (w 0x26ec4d283e71225 0x2e1401586e7136e 0x14ec0dc8141011e 0x11c0b680950d6a))) (q (q (w 0x5b631d813719de 0x156c57686e705d5 0x25409b86b50aae 0x5b467780470c76) (w 0x18e411783ca808f 0x37c40d141378822 0x5b644183430dda 0x15742b189af012a)) (q (w 0xc020dcc53b008e 0x1d7c1c9895b041e 0x35ec452878b0efe 0x37c408680eb11d6) (w 0xd0c21f85611106 0x78619386b1137e 0x217406a81e71951 0x1d40af807b0fde)))) (q (q (q (w 0xcfc113873902ba 0x177c4528dcd073a 0x2bec04a88f7063e 0x2bd43e587090e7a) (w 0x1bf44db825704ba 0x160c193853b09f2 0x262c04a81e1135e 0x7842b280470372)) (q (w 0x11c0dc898b012a 0xc5a06ac195134a 0x1ca4114858b0afe 0x10fc22989fd0292) (w 0x4342a084f90686 0x13c42fa414981d6 0x5540e5805b10ba 0x262c3a381b30aba))) (q (q (w 0x195c4d785970292 0x150408680eb02da 0x2544d289bf1106 0xd0c06a89130dea) (w 0xc9c57e415d808e 0x14f41a4415f808e 0x29745c4816d89f2 0x2694320815f0efe)) (q (w 0x35448986f5012a 0x57e0ae80470686 0x262c29f8137136d 0x244c37a89a502be) (w 0x11c04a834301aa 0x351c0748b0a82bf 0x2bd41e182ff0f96 0x6561938639045e))))))) (q (q (q (q (q (q (w 0x262c50d8881136e 0x13e435889bf087e 0xd0c06a89130dea 0x57c0238095064e) (w 0x3564d285830a7a 0x1124376802b12b5 0x1f6c4d740d581aa 0x2f0a06ac15d01aa)) (q (w 0x9a406a82eb0ab6 0xa6423883fa82bb 0x2c1c19d82270712 0x25bc3e587310e12) (w 0x156c4418df101d6 0xc7c5e18583136e 0x11c19380d50686 0x244c57d85490c86))) (q (q (w 0x26ba0afc98b02ba 0x574489815f1556 0x18840aec09501aa 0x11c1a18ce901aa) (w 0x3564cc80d502ba 0x57612b83090521 0x10d20afc5471221 0xd9404a41b38062)) (q (w 0x68c04a41b9808e 0x6e42a28047129a 0x388c6a041b98dda 0xaa0f0c1cb03ca) (w 0x6e464e81e78892 0x145c2ec86430282 0x80e67780d48373 0xea408c80210df5)))) (q (q (q (w 0xcbc19c833b071e 0x1e343848abd069e 0xd841938343087e 0x1b9c06a40218d62) (w 0x2e1c4c7811999de 0x266a11dc8750c86 0xcfa11ec877170e 0x1c2450885030bfa)) (q (w 0xa643e587c10096 0xb242c680ef1812 0x149c26782b11136 0x95c17383830712) (w 0x2a0c1fd815b064e 0x2f0c18f80950dfa 0x190c4768b870136 0x1adc02386ab09f2))) (q (q (w 0x96e11d802b0a7e 0x1c245088601067d 0xe7457c87cb0f82 0x13e46ad885f155a) (w 0xc9c23b80950a7e 0x21e418f809502b6 0x23b411d802b04b6 0x1adc02386ab0c86)) (q (w 0x190c08c823d01aa 0x1ba406a415b99de 0x21b412dccef0477 0x56c3218b8704bb) (w 0x33ca0adc15b089e 0x24cc2d585af085a 0xd0c21f826b104e 0x56a130c361064e))))) (q (q (q (q (w 0x46443c415b8232 0x56c5b7815b1556 0x154c43c415b8c86 0x22ea131cbc30ab6) (w 0x26c611889b0606 0x25406a8deb1826 0x2424473804719de 0x266c0ad887909f2)) (q (w 0x269c503853b04c6 0xc0c430426b9786 0x83c67780d51846 0x1e9c04a81371ab6) (w 0x21940ad88670a76 0x281c2b08877008e 0x56e13582631786 0x1dac63489b5171d))) (q (q (w 0x10fc5138cdd080a 0x1f6c43d42638686 0x21d20adc26b02b6 0x18ec135c98f170e) (w 0x97612e815b82b6 0x6ee2b081bb0cb1 0x1e142c5840d0915 0x98627c89ef04c2)) (q (w 0x56c154c6e912a1 0x9743ed8cef01aa 0x10fc1cd8b4c82b7 0x22040ca425d8686) (w 0xd0c21f81371436 0x14f427c86b1064e 0x216c3d541958b06 0x37ac0ca42ad9462)))) (q (q (q (w 0xace3588da2832b 0x240a0adc11902b5 0x43463642c59936 0xb9e1cb88fc8593) (w 0xbc211cc2391339 0x153c4be42eb841a 0x154c4a742ed8a96 0x72c53e42f192a2)) (q (w 0x1d041a683fb0f16 0x155c4c64317874e 0x2ec484432f92fa 0x8d439f8a508693) (w 0x1e2c39781548717 0xe5e03083c8871f 0x27721e4cbd91a4d 0x276c22943cb86ca))) (q (q (w 0x2c2c3ab8a71069e 0xd941938343087e 0x269c1a4898087b3 0x1ba437389508693) (w 0x1c92202c20307cf 0x55469382dd005e 0x1e3439887090912 0x2cec1cd838d0fae)) (q (w 0x13e42a080a50a46 0x263c358810d01d6 0xc9c4cd89ab134e 0x1bb40d1441d86ca) (w 0x10ee015894c8347 0x110e376802b129d 0x113e48280a5120d 0x294428784930869)))))) (q (q (q (q (q (w 0x13e4061856d1356 0xd9419386570346 0x1ddc4e989d901d6 0x10d6583877f14ba) (w 0x10d4221c4431335 0x14ec0ad80470c22 0x112445885570aba 0x1c1221ac095045e)) (q (w 0x9cc30586090cbe 0x2044377834f0f3a 0x1df4026805513b2 0x10fc69383c90eee) (w 0x8bc1b283270686 0x9ce2c38366809b 0x183433083a90875 0x9743ce82730836))) (q (q (w 0x30c1a786fb0dde 0x2764408882d1a6e 0x10fc3bb877d0e12 0x8bc1b283270686) (w 0x1a6c4ca855d131e 0x1a7c280804d01ce 0x10d419786b1021a 0x11c22488b10a76)) (q (w 0x10ea026c15b012a 0xc9c02683390726 0x10d404a822f06ca 0x136023815b0892) (w 0x165c2d08c4301a9 0x14ec1b2832713ca 0x4342ae898f012a 0x11244588435065e)))) (q (q (q (w 0x30e026804702b6 0x274c291879b0a41 0x1ac412e8de30eee 0x1541e44273848a) (w 0x7b421d436781ce 0x30c1b3827311e2 0x263c4ca810d009a 0x18441348435065e)) (q (w 0x56c0238365064e 0x1124458855d0a76 0x2ee4291404d812a 0x8fc458853b0c82) (w 0x11c0ad810d0d62 0x8cc1c687248187 0x1d4c316833d1532 0x1c2469b87c505ba))) (q (q (w 0x184406187d70f1a 0xd941938343087e 0x434358804d012a 0x2412139c04702b6) (w 0x10740d181b98372 0x14ec0ad83650c22 0x25445885570aba 0x1f3a197c047009a)) (q (w 0xdc06182730806 0x11c1a186b1065e 0x155c2ae84428187 0x6ca139c4491162) (w 0x15b420181550b16 0xd941a180eb0a1e 0x6ce513810d0d62 0x6cc0dcc1b9131d))))) (q (q (q (q (w 0x1e143c5872f1582 0xcbc061834f13ca 0x184413986b1021a 0x11c04a8365064e) (w 0x22c42ae853b02b6 0x6e2061c04d0892 0x134061827309f2 0x136458855d02b6)) (q (w 0x68c4d340c39322 0x56c02383650186 0x254458855d0a76 0x22c42ab899d009a) (w 0xac4a5404d809a 0x1b4c37687e100ba 0x1bbc39a871106fe 0x3fc08480190002))) (q (q (w 0x54c5428189020a 0x1cbc39d882d02b2 0xe742c4877f0e12 0xc9c1a1843f013e) (w 0x38c026804706ca 0xbb40ad81e5012a 0x32fa000c15b009a 0x154c5a88a9f09c2)) (q (w 0x263c4c688b710a2 0x333c09c4019929a 0x94413481c70692 0x5e414d837d1576) (w 0x1ccc3a987e10316 0x1e0453886f30e26 0x1a5434d84fb1522 0x642c688e50a2a)))) (q (q (q (w 0x3fc08481cb03c6 0x5540ac80fb020a 0xd0c21f861107a2 0xe74071804d0282) (w 0x1cec397877713b2 0x404f877f14ba 0x11c04a8365064e 0x31e455d401982b6)) (q (w 0x1f8414d837d00b6 0x634389873302f2 0x4240a18a710312 0x38c1a1843f020a) (w 0x1cec3bb89d9073a 0xd94193809f0efe 0x31e4030802a8187 0x122456a802f05ba))) (q (q (w 0x2a440618d9d069e 0x1a6c27d84fd003a 0x163447285150d2a 0x1341a1843f0c22) (w 0x1cbc3bb89d901c6 0xc9c04f877f14ba 0x56c023809506ca 0x1845558904805f)) (q (w 0xbc4c7898d12fa 0x56c000804d0032 0x429d8bc28003 0x6603083c88003) (w 0x6459780d904b9 0xd94193810503b2 0x645258de28033 0x3ec29c40198e56)))))))) (q (q (q (q (q (w 0xc2413a815c805f 0x2782061c29f04ae 0x7644b941398712 0x645aa4143820a) (w 0xc9c08281d906ce 0x12ec544401986ca 0x16fc54f8bf70a66 0x57607d8105117a)) (q (w 0x22f42de8cd301a9 0x2a242c98a9f1956 0x114c39489d90882 0x11c1b280bb02ba) (w 0x154c5fd815b012a 0x110423c40bb841e 0x83c5fd80bb17f2 0xf1444440bb8aa6))) (q (q (w 0x11c1b283490176 0x2540ad802b009a 0x57618e8c568177 0x25dc39586cf0cb5) (w 0x215402e81d502aa 0x20c445d810502ba 0x226c4d38bc50822 0x190c55588ed0186)) (q (w 0x153402383650176 0x56c04a80eb0056 0x32fa061c98f0177 0x83c5fd844117f2) (w 0x2ec06188970aa6 0x30e12d888e8177 0x17c40e589c50e1d 0x2714175883e82bb)))) (q (q (q (w 0x16fc2da88af1692 0x234c2a6815d11a6 0x1104374894b129a 0x13404a815b008e) (w 0x80c05d80c30aa6 0x408c80bb080a 0x241c32187a88177 0x444c88e30472)) (q (w 0x13405d897f02b6 0x13d4602823a8003 0x8e448386430642 0x1dfc3978d8310a6) (w 0x2634075854d0ebe 0x25fc0ad804706ca 0x44a78393009a 0x266a000c0bb012a))) (q (q (w 0x605d80010232 0xd940a987791531 0x30e07589908177 0x140437c81ab0ae1) (w 0x27f4116821b0802 0x2c2c539852d0e6e 0x274c2a38343087e 0x27641a782411a6e)) (q (w 0xd94193810d0d62 0x57640d875a8233 0x5e61ce81cd0175 0x6ae05a8897116e) (w 0x56c0a086431939 0x6ce0008517009a 0x29740aa8beb0a45 0x1dc435287310f9e))))) (q (w 0x265407584f90f6a 0x1ac41b283270caa 0x151c04a8047021a 0x3220dcc15b0002) (w 0xc8427a868f05a6 0x1340ad89051c2a 0x1c78096 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1892438),(4,119860593524869),(5,10470203527),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,17614319707707070817555919274277855257),(16,8782545832198088765692615363829798),(21,1581128),(22,8744801644813093511366),(23,122060220710935),(26,7261870192367526728186649626689543),(29,117661167444052),(30,1035927981531652233),(32,631418941572030865646854316182),(33,126457260597391),(35,1892406),(38,1892553),(41,31133566345106709893292054),(43,812120101089506725772176596997),(49,761166618121920597),(50,7895895594564756512854),(52,61964864567030738534408327),(55,228690688061994724036142886009754022748201),(57,8560262140434175893637),(65,10939588632),(68,12953264200),(70,1148538315999994006),(71,12282175572),(74,52),(75,7121222419309793493125),(76,8302007725051778162845),(77,3914903716443520789918573753180215),(78,6235476935654773530676),(79,11363446580124630360089),(81,7674624745370176069774),(82,26297272838395678129823769),(83,7674633752569565028492),(85,1035942826683719814),(86,927846537203146886),(88,9408708765239559299225),(90,10469187605),(92,15099961385),(93,217895582830901704302031716372),(95,548888),(97,54979138363413),(101,123155503898648),(102,93393320049403090404974596),(103,130869245464505973024653331),(104,972865490711109768),(105,262474421489161483201370275844),(106,17047543934),(109,1013430877136019657),(110,35560763842958842622555928341552267289),(111,8265109703064537825376),(114,127007083225174),(116,8782575543664582236356120462827556),(118,255046176605932330365764313108),(121,2150165698411241641351949769031684),(124,628943060866369899528776507554),(126,14647012049144898576388),(140,562164084189084884071695584299579275968537),(141,10469777501),(145,106115154305177),(147,824242854582845526),(148,8302034752697594519705),(151,118209782268051),(154,11274756136),(155,250090487439953623464771133460),(156,106114683740193),(157,14623272684219933357936463077462712340),(158,8301904124665948029087),(159,102762421323925919114010644),(161,16118755648478780009540828847507972116),(162,19608222523853548101918147478410174484),(163,1148541614534811808),(164,17614218270899345079135987768102297625),(166,240186059361304631029470011414),(173,1892376),(174,735369028170023139961630695444),(175,84628017435285879810891796),(182,1531277205459083284),(186,631418941461512557183219908808),(188,217894071599741128879655534612),(190,77077212197062438848536726),(192,1004404982089474194),(195,15637053512),(199,1049431629024125013),(200,6383316631413488566420),(201,1148541613527785629),(202,27915938096994428004933671891287580713),(203,11437445230550093045801),(205,140202833731774),(209,240186967199511600756079108121),(212,255041945365640245854876196893),(213,391236203768150426987643740182),(215,6896781864114308599323804630949908),(216,2576123542325499870564838168502313),(217,15503982761),(218,8301759996277893087253),(219,3164273793752528381330420144480278),(220,127001781166153),(221,1013431975707672729),(224,2150158270771006118239077379776518),(226,534855082711522775972787028022),(227,70126220946808428671860745),(228,549700692145365843807275499662),(238,711654512695975969),(239,711652310518341665),(240,5172492346380848997262414653431833),(243,1646785),(249,725163659088871452),(251,12138371980050819481620),(255,819740900330217526),(268,12281610264),(270,1040449724912705683),(271,1144045712428376238),(272,9372008966515296960686),(273,139652338819158),(274,1044962121505898659),(277,732891939054790170753278222344),(280,15101255849),(283,6247705145133938837241673724141572),(284,963817604156563481),(286,1044952767737282584),(294,17046470753),(295,59488916131983744046680402108340305943),(297,3300651863796167059305211869282711465090924548),(303,7121289989798019465361),(304,17614056011622515865813131335651729439),(305,312047590842570008169477478001404760483472487794253830),(306,1035923583082487942),(307,1035927981531652230),(309,127549791961112),(311,7896075758891151663190),(312,9408839372378203242655),(315,107600485839676213861982281),(316,255046176606008890459112636445),(317,102762421323924269040902169),(318,32070870898315885551352920608938041385),(319,12544222867120810532889),(324,2576121065839593312920570876469273),(325,99139628415845147576156228),(326,9408812361226537730201),(327,14647106643980540108804),(331,26296424243129542303227924),(334,1806001728584532012),(338,93091014622876103306788905),(340,123158188253280),(341,32702415020820246538978403044664498968936233091076),(342,141574248110178724484604095163747841376273),(343,68623504908040331697814292930874253321),(344,102266259734690),(345,103366736641765695759507487),(348,314465183129840303072923033622),(349,255042247670922653255986462727),(350,255046175757382102975124938777),(351,89767428043307229095829545),(353,1144041864137384101),(354,900812291229392936),(356,963857185367072791),(357,1148524020670759074),(362,255041944922882352690147565590),(363,732891939054826197901163962393),(364,2150098843603716468584700197396484),(365,1648378493358686257),(368,886454532439467932373360123908),(369,126941269622481847775969294),(370,129757942767783),(371,864783497901350952),(373,8302025743848334139537),(374,109957673066521),(376,977386678698819648),(378,131402243891334),(381,14610298719827592028177),(382,262472305868950137102397882384),(383,1387141124581662756),(384,6288309606532791772025838203248660),(385,869283799263076509),(387,32038895664264827462058000),(390,869295344269369489),(392,1148539962314211487),(395,17631493477393723947679453824469204425703663255560),(404,11363464597822077575188),(408,7181353014),(411,69288118900981029514072215501398286389),(421,844306542664283893086447656998),(424,819741999438700567),(425,7121262920916758356022),(426,60452120836452627115221022),(428,1071984266475544742),(436,93696104744499372198453273),(442,15975623494759893843988),(444,1182079708640765511567596109346500868862894105),(445,108202919607636519910301769),(448,869295344269369497),(450,250089580302844536725724012573),(451,14647043593583743614985),(453,17282012686477014263365474452278247429),(455,93997229354209715719143432),(458,7379562404179454894121),(459,16783288479585856895128070774587596820),(460,419245489656327940694835022077740082954246),(463,812120101089506725772176728081),(468,14905446628856175190060),(469,14610298723676822274079),(470,2393564522011485351048475358519321),(481,93393356942914329716006948),(482,60452046747717564251734041),(483,1646681),(485,2393542229418190921537392270819348),(491,860288145685758111),(492,10779756630519066279875238405321336348071161905156),(493,1148522919883980959),(494,1148544363179597958),(497,54502404685479578232721733377042448425),(498,812120101642945080629511397444),(499,15033958527),(504,67962460577095985751341483566418886681),(505,3456776136663428424374814765077279076367122436),(510,80273342496835),(513,1878101108091347026),(515,887298196832829572),(516,123709689569380),(528,13423386756),(529,13691822212),(536,93696436884977388666396697),(539,8043748802220925706402),(540,963862685005815845),(541,5637734464),(543,1491011),(546,1035941177416278150),(547,1035945575865442438),(551,529889114281380988619269144601),(556,127556168057007),(561,31133566511758590756855849),(563,8597218685024631701641),(572,981897982156013608),(573,15053020595190753755202),(575,923326993851793540),(576,118757456936984),(577,19608222558516474107553972157595983892),(579,1032467685131204875410242707481),(587,1148541614802854033),(589,8560262142083645120710),(590,1013431976446238880),(591,130857454641328),(599,886468435123296014099766976591),(601,9408708769087849996441),(603,693275741587137331949891428374),(604,59489605733910268203474826212166672452),(606,1148541613527785617),(607,1071986468787331217),(612,123709487833241),(613,36059163474342033440765002573530923145),(620,107598235323386772274356229),(621,68010231719514967267852372),(622,119860794826885),(627,5679569915818379353270398910382100),(639,103367843513966311968006217),(642,2089338279360887753965761592606728),(646,1967626492090101650069814245589012),(653,7674714813513627435144),(654,15033426004),(660,1013430876934627488),(684,19608202243916197124102777795615334407),(692,8264848494286016135264),(697,7084117225690567483415),(699,628941549930469802781548183705),(700,732891938021731965830582026247),(711,17046339649),(717,2576128492272046993798198600974340),(722,8783169755489636329807197258555433),(723,1144031963700273247),(729,9408852893622244491421),(737,8302007724501753921695),(740,986407080079646870),(741,140202430939295),(745,140201625632927),(746,17114341551),(749,1044931881915940903),(750,9408708772936543387793),(751,7121235941654688669849),(753,123707340300438),(765,106113745019037),(770,69292256522444601463486441816301412372),(771,4649841501463635437129282750597989792340934662),(779,13208364209366677250121),(783,886400735498763035596462563366),(787,267426484357436314166170918985),(789,6653180060358790731307307306770440),(790,14499438108649850052614),(799,126456051982423),(805,1071980419862626473),(809,35667259745789626152296489),(812,1013431975908999321),(813,1032472521277227706945060118553),(818,15906472108),(823,26599504347345279731015709),(824,59485508650031222213458178638443257922),(830,1144045712428351662),(832,7969961819875954598024),(833,1148546011037573282),(834,8301904132362663641245),(841,1711427238203383868),(844,869283249036443676),(846,32644244139403012659912733),(861,732891939128536606404528775175),(862,12544240883718544859209),(864,32702415023542671729326757736682564768141433520132),(868,693273021577870709375000322068),(869,9408812361225128353945),(882,113260906021007),(887,1751936540138848260),(889,1769950938648330244),(890,1144014369366417449),(891,1787965337157812228),(893,1823994134176776196),(895,1842008532686258180),(896,8486475169636828758163),(897,128454456228028567125663817),(898,11953868503918762827785),(900,3547445),(901,693273021504043192436775895045),(903,8301899612812734611484),(907,100062269481001),(908,1144045712428294318),(909,3481873),(910,3514641),(912,126033542186047456325828627),(913,1751958533056086060),(914,262474118076930293647676858374),(915,93696437024583479422476329),(919,3514649),(920,3547417),(924,106114214822024),(925,3514653),(926,3547421),(934,7870337527507329603326250598998020),(935,127555160875089),(939,2150098843603716459575852614696964),(942,17281444722055918590855415388765945873),(943,11363577188362450542617),(945,3547433),(946,76775497453693315990347952),(948,314470321470415540720478142508),(951,12885942356),(952,15385134061506068627506),(953,3434452248608387620091455703528610695320059910),(961,26599578147827425514766365),(963,693273020434118518765669982216),(966,3547447),(967,102762421323925919114010675),(968,1013430327178879111),(969,9371648620261259255829),(971,314468205850267250514920595478),(978,1013430876934512785),(979,15100870713),(982,7748766872050519959116362566647870),(987,80273342496868),(988,12654862798066708676637),(989,1013431976714281105),(990,900800198816596040),(993,13208332683068834390054),(996,31133566489239492302766102),(998,103366958043230825345597513),(1000,15643221817860978671645),(1002,103366958043227526810714191),(1006,2555846082366163931527589801771038),(1007,80273342496852),(1012,3514721),(1013,864771401797632064),(1015,1143994578694602878),(1016,963850593599782998),(1019,3121509),(1020,255046177048825345263880806473),(1023,17282053283483569983597810652654387208),(1025,3449191),(1026,3481959),(1027,3984960646211910934569),(1030,819735405523927094),(1031,1035908187637710950),(1032,3481957),(1033,684627416702812184),(1034,1008886589873487968),(1035,106115489833105),(1036,657604719426961424),(1038,1032473428561865710277509947433),(1039,419245489656327940694835022079388746301444),(1040,419245489656327940694835022079390155702278),(1041,972865490711134341),(1042,15385052987366524198957),(1043,1764780107389852886432211284672543),(1044,841859680088985406196563836948),(1047,3383679),(1049,103367843513964111937658905),(1056,1148518521837469846),(1062,123156577640488),(1069,1032473428561973812063675949092),(1073,106113609998385),(1079,99135754568056224505602065),(1080,1022565072027804383796517068822),(1088,14647097636781151133702),(1091,484579372508127609298420768501293839138852),(1096,7969961814377993674887),(1105,1035932380182200488),(1107,3800421132487614603289),(1113,711649014467035166),(1121,693273021577830168731614085127),(1126,93091014645392451370721300),(1127,140203303641295),(1129,8302030241949530955840),(1131,1906761930001980204349307515822105),(1132,8560158541147924627616),(1134,99135717629532080812924953),(1136,255046175978743031858834210824),(1138,26599504347340331794448413),(1145,2109588495873798739760253547741201),(1146,13134545706772720951337),(1152,1013431976714764495),(1165,255046176163273525740431646761),(1173,314467903544966805623409025044),(1176,8560302678878136598664),(1177,26296534923593984560586772),(1185,732891635790277066021579030553),(1188,105564391350312),(1196,262470492369558262365773406226),(1199,140202833797320),(1201,255046175978743030759926603796),(1203,2109620692288900960889202582781972),(1205,32039670540121858879045636),(1207,102762421346446116274118676),(1209,1866199586675050582155596822396948),(1210,106115154411670),(1211,1866199586675050582155596822380552),(1213,900803498021822473),(1220,1646745),(1233,11363487112520941248532),(1238,421971238626495623837783361260723659489286),(1242,14610298739071461736514),(1245,9371815253445391384600),(1248,292180448775620523464566497305),(1249,8302007725051375820960),(1252,106115154436256),(1253,3416421),(1254,38387195256937462955900969),(1255,869249705677389840),(1256,2109625644956379683443027552411689),(1257,3383639),(1258,2810185),(1260,3383607),(1267,2089306092920309132497576909807638),(1270,12617996333166656643094),(1271,11437373174605322559519),(1272,12544200349122673844244),(1273,1148536666664984729),(1274,17281748935912820717339926705188552712),(1277,767558491468895913001538101270),(1279,217903743117077593395873128467),(1280,2089306092919866334079714331009046),(1283,119303454654488),(1284,702645110995329048),(1285,2393557093766823631470802110021652),(1286,869283249036984350),(1287,255042247670936173401589596180),(1288,15237560108916392214578),(1289,8486475169635688054937),(1290,140202632290463),(1291,140202162528415),(1292,972865490711117959),(1293,1785067471473855432441669295087623),(1294,2548021),(1295,32702415028987521927355516847590023453765615820804),(1298,140200014766230),(1299,3416405),(1300,1032468592268291441402105470996),(1303,2393557092255555536847344857432084),(1305,1013428677844066463),(1306,7121267464103301193881),(1307,1769673),(1308,13134568225872583925796),(1309,15637200996),(1310,869299742986715220),(1311,255043456596755788029891911700),(1313,262471398990104467996261335084),(1314,1148524019664019609),(1315,1785062519713698290919470186962949),(1317,3416373),(1318,1785000614852978297614542898905108),(1319,2793781),(1321,119307279974472),(1322,17114603735),(1323,2109620692289638961272484285153300),(1324,103366958029716727928627222),(1326,3514709),(1328,725163659089313856),(1329,7895931627206777421888),(1330,93393356942914879471820836),(1333,3383655),(1334,2941285),(1335,130857454665925),(1336,14647012062339038109700),(1337,1819512527466643500),(1338,12544177830024219697172),(1339,17114316895),(1340,9408852906269245431961),(1344,89467041415934979422363686),(1345,106115624149152),(1348,119860593524836),(1349,106115154305174),(1351,869299739899117598),(1352,36876222377802869300936733),(1353,693272718829906971653436506129),(1354,117660629868630),(1355,38386604889070058491584537),(1357,900803494868099096),(1358,1013428677844263072),(1360,1900633),(1362,10957636226550998532116),(1363,8486502191785355886792),(1364,3449161),(1366,12544240881519320178708),(1367,693273021504043187489376247827),(1368,693275741697817789794676277265),(1369,11363464596172743024676),(1371,13490266265),(1373,93696104730989123407880230),(1375,103366958002694580072947734),(1376,3514711),(1377,126458870415425),(1378,732891939054749636707565772838),(1379,102762273731957281459183645),(1381,869295344269394077),(1383,12544177830024219697177),(1385,103366625961301253502320695),(1386,900825484295184448),(1388,262470492295739760873408970758),(1389,841829755338013664344149499929),(1390,824253300681728153),(1391,314463369556566863255616004127),(1392,139648446242844),(1393,130857454665932),(1395,3514697),(1396,255046176679795871702692831273),(1397,168384721212021277863879881550584188087940810641948692),(1398,17046446164),(1399,900819986737045558),(1401,732891031327367257607949852680),(1402,102762421323925919114084425),(1404,36876222391329613047832605),(1407,1144024264971296837),(1408,15348154995619142377510),(1409,125731532119097580047204360),(1410,2190757759251544668348219971371016),(1411,11363577185613537116185),(1412,6652887868124980829597840403800087),(1413,1783483730447679532),(1415,2089338279360887753966861708214294),(1416,14610298737421724516418),(1417,122060287959063),(1418,84629862177247794328444948),(1420,103367511432038389324652566),(1422,2924841),(1424,105565330546713),(1426,1148536666665377993),(1427,3481929),(1429,2089306092920309132505823247015956),(1430,756683907134595081),(1432,2576128491667288976621953020477446),(1433,3481897),(1434,11363446580123690835993),(1435,84931392655893696445202454),(1436,215427259092119380839597547540),(1437,1785067471473744751977227037753366),(1438,2576083923407838528698169916964895),(1439,1032473428561955796015093415956),(1440,693272719272628829422868439060),(1441,1866199586675567090989660689842196),(1443,8264857501485405077600),(1445,314468205850222213968555532350),(1447,17282012686477014779928353361143037972),(1450,693275741144415467583859531798),(1451,62870636653085369849487502),(1452,7379409246058533036055),(1454,732891031327367257607480066073),(1455,314463369556634417250026536991),(1457,1032499118346361608775479500841),(1460,1044947826982125741),(1463,15571017881),(1464,99139628564472732379062342),(1465,93696104744499372399837215),(1467,864776894657568821),(1470,124523196739434889154707524),(1471,140200014766233),(1472,711616575517941783),(1473,139650862424128),(1475,15571099801),(1477,1843401),(1479,6896281736338437305702642129993734),(1480,1008916274136948761),(1481,3407699859590086617596699508809757),(1482,262472305979648617592566333456),(1483,3726625148993387438105),(1484,140202632290487),(1485,12544182333624451047444),(1488,9408852906268775669913),(1489,103367843441905418388299807),(1490,106115624181920),(1491,125732122559049518329397256),(1492,103064763441275221303656456),(1495,1013431975707672733),(1496,8301904124666082246813),(1498,1013430327178879174),(1502,140202833617055),(1504,13356163207),(1506,869298643609600157),(1507,977381181140566070),(1509,140202833592479),(1511,812120101089538250969568321543),(1512,15571099863),(1515,31133234447846165530722324),(1517,1062963874222170272),(1519,7121267467951591915677),(1520,1013431976714576025),(1523,869298093048463519),(1527,9408695262137661276294),(1534,8301791526421677801502),(1537,107899876279781799720288264),(1541,12685009052),(1542,103366958029716727928602697),(1543,13134568226422474448964),(1544,7707583075871918369900481097465876),(1545,250090487439994165207266304029),(1547,8228216230858358964254),(1549,812120101089506725772310945817),(1552,693273021577870709375000322056),(1553,314463369556634417250026561567),(1554,17281748935912820717339926705188536328),(1555,968378385771577503),(1556,1144020420103487504),(1557,13134563722822712729673),(1559,14905446628855839596585),(1560,886400735277397600362400391175),(1561,106115355779234),(1564,77077802695561169266270353),(1571,140202632143007),(1572,1785005566613209172068741805162504),(1573,1004420922860011550),(1574,93997782959226897801060393),(1576,140202162446495),(1584,108202698242201285109932073),(1587,7121289991447286882449),(1589,53198639737299335484866695),(1591,12544182333624451047449),(1592,13134550210374361784393),(1593,119302783664152),(1598,92363339276341),(1603,557139212270719285252192338054),(1604,1035950524204638342),(1606,869283249036984348),(1607,2150145887743171664255145149112326),(1609,1148544361770180776),(1610,1148537216421077175),(1614,1044958273215201432),(1615,2231322579063310946033274303594518),(1616,981897982156128310),(1617,103669742931986839857840166),(1619,255046176716743414041964478484),(1622,1062977070509400240),(1624,8560262142083443753095),(1625,1032478869355378394698168442901),(1626,12580949705037439189012),(1628,1035947774888738918),(1629,93090424327065744601137181),(1634,732891938021772502625274855441),(1635,118761685901462),(1636,1013416029299327124),(1637,19607898005298982870083118720111263764),(1638,2474746155116483258299711521964052),(1641,11437553313092724842521),(1642,140202632405191),(1643,7563957791726800871560),(1644,1035883992945336357),(1645,128452205653178585480462344),(1646,126035018231857714196570165),(1647,591805464962424588981524570308),(1650,59489605696771159777096836939048624165),(1651,11363577191111229612057),(1654,100062068449334),(1655,2089191),(1658,693273021061361875310730199057),(1660,11363487116369903132692),(1662,9408852908468806017232),(1663,419244492735331102007930362238493387800582),(1667,37389000046416526616933387022979244052),(1668,1044958822098403437),(1669,1769641),(1670,255046176938117856474140295190),(1671,1761481),(1673,107598235323386772274618404),(1674,1008926177124515936),(1678,1148524020133863584),(1682,999917878961954963),(1683,93091014604860055328464916),(1684,31133566511758590756855830),(1685,900812290423848985),(1686,85765463941141),(1687,8302025743298779947161),(1690,1013430876397346969),(1691,11437373172956055117849),(1692,103367843446410118131081241),(1693,869283245211238428),(1699,11363446580124630491177),(1701,69519950026403262925840521),(1703,1008889885857849365),(1704,2150190453584401461496005454520324),(1705,107598198429891477224464425),(1706,846786653429897554816993058823),(1707,13134550211474074664996),(1708,140202833535135),(1709,85772108210197),(1710,684602124646391829),(1711,103366404595866019775832071),(1712,139653009899585),(1713,1013416031312691357),(1714,1013398437112578076),(1716,1013416030842953887),(1717,99139628415845147576139784),(1719,869299743725289634),(1721,7121289982101438062745),(1723,4807188598122610153037415387267080),(1725,583944149899419076058556067327289436848148),(1726,378854991757508693059210297365),(1727,869287647687991453),(1728,102762421305909871135760404),(1729,693273021061361875310730182673),(1730,3969848465594639959279380343780892915039281188),(1732,1013396238090027156),(1733,8302007711304795758740),(1735,3991994021428548795083833469492981830307168260),(1736,125732122559045669837373448),(1737,8458014895210186461862673401413637),(1738,15101141161),(1743,77077581158981454863286429),(1744,93089354384380972715114501),(1747,1013430876934242449),(1750,1148518521837502626),(1752,1008889885388103765),(1753,1008916273667170389),(1754,6198808653876867432469),(1755,1035927981732978822),(1759,17281748995341499459411999600389816328),(1760,900805693085909013),(1761,15100879001),(1762,124825944802264998271033414),(1767,8486204891529061244949),(1769,109964048719944),(1770,702616523155873813),(1772,15053466460350761779266),(1777,93091014622876103441031209),(1779,8486403073003550941265),(1781,92362802389045),(1782,711652309847171095),(1783,1785000614852978234564148115701768),(1786,13171245515396144726036),(1787,5679292592766212039651323606720537),(1788,108202661339699891323461673),(1789,13134536697924534214661),(1790,1022593784606455670780904267849),(1792,13135149190224514719780),(1793,106115624206369),(1794,103366958029716727928135687),(1801,93393246203896495031787540),(1802,900799095948648457),(1804,107598382910852910686052425),(1808,7416370328337436999816),(1811,15033073729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569932 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee41de839b0e49 0x1dfc69b834f0ebe 0x72c0e38d7b0f16 0x57c0aa8153009e) (w 0xc9c1a1843f0c22 0x11c08686b106ca 0x56c0008547012a 0x2532027c6b70372)) (q (w 0x3ac05a86e90bf6 0x3540ad8095009e 0x428b804d044a 0x27c6a38118809f) (w 0x241208cc365064e 0x71e44b894d1afe 0x2c646af85ad04c5 0x71c07584f91b02))) (q (q (w 0x34dc21883b90232 0x289c4ec89d3013e 0x13c39587291496 0x2541b283270c22) (w 0x151c023810d0d62 0x35435b81b902b6 0x428b804d044a 0x5240d98908809f)) (q (w 0x11c0ad800106ca 0x263c35b81b9012a 0x18ec06a86e7009e 0x4660158dd2809f) (w 0x13e06a804d009e 0x22d44be854116bd 0x1e2c21888ae838f 0x10fc0758d7b16be)))) (q (q (q (w 0x1ac41b283270686 0x7563b78547021a 0x20e436d86670c51 0x16c456f878d084a) (w 0x1ac445b8cd3077e 0x1340e386b70a8e 0x354027832706ca 0x11c0ad80950002)) (q (w 0x1dfc69d83008407 0x35ec5af88e50f16 0x75410180eb09f2 0x17640e385470372) (w 0xd941938343087e 0x408686b1009a 0x1adc04a804702b6 0x269a0dcc04f01aa))) (q (q (w 0x18b440582db15e6 0x20e4030815f0db6 0x109c4848b330e5e 0x1e243c5878d085a) (w 0xefc2d88adf0366 0x151c37388bb19a6 0xd941a1843f0c22 0x4358815b012a)) (q (w 0x13c06a86b7008e 0x35402681190372 0xa4a000ccef0c76 0xb423083dd0092) (w 0xbdc3258cad19be 0x1e5419c83ef044e 0xebc3c289d91496 0x145c19381d713de))))) (q (q (q (q (w 0xe9c14b404789de 0x22dc0c98bcb016a 0x25342ae8393008e 0xac04a800112fa) (w 0xa5c1f680ba808f 0x1504075810d0726 0x165c0e58a2e809b 0x233c46985ef0bee)) (q (w 0x252c447855d09de 0x150427c88e5009a 0x1ac4086804701d6 0x11e04a83270056) (w 0x1b243958a4b0c09 0x11c49a8d59116a 0x18c1c980eb06de 0x25f44a5897f1306))) (q (q (w 0x365429d8a07130e 0x176401582311a16 0x261c0c74047812a 0x11c326897d0c9a) (w 0x14c466a8aa6809f 0x154c05ac5bd00c7 0x1934000804f12fe 0x19946564047808e)) (q (w 0x2b8c38c82e9053e 0x262a027c4ef0936 0x11c0158b8b1ba6 0x17d41048594808f) (w 0x356242847d0bde 0x13e429e85830a15 0x56e0778aac8233 0x16e44898adf1151)))) (q (q (q (w 0x57e09a81290b6e 0x2b7c47e83031151 0x63e46481350dd2 0x29e40dd84df08f1) (w 0x14fc0af82090b8a 0x1584000890d0856 0x209c36588fc82bf 0x232409a815f1152)) (q (w 0x4486842b0ac2 0x63c489415f864e 0x4486842b02be 0x38620afc2090a7e) (w 0xccc4e587710d8a 0x148c69487c90f9e 0x17e416280fb141e 0x1ad448585e30c62))) (q (q (w 0x1ab42b0815f11f6 0x2434215844909f2 0x57e04a853f0002 0x23ec0c7c0fb0bc5) (w 0x2394077832717ae 0x57c44480950b1a 0x13e4000890d026a 0x356445441b38a7e)) (q (w 0x24342c68bd7020e 0x22a20dcc0eb0002 0x407d81070082 0x139c1068da68083) (w 0x2f5c3eb857d0e62 0x6e444480410a46 0x112427c86ad026a 0x14fc000890d0856)))))) (q (q (q (q (q (w 0x2ab448541b981d6 0x10429187cf144e 0x10ac27c853f0d5a 0x252020c001121a) (w 0x106433804101d6 0x25d20ddc59305d5 0x23ec07d83cd174a 0x71e0758a3f17ae)) (q (w 0x75647d80011925 0x243c09a88ff06f2 0xac2a48001121a 0xe7465a85148407) (w 0x23ec444832701de 0x80c433828d0966 0x2d448485490b06 0x232409a86830d66))) (q (q (w 0x22a404a84490002 0x242c4828411142e 0x177459642038056 0x3ac1bc897711f6) (w 0x160c5b7886703b2 0x80c4af89090a92 0x241448588a90822 0x4d447f8a17012a)) (q (w 0x448688c9121e 0x1d32101c02b0892 0xb14209877f0e46 0x2cec5078d7b0496) (w 0x13e4075838d0736 0x4d447f8905089e 0xc9c3578449121e 0x86e483842b021a)))) (q (q (q (w 0xac2a38001121a 0x252112c095120e 0x8ee000890d0436 0x19c20eac22503a9) (w 0x20442cf859918e2 0x1f043e387f914d6 0xb1448481190b06 0x242c0d985f90c66)) (q (w 0x241c0ea8867120a 0x1124000890d11fe 0x46610186d50056 0x196c28a86d11c31) (w 0x18cc09a8a271396 0x213448941d581d6 0x16344bb42038232 0x22246da8b2d1a56))) (q (q (w 0x854107821710ce 0xac22481350396 0x228a112c9050406 0x13a447d89c901f2) (w 0x16d43c2847919a6 0x2a7404a8aa703aa 0x244c000890d1192 0x242c20882250232)) (q (w 0x112469589050406 0xcb447d40f98056 0xb7c6b187711486 0x1f3c6948c9f0f2e) (w 0x343435b88890cc2 0x13e43138833020e 0x241c21585b1152e 0x4d447f8d2b01f2))))) (q (q (q (q (w 0xac22488c9121e 0x18c408c89130d4e 0x448685f90d6a 0x3e648282031216) (w 0x13e444487b91819 0x243429f815f0b62 0x1b6a0afc4110002 0x1ddc1bb882f0ed2)) (q (w 0xcec3308c3309f6 0xe74548868b199a 0x2f6c444867d01de 0x13a42fb84a50b26) (w 0xefc1938479091a 0x1adc47d85970b6a 0x2a7404a8a13154e 0x3e4433815f120e))) (q (q (w 0x1124464813511fe 0x17e408c89130d4e 0x10441128001121a 0xac48282031216) (w 0x56c264890681f3 0xc9c19d877f14ba 0xe2409a812311f6 0x17ec44480ef17ce)) (q (w 0x89407c88a9012a 0x2414101890b0822 0x2a9a0adc8c90056 0x75600085bf153a) (w 0x241c0e3c58d038d 0x2540ad886703aa 0x3e445485fb1112 0x23244858411044a)))) (q (q (q (w 0xac2248001121a 0x25207cc9050406 0x23242fd8889038e 0x219c0158001121a) (w 0x3e42a989070ac2 0x2520adc9050406 0x22246b188fb1846 0x244c4648135152e)) (q (w 0x219c29d89050232 0x3e42a989070ac2 0x2ff40ad40f98406 0xfa410180f91152) (w 0x1bec3a8823681f3 0x106411a89668233 0x30401f80aa82b7 0xfe021809116ae))) (q (q (w 0x2d448281b3120d 0x158400089891206 0x2ae2dd89008087 0x1ba44898b8b0169) (w 0x3e447e80010aa6 0x6e410d88fa8183 0x44868905012a 0x244c5c589030a8e)) (q (w 0x241c07c88fd0dd2 0x1ba4489804310ce 0x322021c0f911fa 0x21418d84f50402) (w 0x311c13888430096 0x2a4c0ac818d0b8a 0x41c398873d1152 0x16345678bd70f96))))))) (q (q (q (q (q (q (w 0x22246da82e703c6 0x219c11d88fb0082 0x15742b08903120a 0x1ba448980430a76) (w 0x24344648135120e 0x30407c88fd0002 0x242407c89488083 0x174418840418082)) (q (w 0x12142e381748087 0x3061f085ca810b 0x264a07cc1171401 0x155404241358002) (w 0x2b60de80ac810b 0x28620bac3271975 0x2a040b1400b8016 0x8a41a0416387f2))) (q (q (w 0x6e602e87868367 0xc9c1a7872705b1 0x143c34f8618837b 0x8061dc89ac838f) (w 0x3682101c38f069d 0xee40de421b81ce 0x8b411483651576 0x297413d899c837b)) (q (w 0xc9c04f858d0efe 0x226204fc98d06ca 0xac5658411070a 0x267432489070f4e) (w 0x298c11e80950432 0x266c1f488e30282 0x150427c8c6e8433 0x1d5c2bc86fa844b)))) (q (q (q (w 0x16dc2c887ba8453 0x303c3fb8c10845b 0x8de0fc8bae846b 0x22dc1a88179126d) (w 0x263401d88971a5a 0x9ac2a98bb1177a 0x5e629d88df131e 0xe9c62483170bb5)) (q (w 0xe8c63383f51c2a 0x7841b281050356 0xc9c151829f11be 0x199c1ac41e1833a) (w 0x168c6868c9f047e 0x78463981170856 0x264431985f90a76 0x254685829f02f2))) (q (q (w 0xac224831f0c92 0x32720bcc1350d5e 0xea0f0ca45142e 0xf3c5cc835b0a56) (w 0x28f46cf83f48477 0x22dc08281790356 0xc7c28b8a1718e6 0x237c29d80950c92)) (q (w 0x1124685823b126e 0x2e020d5c9990056 0x199c2f38c9f03c2 0x1b8436f83f90b2e) (w 0x5e445b41e18a76 0x10ac0f083d50596 0x8ec49b81ab131a 0x342c4c885f90c66))))) (q (q (q (q (w 0x4d446f831f0c92 0x5e601584491332 0x1df406688111bf5 0x12cc44b839d1bc6) (w 0x156c6f586b50d06 0x17e401588df012a 0x6ae13480011326 0x264c08280530129)) (q (w 0x298443141e18002 0x266437381b1139a 0x21d404a81ab1bd6 0x18cc1f4826903c2) (w 0x6ae00089930056 0x6c60bc82310a39 0x6c448281ab1321 0x26646258a148357))) (q (q (w 0x289c0d741b1916e 0x69c55d41af9496 0x7c0b8875707e6 0x3bc0c681890582) (w 0x1a540ba877f0e76 0x6841a6401f89fa 0x44c1a7419f833e 0x1bdc3894113848a)) (q (w 0x62c08982c10116 0x104c20681cf033e 0x13f43698515003e 0x1e1447286950d36) (w 0xc9c2c680ef035e 0x20b43bf8a5d0e76 0xa4200fc1750e12 0x143a045c2991a96)))) (q (q (q (w 0x1c2452e882d0d26 0x3d423f418b8efe 0xbfc44341a181ee 0x78618783f4834f) (w 0x26740768dc3120d 0x86449c8001133e 0x370c6f5423b8bb2 0x2544c6823b0483)) (q (w 0x86449c816b01ae 0x15842ec894f14c6 0x9166e187a68477 0x2634128c4110709) (w 0x22645c5809512fe 0x9142b0816b0412 0x95e4ce8dc3120e 0x354c12dcb8b12fd))) (q (q (w 0x2674466877d1022 0x3dc04a8899131a 0x370c483825701ae 0x8ee000899f0476) (w 0xe9c1da8bef1349 0x10e41c981db0eba 0x362c04a894f1172 0xc2b088e30432)) (q (w 0x19442987a70052 0x25fc31b85d9000a 0x8ec03a890700ee 0x2382032c001133e) (w 0x2544c684390822 0x44cf80651272 0x1d43d389070096 0x8ec4ce807712fe)))))) (q (q (q (q (q (w 0xa0400e88f480cb 0x1df40668b331022 0x18d412383931bc6 0x24e409385e2803b) (w 0x267c4838439003a 0x370c4ce80650002 0x9f200ec245012a 0x2546e189070f4e)) (q (w 0x298c4ce8001133e 0x8f431882191272 0x5042ec801d129e 0xedc1dd8c8e80cb) (w 0x274408980ed0cc2 0x241c3d38807189a 0x26345de88b91b86 0x1944d28095064e))) (q (q (w 0x8f449c86310d5e 0x267400e894f0432 0x267c0a089651342 0x266a00ec5d90002) (w 0x44e00e80658dda 0x20446ab41db929e 0x18cc11387d10433 0x267c01587390822)) (q (w 0x266a11dc1db0002 0x8f60ed801d04de 0x1d411d8a351131 0x26344ce823d024e) (w 0x49e0ed809511c6 0x204430582270e71 0x1044319896f0f8e 0x160c000899f0bf2)))) (q (q (q (w 0x177c22c8a828477 0x22a11ec31f040e 0x584408827711b2 0x3bc28a823b0f8e) (w 0xc7c324823d1132 0x160c2088633012a 0x238c29d8c7314a6 0x76c00e899b0282)) (q (w 0x44cf899d0bf2 0x252093c1271a16 0xe7c3d589cb1aa6 0x18dc26b85490822) (w 0x44cf802b133a 0x266c1088853131a 0x2a540938907003a 0xb820edc01d1336))) (q (q (w 0xc9c69388f50046 0xce452e878e8047 0x15246a983c30ff6 0x26244c6897f0b06) (w 0x744cd8001133e 0x267421c8127120e 0x8ee093839318fa 0x267c11d86351339)) (q (w 0x8ee09389070002 0x267c4ce843904f1 0x263401589070002 0x44c4a78127012a) (w 0x1d644ec8196847b 0x17c1fb8283074e 0xc8c61988530742 0x91c31b88e305ee))))) (q (q (q (q (w 0x9142598222848b 0xe0449c80951bd6 0x44cf88e30056 0x49c483801d1336) (w 0x2264089894f03b6 0x25ac56d401d847a 0x34742f38b988227 0x16cc44c809f1272)) (q (w 0x2543248d0b193a 0x27e471844910ee 0xac04f8239120d 0x27e4a7801d10ee) (w 0x1a32093c39d1119 0x24e20edc5f5017a 0x2ea111c3510592 0x90c1cc423d821a))) (q (q (w 0xc601886fe8487 0x2aca122c0eb1b05 0x1e442224257856a 0x115212ec553176a) (w 0x972131c40d09aa 0x145212ec001090a 0x6f4583426b8da2 0x9ce0008cb884df)) (q (w 0x9d66968d5b10e9 0x9de4c38c2b1365 0x29ca13cca4b02e9 0x8a61a1843f0452) (w 0x104431982190f8d 0x10ac505421992de 0x8c429d88770b62 0x443e86a71a16)))) (q (q (q (w 0x1043d383848463 0x16342088d5b0462 0xac6b1809510be 0x32c43d887510ca) (w 0xf3c1e6888310c2 0x8c63198e188197 0x117c22a801b0061 0xc60758a4c8037)) (q (w 0x10213dc03708b5 0x20c477427d8532 0xa6638187c68107 0x18e42a484110559) (w 0x226c0e788548537 0x1020e7c1dd1176 0x8446f3406b80d6 0x74c49f850d1a3a))) (q (q (w 0x291445f82b30b46 0x10446098041063e 0x163422480011362 0x13e45cd87c113a6) (w 0x74e04a80ef0a7e 0x304c0eec6490081 0xab64d48b871362 0x13e4000809503a6)) (q (w 0x1a0c5c341d38a7e 0xace0a080010106 0x2b2c4d88195127d 0x12cc02082b31352) (w 0x74c44f82070162 0x26e40a08083012a 0x26020cac0890002 0x22a0e9c047156e)))))))) (q (q (q (q (q (q (q (w 0xe74077864906ea 0x2bd444280410f96 0xc6445e84b308c6 0x20c1e982cb07aa) (w 0x65427c81410002 0xd0c2c180890a7e 0x3032103c095064e 0x2e6c3e089d314ee)) (q (w 0x14fc0ca84f901de 0x280215ac0950112 0x18dc123816301f6 0x35c54180411bd6) (w 0x1f3c3b18a2702da 0x1b842cb87cd0fae 0x13e410382b50d32 0xc9c044853f032a))) (q (q (w 0x37ac5004163812a 0x22720b6c3270082 0x3bc0b682078162 0x168c08b87f917ae) (w 0x504000808302c6 0x22429f8195012a 0x20c10341638b06 0x2272103c1410002)) (q (w 0x4041893d0702 0x2e6444642c18282 0x1fe402085970162 0x404182c108c6) (w 0x2e641a942c18282 0x1f044e98c0d0b2e 0x58c16080ef1736 0x65427c80950b06)))) (q (q (q (w 0xa2a0b1c0890a7e 0x2e1c32c863115de 0xa2e224893b042a 0xd141ea87c31179) (w 0xa2c08b8175056a 0x2c9c60685971732 0x1f1c38489d314d6 0x2e6c5eb87cb0f82)) (q (w 0x2541ce80ef0b1a 0x14fc0ca842b09f2 0x1020bac1630112 0x221445e80b108c6) (w 0x34a4103816c8517 0x20c04a828b022e 0x81e29f81410002 0x226c08b80b102d9))) (q (q (w 0x81a058c0951176 0xf540588be10afa 0x50400080830dc2 0x370c02042078a7e) (w 0xf540cb80b10517 0x40418095074e 0x30343eb878d0282 0x58c0ba82070b2e)) (q (w 0x22429f84f9032a 0x226c2fd80b0840f 0x20c10383f90566 0x14fc0ca81410002) (w 0x58c0ba8c8d0112 0x24ec1c0889a8163 0x5040008083032b 0xfe41e7888c840f))))) (q (q (q (q (w 0x2c410382b30966 0x20c0b18175191a 0x2df2058c1410002 0x16c444e84111bfa) (w 0x48c2bb8885099e 0x2234452842b0a7e 0x145c000889f112a 0x57a091cb870c62)) (q (w 0x272c49e8dc31aa6 0x13e42d88c0d0f9e 0x57e29f8001127e 0x25140af85fb1159) (w 0x40418095126a 0x48c1c080b10282 0x2c40a080010106 0x48c22480888247))) (q (q (w 0x40418c8d032a 0x1b9c4dd41238282 0x48e09180b10282 0x26f44a2818f17ad) (w 0x5a20afc001135e 0x158432c863116e2 0x283430b89a7170e 0x3ec2cb85b10dae)) (q (w 0x13e42158bd7181a 0x2c9c0af82ad0a7e 0x1f043e389d314d6 0x4044853f14ea) (w 0x25407780b109f2 0x38620afc1230b1a 0x26dc31986710cbe 0x2fc0448c0d0b32)))) (q (q (q (w 0x1f1c4088a6b0282 0x437389bd0faa 0x2b1c3e089d30162 0x14f427c80950246) (w 0x1fe44db412382be 0x1b9c4de85170b4e 0x89c045415f8002 0x192418f833f0117)) (q (w 0x23943e58deb0e12 0x1e4c1c48c0b158e 0x7ec2fd8be7114a 0x160c04486e702be) (w 0x50400080830a7a 0xc9c1a180b109f2 0x23920afc0950246 0x48c19384f90482))) (q (q (w 0x2c40af89af012a 0x26dc037804082c7 0x26fc00089bd008e 0x45c6e1816c80df) (w 0x58c45285fb118a 0x26bc4de806f0a7e 0x4041809507d2 0x57c09180b10282)) (q (w 0x185430987ac80df 0x2b0466e8805106e 0xefc59e87cf0fa6 0xc9c27c8ba30b62) (w 0x22a058c42b0d62 0x192418f833f1816 0x29d43e587091ae6 0x17ec44d839d01de)))))) (q (q (q (q (q (w 0x370c4d480b11176 0xd0c0a080010106 0x57c04a8123064e 0x57c0e9806f0d6e) (w 0x22ec2fd889a8117 0x57c0a080010106 0x37ac472806f16be 0x48c19384f90116)) (q (w 0x8040cb40b1812a 0x292c20189d9067a 0x12c141875b0eb2 0x444664816901ae) (w 0x2fc123816d01f6 0x158435883430282 0x13e450d8b870c62 0x10404a83271bd6))) (q (q (w 0x404185fa82c7 0x26d44f841758282 0x35c1d38b4b0696 0xa3c17b8cc907f2) (w 0x5b4215816301f6 0x227c4508163848e 0x26c0008141017e 0x18c4472815f00de)) (q (w 0x10452380b1170e 0x48c0458deb064e 0x58a0b6c09509f2 0x5b40ba88bf1182) (w 0x40a080bf148e 0x1040af809b09f2 0xc9c0458deb16be 0x18c4091806f012a)))) (q (q (q (w 0x1be04480b1170e 0x1be037853f0111 0x22e08f846701a1 0x26dc04dc22f0535) (w 0x156c04a8d0b0082 0x160c044806f003a 0x1c5c1ce801e8163 0x104457788bd113a)) (q (w 0x272c5548277073e 0x73c2f087e50fce 0x342c2598041051a 0x20c04a80bf0d06) (w 0x160c2a485d90282 0x285c35a863109ae 0x156c00080630b2e 0x224224806f003a))) (q (q (w 0x2e4c41e401f8162 0x1a0c20888470966 0x1ad442b8041051a 0x7c42c885d1a16) (w 0x5040008083012a 0x224037801d0ab6 0xe9c6268196803f 0x223444f889d00c7)) (q (w 0x10414684b307f2 0x20c04a8d0b0646 0x156c10881410002 0x26da058c06f003a) (w 0xfe44dd804100c6 0x2c44de8c291a16 0x156c00080950282 0x844057806f003a))))) (q (q (q (q (w 0x862057c01f00c7 0x2c63db880f045e 0x25c28d84c10159 0x2c4038c82300e2) (w 0xe0c04582b1059e 0x1041fd83f91816 0x2c68583230d6a 0x844057818301de)) (q (w 0x20c04a8583003e 0x742ad81410002 0x1c200fc08900de 0x37ac07640718422) (w 0x1c43db81c5101e 0x2c04582b1059e 0x60c0778c0b0706 0x1ad402083fb07f2))) (q (q (w 0x254685832300c6 0x156c0a080010106 0x18e108806f003a 0x37ac20883851135) (w 0x1a0c49d89a70966 0x2540a08083016a 0x10435a80890892 0x7c0008d0b1426)) (q (w 0x7e037801d0ab6 0x2514117805f11c1 0x26dc57f86f510ba 0x104509801f137a) (w 0x2540008d0b00c6 0x1124037801d0ab6 0x29ac170401f8112 0x24ac15f87f301e2)))) (q (q (q (w 0x13a469740639aa6 0x2a7413980718b26 0x18c4d4889f04ba 0x46f58385191a) (w 0x10400f8449012a 0x1bc00e855b1a16 0x2232045c0890822 0x2a741c28ca100e2)) (q (w 0x24ec10a87a704ba 0x112404a84110116 0x342c50980410112 0x1bc00e855b0002) (w 0x1e141ce827880e3 0xefc2c98197113a 0x2a2420488bd0bee 0x85412e81d5153a))) (q (q (w 0x28ec4d3893d0e2e 0x224224809500e2 0x284c02086b5003e 0x742ad80011a16) (w 0x7e00f86e700de 0x156c000811f0e01 0x1c600089b080df 0x409284670d01)) (q (w 0x370c28e408b8ab6 0x8a204bc01f02f2 0xe343b180e9060e 0x2024088805900be) (w 0x37e458785051236 0x18cc35783270856 0x201c330822f048e 0x1ad404588b680b3))))))) (q (q (q (q (q (q (w 0x50400e8c730356 0x17e00f808f126e 0x25c0208deb00b1 0x4d44ca809507d2) (w 0x17c044808f126e 0x7e00f8991003e 0x166446891b1139 0x17e1178aa515e5)) (q (w 0x266a044c2950081 0x75c0f688b91ab2 0x22ec0eb88788117 0x7b442a409783be) (w 0x7bc43c40ad9076 0x124417e40af83d2 0x1b4c0a284550372 0x16a42d686b715b2))) (q (q (w 0x4040838c0d151e 0x274c593882b0216 0x1f1c52e8bd70e62 0x2b3c2c687cb0f82) (w 0x250421f888d024e 0x2c607584f90856 0x2b646bf88dd0081 0x274c5938c0d0b52)) (q (w 0x250446887c10f8e 0x42c27c8001127e 0x15fc56c40d18202 0x40406889f10a22) (w 0x34627c89410216 0x3444f38d7f0081 0x23444568a8f1696 0x13e4000893f074e)))) (q (q (q (w 0x2bbc50740d181d6 0x176405880d1020e 0x3ac000893f0c7e 0x346319893c8163) (w 0x21ac49c89370162 0x154c5e3855d127e 0x176429d80010ac2 0x17bc2de867c8163)) (q (w 0x11f4250864714de 0x145c07282a70846 0x10842778551080e 0xc9405e847281cb) (w 0x11c34784470bee 0x11f425084a30056 0x1124277855d0c8e 0x39400084210846))) (q (q (w 0x11e20382a70542 0x11c05ec6ed1029 0x101c224802b11aa 0xbb454d40478842) (w 0x2b605780ac81cb 0x1a2057c55f1741 0xd8c6f1406983ea 0x4461e981e081d3)) (q (w 0x250a08fc63905ad 0xd8c076412386d6 0x4961b88b5c81db 0x86a093c54904c5) (w 0xdcc479414586e2 0x58e1b189d082bf 0x283a0b6c54713cd 0x15040d141758a7e))))) (q (q (q (q (w 0x56e078815a82f3 0x16920c1c54d0489 0x584265418f86c6 0x656357855882c3) (w 0x2e520d1c54d07e1 0xd8c0a441b98b06 0x73e1b883968293 0x76a011c3630045)) (q (w 0xd8c14441d389ea 0x662a7801883ab 0x76e11886c51965 0x2742fc86ad1a52) (w 0x20145938ce50082 0x5d422482770fa6 0x2afc3e789cb1aae 0x104431984f90a7e))) (q (q (w 0x77e1898040813b 0x1020f0c3150081 0xc7c02041ed8612 0x7ee326804083df) (w 0x102100c3210081 0x1ec02042078616 0x1f603e804080f7 0x10203fc07f0081)) (q (w 0x19c020407580ea 0x84612a804080cf 0x10203cc0790081 0x9640204215850e) (w 0x8a614880408437 0x992020c2930081 0x29b4689424184d2 0x19c2122c5f90f86)))) (q (q (q (w 0xa2c05e4127824e 0x1eda05ec01f0fd6 0x1ef43ef858308c6 0x15842b187f1102a) (w 0x2f4000880f0ab6 0x205212cc6b504ab 0x160c07d80d71b12 0x27429f8015169e)) (q (w 0x10441c284f908c6 0x18c4000880f0fbe 0x1fac1b686470f7a 0x2f404a822f003e) (w 0x33200ac2590f6e 0xc9c07487df02b6 0xdb400a823b038a 0x1edc2fc80950726))) (q (q (w 0x2f412a82590c62 0x7c041880f0fd6 0x205200ac1410002 0x1fac376808397a2) (w 0x2e5c3de802b0c8e 0x2f63db80151026 0x1044118826b0cb5 0x7164e58a2701d6)) (q (w 0x8ee32e8d6b0d1d 0x9f411a8b270096 0x25bc11383350f8e 0x104440a85830432) (w 0x7bc01585530c66 0x3ac1b787eb0d6a 0x7743db80151026 0x956000880f017a)))))) (q (q (q (q (q (w 0x2044025823b0461 0x89c3e3823b84fa 0x71410c896f0f56 0x7bc01586330822) (w 0x3ac37685830fd6 0x203c0ee80151026 0x1edc12a80830002 0x1ef2041c0bd03ba)) (q (w 0x152c2a688151716 0x1f7c00a88130106 0x2f60ee8c9c8107 0x3ac3db86330905) (w 0x1ab400a88130fbe 0x4407802b0856 0x22ca12ac0830fe2 0x27407d81071516))) (q (q (w 0x1fc400a88130f6e 0x440787df0106 0x4e405242598056 0x95412c880d1672) (w 0x1fc40f7802b0856 0x204c3ef80eb0106 0x4e6000880f002a 0x20643de84bd0fdd)) (q (w 0x22cc0f4842b0762 0x270411e80a5052e 0x203c356854101d6 0xe4c04187f10002) (w 0x204c3ef86ed102a 0xabc6c84255802a 0x10440e2842b0f82 0x1ef43198aad0bf2)))) (q (q (q (w 0x205412a8b8b0f6e 0x4e43f586ed06de 0x3ac1fe8001101e 0x20c3f887df0a82) (w 0x74a09cc0151026 0x11d466f846d1912 0x205440c84ef0aba 0x191c3f586ed02be)) (q (w 0x8bc31a87bd0056 0x4e440787b7172e 0x1f7c07585410002 0x204c02380830fe2) (w 0x255a00ac095002a 0x7c4aa40478056 0xac209cc00110fa 0x4da0e9c1e1040e))) (q (q (w 0x9ec140425586da 0x1463d5875b00a2 0x8d212cc39319f1 0x5211ac58d0822) (w 0x26009800f0012 0x312007c5530155 0x21ca009c0c90072 0x3d400a40ab96b2)) (q (w 0x4ac0b481651122 0xec415e40c99046 0xf3c1fc40f583aa 0xd6c1ef824083ab) (w 0x1b400a821d025e 0x4ac0b3807700fe 0x14dc5e0844480db 0x8a03fc0010256))))) (q (q (q (q (w 0x292c4e58b33100a 0x7740cb87850f12 0x44d483af0d6a 0x1fa011c01f12a2) (w 0x24ec03fc12b198e 0x22ec04a89a70046 0x22ea011c53b13e6 0x58c04a412f93e6)) (q (w 0x4ac49d8163875e 0x26a431a801f12a2 0x3dc4c781670002 0x18d40b1407780ee) (w 0x3dc036893a81ef 0x345421e81a1131e 0x1dc06f808d0a6e 0x26a447389a7164a))) (q (q (w 0x4bc00f89510002 0x1de0fd86b480db 0x8e29d802300da 0x10dc68a85cd0a65) (w 0x2e42046c08d11ce 0x8e0118879078e 0x8c4cd8db1131d 0x146463040df9312)) (q (w 0x1ab44ec8a6b069e 0x36cc4c740f7848e 0x8e011899b01be 0xc9c07480f70eed) (w 0x269a06fc6350bf2 0xdb444d898f04a2 0x269a07bc01f12a2 0x2602097c93b01da)))) (q (q (q (w 0x254011898901ee 0x8c0ee8aa08047 0x3de0ee86b48047 0x26020b1c10d00a5) (w 0x21e44c7854d146e 0xaa011c53b0046 0x65e4c789510a9a 0x25440cb801f10f1)) (q (w 0x65c0118d60832f 0x8bc6fa8d528047 0x7ee1f389ae8343 0x6fe1eb81bf0145) (w 0xd7411f87ff131d 0x1ac03a8815023a 0x18cc21580230096 0x22208ec0011352))) (q (q (w 0x29ac3e1823f03ba 0x329c6c082270f82 0x13e407d816701ae 0x44d48023013a) (w 0x59e4c789a7023a 0x5940b4806b0ad1 0x15a403a816a82cb 0x22ec0b28121168e)) (q (w 0x19bc413889b03e6 0x13e404a8361064e 0x8c0b3893b131e 0x2604215801f12a2) (w 0x222090c0011352 0x269a044c27d1b6e 0x26a407d8165813a 0x59e4c789810002))))))))) (q (q (q (q (q (q (q (q (w 0x26a44c0811702c9 0x93a08bc98f0002 0x29ac15541658ea6 0x344c65387f301e2) (w 0x18cc2fc8227012a 0x7740f0827c83e7 0x45408781f3043b 0x21044d3811d013a)) (q (w 0x45c49d86e9135e 0x8c47389691176 0x10ac356801f12a2 0x13e400089a91302) (w 0x87208ac167131e 0xa7c000826700d6 0x7740f08228823b 0x4540b38a25023a))) (q (q (w 0x26bc00f82a8823b 0x84404411d823a 0x269c04a87c30726 0x24ec00089a91356) (w 0x2544473823f15ba 0x47408a8981003e 0x96470989a68043 0x7c4a880231afa)) (q (w 0x5841ed89ae83e7 0x77411482070dd2 0x1ac03d881502f6 0x239c337889b03e6) (w 0x260400f89510046 0x59c090898f09f2 0x8408e8115033a 0xf5c1ab406b812a)))) (q (q (q (w 0x474010806b1276 0x8608a816711ce 0x2992035c35d1275 0x269c19c85f90c66) (w 0x2541c98361064e 0x123c3ee407b844e 0x1ae422a84b915ea 0x2b9c52e8ad30d6e)) (q (w 0xd1c4e98a6b1422 0x344c12287f30ff6 0x17e4319809d0822 0x8c4d58969134e) (w 0x26a44c0842b0d5a 0x6744c784f90002 0x4760108227022a 0x2546be8ca7134d))) (q (q (w 0x89c08e806b042a 0x8c08a819d0042 0x13e44c080011352 0x592010c167131e) (w 0xcc379811714d6 0x9140708d7d0fe6 0x18cc04e8ca71a26 0x89c04a89a70bf2)) (q (w 0x10ac356802312d2 0x13e400089a91302 0x1d400b8167131e 0x87442040178042) (w 0x254447386e9135e 0x8403a8167003e 0x7740444033802e 0xc03a80170066))))) (q (q (q (q (w 0x1da00bc0010042 0x2b1200bc0170ac6 0x246c1f588090ec6 0x18dc1238ae91bf2) (w 0x3ca010c36d0856 0x29ac57380338972 0x1fec4e5805100d7 0x3c4070858b0fe6)) (q (w 0x9542318d530822 0x26ac1b6822f131e 0x7c4a881410046 0x26244c086370d5a) (w 0x44d485f9002e 0x328c6aa4017812a 0x10ac31b86ad0492 0x5e00b89a680eb))) (q (q (w 0x31aa044c38d0651 0x35446c7406780ce 0x15fc3628ccd0656 0x297451c850f0cc2) (w 0x1df43bf8a6b1022 0xd0420b84190eee 0x17e431a822f14ae 0x230a08ac4f90d5a)) (q (w 0x1ab40858433166e 0x198411986088217 0x25d40228240822f 0x4440f783191b5a) (w 0x352022c3cf07ea 0x171445b40d589be 0x13a4331868a8223 0x48654e8008823b)))) (q (q (q (w 0x58616382cd04f9 0x220b2c0171335 0x127400441678b26 0x155404280d50412) (w 0x172c00440858b7a 0x2a400440d58336 0x1c006801482f7 0x7b434240078022)) (q (w 0x12da006c20f07f2 0x59443c4011820a 0x66e376893a82cb 0x27ea0f6c4e90011) (w 0x220440f41f39626 0x2852103c3b30756 0x1b5449788ad182e 0x8761938d46842b))) (q (q (w 0x2dda0b3c59102cd 0x5ec06342338726 0x22063c1f519ae 0x80466b80c709c6) (w 0x26f46a989b6818f 0x2e5c42b417b9316 0x173c0e4424f9076 0x4cc27180a90146)) (q (w 0x216a051c00703ea 0x156c03f40a9845e 0x12c0fa80c680ff 0x31e6c18159108e) (w 0x2c420e4c4190715 0x56422a83870852 0x95639587ab155e 0x98e1178df511e9)))))) (q (q (q (q (q (w 0x4ac064c55b0191 0x258c3518b4e84cb 0x972134c635045e 0x33f42c740db81b6) (w 0x3c06d800909d2 0x7b2135c98f0aa6 0x3c69a827381b6 0x1bb42be826a84ef)) (q (w 0x9ee5cb89a684f3 0x2602141c6af1381 0x6fc613428784f6 0x29c12080151a4a) (w 0x24049807300d2 0x1c27980a303ea 0x191c00081330b92 0x25c58a847480d3))) (q (q (w 0x1a432384f30e5e 0x102c4c088550efe 0x6840af83411276 0x8bc31a80ed04c6) (w 0x26a40118393134e 0x21e41b78d4f0002 0x1a42ab828680d3 0xbc0aa406990f2)) (q (w 0xfc03d80410096 0x44d480231302 0x1dfc397887906de 0x3882017cd4f04b2) (w 0x19c133802f00fa 0x77400081f50122 0x232017c93b03c2 0x260407d855716d2)))) (q (q (q (w 0x215405681830176 0x9643bf872f005e 0x311c0f08c511276 0x8c1c985d10086) (w 0x77443c836f1a9e 0x8fc30d402f800e 0x12b407d84b106ba 0x9540a98d830372)) (q (w 0x18cc208872b1002 0x155c2fc8981038a 0xa0c49d86b5134e 0x26bc01788bb012e) (w 0x15fc03481dd0dd2 0x25a44d580230b16 0xdbc6a780011352 0xbe376827910f2))) (q (q (w 0x156c37489f3135d 0x354c58e8cc4807f 0x269c4c0822f0c6a 0x215437489af00da) (w 0x44d48265040a 0x269a021c36d0ab6 0x1abc1238b73189a 0xfc45d80431276)) (q (w 0x3da01fc0011352 0x1bb4017803f0ab6 0x141c0af402f84f2 0x18d411780eb04c6) (w 0x26f44db885d1106 0x13a40dd8cfd0dd2 0x15f400780db0012 0xdb42a983930002))))) (q (q (q (q (w 0x15f413b802f04f2 0x154c07b403f805e 0x226a017c02f007e 0x2404139403f8b1a) (w 0x10e2a985bd0bde 0xfc021858d15c1 0xbc376857d04d6 0xfe0478936805f)) (q (w 0x21e2033c58312a1 0xac07b858304f6 0x1a6017851d00ce 0x263a036c0671299) (w 0x1ee43c807384f6 0x1f6036802b0dce 0x6040cc408d805e 0x2040148027000a))) (q (q (w 0xe8c161821b04fa 0xc344ba835d0546 0x1e12002c00703de 0x24ec1b28cd3038a) (w 0x17ec45d8005004f 0x263c4d3858d1136 0x77437388791352 0x14ac036802b011a)) (q (w 0x15f4034853b0aae 0x1c36a8001005e 0x2ccc0de8122800b 0x1a9c3bb877d13b2) (w 0x7143954029848e 0x18ac0a8408182b2 0x87a046c72b0f56 0x8a4344868f0422)))) (q (q (q (w 0x2cfc11882270cba 0x215402e808d1396 0x7bc565830d0396 0x44d4863303ba) (w 0x1c01589a70822 0x226c2fd88bb004e 0x26a44d38d4f0b1a 0x1f428e858310f2)) (q (w 0x1a429d806d0056 0x1b54000802f000a 0xbc0364005800e 0x1a61cd81b2804f) (w 0xdc447a80611805 0x1142ea8bc480fb 0x46c00085831332 0x6ac0d8408d800e))) (q (q (w 0x2360468ced0b06 0x246214842f0381 0x1b2049c55700ed 0x1b6002802f011a) (w 0x72c4c08081134d 0xc3456581e712f6 0xdc407580011352 0x26a4097800710f2)) (q (w 0x23643c80eb0002 0x7740f78d9f0089 0x33a051c0070002 0x1bdc0d187cb033e) (w 0x25ac08988bb14e2 0x12e450b89b508f6 0x1cac3d58801006a 0x1abc0e481c50f0a))))))) (q (q (q (q (q (q (w 0x28c49d832706ca 0x26042fc86330822 0x226c0468093134e 0x3ac2c6857f0b16) (w 0x21e44d489af131e 0x25440cb89ab12d2 0xbc000800500da 0xd62098056800b)) (q (w 0x104431981c5174d 0x1da44e5811680af 0xe940a783770e56 0x35bc4ba83f501f6) (w 0x17e42468667023a 0x163445b406d800e 0x77c6b7408d910a 0x2532049c00717be))) (q (q (w 0x282443a40a38b1a 0x2b6051888e814f 0x1ddc226806d1b89 0x17c59a8def05ee) (w 0x1604117893704c6 0x6ac31b86a7073a 0x4d44b088971322 0x2e40e580431332)) (q (w 0x3dc015844912f6 0x17bc2df808d0f4a 0x17dc10780a71a5a 0x3c06d800909d2) (w 0x1b62be80050aa6 0x29c036858d0789 0x3dc015820f0892 0x36c00484e90bee)))) (q (q (q (w 0x142a9857d001e 0x19740ae828480db 0x8bc24f868705ee 0x32b4297802c811b) (w 0xbbc17982e906be 0x3ac323808d0cfa 0x16c497894d072a 0x3dc05c80f50c6a)) (q (w 0x254c05681bb1092 0x1b44ad886d12aa 0x36c00484e90bde 0x42a98043001e) (w 0x16017857d000a 0x3e002801f004d 0x7c447801f0145 0xbc002800f04ee))) (q (q (w 0xbec05b40058afa 0x21c0a780fd034a 0x1172007c17100b6 0x2c2c26b86f7006e) (w 0x2bcc0928825060e 0x2ccc59382ff023e 0x184395872d1496 0x1782013c639045e)) (q (w 0x1c743f480b7035a 0xbe26b8af30ec2 0x1784207859d0121 0x1fa4129886f08ba) (w 0x1df43bf8b33164e 0x135c01782fb05fe 0x8bc06c81d900c2 0x3f408180190c72))))) (q (q (q (q (w 0x7dc01a401981ce 0x1c165402f8826 0xde0038bde806b 0x9c2021c0070279) (w 0x1c12f406d800e 0x2360038c38810f 0xc42048c0071761 0x1c6b740a3800e)) (q (w 0x2de0038d62815b 0xc32067c0071b3d 0x1c2fd40db800e 0x116003804481db) (w 0x74a006c0070019 0x1c42040fd800e 0x31417a84be800f 0x2b416782d10026))) (q (q (w 0x85c04383f9079a 0x2cc007401389ea 0x1cbc39d8189031a 0x2cd43be877f0e36) (w 0x38c030822f00be 0x13441f2400f873a 0x13f4217859a810f 0x1fb42878c1b0bc2)) (q (w 0x1cb43988a27164e 0x25dc0ac840d0e56 0x30c2017c02f00c2 0x29ac2878b8f0d3e) (w 0x1cac39484d1144e 0x25dc0ac802f0896 0x1452017c6a700c2 0x91c13740ad9752)))) (q (q (q (w 0x2ce384878d0d4e 0x262c4cc8b97136d 0x104427e8118818b 0x1cac4b98b431496) (w 0x2602008c011020a 0x4245c740e380e6 0x263c6a7813e8207 0x24c00641098046)) (q (w 0x20240e34093841e 0x1a9c05982470f96 0x46e0d78b028227 0x476075839103c6) (w 0x2240a280ff07b1 0xa4101866b043a 0xdc419382470226 0x153407586a700c2))) (q (q (w 0x3fe10282648053 0x26cc4c8854b0225 0x269a089c343087e 0x1b9c4de411f94aa) (w 0x3b444e41238002 0x2c9c11d412f917a 0x25bc10c87c7044e 0x220c4cc80eb0822)) (q (w 0x14ec12686330dce 0x7740f780f70056 0x48e00281231706 0x197411482e50441) (w 0x20446ab8231044e 0x42431984110f8e 0x154c4d389a9131e 0x40f780f70056)))))) (q (q (q (q (q (w 0xbc435a413383ba 0x1428b81230266 0x3ac0a1412383ba 0x264c45f83650822) (w 0x4ce00081391362 0x5344b980250021 0x3ac0ec8105032a 0x21ec4c888bd06ca)) (q (w 0x461a1843f064e 0x9f2012c1ab116d 0x13da01ec229007a 0x1a3c00d86791bb2) (w 0x20ec16684d70d12 0xfd440b86bd006a 0x21fc0678a5d010e 0x356c07087fb0f56))) (q (q (w 0x864689885b01d6 0x94208803d044e 0x4cc00885f90c66 0x17640008343087e) (w 0x175401581ef01ca 0x862008c1dd142e 0x24dc01e80eb044e 0x3254435893f127a)) (q (w 0x3dc01585d50022 0x460ee800103de 0x9f4267804b0159 0x212432e82010d1e) (w 0x2c9c408886f0462 0x25bc10c87c7044e 0x3ac4a98ad50c66 0x252c4368955129a)))) (q (q (q (w 0x77400080e50022 0x18cc14c803c8023 0x175464a81090bf2 0x154c4d389a9131e) (w 0x40f780f70056 0x2d44a8401b83ba 0x48c008801b05e2 0x4600080050a2e)) (q (w 0x6e4d88b971325 0x40a043c0010272 0x44c10187cb0cd2 0x264403080eb0166) (w 0xc9c43d89b3136e 0x91c1a1843f06c6 0x3d44cc40b38d5e 0x21d205ac363172e))) (q (q (w 0x2cc05a888300c6 0x7940f589ce8167 0xdc46ae802f03b2 0x21ec4b689b71322) (w 0x35445998124805f 0x73c20a82b70e5a 0x1f46f78c2502b2 0x1f60308371045e)) (q (w 0xcc40178b9715d9 0x36c6ad40cf8056 0x21ac04d8219049e 0xbc11780cf10ea) (w 0x21c31b80b2805f 0xba059c0e50056 0x2cc19880870c6e 0x44002851701ca))))) (q (q (q (q (w 0xa44c8402f8056 0x2d421f89b3136e 0xa601580870686 0x17c42882f70025) (w 0x225c0e6839d001e 0x28cc05b88b704ea 0xdc44b08991126e 0x145c198802b00c2)) (q (w 0xe7408d400f8aa6 0x2dc45e83c5039a 0x15346ae893d1466 0x1cc2a9800f172e) (w 0xac1b880610052 0x2dc42f400f8c62 0x2e4031825110d6 0x220c43c887b10ea))) (q (q (w 0x3e0158087001e 0x1ca014cb971279 0x21e202fc02b17a2 0xbc007805f17a2) (w 0x42007c011000a 0x1f2007c00f072a 0xd54012402f83b2 0x80a012c105142e)) (q (w 0x1abc01280530186 0x1841b88327048e 0x314410a40258056 0xa449b405f833a) (w 0x264401788b68053 0x562017c63712c2 0x6bc45e872b03b2 0x1841b8802f172e)))) (q (q (q (w 0x214400c8b54805f 0x22dc01380db03b2 0x34b406c89611322 0xe2401780eb01ce) (w 0xcc402f8029008a 0x145c1b88087004a 0x66072802b0002 0xc8c105803710d5)) (q (w 0x20041278d5b031e 0x2a404d82190ffa 0x18dc43d822f1aa6 0x6443f887d10ea) (w 0x44000800501ca 0x1ea00cc02b001e 0x44015801912be 0x3e0088395001e))) (q (q (w 0x26ba008c72b018d 0x77437686e917a2 0x96376800e8033 0x3c00c86e90189) (w 0x9d4466885e804f 0x6ec1068120805f 0x21e42a9825d005e 0x1c24662883b0dd6)) (q (w 0x21d46a987fd0ec6 0x220c43d8637045e 0xdb4013887d10e6 0x6600780010032) (w 0x9f404b804b0101 0x24ec113820118a2 0x60c673834110aa 0x42439587cb0e12)))))))) (q (q (q (q (w 0x26a40118d4f035e 0x257c4c789a71302 0x41b781dd0726 0x9c4af80e2804f) (w 0x640078005004a 0x1bb44af8878804b 0x343c0078019004a 0x1bb400f8b82801f)) (q (w 0x7c14581fa8033 0x35940b440258032 0x4ac35a8467070a 0x2b544a98063125e) (w 0x256c4a8894d0172 0x156c000894b12aa 0x643748027803e 0x208c041402f804a))) (q (q (w 0x84c09580c90016 0x33140c7885d128a 0x1fcc117876314d6 0x18dc0bd89b70ffa) (w 0x26fc4c58999135e 0x9c1b6802f137a 0x156c0008019004a 0x3fc497400b80de)) (q (w 0x2004077818f111e 0x2a442482190ffa 0x18cc04d822f1aa6 0x255c4a689530a92) (w 0x7c000894b12aa 0x662ad80f70dda 0x2e462686af03e5 0x25344a9892f0b7a)))) (q (q (q (w 0x227a012c95512a2 0x264c4d8808504a2 0x941b689851352 0x3dc000801f00fe) (w 0x37ec4be40278ab6 0x1df4066881102b6 0x18d42fc832701d2 0x944042888c805f)) (q (w 0xbc01f893b126a 0xdb40138393023e 0x3dc03f8019004a 0x7c2ad80010016) (w 0x2c3238b6e8017 0x1872002c005001e 0x1a8440087090486 0x89447281af0f96))) (q (w 0x13e4075839d0b1a 0x3e1b281788017 0x38144f6865f0ee5 0x272c4e988f51472) (w 0x8bc39587291496 0x33 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,231),(2,1761333),(3,140200014872726),(4,14631420108),(5,723417223406470014730760077416575579386896333546985824262),(6,1013416031782412328),(7,3579060210200169848857),(8,311308071727776566645832637921253580587358101105221652),(9,1013416031312806033),(10,9798992004),(11,123155570753623),(12,210278573109177575654367953248765311536774122318250002),(13,8485961681204117053465),(14,14362550358),(15,1581209),(16,255046176679795873351960272937),(17,15033172057),(20,6714943635293445890073),(21,1581128),(22,8744801644813093511366),(24,1785062513063979080228054243680278),(25,147289129718618818829664075293381103225669724870661560634766835716),(26,140200686117036),(29,117661167444052),(30,70126183859674299409661992),(31,10268344374),(32,8560081975006121230376),(33,1013416030843011231),(34,1148544361770221751),(35,7181238336),(38,3210116310531607797785),(39,76775349870730777676316873),(40,8437739913246327817891402729422855),(41,31133566345106709893292054),(43,17115859187003900222050919181906550792),(44,3691784816289394450800593925906460),(50,123159664312385),(51,1008911875889078336),(52,11363446580124294914068),(53,176501104040250289020834186620581855902276236087359838752673415172),(54,1148539962448511135),(56,835684),(57,8264573730721838211097),(58,2089330852023400122526418786836487),(59,14497161256),(60,110510113595432),(64,140213118459935948502793742791727529492488),(68,1387141124581662740),(69,77076917031102172746752025),(70,9408911461860494270609),(71,12282175572),(72,1013416030843027613),(73,1013416031312650280),(74,52),(75,1008893188150665249),(76,8302007725051778162845),(78,3800484190580992712726),(79,140202094542912),(81,140202632118431),(82,26297272838395678129823769),(83,85772108275736),(85,7379409281793667956759),(86,2109598406346506572403574967533576),(87,1148541613527785625),(88,68010084109550624679837749),(92,15099961385),(93,217895582830901704302031716372),(94,1008923977698181160),(95,548888),(96,140202430881951),(98,9371846778642715975705),(101,869299743725125656),(104,819712863454699574),(105,262474421489161483201370275844),(106,1148541613729366175),(110,35560763842958842622555928341552267289),(111,2089338279965867190623188763975721),(116,11363649245956488470569),(118,12953313437),(121,2150165698411241641351949769031684),(123,1769512),(124,2089306092919866334079714331009055),(126,12483698728),(133,2089306092920198375465342843650055),(136,1148541615003566110),(138,1182079708640582967405283165759939742068449300),(139,13134550210374361587757),(140,419244493120711739455552024906689547386884),(142,1866199586674939901702699705638920),(147,267917366304858986892813368242517855957049888458981442),(148,8302034752697594519705),(151,106109583212572),(154,835668),(155,250090487439953623464771133460),(156,6845628440),(157,14623272684219933357936463077462712340),(163,1148541614534811808),(164,2150173128771892709854917366718489),(176,1067480666646577192),(177,31133566489222998286213145),(178,123159664394264),(179,123709890871453),(182,255041945365640239257001074710),(186,31133049971391631775154196),(190,77077212197062438848536726),(193,693272114366997164340728242193),(195,15637053512),(197,93393504476329574943653908),(200,6383316631413488566420),(201,1148541613527785629),(202,2089306088687998771623656480251911),(205,123157516656694),(207,767558489734897463723091550235),(211,32521845886947411776451963333634307220798550949924),(212,255041945365640245854876196893),(215,1032469801304868081667202785300),(218,8301759996277893087253),(219,3164273793752528381330420144480278),(226,8458019850899463310195096807710745),(234,1148524020133920928),(237,38094356116212388802497449184277378052343231455253),(238,1908776),(239,106114751766568),(240,11879686184),(246,123709689569486),(247,12953460776),(255,819740900330217526),(256,11879456808),(259,28135088573822375501044360374617825168458323640324),(273,963870386418819095),(274,1531271707766267929),(277,732891939054790170753278222344),(278,1148541614735728785),(281,105563585749045),(282,2190757759856118245109177262514196),(283,1013431975707664541),(284,963817604156563481),(286,217903743264660562530653118484),(290,257522661737848336671320621092),(297,3300651863796167059305211869282711465090924548),(299,93089501971847110858252333),(300,1387144423049437204),(301,123709420126280),(304,17614056011622515865813131335651729439),(305,255046175978761046807904854036),(308,2089338279663561984772033516740628),(319,12544222867120810532889),(321,255042247597059115217592770585),(325,15100747816),(331,26296424243129542303227924),(334,1806001728584532012),(338,93091014622876103306788905),(343,68623504908040331697814292930874253321),(348,314465183129840303072923033622),(349,255042247670922653255986462727),(362,255041944922882352690147565590),(369,126941269622481847775969294),(411,69288118900981029514072215501398286389),(424,819741999438700567),(436,93696104744499372198453273),(445,108202919607636519910301769),(458,7379562404179454894121),(468,14905446628856175190060),(470,2393564522011485351048475358519321),(482,60452046747717564251734041),(485,2393542229418190921537392270819348),(494,1148544363179597958),(497,54502404685479578232721733377042448425),(516,123709689569380),(541,5637734464),(543,1491011),(547,1035945575865442438),(561,31133566511758590756855849),(573,15053020595190753755202),(576,118757456936984),(579,1032467685131204875410242707481),(587,1148541614802854033),(599,886468435123296014099766976591),(604,59489605733910268203474826212166672452),(620,107598235323386772274356229),(621,68010231719514967267852372),(622,119860794826885),(639,103367843513966311968006217),(660,1013430876934627488),(697,7084117225690567483415),(711,17046339649),(737,8302007724501753921695),(745,140201625632927),(771,4649841501463635437129282750597989792340934662),(783,886400735498763035596462563366),(790,14499438108649850052614),(799,126456051982423),(809,35667259745789626152296489),(813,1032472521277227706945060118553),(823,26599504347345279731015709),(846,32644244139403012659912733),(861,732891939128536606404528775175),(864,32702415023542671729326757736682564768141433520132),(882,113260906021007),(887,1751936540138848260),(891,1787965337157812228),(893,1823994134176776196),(895,1842008532686258180),(898,11953868503918762827785),(900,3547445),(901,693273021504043192436775895045),(903,8301899612812734611484),(912,126033542186047456325828627),(919,3514649),(920,3547417),(925,3514653),(935,127555160875089),(943,11363577188362450542617),(945,3547433),(946,76775497453693315990347952),(948,314470321470415540720478142508),(961,26599578147827425514766365),(989,1013431976714281105),(993,13208332683068834390054),(1020,255046177048825345263880806473),(1025,3449191),(1026,3481959),(1032,3481957),(1038,1032473428561865710277509947433),(1039,419245489656327940694835022079388746301444),(1040,419245489656327940694835022079390155702278),(1044,841859680088985406196563836948),(1080,1022565072027804383796517068822),(1107,3800421132487614603289),(1126,93091014645392451370721300),(1127,140203303641295),(1129,8302030241949530955840),(1131,1906761930001980204349307515822105),(1134,99135717629532080812924953),(1176,8560302678878136598664),(1177,26296534923593984560586772),(1196,262470492369558262365773406226),(1220,1646745),(1233,11363487112520941248532),(1242,14610298739071461736514),(1249,8302007725051375820960),(1253,3416421),(1257,3383639),(1258,2810185),(1260,3383607),(1271,11437373174605322559519),(1272,12544200349122673844244),(1274,17281748935912820717339926705188552712),(1279,217903743117077593395873128467),(1294,2548021),(1295,32702415028987521927355516847590023453765615820804),(1298,140200014766230),(1299,3416405),(1300,1032468592268291441402105470996),(1308,13134568225872583925796),(1309,15637200996),(1311,255043456596755788029891911700),(1317,3416373),(1318,1785000614852978297614542898905108),(1319,2793781),(1324,103366958029716727928627222),(1333,3383655),(1337,1819512527466643500),(1340,9408852906269245431961),(1366,12544240881519320178708),(1368,693275741697817789794676277265),(1369,11363464596172743024676),(1375,103366958002694580072947734),(1376,3514711),(1377,126458870415425),(1386,900825484295184448),(1388,262470492295739760873408970758),(1391,314463369556566863255616004127),(1397,168384721212021277863879881550584188087940810641948692),(1402,102762421323925919114084425),(1404,36876222391329613047832605),(1407,1144024264971296837),(1408,15348154995619142377510),(1410,2190757759251544668348219971371016),(1412,6652887868124980829597840403800087),(1424,105565330546713),(1427,3481929),(1429,2089306092920309132505823247015956),(1432,2576128491667288976621953020477446),(1433,3481897),(1436,215427259092119380839597547540),(1437,1785067471473744751977227037753366),(1440,693272719272628829422868439060),(1441,1866199586675567090989660689842196),(1457,1032499118346361608775479500841),(1471,140200014766233),(1477,1843401),(1484,140202632290487),(1495,1013431975707672733),(1507,977381181140566070),(1511,812120101089538250969568321543),(1515,31133234447846165530722324),(1542,103366958029716727928602697),(1549,812120101089506725772310945817),(1552,693273021577870709375000322056),(1553,314463369556634417250026561567),(1559,14905446628855839596585),(1571,140202632143007),(1603,557139212270719285252192338054),(1614,1044958273215201432),(1622,1062977070509400240),(1624,8560262142083443753095),(1637,19607898005298982870083118720111263764),(1638,2474746155116483258299711521964052),(1641,11437553313092724842521),(1644,1035883992945336357),(1645,128452205653178585480462344),(1647,591805464962424588981524570308),(1651,11363577191111229612057),(1658,693273021061361875310730199057),(1663,419244492735331102007930362238493387800582),(1667,37389000046416526616933387022979244052),(1668,1044958822098403437),(1683,93091014604860055328464916),(1686,85765463941141),(1690,1013430876397346969),(1691,11437373172956055117849),(1692,103367843446410118131081241),(1693,869283245211238428),(1704,2150190453584401461496005454520324),(1705,107598198429891477224464425),(1706,846786653429897554816993058823),(1708,140202833535135),(1709,85772108210197),(1716,1013416030842953887),(1723,4807188598122610153037415387267080),(1725,583944149899419076058556067327289436848148),(1730,3969848465594639959279380343780892915039281188),(1737,8458014895210186461862673401413637),(1759,17281748995341499459411999600389816328),(1760,900805693085909013),(1767,8486204891529061244949),(1770,702616523155873813),(1782,711652309847171095),(1787,5679292592766212039651323606720537),(1792,13135149190224514719780),(1793,106115624206369),(1811,15033073729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569932 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x207a012c4f915f1 0x1da436d86cf0782 0x20dc38580690112 0x1f5c56087310e12) (w 0xae469c858b0afe 0x42c08386b70b62 0x352013c0eb09f2 0x5da017c3e1046e)) (q (w 0x140439081850ad6 0xa7453987350df6 0x17e1b180de806f 0x18e12c8a4f1559) (w 0x2532017c5c5005d 0x1846df406f803e 0x7c4ab407b86e2 0x7c4a9407d90fe))) (q (q (w 0x1bc43a407f90f6 0x20e011823c80df 0x1da00ec01d10ed 0x15043c140778aba) (w 0x7c4a540859642 0xd8c07c401f90e6 0x4b400a4087864e 0x565128131144a)) (q (w 0xd41e981df0121 0x2462a08b2a806b 0x26e4c58d591169 0x3201fc03f10e9) (w 0x144c64035806a 0x10c14f803c8153 0x334c45c803d9ad2 0xd0c3af877713b2)))) (q (q (q (w 0x27c4d281dd0002 0xac224856503de 0x144a780f70282 0x3741fd40438152) (w 0x24e40218389073a 0x15340f7809f134a 0x2a4002894f0056 0x1743a780ac8087)) (q (w 0x18cc1ce82350b1a 0x267444c88530822 0x159402180930026 0x3dc0f784490a9a) (w 0x267c0a0894f0056 0x2a407580050002 0x27e374804383ba 0x1a3c2be865d0315))) (q (q (w 0x214c0f084f5092e 0x17140c18c4700da 0xa0c3bf88b90e5e 0x3ac000899f19ce) (w 0x1941b7839303ba 0x2694054854d0086 0x1a3a056c09f000a 0x13d4100800702c2)) (q (w 0x1740a9885301f6 0x714040872b0096 0x2b449c899d0116 0x267c2a6809f134a) (w 0xdbc0ee80eb0002 0x14054804300ca 0x14021806504b6 0x253c11c802a800f))))) (q (q (q (q (w 0x1a021c007000a 0x2692045c0050472 0x1ba42368cb107ba 0x13bc4ce82630816) (w 0x22c4bf86470aba 0xdc4021839300ca 0x267c05480eb000e 0x2f2003c001000a)) (q (w 0x10e0a080050892 0xa5c11e83a71c05 0xfec3738d3a80cb 0x10ea045c389073a) (w 0x3b469640438086 0x2b7c04588b700ca 0x10ac2a381ef06ca 0xac00380011326))) (q (q (w 0x225c1ce8064813f 0x27c4cc80351a5a 0x1dc2a3803b126e 0x1c002802b03de) (w 0x192021c043129a 0x3ac1b28c230116 0x340ff40778a82 0xd442d880b10572)) (q (w 0x774000803d115a 0x140a080f70aca 0x7bc03b802b0892 0x174582400d800e) (w 0x10ac2fc84110c66 0x150444f889d107a 0x4c3b2865d004a 0x1b5435b800d0126)))) (q (q (q (w 0x1c2a081dd0002 0x50407b856503de 0x360158449000a 0x16340328bd7127d) (w 0x962a080eb073a 0xfd40e583a70795 0x3ac032838907f6 0xd444640658a82)) (q (w 0xd440128065128a 0x96000863f007a 0x7bc5cc85e703a9 0x18cc02e8d76806b) (w 0x21743b2842b0bf2 0xd44de89b715fe 0x159400680250026 0xac07b81ef0892))) (q (q (w 0x7740a08001000a 0x22ba006c0070a82 0x165c2d186e107c2 0x256c4e9857314b2) (w 0x3c37387c1125e 0x13e403389510a1e 0x2554003854101d6 0x4e0008043001a)) (q (w 0xe341cd824b006d 0x2ce459d87cf0826 0x28fc55f8175014a 0xaec08680eb0856) (w 0x9627c83270a82 0x13bc2e188d30bed 0x1c3c012894b0aba 0x44aa8947115e)))))) (q (q (q (q (q (w 0xc9c3c1888f12ae 0x2c840038541125e 0x67c3908118804b 0x1f3c3c5877f0826) (w 0x35ec04e81751672 0x1ab4075842b157e 0xc9c2a082bb021a 0x234c683403589f2)) (q (w 0x252c2ae84ef119e 0x94611895b006a 0x2c841938783111e 0x150407581dd125e) (w 0x44aa8947000e 0x4c021800d12ae 0x10ac1578cda804b 0x17e431987c10f8e))) (q (q (w 0x254c56a88291296 0x4c01283431716 0x4006894712aa 0x10c2a080eb09f2) (w 0x92c182400d800e 0xfbc67a8cff0f86 0x1e543948777100a 0xea469b88710f12)) (q (w 0xc9c0ca842b021a 0x389c006401386de 0x8e2a28022804b 0x1e543bb825707dd) (w 0x444370403590e2 0xd41d383af006f 0x18b437d87750026 0x65405d80e701b2)))) (q (q (q (w 0xe4c086832706de 0x22009c42b132a 0x8b434680358cf2 0x171411b84f50402) (w 0x75c0f488b710a2 0x1ba444b89990026 0x340ee899305aa 0x4340128001087e)) (q (w 0x1241ee4013800e 0xbdc23980438082 0x30841f782270096 0x292c39787951566) (w 0xebc3c2878b13b2 0x34b40c988b706d2 0x1437480bb1332 0x431f836f03ba))) (q (q (w 0xe4c003810d064e 0x25f4277855d001a 0x225a024c0250026 0x78c2fb86e909b6) (w 0x13bc02480658396 0x34009897d0aba 0xe9c01b4013804a 0x10a01bc2971266)) (q (w 0x1a340168cdf08c2 0xfbc11382f7195a 0x276452587951566 0x22dc1b483af0f0a) (w 0x266401b8d2d0326 0xdbc0ee80050dd2 0x14ec19380010c7e 0x25f4277800d0726))))) (q (q (q (q (w 0x9400380130a8e 0x151c4be84ef00ca 0x3400380130a76 0x11ba009c937004a) (w 0x1e40048447083e 0x5426e85d30006 0x77400080c107c2 0xec2ae8e268007)) (q (w 0x77400280130d6a 0xfb40414013801a 0x1bb4075893b052e 0x56003800d0726) (w 0xaba012c6e90019 0x47435087c101a2 0xfa42c68085044a 0xb621f854106de))) (q (q (w 0x133c02e80571279 0x171424b85f3108e 0x6bc008403783f2 0x223401b857d0b22) (w 0x1504075836f005a 0x10ac66582230726 0x3ac27c836f000a 0x251449f80150a82)) (q (w 0x4c000863f009a 0x460128007001a 0x22340f08d090d39 0x7742e281930146) (w 0xb41a88aea805b 0x4449a8bc709de 0x150407584f906de 0x251400a83930dda)))) (q (q (q (w 0x1c0068013009a 0x2ebc01a4011804a 0x171427a822d011a 0x7a444688ad108e) (w 0x440e581e303ae 0x54012804d128a 0x4c00681dd000e 0x162c6c980d28023)) (q (w 0x332c39585ab0656 0x2d0446b8a4d1686 0x1ab445d8107002b 0x26ac4d389af0006) (w 0x40028c9d1586 0x13e41b781dd0282 0xe4c376854101d6 0x4400680070026))) (q (q (w 0xabc3e0402d804a 0x17e455686330102 0x3ac4bc89bd136e 0x196c39540358a82) (w 0xdbc45f89b11682 0x2c0201bc39301d6 0xd7445e823f038a 0x10e2a080fb020e)) (q (w 0x10ac02186ad1995 0x401a8d59006e 0x150407584f906de 0x2ac00a40358686) (w 0x262c3568d59116a 0xd44c289871306 0x4012802d1716 0x3ac27c836f0282))))))) (q (q (q (q (q (q (w 0x1c00983930a82 0x25a00ac011001a 0x77464e89af0006 0x18cc3d58b088007) (w 0x2bfc21581c5013a 0xb62a089bd136e 0xdc021809d1179 0xdbc000802d1ab2)) (q (w 0xc5c5809b03ae 0x4400a81d7004a 0x50400280130dda 0x264a001c00d000e) (w 0x364dc893f0292 0x27c460d84d31369 0x1f3c3e98a27164e 0x4e45380288023))) (q (q (w 0x449f800f1325 0xc0038013000e 0xc0008007001a 0x3600180070026) (w 0x3e00180010035 0x24bc086805312a5 0xac003800112aa 0x2b0a009c003001a)) (q (w 0x3400089851716 0x58c4c840158026 0x4c0018007009a 0x56009819b002a) (w 0x2e2c49a804d12f9 0x1c0068013002a 0x27fc00c8156801b 0xdea009c371045e)))) (q (q (q (w 0x12bc3b4847b0caa 0x29ac044806909fe 0x1cac3948a4b13a6 0x1841b8807b02b2) (w 0x7c200ac42b0c6e 0x2cc40058c0d0022 0x41c21586370d52 0x1bfc00a86f70e96)) (q (w 0x13e41b8810b0826 0x244206816d0202 0x2444d983ff01d6 0x3c01d80eb026e) (w 0x3400183710892 0x4600280070dce 0x13c08a80990465 0x3ac2ae88af12a6))) (q (q (w 0x254432384ef004e 0x11c4aa8947129a 0x4008802b1296 0x1aa436a800306e2) (w 0x10ea008c0070dce 0x4400ac5470a82 0x1401d4011800e 0x4200cc449001a)) (q (w 0x2d8c4b640118dd2 0x237431b87ab008a 0xffc4b8894712f2 0xc1b880070002) (w 0x10ea00dc011001a 0x4bc1ca40258032 0x5b4085800b020e 0x26cc35686370856))))) (q (q (q (q (w 0x112400d8137001e 0x13e400183710282 0x2e01280eb000e 0x287a007c5a30759) (w 0x18d42fc8d2709b2 0x22bc046866712a6 0x1a442484f3001e 0x1c2453588111562)) (q (w 0x1f2c3e087c70e62 0x3ac001837104fe 0x191c4a38047004a 0x1ab4008895b1296) (w 0x4005802b12aa 0x32c41ee400f800e 0x254c134840b08da 0x3c4a8855d09de))) (q (q (w 0x252c4ad89550c8e 0x94075800b0056 0xc1b88001000a 0x2e00380150022) (w 0x1c241158d510549 0x163408e400f8ec6 0x121c4ac8cca802b 0x1cac2d586970656)) (q (w 0x75c6fb88d7149a 0x227c01788bf020e 0x44dc89bd1352 0x3ac27c8011001a) (w 0x1c00a86ed0726 0xdc400580610032 0x44062401b8006 0xf12012c0030892)))) (q (q (q (w 0x340018073005e 0x22f400586ed0892 0x6c0b68107004a 0x640758137002a) (w 0xc1b8800700c2 0x1bb400540158016 0x292c4e581a68033 0x1cac2d785ab05f2)) (q (w 0xdc4610801313ea 0x41c2fc8635045e 0x8344e1401383ae 0x16c498847310a2) (w 0x75c0db80130096 0x35641c988b7020e 0x15742778991045e 0x25840c3897d131e))) (q (q (w 0x1c09a80191332 0x44006800306e2 0x26da009c0150016 0x26f44df8979022a) (w 0x4400183710002 0x2c003839301d6 0x4544d340198026 0x35644d489ab12d2)) (q (w 0x3400183710002 0x1c376839301d6 0x6600c80130016 0x2d0401886070e55) (w 0x336409d401b83ae 0x961b88001117e 0x25b445e81070035 0x45200dc39301d6)))))) (q (q (q (q (q (w 0x9a409d83ff1182 0x94085801b045e 0x13e407583930032 0xdc400380150026) (w 0x3332009c00b0006 0x1bbc280832b0d7e 0x197c02a87050f3a 0x1cbc35d8a39029e)) (q (w 0x1df43bf8b331022 0x1ab41b882630682 0x17e431a822f03ae 0x15044be40158726) (w 0x6600980070a8e 0x44e58d851039 0x18d411784ef06e2 0xe4c00181351322))) (q (q (w 0x6432380050046 0x1c00985410a76 0x1ff4700401b8016 0xa0417b800f195a) (w 0x52c00d875b050a 0xe4c083801501ce 0x264445b822f0c6a 0x64323899512c2)) (q (w 0x8c09a89991ab2 0x2c00985470a82 0xc1b8800d0022 0x1e0378003800e) (w 0x2e00186ed00dd 0xc00e802110f5 0x844c8400d800a 0x3e0038135007e)))) (q (q (q (w 0x4600086e91379 0x3a4009ca1d13dd 0x7400089b1117e 0x7200ac0050006) (w 0x21d41458005001e 0x4c45b400f8006 0x26644c880af01d2 0xe4c007897d0dd2)) (q (w 0x1bc43a803f0516 0xc00e800b02ca 0x2c9c093400b800a 0x1f1c2cc859f14d6) (w 0x18cc57a87f90f82 0x2fc09c807f0856 0x1fa009c58309f2 0x168400940198006))) (q (q (w 0x160c09c80190ff2 0x2c0028003003a 0xf46f640138dda 0x32c1ad40198686) (w 0x27407d801910d6 0x7443681ef10f6 0xa2c43e81dd0016 0x4002801302ca)) (q (w 0xe402040198006 0x70c64381910dca 0x1b407e817f045a 0x2ebc623817d0012) (w 0x6d46ad85c5119e 0x9846f6888301ae 0x21fc0ee86e900c6 0x27407d80190726))))) (q (q (q (q (w 0xa2c43e801d10f6 0x4002801302ca 0x2bd200dc00b0006 0x272c19b8a2903b6) (w 0x9143e18801144e 0x6c435835d047e 0x17e404e863301f6 0x641c9887b0822)) (q (w 0x4145887d0d5a 0x59400e800b09f2 0x6600280030026 0x158469a852903d9) (w 0x1fec124806a8037 0x38407882450fe6 0x8bc6a985f90b16 0x1fc23181370822))) (q (q (w 0x1f409c86ad0c6e 0x6405c801d0016 0x14001801302ca 0x4006887c8047) (w 0x4a4204400d8006 0x22f402c85c514f2 0x10ac04386e9136e 0x19bc1a1839300e2)) (q (w 0x342b0801d09f2 0x59400580190046 0x9600280030026 0x51c11b81290011) (w 0x373c00881fd0b8a 0x9409b8021002a 0x2e4000800d0ac2 0xe4c00981650032)))) (q (q (q (w 0xc00e800b0046 0x2841714009800a 0x81c401866d185e 0x187456c86fb1042) (w 0x1a841958d5100ea 0xcec4d180890826 0x13e405f8a4b1452 0xe4c00981650172)) (q (w 0x1ab443f800b0046 0x18dc002801d0856 0x64001800110fa 0x1eec56c83e2801b) (w 0x35542cb85af021e 0x1eac3e78c0d157e 0x10ac356844909f2 0x27545e740118c6e))) (q (q (w 0x8631b86ad1aaa 0x1a8430f826d0671 0x115422d84b90962 0x30343e98b27100a) (w 0x142401080f30b5e 0x292c00680e101e2 0x29c01788610022 0x13e42be858b0afe)) (q (w 0xe4c00981650172 0x21ac43f800b0046 0x7421586ad0012 0x443e8637000a) (w 0x21ea006c0190006 0x3444140118006 0x21f400884630dd2 0xc00e800b0002)))))))) (q (q (q (q (q (w 0x360118019000a 0x1d6c0b5804b04a5 0x373c40e80510412 0x8bc06b80e101e2) (w 0x18c451d81370822 0x2e405f80010d6a 0x2c01183930032 0x59400685610012)) (q (w 0x4600280030026 0x864db86e90045 0x15842f885b70035 0x8240a381670412) (w 0x22f40d4889d0037 0x74010893d16fe 0x158400480230016 0xc0098165001a))) (q (q (w 0xca004c011000a 0x1442c587ab1002 0x194c07080f1103a 0x104411785f908c6) (w 0x10ac31b8009026e 0x8c1c980110d5a 0x4c0b280190172 0x14001801d0016)) (q (w 0x21b437681648013 0x1400180090056 0xc00488731716 0x464c48982801b) (w 0xc0048989003d 0x5c3768013801a 0x340028003003a 0x24374898a802f)))) (q (q (q (w 0x6600689890026 0x8600089891309 0x6a011c00d0012 0x370408a401b8ac2) (w 0x2405f89871306 0x4c1c9828b0172 0x14001801d0016 0x5c00c801b0046)) (q (w 0x260068989001a 0xc00e853d00dd 0x7a005c009000a 0x594003853f1716) (w 0xc00e80090016 0x2e2c78007800a 0x262a006c6e9000d 0x14f40b2800d1716))) (q (q (w 0xc00e800b0a7e 0x21d2005c009000a 0x24002801d0a7e 0x14ec00184810006) (w 0x17c4c1400d8012 0x23c29d80f7126a 0x150c29e8135001a 0x240028003003a)) (q (w 0x344c480070726 0x7429f800e8027 0xc00981650012 0xe4402f400f800a) (w 0x7409a8991112e 0x2429d80f7000e 0xc00981650036 0x5e006800b000a))))) (q (q (q (w 0x44c280af0029 0x3c004853b01ee 0x4c0b280070726 0x3400580050006) (w 0x2bc49988bc8003 0x402f89831baa 0x1c00e80170726 0x6c004853b01ee)) (q (w 0x14001801302ca 0x6007800d0016 0x5bc0b880d30d81 0x45c0e8818902e6) (w 0x29ac408873b116a 0x1ddc3be877f16fe 0x98c4668419082e 0x22546e089350b1a))) (q (q (w 0xe4c1b680bf130e 0x59400d8007007e 0xc00e86ad0026 0x8431a85f9000a) (w 0x44004853b01ee 0x3c006800b0002 0x4a800d1312 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h62 h64 h92 h120 h122 h124
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569932 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3786,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z812,(R u37 (R u1 Z1672 1) 37),Z2548⟩,⟨⟨Z189,Z3935,Z189,Z189⟩,Z1013,(R u101 Z1891 101),(R u120 Z2891 120)⟩,⟨⟨Z516,Z4021,Z516,Z516⟩,Z1196,(R u57 Z2080 57),Z3328⟩,⟨⟨(R Z670 u69 69),Z4105,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1470,(R u62 Z2339 62),Z3570⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R u1 Z849 1) 21),(R (R Z1762 u106 106) u114 114),Z2626⟩,⟨⟨Z320,Z3955,Z320,Z320⟩,(R u85 Z1061 85),(R u101 Z1936 101),(R u57 Z2927 57)⟩,⟨⟨Z543,(R Z4040 u90 90),Z543,Z543⟩,(R u120 Z1227 120),Z2193,Z3401⟩,⟨⟨Z727,Z4127,Z727,Z727⟩,Z1529,Z2388,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3899,(R u65 Z126 65),(R u65 Z126 65)⟩,Z941,Z1808,(R u124 Z2681 124)⟩,⟨⟨Z400,Z3975,Z400,Z400⟩,(R u21 Z1086 21),(R u101 Z1988 101),(R u64 (R u62 Z3161 62) 64)⟩,⟨⟨Z565,Z4059,Z565,Z565⟩,(R Z1314 u58 58),Z2227,Z3462⟩,⟨⟨Z771,Z4161,Z771,Z771⟩,Z1573,Z2416,Z3707⟩⟩,⟨⟨⟨Z161,Z3919,Z161,Z161⟩,Z982,Z1848,(R u62 Z2771 62)⟩,⟨⟨Z469,Z3997,Z469,Z469⟩,(R u21 Z1144 21),Z2046,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z609,(R Z4081 u106 106),Z609,Z609⟩,Z1395,(R u124 Z2268 124),Z3514⟩,⟨Z788,Z1598,Z2457,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,Z816,(R u101 (R u65 Z1698 65) 101),(R Z2563 u58 58)⟩,⟨⟨Z261,Z3943,Z261,Z261⟩,Z1022,(R u101 Z1901 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z520,Z4025,Z520,Z520⟩,Z1213,Z2135,Z3339⟩,⟨⟨Z694,Z4109,Z694,Z694⟩,Z1500,(R u62 Z2345 62),Z3577⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,Z894,Z1771,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z335,Z3963,Z335,Z335⟩,(R u85 Z1066 85),(R u101 Z1941 101),(R u57 Z3011 57)⟩,⟨⟨Z547,(R Z4044 u90 90),Z547,Z547⟩,(R u57 Z1242 57),Z2201,Z3432⟩,⟨⟨Z737,Z4134,Z737,Z737⟩,Z1554,Z2394,Z3652⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3903,(R u65 Z130 65),(R u65 Z130 65)⟩,Z946,Z1818,(R u124 (R u120 Z2691 120) 124)⟩,⟨⟨Z405,Z3982,Z405,Z405⟩,(R u85 Z1107 85),(R u101 Z1998 101),(R u62 Z3168 62)⟩,⟨⟨Z579,Z4066,Z579,Z579⟩,Z1362,Z2234,Z3470⟩,⟨Z775,Z1583,Z2421,Z3713⟩⟩,⟨⟨⟨Z174,(R Z3923 u90 90),Z174,Z174⟩,Z989,Z1862,Z2823⟩,⟨⟨Z474,(R Z4001 u114 114),Z474,Z474⟩,(R u85 Z1159 85),(R u120 Z2051 120),(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R Z616 u92 92),Z4085,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1400,(R u37 Z2278 37),Z3521⟩,⟨Z794,Z1606,Z2472,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,Z820,Z1726,Z2594⟩,⟨⟨Z287,Z3947,Z287,Z287⟩,(R Z1037 u92 92),(R u37 Z1908 37),(R u57 Z2919 57)⟩,⟨⟨Z528,Z4029,Z528,Z528⟩,(R u120 Z1218 120),(R Z2141 u58 58),Z3372⟩,⟨⟨Z718,(R (R Z4116 u106 106) u114 114),Z718,Z718⟩,Z1512,Z2359,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,Z899,Z1782,Z2647⟩,⟨⟨Z365,Z3967,Z365,Z365⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),(R u57 Z3015 57)⟩,⟨⟨Z555,Z4051,Z555,Z555⟩,Z1291,(R (R Z2217 u105 105) u123 123),Z3439⟩,⟨⟨Z747,(R Z4141 u114 114),Z747,Z747⟩,Z1560,Z2401,Z3658⟩⟩,⟨⟨⟨Z151,(R Z3907 u106 106),Z151,Z151⟩,Z959,Z1828,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z434 65),Z3986,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1111 85),Z2016,(R u62 Z3178 62)⟩,⟨⟨Z587,Z4070,Z587,Z587⟩,Z1366,Z2254,Z3495⟩,⟨Z780,Z1587,Z2427,Z3719⟩⟩,⟨⟨⟨Z178,Z3927,Z178,Z178⟩,Z997,Z1868,(R Z2830 u56 56)⟩,⟨⟨Z479,Z4007,Z479,Z479⟩,(R u85 Z1169 85),Z2055,Z3318⟩,⟨⟨Z621,Z4089,Z621,Z621⟩,Z1408,(R u37 Z2291 37),Z3539⟩,⟨Z801,Z1634,(R Z2484 u128 128),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3841,(R u1 Z36 1),(R u1 Z36 1)⟩,Z825,Z1732,Z2616⟩,⟨⟨Z300,Z3951,Z300,Z300⟩,(R Z1041 u92 92),(R u37 Z1915 37),(R u57 Z2923 57)⟩,⟨⟨Z532,(R Z4036 u90 90),Z532,Z532⟩,(R u120 Z1223 120),Z2179,Z3394⟩,⟨⟨Z722,(R Z4123 u106 106),Z722,Z722⟩,Z1517,Z2383,Z3619⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,Z908,Z1797,Z2663⟩,⟨⟨Z379,Z3971,Z379,Z379⟩,(R u21 Z1080 21),(R u37 Z1972 37),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z561,Z4055,Z561,Z561⟩,(R Z1310 u58 58),(R (R Z2222 u105 105) u123 123),Z3454⟩,⟨⟨Z762,Z4148,Z762,Z762⟩,Z1566,Z2412,Z3665⟩⟩,⟨⟨⟨Z157,Z3911,Z157,Z157⟩,Z970,Z1841,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z462,Z3993,Z462,Z462⟩,(R u21 Z1131 21),(R Z2035 u56 56),(R u64 Z3221 64)⟩,⟨⟨Z591,Z4074,Z591,Z591⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2258,Z3508⟩,⟨Z784,Z1592,Z2435,Z3735⟩⟩,⟨⟨⟨Z183,Z3931,Z183,Z183⟩,Z1006,(R u37 Z1875 37),(R u120 Z2840 120)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4017 u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,Z1187,(R u57 Z2067 57),Z3323⟩,⟨⟨(R Z644 u5 5),Z4101,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1449 21),(R u101 Z2317 101),Z3564⟩,⟨Z807,(R (R Z1657 u92 92) u128 128),(R u57 Z2490 57),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3787,(R u65 Z19 65),(R u65 Z19 65)⟩,Z813,(R u37 (R u1 Z1677 1) 37),Z2553⟩,⟨⟨Z190,Z3939,Z190,Z190⟩,Z1014,(R u101 Z1892 101),(R u120 Z2892 120)⟩,⟨⟨Z517,Z4022,Z517,Z517⟩,Z1199,(R u57 Z2083 57),Z3331⟩,⟨⟨Z671,(R Z4106 u114 114),Z671,Z671⟩,(R u85 Z1475 85),(R u62 Z2341 62),Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R u65 Z862 65) 85),(R (R Z1763 u106 106) u114 114),Z2627⟩,⟨⟨(R Z326 u5 5),Z3956,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1062 85),(R u101 Z1937 101),(R u57 Z2928 57)⟩,⟨⟨Z544,(R Z4041 u90 90),Z544,Z544⟩,(R u120 Z1228 120),Z2194,Z3403⟩,⟨⟨Z734,Z4128,Z734,Z734⟩,Z1540,Z2389,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3900,(R u65 Z127 65),(R u65 Z127 65)⟩,Z943,Z1813,(R u124 Z2682 124)⟩,⟨⟨Z401,Z3976,Z401,Z401⟩,(R u85 Z1103 85),(R u101 Z1995 101),(R u64 (R u62 Z3162 62) 64)⟩,⟨⟨Z570,Z4060,Z570,Z570⟩,Z1341,Z2228,Z3463⟩,⟨Z772,Z1577,Z2417,Z3708⟩⟩,⟨⟨⟨Z164,Z3920,Z164,Z164⟩,Z983,Z1849,(R u120 Z2795 120)⟩,⟨⟨Z471,Z3998,Z471,Z471⟩,Z1154,(R u120 Z2047 120),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z612 u92 92),(R Z4082 u106 106),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1396,(R u124 Z2269 124),Z3515⟩,⟨Z789,Z1599,Z2465,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,Z817,Z1712,(R Z2565 u58 58)⟩,⟨⟨(R Z270 u5 5),(R Z3944 u90 90),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1025,(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z521,(R Z4026 u114 114),Z521,Z521⟩,(R u120 Z1215 120),(R Z2138 u58 58),Z3341⟩,⟨⟨Z696,Z4113,Z696,Z696⟩,Z1501,(R u62 Z2346 62),Z3578⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,Z896,Z1773,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z349 u69 69),(R Z3964 u90 90),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1068 85),Z1958,(R u57 Z3012 57)⟩,⟨⟨Z548,(R Z4045 u90 90),Z548,Z548⟩,(R u57 Z1245 57),Z2203,Z3433⟩,⟨⟨Z740,Z4135,Z740,Z740⟩,Z1556,Z2395,Z3653⟩⟩,⟨⟨⟨Z141,Z3904,Z141,Z141⟩,Z954,Z1819,(R u120 Z2692 120)⟩,⟨⟨Z406,(R Z3983 u90 90),Z406,Z406⟩,(R u85 Z1108 85),(R u101 Z1999 101),(R u64 (R u62 Z3172 62) 64)⟩,⟨⟨Z580,Z4067,Z580,Z580⟩,Z1363,Z2236,Z3471⟩,⟨Z777,Z1584,Z2424,Z3715⟩⟩,⟨⟨⟨Z175,Z3924,Z175,Z175⟩,Z991,Z1863,Z2824⟩,⟨⟨Z475,(R Z4002 u114 114),Z475,Z475⟩,(R u85 Z1166 85),Z2052,(R u64 Z3274 64)⟩,⟨⟨(R Z617 u92 92),Z4086,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1402,(R u37 Z2285 37),Z3522⟩,⟨Z795,Z1608,Z2476,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,Z821,Z1727,Z2598⟩,⟨⟨Z288,Z3948,Z288,Z288⟩,Z1038,(R u37 Z1910 37),(R u57 Z2920 57)⟩,⟨⟨Z529,Z4033,Z529,Z529⟩,Z1219,(R Z2142 u58 58),Z3375⟩,⟨⟨Z719,(R Z4117 u106 106),Z719,Z719⟩,(R u62 Z1513 62),Z2370,Z3610⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3882,(R u1 Z102 1),(R u1 Z102 1)⟩,Z901,Z1785,Z2650⟩,⟨⟨Z369,Z3968,Z369,Z369⟩,Z1076,(R u37 Z1962 37),(R u124 (R u122 Z3092 122) 124)⟩,⟨⟨Z557,Z4052,Z557,Z557⟩,Z1296,(R Z2218 u105 105),Z3445⟩,⟨⟨Z749,(R Z4142 u114 114),Z749,Z749⟩,Z1561,Z2406,Z3660⟩⟩,⟨⟨⟨Z152,Z3908,Z152,Z152⟩,Z962,Z1833,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z443 65),Z3987,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1112 85),Z2018,(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨Z588,(R Z4071 u114 114),Z588,Z588⟩,Z1367,(R u124 Z2255 124),Z3500⟩,⟨Z781,Z1588,Z2428,Z3721⟩⟩,⟨⟨⟨Z180,Z3928,Z180,Z180⟩,Z999,Z1869,(R u120 Z2837 120)⟩,⟨⟨Z481,Z4008,Z481,Z481⟩,(R u85 Z1170 85),(R u120 Z2056 120),Z3319⟩,⟨⟨Z622,Z4090,Z622,Z622⟩,Z1411,(R u37 Z2296 37),Z3545⟩,⟨Z804,Z1640,(R Z2485 u128 128),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R u1 Z836 1) 21),Z1734,Z2617⟩,⟨⟨Z305,Z3952,Z305,Z305⟩,(R u21 Z1050 21),(R u101 Z1932 101),(R u57 Z2924 57)⟩,⟨⟨Z539,(R Z4037 u90 90),Z539,Z539⟩,(R u120 Z1224 120),Z2188,Z3395⟩,⟨⟨Z723,Z4124,Z723,Z723⟩,(R u62 Z1518 62),Z2385,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3895,(R u65 Z116 65),(R u65 Z116 65)⟩,Z921,Z1799,(R u124 (R u120 Z2678 120) 124)⟩,⟨⟨Z385,Z3972,Z385,Z385⟩,(R u21 Z1081 21),(R u101 Z1985 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z562,Z4056,Z562,Z562⟩,(R Z1311 u58 58),Z2223,Z3456⟩,⟨⟨Z766,Z4149,Z766,Z766⟩,Z1570,Z2413,Z3668⟩⟩,⟨⟨⟨Z158,Z3913,Z158,Z158⟩,Z971,Z1842,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z463,Z3994,Z463,Z463⟩,(R u21 Z1133 21),Z2042,Z3237⟩,⟨⟨Z598,Z4078,Z598,Z598⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u124 Z2259 124),Z3509⟩,⟨Z785,Z1595,Z2437,Z3737⟩⟩,⟨⟨⟨Z184,(R Z3932 u114 114),Z184,Z184⟩,Z1007,(R u37 (R Z1888 u5 5) 37),(R u120 Z2841 120)⟩,⟨⟨Z512,Z4018,Z512,Z512⟩,Z1188,(R u57 Z2070 57),Z3325⟩,⟨⟨Z645,Z4102,Z645,Z645⟩,(R u21 Z1452 21),(R (R Z2325 u105 105) u125 125),Z3566⟩,⟨Z809,(R (R Z1658 u92 92) u128 128),Z2511,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,Z814,(R u37 (R u1 Z1678 1) 37),Z2557⟩,⟨⟨Z247,Z3940,Z247,Z247⟩,Z1015,(R u101 Z1895 101),(R u120 Z2904 120)⟩,⟨⟨Z518,(R Z4023 u106 106),Z518,Z518⟩,(R Z1205 u56 56),Z2121,Z3335⟩,⟨⟨Z675,Z4107,Z675,Z675⟩,(R u85 Z1481 85),Z2342,Z3574⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R u65 Z868 65) 85),Z1765,Z2630⟩,⟨⟨Z331,Z3960,Z331,Z331⟩,(R u85 Z1064 85),(R u101 Z1939 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z545,(R (R Z4042 u90 90) u114 114),Z545,Z545⟩,Z1229,Z2195,Z3410⟩,⟨⟨Z735,Z4132,Z735,Z735⟩,(R (R Z1551 u90 90) u126 126),Z2390,Z3645⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3901 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,Z944,Z1814,Z2683⟩,⟨⟨Z403,Z3980,Z403,Z403⟩,(R u85 Z1104 85),(R u101 Z1996 101),(R u62 Z3166 62)⟩,⟨⟨Z573,Z4064,Z573,Z573⟩,Z1349,Z2230,Z3465⟩,⟨Z773,Z1580,Z2418,Z3710⟩⟩,⟨⟨⟨Z172,Z3921,Z172,Z172⟩,Z985,Z1853,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z472,Z3999,Z472,Z472⟩,(R u85 Z1156 85),(R u120 Z2049 120),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z614 u92 92),Z4083,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1397,(R Z2271 u106 106),Z3517⟩,⟨Z790,Z1603,Z2466,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,Z818,Z1723,(R Z2566 u58 58)⟩,⟨⟨Z284,Z3945,Z284,Z284⟩,Z1034,Z1905,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z522,Z4027,Z522,Z522⟩,Z1216,Z2139,Z3351⟩,⟨⟨Z697,(R Z4114 u106 106),Z697,Z697⟩,(R u62 Z1507 62),(R u62 Z2348 62),Z3579⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,Z897,Z1774,(R Z2643 u113 113)⟩,⟨⟨(R Z352 u69 69),Z3965,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1069 85),(R u37 Z1959 37),(R u57 Z3013 57)⟩,⟨⟨Z550,(R Z4049 u90 90),Z550,Z550⟩,(R u57 Z1248 57),Z2205,Z3436⟩,⟨⟨Z742,Z4136,Z742,Z742⟩,Z1558,Z2399,Z3654⟩⟩,⟨⟨⟨Z149,Z3905,Z149,Z149⟩,Z956,Z1820,(R u124 Z2693 124)⟩,⟨⟨(R u1 Z408 1),(R Z3984 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1109 85),(R u101 Z2000 101),(R u64 (R u62 Z3173 62) 64)⟩,⟨⟨Z582,(R Z4068 u106 106),Z582,Z582⟩,Z1364,Z2238,Z3488⟩,⟨Z778,Z1585,Z2425,Z3716⟩⟩,⟨⟨⟨Z176,Z3925,Z176,Z176⟩,Z992,Z1865,Z2825⟩,⟨⟨Z476,Z4003,Z476,Z476⟩,(R u85 Z1167 85),(R u120 Z2053 120),(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z618,(R Z4087 u114 114),Z618,Z618⟩,Z1405,(R u37 Z2287 37),Z3524⟩,⟨Z796,(R u64 Z1616 64),Z2479,Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3837,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z822,Z1728,Z2607⟩,⟨⟨Z291,Z3949,Z291,Z291⟩,(R Z1039 u92 92),(R u37 Z1911 37),(R u57 Z2921 57)⟩,⟨⟨Z530,(R Z4034 u90 90),Z530,Z530⟩,(R u120 Z1221 120),(R Z2143 u58 58),Z3385⟩,⟨⟨Z720,(R Z4118 u106 106),Z720,Z720⟩,(R u62 Z1515 62),(R (R Z2380 u106 106) u126 126),Z3614⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3883,(R u1 Z103 1),(R u1 Z103 1)⟩,Z903,Z1788,Z2651⟩,⟨⟨Z374,Z3969,Z374,Z374⟩,(R u21 Z1077 21),(R u37 Z1969 37),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z558,Z4053,Z558,Z558⟩,Z1299,(R (R Z2219 u105 105) u123 123),Z3446⟩,⟨⟨Z751,(R Z4143 u114 114),Z751,Z751⟩,Z1563,Z2409,Z3661⟩⟩,⟨⟨⟨Z155,Z3909,Z155,Z155⟩,Z967,Z1839,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3988,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1128,Z2022,Z3211⟩,⟨⟨Z589,Z4072,Z589,Z589⟩,Z1384,Z2256,Z3501⟩,⟨Z782,Z1589,Z2430,Z3722⟩⟩,⟨⟨⟨Z181,(R Z3929 u106 106),Z181,Z181⟩,Z1000,Z1870,(R u120 Z2838 120)⟩,⟨⟨Z486,Z4015,Z486,Z486⟩,(R u85 Z1171 85),(R u120 Z2057 120),Z3321⟩,⟨⟨Z634,Z4092,Z634,Z634⟩,(R Z1419 u60 60),Z2299,Z3546⟩,⟨Z805,(R (R Z1654 u92 92) u128 128),(R Z2486 u128 128),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R u1 Z842 1) 21),Z1735,Z2618⟩,⟨⟨Z308,(R Z3953 u114 114),Z308,Z308⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),(R u57 Z2925 57)⟩,⟨⟨Z541,(R Z4038 u90 90),Z541,Z541⟩,Z1225,Z2191,Z3397⟩,⟨⟨Z724,(R Z4125 u114 114),Z724,Z724⟩,(R u62 Z1519 62),Z2386,Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3896,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z934 u90 90) u114 114),Z1800,(R u120 Z2679 120)⟩,⟨⟨Z396,(R Z3973 u114 114),Z396,Z396⟩,(R u21 Z1082 21),(R u101 Z1986 101),(R u57 Z3124 57)⟩,⟨⟨Z563,(R Z4057 u114 114),Z563,Z563⟩,(R Z1312 u58 58),Z2224,Z3458⟩,⟨⟨Z767,Z4153,Z767,Z767⟩,Z1571,Z2414,Z3670⟩⟩,⟨⟨⟨Z159,Z3917,Z159,Z159⟩,Z972,Z1843,Z2753⟩,⟨⟨Z465,(R Z3995 u106 106),Z465,Z465⟩,(R u21 Z1140 21),(R u120 Z2043 120),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z600,Z4079,Z600,Z600⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u124 Z2266 124),Z3510⟩,⟨Z786,Z1596,(R u64 Z2443 64),Z3752⟩⟩,⟨⟨⟨Z186,Z3933,Z186,Z186⟩,Z1011,(R u101 Z1889 101),Z2858⟩,⟨⟨Z513,Z4019,Z513,Z513⟩,Z1193,(R u57 Z2074 57),Z3326⟩,⟨⟨Z647,(R Z4103 u106 106),Z647,Z647⟩,(R u21 Z1461 21),Z2329,Z3568⟩,⟨Z810,Z1659,Z2545,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3791,(R u65 Z22 65),(R u65 Z22 65)⟩,Z815,(R u101 (R u65 Z1692 65) 101),(R Z2562 u58 58)⟩,⟨⟨Z258,Z3942,Z258,Z258⟩,Z1018,(R u101 Z1896 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z519,Z4024,Z519,Z519⟩,(R Z1206 u56 56),Z2128,Z3337⟩,⟨⟨Z680,Z4108,Z680,Z680⟩,(R (R Z1496 u89 89) u125 125),(R u62 Z2343 62),Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,Z883,Z1770,Z2639⟩,⟨⟨Z334,Z3962,Z334,Z334⟩,(R u85 Z1065 85),(R u101 Z1940 101),(R u57 Z3010 57)⟩,⟨⟨Z546,(R Z4043 u90 90),Z546,Z546⟩,(R u57 Z1239 57),Z2196,Z3412⟩,⟨⟨Z736,(R Z4133 u114 114),Z736,Z736⟩,Z1553,Z2392,Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3902,(R u65 Z129 65),(R u65 Z129 65)⟩,Z945,Z1817,(R u124 (R u120 Z2690 120) 124)⟩,⟨⟨Z404,Z3981,Z404,Z404⟩,(R u85 Z1106 85),(R u101 Z1997 101),(R u62 Z3167 62)⟩,⟨⟨Z577,Z4065,Z577,Z577⟩,Z1355,Z2232,Z3467⟩,⟨Z774,Z1582,Z2420,Z3712⟩⟩,⟨⟨⟨Z173,Z3922,Z173,Z173⟩,Z988,Z1854,Z2806⟩,⟨⟨Z473,Z4000,Z473,Z473⟩,(R u85 Z1157 85),Z2050,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R Z615 u92 92),Z4084,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1399,Z2276,Z3519⟩,⟨Z792,Z1605,Z2468,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,Z819,Z1724,(R Z2567 u58 58)⟩,⟨⟨Z285,Z3946,Z285,Z285⟩,(R Z1036 u92 92),(R u37 Z1907 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z525,Z4028,Z525,Z525⟩,(R u120 Z1217 120),(R Z2140 u58 58),Z3353⟩,⟨⟨Z703,(R Z4115 u106 106),Z703,Z703⟩,Z1511,(R u62 Z2349 62),Z3582⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,Z898,Z1775,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z353,Z3966,Z353,Z353⟩,(R u85 Z1073 85),(R u37 Z1960 37),(R u57 Z3014 57)⟩,⟨⟨Z554,Z4050,Z554,Z554⟩,(R u57 Z1251 57),Z2214,Z3437⟩,⟨⟨Z743,Z4140,Z743,Z743⟩,Z1559,Z2400,Z3656⟩⟩,⟨⟨⟨Z150,Z3906,Z150,Z150⟩,Z957,Z1822,Z2700⟩,⟨⟨Z429,Z3985,Z429,Z429⟩,(R u85 Z1110 85),Z2011,(R u64 (R u62 Z3174 62) 64)⟩,⟨⟨Z586,Z4069,Z586,Z586⟩,Z1365,Z2241,Z3491⟩,⟨Z779,Z1586,Z2426,Z3718⟩⟩,⟨⟨⟨Z177,Z3926,Z177,Z177⟩,Z994,Z1867,(R Z2829 u56 56)⟩,⟨⟨Z478,Z4004,Z478,Z478⟩,(R u85 Z1168 85),(R u120 Z2054 120),Z3317⟩,⟨⟨Z619,(R Z4088 u114 114),Z619,Z619⟩,Z1406,(R u37 Z2290 37),Z3538⟩,⟨Z797,Z1627,(R Z2482 u128 128),Z3769⟩⟩⟩,⟨⟨⟨⟨Z35,Z3840,Z35,Z35⟩,Z823,Z1729,Z2615⟩,⟨⟨(R Z296 u69 69),(R Z3950 u106 106),(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1040 u92 92),(R u37 Z1913 37),(R u57 Z2922 57)⟩,⟨⟨Z531,(R Z4035 u90 90),Z531,Z531⟩,Z1222,Z2170,Z3392⟩,⟨⟨Z721,(R Z4119 u106 106),Z721,Z721⟩,(R u62 Z1516 62),Z2382,Z3616⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R u1 Z104 1),(R u1 Z104 1)⟩,Z906,Z1796,Z2657⟩,⟨⟨Z378,(R Z3970 u106 106),Z378,Z378⟩,(R u21 Z1078 21),(R u37 Z1970 37),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z560,(R Z4054 u106 106),Z560,Z560⟩,Z1302,(R (R Z2220 u105 105) u123 123),Z3447⟩,⟨⟨Z757,(R Z4147 u114 114),Z757,Z757⟩,Z1565,Z2411,Z3663⟩⟩,⟨⟨⟨Z156,(R Z3910 u114 114),Z156,Z156⟩,Z969,Z1840,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z459,Z3991,Z459,Z459⟩,(R u21 Z1130 21),Z2029,(R u64 Z3219 64)⟩,⟨⟨Z590,Z4073,Z590,Z590⟩,(R (R Z1388 u89 89) u92 92),(R u124 Z2257 124),Z3505⟩,⟨Z783,Z1591,Z2434,Z3724⟩⟩,⟨⟨⟨Z182,Z3930,Z182,Z182⟩,Z1003,(R u37 Z1873 37),(R u120 Z2839 120)⟩,⟨⟨Z496,Z4016,Z496,Z496⟩,Z1182,Z2059,Z3322⟩,⟨⟨(R Z642 u5 5),Z4094,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1447,(R u101 Z2304 101),Z3563⟩,⟨Z806,(R (R Z1655 u92 92) u128 128),(R Z2487 u128 128),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 (R u1 Z847 1) 21),Z1751,Z2619⟩,⟨⟨Z309,Z3954,Z309,Z309⟩,(R u85 Z1060 85),(R u101 Z1934 101),(R u57 Z2926 57)⟩,⟨⟨Z542,(R (R Z4039 u90 90) u106 106),Z542,Z542⟩,(R u120 Z1226 120),Z2192,Z3399⟩,⟨⟨Z725,Z4126,Z725,Z725⟩,(R u62 Z1520 62),Z2387,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3897,(R u65 Z118 65),(R u65 Z118 65)⟩,Z936,Z1801,(R u120 Z2680 120)⟩,⟨⟨Z397,Z3974,Z397,Z397⟩,(R u21 Z1085 21),(R u101 Z1987 101),(R u64 (R u62 Z3160 62) 64)⟩,⟨⟨Z564,Z4058,Z564,Z564⟩,(R Z1313 u58 58),Z2225,Z3460⟩,⟨⟨Z770,Z4160,Z770,Z770⟩,Z1572,Z2415,Z3689⟩⟩,⟨⟨⟨Z160,Z3918,Z160,Z160⟩,Z980,Z1844,(R u62 Z2770 62)⟩,⟨⟨Z466,(R Z3996 u106 106),Z466,Z466⟩,(R u21 Z1142 21),(R u120 Z2045 120),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z606,Z4080,Z606,Z606⟩,(R (R Z1393 u89 89) u123 123),Z2267,Z3512⟩,⟨Z787,Z1597,(R u64 Z2445 64),Z3756⟩⟩,⟨⟨⟨Z187,Z3934,Z187,Z187⟩,Z1012,(R u101 Z1890 101),(R u120 Z2888 120)⟩,⟨⟨Z515,Z4020,Z515,Z515⟩,Z1194,(R u57 Z2076 57),Z3327⟩,⟨⟨Z648,Z4104,Z648,Z648⟩,(R u21 Z1467 21),(R u62 Z2335 62),Z3569⟩,⟨Z811,(R u37 (R u1 Z1666 1) 37),Z2547,Z3784⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
