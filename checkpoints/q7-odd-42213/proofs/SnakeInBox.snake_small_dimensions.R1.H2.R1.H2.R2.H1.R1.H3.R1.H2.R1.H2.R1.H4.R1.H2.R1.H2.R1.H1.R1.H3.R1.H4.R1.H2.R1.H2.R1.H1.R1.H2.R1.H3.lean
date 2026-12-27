import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2687892 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522857) (lf 57349) (lf 57349)) (node (lf 56628540137479) (lf 131953610063926) (lf 56628540137479) (lf 56628540137479)) (lf 8412634141899923931268) (lf 1044961022799544484)) (node (node (lf 110512261111941) (lf 3490145) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879702695) (lf 126458870415456) (lf 11879702695) (lf 11879702695)) (lf 1712333) (lf 1941739)) (node (node (lf 7822230220957885309060) (lf 10604445726) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11437512784544503480342) (lf 12544308434414017740820) (lf 2056371)) (node (node (lf 8191210140077751713934) (lf 1597603) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139101174472885) (lf 14967070931) (lf 1024097))) (node (node (node (lf 1597587) (lf 3359031) (lf 1597587) (lf 1597587)) (node (lf 10920940892388331913224) (lf 13422362691) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 118210990497927) (lf 8781695141208057757862)) (node (node (lf 113810124955783) (lf 3178861) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737416605713) (lf 138553901154406) (lf 35737416605713) (lf 35737416605713)) (lf 14027448463) (lf 8855504637150434525356)) (node (node (lf 118208171532423) (lf 1925272) (lf 118208171532423) (lf 118208171532423)) (lf 12953493673) (lf 135804653068487) (lf 991351)) (node (node (lf 106113677910169) (lf 16107044899) (lf 106113677910169) (lf 106113677910169)) (lf 4228243487) (lf 16980287693) (lf 7584096321))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11074183301) (lf 11074183301)) (node (lf 1532079) (lf 16107724912) (lf 1532079) (lf 1532079)) (lf 114912455614661) (lf 66527500738633)) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (lf 8855234388183685070992) (lf 132506252353743) (lf 62129856946225)) (node (node (lf 32437673631771) (lf 125354795368476) (lf 32437673631771) (lf 32437673631771)) (lf 4094124083) (lf 66526426865737) (lf 2039929)) (node (node (lf 319523) (lf 126455112319016) (lf 319523) (lf 319523)) (lf 12953559201) (lf 123710025195735) (lf 3383707))) (node (node (node (lf 11208417415) (lf 3342667) (lf 11208417415) (lf 11208417415)) (node (lf 12684992677) (lf 123159530176596) (lf 12684992677) (lf 12684992677)) (lf 1679555) (lf 136904835915945)) (node (node (lf 117108257235091) (lf 3342721) (lf 117108257235091) (lf 117108257235091)) (lf 11363464594523139899412) (lf 6107619411) (lf 974947)) (node (node (lf 10478020867438799962132) (lf 125354929586206) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 33539064504349) (lf 119311307448473) (lf 8389615677)) (node (node (lf 88255274414894044026257412) (lf 12080472116) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 46734143692805) (lf 15101272225) (lf 3359007)))) (node (node (node (node (lf 548871) (lf 3260715) (lf 548871) (lf 548871)) (node (lf 127005338427527) (lf 13087801408) (lf 127005338427527) (lf 127005338427527)) (lf 47834058006599) (lf 57731273252903)) (node (node (lf 7379454313395251101828) (lf 3375461) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745419407) (lf 136354475212896) (lf 11745419407) (lf 11745419407)) (lf 13758931085) (lf 1941613)) (node (node (lf 47832446984211) (lf 12080840756) (lf 47832446984211) (lf 47832446984211)) (lf 12282290327) (lf 972894631594852500) (lf 1126035161941164210)) (node (node (lf 53328528793629) (lf 14228414548) (lf 53328528793629) (lf 53328528793629)) (lf 139100905971885) (lf 15101288661) (lf 991297))) (node (node (node (lf 2483101701) (lf 3522871) (lf 2483101701) (lf 2483101701)) (node (lf 15637749927) (lf 14362001475) (lf 15637749927) (lf 15637749927)) (lf 127007486173319) (lf 1908841)) (node (node (lf 82208726765350394861289480) (lf 3211631) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 91882494649641645491191824) (lf 16644923512) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 16040845519) (lf 7584211047)) (node (node (lf 10268893333) (lf 86871887822876) (lf 10268893333) (lf 10268893333)) (lf 16711590057) (lf 9076770979996205891734) (lf 974951)) (node (node (lf 123708011454623) (lf 16912449571) (lf 123708011454623) (lf 123708011454623)) (lf 105015642808479) (lf 1008926177527169180) (lf 3195139))) (node (node (node (lf 1543577607) (lf 3211591) (lf 1543577607) (lf 1543577607)) (node (lf 1053944579064430754) (lf 16913031292) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 114912455598217) (lf 66528037642281)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 132505178579145) (lf 132507192107185)) (node (node (lf 87421711769747) (lf 131951865233436) (lf 87421711769747) (lf 87421711769747)) (lf 8254873627) (lf 136903762043093) (lf 2056315)) (node (node (lf 1368227) (lf 136350717116456) (lf 1368227) (lf 1368227)) (lf 1597507) (lf 123710025097375) (lf 3244303))) (node (node (node (lf 22541129293831) (lf 3490133) (lf 22541129293831) (lf 22541129293831)) (node (lf 8707709976289488437388) (lf 15772319828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1794255) (lf 136904835899593)) (node (node (lf 99516339658901) (lf 92368640737296) (lf 99516339658901) (lf 99516339658901)) (lf 93091568025196665124454420) (lf 14295916691) (lf 1007699)) (node (node (lf 10537361557) (lf 138549069316126) (lf 10537361557) (lf 10537361557)) (lf 68723839311925) (lf 136904298930329) (lf 139105067180221)) (node (node (lf 125906229502117) (lf 138550545711156) (lf 125906229502117) (lf 125906229502117)) (lf 97926090784102505085681668) (lf 106993846205060452603936802) (lf 3211553)))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 123158187999296) (lf 1384489) (lf 1384489)) (lf 56630687948871) (lf 108203214782563847118798918)) (node (node (lf 918828892453707908) (lf 3539301) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1450033) (lf 15772450916) (lf 1450033) (lf 1450033)) (lf 1695823) (lf 139104396091621)) (node (node (lf 10256632915856606773254) (lf 1597592) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12282405017) (lf 103367511432038939215151174) (lf 8121131061)) (node (node (lf 53328528777233) (lf 15033720928) (lf 53328528777233) (lf 53328528777233)) (lf 35738356211759) (lf 14698586269) (lf 8389599345))) (node (node (node (lf 4630814725) (lf 3277117) (lf 4630814725) (lf 4630814725)) (node (lf 8560081976655523119240) (lf 15301640259) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8486466157489704943750) (lf 66528037642343)) (node (node (lf 7674638256168252850316) (lf 3482023) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132503030849681) (lf 138554572243056) (lf 132503030849681) (lf 132503030849681)) (lf 1712209) (lf 132507192058063)) (node (node (lf 10805780629) (lf 100066027552796) (lf 10805780629) (lf 10805780629)) (lf 16711688345) (lf 53332287348821) (lf 7986798647)) (node (node (lf 123708011454621) (lf 105564391079976) (lf 123708011454621) (lf 123708011454621)) (lf 860289795624386718) (lf 6510338135) (lf 3293443))) (node (node (node (lf 4764917767) (lf 3375433) (lf 4764917767) (lf 4764917767)) (node (lf 7315267629) (lf 125357748158536) (lf 7315267629) (lf 7315267629)) (lf 8560262138234951729288) (lf 132506789404901)) (node (node (lf 29139004465157) (lf 3441021) (lf 29139004465157) (lf 29139004465157)) (lf 12550840499) (lf 123709085524113) (lf 8892402629997261095088)) (node (node (lf 981871590655615122) (lf 92369580261406) (lf 981871590655615122) (lf 981871590655615122)) (lf 16845873339) (lf 123709622509721) (lf 1007707)) (node (node (lf 29140078370853) (lf 12080144436) (lf 29140078370853) (lf 29140078370853)) (lf 811075) (lf 1008928926708908190) (lf 3178773))) (node (node (node (lf 40134925950981) (lf 3473751) (lf 40134925950981) (lf 40134925950981)) (node (lf 7449485359) (lf 123159664394326) (lf 7449485359) (lf 7449485359)) (lf 1053962173398220994) (lf 136905372803241)) (node (node (lf 117110136316053) (lf 9664225296) (lf 117110136316053) (lf 117110136316053)) (lf 846776247694688404) (lf 8043744303020015894674) (lf 679987)) (node (node (lf 86441664369572614550798358) (lf 12080930868) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570810909) (lf 9150562459341049888920) (lf 1007711)) (node (node (lf 1368103) (lf 109963377180726) (lf 1368103) (lf 1368103)) (lf 125908377215173) (lf 59930162520133) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 10920688686960707141640) (lf 15772155968) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 118211393167559) (lf 128108608413863)) (node (node (lf 9961593105863934074886) (lf 3457383) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 35737416622097) (lf 15435915366) (lf 35737416622097) (lf 35737416622097)) (lf 5302181903) (lf 139104396091565)) (node (node (lf 118208171548823) (lf 15033630816) (lf 118208171548823) (lf 118208171548823)) (lf 16711688375) (lf 103367511432038939215052822) (lf 7852564565)) (node (node (lf 88521357631641) (lf 15436374118) (lf 88521357631641) (lf 88521357631641)) (lf 4362592287) (lf 15101239453) (lf 8389533761))) (node (node (node (lf 11074084997) (lf 3473729) (lf 11074084997) (lf 11074084997)) (node (lf 1433773) (lf 876611) (lf 1433773) (lf 1433773)) (lf 99135754491495030974873608) (lf 66527500754985)) (node (node (lf 82814444134824463330082835) (lf 3539315) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132504104607913) (lf 53331750363153) (lf 1080995317913600174)) (node (node (lf 14563877001) (lf 109961632350236) (lf 14563877001) (lf 14563877001)) (lf 1116992775226982552) (lf 66526963769431) (lf 16712130743)) (node (node (lf 123708011454609) (lf 116559507521576) (lf 123708011454609) (lf 123708011454609)) (lf 11806208975238779502624) (lf 52232909938719) (lf 3482023))) (node (node (node (lf 13355786375) (lf 3539273) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238059478307602444) (lf 131954818023496) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 647235) (lf 136905372803303)) (node (node (lf 10182836931262867980292) (lf 3441023) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 6863008549520194945170) (lf 1728595) (lf 958563)) (node (node (lf 1286173) (lf 13087522846) (lf 1286173) (lf 1286173)) (lf 16845856923) (lf 123709622493385) (lf 16980598971)) (node (node (lf 55528088969221) (lf 117659824472116) (lf 55528088969221) (lf 55528088969221)) (lf 1859779) (lf 15101321433) (lf 3375389))) (node (node (node (lf 110511187370119) (lf 3391835) (lf 110511187370119) (lf 110511187370119)) (node (lf 4228243471) (lf 131955757547606) (lf 4228243471) (lf 4228243471)) (lf 7315497029) (lf 893035)) (node (node (lf 7822122132367603810436) (lf 131951059927056) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11437260579116744491030) (lf 12544308436063486623812) (lf 2023635)) (node (node (lf 8191075032088930599054) (lf 12886237248) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139101174472891) (lf 1827035) (lf 7449862207)) (node (node (lf 30239321546759) (lf 125356540198966) (lf 30239321546759) (lf 30239321546759)) (lf 125907840311429) (lf 107598678058756990325784612) (lf 3408169))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 136351656640566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8412670170696942895236) (lf 1062975421309026468)) (node (node (lf 110511187435657) (lf 3514795) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819243183) (lf 15033262176) (lf 12819243183) (lf 12819243183)) (lf 15906513101) (lf 1958123)) (node (node (lf 1237015) (lf 1245219) (lf 1237015) (lf 1237015)) (lf 93696104730988573316399126) (lf 12544308436063486509076) (lf 1859795)) (node (node (lf 1318945) (lf 13422362659) (lf 1318945) (lf 1318945)) (lf 106115557073053) (lf 16846151899) (lf 1024065))) (node (node (node (lf 873787397950718084) (lf 3408183) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11342766245) (lf 13423370312) (lf 11342766245) (lf 11342766245)) (lf 127007083520135) (lf 9076843046387410583718)) (node (node (lf 113811198828687) (lf 3195245) (lf 113811198828687) (lf 113811198828687)) (node (lf 35737416572945) (lf 16107044971) (lf 35737416572945) (lf 35737416572945)) (lf 14966972615) (lf 9298240007368015970476)) (node (node (lf 118209782210711) (lf 16107372656) (lf 118209782210711) (lf 118209782210711)) (lf 12953493657) (lf 9076798002144061571270) (lf 8121147495)) (node (node (lf 123705863954585) (lf 16107462768) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405471) (lf 14295867549) (lf 14167657960940944228416))) (node (node (node (lf 13221666949) (lf 3260741) (lf 13221666949) (lf 13221666949)) (node (lf 1925295) (lf 16643981379) (lf 1925295) (lf 1925295)) (lf 128107132035271) (lf 66527500738601)) (node (node (lf 12013756563) (lf 3473785) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 123709085573265) (lf 7584194609)) (node (node (lf 50029859676187) (lf 126454307012636) (lf 50029859676187) (lf 50029859676187)) (lf 4094124059) (lf 66526963769417) (lf 8121032793)) (node (node (lf 417827) (lf 11275165736) (lf 417827) (lf 417827)) (lf 106115557105825) (lf 123710025195679) (lf 3178761))) (node (node (node (lf 13355901063) (lf 3375445) (lf 13355901063) (lf 13355901063)) (node (lf 11611185293) (lf 125358553464916) (lf 11611185293) (lf 11611185293)) (lf 1794253) (lf 136905372803301)) (node (node (lf 117108525670547) (lf 10201726992) (lf 117108525670547) (lf 117108525670547)) (lf 11363716799950764785700) (lf 6107586579) (lf 974931)) (node (node (lf 10478020867438799962124) (lf 126454441230366) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 68723570860085) (lf 136903762026649) (lf 8389500989)) (node (node (lf 125905692598437) (lf 15772057652) (lf 125905692598437) (lf 125905692598437)) (lf 55530236715013) (lf 1013431976446263456) (lf 3490079)))) (node (node (node (node (lf 286739) (lf 3309867) (lf 286739) (lf 286739)) (node (lf 127005875298439) (lf 109964048269376) (lf 127005875298439) (lf 127005875298439)) (lf 56630151028807) (lf 61029808365639)) (node (node (lf 24740957921293) (lf 3391845) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040452263) (lf 138553498501216) (lf 16040452263) (lf 16040452263)) (lf 1941709) (lf 68727060930661)) (node (node (lf 47830836371463) (lf 12215058486) (lf 47830836371463) (lf 47830836371463)) (lf 9076653868811560468630) (lf 1761367) (lf 8389599349)) (node (node (lf 35736342749201) (lf 14362001443) (lf 35736342749201) (lf 35736342749201)) (lf 139100905906333) (lf 16980386011) (lf 925793))) (node (node (node (lf 4630585349) (lf 3359035) (lf 4630585349) (lf 4630585349)) (node (lf 97318121808009) (lf 14362894422) (lf 97318121808009) (lf 97318121808009)) (lf 127008023044231) (lf 66527500755045)) (node (node (lf 82209907429028706310520840) (lf 3244399) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 132503030849705) (lf 16912449643) (lf 132503030849705) (lf 132503030849705)) (lf 14966972559) (lf 7449927759)) (node (node (lf 10805780631) (lf 10469269532) (lf 10805780631) (lf 10805780631)) (lf 16711590041) (lf 9076798002144061472918) (lf 974935)) (node (node (lf 106113677893785) (lf 16912769148) (lf 106113677893785) (lf 106113677893785)) (lf 864796144299327662) (lf 1135030266031079580) (lf 3227907))) (node (node (node (lf 4764803079) (lf 3227975) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 116561655005256) (lf 1417261) (lf 1417261)) (lf 8560262142083443769540) (lf 62129453998121)) (node (node (lf 29139004465171) (lf 3219847) (lf 29139004465171) (lf 29139004465171)) (lf 3959873587) (lf 132506252353741) (lf 132507057856689)) (node (node (lf 102815008792731) (lf 136349911810076) (lf 102815008792731) (lf 102815008792731)) (lf 94905178124558541550665754) (lf 119311441764505) (lf 1024123)) (node (node (lf 1466531) (lf 138549740404776) (lf 1466531) (lf 1466531)) (lf 565315) (lf 122610245099679) (lf 3408145))) (node (node (node (lf 40133315338247) (lf 3539285) (lf 40133315338247) (lf 40133315338247)) (node (lf 1433647) (lf 131955623329876) (lf 1433647) (lf 1433647)) (lf 1925327) (lf 136904835899561)) (node (node (lf 117108525703317) (lf 98965710602256) (lf 117108525703317) (lf 117108525703317)) (lf 11363716799950764670996) (lf 14698602707) (lf 1007667)) (node (node (lf 12684861595) (lf 11274616867) (lf 12684861595) (lf 12684861595)) (lf 35738221912093) (lf 136903761928345) (lf 16980598973)) (node (node (lf 125906229436549) (lf 105565330604086) (lf 125906229436549) (lf 125906229436549)) (lf 97926681079912863791333380) (lf 15504023779) (lf 3244321)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 125357211287616) (lf 22542605918217) (lf 22542605918217)) (lf 56630687883271) (lf 108203214782563847118798886)) (node (node (lf 1171471) (lf 3359079) (lf 1171471) (lf 1171471)) (node (lf 35737416622121) (lf 131956697071716) (lf 35737416622121) (lf 35737416622121)) (lf 5436465223) (lf 132507057823949)) (node (node (lf 87421443301523) (lf 13423018056) (lf 87421443301523) (lf 87421443301523)) (lf 16711606453) (lf 103366625961301253300994070) (lf 8389566565)) (node (node (lf 53330676293661) (lf 15301640227) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211743) (lf 16980336797) (lf 8389599329))) (node (node (node (lf 78582687194285503361908741) (lf 3375425) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 385069) (lf 15302418532) (lf 385069) (lf 385069)) (lf 1646665) (lf 62129454243913)) (node (node (lf 7674638256168252850312) (lf 3359091) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 132503030833321) (lf 138555109113976) (lf 132503030833321) (lf 132503030833321)) (lf 53331750395977) (lf 132507192058031)) (node (node (lf 10268876937) (lf 105563585773596) (lf 10268876937) (lf 10268876937)) (lf 16711491737) (lf 48934106603593) (lf 7986667575)) (node (node (lf 106113677861009) (lf 11274838056) (lf 106113677861009) (lf 106113677861009)) (lf 1581121) (lf 53332690001951) (lf 3326211))) (node (node (node (lf 4765048839) (lf 3408201) (lf 4765048839) (lf 4765048839)) (node (lf 4094009381) (lf 126457259802696) (lf 4094009381) (lf 4094009381)) (lf 8560262142083443769480) (lf 136904835916005)) (node (node (lf 46731190509573) (lf 3359103) (lf 46731190509573) (lf 46731190509573)) (lf 12148170899) (lf 132505178546321) (lf 1085498367919390896)) (node (node (lf 981886983952629915) (lf 98966650126366) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819325083) (lf 136903762043081) (lf 1007675)) (node (node (lf 55528357437477) (lf 13087703092) (lf 55528357437477) (lf 55528357437477)) (lf 1614019) (lf 1004422578034032798) (lf 3277077))) (node (node (node (lf 40134926016521) (lf 3490135) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228243495) (lf 125358687682646) (lf 4228243495) (lf 4228243495)) (lf 1679437) (lf 132506789159081)) (node (node (lf 117110136348821) (lf 116557896908816) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 1744981) (lf 111830139851395718072385586)) (node (node (lf 86441664369572614550798350) (lf 12214255651) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 95509714830349899919622172) (lf 9150593986187843141784) (lf 909375)) (node (node (lf 30239724216359) (lf 116560447045686) (lf 30239724216359) (lf 30239724216359)) (lf 117111478853765) (lf 59930162274341) (lf 3309861)))) (node (node (node (node (lf 1335431) (lf 3473717) (lf 1335431) (lf 1335431)) (node (lf 10920940892388331929636) (lf 131954281152576) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 127007486189767) (lf 131407143297191)) (node (node (lf 9961593105864873598982) (lf 3506535) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 35737416605737) (lf 15772467302) (lf 35737416605737) (lf 35737416605737)) (lf 14027448519) (lf 132507057627309)) (node (node (lf 118207768879239) (lf 15302066276) (lf 118207768879239) (lf 118207768879239)) (lf 12282306713) (lf 103367511432038389123694614) (lf 7852564533)) (node (node (lf 106113677910173) (lf 1925155) (lf 106113677910173) (lf 106113677910173)) (lf 4228341815) (lf 16980385997) (lf 8121098337))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (node (lf 1532077) (lf 1925187) (lf 1532077) (lf 1532077)) (lf 99135754527523827993837576) (lf 57731273269289)) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (lf 132504104607889) (lf 62127843385361) (lf 1076488969238724782)) (node (node (lf 7969714099905612644488) (lf 116558702215196) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1116998272785121432) (lf 66526426882121) (lf 16577781975)) (node (node (lf 7084274890716363292816) (lf 117659019165736) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12953575613) (lf 6376054863) (lf 3514795))) (node (node (node (lf 10134610055) (lf 3162443) (lf 10134610055) (lf 10134610055)) (node (lf 11879686309) (lf 136352864600136) (lf 11879686309) (lf 11879686309)) (lf 745551) (lf 132506789404873)) (node (node (lf 10182981046450943836164) (lf 3506559) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1482805) (lf 5839167571) (lf 958547)) (node (node (lf 33537051025429) (lf 116558836432926) (lf 33537051025429) (lf 33537051025429)) (lf 9224227824150620029082) (lf 136904298930389) (lf 16846119099)) (node (node (lf 55528894341157) (lf 123157382692916) (lf 55528894341157) (lf 55528894341157)) (lf 1613893) (lf 15101321425) (lf 3440925))) (node (node (node (lf 110512261111943) (lf 3318163) (lf 110512261111943) (lf 110512261111943)) (node (lf 7449600047) (lf 136353804124246) (lf 7449600047) (lf 7449600047)) (lf 5167947789) (lf 909419)) (node (node (lf 7822230220957885309074) (lf 136349106503696) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11437512784544503578662) (lf 12544182333624451366932) (lf 2023603)) (node (node (lf 8191210140627843104918) (lf 548899) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021045) (lf 1794259) (lf 14093861976347205419070)) (node (node (lf 56628540153895) (lf 126456051843126) (lf 56628540153895) (lf 56628540153895)) (lf 125908377182341) (lf 107598678076773038304034852) (lf 3424553))))) (node (node (node (node (node (lf 548869) (lf 3195179) (lf 548869) (lf 548869)) (node (lf 127005875314855) (lf 138550679928886) (lf 127005875314855) (lf 127005875314855)) (lf 8412670172895966150788) (lf 1062977070777794724)) (node (node (lf 110512261243017) (lf 3309923) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040468655) (lf 15772418144) (lf 16040468655) (lf 16040468655)) (lf 1679557) (lf 1925347)) (node (node (lf 30238650327059) (lf 1335448) (lf 30238650327059) (lf 30238650327059)) (lf 12282388647) (lf 14564368581) (lf 1859763)) (node (node (lf 18144022470673) (lf 13423108168) (lf 18144022470673) (lf 18144022470673)) (lf 139101174472877) (lf 14967070875) (lf 991345))) (node (node (node (lf 1089541) (lf 3473719) (lf 1089541) (lf 1089541)) (node (lf 11879653543) (lf 14227767363) (lf 11879653543) (lf 11879653543)) (lf 127008023109831) (lf 9076870068535266164902)) (node (node (lf 783713206245908614) (lf 3309933) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 62126769446953) (lf 16108052592) (lf 62126769446953) (lf 62126769446953)) (lf 16040714439) (lf 9298226494919463764140)) (node (node (lf 118209782145159) (lf 16644243576) (lf 118209782145159) (lf 118209782145159)) (lf 16711688373) (lf 8191327264458147414166) (lf 8121147479)) (node (node (lf 106113677910161) (lf 16643981347) (lf 106113677910161) (lf 106113677910161)) (lf 106115691307167) (lf 16980287645) (lf 3162371))) (node (node (node (lf 13221798021) (lf 3293509) (lf 13221798021) (lf 13221798021)) (node (lf 1532067) (lf 16644595832) (lf 1532067) (lf 1532067)) (lf 114912455614601) (lf 57731139051561)) (node (node (lf 14161240211) (lf 3506553) (lf 14161240211) (lf 14161240211)) (lf 3691421747) (lf 132505178595473) (lf 132507192107241)) (node (node (lf 10404368998033204142098) (lf 10469859356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8254890043) (lf 123709622509781) (lf 13872496543863466164312)) (node (node (lf 811043) (lf 15771959336) (lf 811043) (lf 811043)) (lf 12953460897) (lf 123710025162959) (lf 3211529))) (node (node (node (lf 13356032135) (lf 3391829) (lf 13356032135) (lf 13356032135)) (node (lf 15906218149) (lf 126458065109076) (lf 15906218149) (lf 15906218149)) (lf 1925325) (lf 132506789388489)) (node (node (lf 117110136283283) (lf 86871082516496) (lf 117110136283283) (lf 117110136283283)) (lf 11363716799950764785684) (lf 14430150867) (lf 974899)) (node (node (lf 10478020867438799912972) (lf 131951999451166) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 35738221977645) (lf 136904298930377) (lf 14020088513050675347516)) (node (node (lf 125906229469349) (lf 131953475846196) (lf 125906229469349) (lf 125906229469349)) (lf 55531042086981) (lf 1859683) (lf 3522847)))) (node (node (node (node (lf 548883) (lf 3326251) (lf 548883) (lf 548883)) (node (lf 6715398561535624495238) (lf 116561118134336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630687899719) (lf 61029808365607)) (node (node (lf 42333143965709) (lf 3457381) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040583343) (lf 126459138850916) (lf 16040583343) (lf 16040583343)) (lf 1679501) (lf 68726792429645)) (node (node (lf 47832447049751) (lf 12886147136) (lf 47832447049751) (lf 47832447049751)) (lf 12953510069) (lf 48934106488855) (lf 8121131109)) (node (node (lf 53330676293663) (lf 14362632278) (lf 53330676293663) (lf 53330676293663)) (lf 7084401006900703232156) (lf 15101288605) (lf 925761))) (node (node (node (lf 2483200005) (lf 3178813) (lf 2483200005) (lf 2483200005)) (node (lf 11342749833) (lf 15033172035) (lf 11342749833) (lf 11342749833)) (lf 7896134315035445444742) (lf 57731273498697)) (node (node (lf 82209907429036952849072140) (lf 3285391) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 106114751783057) (lf 16913358972) (lf 106114751783057) (lf 106114751783057)) (lf 16040714383) (lf 7449927727)) (node (node (lf 10268893321) (lf 10940022812) (lf 10268893321) (lf 10268893321)) (lf 12953395353) (lf 9076798001593970114710) (lf 974903)) (node (node (lf 123705863938201) (lf 98967321215016) (lf 123705863938201) (lf 123705863938201)) (lf 864796144299327646) (lf 1135026967093543068) (lf 3252619))) (node (node (node (lf 4764852231) (lf 3293511) (lf 4764852231) (lf 4764852231)) (node (lf 3288703013) (lf 117661166649416) (lf 3288703013) (lf 3288703013)) (lf 7969930299079227113608) (lf 66527500509225)) (node (node (lf 46731190509587) (lf 3391869) (lf 46731190509587) (lf 46731190509587)) (lf 3691405331) (lf 123709085556881) (lf 1085498367919587536)) (node (node (lf 120407194837147) (lf 138548935098396) (lf 120407194837147) (lf 120407194837147)) (lf 12819341499) (lf 123709622509769) (lf 8389615707)) (node (node (lf 1859747) (lf 100067638165556) (lf 1859747) (lf 1859747)) (lf 581699) (lf 122609976598687) (lf 3522833))) (node (node (node (lf 40134925950983) (lf 3359063) (lf 40134925950983) (lf 40134925950983)) (node (lf 3288719399) (lf 136353669906516) (lf 3288719399) (lf 3288719399)) (lf 1794243) (lf 128108474212521)) (node (node (lf 99516071190661) (lf 100065222246416) (lf 99516071190661) (lf 99516071190661)) (lf 12685058213) (lf 14430134419) (lf 811091)) (node (node (lf 6936696433977169445004) (lf 11275624488) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 33538661785629) (lf 9150593986187843240136) (lf 16980484285)) (node (node (lf 6641602578041397330052) (lf 12214362166) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125907840344261) (lf 1876069) (lf 3178789)))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 126456722931776) (lf 57727112241189) (lf 57727112241189)) (lf 98531217785703672605851654) (lf 108203214755541699262988326)) (node (node (lf 17043571204103) (lf 3408231) (lf 17043571204103) (lf 17043571204103)) (node (lf 26941189333009) (lf 136354743648356) (lf 26941189333009) (lf 26941189333009)) (lf 6375989319) (lf 132507057823917)) (node (node (lf 118207768879251) (lf 14228324436) (lf 118207768879251) (lf 118207768879251)) (lf 12953510057) (lf 103367511432038939215151126) (lf 8389566549)) (node (node (lf 10625756967207516225564) (lf 15302156388) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 4362592311) (lf 15101239501) (lf 8389599297))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 483375) (lf 15435874371) (lf 483375) (lf 483375)) (lf 40136939708425) (lf 62129454243881)) (node (node (lf 7674638256168252833928) (lf 3391859) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 44535388905489) (lf 132507191861423)) (node (node (lf 10805780617) (lf 10469531676) (lf 10805780617) (lf 10805780617)) (lf 864791196094234776) (lf 66526426882133) (lf 16712130791)) (node (node (lf 123705863905425) (lf 13087604776) (lf 123705863905425) (lf 123705863905425)) (lf 35738356260913) (lf 6510338079) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3457353) (lf 10134560903) (lf 10134560903)) (node (lf 4094009357) (lf 13422649416) (lf 4094009357) (lf 4094009357)) (lf 8560262142083443753096) (lf 128108608659657)) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (lf 12550856883) (lf 132506252353681) (lf 1085498367650955440)) (node (node (lf 981886983818403986) (lf 105563719991326) (lf 981886983818403986) (lf 981886983818403986)) (lf 16845889723) (lf 119311441666201) (lf 8255135803)) (node (node (lf 29139809902597) (lf 109963242962996) (lf 29139809902597) (lf 29139809902597)) (lf 1630403) (lf 1843297) (lf 3211543))) (node (node (node (lf 9740061023700435124228) (lf 3539287) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154436111) (lf 126458199326806) (lf 3154436111) (lf 3154436111)) (lf 5436448837) (lf 136904835670185)) (node (node (lf 117110136283269) (lf 123154966773776) (lf 117110136283269) (lf 117110136283269)) (lf 30239992635415) (lf 48933972254741) (lf 2056439)) (node (node (lf 86441664369572614550765582) (lf 12215148598) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557187765) (lf 8255135771) (lf 778303)) (node (node (lf 25841275035655) (lf 117659958689846) (lf 25841275035655) (lf 25841275035655)) (lf 125907571875973) (lf 107598678076773038304280644) (lf 3211559)))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 1597575) (lf 1597575)) (node (lf 10920940888539839889416) (lf 136352327729216) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 113812943986823) (lf 9076870068535266394310)) (node (node (lf 113810124972175) (lf 3539303) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941055115281) (lf 131956831289446) (lf 26941055115281) (lf 26941055115281)) (lf 14966989007) (lf 139104127590605)) (node (node (lf 118209782161559) (lf 15436284006) (lf 118209782161559) (lf 118209782161559)) (lf 16711606441) (lf 122610110881991) (lf 7852433461)) (node (node (lf 123705863954589) (lf 1335403) (lf 123705863954589) (lf 123705863954589)) (lf 4228309039) (lf 15101173917) (lf 8121098305))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 1925293) (lf 1597547) (lf 1925293) (lf 1925293)) (lf 99135754527527676485877768) (lf 62129454227529)) (node (node (lf 10403094675) (lf 3375481) (lf 10403094675) (lf 10403094675)) (lf 7084346957107568115856) (lf 123709085573321) (lf 1974385)) (node (node (lf 1269787) (lf 117658213859356) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 53332287332425) (lf 16577781943)) (node (node (lf 1335331) (lf 123156577386536) (lf 1335331) (lf 1335331)) (lf 12953575601) (lf 52232641437727) (lf 3522821))) (node (node (node (lf 11208351879) (lf 3244363) (lf 11208351879) (lf 11208351879)) (node (lf 12685025453) (lf 138551887888456) (lf 12685025453) (lf 12685025453)) (lf 12175328519692063703106) (lf 132506789404841)) (node (node (lf 86321931657363) (lf 3539327) (lf 86321931657363) (lf 86321931657363)) (lf 29140480991253) (lf 6107603027) (lf 958515)) (node (node (lf 33537319477269) (lf 117658348077086) (lf 33537319477269) (lf 33537319477269)) (lf 1548349) (lf 123709622493337) (lf 1135045110511911098)) (node (node (lf 55528894275589) (lf 125356405981236) (lf 55528894275589) (lf 55528894275589)) (lf 46734412161093) (lf 15101321377) (lf 3490077))) (node (node (node (lf 92919001325701) (lf 3408225) (lf 92919001325701) (lf 92919001325701)) (node (lf 7449468943) (lf 138552827412566) (lf 7449468943) (lf 7449468943)) (lf 7315496973) (lf 876643)) (node (node (lf 7822230218758660702340) (lf 138548129792016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11437512784544503578646) (lf 12544308436063486623764) (lf 2056419)) (node (node (lf 8191210140627843104910) (lf 1597475) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139100906021021) (lf 2056411) (lf 1024121)) (node (node (lf 56627600613383) (lf 12214689846) (lf 56627600613383) (lf 56627600613383)) (lf 8412670172896167502018) (lf 1062977070778040516) (lf 3457321))))) (node (node (node (node (node (lf 155655) (lf 3244331) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 12885450816) (lf 127005875364007) (lf 127005875364007)) (lf 1630279) (lf 1892455)) (node (node (lf 6198790635083801870468) (lf 3342691) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819226791) (lf 131956428636256) (lf 12819226791) (lf 12819226791)) (lf 15906480325) (lf 2056427)) (node (node (lf 47830836371475) (lf 11275534376) (lf 47830836371475) (lf 47830836371475)) (lf 12819292327) (lf 14295802005) (lf 1728691)) (node (node (lf 35736342749213) (lf 14227767331) (lf 35736342749213) (lf 35736342749213)) (lf 139101174472861) (lf 14698569883) (lf 991329))) (node (node (node (lf 1409359877) (lf 3506487) (lf 1409359877) (lf 1409359877)) (node (lf 11342766217) (lf 14228676692) (lf 11342766217) (lf 11342766217)) (lf 118211393151111) (lf 9076870067985174806694)) (node (node (lf 927837190414786694) (lf 3342701) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 62125695639569) (lf 16643981419) (lf 62125695639569) (lf 62125695639569)) (lf 13893165199) (lf 1957999)) (node (node (lf 6715326495144419672198) (lf 16912679036) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12148088985) (lf 9076798002144061571222) (lf 8121147447)) (node (node (lf 123705863954577) (lf 16644333688) (lf 123705863954577) (lf 123705863954577)) (lf 105015911309471) (lf 16980222109) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1925307) (lf 16912449603) (lf 1925307) (lf 1925307)) (lf 119311039013061) (lf 66528037642313)) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959857203) (lf 123709085556937) (lf 132507192107217)) (node (node (lf 10404369013426501148690) (lf 15771861020) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8254906427) (lf 119311441764553) (lf 136905708339416)) (node (node (lf 1351843) (lf 131952670539816) (lf 1351843) (lf 1351843)) (lf 869299194305052832) (lf 123710025162911) (lf 3211535))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 15906349229) (lf 14227955796) (lf 15906349229) (lf 15906349229)) (lf 1695939) (lf 132506789388457)) (node (node (lf 86321931657349) (lf 9663963152) (lf 86321931657349) (lf 86321931657349)) (lf 11363716796102272647188) (lf 14698586323) (lf 1007715)) (node (node (lf 10805813403) (lf 136350046027806) (lf 10805813403) (lf 10805813403)) (lf 35738221977629) (lf 123709622395033) (lf 16980599021)) (node (node (lf 125905424130181) (lf 136351522422836) (lf 125905424130181) (lf 125905424130181)) (lf 55531042021381) (lf 6913040483) (lf 3178785)))) (node (node (node (node (lf 9518817198302440767492) (lf 3522861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486285992611741450374) (lf 117660629778496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 47833655336967) (lf 61029808136231)) (node (node (lf 918828892453732493) (lf 3506533) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040452239) (lf 15301697636) (lf 16040452239) (lf 16040452239)) (lf 15906480269) (lf 110016824881924623630434348)) (node (node (lf 47832446984199) (lf 1245251) (lf 47832446984199) (lf 47832446984199)) (lf 12282405033) (lf 52232641372183) (lf 8121131093)) (node (node (lf 35736342732817) (lf 15033172003) (lf 35736342732817) (lf 35736342732817)) (lf 1564735) (lf 16980336853) (lf 794689))) (node (node (node (lf 4630683653) (lf 3244349) (lf 4630683653) (lf 4630683653)) (node (lf 11879653513) (lf 15033983072) (lf 11879653513) (lf 11879653513)) (lf 8486430125394151096454) (lf 57731273498665)) (node (node (lf 7674566190327676371080) (lf 3342703) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 132504104607919) (lf 136355548954736) (lf 132504104607919) (lf 132504104607919)) (lf 8781650092566125265038) (lf 110620845065368920025317422)) (node (node (lf 14563877015) (lf 92369446043676) (lf 14563877015) (lf 14563877015)) (lf 16711688361) (lf 1777753) (lf 7986798679)) (node (node (lf 123705863938193) (lf 100066832859176) (lf 123705863938193) (lf 123705863938193)) (lf 864796144030826654) (lf 1826911) (lf 3260675))) (node (node (node (lf 2617434119) (lf 3342663) (lf 2617434119) (lf 2617434119)) (node (lf 4094042157) (lf 123158724870216) (lf 4094042157) (lf 4094042157)) (lf 8560226109437932765320) (lf 108807751488355205487820872)) (node (node (lf 46732801122323) (lf 3416479) (lf 46732801122323) (lf 46732801122323)) (lf 12282405043) (lf 132506252353737) (lf 1085498367919587504)) (node (node (lf 102815008776339) (lf 10940039198) (lf 102815008776339) (lf 102815008776339)) (lf 12685107355) (lf 136904298930391) (lf 8389615675)) (node (node (lf 1351717) (lf 105565196386356) (lf 1351717) (lf 1351717)) (lf 680003) (lf 1008928926708973774) (lf 3522835))) (node (node (node (lf 22541129293829) (lf 3408215) (lf 22541129293829) (lf 22541129293829)) (node (lf 4228259887) (lf 138552693194836) (lf 4228259887) (lf 4228259887)) (lf 1925339) (lf 136905372803273)) (node (node (lf 117108257235077) (lf 105562780467216) (lf 117108257235077) (lf 117108257235077)) (lf 12148056213) (lf 14698569875) (lf 811059)) (node (node (lf 1302559) (lf 12080021539) (lf 1302559) (lf 1302559)) (lf 68723570810925) (lf 8265118743802991411352) (lf 139105000063164)) (node (node (lf 8412490009117514285188) (lf 13087719478) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 112713432342661) (lf 59930430972003) (lf 3195173)))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 12885778496) (lf 26940786663433) (lf 26940786663433)) (lf 98531217821735768159698950) (lf 108203214782563847118569510)) (node (node (lf 25840603766799) (lf 3424615) (lf 25840603766799) (lf 25840603766799)) (node (lf 62125695688745) (lf 138553766936676) (lf 62125695688745) (lf 62125695688745)) (lf 7449731143) (lf 139104396091597)) (node (node (lf 87421443301511) (lf 14362542166) (lf 87421443301511) (lf 87421443301511)) (lf 12953510041) (lf 103367511405016791359471638) (lf 8389566517)) (node (node (lf 10625756967207516225552) (lf 15435874339) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 4362592303) (lf 16980386005) (lf 8389533793))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (node (lf 10994736881380318609442) (lf 15436636262) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 99135754527527676485877828) (lf 66527500755017)) (node (node (lf 1543675923) (lf 3506547) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 62128917192777) (lf 131407143362735)) (node (node (lf 14563942553) (lf 13087506460) (lf 14563942553) (lf 14563942553)) (lf 1116998272919437480) (lf 53332287348809) (lf 16712130775)) (node (node (lf 123708011454617) (lf 109962437656616) (lf 123708011454617) (lf 123708011454617)) (lf 4362592317) (lf 6376087639) (lf 3416479))) (node (node (node (lf 11208302727) (lf 3490121) (lf 11208302727) (lf 11208302727)) (node (lf 7315365933) (lf 15772221512) (lf 7315365933) (lf 7315365933)) (lf 647245) (lf 128108608659625)) (node (node (lf 46732801122309) (lf 3408255) (lf 46732801122309) (lf 46732801122309)) (lf 12282388627) (lf 8265082710607389065360) (lf 1085497268139327664)) (node (node (lf 981886983952621714) (lf 10603749406) (lf 981886983952621714) (lf 981886983952621714)) (lf 12550824091) (lf 136903762043033) (lf 16980599003)) (node (node (lf 55528894308389) (lf 116560312827956) (lf 55528894308389) (lf 55528894308389)) (lf 1728707) (lf 12986944728738332016672) (lf 3277083))) (node (node (node (lf 9740205138888510980100) (lf 3359067) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 15772336214) (lf 7449468967) (lf 7449468967)) (lf 7315529805) (lf 9150634525732254580904)) (node (node (lf 6641530511650192507012) (lf 126453501706256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 34638307581975) (lf 64327403610133) (lf 2023651)) (node (node (lf 7010483411371519295630) (lf 12885426211) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115557187741) (lf 12765696389844703002650) (lf 8255168575)) (node (node (lf 56628003282983) (lf 123157516910646) (lf 56628003282983) (lf 56628003282983)) (lf 125908377247941) (lf 107598678076773038304280612) (lf 3375401)))) (node (node (node (node (lf 1335443) (lf 3522869) (lf 1335443) (lf 1335443)) (node (lf 10920940892388331929608) (lf 138551351017536) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 127008023060679) (lf 9076870068535266394278)) (node (node (lf 113811198713999) (lf 3342697) (lf 113811198713999) (lf 113811198713999)) (node (lf 62125695672361) (lf 136354877866086) (lf 62125695672361) (lf 62125695672361)) (lf 16040730831) (lf 139104127590573)) (node (node (lf 118209782145171) (lf 1245291) (lf 118209782145171) (lf 118209782145171)) (lf 16711606425) (lf 119311441649815) (lf 2023543)) (node (node (lf 88521357598865) (lf 1925283) (lf 88521357598865) (lf 88521357598865)) (lf 4228309023) (lf 16980385949) (lf 8120967233))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 1433763) (lf 16107044931) (lf 1433763) (lf 1433763)) (lf 99135754527527676485861384) (lf 62129454227497)) (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497320616) (lf 132505178595529) (lf 7584211053)) (node (node (lf 17044376608787) (lf 123155772080156) (lf 17044376608787) (lf 17044376608787)) (lf 4228358203) (lf 66526963769429) (lf 16577650871)) (node (node (lf 303139) (lf 125355600674856) (lf 303139) (lf 303139)) (lf 12953559217) (lf 6376054815) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3293515) (lf 13355835527) (lf 13355835527)) (node (lf 15906250925) (lf 117661971955796) (lf 15906250925) (lf 15906250925)) (lf 1695949) (lf 136904835915977)) (node (node (lf 99516071190675) (lf 3211649) (lf 99516071190675) (lf 99516071190675)) (lf 33538661720085) (lf 5704933395) (lf 1007735)) (node (node (lf 33537050976269) (lf 123155906297886) (lf 33537050976269) (lf 33537050976269)) (lf 35738222026805) (lf 136903762026697) (lf 2072701)) (node (node (lf 88255274378863047984037892) (lf 126455917625396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55531042054213) (lf 15101272273) (lf 3522845))) (node (node (node (lf 110511187370117) (lf 3440993) (lf 110511187370117) (lf 110511187370117)) (node (lf 91277957943850287122137102) (lf 125359358771296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14027432133) (lf 1007723)) (node (node (lf 7822230220957683957892) (lf 10470227996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11437512780695877238806) (lf 102762974708232082422267924) (lf 2056403)) (node (node (lf 8191210140627843072142) (lf 1335363) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115557138605) (lf 1794203) (lf 1024113)) (node (node (lf 56628540203047) (lf 15772074038) (lf 56628540203047) (lf 56628540203047)) (lf 7822338331541218279556) (lf 1062977070778040484) (lf 3506473))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ad620685370a21 0x2ade52f853914c1 0x2adc29f853514e1 0x21fe460887e8a7f) (w 0x5b255bc4db0a29 0x222a131c26104c6 0x1b8c289488b919e 0x235443645138a32)) (q (w 0xbfa55cc8510a33 0x226441386150dde 0x21c443987b90f76 0x103431d81fb0a26) (w 0x235441047b98e66 0x233646788cc9577 0x8dc1ce81f305f5 0x1eb43f6880703be))) (q (q (w 0x3c3d287ab0f4e 0x1bc428a4abd8e5a 0xb1417e4abf8dca 0x13f2561c10d1583) (w 0x234a562c4db0a66 0x45c01148d391aa 0x43428b4ac78226 0x136c39985331593)) (q (w 0x149437c852a9597 0x14ae2e284190a4b 0x3d4566c3f30a11 0x2b46373877a959f) (w 0x2b4e50e83331361 0x27944f4869113b9 0xc9c19189b095ab 0xe8c1d2824895af)))) (q (q (q (w 0x158c2b58a4a8747 0x296c2b08a6c95b3 0x157c48a4ad995b2 0x2b6e56c89251226) (w 0x2b762b58569149d 0x2b74544856714b5 0x244c2b2891895bf 0x26b2570cadf124a)) (q (w 0x218a571c9e70666 0x1842572c86d11aa 0x23043ed4ad195a2 0x233c41a47db9032) (w 0x2ba61988ad295cf 0x2b4c574832d1391 0x6dc0d0895e95a7 0x144457284fe95d7))) (q (q (w 0x2bb626d870f0a6a 0x22ce3e088b30de5 0x2bbe193832b1391 0x29c240cc8c11031) (w 0x2932578ca4f0aaa 0x2bc657885510ace 0x2bce44c88b110e1 0xbec57acabb1029)) (q (w 0x2be637685f895ef 0x249257dc8cf10c9 0x2bf6489891b0cd2 0x17f257fc6910bf9) (w 0xc6c4f54b018cda 0xcb44d74b039362 0x2432581cb03062e 0x2c0c4858907062a))))) (q (q (q (q (w 0x22064418880960b 0x2b9e1dc8ae7102d 0xd240a34b0785c2 0x107c29441478aea) (w 0x243419789248693 0x149a2bacad3120e 0xc844864b098b8e 0x2842585cad7120e)) (q (w 0x2b8a586ca0b0ace 0x10842924b0f95de 0x2bb63928aec9623 0x1402589c62b14fd) (w 0x6ac4944b158e1e 0x4463ea8110962f 0x1b7441b881905d5 0x24ba3eacb070772))) (q (q (w 0x24ba583c94b0666 0x254258cc933065a 0xbea58dc955065a 0x5e213ac27904ea) (w 0x208417d42798332 0x2c7e16282e6963b 0xb8617586dd05c1 0x26b2175c7bb0fb9)) (q (w 0x1eee56b89cf065a 0x1174405887b10bd 0x1e0455947dd846e 0x2c863c5892295af) (w 0x13ee27d86db0a05 0x140e11b87b51019 0x22fa36dcaf7163d 0x1b6a406c817119e)))) (q (q (q (w 0x17e236dc2c50e4e 0x66409d4af78dde 0x114423f84529647 0x2c9e4678816964b) (w 0x29164d38a450045 0x2ca618d83331405 0x2cae43488831039 0x2cbe27f8b2d85ce)) (q (w 0x219a598c71d058a 0x13fc599c88d1162 0x1e3c2ba4b358bf2 0xba43788500966f) (w 0x2cee44188689673 0x273a59ec71d165d 0x284259fc9db036e 0x257a5a0c1ad0356))) (q (q (w 0x2c425a1c1ad0332 0x171c2924b458b82 0x2d2646a8892968f 0x1a443664b4b9112) (w 0x2d3e5a58614969b 0x286a5a8c785150d 0x164c2384b538f0a 0x2d5e3c68aae96ab)) (q (w 0x2962405c80b046d 0x1e344e34b598f1a 0x28425aec9b116b7 0xccc5444b5f8f12) (w 0x12142384b61937a 0x2d8e2f184a30af2 0x1b5a5b2c59f11fd 0x24325b3c6990566)))))) (q (q (q (q (q (w 0x1edc4114b698f12 0x2c7c162881705fa 0x8a5b5c7270e22 0x4544acc94f12b2) (w 0x25725b6c1190236 0x2db44c68a2b158e 0x206640c88d0958f 0x1864468c7350e8d)) (q (w 0x4ea5b8c52f16df 0xcac4eb4b738106 0xc4c4854b75922a 0xcac4e64b779212) (w 0x24525bbcb77063e 0xbea5bcc9130a7a 0x233c3fc4b7b872a 0x230441b4817902e))) (q (q (w 0x16142e748378ff6 0x5de0bf81770946 0x20a428d87bf10e9 0x2df61f886008b9f) (w 0x2dfe0e781d71236 0x14425c0c75b0e11 0x1bc41724b838b62 0x2e1e2af8746970b)) (q (w 0x2c825c4c6190e6a 0xc6410682810daa 0x1e3c2ba890d0422 0x238a5c5c1c90e82) (w 0x22ec3d54b8d80e6 0x2e460078807171f 0x17f430082650d45 0xdec1c482489727)))) (q (q (q (w 0x3c5c7885c972b 0x126c5c54b8f88ba 0x2dbc2a483d5085a 0x1864032861b1712) (w 0x2e2616282e296df 0x2e0a5c5c8bb10b9 0x1f044368b978e56 0x219446788529733)) (q (w 0x2e7634e85fc9737 0xbea5cfc69d0bfd 0x2e8e3968ba1858a 0xe2e1be838b0491) (w 0x17e25aac5a716a9 0xd4c1d54ba583ae 0x1eca1d5c17f02f2 0xb4c06347b38f6a))) (q (q (w 0x2e9e16a87088f6b 0x209c5d4c88310e5 0x2eb60eb821a9757 0xe545d14baf8c7e) (w 0x2ec63ab87089747 0x1c745d9c0d509f9 0x2d564908b54976b 0x2d545dbc781124d)) (q (w 0xf543a3856f0836 0x142c30c85d50e6a 0x1f044318bb511fe 0x16c4395851110da) (w 0x2dbc48a84db080e 0x1e3c4864b5596e2 0x2ee6484832516e3 0x120c26b4b5596aa))))) (q (q (q (q (w 0x1e2c49186d50d9e 0x135e2ea817f034a 0xf7c0eb86450bf5 0x1b3c34486911236) (w 0x1f044448b210e3a 0x24041cf82fb1042 0xa1c1408bb709ae 0x15d4197820d0512)) (q (w 0x1cb4162878f121a 0x7c40e4874105e6 0x244c212861b00ca 0x1d1c28e851f083e) (w 0x186439a8b55122e 0x135e5b789151772 0x135c485831916e1 0x75c32285f889af))) (q (q (w 0x284c1ef8a0a8a3b 0x136c39985108a3f 0x2dbe26d84fc96ab 0x97e36a825f0d99) (w 0x2b0a5ddc5490e8d 0x97c3524ac38e66 0x894106425f8d9a 0x2eac17f46a58502)) (q (w 0x215e4418856977b 0x3a5dfc3df09f1 0x2c723d5c7ad0f56 0x2b945c147ad8f82) (w 0x2c7626d872b09fa 0xb9c5c1c6f109f9 0xa1c14083c69783 0x2f0e25886cc850f)))) (q (q (q (w 0x25725e2c14b02f5 0x2e025e3c5b10b6a 0xf7c4ee4bc989d6 0xf7c4f84bcb93aa) (w 0x21fc3fd4bcd93f2 0x20063df88008ff7 0x207a414c7bf1051 0x2e4411b47bf8f7e)) (q (w 0x201e4038236903f 0x2a4a43fc6ef05f5 0x217422e4b918c8a 0xdd61ba824890bb) (w 0x2eba5e7c78f1415 0x222c3fc4baf854a 0x2dee3968b7a97a3 0x21525e9c78f139d))) (q (q (w 0x30c16c48559162 0x2f565cd84fe8187 0x2f5e3db886509f5 0x13fa5ecc69f0bfd) (w 0x1e3c4d84bdb87b6 0x1e9c3d2800e97bb 0x1edc43284fc8f4b 0x1ede45887fc8f4f)) (q (w 0x287a3fecbbd0a2d 0xe4c1804bdf8f1e 0x7243524be18e66 0xc0437282f88d4b) (w 0x283c18c89f485f3 0x1b963c58a1a8603 0x28325f1c55f0859 0xb1417f4be58f1e))))))) (q (q (q (q (q (q (w 0x2fa61fd860097cf 0x8725f5c7811409 0xbfa5f6c1d70c8a 0x1c223e0c7c11042) (w 0x31a16bc4e905ae 0x8144d84bef8292 0x2eec5f1420593d6 0x2c725f1c3d50e8e)) (q (w 0x223c2fd4b1d8e3a 0x35458e4bf19106 0x2fce18f84d6963b 0x20845fac8d50fed) (w 0x2fe62ab874697ef 0x2fee26b86190e6a 0xa0436a83310dc9 0x126c0e48211041a))) (q (q (w 0x2ba403283d5085a 0x186c30c87410f1e 0x2fce5fd8bf309ae 0x2fcc5fdc56b0e8d) (w 0x135e26b86190e6a 0xc0a30cc7330ff9 0xe4c5d047fd9052 0x2ff6272852697e7)) (q (w 0x2ffe1ac83570e11 0x145a600c289014d 0x300e39983031756 0x1d1a1bac37f06e9) (w 0x2bd4172437f8ac6 0x180424385fe980b 0x3026400821a980f 0x2222605c4e50a11)))) (q (q (q (w 0x17da410c82111aa 0x15ba606c2e70dde 0x1842607c4250836 0x1f72608c5170dda) (w 0x2aca609c1410286 0x17ac3114c158efe 0x10fa60bc7350ca6 0xa341d84b9b9736)) (q (w 0x30662e285228763 0x306e27585c10a45 0x1cfc08f84ed0a51 0x307e57284fc983b) (w 0x2ab41ba4c21956e 0xe0c1244c238702 0x1c6427f437786ee 0x309646788948707))) (q (q (w 0x1852613c4a50d71 0x17ac30f4c298dda 0x30b6376851a9857 0x14cc5628ae50a2d) (w 0x30be26d872f081a 0x21c418186f10a35 0x1bac1814c31904a 0x22c446c88250ef6)) (q (w 0xc0e44b88991182 0x1bbc441889b0c29 0xdc459c487390e6 0x1dfc491489781aa) (w 0x145c4398c029137 0x16fc61848738e5e 0x184a460c39f021a 0x50c2bb48d98606))))) (q (q (q (q (w 0x300e59985f49673 0x1f62618c6890edd 0x2ce40b0887711aa 0x22620a1c4e10286) (w 0x309443247d99162 0x21de26085e290cb 0x178a44cc5c70bc5 0x30962608b398b8a)) (q (w 0x29aa449cbf51125 0x207a5faca4b0cde 0x50409f8095012e 0x2560c2817102ea) (w 0x25e53e85bf12d1 0x225a434cbf110d1 0x140244bc8671036 0x1afc3bd4bf19656))) (q (q (w 0x2236458888c9867 0x30d60f884070c45 0x249a61bcc290a2d 0x146445e4c398efa) (w 0x30f60a5835a9877 0x178a61fc3db0899 0x15145fe4c418a5e 0x310e3c2892297fb)) (q (w 0x3116326863914a5 0x2ab2623c6910edd 0x312634386810ede 0x29ba625c77d14f9) (w 0x1df452e4c4d8efa 0x31463be8a04989f 0x1422629c0590c45 0x315627280f181e2)))) (q (q (q (w 0x315e33284cf0da9 0x304a3d9c7b3001d 0x6140b081650116 0x304e039843e8117) (w 0x21ca62cc77d1559 0x1e0c50e4c5b881a 0x235443184f898bb 0x14cc1ef851510da)) (q (w 0x287a436c71909b6 0x179c3094c5f8efa 0x2f565ea843a98c3 0x23e615282a311f1) (w 0x20ea631c3510e11 0x179c30a483b907a 0x248a632c72f081a 0x29aa633c8e3054e))) (q (q (w 0x114a634c8f3054e 0x246a635c4cf0cb6 0x1e0c4934c6d90da 0x31c63c6892298df) (w 0x2ada639c799124d 0x1df44d54c758a66 0x31e63c289e498ef 0x31ee34983ed0bf9)) (q (w 0x92263ec77d13d1 0x187263fc38506f2 0x136c6104c818bd6 0x320e01d85089843) (w 0x286a642c40d0a21 0x1f92643c8ef054e 0x21a427c47e5907a 0x31ae2118c6a90d3)))))) (q (q (q (q (q (w 0xfac22e8b8b1081 0x1e543ce8ab09717 0x19343248a588f3b 0x25a40868a049913) (w 0x323637e86029917 0x323e4b1810d13f5 0xb62600c05d1801 0x1a1c3ae42d98396)) (q (w 0x1aee34186ba8ebb 0x10ba218c3d50861 0xf54216442f87aa 0xff61e983fc885b) (w 0x1012278c3d709e1 0xf4c1ff440587a6 0x10061e9840087ff 0x14aa201c3d30805))) (q (q (w 0x724106452b8a9a 0x83e0e4820e841b 0x1a8235cc6830d71 0x1a0435146a18d02) (w 0x7be0e381ee8d47 0x2eea0f6c1c703d9 0xd5c0614bbb8e6e 0xd5e2a58c548187)) (q (w 0x1a3a613c683184d 0x704101468f8cf2 0xfae1e583ea8407 0x105220bc3cd082d) (w 0xf2c1f44415879a 0x1abe33d86ae87d3 0x77a2f4c67d0bd1 0x6fc0f041df837e)))) (q (q (q (w 0x2c7e3888b1e83c3 0x2ad262ac62d18c9 0x1d045744ab58e5e 0x1b6e38886da95d3) (w 0x2f8228ec71b0a39 0x1c5444b4be1821a 0x230639688c0912f 0xc0a5b1c3d316c5)) (q (w 0x1ca456843038e5a 0x50e2dc814295a3 0x2af246cc73111b1 0x1ec40074abd837e) (w 0x1ea63d4800e8f63 0xca007c7af001d 0x1f3c05c40338f7a 0x1ebe40182368173))) (q (q (w 0x8da3dec805046d 0x203c12c42379012 0x9fe408827e84b3 0x11721a5c82b0695) (w 0x217c22e47cf90b6 0x1176430845c9007 0x17a22bbc8790aed 0x22142f44805910e)) (q (w 0x202645a86f28bd3 0x1bca407c8b90de5 0x23543f046f3916e 0xd2e46a834a8fc3) (w 0x20222bbc8cf0aed 0x22c413f4809919e 0x1f8e44187e284ff 0x1f323efc83d0fbd))))) (q (q (q (q (w 0x20f401947cd907a 0x2e641e80b88067 0x1eba12cc83d04b1 0x23243e747af9192) (w 0x1fbe46587ee8f9f 0x1ea2408c8cb1145 0x232c3de47a99196 0x1fc645d87f08f7b)) (q (w 0x212a415c8bb1081 0x22b4421483d9176 0x3e456800e9083 0x211211bc8ad046d) (w 0x21ec426484390f6 0x1ec643d87b0908b 0x8a401c87b1005 0xf5c011446788ce))) (q (q (w 0xf4e1e9802287af 0x8a425c97d0045 0xf24011484d947a 0xf561ea80228793) (w 0x8a1ecc3d90045 0x11b4011446188c2 0x216e4da802288db 0x8a42fca330045)) (q (w 0x289c01148619446 0x21ee504802290f3 0x8a441ca490045 0x28ac01148859482) (w 0x228e4f78022910f 0x8a456ca370045 0x28bc01148b19222 0x22de4e98022916b)))) (q (q (q (w 0x11c2011c9370045 0x260423840218042 0x5e00b84709173 0x22e200ec01d08e1) (w 0x72c0614471933e 0x212e0de884a8187 0xf22426c99d1099 0x7341ec43c992fe)) (q (w 0x20160e2880487b3 0x216a2f4c1c50bd1 0x265442f485b92da 0x21864c2886090bf) (w 0x21ea43cc98910f1 0x26ac441487b92f2 0x22164d188849107 0x228a443c98d110d))) (q (q (w 0x266445648a392ea 0x22c648288b0915b 0x22da45ac9911169 0x24b401148b792e2) (w 0x22e62988b1c8047 0x17ea45dc1d71819 0x2bdc17148c983ae 0x1e463548cb83ae)) (q (w 0xd9c1b4894c919f 0x19343218a5091ab 0xb24163881e9223 0x24de17082e503aa) (w 0x133c33283f108a9 0x2c9c44588ca92eb 0x8452248cb8e36 0x25f65548017003a)))))))) (q (q (q (q (q (q (q (w 0x11524c0c88b0bed 0x267e33284cf07ea 0x26d61c9810d05f9 0xbf24e9c73d0c45) (w 0xe7c56149ef9052 0x133c33984529413 0x14d429d8a4a9447 0x1c3c3868a62944f)) (q (w 0x94423c87dc9457 0x28be2fb85f90cf2 0x28ce4f286a913bd 0x28de3928535156d) (w 0x28f61628c051585 0x20fc1f44a418726 0x137c26e8b8e907f 0x7dc0fe881e9493))) (q (q (w 0xad4156824883ef 0xab637f852883fb 0x86a15ac1fb18c1 0xbf257bc1c1037e) (w 0x1edc4614b1d859a 0x30160fd8614971f 0x3d607280f50791 0x25f2606c41d0899)) (q (w 0x21ea632c5cd0b96 0x31ae00b801d0042 0x2c42648c1f905fd 0x1f940b84b118242) (w 0x291c34585f49927 0x32561e583d11462 0x2aca64bc5cd0a49 0xf2c27c4c998f2e)))) (q (q (q (w 0x22843474c9b879e 0x204a3e7c6790f9e 0xbea154c2a90f5e 0x107c29148138736) (w 0x9443474c9d8e76 0x204e1658812993f 0x2e52650c67d0bed 0x328e0e486830516)) (q (w 0xbe2652c6ef0c29 0xbea653c26f04da 0x6fc10e4ca984de 0x14430a4cab8382) (w 0x9c41368c60995b 0x32c61c082f0995f 0x1d142fb888d1185 0x32ce38687230bce))) (q (q (w 0x1d12656c04f1959 0x1bbc17e4cb58dc6 0x32e62f385f4996f 0x328265dc5e50bed) (w 0x1141e94ca18cf2 0x32fe34c81ee997b 0x217a660c02d0439 0x330e00b8021003a)) (q (w 0x331627285470691 0x308a663c8571189 0x32f2611c3811356 0x28646354cbd838e) (w 0x1ef40f989ec98d7 0x19f42fa4cc98f52 0x1f644614ccb8cf2 0x10942574ccd8e8a))))) (q (q (q (q (w 0x173404e84c50d62 0x334601083d4999f 0xa4e149829b1015 0x334e35982070c3d) (w 0x8400b801d110d 0x164c4be4a7794ee 0x1e3c50e4cd58b4e 0xad266cc78719af)) (q (w 0x224c10f4cdb8e62 0x17e45e8821c99bb 0xf1a5e8c5e703f6 0x18520d2c2bb034a) (w 0x179c31782b5092e 0x327215ac1fb0e62 0x149266fc54709ca 0x114a670c103080e))) (q (q (w 0x25f2671c65b083e 0x1002672c4bf0992 0x1dba673c509090a 0x1a643b74ce98eb2) (w 0x32f2675c249172a 0x5c2004ced803a 0x33c63c789ea99df 0x33be284848519dd)) (q (w 0x1fda679c8291139 0x20dc1dc47ad8f5a 0x1fdc55d8b7a906f 0x33de2c98c6a99eb) (w 0x1cc40fd8cdd0c29 0x2e4267cc62f0bce 0x1e3c3724b918c96 0xadc157824899f7)))) (q (q (q (w 0x1e2c3c08ab099fb 0x10642108cd099ff 0x34063988c0499a3 0x2a94010801d1109) (w 0x34161f784549a07 0x341e592840508a1 0x188c30e828b0419 0x114c01d844a9a13)) (q (w 0x34363c08a1e9a17 0x1422687c4050895 0x40c17c4d1181ca 0x30c268ac5251a27) (w 0x1e845004c3186ba 0x15f43ae47a193d6 0x108409285249a2f 0x346627683d6824b))) (q (q (w 0x13e268dcc9b1449 0xbea68ec88f1676 0xe46398839103fe 0x24268fc20105fd) (w 0xd605880b3006a 0x1724058c4bd0bc5 0x348e04980b29a43 0xeb61d68241075d)) (q (w 0x271a1d7c4a30861 0x1df44e54d258f0a 0x34a63c489c89a4f 0x1c22695c7831361) (w 0x1e0c4e54d2d89e2 0x34c659d85009a5f 0x2c262a881191611 0x1b5a629c05718a5)))))) (q (q (q (q (q (w 0x4742934d338d26 0x34de3c389bc9a6b 0x10ba69cc07907ad 0x28da69dc5270946) (w 0x18dc4e04d3d821a 0x30a455a4d3f936e 0x1a540f485fe9a83 0x351632389c69a87)) (q (w 0x351e06a810d1841 0x187a434c3df10d1 0x2efa6a4c61d09ae 0x17ac2ff4bbf8e32) (w 0x194c2f585fc9a97 0x353e27285289a9b 0x1b4a6a8c72f156d 0x17ac6a44d538962))) (q (q (w 0x30826aac7350ca6 0x2d246084d578e56 0x133c36b4c118a32 0x356e60184fe9ab3) (w 0x178a6aec3df09f5 0x35862a68d5f899e 0x358e0e081c305f5 0x1c226b2cabb1179)) (q (w 0xe5417e4d678bd6 0x35ae33487469ad3 0x281a6b6c783140d 0x2f41e44d6f8f1e) (w 0x28d460289b2817b 0x12dc51f86590ce2 0xf2c1e68629086e 0x12de3ec885507a2)))) (q (q (q (w 0x2f26b8cb2b05c9 0x2e6445e40bd81de 0x35ce19689b29733 0xc8c4e84d758c9a) (w 0x35e63be8a469aef 0x28826bdc7871459 0x1e245034d7d87e2 0x36062678a209aff)) (q (w 0x2b261e783cd1591 0x5fa6c1c41b0c39 0x190c2fc4d858146 0x324e64988749b0f) (w 0x36260d681a302a1 0xf3c1e68c930a35 0x10ec32689b29927 0xf2c1e6806700fa))) (q (q (w 0x2b245728c9a80fb 0x362e38787270a6a 0x363601080170791 0x363e51d84810982) (w 0xd9c1728b2b1629 0xf2c1e782c501aa 0x165c5124d918e1e 0x1c2c3878a471b27)) (q (w 0x178c250817e8e17 0x130c62087448943 0x1a4451f82c10c92 0x26cc0eb8a310ede) (w 0x5c1e385c9065a 0xb941b88a470b36 0x2bec3df88bf163e 0xb1406a8b1510d6))))) (q (q (q (q (w 0x1c9c1e583cf1476 0xd4c6bb81b70e1e 0x8ec120834f06b2 0xb0649a815102aa) (w 0x22fc620cd750e89 0x159c64d8a2115f6 0x2c26bac70f0a5e 0x28a451080b18b8a)) (q (w 0x35d40db85350a82 0x218c3a588b29aeb 0x27441628d751936 0x167452380170646) (w 0x28ec1e482c10b3e 0x1c3c39383d1079e 0x28a46c589568583 0x1934510852b1a42))) (q (q (w 0x326e38787270e8a 0x1504514852b1441 0x326c6b94d758a6a 0x144264dcd75036e) (w 0x326c2a88a290ee2 0x28ec1e680211aea 0x2fc5128727079e 0x326e06a82e48ee3)) (q (w 0x1674523893506e2 0x22cc45f87710b36 0x218c57d87bf0a32 0x1c9c1e883cf10d6) (w 0x1dc61628a250e1e 0x354010859d1269 0x1dc427c8b151aea 0x1c3c1e583cf1476)))) (q (q (q (w 0xb046bb80bf144a 0x542160cd7b144a 0x1d123b8c1ab0342 0x2884326807d198e) (w 0xf243b8813b00fe 0xf34326843a80fb 0x1cec29447718796 0x168451a8cd1162b)) (q (w 0x1d2c5d08a4703f6 0x28ec4bf8957073e 0x20a400984e51366 0x1c4445f8809118e) (w 0x2744162872707a2 0x334464b4d73879e 0x1d2c52385a10042 0x19c3b88a211ae6))) (q (q (w 0x4c4d98a3b12fe 0xf4438888bf1012 0xf3c4e882c50e4e 0x361a6b9c8c510ae) (w 0x1c441e883cb03ae 0x288403987709aeb 0x35d4518850907e2 0x35cc09d81b311e2)) (q (w 0x22fc462888b10ae 0x6ce27289b313a2 0x1cec20f85eb1a11 0x190c5108a351462) (w 0x26cc314864d0c72 0x1c9c0d987449ae7 0x6ce05f89d10e22 0x28b46c3c5971af1))))))) (q (q (q (q (q (q (w 0x28840d985431b17 0x14241fd83f10792 0xb042728323017a 0x291c2cb8d7a8367) (w 0x1efc45982e30ec2 0x75c6ba88911112 0xf3c6b981b31462 0x1c44162872707a2)) (q (w 0x15fc160832313a2 0x35fc19689b313da 0x1d8613281ec8367 0x25d45be85fd00fe) (w 0x28d451885eb07e2 0x192431c8643147e 0x362a6b9c9b30c52 0x1dc46be4d8b8a72))) (q (q (w 0x4ec06280670a12 0x255c08181a100fa 0x35d456485171462 0x2314445851910ae) (w 0xf3c1e688bf117a 0x274438880bd0e4e 0x1a44523407d8646 0x17ac51685fd0f26)) (q (w 0x28d45188d7307e2 0x18e43218a3f1442 0x1d1431486490c9a 0x6cc5148d8b00fa) (w 0xc8c4e887110e4e 0x26cc4f6857f0582 0x1d1203ecd7f065a 0x28a4510864d1732)))) (q (q (q (w 0x15742a58561145a 0xcb44d9807d0a5e 0xb0419189d10e22 0x1c9c2bf83cf079a) (w 0x24d203ecd7f13da 0x1cec1a440bd8292 0xf441e68c048367 0xd261f885088583)) (q (w 0x243a5ccc5c91b09 0x165c516407d80fa 0x343e6858d0e980b 0x28fa6b9c3850edd) (w 0x27bc43a4d7d8f0a 0x2f605e895693df 0x16ce08685b31925 0x28b2023c08f008d))) (q (q (w 0x324e2cb808f8f1e 0x2e961e883cb1749 0x22ca604cc091121 0xf441e787490e5a) (w 0x362e2b4890e9b0b 0x363c6cac78d147d 0x365e6c585c90bc6 0x5c6cb81a3121d)) (q (w 0x28b42cf81510b36 0x290c2bf8a3b1ade 0x365e50383c900fa 0x365c6ccc331121d) (w 0x178a6cbc07d1486 0x1efc4484d9b8986 0x14a26cfc2e71b3b 0x149a6d0c5270946))))) (q (q (q (q (w 0x36826d1c7370a92 0x28ec010890f0aae 0x2fe39b80bf018a 0x1dba6d2c32b13a1) (w 0x2fe05f8da78916 0x2f20cfc19f16e5 0x366a05ec18d0326 0x63c4ab88f10b92)) (q (w 0x5820c6c183030e 0x1c7406a82e50fb6 0xcac4e882c506ce 0x24d4512818d121e) (w 0x1e3c516859f0b2e 0x1ccc2d94161827a 0x64e195890e831b 0x2ed44e845b393a2))) (q (q (w 0x243c2b1832b144a 0x14bc1e7886f15f6 0x255c0a48b97126a 0xf3451680bd031a) (w 0x14bc1ca813d079e 0x28ec6d3802102c2 0x369c01081611b16 0x366450380bf1452)) (q (w 0x205417240bd9476 0x1c7406a80bf9166 0xf441e782c506ce 0x24d20b0cd930b66) (w 0x1cb40b0818d8b3e 0x155c4874161811e 0x364e6cc8a0696e7 0x2f605e874902c2)))) (q (q (q (w 0xb920b0c65f11a1 0x2fc638e80d517e2 0xf2c1e78c93144a 0xcac4e882c506ba) (w 0xf2c1e78bf09927 0x524649893497e3 0x5ac0a94c93940e 0x2f4198834f1926)) (q (w 0x15fc4f68d97121e 0x35b205ec07d1486 0x18ec16041538662 0x54c5234c938e62) (w 0x365e3c18a4682a7 0x325651887131929 0x290a6d3c77f147d 0x1f605e807d02a6))) (q (q (w 0x274416287171011 0x22543c18a07064a 0x1d2c39683d1079e 0x26cc1978d6c817b) (w 0x2f639680bd0582 0x1d1a0a9cafb1a35 0x36ae39a8da98cb2 0x35b64e883251ad9)) (q (w 0x291a6d6c65311a1 0x1c5c3794daf8efe 0x1cb41e883cf058a 0x1bce5d48d6d0e96) (w 0x367a03ec07d121d 0x149a5d2cba503ae 0x2f26b6c52300c6 0x369a05eca470c52)))))) (q (q (q (q (q (w 0x291c05e8a350cb2 0x168400e40bd93da 0x161408d8529084e 0x1cdc2a484e51ada) (w 0x28ec03e80bd121e 0x367e08d890e817b 0x26409d818302e5 0x7cc3e3806700e6)) (q (w 0x2fcc1c98cc90442 0xcc45038365054a 0x1451c897b08b2 0x155c4f6800d0012) (w 0x20043f287bf05c6 0x2e9444880c91052 0x2744162851d03ae 0xcf46cf890f0656))) (q (q (w 0xf441e5895702ae 0x1f400c813d13da 0x26cc32c8a3f0c52 0x1c6432f8a210cc2) (w 0x2f451286531462 0x12dc4338bbe800b 0x142e38a2d0a7a 0x28844f683cf0b5e)) (q (w 0x28943298a310cbe 0x367c2924005817a 0x2dcc03e842b000a 0x161c2c28d6c800b) (w 0x1cdc03e8b73000a 0x262138524800b 0x54400e800d8242 0x26600c859f0b36)))) (q (q (q (w 0xcc44e88ba3140d 0x20a448781fb0656 0x18a44d982c1113a 0x55e199890e817b) (w 0x27b40028a35017a 0x1cdc5b98746800b 0x13942a48d6c817b 0x1cdc3a341738e6e)) (q (w 0x12de3f1882688b3 0x1d1a002c0050179 0x1f9639b80bd8a9e 0x18024bdc6910bfd) (w 0x1cb40024a3987fe 0x62c0b8400593da 0x14dc68d418b8726 0x5542cf85a5145a))) (q (q (w 0x15fc24586a10476 0x2cec171835d0ede 0x222444787bf1b0a 0x1c6c0eb851d1122) (w 0x198432989b31462 0x1cd41e883cb0e8e 0x64c4e88daf058a 0x36a451f46a18d7a)) (q (w 0x27b40b08a210d42 0x14514807d0032 0xcc46b746a18e6a 0x28b25b9c5d50ade) (w 0x2dce5b98ba59b16 0x2dce5b98563121d 0x1a845b9856b121d 0xbb42ff46a1800a))))) (q (q (q (q (w 0x1bd437b876f16e7 0x26ca5f9c6910e8e 0x324c664c90f0666 0x243c6c4817e9b3f) (w 0x3542e48c2f0206 0x24d400e80a106a6 0x167c2cd815102aa 0x3014512871d0afe)) (q (w 0x6451d819313a2 0x367a617ca2d146a 0x1c5468d88631692 0x5fa6cfc4f30a66) (w 0x362600c8d89022e 0x17240508353121e 0x166400e815102aa 0x15fc6cf8a250b2a))) (q (q (w 0x291c51680191476 0x30be5148a35185e 0x178c2d786f30a35 0x59c523801d097a) (w 0x15fc0a8859f0b3a 0x641e78a3b079a 0x28845d28a2d0e66 0x28a44ab810d185e)) (q (w 0x1bce3c18d9282cf 0x11526cfc82916f5 0x1e40d1845316c6 0x1f451d84cf121e) (w 0x30bc51081671b2a 0x143508a2d174a 0x726d3c9ed00fa 0x6a4690859b0afe)))) (q (q (q (w 0x369c3378d949b53 0x1bcc5238da9140e 0x30bc51081671476 0x143508a2d174a) (w 0x35ba002c9ed00fa 0xb92002c0051b32 0x1e1c521416786e2 0x19343a246a1800a)) (q (w 0x2e961cf82fc8de7 0x3622602c6a11809 0x55400e83530142 0x2b244ab857f0b36) (w 0x2bb443185af0a32 0xf3c51d83cd09fe 0x243c00c87270796 0x35da576c70f0a6a))) (q (q (w 0x24d44878aed01aa 0x1f46028a251afe 0x28b44f680051486 0x1a84516859f0d42) (w 0x16142e3815095db 0xd4c050817e8b0b 0x5440aa801d0242 0x15fc04c85e10b36)) (q (w 0x6451d859f0b0a 0x28b403e8aed1452 0x1bfc6b6407d8d42 0x12dc17e40998dea) (w 0xb14404412182e2 0x16162e38b10896f 0x1dc2350c2c505c9 0x1dc63268745198e))))))))) (q (q (q (q (q (q (q (q (w 0x2bb609d832301fd 0x14521807d1af1 0x131c1f6844c800b 0x14bc0a988be80fb) (w 0x31020a9ca250e1e 0x159c510852f0e4e 0x15740a98a250e1e 0x54e4f6890f1afe)) (q (w 0x363a3b8c0730ee1 0x10842294b11803a 0x31a602c3c900f2 0x45406f82d309da) (w 0x14ac5a2801c985f 0x1c9c66682c0968b 0x243c0d189569883 0x190c3a24ac99592))) (q (q (w 0x35be3938744999b 0x281c6bbc1b7121d 0x1d646bc4d898f12 0x363c6238d789b1f) (w 0x28ec67e82af06ea 0x746c6437592fe 0x1b5424584a91b1b 0x363e2bc8a3b0dae)) (q (w 0x199c51a8c411365 0x363a620c6290ca2 0x1c2c62085db06ea 0x1c9c3b8437593da) (w 0x1dc419089b28ee3 0x133c26a8a2111e2 0x36240a983750bc6 0x33a21bac9ed0e16)))) (q (q (q (w 0x28ec58847718d22 0x31062408b118982 0x35fa674c5971b2d 0x1c9c666437586ea) (w 0x28a46128d8c999b 0x31042f185af0a22 0x146468d85890b2a 0x333445f88bd15f6)) (q (w 0x1e2450383211366 0xf346c483751462 0x27b439383cf1476 0x146a1bac70b02a6) (w 0x17245148957021a 0x16bc1e783cd184a 0x362651d8d8c9a37 0x31046c48d1b0bc5))) (q (q (w 0x178c2a08d809a37 0x36062c48579144a 0x28d4510865b0d99 0x17d4160853b0d12) (w 0x12a444587d91452 0x36244378871184a 0x1c9c1e883cb1a36 0x31042f186430e16)) (q (w 0x166c6bc42c19b02 0x27b41ba81530582 0x28c44d98d7f1aee 0xb04193890e8583) (w 0x2608d80088583 0x36241fd83c90b8a 0x16242ca8357185e 0x14ec4878a251452))))) (q (q (q (q (w 0x1fc1eb43578a82 0x3d41a4890f09d2 0x25d41f8844b00b2 0x3d633284cf12fe) (w 0x30141e4c07f133d 0x14d44878a29185e 0x133c33280f5144a 0xdd416083571442)) (q (w 0x2d12002c153000a 0x1e408d842100fa 0x3d6064813a80fb 0x35f2160c791148d) (w 0x14d43a24005800a 0x13a41a443578e1e 0x1c2e2f5860086eb 0x190451f8c471461))) (q (q (w 0x2b245b1499f8c8e 0x288c67184551452 0x18ac4d98a35010a 0x311c2678a311aea) (w 0x288431487271476 0x219c446890f133e 0x1c441e583cf09fe 0x3540c6499f944a)) (q (w 0x1d146c2899e831b 0x218c57d8519117e 0xf2c1e7818d09fe 0x274438882c50e4e) (w 0x27b40a98005144a 0x267e6b884fe831b 0x35fa51dc3cb079e 0x28ec06a8935070e)))) (q (q (q (w 0x27b4162818d06ba 0x289400289d10e22 0x17146c4418d9af2 0x6346be4a3b8b82) (w 0x165c160418d9b0e 0x24d46c88a068583 0x2fc2564c1ad036e 0x291c49a8b4586e2)) (q (w 0x3622602c59b0b3a 0x30146bc858b1672 0x14d4514890f1592 0x2b261628d87144a) (w 0x36242a084bd1441 0x12042cb858b144a 0x12f42c68d889673 0x15045a28a21126a))) (q (q (w 0x2ce659c8a470902 0x162462082c1147d 0xb145648b39144a 0x4342e78a088583) (w 0x2744160818c8b9f 0x164f68153000a 0x2d120a9c1b70bc5 0x24d46d28a47058a)) (q (w 0x166c2ce8a25031b 0x324c51a42c18b2a 0x2b2633786591442 0x290c4f682c1121d) (w 0x14cc51442c1800a 0x2d161628d689673 0x14521878d1b25 0x173e2e78956980b)))))) (q (q (q (q (q (w 0x16bc1e783cd0b86 0x36242e485ce985f 0x16bc1e783cd185e 0x1cc42d98a3b1452) (w 0xd9c5f88a248b67 0x6b4503893519d2 0x14521890f0662 0x64c4f689d1058a)) (q (w 0x36ac51a85b30bc6 0x290c1608c05147e 0x6320c9c9ed000a 0x305c64a418d8b1a) (w 0x87c64981f1146a 0x2144400888b1692 0x1cc21c885910a6 0x2884478864b054e))) (q (q (w 0x12f4261849b147e 0xf2c1e68d891622 0x243a160c75f0962 0x1d7c2c48a25031a) (w 0x1452181930582 0x148c59c418d93da 0x189c5188703177e 0x324c0f88a35182e)) (q (w 0x200457d8b49043e 0x10e442c885310a2 0x288447882a700e6 0x130c24f849b147e) (w 0x28946c48b11097a 0xf3c1e685970b16 0x1d1c31484b10796 0x634523819313da)))) (q (q (q (w 0x3372160c0051486 0x192c1538c9300e6 0x130c51f8a2111e2 0x162c6c48b11097a) (w 0xb0439a8a3503f6 0x290c4f6818d148e 0x28fa0c6c193000a 0x18a456485f50d7e)) (q (w 0x1cd46b387471462 0x1b743758a350ef6 0xbe417e81fb0586 0x20a444587d911b6) (w 0x21d443788711752 0x255c086839f0a36 0x1ccc2c085830b86 0x28ec24e8a291b12))) (q (q (w 0xf3c1e6818d0b5e 0x290c4f683d10796 0x290c6648193000a 0x362c0c98481000a) (w 0xb8a002c0051486 0xe3c0bd418d86d2 0xb0627681b28327 0x23e6c98005011d)) (q (w 0x23c52180051af5 0x1b5c24f86ce800b 0x19941f8844a811f 0x18121e6c419097e) (w 0x1ad43674439839e 0x1e424e844c8b07 0x148a2d9c11b0a4a 0x40c17f45cf885e))))) (q (q (q (q (w 0x216618b8d7e90a3 0x17f2478c4eb0a4d 0x1d842fe49358e06 0x255e38187618c02) (w 0x216618f88591485 0xdd24e8c4cf08a9 0x1cfc185437581c2 0x28862bc85d093db)) (q (w 0x12514c4630ba1 0x1e64559485990b2 0x1012518caaf143a 0x28d62258d0b090e) (w 0x7400b802110f1 0x10ac68c4a3b94d2 0x28fe39d85250a4e 0x37606e80e710f1))) (q (q (w 0x10c2073c2850d71 0x112c22a84a500b2 0x2c46109843a9593 0x331259ccc55081a) (w 0x1cf45d34bf18e76 0x30162ad8746974f 0x114617c48507fd 0x324e2fe8c418bfe)) (q (w 0x98464ac04503d9 0x33262ff8cc58bfa 0x337606780d70f65 0x5c00e80211161) (w 0xd4c0aa4ce99242 0x12f4263801c86a7 0x2afe55f82fc9a33 0x340e55280171a05)))) (q (q (q (w 0x5e2591c1171645 0x1544292435386a6 0xe1c3b74d1b823a 0x32440ef4d698dfa) (w 0x201c3d887f1021e 0x14c28b4d719016 0x22f4414851905fe 0x10526bac10f118e)) (q (w 0x70c0c644938926 0x2e8c4bb418d837e 0x63638b818c9aef 0x14a26bcc78f131d) (w 0x1df44d24d7b823a 0x35fe1ef85f89afb 0x26926c0c1c5037e 0x1e244d24d858f0e))) (q (q (w 0x1d126c4c3131b0f 0x1e1c4c74d8b8e42 0x363e3be89a89b1b 0x1b423cac79512ed) (w 0x81c6154d91899e 0x13540da80b29857 0x362418689769b27 0x36561528af69b13)) (q (w 0x1cec6844d978c92 0x20943ec86129b33 0x369e6b282fe9b4b 0x33d60e181c119e9) (w 0x5c00e80211095 0x12ac24685791097 0x13546c980b50bc6 0xa4415188e7036a))))))) (q (q (q (q (q (q (w 0x32ac57b89a100ce 0x12364cd8cf51b2e 0x7a435987710491 0x1a442ff86cd05da) (w 0x265c4c984cf0bd6 0x18e432189a11306 0x123431486490c9a 0xc8c4d2896b12ee)) (q (w 0x266c0de832b064e 0x231a0decd8912e6 0x25dc32683571b3e 0x704193832312d6) (w 0x1c9c2b389830386 0x15444c58d8912e6 0x15a44d2855d130e 0x165c4c341bd837a))) (q (q (w 0x6f60de8902891b 0x240a473c1e917b1 0x6f46c64bd98656 0xffa0decbd9134a) (w 0x136c4044cab890e 0x33d60e281c30e2a 0x363a6c4c78f12ed 0x6f65ec89a5037a)) (q (w 0x24aa5ecc74b19e9 0x32407582e906e2 0x25bc38b81bf0386 0x1a341f442e9837a) (w 0x6fc00185f90bee 0x6f44b78717038a 0x190c19889a48d1b 0x33d4196896a99eb)))) (q (q (q (w 0x36c3e988410d1a 0xda41b8897705ce 0x6fc00580030386 0x222c0de896f0e2e) (w 0xd244c982e3164e 0x6fc0e189830ac2 0xba40de896f0e2e 0x10b2001c987164e)) (q (w 0x36e30f800b894a 0x2bdc1c78291078d 0x231c41488011ac6 0x25ac29d864d0e8a) (w 0x1c5c198832d134a 0x25dc0d581bd12de 0xba418b897285d3 0x25dc1ae83711256))) (q (q (w 0x6fc001818d05c6 0x1c5c40484d9164e 0x70c0e281bd12de 0x1f043fb40039206) (w 0xe3a5800285d3 0x25cc0de8d7712dd 0xe0e080031046 0x240c00183311af9)) (q (w 0xc5c3ca89a48007 0xe4818003063e 0x25bc0e083311aed 0xcc44bb468d837a) (w 0x1a363468d7c8f2b 0xc3468bd91045 0xc18f89728007 0x1d1a001c77d134a))))) (q (q (q (q (w 0xc481468d8aca 0x25cc1db8ba08007 0x704196831b12ee 0x13f23e0c1bd12de) (w 0x1f4e0de896f0e3a 0x210606a859f1255 0x263c0de896f0fa6 0x136c00189a90f0e)) (q (w 0x264a3e9c9a50a6a 0x192432189a1188e 0x2f643e0896a97b3 0xb8c3a2890306ba) (w 0x25bc38e81bf0386 0x22cc45f8749037a 0x218c57d88290f7e 0x269429a87d310d6))) (q (q (w 0xc4d481c50386 0x6f44b7871d09b6 0x260c6c089928f83 0x2cce5998bbe8fa7) (w 0x1fdc5eccabb1745 0x21041734cf59b2a 0x25bc38e81bf0386 0x2f6440a4841837a)) (q (w 0xcc44bb884117b3 0x1f040de896f0382 0x210648180031352 0x21044c783311b11) (w 0x240a420c7c11206 0x1f044208973063e 0xc4d4848d0f83 0x21062d2892a891b)))) (q (q (q (w 0x35e2495c3311205 0x12364958977091a 0x22726b1c5051a99 0xccc4814d778f7e) (w 0x261c2cb8d8c9af3 0x269400189a90f82 0x21409d4003891a 0x1f0639e8c2a891b)) (q (w 0xa615cb2b09f9 0x19146c040038e56 0x262c2ab89029b03 0x19bc3e94d898006) (w 0x36243a386290cc6 0x262c39b881b111a 0x6f44b7871d0006 0x2e841da8af68fa7))) (q (q (w 0x1cc444888291002 0x264c4c189971b02 0x198c337865912e6 0x155c3a3831f0c52) (w 0x7043e982e31206 0x262c39b81bf0386 0x35e44b5871d0006 0x25ca1dac1bd12de)) (q (w 0x10d418f86150e62 0x223410e85f91206 0x205440d8b490f6e 0x1c6c0e281bf0382) (w 0x21020e2c1bd12de 0x63417189a906ce 0x260c4cb871b038a 0x198c33786591326)))))) (q (q (q (q (q (w 0x6fc0e18bbb0c52 0xed44c381bd12de 0x2eea0c6c0031316 0x261c0c6896b0ce2) (w 0x636001898b076a 0x6360c6892b12ed 0xccc4b98cf512d5 0x25bc0e08903063e)) (q (w 0x18a40c689a1037a 0x240a0c6c9030f2a 0x262c39b818d17f2 0x6f66c3818d8006) (w 0x36120dfc99b1095 0x1e144d241c1831a 0x45416041c3831a 0x70e0e189a0838b))) (q (q (w 0x263a0dec1bd12ed 0x1141ff41c18382 0x17fc2fe85a7008b 0x1a5c26586d68583) (w 0x1e562aa81b2876b 0x1f4e0da84d50bc5 0x30942cd858b037d 0x262c0e085510386)) (q (w 0x6dc0de40038006 0x26a448181c10006 0xc0c68d7c8007 0x5343ae87088007) (w 0x243a0a6cbff0186 0xf442f4418d90b2 0x6fe1e88804837b 0x16120e0c4e51b45)))) (q (q (q (w 0x15841ba41c38a9a 0x7162aa81c486eb 0x233a1e8c55912e9 0x1cd46a445858ace) (w 0xd5e39283568bd3 0x359a402c70d1999 0x159c1e448418e6a 0xf362a383cc8793)) (q (w 0x2322425c7331369 0x18ac65948598e36 0x1f62aa807c9193 0x35d2467c72f1821) (w 0x1c6c45d49038e66 0x243e3178bd09177 0x3ee07d80130201 0x40631086f70c49))) (q (q (w 0x2a32310c62f19b5 0x17e2312c6390c86 0x24ae2f381d70e36 0x34fa4b5c02119d9) (w 0x2e34489496f988a 0x25d657d8bbe92e7 0x25de3208745117e 0xcfc05b8cad103d)) (q (w 0x86c17382e304de 0x20043df8ba105fe 0x7ec39882c51052 0x93c171481f8006) (w 0x20043df881f0436 0x86a40fc1fb058a 0x18bc657827b0f5a 0x9ee31081fb0e62))))) (q (q (q (q (w 0xbc65680b70f61 0x2aec17385f905fe 0x1fe43fb8b271116 0xbcc00282c50e36) (w 0x18bc0eb87310bce 0xb9a3d6c00303f6 0xb143df881f004e 0x203a40fc2f3000a)) (q (w 0x1ec41f4874d09be 0x10d423c86c1193e 0x17e42fb8a2f0056 0x86c025881f1122) (w 0x210c45087ad043a 0x1438d880b0f5e 0x18bc30a82b505e6 0x9ec2f3873103f6))) (q (q (w 0x188433d81d7058a 0x138c407427b8006 0x292440744e38eaa 0x1f3c415874f07d2) (w 0xfa6001847910ba 0x203c3d284dd107d 0x9ec1f4875509c6 0x10d423c86c104a2)) (q (w 0x207c44885f90bee 0xad417980050e36 0x12c10d86210cf6 0x7ec3178615043a) (w 0xad600185e70e62 0xb9a1f4c1bf1165 0x2e6c27c44e383ba 0x19ee26d853307be)))) (q (q (q (w 0xd7427e8b2b05c1 0x167c49946c18ede 0x1d56195890c8e9b 0x17fa3d6c6b10bd1) (w 0x1f3e3488c470dfa 0x17e2407c86518a9 0x2d2442a888d1672 0x136c5df886310ce)) (q (w 0x20ae38c85e70a66 0x1c6c1738d9d0bf1 0xcfc1a082fa907f 0xd0643f8612867f) (w 0x2a7a421c27104de 0x1842432c7250e5e 0x21fe2f38611881a 0x22863c2877d1561))) (q (q (w 0xbf24c1ca911985 0x103428b49879aca 0xb3417f498b8e5e 0x1f4406c498f8212) (w 0x78206cc0030f4a 0x30ec1ab47d1849a 0x1e6c5584993946e 0x1c9c4fa479b8efa)) (q (w 0x1ccc53d49978e4a 0x2a2a4cbc9971406 0x1e5c557499b8efa 0x14e42a18a4c9343) (w 0x42408780d8934b 0x26d644588ba9353 0x28be02a80590a49 0x2bde39d841f1835)))))))) (q (q (q (q (q (q (q (w 0x2ce61cf810d05f1 0x1f725c6c84f0829 0x1f7600185b70b76 0x2e6e26684c3002d) (w 0x22a04ac0030129 0xc49b408b8006 0x7de00181f6926f 0x3a3d2c0030f49)) (q (w 0xc3d4400f8006 0x29260018a488f53 0x1eaa3d9c0030f65 0xc3d847ab8006) (w 0x202e001880a8f63 0x201a281c0030a05 0xc3d748078006 0x1ef600187bc8f5f))) (q (q (w 0xa4a11bc003046d 0xc15442938006 0x2f460018cdc8553 0x29ea001c0031ae1) (w 0x245a5fcc9250a96 0x2fe65fc85490ac6 0x26ea608c7b11015 0x1b4261dca7303ae)) (q (w 0x1f0a657c26504b6 0x1e3c5434cb38f4a 0x7445a4cc38f1a 0x33365428021002e) (w 0x336e34b84c90d99 0x33a266ec7b308b9 0x184a676c5a70b26 0x20a45a482ff0dde)))) (q (q (q (w 0x1d1267ac8c7117a 0x47c2934d3f9aca 0x1b5a6a4c4ed0e7e 0x1d5c2d44d678d22) (w 0x75c1734d718ede 0x15d448582c51aeb 0x35e6492890d0632 0x35f651f842f0a49)) (q (w 0x10342078bd1037d 0x4463d481109b03 0x361611c82410719 0x326a06cc0b701b1) (w 0x297a6c3c71d06ce 0x289e5138a4d0a82 0x33726c4c54114ad 0x1c141ad4d8d87ba))) (q (q (w 0x1efc57d8bc09b1f 0x362c5e0c8c7117e 0x8343134d8b83ae 0x1a1c3b78c589b2b) (w 0x1dba6cbcaa90d02 0x187a6cfc6810d0e 0x20f420a4da383e2 0x2e3c10f483d90ba)) (q (w 0x2fdc10f4b8f8e8a 0x7ec5d04bf79742 0x36be3c58ccc9b53 0x1cdc0b984e50b9d) (w 0x173e0fd821e82e7 0xb8c1cd825704f5 0x2c9c39482c51b52 0x17dc3fb8b491576))))) (q (q (q (q (w 0x179c0eb87f91116 0x30242fb4db18c5e 0x36ce1ef882a9813 0x90c5568c231b3d) (w 0x36d66d8821a9847 0xb14110881705c5 0x2e3240bc71b03ae 0x1e1c5544b8d8f66)) (q (w 0x11ac2378ce89b6f 0xec200446588ca 0x17fc64a85fc8803 0xefc1988d9688d7) (w 0x184106446588ca 0x11be3c48a1880c3 0x13543664d9788ca 0x1a0c2f48a851b73))) (q (q (w 0x36e26ddc6850d02 0xaf415f86810d06 0x36f62328243047a 0x2aa46de879f1509) (w 0x8f415e82bf1b76 0x36ee12184651432 0x19646dec7891551 0x90c11e82bf1b76)) (q (w 0x2aa26ddc4651432 0xda46244dbf88de 0x84c5bd4c4986ba 0x153c2b2842c9b83) (w 0x1984112861e9b87 0x1a0c6cb8aa90e6a 0x13ea342cdbb0d0a 0x95c2fb4dbb85be)))) (q (q (q (w 0x1e3c5424dc584a6 0x367c2cf838c9b8f 0x1e0c5428aad0652 0x2864123823d0f1e) (w 0x91e6cb8aa908ca 0x7ec0eb871b1b69 0x13546e3438d8c5e 0xaf434086830d9a)) (q (w 0x2864121823d057e 0xb240fb4aad88ca 0x91c5564d97858e 0x2ab61ef892a848f) (w 0x1da6a0c40d1a81 0x43c61b4cb39966 0x4343dc4c378826 0x329665282fa9b3f))) (q (q (w 0x3d26dac8291692 0x136c51b84fd0206 0x278c195892081eb 0x1a1454d8291071a) (w 0x27fc18f89208d0b 0x198c54889c50d0a 0x90c232823d057e 0x1e34552423d848e)) (q (w 0x119450c823d0ce2 0x119450c8dbd048e 0x90e31d882a847b 0x91e5d6889318c1) (w 0x286215fc3311241 0x2a9415f84658f1a 0x1a04341823d0d9e 0x224e57a82e28d0b)))))) (q (q (q (q (q (w 0x28de0eb871b05c5 0x224a6dec05f085d 0x312416281d70e36 0x278c1ca87311b52) (w 0xc7c1958a1913fe 0x2a6c54889210662 0x19c432c8663138a 0xafc2328685154a)) (q (w 0x10f2232cdb7057f 0xb1c1714685998e 0x7de0fb86149127 0x28660e9829b0441) (w 0x2a460ec83e70bf1 0x2a6e40381f90f55 0xafc5548c2308dd 0x11be15f8aa90efa))) (q (q (w 0x36fa611c73d0c4d 0xc5c4904c49857e 0x1b4c2678d88998f 0x1e1445f8aa51ade) (w 0x1a0434182e5164e 0xafc5548711047a 0x362623789e3058a 0x36246dbc35d0edd)) (q (w 0x27fc2cf894701aa 0x1a1c2cb8a69198e 0x316423789e30d02 0xafc5548a851892) (w 0x2a946c88a5688df 0x1a0434186490c9a 0x2a1415f8aa9047a 0x248211ec46f0c52)))) (q (q (q (w 0x312411e89c5065a 0xafe3738612847b 0x1eaa11ec4650479 0x80461b4465821e) (w 0x179c40f821c88df 0xf7c57c468183ae 0x1a1e06b87aa8d07 0x87a40fc1d31015)) (q (w 0x248620a804b00a6 0x13f24a3c3e509f1 0x136c45f8afb0e1e 0x22ca4e2c3570a6a) (w 0x9b410149e38ea2 0x31aa101c21d0442 0x2aaa4ffc58d0b3a 0x14c10e4a578efa))) (q (q (w 0x2a163328d6694d3 0x2e32552c7851401 0x872554c45d07ba 0x1fcc0fd85cf0fa2) (w 0x87a57cc7b1171a 0xb82624c21d0fa2 0x20c262cc1d706ce 0x273a11bc373046e)) (q (w 0x8445b48318f12 0x27aa663c017003a 0x133c2254d678622 0xb2c4054d898cb6) (w 0x188445981d30d5a 0x36465a485e71192 0x36fe1f0840919b9 0x27320cfc567033d))))) (q (q (q (q (w 0xc8c50b4dc7862e 0x247c4f087891b93 0x37361a288b29b97 0x188a6e7cd671219) (w 0x9c6604dd18416 0x9c01682209983 0x19fc33e88b2805b 0x68c0da88e48cff)) (q (w 0x374e1918c3891cb 0x3d26b3c7891acd 0x13e40338435161a 0x144438788bf15f6) (w 0x1c9429a88bd0a32 0x1e143574dd589b6 0x116e22d87510ef6 0x2e3422e87511b21))) (q (q (w 0x8745df83e50be6 0x1ecc38784f91892 0x11722f9c7b10fe6 0x116c5544d9187ba) (w 0x7cc17b8aa983f6 0x31ac24885f31baf 0x68c2cd858b1baa 0x1e2450b8a1112aa)) (q (w 0x22bc4008d671a7a 0xbc05b8b690f66 0x63445f8afb09f2 0x136c28c851100a2) (w 0xd5c46388bd11a6 0x14d416d89c51326 0x317a5b4c70f0e4a 0x2da65b48c5f8f12)))) (q (q (q (w 0x359e18683231215 0xb2c14ac295100d 0x17cc17d843500ee 0x1f143d5870f09f2) (w 0x2aa203bc18d0f52 0xe8c125807703e6 0x234c14883c7071e 0x1ecc457870f09f2)) (q (w 0x64a03bc23d031a 0xb4416982fb02aa 0x86c0e782f10586 0x12442e480771bae) (w 0x6a42cd858b19d2 0x247c48289191202 0x231c40088290206 0x22bc06c815911a6))) (q (q (w 0x2bec27c802f0f66 0x1444028870f117e 0x63426d87250a6a 0x34f41c08993016e) (w 0x27140648b691ace 0xd5c45e851905b6 0x116a03bcb690646 0x31246df81f305ee)) (q (w 0x20041ef83dd081a 0x1ecc45788d3118e 0x144402887b10fe6 0x14d41ab88bd0a32) (w 0x3664c984db0e4a 0x1de5b480771ba5 0x1e2450b41939062 0x232c12b837285a3))))))) (q (q (q (q (q (q (w 0x1d3222dc88b0bf6 0x17ce4e2878901aa 0xf746df8d8113c5 0x1f1606784db07be) (w 0x1dc3a082f3066d 0x64c2f98b5e866f 0x17ce6e389088327 0x1dec0fd84970d5d)) (q (w 0xe6c165875305f6 0x162c66347f3846a 0x2f2c2b3859b1a42 0x17cc69e89530bda) (w 0x276c1d98909167e 0x8f41ab88bd0a32 0x133c332844a93c7 0x10d406c4aa98ace))) (q (q (w 0xd5c45e85190a22 0x36626d87250a6a 0x115c07a806715f1 0x3644ea83eb0ace) (w 0xbc3d9884713c6 0x231c400818d0e1e 0x144402888bf15f6 0x14d41ab88bd0a32)) (q (w 0x2dc4f084db0e4a 0x242459f85f31326 0x64c4e289db0766 0x136c38784f900ee) (w 0xd5c45f8afb0a6a 0x3d606a8b6481b3 0xc5c4fe45f3938a 0x2be618b89f893c7)))) (q (q (q (w 0x4ec18b85671799 0x1e1464f4b69836e 0x19c10182211192 0x200429a83e516d2) (w 0x17b44538357118e 0x136c38781d709f2 0xd5c45f8afb0a6a 0x2aa44a448c98ebe)) (q (w 0x1e1457c859f1272 0x1c3c1ed87c515f3 0x13e406a84070e4a 0x22fc57d870f05ba) (w 0x1ea43fa89e31192 0x3245e880cf01ae 0x22f428c851100a2 0x136c392853506ae))) (q (q (w 0x80a16ec9930206 0xf6c57c8435081a 0x35420388c71002 0x35c3d487f51192) (w 0x1440648bd1019e 0xd5c45e85190a22 0x40c26d87250a6a 0x1c3c16e84f91326)) (q (w 0x14d41ab88bf15f6 0x80e0c689c509b6 0x2b611080ad1965 0x9560c6824f04aa) (w 0xdcc1cd87530ef5 0x2e3424b849904aa 0x6343d5882f0926 0xad4171897705bb))))) (q (q (q (q (w 0xb143af870f03ae 0x74412a82e28927 0xe741cd88070136 0x115c23a8b8d1b52) (w 0x2f4442387c507d6 0x33c06b87ab0f92 0x136c162867f031a 0x115e3c287f287d7)) (q (w 0x125e16281d11579 0x65424983eb09f1 0x213c3f582031a7a 0x35c0678bd10f56) (w 0x1c3c2f989c501aa 0x1efc4008829031a 0x22fc57d88c70f9a 0x144402888d31692))) (q (q (w 0x14d41ab88bd0a32 0xecc4c984db0e4a 0x180a101c0d90326 0xc5c4fb44938d3e) (w 0x125a3e4c9190be7 0x10cc2b6449783ae 0x19c0fd813b05ba 0xdcc12782210436)) (q (w 0x115c0ca849705c6 0x20bc3e48d3d058a 0x213c4578b410fd6 0x33c5e8893f0f56) (w 0x271406480d501ae 0x3641018a831232 0x1d043af81930766 0x634285870f09e6)))) (q (q (q (w 0x1efc40088290206 0x14446988c70f9a 0xd5c45e85190a22 0x264c26d87250a6a) (w 0x36403b8c7c81b3 0x64e18b8a0480ef 0x317c3be8203924e 0x1fd63a8885c8fe7)) (q (w 0xcde06c83370fe5 0x7ec16e843509f1 0xdcc12782210436 0x1df419b83b3032a) (w 0x20bc22b849705c6 0x1eac42788af0fd6 0x271406a80d717a2 0x1fcc69e82c50212))) (q (q (w 0x14406c807714ae 0x2bec28c88d30a22 0x20a440087bf0f9a 0x264c46388bf117a) (w 0x136c392870f06ae 0x86a03bc18d0a6a 0xe5417b8373049e 0x1de3c3807681b3)) (q (w 0xb7614f8297100d 0x250214ac29d0529 0x24e214eca7f0b3e 0x181219bca4f0b3e) (w 0x284221ac6910cca 0x167c49844578e9a 0x32cc10e474d93ee 0x1eac403829504da)))))) (q (q (q (q (q (w 0xd8c449426d831a 0x1fae3b6860286c7 0x1fce06b81d5163d 0x9b2417cd9109f1) (w 0x2b219fc24f067e 0x56c1dc40ad831a 0xbec1a388b2908f 0x224e0cb8162868f)) (q (w 0x232650584351435 0x25de541859f1289 0x278e1ee840f1b7d 0x117428b810b17a1) (w 0x33c26d83dd13c6 0x295e2b38d5e8217 0x42e2de85b90215 0x29a22dcc1a31251))) (q (q (w 0x12410e49298096 0x1264948517009e 0x16e2494ca57066d 0x112a494c929035a) (w 0x333425f844f0272 0x44428b84070b26 0x199421a81cf0092 0x24a453f893f149e)) (q (w 0x2d9448c4929831a 0x11cc1ee892914d3 0x1172494c3db09b6 0x80c50f4947928e) (w 0x35a465689428407 0x73c30185e50bd6 0x278c5e885170092 0x25dc348845d1716)))) (q (q (q (w 0x63426d829d08ae 0xf6c06780d701aa 0x35426d84f91252 0x2522494c0cf01ae) (w 0x2be654389778b3e 0x13f410180d51252 0x16c42df85b70b76 0x2d2428c85af09b6)) (q (w 0x16dc2dd89469253 0x12427e8bd1128f 0x1e2449481d71942 0x14d426d87250e1e) (w 0x231c4008077031a 0x146445f888b15f6 0xb82494c357117a 0x24a25b4c1d106da))) (q (q (w 0x7ec5c649298f0a 0x42c28b8b8b85fe 0xb1426d810d0b7a 0x1d4c1a5410b819e) (w 0x74416f8abd0736 0x1de430b45bd858a 0x952663c1fb1b52 0xd141b982330136)) (q (w 0xb8c66381bf1166 0x11741ee84750b7a 0xfac2db85bb028a 0x2d2428c810b032a) (w 0x35426d82c50cfe 0x1e9441687e717a2 0x1ea43e3800f0fae 0xfa2085c18d019e))))) (q (q (q (q (w 0xbfc17e81fb0eee 0x1e2408584f8828b 0x2bec3e688011052 0x1c3c39288bd117e) (w 0x1efc3f98077138a 0xd5c1628903118e 0x42e49484db0a6a 0x284a0cac50f1715)) (q (w 0x16c408542339192 0xcfc5d6410b80ee 0x19fc4a3425583ae 0x6345e884db058a) (w 0x240c08581d7163e 0x1c943878929058a 0x22f403b853509b6 0x22fc57d88c70f7e))) (q (q (w 0x2d0452b410b86ae 0x24344998a111416 0x42e3be810a867f 0xd16207806d0875) (w 0x273a1f4c1fb0c2d 0xfae48489cd062e 0xfae1f58d671b9d 0x22ca2dec10b0f12)) (q (w 0x19442fe47e78eee 0x23260848b1c8fe7 0x8723f3c2cd0fce 0x263c3d980310056) (w 0x24a66e4891e8063 0x251e01789e31719 0x7e458ec04b1891 0x7e458e85169717)))) (q (q (q (w 0x1fbe3f787a9021e 0x105258ec69f03d9 0x17ac3f9441587ba 0x277c56a89e50fe7) (w 0x8f41244ad593ba 0x2d8e11e8b628493 0xe2a1d1c23d0745 0x8f45c9438b847a)) (q (w 0xdde11e83769727 0x31fa12fc23d04bd 0x8f45ca4c7f847a 0x5e11e8016972b) (w 0x720fec23d03f9 0x8f4010401d847a 0x33ae11e8cea8043 0x33f2677c23d19dd))) (q (q (w 0x8f46684cfd847a 0x1f611e807c99a3 0x2e6a68cc23d1a31 0x8f44b54b9b847a) (w 0xa5412682a8847b 0x248416587f1194e 0x278c48180491716 0x136c3f78849128e)) (q (w 0x146446388011052 0x200a126c02f117a 0x1f9c0de8845082a 0x2b54494824d000e) (w 0x20a445e818d09b6 0x16ec2db83db118e 0xd5c4e287850a1e 0x6f638787250a6a))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,231980319633811849511895247523618401842687926962634756),(2,1491011),(4,8191327264457945718919),(5,1076477972109123718),(6,8191327264457945768071),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(22,10920940892388331790341),(24,4560924392418323822031692019704357676793511942),(25,130868728892618215167950853),(26,515044718053547161499015979150),(34,954875284611965093),(35,4138096883630202113681146359382149),(36,56830500705233119050761780671291883527),(48,819750800968704151),(59,50779349004306307181355049),(62,8449622213886123122823),(69,386578382675346380550001040468561434411025),(71,1085497268139319472),(74,389300641935207681905832873525591345864708),(75,1135024764445753439),(76,1130525566757953671),(86,221518342828355277054247029325322801823343426721071108),(88,8302007728900203421856),(92,130869245464505973024653331),(94,1121531562716569815),(95,2474746160557239841457292339200020),(97,100067639189659),(108,3523920656295416308767243135123811084408160279),(109,4990047236500344315685013342699654),(110,7822126636516986896468),(115,131957436039345),(120,7969952822025031950489),(122,9335065894781779877909),(125,954862087519273109),(128,1071984270166769830),(133,50779349004302458756177961),(136,19949268407121976427069444),(144,2393557084698662332589892580884502),(146,8191327264457543311495),(161,302084875858032722286481743892),(162,4605659275829367098530534787743053578370359318),(163,1270082716897075218),(166,5111776354931606614421562975297691),(169,8302034751047790502041),(171,16711491651),(176,136904701575369),(179,93091900318791571029073940),(185,616563660990074482535658275016),(187,554661822473859659052858130574),(197,708130114626322905633826979857),(198,67),(201,1135013219238117430),(202,231980319511140054741637162834429160778577090095136772),(207,68009493660596985775947921),(210,8892199942722308792465),(217,8523368657784919367830),(222,92798869716774281570807595930043649319082926914568233),(223,224307217989731),(224,1121518367436087446),(225,1013428127148531847),(226,1040449724912705683),(239,10773348923201055662084),(240,10773348927599370608644),(246,810742502202318980),(247,1026915284316102788),(251,32702415023542671729326757736682564768141433520132),(254,869296994543485073),(257,138546787123254),(258,8523260544995784310824),(262,819750800968704134),(263,1035923583082487942),(281,626456904327851912151236673600),(283,307041168638452088749129302044),(286,981897982156251301),(289,31133566489239492303028265),(291,2393596711475411687838498813190182),(292,102266259734690),(298,1900515974949599613748588666330550376220362455451156135940),(300,130870204740245898366582796),(303,76171219038349435975893196),(305,6383316631413488566420),(310,3300654586387531125167019565098061517612433412),(314,11437512780695877312527),(316,67101249760377172994998414),(317,886396201694690895436865437737),(319,128452426897000134244352014),(323,869298093920936096),(329,14905446628855839596585),(330,14610298719827592028177),(334,1139536056761974812),(340,277330607695589446404865884176),(342,9261373529272213880982),(346,59488956659663841706005026728650768388),(351,108203399286036679835312166),(352,626468995062080380995206971549),(360,12885893227),(363,9224480046622218576019),(364,837769598330101906),(366,14610330271413866733609),(368,1387141674136010772),(372,10957897434779428896790),(373,3514653),(380,1396149973036613654),(384,1121513960731312182),(385,108505151017481638055821334),(411,1139520663330553884),(415,72845971850894044662595612),(416,7261870196599025378302320429162534),(418,812120101089538250969568321543),(419,68627683121562325692540198312932163622),(420,8449581680390569533588),(421,124826092160020613624643610),(425,4503234731599910820776388678795406),(427,1693419987324821589),(433,11363757363134139375652),(442,1031441426146336915),(443,869298643609600157),(447,1121531562716471449),(449,102762421305909871135719444),(453,1139514621251829917),(454,3800484172986658979881),(456,11437445232199360462895),(465,869299742987010207),(469,549703412597448901392638066830),(470,105565935550622),(471,1035950524204638342),(472,1076465326785740958),(474,9335137996365679403184),(484,8892362091551219982469),(486,8892362086054467592393),(488,8892362091552025682056),(489,887298196832829572),(490,896305396087570564),(491,950348591616016516),(492,124804368744580),(500,886400735498763035595321565225),(501,4295409716),(510,1026937276964864197),(511,954875284611965060),(512,1026932878649893001),(513,1026937276696404100),(514,1026937276964839556),(523,12027736550504854511622),(534,963883583378350214),(535,1035941177416278150),(536,1035945575865442438),(538,9335137994714801275044),(540,1062977070777794597),(555,1139516265283977244),(556,136904768684247),(557,38093910109477355052484940975955863963524531519516),(558,15053020595190753755202),(560,923326993851793540),(562,119989097627488584571437060),(563,932334193106534532),(565,71335183677961894102401192),(566,986377388634980484),(567,7261949424761318277199185171636231),(568,119860593524899),(582,65289410611503914898604180),(585,9335083949869669654692),(587,421967748591690496340153399992239440052228),(592,557140121031335525053537443990),(603,1032478869355459468289500438581),(619,1121523314164293729),(625,93091568209844249846513669),(632,981902380739747986),(637,1531272257522401300),(641,1842030525603495980),(649,12617996333166656798742),(652,3383639),(654,107598124629397786098835497),(655,8412616123095850721344),(658,999917878962077846),(661,1013428127551529110),(671,1008923978503233625),(698,8053588008),(699,15385134048311459332122),(705,8892393620597305114799),(706,8892371098750474723463),(729,534855084371945943980223701127),(732,8301759998481479745564),(734,50779349004302458756186153),(743,89464348038150891925479432),(756,9187550532977523703905),(761,1008912429671514166),(776,886400735498763035597200875593),(780,217903744076384856869003640854),(784,13208364209366676987945),(786,1035953266741813289),(829,287233524912152366926663327752),(831,15237542093418975084594),(832,4828598669015099560052797649971023293461110822),(833,881448370657337257603008897060),(834,113945095817806883876028424),(835,119989023840511190087385094),(838,1121531562716569801),(839,13429788193594314162220),(848,11363716799950899027988),(849,1135039063399170220),(850,100067437764742),(855,13503521126143398363182),(860,131957436039342),(861,131407076245678),(864,42041906553441638036667007117381894164),(877,36572293687334791633207316),(882,131954281029696),(889,113643491687329513744179241),(901,1044962122512498852),(934,1139510767725756444),(938,136902084042816),(942,138555311210682),(944,70126147164355531113824388),(952,1139543212245352635),(970,8523364151435908554902),(973,138554572218465),(974,138554572218433),(976,1080969475899793462),(978,1751936540138848260),(979,15385107023414757572628),(980,1769950938648330244),(981,1787965337157812228),(982,75264524646616316440600673),(983,1751958533056086060),(984,1823994134176776196),(985,1842008532686258180),(986,7748447747163028619411),(987,3481897),(988,255044061096568090691153240086),(989,84116934918184),(990,1769972931565568044),(991,3547445),(992,8781695141208258961583),(994,309054070091606238576129392018052980165356859148115974),(996,123158255108150),(998,3547409),(999,9335137996365947699364),(1000,10773348927599706152964),(1001,8892344075504449691793),(1002,160950945671151468505186172948),(1004,3481959),(1005,2531613),(1006,262472003526792244406432153644),(1007,3547421),(1008,3383583),(1009,3514655),(1010,136904768757975),(1013,9335083949869669785764),(1015,2409338932062976651926409732367937724072161648705175437316),(1017,1085497268072390852),(1018,14610375307411482837058),(1021,2892073),(1022,130870573684138420438614038),(1024,3547433),(1025,14942340130748496445506),(1026,13872496534515737878569),(1027,1783483730447679532),(1028,126035018231867610875183154),(1029,1819512527466643500),(1030,3088693),(1031,12581143384562709635110),(1032,3219821),(1033,1396180759630766118),(1035,257522055762161382530610438152),(1036,3121461),(1039,122105418945716624359235621),(1040,2924855),(1044,3547447),(1045,257522661737848336671320866857),(1047,555397317357814415812825992062050249547842),(1048,105565196853300),(1051,10957658747848140128288),(1053,3547457),(1054,2150187984958800258232302042628102),(1055,257522057164172478927826354196),(1056,9224493560170953719986),(1057,7261870196598804012843447135625254),(1059,792301272474824569175759085589),(1061,11437373174605322534943),(1062,80273342496875),(1064,11437661434118532382758),(1066,3481929),(1067,3514697),(1068,107598382910851808959569961),(1069,756685010740740136),(1070,14610298737421724516418),(1071,1026900988382969956),(1072,900800198816596040),(1074,136354877857879),(1076,2353026940507877359964009188106276),(1078,35667038344320649416744982),(1081,17282053251296826546188019068156821526),(1083,8892344075504450134176),(1084,954843394345042004),(1085,864771401797632064),(1087,886400735498763035597402202185),(1088,3514721),(1089,1134987379439861884),(1090,1080944183911415920),(1091,963850593599782998),(1093,3416421),(1094,3481957),(1097,47857968290288241068588714815515656204),(1099,128150748948012475185659933),(1100,8302007728900270194847),(1101,16107372669),(1104,16913399929),(1105,819735405523927094),(1110,1035908187637710950),(1112,83572682702980),(1113,124826092412252981700476978),(1114,1008886589873487968),(1115,810728206269186100),(1116,3579060210201176481821),(1117,881506399244266231986032812052),(1120,15643230826159879274527),(1124,11437512798288868728851),(1125,126034354072493372836585513),(1126,3416445),(1127,1022571721747150195846537592854),(1128,136904768807128),(1129,3383679),(1130,1134992872366907445),(1132,2231322579063310946018978504687638),(1138,1013398437112299536),(1139,9335097462319832539309),(1144,9076798003793396162710),(1148,1080943079768596521),(1153,113944505517494023846510599),(1159,287233222680611878381157646344),(1160,1026930674324283433),(1172,12147580992),(1173,107598235332395619655786537),(1178,1062977070777917636),(1179,419247152002633912475140212974033521770502),(1195,70126147096801536703266948),(1196,711649014467035166),(1207,1035937876733272169),(1209,900803498021822473),(1210,15385039469420347015241),(1211,1139542662220480540),(1213,9335137996365948010660),(1214,1117012568181407864),(1216,126034796825896133218549796),(1217,1026940575633997924),(1219,13909376490421583495190),(1221,103366958002694580072947734),(1223,11437512798288398827539),(1225,4464580491881843695638),(1227,136353804632183),(1229,138553498476640),(1231,2352977417163207235222985291218964),(1232,1117024657372807265),(1234,963880279541031001),(1236,215421516141055859897210675204),(1242,1032535084037082625523725967380),(1250,544992735355641876),(1256,72846340934460285912645768),(1257,8560329705973257527462),(1265,2150158273491421285300415744196626),(1270,7932955736241568268438),(1271,12654997893409333985302),(1279,1013423178742210624),(1284,1396163716932083743),(1292,89464348029149190027550728),(1296,123160269275294),(1297,72846082639502610793832584),(1299,963886881912594521),(1300,1008928925903593630),(1301,125358553636981),(1303,999917878961578119),(1304,1135043461646909560),(1305,1080990366486618164),(1306,586853704731496090487578239174),(1307,11363649245956354228265),(1308,574473397570472581674774593668),(1309,981901280825409620),(1310,287228385538451353318900097044),(1311,69823657410009289765077124),(1312,287228385649131817761157406740),(1314,1116972980930379896),(1316,262468981064678267941168398340),(1323,8892344075503443116185),(1332,139098422247452),(1339,981902380337037398),(1346,9335137994715271078064),(1352,881448370657337264749968433157),(1357,17613609726801645310645872814238875652),(1362,131953610137654),(1364,72846230253987597116801177),(1366,881444743842984925567394422825),(1370,103366958043230825345597513),(1371,103367511432038939215175702),(1372,2810185),(1373,3383607),(1374,3456759802112509794809503356636015011421011972),(1375,6937351642940008283642415571984406),(1376,11437512784544503603222),(1377,11437373172956055117855),(1378,12544308435513730736148),(1379,689133764974657566),(1380,591805464962424588981524570308),(1381,103366367693365725098336287),(1382,7969952822025367224453),(1383,7969952822025367494789),(1384,945894392933638166542572634174),(1385,84120693112872),(1386,59244006547491298290204724),(1387,138555109081185),(1388,977365239832674376),(1389,119305065365576),(1390,1121515614495309896),(1391,977365239832772680),(1392,119305065463880),(1393,810732053619703848),(1394,2810197),(1395,11400380605617169367072),(1396,136899465838632),(1397,869283249036984350),(1398,35893456234921920675547322936431018116),(1399,99516070953000),(1400,977365238222078024),(1401,2941271),(1402,2548021),(1403,8523409192380991725769),(1404,1139542654637047836),(1405,3416405),(1406,1049422284114919496),(1407,9335137996365948010692),(1408,8707894651363880632489),(1409,84116934934568),(1410,4295409704),(1411,702645662562713628),(1412,9076811512392851906713),(1413,12147228712),(1414,8006751703237483102272),(1415,84120693014568),(1416,6652887868124980829597840940785701),(1417,8412724170455587283040),(1418,8523368657784919343254),(1419,7121168378863580069916),(1420,702645658804617244),(1421,711652858059358238),(1422,76473302878739515617616004),(1423,11363739315200122454036),(1424,16107372641),(1425,65287861030954679141466247),(1426,8560262140434176327816),(1427,3416373),(1428,92919001186358),(1429,2793781),(1430,12581201904967103053844),(1431,2352977417163207235219136799080468),(1432,217903139613466042355362856980),(1433,13171430180575200821321),(1434,19275915559573569796066474858350149652),(1435,8053858344),(1436,1396163716931960863),(1437,3514709),(1438,217903139613466041255649902612),(1439,6641553030194527731764),(1440,725165861937872960),(1441,725165861937872926),(1442,11437512786193771044886),(1443,8302007728899599098006),(1444,3383655),(1445,2941285),(1446,9335137999664684245200),(1447,107900983300638041969311782),(1448,131956428709984),(1449,131954281226304),(1450,103366625961301253502320695),(1451,136355548954689),(1452,131954817695809),(1453,131952670154792),(1454,131954281611304),(1455,123158188204128),(1456,1008890437224366120),(1457,8302007725051375820960),(1458,139103321653276),(1459,9335137996364538290345),(1460,11363433064927097757716),(1461,36572293687334791498874900),(1462,968358042658701342),(1463,12544308436063620866068),(1464,12886147169),(1465,8707908163813707849909),(1466,136903425425460),(1467,16710549556),(1468,954873082366664793),(1469,1396151622304153638),(1470,8560320698775009566884),(1471,574472490396442956593375813669),(1472,9076816018191502762162),(1473,12544308436063486369812),(1474,11363716812595618291732),(1475,1121531562716471497),(1476,11363716799950899028004),(1478,252563344724350999821138575364),(1479,2454463750953809558977229491585032),(1480,1080989261941514281),(1481,76171182117838041390874820),(1482,1139514621721690274),(1483,12618009843965539008582),(1484,68009715161149554038136982),(1485,1013429776952729733),(1486,9335097462319832735940),(1487,9335097462319832735908),(1488,11437512784544503603238),(1489,1396151622304178214),(1490,11437512780695877181462),(1491,9224412492627606724791),(1492,3514711),(1493,2810167),(1494,89464348029142593159110694),(1495,89464680070542517336350758),(1496,9335160511064878760114),(1497,102762974708232082422145053),(1498,12544182333624451244061),(1499,16912679009),(1500,136899399000116),(1501,136904768676053),(1502,12654997889560707645462),(1503,12544240882069076066377),(1504,113945538539667400341880852),(1505,1085498367919587409),(1506,67102393593621030745907350),(1507,117658348167263),(1508,9076816018191838306482),(1509,8412616116498780954676),(1510,8412616117598292582454),(1511,109964048474184),(1512,15089819494550180372486),(1513,105565196656692),(1514,19275915527383199544317861489042161672),(1515,1878049428829929492),(1516,1391648022676807718),(1517,102765963206874462404886548),(1518,105564391350312),(1519,138551351017569),(1520,11437373174605322436639),(1521,75264709114047156589224070),(1522,116561118240852),(1523,11437512780696078565398),(1524,8560320698775009263749),(1525,138550679707702),(1526,89464237222577360865640456),(1527,63475173286816934754680979),(1528,1040449725718405270),(1529,76473745654669071571681461),(1530,9187528003976283455560),(1531,2393581843499448053714986209689608),(1532,119311306784854),(1533,1121531562716373145),(1534,9076811516241478590614),(1535,1108009767241474203),(1536,113260906021007),(1537,103065206253218178899132484),(1538,1121531562716569813),(1539,1044961022799618212),(1540,2353026940507877404979661744947236),(1541,972895731307806868),(1542,65289669037080275546341511),(1543,69823731201487537983512728),(1544,262463237744553761983627837444),(1545,812120101089506725772176728081),(1546,138555109081201),(1547,1121523316177813670),(1548,74357239914028594649227462),(1549,9076811514592278274246),(1550,972895730301067411),(1551,12654988900505743933460),(1552,292188911588502819581324345364),(1553,8781690634857772146854),(1554,8892344072205848141984),(1555,131957435981998),(1556,108203214755541698256355366),(1557,11400610303493494423572),(1558,103367511454560235886788630),(1559,116561655931012),(1560,139104999022653),(1561,115456917310237957067358270),(1562,9076843046387409543207),(1563,59489889687644719326815724926044258311),(1564,16912679033),(1565,8412679160296561352741),(1566,75564874335441879278280861),(1567,7969930299079226622021),(1568,71335183677961896250114245),(1569,16107372665),(1570,1035937873579024425),(1571,1139548160853319868),(1572,6004316231099598000573751083728900),(1573,138552827387990),(1574,138552693170260),(1575,138551887863880),(1576,138550679904310),(1577,9076843046387410083975),(1578,13208332683068834390054),(1579,8892402626148500578480),(1580,93091014645392451370721300),(1581,17282053251296826546201529867038933014),(1582,136352327770232),(1583,16913006713),(1584,108203214782563847118823462),(1585,9076816013242291151026),(1586,9150589481488032718968),(1587,1080947483116707881),(1588,8855391997672062066729),(1589,981897982156210240),(1590,564546601449133748857527148566),(1591,16912678977),(1592,16107372609),(1593,138548666572865),(1594,103367511432038389325045782),(1595,16912769145),(1596,131953475919924),(1597,8892375604550803497161),(1598,138550545686580),(1599,1139516821281816738),(1600,9076870068535266418886),(1601,7969952822021810364549),(1602,846786653983331405525146026057),(1603,8855301925678172479529),(1604,1080973869852729385),(1605,9297978755151536250903),(1606,1130533264211607716),(1607,8486322015906839584791),(1608,93696104699460626541625351),(1609,8707908163813708038344),(1610,887308094182588581),(1611,7969961827575153287318),(1612,1135043453593198689),(1613,93091568137790504300855325),(1614,8523395679932775022793),(1615,13429788193594314162225),(1616,13134604256868827963428),(1617,1139542110049312935),(1618,7261870196598804012851694345314342),(1620,93696104699460627078701094),(1621,1067469673342738564),(1622,108203214755541699262603271),(1623,8892402627796626940069),(1624,9334921795542864658580),(1625,21763099804354644795244548),(1626,13872496542763149099091),(1627,11437512804885938495510),(1628,107598678076773038438522948),(1629,107602773289988398068310052),(1630,108312969494662),(1631,76473450488747290592059524),(1632,10920940888539839766533),(1633,16107962433),(1634,584377824689863841435209760933),(1635,59489240650537402473393674465545986089),(1636,71335183677961894706446504),(1637,13134604256868827963460),(1638,1008926177124515936),(1639,8892371093253319286929),(1640,65894390187793823386845316),(1641,74357830281905344559374511),(1642,1139547058992291960),(1643,136352327729249),(1644,16644571233),(1645,9335137999664684048585),(1646,262470492037476332790507159556),(1647,1040453574143418569),(1648,999917878961037335),(1649,72846304000439192561197192),(1650,9150670547930928717944),(1651,68916741670855888258367620),(1652,119860593524888),(1653,76473782548131927001776290),(1654,139102046625944),(1655,564566552341255224669725327508),(1656,105565330874422),(1657,2941239),(1658,933442456991607486040481513494),(1659,9334980354983343661120),(1660,31133566412661804285370376),(1661,16107700321),(1662,1085473625552068770),(1663,16913399905),(1664,108202698242201285109932073),(1665,1080983771162443888),(1666,70125667467949770584162437),(1667,574473094970082794893887996036),(1668,609136625549358428175966994566),(1669,8560262142083443769477),(1670,138551350796352),(1671,574473094970082798742581878982),(1672,7969952822025031950483),(1673,1396198901773951014),(1674,767589927709886204974876516390),(1675,16913490106),(1676,1013429776953188487),(1677,8302034750497363517593),(1678,13171497734569611378756),(1679,93696104915636158038458375),(1680,8302007724501753921695),(1681,7674638256168252801039),(1682,131952670613544),(1683,138549740380200),(1684,136350716665896),(1685,105564391579688),(1686,619044376919506660841263349906),(1687,138549739921448),(1688,15827828879534317928468),(1689,8892375604549595537584),(1690,74357129233564152391721113),(1691,123156577591336),(1692,63778253305456582278062212),(1693,4990042280206309504225034221305990),(1695,11474419814281224454232),(1696,59489889687644719326856261173129060390),(1697,8892375604550803300525),(1698,8855193826645483528232),(1699,19608465930100859682899650577078411293),(1700,999917878961954963),(1701,1062977070912282788),(1702,1121526065091354820),(1703,9076770979996407218326),(1704,103366958029716727928627222),(1705,1085498367919128657),(1706,1121527164602982497),(1707,35062317153074705131028500),(1708,8892393620598513279152),(1709,19275996696640531701773557191911440404),(1710,12544240882069075992596),(1711,8892344075504450085024),(1712,8892344075504382976160),(1713,9187541525228378857685),(1714,3088695),(1716,1139540463332106397),(1717,1121531562515169481),(1718,9076798002144061571207),(1719,13872496542763149099063),(1720,76473265962750964663812252),(1721,1139548160517480621),(1722,93091568209844249846685716),(1723,2941237),(1724,762617007808680656023199326228),(1725,74356907868128918665355417),(1726,4503229787095005882048728666259588),(1727,881448370657337264749968695332),(1729,74357719601440902302261449),(1730,864795044384989340),(1731,11363577191111095369757),(1732,72846304040972138493558980),(1733,2454458795566764278168141884104724),(1734,17614096571487847391846150224063021060),(1735,9224394458436411547802),(1737,72846082459332233862955144),(1738,4990062091780815668180820811907206),(1739,2150190453584401461496005454520324),(1740,574474002033395896488501248134),(1741,8302034751047723122833),(1742,2924853),(1743,255044061096568090691153240095),(1744,9076770979996205965462),(1745,9076870068535266394151),(1746,93998336402091954316001318),(1747,13909376486572957155350),(1748,93696104915640006664953897),(1749,136905372786904),(1750,136904701681880),(1751,1008926177124515953),(1752,89767022214937607485693993),(1753,31435871794170939535073321),(1754,8783305932520772082984367411355686),(1755,139105000063037),(1756,8892402629997261234321),(1757,102761941677043808547020837),(1758,1035941177416278159),(1760,93694149344588813329276937),(1761,9187491977934352736390),(1762,107598678058756990325727277),(1765,8121049140),(1766,1022574140041488761575499587634),(1768,74357498236005667501957255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687892,get4 s2687892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e2126c2cb1165 0x2bec29a870f09b6 0xa5220ac357117e 0x1eac65982171026) (w 0x93c4494217831a 0x1d4c0a3826d052a 0x85c62482f51166 0x3c3eb87ab0fa2)) (q (w 0x9b60c687a50fda 0x202c056815d04b1 0xbec0f982130136 0x20a445987530eee) (w 0x6343d887cd1002 0x73c6588232815b 0x84e16182f50436 0x26c0b180ab032d))) (q (q (w 0x87c55e81f304a6 0x2b43a981470442 0x1e1413682131166 0x11d41ee847908f6) (w 0x20a4387892908ba 0x3243e687df1002 0x3c3eb87b307b6 0x3e0c6802f016e)) (q (w 0x6fc007878515a9 0x1fbc3d987c70fd2 0x145c05b810f1352 0x10541ed802f037a) (w 0x63429a872509b6 0x22f428c88c71002 0x16f42df89c506ae 0x16dc3af87890216)))) (q (q (q (w 0x3e10880770b76 0x65417d877907d1 0x8cc1c082f10586 0x85c3c2821b039e) (w 0x1e24494845d07ba 0xf6c2dd85b70192 0x1e943f68c490062 0x22f428c8b49186e)) (q (w 0x20a44c7818d0a6a 0xbc00781fb0e4a 0x200403b810b138a 0x8442de8357118e) (w 0x1e1452b89e48137 0x2cfc22e83dd13aa 0x26c4ed890913c2 0x20042d7818d0062))) (q (q (w 0x16ec2db87890216 0x30dc463882900ee 0x14645a4800f03f6 0x8442de8357117a) (w 0x136c27c85350e4a 0x22fc57d85350e1e 0xb2c1a3400f86ae 0x1dc2d8800e8137)) (q (w 0xb2c6e6400f8422 0x63405b81108157 0x249c1918a1e815b 0x844085877d13d2) (w 0x1d3c126400f801e 0x24640d48900816f 0x5c45b411195d6 0x3e3c4800e828f))))) (q (q (q (q (w 0x286a0b1c5b71079 0x42c1f54195867e 0x12540b141978422 0x4244c7851703f6) (w 0x14d439284db000e 0xe743ee4163831a 0x12416582f903a6 0x1eac087890303f2)) (q (w 0x58c2db85bb10ba 0x2efc27c83e707ca 0x20a44008afb0a32 0x201446388bf117a) (w 0x1c9438784db032e 0x8440c680770a6a 0x84451400f801e 0x1e240074077802e))) (q (q (w 0x58e0108882801f 0x22b20cbc7b1103d 0x6f600b8021003a 0x8440858dcb001d) (w 0x42e1628902801f 0x2742109cae51315 0x51a119c0850ce6 0x10f20a3c021003a)) (q (w 0x8442d406b80d6 0x68458b424d802e 0x9b62f385f684b3 0x45c050835302fd) (w 0x45e32b870a8143 0x58e00b801d02c5 0x288a14ac5670919 0x181217ac567010a)))) (q (q (q (w 0x145a19fc6670d22 0x57c0544347881e 0x57e2b382328153 0x8ce47f80d51211) (w 0x24fa1a3c10f068d 0x35621a9cb430b72 0x1a2c2fd43578ce6 0xaac159824887d7)) (q (w 0x8c63398231082b 0x66612c819912a9 0x9660db81ad1265 0xe9e1d483a70491) (w 0x2e52056c0d70159 0x336c3b786d7050a 0x8a1d4c6970992 0x10f600b8021003a))) (q (q (w 0x11d626786730da9 0x76e1b281db05c5 0x166c126c01d0499 0x1de00e807688f3) (w 0x11d223dc6890bed 0x123615c86731592 0x1256484800f1615 0x34c06687b3105d)) (q (w 0x16f63c389da8b73 0x125600787bb0929 0x1252385c3e11b19 0x2f1412444958f12) (w 0x1e24582474f874e 0x1e1c48c4777801e 0x1f1e25f86ba8ef3 0x28423e6c59f0465)))))) (q (q (q (q (q (w 0xcb450547d1865a 0xa561a987d1052a 0xa5448c87cd124d 0x167c4de42958192) (w 0x1f5e49789cb0fa3 0x13f438580d5052a 0x232417e810309f2 0x1c942db85bb0eea)) (q (w 0x42c16282db001e 0x2bec179800509b6 0x231c4148a09117e 0x125438785351ade) (w 0x1e1c3be87890eee 0x1f7667e83c68eeb 0x1f5c16d80d50529 0x13e427e80d50f8a))) (q (q (w 0x1dd45aa89930206 0x28243c4877d0f0e 0x22f44148afb0a32 0x42c00288c7117e) (w 0x1ddc17982c51ade 0x1c9438784db092a 0x22f2085c00f0a6a 0xa561628d6f0cfe)) (q (w 0xa544fe831505a1 0x3c08589c3092a 0x136c38787250a6a 0x36e06d8622801f) (w 0x1e0c559410b8cc2 0x131c1f7844c852b 0x12565d48d5085a3 0x25f233fc6b30c3d)))) (q (q (q (w 0x17244be47758b1a 0x1f1635a86d28eef 0x37c07680a11489 0x136c1098bbe81db) (w 0x1a4433385fe8427 0xa0e141817e8faf 0x1f7e38c8d1d0bf1 0x2f0a3f3c7191ab5)) (q (w 0x103443f84370d4e 0x1fbe41182fc8fd3 0x18042ff80431955 0x104c10088728fe3) (w 0x16342ce80209027 0x20f660184f8905f 0x136c5df8ae5068d 0x212601584fe908b))) (q (q (w 0x2b4243fc3ff1725 0x21c45d487d911b6 0x10442dd86ab0a22 0x22ce3c68a1c9127) (w 0x1a2441e4903955e 0x2d241ef85e70fd2 0x2efc433885510c6 0x16743ba47e989b6)) (q (w 0x1a4c1f686048eeb 0x84458789249243 0x15e42d44929801e 0x24a61948928928f) (w 0x25ae545877f150d 0x3c1088b0f1211 0x1e3c4ed49299252 0x264e3c689e49317))))) (q (q (q (q (w 0x26a62c5859b028d 0x10c24e2c1dd1661 0x278622884550936 0x2b4640e8b3b16dd) (w 0x361a56ac6f70c01 0x2b961628bb51656 0x57a58bc00f0529 0xbd626782f516c6)) (q (w 0x28724cfc71d133d 0x15d258bc00f162e 0x3c1d98b2b8422 0x2e2e3c08a889687) (w 0x1dd258bcb43162d 0x132436b4b438b92 0x300e14a8a1c9787 0x33a261bc7831219))) (q (q (w 0x15946af4c498b3a 0x2c5c1998c36994f 0x32c619989269957 0x2c9c6c34cb3962e) (w 0x32ae6558cb299b7 0x1e0c659c77f1435 0x1cbc39989fa9a3b 0x2b2c5d5884a9a7b)) (q (w 0x2b2e3c68ab09097 0x35463c187811421 0x1aea085c7350215 0xcbc6554d5b8982) (w 0xcc448d4b17962e 0x357e198889a9957 0x1046209841119b9 0x215455e80290875)))) (q (q (q (w 0x219c1b2835f1052 0x2cc427f899f10d6 0x208a014c2c50e3a 0x1c743d3436599b6) (w 0x1e9e3d388229663 0x2ada4e2c3e71389 0x2cc43f749ef93de 0x1fbe16284db072a)) (q (w 0x336e2c5859b12f9 0x166c690858b12f9 0x186266eca5b15c2 0x2a22209c2010826) (w 0x1e2c5574d678b36 0x1fbe39987ee9b03 0x3c492800f1651 0x24940d18cdc9b1b))) (q (q (w 0x30ac6c34cdd9512 0x167c4a580d51b23 0x36341628dbf8e3a 0x2a2458b892909b6) (w 0x3c1088575001e 0x10542c14d8d8f1e 0x23a1bec37d0716 0x1a441be8771082a)) (q (w 0x36342ba408f8cce 0xc2a1bec00f0422 0xccc4854c019802 0x2c5c1998a689b1b) (w 0x29a649480d506fa 0x178a6e3c31f13f5 0x1e3c5344dc98ad2 0x10dc25a807494d3))))))) (q (q (q (q (q (q (w 0x214c3e1845d0876 0x271459887a50f66 0xa60c6870b0052 0x1fbc08781090a1e) (w 0x84426d85bb0b6e 0x2e8a03aca691252 0x236c404877b0c1a 0x21bc5d487511052)) (q (w 0x224c5aa802910ea 0xccc1be4029881a 0xc7403a8d8c896b 0xd9c5b2407586fa) (w 0x2464385899f0c1b 0x1ecc0df47c3858a 0x2fc1f083df0fdf 0x183446dc71d133e))) (q (q (w 0x307c5aa460d8ea2 0x136c30687c30812 0x24645348b170e3a 0xb144f78109021e) (w 0xa449483950e56 0xe544f7810f0212 0x136c18e8d8d058a 0x1cac494871d0422)) (q (w 0x12d41be815714d2 0x2cc4437402980ea 0x6746c888fe80eb 0x16bc2df8ca71202) (w 0x10120abc71d09b6 0x8b411787d7076a 0x133c5118d0b0896 0x101c03a8b54833b)))) (q (q (q (w 0xb1437b8157033a 0x244c6c686710e8e 0xc7448c892315c2 0x24a400784db09e6) (w 0x12d458b837d14d2 0x2472014c78f0052 0x1e34014422f8666 0x30c0a48d2c8053)) (q (w 0x5263a08b2a8187 0x268a25ac5a719ed 0x2c82306c1c70fae 0x441ff47c3988e) (w 0x7c408b8b9f0216 0x2d2415a410b839e 0x20fc40a83e7022f 0x75c2f38db105ce))) (q (q (w 0x125a494c2c50e3a 0x2ef428a449783aa 0xad46798216938b 0x75c1c68db1043a) (w 0x104a534c1fb058a 0x331c2884413821e 0x1cac55d85191692 0x75c1ef8b2e962f)) (q (w 0x278c5cb4b2b8e3a 0x236c40a87510a32 0x1c7426d82e5133e 0x2ac24b48db8e56) (w 0x2ae43588631052 0x7543d981bf09fa 0x43c46d8ad105ce 0x2cac395871d0212))))) (q (q (q (q (w 0x1c7461084db058a 0x13f246dc5b10e56 0x2cec5da499f965a 0x1fbc05549e3903a) (w 0x1efc17282e703aa 0x2b42055c2c510d6 0x2ac27e47ef8e3a 0x43c3f78d79173f)) (q (w 0x1c740c684db0212 0x1d0419885750e56 0x16c4395871d1842 0x244c32f874715c2) (w 0x1d04198891d0e6a 0x2e342488cec8fdf 0x35a25dec18d171b 0x106c31185e508f6))) (q (q (w 0xb8c12a81f119da 0x20a440087bf1116 0x2ef4288887510de 0x244c48e82c503ae) (w 0xe8c0bd4255821e 0x164c34f84a90186 0xe1c482876f19da 0x2e345cb447b8336)) (q (w 0x11ec3a4880910de 0x246c0df8d550bd6 0x43c4808bd104aa 0x142c2798103021a) (w 0x1cac38e818d09b6 0x2b842d882c505e6 0x1cd4489865f0e8e 0x33c06b8741123a)))) (q (q (q (w 0x188a12ac2db0466 0x17dc2f28ced0836 0x305c6078cec88f7 0xb8c12b847b1236) (w 0x222c3d58497100e 0x7c40fc88290f7e 0xe6c1ce887510de 0x9544f78ab7138a)) (q (w 0x1fbc06b80cf0466 0x1d1c57085650b62 0x136c27989130cbe 0x1cac38e82db031a) (w 0x1cd43a08575058a 0x2c8212ac331123a 0x17542b787470cb2 0x10cc39a850b09e6))) (q (q (w 0x1fbe2cf891888f7 0x247416d823308f6 0x2e7a23dc2550662 0x18625c6c71d031a) (w 0x140a207c1f9081e 0xb945b48343073a 0x1efc05c82fd028a 0x308443588631052)) (q (w 0x1cac38e84db09fa 0x101c30c40b9858a 0x51630f861d03e2 0x167c47f80b91719) (w 0xb14595840f0e56 0x43c5cf434389b6 0x24641a185038212 0x95423d8b2b11b6)))))) (q (q (q (q (q (w 0x1cac38e818d09b6 0xcc43a08575058a 0x30c01e816c84ab 0x18043b3869f03da) (w 0x1f0a01ec5930bfa 0xe1c1ed803d0dfa 0x66c48d874115fa 0x125c06c82e2807b)) (q (w 0x20043df8da90736 0x1f0a061c2c51052 0x13cc27c803d0dea 0x1c7416d84db0a16) (w 0x30c435891b070e 0x16c44e2810d1202 0x3240fd82f30ebe 0x29a416d823301aa))) (q (q (w 0x1e94416871d0e56 0xb14209818d01ae 0x8cc3f780cf09b6 0x2cec424403d85b6) (w 0x86c10e881d042e 0x36a41cd849705ce 0x63459888230ff2 0x3660fd82c50e3a)) (q (w 0x36410bc7a7131d 0x104c395871d007a 0xf60fd84db058a 0x30c43a8b970fdd) (w 0x35c11987a5105a 0xb6c0c6875f01aa 0x424209872b0e3a 0x10340fd82c50c32)))) (q (q (q (w 0x2c5c43184fd09b6 0xcc412a803d081a 0x5243a084db0aea 0x197c5fd403d8e3a) (w 0x20b422d42558e6a 0x2adc3d2839b10de 0x1c7426d840f13de 0x35c06a82c50e56)) (q (w 0xd0e1ef81d7019e 0xe6c3bd878b0d5d 0x216412b8373046a 0x1efc469888d05c6) (w 0x218c43386e70922 0x2efc3ef8c6b10d6 0x1c743af85a70b26 0xf7c0eb8933058a))) (q (q (w 0x2f443d288af105a 0x1d7c26d8343021e 0x282c0a489b10e56 0x33c06b8a1504aa) (w 0x10b211ac5b101aa 0x2554252817700be 0x7c41c7839f182e 0x136c28589c513de)) (q (w 0x12b41d5405f8e56 0x12d40bbc6b70952 0x4dc02f810d12aa 0x194c6aa8747025e) (w 0x17542d882351426 0x95439a82c505e6 0x115c06a8933142a 0x15a43a3405f81aa))))) (q (q (q (q (w 0x236c5098a110ca6 0x1cd416284db1656 0x17c50a82551416 0x2fba02fc1491362) (w 0x1d1c43d89570df6 0x4ec334807900fe 0x13e42b58a1307b6 0x21d455a8a0b14d2)) (q (w 0x30c4aa819910d6 0x16c44e28103021a 0x2434395871d05b6 0x35449980c903f6) (w 0x63406b87a5105a 0x136c16289b10826 0x1d7c06a8457019e 0xf40c6890d00be))) (q (q (w 0x136c10b40c38292 0x13f20ccc72b0e3a 0x3642068b1710c6 0x104c0fd80c30332) (w 0xf448689b100be 0x6340a484db058a 0x242a01ec72b0e3a 0x9544f8405f8632)) (q (w 0x12e460940c393f6 0x19643318a8c81b3 0x666198805e8293 0xc7c4f54217807a) (w 0x85c12bc90d046b 0x200408b403d807a 0x75c2fb88911112 0x26a08bc2c50bce)))) (q (q (q (w 0xc94484409b9576 0xf41b9c331042f 0x27745e5882a88b7 0xcac4e7447b8866) (w 0x116c3e1c90d0f4f 0x2cb45da403d807a 0x342222dc71d01aa 0xadc36b400b8016)) (q (w 0x17f42ff8447192a 0x1fbe32f86910bd6 0x20ae59586ef1669 0x35342ff859b0089) (w 0x1a32022c5eb0d22 0xf7c415482d8cbe 0x932415c71d03ae 0x34842cd88498b16))) (q (q (w 0xf2e1e5870a915f 0x17f42ff83851929 0x2122385c691188e 0x34844d448499a42) (w 0x16fc1cf89ee956b 0x1efc44688ba9657 0x355a45dc86b10ce 0x19a43464b2d8e3a)) (q (w 0x166c2c58c6a8d1b 0x1f9e1ef87e6971b 0xcc448f4b97951e 0x2ef63978610973f) (w 0xf45cfcb9f142d 0x12de38e84b6807b 0x303c5e5c6b10201 0x246c31f8ced1246)))))))) (q (q (q (q (q (q (q (w 0x303c0734bef8c52 0x2fbc60b8d550fde 0x2474480819b078e 0x7c40fd838f073e) (w 0x15bc26d89c513de 0x175428584f30e8e 0xcbc48385b10e56 0x8cc1c383191216)) (q (w 0x39e31483250662 0x15c5fdc405089d 0x248c10684bf0022 0x33b42d384d7050e) (w 0x175448d8bef0c7e 0xcbc48383190e8e 0x15e1c386290662 0x15c2f6878b0c9d))) (q (q (w 0x15bc2198741123a 0x18a419885d50e8e 0x1b5a02bc89f0336 0x35a42fe8cfd088e) (w 0x246c49186910ee2 0x2f4402b862f0c6a 0x39c086810f1202 0x15bc1928233070e)) (q (w 0x175428584f30e8e 0x24141978907000a 0xcc418c890b058a 0x30ac6bc40578c52) (w 0xcc438e874109b6 0x2c82073c03d00ae 0x2474073891b0fde 0x13cc3a3856f064a)))) (q (q (q (w 0xcc419785d50a16 0xb9a073c03d0c52 0xe6c3df819b892e 0x208c27e8da910d6) (w 0x104c4e281091662 0xb1402b80e703f6 0xcbc26d89071216 0xf41988319000a)) (q (w 0x242438e85b10e56 0x24ca02bc331064a 0x355406a86b1096a 0x284c50d8a1511b6) (w 0x282c322864b0c76 0x15d418f856b13d6 0xf431487410e8e 0x273c02b890d140e))) (q (q (w 0x15e02b890d0656 0x192c48d80451245 0x15d448e84330c8a 0x18a43a08ae11232) (w 0x27dc2b289f0808b 0x1d1c279804481cf 0xf431480570662 0x2b8431d8574808b)) (q (w 0x15c3a38741008a 0x2432022c03d0c52 0x1d1c0228a110ad2 0x11601e862900ae) (w 0x15e39a83311239 0x15c25ac62f0ae9 0x135e022803d0e82 0x246c31a870b1245))))) (q (q (q (q (w 0xc9419783310aea 0x1bdc37a86290e82 0xe141c08c948c9f 0x1a4462385fd0bfe) (w 0x1bdc37a891b1246 0xf432780568e17 0x1dea02bc4d7008a 0x1d0425a44d78ea2)) (q (w 0x1fbe13081ec896b 0x311c2fe85ff07ea 0x18ec50d8a0b0d22 0x15d4199832b0c6a) (w 0x1bdc37a86290e82 0x285425a8a13121a 0x15c01e84b58e6a 0x51201ecb9f008a))) (q (q (w 0x1d642f2876f0d92 0xb8c67e880b1b8a 0x1efc44583c70f62 0xe740fc80d7019e) (w 0x21d4437838f0736 0x2adc4f789c5165a 0xb1438e84db0b62 0x1ac436a404583ae)) (q (w 0x25f46728cfd00af 0x5164d387570eb2 0x33f430e814b1b1d 0x25f41e3841b0d62) (w 0x1dbc34c85930746 0x1140868967028a 0x252c1c381ab0b4e 0x265c4d384db08b6)))) (q (q (q (w 0xc5c50182c50a16 0x272419189e703ae 0x351a0a5c00f06fa 0x178c4b3894b0b5e) (w 0x33742cf81b7099e 0x296c0a58a8915c2 0xc5c4cb8a03031a 0xc8c4f3871d0a16)) (q (w 0x2d520a5c00f124a 0x1872364c43b1572 0x1f7c4be85e50d62 0x19c36484070b26) (w 0x1142b681030276 0x280c27985d50b62 0x75c2858317132e 0x6ac06483df0866))) (q (q (w 0x3544a583870b4e 0x136c1be89c91056 0x3c4d3832313ce 0x1b262cf8a88808b) (w 0x20ac06a894b008a 0x27240c684db0296 0x249419189e706fa 0x1ac43664045801e)) (q (w 0x227e61e8cfc8297 0x22341108c9f10b1 0x21ac43384b31002 0x19c4538bbf0cf6) (w 0x40c087813b17a2 0x17542d8856d0686 0x75c38e850b09e6 0x296c41580c907be)))))) (q (q (q (q (q (w 0x136c007837d1392 0x6ac2cf8a890687 0x296c41580d51296 0x136c35e80450cb6) (w 0xdf44e4818d0ebe 0xc5c501832313ce 0x11601e800f124a 0x127c008807917f5)) (q (w 0x25f420d861d1a12 0x36020d5c5930b4e 0x2b44173456d801e 0x3542cf894a8cf7) (w 0x15b24f7c82b10b3 0x1c7433d456d807a 0x1142b68a8910b2 0xc5c50182c5153e))) (q (q (w 0x249419189e703ae 0xf4007837d1392 0x32540a28d72808b 0x1a442fe85ff07da) (w 0x36042b6c6550bd6 0xc8c0228a9514b6 0x3c492837d153e 0x424055467b807a)) (q (w 0x2ed445c8c2100a2 0x1944160405181aa 0x252c6c085eb0d22 0x19ec21988db01aa) (w 0x272454f818d09e6 0x280c19189e706fa 0x11454a8925062e 0x142160c03d001e)))) (q (q (q (w 0x2caa028c71d09b6 0x1944649467b821a 0x2aa45cc5eb0d22 0x35438e8ac50172) (w 0x140c26d82c5081e 0x252c06a871d09b6 0x280c28589970b3e 0x2e619189e7062e)) (q (w 0x3372281cc2b05c9 0x19ec4b380b98172 0x63402282c11512 0x142c4cb837d1392) (w 0x280c19189e7058a 0xf40078925062e 0xe8c44f86d4808b 0x196c34c8ce50d62))) (q (q (w 0x269c52d878b155e 0xe1c33d8967153e 0x252c2d3859312fa 0x136c0eb82c508b6) (w 0x1e2c1a142c1807a 0xe1c3b782c10866 0x1d7c26d845b1296 0x68437d86f5031a)) (q (w 0xb14022867b12ce 0xc5c501850b132e 0x249419189e703ae 0xf4007837d1392) (w 0x2a244f78cdc8687 0xdf44e484db0686 0x279c162867b12ce 0x280c28589970646))))) (q (q (q (q (w 0xf40078925062e 0xe1c6238d808687 0x6342d880511296 0x11437a837d1392) (w 0x142c4cb832313ce 0x2a5449283171406 0x11601e800f0686 0xd0c02280b91511)) (q (w 0x259c1be89c9031a 0xc8c4f382c50cf6 0xc5c501850b132e 0x11601e800f124a) (w 0x1ccc028c2c50cf5 0xd0e14081008173 0xb0437d87050355 0xe1c39584f30ede))) (q (q (w 0x116c4a585a7028a 0xcb42b68a9503ae 0x280c162857505b6 0x296c26d8925062e) (w 0x18a46c0803d153e 0x18020a2c03d008a 0x280a0d5c5fd163a 0xb06395831700a2)) (q (w 0x24940a28cdd12ce 0x22e45574145807a 0x15d4322864b152a 0x51401e84f30866) (w 0x51601e8a9f008a 0x180222dc3231249 0x279a2b6c3f503d6 0x51601e814508b6)))) (q (q (q (w 0x17f422dc1eb185d 0x1d5c358823c8e0b 0xe1415b8c470d9e 0x17fc2fe83ed192a) (w 0x246c49185eb0d22 0x18a448386430c92 0xe8c63f83c6913f 0x133c23a8b670d66)) (q (w 0x24043c389190222 0x24143928b0500a2 0x14246dc2b90422 0x236c62149ef8e4a) (w 0x2474489889f0c52 0x227e022814505b6 0xa7432187d1125d 0x2e841ce80028fa3))) (q (q (w 0x190c10a81d5131e 0x2c6a001c2c50e4a 0x159c2c5824d1a42 0xb941298003137a) (w 0x21ac41487bf163e 0x1a5c3e880d509fa 0x33f419e87590ede 0x144162870f09b6)) (q (w 0x1a646ac40038e4a 0x258453f82538746 0x2c6c12989bc8fa3 0x18a41e387d10c86) (w 0xe39280510006 0xfb411e84bf0dad 0x17fc2fe875719fa 0x1a446238771047b))))))) (q (q (q (q (q (q (w 0xe31480030bd6 0x166c2c58d2108e1 0xc4c8894f0ace 0x1c940c680510222) (w 0x1dc348814a8007 0x133c2cd858b13f2 0xc58289f70c86 0x2442001c3170c52)) (q (w 0xa0a5c9b71172 0x5140a5889f0f0e 0x29fa001c4f3008a 0x1a44129c9bd0c86) (w 0x18a436a86cf099e 0x26443b68d588fa3 0x1e1c3e886b318fe 0x52c3148003077e))) (q (q (w 0xe2798045028a 0x25b4321897b1329 0x52e31481c7039a 0x166c690858b1a05) (w 0x2a1c028856712ca 0x22bc58d47d19402 0x2c0c4de80510ace 0x1f4639287d10c92)) (q (w 0x27da46dcc89136d 0x1f440db811113de 0x236c44f8787062e 0xcb402281450006) (w 0x1bf411e4003913e 0x8f63488c470ee2 0x33f46ac87871501 0x2a74348823d06f2)))) (q (q (q (w 0x18a44e086250c92 0xc529832d1332 0xe44f8145008a 0x241c11e86431235) (w 0x18960a586291226 0xc8c3dd864313b9 0x277432189ac8fa3 0x17f422d89d4913f)) (q (w 0x17ac348823d0bfe 0x13cc0a586250fa2 0xc0a280450c52 0x241c324892288b7) (w 0x279432489ac8c4b 0x116c31283230fa3 0x116e0018145008a 0x1a4467e86b30d9d))) (q (q (w 0x227c3e88c7f0c4b 0x116c1bc838112e2 0xc0a280450c52 0x2c2c196890888b7) (w 0x116e22d82110006 0x277a3e8c32d1209 0xc22d891d0646 0x271c45c89be8007)) (q (w 0x30bc2fe445b92de 0x1f5c34881e7113f 0xcb448d41e78bd6 0x1f5e31484f303ce) (w 0x1f5e3eb832d1245 0x116c3eb832d1239 0x10cc32686470c82 0x514022800309e6))))) (q (q (q (q (w 0x2bec26d8bb28007 0x2a3c11e8aa2808b 0x18a44ce86430c92 0x51419689c2828b) (w 0xf4553800f123e 0x2a8a0a2c00314aa 0x190c3248a8f0c4a 0xde463f832d1386)) (q (w 0x2a6448f899d028a 0xc553800f0c52 0x79c5474145807a 0x191c32089c31546) (w 0x18a40a284330c9a 0xc5538a99001e 0x29a2001c03d09e6 0x24a42098cc1019e))) (q (q (w 0x280c6d882c503f6 0x136c191831713ce 0xdf44e489250e5e 0x51654a8719154e) (w 0xdf652d89a7047a 0x1edc3ec8a910569 0x1c6441188251116 0x116e16281d70bce)) (q (w 0x296c1be86650289 0x259c3c58cdc828b 0x249419189e70582 0x2a520a2c145155e) (w 0x18d43178aaf047a 0x5142ba8629134e 0x51601e8a5b0006 0x244c491823d1235)))) (q (q (q (w 0x8f44df437d920a 0xcb44db896d138e 0x18ac007862906fa 0x51400786390c62) (w 0x33744b341458006 0xb144f182e486fb 0x249426d83171406 0x252c1ae871d01aa)) (q (w 0x5141c089e7070e 0x2c6447f4625807a 0x140e06a85028c63 0xd7458282c50c62) (w 0x5141c384db0e1e 0xc312800f0c72 0x594046808a8c63 0x18c43dd89088117))) (q (q (w 0x3c31c81450702 0x66a046c0030c4a 0x252c6d480d50736 0x2a2444e859f1052) (w 0x1cbc354878b0c2e 0x424209871d154e 0x205416281fb0c32 0x103418b8a03162e)) (q (w 0x15da0a2c63b09b6 0x208c13185b7027a 0x2e844a5860308ba 0x2f441ed83dd1126) (w 0xe3c1d180c901aa 0x1d241e38ac509f2 0x1dc46238cfd0dfa 0x2a540a28aaf0d22)))))) (q (q (q (q (q (w 0x104c4318889155a 0x7ec1628b170342 0xc5c1608a0312ce 0x2a9c206872f09b6) (w 0x15d431d871d134e 0x24940468003031a 0xc8c4f34145807a 0xf4492814502cb)) (q (w 0xb9458b8814828b 0x18ec18b8a03058a 0x1c7406a840d09b6 0xe044a5857513ce) (w 0xc0a2835d070e 0x51601e8925011a 0x2340a28637001d 0x199411e40038006))) (q (q (w 0x1b646d282fe811b 0x133c54241458dba 0x8f60468a7e8337 0x268a131ca87149e) (w 0x52e32482110296 0x8400b801d10c1 0x104e35984748583 0x12822bbc6451055)) (q (w 0x2cec56244a18b92 0x1acc63f4625903a 0x1dc467e46318d9e 0x1d5c3588c6a8e93) (w 0x96c2428c470d9e 0x17fc23585fd04c2 0x286c50a86910bd6 0x190c32486391426)))) (q (q (q (w 0xbd2130c6290422 0x282c5088b0d0346 0x3c13089b10f0e 0x273c4f78955121a) (w 0x2d4c001803d143a 0x2c14001803d143a 0xf450e800f04c2 0x106c5e547d78006)) (q (w 0x284c0f38a1492c3 0x191c32086371436 0x18a427987d70866 0x287400782611362) (w 0x2e720f3c003007a 0x12fc02b426187da 0x79c3218b0a80af 0xc01e8a1d001e))) (q (q (w 0x1acc25f86cc8faf 0x1dc43ab824918d6 0x25963488979188e 0x1b3436784410685) (w 0xfb44b28b950d66 0x28542f588e70bfa 0x25e432686391416 0x8c21a1c6910c52)) (q (w 0x1b3c36b8ca30892 0xdec31b82ab1416 0x17ac6238a15172a 0x79419f85ff0dfa) (w 0x284c34883431362 0x3c31489790fae 0x79c01e8003143a 0xf40018a1d16a6))))) (q (q (q (q (w 0xf62038a348007 0xa4443786d70a22 0x3541b387d51662 0x252c2df81870732) (w 0x75c2cf84cf12ce 0x23444f38a8919ba 0xc26d84f315c2 0x1e3c00141e78e56)) (q (w 0xc3c781e68463 0x23443c78ae083cf 0x79e00181e714b6 0xaae32c865b14b5) (w 0x1cd4416823114fd 0x79e15581e7152a 0x244a19fc2311231 0x1e3c56f4343863e))) (q (q (w 0x296c4688343066a 0xaac00183b303ce 0x11263588d8283cf 0x2b823ebcadd0669) (w 0x1ce44b2c7470462 0x278c337834293c7 0x278e22d8da88687 0x24744f7c3950c5e)) (q (w 0x18bc4fd4a079216 0x13f44cf88bb058a 0x278a4cfc1d70e3a 0x27bc4f84a85872a) (w 0x250a54cca5114a6 0x1d32551ca810b3e 0x35c551862f022e 0x1dbc344899f01aa)))) (q (q (q (w 0x1f5c3a3499f8e3a 0x361c57a8da88faf 0x27e414e82c5072a 0x1f5c37a899f151a) (w 0xd0c54c866f0462 0x79c00183b309b6 0x15944c5499f8e56 0x19bc00187390e8e)) (q (w 0x329c09a89d0956f 0x26a441e84a307b6 0x1bd43b78689146a 0x1f5c2b284cf066a) (w 0x179c55b823113b6 0x277c33787190c5e 0x13cc4cf89d513ba 0x79c00183b309b6))) (q (q (w 0x9b6317826c826b 0x1b0440d8689111a 0x267e38e81d705c2 0x250a55cc6b50d99) (w 0x20742cf8b3b1766 0x27ec54082c505c6 0x2b160eb871d09b6 0x267c06a8a850e99)) (q (w 0xc26d8ac50c5e 0x1144a0499f9a7a 0xe546d4859f1046 0x267c54689f914fe) (w 0x19bc11887d70dea 0x1c741a18d3d1532 0xd740f380030766 0x2adc4ea4045826a))))))))) (q (q (q (q (q (q (q (q (w 0xd0e0d18ab4826b 0x2ce40868495104d 0xcd41a189530b7e 0x7ec11889db0aca) (w 0x27544ef8135139a 0x79c00183b3008a 0x10443a88142808b 0x61c5968511020e)) (q (w 0x259c4a585bf06ce 0xf9c1f28cdd0b3e 0x136c5988b3510de 0xc38e8a43154e) (w 0x2a242f3862f03ae 0x21941188a8910b2 0x279c54a81e7153e 0x96c36b4045808a))) (q (q (w 0x11ac2ff8447020f 0x198c2f58d4d026b 0x17ac6a688d11882 0x332462341438cc6) (w 0x198c34886f50dee 0x198c09a85fc83cf 0x198c0f38964826b 0x41c2ff43e5808a)) (q (w 0x96c2ff410788d6 0x2b7c3e9425b88d6 0x97425482bd0676 0x1bf42f58c470d76) (w 0x133c366828504b6 0x19943488a890336 0xecc118825b94b6 0x11602283e50006)))) (q (q (q (w 0xcee4a881a3115d 0x1ce44d7833500a2 0xecc2b287470e3e 0xf9633789ad0006) (w 0x26dc1f282311379 0x15ba022c0451392 0xf9639c8747063e 0x10464a18db31281)) (q (w 0x125638e81d710d1 0xc7c3e647518c8a 0x10cc28584f307ca 0x21a66e3891c8faf) (w 0xd1428885bf0159 0x84c4ba885310de 0x1f5c32c8869081a 0x136c322882b07be))) (q (q (w 0x922056c72b05e6 0x84e37e875919a6 0x2b6056831f1235 0x1ac430e849b0d99) (w 0x1f7c66686890bca 0x75c32285930ea2 0x24fc2d3873507be 0x136c322882b01aa)) (q (w 0xe544f18a810cb2 0xc322872b13ee 0x1f5e1d983348ea3 0x15a446887e91545) (w 0x354395871d0fae 0x136c00186451056 0x167c20847d78ea2 0x2b43a887d70cb2))))) (q (q (q (q (w 0x136c322882b01aa 0xa72208c0450462 0x103458b88151b0e 0x136c3148149053b) (w 0xa720a4c003058a 0x5244688a8d0c76 0x29fc162891b0ad2 0x136c056841113f2)) (q (w 0x2b611880450006 0x24220a4c47b13bd 0x15a419a429d863e 0x524208c65911a2) (w 0x27744ed8645053a 0xc1d98231015a 0x1bf464940ad808a 0x5263318691188e))) (q (q (w 0x73c30a8d7705c5 0xa762fe86050bca 0xec00b84ad015d 0x73c30283ff007e) (w 0x1b5c360825d057a 0x17841198d850d9a 0x166c2c5859f0bbe 0x136c28583e5063e)) (q (w 0x1d1c34880030766 0x5243b581e70cc6 0x218a01dc71d09e6 0xa741ed84f9162e) (w 0x18ec20682c503f6 0x34f42b48a8113ee 0x1c74118803b066a 0x50c00183b309b6)))) (q (q (q (w 0x79c33187470d22 0x13cc219814906ba 0xa761798b76815f 0xa7419a85691315) (w 0x198c0f38747015e 0x11400183b3015a 0x2be18f8906815b 0x68c25885af1b91)) (q (w 0x21bc4a884370a22 0x10344ba884b10a6 0x26f420889c10c5a 0x1ccc16289070462) (w 0x136c1ef80af135e 0x2be4d680030766 0x28c366849d02f1 0x164c1c5824d0d6a))) (q (q (w 0x2544497816b0b4e 0xb14206884b15ca 0x270419a8137025e 0xec0a18747135e) (w 0x1a4433181e70292 0x26b44b680af137e 0xecc26d84f3015a 0xee02284330006)) (q (w 0x2b626d8b3b177d 0x10dc50184071845 0x2eb425981f103e6 0x229c40382930d1e) (w 0x1245e887ab0f62 0x25f428c88550d62 0x2efc2c9886310ce 0x35c35e875f0b4e)))))) (q (q (q (q (q (w 0x15dc06a894b019e 0x179437087ff09b6 0x19142fd8aad153e 0x1bbc171835f03b6) (w 0x20741ef888f0a3a 0x1c745538a43015a 0x252c364800303ae 0x12626d857701aa)) (q (w 0xec056c2311511 0x24dc3568610815f 0x18a43288345153e 0x73c30185ff07b6) (w 0x2d2442a8b6905c2 0x21ac43188670f7e 0x252c06a836709fa 0x36fc2cf872b0dde))) (q (q (w 0x2a9c26d8c470dfa 0x1a44001871d1486 0x2ba0b5c049152a 0x19446a541db8b3e) (w 0x18ec20681f68527 0x7545a48293153e 0x1b0443181cf03a2 0x13f437782c9058e)) (q (w 0x2a9c26d8dbf0ed6 0x1a44001871d1486 0x3540b58049152a 0x76c39589e71296) (w 0x11401d89c9015e 0x11666180028077 0x12652c82551245 0x2be52782551231)))) (q (q (q (w 0x248c0b5c31f1401 0x7de01d804483b7 0x76a163c62f1251 0xa164ca9d13de) (w 0x20b45ac43458f1a 0xb24001438b8e6a 0x2a4a1f2c3450e56 0xe2c1f2847b8f1a)) (q (w 0x7de0fb80030076 0x20b2164c78d0591 0xd144e3438b8e6a 0x1b020fbc03b03ee) (w 0x1c7434e84850872 0x10e6598882287cb 0x12b634687390669 0x2a741ca84391b51))) (q (q (w 0x1cac00184db03b6 0x19a446880030f1a 0x8c40018ae116b2 0x2122308c03b03ee) (w 0x26bc02889510346 0x12b437a873907ca 0x26f433485650d1a 0x136c1188611136e)) (q (w 0x1cac0fb80030766 0xc3c68af880a3 0xec028823101aa 0x7de5d5851480a3) (w 0x14401d89930005 0xf9606a897680a3 0x6aa308c72f1909 0x15a463846c187fe))))) (q (q (q (q (w 0x15dc23d8dad0006 0x15de02284db0006 0x361a3a8cc710005 0x10341628b17102a) (w 0x2a744a48a010c76 0xb146c347d789b6 0xc7c3c687d68fd3 0x1142bb859f0ea2)) (q (w 0x1e341f245778006 0x2d6c02285770006 0xc02889930006 0x74417140458076) (w 0xc01d8b5680a3 0x161c27843e5808a 0x2e9c1ad80c5818a 0x1b410f457785aa))) (q (q (w 0x103e087840e8b0f 0x2bda06ec0eb01b9 0x199449047518a9a 0x1ffe32d89608faf) (w 0x263a415c62f1255 0x1c446b7482d8e66 0x212e39988c89093 0x1832434c72d1689)) (q (w 0x1c44350460d839a 0x223e39e8cd28d43 0x2922224c65b0891 0x1c6c27143cf879e) (w 0x173e31c85ce89c7 0x2ab20b9c54902e5 0x1c4437948a78c8a 0x22be3988da88de7)))) (q (q (q (w 0x2a42464c73107d1 0x1c4c1f549218e32 0xd1e399834687d7 0x2f0217ac56705e9) (w 0x1ccc23747138e3a 0x28600c80a088df 0x204a422c7331089 0x1ca44494813821e)) (q (w 0x19ee399867a9127 0x210a0a2c7310289 0x1c6c6bc484383fe 0x24ae38c8b349253) (w 0x91a49bc72f1a81 0x1c6441e42478c5e 0x45e3178116907b 0xd0a4b0c7331389))) (q (q (w 0x75c15a43438ace 0x3b623480ec856b 0x90a055c72d0155 0x1c6c6d8424387be) (w 0x28623480a092cb 0x116a422c5331089 0x1cc4421445b8c5e 0x45e38d81169087)) (q (w 0x672074c0e901d9 0xf7c1c140ed8ce6 0xe0e26d880f033b 0x1da407c3130089) (w 0x2dcc623498b8b36 0xb6c5bb498f8d22 0x27163c68a9c933f 0xcac524c78f1231))))))) (q (q (q (q (q (q (w 0x2a46001838b150b 0x24846e286ad1821 0x26c44683b918c2 0x219c151883b1692) (w 0x13f4471886b10c6 0x33a46908183034e 0x43408489010b16 0x1c640fd891f0e56)) (q (w 0x136c31788130bce 0x112a04dc003072a 0x208c2038afb17b6 0xea404d82f910e6) (w 0x24643a384cf0dea 0x1c64317878f15c2 0xe5400284db1236 0x24740fd89050006))) (q (q (w 0x267c548866f0656 0x2fca04dc045101e 0x19bc04d878f15c2 0x348204dc0450006) (w 0xcac63848738346 0x11404d8a918006 0x26c19589128137 0xcac483409b808a)) (q (w 0x26e022809b1547 0x1a440a482ed0525 0x2a165428002955b 0x248449581f3032d) (w 0x1bac373875316f6 0x1a246dc8972832f 0x17940f887e7043e 0x101c353861d0202)))) (q (q (q (w 0x10cc3958b550ef6 0x146443588010c8a 0x136c0ce886311a6 0x17ec3778dc08dd7) (w 0x1ecc22e84770fce 0xf7c5ea843700e2 0x21ac41487190c8a 0x674433888d10aa)) (q (w 0x1a245ca876e88bb 0x188c3f386b30dfa 0xbf40f886ef0202 0x1174203850f05f2) (w 0x191439585b70b76 0xe5443588291096 0x218c28c83470006 0x238a23bc4db033a))) (q (q (w 0xa4415186d509aa 0x11dc3bd86eb0d4e 0x22344258347032e 0x219c414851911a6) (w 0x19140ce886b10c6 0x63439584db07be 0x247c4828003072a 0x11de32c87350656)) (q (w 0xcac23b8aad1235 0xe0a23bc43309e6 0x247448d838383f6 0x267c54284770656) (w 0x18545eb88948dd7 0x103431d85e507b6 0x24742ff860503f6 0x1a440a4832b05da))))) (q (q (q (q (w 0x13cc23b86eb0cc6 0x2a144cf84330e56 0x18ec54e44779522 0x11dc55146eb8c96) (w 0x1b5204dc0450136 0x242a23bc4bf0d6a 0x18124cfc333063a 0x267c04d4a8587fe)) (q (w 0x182421c8ba09523 0x247c014807516aa 0x31c203ac4db0006 0xe2c117807502ae) (w 0x1cac19989131232 0x8c400182c5072a 0x242203ac09b1522 0xca404d80750666))) (q (q (w 0x19f45cb40758136 0x18a433580290cf2 0x2cdc48c415789b6 0x8be04d82110666) (w 0x24241628d8716c9 0x67443583330f7e 0x10e64cf800309b6 0x1efc5d1810b05cd)) (q (w 0x17ac5b7886b1052 0x246c48e82c50e3a 0x142c27983331212 0x1894172410b8006) (w 0xb1438e814906ba 0x13cc484891b1246 0x10e408586330866 0x8bc199891f0052)))) (q (q (q (w 0x1d40ab8433133e 0x26c19480030136 0x26e1c788ae80eb 0x27dc4f788d11501) (w 0x2464395852f063e 0x19bc661410b8a62 0x14c42998a4f0216 0x55e33488d08217)) (q (w 0x1d1c56a83db0a01 0x2c9c57d82e7039e 0x10e64578823045f 0xe5416281571502) (w 0x29fc18f866913ee 0x276c48c871d0216 0x14bc26d89bd149e 0x31c2085c5310a66))) (q (q (w 0x281c39c87470cde 0x242448389130716 0x42c39585330a5e 0x166c2c581bc82af) (w 0x21a464781a31a42 0xb1417388151576 0xc7c4e080c303ae 0x2b2436646098716)) (q (w 0x20ac13683db0d12 0xd9c170881b111a 0x18960eb874d099e 0x18940edc78d03b5) (w 0xe2c18f850b135e 0xcea312c7190c12 0x167c58383671482 0x182431289ef0677)))))) (q (q (q (q (q (w 0x1c6439585310a66 0x1852304c0750a5e 0x1a9c3ec86cd007a 0x16fc5f088d9104a) (w 0xd0c2678953021a 0x264c01ec3950e56 0x277c31781fb0bce 0x13cc30489ad16ee)) (q (w 0xe2c0ab85ed0a5e 0xb221a1c0750216 0x264c5ad838b0e56 0x1d408583430cde) (w 0x2a642088b588593 0xc7c16489b713aa 0xecc29985ed02ae 0x55e03a810b0e56))) (q (q (w 0xb2648984ad1235 0xd0e54681e71389 0xb94256caf5115d 0x27e41b38395058a) (w 0xc7c2cf81e71282 0xe5416284388c13 0x136c304847b03b6 0xe2c3a383430e3a)) (q (w 0x26ba0edc3b30592 0xc7c38e81db0676 0x14cc1d981570592 0x76e03a852f0216) (w 0x76c4ee81e71325 0x1d40ab852f0e8e 0x19bc334847a83b7 0xcda0edc15703b6)))) (q (q (q (w 0x22bc4118b271b0e 0xb141ca8dad14a6 0x26dc4ea89f114a2 0x55c164831f03b6) (w 0x14cc29783b30216 0x2842085c0750a62 0x76e48c81578662 0xb265a487b70569)) (q (w 0x225417f850d1191 0x8bc19bc1fb1046 0x193c385822f8d52 0xb1c48d8afd0d1a) (w 0x247418c890b058a 0x244c486871d0716 0x76c26d8909120e 0x14bc29985310216))) (q (q (w 0x27aa19dc72b00ea 0x10e618f83438662 0xcc457482c71429 0x76c1c5833b0872) (w 0x10e603a85310216 0x10e423dc331139d 0x282a21cc10b0676 0xcec21c86098662)) (q (w 0x10e603a85330216 0x1c74162822f1435 0x284c50a89cf03ce 0x1d1c1988ae9096a) (w 0xc7c1a1872b09b6 0xcc4509422f8a5e 0x76c1c5822f0cd2 0xcec21c86090a62))))) (q (q (q (q (w 0x42e03a85330216 0x140403383db13a1 0x200457d8291043e 0x129444e88950daa) (w 0x162c2038ce90c2a 0x17b4279876f146a 0x133c31785e70e32 0xbe4286861483b7)) (q (w 0x8be3978823112a 0x33a435a876d0d99 0xcee5ca84cf0b16 0x241426d83a903b6) (w 0x1d1c37a81fb0e5e 0x24743c689230cde 0x242c29989130716 0x14bc29889190626))) (q (q (w 0x1bdc4c78c7083b7 0xd0e57e868d0dea 0x14cc48981db1236 0x76e03a85311232) (w 0x241c0ed83251219 0x42e085832b0216 0x329c14881830771 0x1294251883508ea)) (q (w 0xd9c6c38ce9164e 0x167c47f858b0b36 0x13cc076899f058a 0x19d41ca87470dee) (w 0x24642ba8c71133e 0x14cc29789091226 0x42c10880750a62 0x42c194810b0666)))) (q (q (q (w 0x3b62e1877680eb 0x2492085c78f1511 0x1d405641db80ea 0xf9418d81da8873) (w 0xb146df800287cb 0x136c4f383e51406 0x2bfa1f2c0750872 0x1e422944b58cca)) (q (w 0x92437e88e68a1b 0xa145ca8771188e 0x66c34886650d9a 0xc440ed4625952a) (w 0x193e03a8a0307ca 0x19ae26384bd002d 0x43433d86dd1841 0x8c466e89670b7e))) (q (q (w 0x193c03a84330e56 0x17ac38282928cfb 0x218a382c6910ca2 0x23ea3a6c86b1b6a) (w 0x1dde25884d51826 0x162c07680e912f9 0x1a3c5ca847305e2 0x1eac40388a504d6)) (q (w 0x24840e781d30f62 0x1bbc16585f90fce 0x290c553875f0586 0x219c322888d134e) (w 0x3a60d183df033a 0x28642fd847d0d1d 0x1ea403881d90066 0xce32288011022)))))))) (q (q (q (q (q (w 0x259c13b80e905f5 0x1dec08684090d5e 0x1cac1f2851516aa 0x65c46981db0872) (w 0xcc4548aa70c8a 0x212c4318519068e 0x223432783951052 0x136c0ce886b10ce)) (q (w 0xc33e8a5b07be 0xce3af80751486 0x117428780e905f9 0x16fc2dd85b712ce) (w 0xf945218aa70066 0x20a442581db0e56 0xd1c001839510d6 0x67432788630a32))) (q (q (w 0x19f452d843909b6 0x296c327838300ea 0xf9457780750cfa 0x1d3427e403383b6) (w 0x2a7c206863b03f6 0x2a5419387051392 0xf9426d84f30066 0xc32783950e56)) (q (w 0x2abc0ed867d14b6 0x33cc30a403380ea 0x18ec0fd82fb00e3 0x1c144e48a9f081a) (w 0x1b6438c8a95064e 0x2abc0ed80330dba 0xe5439583e509e6 0x19f452d80030c9e)))) (q (q (q (w 0xce001878d00ea 0x13fa074c10d06f9 0x12ac4be41978796 0x1f4c0598d670af2) (w 0xa8c47d8083036a 0x2a540eb87d50522 0xd9c0c3825b0732 0x167c66e894b12ce)) (q (w 0x272452d8925099e 0x2d5c4f383b31512 0xcc29985310a5e 0xc44501419d80ea) (w 0x14c449280e903b3 0x67401980750a66 0x20c0da8d2281d3 0xa8c3f088fb02ea))) (q (q (w 0xb843ea88150522 0xd9c12d8a9503ae 0x133c1d989c913ce 0x24942cf894b030e) (w 0x2a2466e896714b6 0x1d401985330a62 0x6741888924833b 0x33744b385bf0732)) (q (w 0x1d401985330a62 0xa0410641db81d2 0x96e32d87ff00ae 0x249413bc58519b6) (w 0x14cc2988a8914b6 0xd1e0ed80750066 0x12c0a0813f1821 0x87c30a817103a6))))) (q (q (q (q (w 0x1edc3ec87e30436 0x209441386ad1242 0x8bc59c88d91116 0x2a7c0fd85e70c5e) (w 0x27245218aa7068e 0x252c0c380e90e56 0x259c1cc85bf0b3e 0x14cc2988a8919ba)) (q (w 0x1d40ed8a030066 0x2cc2558cda83b7 0x23ec04181b50fa6 0xd1e26782910546) (w 0x6741a381db0c49 0x33744b385bf0732 0x249429789a7099e 0x14cc52d85311512))) (q (q (w 0x3a403a89c90066 0x20c2688c3e81d3 0x2d5a0cec8fb0a02 0x96a074c07501d2) (w 0xc5c49241db8b0a 0x1d40748a1d06fb 0x252c04a819c8707 0x7440ea84070d92)) (q (w 0x1f8c5d482e70a36 0x208c4138b2715f6 0xb141cf810d1586 0x136c38e83831406) (w 0x24942978a43154e 0x16fc39589c914b6 0x14c45448cdd12ce 0x59403a80330a66)))) (q (q (q (w 0x1d449280e9143a 0x2abc3c6857481d3 0x3a41088a8905ea 0x14cc298892514b6) (w 0x2ca20cec0750066 0x252c50e83671482 0x259c0ce81ad036e 0x3a42988a8919ba)) (q (w 0x1c7401989250a66 0x2494193807513ce 0x2462019c07501d2 0x246411880758a62) (w 0x1120cec31f01d3 0xe0e07482e78656 0x79c50889ef14fd 0x2bc3a38a810662))) (w 0x26f42b584330cde 0xaf93b6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1139459090075525184),(2,1491011),(4,8191327264457945718919),(5,40878608940755437874414784485063458950),(6,8191327264457945768071),(7,66527433515093),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(20,51081027056884454653599809),(22,10920940892388331790341),(24,4560924392418323822031692019704357676793511942),(25,1139476682261569556),(26,515044718053547161499015979150),(29,626470504300618737756173688917),(30,852707466649916211366054634114884226827991206655818871520611738746918),(34,626472922152257967014523101269),(35,4138096883630202113681146359382149),(36,1121528264113651784),(40,93091568025196665124528169),(43,8892375605649040023728),(47,136902150914102),(48,819750800968704151),(53,812120101089506725772310749191),(56,93998336375069806460190758),(58,1008889885388103765),(59,981897982156128310),(62,8449622213886123122823),(69,386578382675321619935310031556661039235089),(70,76473450452703651844030626),(71,76473450452706948768088221),(74,389300641935207681905832873525591345864708),(75,1135024764445753439),(76,1130525566757953671),(77,11437841569857290018857),(80,67103020661321796974485639),(84,5516966455386337729319392757530632),(85,31149547233133056480226410735691201515092304871430),(86,76473708684558148372717653),(87,2821383228899114212591990181401824856214511671),(88,8302007728900203421856),(91,1022576255735541137062188507191),(92,3247018816873397919775),(94,1121531562716569815),(95,2474746160557239841457292339200020),(97,9187298287959023353910),(98,117661972979867),(108,812120101421584147895967621137),(109,609136625549358436973267959942),(110,707149264137011284),(115,9187455929888497270838),(116,1139533861228306517),(118,9150598493085333971064),(120,7969952822025031950489),(122,9335065894781779877909),(125,954862087519273109),(128,1071984270166769830),(131,596758434119231254397359390888),(133,136354475212865),(136,106113677393950),(139,32644797613767974375989252),(144,2393557084698662332589892580884502),(146,8191327264457543311495),(154,5050916749743274472837073518100648),(161,616566986052654818520680792232),(162,35365138975855109248172054),(163,981897982156111924),(164,76473745654667421163258044),(165,1139500324043431977),(166,5111776354931606614421562975297691),(169,8302034751047790502041),(171,1121519462786007104),(175,8892344063958235553945),(176,136904701575369),(177,1135026966690889852),(178,1116998820728602676),(179,93091900318791571029073940),(181,1121528258879160374),(185,75264118773201901591314632),(187,591805161882311353947127013526),(197,708130114626322905633826979857),(198,67),(201,1135013219238117430),(202,67102467042792163320004636),(203,3791284592382553828425722691992756842823565318),(204,16711688246),(205,9335137994716411928752),(206,9335174020761832317013),(207,68009493660596985775947921),(210,8892199942722308792465),(213,626467786025566774630070681732),(217,8523368657784919367830),(222,1035947774888738918),(223,224307217989731),(224,1121518367436087446),(225,1013428127148531847),(226,1040449724912705683),(236,1116992223658836022),(237,596756922703603226141514858649),(239,10773348923201055662084),(240,10773348927599370608644),(243,76473745681695617137934504),(246,810742502202318980),(247,1026915284316102788),(251,93998336330025563111178262),(254,869296994543485073),(257,138546787123254),(258,8523260544995784310824),(262,819750800968704134),(263,1035923583082487942),(265,5132071149981424160061995609325730),(267,136902150914100),(279,8437739917780722073242583626604582),(280,1139464037944975445),(281,810733705034899477),(282,1121501870599700534),(283,307041168638452088749129302044),(286,5132046384530070529386114024505440),(289,3800484190580992712745),(291,292187098531873319065309487142),(292,102266259734690),(294,981897982156013608),(297,8412724196295184293984),(298,136904701452441),(299,136902083084342),(300,1013398437112578076),(301,72846303959899097588367494),(303,76171219038349435975893196),(304,9335097462319832735945),(305,5132004285199079969444100850843720),(310,107598678076772488547999780),(314,11437512780695877312527),(315,42041866001036592798424231297135353976),(316,67101249760377172994998414),(317,886396201694690895436865437737),(319,128452426897000134244352014),(321,67101913924231918769062030),(323,869298093920936096),(329,1085497268072390820),(330,138555109081153),(334,16711606324),(340,277330607695589446404865884176),(341,1085495618804056136),(342,9261373529272213880982),(346,7261835529744121302002566739337220),(351,108203399286036679835312166),(352,981897982156275784),(355,31133566480215799031472148),(356,8621046651157975999391358970568708),(360,68010047270111171421732997),(363,9224480046622218576019),(364,837769598330101906),(366,14610330271413866733609),(368,1387141674136010772),(371,626472921709468555251083305045),(372,10957897434779428896790),(373,3514653),(378,8892344063956423540889),(380,1396149973036613654),(384,1121513960731312182),(385,108505151017481638055821334),(411,69122249377527100802631781130030170153),(413,42041724001884632366101749527792074904),(415,9335061391182354112597),(416,7261870196599025378302320429162534),(417,344407132190587463540591023526245462245441),(418,1139472834037997653),(419,344406966280476910204136653459135008219177),(420,8449581680390569533588),(421,124826092160020613624643610),(425,725163659088871452),(427,8892393616748611764393),(433,11363757363134139375652),(434,11474257655553352679453),(441,16711688244),(442,1031441426146336915),(443,869298643609600157),(446,136352395354232),(447,1121531562716471449),(449,626472923775571445500963643477),(453,136904701649097),(454,3800484172986658979881),(456,11437445232199360462895),(465,869299742987010207),(467,860288145685758111),(468,626473226634503924777362038946),(469,549703412597448901392638066830),(470,105565935550622),(471,1035950524204638342),(472,1076465326785740958),(474,9335137996365679403184),(484,8892362091551219982469),(485,262470492295739760873408970758),(486,8892362086054467592393),(487,32039670540121858879045636),(488,8892362091552025682056),(489,887298196832829572),(490,896305396087570564),(491,950348591616016516),(492,124804368744580),(500,886400735498763035595321565225),(501,107599010140684363212816420),(510,1026937276964864197),(511,954875284611965060),(512,1026932878649893001),(513,1026937276696404100),(514,1026937276964839556),(519,217903744076398367667885776903),(520,616566985868160335842842673320),(521,72846304040963890478440617),(522,1085469776657326242),(523,12027736550504854511622),(534,963883583378350214),(535,1035941177416278150),(536,1035945575865442438),(538,9335137994714801275044),(542,981897982155915292),(548,9076883578784056991945),(555,1139516265283977244),(556,136904768684247),(557,93997782959226897801060393),(560,923326993851793540),(562,119989097627488584571437060),(563,932334193106534532),(565,71335183677961894102401192),(566,986377388634980484),(567,886468435123296014099766763527),(568,119860593524899),(570,8892402623947866505385),(571,8892375592454497632431),(572,9335065931073784709160),(573,1121495273529933876),(582,40047658884367738124248332023035863209),(585,9335083949869669654692),(586,2190757759251175719960894901755945),(587,51509734935509093791522631834990166022),(592,68010047279112320812572822),(598,11400551742402673942569),(602,9335137994716479037636),(603,1032478869355378396349382189109),(619,14093843957549575659582),(625,11363649242107861958661),(632,981902380739747986),(637,1531272257522401300),(641,287228688618555566307414523933),(646,70125667467947571359719559),(649,12617996333166656798742),(652,3383639),(654,107598124629397786098835497),(655,8412616123095850721344),(658,999917878962077846),(661,1013428127551529110),(671,1008923978503233625),(694,8560320698774204096645),(698,8053588008),(699,5071174397523272421231499501068471),(705,8892393620597305114799),(706,8892371098750474723463),(707,89464347903039054343880711),(729,534855084371945943980223701127),(732,31058203380797880962463520292804664081700152844294),(734,123157382897716),(743,89464975227449398050234376),(756,9187550532977523703905),(761,1008912429671514166),(772,1121506268646277184),(774,1139536611148849264),(776,103366958029716727928602697),(780,217903744076384856869003640854),(784,13208364209366676987945),(792,5132046388157991857502107972534434),(821,1013429776953188485),(829,3247018816873397895199),(831,74357830281905344559308966),(832,4828598669015099560052797649971023293461110822),(833,881448370657337257603008897060),(834,113945095817806883876028424),(835,119989023840511190087385094),(838,1121531562515243209),(848,11363739317949035880468),(849,1135039063399170220),(850,100067437764742),(855,13503521126143398363182),(860,131957436039342),(861,131407076245678),(864,42041541452770861791971978035911262340),(877,36572293687334791633207316),(882,131954281029696),(885,1080990361453142057),(889,113643491687314119574593577),(898,76473450461726245536727221),(901,626472319607922159748987617380),(905,13909241395077011767316),(932,76473450452699253461885090),(934,844310773941694655622130622502),(935,4503148070659668846165739286274198),(936,1040455223679312073),(938,136902084042816),(942,138555311210682),(944,70126147164355531113824388),(952,1139543212245352635),(954,1117016416471720056),(955,446491676356758447124540258129150078386217),(956,15033630841),(970,8523364151435908554902),(973,138554572218465),(974,138554572218433),(976,1080969475899793462),(978,1751936540138848260),(979,1121501870599700532),(980,1769950938648330244),(981,1787965337157812228),(982,75264524646616316440600673),(983,1751958533056086060),(984,1823994134176776196),(985,1842008532686258180),(986,7748447747163028619411),(987,3481897),(988,255044061096568090691153240086),(989,84116934918184),(990,1769972931565568044),(991,3547445),(992,8781695141208258961583),(993,136902083084340),(994,8892393607403165581487),(995,8892407130296810021038),(996,123158255108150),(998,9335065910179439222805),(999,9335137996365947699364),(1000,12953395363),(1001,8892344075504449691793),(1003,1085493418036633764),(1004,3481959),(1005,2531613),(1006,72844901930781155439952032),(1007,257522057164262568514707554340),(1009,3514655),(1010,136904768757975),(1012,11363577191111229612061),(1013,9335083949869669785764),(1015,851279296895164548),(1016,70126147164364328548991125),(1017,1085497268072390852),(1018,14610375307411482837058),(1021,2892073),(1022,130870573684138420438614038),(1023,1085494517682479270),(1024,3547433),(1025,14942340130748496445506),(1026,13872496534515737878569),(1027,1783483730447679532),(1028,126035018231867610875183154),(1029,1819512527466643500),(1030,3088693),(1031,626472922262938431456780410965),(1033,257522661258232989104866779143),(1035,257522055762161382530610438152),(1036,3121461),(1039,122105418945716624359235621),(1040,2924855),(1044,3547447),(1045,13134545706772720951337),(1046,1396163716931960851),(1047,123708883837075),(1048,105565196853300),(1051,10957658747848140128288),(1053,3547457),(1054,267426484283635823773781475396),(1055,257522057164172478927826354196),(1056,9224493560170953719986),(1057,108210298305266000844955695),(1058,3726634162791054237703),(1059,792301272474824569175759085589),(1060,13872496536165005320245),(1062,80273342496875),(1064,11437661434118532382758),(1066,3481929),(1067,3514697),(1068,76473708689061747798482965),(1069,756685010740740136),(1070,14610298737421724516418),(1071,1026900988382969956),(1072,900800198816596040),(1074,136354877857879),(1076,1396151622304178198),(1078,35667038344320649416744982),(1081,8302007724501753913497),(1083,8892344075504450134176),(1084,954843394345042004),(1085,864771401797632064),(1087,5111761501465225093730987721425028),(1088,3514721),(1089,1134987379439861884),(1090,1080944183911415920),(1091,963850593599782998),(1093,3416421),(1094,3481957),(1095,8892375605650314944687),(1097,31435871735624144177979454),(1099,128150748948012475185659933),(1100,8302007728900270194847),(1101,16107372669),(1103,71335183677961896250114180),(1104,16913399929),(1105,819735405523927094),(1107,107598198429891477224464425),(1110,1035908187637710950),(1111,11437445230550093045801),(1112,83572682702980),(1113,136352327729265),(1114,1008886589873487968),(1115,810728206269186100),(1116,9335137995816192082120),(1117,103064911087296948547690516),(1120,15643230826159879274527),(1124,108202919607636518030991401),(1125,126034354072493372836585513),(1126,3416445),(1127,1022571721747150195846537592854),(1128,136904768807128),(1129,3383679),(1130,1134992872366907445),(1132,2231322579063310946018978504687638),(1133,8855337967673156640840),(1138,1013398437112299536),(1139,9335097462319832539309),(1144,9076798003793396162710),(1148,1080943079768596521),(1153,136355549544568),(1159,287233222680611878381157646344),(1160,1026930674324283433),(1172,93092896461012339073130516),(1173,2109620692289638961272484285153300),(1178,1062977070777917636),(1179,7261949420530040988041536411869222),(1187,1008928926306238620),(1195,70126147096801536703266948),(1196,711649014467035166),(1200,232759326963785807757710770198),(1202,10957829906074121445417),(1205,138554573062240),(1207,1035937876733272169),(1209,900803498021822473),(1210,15385039469420347015241),(1211,1139542662220480540),(1213,9335137996365948010660),(1214,1117012568181407864),(1216,126034796825896133218549796),(1217,1026940575633997924),(1219,13909376490421583495190),(1221,9335065931073784823862),(1223,76473782548157218990866613),(1225,131953475461172),(1227,136353804632183),(1229,138553498476640),(1232,1117024657372807265),(1234,963880279541031001),(1236,1139534414608760884),(1242,1032535084037082625523725967380),(1250,131956831207489),(1256,72846340934460285912645768),(1257,8560329705973257527462),(1264,574473699433001609407595872390),(1265,2393581855892634949342602126073897),(1270,7932955736241568268438),(1271,292184982837829966172917243945),(1279,1013423178742210624),(1284,1396163716932083743),(1296,123160269275294),(1297,72846082639502610793832584),(1299,963886881912594521),(1300,1008928925903593630),(1301,125358553636981),(1303,999917878961578119),(1304,1135043461646909560),(1305,1080990366486618164),(1306,586853704731496090487578239174),(1307,11363649245956354228265),(1308,574473397570472581674774593668),(1309,981901280825409620),(1310,287228385538451353318900097044),(1311,69823657410009289765077124),(1314,1116972980930379896),(1316,15033630785),(1323,8892344075503443116185),(1332,10779868162833929425655771954512818024634363461636),(1339,981902380337037398),(1346,584377824689800799288105926788),(1357,17613609726801645310645872814238875652),(1362,131953610137654),(1364,72846230253987597116801177),(1370,626465669925654504324447068212),(1372,8892393620597372477615),(1373,3383607),(1374,3456759802112509794809503356636015011421011972),(1375,6937351642940008283642415571984406),(1376,11437512784544503603222),(1377,11437373172956055117855),(1379,689133764974657566),(1381,138554572243009),(1382,7969952822025367224453),(1383,7969952822025367494789),(1385,84120693112872),(1386,1112516666678870180),(1387,138555109081185),(1388,977365239832674376),(1389,119305065365576),(1391,977365239832772680),(1392,119305065463880),(1393,810732053619703848),(1395,11400380605617169367072),(1396,136899465838632),(1397,869283249036984350),(1398,35893456234921920675547322936431018116),(1399,99516070953000),(1400,977365238222078024),(1401,2941271),(1405,3416405),(1407,9335137996365948010692),(1408,8707894651363880632489),(1412,9076811512392851906713),(1415,84120693014568),(1416,6652887868124980829597840940785701),(1417,8412724170455587283040),(1418,8523368657784919343254),(1419,68623504908037309383305790953674416169),(1423,11363739315200122454036),(1424,16107372641),(1425,65287861030954679141466247),(1426,8560262140434176327816),(1427,3416373),(1431,2352977417163207235219136799080468),(1433,13171430180575200821321),(1435,8053858344),(1436,1396163716931960863),(1437,3514709),(1438,217903139613466041255649902612),(1439,6641553030194527731764),(1440,725165861937872960),(1441,9150598493082314055800),(1443,8302007728899599098006),(1444,3383655),(1445,2941285),(1446,9335137999664684245200),(1447,107900983300638041969311782),(1448,131956428709984),(1449,131954281226304),(1450,103366625961301253502320695),(1451,136355548954689),(1454,131954281611304),(1455,123158188204128),(1456,1008890437224366120),(1457,8302007725051375820960),(1459,9335137996364538290345),(1460,11363433064927097757716),(1461,36572293687334791498874900),(1462,968358042658701342),(1464,12886147169),(1466,136903425425460),(1467,16710549556),(1468,954873082366664793),(1469,1396151622304153638),(1470,8560320698775009566884),(1471,574472490396442956593375813669),(1472,9076816018191502762162),(1473,12544308436063486369812),(1474,11363716812595618291732),(1475,1121531562716471497),(1476,11363716799950899028004),(1477,136354475253880),(1478,1139534414608859200),(1479,2454463750953809558977229491585032),(1480,1080989261941514281),(1481,76171182117838041390874820),(1482,1139514621721690274),(1484,68009715161149554038136982),(1485,1013429776952729733),(1487,16710983744),(1488,11437512784544503603238),(1490,11437512780695877181462),(1492,3514711),(1494,89464348029142593159110694),(1495,89464680070542517336350758),(1496,9335160511064878760114),(1498,12544182333624451244061),(1499,16912679009),(1500,136899399000116),(1501,136904768676053),(1502,108202919607636519910301769),(1503,12544240882069076066377),(1505,8892393620597171101872),(1506,67102393593621030745907350),(1507,117658348167263),(1508,9076816018191838306482),(1510,8412616117598292582454),(1511,109964048474184),(1512,15089819494550180372486),(1513,105565196656692),(1516,1391648022676807718),(1518,105564391350312),(1519,138551351017569),(1521,75264709114047156589224070),(1522,116561118240852),(1523,11437512780696078565398),(1524,8560320698775009263749),(1525,138550679707702),(1526,89464237222577360865640456),(1528,1040449725718405270),(1530,9187528003976283455560),(1531,2393581843499448053714986209689608),(1532,119311306784854),(1534,9076811516241478590614),(1535,1108009767241474203),(1536,609128766018704253260907282575),(1537,138555109671032),(1538,1121531562716569813),(1539,1044961022799618212),(1540,2353026940507877404979661744947236),(1541,972895731307806868),(1542,65289669037080275546341511),(1543,69823731201487537983512728),(1546,138555109081201),(1548,74357239914028594649227462),(1549,9076811514592278274246),(1550,972895730301067411),(1554,8892344072205848141984),(1555,131957435981998),(1556,108203214755541698256355366),(1558,103367511454560235886788630),(1560,139104999022653),(1561,115456917310237957067358270),(1562,9076843046387409543207),(1563,12886147197),(1564,16912679033),(1565,8412679160296561352741),(1569,16107372665),(1570,1035937873579024425),(1571,1139548160853319868),(1572,1013429776751501464),(1573,138552827387990),(1574,138552693170260),(1575,138551887863880),(1576,138550679904310),(1577,9076843046387410083975),(1578,13208332683068834390054),(1579,8892402626148500578480),(1580,93091014645392451370721300),(1581,17282053251296826546201529867038933014),(1582,136352327770232),(1583,16913006713),(1585,9076816013242291151026),(1586,9150589481488032718968),(1587,1080947483116707881),(1588,8855391997672062066729),(1589,981897982156210240),(1590,564546601449133748857527148566),(1591,16912678977),(1592,16107372609),(1593,138548666572865),(1594,103367511432038389325045782),(1595,16912769145),(1596,131953475919924),(1597,8892375604550803497161),(1598,138550545686580),(1599,1139516821281816738),(1600,9076870068535266418886),(1601,7969952822021810364549),(1603,8855301925678172479529),(1604,1080973869852729385),(1605,9297978755151536250903),(1606,1130533264211607716),(1608,93696104699460626541625351),(1611,7969961827575153287318),(1612,1135043453593198689),(1613,93091568137790504300855325),(1614,8523395679932775022793),(1616,13134604256868827963428),(1618,7261870196598804012851694345314342),(1619,9187564039927510933664),(1620,93696104699460627078701094),(1621,136904500060260),(1622,108203214755541699262603271),(1623,8892402627796626940069),(1624,138555176591484),(1625,131954281259072),(1626,13872496542763149099091),(1627,11437512804885938495510),(1628,107598678076773038438522948),(1629,107602773289988398068310052),(1630,108312969494662),(1631,76473450488747290592059524),(1632,10920940888539839766533),(1633,16107962433),(1634,584377824689863841435209760933),(1637,13134604256868827963460),(1638,1008926177124515936),(1639,8892371093253319286929),(1640,65894390187793823386845316),(1642,1139547058992291960),(1643,136352327729249),(1644,16644571233),(1645,1139547060267761784),(1646,9335169481423849259080),(1647,1040453574143418569),(1648,999917878961037335),(1649,72846304000439192561197192),(1650,9150670547930928717944),(1651,68916741670855888258367620),(1652,119860593524888),(1653,76473782548131927001776290),(1654,139102046625944),(1655,564566552341255224669725327508),(1656,105565330874422),(1657,2941239),(1658,933442456991607486040481513494),(1660,31133566412661804285370376),(1661,16107700321),(1662,1085473625552068770),(1663,16913399905),(1664,108202698242201285109932073),(1665,1080983771162443888),(1666,70125667467949770584162437),(1667,574473094970082794893887996036),(1668,609136625549358428175966994566),(1669,8560262142083443769477),(1670,138551350796352),(1671,574473094970082798742581878982),(1672,7969952822025031950483),(1673,1396198901773951014),(1674,767589927709886204974876516390),(1675,16913490106),(1676,1013429776953188487),(1677,8302034750497363517593),(1678,16107700349),(1679,93696104915636158038458375),(1680,8302007724501753921695),(1682,131952670613544),(1683,138549740380200),(1684,136350716665896),(1685,105564391579688),(1687,138549739921448),(1688,15827828879534317928468),(1689,8892375604549595537584),(1690,74357129233564152391721113),(1691,123156577591336),(1692,63778253305456582278062212),(1693,4990042280206309504225034221305990),(1695,11474419814281224454232),(1697,8892375604550803300525),(1698,8855193826645483528232),(1700,999917878961954963),(1702,1121526065091354820),(1703,9076770979996407218326),(1704,15033958525),(1705,1085498367919128657),(1708,8892393620598513279152),(1709,8892407130297883828398),(1710,12544240882069075992596),(1711,136905305366653),(1712,8892344075504382976160),(1713,9187541525228378857685),(1714,3088695),(1717,1121531562515169481),(1718,9076798002144061571207),(1720,76473265962750964663812252),(1722,93091568209844249846685716),(1725,74356907868128918665355417),(1726,4503229787095005882048728666259588),(1727,881448370657337264749968695332),(1728,136355548954721),(1730,864795044384989340),(1731,11363577191111095369757),(1732,72846304040972138493558980),(1733,2454458795566764278168141884104724),(1737,72846082459332233862955144),(1738,4990062091780815668180820811907206),(1739,2150190453584401461496005454520324),(1740,574474002033395896488501248134),(1741,8302034751047723122833),(1742,2924853),(1743,255044061096568090691153240095),(1744,9076770979996205965462),(1745,9076870068535266394151),(1747,13909376486572957155350),(1749,136905372786904),(1750,136904701681880),(1751,1008926177124515953),(1755,139105000063037),(1757,102761941677043808547020837),(1758,1035941177416278159),(1761,9187491977934352736390),(1764,9187491980683265704089),(1768,74357498236005667501957255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687892 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cac0578cc302ad 0xe0c298832b13ee 0x293a057c0e9033a 0x2bc17385310a66) (w 0x14c411840af81d2 0x242a057c0af1512 0x32dc41e40e9901e 0x1dbc4ba86891046)) (q (w 0x368c17d415787be 0x5dc41e86ef0bca 0x166c2f0868919d2 0x1cd4179876f0b16) (w 0x187c0bb8ce8833b 0xbec0f8859b0bc2 0xf7c17987df0dde 0xbc40e789751046))) (q (q (w 0x67437e87010eae 0x36ac39a89751046 0x244c48d83df0cb2 0x1f7a0bbc0c90716) (w 0x67637782cb103e 0x17942038b110fbd 0xbec0f8867f0202 0x219c4148855033a)) (q (w 0xf7c3228bbf10d6 0x2e540cec6b304d6 0x40c08787b102ee 0x1439983b309b6) (w 0x1cd4001839505e6 0x246c322891f0cb2 0x244c47f80cd01a6 0xcac2cf89050716)))) (q (q (q (w 0xbe461a851682ef 0x55c411886f0dfa 0x55e39984db12ea 0x136c42287b10339) (w 0x2e5417980050e66 0x34c066817702ae 0x247c48d88ff0c8a 0xc1ca89050cb2)) (q (w 0xcac1c589130e6a 0x1e344a441578b3e 0xc0ab8c7082ef 0x43463641578656) (w 0x244c0ab89010b7e 0xcac48387330716 0x73c3448c0882af 0x1bec37a82f10ede))) (q (q (w 0x69c47182a30676 0xea42c58ce91a42 0x67633787470dea 0x16fc08681f71671) (w 0x67463841f78e66 0x244c57081f71202 0x18bc2f381fb0486 0x55c48d891d0e32)) (q (w 0xcac48280e9120e 0x175401980c909b6 0x3a60228003015e 0x55e0fd863b18b5) (w 0x8c62f683431225 0x166c2ef8ab919d1 0x17fc37b87470b16 0x5243318b9505da))))) (q (q (q (q (w 0x8c42198c710d22 0xc05784f3120a 0x11419580e9008a 0x3a63c6887a808b) (w 0xb9e534810f05fd 0xcee4e680d51261 0xd0e49c80d513a9 0xe0e4ef80d51285)) (q (w 0x18bc2f389ef0079 0xf60fd873309e6 0xea64ee80d51281 0xf964e780d51265) (w 0xcec3378331007a 0xea412a8383063e 0x1e344f789e4807b 0x251417344398e66))) (q (q (w 0x33c06b82c508b6 0x1ccc27b853301aa 0xc0a173c62f03f6 0x18842df810d073e) (w 0x2cfc5198ab512a6 0x7ec01e843905ce 0xc7c19d852f0baa 0x14cc1a182550706)) (q (w 0x354571403d8752 0x1f342cf803d125e 0xf602280af0066 0x43436686a711b1) (w 0x17d448086890b7e 0x222c267866f033a 0xe543c6822f1246 0x243448284f509ee)))) (q (q (q (w 0x179c06482db042e 0x14bc189890b03f6 0x244c1c5891d0c5e 0xcac483891b0a66) (w 0xcc02280af007a 0x264c06a8176807b 0x1a3419881e707ca 0x14cc2cf82330686)) (q (w 0x114057803d0066 0x85c118890c82ef 0xf40bb832b05b6 0xf605780450a66) (w 0x2bc019885913cd 0x167c0574045807a 0xa8c05483b882ef 0x27447d8073031e))) (q (q (w 0x176435884af0126 0xe544a5840719b6 0x20d41888a030006 0x25d442987770f96) (w 0x272432284db008a 0x175456f8a9507be 0xcc0bb8925015e 0xa0c1d54093807a)) (q (w 0x23ec66d809d1b26 0x2d5421d85af00e6 0x21bc09c812f0126 0xecc26d897510a6) (w 0xf7c4e486450006 0x280c54a85d515be 0x249405781a30622 0x2a7a049c03d008a)))))) (q (q (q (q (q (w 0x2b7c4e480930486 0x2a5449280af0baa 0x4340ec4093807a 0x2a64b385bf10da) (w 0x2bc2ea8adf0126 0x1cac4928045152a 0xdac1dc4093807a 0x21d43d5883b100e)) (q (w 0xb2c28a81f903e6 0x280c33d810d03ee 0x16fc0c383990622 0x296c66e834712ce) (w 0x2a9c05785d509b6 0x249402289c91486 0x5dc4a580cd01a6 0xf439580030066))) (q (q (w 0x3b443b41398126 0x2a40d1859b19b6 0x2a5405780930272 0xf43958925008a) (w 0x24e01e800316ae 0x1f8c419884702e1 0x2a60c388271576 0x2ce40fd8277153d)) (q (w 0x296c4e483470152 0xe7c08682f30b7e 0x33744b380a983b2 0x2d5c1918a1d0baa) (w 0x14bc2998323143a 0x249402280af0126 0xcc01e81771296 0x4e601e89248127)))) (q (q (q (w 0x21c441487d91949 0x1c45bd417790ea 0x16dc2dc86dd0db2 0x204c3a681770c22) (w 0x280c1ca81fb1126 0x252c31d840d0622 0x1c142cf8a9f10ca 0xcc26d84f30076)) (q (w 0x24c4e48a43154e 0x337429980030866 0x4e401e80af0baa 0x2abc29983448077) (w 0x2bc2ea8cdd0076 0x2b7c054403b807a 0x2a62cf894b0baa 0xc4450181fb03ed))) (q (q (w 0x2a42198705153e 0x2bc01984db09e6 0x259c09c80931392 0xc022803d0076) (w 0x63e01e800316ae 0x2a45ca808d1439 0x66c26786cd050a 0x2bc01986910cca)) (q (w 0x259c09c8093134e 0x14cc52d80450076 0x287201dc03d031e 0xec557878d0646) (w 0xee01e8139008a 0xcc119859f067d 0xf42cf8074807b 0xec19980330466))))) (q (q (q (q (w 0x2b401ec03b0652 0x11601e803310b2 0x1d643a882910d1 0x11601e804513cd) (w 0xec1088aef1249 0x2c3a022c045007a 0x2a24108803310b2 0xf402289250a62)) (q (w 0x24444db40338076 0x26f431c8a808077 0x14d43c48002807b 0x19044df40038066) (w 0x236a01dc9110076 0x25b2022cc891a8a 0x11fc1ff40938296 0x331414940a98882))) (q (q (w 0x2c4c54040ad8bd6 0x246c315891c815f 0x265431589988273 0x8400b83d88297) (w 0x2f8c311418f803a 0x7344d388790ffe 0x7c00a801b0392 0x2b6c3a3419d8cb6)) (q (w 0x167c49d41d9924a 0x85e2d2893e83ef 0x2982118cb271369 0x4d212aca6d0716) (w 0x4d62f58dab0d22 0x36ac3488d630add 0x9dc602814284ef 0x50e32987350d22)))) (q (q (q (w 0x1cd432f8b8704a9 0xa0e2cb8a8884ef 0x28ea118c6430461 0x2df2173c58b0b36) (w 0x2ca181c5eb0caa 0x27604e817f093a 0x2ce2c785a112f9 0x202a0fbc59703ed)) (q (w 0x35d219fc36106da 0x197c5c343458e36 0xdae13b8a4e868f 0x33a21a3c735068d) (w 0xa8c11043838b36 0x7401083d28753 0xeae1fd83f708e2 0x2e4452c863f14a1))) (q (q (w 0x1ae25d806a87cb 0xfde1ce81f31741 0x10e607080ef1169 0x11761538073043d) (w 0x17da087c10f1921 0x1a243488a7f03ae 0x32c06887b088fb 0x299c0fb84bb867e)) (q (w 0x7de1b381f689a3 0x12227ac2c5146d 0x143412d40499b56 0x2cc672825b8836) (w 0x84418b84f78b1e 0x296c50e82ab0aea 0x1e2c0248925155e 0x14dc29c852f0f1e))))))) (q (q (q (q (q (q (w 0xaae5a5827a8093 0x8ba23bc4770165 0x28dc59383370ee6 0x7ec162862f0bce) (w 0x33f423b8c7e845f 0x19944d3808d06f2 0x43c25d8344866f 0x227441487bf07ee)) (q (w 0x16944a5836104f6 0xb141c6822f049e 0x1f1223bcaa71406 0xf0e63f876d0786) (w 0xcdc54a831708ed 0x6343c78a1d0aea 0x2a7c29b8a5b124a 0x360402488650a72))) (q (q (w 0xcc450d44778a72 0x14363c584ff9246 0x143e2ea8cc308ee 0x2254344888b04d9) (w 0xd841ae827b0ede 0x1c6c0eb822f06da 0x28544f58a131266 0xaaa298c3310b4a)) (q (w 0x1a2447f826d06c2 0x93c1ae876f0b4a 0x242c38d838d045e 0x24744868b7f0e16) (w 0x1c7c37b86f50a62 0x1e3c1088b870e72 0x2e1c59b821103ce 0x14e428786bd0cde)))) (q (q (q (w 0x12623b804905b6 0x1244898331179d 0xd22024c53708ee 0x1a441f88665126a) (w 0x279c1918cd6845f 0x12429c82ab924a 0x143e19887a688ef 0xcac4ea45318f1e)) (q (w 0x14c62988bb88a73 0x138a024c04908ee 0x1afc604447781a2 0x179c0eb871b048e) (w 0x16e63c38d808adf 0x1f641a280d10569 0x208c4128b270f6e 0x1edc01845f5858a))) (q (q (w 0x344271883f1036 0x17d4087882d0f52 0xb140eb862f0bce 0x16944a5403183f6) (w 0x17de24e86d289c7 0x175a310c7d112d9 0x2a52312c76d1aa6 0x193e2fa8a5b066e)) (q (w 0x169454a85f51295 0x22bc3dc8a5b066e 0xcb4086839f1392 0x16e40248967124a) (w 0xbfa33dca9f0b62 0x7ec16287b90c9e 0x12740bf464f9392 0x1db435a80a30da6))))) (q (q (q (q (w 0x193c081867d8166 0x33f449281a1065a 0xde463f894b0746 0x269c3958387070a) (w 0xcb4492464f8b62 0xce616d83388d1f 0xe3454a46bf85e6 0x1b264d382910e92)) (q (w 0xcdc52d863b126d 0x17d43ec8ba9152a 0xe3c4578825104e 0x16944a586c9078e) (w 0x27240fd86bf0342 0x12433d864f0d1e 0xcde54f85b10b72 0xcde19b837d1405))) (q (q (w 0x2b0c41388810c49 0x280a312c5b1073e 0x2494312864f862e 0xe1c4a589670312) (w 0x31fc359837919fa 0x5540be4625934e 0x28c3698113093a 0x163c059876d0cfa)) (q (w 0x1a4432880ac8147 0x24940d080a2815b 0x33f435986250746 0xe1c1c2837918fe) (w 0x3445b440a3934e 0x1abc45487a90f7a 0x134374877b04fa 0x5d428985150932)))) (q (q (q (w 0x2c9c3f18ba911ba 0x209c414813f0282 0x43456181211046 0x193c026c2c5073e) (w 0x62434789c9124a 0x1af44b385a51296 0x16c45538a430e56 0x2846ca41138c0e)) (q (w 0x1bd437e849d0936 0xe9434c876f0da6 0xc5c0d083c70746 0x1fec2eb413f8d62) (w 0x12e403981558442 0x1b2c27b8a5b0c8a 0x2a540c8876f03ae 0x33f43a488fb0eb2))) (q (q (w 0x2cc09f82910576 0x1a3c4e48925062e 0x28c08985a51296 0x1244d385b1066e) (w 0x28e66c87870b72 0x2b6418b8d9f1405 0x16c44e489250006 0x44e4b38925065a)) (q (w 0x1362d881890099 0x2a9c52186bd09c6 0x2b4c4b381130c9e 0x44e492872b0766) (w 0xe8c67e812f0cf9 0x6841c2837918fe 0x24da0bac9a70226 0x22bc0bb88250fb2)))))) (q (q (q (q (q (w 0x1b240fd83c7071e 0x5f62d8840d0c76 0x1cc0eb864502a9 0x23ec54a81910972) (w 0x4fc14882bb0e92 0x252c059817d153e 0x272450181750b4a 0x6841968ad9062e)) (q (w 0x16c44d3872b0006 0x16e43c389250226 0x28e66c80a30092 0x22f44148519157d) (w 0x44e3928745118e 0x4fe0a28cf50e89 0x28c0a2c7870555 0x27ac1b389308147))) (q (q (w 0x24743dc891282ab 0x242c4838901021a 0x5f6086890082eb 0xd1213ec5f51671) (w 0x224440087bf1982 0x18bc0eb811704da 0x45e0fd82c50e36 0x7ec480827d11fd)) (q (w 0x13447f427d9236 0x14399891f1202 0x1694483827d05e6 0x2e1a026c05f0d7a) (w 0x50c0ba427d8cde 0x198c0f38b870632 0xcc42858bc7009a 0xaa403787aa809b)))) (q (q (q (w 0xfdc128839b100e 0x2e8410e882d021e 0xe3431785f5022e 0xb1439981fb12ca) (w 0x1be0eb82f3000a 0x17a444686891975 0xb8c359881b0d9e 0x1c6c1ae8c7f077e)) (q (w 0x260443e41438cb2 0x12e42f485d70bca 0x33a447186b10322 0x1a641d1858f034a) (w 0x196448286890d2e 0x1bf43d68ce882eb 0x5d43b7858f0b42 0x1cd40ec86450286))) (q (q (w 0x75c037891d0cb2 0x23fc48d85b10e36 0x1d040018905123e 0x241c16283b30d7a) (w 0x5a0a1c05f0b4a 0x7b436b86cf093e 0x1bf46238385077e 0x1d1c28285fd0c0a)) (q (w 0x198c0f3858f0b42 0x50c02641758d22 0x28a026c1750662 0x12402689090662) (w 0x30c451b40498146 0x284a026c2c5022e 0x1e3c50a41438f1e 0x22bc1db8a3682eb))))) (q (q (q (q (w 0x64616288290f7e 0x1e3c03785a51265 0xc7c67881170cf2 0x79c3a341a58146) (w 0x5d40d281430cc6 0x1af405185631b56 0x1245b8804917ba 0x17f2024c04917a6)) (q (w 0xcbc5b841438a0a 0x28c02481758666 0x36ac3488d628093 0x45c361856e834b) (w 0x1bb403841d983f6 0x28a038c61905fe 0x17540248cc30a1a 0x1e3c19287548093))) (q (q (w 0x2462024c0490146 0xb143e440a3862e 0x1bc3e4425185c6 0x29fc54183b31502) (w 0x12ea155c9db137a 0xb141fb8b1f021e 0x11f436643378e56 0x112425f865b0bca)) (q (w 0x27dc18b873d0ae6 0x94415586b1066e 0x22fc41487bf1116 0x142c2978745118e) (w 0x2a0c516872b0d7a 0x75c544871104a6 0xaae4de89db14fe 0x20a43df833704a1)))) (q (q (q (w 0x9463888a83145a 0x293c25f865b04b5 0x94446387450a76 0xc5c4fb806f1502) (w 0x2a0c39583b30d7a 0x24644de81d70e22 0x168449f8ccd0556 0x29fc12985a50b1e)) (q (w 0x165c02489db1512 0x96e0ad834484a7 0x1d12155cd9d05c1 0x14ec20680730d0a) (w 0x12fc2628a4f11ea 0x333435a86d30962 0x2a0401e858f0b42 0x1a4405683bf18fe))) (q (q (w 0x276c38889bd1322 0xf1c04d8a80866f 0x28240e78aeb0526 0x20a418b89f704a2) (w 0x19343a288c71232 0xcdc13187490a76 0x26442f6872b0d7a 0x1a442d2893f137a)) (q (w 0x9464ed8a890e22 0x1f12131c4a90da5 0xcde1bc8c7f19fa 0x124129859704a1) (w 0x1245af8a8884a3 0x3152128c59704a2 0xc8c48c425383f6 0x2a2412887891422)))))))) (q (q (q (q (q (q (q (w 0xe7c08942518092 0x942089c10d0b7e 0xcb448c42518b2e 0x9461288049070b) (w 0x2d7a1d2c4bf08a5 0x9460248a8904a2 0xede2c785a11999 0xefe15c858318fd)) (q (w 0x2ef2128c59704a1 0x2a2223ec6110dda 0x944024849996a2 0x12c63c48b5284a3) (w 0x3da25cc7851345 0x165c12844e38176 0x13de18c89f684a3 0x6460c8889d04a5))) (q (q (w 0xcac6d589db1502 0x1244de82510ac6 0x143602489188a0b 0x26f44ed80311501) (w 0x158c199832b1b56 0x1ccc47088df145a 0x1e8c27b8a7f1232 0x9443a0875f1422)) (q (w 0x1412018c6bd0092 0x12448c82510666 0x27dc18f891889ef 0x94401884f70a0b) (w 0x1242d2893f14fe 0x13de19889188063 0x2842289c04904a2 0xc428985159986)))) (q (q (q (w 0x2462018c049149e 0x158e33181e706fe 0xc42b1832b1231 0x2462018c04904a2) (w 0x94401885638666 0x144c50840318092 0xc60188cc30092 0x1bd45088bd90099)) (q (w 0x764543827d0662 0x26f44fb89db03f6 0x2464199831f0656 0x9dc540872f14fe) (w 0xc12887410062 0xcbc50842778092 0x1a7c17781ed1986 0x17f41a480410d22))) (q (q (w 0x1bdc37c8ad50a27 0x9dc1f88669170e 0x94402480310abe 0x26f4199850c8063) (w 0xc412880490c8a 0x2a040d28a8684ef 0x158c4de863b0c96 0x944024827714fe)) (q (w 0x2d8448c41a58062 0x2df213bc7410c5e 0x9dc53f83f10a26 0x2e1c54086f70df2) (w 0x694527836b0abe 0x12400180310c52 0x95a018c2510e82 0x1f6446040498332))))) (q (q (q (q (w 0x94623883d6834b 0x1bac52c863514a5 0x26dc31989c084ef 0x24321b5c277138e) (w 0x165c018450d98e2 0x144e19889148063 0xc3c3856394da 0xc0188a610062)) (q (w 0xc0188a6117ca 0xb8c08784d08adf 0x75c1fb82c5163e 0xb8e3928003144a) (w 0xb9c26085c90bc5 0xb8c4eb83230ae2 0x26e4089895b0352 0x1d1446387bf1052))) (q (q (w 0x1c943208a2b0ade 0x298c2858a6d144e 0xb8e01880031496 0x13464f983171229) (w 0xb8e018800305c6 0xb8c2b8c7891419 0xb8e018800314da 0xb8c2b9c78514d5)) (q (w 0xb8e018800314da 0x1e24506832d1229 0x29b417180030062 0x144a171c0030062) (w 0x29922c1c0310006 0x26e416d81910822 0xc40018a0d05e6 0x28343c68a6b16ea)))) (q (q (q (w 0xb8c5318a4b0b06 0x6462b780310006 0x10464f9831f1229 0xb8c00180310322) (w 0x160e3c68a6a8323 0xc42d8c3331229 0x64617181910006 0x22f45a48c29162d)) (q (w 0x103432687250de6 0xc8c4eb42e383f6 0x142c513891505c6 0xc400189b91496) (w 0x64445c8a6509a2 0x15cc001803114da 0x15c4018800314da 0xb8e001803114da))) (q (q (w 0x144e01880030a26 0x79c3a385691229 0x1b5c3668285172a 0x198c0a482e70982) (w 0x15bc0c889890d22 0x160c018800305c6 0xc0188513141a 0x1b5c26082e685c7)) (q (w 0x15cc34886670572 0xb8c2b781910006 0xc400185710062 0x144e2d88a6c8323) (w 0xc400182e30322 0x20040fd86808323 0x76631f81d885c7 0x1bc17381db14c9)))))) (q (q (q (q (q (w 0x299c48a859f1276 0x1af41d9856f0322 0xc4dc8a6305e6 0xc8c48a406f8062) (w 0xc4001806f13ae 0x1be018800309a2 0x2340cd82af18fd 0xc44c4806f03b7)) (q (w 0x15cc2b781910006 0xc2b180310006 0xc42b8806f8062 0x12b402644d18006) (w 0x1d1c37a8b75009b 0x29943c6839517ea 0x134453682550aca 0x26e42ea81910866))) (q (q (w 0x298c0378a0d0ade 0x2fd212ac0030062 0x159439c87470f1a 0x9544f984d114da) (w 0x28342b781910866 0x956018800300de 0x1e34535898f03cd 0x19a434686f50dee)) (q (w 0x283412a878914da 0x644018800300de 0x6dc17a406f8ade 0xbd61cd880a84ab) (w 0x1e1453582551229 0x15bc0378789141a 0x144c00180310322 0xc603780310006)))) (q (q (q (w 0x1be0eb8ca105c5 0x15a0c8c0730751 0xf643f540578cb6 0x7400b83ab0042) (w 0x4fa171c5a10b1e 0x15841a4413f83f6 0x4fe354813e8753 0x113a232c10908c9)) (q (w 0x2df2227c66d07e2 0x11fc2fe44d18cda 0x5c1eb45138906 0x115402c844a8ac7) (w 0x15c62658ce88adf 0x15ce25f84c9002d 0x2d2446782f70c2d 0x160e08e879485ef))) (q (q (w 0xf7c41f86f11255 0x21322d8c1d70c8a 0x175e00e80170042 0x18663c48317142d) (w 0x1c1c2508c0102fd 0x154458487d30346 0x27f2250c11d0e7e 0x27f418f8aa70c32)) (q (w 0x18961ef8cca8c33 0x175a319c6b11901 0x247a2ebc58b0b36 0x136429646198c32) (w 0x19e65c284fc8cdb 0x117c26486bb195d 0x7cc54d467b8472 0x2a5c1e88a5c8cfb))))) (q (q (q (q (w 0x10ba340ca8b14de 0x1a1629385290b9a 0x187c30e80650419 0xb9440c87648d1f) (w 0x1afe1b8871701aa 0x1e0c50e80b902c9 0x259c0198ab30a66 0x1c5428140339406)) (q (w 0x7541f08b2e82cb 0x17ee31f85fa8a07 0x29e2361c6f71725 0x1e1453c46c98f1a) (w 0x1b663c48a0e8d97 0x21a236ec5411225 0x1ba650182c506ca 0x283a375c03114bd))) (q (q (w 0x73438447018062 0xc4ec47058396 0xc44c6470b93ae 0x1ce620c85228e4b) (w 0x32e23aac5971229 0x1294369477787be 0x1e9e00189168f47 0x153439c47a98eaa)) (q (w 0x9ac04547398b8a 0xf5a3d6c35d18fe 0x1ce40928d491a16 0x1cfc2a684bd0832) (w 0xc6449247b98b8a 0x241c6c5891a8f7b 0x1b7438789090466 0xc543aa830d0076)))) (q (q (q (w 0x24223e4c59f0f7a 0x32d427e47cb861a 0x1fe43db8afb1186 0x1e1452c47d18e1e) (w 0x11445c896e8fab 0x184c45c891c808b 0x87c14b82711246 0x200c036833f03ea)) (q (w 0x1bb426e83cf05ca 0x13ec27e83dd0de2 0x1efc57d8b4903aa 0x231c45f88bd0e26) (w 0x23fc39084910e8a 0x634483891319d2 0x13cc02287d10e1e 0x167c11987cb0dba))) (q (q (w 0x162c3e4830d0b36 0x1ef418a82f30c32 0x153405840458eaa 0xf4c6688d888163) (w 0x8400b8d03037a 0x166c0fac54d003a 0x1ee423c86490c72 0xc542c586290126)) (q (w 0x24e3d480450f7a 0xd140338d970439 0xf6c3df844d16d2 0x9b43fc85011122) (w 0x247434482311176 0x310c1e1865b0ede 0x24140c6870f03ae 0x246c3328c428463))))))) (q (q (q (q (q (q (w 0x9411989090462 0x13641eb830d11fe 0x4946a4859f0dfe 0x106439c80b10f72) (w 0x166c67485c5097a 0x15340498905120e 0x1ea439f87bd008a 0xbcc3aa8619062a)) (q (w 0x190c53940258b16 0x35ea022c9bb14f6 0xc51d40938e7e 0xc5c012412594ee) (w 0x148c3818626804b 0x35945d042318e76 0x9c62a087d484db 0x4fa14bc1d7121d))) (q (q (w 0x74217413f84e2 0xe7c3fe43158936 0xb145b681fb118e 0x1dc39085410de6) (w 0xb0400b824d037a 0x162c2cd8cdb1352 0x9c4379433f8206 0x2abc22e88fa8787)) (q (w 0x212222ec36b0786 0x22f422e8a5b04e2 0xbfc4128abb0f6e 0xb141b5873103f6) (w 0xf0c1cf898684e3 0x2a7c52989630e42 0x2b4a138c2c504e2 0x280a138c2711a4a)))) (q (q (q (w 0x4fa138c271154a 0x279c4f289df0e42 0xdac13889cd135a 0x941d9833f184a) (w 0x149408c81030662 0x162c0db85e3062a 0x173a09fc5510b36 0x7ec1628c6905d2)) (q (w 0x27cc3908c2500e6 0x26e447989d714ca 0x4fc53682e71496 0x178c18a85250206) (w 0x166c2a881b7004a 0x2bb2138c3310b16 0x8400b833f0112 0x9c42e282e7003a))) (q (q (w 0x166c2a881b7004a 0x9c6198858b0b3e 0x40c5b688291749 0xb144248aed118e) (w 0x150439380890c9a 0x8400b824d00ee 0x336c4d482c1003a 0x15440db802505ce)) (q (w 0xcc42c5859f0b36 0x21242a0834285d3 0x2aec59388bd0d42 0xb1439382ff1046) (w 0xb943ed87ac8687 0x23ec4b380d5030a 0xb141a18aa71296 0x87a1a1c71d06ba))))) (q (q (q (q (w 0x150403982a70fa2 0x26bc4768a010676 0xbe2153ca0313e2 0xe7c38785411a7e) (w 0x279c4ea89530e42 0xa9e00282a70686 0x1c9c1cf807317ed 0x275c4f9895b18d2)) (q (w 0x29b452589b911e6 0x1843148287054e 0x46c1188d0903e2 0x127c38181030232) (w 0x10942f185230a4a 0xba42488c250b8a 0x167c19882710e76 0x1862a881b7004a))) (q (q (w 0x35f4291873b067d 0x8423883d507ae 0x130c2ed8b9b003a 0x9c62c5859b0aa2) (w 0x7e408283611579 0x7445d082fd0d42 0x20a43df81d503ae 0xe7c42488c70e26)) (q (w 0x256432682c501aa 0x1dc21e87210a82 0x740108017049a 0x171466d85d70582) (w 0x9400285e31132 0x166c1988551036e 0x4fa143c58b0b3e 0x11c424d849f0462)))) (q (q (q (w 0x176c13880610392 0x13cc1988551004a 0x26a209fc58b0b36 0x4fc2f182870b8a) (w 0x18209fc551036e 0xb9c4c485c51b36 0x4fc2a881b70b2e 0x4fe2e28d9a80c3)) (q (w 0x186196832300c1 0x162c2cd878512f9 0xcc40db80610162 0x2c42c5859b1a06) (w 0x2e82138c1b700c2 0x25640a385f5073e 0x171c191898303f6 0x2aa40fa843d049a))) (q (q (w 0x1af42cf825514ae 0x334439383d304e2 0x844be801d00ee 0x166c0588471002e) (w 0x6dc198858b00c2 0x51e4588061804a 0x19940facc431249 0x11342298405049b)) (q (w 0x1ce42cb8a2f0e6e 0x51c68c801d0b8a 0x15342c5806119a2 0x14ac0d48126828f) (w 0x9c600d84710162 0x114c20286690499 0x742e28a2f089a 0x51c27283d71a32)))))) (q (q (q (q (q (w 0x184012827119a2 0xab20a3c54d0b16 0x166c0a3424d8dea 0x9c60088126828f) (w 0xc456b4287828e 0x14a42c085d0854f 0x8944f642ad8a4a 0x142112c3a70246)) (q (w 0x1c1c291405186de 0x1e0c43d42e78df6 0xcee3c4887a85d3 0xcfe4fa800313e5) (w 0x8821a1c6530c01 0xdae1518073106e 0xdbe27085b70c21 0xe9e0e481cd0c45))) (q (q (w 0xf0e4c6873b083e 0x1d8221ec03113b1 0x51c4d5445d8cc6 0x1e243be899112f2) (w 0x51e00a801f0f0e 0xba224fc7831355 0xba600d8015003e 0x1162270c78d1345)) (q (w 0xc7c45145d78cd2 0x184e00d8015003e 0x12b61ca84ad1711 0x21e42fa85a51259) (w 0x22b442f89ef115e 0x138422c8dab0cc6 0xcac45b833310b6 0x1cb41ca82e91356)))) (q (q (q (w 0x7c43d85570c26 0x94a174c01b002a 0x9ea129c8af19e6 0x209414d835f0fb2) (w 0x75c457838d095a 0x7c38d833310b6 0x184c1ca801b002a 0x6c19588b710f6)) (q (w 0x67213dc01f002a 0x6764cc89a70e6a 0x10b40ce8003093d 0x1964311861f0d62) (w 0x72413d89990e6a 0xba44c6887b039a 0x7c00a801b134e 0x17fc348849e833b))) (q (q (w 0x71c0ce89950cc6 0x6c4d3887b039a 0x3a20cec01f002a 0x268c00f80150036) (w 0xa4a0cec905033a 0x6c06d427b8d22 0xcea06dc1cd0392 0x67400f801b002a)) (q (w 0x18dc5be8984833b 0xa6e0e681c70c52 0x7340e386910c05 0xd7e067868685d3) (w 0x3fa24fc4df09f9 0x29c217819f02d2 0x5fc0bd8525094e 0x5400f85510b8e))))) (q (q (q (q (w 0x269a053c23f0036 0x26443c380ff8662 0xb6c303838f014e 0x221c0ce894f0342) (w 0x54563801b003e 0x25b2053c4f3120a 0x29c4578169865a 0x672053c19d120a)) (q (w 0x24120cfc905065a 0x12b60ce823f8662 0x269a270c6390e89 0x216c2708613895a) (w 0x29c55d88bd033e 0x6c00f87310e3a 0xa6c0a540a7802a 0x1734238414b8c0e))) (q (q (w 0x19945be429b8b96 0x5fa30cc1cd038e 0x10bc2908627894e 0x1aa444286190d0a) (w 0x5400f84071192 0x148627286070036 0xa6c1d5848b0c05 0x148429285cb0b9a)) (q (w 0xcb442d88af071e 0x152c0d081cd038e 0x6741988a450296 0x6c00f8015120a) (w 0x217c03781688537 0x20a44458b490536 0x1d1446388bf117a 0xcc4522814b0e62)))) (q (q (q (w 0x7c00a8905033a 0xcc452287110036 0x221c56380a710f2 0x241400d8015003e) (w 0x8a037c94f033a 0x1e4c4c840a782ce 0x32406e80a682cf 0x29e00d8015003e)) (q (w 0x1442e7884305e9 0x4ec42d8067115e 0x1e4c4c8855d065a 0x1a8406580d10f62) (w 0x5400f802306e2 0x6844ce897f0036 0x2d244008829033a 0x231c3df80a7117a))) (q (q (w 0x26ac398814b0e8a 0x8e48282c509e6 0x11bc011859902cd 0x1d1445e85191692) (w 0x1cc4018814b1356 0x67448280ff129e 0x241438880fe8047 0x8e01180a7833a)) (q (w 0x52c3a281fb1b4d 0xcc41968a4510b6 0x241400d8015003e 0x8c0818731033a) (w 0x8e03782c5014e 0x67400786390c41 0x1bc011898901fe 0x2612011c19d120a))))))))) (q (q (q (q (q (q (q (q (w 0xe7c457406f828e 0x13844638829014f 0x674482832d10b6 0x291438880230e62) (w 0x6c00f8015095a 0x26442a1806e8047 0x7c018888700c2 0x674482801b002a)) (q (w 0x126c217406f98ee 0x184c037802281bb 0x8c18b88a28047 0x241400d8015003e) (w 0xc8c4b84023833a 0x8e482819d0046 0x301a037c7871489 0x1d7207fc1cd038e))) (q (q (w 0x1cdc0b9870508d2 0x206a0a3c4e5048a 0x52e16288150592 0x1d720b3c73103b1) (w 0x1c1412281470b82 0x22620a3c73709ca 0x8fc07441698352 0x3a600d8015003e)) (q (w 0x3a452286bd0971 0x3a600d801f002a 0x5ce39b854f0a45 0x7662a88119168d) (w 0x1ae211fc7851489 0x916311861d0516 0x94145c77f1105 0x1e34635878b199a)))) (q (q (q (w 0x3a4230846d08ce 0x14a419881268537 0xf540b9854f0b8e 0x119c3c68c6b07ae) (w 0x1cdc074846108da 0x11b42338daf0536 0x8fe11f80e908c2 0x8fc53b80310515)) (q (w 0x3a4236846108ce 0xa6e2e28d6c8517 0x2aca164c5c11ad9 0xa5217ac0030e2a) (w 0x2aca237ca1d0062 0xc451844b98062 0x173e07785088a43 0x13e20b2c37102c9))) (q (q (w 0x1c6457d888b0d06 0x188621286328c27 0x255a319c1fb17cd 0x1a4c2fe464987e2) (w 0x192632483488d07 0x1c2342c5cb11e1 0x1a1e39981fb081a 0x1c1625284a90a49)) (q (w 0x1d8639d84251831 0xbfa3d4c4e91a21 0x1eb616281fb0bea 0xd0a3dcc5c111e1) (w 0x107c6c443438bd6 0x173e1f985ce8f7b 0x179c41581fb169d 0xf8c0a547c98c5e))))) (q (q (q (q (w 0x1cc41628a370f92 0x154c337845887c7 0x1f64614851a8f93 0x7ec31d88c102ee) (w 0x4342df872b1396 0x1a6c5e147cb881a 0x1a4c33386d68d37 0x1f5608a85288fa3)) (q (w 0x1f6e22f84690b55 0x1f7e6688419002d 0x198c4f2878d08f5 0xcc43c189ce8fc3) (w 0x1f9c01889e88fcf 0x1f843a3873713b2 0x4ac29547e18ad2 0x33e44ef47e78162))) (q (q (w 0xa8c0398407084a 0x6d409588eb0a4a 0x30944c947eb8b8a 0x1c2c3f389d50fd6) (w 0x273458785971352 0x1d044f4831f08f6 0x1e0c3f089dd0ad2 0x2aec689447b8a1e)) (q (w 0x87c20387f70a4a 0x4407b450f99f2 0x138e2718ce68e17 0x1f86484833117a5) (w 0x178a3f5cc251351 0x171414d817301ba 0x242206ec54f0e6e 0x5ce3f089db08f6)))) (q (q (q (w 0x11ee22584851a1d 0x1f8639f812317f9 0x1fee36682af0d75 0x19f23fec377078d) (w 0x198c3a342cb8596 0x1fee3fd86d69007 0x1a92407c4071191 0x19630e861f00ca)) (q (w 0x34ca062c0c50299 0x31fc3a4414d8992 0x1cec31046a5855e 0xeac34987f28c43) (w 0x13942a585228e93 0x204e39f8d349023 0x23c240cc73b1021 0x207e39b85570232))) (q (q (w 0x34e2419ccad1a3d 0x117c514483780fe 0xed61da87de9077 0x105a310c6510c41) (w 0x12e21b843f0096 0x113a20bc42b1629 0x320a21bc07b083a 0x16f44f3443f81de)) (q (w 0x64385444f82e6 0x1c2e14686b88b7b 0xfe01f848907fd 0x2ac241eccb11395) (w 0x170c0b148458d02 0x1cf42118dd0908f 0x15f422481628847 0x17f40f4848b0d46)))))) (q (q (q (q (q (w 0x1cf41f8830305ae 0x17ac211856d1106 0x287c3ce8ab285af 0x17fc34a830d0626) (w 0x15f632a85eb03d2 0x58c12484ef1701 0x26ac3518449111e 0x1c2c30f479d8e7a)) (q (w 0x212e39e8577060e 0x1cf438484ed05da 0xc243da484d859e 0x1ae430f82ef0613) (w 0x92442686ff06b2 0x30418543598e7a 0x1f043ae828d0e12 0x18041ac8241040e))) (q (q (w 0x117c23183ed0d26 0xb3c39e89ab0f3a 0x108c2b6888305ae 0xb5e2be86550bd6) (w 0x81c3e0828d0615 0x31ec42543598e7a 0x12941a68021085a 0x17ac39e89d30616)) (q (w 0x13a437f8019059e 0xd3627780c109da 0x118e35184490041 0x18042ff848707fe) (w 0x1cf42bb837b05da 0x1bfc11d80130bd6 0xbb627784ed09d2 0xbb4183834d0c3d)))) (q (q (q (w 0x10b2176c5eb0e7a 0x309c08f802118f6 0x274c30f830b094a 0x1c241aa875b0032) (w 0x1cf42f582cf05da 0x121c23143078482 0xbbc3f886010bfe 0x1d6c183830901ca)) (q (w 0xbb43848bff0eb2 0xb3c2f5873d0476 0xc4c4508a3081cb 0x239c2ff8695061a) (w 0x17ac103824903d2 0x1c2a176c0e5003e 0x92417785ff0d2a 0xb3c05d83590616))) (q (q (w 0x274c25280e5003e 0x1cf42f582ed0c3e 0x17fc13382f0860f 0x1d5c010426783d2) (w 0x42c50e426184c2 0x1c241308d168613 0xd6408f80c1085a 0x129418382670492)) (q (w 0x39417689d30c3e 0x17ac39e8019003e 0x13c463140c1859e 0x1a5423482f10492) (w 0x15b42ff842d0fe2 0x227a072c01103d6 0x10a41ac86b90d22 0x82c4e9861f00c6))))) (q (q (q (q (w 0x17ac167873d0846 0x21e40018886823f 0x268a08fc0c1023e 0x9860e380e904f6) (w 0x291213dc7811231 0xc1e44182ed8efa 0x26aa1a6c789143d 0x10b44e9442984c2)) (q (w 0x2e5410387c10d6e 0x7ac2b687f105e2 0xb3c2f5811f0022 0x1a8c1bd8248823f) (w 0x1fc41fc826705e2 0x15b407286010bfe 0x72410583d503d6 0x1cf430f861d0f82))) (q (q (w 0x39606082cf0bd6 0x10c3f8842307a5 0x17ac0f482670c02 0x13c2133c0c1059e) (w 0xc2c1aa87090af6 0x1cf410589d300c6 0x118e06082cf0bd6 0x13be441831305d9)) (q (w 0x92408f80c108c6 0x15ec00b446384ce 0x1a8c1a886b10e12 0x17fc3f883f905e2) (w 0x118c0f5856d0c02 0xb3c2f5873d0492 0x47e133811f01ca 0x18c1ea856d0859)))) (q (q (q (w 0x81c35b835913a6 0x30416785eb023e 0x1df44d340e581ca 0x39408fc4290626) (w 0x268c30c80da81cb 0x1a0c00e435181d2 0xd5438484e70756 0x186c21680630616)) (q (w 0x223c6a18249059e 0x1cf407283510bd6 0x7ac183430b8d62 0x2fa41e943078416) (w 0xc4c18343558c02 0x188c10583550d22 0xd442f580c10616 0x32f42fe873d01ca))) (q (q (w 0xc2c311820b06aa 0x3941a880c10bd6 0x7ac1aa43078e7a 0x187c30e820b07aa) (w 0x3941a880c10bd6 0xa2c442430b8e7a 0xc4e1aa81eb0517 0x274c0318359184d)) (q (w 0xb3c2f583130416 0x1cf407283510182 0x1e0445a40638616 0x1b1c16b844b0ab2) (w 0xfc41ea85fd0d22 0x18c18384230ada 0x1cf407283510616 0x13ba031c0c10bd6))))))) (q (q (q (q (q (q (w 0xc4c0f581e90426 0x139438480c106aa 0x1cf42f582cf00c6 0x10ac6e840e5823e) (w 0x1ac4351411f8e7a 0xbc42ff801706f6 0xf4c0218cbd07f2 0x1a4427742138bd6)) (q (w 0x17f40f5823f110a 0x9245e482130c02 0x18741d3820704ce 0x304167873d0c46) (w 0x17ac031811f01ca 0x19fc3b486a28427 0x13ac1248709040e 0xfe417880171792))) (q (q (w 0x7ac30085ff0fe2 0xb3c39e826707aa 0x17ac08f80e50182 0x18c1098425083e) (w 0x71c07f8a388183 0x84c20f80c1002a 0x17ac031811f01ca 0x30607489a280c7)) (q (w 0x194c557830d0961 0x2aba072c0630ca2 0x13ac5d840ff9142 0xc3425888b2823f) (w 0x39403186510ca6 0x7a41c482f080c7 0x12c42908a7a81cb 0x1d7423486b88427)))) (q (q (q (w 0x99e3d38914847f 0x321a167c1e90925 0xeac2fe42d791f2 0xc2e26d8164860f) (w 0xc4e536800314f5 0x139c28485910b79 0x123c2448d4c86a3 0x384077846686ab)) (q (w 0xd66264845481c3 0x17fa1c4c1b9027d 0x7340e386910cca 0x14a20e6c0e91346) (w 0x17042f143a7885e 0x16544be43ab8aa2 0x3a430643f98b12 0xba617480c081d3))) (q (q (w 0xbd2060c6190181 0x165c1db42f58e1e 0x108e2e387e0876f 0x21ca214c5cb103d) (w 0x1c64312442b8ace 0xb2627582c888c7 0x1f520a6c6650299 0x15343de448989da)) (q (w 0x23e074808e891f 0x1382074c733021d 0x1c643bb410f8e46 0x138638c8d7e8927) (w 0xad2028c71700a1 0x1cc40bb42b5858a 0x13be398874c82ef 0x184a250c5c70941))))) (q (q (q (q (w 0x1cc44f1452187be 0x15ee39889ee8aef 0x1a1a17bc73105ed 0x1cc4419457d8c76) (w 0x1c639780708c03 0x22a281c0d70a05 0x18dc550408b830a 0xc450418594ba)) (q (w 0x184e12a8c5e8c1b 0xc61c860d0006 0xc18b89268c33 0x186e0018c5f0efa) (w 0x20b2312c1b714ad 0x1efc58f80ab042a 0xb14435882901d2 0x10ac42386248157))) (q (q (w 0x18341f68c5f124e 0x27a429a80b912d2 0x20bc44140e98006 0x16141a9894d1a42) (w 0x249c06a85670792 0xbd400785d50156 0x17b430684db0e82 0x18644e580050c0e)) (q (w 0x281405c89691556 0xc4f485350c36 0x106c41740ab8efa 0x1614554894d1106) (w 0x27a449380d50792 0x281407480ab09fa 0x1d0417a80030efa 0x186c306853509b6)))) (q (q (q (w 0xc1918c5e8157 0x1df40558003124e 0x187c140868e8157 0x15e431240e98da2) (w 0x184c0018926842b 0x2a8431c89cb0c1a 0x1df4001800f0156 0x2a5c32189ca8157)) (q (w 0x30e43be8c5f04aa 0x2ac306800f0006 0xbd626084ae8157 0x249a1a9c0170515) (w 0xc3be8c5f065a 0x26c43268a0a8a6b 0x297432689ca8c1b 0xc05585350efa))) (q (q (w 0x1df40c2400f801e 0xf5c04988a28157 0x20ac540409387aa 0x32a410d418594fe) (w 0x45408d88b48a6b 0x1a446468c468c27 0x1c3c2a087448c33 0xac013883e8c37)) (q (w 0x25945c4821d0296 0x75c2f382c503f6 0x79405480e8804f 0x17ac39d861d03d6) (w 0x3a632887f30526 0x2262149c6630fc9 0x1e644f546558902 0x1a0e0188a748cff)))))) (q (q (q (q (q (w 0x1544537800f14f9 0x361c50f46878aba 0xcac0b946b78662 0x1c2e33787e48da3) (w 0x2a844b281fb175d 0x19d432f8a971396 0x12042f147198cd2 0xccc15189ca8e47)) (q (w 0x361c59388350772 0x6d416288d511fa 0x25341ca89270da2 0x28142a785e30306) (w 0x287c0db89268e7b 0x1cf62a785e30e7a 0x15a43a6cdab1595 0x8444b487cb1542))) (q (q (w 0x25323adc395107a 0x1da640a8d870b3a 0x1e3442e86af09ad 0x234c1fb85110812) (w 0x2aac3b48abb0a32 0x58c23983950e66 0x16bc3ad85c30b92 0x140c52384651156)) (q (w 0x136c36882c50e3a 0x1842204c83d0a66 0x7ec31d840d02ee 0x31d2232c53309b6) (w 0x1b44232840900ea 0xe542d78733107a 0x94c3a68aa080eb 0x29ba129c395107a)))) (q (q (q (w 0x17240b180750b2a 0x1d6493875b0b86 0x1aa40b184c11561 0x16246e486170b2a) (w 0x25a441281a30fb2 0x18ec20687cb115e 0x2a5c6d68aa103f6 0x1ccc41e821104a6)) (q (w 0xcac4f4839500ea 0x2c8a204ca6f124e 0x13f468480c918a6 0x101c39a85eb0ca6) (w 0x8440ab85171542 0x14cc26d873305e6 0x129c2164157929a 0x31462982791a12))) (q (q (w 0x9e639a85eb0ca6 0x16dc42a83cb0875 0x22bc2328893104a 0x9e4550863b081a) (w 0x35409d894d00ce 0x142c1088aab0192 0x103c279843305e6 0x14cc26d89e9058a)) (q (w 0x65a13cc1090206 0x119444984ef0b6e 0x136c0fd863b081a 0x36b455041978a66) (w 0x2aac0848279032e 0x27a4162840f0e3a 0x68c41e853309b6 0x361c0ab4197952e))))) (q (q (q (q (w 0x209c5938afb1752 0x2a5c0cb88691046 0xb141ca8075107a 0x27a405c89690e3a) (w 0x94c29989270656 0x1024493832b13d2 0x1d42b4892680eb 0x55e2ca816280eb)) (q (w 0x2aec45781611541 0x16744a686b7102a 0xb142b4883d02c6 0x28141ca832b13d2) (w 0x5861988a1f063e 0x5842e18ca71595 0x15a46908331143e 0x16240ab41618346))) (q (q (w 0x15a4690816114de 0x126c0b141578346 0x76421486551132 0x287a0b0c1a30ad2) (w 0xc7c1988a0500ea 0x58453e8a5d00eb 0x1bb4698415782ae 0x31c09e818a82c3)) (q (w 0x20c03c846711fa 0x114c2e98133025a 0x133c37c86fb0af2 0x1a343348a570792) (w 0x116c3c68a971562 0x6b4203838b1542 0x1adc26d894d0a36 0xcc450f85691356)))) (q (q (q (w 0x322c04b82c50e5a 0x208c593807514ba 0x2b0c4138ba90fc6 0x20f419589e914fa) (w 0x28140ab8969073e 0x4cc1a44083863e 0x29bc52e8a97108a 0xad43178cc0812f)) (q (w 0x9f437c8097068a 0x2a840fd878d1562 0x1f640418a6f068e 0x208c4128b270f6e) (w 0x29f403a8ac314ba 0x287c2b4883d0baa 0x55c4b4839f0662 0x27a418f8a05058a))) (q (q (w 0x1c6455840758656 0x4ac6d040838e16 0x16540b1876101ba 0x13945dd80830b12) (w 0x287c18f8a050ad2 0x1cdc19589e90662 0x177439e408380ea 0x29bc03a831f035a)) (q (w 0x196436b40978106 0x22bc1dc8aa10522 0x2c9c5588abb106a 0x361c0c3878d102a) (w 0x1674245894d11aa 0x37241d585c502c6 0xcc450f883d012e 0xb140ab8969073e)))))))) (q (q (q (q (q (q (w 0x29bc03a831f140a 0x25e19589e90106 0x40c4a6836505f9 0x31e16288f10b1a) (w 0x31c0b184c11595 0x29bc04b85db0902 0xe7c03a87370106 0x281450f89e90e5a)) (q (w 0x25a418f83310656 0xad203ac56902ae 0x1d449340838fb2 0x25e216824480eb) (w 0x31e59e86ef1255 0x3760fd8731048d 0x4b603a800f1565 0x2acc09687871515))) (q (q (w 0x4f63c38ab28267 0x2f7c0998331124d 0x287a096c12d1516 0x1e6c54541338662) (w 0x62e32d843082af 0x1c445c484bb163d 0x2acc191834c832f 0x4f2123ca8b00ea)) (q (w 0xf2a09ec2470656 0x13ec27e84dd09be 0x94e2cf8a7c848f 0x2df213cc0811a09) (w 0xd3638189570072 0xd9621285c51a35 0x7b201fc03f04d1 0xfb41e4867b02be)))) (q (q (q (w 0x1faa0afc6650fae 0x9a6227843d0aa2 0xeae0b9883113cd 0x31f2204c4cb0fa1) (w 0xecc4848b3f04d2 0x17540b989e70756 0x5cc4f38c79089e 0x9a608c813a82e7)) (q (w 0x18408c86271719 0x10f62538dbc8757 0x14d2227c4710fbd 0x7ce0f988291002) (w 0x166c232c58b14ed 0x312a239c42b1896 0x289c53884bb8b2e 0xcdc3b744cb934a))) (q (q (w 0x13763c38a7089af 0x196c53a44bb8976 0x76c5398d0f0aee 0xc8c4fa8173073e) (w 0x117c2518a7d004a 0x133c4dd85d30efa 0x263452b8255042a 0x11cc4ae8a5f0e86)) (q (w 0x14bc26584bb0a7e 0x95648b86d90d96 0x1192136c26d1091 0x1a443338409077e) (w 0xefe4c6837919fa 0x24f406a859714bd 0x29d42098a4c8813 0xefc539862b0c82))))) (q (q (q (q (w 0x26341bc8cfd18fe 0x2b40ed8c44877f 0x1d141df80451376 0x10243508b27117e) (w 0x1d044c6835d070e 0x944fa871105b6 0x29d40fd826c808b 0x293445c838f0c9a)) (q (w 0x1a940ed8597078e 0x11401289f5131a 0xd142cf8408808b 0x29cc40288c70f7e) (w 0x27d416289bb008a 0xcb448b4045804a 0xc8c48b4045808a 0x29c453e804502e6))) (q (q (w 0x1e243c3877d141e 0x11612a86cb0e42 0x137402281b7122d 0x956267848c808b) (w 0xb141b38ae705c9 0x11436c42e581aa 0xe061c08172877f 0xa6e164829b0039)) (q (w 0x10262f586511a85 0x105a209c13d124d 0xb3416544178236 0xc3c0812c8597) (w 0x29f40968a6e859b 0x248a239c78108cb 0x10422e448d8662 0x19bc1f8834916fa)))) (q (q (q (w 0xc450244bb8abe 0x1b5c14687c68997 0x200a26ec3bd0d9e 0x13741e345118e6e) (w 0x9c344829106ba 0x24743178117071a 0x242c1978907068e 0x137638d866f0632)) (q (w 0x200c39b81e708e5 0x11ca28bc4f305b6 0x145c239c55304ce 0xcbc1b9891b09e6) (w 0x145e24683311226 0x200c37b86f90975 0x246c28b8adb122a 0xcbc1b982db0e82))) (q (q (w 0x145e24683311226 0x14d648984dd1229 0x12dc06b88950569 0x179c16389650e96) (w 0x99c48e84db08ca 0x1c7c39b8735122e 0xc64485874709e6 0x244c19789070cde)) (q (w 0x14d427984730a6a 0xdcc19889130a2e 0x17bc40b4473891a 0xdc435f8291017e) (w 0x19c47f82330dae 0x33a44e8859d0916 0x17b423d84a316c6 0xb14267857905b6)))))) (q (q (q (w 0x86228bc9150e3a 0x1edc280876505be 0x208c4128afb119a 0x2ce4148806707b6) (w 0x240462b84530896 0x33a469084a90946 0x7ec08386890d26 0x36b4346891d0dee)) (q (w 0x1d43a585171236 0x2454133871d09b6 0x15e4483866f05b6 0x245c3968ca7099e) (w 0x1be425d891a820f 0xb6c13e84dd0dee 0x33a424587fa8433 0x242c08380b10716))) (q (q (w 0x133c2bc866f0632 0x2b841978219194e 0x41e3a089191226 0x2d8c1d7805913a1) (w 0x11cc0834059899e 0x41e1988373091a 0x1afa10ccd5b0d9d 0x1f1c36742df8d12)) (q (w 0xb7c47f44738dae 0x19bc13d81b11ab2 0xc64485874b058a 0xcc40838913078a) (w 0x20f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16979255381),(2,1491011),(4,8191327264457945718919),(5,40878608940755437874414784485063458950),(6,8191327264457945768071),(7,123703179010133),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,1335399),(18,139103321989303),(19,287233524986002379870711488553),(20,51081027056884454653599809),(22,10920940892388331790341),(24,2072663),(25,614073271440201325989157576777),(26,515044718053547161499015979150),(29,1026930677478531177),(30,8486511172590022500448),(31,584371778990724007074964283556),(34,117660697174102),(35,4138096883630202113681146359382149),(36,16710631478),(37,54504960150234700260387877024921362500),(38,626473221542612510257459929129),(40,11363757328498919055401),(43,1085494517682479280),(44,40047699461569066235614544853124833440),(47,136902150914102),(48,1139534415212847257),(49,127008962437301),(50,74357719601440902302056625),(53,812122821762932697843678453767),(55,1116972980930379873),(56,2109625641027444592700024500305942),(58,138555177050236),(59,981897982156128310),(62,8449622213886123122823),(65,1052338497703708889209842769924),(69,47189743978921096183509524786616369169),(70,76473450452703651844030626),(71,9335137994715203707037),(73,534855082711522775972787028022),(74,389300641935207681905832873525591345864708),(75,4990067043843388858164698697760902),(76,1130525566757953671),(77,11437841569857290018857),(78,512564606734553706001419346056),(80,67103020661321796974485639),(81,123158255820896),(83,11437445226701668032543),(84,954878033323925636),(85,1135033563357323369),(86,76473450461726243993059496),(87,8486529217774857560160),(88,1013428127551529120),(89,1139547059462455416),(91,1022576255735541137062188507191),(92,3247018816873397919775),(94,1121531562716569815),(95,2474746160557239841457292339200020),(96,125908377215139),(97,9187298287959023353910),(98,41875671899600931417974721689647554715),(99,2109620689267213718252972620939284),(108,812120101421584147895967621137),(109,9076843046386605293731),(110,33249260523575288963399721),(112,7859245309593845407878),(114,9335083925129450070164),(115,9187455929888497270838),(116,4888650045273899197649841059971253),(118,9150598493085333971064),(120,7969952822025031950489),(122,9335065894781779877909),(125,954862087519273109),(127,138555110064240),(128,1071984270166769830),(131,616566984465757382291204145205),(133,136354475212865),(135,13872496542763081990185),(136,106113677393950),(137,36574286156390378747912223),(139,3984960646211910934569),(143,9335160511064878801074),(144,2393557084698662332589892580884502),(146,9335034403677772824780),(150,138546787311701),(153,1135044005563695168),(154,626472924403044530714580517032),(156,1035953268822319209),(158,138550613057660),(159,8302007728900203085969),(161,8707908163813708079317),(162,16643792948),(163,623997043918618371249631985827),(164,76473745654667421163258044),(165,93393320049403090404974596),(166,1085493418036633776),(169,8302034751047790502041),(170,7084369465202650300469),(171,1135039062526099577),(175,596756620619803342067488686233),(176,15827828887231100649492),(177,1135026966690889852),(178,37782178872765186451062813),(179,4169428086949006450729),(180,8302007728900270465183),(181,1121528258879160374),(185,1474612),(186,16711491681),(187,103669226418631032005124134),(190,711652309847171095),(194,881482829618542753614930550825),(197,72846377778403339872559238),(198,67),(199,124809201172684),(200,89464347903048400192700433),(201,1135013219238117430),(202,67102467042792163320004636),(203,51177732271744540592822693277680771078),(204,16711688246),(205,9335137994716411928752),(206,1573027),(207,1384611),(210,13245154096577637564447),(213,626467786025566774630070681732),(217,8523368657784919367830),(222,1035947774888738918),(223,224307217989731),(224,1121518367436087446),(225,1013428127148531847),(226,1040449724912705683),(230,139103590490275),(236,1013428126947205273),(237,76473450452716846520475810),(239,10773348923201055662084),(240,10773348927599370608644),(243,76473745681695617137934504),(246,810742502202318980),(247,1026915284316102788),(249,1072091741169988442425332670500),(250,16644964504),(251,9335065857397042421813),(254,869296994543485073),(257,138546787123254),(258,8523260544995784310824),(262,819750800968704134),(263,1035923583082487942),(265,136355549724864),(266,8892344073854175944857),(267,1139533865322020892),(268,596758434119235757447298023598),(274,532369531816799009435353890975),(279,76473450452711899523522708),(280,71939609662750368669941926),(281,810733705034899477),(282,1121501870599700534),(283,307041168638452088749129302044),(286,5132046384530070529386114024505440),(287,9298289548613519884462),(289,3800484190580992712745),(290,74357793388417197140459718),(291,6896306499370463381959342223949830),(292,102266259734690),(294,1130522268155822230),(296,65894242622850078675615876),(297,1013427574439641174),(298,4888630234908171157741309091389609),(299,136902083084342),(300,1013398437112578076),(301,762601591827481013987880181787),(303,76171219038349435975893196),(304,139103724937379),(305,8892393615649570152624),(307,139102583947416),(308,65289927079805032363884680),(310,299617156656059776273589116966),(312,6715326495144419672197),(314,11437512780695877312527),(315,1080990367828746281),(316,70125667467949770584432773),(318,1121531563320451273),(319,128452426897000134244352014),(321,1139547059461750880),(323,42041399441233758642840394191246385298),(325,131951194325124),(329,1121528813736173783),(330,138555109081153),(331,287233222680611878381962993672),(333,74357239914028594649202823),(334,16711606324),(339,136347495702615),(340,277330607695589446404865884176),(341,1607818055877165076),(342,609134207144267341509550129302),(346,886454532439467932373360123908),(351,108203399286036679835312166),(352,981897982156275784),(355,31133566480215799031472148),(356,9076811514592278274183),(357,262463237633895815541051154436),(358,6510272597),(359,9335083949869669720237),(360,68010047270111171421732997),(363,1080969473349263401),(364,837769598330101906),(366,14610330271413866733609),(368,1387141674136010772),(369,9335083942723515293860),(370,2352969983477604496554597858672669),(371,999917878962077875),(372,139103590449315),(373,3514653),(374,1116972980930379901),(378,72846562295392469364818062),(379,8376907544552654404374835960995895),(380,1396149973036613654),(384,1121513960731312182),(385,1040457422299799716),(387,71335183677961896652873934),(388,136354475802744),(389,37782178881774034973245469),(393,1139547059529613432),(394,8486484173537817460935),(411,626470506366834265832541364386),(412,1116992774421545013),(413,864771401797632121),(415,1139528367697477686),(416,7261870196599025378302320429162534),(417,1121523316177797284),(418,11363649242107862130708),(419,136904701550793),(420,8449581680390569533588),(421,124826092160020613624643610),(422,4706086068968265568331064403099785),(424,66196658576715274691739783),(425,8855419053362740609158),(426,1121523316177870989),(427,8892393616748611764393),(428,72846340893921841952358536),(431,14647097636781151133702),(433,11363757363134139375652),(434,8523409190181364228249),(437,2109551357672841624852033526038545),(439,12618036867212637823049),(441,16711688244),(442,1031441426146336915),(443,869298643609600157),(446,136352395354232),(447,1121531562716471449),(448,139101174472756),(449,1139534415414280344),(450,123158255706208),(452,8302007728900203356305),(453,136904701649097),(454,3800484172986658979881),(456,11437445232199360462895),(465,869299742987010207),(466,72846340893922941464002696),(467,4990042280206309504228332823298182),(468,8449568167941815607444),(469,42041399458569150654601328023460585536),(470,105565935550622),(471,1035950524204638342),(472,1076465326785740958),(474,42041724001884632882673640584720548002),(475,139102516789344),(479,14362288214),(481,1044962120633180246),(484,8892362091551219982469),(485,262470492295739760873408970758),(486,8892362086054467592393),(487,32039670540121858879045636),(488,8892362091552025682056),(489,887298196832829572),(490,896305396087570564),(491,950348591616016516),(492,124804368744580),(497,255046176163273525740431646761),(498,1080989268317118505),(500,886400735498763035595321565225),(501,107599010140684363212816420),(507,11437512780696078639145),(508,1117016416941883512),(510,1026937276964864197),(511,954875284611965060),(512,1026932878649893001),(513,1026937276696404100),(514,1026937276964839556),(516,1085494519158710445),(519,217903744076398367667885776903),(520,136903425425462),(521,16912916604),(522,1085469776657326242),(523,8523368657784918974599),(529,1013428127954034847),(532,1121516718168203417),(533,1013423729102020761),(534,963883583378350214),(535,1035941177416278150),(536,1035945575865442438),(538,9335137994714801275044),(539,69218862422775455957721223),(540,8265100695865148883040),(542,126457260597391),(543,7969952822022145908869),(548,9076883578784056991945),(551,8043748803320638677191),(555,1139516265283977244),(556,136904768684247),(557,93997782959226897801060393),(558,616566985794377865346520776836),(560,923326993851793540),(561,13134563722822712729673),(562,138552828133500),(563,932334193106534532),(565,71335183677961894102401192),(566,986377388634980484),(567,136352327729239),(568,119860593524899),(569,72846488539945769561882798),(570,8892402623947866505385),(571,11363649242107862032389),(572,9335065931073784709160),(573,70126110225840185393356998),(574,7261949422343466637973225424478281),(580,9076770979995400216723),(583,8892371098751414640836),(585,107598382910852910686052425),(586,2190757759251175719960894901755945),(587,51509734935509093791522631834990166022),(588,136355549806688),(591,12544308436063486115859),(592,72846082634992962845794457),(598,2039971),(600,16107700345),(602,9335137994716479037636),(603,1032478869355378396349382189109),(604,136347764326487),(605,5050916747627543549496386758541480),(613,100063880339510),(616,8449626716386238996644),(619,626473226634521940825541714082),(624,107598235323386772274618404),(625,37887379407770423859180202151822680196),(631,103064763508823717417771046),(632,981902380739747986),(634,11363649245956488470569),(635,136904231624800),(637,1531272257522401300),(639,136905304703040),(641,2352977417163207257737134935973893),(642,136904230830134),(646,16107700376),(647,2475676756727030871907466699316289960468070408),(648,1121528813736100055),(649,1044961022799651021),(650,131956429291616),(652,3383639),(654,107598124629397786098835497),(655,8412616123095850721344),(656,126034354072504369630748708),(658,999917878962077846),(661,1013428127551529110),(664,16710901812),(668,1121506268646277172),(689,65894242622850079749456006),(694,8560320698774204096645),(695,8560262142083443753095),(696,8892344073304957108376),(697,1085487370991116421),(698,8053588008),(699,257522661737839316826474324009),(701,31133566480221296723927081),(702,255042247670882120309248696342),(705,8523364151435908800665),(706,8892371098750474723463),(707,89464347903039054343880711),(728,250093509865237177021342490644),(729,534855084371945943980223701127),(732,16644964449),(734,810733705035423879),(743,7969952822025367265413),(747,1121522215793909961),(756,9187550532977523703905),(761,1008912429671514166),(762,93997782959210404992327709),(763,8892402629996657107120),(765,881448370989410184922258546724),(768,886458763716739102561779728391),(772,1121506268646277184),(774,7379562412979373547584),(776,103366958029716727928602697),(777,8265109703064537825376),(780,9335137994714465665188),(781,13872496543862660702281),(784,1085494519158989007),(786,8892344075503443386521),(792,5132046388157991857502107972534434),(793,93696104915636158239940630),(804,4706086069875033720009534223843460),(807,1116998820728602678),(810,8302007728900068868255),(821,1013429776953188485),(822,9076798001593164415059),(828,841892318282209901978952572948),(829,72846340956972236735357093),(830,2150098843603716459575852614696964),(831,864791192402796598),(832,623994622598536329341751165000),(833,139103657705574),(834,9076784491345179041942),(835,9298172442373052661881),(839,609138438975003871658447847592),(845,8892375591354986004653),(849,1135039063399170220),(850,9335137994714264248482),(855,13503521126143398363182),(860,131957436039342),(861,131407076245678),(863,37783433354946639397535773),(864,42041541452770861791971978035911262340),(865,76171440408285519812329668),(868,131955757334593),(872,16711360564),(877,36572293687334791633207316),(878,900803496478711893),(882,131954281029696),(884,614073270037942501373718536214),(885,139102583947348),(889,113643491687314119574593577),(896,139102583783488),(898,1076479072627450006),(901,1121528813467656393),(905,13909241395077011767316),(913,1013431976446238880),(914,16980295843),(924,9076811512392852299977),(932,72846304058987637320040653),(935,4503148070659668846165739286274198),(936,1040455223679312073),(938,139103321653332),(942,138555311210682),(944,8523409190731657134287),(952,1139543212245352635),(954,1117016416471720056),(956,15033630841),(970,8523364151435908554902),(976,1080969475899793462),(977,8892393607403165769904),(978,1751936540138848260),(980,972894630655205523),(981,1787965337157812228),(982,292184982837694851586086641686),(983,1751958533056086060),(984,1823994134176776196),(985,1842008532686258180),(987,3481897),(988,9076811514592278274198),(989,84116934918184),(991,3547445),(993,136902083084340),(994,8892393607403165581487),(996,136905372655817),(998,9335065910179439222805),(999,9335137996365947699364),(1001,8892344075504449691793),(1003,1085493418036633764),(1004,3481959),(1005,138553499181212),(1006,72844901930781155439952032),(1007,8043748802220925706402),(1009,3514655),(1010,136904768757975),(1011,1013428127551529113),(1012,11363577191111229612061),(1015,851279296895164548),(1018,14610375307411482837058),(1021,72846488539945770031890625),(1022,58337681351883070110957725),(1023,1085494517682479270),(1024,3547433),(1025,1121531563320582360),(1027,1783483730447679532),(1028,126035018231867610875183154),(1029,1819512527466643500),(1030,3088693),(1031,108206203155103788065808425),(1032,9076798001594171441305),(1033,8191327264458147291289),(1036,8523395679382884892825),(1040,2924855),(1044,3547447),(1045,13134545706772720951337),(1051,7785431311701242953865),(1053,123160269267102),(1055,257522057164172478927826354196),(1056,9224493560170953719986),(1057,108210298305266000844955695),(1060,13872496536165005320245),(1064,11437661434118532382758),(1067,3514697),(1071,1026900988382969956),(1072,900800198816596040),(1076,1396151622304178198),(1083,8892344075504450134176),(1084,954843394345042004),(1085,864771401797632064),(1087,5111761501465225093730987721425028),(1089,1134987379439861884),(1091,963850593599782998),(1093,3416421),(1094,3481957),(1099,128150748948012475185659933),(1100,8302007728900270194847),(1101,16107372669),(1104,16913399929),(1105,819735405523927094),(1107,107598198429891477224464425),(1111,11437445230550093045801),(1112,83572682702980),(1114,1008886589873487968),(1116,9335137995816192082120),(1124,108202919607636518030991401),(1125,126034354072493372836585513),(1128,136904768807128),(1129,3383679),(1138,1013398437112299536),(1144,9076798003793396162710),(1153,136355549544568),(1172,93092896461012339073130516),(1187,1008928926306238620),(1195,70126147096801536703266948),(1200,232759326963785807757710770198),(1202,10957829906074121445417),(1205,138554573062240),(1209,900803498021822473),(1211,1139542662220480540),(1213,9335137996365948010660),(1214,1117012568181407864),(1221,9335065931073784823862),(1227,136353804632183),(1229,138553498476640),(1232,1117024657372807265),(1250,131956831207489),(1256,72846340934460285912645768),(1264,574473699433001609407595872390),(1270,7932955736241568268438),(1279,1013423178742210624),(1296,123160269275294),(1297,72846082639502610793832584),(1303,999917878961578119),(1306,586853704731496090487578239174),(1310,287228385538451353318900097044),(1311,69823657410009289765077124),(1314,1116972980930379896),(1316,15033630785),(1323,8892344075503443116185),(1346,584377824689800799288105926788),(1362,131953610137654),(1372,8892393620597372477615),(1373,3383607),(1376,11437512784544503603222),(1377,11437373172956055117855),(1382,7969952822025367224453),(1383,7969952822025367494789),(1385,84120693112872),(1386,1112516666678870180),(1387,138555109081185),(1392,119305065463880),(1396,136899465838632),(1397,869283249036984350),(1400,977365238222078024),(1401,2941271),(1405,3416405),(1407,9335137996365948010692),(1408,8707894651363880632489),(1423,11363739315200122454036),(1424,16107372641),(1426,8560262140434176327816),(1427,3416373),(1433,13171430180575200821321),(1436,1396163716931960863),(1437,3514709),(1440,725165861937872960),(1441,9150598493082314055800),(1444,3383655),(1446,9335137999664684245200),(1448,131956428709984),(1451,136355548954689),(1454,131954281611304),(1455,123158188204128),(1459,9335137996364538290345),(1461,36572293687334791498874900),(1466,136903425425460),(1467,16710549556),(1468,954873082366664793),(1469,1396151622304153638),(1470,8560320698775009566884),(1473,12544308436063486369812),(1476,11363716799950899028004),(1477,136354475253880),(1478,1139534414608859200),(1479,2454463750953809558977229491585032),(1481,76171182117838041390874820),(1482,1139514621721690274),(1484,68009715161149554038136982),(1487,16710983744),(1488,11437512784544503603238),(1492,3514711),(1494,89464348029142593159110694),(1498,12544182333624451244061),(1499,16912679009),(1501,136904768676053),(1503,12544240882069076066377),(1506,67102393593621030745907350),(1510,8412616117598292582454),(1512,15089819494550180372486),(1516,1391648022676807718),(1518,105564391350312),(1523,11437512780696078565398),(1525,138550679707702),(1526,89464237222577360865640456),(1528,1040449725718405270),(1532,119311306784854),(1537,138555109671032),(1538,1121531562716569813),(1541,972895731307806868),(1542,65289669037080275546341511),(1543,69823731201487537983512728),(1546,138555109081201),(1549,9076811514592278274246),(1550,972895730301067411),(1554,8892344072205848141984),(1555,131957435981998),(1558,103367511454560235886788630),(1561,115456917310237957067358270),(1563,12886147197),(1564,16912679033),(1565,8412679160296561352741),(1569,16107372665),(1571,1139548160853319868),(1572,1013429776751501464),(1574,138552693170260),(1575,138551887863880),(1576,138550679904310),(1578,13208332683068834390054),(1580,93091014645392451370721300),(1582,136352327770232),(1583,16913006713),(1586,9150589481488032718968),(1587,1080947483116707881),(1589,981897982156210240),(1591,16912678977),(1593,138548666572865),(1595,16912769145),(1599,1139516821281816738),(1606,1130533264211607716),(1611,7969961827575153287318),(1612,1135043453593198689),(1613,93091568137790504300855325),(1614,8523395679932775022793),(1619,9187564039927510933664),(1621,136904500060260),(1623,8892402627796626940069),(1625,131954281259072),(1630,108312969494662),(1631,76473450488747290592059524),(1632,10920940888539839766533),(1633,16107962433),(1638,1008926177124515936),(1639,8892371093253319286929),(1642,1139547058992291960),(1644,16644571233),(1645,1139547060267761784),(1647,1040453574143418569),(1648,999917878961037335),(1649,72846304000439192561197192),(1650,9150670547930928717944),(1652,119860593524888),(1653,76473782548131927001776290),(1654,139102046625944),(1655,564566552341255224669725327508),(1657,2941239),(1660,31133566412661804285370376),(1661,16107700321),(1662,1085473625552068770),(1663,16913399905),(1664,108202698242201285109932073),(1665,1080983771162443888),(1667,574473094970082794893887996036),(1668,609136625549358428175966994566),(1669,8560262142083443769477),(1670,138551350796352),(1671,574473094970082798742581878982),(1674,767589927709886204974876516390),(1676,1013429776953188487),(1678,16107700349),(1680,8302007724501753921695),(1683,138549740380200),(1684,136350716665896),(1685,105564391579688),(1687,138549739921448),(1691,123156577591336),(1693,4990042280206309504225034221305990),(1700,999917878961954963),(1702,1121526065091354820),(1703,9076770979996407218326),(1704,15033958525),(1708,8892393620598513279152),(1710,12544240882069075992596),(1711,136905305366653),(1712,8892344075504382976160),(1717,1121531562515169481),(1720,76473265962750964663812252),(1726,4503229787095005882048728666259588),(1730,864795044384989340),(1731,11363577191111095369757),(1740,574474002033395896488501248134),(1742,2924853),(1744,9076770979996205965462),(1749,136905372786904),(1750,136904701681880),(1755,139105000063037),(1757,102761941677043808547020837),(1761,9187491977934352736390),(1764,9187491980683265704089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2687892 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45c3178763004d 0x1be425d891b04f7 0xd1c13e891d0dee 0xb6c38b8107122a) (w 0xcbc18c890b120e 0x249a083c3311226 0x41e19881070062 0x244c08387c9122d)) (q (w 0x175a083c3730662 0x41c49142df8aa6 0x210c13f43478662 0xe7413a86ad03fe) (w 0x9d62cd8d0283ff 0x228213fc3470b71 0x2282246ca8700c2 0x9fc2468a790062))) (q (q (w 0x9fe1a38aaf1246 0x112a191c32302e5 0xc340b9448d883a 0x196c20f8d0a861b) (w 0x10642e284ae8947 0xc5c0128c388977 0xade15b869a89bb 0xb42232c77d08c9)) (q (w 0x159c03f89d10316 0x62e1f7845f0022 0x58a168c5790bc5 0x196c1e141638efa) (w 0xfbe67581728787 0x194434886a50dad 0x14d63c3899a8a2f 0x119a29fc0310089)))) (q (q (q (w 0x13743bc4567806e 0x170e0188a708b6f 0x27d22dbc3170b6d 0x176e6d685490062) (w 0x1dc12082d9023d 0x446848c0f184e 0xcfc2f586c10026 0x1ae411c846a80ef)) (q (w 0x17ac03b845f0d3a 0x1cd419783251172 0x194c2f585e90baa 0x36b42ed833f0aae) (w 0x1dc45c87a080ef 0x154c19f40778bb6 0x153c19f411f8abe 0x47c03b89f70ab6))) (q (q (w 0x19436a40779b5a 0x17fc0f5846a80cb 0x117c5c986a307fe 0x187411c8209085a) (w 0x47e2f5868f0c3e 0x36b44fb85691215 0x82403b8bea8413 0x152445c86e480ef)) (q (w 0x287c01883010aa6 0x36b403b83190f02 0x1a8c23542098f1e 0xc7405681488483) (w 0x4404b40ad80c6 0x2e4c13281ed08be 0x17ac39a8d4d0686 0x153c48c40978ca6))))) (q (q (q (q (w 0x82418f8dad05b3 0xc14384430180ee 0x4c11d84f10eba 0x117c23483ff0482) (w 0x156c2b28dc3012e 0x187c105861d00c6 0x25ac2f587350ca6 0x1d4545420b9b5a)) (q (w 0x13c418288408687 0x21fc11d8013047e 0x81c22f84690482 0x17ac39a8623048a) (w 0x15942ad80630ca6 0x11ac2438240840f 0x25c1038c270472 0x18c32985eb0aca))) (q (q (w 0x25e6d6820b12d6 0x25a103c01710fd 0x25e03b82090602 0xc7c105c031122d) (w 0x25e03b8301012e 0x36ac09a81430159 0x18c32985eb0d22 0x2b63c18a1080c7)) (q (w 0xc640568569186d 0x25c6d680630686 0x1dc18e820900ee 0x27dc19787a080c7) (w 0xcbc4f54077863a 0x27cc4fa863d0052 0x17542ad854f01ce 0x27e44fe852f00ee)))) (q (q (q (w 0xa618e8a0100c6 0x234203bc7a113ed 0x1da014c6610052 0x27ac3cc8a050b2e) (w 0x25e48583311402 0x39e0da813f1315 0x1fe4465859f02a9 0x39c47680730442)) (q (w 0x1dc0eb85570b16 0x181c32f80c3179a 0xa9404b89f30c7e 0xcc44f58799140a) (w 0x2ddc01489af1402 0x155c468806313f2 0x19fa014c9f51216 0xc096890b0662))) (q (q (w 0x280404b89f30052 0xc7c18c890c8053 0x9418f850c80c7 0x1de3bf80750052) (w 0xa403b831f1245 0x2a1c18c8cfa80ef 0x1e2c04bc0770052 0x16c437680c68187)) (q (w 0xc643c68a10818f 0xa403b80970186 0x1de3c183428053 0x58428e40978062) (w 0x225c170888d103a 0x30e0eb837101aa 0xa448585691b55 0xc7c61b40e78a0a)))))) (q (q (q (q (q (w 0x1f9413380750632 0x196439a8c05063e 0x39e28280e70052 0x312203ac78300e9) (w 0x1e04073413585a2 0x39e3c780e68287 0x242a0a1c1430995 0x36ac0a189f50aae)) (q (w 0x75c06340298052 0x2432063c3df0c8a 0xa418f831901ce 0x1ac421281008053) (w 0xffc22e887e81cf 0x50e1aa816c8203 0x7cc05b80511015 0x138444888890f7e))) (q (q (w 0x75c32282c50e2a 0xb140eb883e816f 0xd146ce83ea82ab 0x301448c416d83ae) (w 0x1cd4199891502ea 0xcc448b41758cc2 0x16342ce82068413 0x249c1978c36840f)) (q (w 0x5d4279833304ce 0x8ee2a788d082eb 0x5d4330878f1232 0xcbc48641758666) (w 0x8440ba8ae902ea 0x1b41af82dc82eb 0xd8c33e8bed175a 0x224440087bf00a2)))) (q (q (q (w 0x5b42fd80cf01ae 0x1c5417980050d16 0x19140eb83df058a 0x30942b8813482db) (w 0x6c42c6816d1246 0x246c1ef80c311fe 0xe2c6d681731226 0x247c4838919064a)) (q (w 0x1c540ba80290662 0x4d42ab82d8826b 0xcc46d58922826b 0x1ac4032416d8efe) (w 0x16342ce85df19d2 0x8cc3d880b70bca 0x31c281840f019e 0x19641928173058a))) (q (q (w 0x1c5417980050e6a 0x5d4483891f0a5e 0x245c26d80290e66 0x15a4570889b0ad2) (w 0x13dc09a874102da 0x117c10388fe816f 0x44162887f02ca 0x47c192800b02e6)) (q (w 0x246c26d85eb0ca6 0x14bc2b48565122e 0x1d7c01482f30e6a 0x192067c17509e6) (w 0xa417987350bbe 0x1966d686530bd6 0xddc07e81430201 0x2c35980190022))))) (q (q (q (q (w 0x2e448080c500ca 0x14cc0b288ff0362 0x13cc3af82f309b6 0x36c19885eb02ea) (w 0xb1421987350ca6 0x824192802902e6 0xd1c6558dad019e 0x4d427b80b70efe)) (q (w 0xcc460289148017 0x19646af401989ee 0x2e39a800b0032 0x24a40aa81611039) (w 0x1f3448983df0e3a 0x5cc6d686291236 0x99c192854f0476 0xecc014874109e6))) (q (q (w 0x1d541c58175120e 0x2c1a183311232 0x248c2cb8c728017 0x66486855b1b56) (w 0x196493800b186d 0x1417e82cb05f1 0x36ac28640b785e6 0x19400c82670a9e)) (q (w 0xeaa00cc00b1232 0x1c040d181d90b8e 0x36ac65940659422 0x1941a180b98ad2) (w 0xe541cf8a1112aa 0x64005838f0052 0x31600580ac80cb 0x330c6d585570b85)))) (q (q (q (w 0x2c50880c50686 0x166c00b40c58032 0x33e51f8525084a 0x167c5938d871291) (w 0x21a42cb882314d6 0x36e16280cf0206 0x162c06d85c504e9 0x36ac018878d14f2)) (q (w 0x36e01485690da2 0x3f65318d871281 0x6406280db00ed 0x2e406dc00b033a) (w 0x2e60058019018a 0x40c06785af1865 0x234c44682fd0bf6 0x205440d86e71576))) (q (q (w 0x283c1a2883f0b16 0xf94001851f01aa 0xb146d58a1b0716 0x36b450981d70e36) (w 0x165c50680290e5a 0x2e450f86d108ae 0x3142b480db1362 0x2c0ce801900ca)) (q (w 0x6667d800b82ea 0x283a014c5571b55 0x640058029059a 0xa41bf8a0c8053) (w 0x6600c86590e6a 0xa606c852110a5 0x2a032c119192d 0xcc400c40b98f02))))))) (q (q (q (q (q (q (w 0x3163cb83468033 0x2c00c8031176d 0x2e605c8926819f 0x2a06dc1031b41) (w 0x40600c89230f16 0x1b5205cc0190171 0x1ac447182bb098a 0x8cc4298ced01b2)) (q (w 0x75c06383df0a42 0x2e445c891b0c8a 0x5cc5dd891516f2 0x245c0808659064a) (w 0x241c0058433019e 0x2e600c890d02ea 0xc44688553122d 0x6405c89130cbe))) (q (q (w 0x2c05c80c4819f 0x640678927121a 0x342a005c00b0f1e 0x12f463540198cd6) (w 0x34642b140b9898e 0x942062c4c7097a 0x25c53840cf802e 0x741a940979422)) (q (w 0x4063bf834281b3 0x283a06cc02101b1 0x33a08fca0d0006 0x2bec1234135803a) (w 0x163c2d080d88287 0x5860d4865482ab 0x3620b2c78f0685 0x1e0c53e416d898e)))) (q (q (q (w 0x81e194817282eb 0x1e0c11dc5970685 0x244a120c5d5047f 0x6b42d642458666) (w 0x946234845f0bc6 0xccc3a3873704cd 0xa96199890c84eb 0xa94120827500e9)) (q (w 0x91433a8565065e 0x278400886488483 0x2c28488370656 0xdd41f886690ad6) (w 0x9d639b8c1a848b 0x15d2152c4c5066d 0x1ce216cc7410766 0x20fa16ec73709ca))) (q (q (w 0x1920eec3e703ba 0x10642d942e18832 0x3ce07981728603 0x11e2182c2d91a55) (w 0xc4697431d984a 0xc9616c89b11376 0x201c3a981410695 0xbf430081050f56)) (q (w 0xa641508abb1692 0x361c17281dd102a 0x24bc1c980d506ce 0x6b42f3895111d2) (w 0x26fc0c181a3036a 0x270c4d98293063a 0x18a42c582d91362 0x2c4e087310e8e))))) (q (q (q (q (w 0x272c18f89af058a 0xcac0b9871d060a 0xc942a78737120e 0x60e16c8b5c8283) (w 0x60c0a085971371 0x349a0a0c3051396 0x60e0a089c900c2 0x241a0eec1411a51)) (q (w 0x26ec0ee89b10306 0x27243be89cb0062 0x60e69b81418282 0x60c4e482d917b9) (w 0x5ca0a0c141137a 0x4342be418385a6 0xa6608d8bf083bb 0x3da150c2f102e5))) (q (q (w 0x37c0b940f785b6 0xb4e177817281bf 0x5ca172c32102e5 0xc3c0b942ef864e) (w 0xc16188817285e3 0x5ca187c37b02e5 0x7a40b941e583ca 0x7ae0f5817283d3)) (q (w 0x7b2188c2db0669 0x3c40b941ed85b6 0xc765ca817281e3 0x255a190cacf02e5) (w 0xb6c07d432585b6 0xc9e16d8d8481f7 0x6aa119c2db0465 0xb6c0f341ab85b6)))) (q (q (q (w 0xca62b6817283cf 0x1fba195c2db08b9 0x1ea40b9433585b6 0xd4e16d84e28697) (w 0xd42072c0e502e5 0xb6c2de435185b6 0xb3e167817286ab 0x5ca0afc2db02bd)) (q (w 0x4f40b940e981d2 0xd3616d834c827b 0x19221b1c41302e5 0x10240b942db85b6) (w 0xdde1df8a7a82e7 0xce53d803314b5 0x18121bdc2c51935 0xdfe34986d708fe))) (q (q (w 0xafa0b6c4bd02d9 0x208417e42bf8dbe 0xe2e0eb82c50bf2 0xe4e33e85870f61) (w 0xf962bc848112f9 0x3fc1f3c8a11829 0x1ee4227852881ff 0x153439c829b024e)) (q (w 0x241c5118c428537 0x1c442f3839f0716 0x4e448d890b1202 0x24921c5c607124a) (w 0xae41ab43eb9872 0x45416e83ea86af 0x16542c480210a56 0x1df41b143eb8b2e)))))) (q (q (q (q (q (w 0x2a843be8a9e86c7 0x113451785668813 0x9fc50d44138a0e 0x36416e80fe885b) (w 0x3fe2ca85890b2e 0x3fc38585970811 0xb76272854d0ec2 0xf6c492838b06c5)) (q (w 0x165c0938055089a 0xf3438584cf07d6 0x1064295810301fe 0x1ce439f871f0a9a) (w 0x119a02ac2dd09ca 0x10642728413159a 0xd8c2cb8c7686c7 0x133c2e280550386))) (q (q (w 0x269c07f854d07d6 0x153402a81c306c6 0x3fc38584cf07d6 0x8c1b140558b8a) (w 0x171416e80550012 0x3fc26783eb0a9a 0x1540b183f880ab 0x16242ca80ff0e16)) (q (w 0x166c3ef40558b2e 0x133c0b440ff8b16 0x79c40141638a9a 0x18bc0fb802683cf) (w 0x297c0308a0d0e36 0x15a40f38a630062 0x1b4453683331372 0x1bbc68041f794da)))) (q (q (q (w 0x20a416ecb4905f6 0xa1a1b1c8c7117a 0x1843b0852b09da 0x60c14d42878a9a) (w 0x2a2a14dc6fb0e0e 0x26445088a4f047a 0x29f42118a04847b 0xe2e5378a8b12d2)) (q (w 0x28344aa84230e01 0x165c4f943eb804a 0x36841db43eb87d6 0x102609184e50e7e) (w 0x27dc204854b1231 0xfac538895f14c2 0x1374545438b8716 0xe2c0188a05143e))) (q (q (w 0x4b6001812c8717 0xfae01280611215 0x16dc4fb4409808a 0xe2c101812d0812) (w 0x105416a82248813 0x27402342258566 0x166c5c6887b07fa 0x27b402e8223044e)) (q (w 0xd3c0a780fb188e 0x9243a7875905aa 0x48c0bd817f05e2 0x47c11284a10b8e) (w 0x8645b3404792f2 0x27ac4f682050452 0x2e3202ec6990422 0x174383852d094e))))) (q (q (q (q (w 0x25e42588225008e 0x48c2e3817f0e7e 0x80c50889eb023e 0x2432023c95509e6) (w 0x255450880470346 0x23941d581d8808f 0x18345c78073121a 0x282c2a080471362)) (q (w 0x28442e3870f0e42 0x25542798203023e 0x83c1148278808f 0x33c20f870713da) (w 0x149429383d70172 0x70c2958d4911e2 0x1cfc09180470a9a 0x27ac08f8a110b8e))) (q (q (w 0x80c204897912aa 0x9bc139838b09e6 0x9ac1cb83a1073a 0x4ac2924047871e) (w 0x101c3078d1480bb 0x7ec3988362813b 0x2c9c57d86788173 0x11a42d640cf8e3a)) (q (w 0x309466d40fb88be 0x1a4c33285fc823f 0x46c09d412387da 0x7b20a7c0790aaa) (w 0x17f4284804104ca 0x10637b86f915aa 0x15cc22a417b8e8e 0x82450741c38cca)))) (q (q (q (w 0x81618f89f48407 0xd9c1b482531279 0xb145ec8d86841f 0xac415421983f6) (w 0x52c3db888d043a 0x7ec10784f51036 0x26ec61d82050c5e 0xccc539800b14ea)) (q (w 0x80c53d86d114f6 0x82453d402b94f6 0x5d40f386c8840b 0x81450785690da2) (w 0x29ec1998a7b0056 0xac3c78a708057 0x20ac01782b482eb 0x80a017c2c5068a))) (q (q (w 0xefc0baca7b02ea 0x80e104837683cf 0xefa102c0eb0751 0xc453d42098062) (w 0x9fc1f38209041f 0x19a433284e50866 0xdd441b856108aa 0x199410980c107e2)) (q (w 0x20dc1f884550cd2 0x3042b084e506ea 0x2acc4d08a888427 0x89624085aa8447) (w 0xdd42738213018a 0x120c35142278182 0xccc58081e319ca 0x139c38183f109a2)))))))) (q (q (q (q (q (q (q (w 0x339411141e38426 0x31411380eb048a 0xdd427380c10426 0x2a1a075c1e309ca) (w 0x55e0ab87930f22 0x4d425f80c1018a 0x84c1ba84e70902 0xc40ba40c581d6)) (q (w 0x314272820901d7 0x78e2dc8a88818b 0x165468c8c0d01b1 0xa2c03c83f10b12) (w 0x158406285cf06ea 0x5542bc822481b3 0x10841808525089a 0x84e03c85610236))) (q (q (w 0x84c1df803102ad 0x173c1ba828b01b2 0xfc406282050ac2 0x88e56b8a8882af) (w 0x126c0aa86c31ad6 0xfc42b080d90886 0x3262112c48102ae 0x5565578a8902aa)) (q (w 0x19a40aa80eb0fb5 0x55c03c822508a2 0xdd414580d90426 0x31410285610b9e) (w 0x10740aa421387e2 0x84c22a844d0cd2 0xa2c03c80d902ae 0x15842e783f106ea)))) (q (q (q (w 0x1e41ea40d9818a 0xcaa0aac4550896 0x29141ec8451010a 0x3c41ba80c107aa) (w 0x158406285cf07e2 0x5ea0abc0d90cca 0x158406280f10666 0x88c1f880d90cca)) (q (w 0x12040ab801d0b1e 0x19940aa84bf099e 0xdd42b080c50b9e 0x55e06c80c107e2) (w 0x163c3c3877d0d01 0x10cc2f68079003a 0x55425f848109e6 0x3041ba85cf0cca))) (q (q (w 0x1584062815701b2 0x2140d5415787e2 0x11b41ec84510b56 0x1204267815707aa) (w 0x173c06c866502aa 0x158406280f1040a 0x3161f880c106ea 0x16ac0c78691060d)) (q (w 0x19941168b7c81b3 0x55613e8ad681e3 0x2a2454581070159 0x133c35e843302aa) (w 0x21c07886f70a6a 0x139c2c78349006e 0x133c26984bf01b2 0xfc4228844b0902))))) (q (q (q (q (w 0x362056c665018a 0xf3433285a10b1e 0x41e2cb85c281e3 0x1b520aac7871336) (w 0x7b4010822b094a 0xd2401c826501ee 0x1bdc37c8ad50bfa 0x133c33280c507e2)) (q (w 0x3de1e885950b12 0x6e41a48037010d 0xebc12a85e3069a 0x133c33280c507e2) (w 0x841ea415787a2 0x17ac18184490072 0x55c62f40398182 0x1e1c08380f70072))) (q (q (w 0x5541e885890b2a 0xd341a44039815a 0xde1f88081006e 0xe402a80f11335) (w 0x2eec11140398f0e 0x15407880550cca 0x8ac23a40818072 0x1f6c2528caf03da)) (q (w 0x27842188445006e 0x204056866507e2 0x106c1fc8b8a81e3 0xe40568ab301e2) (w 0x20401c8a7b0062 0x1f6c0ab8c5c81e3 0xc0c21a84311566 0xe405683f101e2)))) (q (q (q (w 0x10413e40398102 0x19941f884330482 0x1045a687da8083 0x27842188445094a) (w 0x2b404080390016 0x16aa01cc66507e2 0x1c0c03d812307a2 0xd441a4822f05b6)) (q (w 0xfc401c801106aa 0x10da01cc665018a 0x4d419283d7097e 0x19941f880c109d2) (w 0x7425f848c8083 0x134c116808680f7 0xf64228844b16fa 0x1041a480e307aa))) (q (q (w 0x164403d80c50182 0xfc433280390b46 0x10401b81c28083 0x19941f880390b22) (w 0x1ec1948466806f 0xd242c88703026a 0x199406080f30b46 0xe61f880370696)) (q (w 0x119c22584cf01b1 0x199406083d508c2 0xe41f880370696 0x1ec264856e8073) (w 0xca438183208083 0xfc4020803880f7 0xe6332803700f6 0x163c2c485350445)))))) (q (q (q (q (q (w 0x199437b87470072 0x1ee1538a7a8083 0xd2402082d316f9 0x199401b803909ce) (w 0xdc2ac8534806f 0xe601b85470412 0x14d2020c5c30a69 0xa9c54440818d22)) (q (w 0x151c01c8a7b0ab2 0xc7201bc0370abe 0x169456b40879572 0x3062a88812815b) (w 0x153c13a82c9085d 0x1e0c09640d98e6e 0x2c23480d881c7 0x2e840278ac081b3))) (q (q (w 0x3c62a685d6809f 0x3ce57d8dbb0a41 0x125a07bc7bf06f5 0x2b040278361020a) (w 0x1c84387837b163e 0x2e0c17d404f873e 0x161a082c0251216 0x203458f41078c9a)) (q (w 0xc02241359092 0xae001802b008b 0x82c01585970dd5 0x162c05883828057) (w 0x3c4163891a82ab 0x8cc3c2892505b2 0x5540d88055122a 0x10cc216802b00c2)))) (q (q (q (w 0xdcc0fa40f18766 0xac03080f102af 0xae41da8a3481e3 0x162c02a867306ae) (w 0x5ee0ed84cf0a9a 0x1bd437f85dd0a45 0x7bc150418f8ede 0x16c09380130176)) (q (w 0xa6c362852b0976 0x1a6434b8a3519d2 0x15dc1c080ff031e 0x246c09c817b0282) (w 0x1f2426781db124a 0x2414179860701e2 0x15342c58055122a 0x554088839f0352))) (q (q (w 0x16e2ea802b00c2 0x33a46218485091d 0x24740058287124a 0x162c0aa81a900b6) (w 0xae179802b00c2 0x1aa009c01304e1 0x215c17f824700a6 0x22fc462882915f6)) (q (w 0x1304621405b918e 0x191c02d861a80d7 0x246a02dc5410e4e 0x13ec1ae83df0c32) (w 0x208c0e78afb019e 0x248c1cf8ac116d6 0x40c00983ff00b6 0x124422f82c505e6))))) (q (q (q (q (w 0x150448f87110e4e 0x16e4808913122a 0x22fc078c2010285 0xe7c31b861b04da) (w 0x16c2928425123a 0x238c03581691202 0x17141c482330a82 0x244c48f8267122a)) (q (w 0x1c9c2cb84910056 0x50202dc59f0e22 0x18429f406b865a 0x14b202dc05b0273) (w 0xce20a1c73b084a 0x55617987410272 0x91a07ac0f51ab9 0x1ebc3f681df0002))) (q (q (w 0xdec09a836106da 0x247c38888ff0466 0x22fc57d88c70f7e 0x310a0b4c7270c36) (w 0x3d448d8169011e 0x20a424882c503fe 0x2d2445f8afb118e 0x55410888c3117a)) (q (w 0x244c2cb89150c36 0x14bc09c87270056 0x11c0b4408f80b6 0x188c0f8859f05f6) (w 0x175448d85eb0cae 0x20a424882c50ebe 0x844393861b118e 0x247439d842501ea)))) (q (q (q (w 0x22fc57d8155011e 0xac48987270c36 0x14bc09c8267122a 0x248a023c59700b6) (w 0x191c48d891d0c42 0x99c02386410c6e 0x165c01581391226 0xbfc6708616808f)) (q (w 0x87c3fb8abb1692 0xa4c4918c670d52 0x24740fd87310b8a 0x1cdc3a386290016) (w 0xac2a7838912e6 0x246c1ef829680b7 0xe242ba897300b6 0x1c74005854f123a))) (q (q (w 0x244c1338915124a 0x165c162802b0766 0x184075405b808e 0x6f2023c04700b6) (w 0x80a02dc97d0016 0x165c189408f8062 0x3d62e0897c81d7 0x162c2cd804719d1)) (q (w 0x2452023c08f00c2 0x118c547408f8466 0x11c191413994aa 0xb920b4c91502ab) (w 0x165c0b4417b808e 0x63e36e892482d3 0x162c0aa85c519d1 0x49c6be41b98b36))))))) (q (q (q (q (q (q (w 0x7400b802108e2 0x72c0e382a0824f 0x19da0e1c46701f2 0x1c1437a86d5188e) (w 0x32fc3b741c78a4e 0x1e8c29141cb988e 0xf140e586f50ece 0x13b41c082a105ca)) (q (w 0xf140e341db8306 0x76c05d82e50702 0x11c1b984ed0ec2 0x6e40938c250982) (w 0xac0aa858b0b36 0xb940e540bb85e6 0x26421382e70542 0xe0405d80f90386))) (q (q (w 0x167c0b484f3008e 0x162c2cd81b9024e 0x266179802b02aa 0x1b4c34882e50ced) (w 0x1c1421283c50daa 0x309404c80130a4a 0xbcc0dc81270982 0x11c1b981550056)) (q (w 0x33a204cc59b0b16 0x55404c81a9184a 0x246a04cc59b0b16 0x11c0ab40bb87be) (w 0x186204cc09902aa 0x27c12440f9839e 0xb3a093c45f006a 0x7f409381e9007e)))) (q (q (q (w 0xe043b786fd0eb2 0x11c1b98924807f 0x6c0e1415782aa 0x246a0dcc01f002a) (w 0x50c48e41c3977e 0xbf417d810303f6 0x50e0e186f109b2 0x17640a0838f1226)) (q (w 0x2bec46388290132 0x1c3c3938745117e 0x5540238373031e 0x5a40ab817b0076) (w 0x2ec27d41c78056 0x141c9880a8177 0x74c29041cb85e6 0xe741cd81cb1236))) (q (q (w 0x50c26f80bb005a 0xf1c14889130386 0x2bec4458139038e 0x231c45f88291002) (w 0x63c1c0803b0e8a 0xac0aa804706e6 0x1c3c393817b0282 0x17642f0816902ae)) (q (w 0x1a94621402d8132 0x167c0dc802d02ae 0xe040aa816909e6 0xec4369403b808e) (w 0x2ee49186910ee2 0xec1e383a30f0a 0x177c2f0815705e6 0x167c0dc802d0132))))) (q (q (q (q (w 0xe040aa816909e6 0x41a01dc24b008e 0x7e4082410783f2 0x11c1b9818f048e) (w 0x20a4387802b02aa 0x186c45f8afb118e 0x5ec0a0864d02d2 0x2ea082c1570e4e)) (q (w 0xa4414f83c70746 0x17840bd814105e6 0x6e401680990bbe 0x5540b484f30b3e) (w 0x2ee12580470702 0x1c12380cd11fd 0x1a7c0fe8126800f 0x25cc33e803f067a))) (q (q (w 0xbcc00282210436 0x1e9201fc3810372 0xfc0f087ed020e 0x13cc17980050076) (w 0x17b404c85df0bc2 0x1c4638801005a 0x193430d88bf15f6 0x1244393817b0282)) (q (w 0x63c0ab870f0b3e 0x5a4015804706e6 0x2d44b9403b82aa 0x7ac10e809100ce) (w 0xb0c15080e5039e 0x19b4404403f85f6 0x1d4c212873b037e 0x19f4165891d0f66)))) (q (q (q (w 0x32401f81fb03f2 0x40c2f682f3000a 0xf1c1c78105016e 0x166c01d82910176) (w 0x2642ef85d90bc2 0x20044148381005a 0x22fc57d8007118e 0x5ec0a0864d0c36)) (q (w 0x1c3c2cf84910e4e 0x11c1b9818f02ae 0x160aa81690056 0x412380d311fd) (w 0x11c1b9818f000a 0x167c387802b02aa 0x186c45f8afb0922 0x5ec0a0864d02d2))) (q (q (w 0x55448f81570e4e 0x33a40aa802b1226 0x60aa859b0b16 0x402283730625) (w 0x6023816909e6 0x14b2002c40d07d1 0x124a003c523025e 0x3c4fa402b8c5a)) (q (w 0x4fa016c9f713e6 0x52c5c4403b8aa2 0x11a42d4403f8e36 0x5d448b404588be) (w 0x10ea048c741008f 0x33c45f405380a6 0x2de0488376816b 0xc0422986650809)))))) (q (q (q (q (q (w 0x3360f281408177 0x172011c0231331 0x33cc68040d38aaa 0x45408d8a44820b) (w 0x14f41ef8028820f 0x3c01940298c8a 0xe452740338a16 0x81c0a0403994c2)) (q (w 0x35c5a482b4822b 0x229c16389651112 0x27dc1f18a7e824f 0x4fe0d28c548273) (w 0x720a1c6950da5 0xe20a5c5a10b1e 0x232453f889d01ee 0x1c441968141004e))) (q (q (w 0x2a1201cc91913ee 0x4e41bf869105c6 0x4419683350282 0x246401c8433085e) (w 0xde467e838106ba 0x1ad43538387127e 0x264463f86b31502 0xe1401e4039880e)) (q (w 0x264463f86b30072 0xf654385b70073 0xf7c45f80f31195 0x50432185410c36) (w 0x11245928ccc81e7 0x26443818581106e 0x172c66640f78cb6 0x19945a641398b9a)))) (q (q (q (w 0x199c57f4155899e 0x5a632d8d9882af 0x1b843718b330bf1 0x155443083df01e6) (w 0x1c3401888870a5e 0x50442f81d70c86 0xfc1268db682eb 0x2f9c34480d70206)) (q (w 0x7ec22d8117058e 0x3cc1608169037a 0x5d404982f30e4e 0xc444383d90516) (w 0x1184236846707aa 0xfe0a0885f03ae 0x165c06bc7871169 0xcea01fc03f10f2))) (q (q (w 0xa4c17641178646 0x51c20141698516 0x8a0a3c00b0526 0xf4c285828b0786) (w 0x25ec0b4888282eb 0x5a665e83d90516 0x5ee01280011145 0xa2c0b486510045)) (q (w 0x51c176416987a6 0xa2c0ba83d30ebe 0x63e3c48a44828f 0x100c0a385971355) (w 0x51e1e9817502d2 0xbb40b4c4ad07a5 0x51c44380311106 0x35e0b48a4501ae))))) (q (q (q (q (w 0x1ba0a3c031110d 0x6740bd88b5065e 0x32409a41699106 0xc5c2a588a31816) (w 0x291443087250a86 0xc8c198865b03ae 0xa2c31489050046 0x22d406b82e910be)) (q (w 0x11c20bac14102f6 0x8c39280e70b1e 0x26220d2c1c90516 0x16840d2417582ea) (w 0x220c4c4816902ea 0x3cc4304169833a 0x67c52287210786 0x217c19183310046))) (q (q (w 0x22c414580d705d2 0x220c0ce8169025a 0x8c196803e8047 0xc8c1988a451106) (w 0x18a42a18134807f 0x180c0d58861039e 0xfc0ab84b50d22 0x152c0498c0b0192)) (q (w 0xcc45228031110e 0x5ec45a8ce90646 0x119c06b83d90516 0x220c011846108da) (w 0x1cdc0948528807f 0x3cc3cf8a4481e7 0x165c2a588b51816 0x8c1eb83d501ae)))) (q (q (q (w 0x51c01f887b1106 0xcea01fc8b11106 0x19cc0a040f382f6 0x1e1c07988b48253) (w 0x1cc442840f39106 0x7ec42f82c508b6 0x50419580930a52 0x35c1ec83330aae)) (q (w 0x16c43c83d707aa 0x3cc4be87370516 0x220c236803f024a 0x22c4011846708c2) (w 0xfc36888b0807f 0x24e267816c80b7 0x8a048c0310121 0x15541704023803e))) (q (q (w 0x362e6800c81af 0x4e2079c49d07c9 0x73404641258b8e 0x4d639683f6811b) (w 0x145a09cc7271581 0x117c3a4414784c2 0x5a62b085ce82af 0x9b20b6c71d06f5)) (q (w 0x103409f41758e4e 0x5ee38e8502827f 0x30a013c62f004d 0x1db404340c38e2e) (w 0x6763be803e810f 0x5020cfc3330281 0xae40a041a58ce2 0x6e633381408357))))))))) (q (q (q (q (q (q (q (q (w 0x5020dfc65d0281 0xc6c0a04085810a 0x50617781408387 0x7b20e3c2110419) (w 0x84415e41c98422 0x22610880888397 0x1ba0e6c2110621 0x419d406f80b6)) (q (w 0x2914441806f116a 0x16c0c7406f80b6 0x16c186887a80b7 0xfe01f806f1146) (w 0x16e2aa808508a1 0x284c50580c51419 0x214094845080df 0x231c3df8b88831f))) (q (q (w 0x76e1cf813883a7 0xfa08bc19d022d 0x2914198887b0f06 0x127a01fc8b1022e) (w 0xcc450a41178e1e 0x33620cec00b123a 0x14c10e41df8766 0x14e42987f900da)) (q (w 0x1b6042812908a5 0xfa042c5c501e9 0x5e010801d002e 0x1c8c6128d6101b2) (w 0x1714341401d8a9e 0x2c1a1859b037a 0x242a010c5790baa 0x76c4fb40f5804a)))) (q (q (q (w 0x148a0dec103023a 0x12fc2b984eb1442 0x1cec2aa816f0946 0x28fa0edcb51083e) (w 0x76c309879501ee 0x1cec20f81c516a2 0x2ea07bc5551322 0xab445a8837097e)) (q (w 0x26442448d4f0a52 0x284205dc6130aaa 0x2a2c026878900d6 0x3dc5408a7f0efa) (w 0xe7c2aa8613049a 0x20ec05d873f13ee 0x288429240bb82de 0x63c25f83f50c26))) (q (q (w 0x1b62aa816f00da 0xd741c3816d127d 0x1df43c48a11047a 0x22bc4118b270a6a) (w 0x2a04219839f00da 0x31453085ed01ee 0xab441b83a480db 0x1cfc08e8c1d0a52)) (q (w 0x5bc332806d13ee 0xba036c5551322 0xf7c061418f8fb2 0x76e69d8d4e8187) (w 0x71a0f0c3fb1815 0x49451041e58502 0x4942d0853483d3 0x2464198849883d7))))) (q (q (q (q (w 0x28c50841ed9422 0x1c2d781708147 0x1cec212815b02ba 0x6143f184f5068a) (w 0x6f41fd882714fe 0x139416281030c26 0xe7c444881507b6 0xf046238184800f)) (q (w 0x368409d86f50e76 0x257a0adc06b0646 0x311a003c119000e 0x6140448691054a) (w 0x56c37a873b087e 0x264444480071b42 0xedc28483db03da 0x14d42d2893f0872))) (q (q (w 0x1ac19180a313ee 0x150453084e50a5e 0x28441988a89149e 0x101c03240079232) (w 0x1dcc1cf88c912be 0x2464191852f115e 0x22605189f71422 0x1940adc1bd12bd)) (q (w 0x2a0439d84251b42 0x1c55d8b490112 0xc8c2978535076e 0x19342a08a6109ca) (w 0x24641988a8900d6 0x14d2003ca4f1422 0x1c4af800d0296 0x293c297854114c2)))) (q (q (q (w 0x284448c83311512 0x226004814a801b 0x17440aec4a90bed 0x163c34886a50112) (w 0x1f640178a7f0a6a 0x2094593888b0f6e 0xe7c03588af1046 0x105c540800d02de)) (q (w 0x150453084e5000e 0x7b42978991149e 0x2a2419180a313ee 0x1e50889190662) (w 0x31405d81eb12bd 0xcc4544832303da 0x108429280111422 0x14bc48c811b000e))) (q (q (w 0x53c06482c6801b 0x29fc05d8aeb00d6 0x28441988a890646 0x4405189f703da) (w 0x46c00384210a4a 0x34530852f1232 0x257c59281248113 0x2a24191806d0cca)) (q (w 0x1e40f68a110662 0x46c00384210a4a 0x2a0205dc52f1232 0x2ec68380890cb6) (w 0x4403c8421001a 0x1c0f689190a5e 0x4643428572801b 0x196c4af803f1a16)))))) (q (q (q (q (q (w 0x3dc0e2841f0e76 0x24641988a890a5e 0x3400381ed1422 0x257c575826880f3) (w 0xe7c2bb806a8113 0x298453f80af0112 0x11441f983f50086 0x2a24191852f00fe)) (q (w 0x27dc50889190662 0x1e454080070146 0x2a2c026806a8087 0xe7c0368a7f0efa) (w 0xc8c05189f703da 0x1c50883311512 0x184c12680791502 0x13629789190086))) (q (q (w 0x19c53f83db052d 0x132459281230896 0x1344af806b024a 0x22d429284890dee) (w 0x1c4429780430c26 0xc8c05189f703da 0x284448c83311512 0x1e4540800d000e)) (q (w 0x10e41638a608087 0x3304041404d8192 0xe7c45786db104a 0x874033804d0112) (w 0x7ec53f81d712ca 0x14bc31481290cca 0xc8c05189f703da 0x284448c83311512)))) (q (q (q (w 0x1e4540800d000e 0x20e08288ae80db 0xc8c31585e700d6 0x2a401c86cc8177) (w 0x12d4046869107ea 0x18e404185e50a6a 0x2ec53f80c500d6 0xc8c05189f703da)) (q (w 0x284448c83311512 0x101c03c8a81000e 0x722054c06d0086 0xe436740bb8cf6) (w 0x14d404686910d4a 0x1b402181ed1322 0xcc454480070146 0x222003ca111232))) (q (q (w 0x2594026821d00ce 0x7ec0038a7f03ae 0x2a41cf806b0c72 0x27dc00680791502) (w 0x2a24191852f0146 0x10450889190662 0x284448c83311512 0xfb43328358800f)) (q (w 0xe63c48006801b 0x2594593888b031d 0x22bc53f8823104a 0x24422c86d10cc6) (w 0x14bc18f89f7072a 0x330c0058a81000e 0xe45448a8b000e 0xe601c8a89033e))))) (q (q (q (q (w 0x10e0eb82ab114d 0x1c1d98d510071 0x13940ed40079232 0x142c19880968073) (w 0x2a242858040809b 0xc429a4041809a 0x343c5788918809b 0x7a466f40678866)) (q (w 0x2bc20f805700ce 0x121c02683bf0102 0x28440d586290dae 0x51c29a404d8f12) (w 0x18e43218a8114fe 0x2462033c7891422 0x1b620f805b80b6 0x14d42e18691015e))) (q (q (w 0x19c0d586d7009a 0x13631487891422 0x234367803d00b5 0x6ac31480af0d22) (w 0x12d201ec6bd0b86 0x31fc3b7405b8bd6 0xf2033c6c70d66 0x18a429a85c300da)) (q (w 0x14d201ec7891422 0x190c5408a7f00b6 0x327201ec03d0c72 0x33342e184eb0af2) (w 0x16e29a84bf0992 0x15e448c86130a49 0x170c02d80af07ea 0x12fc2648ccd0a6a)))) (q (q (q (w 0x13401e84470882 0x33343ab8066807b 0x1a4431085130d9e 0x17ac29a85c3028e) (w 0x19040d58a8114fe 0xf4527864d0c6e 0x1e2450886291322 0x126c3d1403d96a2)) (q (w 0x148c6668cfd009b 0x1bd437f87570eb2 0x14b202dc9910ede 0x121407c406784c6) (w 0x29846b880d50e26 0x1b649f8691000e 0x16c6d0812502b5 0x170c2a585a1076e))) (q (q (w 0x1bfc37a86910646 0x26c035405b988e 0x1b45408b410fba 0x1dc4046805b1172) (w 0x27dc19183b31322 0x16e4638829062e 0x2bc403280f712bd 0x33342908425149e)) (q (w 0x298401880070b26 0x75c54085c30b4a 0x20042d3806b005e 0x22fc44588c70f7e) (w 0x16c53f88bd1692 0xf418b89f71092 0x2d4448c8323000e 0x87403482a880db))))))) (q (q (q (q (q (q (w 0x65c065867d175a 0xd140f9836d06c2 0x11dc40084f503ae 0x24fc03582c50f7e) (w 0x231c02d8a7f00da 0x1c8418b89f71092 0xf40038a83145a 0xc8c1d98b510d7a)) (q (w 0x1274408405b9232 0x1dac1db804d09ae 0x1efc0b68a610eda 0x170c0038849118e) (w 0xe1c49f835d0646 0x17cc4c88c7f055e 0x257c0de852480d3 0x13419b8065093a))) (q (q (w 0x29842a5876d076e 0x231c41487bf02da 0x1a439f89f71092 0xe1c63f893f055e) (w 0x2464191805b06ba 0xf400389910b86 0x1e5af853516a2 0xf638880b5021d)) (q (w 0x8e00a801b0045 0x16e38881d31091 0x1a44318808d1171 0x14b2034c6a50ca2) (w 0x134033406d893a 0x1e3c3800680cf 0x231c41481fb0681 0x5a03cc8bd1692)))) (q (q (q (w 0x292040c59b0b16 0x240ec82310512 0x109417a85510fa6 0x944f940898b8a) (w 0x2a9204bca0d0002 0x1c2588001004a 0x22fc07881748137 0x15043878849073e)) (q (w 0xf40dc40a38c6e 0x25c6238b4d06ba 0x26c04084c10f12 0x229c0e1403d800e) (w 0x219c01e888d1426 0x1bfc26c870509fa 0x28c4f580c1023a 0x1714248870f01aa))) (q (q (w 0x15042ea8457142e 0x30940d18955012e 0xefc040809b0aa2 0xf63c480070062) (w 0xe7c05c809d00f1 0x27aa03cc8c71052 0x1eec0878079060a 0x30940d18955007a)) (q (w 0x1714390870f0aa2 0x26c01883bf0102 0x18dc00380970a82 0xf63c48a0b142a) (w 0x6e406680870f9d 0x2432043c75f0046 0xfaa01ec789007a 0xefc01e80978002))))) (q (q (q (q (w 0x3d201ec0070062 0x1ac4044890d0002 0xc41df803d0102 0xf604d80070f12) (w 0x1c05885c501a5 0x1d7c01180ff121a 0xc41df803d0102 0x1c04b80070f12)) (q (w 0x1c2cb8031077e 0xf626082508047 0x1f61e4807d007d 0x249a04bc02318bd) (w 0x8c450409b8046 0x28e0d887fc813b 0x1648e80051225 0xfa052c55d02a5))) (q (q (w 0x5600f80150036 0x2aa00dc77d0135 0x1df4343401f8046 0x25a201fc023000e) (w 0x1df45508a0500f2 0x1c8438887450046 0x26e011846480f3 0x313a054c0231899)) (q (w 0x1ac00d40ab8046 0x29c4b440af812e 0x5b2053caa1140a 0x1df405340b586e2) (w 0x2bc37988c71052 0x1ac04b40b98b8e 0x46421e81788183 0x5c2bf807903b2)))) (q (q (q (w 0x6dc01f8c250e46 0x26c00f809d012e 0x2bc05580a90a82 0x2e40118c39000e) (w 0x1c04d80a90a82 0xfe39080ab0046 0x170403cc595002d 0x162400b40b98b8a)) (q (w 0x29605285950982 0x1624062cc25002d 0x3262a281a90caa 0x6a065c02318a1) (w 0x27404b8007014a 0x1dcc23e40cd807e 0x2d243be8aa1115e 0x231c45e88290a32))) (q (q (w 0x2ac011853b1092 0x2e41df401f803e 0x32c00380af003e 0x7e06685af007e) (w 0x7c01fc3230035 0xc5c04b401f812e 0x1e200fc01b003e 0x1e62a28c250b12)) (q (w 0x1634328837f002d 0x13d44a681cf152e 0xf1c1ae816d00b6 0x274612801f012e) (w 0x231c3df864d000e 0x1c8405585410de6 0xd7c08b405b8046 0x7540fc88070cfa)))))) (q (q (q (q (q (w 0x1cc110821f03a2 0xaec67e88fd067a 0x63400a805b0522 0x2bec400864d1556) (w 0x20a40658135117e 0x2a42a086f3118e 0x26c06087210156 0x6dc04e80230d0e)) (q (w 0x16e00d8007012e 0x16744a680d5009d 0x1ee400b816112d2 0x16c1c781390206) (w 0x1cec555818d0196 0x231c3df8829003e 0x26c61280c10de6 0x25c0db809d0d0e))) (q (q (w 0x2a42a0801b000e 0xc5c01187210156 0x5a00fc01b012e 0x64a027c5890b92) (w 0x193402789690226 0x16541df853b0182 0x8c00f80a500f2 0x6dc38880ab013a)) (q (w 0x7e00380970036 0x30942c6859d002d 0x1df400f405b836e 0x24a00fc097007e) (w 0x24e2ac85e30b12 0x2c4168848b002d 0x12a400b409d8a9a 0x15642ca809305a2)))) (q (q (q (w 0x1b546ac809d0136 0x133c04b81290356 0x7c00380231142 0x2a8422d8a968157) (w 0x1fec332877d014e 0xb4400b8485091e 0x15340b180b1013a 0x2284267809b0152)) (q (w 0x1c01184dd0196 0x26e0558097003e 0x29c55085f5152d 0x97c32d877d129a) (w 0xb4402780170952 0x16540498599006e 0x32c055809b0ab2 0x1c45084cf09ba))) (q (q (w 0x7e00f80970046 0x23fc48e87ad1235 0x7c0db801a8047 0x25c01f8097000e) (w 0x24640208a70800f 0x27ac191890a8037 0xfe1628050803f 0x2a2a009c01306a5)) (q (w 0x1061b48367042e 0x25f2028c1d70a41 0x2abc049c62102ae 0x25e322864b152a) (w 0x2a0204dc6631775 0x133400b409d8b3e 0x70c50140a78986 0x40c08e86e88153))))) (q (q (q (q (w 0x17c093891c8157 0x13429640af8016 0x40128a028163 0x16a05ccc15004b) (w 0x18460a405b8aa2 0x16c065caaf0183 0x3361988cfa80b7 0xb7c10f80731415)) (q (w 0x2e8450988250f6e 0x1ca40fd80dd073e 0x2554069c6a90c6a 0x148a06ec8ef05ae) (w 0x1bd437f804d02ba 0x1a443528c4719aa 0x2b5c078c015070e 0x5412440f5952a))) (q (q (w 0x3e600a831c81ef 0x33f207fc01507dd 0x5441b410f802a 0x45e00a86a48227) (w 0x28a070c01501c1 0x5403440a3802a 0x1a607781e0802b 0x2492077c2c50689)) (q (w 0x762065ca1d0196 0x2d5c065411b901e 0x30450e40cb83c6 0x48e56989248183) (w 0x5fc54a83bb188d 0x101c21e86f507c6 0x2a7c52d85250a4e 0x4642858bf909ca)))) (q (q (q (w 0x1002092c9250342 0xd74605813b188e 0x49405080e10dea 0x4640d08c650a4e) (w 0x24945fc84e50196 0x3cc36940a18a16 0x41c02687050a4a 0x2a5403481170d22)) (q (w 0x259c1cf88af0bea 0x48c2d0897d0142 0x2874065894b0b1e 0x29b45fc8a9f1406) (w 0x2a2456b850b124a 0x185420583ce80d3 0xf841ee86ed0c02 0x207459d84fb176a))) (q (q (w 0x33c0b68823112a 0x14f406a8731058a 0x4dc09583a68143 0xa340e483c70022) (w 0x323436986bb0472 0x121424086f50dfe 0x1a446238d71008a 0xdc45594011822e)) (q (w 0x2a54050835d0022 0x48c09381fb0c76 0x2494553806909e6 0x287452d80cb1296) (w 0x4654f8a031512 0x208c593825b1195 0x6241cf812105fa 0x302c2d7896707b6)))))))) (q (q (q (q (q (q (w 0x38440c80650206 0x1cb405984251b42 0x24c20b8097152a 0x29b42728bf90b1e) (w 0x32c4a589250a16 0x11639d82c514b6 0x14f400a80c71529 0x252c02284f301aa)) (q (w 0x2b5c50e8a5b0196 0x2a2450180110246 0x4650e8925062e 0xe7c3b9811b12cd) (w 0x205455d8b49115e 0x280c569863b02da 0x29b44a5837114b6 0x2a7c0db80cb00f2))) (q (q (w 0x249400880611566 0x1a142d64045943a 0x1842a8811902c2 0x1dec2d7872280cb) (w 0x187c3dc86a7002e 0xbec17e81f10206 0x1cb40328967073e 0x234c2f586510e96)) (q (w 0x30c40a8a951576 0xb1439d8ad302da 0x29b41be8a03008a 0x2acc612807906e2) (w 0x442a88061036e 0x32c4a58925143a 0x1163c7801194b6 0x259a030c5970529)))) (q (q (q (w 0x1f4c0d188fb0116 0x336c24885c5184a 0xd9c0658a43154e 0xa5449285511296) (w 0x207455d82eb0722 0x29b406a87e9102a 0x44162894b00c2 0x19654f80451512)) (q (w 0x2a2022c0451511 0x42034c92500ca 0x336a045c04500c2 0x1e0c0f88ab301ce) (w 0x1fa440a8abb16f6 0x280c162808b14da 0x249403481c3037e 0x1144a580110196))) (q (q (w 0x97419381ca80d3 0x1f4c36986ff0ede 0x21438284c11b42 0x32c348859b19b6) (w 0x47402285510766 0x10c54a873f124a 0x252c008836701aa 0x280c0458a6d00d2)) (q (w 0xa5454f8a5b00ca 0x1ac404440438022 0x1140658cdb00cb 0x42021c043124a) (w 0x460218ab30f06 0x2cc1cf80d712cd 0xdc54a85f5115e 0x44065894b124a))))) (q (q (q (q (w 0x6044b340379406 0x22bc319839f0206 0x205455d857f128e 0x3394147828d02da) (w 0x1b3c239814d06ba 0x45c348808d0dae 0x3541638a950cca 0x32c4a5803714da)) (q (w 0x2a7c3948a1d0022 0x2a2456b81231406 0xde4928a1d062e 0x343eb807f0175) (w 0x77c01b400d8cca 0x44c67140379512 0x46434281b319ca 0x10e0e2873b0aaa))) (q (q (w 0xa6427281691489 0x39c1564045838a 0xbec17e81f10206 0x2a5407788151576) (w 0x114536801501aa 0x1cb41cf87811566 0x15544a58a03058a 0x10c4b3873b0cb6)) (q (w 0x28745698a89083e 0x24940658011006e 0xab43818448808b 0x1cec2aa811d0b06) (w 0x1e3c0224069883e 0xdc0218a8900d2 0xde49280cb0022 0x57c54a82c70c9d)))) (q (q (q (w 0x854612897d00d6 0x24942aa80cb036e 0xdc02a8a6d01aa 0x10e54f894b0022) (w 0x2494055852b19b5 0xdc02a8a6d1296 0x10c50e82950022 0x16142518a448087)) (q (w 0xdc2678043038a 0x249406580110aaa 0x1bd437f80b08023 0x1a446238c6512fa) (w 0xe1c2d38593022e 0x1340368066806f 0x335409786f50dfe 0xe1c08b8691188e))) (q (q (w 0x49c3c08a951566 0x2a7c2a58a6d0c9e 0x24940088a1d14b6 0x49c07a40438246) (w 0xc5c50180ad14da 0x2a7c00889250086 0x77c0918a1d14b6 0x8da021ca8903c6)) (q (w 0x9c137824f0736 0x2a541c6862f0aee 0x169453680f10e3a 0x280c0ac8aa71566) (w 0x24940088a1d062e 0x2a240f187810246 0x24940218555153e 0x1e0c09140278216)))))) (q (q (w 0x10e008859f1566 0x2494008805b004d 0x30943ba40459206 0x9c0d68551008a) (w 0x48a013c9250022 0x23ea022ca8903be 0x2a5466781d70052 0x169c2c9803712fa)) (w 0x249408c80270022 0x2b5c00885a514da 0x78c0228a8914b6 0x298612)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139103321989175),(1,16979255381),(2,59487618260805784445867394218538229801),(3,121),(4,8191327264457945718919),(5,2040039),(6,4888630236117096936823538732933161),(7,123703179010133),(8,1117010915557834805),(9,310373412108455312254478012013424579633205),(10,9335137995816192082113),(11,14631420108),(12,70125999554385140944257157),(13,15034138720),(14,9187564039927511048352),(15,100059853537332),(16,1121520017239670886),(17,4665518756651513637537163470250006),(18,1139547060267655288),(19,1117019165854466101),(20,74961665925835912429633589),(21,13134568225872584286281),(22,7896161326732369723446),(23,7261984144513478249273217291558953),(24,2072663),(25,614086268942419310728731877461),(26,515044718053547161499015979150),(28,609136020532996767301737037958),(29,8302003220899375030417),(30,623994625882498191004993708185),(31,11363757329598632009769),(32,8265100664523429748789),(33,9150598488681649446952),(34,136354475212840),(35,14362280022),(36,16710631478),(37,54504960150234700260387877024921362500),(39,1013432526000717983),(40,1032473428561955796015093555241),(41,1029997548003702126206439948295),(42,123709488275657),(43,1085494517682479280),(44,40047699461569066235614544853124833440),(46,8191327264457341804697),(47,136902150914102),(48,1117016416941178945),(49,16711606336),(50,8892371098751414689945),(55,7084238830028674629696),(56,2109625641027444592700024500305942),(58,138555177050177),(59,138555175993409),(60,1085491219684565152),(61,136353804124257),(62,72846230253995293899169938),(64,16980385998),(65,257522661627091298389806456873),(67,76473450452707501073137704),(71,954848893110493205),(72,16980582614),(74,389300641935207681905832873525591345864708),(76,9335065929974877265975),(77,1121528813736091861),(78,1139537160098857056),(80,144297005627751487650929162174600004812829),(81,8301904132362797957277),(82,8892344075504248692889),(83,123709689569425),(87,616552475843180891461655109673),(90,11363757346091440709661),(91,1753174),(92,1117016415599001713),(94,1121531562716569815),(95,2474746160557239841457292339200020),(96,74961702819298218708181056),(98,72846082648518057526919328),(99,30528623955072463600427028),(100,8892344071655957995679),(101,136355549732984),(102,136905305038945),(105,2776735451956378654357961950839123789626990609),(108,1121520016971981000),(109,9076770979996205965335),(110,2776769484016203682642214882693428248712749097),(111,84122639949876),(113,5839167553),(114,9335083923479846879284),(116,4888650045273899197649841059971124),(117,1139547060267827320),(118,9150598493085333971064),(123,12483674284),(124,139100905914420),(125,138552693874844),(126,762639980793634386975482355762),(127,9335178533707510562868),(128,138555176132704),(130,93997819861729392307134505),(133,136354475212865),(135,132504104681649),(136,106113677393950),(138,16710533160),(143,626472622171562598313636397176),(145,136347495432232),(147,31133566480225694770438185),(150,8322211925),(153,1135044005563695168),(154,1396146124611772457),(158,138548733771828),(159,31133566489232894025056287),(160,10268082216),(161,8892402626147359522989),(162,16643792948),(164,76473745654667421163258044),(165,139102516789383),(170,9335137999664482885833),(178,138555176222785),(179,4169428086949006450729),(181,1121528258879160374),(185,1085494519158644788),(187,103669226418631032005124134),(189,217903139613488559253786796037),(190,711652309847171095),(193,12013690932),(197,72846082630497610763542661),(198,67),(200,89464347903048400192700433),(202,67102467042792163320004636),(204,16711688246),(205,9335137994716411928752),(206,16710942784),(207,16711360552),(210,136905372803112),(224,1121518367436087446),(226,1040449724912705683),(227,819750800901324841),(228,774709854475821097),(230,864791194214244393),(236,1013428126947205273),(238,255042247670882120309248696351),(241,136355549806712),(242,819752450168766505),(243,14362550358),(251,5132046384832707632478020478599223),(263,139104865665144),(266,8892344073854175944857),(268,31132976094333447778410525),(280,71939609662750368669941926),(282,1121501870599700534),(285,1121520016568582240),(287,1121520016568352833),(289,3800484190580992712745),(294,1130522268155822230),(299,136902083084342),(300,1013398437112578076),(307,139102583947416),(315,1080990367828746281),(317,37783211971508552973328425),(321,1139547059461750880),(329,1121528813736173783),(334,16711606324),(347,8892375591354986143917),(351,13208422760010325221414),(358,6510272597),(360,1013430327178821792),(363,1080969473349263401),(364,16711688232),(366,68627683121558699099494753616242483238),(367,136904567349449),(378,72846562295392469364818062),(379,8376907544552654404374835960995895),(380,1396149973036613654),(386,12282175540),(389,37782178881774034973245469),(391,139100906020916),(393,1139547059529613432),(394,8486484173537817460935),(401,12953264180),(415,1139528367697477686),(417,138555176222816),(419,136902150586440),(431,14647097636781151133702),(434,8523409190181364228249),(437,2109551357672841624852033526038545),(439,12618036867212637823049),(441,16711688244),(470,105565935550622),(485,262470492295739760873408970758),(508,1117016416941883512),(519,217903744076398367667885776903),(520,136903425425462),(532,1121516718168203417),(533,1013423729102020761),(534,131948912115776),(556,136904768684247),(567,136352327729239),(573,70126110225840185393356998),(586,2190757759251175719960894901755945),(603,1032478869355378396349382189109),(604,136347764326487),(631,103064763508823717417771046),(634,11363649245956488470569),(639,136905304703040),(646,16107700376),(647,2475676756727030871907466699316289960468070408),(648,1121528813736100055),(650,131956429291616),(664,16710901812),(668,1121506268646277172),(698,8053588008),(701,31133566480221296723927081),(702,255042247670882120309248696342),(706,8892371098750474723463),(772,1121506268646277184),(776,103366958029716727928602697),(786,8892344075503443386521),(807,1116998820728602678),(810,8302007728900068868255),(855,13503521126143398363182),(863,37783433354946639397535773),(872,16711360564),(901,1121528813467656393),(936,1040455223679312073),(952,1139543212245352635),(954,1117016416471720056),(984,1823994134176776196),(987,3481897),(991,3547445),(993,136902083084340),(994,8892393607403165581487),(996,136905372655817),(1001,8892344075504449691793),(1003,1085493418036633764),(1004,3481959),(1009,3514655),(1010,136904768757975),(1011,1013428127551529113),(1018,14610375307411482837058),(1023,1085494517682479270),(1024,3547433),(1025,1121531563320582360),(1029,1819512527466643500),(1044,3547447),(1083,8892344075504450134176),(1093,3416421),(1100,8302007728900270194847),(1107,107598198429891477224464425),(1111,11437445230550093045801),(1200,232759326963785807757710770198),(1205,138554573062240),(1209,900803498021822473),(1211,1139542662220480540),(1227,136353804632183),(1250,131956831207489),(1279,1013423178742210624),(1310,287228385538451353318900097044),(1314,1116972980930379896),(1316,15033630785),(1323,8892344075503443116185),(1373,3383607),(1377,11437373172956055117855),(1387,138555109081185),(1401,2941271),(1424,16107372641),(1427,3416373),(1436,1396163716931960863),(1437,3514709),(1441,9150598493082314055800),(1444,3383655),(1451,136355548954689),(1466,136903425425460),(1484,68009715161149554038136982),(1487,16710983744),(1492,3514711),(1499,16912679009),(1501,136904768676053),(1506,67102393593621030745907350),(1512,15089819494550180372486),(1537,138555109671032),(1554,8892344072205848141984),(1558,103367511454560235886788630),(1563,12886147197),(1571,1139548160853319868),(1580,93091014645392451370721300),(1582,136352327770232),(1591,16912678977),(1619,9187564039927510933664),(1633,16107962433),(1642,1139547058992291960),(1644,16644571233),(1650,9150670547930928717944),(1655,564566552341255224669725327508),(1660,31133566412661804285370376),(1661,16107700321),(1663,16913399905),(1664,108202698242201285109932073),(1670,138551350796352),(1671,574473094970082798742581878982),(1678,16107700349),(1680,8302007724501753921695),(1704,15033958525),(1744,9076770979996205965462),(1764,9187491980683265704089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2687892 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1abc25987f50ef5 0x335201bc8ab0096 0x4d442780370922 0x214c46b835f17a2) (w 0x14406380531046 0x16d40eb864507be 0x14f454a872d073e 0xc5c53680151406)) (q (w 0x2a9c521850b0b4a 0x4435e80270c0e 0x259c50e8ad7124a 0x2a2402281e30052) (w 0x304014c10b14b6 0xde5ab8aaf124a 0x71a021c0430051 0x2417a82310512))) (q (q (w 0xd9435884250b8a 0x154401b80430eea 0x9c00889250052 0x343c2c98ce48013) (w 0x15542d285a7002a 0x2acc66c865b083e 0x9c06580110f02 0x4654489250012)) (q (w 0x1d442c280191489 0x107c065865b0022 0x9c0048555038a 0x2c8448c4009924a) (w 0x23fa008c0090a9e 0x145200ac35d0142 0x26408040198b2e 0x248c48c83191216)))) (q (q (q (w 0x2459080110a1a 0x440cf80088023 0xcc40668514804f 0x23bc16b80d28053) (w 0x68c0da80dc806f 0x10e198800b142a 0x76444c86550629 0x37240538036808b)) (q (w 0x237415f877b0b5e 0x22bc41288290fb2 0x10c0228955073e 0x1aa418f89eb03f6) (w 0xcc42ab8a150e52 0xde06c800b04ee 0xda021c1a30089 0x4400480290f1a))) (q (q (w 0x330c50d4029804e 0x8644bb40378662 0x1e0c558859714d6 0x286c0058a9d004e) (w 0x5ac00480110662 0x240088029006e 0x10cc0b3842c804f 0x67416f8a13046a)) (q (w 0x9a014c331033e 0x271201bc00905be 0xa2022c0290016 0x2401380110f1a) (w 0x1363c780288097 0x154535857b02d5 0x12c549804d150e 0x440cf8029008a))))) (q (q (q (q (w 0x4601b8009004e 0x9e00482d91219 0x168401180db002d 0x2c49385a50b1e) (w 0x242a484e50e6e 0x6743c08731004e 0x8e00880090cc6 0x67448d81271229)) (q (w 0xd1c01380230053 0x4400486630d7a 0x8c02f80088047 0xde05789148047) (w 0x52400a83870291 0x247448f86bd068e 0x7ec5db89150016 0xd1c005891d0c76))) (q (q (w 0xd1c0148bbb0d7a 0x8c02f8bbb0d7a 0x560048011004e 0x6c42ee80130381) (w 0x152427280c900f2 0x246a009c3191232 0xd1c3318013006e 0x2bc48d40138d7a)) (q (w 0x2eec48c89150526 0x241a380150026 0x243401380110d7a 0x561498a488027) (w 0x6943c780bd1231 0x1e3c00940238e6e 0xa66d08cee804f 0x9c48c859718dd)))) (q (q (q (w 0x316447f40278026 0x6bc0624037811e 0x153c06c80370b3a 0x644471878f1232) (w 0x229c44888010f7e 0x18ec0eb8027122a 0x8c48e89131236 0x44004800b002a)) (q (w 0x2400887c90026 0x36840a58d0c8027 0x155c39b84e50072 0x5608c83310016) (w 0x1cdc09388031425 0x2c50a819f0aae 0xcc45058015141a 0x284a00ac331046a))) (q (q (w 0x1edc3ec8663005e 0x209422c8b271116 0x7ec1cf82fb1046 0x2c50a8729058a) (w 0x67c00a8955046a 0x563c783310aae 0x10a42ab800b0085 0x36840a580768047)) (q (w 0x1cdc00584e50072 0x8c50881190aae 0x29fa013c331002a 0xc7c33189f7024e) (w 0x2c540855708b2 0x293c0cf802714c2 0xa2011c0150046 0xa4c03c812b0262)))))) (q (q (q (q (q (w 0x13942ab873701b2 0x13d404d8a7e804f 0x27dc4578823164e 0x284418f83990082) (w 0x2c0138a8112be 0x49c11a40278662 0x284450682931426 0xcc40058a0b142a)) (q (w 0xdac3e988f68053 0x75c1b381870042 0x258c5468943072a 0x294c54089fb013a) (w 0x18a418f875f0016 0x862ab84590cc6 0xbc53f859f01f9 0x2c9c44587b70fb2))) (q (q (w 0xe544578823104a 0x155c22c8663058a 0x6d401d8080806f 0x2244400819111da) (w 0x27cc4fc81d7114e 0x8401b89f713e2 0x116418f86290cc6 0x9c01480770aae)) (q (w 0x1f240cf80150046 0x2600480110026 0x2e4544401180f6 0x4e50e8aaf0022) (w 0x2400ac4b914f5 0x2abc3c680128043 0x8e004820e8027 0x82013c4ab07f1)))) (q (q (q (w 0x7ec03840218f06 0x840914029858a 0x50c01380348043 0x23ec35382bb09aa) (w 0xfc04a877b152a 0x2c9c3f188dd09ea 0x208c413882901a2 0x4341cf8ac3147a)) (q (w 0xdc42d780ed12ce 0x2acc05287170e96 0x290c0db80250b2a 0x840048a7b154e) (w 0x252c49280111512 0x9c0308a1c804f 0x265c2cc80111512 0x2a240098a030012))) (q (q (w 0xef45e240358022 0x125454a4037821e 0x1b5434486290ca2 0x136c01086b10da6) (w 0xe60048a7b0a66 0x5dc27c836f0795 0x103429984db09de 0xe3c5cc80a28077)) (q (w 0x7ec2be81090076 0xdc01c8a9f0c76 0x1dd42ec85df0922 0x136c207871d154e) (w 0xc2c4a58925035a 0x4454480210a66 0x2453d812d058a 0x2453d80e3143a))))) (q (q (q (q (w 0x1dd4076803c806f 0x4bc01b40398b3a 0x4c49280330072 0x14cc185894b0626) (w 0xb140088a8914b6 0xd4536812d1406 0x3172019c00914f6 0xc5c50e40358c9e)) (q (w 0x29ec0188ab30f06 0xce01989250012 0x9655980251439 0x19943eb82b70391) (w 0x2cec28085f1152a 0x2d435f80bf103a 0x29b40c584db01aa 0x2874312802701da))) (q (q (w 0xcc01082c50f06 0xdc438b8a7b0e56 0x3ac559874b1296 0x24940088a890026) (w 0x3ac55980350012 0x4454489250012 0x18940758c02806b 0xc5c0138a02806f)) (q (w 0x287410a85d301f6 0xdc0118ab30f06 0x2a244928033006a 0x2453d872b0022) (w 0x6b452b40238026 0x249401980111512 0x4454480231686 0x79402b40278026)))) (q (q (q (w 0x182c54f85850ffe 0x2ea446e851b0ef6 0x208c4138829096e 0x4341cf8ac309b6) (w 0x16642e98a0314da 0x1e0c50e8215062e 0x9c4b385bf006e 0x8c2cf8ab30e96)) (q (w 0x2a2401089250026 0x29ec39580330022 0x2404840118012 0x33fc4b540138022) (w 0x4cc49340218026 0x24541988a0c8047 0x240488342804f 0xca01ac0110067))) (q (q (w 0x4401080338baa 0x1dfc0198010806f 0x182448940218042 0xe616281dc8067) (w 0xe40be833112a9 0x240201cc2c50afa 0x13fa020c9550662 0xdc00880210f06)) (q (w 0xde1a38d508043 0x5a009c01300ed 0x16542c4804f10ee 0xd1c0e640458ab6) (w 0x13600980108097 0x443c080910045 0x13e3c780238012 0x14635e834704ad))))))) (q (q (q (q (q (q (w 0x67c16c823f1219 0x14e00880090036 0x1140d181a91219 0x24023819d0072) (w 0x11202ac0210022 0x1e0c02a40578346 0x6643c1825680ab 0x14c01a80550022)) (q (w 0xd6004804f0036 0xd1c0cf80131219 0x4e00880210d7a 0x44004823b0035) (w 0x8435e804a80a7 0x9ec037404b8022 0x8435e8347033a 0xbcc02587170022))) (q (q (w 0x13c00980530f06 0x8fc0284013806a 0x13c00d80350026 0x4e01080110012) (w 0x245420881f700ed 0x6c0098a65004e 0x84008800b009e 0xb3402340138012)) (q (w 0x15d201ac0130012 0x24023801301c6 0x184457980048097 0x1cbc21985bb0d56) (w 0x1dcc17b40058c76 0xe74405803f102a 0x2c002803b0736 0x7ec5cf812d0e3a)))) (q (q (q (w 0x103401481090f62 0x5ec008819d0c76 0x136c162840f031a 0x12c00480470026) (w 0x27fc2e4803c800b 0x1419885691266 0x13cc16280390616 0x11c009812d0006)) (q (w 0x2401a801b0096 0x1240088021033a 0x38c02340038022 0xe00980030012) (w 0x1af40018347186d 0x4c09680110042 0xda002c009008e 0x8400886bd0006))) (q (q (w 0x4c0048047025a 0x348408680408053 0x9642d789ff12c2 0x7ec1858933032a) (w 0x67403189eb058a 0x4c26d812d0066 0xc1a38009008e 0x67c2b485d50d7a)) (q (w 0xa40108011000a 0x11c009812d0f06 0x44402240038012 0x5dc61640058082) (w 0x1cbc2df839f0106 0x14009c10d03f6 0x18ec00d80270332 0xb6429b8533081a))))) (q (q (q (q (w 0x8435e890d068e 0x6740018009008e 0x18ec00940298022 0x1f64017806f081a) (w 0x2094593888b0f6e 0x7ec0208b391046 0x11c013825700ae 0x440148331033a)) (q (w 0x24011801b0042 0x3423d40138aea 0x329c1688059002e 0x2c004842b0346) (w 0x4433780030a5e 0x1dea006c021099e 0x2ea446e851b0c16 0x208c4138829096e))) (q (q (w 0x16fc086839f1672 0x27ac0fd800d0082 0x14cc3a5803300c6 0x4c279812d09b6) (w 0xc2ba80230036 0x24023819d0e5e 0x13400880290662 0x1b44001c007009e)) (q (w 0xc1918cd90013 0x1c00485971512 0x2aca006c003027a 0x4650f800702ca) (w 0xc00383731565 0x336414140118022 0x33ea009c011000e 0x144400c85490a22)))) (q (q (q (w 0x4e00880130a92 0xdcc003800d1249 0x52009c0030026 0x249a00ac013000e) (w 0xc3c3b8400d801a 0x4c04840178006 0x452006c00d002a 0x1e0c00640138006)) (q (w 0x560038924801b 0x3400cc0071439 0x6c19180148037 0x2aec16e401b8006) (w 0x1b441b9890c8043 0x3600680030036 0x2dd200dc0030289 0x14c2011c003001a))) (q (q (w 0xdca00dc01b0006 0x1c53640298006 0x502011c00d0046 0x1304043402f8006) (w 0x6c01789190102 0xc06f40338006 0xde0018182806b 0x3e201cc0030539)) (q (w 0xc07f403b8006 0xfe00187c2807b 0x392020c0030609 0xc29c40458006) (w 0x12e00180e88093 0xc8a026c00302e5 0xc00f404f8006 0x7e0038aae8007)))))) (q (q (q (q (q (w 0xce00880130066 0x24028c0071511 0x6c2cf80539232 0x11407b40558022) (w 0x5c1428037006a 0x1440cd815500fa 0x6d408f40358012 0x93201bc5510012)) (q (w 0xd746808c47080e 0xbec1dc81030dde 0x2aec5a4883905f2 0x1cc10f87f70f6e) (w 0x61c01b88fb0546 0x252c52d89670c76 0x15442c58043000e 0x181c1ca803500a2))) (q (q (w 0x2402a81fb0e62 0x6c011812d03ce 0x2400c80330022 0xa4c00a4019809e) (w 0x6448c82670067 0x66008801b001a 0x248c0038009155d 0x317200cc019006b)) (q (w 0x10e004804f000e 0x860fd87310041 0x2462021c0430031 0xce00d80430066) (w 0x3c4928029186d 0x116014890c801f 0x2464019800f122d 0x64011801b0086)))) (q (q (q (w 0x248c0278d1c801f 0x142007c019001e 0x3c00d8a810016 0x12c35980f68033) (w 0x2a7a019c00d009a 0x5c1498033000e 0x440968691016e 0x6400780230f06)) (q (w 0x13c0038009143a 0x24740058014802f 0x7a00bc00f002e 0x3c00b8a9d0016) (w 0x5e2038020801f 0x280414980071405 0x6600d800f13ee 0x280c3c1802913d5))) (q (q (w 0x6419f802d140a 0x3600d800f001a 0xa4544400f8f1a 0x6c0078a11000e) (w 0x244c0248a5a8033 0x7e0048a1c8037 0x44000800f121a 0x2492000c0070032)) (q (w 0x1dfc0004019808a 0x3c0014001801a 0x249402080018002 0x60008039000e) (w 0x52006ccd900a1 0x42006c00d009e 0x41417c400f8f06 0x149c2918103080e))))) (q (q (q (q (w 0x1e3c01f401583f6 0x14c0068029001a 0x862e28080801b 0x1c54a80091235) (w 0x162c06240018002 0x1db426087c48047 0x202016c03b0102 0x101c02e40338fce)) (q (w 0x8c0328a9f19f2 0x242a8859b0102 0xcc52d80730042 0x2401b88fb0546) (w 0x2abc0208a03001a 0x4008802f0012 0x5c25740118f06 0xf4015809f1112))) (q (q (w 0x5e3b7835b0d12 0x8601d82b10059 0x843b786c5002d 0x1bfc38384ed02a2) (w 0x171461280150376 0x1cdc1d680810982 0x18a4009870b01b2 0x153c01c890b0fca)) (q (w 0x2454005891d0bce 0x56006859f0b2e 0x238c4b982a30a1d 0x1c2c2e3801d034e) (w 0x24740fd87e50c52 0x4c01c890b0016 0x5403a400b8a9e 0x6c48583950016)))) (q (q (q (w 0x248c492870b0072 0xecc00380470022 0x7a005c001001a 0x2c0038019009e) (w 0x2c018800e8017 0x2494027846e801f 0x4c008c0070016 0x241a3890c8027)) (q (w 0x1448640158866 0x5400d8009027e 0x1d0400580010baa 0x440ce81fb001a) (w 0x90c00d40058026 0xc0028027002a 0x2c000800f033a 0xe400980110e82))) (q (w 0x1e34000c0350022 0x94014803e8007 0x1dfc0068003000e 0x2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h63 h64 h92 h110 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687892 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3515,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z956,Z4061,Z956,Z956⟩,Z1761,(R Z2591 u122 122)⟩,⟨⟨Z183,Z3762,Z183,Z183⟩,⟨(R u85 Z1156 85),Z4134,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u110 (R u101 Z1933 101) 110),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z511,(R Z3919 u12 12),Z511,Z511⟩,(R Z1366 u28 28),(R Z2142 u46 46),(R u121 Z2941 121)⟩,⟨⟨Z776,Z3992,Z776,Z776⟩,Z1539,(R u101 Z2313 101),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1015 u28 28),Z4079,(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1800,Z2643⟩,⟨⟨Z344,Z3810,Z344,Z344⟩,⟨Z1196,Z4152,Z1196,Z1196⟩,(R u101 Z1988 101),Z2802⟩,⟨⟨Z556,(R Z3935 u12 12),Z556,Z556⟩,(R u92 Z1431 92),Z2213,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z809,Z4009,Z809,Z809⟩,(R u63 Z1573 63),(R u110 Z2372 110),(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1066 85),Z4096,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1845,Z2661⟩,⟨⟨(R u65 Z447 65),Z3861,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1231,Z2045,Z2863⟩,⟨⟨Z621,Z3953,Z621,Z621⟩,(R u21 Z1452 21),Z2237,Z3052⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4027,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u92 Z1644 92),Z2409,Z3341⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1107 85),Z4115,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1890 101),Z2682⟩,⟨⟨Z489,Z3892,Z489,Z489⟩,(R Z1309 u28 28),(R u57 Z2076 57),(R u57 Z2920 57)⟩,⟨⟨(R Z694 u46 46),Z3973,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1506,Z2264,(R u64 Z3162 64)⟩,⟨⟨Z908,Z4044,Z908,Z908⟩,Z1727,(R u110 Z2474 110),Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3522,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z981,Z4066,Z981,Z981⟩,Z1770,Z2604⟩,⟨⟨Z190,Z3775,Z190,Z190⟩,⟨(R u85 Z1167 85),Z4138,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u101 Z1938 101),Z2753⟩,⟨⟨Z528,(R Z3923 u12 12),Z528,Z528⟩,(R u92 Z1375 92),(R Z2167 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z781,Z3996,Z781,Z781⟩,Z1544,(R u110 Z2356 110),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1024 92),Z4083,(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z1810,Z2647⟩,⟨⟨Z374,Z3820,Z374,Z374⟩,⟨Z1206,Z4157,Z1206,Z1206⟩,(R u101 Z1998 101),(R u63 Z2811 63)⟩,⟨⟨(R u92 Z594 92),Z3940,(R u92 Z594 92),(R u92 Z594 92)⟩,(R u92 Z1435 92),Z2220,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z813,Z4013,Z813,Z813⟩,Z1596,(R u110 Z2377 110),Z3319⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4100,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1857,Z2665⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,(R u57 Z1245 57),Z2049,Z2889⟩,⟨⟨Z645,Z3957,Z645,Z645⟩,(R u21 Z1467 21),Z2252,Z3105⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4031,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1659,Z2417,Z3385⟩⟩,⟨⟨⟨Z147,Z3713,Z147,Z147⟩,⟨Z1128,Z4119,Z1128,Z1128⟩,(R u101 Z1895 101),Z2687⟩,⟨⟨Z497,Z3900,Z497,Z497⟩,Z1313,(R u121 Z2100 121),(R u57 Z2924 57)⟩,⟨⟨(R u110 Z704 110),Z3979,(R u110 Z704 110),(R u110 Z704 110)⟩,Z1513,Z2268,Z3193⟩,⟨⟨Z927,Z4048,Z927,Z927⟩,Z1734,Z2511,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z4070,Z989,Z989⟩,Z1782,Z2615⟩,⟨⟨(R Z298 u69 69),Z3783,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1182,Z4143,Z1182,Z1182⟩,Z1958,Z2790⟩,⟨⟨(R Z533 u12 12),(R Z3927 u12 12),(R Z533 u12 12),(R Z533 u12 12)⟩,(R u92 Z1423 92),Z2191,(R u57 Z2950 57)⟩,⟨⟨Z792,Z4000,Z792,Z792⟩,Z1558,(R u110 Z2362 110),(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3602,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,Z4087,Z1038,Z1038⟩,Z1817,Z2652⟩,⟨⟨Z403,Z3830,Z403,Z403⟩,⟨Z1218,Z4163,Z1218,Z1218⟩,Z2011,Z2838⟩,⟨⟨(R u92 Z603 92),Z3945,(R u92 Z603 92),(R u92 Z603 92)⟩,(R u92 Z1439 92),Z2224,(R u57 Z3014 57)⟩,⟨⟨Z819,Z4019,Z819,Z819⟩,(R Z1605 u127 127),(R u63 Z2388 63),Z3325⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3652,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1080 21),Z4106,(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1868,Z2674⟩,⟨⟨Z476,Z3876,Z476,Z476⟩,(R u121 Z1268 121),Z2055,Z2908⟩,⟨⟨(R Z666 u69 69),Z3963,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1482 85),Z2256,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z894,Z4036,Z894,Z894⟩,(R u37 (R u1 Z1678 1) 37),(R Z2432 u127 127),Z3412⟩⟩,⟨⟨⟨Z157,Z3721,Z157,Z157⟩,⟨(R u21 Z1133 21),Z4124,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u101 (R Z1904 u69 69) 101),Z2691⟩,⟨⟨Z501,Z3904,Z501,Z501⟩,(R Z1339 u122 122),Z2112,(R u57 Z2928 57)⟩,⟨⟨Z747,Z3984,Z747,Z747⟩,Z1519,Z2273,(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨Z936,Z4053,Z936,Z936⟩,Z1752,Z2547,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1010 u28 28),Z4074,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1796,Z2630⟩,⟨⟨(R Z323 u5 5),Z3789,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1190,Z4148,Z1190,Z1190⟩,(R u37 Z1971 37),Z2794⟩,⟨⟨Z545,(R Z3931 u12 12),Z545,Z545⟩,(R u92 Z1427 92),Z2195,(R u57 Z2954 57)⟩,⟨⟨Z804,Z4004,Z804,Z804⟩,(R u63 Z1563 63),(R u110 Z2368 110),(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1060 85),Z4091,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1841,Z2656⟩,⟨⟨Z429,Z3841,Z429,Z429⟩,Z1226,Z2029,(R Z2856 u127 127)⟩,⟨⟨(R u92 Z611 92),Z3949,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u92 Z1444 92),Z2229,(R u121 Z3029 121)⟩,⟨⟨Z823,Z4023,Z823,Z823⟩,(R Z1627 u28 28),Z2395,Z3335⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3660,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1102,Z4110,Z1102,Z1102⟩,(R u37 Z1878 37),Z2678⟩,⟨⟨(R Z480 u12 12),Z3883,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1282,Z2064,(R u57 Z2916 57)⟩,⟨⟨Z671,Z3968,Z671,Z671⟩,(R u85 Z1493 85),Z2260,(R u121 Z3138 121)⟩,⟨⟨Z899,Z4040,Z899,Z899⟩,(R u101 (R u65 Z1704 65) 101),(R u110 Z2462 110),Z3451⟩⟩,⟨⟨⟨Z176,Z3735,Z176,Z176⟩,⟨(R u21 Z1143 21),Z4129,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u37 Z1911 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z507,Z3914,Z507,Z507⟩,(R Z1362 u28 28),(R Z2138 u46 46),(R u121 Z2937 121)⟩,⟨⟨Z772,Z3988,Z772,Z772⟩,Z1530,(R u110 (R u101 Z2304 101) 110),(R u63 Z3231 63)⟩,⟨⟨Z944,Z4057,Z944,Z944⟩,Z1757,Z2565,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z962,Z4062,Z962,Z962⟩,Z1762,(R Z2592 u122 122)⟩,⟨⟨Z185,Z3763,Z185,Z185⟩,⟨(R u85 Z1157 85),Z4135,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u101 Z1934 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z512,(R Z3920 u12 12),Z512,Z512⟩,Z1367,(R Z2143 u46 46),(R u121 Z2942 121)⟩,⟨⟨Z777,Z3993,Z777,Z777⟩,Z1540,(R u101 Z2316 101),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3574,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u92 Z1017 92),Z4080,(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1801,Z2644⟩,⟨⟨Z346,Z3811,Z346,Z346⟩,⟨Z1199,Z4154,Z1199,Z1199⟩,(R u101 Z1995 101),Z2803⟩,⟨⟨Z557,(R Z3936 u12 12),Z557,Z557⟩,(R u92 Z1432 92),Z2217,(R u57 Z3001 57)⟩,⟨⟨Z810,Z4010,Z810,Z810⟩,Z1582,(R u110 Z2373 110),(R u64 Z3290 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1068 85),Z4097,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1850,Z2662⟩,⟨⟨(R u65 Z449 65),Z3862,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1235,Z2046,(R u64 Z2874 64)⟩,⟨⟨Z622,Z3954,Z622,Z622⟩,(R u21 Z1455 21),Z2240,(R u64 Z3069 64)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4028,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1646,Z2412,Z3351⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3707,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1108 85),Z4116,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1891 101),Z2684⟩,⟨⟨Z492,(R Z3895 u12 12),Z492,Z492⟩,(R Z1310 u28 28),(R u57 Z2083 57),(R u57 Z2921 57)⟩,⟨⟨(R Z695 u46 46),Z3974,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1507,Z2265,(R u64 Z3173 64)⟩,⟨⟨Z922,Z4045,Z922,Z922⟩,Z1728,(R Z2486 u128 128),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3524,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,Z4067,Z982,Z982⟩,Z1771,Z2606⟩,⟨⟨Z261,Z3776,Z261,Z261⟩,⟨(R u85 Z1168 85),Z4139,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u110 (R u101 Z1939 101) 110),Z2764⟩,⟨⟨Z530,(R Z3924 u12 12),Z530,Z530⟩,Z1393,Z2170,(R u57 Z2947 57)⟩,⟨⟨Z785,Z3997,Z785,Z785⟩,Z1546,(R u110 Z2358 110),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1027,Z4084,Z1027,Z1027⟩,Z1811,Z2649⟩,⟨⟨Z376,Z3821,Z376,Z376⟩,⟨Z1215,Z4158,Z1215,Z1215⟩,(R u101 Z1999 101),(R u63 Z2823 63)⟩,⟨⟨(R u92 Z597 92),Z3941,(R u92 Z597 92),(R u92 Z597 92)⟩,(R u92 Z1436 92),Z2221,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z815,Z4014,Z815,Z815⟩,(R Z1601 u127 127),(R u110 Z2379 110),Z3321⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1076,Z4103,Z1076,Z1076⟩,Z1865,Z2666⟩,⟨⟨Z465,Z3868,Z465,Z465⟩,(R u57 Z1248 57),Z2051,Z2898⟩,⟨⟨Z647,Z3958,Z647,Z647⟩,Z1470,Z2253,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4032,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u37 (R u1 Z1666 1) 37),Z2421,Z3393⟩⟩,⟨⟨⟨Z148,Z3715,Z148,Z148⟩,⟨Z1129,Z4120,Z1129,Z1129⟩,(R u101 Z1896 101),Z2688⟩,⟨⟨Z498,Z3901,Z498,Z498⟩,(R Z1314 u28 28),(R u121 Z2102 121),(R u57 Z2925 57)⟩,⟨⟨(R u110 Z707 110),Z3981,(R u110 Z707 110),(R u110 Z707 110)⟩,Z1514,Z2269,(R u110 Z3194 110)⟩,⟨⟨Z929,Z4050,Z929,Z929⟩,Z1735,(R u121 Z2516 121),Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,Z4071,Z992,Z992⟩,Z1785,Z2616⟩,⟨⟨Z300,Z3784,Z300,Z300⟩,⟨Z1187,Z4144,Z1187,Z1187⟩,(R u37 Z1959 37),Z2791⟩,⟨⟨Z539,(R Z3928 u12 12),Z539,Z539⟩,(R u92 Z1424 92),Z2192,(R u57 Z2951 57)⟩,⟨⟨Z793,Z4001,Z793,Z793⟩,Z1559,(R u110 Z2365 110),(R u64 Z3276 64)⟩⟩,⟨⟨⟨Z61,Z3614,Z61,Z61⟩,⟨(R u21 Z1044 21),Z4088,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1818,Z2653⟩,⟨⟨Z404,Z3833,Z404,Z404⟩,⟨Z1221,Z4165,Z1221,Z1221⟩,Z2022,Z2839⟩,⟨⟨(R u92 Z605 92),Z3946,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u92 Z1440 92),Z2225,(R u57 Z3015 57)⟩,⟨⟨Z820,Z4020,Z820,Z820⟩,Z1606,Z2389,Z3327⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3653,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1081 21),Z4107,(R u21 Z1081 21),(R u21 Z1081 21)⟩,Z1869,Z2675⟩,⟨⟨Z477,Z3880,Z477,Z477⟩,(R u121 Z1271 121),Z2056,(R Z2909 u128 128)⟩,⟨⟨(R Z668 u69 69),Z3964,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1487 85),Z2257,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z896,Z4037,Z896,Z896⟩,(R u101 (R u65 Z1692 65) 101),(R Z2434 u127 127),Z3417⟩⟩,⟨⟨⟨Z160,Z3722,Z160,Z160⟩,⟨(R u21 Z1140 21),Z4125,(R u21 Z1140 21),(R u21 Z1140 21)⟩,Z1905,Z2692⟩,⟨⟨Z504,Z3907,Z504,Z504⟩,Z1341,Z2117,(R u57 Z2929 57)⟩,⟨⟨Z748,Z3985,Z748,Z748⟩,Z1524,Z2274,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨Z941,Z4054,Z941,Z941⟩,Z1753,Z2560,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3568,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1011 u28 28),Z4075,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1797,Z2639⟩,⟨⟨(R Z326 u5 5),Z3791,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1193,Z4149,Z1193,Z1193⟩,(R u101 Z1985 101),Z2795⟩,⟨⟨Z547,(R Z3932 u12 12),Z547,Z547⟩,(R u92 Z1428 92),Z2196,(R u57 Z2955 57)⟩,⟨⟨Z806,Z4006,Z806,Z806⟩,(R u63 Z1566 63),(R u110 Z2369 110),(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1062 85),Z4092,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1842,Z2657⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1228,Z2030,(R Z2858 u127 127)⟩,⟨⟨Z613,Z3950,Z613,Z613⟩,(R u92 Z1446 92),Z2231,(R u121 Z3039 121)⟩,⟨⟨Z824,Z4024,Z824,Z824⟩,(R u92 Z1633 92),(R u63 Z2399 63),Z3337⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3661,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1103 85),Z4111,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1879 37),Z2679⟩,⟨⟨(R Z481 u12 12),Z3885,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1288,(R u57 Z2067 57),(R u57 Z2917 57)⟩,⟨⟨Z677,Z3970,Z677,Z677⟩,Z1496,Z2261,(R u121 Z3150 121)⟩,⟨⟨Z901,Z4041,Z901,Z901⟩,Z1712,(R u110 Z2463 110),Z3454⟩⟩,⟨⟨⟨Z177,Z3756,Z177,Z177⟩,⟨(R u21 Z1144 21),Z4130,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u37 Z1912 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z508,Z3915,Z508,Z508⟩,(R Z1363 u28 28),(R Z2139 u46 46),(R u121 Z2938 121)⟩,⟨⟨Z773,Z3989,Z773,Z773⟩,Z1533,(R u110 (R u101 Z2307 101) 110),(R u63 Z3237 63)⟩,⟨⟨Z945,Z4058,Z945,Z945⟩,Z1758,Z2567,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3519,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z971,Z4063,Z971,Z971⟩,Z1763,(R Z2593 u122 122)⟩,⟨⟨Z187,Z3773,Z187,Z187⟩,⟨(R u85 Z1159 85),Z4136,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u110 (R u101 Z1936 101) 110),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z524,(R Z3921 u12 12),Z524,Z524⟩,(R u92 Z1369 92),(R u110 Z2154 110),(R u121 Z2943 121)⟩,⟨⟨Z779,Z3994,Z779,Z779⟩,Z1541,(R u101 Z2317 101),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨⟨Z35,Z3577,Z35,Z35⟩,⟨(R u92 Z1020 92),Z4081,(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1808,Z2645⟩,⟨⟨(R Z347 u69 69),Z3816,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1200,Z4155,Z1200,Z1200⟩,(R u101 Z1996 101),Z2804⟩,⟨⟨Z558,(R Z3937 u12 12),Z558,Z558⟩,(R u92 Z1433 92),Z2218,(R u57 Z3002 57)⟩,⟨⟨Z811,Z4011,Z811,Z811⟩,Z1587,(R u110 Z2374 110),Z3317⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1069 85),Z4098,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1851,Z2663⟩,⟨⟨(R u65 Z450 65),Z3863,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 Z1239 57),Z2047,Z2886⟩,⟨⟨(R Z640 u5 5),Z3955,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u21 Z1456 21),Z2250,(R Z3076 u28 28)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4029,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u92 Z1649 92),Z2413,Z3352⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1109 85),Z4117,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1892 101),Z2685⟩,⟨⟨Z495,Z3897,Z495,Z495⟩,(R Z1311 u28 28),(R u121 Z2093 121),(R u57 Z2922 57)⟩,⟨⟨(R Z697 u46 46),Z3977,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1511,Z2266,(R Z3183 u46 46)⟩,⟨⟨Z924,Z4046,Z924,Z924⟩,Z1729,Z2488,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3525,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z983,Z4068,Z983,Z983⟩,Z1773,Z2607⟩,⟨⟨Z262,Z3780,Z262,Z262⟩,⟨(R u85 Z1170 85),Z4141,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u110 (R u101 Z1940 101) 110),Z2770⟩,⟨⟨Z531,(R Z3925 u12 12),Z531,Z531⟩,(R u92 Z1421 92),Z2179,(R u57 Z2948 57)⟩,⟨⟨Z787,Z3998,Z787,Z787⟩,Z1547,(R u110 Z2359 110),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3598,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 Z1029 92),Z4085,(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z1813,Z2650⟩,⟨⟨Z377,Z3823,Z377,Z377⟩,⟨Z1216,Z4159,Z1216,Z1216⟩,(R u101 Z2000 101),(R u63 Z2824 63)⟩,⟨⟨(R u92 Z599 92),Z3942,(R u92 Z599 92),(R u92 Z599 92)⟩,(R u92 Z1437 92),Z2222,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z816,Z4017,Z816,Z816⟩,(R Z1602 u127 127),(R u110 Z2380 110),Z3322⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3649,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1077 21),Z4104,(R u21 Z1077 21),(R u21 Z1077 21)⟩,Z1866,Z2667⟩,⟨⟨Z466,Z3874,Z466,Z466⟩,(R u57 Z1251 57),Z2052,(R Z2906 u128 128)⟩,⟨⟨Z648,Z3959,Z648,Z648⟩,(R u85 Z1475 85),Z2254,(R u57 Z3111 57)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4034,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u37 (R u1 Z1672 1) 37),Z2426,Z3399⟩⟩,⟨⟨⟨Z151,Z3716,Z151,Z151⟩,⟨(R u21 Z1130 21),Z4121,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u101 Z1898 101),Z2689⟩,⟨⟨Z499,Z3902,Z499,Z499⟩,(R u92 Z1325 92),(R u121 Z2106 121),(R u57 Z2926 57)⟩,⟨⟨Z718,Z3982,Z718,Z718⟩,Z1517,Z2270,(R u110 Z3204 110)⟩,⟨⟨Z930,Z4051,Z930,Z930⟩,Z1750,Z2541,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z993,Z4072,Z993,Z993⟩,Z1788,Z2618⟩,⟨⟨Z305,Z3786,Z305,Z305⟩,⟨Z1188,Z4145,Z1188,Z1188⟩,(R u37 Z1969 37),Z2792⟩,⟨⟨Z542,(R Z3929 u12 12),Z542,Z542⟩,(R u92 Z1425 92),Z2193,(R u57 Z2952 57)⟩,⟨⟨(R Z800 u12 12),Z4002,(R Z800 u12 12),(R Z800 u12 12)⟩,(R u63 Z1560 63),(R u110 Z2366 110),(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1050 21),Z4089,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1822,Z2654⟩,⟨⟨Z405,Z3835,Z405,Z405⟩,Z1222,Z2024,Z2842⟩,⟨⟨(R u92 Z608 92),Z3947,(R u92 Z608 92),(R u92 Z608 92)⟩,(R u92 Z1441 92),Z2226,(R u121 Z3027 121)⟩,⟨⟨Z821,Z4021,Z821,Z821⟩,Z1608,(R u63 Z2392 63),Z3328⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1084 21),Z4108,(R u21 Z1084 21),(R u21 Z1084 21)⟩,Z1870,Z2676⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,(R u121 Z1274 121),Z2057,(R Z2910 u128 128)⟩,⟨⟨(R Z669 u69 69),Z3966,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1488 85),Z2258,(R u57 Z3124 57)⟩,⟨⟨Z897,Z4038,Z897,Z897⟩,(R u101 (R u65 Z1698 65) 101),Z2435,Z3424⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3724,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u21 Z1141 21),Z4126,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u37 Z1906 37),Z2693⟩,⟨⟨Z505,Z3909,Z505,Z505⟩,Z1355,Z2132,(R u121 Z2935 121)⟩,⟨⟨Z749,Z3986,Z749,Z749⟩,Z1527,(R u37 Z2296 37),(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨Z942,Z4055,Z942,Z942⟩,Z1754,Z2562,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1013 u28 28),Z4076,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1798,Z2641⟩,⟨⟨Z335,Z3792,Z335,Z335⟩,⟨Z1194,Z4150,Z1194,Z1194⟩,(R u101 Z1986 101),Z2796⟩,⟨⟨Z548,(R Z3933 u12 12),Z548,Z548⟩,(R u92 Z1429 92),Z2201,(R u57 Z2956 57)⟩,⟨⟨Z807,Z4007,Z807,Z807⟩,(R u63 Z1571 63),(R u110 Z2370 110),(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1064 85),Z4093,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1843,Z2659⟩,⟨⟨(R u65 Z437 65),Z3858,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1229,Z2042,Z2859⟩,⟨⟨Z618,Z3951,Z618,Z618⟩,Z1447,Z2234,(R u121 Z3040 121)⟩,⟨⟨Z830,Z4025,Z830,Z830⟩,(R u92 Z1637 92),Z2400,Z3338⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1104 85),Z4112,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 (R Z1888 u5 5) 37),Z2680⟩,⟨⟨Z486,Z3886,Z486,Z486⟩,Z1296,(R u57 Z2070 57),(R u57 Z2918 57)⟩,⟨⟨Z683,Z3971,Z683,Z683⟩,Z1500,Z2262,(R Z3155 u127 127)⟩,⟨⟨Z903,Z4042,Z903,Z903⟩,Z1723,(R u110 Z2465 110),Z3456⟩⟩,⟨⟨⟨Z181,Z3759,Z181,Z181⟩,⟨(R u21 Z1145 21),Z4131,(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R u37 Z1915 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z509,Z3916,Z509,Z509⟩,(R Z1364 u28 28),(R Z2140 u46 46),(R u121 Z2939 121)⟩,⟨⟨Z774,Z3990,Z774,Z774⟩,Z1536,(R u110 (R u101 Z2310 101) 110),(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z946,Z4059,Z946,Z946⟩,Z1759,(R Z2588 u122 122),Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3521,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,Z4065,Z980,Z980⟩,Z1765,Z2594⟩,⟨⟨Z188,Z3774,Z188,Z188⟩,⟨(R u85 Z1166 85),Z4137,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u101 Z1937 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z525,(R Z3922 u12 12),Z525,Z525⟩,(R u92 Z1372 92),(R u110 Z2161 110),(R u121 Z2944 121)⟩,⟨⟨Z780,Z3995,Z780,Z780⟩,Z1542,(R u101 Z2320 101),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 Z1023 92),Z4082,(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1809,Z2646⟩,⟨⟨(R Z349 u69 69),Z3817,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1201,Z4156,Z1201,Z1201⟩,(R u101 Z1997 101),Z2806⟩,⟨⟨Z559,(R Z3938 u12 12),Z559,Z559⟩,(R u92 Z1434 92),Z2219,(R u57 Z3003 57)⟩,⟨⟨Z812,Z4012,Z812,Z812⟩,Z1591,(R u110 Z2375 110),Z3318⟩⟩,⟨⟨⟨Z87,Z3641,Z87,Z87⟩,⟨(R u85 Z1073 85),Z4099,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z1855,Z2664⟩,⟨⟨Z455,Z3864,Z455,Z455⟩,(R u57 Z1242 57),Z2048,Z2888⟩,⟨⟨(R Z644 u5 5),Z3956,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1462 21),Z2251,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4030,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1656 u128 128),Z2415,Z3384⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,⟨(R u85 Z1111 85),Z4118,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1894 101),Z2686⟩,⟨⟨Z496,Z3898,Z496,Z496⟩,(R Z1312 u28 28),(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨⟨(R u110 Z701 110),Z3978,(R u110 Z701 110),(R u110 Z701 110)⟩,Z1512,Z2267,(R u110 Z3192 110)⟩,⟨⟨Z925,Z4047,Z925,Z925⟩,Z1732,(R u57 Z2490 57),Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3534,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z985,Z4069,Z985,Z985⟩,Z1774,Z2613⟩,⟨⟨(R Z297 u69 69),Z3782,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1171 85),Z4142,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u101 Z1941 101),Z2777⟩,⟨⟨Z532,(R Z3926 u12 12),Z532,Z532⟩,(R u92 Z1422 92),Z2188,(R u57 Z2949 57)⟩,⟨⟨Z791,Z3999,Z791,Z791⟩,Z1553,(R u110 Z2361 110),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3601,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1032 92),Z4086,(R u92 Z1032 92),(R u92 Z1032 92)⟩,Z1814,Z2651⟩,⟨⟨Z401,Z3825,Z401,Z401⟩,⟨Z1217,Z4162,Z1217,Z1217⟩,Z2009,Z2829⟩,⟨⟨(R u92 Z601 92),Z3943,(R u92 Z601 92),(R u92 Z601 92)⟩,(R u92 Z1438 92),Z2223,(R u57 Z3013 57)⟩,⟨⟨Z818,Z4018,Z818,Z818⟩,(R Z1604 u127 127),Z2382,Z3323⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 Z1078 21),Z4105,(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1867,Z2668⟩,⟨⟨Z469,Z3875,Z469,Z469⟩,(R u121 Z1265 121),Z2054,(R Z2907 u128 128)⟩,⟨⟨Z656,Z3962,Z656,Z656⟩,(R u85 Z1481 85),Z2255,(R u57 Z3112 57)⟩,⟨⟨Z883,Z4035,Z883,Z883⟩,(R u37 (R u1 Z1677 1) 37),(R Z2429 u127 127),Z3410⟩⟩,⟨⟨⟨Z153,Z3718,Z153,Z153⟩,⟨(R u21 Z1131 21),Z4122,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u101 Z1901 101),Z2690⟩,⟨⟨Z500,Z3903,Z500,Z500⟩,(R u92 Z1328 92),(R u121 Z2109 121),(R u57 Z2927 57)⟩,⟨⟨Z724,Z3983,Z724,Z724⟩,Z1518,Z2271,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z932,Z4052,Z932,Z932⟩,Z1751,Z2542,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z995,Z4073,Z995,Z995⟩,Z1791,Z2619⟩,⟨⟨Z308,Z3787,Z308,Z308⟩,⟨Z1189,Z4146,Z1189,Z1189⟩,(R u37 Z1970 37),Z2793⟩,⟨⟨Z543,(R Z3930 u12 12),Z543,Z543⟩,(R u92 Z1426 92),Z2194,(R u57 Z2953 57)⟩,⟨⟨(R Z802 u12 12),Z4003,(R Z802 u12 12),(R Z802 u12 12)⟩,(R u63 Z1562 63),(R u110 Z2367 110),(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4090,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1839,Z2655⟩,⟨⟨(R u1 Z408 1),Z3840,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1223,Z2028,Z2851⟩,⟨⟨(R u92 Z610 92),Z3948,(R u92 Z610 92),(R u92 Z610 92)⟩,(R u92 Z1442 92),Z2228,(R u121 Z3028 121)⟩,⟨⟨Z822,Z4022,Z822,Z822⟩,(R u64 Z1610 64),(R u63 Z2394 63),Z3331⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3658,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1085 21),Z4109,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u37 Z1873 37),Z2677⟩,⟨⟨Z479,Z3882,Z479,Z479⟩,(R u121 Z1277 121),Z2059,(R Z2911 u128 128)⟩,⟨⟨(R Z670 u69 69),Z3967,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1490 85),Z2259,(R u121 Z3137 121)⟩,⟨⟨Z898,Z4039,Z898,Z898⟩,(R u101 (R u65 Z1703 65) 101),(R Z2457 u46 46),Z3446⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3733,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u21 Z1142 21),Z4128,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u37 Z1908 37),Z2697⟩,⟨⟨Z506,Z3911,Z506,Z506⟩,Z1358,Z2133,(R u121 Z2936 121)⟩,⟨⟨Z771,Z3987,Z771,Z771⟩,Z1529,(R Z2299 u46 46),(R u63 Z3227 63)⟩,⟨⟨Z943,Z4056,Z943,Z943⟩,Z1755,Z2563,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3570,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1014 u28 28),Z4077,(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1799,Z2642⟩,⟨⟨Z336,Z3800,Z336,Z336⟩,⟨Z1195,Z4151,Z1195,Z1195⟩,(R u101 Z1987 101),Z2797⟩,⟨⟨Z554,(R Z3934 u12 12),Z554,Z554⟩,(R u92 Z1430 92),Z2205,Z2999⟩,⟨⟨Z808,Z4008,Z808,Z808⟩,(R u63 Z1572 63),(R u110 Z2371 110),(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1065 85),Z4095,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1844,Z2660⟩,⟨⟨(R u65 Z443 65),Z3859,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1230,Z2043,(R u64 Z2861 64)⟩,⟨⟨Z619,Z3952,Z619,Z619⟩,(R u21 Z1449 21),Z2235,(R u121 Z3041 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4026,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u92 Z1643 92),(R u63 Z2401 63),Z3339⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1106 85),Z4114,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1889 101),Z2681⟩,⟨⟨Z488,Z3888,Z488,Z488⟩,Z1305,(R u57 Z2074 57),(R u57 Z2919 57)⟩,⟨⟨Z688,Z3972,Z688,Z688⟩,Z1501,Z2263,Z3158⟩,⟨⟨Z906,Z4043,Z906,Z906⟩,Z1726,(R u110 Z2472 110),Z3458⟩⟩,⟨⟨⟨Z182,Z3760,Z182,Z182⟩,⟨Z1154,Z4133,Z1154,Z1154⟩,(R u101 Z1932 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z510,(R Z3918 u12 12),Z510,Z510⟩,(R Z1365 u28 28),Z2141,(R u121 Z2940 121)⟩,⟨⟨Z775,Z3991,Z775,Z775⟩,Z1537,(R u110 (R u101 Z2311 101) 110),(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z954,Z4060,Z954,Z954⟩,Z1760,(R Z2589 u122 122),Z3514⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
