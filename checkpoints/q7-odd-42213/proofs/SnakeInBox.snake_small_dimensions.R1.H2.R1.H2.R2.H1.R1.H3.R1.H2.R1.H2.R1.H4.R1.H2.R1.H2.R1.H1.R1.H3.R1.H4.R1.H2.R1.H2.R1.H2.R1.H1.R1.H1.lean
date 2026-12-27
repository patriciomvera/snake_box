import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2687892 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548666662936) (lf 57349) (lf 57349)) (lf 100616656707719) (lf 6241787981) (lf 2039989)) (node (node (lf 92918464454789) (lf 138549740404776) (lf 92918464454789) (lf 92918464454789)) (lf 16040452263) (lf 122060220711062) (lf 3383707)) (node (node (lf 99516339658901) (lf 125358553464916) (lf 99516339658901) (lf 99516339658901)) (lf 8254890043) (lf 139103322218653) (lf 3506487)) (node (lf 51131384569869) (lf 1613893) (lf 62129454227529) (lf 3342701))) (node (node (node (lf 1409359877) (lf 10469900316) (lf 1409359877) (lf 1409359877)) (lf 89464347826477860678582280) (lf 7449731143) (lf 13872496543862660726840)) (node (node (lf 918828891648401540) (lf 116560447045686) (lf 918828891648401540) (lf 918828891648401540)) (lf 797232803100295312) (lf 136903762043093) (lf 3473689)) (node (node (lf 47830836371475) (lf 136354475212896) (lf 47830836371475) (lf 47830836371475)) (lf 95509714830349899919622172) (lf 122610245099679) (lf 3342663)) (node (lf 105014032031887) (lf 47833655336967) (lf 136904835899561) (lf 3506553))) (node (node (node (lf 2617319431) (lf 10604118046) (lf 2617319431) (lf 2617319431)) (lf 1433763) (lf 123709085524113) (lf 1007711)) (node (node (lf 82209907429036952849055752) (lf 125357211287616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 103366241058964) (lf 8265118743802991411352) (lf 3178789)) (node (node (lf 118209782145171) (lf 16913358972) (lf 118209782145171) (lf 118209782145171)) (lf 34638576148511) (lf 55531981545509) (lf 3490133)) (node (lf 87046201075363972919820304) (lf 1646665) (lf 68726792429613) (lf 10939924496))) (node (node (node (lf 40134925950983) (lf 917539) (lf 40134925950983) (lf 40134925950983)) (lf 15906218125) (lf 121510330671253) (lf 8389533793)) (node (node (lf 46731190509587) (lf 1597552) (lf 46731190509587) (lf 46731190509587)) (lf 31339772813337) (lf 53332555767837) (lf 3326251)) (node (lf 118757524684948) (lf 35738356260897) (lf 130857454854342) (lf 3309923)) (node (lf 88255274414894044026257412) (lf 7969930299079227113608) (lf 7584194641) (lf 85772107743256)))) (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (lf 6715398561535624495238) (lf 7315628109) (lf 1876149)) (node (node (lf 110511187435657) (lf 109963242962996) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 66526426882133) (lf 3244303)) (node (node (lf 7822230220957683957892) (lf 136353669906516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819341499) (lf 6510338135) (lf 3244349)) (node (lf 121508719730837) (lf 46734143692805) (lf 57731139051561) (lf 3482023))) (node (node (node (lf 4630683653) (lf 92369580261406) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957412) (lf 14966989007) (lf 8389615707)) (node (node (lf 43432789811215) (lf 126456051843126) (lf 43432789811215) (lf 43432789811215)) (lf 3959873587) (lf 136903762043081) (lf 3277083)) (node (node (lf 47832447049751) (lf 15772450916) (lf 47832447049751) (lf 47832447049751)) (lf 106115557138605) (lf 106389051217826615441096736) (lf 3490121)) (node (lf 18144022470673) (lf 56630687883271) (lf 1117020816129196200) (lf 3375485))) (node (node (node (lf 4764917767) (lf 12080930868) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 5704933395) (lf 7449862207)) (node (node (lf 936845489248256140) (lf 12885819456) (lf 936845489248256140) (lf 936845489248256140)) (lf 93696104730989123407855654) (lf 8255152219) (lf 3309863)) (node (lf 7896026205551422750854) (lf 4228309039) (lf 13134568226422340206628) (lf 3424599)) (node (lf 811043) (lf 44535120437257) (lf 1067481769849749676) (lf 105562780467216))) (node (node (node (lf 40133852209157) (lf 16912449571) (lf 40133852209157) (lf 40133852209157)) (lf 7449485359) (lf 52232641372183) (lf 3187075)) (node (node (lf 29138736029701) (lf 16913031292) (lf 29138736029701) (lf 29138736029701)) (lf 66524279136281) (lf 51132995575837) (lf 3277107)) (node (lf 32437673631771) (lf 106115624304816) (lf 1908841) (lf 3424613)) (node (lf 30239724216359) (lf 745551) (lf 974931) (lf 100065759117336)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 26940786663433) (lf 15906513101) (lf 8121147447)) (node (node (lf 24740957921293) (lf 125356405981236) (lf 24740957921293) (lf 24740957921293)) (lf 62125695672361) (lf 66526426882073) (lf 3358995)) (node (node (lf 47830433718291) (lf 15772336214) (lf 47830433718291) (lf 47830433718291)) (lf 33539064504349) (lf 6376054863) (lf 3408193)) (node (lf 990895282651824268) (lf 97926090784102505085681668) (lf 66527500509225) (lf 3473779))) (node (node (node (lf 10000343173) (lf 13087522846) (lf 10000343173) (lf 10000343173)) (lf 385069) (lf 1712209) (lf 8255135803)) (node (node (lf 113810124972175) (lf 136351656640566) (lf 113810124972175) (lf 113810124972175)) (lf 29140480991253) (lf 123709622493337) (lf 3522845)) (node (node (lf 100615582834835) (lf 15435956326) (lf 100615582834835) (lf 100615582834835)) (lf 139101174472877) (lf 123709958095064) (lf 3244363)) (node (lf 35736342749201) (lf 127008023060679) (lf 1007723) (lf 3539325))) (node (node (node (lf 13355786375) (lf 13423108168) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 51132995625029) (lf 1024097)) (node (node (lf 1543675923) (lf 14228676692) (lf 1543675923) (lf 1543675923)) (lf 93696104730988573316399126) (lf 14967087323) (lf 3457321)) (node (lf 84626873552489231146975240) (lf 106115691405495) (lf 1062977070777794724) (lf 3440987)) (node (lf 29140078370853) (lf 99135754491495030974873608) (lf 7584210991) (lf 117657408552976))) (node (node (node (lf 40134926082057) (lf 109962437656616) (lf 40134926082057) (lf 40134926082057)) (lf 4228243471) (lf 103367511405016791359471638) (lf 3260675)) (node (node (lf 46731190509573) (lf 125357748158536) (lf 46731190509573) (lf 46731190509573)) (lf 66524279119913) (lf 123709890978005) (lf 3424565)) (node (lf 120407194837147) (lf 12953567408) (lf 57731273498665) (lf 3359079)) (node (lf 56628540153895) (lf 1679555) (lf 1007667) (lf 116558433779736)))) (node (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (lf 31339370061833) (lf 5436465223) (lf 7986798679)) (node (node (lf 86321394720901) (lf 138550545711156) (lf 86321394720901) (lf 86321394720901)) (lf 106114751783057) (lf 66526426865689) (lf 3178773)) (node (node (lf 30238247673863) (lf 125359358771296) (lf 30238247673863) (lf 30238247673863)) (lf 33538661785629) (lf 123710025195679) (lf 3293509)) (node (lf 86441664234464075638292494) (lf 1630279) (lf 136904835915977) (lf 3375481))) (node (node (node (lf 11074117765) (lf 123155906297886) (lf 11074117765) (lf 11074117765)) (lf 876603) (lf 123709085573321) (lf 8389369917)) (node (node (lf 82209907356971112272592904) (lf 109964048269376) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11363464596172608782356) (lf 123709622395033) (lf 3490079)) (node (node (lf 118208171548823) (lf 1925232) (lf 118208171548823) (lf 118208171548823)) (lf 35738356244535) (lf 6913040483) (lf 3375445)) (node (lf 35736342700049) (lf 127008023044231) (lf 68727060930661) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 15302156388) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686285) (lf 12544200349672429731860) (lf 991297)) (node (node (lf 15944596496403) (lf 15302418532) (lf 15944596496403) (lf 15944596496403)) (lf 12752183446) (lf 1810525) (lf 3195179)) (node (lf 84628054252200188107210760) (lf 106115691307167) (lf 108203214755541699262988326) (lf 3342685)) (node (lf 55528088969221) (lf 128107132035271) (lf 131407344681134) (lf 9664552976))) (node (node (node (lf 92919001325703) (lf 125355600674856) (lf 92919001325703) (lf 92919001325703)) (lf 12819243183) (lf 122060287959238) (lf 3391749)) (node (node (lf 86321931657363) (lf 136352864600136) (lf 86321931657363) (lf 86321931657363)) (lf 66524279021593) (lf 123709890928845) (lf 3359031)) (node (lf 981886983952621714) (lf 680003) (lf 66527500755017) (lf 3506535)) (node (lf 88859811084653856798556166) (lf 1794243) (lf 13651140118577370775602) (lf 10201423896))))) (node (node (node (node (node (lf 548869) (lf 86871887822876) (lf 548869) (lf 548869)) (lf 127005875314855) (lf 7315529805) (lf 2072805)) (node (node (lf 92919001325701) (lf 100067638165556) (lf 92919001325701) (lf 92919001325701)) (lf 12819226767) (lf 1777753) (lf 3178761)) (node (node (lf 99516071190661) (lf 14227955796) (lf 99516071190661) (lf 99516071190661)) (lf 4228341787) (lf 9298154428528259072156) (lf 3522871)) (node (lf 85837127663781805736280084) (lf 46734412161093) (lf 62129454227497) (lf 3285391))) (node (node (node (lf 2483101701) (lf 136349911810076) (lf 2483101701) (lf 2483101701)) (lf 89464347826477860678565896) (lf 5302181903) (lf 16712016089)) (node (node (lf 918828892453707908) (lf 117659958689846) (lf 918828892453707908) (lf 918828892453707908)) (lf 3691421747) (lf 123709622509769) (lf 3490073)) (node (node (lf 47832446984211) (lf 138553498501216) (lf 47832446984211) (lf 47832446984211)) (lf 106115557187765) (lf 1004422578034032798) (lf 3375433)) (node (lf 999886538786652302) (lf 56629748359175) (lf 128108474212521) (lf 3539321))) (node (node (node (lf 4764803079) (lf 136350046027806) (lf 4764803079) (lf 4764803079)) (lf 1532067) (lf 941365585509941392) (lf 1007679)) (node (node (lf 114908697059465) (lf 126456722931776) (lf 114908697059465) (lf 114908697059465)) (lf 1499191) (lf 9150562459341049888920) (lf 3309861)) (node (node (lf 118209782210711) (lf 16643981424) (lf 118209782210711) (lf 118209782210711)) (lf 4228341815) (lf 57731139018789) (lf 3539285)) (node (lf 303139) (lf 44535120453701) (lf 110016824881924623630434348) (lf 92368640737296))) (node (node (node (lf 22541129293829) (lf 1335408) (lf 22541129293829) (lf 22541129293829)) (lf 1433647) (lf 990910679573102740) (lf 8389533761)) (node (node (lf 46732801122323) (lf 16643981379) (lf 46732801122323) (lf 46732801122323)) (lf 66524279136309) (lf 68725987057741) (lf 3440941)) (node (lf 118757524684936) (lf 35738221944865) (lf 130857454854310) (lf 3342691)) (node (lf 8412490009117514285188) (lf 8560262138234951729288) (lf 62129722499121) (lf 10939990040)))) (node (node (node (node (lf 1204357) (lf 100066027552796) (lf 1204357) (lf 1204357)) (lf 8486285992611741450374) (lf 7315496973) (lf 991351)) (node (node (lf 110512261243017) (lf 116560312827956) (lf 110512261243017) (lf 110512261243017)) (lf 26941189333009) (lf 48934106603545) (lf 3375377)) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (lf 12685107355) (lf 6510338127) (lf 3277117)) (node (lf 846763051944411276) (lf 55530236715013) (lf 66528037642313) (lf 3359091))) (node (node (node (lf 4630814725) (lf 98966650126366) (lf 4630814725) (lf 4630814725)) (lf 1044928033423917192) (lf 14966972615) (lf 8389615675)) (node (node (lf 9961593105864873598982) (lf 12214689846) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3691405331) (lf 119311441666201) (lf 3391773)) (node (node (lf 47832446984199) (lf 15301738596) (lf 47832446984199) (lf 47832446984199)) (lf 106115557138589) (lf 123710025212113) (lf 3539273)) (node (lf 35736342749213) (lf 98531217785703672605851654) (lf 893035) (lf 3416479))) (node (node (node (lf 4765048839) (lf 12215148598) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 5839151123) (lf 14093861976347205419070)) (node (node (lf 936845489248256136) (lf 136352327729216) (lf 936845489248256136) (lf 936845489248256136)) (lf 93696104730989123407855638) (lf 6376087635) (lf 3375401)) (node (lf 1253401) (lf 4228309023) (lf 13134550210374361710628) (lf 3473751)) (node (lf 1351843) (lf 57729259970569) (lf 1957999) (lf 13087408144))) (node (node (node (lf 22541666230281) (lf 16912769148) (lf 22541666230281) (lf 22541666230281)) (lf 4228243495) (lf 103367511432038939215151174) (lf 3195139)) (node (node (lf 46730922074117) (lf 116561655005256) (lf 46730922074117) (lf 46730922074117)) (lf 35737953542185) (lf 68725718556701) (lf 3309875)) (node (lf 50029859676187) (lf 106115624304816) (lf 62129454243941) (lf 3457381)) (node (lf 25841275035655) (lf 876635) (lf 974899) (lf 105563317338136)))) (node (node (node (node (lf 1335431) (lf 109961632350236) (lf 1335431) (lf 1335431)) (lf 31338833174537) (lf 14832738501) (lf 974951)) (node (node (lf 42333143965709) (lf 12080472116) (lf 42333143965709) (lf 42333143965709)) (lf 35737416572945) (lf 53332287332377) (lf 3391763)) (node (node (lf 17044108140551) (lf 14362214486) (lf 17044108140551) (lf 17044108140551)) (lf 68723570860085) (lf 52232641437727) (lf 3547567)) (node (lf 52229017165847) (lf 97926681079912863791333380) (lf 136904835916005) (lf 3506547))) (node (node (node (lf 11074084997) (lf 109961766567966) (lf 11074084997) (lf 11074084997)) (lf 483373) (lf 62127843434569) (lf 2072701)) (node (node (lf 927837190414786694) (lf 138550679928886) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538930286629) (lf 136903762026697) (lf 3359007)) (node (node (lf 118207768879251) (lf 136354877866086) (lf 118207768879251) (lf 118207768879251)) (lf 139101174472861) (lf 123709958095056) (lf 3260747)) (node (lf 18143888220177) (lf 118210990497927) (lf 1941739) (lf 3359103))) (node (node (node (lf 11208417415) (lf 14228414548) (lf 11208417415) (lf 11208417415)) (lf 7315234829) (lf 48933972254741) (lf 1024065)) (node (node (lf 82814444134824463330082835) (lf 14362894422) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 105015642742935) (lf 14832853147) (lf 3506473)) (node (lf 84628054144109948558278664) (lf 106115691405471) (lf 1892455) (lf 3178845)) (node (lf 55528357437477) (lf 99135754527523827993837576) (lf 7449927759) (lf 123154966773776))) (node (node (node (lf 79791760533807327459983364) (lf 116559507521576) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449600047) (lf 103367511432038939215052822) (lf 3293443)) (node (node (lf 46732801187861) (lf 126457259802696) (lf 46732801187861) (lf 46732801187861)) (lf 66524279119897) (lf 139103322218715) (lf 3473717)) (node (lf 120407194820755) (lf 12953551024) (lf 66528037642343) (lf 3408231)) (node (lf 56627600613383) (lf 1794253) (lf 811091) (lf 117657945423896)))) (node (node (node (node (lf 873787397950718084) (lf 125354795368476) (lf 873787397950718084) (lf 873787397950718084)) (lf 89464347826477860678582308) (lf 6376005711) (lf 7986798647)) (node (node (lf 112709673787525) (lf 105565330604086) (lf 112709673787525) (lf 112709673787525)) (lf 106114751766697) (lf 53332287234073) (lf 3211543)) (node (node (lf 47830433718279) (lf 126458870415456) (lf 47830433718279) (lf 47830433718279)) (lf 68723570810925) (lf 123710025162959) (lf 3342661)) (node (lf 86441664369572614550798358) (lf 47834058006599) (lf 136904835915945) (lf 3408249))) (node (node (node (lf 11074183301) (lf 125354929586206) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 123709085573265) (lf 68726792364093)) (node (node (lf 82209907429028706310520840) (lf 116561118134336) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11363446580124630417428) (lf 136904298930329) (lf 3522847)) (node (node (lf 100615582834823) (lf 16643981419) (lf 100615582834823) (lf 100615582834823)) (lf 35738356211759) (lf 106993846205060452603936802) (lf 3391829)) (node (lf 53328528744465) (lf 7896134315035445444742) (lf 62129722662989) (lf 3506559))) (node (node (node (lf 1122313) (lf 15436374118) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 12544182333624451366932) (lf 925793)) (node (node (lf 29138736029715) (lf 1597547) (lf 29138736029715) (lf 29138736029715)) (lf 12282282134) (lf 68725718605909) (lf 3244331)) (node (lf 84628054252200188107194376) (lf 105015642808479) (lf 108203214782563847118569510) (lf 3318163)) (node (lf 55528894341157) (lf 128106595147913) (lf 7584211053) (lf 9664593936))) (node (node (node (lf 110511187370119) (lf 126455112319016) (lf 110511187370119) (lf 110511187370119)) (lf 11879702671) (lf 999917878962077846) (lf 3416479)) (node (node (lf 99516071190675) (lf 138551887888456) (lf 99516071190675) (lf 99516071190675)) (lf 1531963) (lf 139103322218709) (lf 3408183)) (node (lf 1286173) (lf 811075) (lf 66527500754985) (lf 3539303)) (node (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 2072825) (lf 15771828248))))) (node (node (node (node (node (lf 155655) (lf 10940022812) (lf 155655) (lf 155655)) (lf 127004935774343) (lf 6241755205) (lf 2072789)) (node (node (lf 110511187370117) (lf 105565196386356) (lf 110511187370117) (lf 110511187370117)) (lf 16040583343) (lf 53332287348821) (lf 3178765)) (node (node (lf 117108257235077) (lf 15772319828) (lf 117108257235077) (lf 117108257235077)) (lf 8254873627) (lf 1826911) (lf 3473723)) (node (lf 85837127663780156267462668) (lf 55530505183301) (lf 66527500738633) (lf 3342703))) (node (node (node (lf 4630585349) (lf 138548935098396) (lf 4630585349) (lf 4630585349)) (lf 128104447402121) (lf 7449862223) (lf 16712007896)) (node (node (lf 17043571204103) (lf 123157516910646) (lf 17043571204103) (lf 17043571204103)) (lf 3959857203) (lf 136904298930391) (lf 3522841)) (node (node (lf 30238650327047) (lf 126459138850916) (lf 30238650327047) (lf 30238650327047)) (lf 106115557187741) (lf 1843297) (lf 3408201)) (node (lf 999903581552427150) (lf 56630687948871) (lf 136904835670185) (lf 3187075))) (node (node (node (lf 4764852231) (lf 138549069316126) (lf 4764852231) (lf 4764852231)) (lf 1053944579064430754) (lf 5839167571) (lf 909407)) (node (node (lf 792713258540826760) (lf 12885778496) (lf 792713258540826760) (lf 792713258540826760)) (lf 34638307581975) (lf 1794139) (lf 3211559)) (node (node (lf 118209782145159) (lf 16912449648) (lf 118209782145159) (lf 118209782145159)) (lf 4228341791) (lf 59930162274341) (lf 3359063)) (node (lf 319523) (lf 40136939708425) (lf 139104127590605) (lf 98965710602256))) (node (node (node (lf 40133315338245) (lf 16643981347) (lf 40133315338245) (lf 40133315338245)) (lf 3288719399) (lf 1761367) (lf 8389402689)) (node (node (lf 29139004497941) (lf 16644595832) (lf 29139004497941) (lf 29139004497941)) (lf 31339772715033) (lf 68725987057693) (lf 3440943)) (node (lf 118757524668552) (lf 4362477601) (lf 127558852591782) (lf 3375461)) (node (lf 8412526040113556504708) (lf 8560262142083443769480) (lf 111225344864161882050265136) (lf 92369177608216)))) (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 14027432133) (lf 8121147495)) (node (node (lf 7379454313395251101828) (lf 117659824472116) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62125695688745) (lf 66526426882121) (lf 3440913)) (node (node (lf 17044108140563) (lf 123159664394326) (lf 17044108140563) (lf 17044108140563)) (lf 12819325083) (lf 6376087639) (lf 3309885)) (node (lf 990878240020267148) (lf 55531042086981) (lf 66528037642281) (lf 3391859))) (node (node (node (lf 78582687194285503361908741) (lf 100066161770526) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1044931881915957384) (lf 16040714439) (lf 1007707)) (node (node (lf 87420906365063) (lf 15772074038) (lf 87420906365063) (lf 87420906365063)) (lf 92484965266054652776169490) (lf 136903762043033) (lf 3440925)) (node (node (lf 84022336846697872777953286) (lf 136354743648356) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 139101174472885) (lf 1013431976714764496) (lf 3162443)) (node (lf 18144022437905) (lf 118211393167559) (lf 909419) (lf 3441021))) (node (node (node (lf 10134560903) (lf 12886237248) (lf 10134560903) (lf 10134560903)) (lf 4094009381) (lf 6107586579) (lf 1024121)) (node (node (lf 936845489248239752) (lf 138551351017536) (lf 936845489248239752) (lf 936845489248239752)) (lf 93696104703966975552176150) (lf 8255135771) (lf 3408169)) (node (lf 13745439023113) (lf 4228243487) (lf 13134568224772871192612) (lf 3490135)) (node (lf 1368227) (lf 99135754527527676485877828) (lf 7584211047) (lf 109960827043856))) (node (node (node (lf 40133852274697) (lf 98967321215016) (lf 40133852274697) (lf 40133852274697)) (lf 3154436111) (lf 103366625961301253300994070) (lf 3227907)) (node (node (lf 46732801155093) (lf 117661166649416) (lf 46732801155093) (lf 46732801155093)) (lf 35737953542169) (lf 105181121531399715726917660) (lf 3375413)) (node (lf 10404369013426501148690) (lf 12953567420) (lf 66527500755045) (lf 3506533)) (node (lf 56628003282983) (lf 12175328519692063703106) (lf 1007715) (lf 13087473688)))) (node (node (node (node (lf 1597575) (lf 116558702215196) (lf 1597575) (lf 1597575)) (lf 57727112241161) (lf 15906480269) (lf 974935)) (node (node (lf 9887797121270329483268) (lf 12080513076) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695639569) (lf 66526426865737) (lf 3424531)) (node (node (lf 30238650343447) (lf 136353804124246) (lf 30238650343447) (lf 30238650343447)) (lf 35738221977629) (lf 6376054815) (lf 3178821)) (node (lf 52231030448159) (lf 112713432342661) (lf 128108608659657) (lf 3539315))) (node (node (node (lf 13221568645) (lf 116558836432926) (lf 13221568645) (lf 13221568645)) (lf 483375) (lf 62127843418129) (lf 68727732019293)) (node (node (lf 927837191354310790) (lf 12885450816) (lf 927837191354310790) (lf 927837191354310790)) (lf 33538661720085) (lf 136903762026649) (lf 3408159)) (node (node (lf 87421443301511) (lf 138553901154406) (lf 87421443301511) (lf 87421443301511)) (lf 9298010295745849426076) (lf 123709958062288) (lf 3293515)) (node (lf 35736342732825) (lf 127007083520135) (lf 1958123) (lf 3383707))) (node (node (node (lf 13355901063) (lf 14362632278) (lf 13355901063) (lf 13355901063)) (lf 90673421238059478307602444) (lf 51132995510293) (lf 991345)) (node (node (lf 10134659219) (lf 15033172035) (lf 10134659219) (lf 10134659219)) (lf 104465886920854) (lf 14967070875) (lf 3522857)) (node (lf 84628054252200188107210772) (lf 106115691372719) (lf 108203214782563847118798918) (lf 3277149)) (node (lf 29139809902597) (lf 99135754527527676485877768) (lf 7449927727) (lf 125353990062096))) (node (node (node (lf 79791760605869319544422404) (lf 117659019165736) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 91277957943850287122137102) (lf 103367511432038389123694614) (lf 3326211)) (node (node (lf 46732801122309) (lf 13422649416) (lf 46732801122309) (lf 46732801122309)) (lf 35737953443865) (lf 123709890977949) (lf 3506485)) (node (lf 120409073901723) (lf 565315) (lf 62129454243913) (lf 3424615)) (node (lf 56628540203047) (lf 1695939) (lf 811059) (lf 123155503644696)))) (node (node (node (node (lf 1089541) (lf 126454307012636) (lf 1089541) (lf 1089541)) (lf 89464347790445215167578120) (lf 7449747535) (lf 7986667575)) (node (node (lf 112711552868493) (lf 13087719478) (lf 112711552868493) (lf 112711552868493)) (lf 106114751766673) (lf 66526426767385) (lf 3375385)) (node (node (lf 47832447000599) (lf 15033262176) (lf 47832447000599) (lf 47832447000599)) (lf 68723570810909) (lf 123710025162911) (lf 3211591)) (node (lf 86441664369572614550765582) (lf 56630151028807) (lf 128108608430249) (lf 3449251))) (node (node (node (lf 13221666949) (lf 126454441230366) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 123709085556937) (lf 14020088513050138345532)) (node (node (lf 82209907429036952849072140) (lf 117660629778496) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11363464594523139899412) (lf 136903761928345) (lf 3211553)) (node (node (lf 118207768879239) (lf 16644923512) (lf 118207768879239) (lf 118207768879239)) (lf 4362592311) (lf 1876069) (lf 3424597)) (node (lf 53330676293657) (lf 8486430125394151096454) (lf 62129722662957) (lf 3539327))) (node (node (node (lf 22541666164743) (lf 1335403) (lf 22541666164743) (lf 22541666164743)) (lf 11611185293) (lf 12544200348022960848916) (lf 925761)) (node (node (lf 46730922074131) (lf 1925315) (lf 46730922074131) (lf 46730922074131)) (lf 104465886920854) (lf 51133398294557) (lf 3260715)) (node (lf 84122707067016) (lf 860289795624386718) (lf 108203214782563297027211302) (lf 3490145)) (node (lf 55528894275589) (lf 128107132035209) (lf 62129856946257) (lf 136349106503696))) (node (node (node (lf 110512261111943) (lf 11275206696) (lf 110512261111943) (lf 110512261111943)) (lf 12819226791) (lf 122060287959190) (lf 3514795)) (node (node (lf 117108257235091) (lf 117661971955796) (lf 117108257235091) (lf 117108257235091)) (lf 4228358203) (lf 139103322218701) (lf 3424567)) (node (lf 33537051025421) (lf 1614019) (lf 57731273269289) (lf 3178861)) (node (lf 100617059377319) (lf 1679437) (lf 2040037) (lf 10201464856))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 92369446043676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 7315497029) (lf 2072757)) (node (node (lf 92919001391241) (lf 13087703092) (lf 92919001391241) (lf 92919001391241)) (lf 8781505959783715618958) (lf 48934106603593) (lf 3244301)) (node (node (lf 7822230218758660702340) (lf 14227996756) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 94905178124558541550665754) (lf 6510338139) (lf 3178813)) (node (lf 85837127663781805736230924) (lf 55531042054213) (lf 66527500738601) (lf 3408241))) (node (node (node (lf 2483134469) (lf 10940039198) (lf 2483134469) (lf 2483134469)) (lf 792726454291169416) (lf 14027448519) (lf 1024123)) (node (node (lf 25840603766799) (lf 125356540198966) (lf 25840603766799) (lf 25840603766799)) (lf 3557187603) (lf 123709622509721) (lf 3244315)) (node (node (lf 47830836371463) (lf 15301697636) (lf 47830836371463) (lf 47830836371463)) (lf 139101174472891) (lf 53332690051105) (lf 3457353)) (node (lf 18144022470681) (lf 47834057990151) (lf 1049465172316979368) (lf 3219847))) (node (node (node (lf 2617434119) (lf 11275624488) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 6107603027) (lf 778303)) (node (node (lf 936828446616682632) (lf 15772155968) (lf 936828446616682632) (lf 936828446616682632)) (lf 93694038668630720082395158) (lf 6376104027) (lf 3227943)) (node (node (lf 6715326495144419672198) (lf 138555109113976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 34638307647519) (lf 13134568226422340206660) (lf 3408215)) (node (lf 417827) (lf 57729259986953) (lf 139104127590573) (lf 100065222246416))) (node (node (node (lf 22541666164741) (lf 16644333688) (lf 22541666164741) (lf 22541666164741)) (lf 4228259887) (lf 65427317907527) (lf 3162371)) (node (node (lf 46731190542357) (lf 16912449603) (lf 46731190542357) (lf 46731190542357)) (lf 66524279136297) (lf 68725718556749) (lf 3457327)) (node (lf 17044376608787) (lf 96716463925156082222497824) (lf 130857387475110) (lf 3391845)) (node (lf 1368103) (lf 647245) (lf 974947) (lf 98966247473176)))) (node (node (node (node (lf 1597573) (lf 10469531676) (lf 1597573) (lf 1597573)) (lf 22542605918217) (lf 14832771277) (lf 8121147479)) (node (node (lf 15944059559941) (lf 123157382692916) (lf 15944059559941) (lf 15944059559941)) (lf 26941055115281) (lf 48934106505241) (lf 3522833)) (node (node (lf 30238247673875) (lf 125358687682646) (lf 30238247673875) (lf 30238247673875)) (lf 1548349) (lf 52232909938719) (lf 3211583)) (node (lf 990895282651873428) (lf 55531042021381) (lf 62129453998121) (lf 3424627))) (node (node (node (lf 9463472261) (lf 105563719991326) (lf 9463472261) (lf 9463472261)) (lf 1044931881915941000) (lf 16040845519) (lf 1007675)) (node (node (lf 96217938927759) (lf 12214730806) (lf 96217938927759) (lf 96217938927759)) (lf 1482805) (lf 136904298930389) (lf 3490077)) (node (node (lf 87421443301523) (lf 138553766936676) (lf 87421443301523) (lf 87421443301523)) (lf 106115557073053) (lf 1013431976714764496) (lf 3195211)) (node (lf 35736342749209) (lf 127007486189767) (lf 876643) (lf 3473789))) (node (node (node (lf 11208302727) (lf 1597603) (lf 11208302727) (lf 11208302727)) (lf 4094009357) (lf 1744981) (lf 1024113)) (node (node (lf 1204243) (lf 13423370312) (lf 1204243) (lf 1204243)) (lf 93696104730989123407757334) (lf 104576584825608357357961242) (lf 3424553)) (node (lf 18143619768329) (lf 96111964126363120197550110) (lf 13134568226422339960868) (lf 3539287)) (node (lf 1351717) (lf 99135164195684672269221896) (lf 7584211023) (lf 116557896908816))) (node (node (node (lf 40134926016521) (lf 13087604776) (lf 40134926016521) (lf 40134926016521)) (lf 7449468967) (lf 103367511432038939215151126) (lf 3252619)) (node (node (lf 29139004465157) (lf 123158724870216) (lf 29139004465157) (lf 29139004465157)) (lf 31339638497305) (lf 105181121517887267174711324) (lf 3391797)) (node (lf 87421711769747) (lf 106115624304816) (lf 57731273498697) (lf 3539301)) (node (lf 30239321546759) (lf 1695949) (lf 1007699) (lf 109961363914776)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 31339370061861) (lf 1695823) (lf 974903)) (node (node (lf 9887797121271134789636) (lf 136351522422836) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 106114751783081) (lf 48933972287513) (lf 3522835)) (node (node (lf 47830836387863) (lf 138552827412566) (lf 47830836387863) (lf 47830836387863)) (lf 68723839311925) (lf 123710025195735) (lf 3227973)) (node (lf 17044242358287) (lf 8412670172895966150788) (lf 128108608659625) (lf 3252619))) (node (node (node (lf 10000375941) (lf 117658348077086) (lf 10000375941) (lf 10000375941)) (lf 876591) (lf 62127843385361) (lf 8389501021)) (node (node (lf 1187857) (lf 13087801408) (lf 1187857) (lf 1187857)) (lf 11363464596172608782372) (lf 136904298930377) (lf 3440927)) (node (node (lf 100615985504407) (lf 917611) (lf 100615985504407) (lf 100615985504407)) (lf 1564735) (lf 123709823844560) (lf 3342667)) (node (lf 53328528777241) (lf 127008023109831) (lf 1941613) (lf 3408255))) (node (node (node (lf 13356032135) (lf 15033720928) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 12544200349672429731908) (lf 991329)) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (lf 12752183462) (lf 122060556427418) (lf 3162411)) (node (lf 84628054252196339615170568) (lf 106115691372703) (lf 108203214782563847118798886) (lf 3293533)) (node (lf 55528894308389) (lf 99135754527527676485861384) (lf 110620845065368920025317422) (lf 126453501706256))) (node (node (node (lf 84122371432583) (lf 123156577386536) (lf 84122371432583) (lf 84122371432583)) (lf 11879702695) (lf 122609976533143) (lf 3350935)) (node (node (lf 83417800140907063963435012) (lf 13422690376) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 66524816023593) (lf 139103053766813) (lf 3522869)) (node (lf 837756402579759250) (lf 581699) (lf 62129454243881) (lf 3457383)) (node (lf 56628540137479) (lf 1794255) (lf 679987) (lf 125354526933016)))) (node (node (node (node (lf 872488965) (lf 10469859356) (lf 872488965) (lf 872488965)) (lf 89464347826474012186542088) (lf 6375989319) (lf 2039929)) (node (node (lf 112710479093893) (lf 109963377180726) (lf 112710479093893) (lf 112710479093893)) (lf 106114751733905) (lf 123709622509781) (lf 3408153)) (node (node (lf 30238650327059) (lf 15033303136) (lf 30238650327059) (lf 30238650327059)) (lf 68723570745373) (lf 123710025097375) (lf 3227975)) (node (lf 105014032031895) (lf 56630687899719) (lf 136904835899593) (lf 3473785))) (node (node (node (lf 1543577607) (lf 10604077086) (lf 1543577607) (lf 1543577607)) (lf 1532077) (lf 123709085556881) (lf 139104060407996)) (node (node (lf 82209907429036952849072136) (lf 123158187999296) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11363464596172608667668) (lf 9150593986187843240136) (lf 3244321)) (node (node (lf 118209782161559) (lf 16912449643) (lf 118209782161559) (lf 118209782161559)) (lf 4362592287) (lf 57731139264549) (lf 3473749)) (node (lf 87046201075363972919820312) (lf 8486466157489704943750) (lf 68726792429645) (lf 86871082516496))) (node (node (node (lf 40133852209159) (lf 1925283) (lf 40133852209159) (lf 40133852209159)) (lf 15906349229) (lf 12544200349672429617172) (lf 794689)) (node (node (lf 29139004465171) (lf 917571) (lf 29139004465171) (lf 29139004465171)) (lf 31339772813353) (lf 68725987057749) (lf 3309867)) (node (lf 972861642219094152) (lf 1581121) (lf 128108608413863) (lf 3514795)) (node (lf 88255274378863047984037892) (lf 8560262142083443769540) (lf 62129856946225) (lf 138548129792016))) (node (node (node (lf 84122371432581) (lf 136350717116456) (lf 84122371432581) (lf 84122371432581)) (lf 11745419407) (lf 118761685827734) (lf 3547567)) (node (node (lf 86321931657349) (lf 123159530176596) (lf 86321931657349) (lf 86321931657349)) (lf 4094124083) (lf 123709890863261) (lf 3473719)) (node (lf 51131384602653) (lf 1630403) (lf 66528037642341) (lf 3244397)) (node (lf 127005338443943) (lf 5436448837) (lf 2040021) (lf 136349643374616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25264548573115d 0x252e03b807f0035 0x6a4a6c44508dd 0x1d9a4a7c07b010a) (w 0x17a423649518f56 0x3b415c446d88e6 0x1d124a9c2a308e7 0x1ed437c49558f6a)) (q (w 0xb2c4acc69d12af 0x256e07682a302aa 0x8ec1a481e90591 0x19bc36086db03be) (w 0x1c333866d0cd2 0x122c0aa41df8c2e 0xc2c0bc46c1823a 0x1a720c6c18d0322))) (q (q (w 0x17dc237430b92aa 0xa8c165495d8bd6 0x121c22c495f8252 0x1ed43d94961888a) (w 0x6d407381508f67 0x259607282b892c7 0x251a4b3c5ed0c95 0x9124b4c6010c0e)) (q (w 0x22ea1a9c35306b2 0x25ae46588b90966 0x12d625a84bd11d5 0x25b625e84bb11dd) (w 0x25b449084b911f1 0x1fbc25b87f492df 0x1aaa4b8c96f0ffe 0x1ed439c46ab8f56)))) (q (q (q (w 0x259c2aa49738e8a 0x25d64b9845a92cf 0x25de222848908d6 0x25e6340878b0bf1) (w 0x1d2a378c79d0de1 0x25f63bb897b8f12 0x18924bfc9570dd9 0x17cc2a549818b4a)) (q (w 0x26163d5873a9307 0x1bb24c3c2e30575 0x80c2b249898d02 0x1d763af875c9317) (w 0xc16266830502d9 0x1ab4266c79d0e79 0x11f24c6c18708ba 0x12e445f498f8a3a))) (q (q (w 0x183c4bb49919172 0x4b634d812c92ef 0xb2234dc29b0489 0xb22138c27104da) (w 0xa8c4c346f98df2 0x18042fd8898930f 0x19f633e86ae9327 0x1abe2fd86051211)) (q (w 0xfb436f875b0e69 0x17ec44b49958476 0x80416d49978c0e 0x266632889468403) (w 0x1b824cdc5f10579 0x1e6a370c23b0cee 0x152a4cec6ef0f56 0x10341f2499f8bea))))) (q (q (q (q (w 0x95c12243e587c6 0x26863d586ee881b 0x268e43388e50035 0x26963a0875f0de9) (w 0x24524d3c45b0576 0x23b2255c4ab097a 0x12ae25588f9095a 0x26a63b587890e7d)) (q (w 0xb524d5c54b08b6 0x17dc22e49ad83fa 0x1d7c3a049af857a 0x72c0e6822a9363) (w 0x26d62db863e9367 0x1dc24dbc51d08f5 0x195446449b98f6a 0x26f632e89429377))) (q (q (w 0x8ea4dfc5f708b5 0x81411649c18dbe 0x80c16d49c38b3a 0xb2c33d86fa938b) (w 0x261c17182a30dde 0x20c400d49c78c22 0x13940c34831904e 0x73416d884a9393)) (q (w 0x4ec098801a9397 0x273e1998372939b 0x1eb24e8c6f10f59 0x2240af49d38f3a) (w 0x3fc07c801a93ab 0x2766241862493af 0x276e37787ab0d99 0x253c4eec0ff02c9)))) (q (q (q (w 0x253a4efc131139a 0x277c0b1816101f2 0x2786284846a93bf 0x1bf24f1c5f70571) (w 0x1e5c33646fd8f3a 0x279e00386db13cb 0xfb400389e50e61 0x27a615182b693cb)) (q (w 0x1c924f5c7970e61 0x135a4f6c73b0f56 0xb2227bc17109ee 0x19dc33a49ef8546) (w 0x1a143d2872c8ceb 0x17cc2a3467787da 0x1cec3b3845713e3 0x1d7c3a6467b8cf6))) (q (q (w 0x86a4fac70113e7 0x16242a549f783ae 0xe1c45c49f983ae 0x187423549fb9182) (w 0x27fe187836e93fb 0x280645385b9115d 0x11b24fec44513f9 0x18744af4a0393ea)) (q (w 0xb32502c2e112bf 0x1d7c39449f593ea 0x1a92369c6d30e53 0xcbc1a946a58cfe) (w 0x115a503c37306e2 0x39c4044a09870e 0x133626687ac9417 0x19be337866d000d)))))) (q (q (q (q (q (w 0xf3a340c6810df1 0x27821e7c45f13da 0x111430a845912e6 0x9f413b836a8df3) (w 0x27862fb845886d7 0x16e447b4a0d8576 0xe1c4484a0f91e2 0x19fc36a4a119112)) (q (w 0x1c0e33f87028dab 0x21f2509c1ff0489 0xaea50ac8f713f2 0x285e07682e10546) (w 0x33233fc67f0ded 0xe244784a19853e 0x279c11d4a1b871e 0x1b6e36d823a93cf))) (q (q (w 0x24aa50ec5f50591 0x1cc41f64a1f8b12 0x288e19182449443 0x1a7a512c17109ad) (w 0x1c92377c6ef0f56 0x3b415d4a2792a2 0x4541a5895a9453 0x1e243934a2b8c2e)) (q (w 0x282a517c6a1145b 0x27b422d4a0b81da 0x1c403687c29463 0x28d64c2869e9467) (w 0x199e3348667000d 0x24ba334c65b1289 0x28de2fe899303ae 0x28e632885fb0cd1)))) (q (q (q (w 0x1b4251dc9550dd9 0x28f635086d18f12 0x1b0451fc30b08e1 0x2906222861d023a) (w 0xdb2521c9f508e1 0x291e4228a4586ae 0x552524c67f1451 0xb1a525c459146a)) (q (w 0x20b2163c2cf0bd6 0x196c46442cf822e 0x20b637782ba8bd7 0x242a526c2a30599) (w 0x162410f4a4f8ca2 0xa740644a5183ae 0x1be627086f88193 0x294e45d82eb10e5))) (q (q (w 0x1b2a37cc0f30df1 0x18745214a558f6a 0x295e25686249487 0xf5252cc0d702c1) (w 0x22c0b24a5b80b6 0x297e25e89de94bb 0x288a530c7230799 0x25fc15c4a238652)) (q (w 0x29963da876494c7 0x1522533c13705b1 0x1da4534c2bb0bea 0x1eb4389879d0dee) (w 0x9fc05a46f78f62 0x29062458a4094d7 0x2252536c64f1165 0x29c64c98a6f8c9e))))) (q (q (q (q (w 0x29d61778a738c02 0x29de23885f30aa9 0x288a53cc64f115d 0x29ee1b8836d0532) (w 0x116253ec4eb12c1 0x2a060738a7f89d6 0x25a4541c64f1285 0x5a40b58994950b)) (q (w 0x2a263278946950f 0x29d41778a85112d 0x10e41f04a7585f2 0x2a3639283d69517) (w 0x1da24f6c9ed07ad 0x9dc1b849d393a6 0x2a4628b8478951f 0x1162549c14108fd))) (q (q (w 0x91254ac94d12e6 0x226254bc325065e 0x9f41b84a998c9e 0x5e254ec2771537) (w 0x9640c5819109ea 0x25f4238417986e6 0x180444242598ab6 0x2a865178152953f)) (q (w 0x1c9e393897b08e1 0x25ee02a805705b5 0xf4a551c42d0bb1 0x17544ca4a27944e) (w 0x18045424aa58ba6 0x1c9e39383d2950b 0x1c9a553c4a50c49 0x1c9e1e0844513f6)))) (q (q (q (w 0x58a554c27d0415 0x25ec5544aab809e 0x4fc23f82db05b2 0x9f4555820a9553) (w 0x11c2556c2db05b2 0xe7c243896112e6 0x18f2557c4450c32 0x1e243d686f31336)) (q (w 0x15243b4876b0f3a 0xc7427588c90b72 0x1eb629c856901e6 0x16c1cf84870e4d) (w 0x275c52f81651172 0x42c09d87ad101a 0x2aa445e8619155a 0x221416f81d71136))) (q (q (w 0x180446688c11176 0x8342fd85fd0bfe 0x12ec461884d116e 0x1c9e2b48a750fd6) (w 0xb423d6c5cd0c95 0x1ee437f864b0be2 0x1dd43bb879d0f12 0x230e25d86248eeb)) (q (w 0x1fac25d87270c49 0x84c2ac472794ea 0x1eac392877307a6 0x14e41c389f90ece) (w 0x17f430087f70fce 0x1fc42be839f0c32 0x129425789710fe6 0x149431284830976))))))) (q (q (q (q (q (q (w 0x17342aa499b8c3e 0xc7427589ae9563 0xd5454b49af81e6 0x1ff2559c37106e6) (w 0x2ade4008ab58c9e 0x193c4354ab98bf6 0x13f421e85369577 0x1dd63ba8556957b)) (q (w 0x18f2267c16b099d 0x16fc266c45d099a 0x1e743b44abf871a 0x18f44e985488ed3) (w 0x151a560c5c103a6 0x141429a4ac39352 0x1dde3c48776958b 0x1114508848708b5))) (q (q (w 0x147429a4ac78782 0x2b0618f8ac09593 0x2aa44e5c13f1395 0x2b3627a85309597) (w 0x1ed43454acf8a2e 0x2a40cd80bf0d66 0x1cc411d83ed02d2 0x19b43ad87970dbe)) (q (w 0x7b40f980070ce6 0x29543b840bf8352 0x16fc1528aa48d17 0x18f426789670bf2) (w 0x1d443dc87790f26 0x1ed43ce875f0f52 0x11d43a287490e9a 0x145431386190a72)))) (q (q (q (w 0xaf44c4878a8dbf 0x19b400382a70bf2 0x13141f687310f2e 0xf8421c843d07f6) (w 0x1b7c1cc83a50752 0x9143138247157e 0x218c19b835106aa 0x237c430893711c2)) (q (w 0xc7422286190a72 0x82a336c0f309d6 0x19b41b882d704ee 0x253c00e8165007a) (w 0x273409d88211082 0x244c08581370262 0x22bc5548aad13be 0x24ac2d382df03ae))) (q (q (w 0x218c4708895128a 0x15a41068939120e 0x18042ff85fd0bf6 0x4ec105466d8976) (w 0xb5c16c81cd04ee 0xf8423b83be8dbf 0xfbc1f883950012 0x3540c485030212)) (q (w 0x14dc0b1816509a2 0x62622080890a6a 0x22ca1cac08513b9 0xfc62fd899305be) (w 0xdc436f87318c9e 0x29c4f346df841a 0x6740b48167014a 0x34a052c1a90336))))) (q (q (q (q (w 0x1eac34980bf150e 0x16ec0f680a50d6a 0x178431683a50426 0x192c4b385570be2) (w 0x1d943dd87790a92 0x1acc35c87b50ebe 0x743ef80f3014a 0x2734123829d104a)) (q (w 0x111428a85cd0216 0x91452f85390c32 0x24bc48b8845155a 0x21a4473893f11d2) (w 0x264c51b886b1282 0x2b2c1ab83510c9e 0x83413c87310586 0xcdc25d85fd0bf6))) (q (q (w 0x17c432540bf8dbe 0x1d7c37687bb057a 0x29435986b90f6a 0x91c07985150b9a) (w 0x20944228619003a 0x245c08589cd066a 0x2aa45568ab306ae 0x24fc47483f10fbe)) (q (w 0x21ac4a0886911ce 0x17ec1068993146e 0xc3c19b84bb0c02 0x62432783730612) (w 0x17fc2fd80bf06e6 0x2fe36f84bb0c02 0x169c05f864f1215 0x17ec2fe85ff0cda)))) (q (q (q (w 0x8344cd85691572 0x24c205fc72714ea 0x25cc22b42138c9e 0x24d2184c4eb129a) (w 0x2fe05f82130bf6 0x79c2e583990acd 0x10dc10e85e507a2 0x10c429b433580de)) (q (w 0x29bc16f8a788bc3 0x20822f2c60107e2 0x111424386150612 0x24ac4898a97070e) (w 0x23da184c64f1272 0xc2618486938c9e 0xc2436fc64f120d 0x11bc07989748613))) (q (q (w 0x11142438615104a 0x23ec48b8a97070e 0xc244a0890b125e 0x245c28a88448613) (w 0x1d3632788408e4f 0x193c48947658a2a 0xc2439387650ee3 0x81c085813f14e6)) (q (w 0x299c16b82d9039a 0x17ec2cc859306da 0x12ec31285e50bfe 0x91414e8ab28613) (w 0x1e2e32789388ecb 0x1ea639f86f3135d 0x17cc15e89a508b9 0x1e243b58a150bea)))))) (q (q (q (q (q (w 0x208427580f30f52 0x8340eb83870c9e 0x11fc2af82da8f73 0x24aa4c4c13f0abf) (w 0xc743dc499b8c9e 0x193c3b287b99042 0x1b7c4cd86930f16 0x26be32788628ecb)) (q (w 0x277e0f3810b05b5 0xb6c02780310119 0x23da50ac16302c2 0x1ee636f864f0f72) (w 0xfd41bf85d90acd 0x2a5c0bc43f591ba 0x1ee44cd4567848a 0x17644eb85668bb3))) (q (q (w 0x4ec16983f50f16 0x26bc3b28a150262 0xd541a88357041a 0x1e7435b80a485a7) (w 0x743a487df104a 0x27344a6894b0ace 0x5940b0810b0262 0x23a449f88e710d2)) (q (w 0x25041228247108a 0x176c32543f590d6 0x153c4fc85ed0acf 0x1eac3af87b70eda) (w 0x35c22d873b0e82 0x121c30a844507ea 0x23ec48b8727070e 0x242c51b8945125e)))) (q (q (q (w 0x16642c9856905a6 0xd5c19b85ff0bf6 0x2624184835506a2 0x29c425d86250bca) (w 0x4c44a542d38c02 0x1f2406b816502c2 0x1e1c39f833508b6 0x1eac3c486cd0e4a)) (q (w 0x111424387670ed6 0xe1c45e85b90a9e 0x233445d888503ae 0x180446088b91312) (w 0x164c2cc85fb0bfe 0x22dc25d86250ad2 0x1e243b54309909a 0x58c0188160866b))) (q (q (w 0xb4c18488c887eb 0xb7c54f4309817e 0x2fc16983091136 0x288c1a98a8e817f) (w 0xa741a942d38652 0xa1a184c36d06e6 0xb4c1a98299015e 0x2be18483291446)) (q (w 0x79c143c3990ac9 0x17d437a82bc85a7 0x1dac3a089f90ebe 0x13ac079878908ae) (w 0x17660eb83870f52 0x2ae22edc20705ad 0x1e622f2ca75017e 0xd44122476592aa))))) (q (q (q (q (w 0x1dae32a87fc8ecf 0x11c42a58a650e89 0x1d1629c839f070e 0x22ca3c3ca83128d) (w 0x9e420647b78c9a 0x1ee60288564881b 0xf5a3dbc32d0f6d 0x1794541489b886e)) (q (w 0x104429b48dd86be 0x19d633a80069297 0x60c0c38091150d 0x29c543831f0352) (w 0x1adc0ce819b0152 0xdb2054c1a90d5a 0x237218fc30f066e 0x2a3c16b48dd8c9a))) (q (q (w 0x161c4954a1586aa 0x19544a24a558b1a 0x237646e89690c0e 0xd5412286011279) (w 0xdcc1b883230652 0xd5451143238512 0x2372194c37306e2 0x19344a043238646)) (q (w 0xa241b98329065a 0x2102191c32311ba 0xdca194c8af0252 0x2a1417382890f6e) (w 0x232a191c8dd0646 0x1ede4b483230ca6 0x181c46ec64d1199 0x299629c855694bf)))) (q (q (q (w 0x1edc17b832314bd 0x2c004814885ef 0x1ede51883d28647 0x69217bc60105ed) (w 0x9fe1ad82d504fe 0x156213bc27705a9 0x18641cf8a318a72 0x1f7c14a8944950b)) (q (w 0x24c414a87d6951f 0x1f3c14a8906953f 0x2ae61a983709553 0x116a568c4871299) (w 0x111453f4ad3878a 0xb0c4e54ad58912 0x2b5e326886a9397 0x18044334ad98c0e))) (q (q (w 0x225217bc2f715b2 0xbdc1788ad98caa 0x2b76326889895b7 0x6a56fc5050a61) (w 0xc9c1224ae1809e 0xfd45704ae38662 0x10fc0644ae182c6 0x29ac1d8808d013a)) (q (w 0x914549820b07f6 0x2b8402785170a36 0x11f41ab835106aa 0x58c1fa82d905b6) (w 0x2b8a04ec4a7027e 0x232c49e8947142a 0x2b6c17b889705d6 0x29ae0798a7e8193)))))))) (q (q (q (q (q (q (q (w 0x32656d8a830191 0xe041cc894f1515 0x117423a848311f2 0x1ce43a4845912c2) (w 0x1acc35b87b50f3a 0x208c1fd80f3014a 0x136428084fd09e6 0x239449e893b0c7e)) (q (w 0x2a24222886511c6 0x91c14e825b0fba 0xd441aa8943048a 0x3241b9836d066e) (w 0x232c49e86150a2a 0x42c17b889705d6 0x7409b88430262 0x32656d88e5139a))) (q (q (w 0xd423184fb0f0d 0x2424258810502ca 0x2b6c47289cd0192 0xd5413b8370806b) (w 0x32457187868193 0xbac4658035127a 0x9de56d82f7112e 0x2a52231c35705b1)) (q (w 0x23c0524749888a 0x6a435686b7030e 0x24b42ca83de929f 0x87422e81d70702) (w 0x2a1a367c6cf0e7a 0x5f405380c1086a 0x1adc4a7819b033a 0xf7a053c1a90d1a)))) (q (q (q (w 0x1b3c22e85690702 0x174413a40c18e7a 0x61c0cb8093150e 0x133a0bec1a90306) (w 0xe344f241978c5a 0xf7c2ca892d071e 0x2194471893b0702 0x8742b485608337)) (q (w 0x117439d87ab0d9a 0x5f415981970336 0x1b943a880a7024e 0x10bc060879d0d5a) (w 0xebc21c81e70a6a 0x105c04682db155a 0xfec2228011019e 0x13cc48481091046))) (q (q (w 0x136427d850109fa 0x239449d820d0c7e 0xcdc144886511c6 0xd5c42185151286) (w 0xa743ee825b048e 0x3241b68351048a 0xfd413b8373127a 0x58c02d816101ae)) (q (w 0xbdc44b82eb1196 0x2b6c3c3803515b6 0x306301892c814f 0x1eac39283d7070e) (w 0x208c07989610e76 0x2a2431f84d90a02 0x24242c7806f086e 0x29c24184b112de))))) (q (q (q (q (w 0x91414e825b0fba 0xdcc1b683511286 0x32449e852504ee 0x225c17588cb006a) (w 0x11aa01acadb05ee 0xd5c16a40a7873e 0xd404e8914824f 0x239444b82eb1196)) (q (w 0x2b6c17b820d127a 0x27614a88c8806b 0x225401a85fb1531 0x198c44a417d85ee) (w 0x17ec17b88851132 0x121c2ec4197806a 0x33418e84411172 0x59407f8037101a))) (q (q (w 0x17620cdc44500fe 0x2034243819d863a 0x13c04489d71172 0x27340b0816305b6) (w 0x232414a87c90336 0x233446084450512 0xbac52980bf116e 0x17f42fd820d032e)) (q (w 0x65e01a84bb0bfe 0x19b20cdca6f1131 0x62454f8a8f0c9e 0x17fc2fd82f70b32) (w 0xa241b984bb0c4a 0x153a0c4c35f017e 0x1c943b683d70bc6 0x1cec3a087ab0ebe)))) (q (q (q (w 0xe1c41280f308b6 0x251447d8ab3090e 0x11141448941125e 0x121c2ec8820843b) (w 0x24e447b892b1566 0x193c2228373061e 0x17f42fd8189043a 0x86425d86250ad2)) (q (w 0xd7c05f8289042e 0x2fe0be8197006a 0x242a0bec7130d75 0x17ec2ff80bf0dbe) (w 0x262456540bf806a 0x62625d82c30c4a 0x65e2fd8771122d 0x83401a80bf0312))) (q (q (w 0x225c1738882806b 0xbc416f88b0817f 0x29bc1f840bf817e 0x85e17b8035017e) (w 0x2b7a05fc731017d 0x2fc457421989b2 0x85c16f803505ee 0x1f9c17c8896806b)) (q (w 0xbc417787fe817f 0x29d43f340bf817e 0x2ada10bc2f7006a 0xdc41b9835515c6) (w 0x1fa42f282890ff6 0x2fc17587eb05be 0x85c01a82ef05ee 0x17ec4d7886a806b)))))) (q (q (q (q (q (w 0x21241788867042f 0x1c5a01ac2f7006a 0x8761c983ed13d6 0x9de47d8387125d) (w 0x72c01c825d03c5 0x78e1bf83be8073 0xeea12ec37f0779 0xdf41cb42b386fe)) (q (w 0x8260e6820885d7 0x1722105c1cd0415 0x72c0f242f78b66 0xdf62fd8a3683cb) (w 0x2a8a1cbc1cb0819 0x16ac2e143af8b6a 0x7ee0e281fa8777 0xab20e2c1c503f1))) (q (q (w 0xdd41c941c7838e 0xab61bb83aa83f3 0x175a1c8c3750721 0x16bc29d43938b5a) (w 0x7860e181e08757 0x270a1dec2e112a5 0x15bc54243bf80fa 0xfc61708a2a87bf)) (q (w 0x256a206c4e7157d 0x186412c442f85c2 0x10d6309896684b3 0x5e2267c5ad1549) (w 0x186c3ba4179847e 0x16561618aca8a77 0x77a2d9c6190e89 0x19cc00341c38386)))) (q (q (q (w 0x16d6335800683bf 0xb2003c671000d 0x1a44069402d8cf2 0x172634a80d28b87) (w 0x8ea069c69701a5 0x1b6411d45d18dae 0x8ee36e823a8baf 0x9d212ac6e304a9)) (q (w 0x1ba40e342758dce 0x71e37581c68bb3 0xfb2183c705060d 0x1cbc1f645e58e5a) (w 0x19b639983ec8cd7 0xfb2338c73507d9 0x1d8c1d543ed8e6e 0xeae3b083aa8ce7))) (q (q (w 0x17e233cc78d0bf1 0x1e542fc468d8f1e 0x1a563c985f88d23 0x1aca2fcc7910bf1) (w 0x1ed42e146978f6a 0xb63d5802c8b87 0x9d233cc7ab0cf1 0x1e742e442758f12)) (q (w 0x1a363ce868c8b93 0x1ae2351c75f0d45 0x1c4c35846ad8ebe 0x1a3e389868e8d63) (w 0x1742069c71301a5 0x1e942f245d18f4a 0x16d63d385b48bcb 0x19aa2ebc7a70bad))))) (q (q (q (q (w 0x1e5c363466b8f4e 0x1ae63cb87168d67 0x1a35dc7970e3d 0x1e0c11d40078f06) (w 0x19b63c1866c8477 0x1d5a363c75b0e31 0x1d6c0ef46cf8eb6 0x19c63ad867083bf)) (q (w 0x6a36bc8db0035 0xfe400d437f86fe 0x1b66437801a87f3 0x6a36ec8d90035) (w 0x234400d46e3919e 0x1b9e45b801a8dcb 0x6a374c8e90035 0x234c00d46eb91c2))) (q (q (w 0x1c4e44e801a8e0b 0x6a38bc7ed0035 0x221c00d471991ae 0x1cb63e5801a8e3f) (w 0xfea00dc8110035 0x213c1fd40198032 0x3e00783fa8e5f 0x1cba00ac01507f5)) (q (w 0x217436b43fb90be 0x19ce0e486728daf 0x1b620e4c1c90755 0x216436e43ab908e) (w 0x1b7642886e28db3 0x1b9a371c8530dc9 0x21ac37446e5909a 0x1ba643186ea8dcf)))) (q (q (q (w 0x1c4a375c8550e09 0x1f8c38b47059096 0x1c5e42b87188e27 0x1cb238cc8490e3d) (w 0x201400d471f8f82 0x1be624286f88037 0x16ca0bcc32f02f1 0x75c534432f8ade)) (q (w 0x1cb60eb854e8b67 0x1cbe0eb899f056d 0x1cc618a83171049 0x1cce2c8858711e1) (w 0x1cd615382a513cd 0x1cde15f82b903aa 0x1cbe4d089510e5d 0x3c00a80191345))) (q (q (w 0x25442a4473b927a 0x4ec09889a28e7b 0x23ec03782228e83 0xb2a3a2c5fb06fa) (w 0x95c0f247518e06 0x8142ce83bf0456 0xd2c171895e840b 0x16764ce82b8877f)) (q (w 0x16ac12584071329 0x19ba3abc5490a96 0x11bc236844b0742 0x144c28786708eb7) (w 0x229c2bf88ae8ce3 0x15fc2c588f08ebf 0x183c244894c8b17 0x22242c288908ec3))))))) (q (q (q (q (q (q (w 0xa9c0b385c28ec7 0x1bcc19a85488b87 0xa743b347718bda 0x1d9e1b9836d0532) (w 0xa643bac35506e1 0x3123c1c76715c6 0xe4213cc2790506 0xe40c847898e2a)) (q (w 0x111c4f2478d8582 0x39c22f478f8892 0x56c51a845e8f23 0x1e5627080e70f27) (w 0x26844c289bf0571 0x7b40f989e68f2f 0xa7414c82448f3b 0x1e96087866e853b))) (q (q (w 0x14e42e681f10aad 0x1eae0f88a648f4f 0x1f7227bc52109ed 0x1ed6433893d053a) (w 0x1f1c456884b0539 0x1f2e15582ca8f83 0x1fb62c685831259 0x88a408c4d91369)) (q (w 0x185c3d3484f80b6 0x5400c86e48f4f 0xe1c1eb485d801e 0x7bc166485f80e2) (w 0x221e29c8ab090df 0x1e921b4c35706d1 0xcdc1b747a58232 0xde41ba8456913b)))) (q (q (q (w 0x17943be83ba915b 0xd0c16448b78b56 0x234612583ba919f 0x1522467c2a9119d) (w 0x17d42ac48d38b5e 0x2366024855891af 0x236e134826514c9 0x238603380eb02b5)) (q (w 0x18842a483350f3d 0x1e3a3cfc60d0a72 0x22b422c845f071a 0x23962128554915b) (w 0x23a6196832b1049 0x1e8a46cc04711b1 0x100c468494f8d4a 0x256e29c854692a7))) (q (q (w 0x259e20284090a9d 0x1d5406e80d909dd 0x366510866d0cde 0x151a277c8e90581) (w 0x183451844098812 0x267e03883d48c1b 0x1b62469c5ab11a5 0x1b660078019002a)) (q (w 0x21724d7ca3d0445 0x100c33d485d918e 0x16bc2a3440387fe 0x79c16e467b8b56) (w 0x641bf48c78216 0x3c00a86ea937f 0x87a488c9110032 0x111c22b48c7918e))))) (q (q (q (q (w 0x273630d87aa9387 0x275e3508a2d07ad 0x27ae2a485ed0c79 0x25a2515c1f1043d) (w 0x1592518c6570ca2 0x10842ac4a3783ce 0x186c29c85710f56 0x7ac11047ab83e2)) (q (w 0x1dee381877a83d7 0x141e28585071441 0x1ce2285c6810d95 0x163c50f468192f2) (w 0x17ae32f85ea943f 0x2bc53d82851445 0x141c29440af8612 0x14a632889448a0f))) (q (q (w 0x4544594a238cb6 0xeb41d989be947b 0x6400a86e88767 0xbac1f149bf9272) (w 0xa0410443e587ca 0x272104c5650ac2 0x1dec163409d8526 0xa4e1ad85da8503)) (q (w 0x151a41bc115106d 0xb321c2c3850b7e 0x1b6c0ef87a503ee 0x10642aa4a539382) (w 0x186c529441d883a 0x147c21c853494a7 0x29be327888094d3 0x29ba2e4c1670b91)))) (q (q (q (w 0x78a537c87d0bf6 0x195443e4a758856 0x29be537887f14f7 0x40e042810302c9) (w 0x58c08480110119 0x1332542c3f502c2 0x18f2266c5ed0be6 0x26c43d7845d0bde)) (q (w 0x17b62a3876d066a 0x1db422ec9b108b9 0x133431e85470bde 0x2a2e2df863c8f5f) (w 0xf4a54ac64f10f9 0x97254cc39f070e 0x11fc28d8a9f80a2 0x4e44c74aa388fa))) (q (q (w 0x13c3dc4aa5894e 0x21e42bf887c809f 0x2ab609f847e8f73 0x972558c3db08fd) (w 0x2ade23f847d0856 0x1de03b813502c5 0x59255fc1290ec1 0x7e2565c161009a)) (q (w 0x253256dc6670e2a 0xe1c3c84adf8c32 0x2b86029820a8f23 0x2b96192829d140d) (w 0x1d6c088811b0ce9 0x15623adca2107da 0x18543a4497d92fa 0x2b96572830895cf)))))) (q (q (q (q (q (w 0x14e42b783871355 0x2bae036889a95d3 0x29de4aa89b914ed 0x116a576c72307a9) (w 0x125c3c84aef9586 0x146c21c852c8f23 0x131c265845895e3 0x2bce08e84708997)) (q (w 0xdcc1b6830d072d 0xe5e15182b8861b 0x14c23cac1b70f29 0x2772269c4d309aa) (w 0x166c12e44d58106 0x3940aa49dd8b4a 0x2bde218853295eb 0x63257cc9a50571))) (q (q (w 0xc34160409f813e 0xc3607982b8831b 0x237a57dc3330c7d 0x1d443a74afd8caa) (w 0x644017815e8ea3 0x10ec29a4aff81fe 0x2c0e33f876e9603 0x2c1623e842b08fd)) (q (w 0xae2583c4bb02c1 0x263a584c9790dda 0xb84165498f894a 0x2c3615181151617) (w 0x19e2587c08702b9 0x193c4734b118546 0x2c361a58b0c9627 0x2c5623c805508f9)))) (q (q (q (w 0x2c5e02984a908fd 0xf92589c5fb1625 0xed42ff85fd009e 0x58a1dac0090b32) (w 0x252c31f43e580f2 0x2c6621e852e9297 0x2c6e17385870c41 0x2c6a58eca9b0451)) (q (w 0x12243104b1b8c22 0x2c8628b84d6963f 0x238a443c56b110d 0x2bf646f8afd1626) (w 0xec41048b170ac9 0x97423c43b18b32 0x2c5e0f382209627 0x2c8e09d807b02c5))) (q (q (w 0x19e2592c79b0c41 0x12f44c04b278562 0x2cae0288aac9653 0x58a596c5990c49) (w 0x2cc625c8b2f8116 0x242a407c32b101d 0x2cce47d8917090e 0xb3259ac0ed0d81)) (q (w 0x64371495d92ba 0x24164828015001e 0xbaa34dc2970d35 0x265201ec03d08c2) (w 0x19d2175c3430692 0x1c4a230c0e301ea 0x1fec00780150032 0x1fee2798b208e27))))) (q (q (q (q (w 0x2c8621c843d0029 0x26fa59bc2f30c41 0x2bd24dfc939001e 0xc41134af5834e) (w 0x1cd415c40318076 0xb3402584708077 0x1e8c3cc870312aa 0x106415647358256)) (q (w 0x1c044f98ad08833 0x2ce630e895f0252 0x2cee0aa894f0c41 0x1652197c445065d) (w 0x51410045959312 0x26261c3854a8403 0x56a59ec60b0c41 0x1954430494f929e))) (q (q (w 0x2cae5958162967f 0x2d0633c874715e5 0xdca5a1c1b302b5 0x193c4304b458512) (w 0x158c21682b290c3 0x10b617186208567 0x26d25a3c4b70c49 0x98417b4b49861e)) (q (w 0x12e452e4b4b882a 0x57404584be94bb 0x2cfc43244bf82c2 0x218643088690bf6) (w 0x14da0afc08b02bd 0x19e2214c5310852 0x20c0b248658c5a 0x2046187881090d3)))) (q (q (q (w 0xdca4a5c4fd1295 0xdec0e44b3f861e 0x19ce1bd86728393 0x254a01ec4130079) (w 0x15b430645e38bc6 0x254e3078b1e8c1b 0x1e9a06fc0df0b85 0x124c3ca45c38aee)) (q (w 0x1e7e2b6879e8f2b 0x2bca3d3c011156d 0xb8459a4ab78c3a 0xcbe243832e95e7) (w 0x217a102c0090409 0xa5c58e485f8b12 0x29de30c8a76963b 0x257239ac61d0e69))) (q (q (w 0x15c44e6495d8c3a 0x221e3098886939b 0x217a03ec07d0409 0x10042014205892e) (w 0x15ec2c389248807 0x2c7e593845a90bf 0x1cbc50488110e59 0x18843cd898512a2)) (q (w 0x642593c58505e2 0x2d3631f8b359696 0x2cdc17987970f35 0x2cdc179859c969f) (w 0x34446c89e68b3b 0xaec15b826705fa 0x19fc4f782cd0436 0x186c15187030daa))))))))) (q (q (q (q (q (q (q (q (w 0xada4f3c86103e2 0x19fc4f3821b0492 0x279e0f882a30daa 0x236c139850b0435) (w 0x27340f8861b0ae2 0x236406881de84e7 0xaec2a582cd0052 0x1b2c4d0895112ae)) (q (w 0x14e457e82a30d9a 0x7c42b881d70c36 0x8415d402990c2 0x2bf4151867f13ce) (w 0x18a4224869081a3 0x177c46881df0722 0x1d5c01283c5080e 0x3443b7854b0a92))) (q (q (w 0xa410f821b0086 0x27042e886c70efa 0x15c42ac87ab15fa 0x9cc29c861b03e2) (w 0x27342d681d70546 0x1134348402990c2 0x1e3c34842738c62 0x22dc35c862b0722)) (q (w 0x113643084071442 0x1a4433384470f11 0xa4226863104e6 0xf1420385df0496) (w 0x3443b7854b0a92 0x27342d687ab15fa 0x156410f80430436 0x14e430d81f10ae2)))) (q (q (q (w 0x27b422b40d190c2 0x111424383870497 0x11364308ada84e7 0x142e4ab895512b9) (w 0x152a2efc4410a6d 0x2532314c2bb1606 0x155a315c1550616 0x155e1348267143a)) (q (w 0x18c629c839f0aa9 0xba435cc11d02ad 0x195432689448d8f 0x1b6649486d88eaf) (w 0x4223bec41105ed 0x27923c4c0110012 0x2b7c2358111074a 0xe7c23847ab90c2))) (q (q (w 0xaac16648b78c32 0x1a6407b48d98246 0x1e6207bc8610cce 0x124408e8b1b0a16) (w 0x1d944a9449185ce 0x161447b46998ec2 0x228a2c5c58b1256 0x24523b0c60f0c22)) (q (w 0x1d863b088b10c3a 0x19fc3b2c9510b65 0x3b459b87a30f36 0x265246dc2f10932) (w 0x152c2a484070b7a 0x1c84156440790c2 0x143428889949253 0xa94239495d90c2))))) (q (q (q (q (w 0x10fc21d800e88e7 0x29643080a493cb 0x2a24f3c861150d 0x218426740a990c2) (w 0x1cde4308736899f 0x199a3cec8610f39 0x2184003466790c2 0x16d643085b4800f)) (q (w 0x19d23c7c8610f1d 0x2184337467590c2 0x77e43081de8cdf 0x1b824e0c8611381) (w 0x218436d46e190c2 0x174643085d08db7 0x8ea2ebc8610bad 0x2184456423b90c2))) (q (q (w 0x26564308994915b 0x1e9206cc86101b1 0x218452947a590c2 0x1d6e430875a93db) (w 0xea175c86105d5 0x2184230403b90c2 0x3e407f89a288c3 0x77c36481c490c3)) (q (w 0x28760ef89c08d93 0x1a0a113c087044d 0x17f44974a538cce 0x187408e862a950f) (w 0x197432f891e95b7 0x2d4e33a83ec96a3 0xdca5aac39b0799 0x75c15d4b57952e)))) (q (q (q (w 0x10b6308842c96b3 0xce11680330451 0x29ba246c48d08d5 0x125c4384b5b817e) (w 0x125c4844b5d90e6 0x39440a4b5f893a 0x129c29b4b6181da 0x98412f819096c7)) (q (w 0x284e0e68a1284c3 0x2532513ca270a8d 0x96c1b74b658916 0xe6c246425f84be) (w 0x19ca246c60b0a22 0x2d9e1cf83a108c2 0xc32096c5b50259 0xe0c5a94b69862a))) (q (q (w 0xb8408e82ca96d7 0x11ba5b6c2a30c3a 0x2dbe30a8515022e 0x1e6c33f89851419) (w 0x75c59e8a0d8f46 0x24e632a893896e3 0xab25b9c1d70445 0x59235dca210d76)) (q (w 0xaea06ac16301aa 0x25024bfc2cb12fe 0x17b23c5c5fb0f16 0x17b618e84eb0b72) (w 0x24f24a0c1f113dd 0x5623c5c9390f16 0x3b40ab4939835a 0x2dd63528156927b)))))) (q (q (q (q (q (w 0x12425a3c59f168d 0x944014449183e2 0xa8c4a082b70686 0x26e44ab89a10c26) (w 0x1b344a885490d96 0xa62b8853903ae 0x2b8616b8ae105b1 0xada5bbc0290435)) (q (w 0x75c151822313b6 0x142e08e850a96f3 0x2ada494c6751251 0x29ba5bdc2cd0bee) (w 0x14c5554b7d806a 0x13742748a2080a7 0x2dfe09b81629557 0x117a0f1c05503c5))) (q (q (w 0x11a416342b5856a 0x75c5bb4b818c1a 0x1e725bbc57103e2 0x2c4a5c1c2a5054e) (w 0x294c0394b13962a 0x26e446b82c880e7 0x2e0424848d78e06 0x26e43d1870303e2)) (q (w 0x15c12e44918f32 0x27dc3458a6480af 0x294e09c847c8d17 0xada5c0c1d7056d) (w 0xe1c3cb4b85854a 0x136c4e1479781da 0x1e742ac49c3870e 0x44406e8156970f)))) (q (q (q (w 0x7641c7854a9713 0x7cc1d4860c83b3 0x2e2e28883ec8c1b 0x19ba5a7c0ed169d) (w 0x19d25c6c6db03de 0x19ba5c7c1110236 0x271412e4b9180ce 0x10c0208b7a9727)) (q (w 0x11042614b7b823a 0x1b125cac5330a62 0xdc25cbc1c50bae 0x2840c84b9986ae) (w 0xafc0e887369737 0x2bee2808afa973b 0x260a5cfc12b0cdd 0x3d43374983870e))) (q (q (w 0x17408d81569743 0x10c02582209747 0x11c43908ba5855a 0x2e9e02e814d0cea) (w 0x1c7411081ef0b69 0x2d9420f8ba5174e 0x47455b80eb01ba 0x11c25d2cafd088a)) (q (w 0x2e9e5c786750752 0x2ea61c6840908ad 0x16c411c85d912f1 0x234c1078a648473) (w 0xe9447245d98b5a 0x19bc11c8a210f56 0x26e44aa8445000e 0x19b43aa84ec91cb))))) (q (q (q (q (w 0x1d565c78b8a8cdb 0x8e254cc0711531 0x131c06c42398b5e 0x28241d084030cf6) (w 0x26142228205070e 0x1e84394879b12a2 0xab206cc41f01d6 0x19d439083ed1386)) (q (w 0x2eb61c684569757 0x273446c85ad16a5 0x234c3354baf83e2 0xab446c871d041e) (w 0xe3c5bd8baf1252 0x1b1c2658405070e 0x1a94381845908b6 0x1e6c4a889850f46))) (q (q (w 0x2adc20f8afd1372 0x4745b28489088a 0x183c4a9879912aa 0x100c33d8baa96f7) (w 0x24a4102838701b2 0x1ca43cd8951130a 0x374075841f0f42 0xb541448b1681b3)) (q (w 0x2114474836906ae 0x25e21b4c8b3119a 0x118c42244038c5a 0x2eae45988cd162f) (w 0x42c32c86070c9a 0x2ebe17c8699022e 0x87c111826503f5 0x13d427f885c83f7)))) (q (q (q (w 0x2ece22085329763 0x2ed6293864d09d9 0x23ec3ef8bb31245 0x1d4c3038bb514fe) (w 0x107c29385d90bca 0x2e242388b3b00d6 0x132c26c88e50222 0x1a94157860f08b2)) (q (w 0x2ebc28289550f46 0x2a643cc89b90c1a 0x2ea40ec87a10e52 0x1e6c4c289510a72) (w 0x111424482f912a6 0x29fe03582228bb3 0x176406e850d11c9 0x14e430681d91752))) (q (q (w 0xabc24484450c1e 0x26e43cd8951130a 0x2ebc17c89530f32 0x19d402e81568bb3) (w 0x14156460d971e 0x2e3c306871d08e2 0xab628883ed0cd6 0xab4335c64d127d)) (q (w 0x10141c3838f0c0e 0x183c22c845b0996 0x1e8c3528489088a 0x1e644aa879b130a) (w 0x87a156c2f912a6 0x174238871d8096 0x5340fd48e58236 0x3642da84710d8a))))))) (q (q (q (q (q (q (w 0x1e8c36a844511ca 0x374075879912aa 0x297e32c8a5e81bb 0x35c0e7864d09dd) (w 0x254c15680e701ba 0x297c307848905f2 0xb0206ecbaf0bb2 0x35c07381cf101e)) (q (w 0xdec45a845b0a96 0xab64a8898506ea 0x26e424886491399 0x1e644aa811d16ca) (w 0xdee17c860f12a6 0x74c1338ba912b9 0xb1c2fa82a90442 0x7bc39a805d11ca))) (q (q (w 0x1b54381837b01b2 0x1e6c4a889850f46 0x12242228ab716f6 0x1e644aa811d16ca) (w 0x99e30782f912a6 0x7bc144889d058d 0xe1c19580d9174a 0x19ec462881f139a)) (q (w 0x2d9407382670b5a 0x37408e8ab716f6 0x25444aa89b9055a 0x1e6c3cc87030daa) (w 0x183c17c89530f46 0x29bc32c8489088a 0xe40c6818a81b3 0x1e2c29e832b0582)))) (q (q (q (w 0x3762808b4c8073 0x25e40f08233038d 0x1b1436184c903f6 0x19cc038839b0eb6) (w 0x2e3c22685b503be 0xddc08d8111023a 0x8e4202895508d6 0x46c088811d000e)) (q (w 0x62e4aa846b06ee 0x22ba0c6c32d06e5 0xe7c22641c78caa 0xddc08d81110316) (w 0x62e202895508d6 0xd7c0f0c64d06d1 0x22cc09388448467 0x99c56a823284cf))) (q (q (w 0x94015821f03ce 0x116422d86070316 0x26143d186d5055e 0x45c08e810b0f36) (w 0x111430784890d32 0x8ce17c89530f32 0x39c0a6860703c1 0x45c52f835f0466)) (q (w 0x36434c810b023a 0xbe44a987a30daa 0x267c20d83ec829b 0x2e3c003844d0472) (w 0x11a4088811d06ea 0x231428885e483c3 0x18cc276875306ca 0x8ce1b288dd0a4e))))) (q (q (q (q (w 0x22fc45c8bb30f91 0x141411981b50366 0x88c1c4837509b2 0x149c01286d50056) (w 0x2e8c20281e111c2 0x1e84394845b0996 0x183c15780d90f32 0x122422c87a30d4a)) (q (w 0x254c3cd8985088a 0x99a119c14d05f2 0x87c0f3818d0c9a 0x1e8c36a82230512) (w 0x94015823312a6 0x42c08e811703c2 0x1e6406c82af0c1e 0x53426587a10e52))) (q (q (w 0x10143d186a51746 0x1114244845908b6 0xbe44a9879b130a 0x24745d987d8831b) (w 0x1ac293821d11ea 0x2cec20f807100ce 0x10140c6847102ae 0x116c26584d906ea)) (q (w 0x1224222860f08b2 0x26143d186a501b2 0x254c3cc89550f36 0x6360a6850505f2) (w 0x24ba119c6071199 0x182440d891901ba 0x39c06b864d11d2 0x99e297891c8473)))) (q (q (q (w 0x63452f85090471 0x11320a6c0d9029a 0x8720c6c025078a 0x55c20f8025078a) (w 0x2d94265821d88e2 0x111422c845b080a 0x36430488788473 0x9bc11040d9829a)) (q (w 0xab632c89ba829b 0x8ee190823b0e15 0xafc12886550775 0x19fc56c88db03ae) (w 0xddc5c787810f46 0x1e644aa860f08d6 0x116422d84050d32 0x1e6c4c284450912))) (q (q (w 0x9b405d42c192a6 0xa944e0828b0442 0x7041f584c912f2 0x192a04bc4ed012e) (w 0x16c411b85ad069e 0x13740bf875b08e6 0x7240fd81d1012e 0x56c1cf83c30736)) (q (w 0xb040c5818d089a 0x1a3c33f86d50d4a 0x45c08e87b30f46 0x2e3c3ac81df06be) (w 0x16d438786c50d7a 0xddc08886670d0a 0x1e644aa860f08d6 0x116c20286990236)))))) (q (q (q (q (q (w 0x2614222848908b2 0x25e32689530f36 0x25e04b80ed15b1 0x2ee44886031131) (w 0x174436783eb09d9 0x92419087070e1a 0x28a415f82a502fe 0x994326835f0176)) (q (w 0xe3c015821f0446 0x238422c845b080a 0xab404b80eb00ce 0x1b543528489088a) (w 0x1e6c4c287a30cfe 0x52c06c8b5b12a6 0x18345c540978c3e 0x75c51485ab054e))) (q (q (w 0x78410e40bb91b6 0xdd45d189551126 0x16bc15389788317 0x55c11c818d0b62) (w 0x224c3aa41c188e2 0x106c13383ec8393 0xf044cf84c30862 0x4442348b8f089a)) (q (w 0x2e8c282814b08ca 0x113c0c581c106ea 0x13642658ba312aa 0x116422d840506ea) (w 0x2ecc3e2418b888a 0x28440e4815700d6 0x13642658505111e 0x116422d840506ea)))) (q (q (q (w 0x1ca40c5853d088a 0x1a943cd89850f42 0x12244a987990f46 0x19fc05d861f0c1e) (w 0x116c20283750996 0x1ca40c5844508b2 0x1a943cd89850f42 0x12244a987990f46)) (q (w 0x3645ad861f0c1e 0x2ee04b861f0296 0x2b7406ec33301b9 0x35c29e8659110a) (w 0x62e076888f1416 0x706448860315b9 0x36405d80ed0316 0x116c1c781c08177))) (q (q (w 0x1e6c4c2844501d6 0x3645ad89530912 0x62e05d861f0296 0x7ea0e0c8c512b9) (w 0x175c21286c50aaa 0x87c1118265132a 0x22ac093883e8393 0xd8c12481c10392)) (q (w 0x28a415f85f5054a 0x88c0f382650316 0xac0858469043e 0x1b1c0ab8193080a) (w 0x238422c845b0996 0xc00080eb00ce 0x111430780970176 0x19fc36a86a50912))))) (q (q (q (q (w 0x26e43cd89850f46 0x3645ad89530f32 0x632b861f0296 0x252c221400394f6) (w 0x2ee1198884812f 0x26fa06cc64d0cb2 0x1ec373418b887a 0x40c0b0816301f6)) (q (w 0x64e30382770972 0x406080832b0f19 0x7c4226802b043d 0x2d4a0e0c18d073e) (w 0x27520e4c3890736 0x181c3ab41e18972 0x2652119cad9043b 0x25e211bc3a503da))) (q (q (w 0x73412242678602 0xb6416d835106aa 0x13a45a9426d8f16 0x25e2078c0f109ba) (w 0xe4a160c5b10b5e 0xfa4316864b0caa 0xcae32c88dc8603 0xafa1a7c28b0db5)) (q (w 0x23121b1c1d10492 0xd0c18043658cb2 0x7040e181c9046a 0x75c0e88785089a) (w 0xa8c09189870cea 0x1e8c33f86d50e06 0x255423580490f66 0x101434c860f0f32)))) (q (q (q (w 0x1114244845908b6 0x7064a9879b130a 0xe0c0e48b670805 0xda60718445070e) (w 0x75c2a785e30445 0x13b4264897916ce 0xda422b83d70802 0x5840ae899100b6)) (q (w 0x1d6407980d7088a 0xa8c32c84610f02 0x1e8c36a810b15fa 0x1ca43cd8951130a) (w 0x255423580490f42 0xd9434c84450912 0x36430789530f32 0x7c4210839281b3))) (q (q (w 0xaa431782c90c96 0xeea164c2350686 0x75c2d982bf04a2 0x7060ea81c084a3) (w 0xc3b54365930e 0x192c134814c86f7 0x25e415286db069a 0x7ec33984c903a2)) (q (w 0x11340c6839f0392 0x19fc36a865504a2 0x10143d989510f46 0x1e6c4c2845908b6) (w 0x1b1433a87810cde 0x255423580490b6a 0x183c24489530f32 0x24da0a6c699088a)))))))) (q (q (q (q (q (q (q (w 0x534096418d8caa 0x2554235804915fa 0x183c24489530f32 0x24aa096c699088a) (w 0x9a632a814d8c06 0x4b415382bb03ae 0x63431987a30cfe 0xe3c134439392a6)) (q (w 0x1114244845b0726 0xe4e4a9879b130a 0xa8c4c382c10381 0x2bf4222860f0726) (w 0x254c3d1867f0f32 0x1e7c32a88d08383 0x57402d81fb0446 0x1e8c36a8489071a))) (q (q (w 0x1cba1c9c78112a6 0xe4c22b872d1022 0x2614244844503ae 0x18cc4a9879b12a2) (w 0x3d42da86c504d2 0x12406b846101c6 0x254c3cc895508d6 0x42c222860f0912)) (q (w 0xe7c0fd42698d32 0x2bf413481c08727 0x88c05e807284d3 0x2f657e8249049e) (w 0xc841a1862f0c95 0x24a42108423017a 0x2bf433787090832 0x93c1c38b26849f)))) (q (q (q (w 0x18cc0eb80d1056e 0x2f415b43bb8546 0xd0c36d80ab03a2 0xffc49489410692) (w 0x1c6c1b481f907ce 0x3d4337868908c2 0xa8c1608afd01c6 0x195416440ab888a)) (q (w 0xa8c0e881c2817b 0xb2630182f683f3 0x7c418084ed07fa 0x8c4124821b058a) (w 0xc3c190863f048e 0x136405e81f9056e 0xb041dd80ab08ae 0x9a455f82a3037e))) (q (q (w 0x1d643c286bf0e12 0x38c230866f0e42 0xdec0e080f301ea 0x1b54381800315fa) (w 0x26143d1868f0cfe 0x1243d989b90f36 0x254c3cc895508d6 0x1a64222860f0912)) (q (w 0x8cc156835f0c66 0x7060eb81f88157 0x7e6055821d15b9 0x22ca096c64d0259) (w 0xae4187864d148e 0xc82090c2a70242 0x7ec11b864d09ba 0x1b6c2e886b30e0e))))) (q (q (q (q (w 0x88c152826506c6 0x9415d82bf043e 0x1e8c33f86d503aa 0x1e644aa846b0092) (w 0x116c20286990c1e 0x2614222848908b2 0x4b2118c9530f36 0xcac1af82310242)) (q (w 0x1e8c33f869915fa 0x2882090c9530cd6 0xf5c4bc84010c5a 0xe6c1b48b6708ae) (w 0x57425c805b11f6 0x1114491880102c2 0x3d4071866f01ae 0x75c158864d15fa))) (q (q (w 0x1e8439489850216 0x11ac09080490cd6 0x254c3cd879912aa 0x183c22284890d32) (w 0x16c1c988fa825b 0x20040b0815d0972 0x1b14096864d1246 0x35c07a80e30b6a)) (q (w 0x1b540858afd0242 0x255423580490f46 0x1e6434c84450912 0xd92090c60f12a6) (w 0x4b64a987a30cfe 0x48409680d91001 0x2bf40fc80ab0cd6 0x2b402c40d98006)))) (q (q (q (w 0x6440b780990dce 0x115c3ef84d9031e 0x7c412783c500de 0x88c10d805b03ce) (w 0xd7c0df83210492 0x1934422882501b2 0x2f40e082b7061e 0x1c843c286bf0e12)) (q (w 0x3cc07a84610cde 0xa8c091812d01ae 0x7e43358121157e 0x11ac1cc80490156) (w 0x1a3c4c289550f66 0x42c38186d50cfe 0x1a643d1879b0f32 0x1224222860f12a6))) (q (q (w 0x223a001c00315fa 0x874001803505e2 0x12e429b40038cae 0x23dc3fe891f0882) (w 0xa3436d40498fb6 0x136c51040598522 0xa3c1a7409989ce 0x23bc28088128157)) (q (w 0x2f61898b84815b 0x116422d84050899 0xe0c1d081c881b3 0x4b6021871c8243) (w 0x11c4023803f043d 0x259c5d64047825a 0x5344a2412d87da 0x944337877e82df)))))) (q (q (q (q (q (w 0xaec4b3838f054e 0x63e0eb845908b6 0x118428685110259 0x75c4698047031e) (w 0x1224222860f02de 0x19fc36a800315fa 0x1e6c4a889850f46 0xbc44a9879912aa)) (q (w 0x5be0e682d6825b 0x63e0e88319057d 0x156a096c6550259 0x6fe0f889410c92) (w 0xf4a096c64d0259 0x223a0e4c3a100c2 0xa0fcc9230c0e 0x4b40fc821d8a12))) (q (q (w 0x181c49f4231806a 0x180c44842379126 0xd5c53342498c0e 0x22cc42288cd049f) (w 0x4ec37342519002 0x38607080f084cb 0x3c644c8609125d 0xf5a134c1230f95)) (q (w 0x1e2c122428d8042 0xa3e3c58352848b 0x2a5a148c78b140d 0x1e2c55942b18f16) (w 0xb163c583088583 0x2b8a178c78b1571 0x1e2c00743018f16 0xc263c58766801f)))) (q (q (q (w 0x5214ec78b0539 0x1e2c00c40158f16 0x2be3c580ae8033 0x2b92190c78b0765) (w 0x1e2c3c1432b8f16 0xd4e3c5869a869f 0x27921b1c78b1641 0x1e2c5ab43658f16)) (q (w 0xece3c58a128727 0x19b407b84010519 0x3de57e81c901c2 0x1cc10888cf0155) (w 0x922039cafd0cde 0x99a055c20d025a 0x83410e42118552 0x4b432680f0843b))) (q (q (w 0x1c62055c0ab041a 0xcec4e040f1801e 0x99e28686ba8493 0x8c6326820d0461) (w 0x22cc39381371755 0x582146c6071002 0x20ac25c833b826e 0xa343f388831422)) (q (w 0x1194284851503f2 0x834000812d0006 0x35c32680ab0a7a 0x254c3cd898508b2) (w 0x115c22284890462 0x8c44a9879b130a 0x99a0fcc489088a 0x236423881f1083e))))) (q (q (q (q (w 0x183c22280050246 0x161738afd0912 0xb1c0e9834912b9 0x1cd40f780470552) (w 0x288433780478256 0xe34002850d0a22 0x25545048457071e 0x1e6438186d5130a)) (q (w 0xb9c58d87a30f36 0x1224307844503f2 0x2ac1068afd0006 0x1b9c25c8102800b) (w 0x7e6303825083a7 0xdb416a81cd0601 0x20ac09b83570192 0x7e43f388991106))) (q (q (w 0x4b400085150176 0x7e6326820d0006 0x2d32118c0e108b5 0x4d40e942518666) (w 0x4be0c98277025e 0x4bc22d804701c1 0x1c9c080882509d2 0x111423288011246)) (q (w 0x193429e8afd0c1e 0x1c0c173800509b2 0x1e6c4c287a30daa 0x7e458d879912aa) (w 0xc28880ab0912 0x181c1068001043a 0x19b41078966808f 0x2b1c07b80e111b2)))) (q (q (q (w 0x222450881c907ae 0x14c429984b90862 0x183c023888f0fce 0x14140008afd025a) (w 0x131c26c864d0a7a 0x1e8c38182e7000a 0x1ca43cd8951130a 0x12240fc8b1b0f42)) (q (w 0xc288821d0156 0x83409680bb041a 0x6438240018c9a 0x19640004003801e) (w 0x1600c86e68003 0x10f421c8363001e 0x193411b8000808f 0x34a000c20d025a))) (q (q (w 0xb8c39a40ab82ce 0x34e23080bb8546 0x3c2070c973116d 0x282a078c019002a) (w 0x3de06b888f01ba 0xeaa080c32706a5 0xd4a096c00f0032 0x4be1b9836d06a2)) (q (w 0xc9c18083530ee9 0x34a0c9c12f026b 0x12069c489088a 0x57a002c00f002a) (w 0x3b4447415f8972 0x14e42a541d38fea 0x8762188a5a83f3 0x282c3f080f30fcd))))))) (q (q (q (q (q (q (w 0x202c55b87e0846f 0xa362dc854e84cf 0xaa607c80ff0e2d 0x2e62163c333025d) (w 0x105405041018202 0x47417486988143 0x6640b583ec85ab 0x6a022c045074e)) (q (w 0x6660078019002a 0x1df2132c2651165 0x12e41f183e10b46 0x48411842e78116) (w 0x137424484450736 0x2ae15380aa8243 0x12118c1db056d 0x540964363887e))) (q (q (w 0xe00a8002825b 0xc021a8c3510489 0x7121cdc12f0192 0x180c07b43a784d6) (w 0x40409740f78fce 0xeae14d828e8203 0xbc21ddc36d06e6 0xeec198832706a6)) (q (w 0xd461aa83508787 0x2c8a137c26f0389 0x841e943c58972 0x2daa1f1c38908b6) (w 0xe1c11c43e78712 0x26141f143e988b6 0xf8e3d087290f36 0x5721f5c67310c9)))) (q (q (q (w 0x195447b415d81ae 0x195432b891e87ff 0x4bc09a87568807 0x196432a88c910c6) (w 0xcc0f28228826b 0x29ec09a81c6882b 0x19d41f541358002 0xfae1c4838707ce)) (q (w 0x35c11b860301b9 0x64400680a08837 0xccc1e18b0f04c2 0x22e447d80ad15f6) (w 0x12fc0af88131066 0x1fac20d88008143 0x35c22780a10fea 0x2bfc1308b9a8143))) (q (q (w 0x78457d8501157a 0xfb2056c3330972 0xf8c1e686750802 0x57e3d0872907ce) (w 0x101401585410899 0x21f20f0c45b0576 0x57c0f080f30142 0xabc000861f08ca)) (q (w 0x261433f8afd0176 0x19543268659077e 0x19e4288850d0cae 0x9a43cd84450c82) (w 0xb2c234810b16da 0x183c15182e30c8e 0x4d421687a30e06 0x21da0afc2330912))))) (q (q (q (q (w 0x23241bd8881015a 0x3cc0508871100e 0x115c22c83e701ae 0xb2c5b6810b02be) (w 0x1434288864704d2 0x4307861f08ca 0x2ec15182e3055e 0x1e6c4c28afd088a)) (q (w 0x10b43d18703077e 0x196409a82330912 0x2b632b86550c9a 0x57e4f7826f0c95) (w 0xdb436d830f0461 0x19cc19b83490686 0x19b4316867902be 0x57402d83d70802))) (q (q (w 0x19bc2da86c5055a 0x183c07a80d308aa 0x1ecc33f82a30002 0x42c32687a10e52) (w 0x2614090839f091a 0x1e644aa89fd0f36 0x1a6409184450176 0x195c57e82e3015a)) (q (w 0x122421687a30e06 0x116c3fe81350466 0x183c246839f07d6 0x2bf422280bb0546) (w 0xb5432a879b130a 0x10b43cc895513fa 0x2b434c81230912 0x34e09a823305c6)))) (q (q (q (w 0x28615780f30141 0x5fc0c080b90091 0x9c420c84ed00ea 0x1d6434189ef03ea) (w 0x18b432186db0e42 0x84433a866f0cce 0x1014015824d0cf2 0x116c15d82b903c2)) (q (w 0xa8c22284650142 0x21f426c898515fa 0x4307861f01a6 0x19fc3cd84450176) (w 0x1e8c38183bf0d1e 0x195c32a864d0cb2 0x1e644aa89fd05aa 0x48c0858489085a))) (q (q (w 0x8cc17180ad0d32 0x28443e4049826a 0x12422b845906d2 0xb544fe86990216) (w 0x193432a8657015a 0x26144aa83bf0cb2 0x1e8c3cd87990e06 0xa8c21680bb15fa)) (q (w 0x1194119813505c6 0x1224307861f088a 0xa5c15840018002 0x1d609782c10093) (w 0x1592000c18d0001 0x2b62cd80a18566 0x1b9a05cc4b71301 0x2ee09d81310bf6)))))) (q (q (q (q (w 0x19b2069c285075d 0x24c4c64121880a 0x2cba049c4e9071a 0x10fc39d4135897a) (w 0x28d4360415f8876 0x1f720c0c44508b6 0x25f455b41e1853e 0x8c620885328423)) (q (w 0x38622280e11411 0x261435189f30471 0x1b9a119c6fb0e02 0xf32041c08300f2) (w 0x189c5a042618bba 0x9a630a89450ffa 0x27cc3138ab71001 0x221c3b987790cf2))) (q (q (w 0x9a629c861504d2 0x1d3a137c1e70455 0x255455b42b396ea 0x2b400481e485ab) (w 0x73c137436984ae 0x8ac1b4822c84df 0x13d427f80188457 0xdee561845686d3)) (q (w 0x5621d7c02508b5 0xea412c415993ae 0x1ddc3dd843484b3 0x174c235874b13e6) (w 0x2a0a1dfc3a50a22 0x180400089690002 0xf8e32e88ca87af 0x24d21f5c65b1285)))) (q (q (w 0x1a4c47d44018426 0x106e327891e8833 0xf5c0cd44219246 0x13cc27e80f08337) (w 0x225c2fd819a8847 0x2c7a0cdc00107ae 0x22dc1978747130a 0x14e41c38487088a)) (w 0x65f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,981897982156128310),(2,1135026966690889852),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(20,89766542590559752770986025),(22,126033025614159698469126149),(24,792726454291046533),(25,1044931881915957381),(26,15099961385),(28,7121258456353955020901),(29,419245489656327940694835022079388746301444),(30,125359158239381),(34,37271480902796758061489407976490776195775143788551),(35,9298172442926567202940),(36,7121294490099581730973),(39,127558852092039),(41,118758464233607),(43,1035941177416278183),(44,14610330271413866733609),(57,28317910111544645109352843012252004534598605258756),(58,869295344739172509),(59,972864940955279495),(62,8523422693281852891271),(65,9297920205609078169724),(73,2048733844561317598386226358026257),(75,626465669925690547417801785488),(76,119688268305299409180672066),(78,105556404936721),(79,544759511306613043529272934533),(80,8560329699376321839238),(82,389300641935207681905832873525591345864708),(83,846786653983331405525146026057),(84,38365811920806453636391324482660539411576364630033),(85,1072080858955935917306779172883),(86,75264155630653002701127814),(87,869294244757758097),(92,136904298799273),(93,9187302791561939550332),(94,11363757331797856657444),(95,1116991673835397161),(96,139104864895076),(100,106115154436246),(104,487333532955966191557898434356806246760452),(105,16040648895),(106,118757524660360),(108,462800636147486141472262206144633223823364),(110,9335079445720085012628),(111,124824616379946375282081811),(112,255046176864330880180107681814),(120,981897982156111924),(123,626455997190711291417698140181),(128,9334921796641772290207),(129,972888032578576517),(144,2515281263158786803703399991230492),(147,869295344537821334),(150,981897982156013608),(151,869298094457823394),(154,1121506819476496534),(166,16979460196),(172,17281748995341499385625023305551626248),(174,84122706968597),(175,9150598490336890331256),(183,12752183459),(188,68009198575744950455140498),(190,3547423),(192,1785067472380365329711902872510484),(196,9187491976833297350809),(197,8302016732800856170608),(198,991339),(199,93089354384378223936118804),(201,1139516820879122594),(203,16711860310),(204,981897982155915292),(205,57180443811892),(206,2535551290943898797158613677056029),(223,487335859409202401062040981222302608171049),(224,3456759796463128548495021636956875970997960708),(225,28317776298905680239081928889019472716925268705284),(226,10847144907794660253702),(227,12214804534),(228,812120101089538250969568321543),(233,8264952076524132671509),(236,107598235323386772274356229),(239,1823994134176776196),(240,9150454352606141546512),(241,1035945575865442455),(242,1026919682631049348),(245,732891937394506637977682247687),(252,13134550211474074664996),(253,49187399129987718734583325122975825926),(256,118209782292615),(258,99135643833552435346219033),(260,8560329690579020873862),(261,1035923583082487942),(264,160630559239959010684460686724348699263001),(265,15436062822),(267,2039971),(268,123709554417757),(270,99139628564472732379062342),(275,6494015113553259995281),(277,41376927459830768549340353820429172872),(280,1067476821644902605),(281,3467926509262997984477803574276673743448358932),(283,810733705034899477),(284,255945842735248664961923183034647183938624240677470228),(285,307041168638452088749129302044),(290,102266259734690),(292,122105418783589787358388268),(293,2109598406346506581414622848909320),(295,106115154305177),(296,9335079442971305943188),(298,126941195826498353548787724),(300,2231322579062941979623300897357831),(302,1035941177416278150),(303,130305081458861),(304,6652910157998339747933598561910852),(306,76167972019532010070442038),(307,6937034741776886334943570206179356),(308,41873765048530781767126783622044377138),(310,106115154411670),(311,1044928031409627173),(312,93696104703966975552249871),(313,257522056942897136030431387656),(314,128452426897000134244352014),(315,9298185943824139460677),(316,860283745827127432),(319,999899734335545494),(320,13245041498890371907606),(323,127558852329543),(326,107599010140684363212816420),(327,869299742987010207),(328,869291495978688669),(329,127005875363999),(334,869296994543485073),(340,8264848494286016135264),(342,1572985),(344,869298643609600157),(345,103668635911126749116792840),(346,841827035254919523731119710245),(352,869295345208934557),(354,869298093048455313),(355,9334921796641772290205),(356,139104127385772),(359,6715326459403781218327),(361,127558851551271),(362,124824837894025687425540121),(371,586851588115106511314404843673),(373,262470492037476332793527459884),(376,869291496649801887),(379,130307430383788),(384,1139516821281816738),(386,1270082716897075218),(387,128150638163960843855085594),(388,869298094457766033),(389,2810137),(390,93090424327065744601137181),(399,12952526909),(400,65894390187793823386845316),(401,963870386419851397),(404,819742001116930071),(405,869283799195951249),(407,2474746156628341630705933153116182),(410,3481957),(413,972878135497531540),(423,1139516820879065233),(424,869299743725289634),(425,869296994543542434),(433,76170628652454438862200956),(434,1013429776952729733),(436,1013431426018943123),(437,106115489980583),(445,2190757759251544686370865824809028),(446,136897519493157),(447,896305396087570564),(450,107599010100150317097787465),(456,11953868503918762827780),(457,869291496784019613),(458,972888030967963781),(459,11363464596172743024660),(461,9334921796641772290198),(467,10847144917140509089798),(469,7121303497298836471967),(471,102761941677051502376591365),(472,9187518998432269648040),(473,1040433780048076967),(474,1121523315305422983),(477,869298093518241951),(478,11363577188362450542617),(479,292185285143085369020371296318),(481,1139516819939541151),(482,1013420429359128711),(487,1866199586675493380595453123526664),(495,13208332683068834390054),(497,136352327729265),(498,972870438513459335),(499,2150158272886700121074969509773318),(500,2096708343687157063366080853138790086770976883091525779476),(501,16643981409),(502,15053020595190753755202),(504,26599504225741491178561561),(506,118757524684933),(508,986377388634980484),(509,119860593524899),(511,13422764104),(512,16913317990),(513,1835129),(515,3969686470582679748221268326546125840978395172),(516,107598235323386772811522116),(518,309521885785468468857410125844),(522,70126110063690805182537894),(524,16913072200),(525,15033409632),(526,108203214755541699263078479),(528,16913268832),(529,9335065932723052249140),(532,123709823844559),(534,13872496536165005320245),(535,2393542236369772647757286555721750),(558,15827720793143261036564),(560,15089819494550180372486),(561,106115154305174),(566,12617996333166656798742),(597,977365239832690760),(602,1121515614495211592),(613,12544213862120780636180),(614,309517654471344368206515503124),(615,33551491928950896100589612),(617,123709756735643),(618,972870438781919365),(635,1139531116677685405),(643,65803925462006429270951222267762720800),(645,1022566885453503851782761398297),(660,16912351329),(669,2231322579063310946018978504687638),(683,59489240650537402473218025833338626086),(687,8597223188624259342486),(691,115456917310237957067358270),(709,125357748330601),(714,8597155634077945364633),(718,2454463747326441678224943078383636),(729,7221300422609028972431230869250068),(730,1769950938648330244),(737,13208377720165559099433),(740,1042370297902406326266942881811),(749,127006345191599),(751,1013430876934578321),(752,123709823844433),(757,1572961),(758,20771479603946580317128939724305834004),(764,15643388478538002350130),(788,2109620692288900960889202582781972),(789,19608019702233996569353263451172159508),(792,886400735498763035597402202185),(819,1751936540138848260),(820,16912449633),(823,1787965337157812228),(824,122407650373614628820762655),(827,9924825742699498405954),(828,15385134061506068627506),(829,1603340298196131908),(830,3514653),(831,3547445),(832,12581228962302216781874),(837,19608344260406572546786495825784938534),(838,15532708014095745040434),(840,15938536383717355175986),(841,13422796872),(842,15790962431127678763058),(843,3383583),(849,3514649),(850,3547417),(853,3416349),(854,3514655),(855,16979525716),(856,3547421),(857,3252519),(860,693273021577830176428195479560),(861,2150187984958800258232302042628102),(868,252559716987521837668862312452),(872,3481897),(873,2695465),(874,3547433),(875,80273342496875),(876,1026940575633997924),(877,1783483730447679532),(878,900800198816596040),(879,14228103252),(880,1842030525603495980),(881,954843394345042004),(882,864771401797632064),(883,1134987379439861884),(884,80273342496880),(885,963850593599782998),(887,2531609),(888,3449141),(891,943342954769967026144683524116),(892,3579060210201176481821),(894,3449143),(897,3547447),(898,819735405523927094),(905,981897982155882520),(908,810728206269186100),(911,657604719426961424),(915,1135024764445753439),(916,3514697),(918,107598382910851808959569961),(919,1032473428561865710277509947433),(920,1134992872366907445),(921,1026930674324283433),(923,419245489656327940694835022079390155702278),(925,1117012568181407864),(926,15385071003414905503780),(928,9150409303414520447096),(930,6004209797271324806532175642304529),(932,292182262422707962826025254932),(934,10604224542),(936,103669742742809814099181590),(939,2064505),(942,3514721),(943,1026920778719633462),(944,136353804632183),(945,8412616116501197168692),(946,8458527408431780868292013197697044),(948,3449189),(949,10201538584),(952,11400641839687277518884),(955,3481959),(957,2941239),(963,16913465464),(964,954862087519248519),(967,262468981064678267941168398340),(968,102762421323924269040902169),(969,1866199586675050582155596822380552),(970,29319587378422851043532808),(971,8458014895210186520411667782082585),(974,2150190453584585897409895756611588),(978,14647012062339038109700),(979,8486475169636828758163),(980,128150748948012475185659933),(981,2096542207671053905721006649448592403062715895584928088068),(982,115456917310237956664705086),(983,63140865368410444705342629295335899156),(985,3383679),(986,9150454357554480742416),(987,2109588501919387212659114977165320),(988,1026913082138239016),(992,7121280982050014674960),(1014,1117018059497611305),(1021,1139534415481462938),(1046,10367322400144314630164),(1048,711649014467035166),(1051,7895918079571503816727),(1063,89465565527763906139070500),(1070,981897982156210240),(1071,1035953266741813289),(1072,9150292209824074612856),(1076,972870438513442949),(1079,767558489734897463723628347399),(1101,812122821762932697843544236040),(1110,56494340006368608151984496294695583748),(1115,103366958002694580072947734),(1121,136904768757913),(1123,6004063715208016312353585914634248),(1131,71952842199210164903807937833893027878),(1132,93696104843579114092019731),(1154,981901280825409620),(1160,981902380337037398),(1172,252563344724350999821138575364),(1180,693273020434019437374643249160),(1182,693273021504043199033845661704),(1184,767558491468922935149192454185),(1188,1035927977974374454),(1189,1139534415280054460),(1190,103367511432038939215175702),(1191,113944505377854945593819144),(1192,3416421),(1194,3383639),(1195,3383607),(1196,2547993),(1197,13134568226422474448964),(1199,93694961032856553415680031),(1200,12544200349122673844244),(1201,693272114071808711919443034120),(1202,93089501971846011145134105),(1204,12147720312),(1205,8006751685094735937600),(1206,1121515614495309896),(1207,977365239832772680),(1208,977347096280104984),(1210,12654862798066708676628),(1211,36573474423088291454156820),(1212,15237560108916392214578),(1213,13356163207),(1215,2393477854722759352351050097147924),(1216,136903694819497),(1217,107598235323379625314820132),(1218,3416405),(1219,11363739315200122454036),(1220,107598235323386772274618404),(1221,1044962120432017577),(1223,1121520016703086742),(1225,16711122996),(1226,262470492037476332793191841836),(1227,16979525684),(1228,138555109081185),(1229,15301845092),(1230,3088693),(1232,3416373),(1233,1116972980930379896),(1234,2793781),(1235,1785062519713513823478733091405844),(1236,2924885),(1237,2109620692289638961272484285153300),(1238,855784546259771542),(1239,84930876002923001273417736),(1240,3514709),(1241,127554691555464),(1242,139102986403949),(1243,8302007728899599098006),(1244,3383655),(1245,12885893184),(1246,16643981377),(1247,119860593524848),(1248,1819512527466643500),(1249,102763306808175503287689289),(1250,127005875314838),(1251,36572293687334791498874900),(1252,703187724824897537175839735820),(1253,118209782243481),(1255,139101174366365),(1256,3121461),(1257,3121509),(1260,16712007769),(1261,2531625),(1262,9187528000683587739782),(1263,12281241623),(1264,12544200349672429477908),(1265,11363568181163262910484),(1267,2150128559605231334346751075393563),(1268,11363464596172743024676),(1269,7708197100478522779962659396091940),(1270,28317776302989068642133190450579977017154502541316),(1271,93696104730989123407880230),(1272,13134568226422340083780),(1273,3514711),(1274,103669742715787666243502102),(1275,732891939054749636707565772838),(1276,107598124629397786098835497),(1277,8412616123095850721344),(1279,106115624206397),(1280,1026920778988101686),(1281,11474298200596664598550),(1282,93694961032856003525468185),(1285,810733700538114069),(1286,933434598162037657476048125972),(1287,1026930674592751688),(1288,8412616116498780954676),(1290,12953510063),(1291,11363577185613537116185),(1292,7674714822309720457352),(1293,1026930671908069381),(1294,262463237744553761983627837444),(1295,125351372595241),(1296,14610298737421724516418),(1297,2064481),(1298,999920078253449373),(1299,2190757759251544668348219971371016),(1300,93090424309049696622772249),(1301,732891939128536614101445804040),(1302,3481929),(1303,2695449),(1304,1482849),(1305,756683907134595081),(1306,2793753),(1307,127558852591655),(1308,2039905),(1309,2810165),(1310,9297978736453596946455),(1311,84931392655893696445202454),(1312,215427259092119380839597547540),(1313,1785067471473744751977227037753366),(1314,106115490046111),(1316,130869356172006858332340249),(1317,1866199586675567090989660689842196),(1318,93696104703966975753502742),(1319,138552692973652),(1320,732891031327367257607480066056),(1321,999917878961758361),(1322,125352446599209),(1323,136904768675993),(1324,118757524684821),(1326,1013420428419604628),(1328,124523196739434889154707524),(1329,11474145060614866092052),(1330,108203214782563847118823462),(1332,1013428677307343007),(1333,102763306749625409194074141),(1334,138550679838774),(1335,1376296),(1336,16711581748),(1337,2039860),(1338,1035950524204638342),(1339,1022571721747150195846537592854),(1340,12214837302),(1341,11275280424),(1342,102763306745121808962527252),(1343,732891937394506634678811959313),(1344,102763306749625409193877529),(1345,16644022392),(1346,4381525421418350378097667254435984),(1347,138555176222820),(1348,138555109081201),(1349,114852565098902885036040252),(1350,125732122559049518329397256),(1351,1134986279256465449),(1352,1013430327178879174),(1353,972895730301067411),(1354,11275313192),(1357,106114684674215),(1358,12953444519),(1359,1035941177416278153),(1360,99437395434389155948429320),(1361,69521536635570077278847113),(1362,123709487833241),(1363,136904768757975),(1364,954842291477291049),(1365,119687567270473414545522717),(1366,972895730301067417),(1367,31133234447846165530722324),(1368,8597155634079153176713),(1370,10201571352),(1371,103366404595866019574505497),(1373,16912769137),(1374,1139534415280054473),(1376,2535603289261842429467073706270749),(1378,123709555343455),(1380,1013428677844271263),(1381,118757524668551),(1382,1013431976647655581),(1383,1013430327178879133),(1384,103367511432038389325045782),(1385,841825826218405936610255470601),(1387,16912769145),(1388,12080586804),(1389,1906764406487444022121956890583060),(1391,103366958029716727928627222),(1392,1035932380182200488),(1395,28413151358217949831938068),(1396,255046176716743414041964478484),(1397,812122821762932697843544301585),(1398,124523196739434889154707464),(1399,2190757759251544668354817846444052),(1400,8302025743849005637833),(1401,84628017489329076144701465),(1402,693273020434118519865450110998),(1403,123709958094929),(1404,12580949705037439189012),(1405,1139540463197888669),(1406,67),(1408,1013431976446255249),(1409,2924853),(1410,118761685901462),(1411,1121520012542263444),(1412,2474746155116483258299711521964052),(1413,767558489956258394258014412822),(1414,11437512780696078508057),(1416,126035018231857714196570165),(1417,8486502191785355886792),(1418,122060287959175),(1419,9298028308493077807134),(1420,8302034753247350726857),(1422,1044941228167471268),(1425,972888032712794247),(1426,15348236069759424856120),(1428,136902687924377),(1429,7969961814377993781383),(1430,136904701575369),(1432,1013420428419604630),(1433,9298122900031526633561),(1434,8744783632612264747156),(1435,113643491687322916674248729),(1436,1906761930002459846718472539512863),(1437,2454463747326441660198998019063828),(1438,1693419987324829752),(1439,12953452605),(1441,693273020434010430175254290440),(1442,12953550897),(1443,136904567431369),(1444,139102985756733),(1445,15906668685),(1446,9335079442970970398868),(1447,2454463747326441790823180771172377),(1448,1835073),(1449,262470492037476332790507159556),(1450,812120101089538254818597478468),(1452,93091014604860055328464916),(1454,7822320299543273734169),(1455,1117009261793714201),(1456,954848886466486293),(1457,1013430876867526809),(1458,103367511432038389324652566),(1460,93090424349583742737989661),(1462,11437373172956055117849),(1463,12617969311018800898073),(1464,20106683056937328827901918032605552660),(1465,732891939054749636707565772808),(1467,31133566349611409837785129),(1468,2109620680803662948188856632287240),(1470,15100870713),(1471,972878135497531528),(1472,93091014622876103306788905),(1473,2150190453584401461496005454520324),(1475,32702415023542671729326757736682564768141433520132),(1477,123314344738327250707513410),(1478,17613609726801645310645872814238875652),(1480,119988322751631005075972102),(1481,62267059304099828821311622),(1482,614086269754247217548077760657),(1483,262474118076930293647676858374),(1486,51177427936563469323099978280974057478),(1487,119989097627488584571437060),(1488,119989023840511190087385094),(1489,693273021577830168731614085127),(1491,556758779173054506858215528194726961496068),(1496,8302030241949530955840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687892,get4 s2687892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c428880430d75 0x1a7c3a3815716ca 0x17c0ab43d7888a 0x2d945d38b8a884b) (w 0x8e21ebc44507ae 0x1bd44aa86a31362 0x10d61de82398dda 0x10d2226c2030159)) (q (w 0x1bbc0aa4435823a 0xcf619e8b6c88ab 0x17341cf8a7715d9 0xb341378a1688e7) (w 0x24b411982390b2e 0xa8c17080ed11c6 0x12362a0845a84df 0xcbc07086350a8d))) (q (q (w 0x1d1c4a88539070e 0xb72197c445116e 0x6b43ee449186b6 0x131e0008786897f) (w 0x1d0c0ca87031409 0x111422c87491496 0x22e20cac11701da 0x193c46444ed8ca6)) (q (w 0x1892293c65309df 0x89416d452f8b36 0x186430e88a88a83 0x289c02d815c8aab) (w 0x13c115415d95de 0x13e2cd8203089a 0x2ada115c0ed0869 0x10d64aa82cd05a6)))) (q (q (q (w 0x156e30a85cd0c61 0x2bba027c5fd009d 0x14e41cf863104c2 0x28b402789350c32) (w 0x116c39c873f1372 0x2e4497827711f6 0x98622284650bfa 0x23342b2c65d1289)) (q (w 0x13341bd45978a4e 0xe1c2dc80f309d6 0x23cc498881d061e 0x216c05c8075025e) (w 0x15040b1437b9236 0x1ff2266c8c30976 0x1d411b87e10bda 0x14e415784cd0fc6))) (q (q (w 0x1336197810b070e 0x150642b80751031 0x150407985ed123d 0x133629c8387099a) (w 0x15064b889810d25 0xf04266804f06f5 0x422284650a82 0xf044b844cd855e)) (q (w 0xdec2cd804f0c4a 0x111423284cd0c32 0x2ad21bdc2af0002 0x1004210859b1186) (w 0x35c02d87b6899b 0x150625d8b0702c6 0xa8c1cf844504d1 0xdec22285410fd2))))) (q (q (q (q (w 0xcbc085839f070e 0x572134c4cd0c32 0x16e448f415d870e 0x42c13487f502ba) (w 0x1864222839f065e 0x10620aec4cd0a72 0x25c4134c4c71302 0x165c0cd800102ba)) (q (w 0xb320aec651098e 0xb841cc837b946e 0x207413382a3023a 0x1d0c381814b1016) (w 0x1002133c73912aa 0x2102200c4c70b36 0x79c2dc8a01024e 0x2bbc55b810b022e))) (q (q (w 0x14e41cf832f07be 0x26e44aa853d0c32 0x11141c3845b0e72 0x13c109412781da) (w 0x29e2027c465055e 0xc941b6833716da 0xce01981e4864b 0xdc411e827d163a)) (q (w 0xabc19283530726 0x193c1de88ae83cb 0x18540f28267063a 0x1d0c33f8703088a) (w 0x734056885a83cb 0x100402781e50026 0xf041c3845b024e 0x131c2cb844508ca)))) (q (q (q (w 0x66c0ae80ed0a7a 0x2e4210404f8832 0x13e32884c7009e 0x131c056c5fd1335) (w 0x27cc45b404f809e 0x156c2a087790216 0x24d44978277073e 0x230c4a2859b0b42)) (q (w 0x2092093c8fb088a 0x19a4491415d80ea 0x2004594812703cb 0x2512093c04f098e) (w 0xc7c1de426184c2 0x19fc13088b316da 0x3b415787430e06 0x99e2fe827684c3))) (q (q (w 0x111405c826108b6 0x3b402784c70b2e 0x13c0f2819b024e 0xea41d28b52809f) (w 0x121c2418268824f 0xac22d404f809e 0x26844c282bb01b2 0x36626e84588057)) (q (w 0x210a0f2c7511299 0x44de42618a2a 0x13cc27e873a84d3 0x232c1e18260864b) (w 0x1cea130c26910ce 0x2af42988a6909e6 0x13a197c8f912e2 0x290a130c00104c2)))))) (q (q (q (q (q (w 0x2af21d2c1f70752 0x100649088f912e2 0x35c07980dd1045 0x2bec14d82e681bb) (w 0x5240848055139e 0x2cc406a81930646 0x23e44b8808b14ba 0x37422d8381070e)) (q (w 0x18544a68747130a 0x113c13488cb0786 0x66c157844508ca 0x14f43ff8867009e) (w 0x986000892104c2 0xb9e53485190e75 0xe6c42181291161 0x42c13488cb0786))) (q (q (w 0x4433804f04c2 0x98400083ea84c3 0x92619c824884c3 0x30219cc3c31085) (w 0x986000804f04c2 0xb9a197c32f1241 0x23e44b8832f0802 0x144c09042e79242)) (q (w 0x219c0c9432f8a1e 0x13c13488cb0737 0xc641de44c78002 0x107c4d082eb099b) (w 0x10bc525869f080a 0x6cc57981811482 0x1cec2628a251046 0x130c3ee843d0872)))) (q (q (q (w 0x113c2988b950a66 0x52c471844508ca 0x1414170811d01da 0xcdc4ff44c59242) (w 0x1f745b683bd053e 0x1d0c0d987030cfe 0x140452584591046 0x3b422284c509b2)) (q (w 0x1316170811d1242 0xcbc5ca84bf0301 0x238c232844f02f6 0x136428289210296) (w 0x268426689c082f7 0x1a7c3388341068e 0x69c57a84e9085e 0x210c0ca817b1046))) (q (q (w 0x3b44718633098a 0x8ea0bdc2e1023a 0x5fc17e8181849a 0xb341de8a1704d6) (w 0x7943a787030cfe 0x5ec56d8b650e92 0x1d84151811d05c2 0x18cc23284c71162)) (q (w 0x66c13080ed009e 0x5fe00082691196 0x65627081b71495 0x6ec19b81e106dd) (w 0xccc2848adb03ca 0x47417081951046 0xe6c45887610546 0x3b413488cb02fe))))) (q (q (q (q (w 0x4222846504c2 0x13a0bfc04f0336 0x14d2027c17f0bf6 0x17f449541958976) (w 0xa441d5836c8337 0xe3c4dc80d08377 0xa415d86290dda 0xb7c15181d70a72)) (q (w 0x7060ea81c083c3 0xe9211dc9f508dd 0x6fc23542618256 0x18544ab89551372) (w 0xe1c4d341bf85be 0x86422c426983ae 0x1bd44aa89b108de 0x290a10cc4450dda))) (q (q (w 0xeba197c1ef0742 0x87c37a80731362 0xd0c0e082bb0436 0xac37d86cd1282) (w 0x7840f882a315fa 0x1ce4d4872c8057 0x86e25e859f0c49 0x26aa1a0c2ef14dd)) (q (w 0x9a613483478bea 0x8cc4d081d7142d 0x4745b6839b8df6 0xacc4a643a581da) (w 0x88c35980588567 0xe1c13441fb83f6 0x26bc0ab426983ae 0x45c28a82b28757)))) (q (q (q (w 0xdd41f343af8c2a 0x14540d3862a87cf 0x792217c615022e 0x2b820f2c5150696) (w 0x1cda1b5c2d706d6 0xe6c16644bd831e 0x16ca1cdc11d0546 0x18fc33f89510b6e)) (q (w 0x11bc26c874f0e8e 0x12fe30a844515ce 0xacc11c805d1739 0x19fc15f44c581da) (w 0x12fc4a6830f0e9e 0x16ca25fc1d70c2a 0xe6a263c2bf1692 0x150c22d439b81da))) (q (q (w 0x1d1c33f8985142e 0x111408e894d0e9e 0x12dc44f44cd81da 0x1bbc0ab450f914a) (w 0x79609481e48a27 0x42a0c5fb07d5 0x156e15181e48a87 0x213c0b145978c3a)) (q (w 0x12fc3a1810b0daa 0x208c26c80f308b2 0xd4412d8afb0c7e 0xd4222836d06e6) (w 0xd3c3ee829503ae 0x167e00088671286 0x324079810b097d 0x167c19983011046))))))) (q (q (q (q (q (q (w 0x210c2cb88b10a2a 0xd4433897105ce 0x168e00087ff1242 0x225c2d180dd04d1) (w 0x150c49080350c0e 0x5fc43f84450a7a 0x406085fb0002 0x64c45840dd8bf6)) (q (w 0x21fc30187ec8a87 0x524301807c8b47 0x22c598819301aa 0x25c417389430b46) (w 0x37423285411242 0xabc49988670ffe 0x30203ec5fb11f2 0x5262fd89430b02))) (q (q (w 0x1f64cb80dd00fa 0x150630782e30ab5 0x1f22d1c35105ad 0x180c42c45ad8ed6) (w 0x174e52a87b88ba3 0x175e06e807d0c06 0x21042bf86031075 0x15a404589b30786)) (q (w 0x1504301875e8bb3 0x22c4d9812f0bb2 0x150444f45d98ad2 0x21441e18833025e) (w 0x1f42d685d70bb2 0xd4c11645d981ba 0x180c2c5422d9366 0xecc116808b0bbb)))) (q (q (q (w 0x175c2ec8331064e 0x16b403e80dd0ad2 0x21ec301885e8b5b 0x15040c988a88baf) (w 0x216c2eb83c3107a 0x16b603e80dd0b5a 0x175e428808b1365 0x1f42ecc60715b1)) (q (w 0x180c43c45ad8b5a 0x16b41e085dc8bc7 0x249a03ec07d01ba 0x449b857f0c06) (w 0x1f603e85fb1276 0x156c421865b05cd 0x5fc43f861905be 0x167a06ec9431276))) (q (q (w 0x21fc32d892112e2 0x14544a1893b02fe 0x22c43ff8a451086 0x3764cb80c101ba) (w 0x3744a1856b0181 0x53206ec5fb00fa 0x37400085730ada 0x255c46c40dd80fa)) (q (w 0x98415c802b0dda 0x11140f882df0546 0x4dc064402b8c32 0x1e74093855c84c3) (w 0x2ac3bb85f5054a 0x13a426e818f0572 0x86400e874f0e96 0x42c3a0894d15ce))))) (q (q (q (q (w 0x24844b88b7d0192 0x98442185150cb6 0x250c2e6802b1162 0x1ffc30c8afd088a) (w 0x24ec0bf887f01e6 0x219c180830f00fa 0xcb444b83331046 0x250a015c5fb01ba)) (q (w 0x2a6c11640ab8aee 0x2ac43f83530116 0x15a447c88670ffe 0xc04193807d0056) (w 0xae2fd80dd10ce 0x21040fe85411291 0x21f404583c3045a 0x15a4193830111ee))) (q (q (w 0x175c42341278002 0x3742a9876b024e 0x42b9857b0ad2 0xcb444a807d0056) (w 0xac000857301ba 0x145459c402b80fa 0xa3c1a888431162 0x24b206ec33710ce)) (q (w 0x92c13983810aa2 0x18fc037843709b2 0x8fc12b825b0f6a 0x196c4908b7d01ba) (w 0xdb41b989430b52 0x8341e08553088a 0x15d44a141278afa 0x49c10cc87f02fe)))) (q (q (q (w 0x17ec49d802b00fa 0x6fc4584127932e 0xf5408587230192 0x250c037843708e6) (w 0x2df406e83710f6a 0xe7c22286f91242 0x86444b857d041a 0xccc19683011046)) (q (w 0x1f40938331064e 0x17ec433893b0056 0x3742bc800081bb 0xeba015c07d0056) (w 0xd5c3ee884300d6 0xcdc1d288b10612 0x238c49d861506da 0xabc05f80ed10ce))) (q (q (w 0x17ec015807d8296 0x24ec284817a81bb 0x133406041278c2a 0xacc02d826e82f7) (w 0x4741708127099a 0x185449d817f01da 0x17ec4338543037f 0x24cc06e887f0056)) (q (w 0x22c206ec9970bf6 0x1a7c4d083bd0526 0x1ed403581b302b6 0x10bc421828f06e2) (w 0xc9c198830f1266 0x208c50588670602 0xcb405f88970666 0xac0a585fb01ba)))))) (q (q (q (q (q (w 0x6fc2d188b08433 0x225c10c887f0766 0x3741988327065a 0x17ec49988670056) (w 0x180c0eb892c81bb 0x17ec03e88968433 0x7c41cd407d8056 0x1f6303807c845b)) (q (w 0x219c2a1861902f5 0xac2fd893b02fe 0x210c08088b082f7 0xac0bd8515024e) (w 0x265c093c5fb10ce 0x1f62fd807d10fe 0x3720bdc2e10a85 0x1864116407d80fa))) (q (q (w 0x8b625f84c482ff 0x25544d880d90f55 0xe3c1c686ed0dea 0x14e40eb89ab057e) (w 0x46c0608619088a 0xc041318619045a 0x238c187889710ce 0xccc4118a0b1276)) (q (w 0x3660a5832d017e 0x101c153862f1611 0x26844aa833507ae 0xe3c1c686ed0de6) (w 0x14e40eb89ab057e 0x962116c619088a 0x8b411c84bd03e6 0x7ce2e68619088a)))) (q (q (q (w 0x250c0f9810b0191 0x22c406c85110a1a 0x52c05f80ab02fe 0x225c433830104c6) (w 0xcb41998a0b1046 0xac49d88e3061e 0x2ae2fd80dd00fa 0xcc421782f11085)) (q (w 0xccc411802b1416 0x17ec4338353065a 0x2ac43f817b064e 0xcb444b802b10ce) (w 0x229a03ec5fb00fa 0x161c0a640ab8c06 0x1b7206cc0010b1a 0x37600c800f002a))) (q (q (w 0x404410842f1081 0x13340a64101858e 0x3b443e8101115e 0x364000860f05e6) (w 0x19544318607112a 0x52c07680f68203 0x1bec29f867881ef 0x191c3208b6d138e)) (q (w 0x1114151811d0c1e 0xeec420414d8002 0x40428a80d910fa 0x5fe588889282f7) (w 0x5ba0bdc65502f5 0x5340b7c84b06ae 0x3dc2e88515104e 0x181c07bc5091092))))) (q (q (q (q (w 0xac03e810102f6 0x5ee29e85d28203 0x1d7a0f9c1fd0829 0x15fc3078895099a) (w 0x42b4853d03e6 0x22540a6875e83fb 0x5ec1a981f303fa 0x42b4853d0afe)) (q (w 0x24dc115414d9416 0x71a0bdc655112a 0x2bf40bd41f38326 0xafa0bdc60f05d2) (w 0x5ec0f941fd8dde 0xc3c180814d14f6 0xcb419983270662 0x183c266816e829b))) (q (q (w 0x10bc41385d10002 0x212440280f705e6 0xccc50580d9029a 0x1f40158101065a) (w 0x3042c4826880fb 0x225c05f80ed088a 0x17ec015814b00fa 0x49c0df8932817f)) (q (w 0x21fc2a1802b0bf6 0x17ec4338897017e 0xf2c1e38976817f 0x47417480010566) (w 0x8cc2d7867881b3 0x191c3208b6d0df6 0x111407682a301b2 0xba400085850c2a)))) (q (q (q (w 0x1d8a06ccafd023a 0x64c05540f78c06 0x16142c885e30ba2 0x407b80d90002) (w 0x1f41e0802b017e 0x26ec46540018c0e 0xe5a000c0010bf6 0x197c000402b85c6)) (q (w 0xa9c1528b8680fb 0x2fe2b881e08157 0x36637a89b112c1 0x1242053c619014d) (w 0x14042ef40f7840e 0x6c44b888230fba 0x248447c81af0356 0x49e0e882b68203))) (q (q (w 0x5362fd89bd0001 0x1e3a0b7c12b065d 0x1864318417b86f2 0x6c630d89408357) (w 0x24a20dfc2df16ed 0x121c07041e186ee 0x7ce24c8b4e81c3 0x1aea014c2df0051)) (q (w 0x125c3cb420786ee 0x4861ba81208457 0xefa116c48b085d 0x18740f242398c26) (w 0x92e0fa855683cb 0x8ea12bc5710d15 0x75c068423b8c3a 0x70616f81c081a3)))))))) (q (q (q (q (q (q (q (w 0x6c20d5c56f0355 0x39c11641b185be 0x92e30d824a845b 0x1ae2068c2df01a1) (w 0xe1c22d425980e2 0x163c2be893084d3 0x26e436880d084df 0x1d0c46b87388527)) (q (w 0xb1e3bd85588567 0x26f20dac1b502a9 0xf41f0432d8bf6 0x17c42b3403d82ca) (w 0x1ecc197c2bb0b66 0x1b3436589a112a2 0x9521bac1d70b06 0xc642de80910de2))) (q (q (w 0xdde0eb8295031e 0x26844a887bb065d 0xddc05286b50d5a 0x58c430810b1046) (w 0x88c02d806302ca 0xa54471893b06ea 0x77a031c1d70b06 0x270400e8475008a)) (q (w 0x255406f80930dc2 0xddc08587410d2e 0x208c06486ed0352 0xc3c1998301057e) (w 0xcdc1a2834d06da 0x24ec22281d700c6 0x2df443f848311c6 0xb9c42185150c2a)))) (q (q (q (w 0x121c47c83c51286 0x232c433834f0fba 0x248424587ff065a 0x3042fd814d090a) (w 0x86415d40458bf6 0xd2c4af86fb1342 0x21fc02288b10546 0x2484173884316fa)) (q (w 0x534243848b090a 0xf8a022c9970bf6 0x18e4a188670326 0x2bec4e7829b05ed) (w 0x35459883230212 0x18c32e88cb02ca 0x113c23284011286 0x11404589210906))) (q (q (w 0xb9c29e87ff11f2 0x534243848b090a 0x181c2fd80c10bf6 0x8442fa8a42808b) (w 0x170a031c11d0c3a 0x1b32045c1f10502 0x121403e40938e5e 0x14ca03ec5fb1242)) (q (w 0x3cc40d40df8876 0xcfc1b342119122 0x1cbc46587110202 0x1fb41878333013a) (w 0x210c4a18b4d0fba 0x24b429b82e70882 0x114c29288f90a02 0x208c0a68483090e))))) (q (q (q (q (w 0x35c44b80f301da 0x21fc03e8b7d008a 0x1f630186070bf6 0x1ffc4908a5d11f1) (w 0x5342458485090e 0x11406b807d0bf6 0x1f63998870808b 0x11424486590001)) (q (w 0x1f42c288788003 0x14440f0407d8e66 0x26844a884c68203 0x115415d414d83ae) (w 0x1d92088c2a70222 0x17fc48341e19342 0x7ec15282ba8433 0x6920fdc67f0daa))) (q (q (w 0x2412058c51f0162 0x262a0d2c4f309fa 0x1562cd844d00aa 0x23c2140c2a50571) (w 0xb9e50f88f70b06 0x21ba167c11d059d 0x276c15f412b8256 0x58402d80d70446)) (q (w 0xa8c5c0432382c6 0xcbe4d08b58865b 0xdc41b9827d0601 0xcfe32b83ea84fb) (w 0x257a07ec0fd0dd1 0xd161a581291406 0x8fe11e823f06b9 0x56a1aec2df14dd)))) (q (q (q (w 0x17cc16341fd83fa 0x17dc163ca43059a 0x5a436d406380c6 0x11b44ef83de86cf) (w 0xdd61cf89551372 0x18a1a2c5150689 0x18e0f8839f023a 0x35c07282511041)) (q (w 0x218a1bbc92b029a 0x298c5b643798caa 0xe361a784428703 0x22fa1cbc82d04b1) (w 0x15dc479439b96a2 0x22a137c26f11ee 0x1954483408b8696 0x41d7c909074b))) (q (q (w 0x17dc45b43b38c0a 0x123c30e8062877f 0xece2fd83b280c7 0x2422031c57d00c5) (w 0xf1e48385fb0caa 0xc0212fc25f05ed 0x32c1b983710506 0x3f2065c29f010e)) (q (w 0x89c38f40fd820a 0x3400981cb039a 0x48c5cf4105802e 0xe64234837a8397) (w 0xa0e1bb8894844f 0xbce17980e51675 0x406238810108dd 0x21421bbc29514fd)))))) (q (q (q (q (q (w 0xb21bdc8590b0a 0xe2c077808f00ca 0x17dc4d5402d83ba 0x75c2c483870c52) (w 0x3c00c86d680cb 0x63449d408f802a 0x24fc327893681df 0x253c310418d8bf6)) (q (w 0x3be0c680ee8717 0x23a058c1430161 0x1162047c4f309fa 0x194447f418d93c6) (w 0x7a60f48b8c8797 0x18f204ac40b0129 0x3cc27582b913a2 0x185c58643d5863a))) (q (q (w 0x26c44f983e887af 0xf7e24384450d46 0xf8e0798af914d5 0xe260ea8389134d) (w 0x5da1f4c5830a9d 0x45459d41778486 0xfae32a89128487 0x22f2200c6550fb5)) (q (w 0x12543f744078cb2 0x17ec48a440b8932 0x10be1d988fc882b 0x13cc29844378c0a) (w 0x15e07b8056889b 0x113421b849f0749 0xfcc1fb838c81ef 0x21542998407071b)))) (q (q (q (w 0x113427984a70972 0x97a203c0f70002 0xd5c180863f0c06 0xfcc42a8659117a) (w 0x10de07b800109e6 0x114e156835704bd 0x27ec305858503e5 0x22e43f588851182)) (q (w 0x114c31f830f0662 0x128c27983f30cb2 0x180c20380f7089a 0x1fec0ba8607048a) (w 0xc540f94245886e 0xdec424884d070e 0x180c303835710b2 0x214440282dd0c16))) (q (q (w 0x50c12281cd0fc6 0x113421b84a309ee 0xb72122c40701ee 0x128c0a1848100ae) (w 0x15fc179405786b6 0x2e543e889130366 0x223440b827f0216 0x15c3f9860b121e)) (q (w 0x180c30384d702e2 0x113424184f307ee 0x3dc000844f0c3e 0x1efa02bc245080e) (w 0x1f2207bc1b9035e 0x3de07b882f035a 0xe2c038819310d9 0x212440481a70c16))))) (q (q (q (q (w 0x5da0b8c8891056 0x128c1c64177802e 0x145c2798533089a 0x180c1288176835f) (w 0x34433810700ae 0x13cc30381af002e 0x127c25384a50ff6 0x1aba02bc517089a)) (q (w 0xfaa022c915008a 0xecc02b841500ae 0x2154000885280af 0x5de1d68478820f) (w 0x23e20d7c605078d 0x916227849916be 0x219a128c38712b5 0x17ec0c982dd86f2))) (q (q (w 0xd6e303888c862b 0x17ec1bdc3eb1229 0xeb60d7838d8002 0x5de28d84a302ed) (w 0x5345ac84d913c1 0x56c34f89a1130a 0x210c49680ed035a 0x1ac2fd8603132e)) (q (w 0xd5c18a8b7d035e 0x265414581ea878f 0xc4447c838307ce 0x112422382b902ee) (w 0x1b440c784590bee 0x1a7c35089a1130a 0x105c0d9815b0f26 0x136428083251046)))) (q (q (q (w 0x63e076806b11c6 0x1a7c36688c702ad 0x3b40c781d7029a 0xf1c3018997125a) (w 0xc545be81af01de 0xeb42fd87dd00d6 0x2c61ab80b081df 0x17ec433834f01dd)) (q (w 0x9140bb832481df 0x17ec18a887f01de 0x1cea0c7c1af075a 0x15c0c78af1157a) (w 0x3bc24181af048a 0xeb42fd831510fe 0x180c3f6894281df 0x1ffc077818f90fe))) (q (q (w 0x20ea077c5fb062a 0x6cc0d387d50162 0x206c30580e70716 0x26143cd8b3c8163) (w 0xa2e505845f03d7 0x282c1458b711421 0x23c403880b08517 0x1e421e3c28b0163)) (q (w 0x201c438887903d6 0x7ae03e8b7d078e 0x8dc3f28b710fed 0x102c5be81eb0fce) (w 0xc540d7860700fa 0x140426c80ef075a 0x1b64303828a83d7 0x14040f5812d0e26))))))) (q (q (q (q (q (q (w 0x2df402b84d909fa 0x3bc03e81af0816 0x53459241eb862a 0x1f943fb87e70c16) (w 0x81428e8af68517 0x53439481711112 0x8dc145879b0f42 0x102c03e81eb0c0e)) (q (w 0x2df41d680ef035e 0x102c5be8b3d062a 0xc540d780ef00fa 0x10fc28e8532829b) (w 0x6cc0d387d51076 0x1b6430580710716 0x15c0a688f11036 0x7ac30382370516))) (q (q (w 0x3bc0d7840b00fa 0x5c618a8b7d075a 0x18fc22d85b713e1 0x1e6c187898512a2) (w 0x182c1c3862103e6 0x1f4436887110f2 0x534058817083e7 0x2df411b828b03e6)) (q (w 0x1f40d7840b075a 0xc540f5860701de 0x1e6c32a82828163 0xa2c0f9860b0c42) (w 0x102c0f5860700fa 0x6bc18a8b7d01de 0x53406b8b4c829b 0x180c0f580b10666)))) (q (q (q (w 0x53603589388163 0x20c40a6834f0e3d 0x1e8c28e810b0d4a 0xc84310847908fe) (w 0x5400c800f0c16 0x2af40bb812d07f6 0x128c18a8b7d00ae 0x6bc24c83ad0162)) (q (w 0x2af44df414d81de 0x4b20b8c4a30b1a 0x15c0bb8171157a 0x2c425180ef062a) (w 0x128c55e40ef875a 0x6be1d680b102e3 0x1c4a0f5cb83043d 0x3bc0a681af02ee))) (q (q (w 0x2c602b83ad0162 0x422077c9cb10a9 0x5841fa814d8032 0x6be25c813f02ee) (w 0x7ce1d7800106f5 0x14040d782838bf6 0x13ec02b84b9157a 0x24420d7c0b10c0e)) (q (w 0x18144828001155a 0xfec00c800f06fe 0xf1455e81af0852 0x6be05880570972) (w 0x984064813f0a45 0x14dc221894b0602 0x6bc02b85310852 0x7ca02bc0b1069e))))) (q (q (q (q (w 0x2c42fd8057094e 0x41e4e5810683e7 0x3ba0f9c0b103e6 0x7cc25880570766) (w 0x13ec14140578162 0x4fc54240ef80ae 0xd3c30380ef094e 0x13ec28081070326)) (q (w 0x15e05881af00ae 0x2c6084808d02c9 0x146c29a842708f1 0x4cc058800f01df) (w 0x13f42538a85027a 0x972058c4f30a02 0x22c2083c427002a 0xedc23c4193838e))) (q (q (w 0x180c48041af8a36 0x2aa42c78b7903e7 0x252c037830f120e 0x21cc3e7888b1142) (w 0x2df402b88eb120a 0x129c29885170852 0x2e04301821084c3 0xa8c01580f3100e)) (q (w 0x10b424a83fe8423 0xc3c19982108507 0xa0c3d1867f012e 0x1f204bc42916fa) (w 0x63a03ec0970c06 0x30204bc5691186 0xc3c4a1829516f2 0x1f7447c894b00de)))) (q (q (q (w 0x1f404b887f0e76 0x10a45b185fb16fa 0x98425385310a2e 0x1f62fd80570326) (w 0x1f404bcad9112d 0x10fc058c5fb0162 0x145c2148b6301e2 0x26fa078c4a70a62)) (q (w 0x57c21f818f8caa 0x10a428b80f100fa 0x17ec2538b630a62 0xdfc23c407d889e) (w 0xd9400a801907f6 0x13f4253843b0a56 0xc440e140f189e6 0xb2c01581ef023e))) (q (q (w 0x7540eb81d113de 0x1e8c50687030cfe 0xa8c079834b085a 0x182c24a88310b22) (w 0x3c09680030332 0x23c06e80150032 0x14d4564851b064a 0x17ec253805715fa)) (q (w 0x140427e84d916fa 0x3c4058400389e6 0x108a047c07d089e 0x23c29a80030a36) (w 0x2c2001c4a700fa 0x13ec0d2851b1602 0x241203ec003094e 0x982047c43f0c0a)))))) (q (q (q (q (q (w 0x10a428b808f0c0a 0xc03e8b630a62 0x146c5804003894e 0xe303800280fb) (w 0x9e421f80310145 0xcc418080cb04fa 0xdc408289cf02ca 0x2dc14f808706e6)) (q (w 0x13ec279814c811f 0x23c303844316c6 0xc14b89cf094e 0x2c620087dc8147) (w 0x26843cd82830749 0xc1c50e40b78056 0x173c05289e7024a 0x1ecc15e864b03b6))) (q (q (w 0x28b40be867f005a 0xf4439587250e46 0x250c4968617070e 0x24ec42188f91046) (w 0xcdc15180b71212 0x176444b40cb8862 0x49433740dd8c0e 0xaf40ed80a50db6)) (q (w 0x1c940be867f005a 0x18bc1c383d10e56 0x210c47c8823125a 0xa8c05b85b10d5e) (w 0x2c40c980dd0196 0xe6430185630ad2 0x35402d847f1546 0x141408480cf0266)))) (q (q (q (w 0x2d8c29884310c0a 0x35c05183fd09fa 0x181c2fd805715fa 0x2a7413184a7011e) (w 0xc3c4e782410786 0xdc4142833706e6 0xaa016c003052e 0x1b8c37d80f31342)) (q (w 0xb8c30282a30596 0x268c00d87190c2e 0x2b2c08581330e0a 0x129c02b802d02c2) (w 0xc3c4e786070bf6 0xa5c1b8833706e6 0xc4434401b8006 0x129c14b8a9d0036))) (q (q (w 0x145c22640038006 0x252c16e83008037 0x1cea016c5fb094e 0x17ec001802d031e) (w 0x129c07784a70036 0x2af432a873a8007 0xc0bb84a70036 0x6c55e89bf0bf6)) (q (w 0xe0018177094e 0x11e423f851d028d 0x6c190800300ae 0x5dc00a402d8946) (w 0xb6251801b005a 0x6c016817707f5 0xb62518abd0946 0xb2047c4990c41))))) (q (q (q (q (w 0x128c00d8019001e 0xecc4cc402d82ee 0x2c618d81268147 0x1b9205bc6530dc9) (w 0x17ec52740cb8cb2 0xac41b640cf91fe 0x3be32988ba81bb 0x9a2078c2a30701)) (q (w 0x42603281058be6 0x4c0068017016d 0x2dc2fd886a816f 0x4c05040b790ce) (w 0x3406540a1839a 0x2b5a065c0170026 0x32c05b41258766 0x10741ce83cc816f))) (q (q (w 0x49e27f8b188197 0x218a0a3c0e31741 0x17ec55d414d8cb6 0x5f6213825c82bf) (w 0x2b5a0c7c0d702c9 0x268c09286eb0006 0x5c0a68857042e 0x2dc3f18013001a)) (q (w 0x4260768108816f 0xa8c37682930de5 0x53651d8ab6824b 0x285a084c4970211) (w 0x64e0eb8109134a 0x268a0ccc40f0a61 0x5c006815f06f2 0x13c4298400d8026)))) (q (q (q (w 0x5e21f80cc8027 0x17cc26c89b50a8d 0x57e134830f08be 0x26da0d2c4a508f1) (w 0x268a0e6c4a70272 0x1745c842118caa 0x87c15382a500b2 0x85e0eb8b5913ee)) (q (w 0x24f2120c64f0dcd 0x17ec120426180e2 0x98e1518b0a8483 0x822108c2410421) (w 0xbbc13042098b32 0x9e628d8b1484c3 0x16d213ec5171629 0x5341de428381b6))) (q (q (w 0xf8a0a6c48b088a 0x75c0884285863a 0x115a06dc0db0682 0x4464c289511306) (w 0xe5a145c1f11499 0xa6415842938546 0x7c41cf82c6852b 0x1240dd42998c3a)) (q (w 0x1c451540498522 0xa9e24e8b36854b 0xb1e072831d057d 0x81a16ec31303d1) (w 0x145c23e4207883e 0x3062fd80c08603 0x11b2183c13308fd 0x4744aa850b05a6))))))))) (q (q (q (q (q (q (q (q (w 0xfcc27f809e85a7 0x3e607c8b06813f 0x9e40d2817d0a69 0xf4a0bec4a50a36) (w 0x2e45be42798746 0x14242428ae6862b 0xc960a1847c8643 0xa5616082950611)) (q (w 0x2582184c4b71659 0x11ea1a7c259146a 0x17c3374107820e 0x12b4529405f80d2) (w 0x2c07f809e86f3 0x16e44f88268813f 0x3fe4a88985070e 0x58a141c0e90505))) (q (q (w 0x2d7c3f8437b8272 0xe0655887a686ff 0x2c1423f83db153d 0xe760128390872f) (w 0x43608681130cdd 0x1ba2089c6510fe9 0x3443142118422 0x244c2228284801b)) (q (w 0xe8e48389451042 0xebe48480011229 0xb321dbc0e51685 0x2a4a1d3c2cb074e) (w 0x50610081411726 0x8044e2825d08fd 0x1162fd8044878b 0xde204ac2530129)))) (q (q (q (w 0xd544d642538a42 0x18e172806286f3 0x64a095c61d0255 0xbbc084419385ca) (w 0x98624b82608213 0x34209dc13b1655 0x186c15940d18546 0x96617282588567)) (q (w 0x3c2172c2df16f1 0x15f415240f185c2 0x4461c38110854b 0xe2214cc57d0531) (w 0x122c1a742ef81ea 0x89e2338226869f 0x2d2119c48b0465 0x2d606680c704f6))) (q (q (w 0xbaa063c0010ead 0x5fc45540cd883e 0x22620bfc5b10b5e 0xb3213dc80101da) (w 0x140a119c2a30466 0x3c10842eb87de 0xa8c17082b8801f 0xf1e18e89648713)) (q (w 0xbf617f82fd0595 0x18a217fc4950c41 0x87c09280250042 0xa8c0f8802913d2) (w 0x11ba010c1d70a72 0x255455b8b6d019a 0x33608e861d12ae 0x187455b820708dd))))) (q (q (q (q (w 0x3ac0ab4125823a 0x66456440eb80ce 0xc7c15c41998a3a 0x4a103c2a30596) (w 0x17fc48540138a32 0x125c03883ce863f 0x277447d82771102 0x1364218842707b2)) (q (w 0x2c541cc85310a6a 0x17f4252862508f2 0x18042ff890b04f6 0x157c10543cd8296) (w 0xf3e23b897b05b6 0x28a21e9c43d0b4d 0x1a844d086d103d6 0x23ea0f5c1510d3e))) (q (q (w 0x7ac02d807107c2 0x104c27f8825034e 0xd4412383d30a6e 0x239c49f893515c2) (w 0x83450a856910d6 0x28d413041eb806a 0x7ac18488fb0212 0x2a4c0a286e7003a)) (q (w 0x8341be83cf08fe 0x146c002851d108a 0x189430088990a2e 0x17f44978a15094a) (w 0xc3c09788cc828b 0x285c15e82ed1166 0x1dbc2fb867f0c52 0x14e443581f915d2)))) (q (q (q (w 0x2baa097c49701da 0xd8a0f5c06d1542 0x14c421485370a2e 0x117c22284d9122e) (w 0x17c13c41f984d2 0x11240658a2102f6 0x17e24b85e9088e 0xd94002809b0169)) (q (w 0xf1412e81431522 0x17c45b891702fa 0x28b419a82510b76 0x1ce439f89551372) (w 0x239c49f808103f2 0x166c49a85390c46 0x251424b80ed125e 0x169447d85fd04ee))) (q (q (w 0x264c2ff890b0ad2 0x574466405f8012 0x1f7c0f581b90366 0x9dc2b4886b00be) (w 0x264c07689450bfa 0x242c2d288fb092e 0x28bc0ab405f8bfe 0x233204dc06d15d6)) (q (w 0x81c0aa83bd06c2 0x1c0c352867f04c6 0x26c3ef81f90e86 0x125c07682e10c36) (w 0x8040a08240816b 0x166c2d2862302fa 0x25d445b4141928a 0x50448b4143888a)))))) (q (q (q (q (q (w 0x2d4459814300be 0x77424b80ed0c46 0x166c49a8945025e 0x15a42d288fb04ee) (w 0x17f449785ff1216 0xf1451e405f9326 0x188c4c78b05108a 0x17e02f810b0b4a)) (q (w 0x125c02f804f122d 0x15a42ff890b127e 0x13a02fc5a511f6 0x24fc05ac9171666) (w 0x17fc48585a50ad2 0x4bc1cb8162825f 0x17c400859b0c46 0x77c22485c8825f))) (q (q (w 0x50605289c10d6e 0xc64128876904a9 0x5042de81db0122 0xd4c14f82fb0fbe) (w 0xc4144865d119a 0x14ec0f381f703ea 0x35c41284790a0a 0x5f40b284d504ba)) (q (w 0x1734151834b003a 0x211404188b30482 0x2a94099813f027a 0x264c43588e7127e) (w 0x188c2b485ff1216 0x14e44a285a511f6 0x17f4497859b126a 0x4bc085805f1002)))) (q (q (q (w 0x24fc2b485a5016a 0x9ea018c5ff1216 0x242c30f89691186 0x17e44080310bfe) (w 0x1892041c0311185 0x245c048c4a50062 0x17f413b84970286 0x20042ff890b11f6)) (q (w 0x17c44080b90106 0x4be252852e816b 0x25541698227156d 0xb843a187390e06) (w 0x111445982690546 0x125c097891700aa 0x24bc4c980b911f6 0xc42ff890b0bfa))) (q (q (w 0x1114243826880ab 0x200425d852e8283 0x17c05a893500aa 0x24444040559102) (w 0x15bc05c88fa80bf 0x2444ec804e8123 0x242c2fe892f127e 0x245c44080310bfe)) (q (w 0x12dc29740b580be 0x1c0421a87388287 0x9ec17083df0282 0x23ec59988c31002) (w 0x187c4b488e7127e 0x111401885fd125e 0x264c15185ff1216 0x22cc0a189170c3a))))) (q (q (q (q (w 0x17c05a8935138a 0x13a02ac88100aa 0x22cc4e289350122 0x20c400811d0916) (w 0x1540858aa7122e 0x17fc497890b0062 0xc6440893f0bfa 0x2dca02ac0ed04d1)) (q (w 0x17d44d3405f8b12 0x109c002408380ca 0x73412981991592 0xa8c4d340918976) (w 0x17f44c9837d04ee 0x1d14369889a816b 0x163c03785fd04ee 0x10fc4a28a8f0fbe))) (q (q (w 0x242c5998031006a 0x50e04888fb0bfe 0x13640378273150d 0x1421d84290fbe) (w 0x189448581430ad2 0xc402388fb0bfe 0x10c404889170976 0x3cc06c82b88287)) (q (w 0xb1444c830f0546 0x15944668443015e 0xc401a886b11f6 0xfcc1fb8091122e) (w 0x4c4858acd104a 0x50c28c853109b2 0x6fc4c940af8976 0xc24547892f126a)))) (q (q (q (w 0xc405784410436 0x1e2406180b2815f 0xcec5bf827f0346 0x2bc45981370c02) (w 0x146456684d30026 0x2be25d814307ee 0x2a3c46687310645 0x4dc127899306fa)) (q (w 0x1427f8031006a 0x14dc0ca85190a3e 0x12ec3128569015e 0x24bc05f89348167) (w 0x2fe018821b0612 0x2ccc3a4810b1509 0x83444c80f3017e 0x24448b86150062))) (q (q (w 0x13e448584d90a0a 0x147c00284ff104a 0x2bc29b81950a32 0x25a405988b30976) (w 0x2d40fd40b38c3e 0x16c1d0894506fa 0x25540b180a708d6 0x1d243a187390216)) (q (w 0xd449f80f312c2 0x136428286150062 0x242c22284ff104a 0x23ec3128569122e) (w 0x1427c80911666 0x14dc0ca85190a3e 0x2d64c984bb015e 0xc240448a750079))))))) (q (q (q (q (q (q (w 0x2cc03b80b50436 0x24405781950a6e 0x10ac0f140778976 0x14dc0b1803d08ee) (w 0x12ec2208089032a 0x1ad201ec3090436 0x91c0528b83065e 0xcdc32e88cd06a2)) (q (w 0x4fc0f3872705ae 0x226441288b304ae 0x7408183950116 0x594373810b01ae) (w 0x239c49f80d502c6 0x1dc422803510d6 0x184c10d892f0976 0xc2449a89450b9a))) (q (q (w 0xc401e8a8f0fbe 0x42c04582648113 0x224008800902c6 0x1dc42284bb006a) (w 0xc2449a821b125e 0x245a004c031128a 0x22c08581290702 0xbac2914089926a)) (q (w 0x12ec0ca853709a2 0x2ec54980f90117 0x1ec37380891166 0x2404283dd07b6) (w 0x86c184892f128a 0x1dc4228031006a 0x2625d86250bfe 0xdf449782770105)))) (q (q (q (w 0x245c59984450bfa 0x17fc4858031006a 0x117203dc00911f6 0x136437a80838be6) (w 0xa8c29b8b590c52 0x22cc4978277087e 0x16542fe837d000a 0x226403d807d0602)) (q (w 0x2340b080d701f6 0xd4106800b0022 0x15a42ff890b0062 0x1600484bb0c4a) (w 0x11fc1dc83f50dcd 0x1425d8625072e 0x22cc2cb8992800b 0x296403d400b908a))) (q (q (w 0x1625d80051326 0xdf4008ca8f0445 0x1d3c05d86d500fe 0x2ccc30a8ad10016) (w 0xc401a89170e4e 0x15a42ff890b00ee 0x2447d84bb0c4a 0x26002810b00b6)) (q (w 0xb2c37f86d10021 0x1fc30b834b0546 0x264c1be86e71166 0x1340048133027e) (w 0xd402d80050216 0x15a403b88450062 0x25fa002c4bb0c4a 0x58c0b2810b01ae))))) (q (q (q (q (w 0x22cc30b834b0546 0x8344c9837d0b2a 0x1dc4228031006a 0x2600284bb0c4a) (w 0x244c9818f00f5 0x41a002c4bb000a 0x211428e8ac90332 0x2608581150602)) (q (w 0x1bfc368837d0549 0x22641518009059a 0x18c48b84a50c02 0x1440080350782) (w 0xc40f8861b0aa6 0x19c3bb80d08013 0xa4166821f0dfe 0x24bc151857103ae))) (q (q (w 0xd430085fd1132 0x7c430d80051002 0x11c564400b8062 0x45448b88450602) (w 0x12dc005810b023a 0x14400800911f6 0x111424582d48013 0x285c1cc89170dda)) (q (w 0xdf448582090762 0x12dc2ff83b51326 0x144008031041a 0x2600489350586) (w 0xc7a005c48f0525 0x17f44c9892f0326 0x2004018800911f6 0xc2c1304009800a)))) (q (q (q (w 0x2922008c445116e 0x42403287430bea 0xa624b80ed03ae 0xc447d80351326) (w 0xc7c49780051002 0xd1c4d340478bfa 0x1c9c3d987ac809b 0x85c19b83570d96)) (q (w 0x17c41878b8306d6 0x7845ac82bf0b7a 0x834473893f1342 0x24d430c81d70b06) (w 0x45c58b4063922e 0x2b1456f40778216 0xddc3ef80770882 0x24d403186cd0e8e))) (q (q (w 0xe3c2b288cd0612 0xd4222848b009a 0x2445980051002 0x160c48b8047096e) (w 0xc7c01881d7128a 0xf3a031c993150e 0x1de23f826d047a 0x242c03b810b0289)) (q (w 0x23341e685ff0c4a 0xc410680630cba 0x2445980051002 0x264a28047096e) (w 0x17fc485860104f5 0x8ea002c009000a 0x196c49140098a12 0x251a023c0050063)))))) (q (q (q (q (q (w 0x8ca031c005018e 0x1de30c811d03e2 0x285a018c0630061 0x1a9433f8157041e) (w 0x3b44a6823b0e9e 0xa8c30e8445023a 0xc6018894480c7 0x1ee3ab8601128d)) (q (w 0x2df401486011119 0x52c261820d0982 0xd6a044c3c1089e 0x83401c40918052) (w 0x205c076888d01ae 0x245201cc8bd01ce 0x2ce17c80af8c02 0x194c48b82f50121))) (q (q (w 0x8345be8090816b 0xd040144091922e 0x24448640bb841a 0x24605d888d1462) (w 0x812057c2ff015d 0x1e8405740bf8bc2 0x17a426c80bf0e52 0xe1c2c4826908be)) (q (w 0x2234518890d092e 0x2ba044c0890176 0x244c2dc85470bce 0x1cfc4c283350f36) (w 0x2441c385890112 0xe2044c0bb111a 0x2cc0444039816a 0xe601c80bb111a)))) (q (q (q (w 0x25a044c1190849 0x25e303809194e2 0xac201cc03911f9 0x194401840af86b2) (w 0x12ac25a80b38002 0x8205ac61f12de 0x24c40df8289167e 0x1664495887d06ba)) (q (w 0x189410d8b290ad2 0x29cc47b88af016a 0x230c328891e8043 0xb6c1aa820b0b32) (w 0x17ec4a2813505b2 0x2d401088f71646 0x2b8419b80a8817f 0x75c15f8a150de2))) (q (q (w 0xf443e83090fb6 0x247c20683150172 0x241c328844509d6 0x59418e80d701fa) (w 0x14541ca80851042 0x4c442089130422 0x2fc0858137027e 0x17f4495893715fa)) (q (w 0x2c8c2fd89450c4e 0x29cc05a802111ee 0x45c23188408043 0xc4485403d8216) (w 0x2d63288085922e 0xecc483848b0745 0x11943fe82a30bfe 0x2b841ab8840817f))))) (q (q (q (q (w 0x17fc4838a15045a 0x208405f88af0612 0xc5401087fd14e6 0xeaa05fc8f70172) (w 0x1ac0eb80ed0916 0x15a44838289007a 0xb042ff87db1256 0x29cc14a8b470c4a)) (q (w 0xc5401087fd001a 0x23dc05c887d096e 0x31e27a89be8187 0x14145348531024e) (w 0x122c0f280631082 0x30c45782190546 0x843fe8a73017e 0x2e443e84b7062a))) (q (q (w 0xf6431240bf91ee 0x12dc54885170a6a 0x133c3ce8a648187 0x60c0b4816702d6) (w 0x26e419a867d03b2 0x2b0437686f30dea 0x189c18e82c7034e 0x13e44a28841120e)) (q (w 0x26fc1fe8abd0332 0x184c29c85710186 0x12dc18a88df126e 0x17f449581d702ee) (w 0x136407280b910fa 0x14dc28b818a8187 0x31a068c1770a62 0x344061882109fe)))) (q (q (q (w 0x244c0bb83091262 0x23dc53984b7017e 0x14a205fc0210ffa 0x47410340c38bf6) (w 0xc82063c2e10c3a 0x30c48f40d1823a 0x35614f822e8187 0x34205fc0bf0185)) (q (w 0xeda068c0ed09be 0x2b9a06cc3c70dde 0x2462073c0ed0916 0x92c13a40f98bfa) (w 0xd2413885d503ea 0x2af40bb89be81f7 0xecc48984a30036 0x250c3ab8657123e))) (q (q (w 0x60207ec0bf11ee 0xb3416582fd04d6 0x41e1d983ea8207 0x16e41c3858100e5) (w 0x243448c88770282 0x129400d407391de 0x42600289228037 0xb5c4c580d30ac5)) (q (w 0x22ca069c2030b36 0x34c45288af0cc2 0x160402741278bf6 0x129428788a11146) (w 0x120c0938525095e 0x22bc2fe88a71156 0x14da027c52f01a6 0x1c9457540d3887e)))))))) (q (q (q (q (q (q (w 0x22bc2fd8a6c824f 0xb040bc82a08253 0xd442ed4135801a 0x4d60068179026a) (w 0x75c39683350f51 0x5063b8863c826f 0x193c0a1c5fb0009 0x20540008816828b)) (q (w 0xc5c049805e82bb 0x4d43ed88c9013a 0x4c402d821100fe 0xcec5838acb02ca) (w 0x674026882101ae 0x6244898445090e 0x2ec1c387fd0976 0x75c5be88f705ce))) (q (q (w 0x17ec002892b0122 0x17fc483830910fa 0x13c2fe81450c02 0x24e061807f8252) (w 0x27640980bb1035 0x132061c65b0125 0x582026c0650be6 0x12b409f813b0552)) (q (w 0x10cc5aa40659032 0x270c23084e707da 0x111424381c908ae 0x26c4032890d00e6) (w 0x4dc146876d0e52 0x247446a83c1070e 0x21dc2dc81d70b06 0x25b459640659232)))) (q (q (q (w 0x1804048806511de 0xb1c275814080cb 0xa5440c4073863a 0x1b341bb87d300e6) (w 0x74c1a081e10dee 0x16e445f80650fea 0x75c2c1800d0cc6 0x21dc48c86010122)) (q (w 0x1ce2fd892280cb 0x17fc47f406580ca 0x17f4049812900ca 0x13e027807f0186) (w 0x1ca032c6530211 0x192039c8bf0ca6 0x2ec3f940658bf6 0x27e203fc90f11da))) (q (q (w 0xafc19a86f50106 0x75c18e80f30f52 0x2ec419408389d6 0x2ee41d80939052) (w 0xe1c2c481d70099 0x139c26d80cc809b 0x2c1a7869d03a2 0xc42228afd04c2)) (q (w 0x3b408e848b0002 0x7fc14b82288017 0x2d64581828c8187 0x123c12c40cd83ae) (w 0x16e418e89ea8253 0x10e02181248263 0x1fc42cd88c3019d 0x17ec05a40cf8bfe))))) (q (q (q (q (w 0x4d6067844f016b 0x1ff42cd88c3123d 0x113c2fd80850c9e 0x422067c135019e) (w 0x44c40041358bf6 0x295c06785fb025e 0x106a067c59b019e 0x7a452841139186)) (q (w 0x59405880bd00b6 0x38c07a86d50cfe 0x1cb4066876f01ae 0x244151835d03ae) (w 0x247c1c385b90c02 0x246448e887711de 0x13c16183b115fa 0x2d1402f41378bfa))) (q (q (w 0x5945c0805b061e 0x1dbc06b86d50cfe 0x4ee0eb828d019a 0x2f408f80f503d1) (w 0x27bc1658b590162 0xa8c57e87030cfe 0x4f4108411f83ae 0xf441cc830708fe)) (q (w 0xd2c037811f0e56 0x10c421f87db0c2e 0x26fc27f809f16c6 0x24dc4108841159e) (w 0x2a941c380830276 0x13c30080910546 0x193c07e406f835e 0x2a542fe899b00de)))) (q (q (q (w 0x44c2b4813716fa 0x51c02c406f819e 0x7a452889f700c2 0x1b5433f80b1017a) (w 0xfa407180f50ede 0xa8c57e85b9019a 0x1ff42c481d7070e 0x17f404887ef0fee)) (q (w 0x1fd401a86010612 0x13c03787f90fca 0x12943fa4059819e 0x44202cc059095a) (w 0x1b34187819109b2 0x23402f82e5005e 0xf04148832b0512 0x16c02680d703ae))) (q (q (w 0xbc2cb8840805f 0xe8c06b8acb02ca 0x21f450f8487009a 0xa8c00689130ffa) (w 0x2df42278633009e 0x29cc05f853d019e 0xbe20d80590c9e 0x106c01784bb1569)) (q (w 0x193c10c402f815a 0xbe09a802f00b3 0x186017806509dd 0x19403085fb1199) (w 0xc6c16e402f805e 0x1944017406195fa 0xbe01785fb0cd2 0x1be2fd85ff0109)))))) (q (q (q (q (w 0x20da041c661017d 0x54007408d823a 0x563278108801f 0x13d4007409f923e) (w 0x243a056c4ff06d2 0x6400740398072 0x34c567807d001f 0x151c19a85f88033)) (q (w 0x21f42c088788163 0x126c47540bd85ce 0x12a447d40cd8926 0x12844764085810a) (w 0x12a447e40cf8966 0x23ea067c0cf11d6 0x21da042c0850966 0xa443e40e38052))) (q (q (w 0x144c5ac40f59256 0x47e4ac82608227 0x38e48c80e311dd 0x47e08a811f07ad) (w 0x2d641358041172d 0x1a9433f826302ae 0xc6c189874f0e06 0x122c0a684711486)) (q (w 0x187408e80ed088a 0x243448e891911fe 0x22f209ac2e10546 0x4de48686650106) (w 0x49209dc43d001d 0x24744d38459080a 0x344222812b0996 0x3b417082a300c6)))) (q (q (w 0x26c4376895512ae 0x154c09b8a170dea 0x12dc241802f009e 0x17ec59680850952) (w 0x18e53981d70782 0x152c2a485bf0739 0x199c1668715042a 0x1740338957066a)) (w 0x2d6408986ed0de6 0x75c17082a315fa 0xbb 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,1139534415212847257),(2,138555177050236),(3,1805979735667294212),(4,1967611635298288352929357595197462),(5,2150150845246279864783691900592153),(6,163),(7,14631420108),(8,2089306092920309132497576909807638),(9,1013430327178862751),(10,138555176132704),(11,8301958167859664355464),(12,8302025743849005228177),(13,1139547610023682263),(16,1121502420355907656),(20,30528513220555479965835289),(21,11363739317949035880468),(22,9335065929424383320257),(23,16711999512),(24,138546787311701),(25,574473093641755076055350427813),(26,15099961385),(28,68916667879307815548166169),(29,419245489656327940694835022079388746301444),(30,7121267432762185555991),(33,31240779576293733303393209562972192542396977979401),(34,16980295800),(35,138555176222833),(36,869287647687991453),(38,250090487439953623464771133460),(39,16711999542),(41,118758464233607),(42,841829755338013664344149499929),(43,139103321989303),(44,16711131220),(46,93546884490074140010898912315486496371588266568351762),(47,732891031327367257607949852680),(48,2535563662182935433296210846433284),(49,9187518990728976572457),(50,16710893633),(55,16711860348),(57,136904231616608),(58,869295344739172509),(59,1182079708474409180565062106234448201705005076),(61,16912916604),(62,1013428677844263057),(63,564565342824865011926733070377),(65,1121502418476736584),(66,1135044009858662472),(68,693273021061321342364328034311),(69,5111783782269758580875526669566105),(70,963857185367072791),(71,113643491687322916472946713),(72,1474612),(73,495226796428201961972371275801),(74,1207024624592855044),(75,2072628),(76,119688268305299409180672066),(77,18777455028960228797934669954281537553),(78,564561109960881122918252380185),(79,138555177042016),(80,1044962121505898659),(81,136347495702615),(82,389300641935207681905832873525591345864708),(83,103366958029716727928602697),(84,38365811920806453636391324482660539411576364630033),(85,32702415023542671729326757736682542253991788879876),(86,123709890871453),(87,7121303503895436451997),(88,2474746158139609648746204091678770),(89,6510272597),(90,136903560691809),(91,1335320),(92,136904298799273),(93,564561110403931761053071032345),(94,1026930677478400073),(95,136902150586440),(96,16979525732),(97,8560329687829772050596),(99,767615918765881152743504289812),(100,106115154436246),(101,59489605733910268203474826212166672452),(102,954873078675611673),(103,1121515609998917704),(104,37782510923167361879416857),(105,1013430876934611089),(106,8560158537849054044296),(108,2535519094830290084594336279961608),(109,3407694903900994281742657531355155),(110,869299193365414045),(111,1013431976714690705),(112,31133566511758590756855830),(113,4624944047222670226155650475794457),(115,28413151353713248545480726),(117,693273021504043192436775895045),(119,116561118470228),(120,26296424243129542303227924),(122,564551436931010738394537304089),(123,864777999537676313),(124,136904230862944),(125,70622499146270254552027594074687422511),(126,12952928328),(127,8458074323888559693647280920403988),(128,465525886129805328843568571209341848305668),(129,3456784305434502404136173582022734745482526742),(130,102762421355451116505604116),(131,16980295801),(132,138555176222816),(134,14647012049144898576388),(136,1032473428561973812063675949092),(137,16783288437494988754339424820468547592),(143,25692367139172750872272921),(144,307041169819187842248950194204),(147,1030000268677159626225790165009),(148,84628017435285879810891796),(149,93694961005834405560000519),(150,981897982156013608),(151,1121523315909517481),(152,63145550647121569770728624058783793181),(154,310374741356738435863848851668978746433561),(155,9187487472680021180488),(157,1013429776953229513),(161,16711950460),(162,16711950449),(164,139096274837577),(172,17281748995341499385625023305551626248),(174,1139528367697264668),(175,484618587816944382677111784211198048182292),(183,1785067471473855432441669295087623),(184,1139534415212945609),(189,32039670540121858879045636),(191,15385404311569913700434),(198,6896781864114308599323804630949908),(202,1121520017173250201),(203,16711860310),(204,1013428677844246687),(205,16711024740),(210,1121520017173307590),(213,13208364209366677250121),(215,1040455223477985487),(216,11437445230550093045801),(218,693273020766173422891324063764),(221,7121289982101438062749),(224,51509734935509093791522631834990166022),(225,28317776298905680239081928889019472716925268705284),(226,10847144907794660253702),(227,12214804534),(229,14647106643980540108804),(239,1823994134176776196),(240,1032474637598514405937420509204),(242,26599578147827425648984095),(249,139102448812116),(254,1785000614852978234564148115701768),(261,1035923583082487942),(264,9798992004),(265,15436062822),(268,16711024724),(270,99139628564472732379062342),(277,1032472521277227706945060118553),(280,1067476821644902605),(283,810733705034899477),(284,31435871735624144177979454),(285,1906764406487333341657515841339414),(287,105015575683230),(289,20106967018098210080453778412495118356),(290,1117002664724045849),(292,14905446628856175190060),(295,106115154305177),(296,107598382910852910686052425),(302,1035941177416278150),(303,1067478469704163518),(304,84627943648308485461057558),(305,93696104730988573517619222),(307,9298280519416314241093),(311,126457259827241),(318,1013430327178879111),(320,11363464597822077575188),(321,14499438108649850052614),(322,309511609325692409056575504413),(323,127558852329543),(325,767558491468895913001538101270),(327,869299742987010207),(328,869291495978688669),(332,2089306092919866334079714331009046),(334,869296994543485073),(339,113643491687322915667615769),(342,1572985),(344,869298643609600157),(345,844306542664283893086447656998),(346,841827035254919523731119710245),(352,869295345208934557),(354,869298093048455313),(356,139104127385772),(359,819741999438700567),(371,125357748199465),(375,1785062519713698290919470186962949),(376,869291496649801887),(377,2454463747326441646688199405412374),(379,130307430383788),(384,1013430327178879126),(386,1270082716897075218),(390,93090424327065744601137181),(399,138555176222804),(402,999917878961954975),(404,819742001116930071),(406,93091014622876103441031209),(410,3481957),(412,76473708544973502925439006),(414,11437373174605322559513),(415,2031713),(418,26599578080273431238451231),(424,869299743725289634),(430,92362802389045),(434,1013429776952729733),(435,119687567058781688916320283),(442,1022593784606455670780904267849),(443,732894659248524227467590967313),(444,869295345141883030),(445,972895727683575944),(447,9150539907249797234761),(450,107599010100150317097787465),(452,11363464595622852763668),(453,2454463747326441660198998019047432),(454,16980295765),(456,11953868503918762827780),(457,869291496784019613),(461,15033958496),(465,5111697122535859417770248324423730),(466,14228070484),(467,51513548157273642612160143723340152838),(470,2072790),(471,1139547059529613432),(475,693273020434118518765669982216),(477,869298093518241951),(478,11363577188362450542617),(479,103366958002694579468787734),(481,1139516819939541151),(483,93091900048575593386844185),(485,123159530414164),(490,309521886043722871594081992733),(491,1396146124611641369),(495,583944149899419076058556067327289436848148),(498,972870438513459335),(504,26599504225741491178561561),(506,118757524684933),(508,986377388634980484),(513,1835129),(516,107598235323386772811522116),(517,900803496478711893),(524,16913072200),(525,15033409632),(528,16913268832),(532,123709823844559),(534,13872496536165005320245),(535,139102583947348),(582,841829755743855546414513037332),(606,419245489656327940694835022077740082954246),(613,12544213862120780636180),(615,33551491928950896100589612),(618,972870438781919365),(630,109964048703560),(643,65803925462006429270951222267762720800),(659,1572989),(663,136904701575337),(682,126456051982423),(709,125357748330601),(715,26599578147827425649008671),(718,2454463747326441678224943078383636),(730,1769950938648330244),(750,139101643677801),(757,1572961),(819,1751936540138848260),(823,1787965337157812228),(827,9924825742699498405954),(828,15385134061506068627506),(829,1603340298196131908),(830,3514653),(831,3547445),(832,12581228962302216781874),(838,15532708014095745040434),(840,15938536383717355175986),(841,13422796872),(842,15790962431127678763058),(849,3514649),(850,3547417),(853,3416349),(856,3547421),(868,252559716987521837668862312452),(874,3547433),(876,1026940575633997924),(879,14228103252),(887,2531609),(894,3449143),(897,3547447),(916,3514697),(926,15385071003414905503780),(934,10604224542),(939,2064505),(942,3514721),(949,10201538584),(970,29319587378422851043532808),(978,14647012062339038109700),(979,8486475169636828758163),(983,63140865368410444705342629295335899156),(992,7121280982050014674960),(1021,1139534415481462938),(1070,981897982156210240),(1076,972870438513442949),(1110,56494340006368608151984496294695583748),(1121,136904768757913),(1154,981901280825409620),(1192,3416421),(1194,3383639),(1195,3383607),(1197,13134568226422474448964),(1200,12544200349122673844244),(1201,693272114071808711919443034120),(1205,8006751685094735937600),(1206,1121515614495309896),(1212,15237560108916392214578),(1216,136903694819497),(1218,3416405),(1219,11363739315200122454036),(1220,107598235323386772274618404),(1223,1121520016703086742),(1229,15301845092),(1230,3088693),(1232,3416373),(1240,3514709),(1244,3383655),(1246,16643981377),(1252,703187724824897537175839735820),(1257,3121509),(1270,28317776302989068642133190450579977017154502541316),(1271,93696104730989123407880230),(1273,3514711),(1277,8412616123095850721344),(1287,1026930674592751688),(1291,11363577185613537116185),(1292,7674714822309720457352),(1293,1026930671908069381),(1295,125351372595241),(1296,14610298737421724516418),(1297,2064481),(1300,93090424309049696622772249),(1302,3481929),(1305,756683907134595081),(1308,2039905),(1311,84931392655893696445202454),(1328,124523196739434889154707524),(1335,1376296),(1337,2039860),(1340,12214837302),(1342,102763306745121808962527252),(1344,102763306749625409193877529),(1345,16644022392),(1348,138555109081201),(1349,114852565098902885036040252),(1350,125732122559049518329397256),(1352,1013430327178879174),(1365,119687567270473414545522717),(1367,31133234447846165530722324),(1370,10201571352),(1380,1013428677844271263),(1383,1013430327178879133),(1385,841825826218405936610255470601),(1397,812122821762932697843544301585),(1405,1139540463197888669),(1406,67),(1411,1121520012542263444),(1416,126035018231857714196570165),(1417,8486502191785355886792),(1430,136904701575369),(1434,8744783632612264747156),(1445,15906668685),(1452,93091014604860055328464916),(1454,7822320299543273734169),(1455,1117009261793714201),(1456,954848886466486293),(1460,93090424349583742737989661),(1462,11437373172956055117849),(1463,12617969311018800898073),(1483,262474118076930293647676858374),(1489,693273021577830168731614085127),(1496,8302030241949530955840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687892 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x25aa092c4e31515 0x17042dc8249017e 0x1c5409283910a9a 0xb340ef866700c2) (w 0xcd43d88b6d0256 0x1bb4379867f12ae 0xb841518afd0c3e 0x240c25b88ff03ae)) (q (w 0x17407485ef0966 0x187408e85f30896 0x17ec0428063019e 0x13c1e08b2d0906) (w 0x1cf2092c02f14e6 0x2fc37d85b90b06 0xc5c030896b059a 0x1740748125056e))) (q (q (w 0xa8c30f85f30896 0x17ec042848305c2 0x12cc4818a7303ae 0x18c067811d0c3a) (w 0x13c01783c1165a 0xb84151800880bb 0x12cc47f8a730906 0x18c067811d096e)) (q (w 0x13c01783c1165a 0x2554080400980ba 0x1874030832d0dda 0x19c089406183de) (w 0x20c4b5406781d2 0x19c03080db037a 0x240c08e805d0012 0x83403180cf11fe)))) (q (q (q (w 0xb8415185530c3e 0x12dc241802f009e 0x17ec59680850966 0x11c2004ca730782) (w 0x2cb42418599050e 0xbc08e861d03ce 0xc4c5cb405d809e 0xa0c15d838903b6)) (q (w 0x2db41d3826b0d8a 0x1743a787030cfe 0xb841518afd0aa6 0xf042fd8b2d010a) (w 0x47430e800914e6 0x4d2004c04f005e 0x12dc01785530ca2 0x2cb404284a90966))) (q (q (w 0x14f453983c10bf6 0x5fc3a34061809e 0x184025805d0012 0xabc02782c30c3a) (w 0x12dc09b400994e6 0x17ec59680850952 0x139c021404b8782 0x1164265817f02ae)) (q (w 0xb8415782c301da 0x10e4c2811d0c3a 0x27cc021850911fd 0x8ec37d87010d46) (w 0x4740308009059a 0xa8c2a9804b0c3a 0xbc0278a7305c2 0x21425984b70906))))) (q (q (q (q (w 0x261e085fb165a 0x2402584450795 0x2cb404284b3096e 0x23fa004c3c10bf6) (w 0x12a425984b7016a 0x34407c4043965a 0x12dc017804f0086 0xf042fd8b2d010a)) (q (w 0x26025800914e6 0x25403680bf1171 0xc1431e86610cca 0x1c33386a90d0a) (w 0x4540878119003e 0x56c0aa89c90306 0x19fc351867d0f62 0xf1c18e84e50dea))) (q (q (w 0x13c17082a315fa 0x6dc53980e50012 0x1e942834007805e 0x117c03483c90706) (w 0x26c43ae815b02aa 0x29cc1708afd0d46 0x2447d802f009e 0x35200fc5fb127e)) (q (w 0x1b444087df0b36 0x23ec017805b00e2 0x1e52021c5fb0012 0x23340e7804304ce) (w 0x7c37a8b69142e 0x334003890b09c2 0x13c17082a3036e 0xbc07280090bf6)))) (q (q (q (w 0x1f4482400794e6 0x1f3c25283010332 0x7e47f88fd106a 0x1fc071898f0175) (w 0xc0c4f781c5041a 0x2540c2816d046a 0x16d434386a70d8a 0xf542fe8a1b0f4a)) (q (w 0x117c2f485ef088e 0x46400f84eb050a 0x55c0858115021e 0x52c57e855301b2) (w 0x255c18e80e50012 0x26c433e86a30dda 0x1c08483c70dea 0x29cc17082a30bf6))) (q (q (w 0x27ba00fc02f009e 0x8d4181806b0d92 0x1a1c353816d012a 0x53c3d28183030e) (w 0x39457e81150232 0x19f43768957063a 0xb8415183c70dea 0x23c42dc80be8087)) (q (w 0x10413586c900e2 0x6d4166826313f6 0x941ea85fd0086 0x17a42f784470892) (w 0x154c275828508be 0x255c072800915fa 0x1bd44d886a30dda 0x29cc17082a3078e)))))) (q (q (q (q (q (w 0x21ca020c02f009e 0x23f44758071025e 0x2400f804111fe 0xbc2fd80070212) (w 0x1c40978b5c803f 0x2447f88fd11d6 0x198c47b4041805e 0x75c09840438012)) (q (w 0x2fc2fe88f105ce 0x21c402188b90097 0x125c47688ef025e 0xcd4004804109d6) (w 0xf1c33f87b10de6 0xa8c2fd80070212 0xbc0278a7305c2 0x12c4384041803e))) (q (q (w 0x244b1812f1172 0x1bd435186f3066a 0xa8c1e3867f0f62 0xbc0278a7305c2) (w 0x263c419404389d6 0x23bc021810b022a 0x424004849711da 0xbc02785fb000e)) (q (w 0x20d2021c041003e 0xbc0858115131e 0x1364098404b809e 0x240450f81d7120e) (w 0x14742fe88730a62 0x5440d388350a5e 0x23fc47e88eb0096 0x7c24180410086)))) (q (q (q (w 0x19fc19a86a30f62 0x4241e386f30dea 0x13c17082a3000e 0xbc07280090bf6) (w 0x30a003c5ff14e6 0x8f40ff82970066 0x1f40568018803f 0x78436683770f9a)) (q (w 0xb9c50788f103ae 0x129429785fd10e2 0xb844778813017e 0x24017804f14e6) (w 0x1b6200cc5fb0212 0x664564847b084e 0x42c08a883b0a3a 0x6641eb883a8067))) (q (q (w 0x1a744ab81af0db2 0xb84014803304c2 0x2b3c0178a73009e 0x2f40ac4033894a) (w 0x1f0c2188115035a 0x34c29b80931466 0x125c17084ff0332 0x4b2020c879070e)) (q (w 0x2b3c0198041035e 0xbc5398009009e 0x2744034033894a 0x13c17080e30066) (w 0xbc07680190012 0xa7c1b9403394e6 0x1f4c0d683f08083 0xac40dd88390082))))) (q (q (q (q (w 0x4bc006801f1032 0x13c15780330b36 0x29cc0768019092e 0x208200cc5fd005e) (w 0x6402c40338c9e 0x203200cc5fb0212 0x34c07b40418ca6 0x145c417885d07e2)) (q (w 0x125c2988bb10a3a 0x194c45c88bb1762 0x29cc017804f035e 0x42402084a50012) (w 0x1cc2ff80190bf6 0x660038a390032 0x244c04685810135 0xac414f81bb0fa2))) (q (q (w 0x21d42cd801f0726 0xabc4878039070e 0x205c42a804f05c2 0x125c53980ed000e) (w 0x23b401785ff11fa 0x1e2fe80090032 0x22f42fd8653122d 0xe22003c019000e)) (q (w 0x6617081550dde 0xabc00f82b10775 0x11a00fc59b14e6 0x1ba01cc5fb0c9e) (w 0x11c2020c00708ca 0x1d1c4d8815715a6 0x1a4433c86950d4a 0x17fc48180ed088a)))) (q (q (q (w 0x187417082a30b5e 0x123c539804f023a 0x862021c02f000e 0x13c53982e10016) (w 0x189c0218007005e 0xe8a005c0390082 0xa8c2fe85ff003e 0xbc0278a7305c2)) (q (w 0x2405080390bf6 0x21f4293800708ca 0x123c02080390016 0x862005c02f000e) (w 0x166c2c9801f81ea 0xbc53982e10016 0x13b2005c039009e 0xe4004800b017e))) (q (q (w 0x122c0f2400b8082 0x20ba025c83311d6 0xf7c0f28701067a 0xb841518afd01da) (w 0x3bc247811d0c3a 0x192c2e5856080b3 0xd1438183990f7a 0x20d41eb834b0a2a)) (q (w 0x12c313848f0c3a 0x17fc15182e10012 0x29cc00380410016 0x31a02ec04f005e) (w 0x3b41ef87010dea 0x12c021805900ba 0xb841518afd0bfe 0x1c08e861d0012))))))) (q (q (q (q (q (q (w 0x189c539804f005e 0x23da003c00b0082 0x1c2cd8593003e 0xbc0048a7305c2) (w 0x1a4a003c039009e 0x243a004c0050172 0x22005c83b0a3a 0x17ec20c40098bf6)) (q (w 0x17ec2938004803f 0x18942fe85a6805f 0x29f40184039800e 0x13fc06940418002) (w 0x12e164863e8087 0x28a2027c6110485 0x19fc2fa85f3091a 0x3b43cd89850f46))) (q (q (w 0x176157823680b3 0x242030c2af02fd 0x17dc514406380f6 0x8e012802308b6) (w 0xc32012c0871431 0x32406e40678546 0x1ae0e882be80d3 0x702037c06d076d)) (q (w 0x89410540738686 0x14e0b182db00a6 0x2a0203dc4390275 0x1eba03ec48b088a) (w 0x232203fc95b13a6 0x4018408381fa 0x26844c2818c8003 0xfdc28184288063)))) (q (q (q (w 0x11448b408587de 0x152043c9130c9e 0xcfc490405582f6 0xb3c04688a28123) (w 0x24e0518914811b 0x12f200cc11d0031 0x9f412e409b83da 0x204ec4a51522)) (q (w 0xfdc04e40a18ca6 0xad4088409d800e 0x18ec22f40a3930a 0xb1430187d4815b) (w 0xac3e082f0816b 0x2d418783270662 0x26744c3402b80ae 0x1c0c08140b5885a))) (q (q (w 0x13c2ce87a3034e 0x454174842d016a 0x17ec3ff404f8546 0xb60b8802c8173) (w 0x17ec1d740bb820e 0xb6302802d0176 0x2ee3b58003020d 0x1f8402e815f00cd)) (q (w 0x35c082405d870e 0x2e205ecb350a8e 0xc02240bf8176 0x37a022c0bb017e) (w 0x6b441187dd0a02 0xce205dc3f1034e 0x24240148a6f10ce 0xb447c80c10c0a))))) (q (q (q (q (w 0x146c05d804505c2 0xb41d78909048a 0x2ee2fd80450c0a 0x181441a88530785) (w 0xa241488b60817f 0x29bc038805f16b2 0xb841518835017e 0x19fc36a860510a6)) (q (w 0x18442c282a70f46 0x1c0c1eb80450176 0x18442c282a70f46 0x18140f980bb008a) (w 0x19ec204805480bf 0xe1c02c81dd0146 0x1563cd8951130a 0x154051c6551255))) (q (q (w 0x2d43d186a50112 0xb84151808f0b3a 0x180c076849d0c22 0x2ec02f8417008a) (w 0x2ec01686030b16 0x4842648b1080ab 0x774456854708a2 0x4642db88f100b2)) (q (w 0x204c0818afb0c06 0xa8c2ce84170a4a 0x26143d18703016a 0xb84047879b12a2) (w 0x2ec30888f50932 0x11430288eb01da 0xb402a863306be 0x6cc16287cc80bf)))) (q (q (q (w 0xa8c2ce830f10a2 0x23d424c804f1066 0xd7c02280ed0c22 0x2ec30288eb0c66) (w 0x22602f8055005a 0x1e940e18aab1159 0xbcc01f8023021e 0x17c18880890716)) (q (w 0x934381867f130a 0x167405a87a30f36 0x105c1518afd011e 0x126447a861105c2) (w 0x15447580ed0176 0x17740228605005a 0x20a011c02d0176 0x17ec47c835f0caa))) (q (q (w 0xb42ee403f805a 0x1140a4803e808b 0x187c24a837e807f 0x11420588ea808b) (w 0xe1c02c8546808b 0x1e6c4a888331076 0x24245af83f080ab 0x5c17b405f91f2)) (q (w 0x16c11f86031696 0x2bec199815706de 0x1f7441186a3053e 0x6b40d38a6f0e02) (w 0x45402f811f07ae 0x24244218b5f01da 0xb8401682c311f2 0x3a00bc5fb0c0a)))))) (q (q (q (q (q (w 0x6e252801b0332 0x314028808107f1 0x97c0cf81a10902 0x340ba829d1696) (w 0xf0c537405182e6 0x34301892d0052 0x242401688f905c2 0x5c011801b0c0a)) (q (w 0x19c3f040178172 0x17200dc30f0666 0xa63fb8387017a 0x13f431f85b70b8a) (w 0x1fbc3cd8951130a 0x1e8c33f87f10036 0xb430280450c42 0x176171803f0c22))) (q (q (w 0x12c2db85c70051 0x17400784f30c7e 0x8c3f787f10036 0x25444c287a30cfe) (w 0x181402286210f36 0xfc30882e3005a 0x151c2e280a28037 0x117c26c863f0b6e)) (q (w 0x1e8c33f83bd061e 0x2614076845b0be6 0xb8c310879b12a2 0x20ea014c03f0c22) (w 0x24ac0278aeb0056 0xa402585c7124e 0x17cc31f85b70a8e 0x18cc22f845b09b2)))) (q (q (q (w 0x25444c2800d06be 0xc3c3d087290f36 0x6c076867f077a 0x181402286210f46) (w 0xfc30882e3005a 0x96c1b94029802e 0x3c279863f0096 0x6c1de830f0046)) (q (w 0x11431087a30cfe 0x1844171802d0c0a 0x14ca015c017007e 0x171420883d70016) (w 0x119401584fd0c7e 0x6c1de830f0e06 0x11431087a30cfe 0x1844171802d0c0a))) (q (q (w 0x18fa005c017007e 0x110a015c4fd0462 0x1fec31f853300a2 0x1474015800f09e6) (w 0xe1c47a804e8057 0x1e6c4a8854700aa 0x188402c853d01da 0x20ca025c2e30c22)) (q (w 0x16ac2a2804f0052 0x2d64537802b0096 0xef4187800b0a7a 0xd7c31980ed142e) (w 0x1e8c33f80230546 0xb430280450c42 0x6c01f861105c6 0x181400b83a5002e))))) (q (q (q (q (w 0x2c217838d0017 0xc1d6400b8c0a 0x942005c0970016 0x193454140178ade) (w 0x6e04b806314e6 0x8e1fa80790421 0xa8c537835d0531 0xe1c1ba8a608053)) (q (w 0x17f421885151036 0x121c127808b1006 0x2074409880b073e 0x15a4232844f000e) (w 0x1d401c402b9186 0x52c05b802b14f2 0x82015c4bb0c66 0xac1e0802d8c9e))) (q (q (w 0xae32886330842 0x6542b4821d02c5 0x6ac07c88c30976 0x29c08585050c8a) (w 0x121c222839f155e 0x25544dc8a2d1262 0x8402087390e7e 0x6c07980070c9e)) (q (w 0x86328802b09d6 0x3841c386370161 0x193c49583290a72 0x6c15182c3088a) (w 0x15a431380210c3a 0x14e4340402b9186 0x208449580f30082 0xac024864f088a)))) (q (q (q (w 0x6c151814b016e 0x168401086270c3a 0x108400382131186 0x23ba015c0b30c66) (w 0xac4b680091302 0x2cc20d40098166 0xaec03981b08057 0x1b2c4d0806112ae)) (q (w 0x35c02d82210d9a 0x42c0918b0702c6 0xb0c57e81f10052 0x230c2b484bb0c3a) (w 0xa8c1ae844502de 0x84c01fca6f0036 0x1c05b82910512 0x24010802b0296))) (q (q (w 0xacc04c89608083 0xdc406b83370472 0x42c0e58289160e 0x7c4014839f007e) (w 0x2bf440e881f0053 0x230c2b48285000e 0xa8c53782ef0056 0x1114010800906ba)) (q (w 0x20fc014403f8036 0xbbc01f8041107a 0x29bc222800715fa 0xa8c004835d03ca) (w 0x230c2b480210036 0xb2004c02d0056 0xe2004c009090e 0x21c2568021841a)))))))) (q (q (q (q (q (q (w 0xb41e0861f0012 0xdec3d380228053 0x8e25680070272 0x12b400381330f4d) (w 0xe609e83e48057 0x60a012c3650049 0x7d40fb866f06ce 0x1ad416884490d56)) (q (w 0x6a405286fd0d1a 0x170401287db0152 0x3c03f850507fa 0xdc18e84eb1626) (w 0x42c410808501ae 0x741fa84d510d2 0x14e42b780390422 0x247c4988937013a))) (q (q (w 0x18cc227800715fa 0xe1c0158627095a 0xd2c30b801b0546 0x29bc01186510e9a) (w 0x21c01683c10052 0x6e327861f0012 0x194448f80531185 0x193c457813f06f2)) (q (w 0x1c0148a6f0036 0x187c0048087095a 0x2492004c64f0336 0x11a00dc0070bfa) (w 0x17ec4a280090bf6 0x17ec18f40098012 0x24483401d8012 0x24327801c8013)))) (q (q (q (w 0x1f400040098bfe 0x462478010803b 0x1da011c61301f5 0xa6c537402585be) (w 0xae14b8a6e8053 0x29ba016c29f14dd 0x2b411540378b4a 0x26140768387002e)) (q (w 0xdc312403992a2 0xfe1898280806f 0x46c1d48a3f1745 0x76c2a440418c32) (w 0x15c0e340458b82 0x11e20182ad0016 0x5ac01386770129 0x1d5a013c183030e))) (q (q (w 0x147c0074047808e 0xac06e40498026 0x11244bc402b86e2 0x197c032404b8556) (w 0x10ec21f800e809f 0x13e02789bc80a3 0x22ec45f84df1199 0x17ec51c809e80a7)) (q (w 0x16618d806a80ab 0x24201bc4a9006d 0x15c458405580aa 0x232c005ca890016) (w 0x15e4a18055009e 0xe1c2b780391519 0x14b42138b128073 0x16e2528007034a))))) (q (q (q (q (w 0xce36f84eb0065 0x1f5c07f8387024d 0x125c00389310036 0xe403687da8037) (w 0xe624b899b0c9e 0x34160802906a1 0xe41708a7880bb 0x10642fe80ed0036)) (q (w 0x10c436f805d156a 0xcc021802b0a6e 0x15a402d851b001e 0xdc3128005013a) (w 0x15c25285fb0bfe 0x3e00684d900aa 0x6e02a814300ad 0xca007c00f0a4e))) (q (q (w 0x15c2fd80050bfe 0x1ec010400580aa 0x12940028537159e 0x15400784d900ae) (w 0x250c0018a88800b 0x1402788cb0122 0x3e00485ea8007 0x242ff85fb00a5)) (q (w 0xce02780050006 0xcc017c009005d 0xc92001c0050006 0x3414740058a3a) (w 0xde00682908067 0x1a201cc00d015d 0x340154043801a 0xa4019836c801b)))) (q (q (q (w 0x17ec02b4029806e 0x1084019ca230057 0xde0158057094a 0x32027c5ff00ad) (w 0xac00a405380ba 0x27b200ac0570066 0xb840258023007e 0x3b431386130546)) (q (w 0x4340a940239372 0x9c0b5806d1442 0x208418e81a70306 0x237c00280531082) (w 0x8c4578527126e 0x5c022838503ba 0x28b419a80cb1312 0x1a9433f86b11372))) (q (q (w 0x1d0c39c873f0e06 0x15bc29c838708be 0x3b424b85fd1256 0x237c49b89070c26) (w 0x543fe8931123e 0x42401b80070006 0x13c02b80330056 0x82001c057003e)) (q (w 0xe02b8003006e 0x241cd8057001e 0x15c01780570006 0x5404140038006) (w 0x20a001c0030782 0xa002c3c10c9e 0xe019805700ca 0xe4006400f8126)))))) (q (q (q (q (q (w 0x2c490400d8052 0x19744658943001e 0x26e4055400b9286 0x1a742fa81d503a2) (w 0x6cc03780d903fa 0xc74072857d00e2 0x19fc04d8558801f 0xc43a185f50ee6)) (q (w 0xc74275801d050a 0x6000844501da 0x192c31c834d0075 0x3ac02c803f099e) (w 0x27cc352867f0f76 0x2dbc27384db0e9e 0x45c313851501ce 0x5607684450082))) (q (q (w 0x26844aa83bf0571 0x5e0ab869f0d3a 0x108200ec5fb0015 0x65a00ec01d1446) (w 0x7200fc00b0006 0x23ca010c00b0286 0x255c351828b0252 0x4741c486ed0dea)) (q (w 0x14dc27c80488047 0x12bc00980510a6a 0x2343e380011142 0xe7c00b800f0236) (w 0x227c454848f00e2 0xd413780231156 0x155457e80e50006 0xc740058007003e)))) (q (q (q (w 0xdc401687da8003 0x3c400c83370366 0x20c45788c9091e 0x8418e80010c9e) (w 0x600e801f01ca 0x2aba007c1450015 0x17fc48384eb007a 0x3c49880831192)) (q (w 0x39400f80010286 0x600e800b000e 0x1ff2007c00f0039 0x3c004c8c90012) (w 0x82000c00b0002 0x1400080138ca6 0x572000c0130042 0x193c41240058c0a))) (q (q (w 0x44108003000a 0x162ff800a8003 0x22bc42082e10b2d 0x362458053001a) (w 0x42c42083570085 0x940088015115e 0x237c0068035009a 0x1c4988619126e)) (q (w 0x2324041848b01da 0x244c00289070ca6 0x8400e800f0006 0x22000c00b0002) (w 0x1448380010142 0x2c00780031226 0x250a000ca73008e 0x11c00d4003808e))))) (q (w 0x60008002800b 0x864f0009 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h63 h64 h80 h92 h120 h122
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2687892 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3938,(R u1 Z3 1),(R u1 Z3 1)⟩,Z970,(R u37 Z1907 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z179,Z4032,Z179,Z179⟩,(R u85 Z1168 85),(R (R Z2222 u105 105) u123 123),Z3341⟩,⟨⟨Z497,Z4116,Z497,Z497⟩,(R u21 Z1456 21),Z2371,Z3578⟩,⟨Z691,Z1712,Z2659,Z3817⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3957 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1014,(R u37 Z1970 37),(R Z3076 u58 58)⟩,⟨⟨(R Z296 u69 69),Z4054,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1231 u120 120),Z2252,Z3436⟩,⟨⟨Z525,Z4138,Z525,Z525⟩,Z1524,Z2421,Z3651⟩,⟨Z764,Z1774,Z2688,Z3863⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3977 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1065 85),Z2055,(R u64 (R u63 Z3214 63) 64)⟩,⟨⟨Z379,Z4071,Z379,Z379⟩,(R (R Z1335 u89 89) u92 92),Z2271,Z3488⟩,⟨⟨Z554,Z4159,Z554,Z554⟩,Z1565,Z2551,Z3713⟩,⟨Z801,Z1818,Z2771,Z3899⟩⟩,⟨⟨⟨Z151,(R Z4009 u120 120),Z151,Z151⟩,(R u85 Z1112 85),Z2161,(R u64 Z3278 64)⟩,⟨⟨Z466,(R Z4096 u120 120),Z466,Z466⟩,Z1397,Z2342,Z3525⟩,⟨(R (R Z614 u80 80) u92 92),Z1609,(R (R Z2641 u113 113) u123 123),Z3773⟩,⟨Z908,Z1866,(R u64 Z2873 64),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3944,(R u65 Z19 65),(R u65 Z19 65)⟩,Z983,(R u37 Z1913 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z185,Z4038,Z185,Z185⟩,Z1182,Z2226,Z3385⟩,⟨⟨Z510,Z4121,Z510,Z510⟩,(R u85 Z1475 85),(R u63 Z2388 63),Z3601⟩,⟨Z716,Z1727,Z2663,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3963,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1037 u92 92),(R u101 Z1986 101),(R u57 Z3111 57)⟩,⟨⟨Z309,Z4058,Z309,Z309⟩,(R u57 Z1248 57),Z2257,Z3446⟩,⟨⟨Z531,Z4143,Z531,Z531⟩,Z1537,Z2457,Z3658⟩,⟨Z779,Z1785,(R Z2698 u120 120),Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3984,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1078 21),(R u57 Z2074 57),(R u63 Z3231 63)⟩,⟨⟨(R Z403 u80 80),(R Z4075 u120 120),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1363,(R u37 Z2284 37),Z3505⟩,⟨Z564,(R u63 Z1571 63),(R Z2563 u58 58),Z3719⟩,⟨(R u21 (R u1 Z849 1) 21),Z1831,(R Z2802 u120 120),Z3903⟩⟩,⟨⟨⟨Z156,Z4013,Z156,Z156⟩,(R u21 Z1133 21),Z2188,Z3318⟩,⟨⟨Z473,Z4100,Z473,Z473⟩,Z1404,Z2347,Z3559⟩,⟨Z621,(R (R Z1653 u80 80) u92 92),Z2647,Z3778⟩,⟨Z941,(R u37 Z1879 37),(R u57 Z2921 57),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,Z995,(R u101 Z1934 101),(R u57 Z3003 57)⟩,⟨⟨Z261,Z4042,Z261,Z261⟩,Z1195,Z2233,Z3401⟩,⟨⟨Z516,Z4128,Z516,Z516⟩,Z1506,(R u63 Z2399 63),Z3615⟩,⟨(R Z723 u80 80),Z1734,Z2667,Z3839⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3968,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1044 21),Z2011,(R u57 Z3124 57)⟩,⟨⟨Z335,Z4062,Z335,Z335⟩,Z1296,Z2262,Z3458⟩,⟨⟨Z541,(R Z4150 u120 120),Z541,Z541⟩,Z1541,(R (R Z2484 u80 80) u128 128),Z3665⟩,⟨Z785,Z1799,(R u37 (R u21 Z2720 21) 37),Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3994,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),Z2122,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨(R u1 Z408 1),Z4082,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1367,(R u101 Z2304 101),Z3512⟩,⟨Z586,Z1580,(R Z2590 u113 113),Z3737⟩,⟨Z894,Z1841,(R u63 Z2815 63),Z3908⟩⟩,⟨⟨⟨Z161,Z4022,Z161,Z161⟩,(R u21 Z1143 21),Z2194,Z3323⟩,⟨⟨Z477,Z4106,Z477,Z477⟩,Z1409,Z2356,Z3566⟩,⟨Z648,(R (R (R Z1657 u80 80) u92 92) u128 128),Z2651,Z3784⟩,⟨Z945,(R u101 Z1890 101),(R u57 Z2925 57),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1006,(R u37 Z1959 37),(R u57 Z3013 57)⟩,⟨⟨Z284,Z4048,Z284,Z284⟩,Z1216,Z2239,Z3412⟩,⟨⟨Z520,Z4133,Z520,Z520⟩,Z1517,Z2412,Z3639⟩,⟨Z746,Z1765,Z2681,Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3972,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1057 21),Z2042,(R u64 Z3174 64)⟩,⟨⟨Z375,Z4067,Z375,Z375⟩,(R Z1311 u58 58),Z2267,Z3465⟩,⟨⟨Z545,(R Z4155 u120 120),Z545,Z545⟩,Z1554,(R u57 Z2490 57),Z3707⟩,⟨Z794,Z1811,Z2764,Z3883⟩⟩,⟨⟨⟨Z139,Z4002,Z139,Z139⟩,(R u85 Z1105 85),(R Z2140 u58 58),(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨Z460,Z4088,Z460,Z460⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2329,Z3519⟩,⟨Z590,Z1587,Z2618,Z3749⟩,⟨Z899,Z1850,(R (R Z2856 u120 120) u127 127),Z3912⟩⟩,⟨⟨⟨Z175,Z4026,Z175,Z175⟩,(R u85 Z1157 85),(R (R Z2217 u105 105) u123 123),Z3330⟩,⟨⟨Z486,Z4111,Z486,Z486⟩,Z1414,Z2366,Z3572⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1677 1) 37),Z2655,Z3791⟩,⟨Z959,(R u101 Z1898 101),(R (R u57 Z2929 57) u58 58),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3940,(R u1 Z7 1),(R u1 Z7 1)⟩,Z971,(R u37 Z1908 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z181,Z4034,Z181,Z181⟩,(R u85 Z1169 85),Z2223,Z3351⟩,⟨⟨Z499,Z4118,Z499,Z499⟩,(R u21 Z1461 21),Z2380,Z3579⟩,⟨Z694,Z1723,Z2660,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3958,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1015,(R u37 Z1971 37),(R u122 Z3092 122)⟩,⟨⟨(R Z298 u69 69),Z4055,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1239 57),Z2254,Z3437⟩,⟨⟨Z528,Z4139,Z528,Z528⟩,Z1527,(R Z2434 u127 127),Z3652⟩,⟨(R Z772 u80 80),Z1775,Z2689,Z3864⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3978,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1069 85),(R Z2060 u120 120),(R u64 (R u63 Z3215 63) 64)⟩,⟨⟨Z386,Z4072,Z386,Z386⟩,Z1341,Z2273,Z3495⟩,⟨⟨Z557,(R Z4162 u120 120),Z557,Z557⟩,(R u63 Z1566 63),Z2557,Z3715⟩,⟨(R u21 (R u1 Z836 1) 21),Z1819,Z2777,Z3900⟩⟩,⟨⟨⟨Z153,(R Z4010 u120 120),Z153,Z153⟩,Z1129,(R Z2165 u105 105),(R u64 Z3279 64)⟩,⟨⟨Z469,Z4097,Z469,Z469⟩,Z1398,Z2343,Z3530⟩,⟨(R (R Z616 u80 80) u92 92),Z1620,(R (R Z2642 u113 113) u123 123),Z3774⟩,⟨Z932,Z1868,Z2875,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3945,(R u65 Z21 65),(R u65 Z21 65)⟩,Z985,(R u37 Z1915 37),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z187,Z4039,Z187,Z187⟩,Z1188,Z2227,Z3392⟩,⟨⟨Z512,Z4122,Z512,Z512⟩,(R u85 Z1481 85),(R u63 Z2390 63),Z3602⟩,⟨(R Z718 u80 80),Z1728,Z2664,Z3833⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3964,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1039 u92 92),(R u101 Z1995 101),(R u57 Z3112 57)⟩,⟨⟨(R Z326 u5 5),Z4059,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u57 Z1251 57),Z2258,Z3452⟩,⟨⟨Z532,(R Z4144 u120 120),Z532,Z532⟩,Z1538,Z2463,Z3660⟩,⟨Z780,Z1788,(R u37 (R u21 Z2710 21) 37),Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3986,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),(R u57 Z2080 57),(R u63 Z3237 63)⟩,⟨⟨(R Z404 u80 80),Z4076,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1364,(R u37 Z2287 37),Z3508⟩,⟨Z565,(R u63 Z1572 63),(R Z2565 u58 58),Z3721⟩,⟨(R u85 (R u65 Z862 65) 85),Z1834,Z2806,Z3905⟩⟩,⟨⟨⟨Z158,Z4014,Z158,Z158⟩,(R u21 Z1140 21),Z2191,Z3319⟩,⟨⟨Z474,Z4103,Z474,Z474⟩,Z1405,Z2348,Z3560⟩,⟨Z622,(R (R Z1654 u92 92) u128 128),Z2648,Z3780⟩,⟨Z942,(R u37 Z1885 37),(R u57 Z2922 57),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3949,(R u65 Z26 65),(R u65 Z26 65)⟩,Z997,(R u101 Z1936 101),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z262,Z4044,Z262,Z262⟩,Z1199,Z2236,Z3403⟩,⟨⟨Z517,(R Z4129 u120 120),Z517,Z517⟩,Z1507,Z2400,Z3620⟩,⟨Z731,Z1735,Z2675,Z3840⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3969,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1046 21),Z2017,Z3158⟩,⟨⟨(R Z349 u69 69),Z4063,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1299,Z2263,Z3460⟩,⟨⟨Z542,Z4151,Z542,Z542⟩,Z1542,(R (R Z2485 u80 80) u128 128),Z3666⟩,⟨Z788,Z1800,(R u101 (R u85 Z2736 85) 101),Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3996,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1086 21),Z2132,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z429,Z4084,Z429,Z429⟩,Z1384,(R u101 Z2311 101),Z3514⟩,⟨Z587,Z1582,Z2594,Z3742⟩,⟨Z896,Z1842,(R u63 Z2823 63),Z3909⟩⟩,⟨⟨⟨Z163,Z4023,Z163,Z163⟩,(R u21 Z1144 21),Z2195,Z3325⟩,⟨⟨Z478,Z4107,Z478,Z478⟩,Z1410,Z2358,Z3568⟩,⟨Z657,(R (R (R Z1658 u80 80) u92 92) u128 128),Z2652,Z3786⟩,⟨Z946,(R u101 Z1891 101),(R u57 Z2926 57),Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3953,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1011,(R u37 Z1960 37),(R u57 Z3014 57)⟩,⟨⟨Z286,Z4050,Z286,Z286⟩,Z1219,Z2241,Z3424⟩,⟨⟨Z521,Z4134,Z521,Z521⟩,Z1518,Z2413,Z3641⟩,⟨Z747,Z1770,Z2682,Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3973,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2046,Z3178⟩,⟨⟨Z376,Z4068,Z376,Z376⟩,(R Z1312 u58 58),Z2268,Z3467⟩,⟨⟨Z546,Z4156,Z546,Z546⟩,Z1558,Z2511,Z3708⟩,⟨Z795,Z1813,Z2765,Z3885⟩⟩,⟨⟨⟨Z141,Z4004,Z141,Z141⟩,(R u85 Z1106 85),(R Z2141 u58 58),(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨Z462,Z4093,Z462,Z462⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2335,Z3521⟩,⟨Z591,Z1596,Z2619,Z3756⟩,⟨Z901,Z1854,(R u64 Z2861 64),(R Z3914 u120 120)⟩⟩,⟨⟨⟨Z176,Z4027,Z176,Z176⟩,(R u85 Z1158 85),(R Z2218 u105 105),Z3331⟩,⟨⟨Z488,Z4112,Z488,Z488⟩,Z1447,Z2367,Z3574⟩,⟨Z671,(R u37 (R u1 Z1678 1) 37),Z2656,Z3792⟩,⟨Z962,(R u101 (R Z1904 u69 69) 101),(R u122 (R u121 Z2973 121) 122),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3942,(R u1 Z9 1),(R u1 Z9 1)⟩,Z972,(R u37 Z1910 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z182,Z4035,Z182,Z182⟩,(R u85 Z1170 85),Z2224,Z3372⟩,⟨⟨Z500,Z4119,Z500,Z500⟩,(R u21 Z1467 21),Z2382,Z3594⟩,⟨Z696,Z1724,Z2661,Z3825⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3959,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1025,(R u37 Z1972 37),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z305,Z4056,Z305,Z305⟩,(R u57 Z1242 57),Z2255,Z3439⟩,⟨⟨Z529,Z4141,Z529,Z529⟩,Z1529,Z2435,Z3653⟩,⟨(R Z775 u80 80),Z1782,Z2693,Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3979,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2067 57),(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R Z400 u80 80),Z4073,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1358,Z2276,Z3500⟩,⟨⟨Z558,(R Z4163 u120 120),Z558,Z558⟩,(R u63 Z1569 63),Z2560,Z3716⟩,⟨(R u21 (R u1 Z842 1) 21),Z1822,Z2796,Z3901⟩⟩,⟨⟨⟨Z154,Z4011,Z154,Z154⟩,(R u21 Z1130 21),Z2170,(R u64 Z3280 64)⟩,⟨⟨Z471,Z4098,Z471,Z471⟩,Z1402,Z2345,Z3539⟩,⟨(R (R Z617 u80 80) u92 92),(R u64 Z1626 64),(R (R Z2644 u113 113) u123 123),Z3775⟩,⟨Z934,Z1869,Z2882,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3946,(R u65 Z22 65),(R u65 Z22 65)⟩,Z989,(R u101 Z1932 101),(R u57 Z3001 57)⟩,⟨⟨Z190,Z4040,Z190,Z190⟩,Z1189,Z2231,Z3394⟩,⟨⟨Z513,Z4124,Z513,Z513⟩,(R u85 Z1487 85),(R u63 Z2394 63),Z3603⟩,⟨(R Z719 u80 80),Z1729,Z2665,Z3835⟩⟩,⟨⟨⟨Z61,Z3965,Z61,Z61⟩,(R Z1040 u92 92),(R u101 Z1996 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z331,Z4060,Z331,Z331⟩,Z1256,Z2259,Z3454⟩,⟨⟨Z533,Z4145,Z533,Z533⟩,Z1539,(R Z2482 u128 128),Z3661⟩,⟨Z782,Z1796,(R u37 (R u21 Z2716 21) 37),Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3988,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1081 21),(R u57 Z2083 57),(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R Z405 u80 80),Z4077,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1365,(R u37 Z2296 37),Z3509⟩,⟨Z567,(R u63 Z1573 63),(R Z2566 u58 58),Z3722⟩,⟨(R u85 (R u65 Z868 65) 85),Z1839,(R u63 Z2811 63),Z3906⟩⟩,⟨⟨⟨Z159,Z4017,Z159,Z159⟩,(R u21 Z1141 21),Z2192,Z3321⟩,⟨⟨Z475,Z4104,Z475,Z475⟩,Z1406,Z2353,Z3563⟩,⟨(R Z644 u5 5),(R (R (R Z1655 u80 80) u92 92) u128 128),Z2649,Z3782⟩,⟨Z943,(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3950,(R u65 Z27 65),(R u65 Z27 65)⟩,Z999,(R u101 Z1941 101),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R Z270 u5 5),(R Z4046 u120 120),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1201,Z2237,Z3405⟩,⟨⟨Z518,Z4130,Z518,Z518⟩,Z1512,(R u63 Z2401 63),Z3632⟩,⟨Z734,Z1751,Z2676,Z3841⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3970,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1050 21),Z2027,Z3166⟩,⟨⟨(R Z352 u69 69),Z4065,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1305,Z2265,Z3462⟩,⟨⟨Z543,Z4152,Z543,Z543⟩,Z1551,(R (R Z2486 u80 80) u128 128),Z3668⟩,⟨Z789,Z1801,(R u101 (R u85 Z2742 85) 101),Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1102,Z2135,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R u65 Z434 65),Z4085,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1388 u89 89) u92 92),(R u101 Z2317 101),Z3515⟩,⟨Z588,Z1584,Z2615,Z3746⟩,⟨Z897,Z1843,(R u63 Z2824 63),Z3910⟩⟩,⟨⟨⟨Z165,Z4024,Z165,Z165⟩,Z1154,Z2196,Z3327⟩,⟨⟨Z479,Z4108,Z479,Z479⟩,Z1411,Z2359,Z3569⟩,⟨Z660,(R u37 (R u1 Z1666 1) 37),Z2653,Z3787⟩,⟨Z954,(R u101 Z1894 101),(R u57 Z2927 57),Z3931⟩⟩⟩,⟨⟨⟨⟨Z35,Z3954,Z35,Z35⟩,Z1012,(R u37 Z1961 37),(R u57 Z3015 57)⟩,⟨⟨Z289,Z4052,Z289,Z289⟩,Z1222,Z2243,Z3432⟩,⟨⟨Z522,Z4135,Z522,Z522⟩,Z1519,Z2415,Z3644⟩,⟨Z749,Z1771,Z2683,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3974,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),Z2048,(R Z3183 u58 58)⟩,⟨⟨Z377,Z4069,Z377,Z377⟩,(R Z1313 u58 58),Z2269,Z3470⟩,⟨⟨Z547,Z4157,Z547,Z547⟩,(R u63 Z1560 63),Z2541,Z3710⟩,⟨Z796,Z1814,Z2766,Z3886⟩⟩,⟨⟨⟨Z149,Z4007,Z149,Z149⟩,(R u85 Z1108 85),(R Z2142 u58 58),(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨Z463,Z4094,Z463,Z463⟩,(R (R Z1393 u89 89) u123 123),Z2336,Z3522⟩,⟨(R (R Z612 u80 80) u92 92),(R Z1605 u127 127),Z2620,Z3762⟩,⟨Z903,Z1863,Z2862,Z3915⟩⟩,⟨⟨⟨Z177,(R Z4030 u120 120),Z177,Z177⟩,(R u85 Z1166 85),(R (R Z2219 u105 105) u123 123),Z3337⟩,⟨⟨Z489,Z4114,Z489,Z489⟩,(R u21 Z1449 21),Z2369,Z3575⟩,⟨Z679,(R u101 (R u65 Z1692 65) 101),Z2657,Z3810⟩,⟨Z967,Z1905,(R u122 (R u121 Z2974 121) 122),(R Z3936 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3943,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,(R u37 Z1911 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z184,Z4037,Z184,Z184⟩,Z1180,Z2225,Z3375⟩,⟨⟨Z509,(R Z4120 u120 120),Z509,Z509⟩,Z1470,(R u63 Z2385 63),Z3598⟩,⟨Z697,Z1726,Z2662,Z3827⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3962,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1036 u92 92),(R u101 Z1985 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z308,Z4057,Z308,Z308⟩,(R u57 Z1245 57),Z2256,Z3445⟩,⟨⟨Z530,Z4142,Z530,Z530⟩,Z1530,Z2439,Z3656⟩,⟨Z778,Z1783,(R Z2696 u120 120),Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3982,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,(R u57 Z2070 57),(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨(R Z401 u80 80),Z4074,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1362,(R u37 Z2278 37),Z3501⟩,⟨⟨Z559,Z4165,Z559,Z559⟩,Z1570,(R Z2562 u58 58),Z3718⟩,⟨(R u21 (R u1 Z847 1) 21),Z1828,Z2797,Z3902⟩⟩,⟨⟨⟨Z155,Z4012,Z155,Z155⟩,(R u21 Z1131 21),Z2187,Z3317⟩,⟨⟨Z472,Z4099,Z472,Z472⟩,Z1403,Z2346,Z3540⟩,⟨Z619,Z1627,(R (R Z2646 u113 113) u123 123),Z3776⟩,⟨Z936,(R u37 Z1873 37),(R u57 Z2920 57),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,Z992,(R u101 Z1933 101),(R u57 Z3002 57)⟩,⟨⟨Z258,Z4041,Z258,Z258⟩,Z1194,Z2232,Z3399⟩,⟨⟨Z515,Z4125,Z515,Z515⟩,Z1500,Z2395,Z3608⟩,⟨(R Z720 u80 80),Z1732,Z2666,Z3837⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3966,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1041 u92 92),(R u101 Z1998 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z334,(R Z4061 u120 120),Z334,Z334⟩,Z1288,Z2261,Z3456⟩,⟨⟨Z539,Z4146,Z539,Z539⟩,Z1540,(R Z2483 u80 80),Z3663⟩,⟨Z783,Z1797,(R u37 (R u21 Z2719 21) 37),Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3992,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1084 21),Z2117,(R u64 (R u63 Z3266 63) 64)⟩,⟨⟨Z406,Z4080,Z406,Z406⟩,Z1366,Z2299,Z3510⟩,⟨Z570,Z1574,(R Z2567 u58 58),Z3724⟩,⟨Z883,Z1840,(R u63 Z2814 63),Z3907⟩⟩,⟨⟨⟨Z160,Z4021,Z160,Z160⟩,(R u21 Z1142 21),Z2193,Z3322⟩,⟨⟨Z476,Z4105,Z476,Z476⟩,Z1408,Z2354,Z3564⟩,⟨Z645,(R (R Z1656 u80 80) u128 128),Z2650,Z3783⟩,⟨Z944,(R u101 Z1889 101),(R u57 Z2924 57),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1000,Z1958,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R Z272 u5 5),Z4047,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1213,Z2238,Z3410⟩,⟨⟨Z519,Z4131,Z519,Z519⟩,Z1513,Z2409,Z3635⟩,⟨Z735,Z1763,Z2677,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3971,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1052 21),Z2030,(R u64 Z3172 64)⟩,⟨⟨Z353,Z4066,Z353,Z353⟩,(R Z1310 u58 58),Z2266,Z3463⟩,⟨⟨Z544,(R Z4154 u120 120),Z544,Z544⟩,Z1553,(R (R Z2487 u80 80) u128 128),Z3670⟩,⟨Z790,Z1808,Z2753,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),(R Z2138 u58 58),(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨Z459,Z4086,Z459,Z459⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2325 u105 105) u125 125),Z3517⟩,⟨Z589,Z1585,Z2616,Z3747⟩,⟨Z898,Z1844,Z2829,Z3911⟩⟩,⟨⟨⟨Z172,Z4025,Z172,Z172⟩,(R u85 Z1156 85),Z2214,Z3328⟩,⟨⟨Z480,(R Z4110 u120 120),Z480,Z480⟩,Z1412,Z2365,Z3570⟩,⟨(R Z665 u69 69),(R u37 (R u1 Z1672 1) 37),Z2654,Z3789⟩,⟨Z956,(R u101 Z1895 101),(R u57 Z2928 57),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3955,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1013,(R u37 Z1969 37),Z3052⟩,⟨⟨Z291,Z4053,Z291,Z291⟩,Z1225,Z2250,Z3433⟩,⟨⟨Z524,(R Z4137 u120 120),Z524,Z524⟩,Z1520,Z2417,Z3645⟩,⟨Z762,Z1773,Z2687,Z3862⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3975,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1062 85),Z2052,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z378,Z4070,Z378,Z378⟩,(R Z1314 u58 58),Z2270,Z3471⟩,⟨⟨Z548,Z4158,Z548,Z548⟩,(R u63 Z1563 63),Z2545,Z3712⟩,⟨Z800,Z1817,Z2770,Z3897⟩⟩,⟨⟨⟨Z150,Z4008,Z150,Z150⟩,(R u85 Z1111 85),(R Z2143 u58 58),(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨Z465,(R Z4095 u120 120),Z465,Z465⟩,Z1396,Z2341,Z3524⟩,⟨(R Z613 u80 80),Z1606,Z2630,Z3763⟩,⟨Z906,Z1865,Z2863,Z3916⟩⟩,⟨⟨⟨Z178,Z4031,Z178,Z178⟩,(R u85 Z1167 85),(R (R Z2220 u105 105) u123 123),Z3339⟩,⟨⟨Z496,Z4115,Z496,Z496⟩,(R u21 Z1452 21),Z2370,Z3577⟩,⟨Z687,(R u101 (R u65 Z1698 65) 101),Z2658,Z3813⟩,⟨Z969,(R u37 Z1906 37),(R u122 (R u121 Z2975 121) 122),Z3937⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
