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
private def s2665295 : Store4 := (node (node (node (node (node (lf 1106053) (lf 123710025195735) (lf 1106053) (lf 1106053)) (node (lf 1286173) (lf 925761) (lf 1286173) (lf 1286173)) (node (lf 16711688375) (lf 13423263816) (lf 16711688375) (lf 16711688375)) (lf 15906611405)) (node (node (lf 11208351879) (lf 130857454854342) (lf 11208351879) (lf 11208351879)) (node (lf 125905692565637) (lf 3539285) (lf 125905692565637) (lf 125905692565637)) (node (lf 68723570810909) (lf 16644571200) (lf 68723570810909) (lf 68723570810909)) (lf 132506252353741)) (node (node (lf 927837190414786694) (lf 1958123) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1532079) (lf 15436283928) (lf 1532079) (lf 1532079)) (node (lf 1630403) (lf 123159530176596) (lf 1630403) (lf 1630403)) (lf 122060287959190)) (node (node (lf 100615985488019) (lf 1085498367650955440) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030833321) (lf 16107462768) (lf 132503030833321) (lf 132503030833321)) (node (lf 8486430125394151096454) (lf 138553766936676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 14967087323))) (node (node (node (lf 1204359) (lf 122610245099679) (lf 1204359) (lf 1204359)) (node (lf 999903581552427150) (lf 3547567) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 16711688361) (lf 15302312036) (lf 16711688361) (lf 16711688361)) (lf 16040714439)) (node (node (lf 13356032135) (lf 62129454227497) (lf 13356032135) (lf 13356032135)) (node (lf 127005875314855) (lf 3482023) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115557073053) (lf 1753283) (lf 106115557073053) (lf 106115557073053)) (lf 132505178546321)) (node (node (lf 936845489248256140) (lf 139104396091597) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12684992677) (lf 12215091228) (lf 12684992677) (lf 12684992677)) (node (lf 125907840311429) (lf 138552693194836) (lf 125907840311429) (lf 125907840311429)) (lf 53332287332425)) (node (node (lf 1253401) (lf 2040021) (lf 1253401) (lf 1253401)) (node (lf 132504104607889) (lf 105564391079976) (lf 132504104607889) (lf 132504104607889)) (node (lf 8560262142083443769540) (lf 16913318012) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 68725987057749))) (node (node (node (lf 1597587) (lf 123709958095064) (lf 1597587) (lf 1597587)) (node (lf 53328528793625) (lf 3457321) (lf 53328528793625) (lf 53328528793625)) (node (lf 1116998272919437464) (lf 109964048269376) (lf 1116998272919437464) (lf 1116998272919437464)) (lf 1712209)) (node (node (lf 40134926082057) (lf 132506789404873) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 10939990040) (lf 1384489) (lf 1384489)) (node (lf 9298010295745849426076) (lf 2031811) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1531274456747122708)) (node (node (lf 46731190542357) (lf 132507192058063) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745419407) (lf 1491107) (lf 11745419407) (lf 11745419407)) (node (lf 118211393167559) (lf 16913186940) (lf 118211393167559) (lf 118211393167559)) (lf 123709622509781)) (node (node (lf 102815008792731) (lf 2072757) (lf 102815008792731) (lf 102815008792731)) (node (lf 1387141674136010772) (lf 16644374568) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1695949) (lf 16644964464) (lf 1695949) (lf 1695949)) (lf 139103322218715))) (node (node (node (lf 7231862348606289805445) (lf 1603338648727093284) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351843) (lf 3522869) (lf 1351843) (lf 1351843)) (node (lf 12685107355) (lf 125357211287616) (lf 12685107355) (lf 12685107355)) (lf 132506252353743)) (node (node (lf 112710479126669) (lf 136905372803273) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879653543) (lf 109961363914776) (lf 11879653543) (lf 11879653543)) (node (lf 864796144299262110) (lf 131954818023496) (lf 864796144299262110) (lf 864796144299262110)) (lf 122610110881943)) (node (node (lf 7822230218758660702340) (lf 1974385) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446953) (lf 1753251) (lf 62126769446953) (lf 62126769446953)) (node (lf 127007083520135) (lf 138553498501216) (lf 127007083520135) (lf 127007083520135)) (lf 136903762043081)) (node (node (lf 120409073885339) (lf 1024113) (lf 120409073885339) (lf 120409073885339)) (node (lf 104465886920854) (lf 16644472884) (lf 104465886920854) (lf 104465886920854)) (lf 1053962173398220994) (lf 139103322218701)))) (node (node (node (node (lf 1204357) (lf 123710025162959) (lf 1204357) (lf 1204357)) (node (lf 990895282651824268) (lf 794689) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 16711606441) (lf 14228570196) (lf 16711606441) (lf 16711606441)) (lf 15906480269)) (node (node (lf 13355835527) (lf 130857454854310) (lf 13355835527) (lf 13355835527)) (node (lf 8412526040113757855906) (lf 3514795) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557187741) (lf 138551351017536) (lf 106115557187741) (lf 106115557187741)) (lf 123709085556881)) (node (node (lf 927837191354310790) (lf 139104396091621) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1532067) (lf 131951596797976) (lf 1532067) (lf 1532067)) (node (lf 1613893) (lf 15436775508) (lf 1613893) (lf 1613893)) (lf 118761685827734)) (node (node (lf 118209782145171) (lf 1085497268139327664) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751766673) (lf 2031779) (lf 106114751766673) (lf 106114751766673)) (node (lf 1646665) (lf 1925350) (lf 1646665) (lf 1646665)) (lf 14832853147))) (node (node (node (lf 1335431) (lf 1004422578034032798) (lf 1335431) (lf 1335431)) (node (lf 18144022470681) (lf 3408153) (lf 18144022470681) (lf 18144022470681)) (node (lf 16711688345) (lf 16107618416) (lf 16711688345) (lf 16711688345)) (lf 13893165199)) (node (node (lf 1122313) (lf 57731139051561) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 3416479) (lf 127005875364007) (lf 127005875364007)) (node (lf 139101174472877) (lf 15302418532) (lf 139101174472877) (lf 139101174472877)) (lf 132506252353681)) (node (node (lf 936845489248239752) (lf 139104396091565) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 15906349229) (lf 16644276252) (lf 15906349229) (lf 15906349229)) (node (lf 8412670172896167502018) (lf 1884374) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 53332287332377)) (node (node (lf 10330573011789929414664) (lf 2039989) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1482805) (lf 13087604776) (lf 1482805) (lf 1482805)) (node (lf 8560262138234951729288) (lf 16108052592) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 53332555767837))) (node (node (node (lf 873787397950718084) (lf 123709958095056) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 18143888220177) (lf 3506473) (lf 18143888220177) (lf 18143888220177)) (node (lf 1116992775226982552) (lf 116561118134336) (lf 1116992775226982552) (lf 1116992775226982552)) (lf 62128917192777)) (node (node (lf 7379454317793767399558) (lf 136904835915977) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10920688686960707141640) (lf 12215058456) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 106115691405495) (lf 16913031292) (lf 106115691405495) (lf 106115691405495)) (lf 1531272257522401300)) (node (node (lf 46732801155093) (lf 132507192058031) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 1597603) (lf 16040452263) (lf 16040452263)) (node (lf 127007486189767) (lf 125359358771296) (lf 127007486189767) (lf 127007486189767)) (lf 123709622509769)) (node (node (lf 120407194837147) (lf 2040025) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292327) (lf 138549740404776) (lf 12819292327) (lf 12819292327)) (node (lf 1794253) (lf 138554572243056) (lf 1794253) (lf 1794253)) (lf 123709890977949))) (node (node (node (lf 9597689991) (lf 1062977070777794724) (lf 9597689991) (lf 9597689991)) (node (lf 1368227) (lf 3457353) (lf 1368227) (lf 1368227)) (node (lf 12819325083) (lf 15436611648) (lf 12819325083) (lf 12819325083)) (lf 123709085573265)) (node (node (lf 918828892453732493) (lf 132506789159081) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15637749927) (lf 116558433779736) (lf 15637749927) (lf 15637749927)) (node (lf 1581121) (lf 16644636744) (lf 1581121) (lf 1581121)) (lf 119311441649815)) (node (node (lf 7822230220957885309060) (lf 1085498367919587536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030849705) (lf 15302156388) (lf 132503030849705) (lf 132503030849705)) (node (lf 127008023109831) (lf 15436906596) (lf 127008023109831) (lf 127008023109831)) (lf 123709622493385)) (node (node (lf 120409073901723) (lf 1024097) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953510069) (lf 138550545711156) (lf 12953510069) (lf 12953510069)) (lf 14027432133) (lf 123709890863261)))) (node (node (node (node (lf 1335429) (lf 123710025162911) (lf 1335429) (lf 1335429)) (node (lf 855771350710796430) (lf 8389533761) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16711606425) (lf 1753270) (lf 16711606425) (lf 16711606425)) (lf 16040730831)) (node (node (lf 11208417415) (lf 127558852591782) (lf 11208417415) (lf 11208417415)) (node (lf 1368103) (lf 3457381) (lf 1368103) (lf 1368103)) (node (lf 139101174472891) (lf 13423370312) (lf 139101174472891) (lf 139101174472891)) (lf 132505178579089)) (node (node (lf 1187857) (lf 132507057823949) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430754) (lf 16644243480) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 55531042054213) (lf 131955623329876) (lf 55531042054213) (lf 55531042054213)) (lf 122060220711062)) (node (node (lf 118209782210711) (lf 2072825) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607917) (lf 16912769148) (lf 132504104607917) (lf 132504104607917)) (node (lf 99135754527527676485877828) (lf 16108011632) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 122060556427418))) (node (node (node (lf 1597575) (lf 1843297) (lf 1597575) (lf 1597575)) (node (lf 18144022437905) (lf 3473689) (lf 18144022437905) (lf 18144022437905)) (node (lf 16711491737) (lf 2031798) (lf 16711491737) (lf 16711491737)) (lf 14966972559)) (node (node (lf 22541666230281) (lf 132506789404901) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005875298439) (lf 16644177936) (lf 127005875298439) (lf 127005875298439)) (node (lf 139101174472861) (lf 1884355) (lf 139101174472861) (lf 139101174472861)) (lf 8855378520966094717072)) (node (node (lf 10403111059) (lf 8855504637150434525356) (lf 10403111059) (lf 10403111059)) (node (lf 15906218125) (lf 16644292638) (lf 15906218125) (lf 15906218125)) (node (lf 8412670172895966150788) (lf 16107880560) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 48933972287513)) (node (node (lf 10330573015638421438472) (lf 2072805) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 169328817643540) (lf 15436415016) (lf 169328817643540) (lf 169328817643540)) (node (lf 8560262142083443769480) (lf 2031851) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 68725718556701))) (node (node (node (lf 10000343173) (lf 123709958062288) (lf 10000343173) (lf 10000343173)) (node (lf 35736342700049) (lf 3391797) (lf 35736342700049) (lf 35736342700049)) (node (lf 1116998272785121432) (lf 14362869824) (lf 1116998272785121432) (lf 1116998272785121432)) (lf 123709085573321)) (node (node (lf 7379454317793767399556) (lf 132506789388489) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10920940892388331929636) (lf 105563317338136) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 106115691372719) (lf 116561655005256) (lf 106115691372719) (lf 106115691372719)) (lf 12544200349672429617172)) (node (node (lf 46732801187861) (lf 1080995317913600174) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452239) (lf 13423108168) (lf 16040452239) (lf 16040452239)) (node (lf 127008023060679) (lf 131956428636256) (lf 127008023060679) (lf 127008023060679)) (lf 136904298930391)) (node (node (lf 102814874558611) (lf 2072701) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292311) (lf 12215287860) (lf 12819292311) (lf 12819292311)) (node (lf 1794255) (lf 16913465468) (lf 1794255) (lf 1794255)) (lf 139103053766813))) (node (node (node (lf 11208302727) (lf 128108608413863) (lf 11208302727) (lf 11208302727)) (node (lf 1351717) (lf 3490121) (lf 1351717) (lf 1351717)) (node (lf 104466222637210) (lf 15772155968) (lf 104466222637210) (lf 104466222637210)) (lf 123709085556937)) (node (node (lf 96217938927759) (lf 9150666052578913616040) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433773) (lf 14362542104) (lf 1433773) (lf 1433773)) (node (lf 106115624304816) (lf 138551887888456) (lf 106115624304816) (lf 106115624304816)) (lf 122609976533143)) (node (node (lf 1237015) (lf 1085498367919587504) (lf 1237015) (lf 1237015)) (node (lf 106114751783057) (lf 1884323) (lf 106114751783057) (lf 106114751783057)) (node (lf 127008023044231) (lf 131956697071716) (lf 127008023044231) (lf 127008023044231)) (lf 136904298930377)) (node (node (lf 120409073868947) (lf 1024065) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953510057) (lf 12886392896) (lf 12953510057) (lf 12953510057)) (lf 15906513101) (lf 139103322218653)))) (node (node (node (node (lf 1597573) (lf 123710025097375) (lf 1597573) (lf 1597573)) (node (lf 999903581552459926) (lf 8389402689) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16711688373) (lf 15033876576) (lf 16711688373) (lf 16711688373)) (lf 14966972615)) (node (node (lf 13355901063) (lf 62129454227529) (lf 13355901063) (lf 13355901063)) (node (lf 100617059377319) (lf 3539301) (lf 100617059377319) (lf 100617059377319)) (node (lf 139100906021021) (lf 14228676692) (lf 139100906021021) (lf 139100906021021)) (lf 132506252353737)) (node (node (lf 792713258540826760) (lf 132507057823917) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 15906250925) (lf 138548666662936) (lf 15906250925) (lf 15906250925)) (node (lf 125907840344261) (lf 16644735060) (lf 125907840344261) (lf 125907840344261)) (lf 1777753)) (node (node (lf 118209782145159) (lf 2040037) (lf 118209782145159) (lf 118209782145159)) (node (lf 132503030800529) (lf 12215189544) (lf 132503030800529) (lf 132503030800529)) (node (lf 99135164195684672269221896) (lf 2031846) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1810525))) (node (node (node (lf 1335443) (lf 1013431976714764496) (lf 1335443) (lf 1335443)) (node (lf 35736342749209) (lf 3408169) (lf 35736342749209) (lf 35736342749209)) (node (lf 864791196094234776) (lf 16912924796) (lf 864791196094234776) (lf 864791196094234776)) (lf 16040714383)) (node (node (lf 40133852274697) (lf 136905372803303) (lf 40133852274697) (lf 40133852274697)) (node (lf 6715398561535624495238) (lf 138548129792016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7084401006900703232156) (lf 16107724912) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1744981)) (node (node (lf 29139004497941) (lf 9298226494919463764140) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 11275624488) (lf 11879702695) (lf 11879702695)) (node (lf 1630279) (lf 2031830) (lf 1630279) (lf 1630279)) (lf 53332287234073)) (node (node (lf 10268893321) (lf 2072789) (lf 10268893321) (lf 10268893321)) (node (lf 169328347742228) (lf 131952670539816) (lf 169328347742228) (lf 169328347742228)) (node (lf 8560262142083443753096) (lf 16913358972) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 123709890978005))) (node (node (node (lf 13221568645) (lf 123709823844560) (lf 13221568645) (lf 13221568645)) (node (lf 53328528744465) (lf 3473717) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819341499) (lf 123158187999296) (lf 12819341499) (lf 12819341499)) (lf 132505178595529)) (node (node (lf 95118293082253) (lf 132506789388457) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920940888539839889416) (lf 13087473688) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 106115691372703) (lf 123158724870216) (lf 106115691372703) (lf 106115691372703)) (lf 122610110881991)) (node (node (lf 7822230220957885309074) (lf 1076488969238724782) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1450033) (lf 14228414548) (lf 1450033) (lf 1450033)) (node (lf 118210990497927) (lf 16644833376) (lf 118210990497927) (lf 118210990497927)) (lf 123709622509721)) (node (node (lf 120407060603027) (lf 139104060407996) (lf 120407060603027) (lf 120407060603027)) (node (lf 12282290327) (lf 105565196386356) (lf 12282290327) (lf 12282290327)) (lf 1794243) (lf 123709890928845))) (node (node (node (lf 13355786375) (lf 131407143297191) (lf 13355786375) (lf 13355786375)) (node (lf 55528894308389) (lf 3391829) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221977629) (lf 131954281152576) (lf 35738221977629) (lf 35738221977629)) (lf 132505178579145)) (node (node (lf 113810124972175) (lf 1941739) (lf 113810124972175) (lf 113810124972175)) (node (lf 1532077) (lf 123155503644696) (lf 1532077) (lf 1532077)) (node (lf 1614019) (lf 14363033684) (lf 1614019) (lf 1614019)) (lf 122060287959238)) (node (node (lf 118207768879251) (lf 1085498367919390896) (lf 118207768879251) (lf 118207768879251)) (node (lf 132504104607919) (lf 1925283) (lf 132504104607919) (lf 132504104607919)) (node (lf 7896134315035445444742) (lf 16644866148) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 136904298930329)) (node (node (lf 837756402579759250) (lf 925793) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953510041) (lf 1597622) (lf 12953510041) (lf 12953510041)) (lf 14832738501) (lf 139103053652125)))))
set_option maxRecDepth 65536 in
private def p2665295 : Prog := (q (q (q (q (q (q (q (q (w 0xdde135827106e9 0x70a14fc2ab053d 0x69c10b437982aa 0x9ac13282fa86f7) (w 0x90e121827685f7 0x9941bec26f068d 0x9c413282f886ff 0xe0e13d83748703)) (q (w 0xe160b5817b02d9 0x4a1c3c2ab0529 0x9da198c2e30662 0x7fe0ff83898492) (w 0xdc21c5c1f9041d 0x5fc0bc438d8502 0x85410b818703c2 0x1de03b81e4871f))) (q (q (w 0xcfa19ac2690669 0x72c19a815504d2 0xa1c18a41cf839e 0xaf413283510216) (w 0xd2215ec1cf02aa 0xaea19ac33d0392 0xc4a15cc2b90392 0xa1c18842bb850e)) (q (w 0xae408582bb0392 0xaf41328269066a 0x7d40f241c9839e 0x27c05a41cf80e6) (w 0x9ec16340b58452 0x8ac10c41f584ca 0x31c12d4287813e 0xae612d824f04c2)))) (q (q (q (w 0x33e06780b9015d 0x974130817d049d 0xc240a28300849f 0xa2614482988577) (w 0x64c0a2822702c9 0x64e015806c82cb 0x2d2113c2ab0515 0xa5407740b581b2)) (q (w 0xa56154829a81b3 0x27c036822701b1 0xbec1b0805301b3 0xc8a113c03104ce) (w 0xa6e14182998202 0x93c05e8109015d 0x26c04b82af01d2 0x42417942ab86de))) (q (q (w 0xcf413382ab044e 0x87c10e80290536 0xa0c19181550392 0x9ec132827f06e6) (w 0xaa414841f583ea 0x9ec0fa8350844f 0x33e04d80ce83eb 0xc54148c1010609)) (q (w 0xaae13f831e8537 0xd220fac26503e9 0x9a413281f504f6 0xc02157c10503eb) (w 0xa4c151829d02ca 0x9941a840b5816a 0x93c05a837282cb 0x2bc1798323017a))))) (q (q (q (q (w 0x554086810b019e 0x53c04d80a502ca 0x72410f821d0052 0xdbc15782fb03ea) (w 0x9a41a4826706c2 0x34402040b584ca 0x2d613d80b48083 0x346130817d04b9)) (q (w 0xdd20b2c279061d 0x2fc09c417d84f2 0x8040df4139817a 0x7d603181c28393) (w 0x48e09181290189 0x3c602a812101e1 0x4860fc819d042d 0x4a60cc82030429))) (q (q (w 0x3c20cec27906d5 0xaa415240f1852e 0x7e00f8224843f 0xb0a127c22d0449) (w 0x49406242618502 0x30409841258256 0x9b41af40c1817a 0xbdc13e82fa8263)) (q (w 0x8601080408527 0x582020c24104ad 0x5040af41618282 0x52e09f814a82bf) (w 0x2ba0a6c13f0299 0x90412a409b8136 0x93611f824c815f 0xe3a04cc0990145)))) (q (q (q (w 0x4fc00940a3827e 0x5060a08012827f 0x4a0bbc1770025 0xcac009425585d6) (w 0xa5e192801284af 0x4a14ec3270025 0xcbc00942a38666 0xaa61948012854b)) (q (w 0x4a157c2ff0025 0xadc00942bd865a 0x4600881788027 0x5e215bc2d302f1) (w 0x340bc4007800e 0x5e616f82b6801b 0x95a12ac2cf04a9 0xb5414b425785b6))) (q (q (w 0xa7616b829c852f 0xa92151c2e50545 0xb6415442a585c2 0xabe16882ae8553) (w 0x4a15bc2dd0579 0x27c07740138562 0x3400883308563 0x96a15ec36d000e)) (q (w 0x83a167c2450342 0x72c1a342d38332 0x14602881b485ab 0x3120dac38701d9) (w 0x73a06ec0e301ba 0x8a41af41cf8412 0x8a6018806c8413 0x3e216bc0ab01f1)))))) (q (q (q (q (q (w 0xa40e242d980ca 0x29407c42db81f2 0x440a042dd80ba 0x94c055822285bf) (w 0x2de16e80b685c3 0xb760ab80670385 0x4f2172c2830641 0x67c15e42eb81d2)) (q (w 0xa0c1554197832e 0x39406f80c48557 0xbfe13d837285ef 0x55c16f430584fe) (w 0x34152415782a2 0x5aa152c36b0022 0x26a0b5c385029a 0x26e112822101a6))) (q (q (w 0x5e0b6801702d1 0x5a20b6c27b0645 0x6f40af414d829a 0xba20c3c027030e) (w 0x7400f41bd84fa 0x7e122821a803b 0x12a16fc24504c5 0x51402842e9806e)) (q (w 0x6541074051839a 0x69c10a41958406 0x69c0e9820e862b 0xc960d58212841f) (w 0x9da02ac05501d9 0x5c0a640ed825a 0xa9e14482a6829b 0x7060df80270381)))) (q (q (q (w 0xc9e01281d90385 0x9a4133801d02d5 0x76000823302b2 0x8920acc20103c9) (w 0x8cc0aa809b064e 0x69401c804a82d7 0x5be0d3816e834b 0xa920acc1f102b1)) (q (w 0x1b20f2c36b000e 0x24c03642a5805a 0x60c066824c8127 0x69c0ed8216819b) (w 0x76e0e9837a8307 0x85a193c12d03fd 0x401a43298342 0xc02d40338066))) (q (q (w 0x334041400380ae 0x3bc1538218806b 0x16e13d833c80af 0x84a041c27b06d1) (w 0x722066c1a103f6 0xa0c1aa40ef82aa 0x7341a342198502 0x32c063813c854f)) (q (w 0x286050821a818f 0xdba02ac11f00a9 0xa411040cb84f2 0xdba014c2410446) (w 0x234036432b84ca 0x32e13280ca865b 0x33a197c05300d5 0x32c1b540cf8202))))) (q (q (q (q (w 0xcce1b1822f0197 0x33a0cec22f0339 0x90419982230052 0xcaa014c36d06c6) (w 0x7740af40cf84fa 0x33c1b6432b83aa 0x32a014c029063a 0x8fc120802904ba)) (q (w 0xd8c132836f033a 0x32e02981b48053 0xdb2011c02302c1 0x7f407640298052) (w 0x3b60d5825e819f 0x67611881a702d1 0x4f20dac0ad0449 0xa4062423f825a))) (q (q (w 0x28e01480a2818b 0xae2091c0290245 0xa409242418052 0x1e0148006824b) (w 0x3206ec02901b9 0xa4008400d8052 0x97601482f68023 0xaba014c02902ad)) (q (w 0xada0abc0070022 0x97e0038011001a 0x3120abc00d02ad 0x4f2157c1350266) (w 0x9f41ba42b984ba 0xc760f982bc85ef 0x66e0cd81a30579 0x98a18ec1fb0639)))) (q (q (q (w 0x77418a419f833e 0x9f413c831e862b 0x7c40fc82bc8667 0xcfe13f8370866b) (w 0xd721b1c1df0429 0x25c152436b84ce 0xa8414482b0812f 0x41c08082f4854b)) (q (w 0xc1c0ee830085eb 0xdbe115813086db 0x4f2012c0250449 0xba41574125824a) (w 0x8bc118833a85d3 0x45e08b812e86f7 0x1b2077c1d301dd 0xac204ac095005e))) (q (q (w 0x3a411f412f870e 0x81c01f8088847f 0x81e03b8010807f 0xac6156802f0675) (w 0xad210cc219062d 0x31c126426184c2 0x4ce099811c818f 0x27c115814500ad)) (q (w 0xe16032803e80af 0x8821c3c2510441 0x9ec1a0438f8466 0x30c03f43418692) (w 0xe4e132834e8723 0x11a1cac1f10421 0x9b406340478086 0x3c1c8439784ee))))))) (q (q (q (q (q (q (w 0x5dc03382da8723 0x9b40a580990032 0x1fc05f811b0076 0x31200cc39102e6) (w 0x9da01dc2af05ae 0xec033c24b0256 0x13403e81c502c2 0x6b401980190012)) (q (w 0x9c4001817302ea 0x8f411181608007 0x4f4136800901e6 0x4ac07180af00fe) (w 0x58200cc0bd017e 0x5d4004807d0076 0x1fc08c83968013 0x6415780090067))) (q (q (w 0x7540b981750376 0x84c07e8003064a 0xe540eb81d103a6 0x2610081f102b2) (w 0x71403180f50065 0x5cc00183250012 0x74c0e881d702b2 0x8040f88213072a)) (q (w 0x374092400381fa 0x8407c4009807a 0x4dc03280890012 0x4f2004c17500f6) (w 0x6612e824b055e 0x5409a8001008d 0x93401b80dd00b2 0x640d68035018e)))) (q (q (q (w 0x4b4067807904da 0x5d4004800300ee 0x75c0ac827102e6 0x84c1ca81d303a2) (w 0x754171820103e2 0xd3a001c201072a 0x6fa001c0030202 0x4041be400982a2)) (q (w 0x6bc153833a802b 0x80c0e980088033 0x86097828a8013 0xd7c029808d01b1) (w 0x9941368381059a 0xce09b8015005a 0xa2c01ac29f0361 0x1aa01dc06d006f))) (q (q (w 0x4bc145828f016e 0xe041af8053013e 0xb400a803304da 0x15a016c265055a) (w 0xcec098803380a6 0x5410b803d83a6 0x3ec17c80030336 0x11e1c98265005a)) (q (w 0xee01880530075 0x22c16681370709 0x8540e9833b0076 0x7f419a82cb0406) (w 0x3ec17c804703ce 0x54001802d0336 0xcd2016c39304ca 0xbc401680190012))))) (q (q (q (q (w 0x541c9826501fa 0x65409082bc8077 0x5400c80030076 0x3f4178802d038e) (w 0x85a00ac39304ca 0xdc419d819703a6 0x9b41af82090456 0xdbc19d402d85e2)) (q (w 0x5401683350012 0x3f400182f1058a 0x672001c39304ca 0x79412f813f0052) (w 0x74c0068011000e 0xc3407f8002802b 0xa610083948007 0xb610081ef0421))) (q (q (w 0x89411080d3015d 0x11e018832e8077 0x532026c2010381 0xe1a02bc23302a6) (w 0x9404d405982b6 0x1ae0fb8328804b 0x67203bc29f0365 0x61402b407b82aa)) (q (w 0xee1c7803b02e2 0xa4a021c0d50085 0x37c020405785ea 0x48c09e407d84b6) (w 0x1f603e826280ff 0x71202bc05705f1 0x63c021409980ca 0x2be03280868087)))) (q (q (q (w 0x3b202cc22d00b1 0x5740da40b781d2 0x24e0278092817b 0x2fe0f781f70579) (w 0x1ea063c1fd0649 0x734023407b83a6 0x2be09b80ae808f 0x1da00ac1790029)) (q (w 0x1e4099407780a6 0x51c00a40798246 0x96403d805901de 0x1ee1348348802b) (w 0x33e1798103061d 0x532069c105061d 0xbea06ac16902fe 0xb1c067833d0066))) (q (q (w 0x99c03d836101a6 0x28e051816e80f7 0xa8a069c15506d1 0xb7406981f5002e) (w 0x8e418781dd034e 0xa041a8807b06e6 0xd6203dc30f0532 0x26a069c07b04fe)) (q (w 0x62c01140d982be 0xb60e8802c8047 0x26a06ec26b00ad 0x8cc00e81550202) (w 0xd9400ec1dd0212 0xbfa06fc339069a 0x37c071c35504ca 0x5ac132808281bf)))))) (q (q (q (q (q (w 0x20e14881090202 0x16e041826500b5 0xaca041c18100f9 0x20c0ab40ed8202) (w 0x69c11c8009003a 0x85c14d831503c2 0x4ec183836d034e 0x7606f805b0202)) (q (w 0x7600e81010601 0x634042405b86e2 0x3ec02b4083810e 0x8c40aa8016810b) (w 0x8540f08216802f 0x3be100820e81bf 0x70a079c27d05f9 0x52400340fb81ee))) (q (q (w 0x48603d83588237 0x33a092c1890655 0xbf40588265050a 0x4ae081830b0212) (w 0xc3a098c1a3042d 0x9940b2413384ca 0x99403d41358616 0xc4209fc279027b)) (q (w 0x51e18c83130066 0xce401981050585 0x526177835d00ae 0x7741a681550075) (w 0x9a41a281490466 0x4ac133813f04d6 0x38e071803b826a 0x38a095c03306c1)))) (q (q (q (w 0x9941ac414984fe 0x40414083168297 0x4d401d80e30292 0x38e13e81208077) (w 0x40418b827d0295 0x9940714135860e 0x5c40cc824081c7 0x51c15a41498656)) (q (w 0x5220a5c27d028f 0x99c0a54125824a 0x526135805704d2 0x5360fd81f3000d) (w 0x5c0a8c27d0535 0x4040a481a703ba 0xa1a00bc03b020a 0x27e04f80f1043e))) (q (q (w 0xacc08780330039 0x3c602b80b104b2 0x532051c1a70145 0xd8c10882c90332) (w 0xc0415d8187013e 0x494078806f0146 0xc0c13580570136 0x9a413380170612)) (q (w 0x2c4000803b045e 0x6f2000c13d04ea 0x99403d81010206 0x42407940178002) (w 0x99403d801705ce 0x3c417340018002 0x1ea00bc109020e 0x99400b809b81e6))))) (q (q (q (q (w 0x4d401d82690606 0xd8a04fc2670612 0x17c06c81870332 0x9401381410146) (w 0x27c08681df00de 0x401d822f05a2 0xc540af4025826a 0x37c105405f804e)) (q (w 0x69c02f82a900c2 0xa5a02fc02702be 0x95414e80130066 0x17c031815504ae) (w 0x894111802704a2 0x4134826704e6 0xec117826b00ae 0x607b8103020a))) (q (q (w 0x92009c14b0379 0x1ea000c1350002 0x9609a826502a2 0x99403d83790025) (w 0x414133802503aa 0x9ac02b82690002 0x60818101026a 0x58c132801d0135)) (q (w 0x4d401d800104b2 0x99413e80ce8027 0xbf418080570066 0x9a41818069002e) (w 0x99c009803b0612 0x26a009c26b0002 0x4c159810b04ca 0x9ec000c1350002)))) (q (q (q (w 0x40c00bc1330027 0x9940098350804b 0x405a80fa804f 0x7640aa8225002e) (w 0x6013803b045e 0xcf40198105058d 0xd8417983490002 0x99c13482650026)) (q (w 0x9400b826b00ae 0x4e132816c8003 0x5e1aa82790241 0x96132827901a5) (w 0x4c2013c13f0671 0x4176403b83f6 0x18610182d280bf 0xbc2031c1a10715))) (q (q (w 0x3ac08a405f80be 0x26e075811280df 0x15a04fc0eb0221 0x3ac060405786ee) (w 0x2d607581168147 0x86a017c02f0125 0x24e122826302f6 0x8a2060c0010695)) (q (w 0xdc200cc33b0032 0x60c134826f02fa 0x16e02d831e819f 0x33c1348009017d) (w 0x33e07f830c817f 0x34e0948335042d 0x25206cc33f06ad 0x1340b0409580a6)))))))) (q (q (q (q (q (q (w 0x40ba81d50392 0x3ae0fc8388809b 0x7a078c2010579 0xb1200fc0070236) (w 0x17a047c2cd011e 0x30c03c40f38476 0x2560e6809480f3 0x17a061c0e100bd)) (q (w 0x40c02f40e1846e 0x3ee084805e81ef 0x17a07ec0fd00bd 0x36c02f40e781ce) (w 0x2e605c805e81b7 0x17a05dc0bb00bd 0x2a402f40a7814e 0x1be058806e80bf))) (q (q (w 0x1da04dc0b10135 0x415b4077839a 0xa940d840a98662 0xb04085831a8163) (w 0x36c06240ff8002 0x4ec17240c38186 0x3c610180f081b7 0x122080c1d500c1)) (q (w 0x2a200dc04b0036 0x2ac05680c500ea 0x1d6079819e8097 0x1c00680110151) (w 0x3611682ce800f 0x461a4812b058d 0x262035c06b000d 0xb403540238046)))) (q (q (q (w 0x1a016c1d10252 0x2406f82170302 0x2c054406b83a6 0x1da002c00f000a) (w 0x38416f400b828a 0x1c0388082801f 0x4b40e783270572 0x1040684071800a)) (q (w 0x3e405380bb0172 0x136077804c8083 0xd4a041c28301c5 0x20c1be40a78066) (w 0x34a055c08305ee 0xa403082bd0342 0xf6162803d015b 0xcec005828b0129))) (q (q (w 0x30c007807506be 0x68401d8127055a 0x18415e81ff0492 0x64a005c0050052) (w 0x81407881a5011e 0x25415680c701ce 0xa2a007c2c500a6 0xd7c0a2800f00ee)) (q (w 0x71c0e9833b04da 0x2e162803d0016 0xa0c1ab81e7071a 0x20c17b80830156) (w 0x75c05682f6801f 0x79c1418357001e 0x3e041838d0106 0x1ba01dc1390169))))) (q (q (q (q (w 0x17c07c403d8276 0x2b404f81b90082 0x3c4075803b0406 0xa041b8803d040a) (w 0x1a01dc13b05ee 0xbdc031802900c2 0xa0c1ab800f0076 0xab2014c1e70106)) (q (w 0x32c1458095064a 0x7440e983470676 0xb2c162811f0052 0xa0c1ab800f0076) (w 0x20c1c681e70106 0xa60eb80ac801f 0xd5c00781e7071a 0x20c17b82830106))) (q (q (w 0x9941348340801f 0xc5c0f48322807b 0x7a405382be8083 0x99c00e80fb0022) (w 0x99401e81af0082 0xc12008c259001e 0x99400b801104ca 0x5e06c80118022)) (q (w 0x25a01ec0fd0619 0xabc11f82ad0042 0x90c1af803d061a 0xb540f3801700ce) (w 0xb2c09682c500a6 0xd5c137834703d6 0x1400780110642 0x4600883570706)))) (q (q (q (w 0xc8400bc00302f9 0xdc4008800f0043 0x7b401683468083 0x4400183750596) (w 0x17e020800f0642 0x3c030c03d0641 0x19e0f381da80c7 0x1be03980af0135)) (q (w 0x59c05481430141 0x3d40e2814f040e 0x974062807f048e 0xb841468079052a) (w 0x2341868019017a 0x644156806f059a 0x3341098325057a 0x8b402982a70062))) (q (q (w 0xd1c019835f00b2 0x1419d82c5005a 0x47400f804a80e7 0xa3411380b3013a) (w 0xab4052808d0032 0x974074824f055e 0x6dc09180d701ca 0x85c1298263061a)) (q (w 0xb340d0800d048a 0x1cc100820501e2 0xd7c1b38059045a 0xb41a380530066) (w 0xcec031803100be 0xc84162804100ce 0x14008800f03ce 0x1ec13c8364801b)))))) (q (q (q (q (q (w 0x44006800104ca 0x1341948006803f 0x340ea801f0202 0x33c006c1e70022) (w 0xdc2008c00f0642 0x42c1554017802e 0x1a407f8010803f 0xe0a006c00f001a)) (q (w 0x72c1bf400f84de 0xd5c01e82e48023 0xbac09b809a8063 0x4dc0328070807b) (w 0x2c41af40418136 0x34137834704da 0xb1401882cb009e 0xd5c00883570706))) (q (q (w 0x461ab8383058a 0xe0a025c00f06ad 0xd1c019835f04da 0xc419d83570096) (w 0xba411f404b858a 0xac18681a901d2 0xa2c04b806d055a 0xb341af8091025e)) (q (w 0xb54190804104da 0x12c007834700a6 0xd5c01880d90022 0xd5c1c18005058a) (w 0xcb2007c35701b6 0x3a008c2ad0562 0xb62010c3710042 0x312015c099043a)))) (q (q (q (w 0xb40104005800a 0x10c05b402d801e 0x18200dc01b0092 0x32404940318136) (w 0x8c00280070056 0x224051811903c6 0xf4109803f010e 0x6ac0748205026e)) (q (w 0x17404582ad059a 0xa2c0238019005e 0xc0068081006a 0xc400783210042) (w 0xcc1af8053054e 0xb1419d802d068e 0x164011400380c2 0x1bc0668089057a))) (q (q (w 0x84102813700ca 0xd1c019835f0062 0x184162833b005a 0x3c19080030596) (w 0x11401b8010800b 0xd1c02982a7001a 0xb34162833b005a 0x1641b34007800a)) (q (w 0x91401c801a8023 0xc7200cc0e90356 0x6407883250022 0xc840108007055a) (w 0xd1c019835f001e 0x184162833b005a 0xe00280030596 0x240d3806b00f9))))) (q (q (q (q (w 0x8d40078321002a 0x85a002c0030042 0xd9c0aa837b01aa 0x69c0e980bf02c6) (w 0x3c0018021000a 0xa002c38d0007 0x9b417b400784fa 0xa2402a40118006)) (q (w 0xb1419d80510542 0x1e0038374802b 0x441af801506fe 0x36001800d0596) (w 0x14137800b068d 0x34001800f03fa 0x83a006c00305ee 0x3400483350076))) (q (q (w 0x1c0028003001e 0xc0fe800a800f 0x1c00280bf068e 0xc17b800f001a) (w 0xe3400b83208007 0x33c001400581b2 0x2614180078642 0x1401481290669)) (q (w 0x1c17b800303ae 0x994001c00906ae 0xa003c305000b 0x3ec199400984d2) (w 0xc00380050242 0xd14019836a8017 0x1c002812104f2 0x1600480030016)))) (q (q (q (w 0xc00280ed04c1 0x140138336800b 0x7c002c003000e 0x1408582190006) (w 0x42c19940098006 0x24132820d0242 0xa002c0050006 0x140b1805b004a)) (q (w 0x16003800301c6 0xc07d80f705f9 0xd6c0198342800f 0x74133800101fe) (w 0x14001826904b2 0x9a40a34009800e 0x1c001800904ce 0x1c0418002800f))) (q (q (w 0x6000831a800f 0x9640038163003a 0xc0418003000a 0xa0c0858012800b) (w 0x38c0858000800f 0x60018005000e 0x40604003869e 0xe06e80018006)) (w 0x15a002c0010109 0x1419040018002 0xc000830d04fa 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2665295 : (runProg 5 (evenMask 217) (s2665295,get4 s2665295 0) p2665295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h63 h64 h80 h92 h122
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u65 := Z2
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u69 := Z3894
  have good : Claims4 f s2665295 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z2409,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z671,(R u64 (R u63 Z3273 63) 64),Z671,Z671⟩,⟨(R u92 Z1427 92),(R Z4053 u27 27),(R u92 Z1427 92),(R u92 Z1427 92)⟩,(R u101 Z1939 101)⟩,⟨⟨(R u65 Z126 65),(R (R Z2641 u113 113) u123 123),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z928,Z3715,Z928,Z928⟩,⟨Z1519,(R Z4076 u60 60),Z1519,Z1519⟩,Z2051⟩,⟨⟨(R Z349 u69 69),(R u101 (R u85 Z2742 85) 101),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1066 85),(R Z3933 u51 51),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4115,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z550,(R Z2910 u128 128),Z550,Z550⟩,⟨Z1221,Z4010,Z1221,Z1221⟩,⟨Z1814,Z4146,Z1814,Z1814⟩,(R u101 Z2304 101)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2421,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z775 u80 80),Z3339,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u92 Z1438 92),(R Z4057 u27 27),(R u92 Z1438 92),(R u92 Z1438 92)⟩,(R u101 Z1996 101)⟩,⟨⟨(R u65 Z130 65),Z2660,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z971,Z3830,Z971,Z971⟩,⟨Z1540,(R Z4084 u43 43),Z1540,Z1540⟩,Z2056⟩,⟨⟨(R Z403 u80 80),Z2793,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u85 Z1107 85),(R Z3945 u27 27),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1757,Z4122,Z1757,Z1757⟩,Z2234⟩,⟨⟨Z565,(R u122 (R u121 Z2975 121) 122),Z565,Z565⟩,⟨Z1228,Z4019,Z1228,Z1228⟩,⟨Z1865,(R Z4152 u51 51),Z1865,Z1865⟩,Z2341⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2484 u80 80) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z784,Z3512,Z784,Z784⟩,⟨(R u92 Z1443 92),Z4067,(R u92 Z1443 92),(R u92 Z1443 92)⟩,Z2011⟩,⟨⟨Z161,Z2679,Z161,Z161⟩,⟨Z989,Z3921,Z989,Z989⟩,⟨Z1551,(R Z4098 u60 60),Z1551,Z1551⟩,(R (R Z2140 u41 41) u58 58)⟩,⟨⟨Z472,Z2838,Z472,Z472⟩,⟨(R u85 Z1167 85),(R Z3986 u27 27),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1796,(R Z4131 u43 43),Z1796,Z1796⟩,Z2250⟩,⟨⟨Z647,(R u122 (R u121 Z2979 121) 122),Z647,Z647⟩,⟨(R (R Z1313 u25 25) u58 58),(R Z4031 u60 60),(R (R Z1313 u25 25) u58 58),(R (R Z1313 u25 25) u58 58)⟩,⟨(R u101 Z1889 101),(R Z4162 u60 60),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2358⟩⟩,⟨⟨⟨Z87,(R (R Z2565 u49 49) u58 58),Z87,Z87⟩,⟨(R u85 (R u65 Z862 65) 85),Z3570,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1481 85),Z4071,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2045⟩,⟨⟨Z288,Z2690,Z288,Z288⟩,⟨(R u92 Z1020 92),Z3928,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R Z1603 u127 127),Z4110,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2203⟩,⟨⟨Z509,Z2859,Z509,Z509⟩,⟨Z1200,(R Z3998 u43 43),Z1200,Z1200⟩,⟨Z1801,Z4139,Z1801,Z1801⟩,Z2257⟩,⟨⟨Z654,(R u64 (R u63 Z3266 63) 64),Z654,Z654⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z4047 u60 60),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,(R u101 (R Z1904 u69 69) 101),Z2369⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2413,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z723 u80 80),(R u64 (R u63 Z3274 63) 64),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u92 Z1429 92),(R Z4054 u27 27),(R u92 Z1429 92),(R u92 Z1429 92)⟩,(R u101 Z1941 101)⟩,⟨⟨(R u65 Z127 65),(R (R Z2642 u113 113) u123 123),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z931,Z3763,Z931,Z931⟩,⟨Z1529,Z4077,Z1529,Z1529⟩,Z2052⟩,⟨⟨(R Z352 u69 69),Z2790,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1069 85),Z3936,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1712,(R Z4117 u51 51),Z1712,Z1712⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z554,(R Z2911 u128 128),Z554,Z554⟩,⟨Z1222,(R Z4012 u60 60),Z1222,Z1222⟩,⟨Z1818,(R Z4149 u51 51),Z1818,Z1818⟩,(R u101 Z2311 101)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z2434 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z778,Z3433,Z778,Z778⟩,⟨(R u92 Z1439 92),(R Z4061 u27 27),(R u92 Z1439 92),(R u92 Z1439 92)⟩,(R u101 Z1997 101)⟩,⟨⟨Z141,Z2663,Z141,Z141⟩,⟨Z980,Z3875,Z980,Z980⟩,⟨Z1541,Z4088,Z1541,Z1541⟩,Z2057⟩,⟨⟨(R Z405 u80 80),Z2794,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u85 Z1111 85),(R Z3958 u60 60),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1759,(R (R Z4126 u43 43) u51 51),Z1759,Z1759⟩,Z2236⟩,⟨⟨(R Z589 u28 28),(R u122 (R u121 Z2976 121) 122),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1288,Z4021,Z1288,Z1288⟩,⟨Z1868,Z4155,Z1868,Z1868⟩,Z2342⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2485 u80 80) u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z788,Z3514,Z788,Z788⟩,⟨(R u92 Z1444 92),Z4068,(R u92 Z1444 92),(R u92 Z1444 92)⟩,Z2028⟩,⟨⟨Z192,Z2681,Z192,Z192⟩,⟨(R Z1010 u28 28),(R Z3924 u27 27),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1580,Z4100,Z1580,Z1580⟩,(R (R Z2141 u41 41) u58 58)⟩,⟨⟨Z475,Z2839,Z475,Z475⟩,⟨(R u85 Z1168 85),Z3992,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1797,Z4133,Z1797,Z1797⟩,Z2254⟩,⟨⟨Z648,(R u122 (R u92 Z3094 92) 122),Z648,Z648⟩,⟨(R u92 Z1372 92),Z4032,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u101 Z1891 101),Z4163,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2359⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z2590 u113 113),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z3656,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1487 85),(R Z4072 u51 51),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2046⟩,⟨⟨(R Z297 u69 69),Z2692,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u92 Z1024 92),Z3929,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1606,(R Z4111 u60 60),Z1606,Z1606⟩,Z2205⟩,⟨⟨Z511,(R Z2906 u128 128),Z511,Z511⟩,⟨Z1215,Z4002,Z1215,Z1215⟩,⟨Z1808,(R Z4141 u51 51),Z1808,Z1808⟩,Z2260⟩,⟨⟨Z660,(R u64 (R u63 Z3267 63) 64),Z660,Z660⟩,⟨(R u92 Z1421 92),Z4048,(R u92 Z1421 92),(R u92 Z1421 92)⟩,(R u101 Z1932 101),Z2370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2415,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z771 u80 80),(R u64 Z3279 64),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u92 Z1430 92),(R (R Z4055 u27 27) u43 43),(R u92 Z1430 92),(R u92 Z1430 92)⟩,(R u101 Z1987 101)⟩,⟨⟨(R u65 Z128 65),(R (R Z2644 u113 113) u123 123),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z936,Z3780,Z936,Z936⟩,⟨Z1530,Z4080,Z1530,Z1530⟩,Z2053⟩,⟨⟨Z353,Z2791,Z353,Z353⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z3937 u60 60),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1726,Z4120,Z1726,Z1726⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z557,(R u122 (R u121 Z2973 121) 122),Z557,Z557⟩,⟨Z1223,Z4014,Z1223,Z1223⟩,⟨Z1839,(R Z4150 u51 51),Z1839,Z1839⟩,(R (R Z2325 u105 105) u125 125)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2435,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z782,Z3436,Z782,Z782⟩,⟨(R u92 Z1440 92),(R (R Z4062 u27 27) u60 60),(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R u101 Z1999 101)⟩,⟨⟨Z158,Z2674,Z158,Z158⟩,⟨Z982,(R Z3915 u60 60),Z982,Z982⟩,⟨Z1542,(R Z4090 u51 51),Z1542,Z1542⟩,Z2060⟩,⟨⟨(R u65 Z443 65),Z2802,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1112 85),(R Z3978 u60 60),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1763,(R Z4129 u43 43),Z1763,Z1763⟩,Z2238⟩,⟨⟨(R Z591 u28 28),(R u122 (R u121 Z2977 121) 122),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z4027 u51 51),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨Z1869,(R Z4157 u60 60),Z1869,Z1869⟩,Z2348⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z2486 u80 80) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z794,Z3564,Z794,Z794⟩,⟨(R u92 Z1446 92),(R Z4069 u43 43),(R u92 Z1446 92),(R u92 Z1446 92)⟩,Z2042⟩,⟨⟨Z193,Z2685,Z193,Z193⟩,⟨(R Z1011 u28 28),Z3925,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1584,Z4103,Z1584,Z1584⟩,(R Z2143 u58 58)⟩,⟨⟨Z478,(R Z2856 u127 127),Z478,Z478⟩,⟨(R u85 Z1171 85),Z3994,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1799,Z4137,Z1799,Z1799⟩,Z2255⟩,⟨⟨Z650,Z3158,Z650,Z650⟩,⟨(R u92 Z1373 92),(R Z4034 u27 27),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u101 Z1895 101),(R Z4165 u60 60),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2365⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2630,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z883,Z3658,Z883,Z883⟩,⟨(R (R Z1496 u89 89) u125 125),Z4074,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2048⟩,⟨⟨Z334,Z2699,Z334,Z334⟩,⟨(R u85 Z1060 85),(R Z3930 u43 43),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R Z1656 u80 80) u128 128),Z4112,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,Z2214⟩,⟨⟨Z512,(R Z2907 u128 128),Z512,Z512⟩,⟨Z1216,(R Z4004 u51 51),Z1216,Z1216⟩,⟨Z1811,Z4144,Z1811,Z1811⟩,Z2266⟩,⟨⟨Z663,(R u64 (R u63 Z3268 63) 64),Z663,Z663⟩,⟨(R u92 Z1425 92),(R Z4050 u27 27),(R u92 Z1425 92),(R u92 Z1425 92)⟩,(R u101 Z1934 101),Z2371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2417,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z773 u80 80),(R u64 Z3280 64),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u92 Z1433 92),(R Z4056 u27 27),(R u92 Z1433 92),(R u92 Z1433 92)⟩,(R u101 Z1995 101)⟩,⟨⟨(R u65 Z129 65),Z2659,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z967,Z3783,Z967,Z967⟩,⟨Z1536,Z4082,Z1536,Z1536⟩,Z2054⟩,⟨⟨(R Z400 u80 80),Z2792,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u85 Z1106 85),Z3938,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1750,(R Z4121 u60 60),Z1750,Z1750⟩,Z2223⟩,⟨⟨Z558,(R u122 (R u121 Z2974 121) 122),Z558,Z558⟩,⟨Z1227,(R Z4018 u27 27),Z1227,Z1227⟩,⟨Z1840,(R (R Z4151 u51 51) u60 60),Z1840,Z1840⟩,Z2329⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2482 u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z783,Z3509,Z783,Z783⟩,⟨(R u92 Z1441 92),(R Z4063 u27 27),(R u92 Z1441 92),(R u92 Z1441 92)⟩,(R u101 Z2000 101)⟩,⟨⟨Z159,Z2678,Z159,Z159⟩,⟨Z983,Z3916,Z983,Z983⟩,⟨Z1547,Z4096,Z1547,Z1547⟩,Z2117⟩,⟨⟨Z471,Z2804,Z471,Z471⟩,⟨(R u85 Z1156 85),Z3982,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1765,(R (R Z4130 u43 43) u60 60),Z1765,Z1765⟩,Z2241⟩,⟨⟨(R u92 Z599 92),(R u122 (R u121 Z2978 121) 122),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z4030,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z1870,Z4159,Z1870,Z1870⟩,Z2356⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z2487 u80 80) u128 128),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z795,Z3568,Z795,Z795⟩,⟨(R u85 Z1475 85),Z4070,(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2043⟩,⟨⟨Z287,Z2686,Z287,Z287⟩,⟨(R Z1013 u28 28),Z3927,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1585,Z4105,Z1585,Z1585⟩,Z2201⟩,⟨⟨Z508,(R Z2858 u127 127),Z508,Z508⟩,⟨Z1182,Z3996,Z1182,Z1182⟩,⟨Z1800,(R Z4138 u60 60),Z1800,Z1800⟩,Z2256⟩,⟨⟨Z651,(R (R Z3208 u125 125) u128 128),Z651,Z651⟩,⟨(R u92 Z1375 92),Z4035,(R u92 Z1375 92),(R u92 Z1375 92)⟩,(R u101 Z1898 101),Z2366⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z898,Z3708,Z898,Z898⟩,⟨Z1512,Z4075,Z1512,Z1512⟩,Z2049⟩,⟨⟨Z335,(R u101 (R u85 Z2736 85) 101),Z335,Z335⟩,⟨(R u85 Z1062 85),Z3931,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4114 u43 43),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z542,(R Z2909 u128 128),Z542,Z542⟩,⟨Z1217,Z4008,Z1217,Z1217⟩,⟨Z1813,(R Z4145 u60 60),Z1813,Z1813⟩,Z2268⟩,⟨⟨(R Z665 u69 69),(R u64 (R u63 Z3272 63) 64),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u92 Z1426 92),(R Z4052 u27 27),(R u92 Z1426 92),(R u92 Z1426 92)⟩,(R u101 Z1936 101),Z2375⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2665295 ok2665295)
