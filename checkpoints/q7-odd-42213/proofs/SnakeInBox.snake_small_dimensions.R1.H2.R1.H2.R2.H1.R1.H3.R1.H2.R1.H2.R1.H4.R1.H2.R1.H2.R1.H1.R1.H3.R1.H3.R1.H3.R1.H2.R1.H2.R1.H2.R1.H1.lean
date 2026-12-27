import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2712254 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293455) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 116560312827956) (lf 1368103) (lf 1368103)) (lf 47834058006599) (lf 15101272273)) (node (node (lf 24740957921293) (lf 3293515) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122137102) (lf 126457259802696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 7315496973) (lf 128108608430249)) (node (node (lf 1237015) (lf 11275468816) (lf 1237015) (lf 1237015)) (lf 16711606453) (lf 12544308436063486623812) (lf 1007699)) (node (node (lf 86441664369572614550798358) (lf 109961766567966) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738356211743) (lf 136903762026697) (lf 16712114409))) (node (node (node (lf 2483101701) (lf 3490079) (lf 2483101701) (lf 2483101701)) (node (lf 11879653543) (lf 117659958689846) (lf 11879653543) (lf 11879653543)) (lf 118211393151111) (lf 125909316706469)) (node (node (lf 783713206245908614) (lf 3408225) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 132503030849681) (lf 14228111444) (lf 132503030849681) (lf 132503030849681)) (lf 16040730831) (lf 1941739)) (node (node (lf 118208171548823) (lf 85772107743256) (lf 118208171548823) (lf 118208171548823)) (lf 16711491737) (lf 103366625961301253300994070) (lf 2056403)) (node (node (lf 35736342749209) (lf 12886237248) (lf 35736342749209) (lf 35736342749209)) (lf 864796144299327662) (lf 1794203) (lf 139105067180221))) (node (node (node (lf 2617319431) (lf 3326251) (lf 2617319431) (lf 2617319431)) (node (lf 1433773) (lf 126456722931776) (lf 1433773) (lf 1433773)) (lf 99135754527527676485861384) (lf 108203214755541699262988326)) (node (node (lf 12013723795) (lf 3178861) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 138553498501216) (lf 12282405043) (lf 12282405043)) (lf 62127843385361) (lf 9298240007368015970476)) (node (node (lf 48930482233367) (lf 10201423896) (lf 48930482233367) (lf 48930482233367)) (lf 12819325083) (lf 53332287348821) (lf 16980582645)) (node (node (lf 106113677910161) (lf 1925155) (lf 106113677910161) (lf 106113677910161)) (lf 1597507) (lf 14295867549) (lf 8523817025))) (node (node (node (lf 40133852209159) (lf 3277119) (lf 40133852209159) (lf 40133852209159)) (node (lf 12685025453) (lf 15302418532) (lf 12685025453) (lf 12685025453)) (lf 745551) (lf 62129454243913)) (node (node (lf 29139004465157) (lf 3187075) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148056213) (lf 16643981419) (lf 12148056213) (lf 12148056213)) (lf 8265082710607389065360) (lf 1974385)) (node (node (lf 10404369013426501148690) (lf 116558702215196) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557187741) (lf 66526963769417) (lf 8523800663)) (node (node (lf 1368227) (lf 14228455508) (lf 1368227) (lf 1368227)) (lf 97926681079912863791333380) (lf 105785658228184424664121374) (lf 3162371)))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 126455917625396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 56629748359175) (lf 1859683)) (node (node (lf 112710479126669) (lf 3424597) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745419407) (lf 136352864600136) (lf 11745419407) (lf 11745419407)) (lf 1679557) (lf 136904835899593)) (node (node (lf 17044108140551) (lf 9664225296) (lf 17044108140551) (lf 17044108140551)) (lf 12282306713) (lf 12544308434414017740820) (lf 679987)) (node (node (lf 105014031999119) (lf 125354929586206) (lf 105014031999119) (lf 105014031999119)) (lf 69823216705591) (lf 123709622395033) (lf 8523833435))) (node (node (node (lf 9463472261) (lf 3260709) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 12214689846) (lf 97318121808009) (lf 97318121808009)) (lf 8486430125394151096454) (lf 9003074085041039229124)) (node (node (lf 82209907356971112272592904) (lf 3342691) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 132504104607917) (lf 14362173526) (lf 132504104607917) (lf 132504104607917)) (lf 13893165199) (lf 1941613)) (node (node (lf 118208171532435) (lf 11275534360) (lf 118208171532435) (lf 118208171532435)) (lf 1116992775226982552) (lf 103367511432038389123694614) (lf 1728691)) (node (node (lf 35736342732825) (lf 13422362659) (lf 35736342732825) (lf 35736342732825)) (lf 1581121) (lf 16980386011) (lf 8523833439))) (node (node (node (lf 4765048839) (lf 3424565) (lf 4765048839) (lf 4765048839)) (node (lf 1433763) (lf 136352327729216) (lf 1433763) (lf 1433763)) (lf 128107132035271) (lf 131407143297191)) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 15772450916) (lf 12550824083) (lf 12550824083)) (lf 123709085573265) (lf 62129856897103)) (node (node (lf 10330573011789929414664) (lf 138548666662936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 9224227824150620029082) (lf 53332287348809) (lf 16980549861)) (node (node (lf 106113677893777) (lf 16643981347) (lf 106113677893777) (lf 106113677893777)) (lf 811075) (lf 1135030266031079580) (lf 8389599345))) (node (node (node (lf 9739988966106397196292) (lf 3522881) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15906349229) (lf 16107044931) (lf 15906349229) (lf 15906349229)) (lf 1679555) (lf 66527500738633)) (node (node (lf 83418980840616371454885892) (lf 3441021) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11437260579116744491030) (lf 1032299) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6107603027) (lf 8892402629997261095088)) (node (node (lf 981871590655615122) (lf 10469859356) (lf 981871590655615122) (lf 981871590655615122)) (lf 139101174472885) (lf 123709622509781) (lf 7986667575)) (node (node (lf 55528894341157) (lf 15436415078) (lf 55528894341157) (lf 55528894341157)) (lf 125908377215173) (lf 123710025162959) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3522841) (lf 1335431) (lf 1335431)) (node (lf 127004935774343) (lf 136351522422836) (lf 127004935774343) (lf 127004935774343)) (lf 98531217785703672605851654) (lf 8634112179769926238370)) (node (node (lf 17043571204103) (lf 3359063) (lf 17043571204103) (lf 17043571204103)) (node (lf 8781505959783715618958) (lf 123159530176596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 15906480269) (lf 136905372803241)) (node (node (lf 47830433718279) (lf 117657408552976) (lf 47830433718279) (lf 47830433718279)) (lf 12953493657) (lf 119311307415701) (lf 2007267)) (node (node (lf 8191210140627843104910) (lf 10604232734) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 69823216607263) (lf 9150593986187843240088) (lf 16980598971))) (node (node (node (lf 13221601413) (lf 3227943) (lf 13221601413) (lf 13221601413)) (node (lf 128104447385737) (lf 12214845494) (lf 128104447385737) (lf 128104447385737)) (lf 57729259986953) (lf 9003074083391570215076)) (node (node (lf 7674638247921714299016) (lf 3506533) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 132503030800529) (lf 138552827412566) (lf 132503030800529) (lf 132503030800529)) (lf 8781650092566125265038) (lf 139104396091621)) (node (node (lf 118209782210711) (lf 10201096216) (lf 118209782210711) (lf 118209782210711)) (lf 4094124083) (lf 135804250415255) (lf 8121131109)) (node (node (lf 53328528744465) (lf 14362001443) (lf 53328528744465) (lf 53328528744465)) (lf 4362575905) (lf 16980336797) (lf 69827243532351))) (node (node (node (lf 11208351879) (lf 3359031) (lf 11208351879) (lf 11208351879)) (node (lf 1053944579064430754) (lf 13423370312) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 119310502109321) (lf 9076843046387410583718)) (node (node (lf 46730922074131) (lf 3539315) (lf 46730922074131) (lf 46730922074131)) (node (lf 11363464594523139899412) (lf 15301853284) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 114912724066449) (lf 110621361578709332567638062)) (node (node (lf 14563877015) (lf 10940022812) (lf 14563877015) (lf 14563877015)) (lf 68723570860085) (lf 48934106505241) (lf 16443547829)) (node (node (lf 123708011454609) (lf 1032227) (lf 123708011454609) (lf 123708011454609)) (lf 1859779) (lf 53332690001999) (lf 8389533761))) (node (node (node (lf 110512261111943) (lf 3293511) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288719399) (lf 16912449603) (lf 3288719399) (lf 3288719399)) (lf 1794243) (lf 136904835916005)) (node (node (lf 117108525703317) (lf 3441023) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437512784544503480342) (lf 16107159664) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 14430150867) (lf 974965)) (node (node (lf 10477894764999764770828) (lf 10470015004) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 139100905971885) (lf 123709622509769) (lf 16577781975)) (node (node (lf 125906229469349) (lf 16644374648) (lf 125906229469349) (lf 125906229469349)) (lf 125907840311429) (lf 122609976598687) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3391773) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 12214362166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023060679) (lf 57731139018789)) (node (node (lf 113809185431687) (lf 3539287) (lf 113809185431687) (lf 113809185431687)) (node (lf 106114751783081) (lf 15772319828) (lf 106114751783081) (lf 106114751783081)) (lf 6375989319) (lf 893035)) (node (node (lf 47832447049751) (lf 131951059927056) (lf 47832447049751) (lf 47832447049751)) (lf 16711590041) (lf 1761367) (lf 2023651)) (node (node (lf 18144022470681) (lf 12080930868) (lf 18144022470681) (lf 18144022470681)) (lf 106115691372703) (lf 8255135771) (lf 8389615677))) (node (node (node (lf 7231862348606289805445) (lf 3195179) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8560081976655523119240) (lf 116561118134336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 99135164195684672269221896) (lf 57731273252903)) (node (node (lf 1204243) (lf 3457383) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 15033262176) (lf 3691421747) (lf 3691421747)) (lf 44535388905489) (lf 139104396091565)) (node (node (lf 7896026202252887867526) (lf 117657945423896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12819341499) (lf 9076770979996205891734) (lf 8389566517)) (node (node (lf 106113677910173) (lf 15301640227) (lf 106113677910173) (lf 106113677910173)) (lf 12953559217) (lf 16980385997) (lf 8523849825))) (node (node (node (lf 13356032135) (lf 3506487) (lf 13356032135) (lf 13356032135)) (node (lf 7315234853) (lf 14362894422) (lf 7315234853) (lf 7315234853)) (lf 8560262138234951729288) (lf 62129454243941)) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025196665124454420) (lf 138553901154406) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 132506252353737) (lf 131407143362735)) (node (node (lf 1269787) (lf 105563585773596) (lf 1269787) (lf 1269787)) (lf 33538661785629) (lf 53332287332377) (lf 8121147495)) (node (node (lf 319523) (lf 12886278208) (lf 319523) (lf 319523)) (lf 46734143692805) (lf 69825498701855) (lf 8120967233))) (node (node (node (lf 110512261243017) (lf 3457353) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154436111) (lf 116561655005256) (lf 3154436111) (lf 3154436111)) (lf 7315529805) (lf 132506789404873)) (node (node (lf 117110136283269) (lf 3244417) (lf 117110136283269) (lf 117110136283269)) (lf 100617327796375) (lf 14430134419) (lf 974947)) (node (node (lf 12684861595) (lf 100066161770526) (lf 12684861595) (lf 12684861595)) (lf 9298023808193998979228) (lf 119311441666201) (lf 8121147497)) (node (node (lf 125906229436549) (lf 105565196386356) (lf 125906229436549) (lf 125906229436549)) (lf 8412634141899923931268) (lf 6510338081) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 3457297) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 117659824472116) (lf 56628540203047) (lf 56628540203047)) (lf 56630151028807) (lf 15101272225)) (node (node (lf 42333143965709) (lf 3342667) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702695) (lf 13422649416) (lf 11879702695) (lf 11879702695)) (lf 14027432133) (lf 136905372803301)) (node (node (lf 17044108140563) (lf 98965710602256) (lf 17044108140563) (lf 17044108140563)) (lf 12953510057) (lf 12544182333624451366932) (lf 1007667)) (node (node (lf 86441664369572614550765582) (lf 116558836432926) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 69823350956087) (lf 119311307448473) (lf 1121531563521933528))) (node (node (node (lf 4630585349) (lf 3178789) (lf 4630585349) (lf 4630585349)) (node (lf 11342766217) (lf 123157516910646) (lf 11342766217) (lf 11342766217)) (lf 127007486173319) (lf 130307766132933)) (node (node (lf 927837190414786694) (lf 3490145) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 106114751766697) (lf 123159664394326) (lf 106114751766697) (lf 106114751766697)) (lf 14027448463) (lf 1958123)) (node (node (lf 118207768879239) (lf 86871619387416) (lf 118207768879239) (lf 118207768879239)) (lf 864791196094234776) (lf 103367511432038939215151126) (lf 2056371)) (node (node (lf 53328528793625) (lf 1597475) (lf 53328528793625) (lf 53328528793625)) (lf 864796144299327646) (lf 14967070875) (lf 16980598973))) (node (node (node (lf 4764803079) (lf 3457327) (lf 4764803079) (lf 4764803079)) (node (lf 1417379) (lf 12885778496) (lf 1417379) (lf 1417379)) (lf 114912455614661) (lf 108203214782563847118569510)) (node (node (lf 14161207443) (lf 3244399) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 15033417824) (lf 12148170899) (lf 12148170899)) (lf 123709085573321) (lf 9298226494919463764140)) (node (node (lf 48929945346057) (lf 15771828248) (lf 48929945346057) (lf 48929945346057)) (lf 16845889723) (lf 48934106603593) (lf 16712114405)) (node (node (lf 123705863954577) (lf 1925283) (lf 123705863954577) (lf 123705863954577)) (lf 565315) (lf 16980287645) (lf 8523751521))) (node (node (node (lf 13745036271621) (lf 3350935) (lf 13745036271621) (lf 13745036271621)) (node (lf 15906250925) (lf 15435874371) (lf 15906250925) (lf 15906250925)) (lf 745539) (lf 66527500755017)) (node (node (lf 46731190509573) (lf 3219847) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857884217955877012) (lf 16644923512) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8855446076609906966672) (lf 132507192107217)) (node (node (lf 102815008792731) (lf 117658213859356) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472891) (lf 53332287234073) (lf 8523800631)) (node (node (lf 1466531) (lf 14362673238) (lf 1466531) (lf 1466531)) (lf 117111747322053) (lf 105785658223678075989245982) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 12080472116) (lf 100617059377319) (lf 100617059377319)) (lf 56630687948871) (lf 6913040483)) (node (node (lf 918828892453732493) (lf 3473749) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040452263) (lf 138551887888456) (lf 16040452263) (lf 16040452263)) (lf 15906480325) (lf 136904835899561)) (node (node (lf 30238650343447) (lf 13087408144) (lf 30238650343447) (lf 30238650343447)) (lf 16711606441) (lf 12544308436063486509076) (lf 111830139851395718072385586)) (node (node (lf 7010483411371519295630) (lf 131951999451166) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 34638307647519) (lf 136904298930329) (lf 8523833403))) (node (node (node (lf 10000343173) (lf 3309861) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289445) (lf 131953610063926) (lf 128104984289445) (lf 128104984289445)) (lf 8486466157489704943750) (lf 9003074085041039229092)) (node (node (lf 88520417992845) (lf 3375461) (lf 88520417992845) (lf 88520417992845)) (node (lf 132503030833297) (lf 15772336214) (lf 132503030833297) (lf 132503030833297)) (lf 16040845519) (lf 68727060930661)) (node (node (lf 118209782145171) (lf 98966247473176) (lf 118209782145171) (lf 118209782145171)) (lf 1116998272919339160) (lf 119311441748167) (lf 9224480056518695862450)) (node (node (lf 53328528777241) (lf 13423108168) (lf 53328528777241) (lf 53328528777241)) (lf 35738356260897) (lf 15101288605) (lf 8523735135))) (node (node (node (lf 10134560903) (lf 3473717) (lf 10134560903) (lf 10134560903)) (node (lf 1532079) (lf 138551351017536) (lf 1532079) (lf 1532079)) (lf 114912455614601) (lf 9076870068535266394310)) (node (node (lf 1220629) (lf 3359091) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 131956697071716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 132505178595473) (lf 69826438291535)) (node (node (lf 10330573015638421454856) (lf 10201579544) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1548349) (lf 66526963769431) (lf 16980549845)) (node (node (lf 123708011454621) (lf 16644333688) (lf 123708011454621) (lf 123708011454621)) (lf 1614019) (lf 1826911) (lf 8389599329))) (node (node (node (lf 9740205138888510980100) (lf 3547567) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15906218125) (lf 16107724912) (lf 15906218125) (lf 15906218125)) (lf 1794253) (lf 66528037642313)) (node (node (lf 117108257235091) (lf 3539325) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578662) (lf 1925246) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 5704933395) (lf 1085498367919390896)) (node (node (lf 981886983818403986) (lf 131951865233436) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557073053) (lf 119311441764553) (lf 16712130791)) (node (node (lf 55528894275589) (lf 1376363) (lf 55528894275589) (lf 55528894275589)) (lf 117111478853765) (lf 123710025162911) (lf 3260675)))) (node (node (node (node (lf 1597575) (lf 3244315) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 138550545711156) (lf 127005875364007) (lf 127005875364007)) (lf 118211393167559) (lf 1876069)) (node (node (lf 25840603766799) (lf 3408215) (lf 25840603766799) (lf 25840603766799)) (node (lf 1450033) (lf 125358553464916) (lf 1450033) (lf 1450033)) (lf 1695823) (lf 132506789159081)) (node (node (lf 47832447000599) (lf 123154966773776) (lf 47832447000599) (lf 47832447000599)) (lf 16711688373) (lf 16443416773) (lf 2007251)) (node (node (lf 8191210140627843072142) (lf 1376291) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 96114251527134608856825886) (lf 9150562459341049888920) (lf 16846119099))) (node (node (node (lf 11074183301) (lf 3309863) (lf 11074183301) (lf 11074183301)) (node (lf 11879653513) (lf 12885450816) (lf 11879653513) (lf 11879653513)) (lf 44535120437257) (lf 9003074085041038983332)) (node (node (lf 7674638256168252850316) (lf 3539301) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132504104607889) (lf 14362329174) (lf 132504104607889) (lf 132504104607889)) (lf 1712209) (lf 132507057823949)) (node (node (lf 118209782145159) (lf 13087473688) (lf 118209782145159) (lf 118209782145159)) (lf 4228341787) (lf 9076798002144061571270) (lf 8121131093)) (node (node (lf 53330676293657) (lf 14362632278) (lf 53330676293657) (lf 53330676293657)) (lf 11806208975238779502624) (lf 15101239501) (lf 115457101795695841518534718))) (node (node (node (lf 13355835527) (lf 3408183) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 14227767363) (lf 1417261) (lf 1417261)) (lf 8560262142083443769540) (lf 9076870068535266164902)) (node (node (lf 46732801122323) (lf 3252619) (lf 46732801122323) (lf 46732801122323)) (node (lf 11363716799950764785700) (lf 15772467302) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 132506252353741) (lf 132507192058063)) (node (node (lf 10805780629) (lf 11275567132) (lf 10805780629) (lf 10805780629)) (lf 35738221977645) (lf 66526426882073) (lf 16443416757)) (node (node (lf 7084274890716363292816) (lf 1335422) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1613893) (lf 69825498701911) (lf 8389402689))) (node (node (node (lf 110511187370117) (lf 3342663) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228259887) (lf 16913031292) (lf 4228259887) (lf 4228259887)) (lf 1053962173398220994) (lf 128108608659657)) (node (node (lf 117108257235077) (lf 3506559) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282388647) (lf 138555109113976) (lf 12282388647) (lf 12282388647)) (lf 14698586323) (lf 958563)) (node (node (lf 10478020867438799962132) (lf 10940039198) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 139100905906333) (lf 136904298930391) (lf 16577781943)) (node (node (lf 125905424130181) (lf 16912810108) (lf 125905424130181) (lf 125905424130181)) (lf 125908377182341) (lf 1008928926708908190) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 3440925) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 13087719478) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 118210990497927) (lf 107598678076773038304280644)) (node (node (lf 96217938927759) (lf 3244383) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524493969) (lf 131955623329876) (lf 97318524493969) (lf 97318524493969)) (lf 7449862223) (lf 909419)) (node (node (lf 47832446984199) (lf 136349106503696) (lf 47832446984199) (lf 47832446984199)) (lf 12953395353) (lf 65427317907527) (lf 2023635)) (node (node (lf 18144022470673) (lf 12214255651) (lf 18144022470673) (lf 18144022470673)) (lf 106115691307167) (lf 1827035) (lf 8389500989))) (node (node (node (lf 1105927) (lf 3244331) (lf 1105927) (lf 1105927)) (node (lf 483373) (lf 117660629778496) (lf 483373) (lf 483373)) (lf 99135754491495030974873608) (lf 61029808365607)) (node (node (lf 1812127763) (lf 3506535) (lf 1812127763) (lf 1812127763)) (node (lf 3959857203) (lf 15772418144) (lf 3959857203) (lf 3959857203)) (lf 53331750395921) (lf 139104127590605)) (node (node (lf 7896026205551489900678) (lf 123155503644696) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12685107355) (lf 9076798002144061472918) (lf 7852564565)) (node (node (lf 123705863954589) (lf 15302156388) (lf 123705863954589) (lf 123705863954589)) (lf 12953559201) (lf 15101173917) (lf 8523849793))) (node (node (node (lf 7305658333200028598407) (lf 3522871) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094009357) (lf 15033172035) (lf 4094009357) (lf 4094009357)) (lf 8560262142083443769480) (lf 66527500755045)) (node (node (lf 29138736029701) (lf 3473785) (lf 29138736029701) (lf 29138736029701)) (node (lf 11363716799950764670996) (lf 15436071014) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 123709085524113) (lf 1080995317913796782)) (node (node (lf 17044376608787) (lf 10469531676) (lf 17044376608787) (lf 17044376608787)) (lf 68723570810925) (lf 66526426865737) (lf 8121147479)) (node (node (lf 417827) (lf 1376323) (lf 417827) (lf 417827)) (lf 55530236715013) (lf 69825364451415) (lf 7584096321))) (node (node (node (lf 6198790635083801870468) (lf 3490121) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7449468967) (lf 117661166649416) (lf 7449468967) (lf 7449468967)) (lf 5436448781) (lf 132506789404841)) (node (node (lf 6641530511650192507012) (lf 83572547584016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9076653868811560468630) (lf 14698569875) (lf 974931)) (node (node (lf 1302559) (lf 105563719991326) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 136903762043033) (lf 8121131113)) (node (node (lf 6641602578041397330052) (lf 12080144436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8412670170696942895236) (lf 12986944728738332016672) (lf 3178761))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3277077) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540137479) (lf 123157382692916) (lf 56628540137479) (lf 56628540137479)) (lf 56630687899719) (lf 15101206689)) (node (node (lf 9887797121270329483268) (lf 3375445) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16040468655) (lf 15772221512) (lf 16040468655) (lf 16040468655)) (lf 1712333) (lf 132506789388489)) (node (node (lf 30238247673875) (lf 100065222246416) (lf 30238247673875) (lf 30238247673875)) (lf 12953510041) (lf 12544308436063486623764) (lf 811091)) (node (node (lf 88521357615247) (lf 117658348077086) (lf 88521357615247) (lf 88521357615247)) (lf 69823350956079) (lf 136903762026649) (lf 2056315))) (node (node (node (lf 4630683653) (lf 3195173) (lf 4630683653) (lf 4630683653)) (node (lf 15637749927) (lf 125356540198966) (lf 15637749927) (lf 15637749927)) (lf 127008023044231) (lf 128108474179749)) (node (node (lf 26939175837705) (lf 3514795) (lf 26939175837705) (lf 26939175837705)) (node (lf 97318390276241) (lf 125358687682646) (lf 97318390276241) (lf 97318390276241)) (lf 14966972615) (lf 1925347)) (node (node (lf 118209782161559) (lf 10200834072) (lf 118209782161559) (lf 118209782161559)) (lf 1116998272919437480) (lf 103367511405016791359471638) (lf 1859795)) (node (node (lf 35736342749201) (lf 1335363) (lf 35736342749201) (lf 35736342749201)) (lf 864796144299262110) (lf 14698569883) (lf 16980484285))) (node (node (node (lf 2617434119) (lf 3375413) (lf 2617434119) (lf 2617434119)) (node (lf 1532077) (lf 15772155968) (lf 1532077) (lf 1532077)) (lf 119310502125765) (lf 128108608413863)) (node (node (lf 12013756563) (lf 3285391) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 126459138850916) (lf 12550856883) (lf 12550856883)) (lf 132505178595529) (lf 1957999)) (node (node (lf 10330320810210796666888) (lf 131951596797976) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550824091) (lf 66526426882133) (lf 16712114389)) (node (node (lf 123708011454623) (lf 16107044899) (lf 123708011454623) (lf 123708011454623)) (lf 581699) (lf 16980222109) (lf 8523751489))) (node (node (node (lf 40133852209157) (lf 3408193) (lf 40133852209157) (lf 40133852209157)) (node (lf 12684992677) (lf 15436636262) (lf 12684992677) (lf 12684992677)) (lf 12175328519692063703106) (lf 66528037642341)) (node (node (lf 46732801187861) (lf 3277179) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 16912449643) (lf 1499191) (lf 1499191)) (lf 1728595) (lf 1085498367919587536)) (node (node (lf 102815008776339) (lf 123155772080156) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021045) (lf 66526963769369) (lf 7986798679)) (node (node (lf 1859747) (lf 15033761888) (lf 1859747) (lf 1859747)) (lf 125907840344261) (lf 123710025195735) (lf 3195139)))) (node (node (node (node (lf 1597573) (lf 3473689) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 15772057652) (lf 127005338443943) (lf 127005338443943)) (lf 56630687883271) (lf 106993846205060452603936802)) (node (node (lf 918828892453707908) (lf 3490133) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040583343) (lf 13422805064) (lf 16040583343) (lf 16040583343)) (lf 13758931085) (lf 128108474212521)) (node (node (lf 47830836387863) (lf 109960827043856) (lf 47830836387863) (lf 47830836387863)) (lf 16711606425) (lf 14564368581) (lf 2023669)) (node (node (lf 8191075032088930599054) (lf 136350046027806) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 69823216672815) (lf 136903761928345) (lf 114248139091603012690067514))) (node (node (node (lf 11074084997) (lf 3162407) (lf 11074084997) (lf 11074084997)) (node (lf 11342749833) (lf 136351656640566) (lf 11342749833) (lf 11342749833)) (lf 1646665) (lf 8707908163813707907236)) (node (node (lf 6493974569610265067656) (lf 3391845) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 106114751733905) (lf 131955757547606) (lf 106114751733905) (lf 106114751733905)) (lf 14966972559) (lf 62129722662989)) (node (node (lf 100615985488007) (lf 100065759117336) (lf 100615985488007) (lf 100615985488007)) (lf 1531963) (lf 122610110881991) (lf 2007157)) (node (node (lf 53330676293661) (lf 14227767331) (lf 53330676293661) (lf 53330676293661)) (lf 4362592317) (lf 16980336853) (lf 8523735103))) (node (node (node (lf 11208302727) (lf 3506485) (lf 11208302727) (lf 11208302727)) (node (lf 1925295) (lf 12885934144) (lf 1925295) (lf 1925295)) (lf 119311039013061) (lf 9076870068535266394278)) (node (node (lf 15944596496403) (lf 3391859) (lf 15944596496403) (lf 15944596496403)) (node (lf 1482805) (lf 136354743648356) (lf 1482805) (lf 1482805)) (lf 123709085556937) (lf 69826438291503)) (node (node (lf 10330573015638421438472) (lf 86871887822876) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 35738222026805) (lf 53332287348761) (lf 16980549813)) (node (node (lf 123705863905425) (lf 16912449571) (lf 123705863905425) (lf 123705863905425)) (lf 1630403) (lf 53332690034775) (lf 8389599297))) (node (node (node (lf 92918464454791) (lf 3178821) (lf 92918464454791) (lf 92918464454791)) (node (lf 8707709976289488437388) (lf 16643981379) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1695939) (lf 13282160193960349040712)) (node (node (lf 117108525670547) (lf 3359103) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 136355548954736) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6107619411) (lf 1085498367650955440)) (node (node (lf 1286173) (lf 136349911810076) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 136903762043093) (lf 16712130775)) (node (node (lf 10773348923200854310916) (lf 1925288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 125907571875973) (lf 123710025097375) (lf 3293443)))) (node (node (node (node (lf 1335443) (lf 3277083) (lf 1335443) (lf 1335443)) (node (lf 127005338427527) (lf 12080627764) (lf 127005338427527) (lf 127005338427527)) (lf 127007486189767) (lf 57731139264549)) (node (node (lf 9961593105864873598982) (lf 3473751) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 35737416622097) (lf 126458065109076) (lf 35737416622097) (lf 35737416622097)) (lf 5436465223) (lf 136904835670185)) (node (node (lf 30238650327059) (lf 9664552976) (lf 30238650327059) (lf 30238650327059)) (lf 12148088985) (lf 14295802005) (lf 2007219)) (node (node (lf 8191210140077751713934) (lf 1376419) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115691405495) (lf 9150593986187708924056) (lf 1135045110511911098))) (node (node (node (lf 13221666949) (lf 3326247) (lf 13221666949) (lf 13221666949)) (node (lf 15637815465) (lf 13087801408) (lf 15637815465) (lf 15637815465)) (lf 57729259970569) (lf 1892455)) (node (node (lf 7674638256168252850312) (lf 3359079) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7084346957107568115856) (lf 125359358771296) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 53331750412305) (lf 132507057823917)) (node (node (lf 6715326495144419672198) (lf 109961363914776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8254873627) (lf 8191327264458147414166) (lf 8121131061)) (node (node (lf 88521357631641) (lf 15033172003) (lf 88521357631641) (lf 88521357631641)) (lf 12953575613) (lf 16980386005) (lf 8523849849))) (node (node (node (lf 11208417415) (lf 3424567) (lf 11208417415) (lf 11208417415)) (node (lf 4094009381) (lf 14228676692) (lf 4094009381) (lf 4094009381)) (lf 7969930299079227113608) (lf 9076870067985174806694)) (node (node (lf 15944596496389) (lf 3375481) (lf 15944596496389) (lf 15944596496389)) (node (lf 11363716799950764785684) (lf 131956831289446) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 123709085556881) (lf 132507192058031)) (node (node (lf 14563942553) (lf 98966515908636) (lf 14563942553) (lf 14563942553)) (lf 35738221977629) (lf 53332287332425) (lf 2023543)) (node (node (lf 1335331) (lf 12080971828) (lf 1335331) (lf 1335331)) (lf 46734412161093) (lf 53332690001951) (lf 8121098337))) (node (node (node (lf 110512261111941) (lf 3375433) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449485359) (lf 1032259) (lf 7449485359) (lf 7449485359)) (lf 1679437) (lf 128108608659625)) (node (node (lf 117110136316053) (lf 3539327) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819292327) (lf 16644030584) (lf 12819292327) (lf 12819292327)) (lf 14295916691) (lf 958547)) (node (node (lf 10478020865789331144716) (lf 11275583518) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 7084401006900703232156) (lf 123709622509721) (lf 16577650871)) (node (node (lf 125906229502117) (lf 1376382) (lf 125906229502117) (lf 125906229502117)) (lf 8412670172896167502018) (lf 1004422578034032798) (lf 3514795)))) (node (node (node (node (lf 872488965) (lf 3490077) (lf 872488965) (lf 872488965)) (node (lf 11342766245) (lf 109963377180726) (lf 11342766245) (lf 11342766245)) (lf 127007083520135) (lf 107598678076773038304280612)) (node (node (lf 113810124972175) (lf 3318163) (lf 113810124972175) (lf 113810124972175)) (node (lf 132503030849705) (lf 136353669906516) (lf 132503030849705) (lf 132503030849705)) (lf 14027448519) (lf 876643)) (node (node (lf 84023517546408279781031942) (lf 138548129792016) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16711688361) (lf 52232641372183) (lf 2023603)) (node (node (lf 53328528793629) (lf 12215148598) (lf 53328528793629) (lf 53328528793629)) (lf 105015911309471) (lf 1794259) (lf 14020088513050675347516))) (node (node (node (lf 1006706695) (lf 3260715) (lf 1006706695) (lf 1006706695)) (node (lf 483375) (lf 123158187999296) (lf 483375) (lf 483375)) (lf 99135754527523827993837576) (lf 108203214782563847118798918)) (node (node (lf 10134659219) (lf 3178857) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 131956428636256) (lf 3557187603) (lf 3557187603)) (lf 62128917192777) (lf 139104127590573)) (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (lf 16845873339) (lf 9076798001593970114710) (lf 7852564533)) (node (node (lf 106113677910169) (lf 15435874339) (lf 106113677910169) (lf 106113677910169)) (lf 12953460897) (lf 16980385949) (lf 8523817073))) (node (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (node (lf 7315234829) (lf 15033983072) (lf 7315234829) (lf 7315234829)) (lf 8560262142083443753096) (lf 57731273498697)) (node (node (lf 46730922074117) (lf 3506553) (lf 46730922074117) (lf 46730922074117)) (node (lf 12148170917) (lf 16107044971) (lf 12148170917) (lf 12148170917)) (lf 132505178546321) (lf 1080995317913600174)) (node (node (lf 32437673631771) (lf 13087506460) (lf 32437673631771) (lf 32437673631771)) (lf 68723570810909) (lf 48933972287513) (lf 8121147447)) (node (node (lf 811043) (lf 1597608) (lf 811043) (lf 811043)) (lf 55531042086981) (lf 69825364418639) (lf 14167666970339759226976))) (node (node (node (lf 1155085) (lf 3162443) (lf 1155085) (lf 1155085)) (node (lf 4228243471) (lf 123158724870216) (lf 4228243471) (lf 4228243471)) (lf 7315497029) (lf 136904835915977)) (node (node (lf 7822230220957885309074) (lf 85771570872336) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953510069) (lf 8043744303020015894674) (lf 974899)) (node (node (lf 52231030448159) (lf 10603749406) (lf 52231030448159) (lf 52231030448159)) (lf 69823350956091) (lf 123709622493385) (lf 13872496543863466164312)) (node (node (lf 8412526040113757855906) (lf 13087703092) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 8412670172895966150788) (lf 15101321433) (lf 3178765))))) (node (node (node (node (node (lf 1106053) (lf 3277079) (lf 1106053) (lf 1106053)) (node (lf 10846928735012479320070) (lf 125356405981236) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 47833655336967) (lf 1013431976446263456)) (node (node (lf 95118293082253) (lf 3391829) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 131954818023496) (lf 12819226791) (lf 12819226791)) (lf 15906513101) (lf 132506789388457)) (node (node (lf 47830433718291) (lf 105562780467216) (lf 47830433718291) (lf 47830433718291)) (lf 16711688375) (lf 102762974708232082422267924) (lf 811059)) (node (node (lf 122606352326799) (lf 123155906297886) (lf 122606352326799) (lf 122606352326799)) (lf 34638576148511) (lf 136904298930377) (lf 8523849851))) (node (node (node (lf 4630814725) (lf 3227941) (lf 4630814725) (lf 4630814725)) (node (lf 11879653541) (lf 126456051843126) (lf 11879653541) (lf 11879653541)) (lf 7896134315035445444742) (lf 130307497435301)) (node (node (lf 44531361882121) (lf 3539297) (lf 44531361882121) (lf 44531361882121)) (node (lf 132503030833321) (lf 126458199326806) (lf 132503030833321) (lf 132503030833321)) (lf 16040714439) (lf 2056427)) (node (node (lf 100615985488019) (lf 10939990040) (lf 100615985488019) (lf 100615985488019)) (lf 1116998272919437464) (lf 103367511432038939215052822) (lf 1859763)) (node (node (lf 18143888220177) (lf 1597603) (lf 18143888220177) (lf 18143888220177)) (lf 864796144030826654) (lf 15101288661) (lf 1139548161054703804))) (node (node (node (lf 4764917767) (lf 3391797) (lf 4764917767) (lf 4764917767)) (node (lf 1925293) (lf 131954281152576) (lf 1925293) (lf 1925293)) (lf 119311039013063) (lf 127008828350631)) (node (node (lf 14161240211) (lf 3342703) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 15301697636) (lf 12282388627) (lf 12282388627)) (lf 132506252353743) (lf 69826572574823)) (node (node (lf 10330573015638421454868) (lf 136349643374616) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 16845856923) (lf 48934106603545) (lf 16712114357)) (node (node (lf 123705863938201) (lf 16107462768) (lf 123705863938201) (lf 123705863938201)) (lf 680003) (lf 1008926177527169180) (lf 8523620417))) (node (node (node (lf 40133852274697) (lf 3506497) (lf 40133852274697) (lf 40133852274697)) (node (lf 15906218149) (lf 1925187) (lf 15906218149) (lf 15906218149)) (lf 1695949) (lf 62129454227529)) (node (node (lf 46732801122309) (lf 3416479) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307581975) (lf 16913358972) (lf 34638307581975) (lf 34638307581975)) (lf 5839167571) (lf 1085498367919587504)) (node (node (lf 120409073901723) (lf 125354795368476) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021021) (lf 66526426767385) (lf 7986798647)) (node (node (lf 1351717) (lf 15302197348) (lf 1351717) (lf 1351717)) (lf 112713432342661) (lf 123710025195679) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 131953475846196) (lf 127005875314855) (lf 127005875314855)) (lf 98530627489893313900199942) (lf 15504023779)) (node (node (lf 1171471) (lf 3539285) (lf 1171471) (lf 1171471)) (node (lf 16040452239) (lf 117661971955796) (lf 16040452239) (lf 16040452239)) (lf 1941709) (lf 136905372803273)) (node (node (lf 30238247673863) (lf 116557896908816) (lf 30238247673863) (lf 30238247673863)) (lf 12953493673) (lf 14564368533) (lf 2056437)) (node (node (lf 8191210140627843104918) (lf 138549069316126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672799) (lf 8265118743802991411352) (lf 16980599003))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (node (lf 15637749925) (lf 138550679928886) (lf 15637749925) (lf 15637749925)) (lf 40136939708425) (lf 9003056068993060733092)) (node (node (lf 7674566190327676371080) (lf 3457381) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 132504104607913) (lf 136353804124246) (lf 132504104607913) (lf 132504104607913)) (lf 16040714383) (lf 110016824881924623630434348)) (node (node (lf 118208171532423) (lf 105563317338136) (lf 118208171532423) (lf 118208171532423)) (lf 4228358203) (lf 119311441649815) (lf 8389599349)) (node (node (lf 35736342700049) (lf 14228414548) (lf 35736342700049) (lf 35736342700049)) (lf 4362592289) (lf 14698586269) (lf 8523604031))) (node (node (node (lf 13355786375) (lf 3522869) (lf 13355786375) (lf 13355786375)) (node (lf 1925307) (lf 13422362691) (lf 1925307) (lf 1925307)) (lf 114912455598217) (lf 8781695141208057757862)) (node (node (lf 29138736029715) (lf 3506547) (lf 29138736029715) (lf 29138736029715)) (node (lf 33538661720085) (lf 138553766936676) (lf 33538661720085) (lf 33538661720085)) (lf 132505178579145) (lf 69826438094895)) (node (node (lf 10805780631) (lf 10469269532) (lf 10805780631) (lf 10805780631)) (lf 33539064504349) (lf 66526426882121) (lf 16443547861)) (node (node (lf 123708011454617) (lf 16912769148) (lf 123708011454617) (lf 123708011454617)) (lf 1728707) (lf 69825498701915) (lf 8389533793))) (node (node (node (lf 110511187370119) (lf 3211591) (lf 110511187370119) (lf 110511187370119)) (node (lf 1433647) (lf 16644595832) (lf 1433647) (lf 1433647)) (lf 1794255) (lf 132506789404901)) (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512780695877238806) (lf 138554572243056) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 5839151123) (lf 1085497268139327664)) (node (node (lf 85835946946058649289785356) (lf 138548935098396) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139101174472861) (lf 119311441764505) (lf 16712130743)) (node (node (lf 125905692598437) (lf 16107503728) (lf 125905692598437) (lf 125905692598437)) (lf 125908377247941) (lf 122610245099679) (lf 3326211)))) (node (node (node (node (lf 1597587) (lf 3375389) (lf 1597587) (lf 1597587)) (node (lf 127005875298439) (lf 105565330604086) (lf 127005875298439) (lf 127005875298439)) (lf 113812943986823) (lf 55531981545509)) (node (node (lf 87420906365063) (lf 3490135) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605713) (lf 14227955796) (lf 35737416605713) (lf 35737416605713)) (lf 7449747535) (lf 9150666052579048063176)) (node (node (lf 47832446984211) (lf 15771762704) (lf 47832446984211) (lf 47832446984211)) (lf 16711590057) (lf 9002984002601856041108) (lf 2056439)) (node (node (lf 1318945) (lf 12080021539) (lf 1318945) (lf 1318945)) (lf 106115691405471) (lf 6376087579) (lf 2072701))) (node (node (node (lf 13221798021) (lf 3162411) (lf 13221798021) (lf 13221798021)) (node (lf 15637749897) (lf 109964048269376) (lf 15637749897) (lf 15637749897)) (lf 99135754527527676485877828) (lf 57731273482279)) (node (node (lf 7674638256168252833928) (lf 3408231) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466419) (lf 126458870415456) (lf 1466419) (lf 1466419)) (lf 53331750395977) (lf 139104396091597)) (node (node (lf 7896026205551489900690) (lf 116558433779736) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 94905178124558541550665754) (lf 9076798002144061571222) (lf 8389566549)) (node (node (lf 88521357631633) (lf 15033720928) (lf 88521357631633) (lf 88521357631633)) (lf 12953575601) (lf 15101239453) (lf 8523849841))) (node (node (node (lf 13355901063) (lf 3473719) (lf 13355901063) (lf 13355901063)) (node (lf 3020201997) (lf 14362001475) (lf 3020201997) (lf 3020201997)) (lf 8560226109437932765320) (lf 1908841)) (node (node (lf 29139004497941) (lf 3408249) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716796102272647188) (lf 136354877866086) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 132505178579089) (lf 132507191861423)) (node (node (lf 7969714099905612644488) (lf 100066027552796) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723839311925) (lf 66526963769429) (lf 8523817079)) (node (node (lf 303139) (lf 12215189558) (lf 303139) (lf 303139)) (lf 55531042054213) (lf 69825498701903) (lf 8121098305))) (node (node (node (lf 110512261177481) (lf 3408201) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228243495) (lf 1597566) (lf 4228243495) (lf 4228243495)) (lf 5436448837) (lf 136905372803303)) (node (node (lf 117110136348821) (lf 3178881) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282290327) (lf 16912466044) (lf 12282290327) (lf 12282290327)) (lf 14698602707) (lf 958515)) (node (node (lf 10478020867438799912972) (lf 98966650126366) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 9298023808194401697948) (lf 136903762043081) (lf 2039929)) (node (node (lf 125905692565637) (lf 100067638165556) (lf 125905692565637) (lf 125905692565637)) (lf 7822338331541218279556) (lf 1843297) (lf 3547567)))) (node (node (node (node (lf 1409359877) (lf 3522845) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 116560447045686) (lf 92919941079177) (lf 92919941079177)) (lf 127008023109831) (lf 107598678058756990325784612)) (node (node (lf 113811198828687) (lf 3342687) (lf 113811198828687) (lf 113811198828687)) (node (lf 132504104607919) (lf 138552693194836) (lf 132504104607919) (lf 132504104607919)) (lf 14966989007) (lf 1007723)) (node (node (lf 118207768879251) (lf 9664708624) (lf 118207768879251) (lf 118207768879251)) (lf 16711688345) (lf 103367511432038939215151174) (lf 2056419)) (node (node (lf 18144022437905) (lf 12885426211) (lf 18144022437905) (lf 18144022437905)) (lf 105015642808479) (lf 2056411) (lf 16980599021))) (node (node (node (lf 1543577607) (lf 3309867) (lf 1543577607) (lf 1543577607)) (node (lf 10994736881380318609442) (lf 125357211287616) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 99135754527527676485877768) (lf 108203214782563847118798886)) (node (node (lf 12013707411) (lf 3211625) (lf 12013707411) (lf 12013707411)) (node (lf 3691405331) (lf 136354475212896) (lf 3691405331) (lf 3691405331)) (lf 53331750363153) (lf 8855504637150434525356)) (node (node (lf 18143619768329) (lf 126454038577176) (lf 18143619768329) (lf 18143619768329)) (lf 12819325107) (lf 1777753) (lf 7852433461)) (node (node (lf 123705863954585) (lf 15436374118) (lf 123705863954585) (lf 123705863954585)) (lf 869299194305052832) (lf 16980287693) (lf 8523817057))) (node (node (node (lf 40133315338247) (lf 3277117) (lf 40133315338247) (lf 40133315338247)) (node (lf 11879686309) (lf 15301640259) (lf 11879686309) (lf 11879686309)) (lf 745549) (lf 66528037642343)) (node (node (lf 46732801155093) (lf 3539321) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058213) (lf 16108052592) (lf 12685058213) (lf 12685058213)) (lf 132506252353681) (lf 1076488969238724782)) (node (node (lf 50029859676187) (lf 109961632350236) (lf 50029859676187) (lf 50029859676187)) (lf 95509714830349899919622172) (lf 66526426865689) (lf 8523800679)) (node (node (lf 1351843) (lf 13423149128) (lf 1351843) (lf 1351843)) (lf 55531042021381) (lf 69825364418591) (lf 14167657960940944228416))) (node (node (node (lf 15944059559941) (lf 3244363) (lf 15944059559941) (lf 15944059559941)) (node (lf 7449600047) (lf 125357748158536) (lf 7449600047) (lf 7449600047)) (lf 5167947789) (lf 136904835915945)) (node (node (lf 7822230220957885309060) (lf 10939924496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12282405033) (lf 1744981) (lf 1007715)) (node (node (lf 52231030431767) (lf 13087522846) (lf 52231030431767) (lf 52231030431767)) (lf 35738356211759) (lf 136904298930389) (lf 16712130777)) (node (node (lf 8412526040113556504708) (lf 109963242962996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1630279) (lf 15101321377) (lf 3244301))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x147a3c6c69f0f19 0x25b22a4c4050a92 0x139c2914af98b86 0x2bf647388ac95f7) (w 0x148629386fb0a41 0x52c40487f91122 0x2bfe06f82d48a4f 0x2242580c2b90e7e)) (q (w 0x2c1643a8b0391de 0x2024583c8ef10a1 0xae40a382ed1613 0x18ca586c0df1617) (w 0x7b2316c62d0e22 0x143f087e31046 0x44c2a381468c67 0x23404c80b0961f))) (q (q (w 0x2c0c404409988e6 0x52c589c5231623 0x148a58ac0670aa2 0xbb258bc6fd0e12) (w 0x2c6e08c8b198572 0x2c7627385430a09 0xb8a476c8ef11d9 0x4642924b1f845a)) (q (w 0x139c3b485431643 0x14d438d853a9647 0x14ee2f484130a6b 0x3e4592c3eb0a2d) (w 0x2ca606b82d4964f 0x1c2437a8b2b86aa 0x292419089d8965b 0x284c3588a06965f)))) (q (q (q (w 0x1ac45494b31941e 0x2bca599ca9b153e 0x263a59ac7470e9a 0x2cde5608a4b038a) (w 0x2ce618a831113b1 0x2cee1cb839b04a1 0x29f259ec60b0c79 0x2a2259fc58d0b16)) (q (w 0x2cfe59f8abf0b12 0x251c49a85871275 0x239c40c4b3f967e 0x284419089d49033) (w 0x224447788849683 0x26340e28a489687 0x236440d4b45957e 0x239c4324b479092))) (q (q (w 0x2d2e18f8b2e9693 0x2d2c5a6c31b13e1 0x6f44c34b2f965e 0x2d0c28341bd839e) (w 0x15145a8c51f169f 0x1c2a5a9c4e70e66 0x1e0a465c7f91196 0x1d143c14b558e82)) (q (w 0xc5418c89f096af 0x1dac33e878296b3 0x212646c884896b7 0x2d7653e85791545) (w 0x2d742ba858914f5 0x2d7e583884496bb 0x221a5b0c7050c3d 0x1a343144b6391ce))))) (q (q (q (q (w 0x27641848a1696cb 0xc1418d89d696cf 0xc0c4974b6996ce 0x2dae5b4892d1252) (w 0xb660bb8b4705b1 0x211a451c8a51145 0x5825a4c3b31692 0xb5a19ac599066a)) (q (w 0x14e22ccc7f3108e 0xc744a34b6d8832 0x2dbe5978929125e 0x206c444c8d91111) (w 0x14da5b8c1770a12 0xc3c4974b738bd6 0x28f25bacb391252 0x2d025bbca370b12))) (q (q (w 0x106c29a4b7996b2 0x2d4e3ad8b5296f7 0x2ad25bec21100b5 0x1ccc2844b7f8cb6) (w 0x25b419089529703 0x2e162cb85fa9707 0x254a151c2a304a1 0x25d25c3c9590636)) (q (w 0xbaa5c4c97b0636 0xb5a13cc27d04f2 0x1bdc1684b8b8572 0x1d0450942d185b6) (w 0x1fd440e42db8e8e 0x1d043a58a9c903b 0x27e418d89d4971b 0x3d45504b399672)))) (q (q (q (w 0x22744404b8f942a 0x2e4611f8465107e 0x140e28186f50a15 0x142e11f87f11081) (w 0x210642388e711ad 0x2bd25c9c7070c3d 0x120c22d4b958ec2 0x239c4234b9788b2)) (q (w 0x272c53780189733 0xc241908a2c94df 0x2e76452884c9737 0x141c16b8b9f911a) (w 0x2e8e39f82b91743 0x2e9645788c91115 0x252a5d3c61f0a0e 0x22325d4cb6f0f8e))) (q (q (w 0x1cfc5d04bab914a 0x28140e789f89743 0x71c0da8986975b 0x2ebe5b188d6836b) (w 0x22d25d8c5eb0a69 0xc844fa48b591de 0x2ed635886e49767 0x2bb25dbc5b108e5)) (q (w 0x1c242834bb98f8a 0x20fe41f823e9777 0x2ef64f28321157d 0x1b925dfc4a70dbd) (w 0x12242394bc18916 0x2f0e30384a50b36 0x1bba5e2c5bd1241 0x214a5e3c6b9054e)))))) (q (q (q (q (q (w 0xae442382ed0fe6 0x2f263ae87351716 0x25ce4b9897f0031 0x25fe20f841514f5) (w 0xc4c10c824b0595 0xbc25e5c1e1063a 0x23a25e6c7630706 0x2d5c53c4bcf9092)) (q (w 0x2d5a5e8c6450ed6 0x2f4420c8a8f0ed6 0x14fc32285630ab2 0x2f4e19089e297a3) (w 0x24e25eac20f13c5 0x2f5e5e8841917a6 0x2f665458555153d 0x2f6e49a8555126d))) (q (q (w 0x28e25eec38305d5 0x1f4c51b4bdf8fa6 0x2f6c18f8bdf0aaa 0x1e0c3a0874517b2) (w 0x19143b58bd117ae 0x2f7c54f4bd18a7e 0x14fc3c1831f0e82 0x2f442a0854d126e)) (q (w 0x22625e8c76b0c8a 0x2f5e42d85290fee 0x19143b58b5717a1 0xfa43174bd18a7e) (w 0x2f7e3c9872a97b3 0x1e0a5f0c70905a9 0x236442a4be38b02 0x23663bb8ba890ab)))) (q (q (q (w 0x20ec5f2c8d30fcd 0x99c3604be7800a 0x9425f4c6290c5e 0x21fa1b8c36506e2) (w 0x2f96232800517ca 0x147a5f5c2b905a5 0x18a25f6c7610ba6 0x1aec3154bef8d76)) (q (w 0xb243c8872a97e3 0x2fd615c82ea97e7 0xdcc1284bf78ec6 0x17145db4bf986ce) (w 0x6341a083a0976f 0x1fc43f743418326 0xb0e16180c88743 0x22b428087050c35))) (q (q (w 0x1caa3f7c7f3110e 0xf4c31447f1858a 0x229444b48ad8a02 0xc8a5fdc859112f) (w 0x2fda5fec2dd05e6 0x1e3c3954bf78706 0x1cfc072850497ff 0x28fc1eb8a369803)) (q (w 0x30163a187829807 0x285c603c31d13ad 0x302e3b4851e9813 0x28ec606c31d13c5) (w 0x30461a583be981f 0x1412605c4e71815 0x98c3724c1389ce 0x15b43c14c158dda))))) (q (q (q (q (w 0x2fec2904c178e8a 0x2c6e3b48b1a9833 0x306e3728c150d85 0x160422386ed1535) (w 0xa0c1108218983b 0x30865fd82ee983f 0x308e08982b90a42 0xffc3b085d313ae)) (q (w 0x308a612c9d513ea 0x21ea613c7610ba6 0x1ee44fa4c29914a 0x285c61189f89857) (w 0x20463fb8810985b 0x2552617c3d70a01 0x22244744c3181b2 0x1ee43e98a4c91d3))) (q (q (w 0x1261ac31d1867 0x18a23f3c7e90fce 0x202c0a647e98e86 0x30d661a89f4986f) (w 0x30e616b87090a09 0x30ee1438283077d 0x1bb261ac7b91869 0x58c0c74c3d8966)) (q (w 0x2f7e27b8bde82c7 0x30fe4ff83d7140d 0x94242dc7f710b5 0x37c5c54c41841a) (w 0x1fde3fb884e9887 0x213e1ef83d914fd 0x27525f3cbe7047d 0x20ec11f4c45863a)))) (q (q (q (w 0x311e38382ea9077 0x1fc243fc87f08c9 0x88412882190f22 0x7843768c150506) (w 0x312e18b89f29893 0x285452683551601 0x83c18b831d1462 0x22343fa884d13ea)) (q (w 0x2edc4b880d90a06 0xf345758ad107ae 0x2a3457b841f17a2 0x13e45f947f58832) (w 0x2fce3ed8af0911b 0x874526862b0d62 0x202a626c743063a 0x27d2423c84711ce))) (q (q (w 0x19143fa8af7189a 0x12241fb47f58c8e 0x2ff2626c7e9006e 0x2bf443b4bfd843a) (w 0x7f41208218989f 0x8740f08313060e 0x13fc62681fd93b2 0x8740fe4c4d843a)) (q (w 0x7ec0048bca83fb 0x1cac17982dd17fa 0x7f435d84730f1e 0x1f1c62686a104ce) (w 0x87402c81e1079a 0x1dac3c1852b0e82 0x107c20c86470c8a 0x1d0446c8c350fea))))))) (q (q (q (q (q (q (w 0x1cfc06f82d683fb 0x2f2e3b18bdc85bb 0x1d8c085838f1619 0x63c055803897bb) (w 0xcfc00c80fd032a 0x1e3c0b3872b0592 0xfd4239825112f6 0x138435c86b117ba)) (q (w 0x312437381ab090e 0x14ac110822312b2 0x1e0c5db852d0a5e 0xf345228a47142e) (w 0x13fc02c81e10bee 0x2edc4b540ab8e82 0x7f43e380aa97fb 0x30d43fa820f041a))) (q (q (w 0x2f4446c8419083e 0x1dac32286490c8e 0x7f63e389f88157 0x236461a87f50156) (w 0x21e2055c31d062e 0x313640688799192 0xb2a618c0df1861 0x68c5ee40c5818a)) (q (w 0x1fd43e180aa98a3 0x140a055c8d9186a 0x1fd2629c7f3110e 0x315646c8c350f86) (w 0x25d262bc0671201 0x316e4eb8c5997ba 0x312262ec6bd0c55 0x11cc4f78059090a)))) (q (q (q (w 0xbcc39586a70f1e 0x19143b58741079a 0x312620f86470c92 0x1d0462fc52b0f05) (w 0x3126322876b1892 0x30ec0cb8c5b13a9 0xc4c06281950f4a 0x86414382890496)) (q (w 0x2762143c05903c2 0x6ac4ac4c5b8f8e 0xa1c62d4c618366 0x1adc239878f0e56) (w 0x14b429789ef0dce 0x107c324876b079a 0x864141824d0e82 0x3154624805903c2))) (q (q (w 0x236461a87f50156 0x1e0c322864717a2 0x317c3a086450ed6 0x2ae322876b0e82) (w 0x12126cb631015 0x1fd2143c7e30fc2 0x83c4f9452d8f8e 0x292c18e89f28c8f)) (q (w 0x28ba296c52d0fc3 0x2ac29646478c8e 0x1412055c8d9186a 0x2112296c7f3110e) (w 0x2c4429247e39606 0x139c3b48113161e 0xffc0d986470fe7 0x312c50980df17a2))))) (q (q (q (q (w 0x1f8446c80ab1562 0x1fd661085248c8f 0x221e3b481130572 0x1414624c24d028d) (w 0x317e126850498ab 0x318e0eb81db05b9 0x191a632c3d30a01 0x83c4ec4647986a)) (q (w 0x31a6162834898cf 0x14940a386f118bd 0x78460f4c6b89ce 0x2ab40898a2a983f) (w 0x1643ed8c1f0dda 0x163c22388d90c92 0x1dac32387410f06 0x17dc27f80ab0c8a))) (q (q (w 0x2fb62738bec98db 0x83c1ff89e313ea 0x22440558bd118da 0x2f545e68a2098db) (w 0x2f4410083ff17da 0xbc437e82e8979b 0x2edc6188c6a85d3 0x1da45188aeb0602)) (q (w 0x2f3455984e70a4a 0xf34428889118da 0x163c20a8bd107fe 0x1dac32387410f06) (w 0x17dc27f80ab0c8a 0x25c2178c8d90366 0x28542738bb71802 0x1bf61808ab315d6)))) (q (q (q (w 0x307c37687db1455 0x1641e687c70dfa 0x10542238bd10c92 0x191c3a087830b1e) (w 0x13fc05586450ed6 0xbc43fc88850bee 0x2c3c06c8bfc8dfb 0x1bb43ed8aad15be)) (q (w 0x202437e82e5183e 0xf340d982f10ff2 0x111c46c864900b2 0x1d043c1858f082a) (w 0x2ac322876b0c8e 0x2932178c5f709fe 0x139c4438a150626 0x288237ec2011566))) (q (q (w 0x28c2443ca3b060e 0x1bf637e8a4d060e 0x2edc4fc8c0112b1 0x2ede5228a170602) (w 0x51c5e6c10d12f1 0xdbc61d81970372 0x27dc06f8c0112ae 0xc7418983070432)) (q (w 0x1fe44048885176e 0x221c2738bed1122 0x2f4437e81e1079a 0x30ea448c3ff00b2) (w 0x283a5dbc36f0372 0x8042e98c230f86 0xc7418989e30ec6 0x2fb618b89d897ab)))))) (q (q (q (q (q (w 0x2f5451d85d3185a 0xb943b18c1f0dda 0x105417886fd1122 0x1d043c1858f088e) (w 0xffc27f80ab0c8e 0x16410085f70ed6 0x23645e886490c8a 0xbc62c084268157)) (q (w 0x2762223c0650299 0x1f1c4fa46478fb6 0x22463e38aa08dfb 0x109a5eac6fd13b1) (w 0x1b843768c1d093a 0x174c5784bfd879a 0x28ac50787691846 0x1e0c28c8bfd07fe))) (q (q (w 0x1f6c5264c1d8e82 0xc5c1108c1d0f86 0x1641008bd5041e 0x2ac46c8bd10c92) (w 0x28e260ec6450ed6 0x28ea611c0ab0fb6 0x3074611856d0fb6 0x1d04322876b0f06)) (q (w 0x2ff65fe8aac9847 0x305c616c8911471 0x1641108c2317fa 0x1dac3c180ab0c92) (w 0x2ff660e87410c8a 0x2ff44f0856d13c5 0x1dac3c180ab183a 0x278a5fec7410c8a)))) (q (q (q (w 0x1d043c1856d184a 0xc74189830713c2 0x1914100876b17fa 0x2ff605588d917a2) (w 0x2ff418b8c3513e5 0x308e1f9862e983b 0x532612cc35153d 0x21441774c3b81b6)) (q (w 0x2ac61247f98ff2 0x309c51740ab97fa 0x2e7416a48519562 0x4040c94b9d901e) (w 0x278c2e989f4984b 0x13d4163872a984f 0x319e6338a16858f 0x2bda635c30b13e5))) (q (q (w 0x284c635820110a2 0x2f441ff841f186a 0x214660e8bfd11b2 0xf343c18c1705e1) (w 0x1dac05588510e8a 0xc34055c64500b2 0x1ddc3e38b4a85e3 0x1da43fa46458156)) (q (w 0x214619082188feb 0x1caa46cc4f10a6d 0x28a1a3c347068a 0x9141bc40a38512) (w 0x1ee4526437786ee 0x1640f0885086f3 0x19144fa40ab8156 0x2ae17880ab041a))))) (q (q (q (q (w 0x280a178c7d11455 0x19164958a010a8e 0x51a428cb5f05a9 0x122c3154b4b9612) (w 0x16dc4b84bd18c5e 0x3076278851697fb 0xe7409381650329 0x31ae383861c986b)) (q (w 0x31b637684870dcd 0x31be20f84150b1d 0x1eca3f9c5470fe5 0x148237fc63d0dfe) (w 0x31c62a884050bbe 0x31ce29287050c79 0x2d263ac0d912ad 0x57c5c84c778136))) (q (q (w 0x183c328415f82ba 0x14ca63cc76b0ce2 0x17942994c7b8bd2 0x13e429c4c7d89ee) (w 0x141263fc7750256 0x320e57d8c819686 0x942642c8a51175 0x141a1b0c36106d6)) (q (w 0x28fc601836b8e76 0x21ee642887a990f 0x10f2642c4a70db9 0x183c3264b05960a) (w 0x2c745a185249913 0x139c3b284050a86 0x23a6474879c9917 0x186a458c8a51161)))) (q (q (q (w 0x232445c4ba5974a 0x32362f586069173 0x131c647c5e90c0d 0x2440498be69923) (w 0x6040c1815d02b6 0x2e7c28440918336 0x22be46488ae8127 0x2f9e10083ff0ca1)) (q (w 0x2362649cb0311a9 0x2ebc2824c958ad2 0x326635887a6992f 0x326e5568405150d) (w 0x194264ec7b5153d 0x3d428b4c9f809e 0x3286260844081eb 0x328e34284d90dd9))) (q (q (w 0x12652c4910119 0x2040af43a18742 0x57e0cd817302ee 0x28c2653c5e50a69) (w 0x131c3764ca98f6a 0x32b6305863e9957 0x21a2657c33d0e55 0x182c320486990d6)) (q (w 0x32ce3c287a69963 0x2a22458c8b1101d 0x3c09b4cb58aa2 0x10bc28341378276) (w 0x1cbc2a28c128277 0x1acc1f28628996f 0xdb41b182509973 0x32f6307864a9977)))))))) (q (q (q (q (q (q (q (w 0x2e52641c4e71905 0x1f5c5784b958eb6 0x1f5c5774cbf8f82 0x1c7c3184cc18f9a) (w 0x1f243de8af69987 0x2a2c1eb8ace998b 0x28e02880a2998f 0x1e52165c1e30595)) (q (w 0x1a8c36f47958d4e 0x10ae1e6842a8dbf 0x10a236dc6a30db5 0xf443084429879a) (w 0x109e1e684268c23 0x13f21fac3cb07e9 0xf2c1fe44fd879e 0xfde1e583f687fb))) (q (q (w 0xfea1fcc3cb07f1 0x15c429d43fb8796 0x8660f082188a77 0x1b7210dc1e10435) (w 0x1a8435f46dd8d46 0x1b0635086c08d7f 0x7ea361c6a10d85 0x77c0ff41fb83be)) (q (w 0x2efe3518bbe83ff 0x31260bc76d182d 0x1a8c64240c5868a 0x1abe34c86ae868b) (w 0x822103c1d9040d 0xf0c1f0420983b2 0x103e1e2840e87c3 0x1b42208c3c50821)))) (q (q (q (w 0x1a74306469b8d36 0x7b60eb81ec8c1b 0x310a368c7351715 0x1d245f84b8b8e7e) (w 0x2f663a78bd897e3 0x308a621c74918b9 0x1d4c07a4c238e9e 0x15263b2854881eb)) (q (w 0x141262ec10d18e1 0xf2c5e14c718e6e 0x1bfe3af86fe9787 0x18ca04cc0130131) (w 0x1fb4002463383ae 0x1f963f280048fdb 0x8fa002c7eb0009 0x20e411f47eb906e))) (q (q (w 0x8fe41e823e906f 0xcda140c8430501 0x21f4232433790ba 0x20f644084649073) (w 0x1832232c88308c9 0x2334385460d9152 0x2176468870a9087 0x1e32385c8cf0e15)) (q (w 0x23bc19b478d91ca 0x210e4738842866f 0xa02401c8c91005 0x229440742819192) (w 0x20864528820901f 0x20b240fc86b103d 0x23843f5482d91c2 0x20e647088388fd7))))) (q (q (q (q (w 0x1f92412c8e31049 0x238c41b47e591c6 0x209e4698826906f 0x20a2418c8d31061) (w 0x23140024829918a 0x8fe462823e800b 0x21c2400c89d1001 0x22743f6486b913a)) (q (w 0x20f644e883c8fdb 0x6241ac8631069 0xf3c00c446d88da 0xf2e1e58018879f) (w 0x62431c9a30031 0xf3400c43c18782 0xf461e88018879b 0x62234c4690031))) (q (q (w 0x277400c447188e2 0x21f6530801890e3 0x62440ca510031 0x28d400c488394aa) (w 0x22965398018913b 0x62454ca770031 0x296400c48c594d6 0x233650d80189193)) (q (w 0x62467ca650031 0x297400c48d19266 0x23864fe801891a7 0x62471c90b0031) (w 0x5c239401992ba 0x23964d38472802f 0x11ca006c00d08e5 0x270c47240138026)))) (q (q (q (w 0x18460f2861088e7 0x218a062c1e30189 0x26941e041e383aa 0xf460f283d08783) (w 0x21c2306c1dd0c19 0x26ec43e4863932a 0x21f64d5888090e3 0x2272440c9af1105)) (q (w 0x273c45248839342 0x22964e988a8913b 0x2322454c9c71189 0x267446648c59366) (w 0x23364df88ce9193 0x234a467c92711a1 0x266447048d1936e 0x238647f88e291a7))) (q (q (w 0x26200cc9510031 0xd5c4b74099800e 0xfa422e48e386aa 0x29ba472c4d90d0a) (w 0x2b8c0068013002e 0xe0408c82ec91cf 0x23fe3b9865091df 0x216c176490b841e)) (q (w 0x25461c78b1a9267 0x116a4aec84105a9 0x29e24d1c4d90d26 0x2a4a4d2c5450a9e) (w 0x28224d3c7330e62 0x2a324e1c9ff080a 0x281a4eecad107ae 0x2bc24feca0f0cca)))))) (q (q (q (q (q (w 0x28aa50dcad10cca 0x2b4251aca250cca 0x29fa528ca8d0cd2 0x287252ac6650cd6) (w 0x2bda52cca250cd2 0x2bea52ec7cd0f82 0x281a530c75b0a8a 0x281a532c7310e6a)) (q (w 0x2a2a535c9ff0cd2 0x2dc2539cacf0cd2 0x29de39d83df00fe 0xe0415c88511635) (w 0x33262ac8a9c990b 0x2f9627584e917c9 0x140a665c0d90a05 0x333e0a68ccd849a))) (q (q (w 0x2eec16a4cd181b2 0x1f9a669cb9916c6 0x1c8429c4cd5820a 0x474002880699af) (w 0x201e15f82ec823b 0x9c2814cd9820a 0x28c41cc899099b7 0x1c2437d82ec99bb)) (q (w 0x20245b18b070a0a 0x337e08581471016 0x2012670c70905d9 0x105c22a4805800a) (w 0x17c42f788e699c7 0x33606687ec99cb 0x3400980171105 0x3400988a499cf)))) (q (q (q (w 0x1b1c31e4ce995d6 0x18744dc4ceb8c16 0x3352676c1d703ba 0x4cc4524cd5821e) (w 0x33c608582ec99df 0x186a5bdc12f16f5 0xf2452f8a710d56 0x8fc4304cf38786)) (q (w 0xefa1c9c32f0726 0x32c28b486186f6 0x2c9e3a98b2699eb 0x29ba67bc05d0289) (w 0x140267cc129025e 0x1aba67dc3c70786 0x1abe34c88391182 0x14ca41ccb3b077d))) (q (q (w 0x14da460c7710832 0xdc267ec4f10ad6 0x33fe0f086a30516 0x1902074c80501d1) (w 0x22bc46d4047808e 0x182c3be861d100b 0x2f92680c7310eb2 0x33ec282850307ba)) (q (w 0x341624d863c9a07 0x237a023c045008d 0x1df40a58d079022 0x26440e088389a13) (w 0x20e64e98aeb123e 0x2cea685c60b0c35 0x10643254d0d8d72 0x344626e84569a1f))))) (q (q (q (q (w 0xf2a658c7591961 0x12fc2204d13806e 0x5c00988709a2b 0x15ac5b64d17801a) (w 0x1d646564d1989e2 0x344e0ef8d129a37 0x339a68ec1010a69 0x11e43f74ce7948a)) (q (w 0x1f2c525447788ee 0xacc48244798fb2 0x1a7430d47ef9456 0x42c1774d1f8d32) (w 0x27426580b29a43 0x1b4c20f84b09a47 0x34962f8809d0996 0x9b2693c0170799))) (q (q (w 0x1bba043c0870d72 0x1932686c3bf1a1a 0x2312694c6d50426 0x2aac00b800d0026) (w 0x34ae27485009557 0x34b667c8ce50a69 0x34be15981c1077d 0xacc26e81c11a19)) (q (w 0x15ac27888c09a1b 0x19e420c845a9a63 0x34d636287b29a67 0x133c4734d378e06) (w 0x12241fc4d39898a 0x1e443d34d3b8a2e 0x34fe0098d129a7b 0x21fa6a0c00d07f1)))) (q (q (q (w 0x33a22e7c5d70b9e 0x14f2674caeb002e 0x17c46734d438e4a 0x203c0a24d458bde) (w 0x9426a4c8591a8f 0x19426a5c2a9053e 0x14e26a6c53d0e4a 0x2bf430d4d4f884a)) (q (w 0x104c20d8d269aa3 0x5c00988a89a4f 0x3bc1e64d5395be 0x355e1f3845c9aab) (w 0x35665cb83fd08b1 0x1944325828b0431 0x184635286109ab7 0x1a9622d802f08a5))) (q (q (w 0xba26aec3fd08a5 0x3bc28b4d5f960e 0x358e2cf87949ac3 0x359620d81330a69) (w 0x2ca6b3c4f9079d 0x26126b4c2a10136 0x19c68a4d6b8216 0x34162018d049a2b)) (q (w 0x35b62b285631511 0xbb267dccfb14a5 0xfe26b7c10b0702 0x80c1754d718916) (w 0xbba1bfc76706fe 0x1fb466a8d73840a 0x18f26bac83f1076 0x293a24ac497092a))))))) (q (q (q (q (q (q (w 0x125e1e283c3086e 0xa605a80290165 0x35de1ef80dd0a05 0x320a6bac7671ae9) (w 0x341e64d798e66 0x145c2d985a7017a 0x130c3034d7b80ae 0x27d26bfc5ed1afb)) (q (w 0x27ba6c0c9f30f6e 0x1edc4f94d838f8a 0xe8c12583a69b0b 0xe9e252842a8747) (w 0x27ba6c3c7450a2d 0x1f144fa4d898f7a 0x36363e689f29b17 0x27d26c7c7c113e9))) (q (q (w 0x172c28f4d918f76 0x36566c489f49b27 0x27ca6cbcd8313e9 0xf5c21e4d998f6a) (w 0x15d40908b729b37 0x327e0268c9e9b3b 0x27ba6cfc6b30ddd 0x19944f74da18f86)) (q (w 0x1bc1e74da393ce 0x1b24201863c9b4b 0x36a637d85049b4f 0x36ae4ef866313d1) (w 0x36b6143886d07c1 0x36be35a81f50c55 0x27926d8c66b13dd 0x1f6c4f74db38f72)))) (q (q (q (w 0x192c055864c9b6b 0x30be39d8c2e9b6f 0x1fa26dcc60f0c55 0x332a6ddc6710c1e) (w 0x10142904dbd87ae 0x19c43078db69b7f 0x9643574dc18ed6 0x370e413887e8d5f)) (q (w 0x2e9a6e2c7611905 0x5640b94dc787ae 0x32860338ca09b93 0x31ce58188b518e5) (w 0x141a6e5c4d90ddd 0x15746de4ba5974a 0x37361eb85029b7b 0x13643034dcf8aaa))) (q (q (w 0x14926e9c5711ba3 0x19c4844dd58226 0xf1425984df0872 0x2c1c46a44398786) (w 0x1d0c307872a9baf 0x376e18e89da9bb3 0x27ec6eec31713b5 0x33460d58cd09bbf)) (q (w 0x1564666cccd028d 0x29d26f0c0d90356 0x1f1c5194de38f76 0x379e06b81469bcb) (w 0x6cc0a34de98356 0x37b606c87f29bd7 0x37526f7c69113b5 0x1da41e383c50a8e))))) (q (q (q (q (w 0x37ce5cf82d49be3 0x29d26fac0e51802 0xc6c4ed4df78f7e 0x37ee3da8a749bf3) (w 0x186a6fec35512b5 0x1ac452f87310cd2 0x37fe1e483c30d52 0x2c82700c4d9149d)) (q (w 0x192a590c3c7078a 0x27c0c94e03882a 0x343e3b88d0e9c0b 0xf02703c7c114e9) (w 0x131c1e0c017001a 0x2e02704ca67090a 0x3941aa82d5173e 0x1ccc1e183c70572))) (q (q (w 0x382e7038a329703 0x29c4706c5b514a5 0x64a707c72f0e66 0x35f2251c6070946) (w 0x39416a4d7d8bd2 0x1df4402861e9c23 0x384e13381fa900b 0x2db26fccdf91c15)) (q (w 0xfa428b4b6d8ee2 0x38162f68e049c2b 0x35726fbcdf714b5 0x15c435b8d5d8d4a) (w 0x256a70bcdcb09b2 0x209c0f64e198b6e 0x10e621c8e009c37 0x256a499c9331131)))) (q (q (q (w 0x22c01c4e018b7a 0x232c3b18a748117 0x1e161e483c70f0a 0x181a70ec067199d) (w 0x1fdc4594e1f8992 0x14dc25285389167 0x1db42b685369c43 0x232c42282d49c47)) (q (w 0x2dce2b98b729c4b 0x2c6a713c2b919e1 0x1dac3c14e2990b6 0x39404982d49c57) (w 0x24e1e183c70e7e 0x145a665c5591995 0x19f45cb4e2d8912 0x1eec5194e2f8832))) (q (q (w 0x1dac33b87829c63 0x38d63388e2a9c67 0x294a71bc38f1c4d 0x386606f80d71c32) (w 0x38e629980570a6d 0x22d471dcceb14e9 0x38fe3db8a749c7b 0x24c2210c4210a69)) (q (w 0xc844984e418aba 0x39161ab8b009c87 0x1e0a723c82110b1 0x392e3a08e498eda) (w 0x4a726c5770f05 0x14e429a849f09ee 0x1db42bb845b172e 0x1e0a026c04d00aa)))))) (q (q (q (q (q (w 0x18aa5cbc76d0ae6 0xfdc3174e4f8d62 0x1d0c64f8d589ca3 0x10743c187110e8a) (w 0x394e3b580070cfa 0xf1c39f80df0a0d 0x313c6794e558786 0xf1452f8667086e)) (q (w 0x39546ef4c4f8786 0x39566f8889316c6 0x52a72bc2df0c55 0x37c47064e5980ce) (w 0x29d46ed8de49c1b 0xae439c82d49bb7 0x38563a78e149bcb 0xf1c06c8b4f1be1))) (q (q (w 0x1c8471c4df18786 0x391c1764e5b8e2e 0xae44214e478302 0x2dee2f58b7a9cbb) (w 0x10e424b866b14d1 0xb5221cca4f0966 0x16dc67d4e5f8572 0x37ee6fd8a709cc3)) (q (w 0x224c4ad8b631cc1 0x294c6ea87331be2 0xf142b8857d14ae 0x14fc50c875d078e) (w 0x398e2da8a709be3 0x37fc732c2af0ddd 0x195c3358a6913b6 0x235c21cc4390efa)))) (q (q (q (w 0x222c5b18879115e 0x235421c4dff949e 0x22545818afd10f2 0x15a452b8dd51126) (w 0xf1c1e28dff19f6 0x293c50c853f0eba 0x37ec7038a331be2 0x37e449844399c1e)) (q (w 0x4c70444398872 0x24c40df897c99f7 0xf1c1e28dd51642 0x37c63ae877c9643) (w 0x37e64ed830f1c15 0x34f21e0c0130781 0x299c67d4d3d8d62 0x37fe2428cfb898e))) (q (q (w 0x295c4be81190a51 0xf1c1e28c910bda 0x299c1e04e078b96 0xf0470386068783) (w 0x16d46fd4e079bfe 0x16d46f18a709c13 0x108609184209bc7 0x382e39985450ef9)) (q (w 0x18ba707c4f51c29 0x1f245384e678c1e 0x39ae5d7877c9cd3 0x297c64cc7491931) (w 0x39b6335866914d2 0x117452b8b211785 0x298c03c89a31a66 0x136452f865b13b6))))) (q (q (q (q (w 0x195c3ae8a671932 0x1e32590ce6d149e 0x19943de81ed1052 0xff2001c4630006) (w 0x1d422984638b72 0x375452b8d330832 0xf1c1e28b211262 0x196c53186570eba)) (q (w 0x136464c8a5f13b6 0x38023c6ce6d149e 0x1e143c6482981ca 0x2d8c58188d70efa) (w 0xf1c4148507110a 0x1cd415c875d0786 0x10e46fc8a5313f6 0x37cc28347859432))) (q (q (w 0x2c861e183c70f1b 0xae43c2834b1052 0x37e44fd87351432 0x2c0c703478594a6) (w 0x16ec73085ab110a 0x394498895b039e 0x20a639a875d01be 0x2c8444287991195)) (q (w 0x1f3451988290a0e 0xf0c1e3878514e2 0xae421c875d0792 0x37e44fd87351432) (w 0x17a41e0478594a6 0x16f473448298bca 0x1df26f9c78514d2 0x232c46b86d10006)))) (q (q (q (w 0xd741a783590fee 0x2c84447888516c6 0xf0c1e380e50a0e 0x1cd415c875d0792) (w 0xc6f9895a8007 0x2864529878514d2 0xe7048df913f6 0x1e1653487c91cc5)) (q (w 0x73c4ad8b811465 0xd740494b21838e 0x29c46f9c95b1703 0xf02700c5b90b76) (w 0x38046fd85a9191e 0x157c52b89311642 0xae47048a530a8a 0x156c2618a4e9643))) (q (q (w 0x16d42d48a530782 0x16ac1e04c8f890a 0x2e04527895b0986 0x323c53884850ab6) (w 0x169c6ff87849703 0xae45908b8114a6 0x2c8603c845a8f0b 0x2e0608c8bd712a1)) (q (w 0x37e44fd87850005 0x181a001ca190872 0x38045294439839e 0x377c50c82b90b66) (w 0x38ea3c2c00314da 0x1a2c5318a5f0ece 0x28641e289db0cfe 0x195c45a800314da))))))))) (q (q (q (q (q (q (q (q (w 0xae41c182ec97af 0x27ec5198113191f 0xc8418b831d1262 0x1db453a8a5713b6) (w 0x16ac6f94df98eaa 0x232a6fdc3c11be7 0xae453a87630f0e 0x1d1c3a089fb14e2)) (q (w 0x2f5c6fc87830e5a 0x28641e483c7160e 0x29c25ebc00314da 0x1dac3c187411c7e) (w 0x297a6ffc00314da 0x1d043a18cf30cb2 0x216c6fc4e018e5a 0xf1c39c878710ba))) (q (q (w 0x24c2703c2b90792 0x225c4ed83211c1a 0x295c50c8df910b2 0x298c70087830eda) (w 0x29b45eb88ab1bfe 0x1d9c7038a710006 0x29b470087831432 0x22ac6ff8a630006)) (q (w 0xc5368ddf17ae 0x16f46fe4df994ea 0x1cf470c8cf305aa 0x1a2c4988a3314be) (w 0x22ac4228321063a 0x195c0018a6d17ae 0x276c50c82b91bf2 0x22ae0018a6d1bbe)))) (q (q (q (w 0x306c15c86d31bf5 0x1d0c4fd8a5314e2 0x1e0c3a387450e82 0x299e533876b0cee) (w 0x25f653a8b8112f9 0x172c1e383c50bce 0xf042f6897c9703 0x172c1e383c51702)) (q (w 0x1d9c6ef882914ae 0x25f60858d489053 0xb543a0835714e1 0x223c52b87f7172e) (w 0x1cfc06f85090fe6 0xc745198de314a6 0xf1c1e2893113b6 0x65c0018a6d0786))) (q (q (w 0x2e0650c89fb0572 0x378c1aa809314a5 0xc7c0e38a3312b6 0xae40018a6d1702) (w 0x37746f78a1913f6 0x299c53188290c0e 0x29b43c288ab14d2 0x37ca049ca190006)) (q (w 0x27ec5298a710572 0x1e0c18b87450e82 0xc5368a190d22 0x29a43e28a748f0b) (w 0x29b43c2831d1466 0x21d23c2c9db0006 0x24c4033843b1c7a 0x195c1e183c50642))))) (q (q (q (q (w 0x298c3b3868b14be 0x3904627443b8cfe 0x1d043a1832114a6 0x10ec3c1872d0e8a) (w 0x29a452789090877 0xf0467d84c30992 0xc5368a190f0a 0x1e164ed80930966)) (q (w 0x30a424b85511c85 0x10b4330863d1176 0x295c3aa83c9078a 0x298c53a86c70eda) (w 0x16a453844978ed6 0x130c4fd83c11c0e 0x286424b8a4f062e 0x1d544ed80930966))) (q (q (w 0xc536878514ea 0xc747188a708783 0xf045348cfb0b52 0x29b453a89db0126) (w 0x125c21d43c18006 0x29b450c89db14d2 0x133452784b30006 0xf0426a890909a6)) (q (w 0x395452b40938126 0x162c4988a190ae6 0x24c29f857f14a6 0xb4a001c00314da) (w 0x2e64169409386ae 0x356c02686508783 0x13633e84190eda 0x296a21dc87b0c79)))) (q (q (q (w 0x2da24bc0031bb6 0x522044c4d70112 0xc6fb4785849a 0x1b9a001c49714da) (w 0x114a24bc6ef0942 0x1314342882987d2 0x1b5c37348758826 0x1bc24f845490f7)) (q (w 0x14da455c1230a6a 0xc244ed48bb89ee 0x256e39286289213 0x1c943178e130c51) (w 0x136422e49fb8e26 0x293e0758e0e9433 0x1a6a52bc77505f5 0x1dd446c4a5f84f6))) (q (q (w 0x2426484800291b3 0x2a7a531c1650691 0x299e5458ab10a86 0x2bb452487d115e5) (w 0x285c0898b6e94d3 0x1a9424583fc9703 0x37c5874bd788a6 0x1b9c14f8cba989f)) (q (w 0xbba679c6b11932 0x5c4404cfb962e 0x376e54c8013001a 0x14d429b84251acd) (w 0x25c5be4d678ee2 0xa641514b7d884a 0x129c027842a8533 0x109a151c45308ba)))))) (q (q (q (q (q (w 0x3776326864f0ee2 0x1fc268cc7711a31 0xe345c847f18ee6 0x15fc5ab4ddf8712) (w 0x378e01b81fa96af 0x18f4320827b040d 0x37ce307890a9bdf 0xbb26d3c6611b4d)) (q (w 0xe82378c6f70de2 0x233a37bc0d301ce 0x250c0068013002e 0x13d407782c29bef) (w 0x130c26680129bf3 0x198c3358ad49bf7 0x37fe39a877c9bfb 0x1da4700cb1705d9))) (q (q (w 0x381e5818b070226 0x354e56f800d1aa5 0x223a704c1991bcd 0x19d46f94e0d90b6) (w 0x383e70d883a9be7 0x2c0c17780490a49 0x46c46f88d510b6 0x386e18b89929c33)) (q (w 0x24a718c7c713a1 0x264a049c1d703b6 0x1ce40494e3b8642 0x51c683877c8127) (w 0x38fe34989929c7b 0x187a720c7b51391 0x390e0ee81d707ae 0x33b272ac7bf13a1)))) (q (q (q (w 0x1efc4da4e618d52 0x341e683814c9cc7 0x2742644c2131911 0x2f2c4e84e698eae) (w 0x78a736c1db03b2 0x78e0068013002e 0x26b2737c7c113a1 0xc3c4c94e718b6a)) (q (w 0x2722739ce6f133e 0xbba70dce731c36 0x7d46214e738226 0x13c42b58e149ceb) (w 0x39e637a85229cef 0xfda036c06d16f9 0x139c4214b7d8916 0x7760ee81db0e6e))) (q (q (w 0x39ee0ed81d91ce5 0x3776327849d1bb9 0x264a73ec1a70299 0x3a064cf8e7f8636) (w 0x3a0e70d899706ae 0x386c4cb873905a5 0x3a0c0ed8b9903ae 0x193425384269d07)) (q (w 0x33b435589c49d0b 0x195c34586911372 0x33b670d89970e72 0x24e70d8093132d) (w 0x264a743ce851215 0xc744c94e898606 0x1f2c2db89b49d17 0x253c4c9831d1392))))) (q (q (q (q (w 0x24c4cf82d701ae 0x75c0ed8e83124a 0x26b470d89970e72 0x1e641694e839732) (w 0x3a3e18589929d1b 0x267c3e68e919392 0x39cc4cd4e899d12 0x214c0ed81d91d12)) (q (w 0x2fdc4e84e739d06 0x265c749c99f1d13 0x3a0c429899b1c36 0x39cc4928e7f03b2) (w 0x3a0c18489929d07 0x266a739ce73124a 0x1ed44e84e8385de 0x76418f8e929d2b))) (q (q (w 0x2722749ce1b132e 0x772749ce931d2a 0x3a4c4298b991d1a 0x265c39c81d703b6) (w 0x267a0eece731c36 0x7744cd87cd060a 0x3a3418689c89d1b 0x39ea0eec1dd1336)) (q (w 0x265c0eb8b8b16be 0x161c3c14e7b9c36 0x3a3e747899a9d1b 0x3a4e4268bab0a09) (w 0x249406f854718c6 0x1ce473984e703ba 0x14120eece1b132e 0x1cfc2a28e7381be)))) (q (q (q (w 0x3a562738e1b132e 0x267c4cd83ad17e9 0x265c0ec831b0612 0x1cfc2824e979c36) (w 0x253a74cce1b132e 0x26d474c80e50b7a 0x264c18d899f0fb2 0x265c2a281dd139a)) (q (w 0x3a5449284e71c36 0x124413586be9d2b 0x3a5674a89c89d33 0xb4c4928e971325) (w 0x1cfc0eb81db18c6 0x216c3fb8e1b132e 0x26e274ace95111e 0x2492721c9a91c86))) (q (q (w 0x3a5473d8e3b9c76 0x27347388e951d1e 0x170c4a741dd83ba 0x38c44da4e7b86aa) (w 0x38c6745899f03ba 0x39ee70d8e7b132d 0x398a0abc07902ad 0x77671889c903ba)) (q (w 0x3222718c7bf1391 0x7744e84c898ee6 0x1d043e889cc83bb 0x1d6c748899a9cc7) (w 0x3a220eec1dd0ed2 0x318c4cd8845160e 0x76419089250616 0x3a264c98e1b132e))))))) (q (q (q (q (q (q (w 0x264c745c691182d 0x7744d88e89135a 0x3a3e18e899e9d13 0x26c2744c9931d12) (w 0x33b2748c1dd182e 0xf02049c0931166 0x273473688531cf6 0xc2c4cf899b0126)) (q (w 0x1cf40eb81db063a 0x264c748868b1372 0x26c2049ce1b132e 0x271473181dd1c92) (w 0x1a5472143c19d12 0x26b439f86570d16 0x33b670d89970126 0xf042b987db1369))) (q (q (w 0x3a244e281dd1362 0x212c457899319da 0x265a1e0c9931d1e 0x24c4d68e1b18c6) (w 0x26d2049ce3b0782 0x27243ec83c18b7a 0xb5c072894f0126 0x76c04989c90e6a)) (q (w 0x265c3a589ad03ae 0x78a425ce811c36 0x39544e441e39382 0x49474149938126) (w 0x76c0ec8e690202 0x24c4e481dd1362 0x27243de89d083b3 0x1b7a676c9c50126)))) (q (q (q (w 0x38ee37386ef0942 0x390e0498e691391 0x267c0498e6f1391 0x264c4da4e559cfe) (w 0x39a601b83f69cc7 0x39be2af8e711369 0x24c4e487bf0781 0x134c37743c193a2)) (q (w 0x1b5c1284e7b8d6e 0x131c37786ed0d72 0x267c6a58e7b03c6 0x7543de87c1138a) (w 0x1e4404989c91382 0x24c7184e7f8f1e 0x27242af8e709c63 0x249471889b50126))) (q (q (w 0x11744d44e819caa 0x65c0a6805d086a 0x203c0ee89b11922 0x272439a82d7109a) (w 0x386c4cb81db0126 0x3a0e1e984c703ae 0x26f44dc86d319e5 0x15c44d486630cd2)) (q (w 0x26b40f185031d06 0x267c2dc85b50b52 0x37fc3de87c1138a 0x38c44da8e7f1d02) (w 0x26c44e081d50eae 0x235c4268bab03ba 0x253c06b82d71732 0x1cd472a89250782))))) (q (q (q (q (w 0x265c0ed80931392 0x7564e881d71c36 0x1c8464c8e610f4d 0xb4c42585370696) (w 0x216c3fb8afd03b2 0x75c0ed88df11ae 0x272439a81dd1362 0x195c70d89970126)) (q (w 0x390c3be8ced03aa 0x265c04989c90e6a 0x15d40ea86571c36 0x76673181dd1362) (w 0xf066768e3f03a9 0x212e0e684df0c0d 0x32442dc85a903c5 0x26c4731857519da))) (q (q (w 0x156c4d649b983ba 0x266c3ba85b503b2 0x26c44228b071cda 0x26a404989c903ba) (w 0x26e40e7899f0782 0x253c1aa82d31cc6 0x26e40e781c7133e 0x1cd40eb81db1cc6)) (q (w 0x386c4cb80931392 0x265c6318e7083af 0x75c4928e631c36 0x264c737877c83b3) (w 0x390c0ec8b9911ae 0x272439a81d7124a 0x195c70d89970126 0x16e40f141d583aa)))) (q (q (q (w 0x264c4da85e90bca 0x7744d889cd03aa 0x7540498e4083ab 0x2424498409393a2) (w 0x75e1e4860c83ab 0x2dea0ecc4f11c45 0x160c52741db8ae2 0x78e2be88e483bb)) (q (w 0x346a169c65b1961 0x1dac6db43c18cb6 0x18363ad8e0a8793 0x2dca472c5771c5d) (w 0x1d2469e49098eda 0x24c63b58dd8924b 0x21d2036c12f00d9 0x196467548758ad6))) (q (q (w 0x264e2ac8cd0929f 0x3402477c76911dd 0x158c68a49978cb6 0x267e3b48dd49337) (w 0x11da4d4c73f19a5 0x1d6c6bc44778e76 0x26c63b28c72935b 0x29da4dac7691c31)) (q (w 0x1da467d40e381c6 0x3f400480fe9373 0x193c38c865281fb 0x193e3af894e81ff) (w 0x332329c5451359 0x34fa066c09301aa 0x26a446b40d5802e 0x25746ff494f9bfe)))))) (q (q (q (q (q (w 0x7ac16b495d8e6a 0x26f60498dac935b 0xaae35c82ab0ddd 0xd2c2828b9f05a1) (w 0x16f44ac49c18f4e 0x2c1c58189b8938b 0x2726588899e9373 0x18ac4e6c4891cd1)) (q (w 0x13bc083852493a3 0x293e3b284050aa2 0x1cf416b88b30c3d 0x51c5888afa9167) (w 0x2c460898c8a94ef 0x9d41398c470c7d 0xdc31283f884e7 0x1d9456b42759c5a))) (q (q (w 0x101431e46258eb6 0x2dee089814896e7 0x331457787b515e1 0x2ad43df8ad0988f) (w 0x31ce5648d1698c7 0x2292658c1070a45 0x2bda662c123023e 0x1f545784cd18f96)) (q (w 0x1d94202852499a7 0x1ab6356861a99d7 0x183207cc0f91aa9 0x2aca649ca611926) (w 0x26422eac5d90baa 0x17562ea89850ba6 0x2bd2676c7d515dd 0x28c2679caf30f6e)))) (q (q (q (w 0x2a1a67dc7570eba 0x295652a8acb0cd2 0x2bd2676c7cb19d9 0x1efc57b4d018f72) (w 0x2bca68bc7cb1a2b 0x1d745104d019a02 0x1da45574d1b8eb6 0x2b0a68dcd1b145a)) (q (w 0x5c4704d3d8f6a 0x238648b8013001a 0x34fe025804f0a69 0x242f581291acd) (w 0x106463e4d55802a 0x70c0c64d798ee2 0x21ce43984109b5b 0x24c2ed85dd1721))) (q (q (w 0x2bfe15d8afe9b6f 0x57a048c0930121 0x24c143415f8126 0x160498004850f) (w 0x2f923f2c0930fc9 0x24c1d04be58126 0x1f9e04987e68743 0x20fa3f6c0930fd9)) (q (w 0x24c285483f8126 0x20ee049883a8a17 0x20da3f5c0930fd5 0x24c11f48378126) (w 0x340e0498d02847f 0x2e4208ec0930239 0x24c0744b918126 0xe4e049839281d3))))) (q (q (q (q (w 0x35d266ac09319a9 0x24c6ef4d758126 0x1bde04986f69bab 0x2aba049c0931c1d) (w 0x24e26ecc9470ade 0x37666ec856d0b0a 0x377e3f688330411 0x382e512865b144d)) (q (w 0x1932707c59b0be5 0x3866307820f0cea 0x1ba6133825f0dd1 0x1ae03582870ff5) (w 0x2b6a6e3c60b1b8d 0x44c53b4e1b8ed6 0x2fcc5614e238ed2 0x1f143e38abc97e7))) (q (q (w 0x4c4684bf397e6 0x38be55d8017001a 0x38c635b84cf0dc9 0xefa71fc3a108c9) (w 0x4ac29b41c98392 0x1bba720c4f90eea 0x395626c8e438d62 0x39863d3878f0b8d)) (q (w 0x2a3453c819917b9 0x28744ff898112be 0x27842ae89de9cc7 0x159c2ae8a9c9cdb) (w 0x1d5c3ac8ada9cdf 0x258273fc95d1ce3 0x3a0e06f8e8181ae 0x7846204e899cfe)))) (q (q (q (w 0x236609288d89883 0xefa747c54715f5 0x75a131c26904c6 0x3a4620284070dee) (w 0x3a560d0810d14ed 0x3a5e120824b06e9 0x1dc410884250ca1 0x17442e6887e8423)) (q (w 0x1cfc1aa8e108b9b 0x1f5c3e48a4a8ba3 0x29ec2ad8a8e8f93 0xf5471f49a5934a) (w 0x1c7c39383489d37 0x1da408982ec9d3b 0x4342914e9f8572 0x30e2750c7610bbe))) (q (q (w 0x237c46b87f716c6 0x3a8e3da8ae69873 0x1932734ce690c55 0x1dcc70c4ea58402) (w 0x1a9c3a087a69d4f 0xda43d34ea98d42 0x1cd45738a0d1d57 0x1a9e35086a70e5e)) (q (w 0x522506c0df0291 0x1c1c5b94ead9022 0x3abe4078e0896e7 0x1ef45754eb1909a) (w 0x2b7c18e8eb395c6 0x1a9a75ac9ed055e 0x44c4dc46a78e5a 0x3ae608985209d6f)))))))) (q (q (q (q (q (q (q (w 0x2baa439c3a110e5 0x1c244cf4ebb8f7e 0x378c3144ebd85de 0x15410c4de38c56) (w 0x15c029834080ab 0x44c670899e8683 0x235458188df10b6 0x15cc2c3842699c3)) (q (w 0x20bc12a88369d7f 0x3b0e3ec8aba9d83 0x2baa167c2cf0a05 0x3b1675a8a450f82) (w 0xc5c75485bd06e9 0x1f1c3dd8abb15ce 0x3ad4522824f048e 0x27b45758ec515c6))) (q (q (w 0x93e34389ec848f 0x268a1bac7c11489 0x1642144ea98afa 0x3b1618e89ec9d6b) (w 0x2bac76287c51489 0x1a8c12386e715be 0x79c1684ec78d42 0x2b7c34889ec9d93)) (q (w 0x37c4d44ec79d8e 0x1f145754ecb8aba 0x3b167628ec7148a 0x2aec7628ebb15c5) (w 0x2a642da8ea29d77 0x3a8e7628ae307ae 0x1104751824f1591 0x1d5c3be88dd1852)))) (q (q (q (w 0x1b9c32b86a715d6 0x3b1457185670966 0x2a1426f891700ce 0x1a8435186eb09b2) (w 0x2b7c5228ebb048e 0x174c75c424f9286 0x291608281468d4f 0x3a8e06f83d71351)) (q (w 0x159c55d84d91509 0x2aee7628ae30aca 0x3b1457187cd049d 0xf5c2da8a989d73) (w 0x137c48b80670882 0x30a47618abb0966 0x1d64398877d11ba 0x2aec5428ad31592))) (q (q (w 0x195c349867b0d0e 0x2b9c4f686e70dd6 0x1a8c56f824f1d72 0x3b1457182470d42) (w 0x37c4a742479286 0x41c08883a0849f 0x91c7628eb28d43 0x10c0208ebc848f)) (q (w 0x20dc41746a38226 0x20fa48bc209106f 0x2b8a1bec38506fa 0x91a1bacec506ea) (w 0x2bac1ba89ed0636 0x9dc13f863e848f 0xdd61eb8b6084ff 0x164231fc7490c55))))) (q (q (q (q (w 0x164622c845709b2 0x139c2a287330a09 0x183446b8b631287 0x27b65b18c12929f) (w 0x254c4f285bd1b19 0x2a163ec894f01b2 0x2a662d585bb19cd 0x276455dc2fd13ad)) (q (w 0x309c4f24a85950a 0x2792564c5190b7a 0x1ed44fa4ad399da 0x2b24571c9f315bf) (w 0x2d8c4a180d912a6 0x2c0c0898e8f11ae 0x2a143ad860d11aa 0x6e40e58986950b))) (q (q (w 0x2b9e0fc88629593 0x8fe1af823f10bd 0xd7e1a981e905a1 0x275242fc6790b21) (w 0x183446b8b631ce6 0x15142738733150a 0x19e426c8452950b 0x1ac434286ee95d7)) (q (w 0xf642008e3e96c3 0x3ace10b86509b1b 0x232a75cc5bd12ad 0x232a75dc69f0d3a) (w 0xf546c68e910f12 0x34e06984e707ae 0x3a463e087b51495 0x18b275ec5bd12bd)))) (q (q (q (w 0x28f2761c6b10d0a 0xdbc1df49c5938a 0x25613e80949d8b 0x9f655c85bd12d1) (w 0x25a61ea84071b19 0x25326c6c5891ba1 0x129c3724ec7837e 0x3b3e0df8d8c9d9b)) (q (w 0x18a2768c7190c51 0x45c4034ed38cde 0x3b5635e81fa900f 0x1d24769c60f1da5) (w 0x281c5048b31141e 0x94612382509daf 0x2f0a04cc2470131 0x91c59d4bc3848e))) (q (q (w 0x2fe61238bf89677 0xd825f4c24717d1 0x91c60d4361848e 0x32ee1238cba9837) (w 0x321b8c24706e1 0x91c009400d848e 0x5e12380168027 0x3502686c2471a19)) (q (w 0x91c6a54d41848e 0x35ee1238d7a9a97 0x132693c2471a4d 0x91c14c404d848e) (w 0x37ee1238dfa8533 0x310206ac24701a9 0x7144914247848e 0x234a0dec1bd1276)))))) (q (q (q (q (q (w 0x5c4644c41801a 0x5c44e4ed9801a 0x13342618ce89db7 0x5c00988cc9dbb) (w 0x3b3c5784edf801a 0x24a2767c991151a 0xc0c5154a85950a 0x3b8e17f8a169dc3)) (q (w 0x2a12772c6c50dd9 0x325c6ff4ee7861e 0x28544a58c9781be 0xae44da4ee98e66) (w 0x3bae18d8a4c936b 0x2d0c6754eed93ea 0x3bbe18d89f49687 0x3bc603c86931431))) (q (q (w 0x2b244b281c51299 0x5c0098c409593 0x15147738ee89883 0x18aa773c4e70eb6) (w 0x3ba634381ef0d6a 0x3b9a02fc05f087d 0x30c2773ca4d1dde 0x37c779ca050b7a)) (q (w 0x3400b88629deb 0x3be62de89529def 0x3bee4fb80df1259 0x149277ec0471bdd) (w 0x1f6477340438086 0x399e33a8e669dff 0x3b6e00680131db5 0x55a780ca5d1dcd)))) (q (q (q (w 0x37c50241578b12 0x1e44d14f039276 0x6bc47e4f058b12 0x3c1e2de897091fb) (w 0x141406c87d91586 0x252c30688d716c6 0x3b9c2a2873309ce 0x1ac43164ee79e02)) (q (w 0x1492785c6871e13 0xc544fa4f0d880e 0x16247784ee79dce 0x3c3e305861e9de3) (w 0x3c464a280df141d 0x30c449080e51255 0x3c562de89e49e27 0x2592786c11b1e19))) (q (q (w 0x27920dac1b51d8e 0x16f45614ec79df2 0x285407289711dfe 0x183446b8b630a0a) (w 0x3c042a2873309ce 0x1a4c6e5460d9dce 0x3bfe2d88e2e9dcf 0x399a780c7cd1479)) (q (w 0x94278bc75103e2 0x8e478cc29d054e 0x4347044f1b8d26 0x3c7618d8a3c9c13) (w 0x3c7e0dd81cb12f5 0x292a790c1c512f1 0x66471e4f238606 0x2762792c75b021a))))) (q (q (q (q (w 0x28da793c309060a 0xe741284f298636 0x1f34526439d873e 0x3cae1818a30873f) (w 0x3bb44a54f2d93ea 0x3cc61818a4c9e5f 0x325a799c30313f1 0x44c6494c978e66)) (q (w 0x3cde2d88ce69e6b 0x1e9c377828506e1 0x1d3435b84cf1c62 0x5c00980189c63) (w 0x31d44964f39801a 0x136434986ec98eb 0x3cf678e89e49e77 0x3cfe78985bd1291))) (q (q (w 0x16e477bc0131ded 0x3d0e0098ed89e83 0x2b0a65bc0d9196d 0x9dc1044f458fb2) (w 0x2a1659c8a849e8f 0x18327a4c7bf0c19 0x3c845114f4b8f6a 0x1a4c1518f3a9e43)) (q (w 0x1ef45234f4d855e 0x3bce779892a9e9f 0x253c52580d91389 0x253a7a8cb75061e) (w 0x3d2c7a88a131de6 0x284a4a7cf49150a 0x1efc5024a858f6a 0x2cc434386e69de7)))) (q (q (q (w 0x253a598ca0f140e 0xf6474d494f9672 0x34406e83a09d37 0x37cc1a28e189e93) (w 0x1f044a74e198ee6 0x58c128494f8c1a 0x1f045b54163873a 0x1ef45154f4b8c1a)) (q (w 0x3d4e26286de9ea3 0x15144a78c971e95 0x7b264bc4e70eb6 0x55c7944f4b84aa) (w 0x24ea0abc1b51e3a 0x55e06581571e7e 0x6d64a98f1513e5 0x141474d80e502ae))) (q (q (w 0xbb474f81010a02 0x176c2ee87af100e 0x26d415c82cd0eb6 0x2d8c172800309ce) (w 0x237c42d895111ae 0x253c39985451be2 0x1efc3da87c1192e 0x3940ab4f158c1a)) (q (w 0x39406981b5059a 0x324c08085010a0a 0x1efc78a8f351816 0x2c0c4a887c10f6a) (w 0x235c46a885b16c6 0x37c44da800311be 0x253c64b82e50572 0x1d6c39984e70c1a))))))) (q (q (q (q (q (q (w 0x3aec46a40d38a8a 0x2ba20abc2b91be2 0x23a20dac0d30f82 0x290a306cc0106ba) (w 0x55c5148303036a 0x151406989eb129e 0x34e27387330eb6 0x55e096812714dd)) (q (w 0x19fc0dace850ca1 0x25b406c894691d3 0x25c406c894a929f 0x259406c893a92a3) (w 0x253406c8922936b 0xf740418b70929b 0x310e0f78c429927 0x239a64bc6d50c99))) (q (q (w 0x16ec2638e858b56 0x1e163c285069e2b 0x2c3a78ec893133d 0x9362738507049a) (w 0x31c2794c2ad1235 0x44c0a34c499892 0x3cd62f688e698e3 0x315279fc6d70dd5)) (q (w 0x25b44a78f558352 0x2d0c6174f57928e 0x1b043164b4389ce 0x27b64f68852985f) (w 0x3d6635886870c55 0x3bc27adc48907ed 0x2df4315446388c6 0x2e9639d8ba49ebb)))) (q (q (q (w 0x22627afc85305d9 0x6a41264ead9d5a 0xd45be4f6181b2 0x9425bec62f0c56) (w 0x16ec00b4f6384de 0x1cec2804f658b56 0x2c560d78b149ecf 0x3da611b82350169)) (q (w 0x1da478684071609 0x3dae0208dde960b 0xfda7b6c3f717d1 0x31e44e14f6f83e6) (w 0xba44cf820107fe 0x223c442885b1606 0x1eec52449c38226 0x22e447986fe9ee3))) (q (q (w 0x1b2c28f8895112e 0x28b237fc40b0bba 0x25127b9c0d305fe 0xc5c7b94f758fa2) (w 0x3dde3e28a489ee7 0x2afc27385bd1ead 0x1cec4a3811315e6 0x3dee2de8af29ef3)) (q (w 0x44c273873b1ead 0x3c646e54f7d928e 0x3a162dd8e849eff 0x29247c0c7bb15e9) (w 0x3e16069830f1f07 0x2c1c1e986f11ec1 0x2b3440481f11e16 0x253c7be81a9161e))))) (q (q (q (q (w 0x1f145768f7b12da 0x44c2a38abf0706 0x3e1457a8af3128e 0x3dcc5bc830f1492) (w 0xc3c5244f7381a6 0x3df63e38af49ef7 0x171a7b9c0d31ee6 0x3dcc7bd45c78b36)) (q (w 0x31527b9c31701a6 0x1edc5434f7b834e 0x1edc55e4f859516 0xc744fc4f879582) (w 0x34c50887bb1f13 0x6060ac81809f17 0x3dcc5098f8b1429 0x3d842de89549f17))) (q (q (w 0x27dc5038c3f0e76 0x24ac0698a110616 0x30fe28c84ff0c8a 0x2cc41588b151205) (w 0x2c5637086c50f56 0x216c45c8b7305d9 0x1da46758899112a 0x7cc73d83f6912b)) (q (w 0x3b5c3078f59044e 0x184c58a88951412 0x1e5c27389ff187e 0x1da434886e10e82) (w 0x44c28c84ff0c8a 0x27dc1c18b791256 0x22560698a110616 0x16f44aa8c311ea9)))) (q (q (q (w 0x24ac0898a070e76 0x146427f8b790c8a 0x28447c5830b13ee 0x2c562738f7301a6) (w 0x1ac47ac82271b95 0x161c3c18719162a 0x28443488741112a 0x28547b98f8b01a6)) (q (w 0x1f1c50a48959ee6 0x3dcc44a8a05162b 0x34c7b98a111f12 0x283c3e28a14912b) (w 0x2cc60698a111f12 0x2dce2d485b91881 0x22567b988951661 0x522598c1eb1745))) (q (q (w 0x12742154c3f80c2 0x18b276bc45908ba 0x3d5634681f307da 0x304a7b9c5dd1d35) (w 0x2c047c5c84d1756 0x1c3438c862e9f1b 0x3e463dd8ac29f1f 0x101c58280410fe9)) (q (w 0x3e4e5cf85d0960b 0xb527cac2b91802 0x8041774f979f16 0x3e6e42d837e9f33) (w 0x141a7cec85b1d3d 0x9dc1c946178c2e 0x3e863dd8af29f3f 0xc244a34fa381a6)))))) (q (q (q (q (q (w 0x3e8c57a4fa581a6 0x3bc27d1c0d31492 0x3e9e26c8f051786 0x1cfc3c64fa994d2) (w 0x3eae11086ec8f1b 0x2dba7d6c1a118a9 0x34c7d18faf8752 0x3ece0cc8c549f63)) (q (w 0x3e727dac34b1601 0x14146e2888f0f5e 0x37c1818a2d0226 0x3ede273873f15ea) (w 0x1bba7dcc3031459 0x34c7db4fbb899e 0x3e8e44a8fb11f46 0x3154447817d1c51))) (q (q (w 0x1cfc27385051906 0x3ea2714c10d01be 0x151c4a3853f037e 0x150c5448541157e) (w 0x2e6e6428b9a9f53 0x3e9c0e3896d01ca 0x2bcc1ab8abf0e7e 0x29247d4898d14d2)) (q (w 0x2a242a0853f112a 0x3e8c2a389470a86 0x151c4a3831b01a6 0x252a7d1c0d31f46) (w 0x3ec64978fa98f76 0x3e8a7dbc7bb146d 0x1eec4974fbd8616 0x3f063d78e9e9f7f)))) (q (q (q (w 0x19441a083ff1b25 0x1a4428c8c9711d2 0xbbc30482010ed6 0x221442d8b031196) (w 0x2c442828a41111e 0x1eec50b8b810572 0x1cfc06984e7085a 0x3efc06f87870ec2)) (q (w 0x3ef444a8fa30642 0x181c2e58dc48683 0x285c2c384d90226 0x37c1a087bb146e) (w 0xc8444a873f1f7e 0x3e321a0cfbd1f46 0x293451880df06ae 0x1cfc7de83411296))) (q (q (w 0xd067d18321112a 0x177c42c88971d1d 0x25ec089838f1636 0x1d847df87bb142e) (w 0x3efe1ab8c849b27 0x2934518899101be 0xd047de8d931296 0x3e8c19088950e7e)) (q (w 0x37462c38dd08683 0x3f0e06f873f1f19 0x3ec27e2c1a1028d 0x28c27d8cfa30642) (w 0x1eec4b84fc78f76 0x139c7de8fc71f2a 0x3f1e1a081bb112a 0x313c7e4c30b142d))))) (q (q (q (q (w 0x2564600888f1022 0x225427381bb1f8e 0x3ec41a081971f46 0x28c47df89908683) (w 0xd047de8d93149a 0x225439f8fb101be 0x372a1a0cfa30642 0x44c62a4d9397ae)) (q (w 0x3efe0868c549f63 0xeac74f852d10a5 0x315406f873f09ce 0x1cfc2738fc79f86) (w 0x28bc7e5c11301be 0x292c19089490616 0xd067d188950682 0x3f363dd87d115e1))) (q (q (w 0x29347e7c7b7148d 0x1d943b48a269fa3 0x3dd41908fa29fa7 0x3dd61a080d316de) (w 0x23be5918bfb11dd 0x3dd4591c3211291 0x3f0c1784bfb9f46 0x267a178c89506ae)) (q (w 0x3dd658182ef17ce 0x3f427eac7b71499 0x3ef41a08bfb05e2 0x223c1d58f9c85e3) (w 0xf5c7e18507049a 0xd0606f873f09ce 0x3e760d083811619 0xc2c51781131f8d)))) (q (q (q (w 0x2fec06f82f11496 0x3e8c44a873f09ce 0x1f4c190893a85e3 0x3e345114bfb9f46) (w 0xd5c5fd80df0fa6 0x3ef417888950e7e 0x2fec0698b6e97f7 0x31242fc8c829f1b)) (q (w 0x1da47c680df0226 0x3ef45fd8a17147a 0xbc444a873f09ce 0x31263e38af697f7) (w 0x3e365fd8b231f45 0x28ba7dec30b145d 0x37c0d9830b1f62 0x2fec5608a4b1f1a))) (q (q (w 0x225439f84e705e2 0x19fc56a42f19f46 0x20c42e64bfb8d22 0x23a63b588e88b9b) (w 0x252a7c6c4c70dbd 0x9541c94fc78642 0xbc27ebc2ef04ee 0x38fa178cfa3063a)) (q (w 0x2dba71fc40d0816 0x151c06983211f52 0x151c59182f11f46 0x10f2178cfa305e2) (w 0xd4c43c86330042 0x2e8c283878d1116 0x2d425d1c2b90e7e 0x14b25a8c3ff07a6)))))))))) (q (q (q (q (q (w 0xd4c0f64fa38e7e 0x2cc27d4c2d505ae 0xa6c1284b3187be 0x24cc57d429b854a) (w 0x224c0218148854b 0x2bd2021c1111016 0x3e8c7af49338f8a 0x3d7e15c84e70706)) (q (w 0x3947ecc5bd12d9 0x2afc17888951fb7 0x16e44734fdd81a6 0x3a4c2e84fdf8b52) (w 0xae42de896d1d27 0x139c7ee8fa5145a 0x2afc17888950e7e 0xd547ec4fa581a6))) (q (q (w 0x35fc2d488e69fbb 0x3f865448b3f0b72 0x3e960698fa516dd 0xbc27f1c5d315e9) (w 0x34c7be4fe58b7a 0x3e967d280d316de 0x64a7afc7691ebd 0x2f1c372839d095e)) (q (w 0x3f9e34386b1098e 0x2afc4a381bf1fc1 0x25b40728e929fc3 0x21ea7f4c73f0b7a) (w 0x3fae1b38bf91e32 0x3fac4928f19092d 0x390a7f5c6870d62 0x177c74a4e43855e)))) (q (q (q (w 0x3f9455f4e958ec2 0xa541d94fe581a6 0xd7c57f837d0a16 0x202c4078b9910ce) (w 0x6a41aa80df0e7e 0x53403186a08a17 0x119441e850b028e 0x37c39f84e71926)) (q (w 0x176c2ee81a906aa 0x207c6e48dac8a17 0x239c080888f013a 0x16a42dc8f570a0a) (w 0x139c2e5850b1236 0x37c09e8a6d0e7e 0x1a864b681a906aa 0x1a4c0c78bc70739))) (q (q (w 0x181c0b9859302b2 0x223c2f684c7103e 0x16a42dc850511ce 0x272c273851909fe) (w 0x19c61b459392da 0xd5406f83d71d96 0x28c17d483d8352 0x2941be83b28147)) (q (w 0x207c0a6835f02ee 0x1fb443488110fee 0x1cfc28280e3111e 0x246c0d4835501be) (w 0x2bb4052c5930386 0x1f1408081070222 0x2e5457a86a114ee 0x29b4178873f09ce))))) (q (q (q (q (w 0xd5455f80df027a 0x3f944b681a9112a 0x3d5a071cfa501a6 0x38c1afc98d021a) (w 0x34c39f84e71fca 0x38e44a8fa5027a 0x1c9c1628c9704a1 0xdf63b9839d05f6)) (q (w 0x34c51687c701c5 0x3d5a071c0d315ea 0x164e09e873f09ce 0x740b087e71025) (w 0x207c0a6817702e6 0x141415d888f1022 0x164c08381111fd2 0x29b439f84e70bb6))) (q (q (w 0x6a444a835501be 0x5ec7d28fe512da 0x34c55f82f115ea 0x8412b86328b27) (w 0x207c0a682d102ee 0x141444788110fee 0x164c53b81070222 0x29b439f84e7172a)) (q (w 0x22541aa80e301be 0x34c7f2896d0352 0x139c7f2835f1f4a 0x22547d2813d0e7e) (w 0x38e0698f7d01a6 0xeac44c87f71601 0x37c7118e8f054a 0x95e08982b90ed2)))) (q (q (w 0x6a42e88847189d 0x3fa455f435f8572 0x31522c9c2b909ce 0x44c2c988678366) (w 0xbc439f84e701c6 0x22547d280df01a6 0x38c1818a4881c7 0xdec608486981a6)) (q (w 0x3a7c58082ad1823 0x69c42d87f71236 0x3154282896d111e 0x1cfc27381c50b7a) (w 0x324e0898abf01be 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(20,7674638256168252850309),(33,1030001779244133835498842128391),(35,108203214755541699262603271),(38,75264155684704446714396840),(42,819750800968704151),(47,812120101089506725772310749191),(53,21763099804354644795244548),(54,8523364128893101547655),(67,626470504595802700874704461969),(68,72845344589573134576918664),(69,4138096883630202113681146359382149),(72,389300641935207681905832873525591345864708),(73,32040223829836485148057604),(74,9961593115210722435078),(76,4422080338314117699579800034803847),(81,609128766018704253260907282575),(82,9508038085342009331906842681701335110535696286531950719776805275992815995709354321311340044684597082663598309382),(85,1121523314164293729),(98,100067639189659),(102,14942159953224739758086),(105,66527433515093),(106,981897982156251301),(113,614069340512605500804619214913),(116,207993875794555023565875363844),(122,7969952822025031950489),(124,7859209291242790887558),(126,954862087519273109),(127,1071984270166769830),(142,212945636025492529259076435972),(155,963870386419859607),(157,6896306493930186499715520885063689),(171,9150409306713055330424),(175,386578382675346380550001040468561434411025),(177,4503148070659668846165739286274198),(192,86443915016481287933517846),(218,609136625549358436973267959942),(222,869283245211238424),(228,7121298999746992775313),(234,548888),(235,224307217989731),(236,1121518367436087446),(237,1013428127148531847),(238,1031441426146336915),(241,8892362091552025682056),(246,1315106069726666756),(253,810742502202318980),(254,864790093025255476),(255,1026919682631049348),(259,1324087980348203014),(260,1324114368627269638),(264,8560329705974398263431),(268,819750800968704134),(269,1035923583082487942),(287,307041168638452088749129302044),(291,1040433780048076967),(294,2352977417767780825491991947321364),(295,2454463747326441790823180771172377),(296,102266259734690),(299,232759326963799324054486687769),(305,1067459227310989472),(313,7261870196598804012843447135625254),(314,4949484888639168088682494141178004),(316,11437512780695877312527),(318,139095402348572),(319,108203214755541699262930991),(320,128452426897000134244352014),(323,1751936540138848260),(332,869296994543542434),(333,837766848812695697),(337,591805464962424588981524570308),(338,2393557092557860909348180870971414),(341,9335137996364538290321),(353,7748447747163028619411),(355,75566940623001156706558099),(357,837769598330101906),(359,102761941677043808547020837),(360,1387141674136010772),(361,13208413748962578186278),(364,2352908082848419961259257281806348),(365,136905640345652),(366,11363577184513824161817),(372,1396149973036613654),(376,1135000021809946709),(410,1270082716897075218),(411,124826092160020613624643610),(416,2048741273713005791656280416755737),(418,131957435981998),(419,9076897086833086128283),(431,26297272815874931079487513),(432,869298643609600157),(437,102762421305909871135719444),(440,1139514621721690274),(442,881448370657337257603008897060),(443,1135012671898681500),(444,105561505669184),(446,4888635188480499354405059534512278),(447,11437445232199360462895),(457,311992928795602618697247981598),(462,860288145685758111),(463,105561573007481),(464,1842008532686258180),(465,105565935550622),(467,1035950524204638342),(480,13208413752811003355174),(484,9187550532977523703905),(485,887298196832829572),(486,896305396087570564),(487,950348591616016516),(488,124804368744580),(496,11953940561512800755716),(506,1026937276964864197),(507,954875284611965060),(508,1026932878649892996),(509,1026937276696404100),(510,1026937276964839556),(519,12027664488512367419398),(520,12027736546106405347334),(528,8191327264457945718919),(531,963883583378350214),(532,1035941177416278150),(533,1035945575865442438),(540,8302034751047790502041),(541,99438502590357785602179142),(547,84628054328761381772492805),(561,5132046385739881878291821473505412),(562,15053020595190753755202),(564,923326993851793540),(566,932334193106534532),(568,986377388634980484),(569,119860593524899),(571,126034354072504369630814285),(572,138551350992993),(586,108203214755541699263078479),(587,1085497268139319472),(593,557140121031335525053537443990),(638,981902380739747986),(641,1531272257522401300),(645,11601851323299426639844807248239604209858935726097),(656,12617996333166656798742),(659,232759326963731751916120752136),(662,15385107023414757572628),(666,999917878962077846),(669,1013428127551529110),(676,103366958043230825345597513),(712,41210956504515735694680840013048119432),(713,42041865701414296990028871149736615989),(716,15385107004170954899476),(739,1008928926306238620),(742,89162190343223924555874370),(743,119688342092277903713206338),(744,11363577191111095369757),(746,117658348167263),(774,2535603292888878097688151082835997),(776,15436906723),(779,6896306497859711949325325142630420),(786,136354877857879),(790,1062977070777794724),(793,30225580658762184805892100),(799,9335115478367811158180),(802,7896161325634938413108),(803,105564391481441),(807,13208440776058035019846),(809,4464535452037144559636),(845,13503584177088541343790),(848,12706374316378694860423130165991955843396000206347366918692889),(849,6937351642939786918192336760545287),(850,8560262142083443769477),(851,846789373845037587407613386777),(854,881448370989392170525762625604),(855,307042983687519092713074475045),(863,1080994217999302828),(864,1135039063399170220),(865,1135037413527748780),(872,11363739315200122454036),(877,131957436235950),(878,131957436039342),(879,131407076245678),(884,8892402627796626940069),(888,1396180210076278806),(891,15089819494550180372486),(894,11275083841),(895,2576158204948905229210321284620350),(901,129359564235807841105625138),(962,2352977417163207235203741757112328),(966,217903139613466045104142041108),(970,138555311210682),(996,138551350993009),(1008,138555176222784),(1009,2810165),(1010,1769950938648330244),(1011,1787965337157812228),(1012,9187541525778134745284),(1013,1751958533056086060),(1014,1823994134176776196),(1015,7121262964898364047376),(1016,75566866777478066511241399),(1017,26297272838392927807021076),(1018,217903744076384856869003640854),(1019,3547445),(1020,15237542059880044871702),(1024,3318031),(1025,3481873),(1026,2454463750953809617551515592458276),(1027,11437512798288868728851),(1031,3514649),(1032,3547417),(1036,3416349),(1038,3514653),(1039,3547421),(1040,3514655),(1042,3219749),(1043,3252517),(1044,70126147119328882568274118),(1046,3186983),(1048,3252519),(1050,3350823),(1051,1328620168083259436),(1052,58337607564905673344139280),(1053,1783483730447679532),(1054,2048741273108100123955800966373393),(1055,1819512527466643500),(1056,3088693),(1057,126035018231867610875183154),(1059,2531609),(1060,3449141),(1061,8892344075504449691793),(1063,1026930671908069381),(1064,11474397264393022095380),(1066,3449143),(1069,3547447),(1070,130568490055422470280331314),(1071,41210956502039855616110079463249870984),(1072,869298093987987519),(1073,92368775725188),(1075,2352999700990719480296489296773140),(1076,614073574077272921289549078613),(1077,3318087),(1080,1026900988382969956),(1081,252563344724350999821138575364),(1082,8892362086054467592393),(1084,3481929),(1085,8892393620597305114799),(1086,900800198816596040),(1087,14610298737421724516418),(1088,954843394345042004),(1089,864771401797632064),(1091,1121513960731312182),(1092,3449173),(1094,76473634987712128721838227),(1096,116554742792257),(1098,761165517469425716),(1099,3514711),(1102,1134987379439861884),(1105,3514721),(1106,80273342496894),(1108,1080944183911415920),(1109,534855084371945943980223701127),(1110,56497139313180040295859044488089083986),(1111,3481957),(1112,2924825),(1113,257522057164172478927826354196),(1114,3383655),(1116,3481959),(1117,9076798003793396162710),(1120,8523395679932775022793),(1122,963850593599782998),(1124,819735405523927094),(1125,124826092412252981700476978),(1126,1035908187637710950),(1127,684627416702812184),(1128,1008886589873487968),(1129,810728206269186100),(1132,8191327264458348617881),(1136,981897982155816976),(1137,1134992872366907445),(1138,9187518998432538239112),(1139,1117012568181407864),(1140,616563963369094323334083297414),(1142,3383679),(1143,215427259202862901175739891743),(1150,5756032705080064180249),(1151,8560329705973257527462),(1156,9187491976835109216406),(1157,8560329705973257527465),(1163,32040297616812779986280454),(1170,1139543212245352635),(1176,9224493560170953719986),(1177,136347495833665),(1185,1531290399598616596),(1190,5829873772402676318229),(1191,9150287705672744869909),(1192,702645113209921557),(1197,9003074085041039106244),(1198,299617156656059775173943246868),(1204,2150158273491421285300415744196626),(1209,711649014467035166),(1214,93996011761017758568054792),(1215,1040445326731427912),(1225,3579051193653321211912),(1227,4464598511229095051300),(1229,99135754568056224505602065),(1231,103366404595866019574505497),(1233,72846082639502610793832584),(1234,963886881912594521),(1235,125358553636981),(1236,126033763704625420093005844),(1238,93091568209844249846513669),(1240,1022571721747150195846537592854),(1242,8264843990133075779605),(1244,124825059259460919339827222),(1246,247610980104290664207699984388),(1248,344407298648350289697609408256735699042324),(1249,3802616015640132807290410403423033117676830745),(1250,1139516265283977244),(1252,84930285846742924660236313),(1254,116561655931045),(1256,604186074354943536047022735557),(1262,1026930674659663941),(1270,11474397279788466872340),(1277,70126147096801536703266948),(1278,8855464075059792781364),(1286,84628054382816122173046792),(1292,72846340934460285912645768),(1293,1080989263351193705),(1306,8855464076159304409142),(1314,84628054247696588479823891),(1319,12618036865012607426579),(1320,1026930674659958889),(1322,1080989268317249641),(1323,7932955736241568268438),(1324,8412616117600708796470),(1326,16912425025),(1327,13503584177088541343783),(1328,12618117933655130808342),(1329,75564874335441879278280851),(1330,125356406153333),(1331,9298122900031526633561),(1332,1135043461646909560),(1333,8412616116501197168692),(1335,1116972980930379896),(1337,9298185943824139755625),(1339,2393557092557860909331686183059476),(1346,1135006070667681844),(1356,1013423178742210624),(1365,981902380337037398),(1373,106115020161078),(1380,869283245211238428),(1385,1135039062526460025),(1391,11275313273),(1393,16912810105),(1395,8449424029661579591814),(1397,72846304040972138493558980),(1404,1139547059461750812),(1405,103367511432038939215175702),(1406,3416421),(1407,93091568137790504703533081),(1408,11363577188362450542617),(1409,3383639),(1410,17281749012675380203235976648467857415),(1411,3383607),(1412,2547993),(1413,2393542229418190921537392270819348),(1414,2393542236369772647757286555721750),(1415,84628017489329074735357972),(1416,287233222164179615407499583508),(1417,84931392682915844300881942),(1418,98962556592180),(1419,12617996333166656643094),(1420,11437512784544503603222),(1421,11437373172956055117855),(1422,12544308435513730736148),(1423,73751411787513494880026761),(1424,70125667467947571359850649),(1425,1135044006637436952),(1426,73752444949314405024301189),(1427,7969952822025367494789),(1428,93091568025196665124397081),(1429,93091568047714663261249561),(1430,11363568183911840456729),(1431,10268639296),(1432,250090487439994155311661481989),(1433,8744711522236567945300),(1434,134702322122872),(1435,9297884160865784561694),(1436,10268180532),(1437,869299742987010207),(1438,108203214782563847118823494),(1439,977347096280104984),(1440,98966315139124),(1441,31133566493744192247373846),(1442,9150310206077084893214),(1443,2531613),(1444,11400380605617169367072),(1445,11474271148208413655060),(1446,136352395108472),(1447,103669669072943054303297556),(1448,33068542322030613306058537814301753364),(1449,36573474423088291454156820),(1450,1139547611433074904),(1451,1121531562716569813),(1452,12147957880),(1453,1121530463137759433),(1454,977365238222078024),(1455,2548021),(1456,9335137994715271078064),(1457,3416405),(1458,73753182891143743537709225),(1459,105563384447030),(1460,10268180534),(1461,4295409688),(1462,8523368657784919367830),(1463,8053587992),(1464,2352969988615760613352108355387404),(1465,1139534414608760884),(1466,12147228696),(1467,8006751703237483102272),(1468,10268639284),(1469,84628054391824420939399176),(1470,604184865318429938479321612437),(1471,8412724170455587283040),(1472,7084369445413185912855),(1473,85772175605788),(1474,106389051204313616998465563),(1475,85772175147036),(1476,86871686774814),(1477,11363577185613537116185),(1478,139104663568468),(1479,689132665060360244),(1480,262470492037476332793191841836),(1481,107598678058756988312379428),(1482,16643973207),(1483,1121530463204942039),(1484,3416373),(1485,28083044916766378007954114089872252948),(1486,10367592619970448998420),(1487,2793781),(1488,217903139613466041255649902612),(1489,637592981923248005922134969028150966003353990866644647942),(1490,2190757759251544668354817846444052),(1491,19275915559573569796066474858350149652),(1492,83570937569304),(1493,3514709),(1494,6641553030194527731764),(1495,3088725),(1496,8302007728899599098006),(1497,16711360638),(1498,9335137999664684245200),(1499,9334921792243591536797),(1500,1117024657507024961),(1501,102762974708232081482604564),(1502,123155570950240),(1503,131407076188334),(1504,8892402627796627202245),(1505,8302007725051375820960),(1506,1139534410983637016),(1507,9335137996364538290345),(1508,36572293687334791498874900),(1509,11437553318590417354790),(1510,6715326459403781218327),(1511,3121461),(1512,9003056068993060806820),(1513,136903560208470),(1514,12886278241),(1515,586853704731496090487578239174),(1516,8560320698775009566884),(1517,7822320290747717984280),(1518,314463369482712331315556114457),(1519,74357940935341591244529842),(1520,11363716812595618291732),(1521,9187586568371679437001),(1522,262468981064678267941168398340),(1523,9076843046387409543207),(1524,623995533130310267332200071364),(1525,11363716799950899028004),(1526,136902084042816),(1527,76473561146694288360972484),(1528,9335097462319832735908),(1529,16107962433),(1530,11437512784544503603238),(1531,11437553318590417379366),(1532,1139514621251829917),(1533,1121524411662205030),(1534,123709353345052),(1535,76473634987712128990462130),(1536,12544182333624451244061),(1537,8412616123095850721344),(1538,1121531562716602584),(1539,136902151159862),(1540,136901411995702),(1541,103366625961301253502320695),(1542,136903560536150),(1543,136903559659584),(1544,869291495843684413),(1545,12544308436063620866068),(1546,1085498367650955437),(1547,136904768676053),(1548,11474298200596664598550),(1549,76171219038349435975893196),(1550,9002984003701568995476),(1551,100067437764742),(1552,12654997889560707645462),(1553,8560320698775009263749),(1554,8191210140627843006487),(1555,117659019255903),(1556,3514697),(1557,11275313249),(1558,116561118240852),(1559,623994323909329222978881552548),(1560,810733700538114069),(1561,12885925985),(1562,8191196642473344655502),(1563,15348087403687419478024),(1564,113945538539667400341880852),(1565,84628054238689389224984581),(1566,1085498367650693201),(1567,84628054328757533280468999),(1568,981897982156111924),(1569,9335097462319832473769),(1570,136902151143476),(1571,16913399929),(1572,138546787393601),(1573,138555176689788),(1574,2695449),(1575,84628017489329076144701465),(1576,314466089676622037763198541849),(1577,1878049428829929492),(1578,287228688618555550912372457492),(1579,756683907134595081),(1580,3407836040852536593947663970598937),(1581,105564391596129),(1582,103367843513964111937658905),(1583,10367592635365759533076),(1584,864776896871931929),(1585,125359358943332),(1586,12544673243026667774034),(1587,1040437078246555702),(1588,9224227824150620070042),(1589,107598678076773038303895588),(1590,1085498367650930864),(1591,69823731201487537983512728),(1592,84628054391824421409202196),(1593,1026940575633997924),(1594,6715317487940734992405),(1595,62870636662092569238446216),(1596,1121523316177813670),(1597,74357239914028594649227462),(1598,9076811514592278274246),(1599,972895730301067411),(1600,12654988900505743933460),(1601,292188911588502819581324345364),(1602,287228385649131817761157406740),(1603,6896583826352857004366684597256212),(1604,8781695141208258961583),(1605,35062649189963331958652948),(1606,8302007728900270194847),(1607,93696437024588977114882070),(1608,8892344072205848141984),(1609,23112760195425590620941028595443101748171991588889),(1610,9076811516241478590614),(1611,74357830281905344559308966),(1612,1139548160853319868),(1613,8855401035659521876039),(1614,1135023662853726292),(1615,9076843046387410083975),(1616,812122821762932697843544301585),(1617,8892402626148500578480),(1618,1067447680156934276),(1619,8302021240249378193558),(1620,100063947726902),(1621,8892402627797768069296),(1622,108203214782563847118823462),(1623,74357940935336641697374386),(1624,846786653651262990050518048787),(1625,1139544861982556283),(1626,9150485846462082768921),(1627,102763306898245296610058265),(1628,73753367372096930460573897),(1629,1139516821281816738),(1630,9076870068535266418886),(1631,16107118657),(1632,138554572218433),(1633,9261364533069014925476),(1634,968358042658701438),(1635,9298185943824139460677),(1636,9150539889658148102169),(1637,12544222866020157857817),(1638,26599504284276740992450580),(1639,26599504284276740992434184),(1640,138546921807969),(1641,131949852041313),(1642,14647012062339038109700),(1643,9261373529272213880982),(1644,11437512784544503373843),(1645,12544182333621431074821),(1646,869299739899117598),(1647,2352977417162469306897847113949204),(1648,933442456179874167462123986969),(1649,65289669037080275546341511),(1650,9150589481488032718968),(1651,981897982156210240),(1652,119860593524862),(1653,103366958002694580072947734),(1654,138554572218465),(1655,7932924193449842868350),(1656,93696104730988573316341785),(1657,138555109081201),(1658,9002984002601856040981),(1659,10330793692020162609172),(1660,9150553421901131186296),(1661,12214804599),(1662,9076798001594171465878),(1663,1139542110049312935),(1664,138555109081185),(1665,56494542842846765144636671431842775044),(1666,886400735277397600364078424137),(1667,13909241365938074451976),(1668,2454463750953809558968432324689928),(1669,107598678076773038438522948),(1670,5132046386947922168615372374401169),(1671,8781695141208057897161),(1672,72846340826363998915141768),(1673,108312969494662),(1674,138546787590241),(1675,16912425057),(1676,1040449725718405270),(1677,136353804632183),(1678,999917878962077719),(1679,13134604256868827963460),(1680,93696104699460626340372505),(1681,72845418376549429549342860),(1682,8892371093253319286929),(1683,65894390187793823386845316),(1684,74357830281905344559374511),(1685,12544308437712955416644),(1686,614083549412826601206813065336),(1687,8892199942722308792465),(1688,1040453574143418569),(1689,72846304000439192561197192),(1690,115461233888888550155075646),(1691,115461233888886349520945203),(1692,9150670547930928717944),(1693,604183655912936430039030988932),(1694,123153691910240),(1695,999917878961578119),(1696,8412697195593711812805),(1697,9076820523440733208726),(1698,8228216242957416915008),(1699,15827450544176243048456),(1700,11474018942780788867080),(1701,1085473625552068770),(1702,609136625549340423124380074134),(1703,74357461274957479163379847),(1704,126034796825896133218549828),(1705,1080983771162443888),(1706,8523409190731656716435),(1707,70125667467949770584162437),(1708,574473094970082794893887996036),(1709,609136625549358428175966994566),(1710,574473094970082798742581878982),(1711,1860020734655774742),(1712,73752444949314404689027219),(1713,16913490106),(1714,8191327264457543311495),(1715,69823657410009289765077124),(1716,72845455265533977341075596),(1717,7895918079571503816727),(1718,1117002665260949529),(1719,93696104744499372198453273),(1720,1067478469435760772),(1721,93696104915636158038458375),(1722,3456759802610970293228846808983953707041439748),(1723,12544240882069075599365),(1724,8523409192380991725769),(1725,40546017948455235769150623125876261015),(1726,8302007728900203421856),(1727,8302007724501753921695),(1728,16912810097),(1729,131952670662721),(1730,138549740429425),(1731,9187451443338951557268),(1732,131952670662777),(1733,11275214913),(1734,8892344075503443116185),(1735,11275280449),(1736,11275313217),(1737,40047699456617305820200589024550240432),(1738,16107503737),(1739,16107503681),(1740,138549740429433),(1741,812120101569158107083049582600),(1742,9076811512392851906713),(1743,8892375604549595537584),(1744,131952670662753),(1745,1080989266169765993),(1746,63778253305456582278062212),(1747,108203214796074095909396553),(1748,12544321962255732875284),(1749,1035937876733272169),(1751,73753367372096930460377261),(1752,1080956277666685001),(1753,123156577640573),(1754,131952670416961),(1755,2576128491667288936085707345477676),(1756,9003074085041173471396),(1757,1121526065091354820),(1758,12544240880419002884121),(1759,103366958029716727928528918),(1760,1121527164602982497),(1761,10810269458237556883522),(1762,314471832295639664529508581396),(1763,19275915564526236647572706930163220500),(1764,10478448724796764299284),(1765,8892393620598513279152),(1766,12544240882069075992596),(1767,12544240887016878317588),(1768,9187564039927510933664),(1769,8892344075504382976160),(1770,2576128490155799620174094440783916),(1771,3088695),(1772,977398225181523992),(1773,981901280825409620),(1774,589329584920792349826102902918),(1775,30830043577577798159613956),(1776,3579051193653321211926),(1777,604186074354943536044875022504),(1778,11363757332347545362452),(1779,84628054238689389493559318),(1780,84628386437720248095547414),(1781,84628386437726844896854036),(1782,26297272838392927807053849),(1783,7261830582517546880698291272990726),(1784,13872496542763149099063),(1785,1040457421293019305),(1786,287228688618555566307414523933),(1787,981897982155882520),(1788,959366236768223379),(1789,1013429776953188487),(1790,1080990362527146057),(1791,13872496543862660726837),(1792,6937351642940008283642415571984406),(1793,74357719601440902302261449),(1794,68009715161149554038136982),(1795,124825059259460919809728537),(1796,84628054391823321830498329),(1797,8486529194685113376822),(1798,2793783),(1799,123160269275294),(1800,93091568137790504300855325),(1801,1067452079008948356),(1802,8449581680390569533588),(1803,42041724001885539835292774635983650992),(1804,8855477612800871088297),(1805,136905774579814),(1806,217903139281424636382328029201),(1807,8302034751047723122833),(1808,9076770979996205965462),(1809,232759326963799318555384815636),(1810,2474746160557239841457292339200020),(1811,93696104730988573517668377),(1812,292180448849497571751952113689),(1813,1121530463204991192),(1814,9002984002601856114836),(1815,1008926177124515936),(1816,626473226634503924777362038946),(1817,1121530463808970968),(1818,1121530463137865944),(1819,93696437024583479422345241),(1820,9076798002144061571207),(1821,8892393620598848618670),(1822,2454463750953809558968432324689940),(1823,2150190460839210870385628521054212),(1824,999917878961954963),(1825,76473450466229844895604905),(1826,93091900179186579986096153),(1827,2393557084698662332589892580884502),(1828,1121530463204868311),(1829,1139547610493419735),(1830,9187586568371679453385),(1831,76473561187228334476247204),(1832,4949482416688578056024804088381572),(1833,1121523315305422983),(1834,76473450466229846036521136),(1835,73753182904656193364926645),(1836,84628054328761381772509201),(1837,1130525566757953671),(1838,1032478869355459468289500438581),(1839,11363716799950899027988),(1840,626471413061271037147977580700),(1841,4300366067002634613973448747712537),(1842,8892393620597372362921),(1843,9003051565391419875492),(1844,4949492321115697447297210518143173),(1845,12581224458703797551192),(1846,954873083440341017),(1847,1117009261793714201),(1848,15436030071),(1849,102762974708232082422145049),(1850,9335097462319832539309),(1851,1031442526463664276),(1852,103367511535625029246705686),(1853,9335137996365679403184),(1854,84628054130599149541924872),(1855,569488991914637386073833357332),(1856,7822122094977765023765),(1857,954848886466486293),(1858,1117016416471720056),(1859,40878466961410820634091620507504132230),(1860,38219605135926171600515435189095514137),(1861,1121528812796551337),(1862,9187586568371679535305),(1863,103367511432038389324652566),(1864,138551351042169),(1865,2352977417163207221708337916911636),(1866,314463369556634422196218044436),(1867,864795044384989340),(1868,131957302001805),(1869,2150158272886700121074969509773318),(1870,1022421581635739802),(1871,11437373172956055117849),(1872,103367843446410118131081241),(1873,1032472521387962221729939890201),(1874,9076870068535266394151),(1875,1071983720276615337),(1876,72846082625991811911721096),(1877,9335178535360133603509),(1878,12654862765077332918280),(1879,129660541019333776495550486),(1880,93392766430894901254365206),(1881,74357498236005667501957255),(1882,1035941177416278183),(1883,124825059259460919339827225),(1884,1139534412997115932),(1885,15237542093418975084594),(1886,1139534414205222940),(1887,9187491977934352736390),(1888,10884056418588134064165),(1889,9335137994714801275044),(1890,9334921800490532733085),(1891,139099495989276),(1892,1387199398966370324),(1894,8892393620597372477639),(1895,68010268396811637855158302),(1896,9113790580479540109508),(1897,9003096605238333579460),(1898,76473302878739515617616004),(1899,574473699433001609407595872390),(1900,8043708269823003770934),(1901,1135026966690889852),(1902,1013429776953188478),(1903,1035947774888738918),(1904,1080970024783314998),(1905,864790645599371318),(1906,1085495067505197167),(1907,8892393616748611764393),(1908,9003096601389706879145),(1909,92919001235520),(1910,10268688448),(1911,12953264254),(1912,8892344063958235553945),(1913,1008905281101307956),(1914,9334863202012222398485),(1915,119860593524904),(1916,139103321784348),(1917,6715425574331791884309),(1918,7261830582517546880698291272990743),(1919,9335061420876953264224),(1920,1008911878036856928),(1921,8264952076524132671509),(1922,8892344063958369771673),(1923,139103321440284),(1924,9335137996365947764900),(1925,9335137994714465509540),(1926,846786653429897554816993255431),(1927,107598678058758090038738980),(1928,8855247886883912065045),(1929,810733705034899477),(1930,9150670551779219054712),(1931,1040457421158785193),(1932,1085469776657326242),(1933,596747854320938922644857962632),(1934,125731532258736659306569753),(1935,1013398437381013534),(1936,7121262956101197283358),(1937,1135007722753720384),(1938,2454458795566284658288937383698452),(1939,12282175552),(1940,9150454352606141546512),(1941,106114214510646),(1942,12953042998),(1943,8456241176),(1944,100616656371776),(1945,824257699197222964),(1946,74961702855362755492569208),(1947,9334980354983343661120),(1948,981897982155915292),(1949,8892402623947866505385),(1950,123155570753600),(1951,8892393607403165581487),(1952,1139534415414280360),(1953,981897982156128310),(1954,123153759019073),(1955,1324114369768120326),(1956,15089819494548301324294),(1957,1315106070867517444),(1958,40047658884367738124248332023035863209),(1959,1080969472209002560),(1960,1080963974650863670),(1961,8892407130296810021038),(1962,1062975419631083653),(1963,41209232301600605717989185687038468118),(1964,76473561187226685007012004),(1965,116561655931012),(1966,4949482416688578056022604863799428),(1967,2576083923407949186644614238617620),(1968,2352977417767780825497491048996889),(1969,102266125434927),(1970,123708883837075),(1971,12544240882069076066372),(1972,8597119579990615269518),(1973,30830043577577798159638532),(1974,41875631369449486008200261808541991044),(1975,69218825511269061470003365),(1976,1116998269227999352),(1977,172881056593832657425963186654783232688134),(1978,309071609560974173557530348723795536456617748890591254),(1979,1116998269227958385),(1980,337585365832806796148407523238034906030135),(1981,2352977417163207059563356289662993),(1982,136347495702593),(1983,596758434119213226253478076578),(1984,136347831435329),(1985,136352327770232),(1986,1135039060915511368),(1987,1135039062526124128),(1988,1121495274603675700),(1989,11400610303493628665876),(1990,8892407130297883828398),(1991,1112516666678870180),(1992,123153691705409),(1993,12581062299975925776413),(1994,26599504347345279731015709),(1995,287228688692356053401134841876),(1996,11437733491712570310678),(1997,15975344274331910160431),(1998,2393542236369883328221728745922582),(1999,311992928795602618697113722910),(2000,1135043454063018049),(2001,15384980920975722192916),(2002,74959636284026668257550360),(2003,72846082639502608847601817),(2004,6247705149970195563058398654267396),(2005,8892402627796626907303),(2006,2352977417163207221696241611227156),(2007,12952993816),(2008,2352977417767780888542386730508308),(2009,2352977417163207068572754769002516),(2010,11364045576467592421401),(2011,900825487114215496),(2012,1116998821802344502),(2013,8892393620597171101872),(2014,1135044006637436982),(2015,2352977417767780888529742279680020),(2016,93696436921018280313266201),(2017,26599578147829624672264217),(2018,84628054292732034997731348),(2019,136900540088344),(2020,1121501871673442358),(2021,26599578147832373451333657),(2022,16107151425),(2023,1080969472209035328),(2024,131954281259072),(2025,126456051982423),(2026,105561505800256),(2027,3456787027693437771644485936396842251311104022),(2028,1139547060267057180),(2029,76473708689061747798482965),(2030,76473708689061746456371253),(2031,1139547060267761784),(2032,76473708391824173130383384),(2033,1116958684795887703),(2035,2821372337869551083295031648471874688030859414),(2036,42041865961388958794867407805078741042),(2037,76473450452706948768088221)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712254,get4 s2712254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x324e6498e291319 0x324a11fc255047d 0x14644348a2d1a36 0x292444a8fa505e2) (w 0x3152434c0d301c6 0x3ca41df4dad8356 0xa940cb81b106f6 0x25b41b78fe31c46)) (q (w 0x346c15c81131b5a 0x29244348303145a 0x14647d280df01c6 0x225439f80d309ce) (w 0x44c7af486985e2 0x36b625f843e9a37 0x3c0a765c3211259 0xbc41668321178a))) (q (q (w 0x225407280df10d2 0x3e962c586069e53 0x3ca27f2c30b144d 0x12e40344f298f8e) (w 0x1fec232843d086e 0x3e8c14383a110ee 0x75474d8ba31662 0x46c08b851d00d3)) (q (w 0x139c2ee85db1ebe 0x2fda0eacf29112a 0x23cc42187b30c76 0x224c44b878910b6) (w 0x1bfc60580691132 0xc844344069880a 0xc2c0ea8eca88cb 0x6a475c41d590d2)))) (q (q (q (w 0x25c76c44b9828e 0x2d473d85a90da6 0x24140e182b10dda 0x10f4259805d00ce) (w 0x41c28e8e9b086e 0x202c43b80430972 0x28ac51189791f46 0x2fec7f2830b0006)) (q (w 0x1d84178886909ce 0x176c2ee85df1e52 0x322a25cc89503aa 0x182c7d4463b8e7e) (w 0x20ac4198def0e0e 0x21e421e80650fda 0x221444587f7116a 0x1cfc74d8507111e))) (q (q (w 0x1fee18580028dff 0x18ec08381110dfd 0x225427384b9080a 0x21a43fd8f290ec2) (w 0x346c0ea85db0bba 0x756794889503aa 0x1e3425cc3551789 0x1bfe15c893b1d36)) (q (w 0xf641eb83a103ad 0x2cc639f878d1c4a 0x302a25cc7890972 0x12e437f84011902) (w 0x3ca4178873f09ce 0xa9408b811b1276 0x22541c187610572 0xa9408d811700d2))))) (q (q (q (q (w 0xc2c76582b90706 0x1d8444a873f09ce 0x119443487fb1e52 0x1f45b8406983aa) (w 0xac426f80b7085e 0x17403389050386 0x255c1aa81a9029a 0x202c449851f0b7a)) (q (w 0x28ac51189791f46 0x95c39f84e70616 0x95e7d18892822f 0x7540348e95022d) (w 0x1d8443482f1112a 0x3a4c49040699e52 0x177c6e889230376 0x45e39f84e70b96))) (q (q (w 0x8cc7ac8e7b07f9 0x268c3528453045a 0x95c60541d589b2 0x1c6408b81d507fe) (w 0x3b2c34887830572 0x24ec4a28b3f126a 0x34c27384ff0616 0x21a47948741112a)) (q (w 0x1006034846505e2 0x1dac5118e8d1439 0x11965fd8fe50616 0x28943fb8ec91eb1) (w 0xd54282850b111e 0x16f40e18957120a 0x1cfc27385cb1ba2 0x1e0c38c8e9512f2)))) (q (q (q (w 0x12e63a086910b0e 0x117415182330dd9 0x224c5b1850707a6 0x7541ff84b90a3e) (w 0x13642c387830e32 0x28ac5118a1d0d22 0x146427f84650c6a 0x1d843a0873f09ce)) (q (w 0x346c232c30b0ff6 0x3ca444a80690802 0x1a63e382f110d2 0x24fa200c30b1d95) (w 0x1f1403444b98642 0x142e5b18f6680d3 0x3bf237fc30b1461 0x4443f688b71066))) (q (q (w 0x2d0c0f5850b020e 0x139c6e383d70c16 0x10143b280df0e7e 0x21a403486fe967f) (w 0x2fee0868fc49747 0x139c640c10d1f59 0x371e07289709917 0x3a4e43480691f8d)) (q (w 0x93275cc7db1289 0xd7c7834ec987a6 0x1cfc27388669d97 0x2b0a433c11301be) (w 0x3a4c765c8671d96 0xbc444a80691746 0xbc61eb850a80d3 0x152477e84b70b99)))))) (q (q (q (q (q (w 0x21dc44988b7086e 0x171479b450b85e2 0x77c7ac89c68a93 0x2e8e3bb8b6e8b9b) (w 0x1cfc749c5d31905 0x3ed276cc76901be 0x1cfc6414efd8fee 0x2932783c76901be)) (q (w 0x2e0450b87691d26 0x1cfc3bb830b063a 0x65c6bf4e9381be 0x16e42d48c5519ce) (w 0x161c78385df12f6 0x3ca606f873f09ce 0x3cde06f873f1621 0x1ddc5c08f29146e))) (q (q (w 0x285c5d18e93147a 0x3d7e44a831d0616 0xe241c68ec10411 0x1fdc74f82ef1716) (w 0x321c582888f10b6 0x37c273861307ae 0x28dc7e182b90ed2 0x23a400383f69d83)) (q (w 0x79c1008e6717e2 0x2fc65c582ef11d3 0x28fc7c589ed0c1e 0x3d7c520867f1d82) (w 0x1d0428c84ff1e52 0x3a4c51e80df0e7e 0x1da43bb8b811746 0xc741858a170572)))) (q (q (q (w 0x3a4e18e8a4d112a 0x1fd2610cc210a45 0x1934325820107fe 0x3d7e3e18a869d83) (w 0x3a4c7b3c31f1251 0x3eb618689d69f53 0x3ea67498fa913b1 0x174c7dac1131b89)) (q (w 0x3c1a7e2c0df0e7e 0x174c6e24fe58226 0xefa7f6c0df0e7e 0x3a4c4eb4fef9676) (w 0x3fc61838fa91f8a 0x3fc47f9c31313a9 0x7a441b4ff19d26 0x2e2c1c4838d0412))) (q (q (w 0x216c3fb8e9f05de 0xf5c2838b05111e 0x37c39f876109ce 0x2bea41bc2b90226) (w 0x2d8c58e4b059d5a 0x37c39f81491016 0x3fde41a81d69feb 0x24a7fcc67d1d19)) (q (w 0x1941c4838d04aa 0x3e2c7fa8e9f1716 0x277c7e1883713da 0x27944eb81131ff2) (w 0x18d406f873f0e82 0x3ab46754093860e 0x3ab62d48ef6906f 0x3fee6bf8ff58b72))))) (q (q (q (q (w 0x3f942ef8975038a 0x2c444ef4ffd8b0e 0x27a44f289d71ffa 0x24e04980df0e7e) (w 0x24a74dc3c31d35 0x3a4c7f88ff3060e 0x3f144eb40939f52 0x177c0cc8a769f8b)) (q (w 0x3bda7fec761021a 0x16e42d4877f1afe 0x25d40e2863b13be 0x27a40898f070bbe) (w 0x3a4c06f89e513ae 0x24c3b7876b1f52 0xe3c15240939fe2 0x24c7f94fa98bbe))) (q (q (w 0xc1c4eb40939d26 0x24c74989f49fe3 0x3fce3fb82d08127 0x2762746c6891d19) (w 0x2e92049ce930126 0x27aa5d2cac707ae 0x24e0498a43063a 0x3fa72ec73f1cb9)) (q (w 0xc744944e938da6 0xc747e2831f1fff 0xc7418989d5060e 0x27647e2c31d13ea) (w 0xc2c5c08feca003 0x3f145d187772002 0x2e2c30c85069fdb 0x226444987f716c6)))) (q (q (q (w 0x1cfc273811315f6 0x3f244ec500181be 0x400e3e18a469f93 0x3fb4802cbed13f1) (w 0x3f167e28a4d1f8a 0x3fb651185871439 0x2c0c0a48431133d 0x401e44788851022)) (q (w 0x44c4ef83d70a0e 0x37c4f289d70b0e 0xd12804c73b09ce 0x31e431582850d62) (w 0x8040f381c5077e 0xbbc5c5897506f6 0x3b042ef834b1d3e 0x3f0c30789ed1f16))) (q (q (w 0x279c15c81131fca 0x40244f289e913ae 0x2e8c4ea873f01be 0xc74189878309ce) (w 0x195c3a08fc5060e 0x277a760c7610126 0x161c06f81130c76 0x2dbc4f289d513ae)) (q (w 0xc4c3c187771d82 0x1d047e28307063a 0x522760c0930cae 0xc744fa5009908e) (w 0x321a760cec12017 0x285c5c080df200e 0x276418b830b13f2 0x28dc3bb84e70c26))))))) (q (q (q (q (q (q (w 0x27b47c58bf0990f 0x183c3a0851909fe 0x1da415c80df0e7e 0xc2c4fc8a171702) (w 0x28fc3bb89d9062e 0x161c2c5892f190e 0x3f1432b8783147a 0x2fc676087410126)) (q (w 0xc2c4fc8f37142d 0x2fc452089d9062e 0x162c2c3892f146e 0x3f143c18ec1147a) (w 0x2fc604986570e82 0x27a2643c6b91675 0x25d2760c76b063a 0x397478e4fc5838a))) (q (q (w 0xbbc3d886390c6e 0xae478389ed1d3e 0x2754089873f01be 0xc4c18e89f513ae) (w 0x3b043b7875509ce 0x24e5f880931746 0x28f431d8f29146d 0xc5c4fc80df1db2)) (q (w 0x1dac5208a4d13b2 0x24c50b8ba30226 0x1bb2049cbf10ede 0x1b4c37246378da6) (w 0x1ec608c8fa88c77 0x1ac433789d10c51 0x1ec25d1c60f0e92 0x21a44f84bf18572)))) (q (q (q (w 0x18ba760c09301a6 0x3b563a486291daa 0x18ba76cc1e71ccd 0x27c2783c3ed03f2) (w 0x32ec1df4f1d861e 0x2f1c36a8b3b1e53 0x24ec0de84d91e76 0x2dac5f889230f7e)) (q (w 0x3ea615789270eb6 0xefc1138c651ccd 0x1d6c5f84c658e92 0x40363de8944a00f) (w 0x24d449486571f52 0x252c7608b6f127e 0x2cec35c8dca9f53 0x1bba807c989156a))) (q (q (w 0x352c1f280d5098a 0x404631586290f1e 0x195c37684d913c9 0x393e3a48e4ea027) (w 0x352c36a87bf2025 0x16247fd8b88a027 0x1d6c5b489e517e2 0x6f48038a2296d3)) (q (w 0x1efc1828b69039e 0xc6c5b789df1f52 0x1c7c80841bd9f52 0x1ac43a48c99124a) (w 0x3ea40de8eee96d3 0x6f459c8928837b 0x2dd418d892a9713 0x249a0decb89037a))))) (q (q (q (q (w 0x1ef45074b898636 0x27bc5d189e69ddf 0x3d6c3144fa99b56 0x3d6435881f31eb7) (w 0x24f2808c7490c1e 0x195c27f90110636 0x405418d8944a02b 0x405418d893ea02b)) (q (w 0x10b433586691f52 0x2dbc76081bd09fe 0xfb40f98e66837b 0x250418d89ea9d83) (w 0x2da449e41bd837a 0x40564938935128a 0x26544f78b6913cd 0x2da44c4501793be))) (q (q (w 0xc6c80b50199302 0x196c0698657202a 0x6f45b780d30cbe 0x37d45c38920a02b) (w 0x1ccc1a58b6b0572 0x279c72a89e4970f 0x139c5c34e5593be 0x2e1e5b7901506de)) (q (w 0x57e0bb808302bd 0xda45c38b391255 0x1c7c4564b87a02a 0x22b63a486b11932) (w 0x2e1c5b7866301a5 0x174c64941bd837a 0x2d8c6324b878ec2 0x2b340cb889306f6)))) (q (q (q (w 0x40047118afb054a 0x28b408982b9170e 0x37c39f84e70606 0x24c3b08ae110d2) (w 0x3f8c64942a5837a 0x27c41528af490d3 0x2842152c09315ae 0xa9604982a51e3a)) (q (w 0x27c41818fc31459 0xa941a583691422 0x2b32152c093037a 0x1a145b44afb8e92) (w 0x37c39f8fb496d3 0x31960de80931f72 0x6f46328b871f71 0xc3c5084b878126))) (q (q (w 0x24c4f88b8718cb 0x31944348fe49927 0x6f44f88303145a 0xa9615287650126) (w 0x2892434c4d916c1 0x267450e8a2b16d2 0x29f45b48ab496c3 0xf0c5a94c65957a)) (q (w 0x3dec7634fb5878a 0x3ee606f86529ef7 0x124c58188730a3d 0x16e42828ef7110a) (w 0x85c431801b09ce 0xd240b2816706fa 0x352c1548791058a 0x25d40e28399077e)))))) (q (q (q (q (q (w 0x4040888107021a 0x40044f489d71f72 0x1d6c80b89e50cb6 0x3ed406986570e66) (w 0x34dc79d416781be 0xdec30c8a2305ba 0x23cc1df85070606 0x225c0cb87f716c6)) (q (w 0x298453b88991126 0xabc06f873309ce 0xaa63ad80d32002 0xefc26c8bc71675) (w 0xabc7908a2312f2 0xaa4086830310e7 0x1d6c06990010cae 0xaa41818a588553))) (q (q (w 0x34c3ad86132002 0x403c0cb83be8553 0xc0c5b090071c46 0x37c069865716d2) (w 0x404453f48f3855e 0x13fc15488f31502 0x21f2154c0d30cae 0x2d8600b800d0026)) (q (w 0x1ac437785a9098e 0x31944798e7b14fe 0x59c15782a90cb6 0x194a0b3c0d30cae) (w 0xc0c51582a98226 0x59e06f816713de 0x2824479c6d316e5 0x2da479d8a070cb6)))) (q (q (q (w 0x27fc5078a05055e 0x34c3df816713aa 0x34de06c8ec682cf 0x1efc69b82a91575) (w 0x59e0b3830f02ce 0x2c12154c30f13dd 0x26644ce80df0226 0x8e4187830300ba)) (q (w 0x7844ca89c7055e 0x195c3ad816703be 0x2a320b3c7bd01a6 0x218255dcad116d2) (w 0x37c50a4861832e 0x2e2c7a58b009f6b 0x44c7da86529e97 0x27d27dac9f51e56))) (q (q (w 0x3ed67da8fb9861e 0x3f8e395859d09f9 0x210a0b3c1671f69 0x3a7c5e488530c2a) (w 0x44c3ad87af0f52 0x1ccc06984e70572 0x28144798f3a9f6b 0xabc7da89ff1412)) (q (w 0x3bd409e82e50652 0x34c32d81670ba6 0x1eac1408db691e7 0x5cc12d80830f5e) (w 0x5640b88201011e 0xd2440f80ff0962 0x223c44584150da6 0x3bdc1968791058a))))) (q (q (q (q (w 0xa4c6a58505034e 0xefc2dc8ec70b52 0x71468683991202 0x27944eb897509b2) (w 0x27ac4ef89db13d2 0x34c32b873309ce 0x20e2e985df0b96 0x20c18188731439)) (q (w 0x34c32b865b11e6 0x59c2e98ef50bbe 0x1b7c8088c72811f 0x1ae426384d90dce) (w 0x16a459d839b178e 0xabc73d81c5077e 0x96e80b8c652032 0x34dc6868f7b1201))) (q (q (w 0x195c39989df12ea 0x177c2738113061e 0x20a196c0d30ba6 0xcb418785d31a6e) (w 0x13fc12d865b011e 0x174c2ef80d30cae 0x208c7a5408382ce 0x96e4f68fc0811f)) (q (w 0x28ac1878f11141e 0x4f404189ef0606 0x282a041c1670e66 0x1ef4041432d9cba) (w 0xe66181899c8107 0x1ef42e647ab9f6a 0x3bd43d589bb0e92 0x1eae0f285d31332)))) (q (q (q (w 0x59c0418995061e 0x6f415289f50107 0x17e462a48738126 0x1ccc2738a1501be) (w 0x2f1c7f745f98226 0x2b0c4c884d9038a 0x285471482af151a 0x195c3ad85f915e2)) (q (w 0x24c0de808302ce 0xa94069866510e6 0x6f415280831e56 0x59a479c8730126) (w 0xa9404980830bf2 0x20c55d45f9837a 0x6f4152809311e6 0x2e2c7eb8e9e91e7))) (q (q (w 0x1d6c7c589ed1f86 0x319615c81130e66 0x3b247334d37942a 0x3a7c3a481e702fa) (w 0x285450d8adb1716 0x27b469b873301a6 0x6f43998ae91f16 0x283c7148c649b6f)) (q (w 0x23cc6db865f15ba 0x34c3ad85f91dea 0x6f4152808302ce 0x20c79588730126) (w 0x21cc04981bd054a 0x6f4152808313a6 0xa940418fb90126 0x27a2041c093037a)))))))) (q (q (q (q (q (q (q (w 0x184c4ef8da32026 0x1b5479d41678cb6 0x27fc5048a050bf3 0x1d6c80087bf10e7) (w 0x237a479c0d30cb6 0x17e45134c659fe6 0x1efc52cca591446 0x184c181865b11e6)) (q (w 0x400451a48f381a6 0x19943ad88f3141e 0x23ce06986130606 0x184c52c8fb510e5) (w 0x21ce2e980d30cb6 0x21cc5078fb51469 0x59c14c830311e6 0x30c406986130cca))) (q (q (w 0x36246a58e5482cf 0x21ce06986570f7e 0x281c479c8691409 0x22643fb8b0113fe) (w 0x28d60898a610f7e 0x288a52cc3031449 0x368e1818a1d10d2 0x28d651a8a590f7e)) (q (w 0x27fa6dbcfc3140d 0x174c6db8fc311e6 0x23cc6d18a5891e7 0x283a479ca350ba6) (w 0x3d4251ac7bd1f86 0xa644798a350606 0xd2c65d816710e6 0x59e1b4836f06c6)))) (q (q (q (w 0x34c3ad90010731 0x197c70c89be8733 0x1d242e6899d1eb2 0x1eac1cc89bb1f86) (w 0x79412489951332 0xd2c069816703be 0x2eac4a1416786d2 0x28541cccb01109a)) (q (w 0xd2c1b4836f1862 0xa9404181671e5a 0x17b42514083837a 0x28445c389f082cf) (w 0x10c45a944a38126 0x44c0698b05086a 0x1ccc3b080df04b6 0x1b9c36a8cba84b7))) (q (q (w 0x283c8088a088f57 0x289a439c65714d6 0x13fc1818a252022 0x198c77080d30cae) (w 0x34c33586691f52 0x21cc12d84ff085a 0x19ac33486631f52 0x6f427f84a301a6)) (q (w 0x352a12dc083085a 0xc3c7d444a3924a 0x19a4335842d09fe 0x20c12d8c9301a6) (w 0x2ba47148d3684b7 0x198c43980df0eb6 0x34c33586691f52 0x20c216825b054a))))) (q (q (q (q (w 0x3ea479581bd09fe 0x10b4335825b0cd2 0x13fc15280d30106 0x96e06f8398837b) (w 0x19a47d4830f0379 0x10b415280d30cd6 0x3e9a041c4ff0106 0x28dc51e8b77037e)) (q (w 0x24bc4ec81bd8f7e 0x29244fc900712f6 0x29247a780830126 0xa965b580830126) (w 0x34c3ad8fb52001 0x1054749439981be 0x16a42dc8ce690e7 0x1efc51e887311e7))) (q (q (w 0x29041cc89bb98ce 0x34c4fc86570cb6 0x20c51b80931492 0x21a451e4399854a) (w 0x28fc4928f190f7e 0x28dc4ec89a10732 0x3d3c04180931492 0xe6604180931492)) (q (w 0x291c51f90111481 0x10b433586690cc6 0x195c27f8399137f 0x24c52480d313b2) (w 0x6f44bd43998106 0x291c4ec89f9200e 0x24c52480d30cca 0x6f65b58083125e)))) (q (q (q (w 0x1fdc4d4861905a1 0x26ea51ac8991126 0x291c52081bd04b6 0x27e432b86650cb6) (w 0xd2c0498a4901a6 0x6f60418a370732 0x652332c2b10ddd 0x25ec62a89bb8202)) (q (w 0x3ff40d384ab095e 0xce419d895911e6 0x3c64372890706ce 0x28f443484d90562) (w 0x268427386b10f7e 0x292406986570e66 0x37c7a780930106 0x28dc0de8a3f054a))) (q (q (w 0x24c52489d913f2 0x26fa0dec3990106 0x2fba152c9d90cae 0x6f4526436787ca) (w 0x292406984ff054a 0x21ca0dec0930106 0x339c26286d31f56 0x3644ac85b10b8a)) (q (w 0xe662628636854b 0x133c31bc6b70ddd 0x1e4478c839919ce 0x1f924dfc9a10f1e) (w 0x21bc66c83fd0036 0x126420887af10be 0x10c329805d07fe 0x13fc0898b7b133e)))))) (q (q (q (q (q (w 0x216c09e875b0a32 0x2214581888f1022 0x1ccc273850516c6 0x28cc5ba82a51dc6) (w 0x29044df8e310c26 0x195c4d089d90cb6 0x34c3348a37037a 0x293404180931492)) (q (w 0x113c78d40438106 0x28dc37386ef19fe 0xdc41b28663053a 0x1c7c3078c991482) (w 0x27640f88f0b0c56 0x26840218a3f0d62 0x20c52480d30cae 0x10e0de874d0126))) (q (q (w 0x6f652387bd1499 0x24c0418a490086 0x20e3698ce88087 0x31da049c6b904a1) (w 0x1b4c70142a18542 0xa0e14186e6854b 0xa0a227c6d70dc9 0x97c37742838516)) (q (w 0x217e6f1862b089a 0x2744341860f1b76 0x1a0c3078dbb1c56 0x378c132862a937f) (w 0x1d2438b87191932 0x1fa252cc6830d62 0x259242fc68310be 0x1c0fd4b058352)))) (q (q (q (w 0x2dae37e804296a7 0x3fea5bac7c70085 0x2fc45bbc975037e 0x1dbc4fa89d70646) (w 0xea42c387830eaa 0x1a3c3a089d50086 0x2e1c5b589e4970f 0x163a5c3c9f113be)) (q (w 0x2fbe3b78783061a 0x149428f81111ee5 0x25a64b4876109ce 0x1e94300863b16e5) (w 0x38ac2c5832298ef 0x27443f44c938cee 0x1ac43a08c990e3e 0x12bc05749d18d06))) (q (q (w 0xfdc018802f001a 0x98415a81e70c5a 0x3a5c37286ef1382 0x16f430086031e26) (w 0x2fbc18685b90b52 0x10c1d484e70a32 0x1d0434187830d62 0x13fc4e887a314b2)) (q (w 0x182c28540af8e7e 0x27a43b284051686 0x17dc5f786570cee 0x10b4273851909fe) (w 0xf5c4ed89eb0e82 0x274612426185ca 0x30544808147073a 0x254c369883d0352))))) (q (q (q (q (w 0x180430185fd1dee 0x26542dc85a90b7a 0x20445fd897501be 0x37c2838043111e) (w 0xad627383d70e7e 0x38aa285c65d167d 0x142c4f48677056a 0x9844f2830d1252)) (q (w 0x9864ed874105ca 0x6fc25985cb1f49 0x224c4ba84370a3e 0x101417888ef10ee) (w 0x279464989e90cba 0xae41a0892916d6 0xf5c13089d70ed2 0x1d0402183a909ce))) (q (q (w 0x127c0c6426193aa 0x3bdc36b809f0dca 0x5e42e285b117f2 0x23bc7ca897512a6) (w 0x5540a882b9080a 0x1e0c4eb89e90646 0x29644e880af137e 0x9844f386b10d06)) (q (w 0x13fc3a089d5132a 0x10b402183a909ce 0x19bc6dc40af970e 0x2be05789f082a3) (w 0x10a0aac76b1ff1 0x2be05789ef1b16 0x5e6746876f0645 0x98639f82bd1f2d)))) (q (q (q (w 0x3b5215acd7f16e5 0xd0600382f187ee 0x13f2285c2b90ba1 0xd24063c0c70b4a) (w 0x35e22d2c2c50fe2 0x15bc46c47a38ae2 0x20f633c88728fe3 0x37c2439c7431c69)) (q (w 0x1da440348d98e6a 0x23be3a18e8c900f 0x17324dfc763191d 0x1d4478345cd83ca) (w 0x2cfe39a8e5e9383 0xa925a1c7731a51 0xf1c5f242a58cf2 0x26b639e89ac878f))) (q (q (w 0x26f25bdc55316f5 0x1cfc57f43c38786 0x2bfe3b88d4c937b 0x3c32353c54d0d4d) (w 0x16247d34b878ed2 0x93e2af824e97cb 0x30e25f7c5471c45 0x1da46704bf98e7e)) (q (w 0x30562ae8ea297f7 0x38fa306c7390c19 0x42c7ce43c5878a 0x1ec63b487b0984b) (w 0x385a5f8c76117e1 0x151c53b4c3990d2 0x9ce101827294ef 0x1a8a5d3c73b174d))))))) (q (q (q (q (q (q (w 0x35c79246a38ed2 0x9362a3824c991f 0x308241bc551106d 0x1cec6814c218ed2) (w 0x217e3a1885e9927 0x9ca2e6c7490b99 0x154c64742738ece 0x33863ab8dfe991f)) (q (w 0x5520eac69303a9 0xf5c1b54cff8e82 0x340e18c892886d7 0x3be2694c3ff08a5) (w 0x395c64c4d378352 0xffc6ae4d4d8d62 0x6a46f68e311a9a 0x1e0c4a987170e32))) (q (q (w 0x27942c384d90b7a 0x1a3c18089d70f8e 0x360c4ca874109fe 0x1f1c4f24d4d8086) (w 0x277c6a68d029af3 0x5426a6c9f5015e 0x362e35889d105be 0x10a6d1c30113ad)) (q (w 0x3d8477c4d799af2 0x36de02183d70e76 0x24a46db8d8b13cd 0x10b43a084ff0632) (w 0x10c6c18d791b46 0x368c69b87f29af3 0x35e44f484050086 0x35346818b7513ca)))) (q (q (q (w 0x1bfc681c0af13ea 0x10c7658a149a6f 0xc844a58d371a9b 0x35344a54d379a06) (w 0x131436b86ec9a9b 0x2dd43e284649af3 0xc2c49689f71452 0x34dc68180430642)) (q (w 0x202431c8d5e88cb 0xad40cb8b0f0fe6 0x33fc2c388951412 0x346c50289ff12ee) (w 0xe0c08987c71d2a 0x3e8c42942b58086 0x95c605863917ea 0x139c021894100d2))) (q (q (w 0x302e3e2894484af 0x33fc25c8257022e 0x1d8419089351276 0x2dd402182b90706) (w 0x340c69b8465056a 0x45c190892a822f 0x340c69b8465056a 0x2e9208bcd03062e)) (q (w 0x95e03486990d3a 0x1a215ac67f1c55 0x22bc4cf84311a3e 0x1e14442888b1606) (w 0x139c1eb873b06d6 0x19c0a644658226 0x1b4c7a144b9835e 0xac473d86ed0b52))))) (q (q (q (q (w 0x163c25c890509be 0x289c515876b0f06 0x1d0428c84ff0616 0x199c32e813d085a) (w 0x223c408804300d2 0x199234cc4e706d6 0x12e4482866589be 0x1e167d186b11016)) (q (w 0x288c3c287c51455 0xc2c4fb8a2516ea 0x1a6634c804309ce 0x1a6634c830b1451) (w 0x139c32b868b04ad 0x1d0463b8e2a84af 0x216c37885068f0b 0x33ac41b8899086a))) (q (q (w 0x274241bc11309ce 0x1f145038a0f0f0a 0x28144e188371412 0xe0c0fe8895140e) (w 0x13fc34c8d1b08ca 0x95c21683a909ce 0x119620081fd8086 0x24ea34cc7c71275)) (q (w 0x34dc0fe83211752 0x2f123c2cd03022e 0x1fdc49582b90ba2 0x139c1b5888f0642) (w 0x20de23281fd0086 0x1fdc5fb88e905ad 0x183c609888f10b6 0x24f449f82b90e7e)))) (q (q (q (w 0x146427f83211256 0x2c7244ac0430e82 0xb5442688e99756 0xae439f89d10696) (w 0x13fc495893d128a 0x20dc44a8661085a 0x1e14190894100d2 0x10b469b81fd08ca)) (q (w 0x10c681811704ae 0x24a208bcd03062e 0x16a467441fd8a8e 0x11961e9850884af) (w 0x1b923c2c54113c9 0x32145bb48378546 0x22562de8b8306aa 0x45c29f873b1f5a))) (q (q (w 0x45c3c281fd13aa 0x241608b854313be 0x5e649a81791279 0xc3439f889513ad) (w 0x151c1d4890502f2 0x45c29f87850a86 0x150c4ef89d50e82 0x7f408b4179822e)) (q (w 0x7f418f89d883fb 0xc640fe417982f2 0x65c1d9417982f2 0x219479d8dd10526) (w 0x37dc5cc84a7094a 0x16a42dc83550ba2 0x100415c85bd1242 0x1e0c38c84ff03aa)))))) (q (q (q (q (q (w 0x1d0434a894b0706 0x2dbc4a58c0b0802 0x13fc32289351276 0x151c2a1853f0a32) (w 0xc840bc81170a82 0x45e0bc831702f2 0x2afc2a380431efa 0x2b320bcc117128e)) (q (w 0x6a453b8ec10d42 0xdf44b6810102ae 0x2bd474a898d0b7a 0x13645e389cb172a) (w 0x28b410780e30cae 0x151c57080430b26 0x45c0bc85f7128e 0x41c08880a483fb))) (q (q (w 0x139c3508a770202 0x164c516873f14da 0x6a431285f715c2 0x26342de896d06aa) (w 0x151c02180af1d2a 0x29608b8a11128e 0x12ac492833b0329 0x3c644738157095e)) (q (w 0x16a42dc8f550dca 0x29456686b110d2 0x272c74a898d073a 0x38c32b84d9178e) (w 0x2b840218593145a 0x151c05781790bee 0x2bd408b8a11128e 0x151c05781fd014b)))) (q (q (q (w 0x55e08b8a11128e 0x25b408081a914ed 0x26342de837d0d42 0x83c5ca8af51d2a) (w 0x28b407186571396 0x151c57080430b26 0x29408b85f7128e 0x2f1c0ab8749159a)) (q (w 0x10c071865709b2 0x151c057817915c2 0x2ee408b8a11128e 0x251c2a3804315ea) (w 0x1c8c17d40a5822e 0x179c79a41578e2e 0xece7be8abe83fb 0x4041be44018086))) (q (q (w 0x137c15581a914ee 0x16f448d896d0d42 0x2bb4408820f0972 0x1974333888f15ae) (w 0x195c4e584e706d6 0x251c2a3804301c6 0x45c57a8b9515c2 0x1e243f189688557)) (q (w 0xadc598878d05aa 0x4b47ee82fb04c2 0x310c213839d0076 0x37cc753860f094e) (w 0x146431a8773041e 0x1cfc4e58a6d09ce 0x151c02180e30cae 0x2bd45ca8a8915c2))))) (q (q (q (q (w 0x246a130c117159a 0x3f9c40881c30972 0x7f44738101111e 0x16a42dc8f57163a) (w 0x2b5c3308aed0b7a 0x5e41558acd04c2 0x284439f89cb09ce 0x151c02180af01c6)) (q (w 0x2945448ae1128e 0x219c2c940a5822e 0x38e2a38043022e 0x139c0528c811319) (w 0x28b42a380430e7e 0x45c508894701c6 0xeca052c0af0612 0x3fa4071c043022e))) (q (q (w 0x139c0528a2d0572 0x29608b80431422 0x139c7828b511de1 0x7f608b89f082f3) (w 0x28b40fe82ff0149 0x6a47ec4261822e 0x2afc5f782ab928e 0x10c4a38af50f8e)) (q (w 0x3de22c9c11704c2 0x98402187c70f2e 0x22b2312c11715ea 0x2d8c58383710de2) (w 0x1b944058809050a 0x1a1415586b1161e 0x272c27384d910d2 0x1f1c55f8383014a)))) (q (q (q (w 0x10c4a38af50226 0x45c3128acd04c2 0x45c57a80431772 0x29418a81fc8c4b) (w 0x32312c625014b 0x932322c4cd0986 0x2c0c3788cd912d2 0x176c5878809160e)) (q (w 0x251c2c982ab0226 0xe0c5ca8a6d15c2 0x2a2457a804304c2 0x29407181170c4a) (w 0x38e0d48146814b 0x2dba126c7f91011 0x2afc5f28aed1266 0x15044a38a8903fa))) (q (q (w 0x45c05285430a8e 0x29241aa8b9a84c3 0x9840e381cf12da 0x150455f8fe1131a) (w 0x151c4a3854303fa 0x45c508873f014a 0x2942a38947062a 0x254a052c11703fa)) (q (w 0x6cc490411781b2 0x150449d41ad835a 0x27945b581fd8a8e 0x98418c80ae84c3) (w 0x24a2130c9f10f0a 0x16f418c8117822e 0x2bc13080a50557 0x164e605894a815f))))))))) (q (q (q (q (q (q (q (q (w 0x2d022edcdc71429 0x24a42de895301ca 0x2bc2a38261014a 0x27c405282610556) (w 0xc2c6a68efa815f 0x3c0c3e380af014a 0x3c4c2de8043014a 0x16f40fe4261814a)) (q (w 0xc840528f1304c2 0x2be0578317015e 0x3f6c05241fd8802 0x2bc50881fd015e) (w 0x2d642de894e84c3 0x9840fe80af014a 0x2947ed8b7883fb 0x151c4a38541157e))) (q (q (w 0x279a052c0af03fa 0x7f64ef80af8cd2 0x1e9a130cdb113bd 0x363c02142ab8e22) (w 0x33a2200c0a50a8a 0x189638b878f054a 0x1a862a28cbf0085 0x183c0a882651bc5)) (q (w 0x1e1620e83cc8e47 0x10a2edc5bd0bb5 0x1e2605285451e8a 0x28d440883b1028d) (w 0xf9c12b478d9132 0x14941ff859104af 0x252c45280750f1a 0x20f40808127025a)))) (q (q (q (w 0x1464107837d0612 0x1d6c3bb84e709fe 0x2f1c4e985450086 0x34c32b840109b2) (w 0x40044a54127814a 0xec4586417982f2 0x252c089825b075a 0x28c40bc85cb1d9e)) (q (w 0x1ccc3ad817b024e 0x1b8420085450086 0x49e05280d30cd2 0x3bc4231841504ad) (w 0x2644645894b1e0a 0x294450a85db024e 0x1ccc06984ff15a2 0x2942a280430802))) (q (q (w 0x196c56d41278f12 0x196c504417995a2 0x2dfc55b4257940e 0xeb60df8be486fb) (w 0x294069812702f1 0x2942a280430f82 0xec63e08a14824f 0x151402187c10f11)) (q (w 0x136431d43e7814a 0x16a42dc83f701aa 0x54431481f307ce 0x34c32b84ff0c1e) (w 0x1ac43a48401014a 0x1f645024463824e 0x65409688a48c77 0x249419d84ab186a))))) (q (q (q (q (w 0x3c641ce86df095e 0x21a45e386e5053a 0x1ac454684d91eaa 0x252a096c6e10b9a) (w 0x247c78281a51f7e 0x1b94158829d177e 0x264454684d910d2 0x1514021873309ce)) (q (w 0x2b6c331812d0d62 0x1004093846307ce 0x176c05280d30cae 0xd7c4a5412d87ce) (w 0x2efc2de8f0512e2 0x136443486e5053a 0x198c3588a8d1462 0xf9c021812d15b6))) (q (q (w 0x195c200812708c6 0x1f0405280d30a8a 0xec405285450086 0x49e05285450086) (w 0x2a02096c40105fe 0x2b120d2c6690cb6 0x6960d28a7f0cc6 0x16f462a81a912e1)) (q (w 0x1ccc2738a310226 0xf9c05285450086 0x10c3e0894b025a 0x2542096c0a50a8a) (w 0xf9c09687c10b7a 0xc5405285450086 0xf42021c1270802 0x49e0098017001a)))) (q (q (q (w 0x4b6507865f1411 0x10e02186a10149 0xf9e543865f1501 0x51a231c04313c1) (w 0x41e27781071626 0x176e54e8cff1521 0x183c71986b110bd 0x16b42df8ef68d43)) (q (w 0x16a42dc8dda8f13 0x183c3398bd88f1b 0x64c24f80b48ce7 0x16fc47347f9813a) (w 0x1dcc743483d8b5a 0x7cc611485f841e 0x16f44b048658c1e 0xf3448548678b6a))) (q (q (w 0xd6441f489587a2 0xf6c5c948ad869e 0xfe21edc1eb135a 0xaec16a49058906) (w 0xe342778dde8577 0x2c0c70389b90a46 0x44c17280030ed2 0x2c1c4df8ac29217)) (q (w 0x2f8a4b4c1131012 0x25624e1c76b0cfa 0x154c65a4a079e3e 0x4c00b83ca946b) (w 0xfcc1f78a8188e6 0x184203852687df 0x242c02486a68a4f 0x174c0898b031372)))))) (q (q (q (q (q (w 0x242c0248520961f 0x2c4e58181131372 0x2592481c1a71205 0x219c5484b1d8b86) (w 0x2d060898bcc9663 0x16a02fc4c100bd 0x16e2118655095e 0x542260c7ed1159)) (q (w 0xc244f84b518e92 0x2dbc2a58f7c96b3 0x27ba5b5c54b0a9a 0x2eca5bac9450642) (w 0x15345b78ba90f8e 0x38525b5cb6b0a96 0x1ac41f4868512b6 0x3844d6495b8e96))) (q (q (w 0x2dde18d89ee81c3 0x2de657687c315e9 0x2de45bfc7bf19a5 0xbbc1ac8f9e96f3) (w 0x2e645838b3f1d3e 0xae40a3880b1012 0x2e0e06b875b0226 0x2e4e515830313dd)) (q (w 0x381c4048e0915f1 0x2d665ac8a2c95f3 0x51c5cdc847167d 0x2e265c48994974b) (w 0x2be45a6cb4d128d 0x174c5b5898d071e 0x39e416a4af995ea 0x202c4048b991606)))) (q (q (q (w 0x44c0d580d7028e 0x25b45a68ba98572 0x174c5ca834b06de 0x2540544b4d95ea) (w 0x2004031807f0976 0x13b44568d751722 0x148c1c682050816 0x381c4dc88030a42)) (q (w 0x20244068b071606 0xd641a78107028e 0x25b448d8ba901ae 0x29b40cb81b90382) (w 0x5ec15c85d315c2 0x20246f4407f8226 0xdec2e18e0712da 0x251c089807f077e))) (q (q (w 0x27c42e9831b055e 0x2de45b58af9169a 0x1fe56b8af5172a 0x148c58b86f505a9) (w 0x202c4048b991606 0x2a618189f0812b 0x28b204ac095028d 0x1fe03f840b8152)) (q (w 0xc0c4a38ba91459 0x19bc39144bb8636 0xe3448b47238d62 0x2c3c70389b90002) (w 0xd641a781471012 0x2b8425d80d70356 0x28b408986350ba6 0x27c418d89470606))))) (q (q (q (q (w 0x2bd403f85c312da 0x25203fcb9516d6 0x252a04ac10d01ae 0x67404a84bb8636) (w 0x17541a5836f12e2 0x2aea400c9910a32 0x200e4e9865b0cc6 0x264439a8c8f0975)) (q (w 0x170c4b848039006 0x27d440088031577 0x20063df8b6b15b6 0x16fc2fd80831879) (w 0x382440888a70b5a 0x19ec15784bb033a 0x264440089f51576 0x1efc5b585190baa))) (q (q (w 0x6ac5c18f2a833b 0xc6c4a585c312e2 0x27d40bd8ae90752 0x2dac03f87bf033a) (w 0x292203fcb9516f2 0x29320cecaf50f8e 0x6760ce87d90f7e 0x3abc42c407f80fe)) (q (w 0x2c6a2eac1191d3e 0x20061c781191832 0x2852154c2a9141d 0x200e3df807f1f72) (w 0x235442d8b031c01 0x2be63ad877d11be 0x2a22401c8030339 0x67258dc91b00ce)))) (q (q (q (w 0x1fc4018a111e3a 0x254c5d4892880ff 0x2d3675c892e9007 0x2e0e51587db142d) (w 0x2f8a2eac38f0ba9 0x1c7c64c4b918d1e 0x9dc6ba8b0e9773 0x2c1c4dc8e07135a)) (q (w 0x51c40588091732 0xd641a78113020e 0x24a440180d70356 0x309c4f5895313ce) (w 0xae43b4851913ea 0x3fc42e182e50006 0x1b9c250800c9007 0xdb41dc81fb0dde))) (q (q (w 0x18a4316871f1932 0x16b42df87830a1a 0x1d2c358868314b2 0xdb418f880286db) (w 0xdb603f8b6b13aa 0x2b44401c7c7147d 0x2f163e38ada961f 0x1f1c5184bcd9482)) (q (w 0x2f5260cca171817 0x2c544fc436d86da 0x30d628687e8984f 0xd5406b8b9d1bd5) (w 0x44c55d8c3d8572 0xc2c60c8a4d1296 0x31de587873d0642 0x2dac03f836d063a))))))) (q (q (q (q (q (q (w 0x26b41c68d749903 0x20245cc8b071c0e 0x41c1ac834f1016 0x318406b8ba9028e) (w 0x174c15c876912b2 0x24bc2e181131486 0x1fec5878c810f8e 0xc2c5b5831d1832)) (q (w 0x41e03f836d0642 0x30f46f586f51391 0x101455d811301ae 0xfa47688b908ff7) (w 0x252c3fd8a8c9393 0x31846f347fb949a 0x20442e18ba992b2 0x44c20286a71132))) (q (q (w 0x1fec3e3892f146e 0x1a4408386b11392 0xc2c5b5831d1832 0x1fc1b683210e96) (w 0x1ac42868dba820f 0x31dc353c74b1c66 0xdb418e8107179a 0x26b23fdc07f16d6)) (q (w 0x202c404890b1732 0x31845d480d70a4e 0x170c2e982b912b2 0x1f1c4978a371702) (w 0x270c3538b0f0ff6 0x30643bb8107179a 0x1d2c1858b6b063a 0x309c03f836d0642)))) (q (q (q (w 0x41e03f836d063a 0x27d21b6cf990ca1 0x1fee08385279b42 0x1fc485c31d1499) (w 0x41c3fd85f717e6 0x1f0c18e8a469393 0x41c5f987fb1392 0x33a2083c07f0bee)) (q (w 0xc4c5f647fb8b7e 0x41c03f89f50f8e 0x2c3e5f98a4c9393 0x1fc08383171391) (w 0x252083c9e500ff 0x1baa04ac5df0332 0x352c79f49c98956 0x41a5b5c3631976))) (q (q (w 0x1d6c04a4ba98b6a 0xc0c51140958aa6 0xdf41cc8a7c979b 0x2fb655a86570cd2) (w 0x288c1e087ad1d3d 0x804106820b156e 0x1b5c1cd809f0522 0x38f2105cac3055e)) (q (w 0x216c0898e9f10c2 0x1d6c2a98dff11be 0x22d41058cbb179a 0x237c46a898710b6) (w 0x154c06b8dff191e 0x26dc502831b1276 0x259455a87310eb6 0x16b47178bed0b86))))) (q (q (q (q (w 0xc3c03f82af0b7e 0x82e03f8abf1752 0x2b0a430c4c508b5 0x309e51e8bed8f82) (w 0x82e03f8abf0416 0x30f62d685bf1c5d 0x310c78c887b04a1 0x1a1c358871f0f22)) (q (w 0xabc43d8cba98c3 0x318464c8c2710f7 0x82c3588687187a 0x2ea403f89b7157e) (w 0x2ea60d38e588417 0x24d263bc0d7167d 0x2002640c5530a9e 0x16d410548018bbe))) (q (q (w 0x2c863408b208417 0x322e55e87bd1585 0x82e105807f157e 0x6f2647d00d1295) (w 0x37f41f341bd997e 0x32d61878a1487cf 0x3ea669c7bd13a5 0x214474f4d03817a)) (q (w 0x82e2da820a9a37 0x279268fc31d13c9 0x41a69bca230616 0x51a6a6c20b0642) (w 0x44c0d480d712d2 0x357e19089e492d3 0x82c6c1cd1f1479 0x25a45024d8b80fe)))) (q (q (q (w 0x1fc6a6893b0aa2 0x259410589e5062e 0x362c69b807f0b86 0x28f24b4c07f0416) (w 0x25a453e4d4d97e6 0x2cac4b2496980fe 0x26fc4298b990b86 0x2b0c089873d0572)) (q (w 0xc2c18b8a23140a 0x24ec68f8a3d020e 0x1fc1058ab51abe 0x357e18e8a3c820f) (w 0xb840fd8d8b97e6 0x385401986b10d7a 0x1c6438d8f8f0fd2 0x41c1f4868917c6))) (q (q (w 0x1fc3a589690b02 0x1f14543407f8416 0x1f1456d4107951a 0x25a623983ce8417) (w 0x27bc4ef866113d1 0x28dc3308a409b47 0x365c4ec4db1948e 0x1fe2da807e9b2f)) (q (w 0x1efc550446388c6 0x118a6dbc04300fe 0x2a446db8a9d063a 0x2a44616807f0086) (w 0x181a616c04300fe 0x33aa6dbc4c70bda 0x1eb44d84db98e12 0x2354089840517f6)))))) (q (q (q (q (q (w 0x2c4c06d83da9bd3 0x1fdc57e8e9f0f5e 0x235c46a8de910b6 0x280449b88d911be) (w 0x1f0451c830f0636 0x19a4021807f1542 0x37a61878a0087b7 0x2a843e083031471)) (q (w 0x10c03f83db143e 0x2a6c3de8aa087b7 0x269c1ed84629bdb 0x29e45498519134a) (w 0xf6e03f8043153a 0xd5406b8851137d 0x2a8418e8b311472 0x287c49b82b90226))) (q (q (w 0x1cf42fb830b0642 0x2146021807f1526 0xc7451c87c51541 0x214418b8a00934b) (w 0xf6c231804300fe 0x131c3c643db985a 0x1ac434382af0dde 0xf6c0218ded10a3)) (q (w 0x2cc603f8463185a 0x28e46f8c7c11541 0x2cc603f80431662 0x31e26fecb2d10cd) (w 0xffc0a88e01843a 0x37f46758525152a 0x214c42c8b99112e 0x1f144df8a9b1666)))) (q (q (q (w 0x44c18e8a391542 0x287c49b87690aa2 0xc5c1858a010642 0x30b42318b31153a) (w 0x29e41ed86130e92 0x54603f80430f2e 0x20fa1edc1cf17c9 0x3a7c10187ed0712)) (q (w 0xc0c4408a1f0172 0x10342c8807100ea 0xf0459e83d307fe 0x216c57e88b50c36) (w 0x235c46a81e903d6 0x14646ff899711be 0x1d6c3bb8a9714a6 0x154c3548693134e))) (q (q (w 0x2a4c32d860b126e 0x1b143498dcb1bd2 0x2a6c1ed82af1e76 0x2a843e08a390f7a) (w 0x1fc0a88c2d08c6 0xe643c643c18086 0xabc34983c1152a 0x1f043de8a391536)) (q (w 0x544021807f1542 0x219a1e0c463185a 0x3a7c4298b991656 0x28e415c83830e7a) (w 0xc745508a1f1402 0xc8449b830b062e 0x10c54983c1153a 0xf062318c2d00fe))))) (q (q (q (q (w 0x161c5df871903a9 0x37c454e85db11de 0x21a451c86e5053a 0x17dc26c88510d62) (w 0x37b4206c68d0e92 0x30b423181510782 0x2a722c8c04300fe 0x103454d8591134a)) (q (w 0x54461684630782 0x32b203fc04300fe 0x19e41cc41519dca 0x10360d58c708783) (w 0x3852131c2630d7d 0x22b416a44638b06 0x1e4346845c8b23 0xdb22edc3e90b06))) (q (q (w 0x379a1b6c3ff0a3a 0x21ac419451d8226 0x1a341f484568d7f 0x21ae04f829090a3) (w 0x11624cbc68d17b1 0x1e40ee83e90f0a 0x2a323c2c8650b06 0x120c31448658cd6)) (q (w 0x77c3c249a5890e 0x18e429047858ce6 0x4a4d3cb031372 0x116424e842b0b7e) (w 0x160c03c85db0b5a 0x219457849b987d2 0x257c335896a90cb 0x4c1e8862892bf)))) (q (q (q (w 0x128400b83ef001a 0x399437385ad090a 0x294e358874b055e 0x2a32595c00d079d) (w 0x27fa598cadb0cc6 0x2762504ca090cc6 0x44c4df4be59f8a 0x11740278452985b)) (q (w 0x379e5c7894a995b 0x38f2638c55318e1 0x133c0064de981ae 0x13bc6584ded898a) (w 0x26c417386429963 0x33422342e7916a 0x190e41788330fca 0x1fb21cac39518d1))) (q (q (w 0x18c2066c0cd088e 0x19421f9c1f907e6 0x27aa223c4190d02 0x1d144e148338616) (w 0x290c18189ea9363 0x13c42b485329387 0x59c051819298d3 0x367442581bf0e52)) (q (w 0x28e09287750aea 0x270a092cd070ef9 0x59e4198ae10f82 0x14ca419c6d31979) (w 0x5fc0a349c38e26 0x59c574417f82fa 0x2f8428241679452 0x156406f8146997b)))))))) (q (q (q (q (q (q (w 0x367633e864a9a0f 0x2126f8c0db0fcd 0x78c54544818902 0x37f65608a9f159e) (w 0x1cd41aa8c650ef9 0x192c02c821898cb 0x2f3c3ce4e038c9a 0xd7439c80e505aa)) (q (w 0x381e3b18e36979f 0x2fa26fac7371be9 0x2ab2704c70d0e32 0x42c71e4e178f8a) (w 0x388e71c84289c33 0x38a62af855b1269 0x2aba718c7c51565 0x1fc5474bd397a6))) (q (q (w 0x38de03f8a3a9c6b 0x2e3271fc7bd1535 0x278a052caaf014a 0x19c53c4b8d80fe) (w 0x1fc4d94e55921e 0x397e20985329caf 0xc0c733c5b513c1 0x157c7378a889cf3)) (q (w 0xf5c6854e8789fe 0x19ac03381249d1b 0x3a5625386ea9d27 0x278a74bc7571565) (w 0xc0c73c8ea38086 0x17a42b88e5e9d4f 0x32ec137815e9cbf 0x1a941e74eaf8696)))) (q (q (q (w 0x104c72f8d651c82 0x17a43ba85710986 0x2a618380a89acb 0x279c6de87571cd5) (w 0x1ccc4a989f513be 0x39e4714892903fa 0x39ae2de80a90606 0x275275ccc5713bd)) (q (w 0x7b2763c30305fa 0x21fc4ae882706b2 0xf641ea870909d2 0x2fe45b185030a0a) (w 0x124c3ab877d11ae 0x254c4fa89df13b6 0x59c2d487331dee 0x184c0548e2905ca))) (q (q (w 0xbf42de8f130b72 0x3b1c73c83031cd6 0x9845d18daa904f 0xc0c27f8e6b104e) (w 0x3152413ce790152 0x14ec72f810109ca 0xbf478985b91dee 0x3a9c3ba83030b52)) (q (w 0x39e42af88270e66 0x2a60e581970152 0x3bdc43fc5711af9 0xc0c2d480a90b72) (w 0x2baa054cea7104e 0x354c76f83cb1a4e 0x15c40098017001a 0xc0c0548928904f))))) (q (q (q (q (w 0x35f675189e08153 0x39ae55580431bb5 0x1952054c3050151 0x39e63b885330e4a) (w 0x14ca753cdd717e9 0x4c2144ec98e4a 0x36545974ecb893a 0x73c1d48ff51922)) (q (w 0x17a470f4d958aea 0x3b3e7a88a309c3f 0x36524e1c70d1385 0x197c6f44d958636) (w 0x40447088cd034e 0x3ce426d8d530ee2 0x32346e985330a6a 0x25cc2f581c50b7a))) (q (q (w 0x233c2b885a91c0e 0x2a446487631b2a 0x23861878ef689b7 0x14cc6e9c5eb0269) (w 0x3b462b8877116da 0x16a426d88e111a5 0x114c26c8d5289b7 0x23543be86570cbe)) (q (w 0x157c39984db160e 0x376c4648763119e 0x23342b885a90b6a 0x136e0548d951da2) (w 0x1db42998dd30a71 0x229423684db11ce 0x349c6ca80a90796 0x206a26dc5710b52)))) (q (q (q (w 0x28447578e0710aa 0x26344a7896d1236 0x2a744a38a2d15c2 0x2802470c3690006) (w 0x38fa6e9c7330e6a 0x157c71e4eaf8b6a 0x16f47578f131da3 0x238464785b51ba6)) (q (w 0xda42de85b50152 0x28541278aa09d5f 0xda47578af51296 0x195c34287a70696) (w 0x116c1e983fd0c46 0x4043aa876d08aa 0x7444e18e5b1a7e 0x14ec72f85b5032e))) (q (q (w 0x4c249887f0bd2 0x349c26d81db1bf6 0x136e2b885a91b2a 0x21fc29d81c50269) (w 0x3aba72dc01108e6 0x16f405488e10eae 0x2a8467d824e91c3 0x93e57a894b142a)) (q (w 0x1e9c1a5836911c2 0x188c32b86890d0a 0x115422d83d307fa 0x65c0e88d3f0202) (w 0x124c43f85e90a76 0xf3c0ed8dfb0026 0x136c390871309e2 0x36540548e5b1a4e)))))) (q (q (q (q (w 0x335a26dc5710b52 0x157c09248e18e2e 0x136e2dc84da99af 0x136a72dc55f0ef9) (w 0x3b862d48017001a 0x136c771c0070269 0x71429d80a91dcb 0x3abc1274ef190fe)) (q (w 0x1c5c3d3834b06d2 0xff472f86850c46 0x3bc4004801509f2 0x115432b83d319f6) (w 0x124c054877708b6 0x7140cb85b50986 0x17a44e1887f03a2 0x14ec08085710826))) (q (q (w 0x35c6a4424f9dc2 0x287c4c188671c0e 0x2bca757c5b51402 0x3bd603f8ef18f72) (w 0x3740a680230a05 0x22845b188a71022 0x4cc09583ca9df3 0x31de1ae8c769df7)) (q (w 0x7e0a5801f028d 0x295a664c5651991 0xe761ce81310442 0x51c0a6803f1925) (w 0x74405a4f079aee 0x1e441b18a629e17 0xfc01183c694c7 0x51c0a685030a0a)))) (q (q (q (w 0x1c7439485329e1b 0xf341e785329e23 0x366e2ad8d9a9e3b 0x229278fc32110c5) (w 0x10c50f4f258f82 0x1f1c51c4f359442 0x3cfe338862e9e73 0x346a7a2c7bb1471)) (q (w 0x2cb46754d1b8572 0x202c4048b991606 0x2cb62a880d701c6 0x17dc5f99003161d) (w 0x7840f286509e9f 0x3d6603f8a029eaf 0x1d0c3178e130fd1 0x16ac2394e138d06))) (w 0x3c7a7b0c5bb1922 0x249c008800b002a 0xf1f9396 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,10330573015638421454853),(20,7674638256168252850309),(33,16979255381),(35,108203214755541699262603271),(38,75264155684704446714396840),(42,819750800968704151),(45,609136323133350497794323972231),(47,812122821762932697843678453767),(52,51081027056884454653599809),(53,21763099804354644795244548),(54,8523364128893101547655),(63,2072663),(65,8892407130847169839230),(67,626470504595802700874704461969),(68,72845344589573134576918664),(69,4138096883630202113681146359382149),(71,960734561463297070718536327172),(72,389300641935207681905832873525591345864708),(73,9335137999111840972962),(74,314473343194533646299155374105),(76,4422080338314117699579800034803847),(81,596755109204229362505267536025),(82,1139547061610004600),(84,139103321989303),(85,1121523314164293729),(87,1026913082138239049),(98,100067639189659),(99,117661972979867),(102,67297846579199900779023181884069920774),(105,66527433515093),(106,981897982156251301),(112,11363649242107862032389),(113,84628054292730935486103572),(116,207993875794555023565875363844),(122,7969952822025031950489),(124,7859209291242790887558),(126,954862087519273109),(127,1071984270166769830),(131,131954817695809),(139,756690509506453525),(142,212945636025492529259076435972),(146,2454463750953809558968432324673544),(147,124809201172684),(150,8855473082259047522356),(155,963870386419859607),(157,6896306493930186499715520885063689),(168,59487841446556514229839341388693282854),(170,1121530463137833161),(171,1130507972356915350),(175,386578382675321619935310031556661039235089),(177,4503148070659668846165739286274198),(179,876598),(188,1035953267077488745),(191,84628312650749450949697556),(192,86443915016481287933517846),(206,16644571233),(210,1035953272043544681),(214,702645111263600673),(218,609136625549358436973267959942),(222,16107700345),(228,7121298999746992775313),(234,42041784871396667034535587710961762473),(235,224307217989731),(236,1121518367436087446),(237,1013428127148531847),(238,1031441426146336915),(241,8892362091552025682056),(246,1315106069726666756),(253,810742502202318980),(254,1026930677478531177),(255,1026919682631049348),(259,1324087980348203014),(260,1324114368627269638),(261,126451421331521),(264,8560329705974398263431),(268,819750800968704134),(269,1035923583082487942),(287,307041168638452088749129244700),(291,1040433780048076967),(294,10367601624420723245078),(295,5132006767728841019580388993990777),(296,102266259734690),(299,8486529193585601749044),(301,36573216159650315363590169),(304,1080973873006977129),(305,72544293960501566989910176),(313,108210298305266000844955695),(314,4949484888639168088682494141178004),(316,11437512780695877312527),(318,139095402348572),(319,108203214755541699262930991),(320,128452426897000134244352014),(321,1085497268139057319),(323,1751936540138848260),(332,869296994543542434),(333,837766848812695697),(336,72845455265533977341075592),(337,591805464962424588981524570308),(338,9076883578784056991945),(340,131954348261428),(341,1139548160517759164),(346,1121530463137759401),(349,11363716799951167463444),(353,7748447747163028619411),(355,75566940623001156706558099),(357,837769598330101906),(359,102761941677043808547020837),(360,1387141674136010772),(361,13208413748962578186278),(364,2352908082848419961259257281806348),(365,136905640345652),(366,11363577184513824161817),(371,68623788879107757350288349883804409911),(372,1396149973036613654),(376,42041541452770861791971978035911262340),(406,8458210500013480715471594657038391),(410,1270082716897075218),(411,124826092160020613624643610),(416,42041541452770861791971978035911262343),(418,131957435981998),(419,9076897086833086128283),(431,26297272815874931079487513),(432,869298643609600157),(435,76473561146694288360972489),(437,102762421305909871135760404),(438,421991013448925105511676357043003842814002),(440,1139514621721690274),(442,881448370657337257603008897060),(443,1135012671898681500),(444,105561505669184),(446,8486529217774857560160),(447,11437445232199360462895),(457,311992928795602618697247981598),(458,9224241334949502181530),(460,8892375605649040023728),(462,532369531816799009435353890975),(463,105561573007481),(464,1842008532686258180),(465,105565935550622),(467,1035950524204638342),(470,8892344063956423532697),(472,98964167204916),(473,136354475212865),(480,1085494517682479280),(481,30225949719762040749342724),(482,262474421489161483201370275844),(483,32039670540121858879045636),(484,9187550532977523703905),(485,887298196832829572),(486,896305396087570564),(487,950348591616016516),(488,124804368744580),(493,8892344063958034227353),(496,11953940561512800755716),(499,1080990367828877417),(503,1031444175731146949),(505,73753182891143744342892677),(506,1026937276964864197),(507,954875284611965060),(508,1026932878649892996),(509,1026937276696404100),(510,1026937276964839556),(512,139099495915605),(517,136352394838070),(518,693275741697957409079974633492),(519,12027664488512367419398),(520,12027736546106405347334),(528,8191327264457945718919),(531,963883583378350214),(532,1035941177416278150),(533,1035945575865442438),(540,8302034751047790502041),(541,99438502590357785602179142),(547,74357461319993474833260710),(551,8892393620597372477615),(561,8449568167941815607444),(562,12544673243026466422804),(564,923326993851793540),(566,932334193106534532),(568,986377388634980484),(569,119860593524899),(571,126034354072504369630814285),(572,138551350992993),(576,9887945740058032709636),(586,108203214755541699263078479),(587,1085497268139319472),(593,76473450452699253461885090),(604,84628054328779523714351121),(605,106114214510616),(608,2150098844510337046311130433110020),(621,76472860093842898354847876),(638,981902380739747986),(641,1531272257522401300),(645,11363577191111229612061),(654,693273021577825671729526317081),(656,12617996333166656798742),(659,16107503713),(662,15385107023414757572628),(666,999917878962077846),(669,1013428127551529110),(676,1139523968308584512),(712,8194856086002234362810171000070164),(713,131951596412952),(716,15385107004170954899476),(722,41543324348218522390642658449754120375),(739,1008928926306238620),(742,1139536611148849264),(743,119688342092277903713206338),(744,11363577191111095369757),(746,314463369556499307610327195673),(749,8449568166842304110745),(764,72846304040963890478440617),(774,309521886043736398337828888605),(776,15436906723),(779,6896306497859711949325325142630420),(786,626473528865954336380101927038),(790,1062977070777794724),(793,30225580658762184805892100),(795,9335137996364538552496),(797,1008905280698196020),(799,9335115478367811158180),(801,49020961637157307526595834805215182854),(802,1013429776953188485),(803,105564391481441),(807,13208440776058035019846),(809,4464535452037144559636),(818,8892393620598513016977),(825,1040457422299799716),(844,1008889887938060312),(845,13503584177088541343790),(848,5132066197616804104228883494502568),(849,846844681869239042170750574599),(850,8560262142083443769477),(851,9335174030110903541973),(854,881448370989392170525762625604),(855,307042983687519092713074475045),(863,2679079),(864,1135039063399170220),(865,1135037413527748780),(872,11363739315200122454036),(877,131957436235950),(878,131957436039342),(879,131407076245678),(884,8892402627796626940069),(888,1396180210076278806),(891,15089819494550180372486),(894,11275083841),(895,136900540088374),(901,129359564235807841105625138),(913,626471413245770012427306827944),(962,70126220964851972092272793),(964,139102516789416),(966,1139534415011627092),(970,138555311210682),(977,1040455223679312073),(981,5132046388157991857502107972534434),(984,38386641791581349694816287),(996,138551350993009),(1008,138555176222784),(1009,2810165),(1010,1769950938648330244),(1011,1787965337157812228),(1012,9187541525778134745284),(1013,1751958533056086060),(1014,1823994134176776196),(1015,7121262964898364047376),(1016,999917329071923353),(1017,26297272838392927807021076),(1018,217903744076384856869003640854),(1019,3547445),(1020,512564606734553706001419346056),(1021,1139530566788038782),(1024,38386641791573103357632543),(1025,1026926276680384609),(1026,2454463750953809617551515592458276),(1027,1396163717401862163),(1031,3514649),(1032,3547417),(1036,3416349),(1038,3514653),(1039,3547421),(1040,3514655),(1042,3219749),(1043,4564081967666118052877509807964262),(1044,70126147119328882568274118),(1046,3186983),(1048,3252519),(1049,74357830281905344760897734),(1050,3350823),(1051,4888645092304779284478619689754820),(1052,58337607564905673344139280),(1053,1783483730447679532),(1054,1139547059462455416),(1055,1819512527466643500),(1056,3088693),(1057,126035018231867610875183154),(1059,2531609),(1060,3449141),(1061,8892344075504449691793),(1063,1026930671908069381),(1064,69218862422772157221511304),(1066,3449143),(1069,3547447),(1070,130568490055422470280331314),(1071,574474002033391393988452622470),(1072,72846340893922941464002696),(1073,92368775725188),(1074,1080973870188404841),(1075,139103321096220),(1076,9335137994716411928752),(1077,71938724074897649618436255),(1080,1026900988382969956),(1081,136904701681880),(1082,8892362086054467592393),(1084,3481929),(1085,5132046388157991749415716915585186),(1086,900800198816596040),(1087,1013428127551529120),(1088,954843394345042004),(1089,864771401797632064),(1091,1121513960731312182),(1092,3449173),(1094,76473634987712128721838227),(1096,116554742792257),(1098,574474000446768720772995268740),(1099,3514711),(1102,1134987379439861884),(1105,3514721),(1106,80273342496894),(1108,1080944183911415920),(1109,534855084371945943980223701127),(1110,14905446626656480772125),(1111,3481957),(1112,2924825),(1113,257522057164172478927826354196),(1114,3383655),(1116,3481959),(1117,9076798003793396162710),(1120,8523395679932775022793),(1122,963850593599782998),(1124,819735405523927094),(1125,124826092412252981700476978),(1126,1035908187637710950),(1127,684627416702812184),(1128,1008886589873487968),(1129,810728206269186100),(1132,13872496536165005320245),(1136,1130522268155822230),(1137,1134992872366907445),(1138,9187518998432538239112),(1139,1117012568181407864),(1140,15827828880634030923796),(1142,3383679),(1143,1121531562515243209),(1145,1139534414608859200),(1150,5756032705080064180249),(1151,8560329705973257527462),(1153,6641476413471297085465),(1154,1026935627428962436),(1156,9187491976835109216406),(1157,136900540088384),(1163,32040297616812779986280454),(1170,1139543212245352635),(1176,9224493560170953719986),(1177,136347495833665),(1185,1531290399598616596),(1190,5829873772402676318229),(1191,9150287705672744869909),(1192,702645113209921557),(1197,76473450452711899523522708),(1198,299617156656059775173943246868),(1199,8855337961076086874140),(1204,65894242622850078675615876),(1209,711649014467035166),(1214,93996011761017758568054792),(1215,1040445326731427912),(1225,3579051193653321211912),(1227,8449626716386238996644),(1229,99135754568056224505602065),(1231,103366404595866019574505497),(1233,72846082639502610793832584),(1234,9003056068993060839629),(1235,1022570210552941657016003649558),(1236,126033763704625420093005844),(1238,11363649242107861958661),(1240,136904701550793),(1242,8264843990133075779605),(1244,5132024103423785234220576025157785),(1245,8191210140077751648279),(1246,11363577188362718978073),(1247,11437553318590417379350),(1248,8560320698774204096645),(1249,1103503968993730758),(1250,1139516265283977244),(1252,8892393615649570152624),(1254,116561655931045),(1256,76473745654667421163258044),(1262,1026930674659663941),(1270,11474397279788466872340),(1277,70126147096801536703266948),(1278,8855464075059792781364),(1283,8301899612812734611484),(1284,8486403092796035375156),(1286,84628054382816122173046792),(1292,72846340934460285912645768),(1293,1080989263351193705),(1306,1117002664724062233),(1314,84628054247696588479823891),(1319,12618036865012607426579),(1320,1026930674659958889),(1321,76473450466229845231149225),(1322,1080989268317249641),(1323,7932955736241568268438),(1324,76473745681695617137934504),(1326,16912425025),(1327,13503584177088541343783),(1328,12618117933655130808342),(1329,76471679389624492671361171),(1330,125356406153333),(1331,9298122900031526633561),(1332,1135043461646909560),(1333,8412616116501197168692),(1335,1116972980930379896),(1337,9298185943824139755625),(1339,292182262238226981049451331604),(1344,981897982156251268),(1346,1135006070667681844),(1356,1013423178742210624),(1365,981902380337037398),(1373,139102516133916),(1380,869283245211238428),(1385,1135039062526460025),(1391,11275313273),(1393,16912810105),(1395,8449424029661579591814),(1397,72846304040972138493558980),(1404,2454458795566506023752210066104342),(1405,1139547061609234532),(1406,3416421),(1407,70126220933327874010955926),(1408,11363577188362450542617),(1409,3383639),(1410,8264843959344669401113),(1411,3383607),(1412,2547993),(1413,2393542229418190921537392270819348),(1414,2393542236369772647757286555721750),(1415,131956429291646),(1416,287233222164179615407499583508),(1417,8376949633909195156103540164993028),(1418,98962556592180),(1419,12617996333166656643094),(1420,11437512784544503603222),(1421,9150485859658302169097),(1422,1139533865322020892),(1423,73751411787513494880026761),(1424,69823436013043914066174105),(1425,1135044006637436952),(1426,73752444949314405024301189),(1427,7969952822025367494789),(1428,93091568025196665124397081),(1429,65894242622850079749456006),(1430,255041944922882352690147565590),(1431,10268639296),(1432,1035937873914699881),(1433,8744711522236567945300),(1434,134702322122872),(1435,9297884160865784561694),(1436,10268180532),(1437,869299742987010207),(1438,108203214782563847118823494),(1439,11363739317949035880468),(1440,819741999438700567),(1441,8892375605650314944687),(1442,9150310206077084893214),(1443,2531613),(1444,11400380605617169367072),(1445,11474271148208413655060),(1446,1080969473886527512),(1447,103669669072943054303297556),(1448,9335137998565105508516),(1449,810742502202318983),(1450,1139547611433074904),(1451,1121531562716569813),(1452,136349710483510),(1453,1121530463137759433),(1454,977365238222078024),(1455,2548021),(1456,981897982156275784),(1457,3416405),(1458,73753182891143743537709225),(1459,105563384447030),(1460,76473450452703651844030626),(1461,626470506366834265832541364386),(1462,8523368657784919367830),(1463,8053587992),(1464,2352969988615760613352108355387404),(1465,1139534414608760884),(1466,136905304703000),(1467,131954348597360),(1468,16644964449),(1469,84629271876933285769805832),(1470,604184865318429938479321612437),(1471,16107118689),(1472,7084369445413185912855),(1473,1080969475899793462),(1474,106389051204313616998465563),(1475,103366404595866019775832071),(1476,12953346072),(1477,11363577185613537116185),(1478,16980295848),(1479,689132665060360244),(1480,9187586568372283416777),(1481,131954348261430),(1482,16643973207),(1483,1121530463204942039),(1484,3416373),(1485,10367615137968720093204),(1486,10367592619970448998420),(1487,2793781),(1488,217903139613466041255649902612),(1489,9335137995816192082120),(1490,2454389457624683023001919437324308),(1491,2109620692289638961272484285153300),(1492,84628054328759732505067537),(1493,3514709),(1494,6641553030194527731764),(1495,3088725),(1496,8302007728899599098006),(1497,16711360638),(1498,9335137999664684245200),(1499,9334921792243591536797),(1500,1139543212245672124),(1501,102762974708232081482604564),(1502,123155570950240),(1503,131407076188334),(1504,8892402627796627202245),(1505,8302007725051375820960),(1506,126450683093057),(1507,9335137996364538290345),(1508,36572293687334791498874900),(1509,11437553318590417354790),(1510,1008912430745255990),(1511,37783433354946639397535773),(1512,9003056068993060806820),(1513,117658012811350),(1514,12886278241),(1515,586853704731496090487578239174),(1516,8560320698775009566884),(1517,7822320290747717984280),(1518,314463369482712331315556114457),(1519,74357940935341591244529842),(1520,11363716812595618291732),(1521,9187586568371679437001),(1522,1013402285940146206),(1523,9076843046387409543207),(1524,623995533130310267332200071364),(1525,11363716799950899028004),(1526,123153423269953),(1527,28412966877248818111520788),(1528,38386641791581349694840863),(1529,16107962433),(1530,11437512784544503603238),(1531,11437553318590417379366),(1532,13909241395077011767316),(1533,113944505517487427246546969),(1534,123709353345052),(1535,76473634987712128990462130),(1536,12544182333624451244061),(1537,8412616123095850721344),(1538,1121531562716602584),(1539,136902151159862),(1540,136901411995702),(1541,100062068219958),(1542,136903560536150),(1543,136903559659584),(1544,869291495843684413),(1545,12544308436063620866068),(1546,126034243319974085320417305),(1547,136904768676053),(1548,105565330874422),(1549,76171219038349435975893196),(1550,9002984003701568995476),(1551,100067437764742),(1552,232759326963785807757710770198),(1553,8560320698775009263749),(1554,292180448775620523464566497305),(1555,123158188204128),(1556,3514697),(1557,11275313249),(1558,93696436884977388666396697),(1559,623994323909329222978881552548),(1560,810733700538114069),(1561,12885925985),(1562,75264340179174479833538773),(1563,15348087403687419478024),(1564,5132046386948807711423298992128176),(1565,84628054238689389224984581),(1566,1139533865322922080),(1567,84628054328757533280468999),(1568,981897982156111924),(1569,9335097462319832473769),(1570,136902151143476),(1571,16913399929),(1572,138546787393601),(1573,138555176689788),(1574,2695449),(1575,84628017489329076144701465),(1576,314466089676622037763198541849),(1577,1878049428829929492),(1578,287228688618555550912372457492),(1579,756683907134595081),(1580,3407836040852536593947663970598937),(1581,105564391596129),(1582,103367843513964111937658905),(1583,10367592635365759533076),(1584,76473819441643715665666210),(1585,125359358943332),(1586,2454463747326441700742940275744788),(1587,1040437078246555702),(1588,9076811516241478590662),(1589,107598678076773038303895588),(1590,1085498367650930864),(1591,69823731201487537983512728),(1592,84629271876933286239608852),(1593,1026940575633997924),(1594,6715317487940734992405),(1595,93091900341310668878880793),(1596,1121523316177813670),(1597,74357239914028594649227462),(1598,9076811514592278274246),(1599,972895730301067411),(1600,900803496478711895),(1601,292188911588502819581324345364),(1602,287228385649131817761157406740),(1603,76473450488728050682052767),(1604,8781695141208258961583),(1605,131956428709984),(1606,8302007728900270194847),(1607,131951596871704),(1608,8892344072205848141984),(1609,6896281739058520399835554216198148),(1610,9076811516241478590614),(1611,74357830281905344559308966),(1612,1139548160853319868),(1613,8855401035659521876039),(1614,1135023662853726292),(1615,9076843046387410083975),(1616,812122821762932697843544301585),(1617,8892402626148500578480),(1618,1067447680156934276),(1619,8302021240249378193558),(1620,100063947726902),(1621,8892402627797768069296),(1622,8560262142083443753095),(1623,74357940935336641697374386),(1624,103367511432038939214684179),(1625,1139544861982556283),(1626,106114214510644),(1627,102763306898245296610058265),(1628,73753367372096930460573897),(1629,1139516821281816738),(1630,841892318282209901978952572948),(1631,16107118657),(1632,138554572218433),(1633,9261364533069014925476),(1634,968358042658701438),(1635,9298185943824139460677),(1636,1117009262330716185),(1637,12544222866020157857817),(1638,26599504284276740992450580),(1639,26599504284276740992434184),(1640,138546921807969),(1641,10939736177),(1642,14647012062339038109700),(1643,2454463750953809545457633442562056),(1644,11437512784544503373843),(1645,12544182333621431074821),(1646,869299739899117598),(1647,2352977417162469306897847113949204),(1648,13872523567109692391477),(1649,65289669037080275546341511),(1650,9150589481488032718968),(1651,981897982156210240),(1652,119860593524862),(1653,103366958002694580072947734),(1654,138554572218465),(1655,7932924193449842868350),(1656,93696104730988573316341785),(1657,138555109081201),(1658,9002984002601856040981),(1659,10330793692020162609172),(1660,9150553421901131186296),(1661,12214804599),(1662,9076798001594171465878),(1663,1139547610426384585),(1664,138555109081185),(1665,6641530511650326749316),(1666,886400735277397600364078424137),(1667,84628386424209449414762518),(1668,2454463750953809558968432324689928),(1669,107598678076773038438522948),(1670,5132046386947922168615372374401169),(1671,8781695141208057897161),(1672,72846340826363998915141768),(1673,108312969494662),(1674,138546787590241),(1675,16912425057),(1676,1040449725718405270),(1677,287228385538451353318900047892),(1678,999917878962077719),(1679,136904231624800),(1680,93696104699460626340372505),(1681,72845418376549429549342860),(1682,8892371093253319286929),(1683,65894390187793823386845316),(1684,8560262142083443753031),(1685,12544308437712955416644),(1686,614083549412826601206813065336),(1687,8892199942722308792465),(1688,1040453574143418569),(1689,72846304000439192561197192),(1690,115461233888888550155075646),(1691,136904230830134),(1692,9150670547930928717944),(1693,604183655912936430039030988932),(1694,123153691910240),(1695,999917878961578119),(1696,8412697195593711812805),(1697,9076820523440733208726),(1698,8228216242957416915008),(1699,15827450544176243048456),(1700,11474018942780788867080),(1701,1085473625552068770),(1702,131956429291616),(1703,74357461274957479163379847),(1704,126034796825896133218549828),(1705,1080983771162443888),(1706,8523409190731656716435),(1707,70125667467949770584162437),(1708,574473094970082794893887996036),(1709,609136625549358428175966994566),(1710,574473094970082798742581878982),(1711,1121519463859748928),(1712,73752444949314404689027219),(1713,16913490106),(1714,70125999540869394259697826),(1715,69823657410009289765077124),(1716,72845455265533977341075596),(1717,7895918079571503816727),(1718,1117002665260949529),(1719,93696104744499372198453273),(1720,1067478469435760772),(1721,93696104915636158038458375),(1722,3456759802610970293228846808983953707041439748),(1723,12544240882069075599365),(1724,8892375592454497632431),(1725,40546017948455235769150623125876261015),(1726,139102583947432),(1727,8302007724501753921695),(1728,16912810097),(1729,136904230830144),(1730,138549740429425),(1731,9187451443338951557268),(1732,131952670662777),(1733,1121528263644356704),(1734,8892344075503443116185),(1735,11275280449),(1736,11275313217),(1737,40047699456617305820200589024550240432),(1738,1139534415212847257),(1739,16107700392),(1740,138549740429433),(1741,812125239614630480494455209992),(1742,75264709141078651300290758),(1743,8892375604549595537584),(1744,131952670662753),(1745,1080990367829262441),(1746,63778253305456582278062212),(1747,108203214796074095909396553),(1748,12544321962255732875284),(1749,1035937876733272169),(1750,812120101421584147896101642248),(1751,73753367372096930460377261),(1752,8855473093258928529472),(1753,123156577640573),(1754,131952670416961),(1755,8892344072205310886047),(1756,103366958002694579468787734),(1757,1121526065091354820),(1758,12544240880419002884121),(1759,103366958029716727928528918),(1760,1121527164602982497),(1761,10810269458237556883522),(1762,314471832295639664529508581396),(1763,702630816807034901),(1764,10478448724796764299284),(1765,8892393620598513279152),(1766,12544240882069075992596),(1767,12544240887016878317588),(1768,9187564039927510933664),(1769,116560313131125),(1770,2576128490155799620174094440783916),(1771,3088695),(1772,977398225181523992),(1773,981901280825409620),(1774,589329584920792349826102902918),(1775,30830043577577798159613956),(1776,3579051193653321211926),(1777,604186074354943536044875022504),(1778,11363757332347545362452),(1779,671105619348324376),(1780,20106967047813607907163977044795269142),(1781,84628386437726844896854036),(1782,1085487370991116421),(1783,7261830582517546880698291272990726),(1784,119988322805674200805818374),(1785,1040457421293019305),(1786,309511609325692411255598759965),(1787,981897982155882520),(1788,959366236768223379),(1789,1013429776953188487),(1790,623994622598536329341751165000),(1791,13872496543862660726837),(1792,9187519006128649609381),(1793,609138438975003871658447847592),(1794,68009715161149554038136982),(1795,11437553313092724842521),(1796,76171440408285519812329668),(1797,8486529194685113376822),(1798,2793783),(1799,123160269275294),(1800,93091568137790504300855325),(1801,616566985794377865346520776836),(1802,8449581680390569533588),(1803,1080981566836621377),(1804,20106967047813607907172984244184227860),(1805,136905774579814),(1806,217903139281424636382328029201),(1807,8302007728900203085969),(1808,9076770979996205965462),(1809,4990042282019735149658621567631559),(1810,2474746160557239841457292339200020),(1811,93696104730988573517668377),(1812,900803496478711893),(1813,1121530463204991192),(1814,9002984002601856114836),(1815,1008926177124515936),(1816,117655328178241),(1817,1121530463808970968),(1818,139102583947348),(1819,139102583783488),(1820,9076798002144061571207),(1821,8892393620598848618670),(1822,2454463750953809558968432324689940),(1823,1080980467325280340),(1824,999917878961954963),(1825,76473450466229844895604905),(1826,93091900179186579986096153),(1827,2393557084698662332589892580884502),(1828,1121530463204868311),(1829,1139547610493419735),(1830,9187586568371679453385),(1831,9335137996365948010660),(1832,4949482416688578056024804088381572),(1833,1121523315305422983),(1834,7822320286348798533641),(1835,16980295843),(1836,84628054328761381772509201),(1837,113643491687329514818019353),(1838,1032478869355378396349382189109),(1839,9076811512392852299977),(1840,626471413061271037147977580700),(1841,4300366067002634613973448747712537),(1842,8892393620597372362921),(1843,139103321784404),(1844,4949492321115697447297210518143173),(1845,9335034403677772824780),(1846,954873083440341017),(1847,1117009261793714201),(1848,15436030071),(1849,102762974708232082422145049),(1850,9335097462319832539309),(1851,1031442526463664276),(1852,71939609662750368669941926),(1853,9335137996365679403184),(1854,84628054130599149541924872),(1855,569488991914637386073833357332),(1856,7822122094977765023765),(1857,954848886466486293),(1858,1117016416471720056),(1859,1117002664724045849),(1860,38219605135926171600515435189095514137),(1861,1121528812796551337),(1862,881448370804924730888380129353),(1863,103367511432038389324652566),(1864,138551351042169),(1865,20106967047816327990348181952717291537),(1866,8892393607403165769904),(1867,117655865319510),(1868,131957302001805),(1869,262470492295739760873408970758),(1870,1022421581635739802),(1871,11437373172956055117849),(1872,103367843446410118131081241),(1873,139102583586901),(1874,9076870068535266394151),(1875,13909376490421583519782),(1876,72846082625991811911721096),(1877,9335178535360133603509),(1878,1139534414608957608),(1879,344403143553215429819863002444420423532552),(1880,93392766430894901254365206),(1881,74357498236005667501957255),(1882,1035941177416278183),(1883,124825059259460919339827225),(1884,900812294114713609),(1885,15237542093418975084594),(1886,1139534414205222940),(1887,9187491977934352736390),(1888,9003051565391755419781),(1889,9335137994714801275044),(1890,9334921800490532733085),(1891,12953509940),(1892,9076820523440800456902),(1893,8486484173537817460935),(1894,8892393620597372477639),(1895,131953610137654),(1896,2454463750953809545457633442578452),(1897,9003096605238333579460),(1898,626467786025566774630070681732),(1899,574473699433001609407595872390),(1900,9003051565391419875365),(1901,1135026966690889852),(1902,1013429776953188478),(1903,1035947774888738918),(1904,76472860093845647872565441),(1905,6715326495144419672197),(1906,42041399441233758642840394191246385298),(1907,8892393616748611764393),(1908,9003096601389706879145),(1909,92919001235520),(1910,10268688448),(1911,1080962875139235892),(1912,1135043454063018081),(1913,1008905281101307956),(1914,1116962534630105175),(1915,119860593524904),(1916,13023797679537543913477),(1917,7932987261437885997188),(1918,15975731594894980325401),(1919,9335061420876953264224),(1920,1008911878036856928),(1921,8264952076524132671509),(1922,8892344063958369771673),(1923,56497869158021764018586198781859143700),(1924,9335137996365947764900),(1925,68009752068149049088393352),(1926,462830544345350766277167698487401334906900),(1927,107598678058758090038738980),(1928,999917878962077875),(1929,810733705034899477),(1930,9150670551779219054712),(1931,1040457421158785193),(1932,1085469776657326242),(1933,596747854320938922644857962632),(1934,609133602681357510002217107588),(1935,10939727896),(1936,7121262956101197283358),(1937,1135007722753720384),(1938,657599221734514753),(1939,12282175552),(1940,76471679389618445088997536),(1941,106114214510646),(1942,12953042998),(1943,8456241176),(1944,100616656371776),(1945,824257699197222964),(1946,1139528367697477686),(1947,31133049971391630902992921),(1948,954868682642432084),(1949,8892402623947866505385),(1950,123155570753600),(1951,75264635322576059558822052),(1952,1139534415414280360),(1953,981897982156128310),(1954,954868682642661460),(1955,1324114369768120326),(1956,15089819494548301324294),(1957,762659319474357768217977626628),(1958,40047658884367738124248332023035863209),(1959,16107700321),(1960,1080963974650863670),(1961,8892407130296810021038),(1962,1062975419631083653),(1963,1108013067185733795),(1964,139102583685172),(1965,604186074354943536047022735492),(1966,4949482416688578056022604863799428),(1967,1080973870255317064),(1968,72846082639510305026343069),(1969,102266125434927),(1970,123708883837075),(1971,136902151045144),(1972,8597119579990615269518),(1973,30830043577577798159638532),(1974,41875631369449486008200261808541991044),(1975,69218825511269061470003365),(1976,1116998269227999352),(1978,309071609560974173557530348723795536456617748890591254),(1979,1116998269227958385),(1982,136347495702593),(1983,596758434119213226253478076578),(1984,136347831435329),(1985,136352327770232),(1986,1135039060915511368),(1987,1135039062526124128),(1988,1121495274603675700),(1990,8892407130297883828398),(1991,1112516666678870180),(1992,123153691705409),(1993,12581062299975925776413),(1997,15975344274331910160431),(1999,311992928795602618697113722910),(2000,1135043454063018049),(2004,626461740326296295194405707876),(2007,12952993816),(2008,2352977417767780888542386730508308),(2009,2352977417163207068572754769002516),(2011,900825487114215496),(2013,8892393620597171101872),(2014,1135044006637436982),(2019,136900540088344),(2020,136902083084342),(2021,26599578147832373451333657),(2022,16107151425),(2023,1080969472209035328),(2024,131954281259072),(2025,126456051982423),(2026,105561505800256),(2028,1139547060267057180),(2031,1139547060267761784),(2033,619044377583625476291826172050),(2037,76473450452706948768088221),(2038,9187455929888497270838),(2042,139103322095784),(2043,162184811020387),(2047,136902150914072),(2050,136902083084340),(2052,11400484168065083408392),(2053,16711688318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2712254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6d25a8c6b116a1 0x6d60f281e10022 0x125624a8403086d 0x77c3a486b10c61) (w 0x547924f7383ca 0x220c78f80110016 0x3c7e008800b002a 0x2f627bcc4eb0a09)) (q (w 0x3dee0f281df0d0a 0x10a27c5c7b5139d 0x1efc5374f95893a 0x2e265c48f1e9f2f) (w 0x2f460f281df17a1 0x265278fc07f139d 0x31ac4d64f99863a 0x7ac39e8b9915fa))) (q (q (w 0x1f8e3f1899e98d7 0x274a7cec1c51919 0x447cc88830f8a 0x111a7ccc0150016) (w 0x169c2394fa38ee2 0x334c5374fa58b66 0x4400a800b1f32 0x15d40908bb099a7)) (q (w 0x2ec63e288a48243 0x34606880dd0fd9 0x1944325828b0db9 0x3e662b68d8681bb) (w 0x239c5d8831d19cd 0x11a4238846d0f7a 0x2ec6452886319a6 0x2bca7d3c5e51c71)))) (q (q (q (w 0x2bca7d5c0430e6e 0x1c941e44fad80fe 0x3ee607985169f6b 0x2e642e880e51775) (w 0x10241e34fbf96c6 0xf5c220843d08ee 0x3f0606787e48813 0xc4038e9f01d1)) (q (w 0x345d840e985ca 0x37ec00b88079aa6 0x1f8c5804fc3899a 0x22ca3f1c54709ce) (w 0x37d27e2ca310572 0x150c57b8df586ba 0x14027ebc04309ce 0x1cec5b18afd06ea))) (q (q (w 0x14063e78af686eb 0x3f6e57a83171429 0x38ea419c41f1065 0x3f76120825f04ce) (w 0x27d213ac2750a2d 0xfa44fd4fdb9fb6 0x3f7404186e69fc3 0x52a12fc26704be)) (q (w 0x3f960898beb108e 0x38527f3c6b30c51 0x1f4c57b4fe19fc2 0x2bd27f7c07f1fd3) (w 0x1bd46754ff19766 0x20245cc8b0305ae 0x3fce2a881471016 0x22cc7ee865915e1))))) (q (q (q (q (w 0xfa456881ff0c16 0x3fe616681e707a6 0x2a3455981131fe5 0xae43a28be3182e) (w 0x16625f1c1e7045e 0x37ac57b880b0e72 0x14fc559811300fe 0x1e0c60b8a4d1586)) (q (w 0x2b6c33f831d16ae 0x1d140f382b917c6 0x9340a545999296 0x242a126c061040a) (w 0x6a44854be38366 0x2f8c56185b712e2 0x286401b8ff897c7 0x2b0c57b8a8d1f9a))) (q (q (w 0x1dac70d877f0aa2 0x166428e8fef00fe 0x305c5188ab30572 0x203c117830b045a) (w 0x29341aa82d1109a 0x2f8c0f380d7063a 0x16dc56145999296 0x8bc60b8ab31fde)) (q (w 0x16662cc89711216 0x3e62206c54d0819 0x33c6ef477f89e2 0x51c177801f0d46) (w 0xae408987691fca 0x4a409788a49217 0x27d42cc8af497c7 0x16665508fdb1fe2)))) (q (q (q (w 0x35c368810b1d61 0x79c2b28f2b1bd7 0x16fc1274eb19322 0xdc7fc8ada9e57) (w 0x1a4c26c8a191a66 0x51402e8f2b188e 0x159c4078ab3151a 0x37ac426853f0aa6)) (q (w 0x28c415c86d10216 0x26447588ac30606 0x34ce06b813d03ce 0x4d2758c1f313e9) (w 0x2f8c05e87750096 0x3b7429d8e5f08aa 0x16cc2d38d2719d2 0x3cae2b584f113a6))) (q (q (w 0x2cc4307821113e9 0x353c7384f998cae 0x16cc6744d4f8eaa 0x22927edc5e90bca) (w 0x3e667cc89f503e6 0x28547f2c1f113e9 0x21d42d687fa9fe3 0x1ddc3e58b7915ee)) (q (w 0x33a4662853a9fe7 0x3cae2d98f2b0b4e 0xcc7958ff31585 0x2a842cc8e7707d2) (w 0x2cc415c8e7e9e57 0x39046b3835d1462 0x25c407d8d0315ee 0x274c7ed85b70b6a)))))) (q (q (q (q (q (w 0x2a344a585670196 0x38827f9c50f142a 0x170c38b8ce91a06 0x2bdc64c85ad0b7e) (w 0x3fcc56187cb16f2 0xcc27887770a1e 0x2bdc3438a529ff3 0x2b0c0ce87cb16f2)) (q (w 0x3fe413281fb1fe6 0x2a847f280330eee 0x2932132cf2b0b32 0x2b0c2b08c65060a) (w 0x15bc6a787f11fb6 0x16cc76547f189e2 0x2972632c6070b4e 0x31940e78a4d0b6a))) (q (q (w 0x2b0c7ed85351ace 0x2e6446b88d90ac2 0x25c43f88a310da2 0x2e3c0788f99114a) (w 0x9942b780eb198a 0x2a844e980cb0066 0x3cac546859903ce 0x16d43e68af684cb)) (q (w 0x29323f8caa10b32 0x359c76587f10872 0x274c7ed85a70a6a 0xdc6628f2b1c5a) (w 0x994278856f0a2e 0x2bda21ccaa10e9e 0x1ddc3e58b7914a6 0x15bc13a89f50fe3)))) (q (q (q (w 0x9940ce874f09e2 0x16643bb8aa11e56 0xfba21cc4391586 0x359c29c859b094a) (w 0xfba529c77109e2 0x304395859f1066 0x21947cc877114a6 0x1d3c27889d31662)) (q (w 0x14ca5c7c621006e 0x353e3b8864b0956 0x12ac56186e516fd 0x9d42cc8fdb093e) (w 0x99428b86271e56 0x3e6655084f10e9e 0x1fc457b8eab03f5 0x1ddc0ce87cb1fba))) (q (q (w 0xdc79582750b32 0x99427885170c4e 0x3fc2755caa10e9e 0x79c2db89711bd6) (w 0x3aac5bc4fe58ace 0x353c7cc85330e2e 0x3f9456186210eee 0x26444e98efb1462)) (q (w 0x145c13a803717c6 0x99421c894b0e9e 0x16642788f2b151a 0x1f2c56146219542) (w 0x3bec5188fe51a9f 0x16647958a8d13a6 0x145c01b8be31322 0x2a843a7826509e2))))) (q (q (q (q (w 0x2de2755c4391296 0x1884253849d0dca 0x3aac57b85ad07de 0x26445188fe51586) (w 0x1ddc4e98be31df6 0xdc21c894b151a 0x13c428b82750c4e 0x1664795874f04ca)) (q (w 0x127447046219542 0xfbc25187a70dde 0x2bdc0fd85ad06d2 0x1f2c5bc8fdd0fe2) (w 0x189c3a78777033a 0x1fc64e9803714a6 0x14d2470c2b113e9 0x1fc2755c4a70956))) (q (q (w 0x18842cc8f2b04ea 0x1d3c13284f10a2e 0x31dc7f847f19542 0x28c43be88df0fee) (w 0x25c457b87750e5e 0x3f6c2db85b5192a 0x294c73887f11586 0x9d401b8b8f0c42)) (q (w 0x1d3c27889d30a2e 0x2a342b382651542 0x166421c894b1e56 0x9d6550850d04cb) (w 0x3b4c310c6b119a1 0x1fc63a78b3110ca 0x9942b486211585 0x1fe2310caa10b32)))) (q (q (q (w 0x2cec1598ce9045a 0x264448f8a4d0b5e 0x68c0d881b312e2 0x21964e981970356) (w 0x17ec0ce84b31cc9 0x184022814a94a7 0x1b440678df0971f 0x230c41a8b8f1bde)) (q (w 0x18f413d869b118e 0x341429e83ff0c82 0x228c4328a530b96 0x237440887f7116a) (w 0x28546ff88df11aa 0x79c53a81f103de 0x1b842b384f10eee 0x182456d8e7113ea))) (q (q (w 0x18843148ed30e32 0x9d43a787f1151a 0x252c13285691586 0x2a842cc8f2b0872) (w 0x9d42df8cd084eb 0x166413285691586 0x16643bb8b791542 0x2a8413285691586)) (q (w 0x27d43438b7884eb 0x15a456185990eee 0x9d6550827504ca 0x33ba310ceb117c5) (w 0xab40e446418256 0xdec1c0834b149a 0x19045188e2717d6 0x19c42d87f7123e))))))) (q (q (q (q (q (q (w 0x37a468488df12e2 0x7cc50a87351bfe 0x26440d189f503e2 0x79c3ac86630c42) (w 0x252c7958a8d0ace 0x15a456185990872 0x9d40808aa104ca 0x1cac3c88cd08873)) (q (w 0x194445282470182 0x7cc0f786750422 0x2b0c2cc874f09e2 0x14bc2988aa10ad2) (w 0x2b6c307826504ea 0x31ea060c9f50872 0x32132c771083e 0x35213ac5b30b4e))) (q (q (w 0x159c6ff44398a76 0x38b421c8d3a8c43 0xdc27885a70a26 0x159425d819c8873) (w 0x28c43bb8a1511b2 0x252c2b2877c8977 0x14e43ba84bb062a 0x39c456887310826)) (q (w 0x229225dcb6d02f2 0x14dc20d871d0192 0x1a6e2cd85a10a6a 0x2bf446b84bb01aa) (w 0x2b6c0bc860b0c3e 0x13c40f38b6d07c6 0xdc1e98ad10e62 0x334225dc4391586)))) (q (q (q (w 0x2b0c25d8d3b0e96 0x10e601b84f10872 0x12ee01b85131a75 0x169c2d68cd11585) (w 0x8a43618ee68a27 0x311c34989a304be 0x1df42b28ac30b6a 0x182c30f8afd11ae)) (q (w 0x1cc40f38adb02f2 0x87c07f425f95a2 0x1a0424f84ab08b6 0x349c06a825f1a62) (w 0x252c25d83e30a26 0x10e477d8cc519f6 0xdc1e984f113a6 0x2c414786dc84bf))) (q (q (w 0x195432882ad0cf6 0x35bc56d8201149a 0x1c1c304860b1a42 0x174033861f123e) (w 0x235c684885b15fa 0x26443be81a311be 0x14c42978a3119f6 0x274c0808efb17c6)) (q (w 0x10e629f83d30e62 0x10946ef80b91149 0x14f400f8b8f04ee 0x68c0858d2119e2) (w 0x2b0c53a89910be6 0xc9a05ccadb0ee2 0x2dc0c281c11bf2 0x12f457888e10162))))) (q (q (q (q (w 0xffc21e843700ba 0x6164a5899b123e 0x2c60588187016d 0x61e11582b101b9) (w 0x2c4118821f0ca1 0x22940c2853d030e 0x2b6c3b880b900da 0x1c1c304860b123e)) (q (w 0x2bf4614861f1336 0x235c46e885b1022 0xb943ae877d11be 0x1cc4278877703ce) (w 0x2b0c4a5803707a6 0x39c4305880480db 0x672058c73115b6 0xe9205cc7770606))) (q (q (w 0x28c20c2ca570606 0x120c21c806d0172 0x2b0c233846b091a 0x252c5468a5107f2) (w 0x14fc2b7856b0ad2 0xdc56881e704be 0x28c4107818480db 0x25c412082451bd6)) (q (w 0x2fc50a81ff1296 0x229407c80eb01da 0x274c3b88539084a 0x144401b84f103ce) (w 0x2c207cc99100da 0x79c07c80b182f2 0x349a07cc3d315a2 0x2a3456183e30bca)))) (q (q (q (w 0x6164e985670aca 0x14dc0c283091295 0xdc27887750a72 0x2a844fa806d0a22) (w 0x3520c3c5990182 0xf8c20d853b194e 0x15944528a8d1586 0x28546f380ef0ace)) (q (w 0x27d40368511006e 0x35655085990182 0x2b6c0c3860b1f89 0x32c1e98ad103ce) (w 0x166406089f500da 0x252a06ac0d51542 0x10940c288a501d6 0x274c3b88d670a72))) (q (q (w 0x3520c2c51109e2 0x3e406ac18502f2 0x3044fa806d006e 0x2b4207ccaa10b32) (w 0x19ec73240b18162 0xfe4561848316fe 0xf4c0588d191aaa 0x30406a806c830b)) (q (w 0x16644fa80371542 0x22940c2819c81ab 0x35c42f584251586 0x1dc468c8d670a72) (w 0x274c07c80d50162 0xf4c278877703ce 0x27d40368511006e 0x2c655085990182)))))) (q (q (q (q (q (w 0x82432d860b1165 0x20ec58388311a42 0xe1c1c5884504a6 0x2f2436882b903fe) (w 0x285206ac1e7059a 0x229401d80d505c2 0x28c467d894b1322 0x3bec6628be3017a)) (q (w 0x1b406580b10202 0x2ba44e983d3006e 0x30456885991542 0x166c674406d93ea) (w 0x34c422984c5099e 0x286c0bc856b0832 0x1a6a058c65714a2 0x342409281010196))) (q (q (w 0x33a456185650362 0x131426c84cf19f6 0x356278845318fe 0x3e61208bbf0dd1) (w 0x7fc0c2c7531ac1 0x35420c844b01f2 0x1c44a5891f114a 0x174016807900ee)) (q (w 0x2c4568873109e2 0x16b466840d58d26 0x104c2678ac319d2 0x35422c845d1432) (w 0x3044fa806d0d26 0x2b0a06acaa10b32 0x3e662385b516f2 0x2a842cc877701aa)))) (q (q (q (w 0x3e63bb80f881ab 0x2854092875319e9 0x247c2b38d3300ce 0x72c0e8894b12e2) (w 0x61e0cb81cf038a 0x32442d985a719d1 0x1f2c5268ac3030e 0x3e439884f10f9a)) (q (w 0x1b405880d5151a 0x16640608ad113ea 0x1b4465a40f99542 0x32c0f383031462) (w 0x1cc43be88df0fee 0x27d403680b115a2 0x67455085990182 0x16d428b8ac30ac2))) (q (q (w 0x1ddc07c8af70e96 0x1b406a8a8d09e2 0x33a206acaa10b32 0xcc2df86411c42) (w 0x13c43a585ad0a2e 0x61e52e8a4c81f3 0x1d5467d830301f2 0x16644fa806d01aa)) (q (w 0x2e467d40d59542 0x2b0a07cc5691586 0x27d406a85690172 0x1b4205ccaa10b32) (w 0xc3c4b88a1501ae 0x1f2c0ce8af70b86 0x237c3fb80b91462 0x252c56180f90efa))))) (q (q (q (q (w 0x35429f856f0ad2 0x2b44398877703ce 0x3044fa806d0162 0x27d2036caa10b32) (w 0x13d40c240b18606 0x25c42db8d4e8173 0x30603f8af706ba 0xe643e582751585)) (q (w 0x356157807f15ee 0x99c3e58ee71585 0x5e415780d503fe 0x1fc57b8a511436) (w 0x3045f540d58cae 0x1fc57b872f0fee 0x3e61ae8bfc8183 0x1b540c2cddd0dd9))) (q (q (w 0x25c46ef83610076 0x274c06b80cf01b6 0x267a01dc20114ea 0x1942188ddf09de) (w 0xefc01d81490d46 0xdec13b890b032e 0x2c1c4078e9f05de 0x3e45f58845109a)) (q (w 0x2a3459886630c1e 0x2bdc397875b14ea 0xae4089855300fe 0x8b40f1403b8cae) (w 0x22643e58ac30076 0x2bdc0f382af0182 0x1fc06a8c4700fe 0x5f4290403b942a)))) (q (q (q (w 0x377c35180491a12 0xd6c1a883931aea 0x2fac13b80cf01b6 0x2c0c74f82ef0da2) (w 0x237c46a885b0fee 0x285415c803b1bfe 0x79c53a8ae9061e 0x1fc57b872f0eb6)) (q (w 0x44c1d485531542 0x2c4518806d1566 0x1fc0c389f50b32 0xee2cc806d1566) (w 0x1b4559807f14b9 0xec4a58eeb0b32 0x3dbc769403b93ea 0x22ea036c74916a2))) (q (q (w 0x1f3457a40b18bca 0x1d0c3078f3e8183 0x35620c8aea819f 0x264207cc3eb1f71) (w 0x2ecc4a5421f8bde 0x155c2ac822b95ea 0x152c2a6822a8463 0xc6c190819c84bf)) (q (w 0x305c57a427593ea 0x1a4c13a894b0aca 0x2a8412f8ab313ea 0x158c11542318462) (w 0x8ae1188a8d0ac2 0x8c638187090c19 0x8c46fa8701179d 0x1a3c72542318abe)))))))) (q (q (q (q (q (q (q (w 0x1d0457d425f8aee 0xc9e3e28aee84eb 0x1bba1c3cf13199d 0x17221c5c6b30d0e) (w 0x20a21ccc46708de 0x104c00643a58d12 0x223412344399a4e 0x1dc4621844711a6)) (q (w 0x1d243078ec10422 0x195c4fe89d5025a 0x4b469889fe848f 0x1482223c6e10cd6) (w 0x44c5818eb717ce 0x12ee2d38c408907 0x14e225ec7bb1429 0x16fc67e85ef0872))) (q (q (w 0x392a288c13109e2 0x135c31b45138d22 0x14c658a8f888a5f 0x359c09781291e39) (w 0x155e00380fa8a97 0x27522b0cd031a75 0x32445b945318a62 0xe1e2de83868b33)) (q (w 0xc7450787c513f1 0x281450985730a26 0x3d644ea8a150a62 0x387c48145139426) (w 0x65c2de8b7312aa 0x144c25e89f88a63 0x3d6454244bd988a 0x18366228a110a32)))) (q (q (q (w 0x187e3ba81311929 0x1b7a25dc5b30975 0x371231bc6e5053e 0x19562e987370a82) (w 0xefa34dcc451421 0x1d145c8436186c2 0x18de31b86ee8d47 0x128a381c4cf1b3d)) (q (w 0x310214fc29f1976 0x99406a87a307c6 0x21d425d44a389e2 0x128e2b484a304ae) (w 0x12ea397c5b31881 0x15a42518a0904ca 0x1dc441944a389e2 0x1cc63df8a148977))) (q (q (w 0x111c13285e50e5d 0x15a42518a0f025a 0x4b62788731140a 0x14f2223c7d51409) (w 0x1f9a251c1310eea 0x2852397c06500c2 0x18142cc87539dde 0x3d643988a050c02)) (q (w 0x1ac403689d48c0b 0x28523aaca0914d6 0x18143f8ca130f6a 0x16747d38f948c0b) (w 0x1a6c3dd89f8900b 0x181450885130d37 0x13c42994829942a 0x2842418c76d0ada))))) (q (q (q (q (w 0x2752419c5130fae 0x11c6b948358d26 0x21961d88a10808f 0x3bca446c7970a26) (w 0x22344fc82af1872 0x275409682470cae 0x95c50a8f590832 0x4b63cb85131422)) (q (w 0xa7c12bc8290ddd 0x4b435886571332 0x144c5088f59048e 0x21a431d488d8f2e) (w 0x28447ac8247025a 0x22344fc87970a26 0x1ac47aa89d48c77 0x28447ac8247025a))) (q (q (w 0x2812463c7970a26 0x1f6450848e18b52 0x234a481c7970a26 0x14ec0e98d3f0252) (w 0x310422d8f050956 0x15c426c89990872 0x16f437285990b72 0x238426c88d38ae2)) (q (w 0x231c4468657140a 0x4b435889d50562 0x144c5088f59048e 0x27e4481863b0f2e) (w 0x2384469412d911a 0x28443028f59140a 0xac43ec87970a26 0xa7c4fc89d51eaa)))) (q (q (q (w 0x284434286b11332 0x1a1412b87970a26 0x1f5450742478d62 0x1e5c2898a11048e) (w 0x42c6188ed084af 0x374c0cb89770eba 0x3e744fb892b1402 0x16d42de8b7310fe)) (q (w 0x28142b880a91b2a 0x28447ac882904ae 0x27e409687970a26 0x14cc1ff863c84af) (w 0x95a302c4e50e0a 0x28441238a0f0fae 0x20ca123c7970a26 0x1cc6d242578f2e))) (q (q (w 0x3c4c70c897680e7 0x13345008f9d0abe 0x91c532812d0b7e 0x27dc3ae85710a62) (w 0x3d646ca892b0152 0x16f43cb85131422 0x3abc2af8d088c77 0x21fc0808a15038a)) (q (w 0x93c620805d0a76 0x16a4298875d0c76 0x2a46ca89f71256 0x29940968f590ae2) (w 0x1e5c2898a11048e 0x2844223825713f2 0x2842096c7970a26 0x93e3cb85130f7e)))))) (q (q (q (q (q (w 0x95e31d87c113f1 0x93c50288e10872 0x144c5088f591332 0x10e2127ca150f2e) (w 0x95c50244479cf6 0x95e3cb85131422 0x95c2da88351ab9 0x283c26c824f048e)) (q (w 0x3d645028571025a 0xacc0e4412d942a 0x91e3988a108393 0x4b609687970a26) (w 0x842127c66f0975 0x2142108c60f0cea 0x1a6a12bc071082e 0x4b60968a130f6a))) (q (q (w 0x155a25dc5b51509 0x6c472c4531801e 0x18ee5f08c008aaf 0x2d8c45387f701ca) (w 0xa3436e469b9142 0x183c33a8c428e63 0xc424683f69053 0x123659189f28063)) (q (w 0x2a6a419c0db1f81 0x39bc49b48358cf6 0x223675c814890a3 0x258a463cb951d2d) (w 0x234e501893901ae 0x1f9a470cdfd15dd 0x346a081c1030212 0x2bdc55880d70706)))) (q (q (q (w 0x1a545178c17091a 0x1f841aa89f30616 0x25bc6258a130e7a 0x1c1445941098b6e) (w 0x1dcc20e8eb29207 0xbd4398864c9217 0xb0a4aac7730b4a 0xa3417d42c385ee)) (q (w 0xbde3b982131912 0x5c2138cb912a9 0x23fc17d84a70672 0x1d44160860f0ee6) (w 0x13e427a8721001e 0x5a19cc4fb0186 0xfdc4aac6c1054a 0xb7c317862b0916))) (q (q (w 0x183c3b985a506ca 0x1c8412280090ea2 0xb7e27d84f909ea 0xb7c17a83390c99) (w 0x109a16fc60f0ee6 0xd1409580171972 0x23fc32682fb094e 0x1cac1a18793001e)) (q (w 0x1dcc30782c105be 0x255217ac24b0ea2 0x2df4317862b0916 0xbd416180ef05c2) (w 0x1cac1a387910f26 0x183c3b9824505be 0x27c2077c7510582 0x18ac35a8301188e))))) (q (q (q (q (w 0x84c12881f51cea 0x543a8860f041e 0x1ad439842c381de 0xbec12882e10c56) (w 0x1d4416080bd05ee 0x23fc25380ef002a 0x1dcc30782c30c9a 0x18ac13482e285bf)) (q (w 0x5a17ac75103ea 0x1cac6b183670f1e 0xbdc09580c3084e 0x129c16f82f504a2) (w 0x3bc16188ff0c9a 0x183c3b9800f002a 0x2792061c7510582 0x13f465740ef8f96))) (q (q (w 0x1ad423782e304a2 0x2704315842716fa 0xb0e3a8800703f2 0x3d6a16fc7b51565) (w 0x108c17b86dd0d62 0x85c47f864d00ae 0x1d4416087731216 0x100446243398c1e)) (q (w 0xbfc06183391102 0x334c5a889c68673 0x36444ec436783be 0xb7e16f8ab08803) (w 0x108e3dd87b91479 0x23fa27dc367139d 0x84c64486d9084e 0x27045be82e306e2)))) (q (q (q (w 0x183c19c800703f2 0x94219cc7510582 0xbd417186c106ca 0x18bc3158b7d07e2) (w 0xf340fc89c10586 0x192c64481e1042e 0xb0430787730c9a 0xf2a0f0c0c30ea2)) (q (w 0x18bc01a8b7d1216 0xb0430781f505ea 0x3f8a0fac0c30ea2 0x23fc02b82fb0686) (w 0xb043078773042e 0x218a161c0c30ea2 0x30c16182f5912a 0x32161c1f504a2))) (q (q (w 0xcf4369872b0b3a 0x2df41f882e30d82 0x7e44e0862f0c56 0x183c3b982510586) (w 0xce40f087510582 0x270421342c383ea 0xbdc47f8057079a 0x183c16182130db2)) (q (w 0x7860f080c30582 0x13ec18087b51395 0x6d20f0c1e113a6 0x6d666989c71ef6) (w 0x4a161c7511b5d 0x1cac27983ef1fce 0x109c02b82fb0686 0x9443a882c10c92))))))) (q (q (q (q (q (q (w 0x6d43078b430586 0xb0e369877303c2 0xbee3178c230795 0xbec0fc8df310c5) (w 0x30c1618651042e 0x7840da860f0ea2 0x7e417d42c38ee6 0x19343258217079a)) (q (w 0x6d406187510c1e 0x22a2180c77303c2 0xbec0fc83399762 0xbdc1a2433d8ea2) (w 0xcf410b88ff00ae 0x6d406182c10c1e 0xbde180877303c2 0xb0c48589c105e9))) (q (q (w 0x7840da830105ee 0x6d6061860f0ee6 0x30c17d81f115cd 0x218a0f0c7510c1e) (w 0x30c0f0800b05fe 0x1dcc2128eb283c3 0xd9436986c08587 0xfc4171862b001a)) (q (w 0x183c1e580351a26 0x2b9c31740358ea2 0x7d41288bdf006a 0x37cc3258f570426) (w 0x1d4416087730ca2 0x6d416181e10186 0x1e8436040358c1e 0x9443958213192e)))) (q (q (q (w 0xb8c0068bdf09ee 0x18bc3158b7d07e2 0x1dcc0fa83cd03f2 0x78406187510582) (w 0x107c20c860f0586 0x3942061c1b5006a 0x30c00581df17a2 0xb0c0f080350832)) (q (w 0xd63a8860f036a 0x27ba061ccd3138d 0x6d601a866f0cea 0x27c20f0c4f717fd) (w 0xd433a86710fae 0x19d417e89d9036a 0x159c53d4035806a 0x6d651a8aaf1902))) (q (q (w 0x7d63ca846f0db9 0x29a43e48cc1148d 0x24dc02189388583 0xbd61f786288587) (w 0x27c217bc4e71be9 0x1d3c17a426184c2 0x2a740218aae85eb 0x145c2d7853085f7)) (q (w 0x3cc23642fd89e6 0x16cc77b40eb81d6 0x3d1a180c5a701e7 0x387a19ec4110d7e) (w 0x35c73e434383a2 0x3b4c4e68b5087e3 0x1a1431f44258d62 0x271c0f281df0d62))))) (q (q (q (q (w 0x297c59e41e599a6 0x3a2169c75905a6 0x31c4174801f0092 0x204442d811317f6) (w 0x3d1c177401f91be 0x16cc47340e985da 0x334c2e642e98b4e 0x145e7b980c289f7)) (q (w 0x2922cecf7b0185 0x1ccc7d540a58e82 0x17363bb88c68b4b 0x1e3231fc7411c65) (w 0x16d461e46498b6a 0x97612e84808d7f 0x187a398c7c71fdd 0x4f40da461f8bd6))) (q (q (w 0x1dce3468784836b 0x36721f9c75107e5 0xe5c53147858ed6 0x1e3627b8fa6872f) (w 0xe92381c6850e05 0x15c406a43a58b02 0x1e4e27d8fea81ab 0x1c8a27dc4fb18c1)) (q (w 0x19a46cd47238e92 0x1cee39d8e8c8f93 0x152a431c7331cb5 0x158c2ab454b8ee2) (w 0xcf6024833c8aaf 0x1a8244ac55f1419 0x1c7c31246a18e82 0x1dce3b989b88c4b)))) (q (q (q (w 0x209a051c5eb0145 0x3d84061482788e6 0x1b6358806c9153 0x37a21bac3d706e9) (w 0x1d9c17348c78e6a 0x23fe3998cd685cf 0x11a485c7331da1 0x1bec30240478ece)) (q (w 0x25562b38e928c0b 0x57a126c10f0499 0x146c1b6415f8336 0xdb609e83868337) (w 0x2b621c3c54713d9 0x252228dca8b0cc6 0x266602189778f76 0x26e656c865b159d))) (q (q (w 0x289a4ccc9991295 0x311a4e3ca1d0cc6 0xcb451449cd8086 0xcf2196c69f0d3a) (w 0x1a7e4cf8a610932 0x27b64a480df1425 0x151427388930d3d 0xbb4296869f8226)) (q (w 0x37c15c838705de 0x139c3bb85a50eb6 0x61a296c1130a8a 0x10c18789fd9d22) (w 0x28261ed8e909407 0x2522506c9cd0086 0x10c5068a0f8f6a 0x289e1ed81869437)))))) (q (q (q (q (q (w 0x27340218a1b1296 0x28d63da894a9437 0x14b45184a539292 0x10c542452d942a) (w 0x1ebc34f8eb694bf 0x2e2c5e488451732 0x1a7e06f85450226 0x1a7c530c7b5145d)) (q (w 0x298e31a804314be 0x3cc2532c3031d21 0x10c57b80c18182 0x18d421687770a5a) (w 0x2982296ca1b1406 0xe1c0744a698086 0xae412a81ed0002 0x16943ad811304b6))) (q (q (w 0x298c53080df0eee 0x22fc412804314be 0x1b8433688bd105a 0x10b40698613139a) (w 0x14b450d8a030c6a 0x14b6021852d14ca 0x3632336c04313e6 0x1ed43364825839e)) (q (w 0x19b429689f48cdb 0x25c44a88fb28a5b 0x1ddc2d2813d0b56 0x28c408c854509ce) (w 0x252c1ed839e8233 0x10c57b89cd0232 0x293463b8cb48233 0x315444781a90fee)))) (q (q (q (w 0x25c44a88113196e 0x16941d685ab1296 0x27342a284e70eee 0x4644c8804315ee) (w 0x283a08cc9f51462 0x28346cc439f8086 0x4621cfc043073e 0x1ebc6e243ad94d2)) (q (w 0x3c4c15c838705da 0x3a442d5830f0c1a 0x15143bb85a50eb6 0x10c4f98113027a) (w 0x4641cf83ad0f6a 0x27d452e8f308233 0xe7e08c80430f6a 0x29741d6c0431e45))) (q (q (w 0x10c1cf860d93e6 0x10c30641198232 0x27b41878e90873f 0x2734504804313e6) (w 0xbba306c04313e6 0x44c4cf82b90c72 0xf6c18789491426 0x221442d8b031d22)) (q (w 0x1d6c3068943111e 0x27cc4e6854509ce 0x28bc069852d15b2 0x10c57b8043073e) (w 0x5f41018392873f 0x31543298e9f05de 0x96c06f835b070e 0x44c1878a150572))))) (q (q (q (q (w 0x28c456d8ae9149a 0x16943ad894b0f9a 0x14b42a284e70eee 0xe7c3da89f5073e) (w 0x3cc40218a5c82fb 0xe7c3da817d13ea 0x18364128a4c82fb 0x18e61f286b3106d)) (q (w 0xf6c78284a519cd 0x1f34306863913ea 0x34c32b85190f6a 0x46429689cd09b2) (w 0x4660be8589073e 0x10c4dc87b502f1 0x1b7a0bec0d30232 0xbb21cfc6c30482))) (q (q (w 0xae412d83871822 0x2f0460d452d8226 0x183651389f48b13 0x1ed474883db13e5) (w 0x27340218a530c1a 0x25c41188cb487b7 0x1aa457b80830b56 0x3cec24782af0dde)) (q (w 0x195c02182af0dde 0xf6c4e684d901a6 0x10c4fa818702fa 0x195c24786ee8c1b) (w 0x27cc74882af09b2 0x18343da89cd01a6 0x185446546398086 0x1a7c15c88850f52)))) (q (q (q (w 0xc3c50985050ca6 0x3b6c2d5896f01b2 0xf0451781130c72 0x2b3c4f982af075a) (w 0x18343da8e910f82 0x1ddc2d280430eb6 0x10b4069854509ce 0x5f431a8119139a)) (q (w 0x131c258411987b6 0x3b7c3318b6082fb 0x3c5c0f88f5c875b 0x28c21edc60f0ea2) (w 0x3060218af70182 0x304530804314c9 0x3a7a060c7770086 0x2522306c3871822))) (q (q (w 0xabc18d89ed0a5a 0x1ed452e8e91166e 0x10c3ad85f717e2 0x27342a287770b4a) (w 0x34c32b800707b6 0x14b608c80c109fe 0x183612d80df0c19 0xabc0e5831b1296)) (q (w 0x1ddc2d28043030e 0x2a347eb8971139a 0x30429682b90232 0x10c27f83db0fe2) (w 0x1c08c80d30cae 0x27d40218d990183 0x1ed452840c18182 0x10c060818794e6))))))))) (q (q (q (q (q (q (q (q (w 0x34a060c11901a6 0x61e08c8043030e 0xf6e52e87b51e5d 0x37c5bd452d8086) (w 0x22645188a151022 0x27d4292885f061e 0x2934546840700c2 0x1d6c28c8a5d0f6a)) (q (w 0x195c2a284e70086 0x14b4088860f01a6 0x4460c380c10232 0x1e640748ff70e15) (w 0x96c15c838711d2 0x28c450a811301be 0x2a344fa885f061e 0x146452e87b5149a))) (q (q (w 0x1ddc2d280430eb6 0x464069865709ce 0x183c30980c10c6a 0x10c1ed8111030e) (w 0x1ddc2d2860c8223 0x96c18d894884b7 0xabc5098bf1166e 0x28bc52e8e91061e)) (q (w 0x44457b89f310be 0x17dc06081870c1e 0x195c2a280430a32 0x30608c89cd01a6) (w 0x44659887b50a35 0x34c02181190182 0x295415781fc8183 0x1e8c1f2882681a7)))) (q (q (q (w 0x1b8431a80d5049e 0x2a940218a9281ab 0x52c0878f488233 0x3d245224187829a) (w 0x61c03280610742 0x28e40608a3a830f 0xd74594425b9492 0x48c46843a18e72)) (q (w 0xcbc17643db823e 0x330c64c432f8662 0x1df2198c7490d62 0x2e5a28dc7330ab6) (w 0x151c62a452d8d06 0x1214646454589ce 0x183603f8aa68b4b 0x12842df85ad0759))) (q (q (w 0x195c3588e650dce 0xf9c6d582af034a 0x185603f89f2875b 0x381c55885eb131d) (w 0x12ac1cf4639985a 0xe941198c1b1dce 0x13642bf8e331d52 0xe7e34887450b66)) (q (w 0x78c3808d350b11 0xe9c02785291432 0x172c26c839f07fe 0x216c47a8859112e) (w 0x1d142bf8e330a32 0x15446df45298d22 0x38cc56c85291516 0x1d142bf87c515de))))) (q (q (q (q (w 0x44c7478a9f0706 0x216444b85cb0ec6 0xea47488af313e6 0x14a64a48a130c72) (w 0x1c5424583491efd 0xc8c3c18a190e1e 0x2a2c3e28aef0d1e 0xd2c0a2855d00ba)) (q (w 0x2a7c58080df184a 0x2e6440781590b66 0x21640d0810b1c8e 0x263c1d18edb10a6) (w 0x17ac2f285e90c72 0xb941d489cf0b96 0x1db409e83830ec6 0x5662b982b9059a))) (q (q (w 0x37440dd8f650269 0x106456c864f15de 0x38e472f8acf07fe 0x1c4c3a189c30a6e) (w 0x2e5a0d0c5730eda 0x193e19386398d1e 0x22e458081a111c5 0x26fc42988571732)) (q (w 0x1d1429b8a9f0202 0xb940ac864f0e26 0x2bdc2b9876d027a 0x16ac2dd8eda8343) (w 0x194e6a3884c8c9f 0x19c6508c4d0291 0x139c5a78cea8cdb 0x1d463e28a4a8d3f)))) (q (q (q (w 0x1ddc59a832113d9 0x20964f98745153e 0x292a413ce231385 0x6845174837863a) (w 0xc2c09c41a18616 0x216c58c485f8012 0x1fcc3f188990756 0xc2c5178769133e)) (q (w 0x1e043a18d5907fe 0xb6c18e8a4b0b0e 0x1d1454f854709ce 0xeac003885e8757) (w 0x3ef21d5cab1027a 0x2d8c28386191716 0x1740a4880b1732 0x139c2a380690756))) (q (q (w 0x2b3c3968ae51562 0x292c3a28a9f0e86 0x292c0d082db063a 0x214a0d0c2db063a) (w 0x15744df83ab98a6 0x2bdc16d8745153e 0x331c54588371f7a 0x1d1454f87430342)) (q (w 0x139c2a1836a8343 0x20940d08b228a87 0x56452541a193e6 0x28bc1908949063a) (w 0x15cc29b8af70616 0x27cc16d87130e1a 0x14a457b41a18342 0x2bbc0dd85299ba2)))))) (q (q (q (q (q (w 0x19644c7896f1516 0x1a4612835f0cba 0xc2c2a38a4b145e 0x2b942468321063a) (w 0xb6c3bb8b3513e6 0x1d1454f8743159e 0x19660d08ab10eca 0x22123f9c19b0a49)) (q (w 0x23a42a188591eea 0x299c190894913da 0x1cb4388870d1516 0x1d0c5678777166a) (w 0x1d1454f84e70f02 0x2ac43b482db0572 0x6ec6bf864e8a87 0x151c4b78c25131e))) (q (q (w 0x161c41b848d06be 0xc2c51787690a86 0x684558865915b2 0x1d1454f82db13e6) (w 0x2ac4484898e8343 0xc2c51781130216 0x40438989f3091a 0x1a445cb41a18342)) (q (w 0x68457b832705b7 0xc9e4f9831d1496 0x150e4f9831d0ea1 0x25ba327c0671239) (w 0x2bda32ccb2d0b6e 0x8b44cb45438a86 0x2a2c0848acf11c2 0x38ac38c8ad90cb2)))) (q (q (q (w 0x68454f857f16ae 0xc5c509831d1496 0x12341938ab10226 0x1a442fb830b145e) (w 0x4264f9854315de 0x150c57783210a51 0x151c612898f0376 0x4241af896f0ed2)) (q (w 0x284c1938ab1091a 0x28bc18e8a4b062e 0x2bda1afc9f30616 0x2a2c4748859185a) (w 0x4244f6873f06be 0x284c51783271562 0xc7418b830b1496 0x4264f9848d0642))) (q (q (w 0x3572193c1a912dd 0x144a1afc4530912 0x109c06e45298626 0x19665e18a188a87) (w 0x2bca386c1ab118d 0x27ca396c1090182 0x2b023a8ca2f0606 0x1e06579872d1a2a)) (q (w 0x29da412cced1581 0x1e0242fc0df021a 0x139c7d848bd891a 0x6cc06f873f0a82) (w 0x1e043968ac11f7a 0x1e0441b88bd13e6 0xc5c289454193e6 0x144e3c089f30a82))))) (q (q (q (q (w 0x237429186f50ef9 0x14c14846f59606 0x856337821501fe 0x141427484eb1d35) (w 0x1244361472d8a06 0x8cc773449184d6 0x20de2538c1a8f03 0x122424787811431)) (q (w 0x14b63a1852c8f03 0x355a413c713104d 0x125420448bd80ea 0x27ec0168bd88813) (w 0x31439548bf8e4a 0x12f443240c5818e 0x91a063c9d51e66 0x3292123ca05097a))) (q (q (w 0xec44fc486584d6 0x16621d8c4bd1422 0x16661238f590aea 0x2852470cec91a1d) (w 0x134c1c5412d825a 0x250e0878c3e91c7 0x20445b1899f8e5a 0x1d543be88df11ae)) (q (w 0x16f42dc84931862 0x91c3ae8a0b16e6 0x27fc2b380c713ee 0x28446e98a01025a) (w 0x284450a8a85097a 0x284450a84bb097a 0x1fc2063c247097a 0x31c4958bad0b32)))) (q (q (q (w 0x12f450883b10752 0x28443a982470bee 0x11cc21c40c7897a 0x91e5b587a6825b) (w 0x21a21d8c31b13c5 0x1f0455944bb853e 0xec61d884bd9476 0x159455185b505bd)) (q (w 0xec449c855f151e 0x16662d48aaa8763 0x1d4e55687bd1565 0x31a3aac5b91555) (w 0x3a9c46c43118622 0x238c43d85988fe3 0xd8c6a586b10d0e 0x16d454745999366))) (q (q (w 0x238e4b180e510f7 0x19a455385f914f5 0x32ec2cc8aa50cb6 0x278c4d983631a96) (w 0x2cfc5cc88d70efa 0x1cd41a5836f11c6 0x2a9a2ccc0a91442 0x195c32d86ed0da6)) (q (w 0x2c640878c928bf3 0x2fe442d8b6303d6 0x17e446c88df11ae 0x17e624980df1552) (w 0x17e455284fb1931 0x16a42dc8e6b098e 0xdec0548a21151e 0xabc18d8939077e))))))) (q (q (q (q (q (q (w 0x16662da89e30b32 0x1664063830f13c5 0x1ed451d8aa31562 0x2acc2e687c10f7e) (w 0x337a1d8c3b10ea6 0x157c06c8ab3071e 0x72c4b181970e66 0x73c49c81c5130a)) (q (w 0x21ec0548a210762 0x2a8c3df8ab28763 0xc3c06343b18762 0x166626c8f4c861f) (w 0xb5216fc3b105bd 0x173615c83551692 0x16a43aa45f981ca 0x12f616f84bc8ea7))) (q (q (w 0x1df23aac369018d 0x203c58388dd0de2 0x2382471c75d1012 0x23863b884190ae2) (w 0x24ae2f885ef18e5 0xe1e39f83871d3d 0x27ba4dcc07f14f5 0x144c54f49cd863a)) (q (w 0xc4c06349cf9562 0x1c441838d5a93ab 0x19f472981550832 0x5563b68587063a) (w 0x27de3a186890f05 0x148c75d817f1f3d 0x3a7c1ad865505de 0xae46f281130ed2)))) (q (q (q (w 0x1fdc408885b09ce 0x304c4428b03111e 0x273a0bfc73f01be 0x1ee430a46559afa) (w 0x278c18e89f513f3 0x30ac4f949ff863a 0xc744ff825f1403 0xc744ef49ff939a)) (q (w 0xe6c35a8e3a9407 0xfc2502c3b71676 0x277a504c3a1108e 0x278a4ffc31d13fe) (w 0x18da505c9e1182e 0x13c50c4a0d891e 0x13e26c8bc3074e 0x3d0c28f84891a51))) (q (q (w 0x2d044428d7f1606 0x139c2a38c830a0a 0x28347a1451f8ec2 0x1364347887f02aa) (w 0x147a506cdd10b36 0x42450f8f130e72 0xb342dc85b30b76 0x3abc1d28c1a8a3f)) (q (w 0x1740cf885f143e 0x2d04376845b0fde 0x35fc25584a512f2 0x221c3b0851f1e86) (w 0x37442e5859b141a 0xea45118fed09b2 0xc1c347900b059a 0x27344ff831f1ffe))))) (q (q (q (q (w 0x12ac77b451f93aa 0x13c22983a50b12 0x166c34789b10b6a 0xe966e8858709b2) (w 0x1d8606f85471b89 0x20840cf81810691 0x216448787170e3a 0xacc1dc8d4b11de)) (q (w 0x306c1c78e07076e 0x35fc25589830dda 0x1ce43b089af1bb6 0x166c2e5868f0212) (w 0x44c6e8858709b2 0x13c52c8d5c8303 0x6040528cff0f06 0x1a3c1668777074a))) (q (q (w 0x374426c8587063a 0x69c32983a0814b 0x1d84487896101ae 0x1bbc39c805d0566) (w 0x122424781091432 0x2942dc85b30b76 0x172c15c868f0226 0x2962c384d91ba2)) (q (w 0x20740d38dc90691 0x2134488870f0e2a 0xacc1dc8d4b1c66 0x18dc1ae83a1076e) (w 0x4244b188d30dde 0x119c2dc85bb091e 0x161c26c868f059a 0x67c0a241819366)))) (q (q (q (w 0x17442c8911101e 0x37c0858e070566 0x2a3c4c286ed08b6 0xe946bf84ab094a) (w 0x1a3c05281811556 0x13642cd82b9063a 0x4b2052cdd10b0e 0x305c1af8637091e)) (q (w 0x29443f852d02aa 0x161c26c8dd10b36 0xc7428f89e50d1e 0x27544e689ff1ffe) (w 0x296501900b063e 0x3a8a096cf8d0dcd 0x27e4505418184be 0x27844fa85b513ca))) (q (q (w 0x27820c0c68f0302 0x27944f189d702fe 0x147e1c78d1a874b 0x1aa45e7878713e9) (w 0x27940e58dcb12a6 0x278434783bd1402 0x6044eb82b913e6 0xef618380a51406)) (q (w 0x18de4a981cb1b65 0x27d2387c9f506ba 0x10344f246378c6e 0x21341c7880f17ca) (w 0x18dc06b83a11a36 0x1c3c4eb89e30572 0xc1c4fa89f30e72 0xea40c083bd182e)))))) (q (q (q (q (q (w 0x296501868f014a 0x6063778f530dcd 0xc7c7ff831d0149 0x1ee457740a593aa) (w 0x103605289cc877b 0x311a31bcbdd1315 0x157c55e8a9b0b6a 0x9cc140470f8aca)) (q (w 0xe3413c86cd0406 0x21fc2dc8d5284e7 0x71431b42798b52 0x16d454d8279032e) (w 0x1efc55e807f155a 0x2bb4578870f188e 0x2bba13cc40d150e 0x9dc11f42818f6a))) (q (q (w 0x8fe17782ed065e 0x9e613c8b771289 0xaa2197c41708a5 0x144213ccb9304f2) (w 0x12b40c542a98ad6 0x123c361418b831e 0xc0c0548ae2895b 0x31c6188e808a23)) (q (w 0x1b362cd86068c6f 0x2a82387c0df17f1 0x273c3da8ab30182 0x1d863da89708e2b) (w 0x4ac63f80b10871 0x1bba095c7750ae2 0x1fbe33786b1053e 0x27d442fc7bf13c9)))) (q (q (q (w 0xec603f83b0910f 0x234e1818511110d 0x2a8a477c02b08d9 0x1dd4154497980fe) (w 0x15b403f8a208553 0xb2c0f049b390e6 0xd147a1824b03c3 0x240038d5b18de)) (q (w 0x27e679a860f05e2 0x1aec36e82411bc5 0x109430789f908ce 0x1d0c3b5831d0626) (w 0x19c430783c90bee 0x21cc4d98f350af6 0x1d0c2128b8293f3 0x3cd24d9c9b313f2))) (q (q (w 0x3cd24fcc5810aee 0x26cc511857f0ae6 0x285a4d9c87313f2 0x275c18e8a310f76) (w 0x10924d9c9b3145e 0xc2c4ec49f98e86 0x27ba4ffc9b3060e 0x27e23edc7db0616)) (q (w 0xd43ed86a70d42 0x1f4c3e38af70616 0x26f2353c9b313fe 0x1b046f147db869a) (w 0x2ae055853c937b 0xd4185872313a1 0x119c00385428e47 0x33c5f4826703f6))))) (q (q (q (q (w 0x183c3a1876b1b76 0x15cc4f245438ce2 0x2806353887313ff 0x13f43ca82f30e55) (w 0xfdc4de8009048a 0x3afc2a1846708de 0xd43a1857f0b0e 0x19c432682170c96)) (q (w 0x21cc4f2860f0ed6 0x19360848ac0842f 0x7d427e82f31261 0x26f47b682450012) (w 0x374109846708de 0x183c3a1876b0ca2 0x161c2bf80350ce2 0x378c24589bc83eb))) (q (q (w 0x150c0fa83450482 0x19c430787430b0e 0x21cc10b89e5006a 0x2e344d986a71402) (w 0x30d439141f59402 0x183c358863f0d42 0x100201ac0350ce2 0xd601a864d060e)) (q (w 0x7d2109c7bb1541 0xc2c35389b3006a 0xc745c140359366 0x285a0fac30b1446) (w 0x28843338069063a 0x15fc2b98fed143e 0x28a429f81f50bee 0xc2c5158035144a)))) (q (q (q (w 0x1d043e881a0806b 0x285c0fa80699c56 0xc2c5158035063a 0x7d64eb80358cfe) (w 0x7d43e8830713b1 0x10c4b14217806a 0xd46cb424592c2 0x85c08481f50152)) (q (w 0x27ba10bc03513de 0xd432342f3806a 0x7d60fa830705e6 0x2792179c7c30a01) (w 0xd601a821703ea 0x19620fac7bb0c99 0x3644084421789b2 0x2d5c6be850193b2))) (q (q (w 0xd433b8d370ed6 0x14022a1c30b060e 0x34dc2a185731c96 0xc2c18380350cee) (w 0x150e3dd81088a03 0x682323ca171e6a 0x2e5c2b98e4b0f76 0x2d5c6038a170c8e)) (q (w 0x34dc01a86771462 0x306201ac5010ed6 0xc2c280c035180e 0x276437e80348c8f) (w 0xd628083070c8e 0x3fa280c9b91515 0x5fa323c6d3083e 0xc5c063417f8fa6)))))))) (q (q (q (q (q (q (w 0xebc4078c4e8cb3 0x37c68d8b01109a 0x29341ab83211296 0x144c39b8035063a) (w 0xc5c55980c70086 0x240f043af93ea 0x356c233834083c3 0xd0630783450dba)) (q (w 0x29321a2c7411c55 0xebc2b9831d00d2 0x2c3a034c9f50cfe 0x1b844fa8069063a) (w 0x16c46928ce880d3 0x19c085891f1322 0x25c42e28ccf199a 0x373a350c0df06aa))) (q (q (w 0x1a84580884d1756 0x1d042128ad113ba 0x37c3e981b315ee 0x29342aa83af09fe) (w 0x27d40348af1063a 0x27d47e38035151a 0x21345d585028d43 0x37c2ae83571602)) (q (w 0x252c31f81a1149a 0x15cc16d831d13ba 0x1a84561852d0642 0xd44fa806915e2) (w 0x27d432c8a8d075e 0x29343a08fe880d3 0x1a42bb831d16b6 0x42c0a241a1875e)))) (q (q (q (w 0x35540d7880f1322 0x37c452891f109a 0x17403880771602 0x1a9422d83571296) (w 0x3b745268af71642 0x2b0c3d1831d19fe 0xd418b80c70342 0x1a420c85770cfa)) (q (w 0x1b0a034c9f5075e 0x1cc456141a184d2 0x29343b58b5704d3 0x19dc60b8ab32016) (w 0x2c3a1d7c0691542 0x1dac4fa867f16ae 0xebc80580691542 0xebe13b8f6a80d3))) (q (q (w 0x1482350c7d316dd 0x1a8208dc11b080e 0x1f1c03444078eee 0x18fc03f8dd88d43) (w 0x24dc3bb8407091a 0x101e190831d169a 0x24dc2038b571275 0x101e33f876b0642)) (q (w 0x1a2246c7b900d1 0xc8449786a78f76 0xc8449746fd863a 0x193419082c28e47) (w 0x1bf620384ff0dfa 0x24bc16187d31291 0x13fc18e86fd0642 0xb244984407880e))))) (q (q (q (q (w 0x15cc1a246fd8f22 0x101c35389490d32 0x2dbc19080690cfe 0x101e7b383458eee) (w 0x1a23cac34513c9 0x1bdc39649b38f6e 0xc5b18e5d03ae 0x24a20ebc73705ca)) (q (w 0x18fc6cb46f7868a 0x1a9c326458b8b16 0x101c37b87950b16 0xd1420389d9068a) (w 0x162e1a289d8880f 0x162a37bc7b71315 0x1b641a0458b863e 0x19c401a82e50ed6))) (q (q (w 0xd142c589288683 0x1e5620387d30b17 0x27ca2c2c5850ca9 0x278232ac795068a) (w 0x101a4dcc9df07ae 0x18fc1a2858b1b6a 0x15ec2c244078caa 0x24a43ca8345080e)) (q (w 0x134422e4345868a 0x134632286a4880f 0x15ee26684c319cd 0x2caa2c2c1131ad5) (w 0x133626684c31bf6 0x107620e8c9f08b1 0x19322c5c00d12d1 0x1f4432646459f9a)))) (q (q (q (w 0x1e563dd8fce8cab 0x365a403c013100d 0x1d1c71983170626 0x16ac4034969818e) (w 0x201a4dec5bb1eca 0x158c53c4807802e 0x10c51d4a018ab2 0x1a9c4ec4a0d9472)) (q (w 0x28ea507c0c7062e 0x278a508ca3d0ae6 0x283c326807f13fe 0x25a64b480c7062e) (w 0x25a24ffc07f0c99 0x292a4b4c0c70626 0x316c4b44a0f8f72 0x31c18b806913aa))) (q (q (w 0x284e009858a92d3 0x28564e785771515 0x285650a85811515 0x1e5c28085871545) (w 0x350c1e4450180fe 0x2943e38a368793 0x15dc53e80690dc2 0x29f40348f5f0ae6)) (q (w 0xb2a50dc5730aee 0x7841784a278012 0x26141bd89ba83c3 0xae47038bf505de) (w 0x1f1c51d4a298ec6 0x1fc522c9e3063a 0x1a450d850114b3 0x286e03f8c0c8a03)))))) (q (q (q (q (w 0x9c440586430411 0xc0d485cd1f7e 0x912138c0df05ca 0x336408782710b7a) (w 0x28441c189bf1796 0x2a3c6be83d7063a 0x18d452c8aa30afe 0x1cf4280853f0572)) (q (w 0x25a41a2807f154a 0x3732122c0350ec6 0x15fc547864381be 0x2a94280853f1546) (w 0x2d8c1a2896900fe 0x1fc1228853148a 0x3a94514424580d2 0x36ea514c4a9094e))) (q (q (w 0x2916338860f1cd2 0x31e4325821d0681 0x2e2c4228b071452 0x183c01a876b03ce) (w 0xb3403f8a8f0ce2 0x2612514c34512d2 0x381c165833f0316 0x13f409c885b1262)) (q (w 0x140c0048007111e 0x28a406783d307ee 0x1a4522879f018a 0x180c21287530bfa) (w 0x163c06f85a90b72 0xd4172876b151e 0x25a4166807f0e82 0x10b429f8345027a)))) (q (w 0x316122860f0a02 0x31e410e8b530431 0x2aac35e84a70db2 0x16b42df8dbb019e) (w 0x370401a82e50a1a 0x1fc062857f1546 0x3161228969059a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,62642323690829946512849009698731687961),(20,7674638256168252850309),(24,116561655931021),(26,16711999542),(29,11073994836),(33,16979255381),(35,886458763716739102561779728391),(38,75264155684704446714396840),(39,40047699461569066235614544853124833440),(42,819750800968704151),(45,609136323133350497794323972231),(47,812122821762932697843678453767),(52,16711999614),(53,21763099804354644795244548),(54,626470506182461403437137985705),(57,7785431311701242953865),(63,2072663),(65,8892407130847169839230),(67,626470504595802700874704461969),(68,72845344589573134576918664),(69,4138096883630202113681146359382149),(71,960734561463297070718536327172),(72,389300641935207681905832873525591345864708),(73,9335137999111840972962),(74,314473343194533646299155374105),(76,4422080338314117699579800034803847),(81,72846082634992962845794457),(82,1121528811319328840),(84,139103321989303),(85,5050929127632251748161057633517665),(87,1026913082138239049),(88,9076811514592278274198),(92,972894630655205523),(96,123703179010133),(97,1966243),(98,1139547610426319062),(99,1474612),(102,67297846579199900779023181884069920774),(103,1121523316177797284),(104,14942245541958624911366),(105,8412616123651780976745),(106,8892371100951109099721),(110,74357793388417197140459718),(112,11363649242107862032389),(113,84628054292730935486103572),(116,767611684758568444479169282054),(117,7859245309593845407878),(119,123156577624185),(121,1013429777221664936),(122,7969952822025031950489),(124,73752444949314405024342149),(126,954862087519273109),(127,1071984270166769830),(129,14647012049144898576388),(131,131954817695809),(132,138555177050236),(136,1135033563357323369),(139,756690509506453525),(140,1139536064413335652),(141,103366625961301252696891399),(142,212945636025492529259076435972),(144,1013428126947205273),(146,2454463750953809558968432324673544),(147,124809201172684),(149,68010010372119423368839315),(150,596758434119235757447298023598),(155,963870386419859607),(157,6896306493930186499715520885063689),(168,59487841446556514229839341388693282854),(170,9187519003930767466689),(171,1130507972356915350),(172,343046002641769123741221696039842111463449),(175,47189743978921096183509524786616369169),(177,4503148070659668846165739286274198),(179,876598),(188,1035953267077488745),(190,72846562295392469364818062),(191,309514329519489540355665600537),(192,72846488539945769561882798),(194,4888650044064973364516164249895046),(195,8296198800915037323161802125869081),(205,51512574883901990418802218112551149618),(206,16644571233),(208,1135037413527748797),(210,1035953272043544681),(214,702645111263600673),(218,1117010368754556953),(222,16107700345),(228,8892199942722308776081),(234,42041784871396667034535587710961762473),(235,2556296109414357666440009195067486707859969687751137599494),(236,1121518367436087446),(237,1013428127148531847),(238,1031441426146336915),(240,1551069588700991794018503069719412920408820254572407062696),(241,8892362091552025682056),(242,139103590490275),(246,1315106069726666756),(250,1135044003818635329),(253,810742502202318980),(254,1026930677478531177),(255,1026919682631049348),(259,1324087980348203014),(260,1324114368627269638),(261,126451421331521),(264,1040457422433755271),(265,116556621840449),(266,596759038545247553771170816135),(267,596757224935098662196595654792),(269,1035923583082487942),(271,1004423127856300062),(277,132499607658585),(280,37783396461458491978260505),(287,421970740409485156754903997205410333556758),(291,5132068673496882697495886960271522),(294,2393579375478051402244477753171975),(295,1085494519158989007),(296,102266259734690),(299,69218862422775455957721223),(301,9150598488138068787264),(302,1207024624592855044),(303,1139547611097391305),(304,1117024662406365289),(305,72544293960501566989910176),(306,8523409190731657134287),(308,123153758740545),(312,711154264462487285716927788826577627470240297627903213574),(313,70622499146272975151635090492348579887),(314,139104663568484),(316,131954348261448),(318,139095402348572),(319,108203214755541699262930991),(320,1135039056016515184),(321,1085497268139057319),(323,1751936540138848260),(332,869296994543542434),(333,837766848812695697),(335,9335137994714264248482),(336,72845455265533977341075592),(337,591805464962424588981524570308),(338,9076883578784056991945),(340,76472491149954224238117023),(341,1139548160517759164),(346,1121530463137759401),(349,11363716799951167463444),(352,138555110064320),(353,1139528367697231896),(355,75566940623001156706558099),(359,102761941677043808547020837),(360,1387141674136010772),(361,60819442221795472521859221434713882694),(364,2352908082848419961259257281806348),(365,9187577559522687508649),(366,11363577184513824161817),(367,117660697174102),(371,8376907544552654404374835960995895),(372,1117016416941883512),(376,42041541452770861791971978035911262340),(377,16912359521),(378,71335183677961896652873934),(379,37782178881774034973245469),(381,1139547059529613432),(382,604180935829842289425464361095),(384,123709354000552),(391,12953395252),(392,12953264180),(403,9297861642865567080473),(406,126037232120380733033979986),(407,70125667467950870096281735),(408,9335137994714465665188),(410,1270082716897075218),(411,124826092160020613624643610),(412,131951194325124),(414,3763487111394867273767),(416,344407132413728640570574193641970438930600),(417,8302007728900203356305),(418,16711999512),(419,9076897086833086128283),(431,70126110225840185393356998),(432,58337681351883070110957725),(435,139103724937379),(437,102762421305909871135760404),(438,5132006757146459930840998793650184),(440,1139514621721690274),(442,126034354072504369630748708),(443,1135012671898681500),(444,105561505669184),(446,8486529217774857560160),(447,11437445232199360462895),(451,26297272802364132197343252),(453,8892362082205639770281),(457,311992928795602618697247981598),(458,9224241334949502181530),(459,9334921798841399500947),(460,138553499181212),(462,532369531816799009435353890975),(463,5111783787105867737246012544696489),(464,11363757328498918924313),(465,105565935550622),(466,37222724842574414879240031686940336153),(467,1035950524204638342),(469,1400667868328656916),(470,76473044552275886439604329),(471,30830043654138991824936964),(472,139102583791737),(473,136354475212865),(478,1135039056016441441),(480,1085494517682479280),(481,30225949719762040749342724),(482,262474421489161483201370275844),(483,32039670540121858879045636),(484,41377211430897589775829624501036040289),(485,887298196832829572),(486,896305396087570564),(487,950348591616016516),(488,124804368744580),(493,8265109703064537825376),(496,11953940561512800755716),(499,1080990367828877417),(503,1031444175731146949),(504,84628054238687739957616648),(505,8707894651364685815941),(506,1026937276964864197),(507,954875284611965060),(508,1026932878649892996),(509,1026937276696404100),(510,1026937276964839556),(512,12886278269),(515,70125667454436772343324808),(516,20942606168314005704460260651860771315353106496140143480602628),(517,136352394838070),(518,136902150586440),(519,12027664488512367419398),(520,12027736546106405347334),(526,609136625549358438072846942343),(528,8191327264457945718919),(529,123158188253309),(531,963883583378350214),(532,1035941177416278150),(533,1035945575865442438),(540,8043748802220925706402),(541,99438502590357785602179142),(547,42041724001884632882673640584720548002),(551,8892393620597372477615),(561,8449568167941815607444),(562,12544673243026466422804),(564,923326993851793540),(566,932334193106534532),(568,986377388634980484),(569,119860593524899),(571,126034354072504369630814285),(572,138551350992993),(576,9887945740058032709636),(577,68626385329632782282434230964862771225),(582,136904700829793),(584,138554371768461),(586,59489605733910268203474826212166672452),(587,1085497268139319472),(593,8191322758108935544991),(598,138554371768492),(604,84628054328779523714351121),(605,76473450452716846520475810),(606,14362288214),(608,2150098844510337046311130433110020),(614,68010121084113462272213138),(616,70125999554385140944257157),(621,76472860093842898354847876),(637,9335183037310023884969),(640,1139547610426318920),(641,1531272257522401300),(645,11363577191111229612061),(648,123708011634809),(649,138546787311701),(651,139103590449315),(653,13872496543862660702281),(654,693273021577825671729526317081),(655,2576153248049226785699225850290196),(656,12617996333166656798742),(659,16107503713),(660,136902150684724),(662,1121528813736173783),(663,9335137996364336988305),(664,810733705035423879),(666,999917878962077846),(669,1013428127551529110),(672,1134975281657454645),(673,1135044010395557953),(674,35062058885116633718898708),(676,1139523968308584512),(677,69823657410009289765150852),(683,10330613570575056158737),(688,332153477494243710764112797055557597061252),(701,8302016732800520552512),(706,963857185367072791),(708,76171219038349435975893189),(709,8043730788922128744582),(712,8194856086002234362810171000070164),(713,131951596412952),(716,4888630234908171157741309091389609),(718,125908377215139),(722,8302007728900068868255),(739,1008928926306238620),(742,2352920464969080453205648971374612),(743,119688342092277903713206338),(744,11363577191111095369757),(746,314463369556499307610327195673),(749,8449568166842304110745),(764,2352969983477604496554597858672669),(770,7261711771709979369254528056352851),(774,139103657705574),(776,15436906723),(778,11275305047),(779,6896306497859711949325325142630420),(783,1013428127954034847),(784,113643491687322915667615769),(786,76473819441644814976229502),(790,1062977070777794724),(793,30225580658762184805892100),(795,954862087518232597),(796,9187577559522687508681),(797,6896781871367863517011579477663764),(799,1139547611097522392),(800,968374535333118078),(801,102762421305909870531616793),(802,1135044011401936961),(803,8892375605649576943782),(804,139103322095700),(806,138555176222816),(807,9297807599670575439881),(809,11400231966485950660616),(810,1135044002879111233),(812,16711491636),(818,8892393620598513016977),(822,2292169803339871679418341884330001),(825,1040457422299799716),(844,1008889887938060312),(845,106691983621979625763545117),(847,2353014556271264705351282738774036),(848,136904700600385),(849,1121531563320451273),(850,8560262142083443769477),(851,136904700829761),(854,881448370989392170525762625604),(855,307042983687519092713074475045),(863,139102516789344),(864,1135039063399170220),(865,1135037413527748780),(870,1013430327178821792),(872,11363739315200122454036),(877,131957436235950),(878,131957436039342),(879,131407076245678),(884,8892402627796626940069),(888,1396180210076278806),(890,8681893885409724608926462415396886),(891,1080950780511363102),(894,76473745609631424755228819),(895,136900540088374),(897,1085493418036633776),(901,129359564235807841105625138),(902,2454463747326773845719058007400470),(903,13909241395077011767321),(906,1135030815518523513),(913,1121501871673442328),(918,6896306499370463381959342223949830),(919,14647043593583743614985),(920,6510272577),(925,107598382910852910686052425),(936,138551418126390),(938,139101174472756),(944,85770296565788),(953,626467786025512740781800366233),(959,1121514519011033236),(960,72846340934460286181122217),(962,9187550532427432140998),(964,139102516789416),(966,9076811514592278274183),(969,9335137994715203707037),(970,131954281275517),(977,1040455223679312073),(981,5132046388157991857502107972534434),(984,38386641791581349694816287),(996,99136381775375726545518600),(1005,11363577191111498047513),(1008,138555176222784),(1009,26297272838395678129823769),(1010,1769950938648330244),(1011,1787965337157812228),(1012,9187541525778134745284),(1013,1751958533056086060),(1014,1823994134176776196),(1015,76473450461726245268234402),(1016,299617156656059776273589116966),(1017,255943102040721190674989997687008873226431879442743318),(1018,217903744076384856869003640854),(1019,3547445),(1020,512564606734553706001419346056),(1021,1139530566788038782),(1024,38386641791573103357632543),(1025,1026926276680384609),(1026,4990042282926540199340384313737415),(1027,131956026753228),(1031,3514649),(1032,3547417),(1036,3416349),(1038,3514653),(1039,3547421),(1040,3514655),(1042,1135039062526099577),(1043,609140554521360683072675758280),(1044,1139537714687090857),(1046,3186983),(1048,1121518367436087494),(1049,14499438108649850052614),(1050,8597223186422148497492),(1051,623994626140779625236309573831),(1052,58337607564905673344139280),(1053,1783483730447679532),(1054,1139547059462455416),(1055,1819512527466643500),(1056,3088693),(1057,126035018231867610875183154),(1059,2531609),(1060,3449141),(1061,8892344075504449691793),(1063,1026930671908069381),(1064,9150539907249797234761),(1066,3449143),(1069,3547447),(1070,130568490055422470280331314),(1071,123156577640569),(1072,72846340893922941464002696),(1073,13872496543862660702233),(1074,130302598029444),(1075,139103321096220),(1076,9335137994716411928752),(1077,71938724074897649618436255),(1080,1026900988382969956),(1081,136904701681880),(1082,8892362086054467592393),(1084,3481929),(1085,1139534415144861780),(1086,900800198816596040),(1087,1013428127551529120),(1088,954843394345042004),(1089,864771401797632064),(1091,15033761913),(1092,3449173),(1094,693306874489548260895185092628),(1096,116554742792257),(1098,84629271867924987003453448),(1099,3514711),(1102,1134987379439861884),(1105,3514721),(1106,80273342496894),(1108,8302007728897250295965),(1109,534855084371945943980223701127),(1110,14905446626656480772125),(1111,3481957),(1112,2924825),(1113,257522057164172478927826354196),(1114,3383655),(1116,3481959),(1117,9076798003793396162710),(1118,70125667467949770584432773),(1119,4706086068968265568331064403099785),(1120,8523395679932775022793),(1122,963850593599782998),(1123,2454463747326441646688199405412374),(1124,819735405523927094),(1125,124826092412252981700476978),(1126,1035908187637710950),(1127,684627416702812184),(1128,1008886589873487968),(1129,12953510009),(1132,13872496536165005320245),(1136,71939646596775861007605961),(1137,84931503408416281153953814),(1138,9187518998432538239112),(1139,1117012568181407864),(1140,15827828880634030923796),(1142,3383679),(1143,7637681711578803675270),(1145,1139534414608859200),(1150,5756032705080064180249),(1151,299617156656046248980019052552),(1153,257522056610770156716539805716),(1154,1026935627428962436),(1156,9187491976835109216406),(1157,299617156656046248980019068948),(1163,32040297616812779986280454),(1170,1139543212245352635),(1173,8412719718539650654308),(1176,9224493560170953719986),(1177,136347495833665),(1185,84628054328774026156212231),(1190,5829873772402676318229),(1191,9150287705672744869909),(1192,702645113209921557),(1194,2454463750954141532807764686045201),(1197,76473450452711899523522708),(1198,299617156656059775173943246868),(1199,8855337961076086874140),(1204,16711999540),(1209,711649014467035166),(1211,1134990677504434200),(1212,139103255052384),(1214,93996011761017758568054792),(1215,1040445326731427912),(1225,3579051193653321211912),(1227,8449626716386238996644),(1228,684594977820909592),(1229,99135754568056224505602065),(1231,462830544345350766277167698485753610969108),(1233,72846082639502610793832584),(1234,9003056068993060839629),(1235,1022570210552941657016003649558),(1236,126033763704625420093005844),(1238,11363649242107861958661),(1240,136904701550793),(1241,136904700829809),(1242,8264843990133075779605),(1244,954873083440439365),(1245,8191210140077751648279),(1246,131956496515229),(1247,11437553318590417379350),(1248,8560320698774204096645),(1249,1103503968993730758),(1250,1139516265283977244),(1251,8486403093895547002934),(1252,8892393615649570152624),(1254,136905305366640),(1255,138552828133500),(1256,76473745654667421163258044),(1258,16711688244),(1262,1026930674659663941),(1270,9297969744653746610197),(1275,1121531562515169481),(1276,76473745654668521815834824),(1277,70126147096801536703266948),(1278,16913006713),(1279,136897519943767),(1280,954873078675611673),(1281,136902621012040),(1282,596757225119624645330263621791),(1283,8301899612812734611484),(1284,309511608144956658305802051592),(1285,1121523861839069268),(1286,1139528367697559616),(1287,1135012667737251904),(1288,9187455935386055524416),(1289,981900731069595794),(1290,1135044009858662472),(1292,72846340934460285912645768),(1293,139104932774081),(1299,837769598330101893),(1306,83571273310232),(1314,616567892747019529492562018504),(1319,12618036865012607426579),(1320,1026930674659958889),(1321,138548666638360),(1322,1080989268317249641),(1323,7932955736241568268438),(1335,1116972980930379896),(1337,9298185943824139755625),(1344,981897982156251268),(1356,1013423178742210624),(1373,139102516133916),(1380,869283245211238428),(1385,1135039062526460025),(1391,11275313273),(1404,2454458795566506023752210066104342),(1406,3416421),(1407,70126220933327874010955926),(1408,11363577188362450542617),(1409,3383639),(1410,8264843959344669401113),(1411,3383607),(1412,2547993),(1413,2393542229418190921537392270819348),(1414,2393542236369772647757286555721750),(1416,287233222164179615407499583508),(1417,8376949633909195156103540164993028),(1419,12617996333166656643094),(1420,11437512784544503603222),(1421,9150485859658302169097),(1422,1139533865322020892),(1423,73751411787513494880026761),(1426,73752444949314405024301189),(1427,7969952822025367494789),(1430,255041944922882352690147565590),(1431,10268639296),(1432,1035937873914699881),(1433,8744711522236567945300),(1435,9297884160865784561694),(1436,10268180532),(1437,869299742987010207),(1438,108203214782563847118823494),(1439,11363739317949035880468),(1440,819741999438700567),(1442,9150310206077084893214),(1443,2531613),(1445,11474271148208413655060),(1448,1139543212379906212),(1450,1139547611433074904),(1451,1121531562716569813),(1452,136349710483510),(1453,1121530463137759433),(1454,977365238222078024),(1455,2548021),(1456,981897982156275784),(1457,3416405),(1458,73753182891143743537709225),(1459,105563384447030),(1460,76473450452703651844030626),(1462,8523368657784919367830),(1463,8053587992),(1464,2352969988615760613352108355387404),(1466,136905304703000),(1468,16644964449),(1472,7084369445413185912855),(1474,106389051204313616998465563),(1475,103366404595866019775832071),(1476,1335320),(1477,11363577185613537116185),(1478,16980295848),(1483,1121530463204942039),(1484,3416373),(1485,10367615137968720093204),(1486,10367592619970448998420),(1487,2793781),(1488,217903139613466041255649902612),(1489,9335137995816192082120),(1490,2454389457624683023001919437324308),(1491,2109620692289638961272484285153300),(1492,84628054328759732505067537),(1493,3514709),(1495,3088725),(1496,80273342496881),(1498,9335137999664684245200),(1499,9334921792243591536797),(1500,1139543212245672124),(1501,102762974708232081482604564),(1502,123155570950240),(1503,131407076188334),(1506,126450683093057),(1507,9335137996364538290345),(1508,36572293687334791498874900),(1509,11437553318590417354790),(1510,1008912430745255990),(1511,37783433354946639397535773),(1513,117658012811350),(1514,12886278241),(1515,586853704731496090487578239174),(1516,8560320698775009566884),(1517,7822320290747717984280),(1518,314463369482712331315556114457),(1521,968361341193584766),(1522,1013402285940146206),(1524,623995533130310267332200071364),(1526,123153423269953),(1527,28412966877248818111520788),(1528,38386641791581349694840863),(1529,16107962433),(1530,11437512784544503603238),(1531,11437553318590417379366),(1534,123709353345052),(1536,12544182333624451244061),(1537,8412616123095850721344),(1538,1121531562716602584),(1539,136902151159862),(1540,136901411995702),(1541,100062068219958),(1542,136903560536150),(1543,136903559659584),(1544,869291495843684413),(1546,126034243319974085320417305),(1547,136904768676053),(1549,76171219038349435975893196),(1550,9002984003701568995476),(1551,100067437764742),(1552,232759326963785807757710770198),(1554,292180448775620523464566497305),(1555,123158188204128),(1556,3514697),(1558,93696436884977388666396697),(1559,623994323909329222978881552548),(1561,12885925985),(1563,15348087403687419478024),(1564,5132046386948807711423298992128176),(1565,84628054238689389224984581),(1571,16913399929),(1572,138546787393601),(1574,2695449),(1576,314466089676622037763198541849),(1577,1878049428829929492),(1578,287228688618555550912372457492),(1579,756683907134595081),(1580,3407836040852536593947663970598937),(1582,103367843513964111937658905),(1583,10367592635365759533076),(1585,125359358943332),(1586,569520428339955512702639071392),(1587,1040437078246555702),(1588,9076811516241478590662),(1589,126034501659974902866935813),(1590,1085498367650930864),(1591,69823731201487537983512728),(1593,1026940575633997924),(1594,6715317487940734992405),(1595,93091900341310668878880793),(1596,1121523316177813670),(1598,9076811514592278274246),(1599,972895730301067411),(1601,292188911588502819581324345364),(1602,287228385649131817761157406740),(1603,76473450488728050682052767),(1605,131956428709984),(1607,131951596871704),(1608,8892344072205848141984),(1609,6896281739058520399835554216198148),(1610,9076811516241478590614),(1611,74357830281905344559308966),(1612,1139548160853319868),(1613,8855401035659521876039),(1614,1135023662853726292),(1616,812122821762932697843544301585),(1617,8892402626148500578480),(1620,100063947726902),(1621,8892402627797768069296),(1622,8560262142083443753095),(1624,103367511432038939214684179),(1625,1139544861982556283),(1629,1139516821281816738),(1630,841892318282209901978952572948),(1631,16107118657),(1636,1117009262330716185),(1637,12544222866020157857817),(1638,26599504284276740992450580),(1639,26599504284276740992434184),(1642,14647012062339038109700),(1644,11437512784544503373843),(1645,12544182333621431074821),(1646,869299739899117598),(1647,2352977417162469306897847113949204),(1648,13872523567109692391477),(1649,65289669037080275546341511),(1650,9150589481488032718968),(1651,981897982156210240),(1652,119860593524862),(1653,103366958002694580072947734),(1657,138555109081201),(1659,10330793692020162609172),(1660,9150553421901131186296),(1661,12214804599),(1664,138555109081185),(1667,84628386424209449414762518),(1669,107598678076773038438522948),(1670,5132046386947922168615372374401169),(1671,8781695141208057897161),(1672,72846340826363998915141768),(1673,108312969494662),(1674,138546787590241),(1675,16912425057),(1676,1040449725718405270),(1677,287228385538451353318900047892),(1678,999917878962077719),(1679,136904231624800),(1681,72845418376549429549342860),(1682,8892371093253319286929),(1685,12544308437712955416644),(1686,614083549412826601206813065336),(1687,8892199942722308792465),(1688,1040453574143418569),(1691,136904230830134),(1692,9150670547930928717944),(1693,604183655912936430039030988932),(1694,123153691910240),(1695,999917878961578119),(1696,8412697195593711812805),(1698,8228216242957416915008),(1700,11474018942780788867080),(1701,1085473625552068770),(1702,131956429291616),(1704,126034796825896133218549828),(1708,574473094970082794893887996036),(1709,609136625549358428175966994566),(1710,574473094970082798742581878982),(1711,1121519463859748928),(1714,70125999540869394259697826),(1716,72845455265533977341075596),(1718,1117002665260949529),(1719,93696104744499372198453273),(1720,1067478469435760772),(1722,3456759802610970293228846808983953707041439748),(1723,12544240882069075599365),(1724,8892375592454497632431),(1725,40546017948455235769150623125876261015),(1726,139102583947432),(1727,8302007724501753921695),(1728,16912810097),(1729,136904230830144),(1730,138549740429425),(1731,9187451443338951557268),(1732,131952670662777),(1733,1121528263644356704),(1735,11275280449),(1736,11275313217),(1737,40047699456617305820200589024550240432),(1738,1139534415212847257),(1739,16107700392),(1740,138549740429433),(1744,131952670662753),(1745,1080990367829262441),(1747,108203214796074095909396553),(1748,12544321962255732875284),(1749,1035937876733272169),(1750,812120101421584147896101642248),(1752,8855473093258928529472),(1755,8892344072205310886047),(1756,103366958002694579468787734),(1757,1121526065091354820),(1758,12544240880419002884121),(1760,1121527164602982497),(1761,10810269458237556883522),(1763,702630816807034901),(1765,8892393620598513279152),(1766,12544240882069075992596),(1767,12544240887016878317588),(1768,9187564039927510933664),(1770,2576128490155799620174094440783916),(1771,3088695),(1773,981901280825409620),(1775,30830043577577798159613956),(1776,3579051193653321211926),(1777,604186074354943536044875022504),(1778,11363757332347545362452),(1781,299608087904474107049022824473),(1782,1085487370991116421),(1786,37782178872765186451062813),(1787,981897982155882520),(1789,1013429776953188487),(1790,623994622598536329341751165000),(1791,13872496543862660726837),(1792,9187519006128649609381),(1793,609138438975003871658447847592),(1794,68009715161149554038136982),(1795,11437553313092724842521),(1796,76171440408285519812329668),(1797,8486529194685113376822),(1798,2793783),(1799,123160269275294),(1800,93091568137790504300855325),(1801,616566985794377865346520776836),(1802,8449581680390569533588),(1803,1080981566836621377),(1804,20106967047813607907172984244184227860),(1805,136905774579814),(1806,217903139281424636382328029201),(1808,9076770979996205965462),(1810,2474746160557239841457292339200020),(1811,93696104730988573517668377),(1812,900803496478711893),(1813,1121530463204991192),(1815,1008926177124515936),(1816,117655328178241),(1817,1121530463808970968),(1818,139102583947348),(1819,139102583783488),(1822,2454463750953809558968432324689940),(1823,1080980467325280340),(1824,999917878961954963),(1825,76473450466229844895604905),(1826,93091900179186579986096153),(1827,2393557084698662332589892580884502),(1828,1121530463204868311),(1829,1139547610493419735),(1830,9187586568371679453385),(1831,9335137996365948010660),(1833,1121523315305422983),(1834,7822320286348798533641),(1835,16980295843),(1839,9076811512392852299977),(1840,626471413061271037147977580700),(1841,4300366067002634613973448747712537),(1842,8892393620597372362921),(1843,139103321784404),(1845,9335034403677772824780),(1846,954873083440341017),(1847,1117009261793714201),(1848,15436030071),(1849,102762974708232082422145049),(1851,1031442526463664276),(1852,71939609662750368669941926),(1853,9335137996365679403184),(1855,569488991914637386073833357332),(1857,954848886466486293),(1858,1117016416471720056),(1859,1117002664724045849),(1860,38219605135926171600515435189095514137),(1861,1121528812796551337),(1863,103367511432038389324652566),(1866,8892393607403165769904),(1868,131957302001805),(1870,1022421581635739802),(1871,11437373172956055117849),(1872,103367843446410118131081241),(1877,1076479072627450006),(1878,1139534414608957608),(1882,1035941177416278183),(1886,1139534414205222940),(1889,9335137994714801275044),(1890,9334921800490532733085),(1891,12953509940),(1893,8486484173537817460935),(1894,8892393620597372477639),(1895,131953610137654),(1897,9003096605238333579460),(1898,626467786025566774630070681732),(1899,574473699433001609407595872390),(1900,9003051565391419875365),(1901,1135026966690889852),(1902,1013429776953188478),(1903,1035947774888738918),(1904,76472860093845647872565441),(1905,6715326495144419672197),(1906,42041399441233758642840394191246385298),(1907,8892393616748611764393),(1908,9003096601389706879145),(1910,10268688448),(1912,1135043454063018081),(1914,1116962534630105175),(1915,119860593524904),(1916,13023797679537543913477),(1918,15975731594894980325401),(1919,9335061420876953264224),(1920,1008911878036856928),(1921,8264952076524132671509),(1923,56497869158021764018586198781859143700),(1924,9335137996365947764900),(1925,68009752068149049088393352),(1926,462830544345350766277167698487401334906900),(1927,107598678058758090038738980),(1928,999917878962077875),(1929,810733705034899477),(1930,9150670551779219054712),(1932,1085469776657326242),(1933,596747854320938922644857962632),(1934,609133602681357510002217107588),(1935,10939760727),(1936,7121262956101197283358),(1938,657599221734514753),(1939,12282175552),(1940,76471679389618445088997536),(1942,12953042998),(1946,1139528367697477686),(1947,31133049971391630902992921),(1948,954868682642432084),(1949,8892402623947866505385),(1950,123155570753600),(1952,1139534415414280360),(1954,954868682642661460),(1957,762659319474357768217977626628),(1959,16107700321),(1960,1080963974650863670),(1969,102266125434927),(1972,8597119579990615269518),(1976,1116998269227999352),(1979,1116998269227958385),(1980,12544308436063486115859),(1982,136347495702593),(1984,136347831435329),(1985,136352327770232),(1986,1135039060915511368),(1987,1135039062526124128),(1989,138549404885113),(1991,1112516666678870180),(1992,123153691705409),(1993,12581062299975925776413),(1995,9150242659781672165473),(1997,15975344274331910160431),(1998,8302007728900270465183),(2000,1135043454063018049),(2001,8523413693780588830886),(2002,123709354000547),(2004,626461740326296295194405707876),(2006,136347764326487),(2007,12952993816),(2010,9187550532977523581025),(2011,900825487114215496),(2013,8892393620597171101872),(2015,1032477054859785773840901513245),(2017,8855450585157538005193),(2019,136900540088344),(2020,136902083084342),(2021,26599578147832373451333657),(2022,16107151425),(2024,131954281259072),(2025,126456051982423),(2026,105561505800256),(2028,1139547060267057180),(2031,1139547060267761784),(2032,4706086069875033720009534223843460),(2042,139103322095784),(2050,136902083084340),(2052,11400484168065083408392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2712254 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e64bd8c511471 0x3d3a0c5cb630e59 0x289c4984219863a 0x378c35d879f05e2) (w 0x1b7406e82410a56 0xb3401a82e50ed6 0x1404216874112d2 0x19c430780c50ada)) (q (w 0x27e206ecdc10432 0x3142b68501085a 0x86406e8d8a8433 0x201a06ec0c50ae6) (w 0x12246dd41e183c2 0x1dac06e81e10d76 0x25a4166803505ca 0x15b4280842d0e82))) (q (q (w 0x864338860f018a 0x1dac36e8e0281bb 0x19c4307803505ca 0x1f1451e41e18496) (w 0x1b746e08abd048b 0xc74125857300d2 0x31410c80dd03c2 0x2fdc706850681bb)) (q (w 0x2a4451e80df0e7e 0x7cc06783d31e9e 0xd427284f90672 0x31e410080690a7e) (w 0x192c1a08211063a 0xd1409e857318de 0x10b4338860f0ed6 0xb342b682190a02)))) (q (q (q (w 0x78606280dd12d2 0x37c31b81b71ca9 0x65c40781470296 0x4d4177819110b2) (w 0x24c429e833f0202 0x1e440f083470dfa 0x12bc3b182510422 0x80414583410956)) (q (w 0x31e432580690d7a 0x3742338c6f148a 0x183c33883670432 0xb3409e82e50ed6) (w 0xd1401a89690572 0x1404216853f0e82 0x376062856d0ae6 0x15cc2b687c31521))) (q (q (w 0x3142b68a9b018a 0x282c18e8f3883c3 0x15b42b98a9100fe 0x7860f08677018a) (w 0x34ba0f9c31d13c1 0x14bc1a58e61190e 0x315c3fb82b31602 0x25d44ca8993111e)) (q (w 0x5b406f83d71b9e 0x8660d58bdd13ce 0x24ac5db80550a79 0x31bc32386d31f6a) (w 0x26242e285b118e6 0xd4172876b12ce 0x15b42b98345027a 0xc7433b80dd018a))))) (q (q (q (q (w 0x24040d88cce80ab 0x171477b8d2518ae 0xf5c4ba89530b62 0xd410c8c5100aa) (w 0x15cc280853f0e82 0x37c06e80c50ada 0x19dc4b4834503c2 0x15cc18e89e5063a)) (q (w 0x6bc70e4055818a 0x86629f8d251226 0x16c410c85c51c5d 0x43c1388bca8433) (w 0x3efc5868853020a 0x261c10c89650352 0x18d451e8383184a 0x37c3b1853f0572))) (q (q (w 0x2ac11c42198e7e 0x351467381e709ee 0x3494158852f05ae 0x223c3e389070fee) (w 0x332c080805d00ce 0x37c15c8de11326 0xf5c10c86770e7e 0x4f416682e50646)) (q (w 0x3142b981e100aa 0xd41a289690a02 0x1b4c1e440ab8ed6 0x1dac6a28ce718de) (w 0x15b42b98345027a 0x203c2ab42718cee 0x80448382ef10b2 0x9c43238d250202)))) (q (q (q (w 0x25642d885c519ce 0x19dc06285010572 0x2ac1a28969006a 0xf5c10c87c70272) (w 0x15b42b985010a7e 0x1540f08763018a 0x2ae1a28969006a 0x15405588031569)) (q (w 0x15606e80c50ae6 0x19461d88471359 0x3764818ba08157 0xc746d0413983d6) (w 0x5220f0c0551e9e 0x91210cc859101e 0x78455e89e5063a 0x156062857300aa))) (q (q (w 0x1a2062ceff12c9 0x36c055405580aa 0x1d0415a89e08157 0x19fc19141e180aa) (w 0x4f401a82e51c56 0x1d044b482cd068a 0x16fc403424580aa 0x1f0c03442718b5a)) (q (w 0xc7431f89ef056b 0x2792165c24500aa 0x784122831d0b6a 0x273452341e18596) (w 0xcfe62f888c85e3 0x139429a81011cda 0x99420f85e90686 0x1cfc06f84ff100e)))))) (q (q (q (q (q (w 0x7142d243418b52 0x27942dc8340868f 0xd144b4831d1436 0xb2c0f080550c7e) (w 0x1d0402a8b5b048a 0x15461989ce80ab 0xc747298d5a83c3 0x19f43b5803505ca)) (q (w 0x1c1fe841c848b 0xd0611186508597 0x2d6c3a282cb1ab6 0x1dac01a82e510e6) (w 0x1eec51e43c98cfa 0x78602a89cf03c2 0x2db429985ef0269 0x24006806903c2))) (q (q (w 0x128412283c91ab2 0xd417287851aba 0xb2c3898345027a 0x19f44398b5b0e8a) (w 0x108c03441e18ed6 0xb2e02a89cf048b 0x52413b8041122d 0x226442d88111632)) (q (w 0x14943fa835b06a2 0x37c27385470fc6 0x2ae454887690226 0xb2a1e4c2b91546) (w 0xc741d2441d8752 0x5fc20e8a39074b 0x273c1e482e50a9a 0x25a41ff841900aa)))) (q (q (q (w 0x107631a8035068a 0x1f4c2ac83a51475 0x273c1e4841d151e 0x1d140f083ff0832) (w 0x25a4172863516b6 0x78602a8345006a 0x7860f0871116b5 0xb2c7d1822311c9)) (q (w 0x2d6c165c7110e8a 0xd4172832303c2 0x25a41668345027a 0xc7402a89f2874b) (w 0x7821d2c3a5083b 0x7865ad831d0596 0x2792165c077080d 0x1f3c206440783c2))) (q (q (w 0x101c1d2842d084b 0xb3401a82e50646 0xd1409e81e112d2 0x154353810883c3) (w 0x2c1c0cd84828647 0xae43f18b01108a 0x2c0c3f9419b8a8e 0x320c447888510b6)) (q (w 0x151c3b481130a0a 0x28e451d80df09ce 0x1dac5ad87110646 0x19f41a280350572) (w 0x1540f081090e72 0x2d6a191c9b112d2 0xd0402643a58e8a 0xe946ac8b5b0e22))))) (q (q (q (q (w 0x106443987a309a2 0xd4172876b0646 0x26f2026c1e10cfa 0xc8e216840d0dc2) (w 0xd064f087e313c5 0x4244b4834506ba 0xffc4d8815500aa 0xd41728e531ab6)) (q (w 0x2d6c388876b063a 0x254c33e81e1009a 0x1c446ad84150646 0x13418e8b5b1ca6) (w 0xd4172876b03c2 0x1e6468d404d8cfa 0x21bc42988331086 0xcf4208860905da))) (q (q (w 0x148c1ff84990ca2 0xc3b586350a4a 0x14fc33e82b905ca 0x1540268a150e72) (w 0x1da41008969085a 0x55601a83450226 0x37940f48351122d 0x9dc417883305ae)) (q (w 0x216c3fb8e9f01d2 0xc31a81551132 0x285439c82b905ca 0x25a42168055009a) (w 0xd41a281130ed2 0x18d424683c883c3 0x15dc2c08587068a 0x10b402a804d142a)))) (q (q (q (w 0x2a5a191c03512d2 0x5540f08893065a 0xb943b483230092 0x16044b482cd006a) (w 0x109451d4155809a 0x15dc2c38aa30fa6 0x10b402a804d142a 0x2d8c39c8e7283c3)) (q (w 0x2a442e980688647 0xbbc61088530646 0x7843b4811302aa 0xd1401a89690572) (w 0x28542c085870a7e 0x5562168055009a 0x139c191c48d1521 0x16042c3815503c2))) (q (q (w 0x10b402a804d142a 0x16042c3832282ab 0x10b402a804d142a 0x66c1ab8d5e8647) (w 0x5fc4f28ab50c1e 0xd1401a876b0646 0x28542c3853f0cfa 0x25a42168055009a)) (q (w 0x28da026c1e102aa 0x1f4c12e8067081a 0x1ff419a879d0f9e 0x740028287102a) (w 0x5cc0858105021e 0x23ac0a6814702ee 0x21343fb880f103a 0xc39c83a106ba))))))) (q (q (q (q (q (q (w 0x13401a82b905ca 0xd140d5896901ae 0x17ec2e7806882ab 0x19421983d519aa) (w 0x228c0a681470a06 0xb94001880f1756 0x1345458345006a 0x292a0cdc05515ca)) (q (w 0x66c42685d1083a 0x6ac5008155153e 0x13402a80350572 0x66e4b4834501ae) (w 0x2c42d283431bb5 0x2a3c4c1890f0ae6 0x2fd2058ca391522 0x58411e83330412))) (q (q (w 0x204c417825d02ea 0x213c66a87e50ffe 0xf4c5e786a91b76 0x140c37d870109d2) (w 0x65c0d480b11bea 0x4040858105021e 0x18d45048149029a 0x13417280030ed6)) (q (w 0x2114583835d01ae 0x21345d5881d101e 0x1540cd864d0742 0xd1401a89690572) (w 0xccc6ef8bf48163 0x5cc4098161047a 0x42c087813f19aa 0xd7406b82e50006)))) (q (q (q (w 0x213440e8845160e 0x2c6209fc2b90742 0x8c09f82ef075e 0x140c37d84e909d6) (w 0xb9400186351bea 0x2eac4228b0701ae 0x25a415c83a1109a 0x28e209fc345006a)) (q (w 0x4fc4f0831d0d4e 0x1540cd864d0162 0x4fe4df80688163 0x25a4736831d1472) (w 0xd140a1804d006a 0xc7409f8a3682eb 0xe844228b07009a 0xd1401a89690572))) (q (q (w 0x5d42ae813f93be 0x2114583804d0286 0x1540cd864d0742 0xd1401a89690572) (w 0x13409f41438162 0xf843558bce827f 0x21b4543847f066a 0xa1c71985091026)) (q (w 0x6c38984e519aa 0x5dc2f5854b1212 0x43c0a0898102e6 0x4fc080810b020a) (w 0x157453d8a7d1356 0x35c02682e50006 0x2eac40e835d0e72 0x66c32683a1109a))))) (q (q (q (q (w 0xd44b482b900aa 0x4fe058853f068a 0x1c4c71989b31535 0x40408589831212) (w 0x28e20a0c035068a 0x5140d4817583e6 0x4fc5488a8f0282 0x203c058853f0286)) (q (w 0x66c32683a1109a 0x35c02a80350572 0x3502058c969068a 0x35ec2d385b307de) (w 0x1343b58c69192a 0x9943a28e330186 0x381c37b40c389e2 0xd406185eb00d2))) (q (q (w 0x1d147198969068a 0x30c3db8aac8187 0xae41d08845160e 0x38cc4b48345006a) (w 0x30e03480b10e8a 0x19344f2831d0489 0x15432680c300aa 0x15fc2b68aa28187)) (q (w 0x552061c0b10186 0xd1453d8ab10ac6 0x4fe061804d00aa 0x123415a8e3315dd) (w 0x1d14061813f0ada 0x292a058c0550162 0x27cc18e80550d42 0x4fe24680550187)))) (q (q (q (w 0xcfa0a0c04d1405 0x9940a1c34309ca 0x3bdc2f4841f1a3a 0x37c02685ab0b76) (w 0x15cc1a2855d12d2 0x193439c89e512a6 0xc744b4814100aa 0x5562db81f28283)) (q (w 0x1d1471989b312d5 0x347c2b9815512c2 0x50602a864d0282 0x2a620aac6a712b1) (w 0x38cc38982650f76 0x19343ca81550ae6 0x556034814100aa 0x55402a82450c99))) (q (q (w 0x2c6058813f0282 0x1a9c51d413f981a 0x1540588ab1027e 0x51c4238de48163) (w 0x35c80483a0827f 0x5560cc813e8283 0x1544d982b50c99 0x154061864c8337)) (q (w 0x19dc33f89ee8187 0x1ee406141e18336 0x52409d85248413 0x1c2c40888931756) (w 0x37c273885d1086 0x2ae433b8b57152e 0xae43b5869d15ba 0x66c01a81130ed2)))))) (q (q (q (q (q (w 0x15444b480c30e72 0x33a09dc3450162 0x124404b84271c02 0x2dc05a86d30062) (w 0xac426f86ed0dde 0x1541a289e11caa 0x2d5c0588519009a 0x245a02ac05d0ed6)) (q (w 0x2c041c4838d06b6 0x21644268e9f05de 0x1840cb805511d2 0xae431a8149028e) (w 0x1ce401a81130ed2 0xd14058855112d2 0x30c3c382090276 0x37c3dd817480ab))) (q (q (w 0x1a41a2896900aa 0x1563b58b570186 0x3a3c5c385dd03ad 0x5d406f84e706d6) (w 0x2d8c5838b03185a 0x2d5c02a880b1012 0x44c3b489690c6a 0x4ec1a28551006a)) (q (w 0x30c03487870412 0x108a02ac0b10ed6 0x82402a80979a3e 0x1e5202ac0c300d2) (w 0x1544f780b7863a 0x78403480c30336 0x33e2068fb680ab 0x30c0cd804d00aa)))) (q (q (q (w 0x151c3d8405580d2 0x25ea09dc98114f2 0x23a43d88859185a 0x3d142a882b901be) (w 0x4ec0f981758e72 0x1dac5ab82b9009a 0x2c4061806900aa 0x66e01a834512d2)) (q (w 0x66c3d8831d12e9 0x2d5c09d855102ea 0x2c402682b90ed6 0x1a44b48035068a) (w 0x25a01ac0550186 0xd406180690f72 0x151c7e5403583c2 0x1562da864c809b))) (q (q (w 0xc743db8fcd1499 0x3f3452340698212 0x1a6084831d00d2 0x2aca04bcb011f8d) (w 0x35bc02689910bd6 0x1d9c04b8b5f0572 0x28da04bc03515b6 0x2ab2058c31d020e)) (q (w 0x1db403f8a3b1c62 0x1a5418e85870f06 0x1a603487410162 0x16d40ea85ff009d) (w 0x1d0472587830e32 0x30e2c38691006a 0x28ea083c2131471 0x4ee50b892f0fc6))))) (q (q (q (q (w 0x25e51880971295 0xd2c083813b0f76 0xc843138f1b0692 0xc5c06380c30212) (w 0x1e0c38e8717172e 0xffc3488a190022 0xe8c03889a300b2 0x1b8420685870616)) (q (w 0x89c315410780d2 0x179c2d181070dde 0x1c6426c83fd0026 0x1c450c80070f06) (w 0x41e03486910b0e 0x16243778285177d 0x268c08383e50916 0x1a4401a80711432))) (q (q (w 0x1a406184d90b0e 0xc2c1908096820f 0x42418b80c706ae 0x84c3dd80690186) (w 0x25e03480c30212 0x24bc51d8bef1471 0x3240658097142e 0x5c2f385a3026e)) (q (w 0x1b7c24582490796 0x1a941198f3b1b96 0x41c1d389a308a6 0x103419085cb006a) (w 0x2e5c18584d90dc2 0x1a443c1871d0e36 0x328a064c58700d2 0x12ac6ae89a30466)))) (q (q (q (w 0x32e26c8467094a 0x114c35287811501 0x3240cb804f0d9a 0x32c26c8035172e) (w 0x32603486910b0e 0xd7c2398439009d 0x32c26c86cd0f02 0x9043618dca809f)) (q (w 0x306c5df8107850a 0x381a09bc4d91aba 0x28e450380df12fa 0x25c50b8a4d125e) (w 0x1742f581d302da 0x122c78d82a30596 0x9241258dcb03fe 0x2efc142828b0482))) (q (q (w 0xc5c063830b0642 0x4dc45e804f032e 0x103406180c90e86 0x161c34880350dc2) (w 0x2862027c06909b2 0x136437685890466 0xa140278d92812f 0x3243a180970dbe)) (q (w 0x161c34880350196 0x13e03480c309b2 0x78c04b81070dbd 0xe9c25285b300e2) (w 0x30c0278c17073e 0x1a434880350b0e 0x25e3dd8054809f 0x28dc54680c38bee)))))))) (q (q (q (q (q (q (q (w 0x1a4370840d009e 0x392c3dd81588193 0x2874063804d14f6 0x2a34348830b062e) (w 0x103451b8321126a 0x32453c80690dc2 0x10c2a140cb809e 0x29e4065857314f6)) (q (w 0x13c5468a370192 0x13e03486e1081a 0x10c08486e1019d 0x15fc53c857314f6) (w 0x29e40218f85151a 0x2a342b9857f14f6 0x31c0268a3680d3 0xc2c18b831d143a))) (q (q (w 0x20da065ca790193 0x270c4138467098e 0x2c434882db1c96 0xd40658a7b0eda) (w 0x2c63098069009e 0x2c605883211269 0x24d40648e4914f5 0x29fc3a1868b0642)) (q (w 0x1a60348a790162 0x154546831d1f6d 0xb0a034c0690bee 0x1d0419087830eda) (w 0xc7439180c30a86 0x3f1c03486950b0e 0x2c402686588163 0x422061c31d149a)))) (q (q (q (w 0x3b74064c5a91f9a 0x161c34a8a1908ba 0x32e034831d149a 0x33e76e844318f9) (w 0x32618e80c91499 0x326064848919d1 0x14b4083c781026d 0x116c20980c904be)) (q (w 0x1a5401a876d019e 0x30c55940c98b0e 0x1a455080c90187 0x20dc67440c98196) (w 0x13644d185a70b6a 0x152067c5870d2a 0xc7452685f71f9a 0x3241f183e9019e))) (q (q (w 0x35ba064c0690196 0xae44c881451612 0x31c0808be301be 0x1db418b84f90a6e) (w 0x30c01a8adb0ece 0x229402e8587009e 0x247c0d7807500e2 0x293405880c900ee)) (q (w 0x2aca061c069063a 0x32e080811303b2 0x202c5cc8de500a9 0xd5406b80cb028a) (w 0xc5c06385b712e2 0x247c0d780c31542 0x17dc064805d00ee 0xc7452680b1009e))))) (q (q (q (q (w 0x41a061c6ff00d2 0x3262c38695006a 0x1732065c5430185 0x129c4b186ed0526) (w 0x7540cb8e6b0b7a 0x16a46e884d90b72 0x1e0c3b68f350e32 0x161c3a0830b0d2a)) (q (w 0x1db479a83831c2e 0x1d04021830b0f06 0x161c34a804f0196 0x2c406f80c300d2) (w 0x392450640cb8e7e 0x1e5408440cf8e82 0x1a5418e8587019e 0x28ec0898544820f))) (q (q (w 0xc2c0cb852d142e 0x33c0838dd10192 0x13c06f873f0196 0x1a42c3831d0d2a) (w 0x32632c80c30162 0x28e42fb87bb13fd 0xc747a240cb863a 0x1a542c38b550212)) (q (w 0x3240658a8f0eda 0x2e5a064c0c300d2 0x6a447e40cb8e8a 0x2de05b80c2819f) (w 0x1743548ecd1345 0x203c47581450f3a 0x35c1d0884d0fee 0x2e0467382b906ba)))) (q (q (q (w 0x1eec51d8a1712b2 0x16dc2d380c70e72 0x136418b85b3032e 0x1ddc3c380b71ba2) (w 0xc2c06180b1063a 0x1a5406480cb0b0e 0x32402a804f00d2 0x1c7f0404f8bee)) (q (w 0x361c03983191dae 0xfa4344858d006a 0x1db463e405583ba 0x2de3db864c8163) (w 0x30e4808c571b59 0xf6442687eb011d 0x1a7c47482031372 0x37c1a8835b0fea))) (q (q (w 0xd0427385410e6e 0x10b44f589e11afa 0x278c20281130572 0x9cc3c5883a811f) (w 0x335442d88b51196 0x7ac44788851116 0x26e45d3836b03d2 0x27ac4ed860b0cba)) (q (w 0xae42168e6d0ebe 0x3264f0873f01be 0x22d443c840906d5 0x202c404880d16c6) (w 0xf1a065c65d0c16 0x10f42208403096e 0x4265b18dce820f 0x324087810710ee)))))) (q (q (q (q (q (w 0x1d7c4f580cb0292 0xae445981eb1cda 0x37c21689b90c16 0x314a064c65d13c2) (w 0x6ac5b740cb81be 0x9cc45641078752 0x41415c8b01019a 0xc1c1898c07018e)) (q (w 0x216c40887f7116a 0x18444788851116 0x26e44c98dbd1bc2 0x10b44f589db13c2) (w 0x27a432e89f50ebe 0x1b840528563006a 0x30a030c9290356 0x20c41a583ff1a5e))) (q (q (w 0x2e6443c85f105aa 0xdec405880d026a 0x2c2c0a38009000e 0x1e2471081010ac2) (w 0x275c39e82b901ae 0xc4c29485630356 0x15b44948953060e 0x1db418f85c309e2)) (q (w 0x1d7c216807f13c6 0x27cc3a089e513ea 0xd44f4865d0c26 0x2cea061c6e1014a) (w 0x79c1598d2f010e 0x37c06e8c5712ea 0x31c15c80c918a2 0x26541838313180e)))) (q (q (q (w 0xd44f4865d13ea 0x27842aa842d1372 0xdbc49486e1014a 0x30c18f806112a6) (w 0x31a030c9f313ca 0x2dbc083819118b2 0x254c2aa83bb06d2 0x27844e8828d051e)) (q (w 0x1b7c2cd85b10b42 0x12142508ef70f12 0xa7c37786e713ae 0x279c34183070d62) (w 0xea44ca89f300c2 0x29421680350eee 0x1ee44f289f50dc2 0x3bda030c9f513ca))) (q (q (w 0x25d45f283471922 0xf5c06588531c0e 0x15cc29685a913ce 0x16d44f08d7d1cda) (w 0x27d437080a5085a 0xea43bb8b6f00c2 0xc4c063830713ae 0x137c62b84408187)) (q (w 0x381c4ba8f9d0966 0xf5c065885310ee 0x15cc29689e70cba 0x27a427f855d011e) (w 0x27d437080a5006a 0xea43bb8b6f00c2 0xc4c063830713ae 0x16cc6db8ef68193))))) (q (q (q (q (w 0xea44ba8be50b4e 0x16ac64880f28197 0x31744a989e30396 0x21645cc88970742) (w 0x15fc0658e0710a6 0x30c4f980c913c2 0xc4c4eb80c70572 0x1ddc1d4830716de)) (q (w 0x1b84052803513d2 0x2822030c06113ea 0x254c4f9890118ae 0x16dc18085b50992) (w 0x17b418040c38c0e 0x23c15c857f0186 0xc4c4eb8551018e 0xea428c830716de))) (q (q (w 0x71401a89e90eee 0xd46328830811f 0x4040a140c38ae6 0x2c429a85331dee) (w 0x15cc5b780df0e7e 0x31c1d487770eda 0x201476540c98626 0x30c4f08e6d0192)) (q (w 0x3e742f5834716de 0x23c4f1876d0ae6 0xd43bb83a9085a 0x3fd46c0408f838a) (w 0x161c6bf806113de 0x23e04789df038a 0x30e3b684f11cbd 0x27bc4fa85b51b09)))) (q (q (q (w 0x119422a40c980c2 0x39b402e84c30826 0x18140cf8147028a 0x27841a185e91202) (w 0x2d8c45c880f1e82 0x195c429885710b2 0x42c713873f01be 0x24a41c7852916aa)) (q (w 0x275c3b685730b52 0x27cc0548d7d1b2a 0x3244f0808f12ea 0x27a44fa86c70ebe) (w 0x1edc03089ef006a 0x23e03089ef13ea 0x3261ef81eb1165 0x23c4f280610a4d))) (q (q (w 0x19406d814880c3 0x32e3ae8e18811f 0x27d44f187b50c29 0x3662066c06113e2) (w 0x1844f889f51fea 0x1d5c08b890a81e7 0x24a403089f113ea 0x27842da8d98820f)) (q (w 0x1844f889f5020e 0x14ec08081cf032e 0x15c40798c910396 0x34fc03d4107819a) (w 0x41c32b86a508b6 0xd0c2f48413039e 0x3342b880f31922 0x27c442f80cd89b2))))))) (q (q (q (q (q (q (w 0x27d46c489f500c2 0x31da079c06113e2 0x22aa083ce2716be 0x185c16e413b8826) (w 0x237c3fb87070e0a 0x50e06f88d716c6 0x5666d5824f03f9 0x31a0b6c0df1e19)) (q (w 0x18420040f781ee 0x5d42da89f282eb 0x38847a0419b93c2 0x6be3b685730b52) (w 0x40c0bb87ff0901 0x70c3d389750696 0x240403286a904b2 0x12e40a3814d0e76))) (q (q (w 0x222c408881f115e 0x45c5d3836b111e 0x1844ec89db12a6 0x24a427f8e6d0e82) (w 0xf5c01a89e90c16 0x65c272872113be 0x75e6488f4083ab 0x195c2d485bd03aa)) (q (w 0x279c3b6857316aa 0x45c66641d58a5a 0x4040eb81970b7a 0x279c1eb81d5035e) (w 0x15cc0308d970a5a 0x13fc73689df0b52 0x365a0cdc9290336 0x1843a0819b0c72)))) (q (q (q (w 0x66c0ba89f28337 0x1fc6c889f28337 0x1840d7c9d913c6 0x1e2c0ae833683ab) (w 0x1f9c47b883b0fba 0xbb40238115050e 0xa5414b8b07116a 0x17442fc80c9108a)) (q (w 0x254c1c080e506aa 0x71c30589751202 0x279c0cb81bf039a 0x276c370852d03ae) (w 0x27643bb85f713d6 0x2d5432b85a900c2 0xae401a89e90ece 0x5d44f9830d13ae))) (q (q (w 0x66c18c80c70e7e 0x4560ea85730eda 0x399a0aec0611b2d 0x5d44f9815d022a) (w 0x27d46ca8d98822b 0x27c20aec11513e2 0x3b4a0bac1151b1e 0x3ea43a786b107de)) (q (w 0x19a40578dab02b2 0x42c1c78ba911c6 0x2f942b389531202 0x75c4ef81cb03a2) (w 0x2a42d480cd13ae 0x1ef449489f313de 0x27644fa815d0f6a 0x2be08a89f102ea))))) (q (q (q (q (w 0x24a44f58117133d 0x20445b185bd0926 0x5643be88df11ae 0x2a44eb873313be) (w 0x27644f785b91d5a 0x14fc3ab87c10f7a 0x15a44f085750ae2 0x27d408a89f1015e)) (q (w 0x2b7c4f9807f13c6 0x221c057c11513e2 0x27940308bd4819b 0x2be06689f1015e) (w 0x3ea08ac2e3018d 0xb8406340fb859a 0x5663a380c6822f 0x31a0aec74d018d))) (q (q (w 0x2c7c0634175862a 0x71e17f80c68337 0x31a0e6c365018d 0x7e406341d583e2) (w 0x766166832883af 0x7ea0f0c2cd0649 0xb341bb41eb859a 0x3d607a80c683e3)) (q (w 0x31a0f9c371018d 0xb344fd41f9964e 0x3f616680fc83f7 0x3c0a0fec2cd1cc5) (w 0xb3478941ff859a 0x89e1668ed48413 0x31a11ec9c1018d 0xb34709424587e6)))) (q (q (q (w 0x2e605c80c68493 0x27b2063c2cd06d9 0xb3417e424b859a 0xa2e166853084b3) (w 0x3f8214ac2cd117d 0x2eec4d64297859a 0x1c2416e42a387be 0xad601180210a0e)) (q (w 0x2a52165c4bd155d 0x3842166ca9d006a 0x19c1f842dd8572 0x86610c82ee85c3) (w 0x2ba171c4c31f85 0x1aa17ec42d009e 0x60c1ac803d0122 0x208407082d5028a))) (q (q (w 0x21640ad8b99101e 0x18e201ece4710a6 0x311c679406b8e8a 0x2bc41408aec8123) (w 0x32a451740918122 0x60e3db8af282b7 0x31da140c7b51149 0x268c4b8805d0ca6)) (q (w 0x181c0cb80cd0f6a 0x33406b8760819b 0x33dc4d140cd946a 0x35c42c89f3101e) (w 0x25244b78e070332 0x56c066898f15ee 0x381c5af83a0819b 0x2bd44c68af30572)))))) (q (q (q (q (q (w 0x3344a38a2d12da 0xbfe1578ee6819b 0x68417f81d30c0d 0x3c444d180770336) (w 0x40409489c3019a 0x10e406184c30bd2 0x2f473b85710b6e 0x169c00b853b023e)) (q (w 0x16d42d980150256 0x2f4079832a817b 0x5409580c3023e 0x16cc2d380170a76) (w 0x16d400b80c30122 0x23ba05ec5b30b4e 0x33628a84551a7e 0x24208fc279148d))) (q (q (w 0x169c2da88070186 0x36644f840918b66 0x4d402589a313ea 0x24403580bd0b6a) (w 0x1dd42b884130a76 0x11b2025c4f11cbe 0x270c27880cd164a 0x16d47c540c38826)) (q (w 0x17a402581db0186 0x2442b880bd09b2 0x76c06189d31396 0x136405e85710096) (w 0x12e2f4809100d6 0x4f42108b890185 0x2f42b885e90096 0xc02025c09109b2)))) (q (q (q (w 0xf341e584530d26 0x12c0098fa5001a 0x16cc05e809109b2 0x140a025c5710b4e) (w 0x1ae4c1894d0abe 0x2462d485b90871 0x2f62b884d91f39 0x3b92061c3b10599)) (q (w 0x3654132853b09f2 0xae417740cd8ae2 0x2ac430f8a2e8257 0x4d654f8ac1131e) (w 0x28e44bd861f1c6d 0x16d450f419b8152 0x388435f419b8336 0x68609884f10eea))) (q (q (w 0x128c092841f0759 0x35c2f881a700ce 0x34bc4b286bf1226 0x24ec3de8abd0b86) (w 0x29f40d0853f0ade 0x3b1c15484f10e6a 0x261c5488a231976 0x66c4db8aa3147a)) (q (w 0x185209ac757026a 0x1fc5178a4b0606 0x10c2894135826a 0x6863a88a4a8337) (w 0x9964f280a913ad 0x9e62dc85a9100d 0x32ec1df82af1ea1 0x2f34054899d1e42))))) (q (q (q (q (w 0xe72132c1a104ca 0xaa61538f19058a 0x220c1fa87f90115 0x87411185b911e6) (w 0x3f464c8a5700a2 0x1e44162833b02ca 0x64c0e3825102c6 0x28c2f58131031e)) (q (w 0x1464d08a0d0552 0x319c112812d178d 0x22e35c8a1714ae 0x1ca429e84a911e5) (w 0x6f415480510116 0x17ac0c987751342 0x28f450b8a0d0262 0x1464bd84ff0342))) (q (q (w 0x39ec520806d147d 0x195c33186690552 0x19c4aa88ff148e 0x70c104892f120e) (w 0x1440cb81bb037e 0x26843998757038e 0x13fc0d08a0d147a 0x276451b897b142e)) (q (w 0x86c11288bc80a3 0x162c20c872914ae 0x14d429b83cf0af6 0x76c29d8e411176) (w 0x1dd409880510ae2 0x285c5068a3d0bd6 0x68413289a112f6 0xe441c6813509fe)))) (q (q (q (w 0x1461bd826f070a 0x14d2045c1011129 0x218467340a3829e 0x2bd2096c9a10872) (w 0x2e740a341319dea 0x2e645b18cbc826b 0x1a14314414f8e7e 0x2aca0b1c3e50d66)) (q (w 0x99c0f541658f8e 0x3e3c3f48d870066 0x1172019c7190e36 0x2ac20d0c6851bda) (w 0xd541ab89630b7a 0x76e1908aae8377 0x2aba10dc7a50d81 0x28ec25e821d981a))) (q (q (w 0x89607884628447 0x7dc318826b0071 0x7842ed80f283ef 0x176c1f4845d0d12) (w 0x16742c181dd00e6 0x13c42ed81ae84cb 0x4520d7c265060a 0x6bc0eb82450436)) (q (w 0x105c07583cd03ee 0x1c94394874f08ce 0x160c22e868508aa 0xfa40ee859d00e6) (w 0x16fc18882c081d7 0x13cc50986850d12 0x160c1f4845d01d6 0x4560ee859d00e6))))))))) (q (q (q (q (q (q (q (q (w 0x3ce79380f303c1 0x16fc07983a90581 0xfa422e86850d12 0x4542ce80730b06) (w 0x77427980eb1426 0x12142e440eb8bb6 0x45634489f081e7 0x13cc07584cd01e5)) (q (w 0x1b020d7c59d03ba 0x2d940f78d39090e 0xfa43a789970642 0x75e07584f30e4a) (w 0x6bc078805513e1 0x1560eb84f10b3a 0x167426680ef13e5 0x15407581dd09e6))) (q (q (w 0x121c24e8a1280ab 0x1d3c3468b6508b2 0x13cc392858307d2 0x3ac0ee859d00e6) (w 0x1542788b8c80e7 0x338c403405580e6 0xfa42d385b31bf6 0x3e40ee833900de)) (q (w 0x1ce3a7858300aa 0x1154138859b01e5 0x48c20d813b0a6a 0x2b4a075c06f0b06) (w 0x3be07584bd00fe 0x8e405681ef0119 0x6341d183490536 0x1c9c18d81f102a6)))) (q (q (q (w 0x2fa42cd85a10b3e 0x15c02c805309c6 0x11641cc848501e6 0x1a3418487730bb6) (w 0x385407a859d01de 0xce403980eb00de 0x1d3c2c180f903ba 0x14e1f48055044a)) (q (w 0x292402bcf8115e5 0x1a343b9831b0642 0x77419c807301d6 0x8943a7858301f2) (w 0x16602983e900aa 0x27dc046cd01157d 0x112424e82711c12 0x14c1f4858300e6))) (q (q (w 0x45422c4073890a 0xce4029806f00e6 0x1d3c2c180f903ba 0x1ce02c83e900aa) (w 0x164039811508b9 0x77419c806f00a6 0x160c3a780f907d2 0x1bc1e6405380aa)) (q (w 0x92202cc45d08a6 0x29bc1e8845900f2 0x3d40ee859d079a 0x160c02a80f907d2) (w 0x1ce02986850e9e 0x3d419080330f05 0x1a142c180550e9e 0x2922056c3e900a6))))) (q (q (q (q (w 0x2bcc4f8831b0fa6 0x4c2d680ad157e 0x131426c848500e6 0x15407c868500b2) (w 0xfa40ee85830e9e 0x37f2039c0530b3a 0x184c18d84791e02 0x16b426c84ff085a)) (q (w 0x16426284850026 0x16740ee874f01f2 0x1bc029868500aa 0x2bc03983e90b06) (w 0x172403c822680df 0xf3423883d108b2 0x16424284d900de 0x89407c80530d0a))) (q (q (w 0x7742c1805501ea 0x14e1f4874f0b3a 0x172409386b105e9 0x1a141168bd880ab) (w 0x1be3518d0080b3 0x294039cf911479 0x10b40378abf1582 0x2b02037c4d90dc2)) (q (w 0x2b668b80a59a7a 0x1ec02c871900de 0x13cc2d68e150056 0x136426e84c500aa) (w 0xfa422c8453090a 0xea02cc68500a6 0xe6421586730f7e 0x16427f851900fe)))) (q (q (q (w 0x16b402a406f8bee 0x3ae43a86850b7e 0x12f42fb87cb1a2a 0x16d44bc406f80de) (w 0x29603780a501df 0x5c11484a70dd9 0xb413380fb03d6 0x1c6c7c786291c2a)) (q (w 0x14c1f4874f0e32 0x16cc2d384d90d0a 0xac03d40f183c6 0x181c14a81d11c2a) (w 0x14c1f483a70b32 0x3ce0f184d90d0a 0xa9401680170799 0xb62ce860f0ce6))) (q (q (w 0x3c401680f313f9 0x169c2d9806f01de 0xb602c80a503c6 0x1d401582951c29) (w 0x12c69e40a587d2 0xb402580eb1582 0x305c046402d80de 0xea037c04b0d0a)) (q (w 0x3ac03740ef8f72 0x3cea037c02d0096 0x129c37481eb0452 0x10ac22580a50732) (w 0x16434283e91dae 0x3bc55f40eb80de 0x2bcc075841505d2 0x1fc016805909fe)))))) (q (q (q (q (q (w 0x3ae037802d155e 0x2bcc1cc80f31f05 0x3ac3398ec30856 0x1bc016805907d2) (w 0x13c01986a2805b 0xce34283e9085a 0x129c0198bb50731 0xd476b842b0896)) (q (w 0xfa402c806f005a 0x78c2e4402d8d0a 0xa5c392807102c6 0xa2c12c8e1512b6) (w 0xfa43a7802d000e 0x95a003c68500a6 0x284c0fd83cf098a 0x1a141f4859d09ea))) (q (q (w 0x4c262832e805b 0x1374116807a8067 0xf4422c845317b2 0xb470a80ed079a) (w 0x16bc01980530b3a 0xfa434280070b82 0xb405281a0805b 0x1a141f480070b5e)) (q (w 0xcc11e846c800f 0x38542d787251426 0x1a142ce80f70b82 0xb61f480070172) (w 0x11b422984d900a9 0x1a142ce83cd08d2 0xb41f480070172 0xcc2678cac805b)))) (q (q (q (w 0x8f439281f88067 0xfa4019802c80a7 0xb6342800700a6 0x16b42d380ad0119) (w 0x16145104033805a 0x1e0c01940539682 0xce3a786850e32 0x3854019811717b1)) (q (w 0x1a14003802d09e6 0x1efc03f8af6800f 0x1c2b587cb097a 0x15ac4bc80ac805b) (w 0x1c2be802d0067 0x156089813e805b 0x1efc003857d0065 0x16622781f28067))) (q (q (w 0x152037c07f155d 0x2960d5835d01ae 0x2abc2be8131157d 0x1c2c0802d0ad6) (w 0xb606f84b8800f 0x15cc058878d0851 0x1eec0cd40b18eda 0xd423780b08173)) (q (w 0x13a41ea8dc28163 0x1414281802703da 0x235c5b180df0e1e 0x2fd40228b1881d7) (w 0x15c43448e4a808b 0x3be07382a281db 0x3c65b182cf06e9 0x16a43968493100d))))) (q (q (q (q (w 0x210436840f38b72 0x216c11f40f591b2 0x32c4ae88df0332 0xae408588d901ea) (w 0xabc20c8c3881ef 0x12c32b89f502f2 0x274c25d825f15ea 0x21fc2dc8ce881f3)) (q (w 0x25440a341158b52 0x204408a81970396 0x42c07c886311be 0x264467d8aa10abe) (w 0x12c09e82e515ea 0x32a05ec0bd04be 0x3e62af87330cbe 0x2bd4030c04f00c1))) (q (q (w 0x25440cb842d01f2 0x4f40258aa10396 0x3342dc880681f3 0x264408a80f915b6) (w 0x2f408f82e31f3a 0xea417285710b52 0x13c73340bd885a 0x16d417d40cd885a)) (q (w 0x3340218c0c81f3 0x10c16f40cd81f2 0x2f41d880cc822f 0x10c2da8aa0817b) (w 0x2f44a58d951566 0x10c08b8bd2817b 0x3342da8e34819b 0x1860308946819b)))) (q (q (q (w 0x336066807f1271 0x365405e87bd00c1 0xea4216811f019a 0xabc2238bd680c3) (w 0x16a4025869305fe 0x48e25d84d90ae2 0x1c5c39085ff0a65 0x48c05741278f4e)) (q (w 0x3346ca892700c2 0x115411b807a80c3 0xd0c26d83fd001e 0x3b84261841317ae) (w 0x3b8a066c04b0ae2 0x1ac4c641238012 0x20245b18b071c0e 0xf4c02e81451016))) (q (q (w 0x1a34741845308b6 0x116a035c13d061e 0x1ac03d84550c46 0x136c066800f01da) (w 0x4040cb81cb0246 0x14ec43f83431f3a 0x16e477084130986 0x18409e80bd05ca)) (q (w 0x49a007c5710096 0x17a443f89c30776 0x3e00785710826 0x3e00785b91dc1) (w 0x3c02783b100dd 0x17a007c0af085a 0x30a4177872d0092 0x235c46e885b16c6))))))) (q (q (q (q (q (q (w 0x131c647405f91be 0x19ac02f851a80c3 0x24f202fc55b0eba 0x140c1a583d70662) (w 0x214c0f38b63029e 0x252c1c78b191792 0x48c1fb805f128a 0x119c15c82e50202)) (q (w 0x250439a875d0926 0x248c49a89370ab6 0x1ae102818a80bf 0x198c28d87f111ae) (w 0x107c4a5893f071e 0x3e74491805f0a6a 0x8242ad88fb00c2 0xb0c49b85e90686))) (q (q (w 0x124c00789351282 0x16f439a875d0b6a 0x18618d80ae80bf 0x17c03dcd950761) (w 0x37342de820880bf 0x7b4000872c817b 0xd3c1ac87eb1046 0x248410482dd01ea)) (q (w 0x237c3fb89410e6a 0x1d7428d88d716c6 0x43c98c8e8003 0xae413980bd127a) (w 0x2d8c46f885b0926 0x236c46a88b511ae 0x24dc28d894b015e 0x1d7400789350b6a)))) (q (q (q (w 0x33602f853f00f6 0x16f417580510001 0x183c33a86510402 0xae43cb85f7127a) (w 0x146c46f885b0926 0x1dc420f80bd0eba 0x2bc4a580cd127e 0x1d7428d88d716c6)) (q (w 0xb0c49b800f126a 0x16d402f853f00f6 0x24fc12789448003 0x19a4331866b127a) (w 0x1ec49a82c30002 0x67d785b5001e 0x18b202fc31d015d 0xc411685bd10ca))) (q (q (w 0x2cc7858f690052 0x2ce264809d055a 0x2f65ee81991fb1 0x9344058b6301e5) (w 0x16f44b681a705c2 0x1cfc57087670572 0x246c54480cd81be 0xea42fb8b450166)) (q (w 0x2a7474380bd131a 0xb94000813d03b2 0x91a076c00f0b6a 0x131c358812389f6) (w 0x272c0ec8af501da 0x409e82e500be 0x17c56640ed84ea 0x307c79440ed81da))))) (q (q (q (q (w 0x192c3288b3b0db2 0x2bc10886751052 0x2bd405e898d168a 0x3a1c3078771083e) (w 0xbec4e58acd15ae 0xb9407682cd00be 0x16d400783a90bee 0x40433640ed8002)) (q (w 0x2bb448d8aff0cce 0xabc15682350442 0x199c336891a824f 0x62457684a10052) (w 0x191c07f810119f2 0xeaa09dc41f15fe 0xe209fc3d701be 0x29bc74c85bd01fa))) (q (q (w 0x1c9427c87a700b6 0x8dc11787210e26 0x40409d853d0cf6 0xdec1758b190402) (w 0x4f415c8cbb077e 0x1d8c233861307ea 0x17dc5a2813f15ea 0x107c09387710752)) (q (w 0xf5c05789cb131a 0x2a7474385e901be 0x16d417d800f1512 0x21aa01cc00101da) (w 0xe436c820d0736 0x17a4743841f024e 0x26341eb80df05f6 0x3b42da8a9d015e)))) (q (q (q (w 0xe6000800f1512 0x38140c8812902d5 0x3b141b18cbb013e 0x16e2f4846f077e) (w 0xabc15680cd1235 0x2d1474382fb00b6 0x272c4c683a90bee 0x2a242da8a9d015e)) (q (w 0xe456b8001001e 0x12c404e891a813f 0x2b5c36d8601019a 0x40429a839b0072) (w 0x1d8c04f837b1632 0x3a1c09f898d15ea 0x3b454e800f1512 0x16d417d85e90002))) (q (q (w 0x17dc37087de819b 0x10f207ec3a90f2e 0x8e41ff805d0876 0x2bb434b80cd0d8e) (w 0x80466a88f901fa 0xdec1db82eb1632 0x22cc06481e7013e 0xe456b860b0cba)) (q (w 0xc57a8763027e 0x3a1c30982b905ca 0x2a7405783d701be 0x3c54480ed0b6a) (w 0x2f457a40398002 0x3c54e8e870072 0xe602f80010b6a 0x1302034c06913bd)))))) (q (q (q (q (q (w 0x3a0c4b08e89135a 0xc08285bd152e 0x18d43fb856705ca 0x2a84139860b008e) (w 0x236c46f885b0b6a 0x431088d5116a 0xae401c875d0cd2 0x16c1578e3e808f)) (q (w 0x2a840238b1906f6 0x237c42d85b5135e 0xe43ae86690c42 0xe41d881c50002) (w 0x19443c882aa808f 0x88414c83b904c6 0x119c02d82af046a 0x27e20f8771038a))) (q (q (w 0x40457f87bd1069 0xdec3f88b190402 0x30c20f8aa1013e 0x26bc2b38047152a) (w 0x188446f885b0c26 0x401c875d0cd2 0x2bc2da89830bda 0x3dc2de8e82808f)) (q (w 0xea43cb8669008e 0x42b387350eba 0x11e2da8a970072 0x79c54a8b511535) (w 0x3dc6f586630cd6 0x1e5c2de8e8312c2 0x159c39a875d0752 0x2a4c54b80390002)))) (q (q (q (w 0x76204fc5b5008e 0x131c14f86ef0d0e 0x26bc3cb8a9b1666 0x2cc0ec40bd9526) (w 0xfc443340b3838a 0x4f40598e55121e 0x188446f88110eee 0x27c4c180bd0cd6)) (q (w 0x3c17280471526 0x1d743bb813d0b6a 0x11e01c80010ace 0x3cc13e82e11229) (w 0x2cc4a180df0bee 0x237c46b881116c6 0xb94370866b10c6 0x1ddc09e85b5001e))) (q (q (w 0xe42b387350eba 0x27e000804701be 0xf9c1e98ed91715 0x4940638b991f52) (w 0x19c1f881a71016 0x16d4007896b1232 0xe42b387350eba 0x184c000804701be)) (q (w 0x48c0ec40bd8e92 0x30e3a484c70d62 0x27c06180b30179 0x16d400782e50b7a) (w 0xe40008777027a 0x2c1fb8516813f 0x1ef4061898a817b 0x4f4172809f1322))))) (q (q (q (q (w 0x16d405e80010eee 0x27e01c800f08ce 0x3c205ec4c71c85 0x267a066c8d707ae) (w 0x20445b180cd158e 0x218c4ae88df11ae 0x159c39a875d0572 0x124c000809f01be)) (q (w 0x32aa076c039008e 0x69452a80d30da6 0x27c07680d38cae 0x257a04fc039001e) (w 0x2bc45ee81990b7a 0x19ac7d480d3017a 0x16d400786570cd2 0xe402380010ace))) (q (q (w 0x66413e40bd813e 0x27c05e80f70196 0x17dc2b3804701be 0x1d7400083a90f2e) (w 0x3af4023c0390e6a 0x3754022409f801e 0x2cc53f8c9307ba 0x1414486802709d2)) (q (w 0xb9400181a70a06 0x9543bb813d0926 0x216c07a82b912ba 0x218c46b8b6311be) (w 0x157c07b8981151a 0x37c39a875d1506 0x29e43cb83a90002 0x11c00780390b6a)))) (q (q (q (w 0x324c3194045813e 0x231c01f82b5020a 0x2d8c04f8045024a 0x237c46b82550fee) (w 0xc431895d01ea 0x1d7424982b905ca 0xe42af8a830e6a 0x3c0238a7901be)) (q (w 0x16a022c0010b6a 0x20a43288b3b183e 0x1dc44bf860f0422 0x71406183e704c2) (w 0x34c32b89ab0eee 0x16c2de81fc80b7 0x10c08b855f008a 0x4f401c804714f2))) (q (q (w 0x3c17285b50002 0x195c3a08b968003 0xea43de811e8073 0x29ec54680391512) (w 0x2d82022c00f0086 0x7641578e7b0b52 0x10c53d8039008a 0x365432b800105ca)) (q (w 0x16d453c804314f6 0x413c4039801e 0x1b42d48c72808b 0x39ec3348001001e) (w 0x11432b80af055e 0x16a476f40478072 0x1141578e7b008e 0x2bc33186570002)))))))) (q (q (q (w 0x3b7a023c5b50072 0x19742d488e7006a 0x39ec0008039008e 0x2b3201cc657055e) (w 0x2ba02dc275172e 0x11c32b805b0072 0xe42968fde8073 0x3f7a01cc001008e)) (q (w 0x368a02dc001008e 0xe402d8035063a 0xc740374039801e 0xe605780470072) (w 0x3f7a023c07f0439 0xb6c057405b8002 0x11c02d874100db 0x1ddc2ad8850808f))) (q (q (w 0x16c7148a7880b7 0x27e2d48dda80b7 0xf4c1eb833110e1 0x2d8400680170026) (w 0xd2c0f385a90a06 0x3c58080df1716 0x2d8c46f87f70002 0x1cd43ae877d11ae)) (w 0x1cc0470072 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9335065925025597415477),(1,1491011),(2,1805979735667294212),(3,132506520821961),(6,119860593524869),(7,1139534414273323063),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,62642323690829946512849009698731687961),(20,7674638256168252850309),(22,693273021504119766826459799569),(24,116561655931021),(25,8892362084954150002809),(26,2040039),(28,42041723984547124549216115313472872473),(29,11073994836),(30,1048116474895722361729850463505972863549355810883740135112435237568532),(33,16979255381),(34,9335133488915612622901),(35,76473450434684850388000821),(37,123709488275657),(38,3210116310531607797785),(39,136904298537032),(40,4686031507602916499503),(41,963870386418819095),(42,2535519104199723463555937063870484),(43,138555109081153),(44,5132046388157991753927013124292660),(45,954873082366861401),(47,2040001),(48,1581209),(52,136904298790984),(53,567610263980254698571740133008880565542932),(54,1121530463808921815),(55,139104865665144),(57,123158188236896),(61,1139534413736124537),(63,2072663),(65,8892407130847169839230),(67,626470504595802700874704461969),(68,72845344589573134576918664),(69,84630378834716590227005448),(70,138555109933176),(71,84628054328772926644600837),(72,9335065929424181977250),(73,9335137999111840972962),(74,314473343194533646299155374105),(75,9187491975730027036737),(76,4422080338314117699579800034803847),(79,9335065927775250120788),(81,8191327264457341804697),(82,309514329519489523862856769561),(84,139103321989303),(85,250090486997141690403250184197),(86,16913268857),(87,168),(88,1121520016971981000),(91,1135044003818774624),(92,69824827531329),(96,123703179010133),(98,9335061420876952764444),(99,5132006729341055322670645515591688),(100,257522057164249040121491521541),(101,2454458795566284514174299197874196),(102,933438225419125374023163682869),(103,702640711069343769),(104,14942245541958624911366),(105,68917073685222119237951593),(106,8892371100951109099721),(110,2109620689267213655194331299217428),(112,11363649242107862032389),(113,84628054292730935486103572),(116,767611684758568444479169282054),(117,4203848378555573180640169849144516569307906073),(119,841892318282268450425053552645),(122,36573843362456871457030164),(124,1139547060267827320),(125,5756068780064155664437),(127,1071984270166769830),(129,14647012049144898576388),(131,2535600817611565187643751281172505),(132,15385039474368149266452),(136,1135033563357323369),(138,9335065929424181657726),(140,1139536064413335652),(141,103366625961301252696891399),(142,212945636025492529259076435972),(143,131948912115776),(144,1013428126947205273),(146,2454463750953809558968432324673544),(149,11437512780696078565398),(150,40047699431855784914469329817591414848),(152,136347495702615),(154,2352977409606350870395089460576276),(155,41875570502413029924815108706328477897),(156,2109620689267213655194331299086341),(160,309511608144956658305802092552),(161,933441852196633759156661559321),(167,15384980920974245797908),(168,59487841446556514229839341388693282854),(170,20770972434753861260879126160298131476),(171,1130507972356915350),(172,16712114228),(173,138550679904310),(174,16980549684),(175,47189743978921096183509524786616369169),(178,117654254436417),(179,876598),(182,462830544345350766277167698487402744250393),(186,11342651444),(188,1035953267077488745),(190,72846562295392469364818062),(191,309514329519489540355665600537),(192,72846488539945769561882798),(193,1135043454063018097),(194,4888650044064973364516164249895046),(195,8296198800915037323161802125869081),(205,8322211925),(206,16644571233),(214,702645111263600673),(218,1117010368754556953),(221,8301998650772918083637),(222,16107700345),(227,12282306612),(228,8892199942722308776081),(230,139100906020916),(234,125905424130100),(237,963863239258472534),(242,139103590490275),(250,1135044003818635329),(255,8264825944947502260245),(259,1324087980348203014),(261,126451421331521),(265,116556621840449),(266,596759038545247553771170816135),(267,596757224935098662196595654792),(268,2393542227302386202213211216969736),(271,1004423127856300062),(273,14362001472),(277,132499607658585),(280,37783396461458491978260505),(287,421970740409485156754903997205410333556758),(293,9297843628468399939605),(294,2393579375478051402244477753171975),(295,1085494519158989007),(296,102266259734690),(301,9150598488138068787264),(302,1207024624592855044),(303,1139547611097391305),(308,123153758740545),(313,70622499146272975151635090492348579887),(319,108203214755541699262930991),(320,657599221734547577),(321,1085497268139057319),(323,1751936540138848260),(335,9335137994714264248482),(336,72845455265533977341075592),(338,9076883578784056991945),(349,11363716799951167463444),(353,1139528367697231896),(355,75566940623001156706558099),(357,16644751446),(360,1387141674136010772),(361,60819442221795472521859221434713882694),(364,2352908082848419961259257281806348),(365,9187577559522687508649),(366,93091568137790504435097629),(368,84628054328772926913060881),(369,1080987620258488521),(371,8376907544552654404374835960995895),(376,136905304703040),(377,16912359521),(379,37782178881774034973245469),(381,1139547059529613432),(382,16711950537),(391,12953395252),(403,9297861642865567080473),(408,9335137994714465665188),(410,1270082716897075218),(412,131951194325124),(431,70126110225840185393356998),(432,58337681351883070110957725),(435,139103724937379),(437,102762421305909871135760404),(444,105561505669184),(446,8486529217774857560160),(447,11437445232199360462895),(451,26297272802364132197343252),(453,8892362082205639770281),(457,311992928795602618697247981598),(458,9224241334949502181530),(459,9334921798841399500947),(464,11363757328498918924313),(469,1400667868328656916),(472,139102583791737),(473,136354475212865),(478,1135039056016441441),(480,1085494517682479280),(481,30225949719762040749342724),(482,262474421489161483201370275844),(483,32039670540121858879045636),(485,887298196832829572),(486,896305396087570564),(488,124804368744580),(493,8265109703064537825376),(504,84628054238687739957616648),(508,1026932878649892996),(509,1026937276696404100),(510,1026937276964839556),(517,136352394838070),(518,136902150586440),(519,12027664488512367419398),(528,8191327264457945718919),(529,123158188253309),(540,8043748802220925706402),(564,923326993851793540),(566,932334193106534532),(568,986377388634980484),(571,126034354072504369630814285),(584,138554371768461),(586,59489605733910268203474826212166672452),(587,1085497268139319472),(598,138554371768492),(605,76473450452716846520475810),(606,14362288214),(616,70125999554385140944257157),(641,1531272257522401300),(645,11363577191111229612061),(648,123708011634809),(653,13872496543862660702281),(654,693273021577825671729526317081),(655,2576153248049226785699225850290196),(656,12617996333166656798742),(662,1121528813736173783),(663,9335137996364336988305),(666,999917878962077846),(669,1013428127551529110),(673,1135044010395557953),(676,1139523968308584512),(712,8194856086002234362810171000070164),(713,131951596412952),(722,8302007728900068868255),(739,1008928926306238620),(742,2352920464969080453205648971374612),(743,119688342092277903713206338),(744,11363577191111095369757),(746,314463369556499307610327195673),(774,139103657705574),(776,15436906723),(784,113643491687322915667615769),(786,76473819441644814976229502),(790,1062977070777794724),(793,30225580658762184805892100),(796,9187577559522687508681),(797,6896781871367863517011579477663764),(800,968374535333118078),(801,102762421305909870531616793),(802,1135044011401936961),(803,8892375605649576943782),(804,139103322095700),(806,138555176222816),(807,9297807599670575439881),(809,11400231966485950660616),(810,1135044002879111233),(812,16711491636),(818,8892393620598513016977),(844,1008889887938060312),(845,106691983621979625763545117),(850,8560262142083443769477),(854,881448370989392170525762625604),(855,307042983687519092713074475045),(863,139102516789344),(870,1013430327178821792),(872,11363739315200122454036),(879,131407076245678),(888,1396180210076278806),(890,8681893885409724608926462415396886),(897,1085493418036633776),(902,2454463747326773845719058007400470),(906,1135030815518523513),(918,6896306499370463381959342223949830),(919,14647043593583743614985),(920,6510272577),(925,107598382910852910686052425),(936,138551418126390),(938,139101174472756),(959,1121514519011033236),(970,131954281275517),(981,5132046388157991857502107972534434),(996,99136381775375726545518600),(1005,11363577191111498047513),(1008,138555176222784),(1009,26297272838395678129823769),(1010,1769950938648330244),(1011,1787965337157812228),(1014,1823994134176776196),(1015,76473450461726245268234402),(1016,299617156656059776273589116966),(1019,3547445),(1021,1139530566788038782),(1024,38386641791573103357632543),(1031,3514649),(1032,3547417),(1036,3416349),(1038,3514653),(1039,3547421),(1042,1135039062526099577),(1046,3186983),(1052,58337607564905673344139280),(1053,1783483730447679532),(1054,1139547059462455416),(1055,1819512527466643500),(1060,3449141),(1061,8892344075504449691793),(1066,3449143),(1069,3547447),(1072,72846340893922941464002696),(1073,13872496543862660702233),(1075,139103321096220),(1076,9335137994716411928752),(1084,3481929),(1085,1139534415144861780),(1086,900800198816596040),(1087,1013428127551529120),(1088,954843394345042004),(1089,864771401797632064),(1092,3449173),(1096,116554742792257),(1098,84629271867924987003453448),(1099,3514711),(1102,1134987379439861884),(1106,80273342496894),(1108,8302007728897250295965),(1110,14905446626656480772125),(1111,3481957),(1112,2924825),(1113,257522057164172478927826354196),(1114,3383655),(1120,8523395679932775022793),(1122,963850593599782998),(1123,2454463747326441646688199405412374),(1124,819735405523927094),(1125,124826092412252981700476978),(1126,1035908187637710950),(1127,684627416702812184),(1128,1008886589873487968),(1129,12953510009),(1132,13872496536165005320245),(1136,71939646596775861007605961),(1137,84931503408416281153953814),(1139,1117012568181407864),(1140,15827828880634030923796),(1142,3383679),(1151,299617156656046248980019052552),(1154,1026935627428962436),(1156,9187491976835109216406),(1157,299617156656046248980019068948),(1170,1139543212245352635),(1177,136347495833665),(1185,84628054328774026156212231),(1191,9150287705672744869909),(1192,702645113209921557),(1198,299617156656059775173943246868),(1209,711649014467035166),(1211,1134990677504434200),(1212,139103255052384),(1225,3579051193653321211912),(1228,684594977820909592),(1229,99135754568056224505602065),(1234,9003056068993060839629),(1235,1022570210552941657016003649558),(1236,126033763704625420093005844),(1242,8264843990133075779605),(1245,8191210140077751648279),(1250,1139516265283977244),(1251,8486403093895547002934),(1252,8892393615649570152624),(1255,138552828133500),(1256,76473745654667421163258044),(1258,16711688244),(1262,1026930674659663941),(1278,16913006713),(1280,954873078675611673),(1282,596757225119624645330263621791),(1283,8301899612812734611484),(1284,309511608144956658305802051592),(1286,1139528367697559616),(1287,1135012667737251904),(1288,9187455935386055524416),(1292,72846340934460285912645768),(1319,12618036865012607426579),(1320,1026930674659958889),(1321,138548666638360),(1335,1116972980930379896),(1337,9298185943824139755625),(1356,1013423178742210624),(1373,139102516133916),(1380,869283245211238428),(1404,2454458795566506023752210066104342),(1406,3416421),(1407,70126220933327874010955926),(1408,11363577188362450542617),(1409,3383639),(1410,8264843959344669401113),(1411,3383607),(1413,2393542229418190921537392270819348),(1414,2393542236369772647757286555721750),(1416,287233222164179615407499583508),(1417,8376949633909195156103540164993028),(1419,12617996333166656643094),(1420,11437512784544503603222),(1421,9150485859658302169097),(1422,1139533865322020892),(1430,255041944922882352690147565590),(1431,10268639296),(1432,1035937873914699881),(1435,9297884160865784561694),(1436,10268180532),(1437,869299742987010207),(1438,108203214782563847118823494),(1439,11363739317949035880468),(1442,9150310206077084893214),(1443,2531613),(1445,11474271148208413655060),(1450,1139547611433074904),(1451,1121531562716569813),(1452,136349710483510),(1454,977365238222078024),(1457,3416405),(1459,105563384447030),(1460,76473450452703651844030626),(1463,8053587992),(1464,2352969988615760613352108355387404),(1466,136905304703000),(1468,16644964449),(1472,7084369445413185912855),(1474,106389051204313616998465563),(1477,11363577185613537116185),(1483,1121530463204942039),(1484,3416373),(1485,10367615137968720093204),(1487,2793781),(1489,9335137995816192082120),(1490,2454389457624683023001919437324308),(1492,84628054328759732505067537),(1493,3514709),(1495,3088725),(1496,80273342496881),(1498,9335137999664684245200),(1500,1139543212245672124),(1502,123155570950240),(1503,131407076188334),(1506,126450683093057),(1509,11437553318590417354790),(1511,37783433354946639397535773),(1513,117658012811350),(1516,8560320698775009566884),(1517,7822320290747717984280),(1518,314463369482712331315556114457),(1521,968361341193584766),(1526,123153423269953),(1528,38386641791581349694840863),(1529,16107962433),(1530,11437512784544503603238),(1534,123709353345052),(1536,12544182333624451244061),(1537,8412616123095850721344),(1538,1121531562716602584),(1540,136901411995702),(1541,100062068219958),(1542,136903560536150),(1543,136903559659584),(1544,869291495843684413),(1546,126034243319974085320417305),(1547,136904768676053),(1549,76171219038349435975893196),(1550,9002984003701568995476),(1554,292180448775620523464566497305),(1555,123158188204128),(1556,3514697),(1558,93696436884977388666396697),(1559,623994323909329222978881552548),(1563,15348087403687419478024),(1571,16913399929),(1572,138546787393601),(1574,2695449),(1576,314466089676622037763198541849),(1578,287228688618555550912372457492),(1585,125359358943332),(1589,126034501659974902866935813),(1590,1085498367650930864),(1594,6715317487940734992405),(1595,93091900341310668878880793),(1599,972895730301067411),(1602,287228385649131817761157406740),(1605,131956428709984),(1608,8892344072205848141984),(1609,6896281739058520399835554216198148),(1611,74357830281905344559308966),(1612,1139548160853319868),(1613,8855401035659521876039),(1614,1135023662853726292),(1616,812122821762932697843544301585),(1624,103367511432038939214684179),(1625,1139544861982556283),(1629,1139516821281816738),(1631,16107118657),(1636,1117009262330716185),(1637,12544222866020157857817),(1638,26599504284276740992450580),(1639,26599504284276740992434184),(1642,14647012062339038109700),(1644,11437512784544503373843),(1645,12544182333621431074821),(1646,869299739899117598),(1647,2352977417162469306897847113949204),(1648,13872523567109692391477),(1650,9150589481488032718968),(1652,119860593524862),(1653,103366958002694580072947734),(1657,138555109081201),(1661,12214804599),(1664,138555109081185),(1667,84628386424209449414762518),(1669,107598678076773038438522948),(1670,5132046386947922168615372374401169),(1671,8781695141208057897161),(1672,72846340826363998915141768),(1673,108312969494662),(1676,1040449725718405270),(1677,287228385538451353318900047892),(1681,72845418376549429549342860),(1685,12544308437712955416644),(1686,614083549412826601206813065336),(1687,8892199942722308792465),(1688,1040453574143418569),(1691,136904230830134),(1692,9150670547930928717944),(1693,604183655912936430039030988932),(1694,123153691910240),(1700,11474018942780788867080),(1701,1085473625552068770),(1702,131956429291616),(1704,126034796825896133218549828),(1710,574473094970082798742581878982),(1714,70125999540869394259697826),(1716,72845455265533977341075596),(1718,1117002665260949529),(1719,93696104744499372198453273),(1720,1067478469435760772),(1722,3456759802610970293228846808983953707041439748),(1723,12544240882069075599365),(1724,8892375592454497632431),(1727,8302007724501753921695),(1729,136904230830144),(1731,9187451443338951557268),(1738,1139534415212847257),(1747,108203214796074095909396553),(1748,12544321962255732875284),(1752,8855473093258928529472),(1756,103366958002694579468787734),(1758,12544240880419002884121),(1763,702630816807034901),(1765,8892393620598513279152),(1766,12544240882069075992596),(1767,12544240887016878317588),(1770,2576128490155799620174094440783916),(1771,3088695),(1775,30830043577577798159613956),(1776,3579051193653321211926),(1778,11363757332347545362452),(1787,981897982155882520),(1791,13872496543862660726837),(1795,11437553313092724842521),(1797,8486529194685113376822),(1799,123160269275294),(1805,136905774579814),(1808,9076770979996205965462),(1810,2474746160557239841457292339200020),(1811,93696104730988573517668377),(1812,900803496478711893),(1815,1008926177124515936),(1822,2454463750953809558968432324689940),(1826,93091900179186579986096153),(1829,1139547610493419735),(1830,9187586568371679453385),(1831,9335137996365948010660),(1835,16980295843),(1839,9076811512392852299977),(1840,626471413061271037147977580700),(1842,8892393620597372362921),(1845,9335034403677772824780),(1847,1117009261793714201),(1848,15436030071),(1852,71939609662750368669941926),(1855,569488991914637386073833357332),(1857,954848886466486293),(1858,1117016416471720056),(1859,1117002664724045849),(1861,1121528812796551337),(1866,8892393607403165769904),(1870,1022421581635739802),(1871,11437373172956055117849),(1872,103367843446410118131081241),(1877,1076479072627450006),(1882,1035941177416278183),(1895,131953610137654),(1901,1135026966690889852),(1908,9003096601389706879145),(1910,10268688448),(1912,1135043454063018081),(1914,1116962534630105175),(1916,13023797679537543913477),(1918,15975731594894980325401),(1923,56497869158021764018586198781859143700),(1924,9335137996365947764900),(1927,107598678058758090038738980),(1930,9150670551779219054712),(1934,609133602681357510002217107588),(1935,10939760727),(1938,657599221734514753),(1942,12953042998),(1947,31133049971391630902992921),(1950,123155570753600),(1957,762659319474357768217977626628),(1959,16107700321),(1969,102266125434927),(1976,1116998269227999352),(1979,1116998269227958385),(1980,12544308436063486115859),(1982,136347495702593),(1984,136347831435329),(1987,1135039062526124128),(1993,12581062299975925776413),(1995,9150242659781672165473),(1997,15975344274331910160431),(2000,1135043454063018049),(2006,136347764326487),(2013,8892393620597171101872),(2020,136902083084342),(2024,131954281259072),(2025,126456051982423),(2026,105561505800256),(2031,1139547060267761784),(2050,136902083084340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2712254 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x401c85a91bed 0x3c02d85b9013e 0x11c03d80470002 0x3542000c0450b6a) (w 0xc3c057400f8df2 0x251a000c0010073 0xb2a022ce291d0e 0x2832023c65900fe)) (q (w 0x3e4c4b1407b8b6a 0xf5c06f85bd0a06 0xc84161807f151e 0x1ec2da811905f6) (w 0x11e02382b90002 0x1ee46b80cd1829 0x11e03f84bd008d 0x15742ad81db1271))) (q (q (w 0x11c43d809f8086 0x2ce057804780fe 0xa604e84cb0051 0x68c085838f1615) (w 0x7bc05740bd8ec6 0xae0158c1c8187 0x183c3a78ee9015d 0x3b634380ae819b)) (q (w 0x2ba078c67911c1 0x83c05740f3838e 0x3f632e873a81ef 0x45e082810f050d) (w 0x4ac44a804101d1 0x3d2c411882d022e 0x30451040e98eba 0x1e9a08cca23143e)))) (q (q (q (w 0x1ac4341862b0e3e 0x1a3c0598a7a8247 0x199448840b38d06 0x2c04426880f005a) (w 0x2a3c32c809f0376 0x13c02386b10b6a 0x40598a3b015e 0x11e3bb8bd31272)) (q (w 0x2884027c30b015d 0x19640574047808e 0x11c0b28aa2813f 0x2a45104047981e) (w 0x37c09a40b38002 0x2cc55141278e7e 0x2ab43e287c31476 0x5da023cab3008e))) (q (q (w 0x53c46b407d80fa 0x4ee02382ca8167 0x2ba09fc67b015d 0x1a2c05741538d26) (w 0x5960ea80ae82c7 0x2ba0b5c7bf1149 0xcc53e4189841a 0x2ba019cac31522)) (q (w 0x3e1c561418b8642 0x6863e588d0831b 0xe2a0d2c695015d 0x24ea0d7c0af055e) (w 0x2cf455a41bb80c2 0x159c2af88b50066 0x35c59f895d108a 0x288c15c8ac30eae))))) (q (q (q (q (w 0x25943aa834b0376 0x1b5455b86c506de 0x71e1ff89b71976 0x16847038191130d) (w 0x211458383bb0b36 0xc6c16e8e2f1276 0xdf453e80330e06 0x288c0e3866313ca)) (q (w 0x1d5439a834b1586 0xdbc4b283631a96 0x2adc36b828d051e 0x6464db8cbb0daa) (w 0x6440e3c303015d 0x1afc5484191957a 0x2e920eac93b10c6 0x244c0d385a11376))) (q (q (w 0x157c71784dd0bde 0x1ac401987031cca 0x198c4f2837d14fa 0x1b5c55b81d50cae) (w 0xa3c3ae89790daa 0x2e6446b8285051a 0x21145838e07130e 0xdbc4b280d7167e)) (q (w 0x288c3aa8ac30696 0x17bc71740339276 0x16b421c41d58be2 0xa7436f41d78b7e) (w 0x24ea0ecc6e50dde 0x251a0d6c1ad160a 0x18820edc96d0352 0x2a340eece271bae)))) (q (q (q (w 0x1bb20f0ccfb1462 0x12241fe41e389be 0x29ba0f6c04b03d7 0x14b444e81ef8502) (w 0xf2c19c81ed03ca 0xce429681ee83db 0xf4419c8e4f113a 0x446441ef9a26)) (q (w 0x3b40f741f18152 0x16cc1fc41ef8672 0x7b60f681ef07f6 0x2ba0f7c7b514dd) (w 0xc740f741f38472 0x22940f8889d015e 0x7bc3dd89a083df 0x23144528f1f0796))) (q (q (w 0x23420f6c3cb03da 0x7de0f681ef82d6 0x7ac0578e8b0671 0xf2c46281f71396) (w 0x7e634880ae83d7 0x1f2c44e41fb9c96 0x7ac0f688d100fe 0x7f64e983ca83d7)) (q (w 0x24146b8846703b1 0x2bc19c869107f2 0xf2c0f589cb006a 0x8263e389a083b3) (w 0x2ec40ec842d081a 0x7ac4e581ed11a2 0x220a0ecc1fd0796 0x7f63e981eb80be)))))) (q (q (q (q (q (w 0x393c44e81ed11a2 0xf4468981d90d06 0x7dc53741d98672 0x3c944d041d983b2) (w 0x234410489d283db 0x7b44e5874105b6 0x395c057889d0672 0xc747cb41ed913a)) (q (w 0x22740f681f111a2 0x23420f6c9d3015e 0x229444e81f10f7e 0x82603f88c483ef) (w 0x822106c5c31139 0x7dc47381d90efe 0x7b4234846d08e2 0x3ec4ea4209913a))) (q (q (w 0x7dc473820d0412 0x11a4238846d027a 0x1846fb41f783da 0x11a4238846d03ee) (w 0x1f6453741f783da 0x83603f889c8413 0x824107c1f9182d 0x220c2da88d10672)) (q (w 0x834462889d03ee 0x7c4792888283ef 0x68e0d180ca83e3 0x2342104c0611105) (w 0x5ae44e816b03e2 0xb6c46887c71149 0x239c3a08339015e 0x22742388e6b02d6)))) (q (q (q (w 0x7dc0f6846d08d2 0x11c40b588e703d6 0x5ae0f6846d08d2 0x11a0f5c4d905c5) (w 0x540f641f180fe 0x7de5008bda83db 0x3bd2106c2c9072d 0x17ac0ea42118f7e)) (q (w 0x86e0f28b6883ab 0x12ea10ec75d1631 0xd9c3f741e583ca 0x4ae3ae812a844b) (w 0x852043c373010d 0x156462842158daa 0x8a639f82dc844f 0x1c32117c73f0d35))) (q (q (w 0x151c0bf42358aca 0x8de3ae87f082ff 0x50a077c73f01dd 0x1d7408341438de6) (w 0x32607380c8820f 0x932016c55d0059 0x15740c340e78ece 0x8e632d82d2830f)) (q (w 0x7a02cc7a500b1 0x37c1c3401f8aa6 0x9163af8272847b 0x2ba123c2a7015d) (w 0xabc0574249855a 0x95e34680ae849b 0x2ba12cc681015d 0x8cc05742618562))))) (q (q (q (q (w 0x98e14e80ae8467 0x2ba110c221015d 0x1e4057407780ee 0x1c603880ae80f3) (w 0x2ba132c309015d 0x8b4057407580ea 0x2be0ba80ae845b 0x114a0b6c73f02d9)) (q (w 0x5aa0bac57103d6 0x7f40b542678502 0xce42968e2f03fb 0x29bc234846d08e2) (w 0x1ed40b5426b84ce 0x15e403c845884df 0x54c03b8d1084e3 0x5ac3e6820884e7))) (q (q (w 0x8240c58a6e8413 0x9d61338a6e8413 0x9ac0ef862f0e86 0xf440ec833901da) (w 0x9ae5b1864283bf 0x38c0cb88a90031 0x203c0808f1d024e 0x25cc42689090bd6)) (q (w 0x1d9c15c8c251c8a 0x13c44188c906ae 0x15cc5cb871300be 0x37c0b581fd11a2) (w 0x7e43b68209119e 0x29bc01a88cd0672 0x90c256401984ce 0x114c11983cd1b96)))) (q (q (q (w 0x234443e84d91432 0x6429f85590aba 0x77c1338a6f03f2 0x5ac3cb81d90672) (w 0x220200cc209119e 0x6619c8019041e 0x29ba0efc40f0471 0x66452801904de)) (q (w 0x361c38d81f90f05 0x9d419c81d90e8a 0x76610485b701f6 0x7660ec857f04e9) (w 0x17c53741ef83de 0x5ac3e9888303de 0x22920ecc1d911a2 0x37c39c8d1b0706))) (q (q (w 0x22041ab8019118a 0x5ac10488cf03b2 0x7bc02788c883df 0x6820f7c05f1106) (w 0x64462816b0182 0x29ba00cc1d91102 0x27c00cc01903de 0x1baa0b5c26714de)) (q (w 0xacc48e41a18922 0x131c3698ba90dda 0x169c2db8edb12de 0x16dc1938a4b0b66) (w 0xacc0d08d2283b3 0x3b6c337891d0da6 0x16cc2d381d91752 0x6860cb85b712de))))))) (q (q (q (q (q (q (w 0x131c26985a71db5 0x263c5258ac10342 0x6862b38c9d15b2 0x238a0ecc7331ef1) (w 0x66c2ef81a10f5e 0x44c3268af30aa6 0x203c37a41ef9562 0x6820fec75b1012)) (q (w 0x377a0d0cab10336 0x1260248405011e 0x36c0a4802105ad 0x20fc1c48af681b7) (w 0x1cd406d87ed15ca 0x1d6c6ff88df0fee 0x8265388ab10aa6 0x11d41f48257185d))) (q (q (w 0x2b3c1e28a8b000e 0x94c0f48ddf0092 0x273c5588ae514e2 0x82457c404983ce) (w 0x1cd458b80db0092 0x148c27688df0fee 0x235458185211962 0x154c0fe875b1bfe)) (q (w 0x16dc41240499562 0x20bc02482068413 0x36c6588a710fca 0x1cd446a8b03162e) (w 0x1d6c6ff88df0fee 0x126558855303fa 0x2b3c787847d0c39 0xf145458209000e)))) (q (q (q (w 0x273c5588ae5080a 0xb5c06b896f1bbe 0x1c1429088d715fa 0x32c4538852309da) (w 0x23545818b1701b6 0x37fc46f87f70e6a 0x2ac42a981fd0eb6 0x4fc0f940498092)) (q (w 0x71c4fe40db81ee 0x3640d388fe81ef 0x3447bc87ec83fb 0x14f4222853681a3) (w 0x324c21983c2840f 0x20540b08461170a 0x1605d803f000a 0x8ec2fd84b50109))) (q (q (w 0x11fc1e380050b9e 0x21345d58ccb1802 0xa1c3f38b010ffa 0x202c0a6803f023a) (w 0x2ec06f822f029e 0x5dc5a38b00800b 0x53401f8005023a 0x2ec06f814f1016)) (q (w 0xb643848b70800b 0x1cfc0108023003a 0x2224424863a803b 0x7400281731036) (w 0x1cfc0a7880b029a 0x175c3d9400581be 0x2fd47a5827b1e0e 0x2c1c47688891092))))) (q (q (q (q (w 0xe3406f88171036 0x2b5c12c8a88803b 0x8041018dbd03e6 0x21545fa8633049a) (w 0x22b41c683591112 0x79c1aa8a490fda 0x173c36787b28043 0x8e665847f02da)) (q (w 0x80c0f9813f15ad 0x216c5fa824d0402 0x844788023111e 0x37c0a6805d03ce) (w 0x1fb4456838d0fce 0x8a010c3551492 0x211442688ed1756 0xb5c0108b788177))) (q (q (w 0x1fb4456838d0176 0x8639f80df0fce 0x216c5b188f50045 0x17c520402390a6) (w 0x80c01080bb806a 0x1d8c1aa802317ea 0x20ec1c687bf0572 0x1eca010c34f06b2)) (q (w 0x216c4768bf504f6 0x165c0b6888f110a 0x5c40b0846108be 0x1d8c06f801d0042) (w 0xd6441d838d1026 0x29c2fd401d869e 0x863ff85cf010a 0x8423d87a90bf5)))) (q (q (q (w 0x2d8c40f88a102e2 0x1c0419a8505111e 0x37c39f814d003a 0x1eca00ec81306b2) (w 0xf74380827b0b9e 0x332c6008bf50c66 0x2d8c58388ed05ae 0x7440588091732)) (q (w 0x45c41d8823071a 0x43c3b182b919aa 0xd3c06f873f020a 0x97c51b401d86b2) (w 0x47c2068a4b1476 0x3845cf8d768043 0x7400240238572 0x94200ec10b0356))) (q (q (w 0x3792042c24704c6 0x54c22d40a786ae 0x36a4176407980f2 0x98437740e18de2) (w 0x3b4377410f9236 0x44c2054117849a 0x5b626981ae823b 0x5c60b581530d49)) (q (w 0x2b2099cc7f0266 0x51406b89650b86 0x22544898a91033e 0x54c22d805d00ee) (w 0x261c7038859101e 0x5ce51181011276 0x5cc094812f02e1 0x71c51141338266)))))) (q (q (q (q (q (w 0x10401f812b02e3 0x2b043e68f3c8083 0x360c55f417392f2 0xe451e41af8abe) (w 0x8be0ea8e0e8413 0x34c409984cf098a 0x2b0c29f8d190832 0x2afc0d78a91027a)) (q (w 0x28f421686e1081a 0x16fc05641338412 0x342c45881448467 0x1aa406b81a70202) (w 0x1bb437789651d56 0x244c69e8ac10b86 0x116c1e9805d00ee 0x38bc21c84c508a6))) (q (q (w 0x2ad439e853f136e 0xdf4119824d02a6 0x2afc0998ab7000e 0x28f421686e1081a) (w 0x4ce0d78a910412 0x2afc09985ad0159 0x10b451e86e1081a 0x2afa099c1af1522)) (q (w 0x28f464581af80be 0x154c0d741338266 0x4ce51e81331546 0x4cc53e8567035d) (w 0x4ce51e81bb147a 0x26dc717843910c1 0x2ef45f68132835f 0x2fcc12f8ac08413)))) (q (q (q (w 0x4cc1d48ac30846 0x4cc56187c1157e 0x1eec0f88ac08467 0x154c55f8ac30266) (w 0x82449d82331546 0x7ec2118ac08467 0x4cc1d48ac30a7e 0x159c55f85511546)) (q (w 0x82449d823314fa 0xaa099c13317e6 0x79c091402b805e 0xb5416b8ac10696) (w 0xbe3a182b9014e 0x9601380250da1 0x2afa091c3510575 0x1cba0b9c18b02e6))) (q (q (w 0x1fc0564209949e 0x8ee35880ac8467 0x81c08083ab0255 0xe410081ff0b36) (w 0x35745ae845103e6 0xf4c21681331522 0x34c2103ca2309ee 0x38bc4698207045e)) (q (w 0xdf43b884190782 0x28f411984bd0476 0x81e32b86ef0916 0xdf469883c1045d) (w 0xdc31384bd07fa 0x1bbc24582070466 0x28f41268bed0cae 0x2c3401c403797da))))) (q (q (q (q (w 0x261c1c7810b033e 0x1c4548816b041a 0x24ec489856b00ea 0x9c4139845308ae) (w 0xdf436a841904a2 0x234c35886b91446 0x26dc56180ad12f2 0x1bb401b87790266)) (q (w 0x2fb451e824d0dde 0x9c401940378cae 0x86c37381810322 0x93432b837d0d62) (w 0x1c637088d312f2 0x1b8c36a8cbb0f4d 0x2cec66f898680eb 0x2a4474e89b506f6))) (q (q (w 0x94465d86bf0b42 0x1b9c07f86b90312 0x16c44b281a700ea 0x93409989b70e22) (w 0x4aa0c8c93b0f1e 0x259408081a71696 0x7fc2cd85b10a7a 0x1d43a5815d1522)) (q (w 0x6443288d0f0402 0x1dc420c82711276 0x1e3c27b8a2300e2 0x26dc056897911a6) (w 0x28f43bd86570266 0x13142678e2f17da 0x1c601b84dd1226 0x25e427b859b1181)))) (q (q (q (w 0x2b426284cf1c5e 0xcc1ed85348323 0x86c37381810b36 0x6441be83ed0d62) (w 0x195c056897911a6 0x110c26284cf1c5e 0x93401b8071089a 0x1d2019cbed147a)) (q (w 0x26943738e2f0f1e 0x8943588749049e 0x2ad430780ad12f2 0x198c334824d156e) (w 0x195c4db803314fa 0xce6458bed147a 0x352c01bc49d1d29 0x1e3c3c885331c5e))) (q (q (w 0x26dc3d387170e42 0x144100823680e3 0x335402e883b03e6 0x38f447f834f02a6) (w 0xf5c0cb8ac914fa 0x3bc126861b077e 0x1ae455a8b3b0286 0x2ae452d86a90d62)) (q (w 0x1cd43ae8797136e 0x261c46b8afd16c6 0xd2c06f885b1c0e 0x2e2c0f38b0104aa) (w 0x4cc67088df0fee 0x14411b40758072 0x7cc3f68201115a 0x25940fe805d0082)))))))) (q (q (q (q (q (q (q (w 0x133c2628e2f0b62 0x54c68686ef1226 0x2ad41eb824d14fa 0x7641e980250662) (w 0xd2c0f380750a06 0x296c06f8b011716 0x1d743cb89b71572 0x261c46b8b630fee)) (q (w 0x338446f885b1c0e 0xa2012c0390266 0x4a448988d10382 0x29f429e82e1025e) (w 0x1c46a5856b006e 0x1afc38b879103aa 0x13c409987a70b7e 0x26dc2e189650e96))) (q (q (w 0x15ac2d681ae8053 0xfc453e805d02a6 0x2cec697891305c2 0xd2c01486b90d6e) (w 0x170c4b280d7167e 0x381c4c380251522 0x237c42d88110fee 0x26dc561803919c2)) (q (w 0x25e464580330266 0xa64e4853c804b 0x2b40dd802502e1 0x440f64025984e) (w 0x125435740338016 0x10630580fd1e1e 0x37fa028c0b31bfd 0x86c5d1407180f6)))) (q (q (q (w 0xcc203ac6b10f56 0x140c1a58ad107a6 0x235c5b1814f1b9e 0x2a3407a88d903ce) (w 0x25c203dc22b1662 0x2ce1a5836f0452 0x1d614f866f00e9 0x943df87d91dd9)) (q (w 0x4a606b8aba81df 0x28c2097c1ab1575 0x7cc0e3865711b2 0xbe40958a308287) (w 0x2c1c46e81430402 0x4040a38809101e 0x3ec287802b1c42 0x25c406b84f1017e))) (q (q (w 0x231a015c71d1296 0x51c528880b001e 0x307408083d307d6 0x35c39a84f11c42) (w 0x2fe0e38cfa801f 0x28c441d83951ec5 0x5ec065810302d2 0x19c1a783591072)) (q (w 0x2fc11a812512ba 0x3c2b58a8d14a2 0x29d411580090036 0x35c39a824d15d2) (w 0xb1c00c400992e2 0x132c06580991462 0x174033891f1072 0x2a3452880bf024a))))) (q (q (q (q (w 0x35c39a824d0ad6 0x32a007cce912e2 0xa94518899102f2 0x388469d864117c6) (w 0x1c9c0158009001e 0x13c4115871d056e 0x25c406b8735049a 0x5e2004cce91296)) (q (w 0x77a007ca510782 0x1f9446182e110de 0x32c0828cd51072 0x1dc43ba8adb1462) (w 0x6e06b873514ea 0x107c376849f0a79 0x1cac308813f0106 0x204463588b50036))) (q (q (w 0x40446f88d711aa 0x494463877d007e 0x124c00480bf001e 0x1ae435b85ad19d2) (w 0x32643d38c630d52 0x1d2c03f822b0faa 0x1cd4126812f09e2 0x252c2e1897101ae)) (q (w 0xec550803901de 0x1f6452680ad0762 0x943e580330f7e 0x257415c8f2c8013) (w 0x1ac40bc400f81ae 0x6e32b82830312 0x1745188b9b0299 0x195c00d81f3038e)))) (q (q (q (w 0xd2c65d80bf001e 0x170c4b880d70012 0xe4126812f0456 0x2934056803b1542) (w 0x252c3e580330fb2 0x2601287bf01de 0x29440bc85bf0c49 0x6e38f86571c9e)) (q (w 0x33a4041841f0c95 0x54201fc5bf0057 0x7cc48f82010996 0x4a4092805d00ce) (w 0x235445a824d151a 0x1bba04cc7350efa 0x2642628d790126 0x2b6c73885bf19d2))) (q (q (w 0x8ac7278c63007e 0xcc01c824d025e 0x1c5c077894b0f96 0x6c3c8878f0e3e) (w 0xec401d8aa10012 0x1efc05687d9149a 0xdc014403f804a 0x40c46182388053)) (q (w 0x1e846858839085e 0x132c01486a90d72 0x19438b8a750926 0x1fec033891f0202) (w 0x235c46a8afd116a 0x4a43be81251c7a 0x318c56d8e71151a 0xfc076813f02a6)))))) (q (q (q (q (q (w 0x1cd4004878f0036 0x13c4097824d0072 0x8ac3ea803b1542 0x2b43ec8a4d0762) (w 0x943df80ef1296 0x3ad40ab8a308013 0x62464b401b80f6 0x6c01c4029827e)) (q (w 0x14dc29c85f31676 0x119c27f87770b2a 0x1c842e2895108d6 0x1c7c3c882510052) (w 0x54c7dd401b8e2e 0x39c45988e3c807f 0x6c12881010052 0x8ac38b871f0f22))) (q (q (w 0x25c40d589510e66 0x93401f894b0b8a 0x1d543d3401b8d6e 0x1d4598407b82ba) (w 0x373c631409394a2 0x235c1a58b631932 0x1ec05f8dff001e 0x25441d8822b0036)) (q (w 0x17144b880ef1296 0x93401f8093151a 0x2b400484ff0d6e 0x1f2c01987d9149a) (w 0x1b7a007c0250f7e 0x121437786eb027e 0x2934126800f0482 0x119c01287bf0fb2)))) (q (q (q (w 0x2642007c0ad0d6e 0x28c4080810b032a 0x53c40588d31a0e 0x171c1a585a10356) (w 0x1ec64c897112a2 0x1e3c2d8828f051a 0x1bbc2508ce90dbe 0x8ac35880ed0dce)) (q (w 0x6e12684ff1296 0x80411b827f0725 0x6c4092805d03e6 0x2ba44c88d0d123e) (w 0x235445a8a4d049a 0x237c3fb8b3f02a6 0x8ac07a81e71bfe 0x3d405981e90346))) (q (q (w 0x293454688d31462 0x1fdc06f860b0e66 0x373c1158dff11be 0x37c6ff88d716c6) (w 0x5e401c822b0066 0x2b6c738801b18c6 0x3bc4a580ad0f96 0x1f64526800f0012)) (q (w 0x235a00dc0250f7e 0x71c51888d90212 0x37c526822b0cd2 0x24e115850280f7) (w 0x264408085ef0a79 0x247c0d880cb1216 0x2d8c04983d304e6 0x1ccc11588d911ae))))) (q (q (q (q (w 0x14f2049c4f701be 0x13dc080810b043e 0x1864665823e8133 0x2e645b18b070da2) (w 0x341c093880b1012 0x25c2059c2b901be 0x26405981ab0b62 0x28c467d8ce90126)) (q (w 0x2a3446983c10832 0x1d4631803900f6 0x3c126801b0ee2 0x3bc4a5800909fe) (w 0x29340568ae90762 0xcc3ec87bf0456 0x1f5457880250f96 0x5aa004c0250f7e))) (q (q (w 0x360068013002e 0x146a007c5b90b52 0x235c5d18e711662 0x7341a58dc7029e) (w 0x131c3778085124a 0x2a342ad85bd001e 0x2a843cb80330012 0x32fc07686b10f82)) (q (w 0x1e45f181d28027 0x2efc2de853b09a2 0x2ed413082630dbe 0x35443481150b52) (w 0x3b4009857109b2 0xea403f84bd0012 0x102009ccbf0f82 0x2bf445a8c291a56)))) (q (q (q (w 0x235c46a88dd16c6 0x10dc1ff80a2802f 0x237400b8c2908ee 0x156c399851b11ae) (w 0x1f5c3cb85751922 0x1f047388adb14ea 0x1fc25e800f0bd2 0x2ebc6de40178012)) (q (w 0x5c4a5801b90c6 0x1f0400485bd12e2 0x29444ee8ad11ce2 0x191a00bc7c1151a) (w 0x9609f86ed0442 0x48473c82890141 0x5f42ba884b0842 0x92020c5e9083e))) (q (q (w 0x16a40078083098e 0x12f400480170b72 0x1b7a00bc7c100fe 0x54c01f86e504c6) (w 0x2440a98d5c804b 0x15c43cb80330b72 0x4c00b803f89b2 0x12f43e08cbf1542)) (q (w 0x287a009c00900fe 0x5e51c80010152 0x6f400080a91d9d 0x235c431407b8012) (w 0x235c03582368107 0x156c39988d9071e 0x124c0728b670cc6 0x17dc4e28a43149a))))))) (q (q (q (q (q (q (w 0x32440df897b002e 0x12f4007807b0aea 0x2ce4009800900fe 0x1ae0098a371482) (w 0xd645b18dbd01d5 0x1ccc6ff805111ae 0x364331855b00a3 0x24e5dc8e4e810b)) (q (w 0xcc076816500b2 0x2d8c04140998f2e 0x26400d8a3e8107 0x198c035892f010a) (w 0x290c51b8a41138a 0x4c00b85f71466 0x3c26384931ce2 0xe2035c00900f6))) (q (q (w 0x271c4ab8c7500a2 0x16c001892d143a 0x46ca80a902ce 0x16f4007849300d6) (w 0x5c03f84bd1ce2 0x20a028c0090026 0x24bc3ab8dbd0cd2 0x293451b89c5147e)) (q (w 0x6c512406b8bee 0x33ec4968a1d12ae 0x1ac00080a901a6 0x3c5d186d30082) (w 0x1fc25e80510b7a 0x1ec0048013002e 0x13642b880788037 0x31c04c40418012)))) (q (q (q (w 0x5d46ae805d07a6 0x24bc2af8153025a 0x1ec26c80170082 0x2442dc85710b52) (w 0x21fc0cb87970066 0x1fc25e801b001e 0x3c2019c0090026 0x242a020c5e90da6)) (q (w 0x7944968c751c16 0xcc0008d950152 0x4040cb80411ce2 0x16f4007853b10fe) (w 0x4c00b807b0036 0x16d403f84bd0012 0x91c37740138012 0x10fa00bc0ed0d6a))) (q (q (w 0x6e25984df0c9e 0x2cda019c01313f9 0xd2c1df81970196 0x1d6412582b912ba) (w 0x2b6454f8949145e 0xea400980090bee 0x1c2020c7350066 0x2a7c4a48acf0eb2)) (q (w 0x1d640ee405195b2 0x2b644a48a2f131e 0x1c601c803280d7 0xca03cc013188d) (w 0x71c019407b80c2 0x2c0c08d80488107 0x4ac74f827711aa 0x236446f885b0226))))) (q (q (q (q (w 0x72c1b040498a9e 0x2c0088018810b 0x1fdc63b4019802a 0x237c518894b12e2) (w 0x39c4020877d0f6a 0x4c08840a18e6a 0x252c77e83be8147 0x72c46f8a311542)) (q (w 0x104050877d0f6a 0x39c4019800900b6 0x22020c7350146 0x2a8202dc0130e2a) (w 0x2a2a050c013193a 0x2b60098a8d0f6a 0x93401980610081 0x2812020c0790066))) (q (q (w 0x146028806b01da 0x48c1ad8cdb1ae9 0x37c5c58b010406 0x252c15c823719b2) (w 0x1ed45748a3115b6 0x14439a80031ce2 0x235c42d87f716c6 0x4c03d851b11be)) (q (w 0x28c73880790066 0x2b4050855b0032 0x2472020c04106f6 0xb844c7834b1a5e) (w 0x381c15c80d71cfe 0x2bdc517894912de 0x2b403c80330026 0x1df446f881110b6)))) (q (q (q (w 0x14673880a30e6a 0x28c44a58c7712e1 0x237c3fb80510f6a 0x39c405187350efa) (w 0x14602080090b6e 0x32059c01314a5 0x159c02840bf8b66 0xcc05680610166)) (q (w 0x169c648800c80a3 0x31e2b481c50b4a 0x1ac3da81e11321 0x2cc05180ad0026) (w 0x28bc3da8cdc80d7 0x5ec06384bd1d3e 0x37fc46f885b00d6 0x4c00480b30ace))) (q (q (w 0x39c405680790066 0x1061bd80410146 0x102035c01302b5 0x1c4019805100c2) (w 0x169c05f40418106 0x2ca028c5691922 0x17b4006406180f6 0x5c56740718b4e)) (q (w 0x1741ff801b0f92 0x80408081f315fe 0x8dc10e85eb1676 0xefc703837b131e) (w 0xd2c0f3885b1852 0x257407a88df11ba 0x159c00c800911b2 0x16c57b8757015a)))))) (q (q (q (q (q (w 0x4f400980a10496 0x934020813f00c2 0x6e15c803300f2 0x140c0c784350115) (w 0x2eac703898f0b42 0x21144268b07101e 0xcc1df834b1602 0x92c57b80ad0ace)) (q (w 0x1ee030813d0026 0x2f740cc85ab12dd 0xc41da826c8107 0x2cec06186b50c5a) (w 0x1ec041898f0063 0x5b4127800d0bca 0x64004801b14e6 0x2bdc05680610ace))) (q (q (w 0x4fc02d80a10026 0xcc03c824d0082 0x6e01980130ea2 0x2cdc5ee80f7145d) (w 0x242fb801b032e 0x2b42b380330752 0x18400980a115ee 0x7c471851c8037)) (q (w 0x12446c87af03de 0xcc1d480090bee 0x159c020863500f2 0x13fc0098af7015a) (w 0x18425e81130036 0x1b540c480fe803f 0x20044b783ff010a 0x159c00c8009012a)))) (q (q (q (w 0x4c57b8061015a 0x1e41268041027e 0x8540c240498066 0x183c09f86d50312) (w 0x213440781a080f7 0x25bc06b8b3f174a 0xd2c024807b010a 0x18d41d485f7077e)) (q (w 0x2b42b380190082 0x12f4089824d15ee 0x14400f8a7300c2 0x2403c80130036) (w 0x78c48e40498066 0x52c3d9819f0d8a 0x177c75084310e02 0x225c40781131002))) (q (q (w 0x3a7c42d88f510b2 0x263c0668b3a80f7 0x29cc024837b00f6 0x2402884bd003e) (w 0x18405685670032 0x6c0098af70eae 0x1e41268041027e 0x35c585401b8066)) (q (w 0x2cdc4b7810b071e 0x17dc00d81970396 0x159c01983a90012 0x2bdc3ab80ad00c2) (w 0x4c01987510026 0xf5c1ec80e88037 0x20443fb8b630a06 0x236446f88d710b6))))) (q (q (q (q (w 0x2b42b380410c6a 0xae400d87b514ea 0x7e03080df00d6 0x2141a5815512e1) (w 0x1260858019077e 0xdec08385ab12e1 0x1ed401980090092 0x137c48f404980d6)) (q (w 0x1aa4407811705c2 0x25c45808231109a 0x241df80850696 0x18405685670032) (w 0x1e4126801b0f6a 0x1244c880310066 0x5b4307802b0052 0x1dc406f801f14a2))) (q (q (w 0x64004805b0142 0x1ed405680610ace 0x934020813f0036 0x66035803300f2) (w 0x2c1c0f982010255 0x31dc0a0884500ba 0x44c5fe801f8572 0x13fc028803b097a)) (q (w 0x2b42b380090032 0x4fc00d87b500c2 0xcc03c824d0082 0x19c504401980d6) (w 0x72c0e88971123e 0x2403582b90032 0x18405685670066 0xcc0e3801b0f6a)))) (q (q (q (w 0x7aa00cc0330072 0x6e2be86070b4e 0x21fc366848f0019 0x12ac00640298ae2) (w 0x15f42d9801b0d9a 0x1bb46e5802900b6 0x13640198153049a 0x640048013188e)) (q (w 0x2bdc5ee898e8057 0x42c1ae8ba48063 0xc43da899112e2 0x65c0508e830abe) (w 0x73c05981c50396 0x4c288806b0056 0x25ba018c0330012 0x10657b898f0baa))) (q (q (w 0x311c0a9824d003d 0x1ed401d897100a6 0x12c25e85530082 0x2cc00c851100d6) (w 0xac0e581c5039e 0x13fc00980330012 0x2601980390062 0x306c03884ab0be9)) (q (w 0x4e2d986070d9a 0x5aa00cc09d0019 0x2e00a800b0022 0x24ea008c3dd0d59) (w 0x13ac465401582e6 0x1214229401f857e 0xae1f1856b0832 0x6dc04480190169))))))))) (q (q (q (q (q (q (q (q (w 0xc61b781c88033 0x22400c84cb0019 0x21c59d401984c2 0x16c40188019045a) (w 0x393200cc00b0492 0xc63b681a50e82 0x4e2019c04f1455 0x3b4784404187be)) (q (w 0xb4456683d303ce 0x2e6406f8c151352 0x132426a800c8093 0x14e0b0816e801b) (w 0x16e0168c4d1941 0xefa030c5b51539 0x2afa035c1b90736 0x135c672407996f2))) (q (q (w 0x1ee04d82a10326 0x20e00080a91459 0x3be4408801d028d 0x156406b81ab114e) (w 0x35d40138b8a810f 0x13ac1ac8b99160e 0x9640158ce4804f 0x1f46b4402b9a62)) (q (w 0x34bc0e0834b1976 0x17ec25984bf1236 0x20443d78819114e 0x6ac0a38b0b1016) (w 0x2c06b80bd131a 0x1ac424b883c80fb 0x1642044c24d01da 0x2e6458388b5048a)))) (q (q (q (w 0xae44058809101a 0x70403d8cba8117 0x53448d805d1a5e 0x4143f6808b05c2) (w 0x29b4570807d0202 0x35c05e898d0ece 0x2c15c81ab01ce 0xdc38b853c80f7)) (q (w 0x16fc41e87a719ca 0x2c2c65d86b90202 0x13c41bd839b1676 0x1ea045c00b0e96) (w 0xae454480ab0cba 0x22c0448acd0e7a 0x35c3b380bd131a 0x1ee126896d0356))) (q (q (w 0x75c69c86a51a59 0x16fc0a980898b5a 0x2f44c6807b0ad6 0x1ee005896d01ae) (w 0x2561ec80651325 0x74585837b00f9 0x29b45708519012a 0x9a03ec0d70356)) (q (w 0x202c4048389071a 0x51c585813518aa 0xae406b81ab1bc2 0x2b32013c73f0ece) (w 0x741a580230436 0x1f45448027000a 0x146405e807b153a 0x35c0d58a6d15c2))))) (q (q (q (q (w 0x340457a876712da 0x2c2df8088804f 0x17641c7803c80f7 0xae406b81ab1c0e) (w 0x263457a810b0e7a 0x54c5368ae100f6 0x340401ec007159a 0x14fc6b685631992)) (q (w 0x102c4b68767004e 0x1e44a38abf15ae 0xa4404d84e0804f 0x1b543238c6d0dda) (w 0x86203dc13f0312 0x191c29e82010202 0x20f458d8ce5083e 0x1ec65d8d2f0b7e))) (q (q (w 0x4fc3b884f10116 0x71c51687630572 0x2afc6b68af5049a 0x1f454e407b8016) (w 0x6ac5448d6d00f6 0x28b43b180d7157e 0x246a03dcaf5038e 0x9cc2fd8dd5096a)) (q (w 0xf743d7835909d2 0x2c2c0938c5507a6 0x2b34011801d1bc2 0x332403a873f010e) (w 0x1ec20c802b153a 0x71c51682b90ec6 0x6ac5368ae10a32 0x251c4b680d7157e)))) (q (q (q (w 0x2c03c802715ea 0x158c01e8cc8803b 0x1d8c05e853f1ada 0x744c681c7145a) (w 0x251c4b680d7157e 0x2bd4778807915ea 0xf040c0401d957e 0xdc29a859502a6)) (q (w 0x6c458586b90202 0x37c48d837b1676 0x641df88e70ec6 0x339457a8a9d1992) (w 0x170c0dc85b100d6 0xdbc1268abf128e 0x2c00e80790b8a 0x8e05e8af48033))) (q (q (w 0x9e06f85c31539 0x2632015c5c31991 0xac01380190046 0x102c4a38abf003a) (w 0x6655f819d011a 0x53c002880b1a0d 0x3792002c1ab01be 0x761ae80d70ca6)) (q (w 0x2bb400c808319e5 0x2d8c58380e08047 0x2922013c80b1012 0x2c59d40238046) (w 0xde0058d648057 0x16201ec00b0121 0x2c04240598016 0x246c26f81168017)))))) (q (q (q (q (q (w 0x39bc6de82e1159a 0x2d143548051153a 0x17dc3c38e070f3a 0x2c1c1ae80230e72) (w 0x21345d5880f108a 0xae41d087f711d6 0x64524808315e6 0x2a035caf5128e)) (q (w 0x1bb4742802b0dae 0x9340768f15002e 0x8043238e84802f 0xdec56b82eb027e) (w 0xd2c3cd83bf01fa 0x216c3fb88af1602 0xf5c281888f1116 0x20c5798017159a))) (q (q (w 0x37c73782b9049a 0x25b40e58051153a 0x29240118a8900d6 0x2bd43b189470032) (w 0x20ac1eb8f4a802f 0x2d8c4a180d10a06 0x214c013808f1732 0x2634703810b071e)) (q (w 0x1ce45368af5002e 0x39bc15c808315e6 0x72c0288a9d01be 0x8c544806b12da) (w 0x102c4a380191492 0x1e1c5e740179492 0x2bcc51682b915ea 0x1aa40258a9d0106)))) (q (q (q (w 0x372c01481cb12da 0x5c26c824d02a6 0x71c00c8a490046 0x24cc57640179492) (w 0x62013c0170047 0x16f400c402b80c2 0x131c016810e80a3 0x39bc0248fdf1016)) (q (w 0x6435885b5153a 0x3b45448947002e 0x1eec00b4049804e 0x12402b406195ea) (w 0x12600b896d06aa 0x2b5c12e865d1a15 0x79c39780db0ffe 0x5dc1308a2d057a))) (q (q (w 0x19c28585d105a2 0x22bc02e8b1b00ca 0x222c66787f7103e 0x1146de83d7111e) (w 0x251c06b8a8914da 0x2bca022c73d06aa 0x114015806180c2 0x25b40ed8049159a)) (q (w 0x15a015c027002e 0xac00b80190b7a 0xac01b8fde8057 0xde01582570032) (w 0xa4c51683830b99 0x37c39f8869006e 0x25b44a3804b153a 0x9c57a801703b6))))) (q (q (q (q (w 0xd7a01bc0190056 0x13640a98037007a 0xac2b8804b004e 0x3e8402880610032) (w 0x2cbc00bc01715ea 0x62011c0230033 0x16d402b40279efa 0x246c0af898c8057)) (q (w 0x17a4648884b037e 0x29b45708fdf0926 0x15d44b683550046 0x20741bf8057002e) (w 0x142c422884d160e 0x25b40158a9d01ca 0x9c55f80190572 0x9e00b8b5915ae))) (q (q (w 0x3e82015c3b30031 0xac57a80190b6a 0x2bcc3238fde806f 0x2c1c5e587bb0402) (w 0xdc54e850b108a 0x4fc5168af50572 0x8c00b802704ca 0x5e015896d0032)) (q (w 0x16f457987bb0031 0x5e0158af5002e 0x146402f8f4f1421 0x33643ed8d748033) (w 0x8e15c885b0fee 0x5c2b98bf30031 0x9e02f80168033 0xae17983bd15e1)))) (q (q (q (w 0x3012013c0271e9d 0xf63b6803782c6 0x11633086671589 0x12602f85b51a99) (w 0x17c01a820b1481 0x1aa465988ca80a3 0x4407e83c70696 0x22bc4a18b011b4e)) (q (w 0x222c40887f7116a 0x140c020888f110a 0x1cfc06f855d0c16 0x28e45218a3f1806) (w 0xae401a80450e82 0x7fc6e640118ece 0x181a02bc1331522 0x247c2f581c3001a))) (q (q (w 0x2774612805b1322 0x2b0c55080b10aba 0x1143b380110f8a 0x1f1450b400d806a) (w 0x14402f800d1462 0x360278049007a 0x17c0068593125d 0x3600b8019004e)) (q (w 0x25ac44787f70a15 0x28ac1eb85bd0a06 0x15740b1804f1596 0x291c54d8b5501be) (w 0x1db402f8945157a 0x6400b800d0092 0x1f447ea400d804e 0x1e52008c64d00be))))))) (q (q (q (q (q (q (w 0x19340088af100be 0x360068027002e 0x7c12281231ae9 0x1e1c3af87390572) (w 0x29f2008c8b501be 0x9c00b800d00d2 0x6a40a78c36801b 0x5a00cc0df06aa)) (q (w 0xbca006c00d0316 0x7e018818d0062 0x2d54326805f1fa1 0x15dc3b6801f0bee) (w 0x7c0064027834a 0x2d542a1401f802e 0x17dc5aa86548063 0x15dc3b68027003e))) (q (q (w 0x7e0068017034a 0x342168bf3023d 0x2d543224027803e 0x7c08f80270bee) (w 0x6942bb842d0eda 0x1522006c00d002e 0x250c5d5872d0926 0xb544ac880b109a)) (q (w 0x89c1a58005029e 0x28e44e8873f01be 0x28cc28c81fb0ada 0x17c51b85631486) (w 0x3f2402f8a0f0572 0x24bc51e805f149a 0x1522002c52d00be 0x14bc3778e610996)))) (q (q (q (w 0xd2c48386a904c2 0x22bc580899b01fa 0x223c44587f710f2 0x28e406f8c031b9e) (w 0x24bc51f856d0cba 0x17c0fd87410042 0x7e437085190f2e 0x1405d87e10bee)) (q (w 0x5c02f8378803f 0x7e00b800d003e 0x7c013c05f1f91 0x28440fd401f802e) (w 0x42022c51900be 0x221444587f703d2 0x140c06e8853111e 0x37c60180c904d6))) (q (q (w 0x197460b8a390aba 0x290c5268a3f0c16 0x17c51b892f1482 0xd417282b90006) (w 0x114326800503f2 0x5c006801f004e 0x463418c16800b 0x178a00fc0351789)) (q (w 0x18f43e3849b184a 0x10d438284e90bf6 0x141444f8433085e 0x2eac0c3814d0a06) (w 0x213440588a1116e 0x224439f8b01029e 0x1d9c17280030366 0x9c06f8890804f))))) (q (q (q (q (w 0x27441ab8c48804f 0x7e00f80270696 0x4400f804f1815 0x1f1c546401f8a32) (w 0x7e00881f7003e 0x193400c852f0189 0x100c31e87bb086a 0x1c1413084930d96)) (q (w 0x140c28289130e5a 0x203c5d5802d1286 0xbc422884d116a 0x1d7c55c81330d06) (w 0x1cfc01a852d156e 0x29f454881ff1a6e 0x14b4008801f1586 0x4434c894a8023))) (q (q (w 0x3e6c41d40118a5a 0x373c6668cd5111e 0x27741a9834d0156 0x2b4401382b901be) (w 0x2ba45468a311542 0x13c00187c715b6 0x7dc0d980350a32 0x8a00cc011041e)) (q (w 0x216c45a824503d2 0x221444580411166 0x7fc15c8383111e 0x182c32e83d70ebe) (w 0x2ae45488a2300ae 0x2b0c53e8ab714b6 0x14fc2b9804f156a 0x83c008803503f6)))) (q (q (q (w 0x1fdc722401f8032 0x140c027888f1462 0x2a842ae80df13ba 0x7c32687bb151a) (w 0x460088019041e 0x1f1c49d85730061 0x1db40fc80111296 0x16002800d002e)) (q (w 0x1b84010840d06f1 0x10b400b8519001a 0x1746a44011800a 0x281c50c810b1c0e) (w 0x122c15c8bcf032e 0x9450b86a90052 0x14640108787009e 0x97c09b84d9149a))) (q (q (w 0xd42bb868f0a5a 0x10340258a3901be 0x1c4c72f86e1085a 0x4451e876d0c72) (w 0x1b84002842d081a 0x3122008c017001a 0x9200cc7d304be 0x1c4c09b848f1cbe)) (q (w 0x1cc26c86390a5a 0xd400c864d041e 0x15dc347825f0eda 0x44370842d081a) (w 0x4600b800d000a 0x4449789771295 0x14216840d04be 0x62c00b800d0dc2)))))) (q (q (q (q (q (w 0x4c45574005802e 0x20c0c1400d800a 0x2bd4576800d157e 0x3eb455740119492) (w 0x1f140084017800a 0x552008caf515da 0x16dc4b6401981ae 0x860e38a48803f)) (q (w 0x140374023945a 0x1ebc4d382e6804b 0xe8468d88450f5a 0xae439c80d706ba) (w 0x251c0da801f004f 0x84455f8a89080a 0x2bd42058005155e 0x2b5c0128af31492))) (q (q (w 0x1943d78b12804b 0xe840a08d1b108a 0x7c15c873906ba 0x2bcc31a81b51512) (w 0x28b40028aaf00fe 0x35c00f4029928e 0xa457a401f928e 0x3455f81c7003e)) (q (w 0x304200fca49004a 0x2d1474f8b01049a 0x23a40bf8859109a 0x1cfc5248011145a) (w 0x2abc0cd894701be 0x7c54e81c7000a 0x474544817b1492 0x145578a49128e)))) (q (q (q (w 0x28b40528fac803f 0x960028aaf0a9a 0x944b685c31a01 0x5fc0cd4025928e) (w 0xa40128a9c8053 0x145578947145a 0x1c2be8012804b 0x35e4742401389b2)) (q (w 0xbdc4b6824d0016 0x4c54e85470572 0x14557801102a6 0x2e0418af3128e) (w 0x2a74005837b0479 0x251c55781530026 0x20c0028a2d0022 0x29240128abf168a))) (q (q (w 0x2e010801f02f6 0x2bd2008c35d0031 0x25b42db8a9d17e2 0x2c4c6810d0022) (w 0x2bcc4a38005155e 0x29240068abf0106 0x147c20540138046 0x1ce4005898d15ea)) (q (w 0x16dc4b6835d01ae 0x2abc0098547153a 0x20c5798947000a 0x2e524800d157e) (w 0x2c006cf81002d 0x2c0c6dc82d48017 0x52440588091732 0x5e07c8fa08027))))) (q (q (q (q (w 0x2e0068b2f0015 0x3657980831491 0x2c00cc00503e1 0x2af405b8ac2803f) (w 0x86005801f0056 0x252a011c1131659 0x292a012ca4d063e 0x3032015c949063e)) (q (w 0x1451d800b000a 0x17dc00c864c805b 0x178200cc00b0042 0x148444d84ed0d92) (w 0x33ac17380110f6e 0x154420280130412 0x44c51b8db11482 0x211458187391a36))) (q (q (w 0x17c1ae80d71bca 0xc60485f7006a 0xb4005801905e2 0x13c00540038042) (w 0x2c02780028023 0x4e5e989388007 0x1932001c00316dd 0x1f4400c402f83e2)) (q (w 0x28aa020c0030063 0x2b545568a870046 0x2c01a80050082 0x2a001c0110006) (w 0x4600285f7005e 0x1044a2818b0015 0x8400582fd0006 0x8e39c8b108007)))) (q (q (q (w 0x2562017c05f0015 0xc4b5802f0062 0x1060238ab08007 0x2c02f81f11495) (w 0x16dc0104045800a 0xbc51c40038006 0x37c01140498006 0xb400580bb1812)) (q (w 0x2dbc02780190092 0x8400580690016 0xc4005802105fa 0x326c3f180328047) (w 0xbc41ab803515aa 0x1455680031536 0xbf400580230032 0x8c5ba80210016))) (q (q (w 0x1eec02040038016 0x66002802d0016 0x6600c80051565 0x2c00281f1145d) (w 0x11401784228043 0x8c0178a4c8047 0xb62db89588047 0x9e2a88405004e)) (q (w 0x35d4409808100a5 0x69c00e80630fce 0x2114583835d01ae 0xae41d0884d103a) (w 0x70c10b845a803b 0x81400e890700ee 0x13b42778b0705de 0x21144bd8389071a)))))))) (q (q (q (q (w 0xe8428f8d1b1c4a 0x28cc39c80d706ba 0xae43c387651486 0x28fc305802d09b2) (w 0x285c0138a37000e 0x2d5c3b78a4d1702 0xbc51c8a410afe 0x6401a80450046)) (q (w 0x1e005800303f2 0x6451e80291f91 0x760058007005e 0x28dc2c38d7f1531) (w 0x29044bd8a071e6e 0xbdc4ac800b006a 0x151c0cd8a170572 0x2fc452640238032))) (q (q (w 0x642a38a170046 0x13c00e8007005e 0x170c0d640078016 0x2c7200ec13d028e) (w 0x7d4099801d01ae 0x216440787c71522 0x44c003800b185a 0x9a400c401d8032)) (q (w 0x8400ec01d000e 0x1c00e8a230fa6 0x18345968866803b 0x1c0058035000a) (w 0x2ff2010c0190226 0x2d5c3dd8e1b165a 0x44c005800303f2 0x193410980070032)))) (q (q (q (w 0x17dc00580070042 0x4400e4021803a 0x8e06b8bfc8023 0x65c4c880710035) (w 0x16cc0118055190a 0x1ce400c87bb151a 0x1a00dc00706ae 0x84008801b0426)) (q (w 0x98c5df401b803a 0x33a010c45b03e6 0x17403b81450b6e 0x203c17782010042) (w 0x29c422884d160e 0x13642d98c1b0046 0x1eec01d8a8d17b2 0xc0fc8b570e32))) (q (w 0x2c01a8fd3000e 0x14fc08982b9003a 0x1e5c00c801b0aa2 0x84c00840038022) (w 0x7d2001c003000e 0x28c400385f7003e 0x13c00e80030016 0x38016))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,139103321989175),(1,65976335245337),(2,14429388853),(3,65974993068057),(4,121),(5,16643981365),(6,1117016410968490048),(7,16980385998),(9,117655797940248),(10,123159664394264),(11,9150598488132363944001),(12,8053768245),(18,136897653899288),(21,1135044003617046552),(27,136905708314840),(28,1581108),(30,136904567357655),(31,76473450448213247832785097),(32,136903559970902),(33,16979255381),(35,139104932773974),(38,3210116310531607797785),(39,2039991),(44,76473450466218299956371508),(47,2040001),(54,1121530463808921815),(55,139104865665144),(73,9335137996365947699364),(75,9187491975730027036737),(76,9335137994715271127092),(79,2039860),(87,1253428),(92,69824827531329),(96,123703179010133),(113,84628054292730935486103572),(118,16175145189),(121,1499188),(140,7896161326732369723446),(157,16980295766),(172,16712114228),(178,15369281588),(197,2039961),(205,8322211925),(206,16644571233),(237,9150287705672744706081),(248,16980582614),(273,14362001472),(301,9150598488138068787264),(304,16174686353),(381,1139547059529613432),(437,102762421305909871135760404),(662,1121528813736173783),(804,139103322095700),(806,138555176222816),(920,6510272577),(1191,9150287705672744869909),(1228,684594977820909592),(1255,138552828133500),(1411,3383607),(1421,9150485859658302169097),(1457,3416405),(1463,8053587992),(1639,26599504284276740992434184),(1719,93696104744499372198453273),(1847,1117009261793714201),(1976,1116998269227999352),(1979,1116998269227958385),(2050,136902083084340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2712254 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0xc00380b90031 0x440268a308023 0x13c00180070032 0x7c401540038016) (w 0xc00580250f72 0xc0098731000a 0x62c49b4007800a 0x24bc04b894a8023)) (q (w 0xc00a818b00be 0x44003800b000a 0x2dba003c0030016 0x62c4cc40118006) (w 0x4c00380110016 0xe00480050006 0x3a002c0ed0125 0xc0574007813a))) (q (q (w 0x4600180388017 0xf200ac00301e5 0x2457980198ada 0xe400c819c8037) (w 0x16d455f401d8006 0x6c0048019003a 0x660048af300de 0x6400dc003013d)) (q (w 0x640088f708033 0x660048af50012 0x6200ec0111491 0x67200cc003013e) (w 0x66c020401f8022 0xc04f801e8043 0x8e0018158803f 0x162012c0032009)))) (q (q (q (w 0xc0b240278006 0xe00180988053 0x7c004801b157d 0x192426380028057) (w 0x9a001c019153e 0xa4002800f098e 0x24579400581da 0x1eec015852d000a)) (q (w 0x3e0048af4800b 0x16015852d000a 0x273c09d80430005 0xac00287bb0032) (w 0xc00d8af48007 0x2400e40038012 0x16015852d0006 0x4400c801b04b5))) (q (q (w 0xe0158003000a 0x163b68573006d 0xc015800915da 0xa600d8aec804f) (w 0x2a6c0138aad0182 0xe00c802b0006 0x28b2013c0091459 0xa016c1190036)) (q (w 0x4451e402f8f8a 0x3dda017c01f005e 0x243db8af30002 0xbe01780050006) (w 0x2a72018c64d15e5 0xbea019c0190036 0xcc3db89cf0042 0xbc00180190012))))) (q (q (q (q (w 0xe00d800915ea 0xc5118005004d 0x7c00c802d003e 0xfa001c0150006) (w 0x2b32002c0030b6a 0xe00180090036 0x251c00cc02300d9 0x24009800b128a)) (q (w 0x16f4018400b8056 0x1c246b740138bee 0x20245b18b0706d6 0x25b44a780e31016) (w 0x16d454e8e6f0026 0x14544813d0216 0x4e2fb80310036 0x9840e180070169))) (q (q (w 0x6c02e8b1b09be 0x3641eb8ccf000a 0x25b40ed8a9d1cde 0x4c4c685bd0b6a) (w 0x4f400d80051512 0x2c00185f70062 0xe01580090ec6 0x400180251491)) (q (w 0xac2fb80090062 0x6c00a8a2c8003 0x2aba000c0090002 0x17dc0188001008e) (w 0x63dd80090056 0xac00c8009003a 0xc00082228007 0x400480288003)))) (q (q (w 0x4400b8a488003 0x2400085190056 0xe3e280018036 0x32000c7b70001) (w 0x6c001802b0012 0xd800f0002 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h64 h92 h110 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2712254 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3388,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,Z4039,Z936,Z936⟩,Z1770,(R u110 Z2472 110)⟩,⟨⟨Z261,Z3668,Z261,Z261⟩,⟨Z1154,Z4107,Z1154,Z1154⟩,(R u37 Z1915 37),Z2683⟩,⟨⟨Z512,(R Z3900 u20 20),Z512,Z512⟩,(R u92 Z1424 92),(R Z2138 u46 46),(R u57 Z2924 57)⟩,⟨⟨Z747,Z3969,Z747,Z747⟩,Z1559,Z2263,(R u92 Z3093 92)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1020 92),Z4055,(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1809,Z2577⟩,⟨⟨(R Z347 u69 69),Z3759,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1218,(R Z4123 u127 127),Z1218,Z1218⟩,(R u101 Z1987 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z545,Z3918,Z545,Z545⟩,(R u92 Z1440 92),Z2192,(R u121 Z2940 121)⟩,⟨⟨Z783,Z3988,Z783,Z783⟩,(R Z1601 u127 127),(R u110 (R u101 Z2311 101) 110),Z3193⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3525,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1060 85),Z4072,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1844,Z2618⟩,⟨⟨(R u65 Z446 65),Z3810,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u121 Z1265 121),Z4139,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2030,Z2803⟩,⟨⟨Z572,Z3934,Z572,Z572⟩,(R u85 Z1487 85),Z2224,(R u121 Z2973 121)⟩,⟨⟨Z811,Z4006,Z811,Z811⟩,Z1659,(R u110 Z2373 110),(R u64 Z3271 64)⟩⟩,⟨⟨⟨Z150,Z3610,Z150,Z150⟩,⟨(R u85 Z1104 85),Z4088,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u37 Z1879 37),Z2653⟩,⟨⟨Z476,Z3866,Z476,Z476⟩,⟨(R u92 Z1328 92),Z4156,(R u92 Z1328 92),(R u92 Z1328 92)⟩,Z2059,Z2859⟩,⟨⟨(R Z644 u5 5),Z3950,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1529,Z2240,(R u57 Z3011 57)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4023 u20 20),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1735,Z2406,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z959 u20 20),Z4043,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1775,Z2488⟩,⟨⟨Z288,Z3710,Z288,Z288⟩,⟨(R u85 Z1167 85),Z4111,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u110 (R u101 Z1936 101) 110),Z2687⟩,⟨⟨Z517,Z3904,Z517,Z517⟩,(R u92 Z1428 92),(R Z2142 u46 46),(R u57 Z2928 57)⟩,⟨⟨Z767,Z3973,Z767,Z767⟩,Z1566,Z2267,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,Z4059,Z1027,Z1027⟩,Z1814,Z2588⟩,⟨⟨Z375,Z3774,Z375,Z375⟩,⟨Z1223,Z4127,Z1223,Z1223⟩,(R u101 Z1997 101),Z2753⟩,⟨⟨Z551,(R Z3922 u20 20),Z551,Z551⟩,(R u92 Z1444 92),Z2196,(R u121 Z2944 121)⟩,⟨⟨Z789,Z3993,Z789,Z789⟩,Z1606,(R u110 Z2358 110),(R u64 Z3214 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1065 85),Z4076,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1850,Z2639⟩,⟨⟨Z455,Z3830,Z455,Z455⟩,⟨(R u121 Z1280 121),Z4143,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2046,Z2812⟩,⟨⟨(R Z589 u28 28),Z3938,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1496,Z2228,(R u121 Z2977 121)⟩,⟨⟨Z817,Z4011,Z817,Z817⟩,(R u37 (R u1 Z1678 1) 37),(R u110 Z2379 110),(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3619,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u85 Z1111 85),Z4095,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1890 101),Z2661⟩,⟨⟨Z484,Z3876,Z484,Z484⟩,⟨(R Z1362 u28 28),(R Z4160 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R u57 Z2070 57),Z2908⟩,⟨⟨(R Z666 u69 69),Z3955,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1539,Z2250,(R u57 Z3015 57)⟩,⟨⟨Z901,(R Z4027 u20 20),Z901,Z901⟩,Z1752,Z2413,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3439,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z972,Z4047,Z972,Z972⟩,Z1788,Z2537⟩,⟨⟨Z305,Z3716,Z305,Z305⟩,⟨Z1180,Z4115,Z1180,Z1180⟩,(R u101 Z1941 101),Z2691⟩,⟨⟨Z521,Z3908,Z521,Z521⟩,(R u92 Z1432 92),Z2158,(R u121 Z2932 121)⟩,⟨⟨Z774,(R Z3980 u127 127),Z774,Z774⟩,Z1573,Z2272,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3501,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1031,(R Z4064 u127 127),Z1031,Z1031⟩,Z1828,Z2592⟩,⟨⟨Z402,Z3782,Z402,Z402⟩,⟨Z1227,Z4131,Z1227,Z1227⟩,Z2009,Z2790⟩,⟨⟨Z557,Z3926,Z557,Z557⟩,(R u21 Z1452 21),Z2206,(R u57 Z2948 57)⟩,⟨⟨Z795,Z3997,Z795,Z795⟩,(R u64 Z1622 64),(R u110 Z2365 110),Z3227⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4080,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1859,Z2644⟩,⟨⟨Z463,Z3841,Z463,Z463⟩,⟨(R Z1309 u28 28),(R Z4147 u127 127),(R Z1309 u28 28),(R Z1309 u28 28)⟩,Z2050,Z2830⟩,⟨⟨(R u92 Z601 92),Z3942,(R u92 Z601 92),(R u92 Z601 92)⟩,Z1507,Z2232,(R u121 Z2981 121)⟩,⟨⟨Z823,(R Z4015 u127 127),Z823,Z823⟩,(R u101 (R u65 Z1704 65) 101),Z2387,(R u64 Z3279 64)⟩⟩,⟨⟨⟨Z177,Z3649,Z177,Z177⟩,⟨(R u21 Z1130 21),Z4099,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u101 Z1898 101),Z2675⟩,⟨⟨Z498,Z3883,Z498,Z498⟩,⟨(R Z1366 u28 28),(R Z4164 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u121 Z2093 121),(R u57 Z2914 57)⟩,⟨⟨(R Z693 u46 46),(R Z3960 u127 127),(R Z693 u46 46),(R Z693 u46 46)⟩,Z1544,Z2254,(R u121 Z3039 121)⟩,⟨⟨Z924,(R Z4031 u20 20),Z924,Z924⟩,Z1757,Z2426,Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3452,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z983,Z4051,Z983,Z983⟩,Z1799,Z2557⟩,⟨⟨Z333,Z3724,Z333,Z333⟩,⟨Z1213,Z4119,Z1213,Z1213⟩,(R u37 Z1969 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z531,Z3914,Z531,Z531⟩,(R u92 Z1436 92),Z2170,(R u121 Z2936 121)⟩,⟨⟨Z778,Z3984,Z778,Z778⟩,Z1585,(R u37 Z2296 37),(R u64 Z3162 64)⟩⟩,⟨⟨⟨Z87,Z3519,Z87,Z87⟩,⟨Z1038,Z4068,Z1038,Z1038⟩,Z1840,Z2604⟩,⟨⟨Z406,Z3789,Z406,Z406⟩,⟨(R u57 Z1239 57),Z4135,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2024,Z2794⟩,⟨⟨Z562,Z3930,Z562,Z562⟩,(R u85 Z1475 85),Z2220,(R u57 Z2953 57)⟩,⟨⟨Z806,Z4001,Z806,Z806⟩,(R u92 Z1643 92),(R u110 Z2369 110),(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1083 21),Z4084,(R u21 Z1083 21),(R u21 Z1083 21)⟩,Z1868,Z2648⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,⟨Z1313,Z4152,Z1313,Z1313⟩,Z2054,Z2851⟩,⟨⟨Z618,Z3946,Z618,Z618⟩,Z1517,Z2236,(R u57 Z3001 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4019 u20 20),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1727,Z2392,(R u64 Z3283 64)⟩⟩,⟨⟨⟨Z187,Z3656,Z187,Z187⟩,⟨(R u21 Z1141 21),Z4103,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u37 Z1908 37),Z2679⟩,⟨⟨Z505,Z3889,Z505,Z505⟩,Z1381,(R u121 Z2106 121),(R u57 Z2920 57)⟩,⟨⟨(R u110 Z707 110),Z3965,(R u110 Z707 110),(R u110 Z707 110)⟩,Z1552,Z2258,(R u64 Z3057 64)⟩,⟨⟨Z929,Z4035,Z929,Z929⟩,Z1761,(R u64 Z2445 64),Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3395,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z954,Z4040,Z954,Z954⟩,Z1771,(R u110 Z2474 110)⟩,⟨⟨Z262,Z3670,Z262,Z262⟩,⟨(R u85 Z1156 85),Z4108,(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u101 Z1932 101),Z2684⟩,⟨⟨Z513,Z3901,Z513,Z513⟩,(R u92 Z1425 92),(R Z2139 u46 46),(R u57 Z2925 57)⟩,⟨⟨Z749,Z3970,Z749,Z749⟩,Z1560,Z2264,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1023 92),Z4056,(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1810,Z2579⟩,⟨⟨(R Z349 u69 69),Z3762,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1219,Z4124,Z1219,Z1219⟩,(R u101 Z1988 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z547,Z3919,Z547,Z547⟩,(R u92 Z1441 92),Z2193,(R u121 Z2941 121)⟩,⟨⟨Z784,Z3990,Z784,Z784⟩,(R Z1602 u127 127),(R u101 Z2317 101),(R u110 Z3194 110)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1061 85),Z4073,(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1845,Z2619⟩,⟨⟨(R u65 Z447 65),Z3821,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u121 Z1271 121),(R Z4140 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2042,Z2804⟩,⟨⟨Z574,Z3935,Z574,Z574⟩,(R u85 Z1488 85),Z2225,(R u121 Z2974 121)⟩,⟨⟨Z812,Z4008,Z812,Z812⟩,(R u37 (R u1 Z1666 1) 37),(R u110 Z2374 110),(R u64 Z3272 64)⟩⟩,⟨⟨⟨Z152,Z3613,Z152,Z152⟩,⟨(R u85 Z1106 85),Z4089,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u37 Z1882 37),Z2655⟩,⟨⟨Z477,Z3868,Z477,Z477⟩,⟨Z1339,Z4157,Z1339,Z1339⟩,Z2061,Z2888⟩,⟨⟨Z647,Z3951,Z647,Z647⟩,Z1530,Z2241,(R u57 Z3012 57)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4024 u20 20),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1749,Z2408,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z967,Z4044,Z967,Z967⟩,Z1782,(R u57 Z2490 57)⟩,⟨⟨(R Z297 u69 69),Z3712,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1168 85),Z4112,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u101 Z1937 101),Z2688⟩,⟨⟨Z518,Z3905,Z518,Z518⟩,(R u92 Z1429 92),(R Z2143 u46 46),(R u57 Z2929 57)⟩,⟨⟨Z771,Z3977,Z771,Z771⟩,Z1570,Z2268,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1028,Z4061,Z1028,Z1028⟩,Z1817,Z2589⟩,⟨⟨Z381,Z3775,Z381,Z381⟩,⟨Z1224,Z4128,Z1224,Z1224⟩,(R u101 Z1998 101),Z2764⟩,⟨⟨Z554,Z3923,Z554,Z554⟩,(R u92 Z1445 92),Z2198,(R u121 Z2945 121)⟩,⟨⟨Z790,Z3994,Z790,Z790⟩,Z1609,(R u110 Z2359 110),(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3568,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1066 85),Z4077,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1851,Z2641⟩,⟨⟨Z459,Z3833,Z459,Z459⟩,⟨Z1282,Z4144,Z1282,Z1282⟩,Z2047,Z2823⟩,⟨⟨(R Z590 u28 28),(R Z3939 u127 127),(R Z590 u28 28),(R Z590 u28 28)⟩,Z1500,Z2229,(R u121 Z2978 121)⟩,⟨⟨Z819,Z4012,Z819,Z819⟩,(R u101 (R u65 Z1692 65) 101),Z2382,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3620,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u85 Z1112 85),Z4096,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 Z1891 101),Z2664⟩,⟨⟨Z489,Z3879,Z489,Z489⟩,⟨(R Z1363 u28 28),(R Z4161 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u57 Z2074 57),(R Z2909 u128 128)⟩,⟨⟨(R Z669 u69 69),Z3957,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1540,Z2251,(R u121 Z3027 121)⟩,⟨⟨Z903,(R Z4028 u20 20),Z903,Z903⟩,Z1753,Z2415,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3445,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,Z4048,Z980,Z980⟩,Z1796,Z2541⟩,⟨⟨Z308,Z3718,Z308,Z308⟩,⟨Z1182,Z4116,Z1182,Z1182⟩,Z1958,Z2692⟩,⟨⟨Z522,Z3909,Z522,Z522⟩,(R u92 Z1433 92),(R u110 Z2160 110),(R u121 Z2933 121)⟩,⟨⟨Z775,(R Z3981 u20 20),Z775,Z775⟩,Z1577,Z2273,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1032 92),Z4065,(R u92 Z1032 92),(R u92 Z1032 92)⟩,Z1831,Z2593⟩,⟨⟨Z403,Z3783,Z403,Z403⟩,⟨Z1228,(R Z4132 u127 127),Z1228,Z1228⟩,Z2011,Z2791⟩,⟨⟨Z558,Z3927,Z558,Z558⟩,(R u21 Z1461 21),Z2217,(R u57 Z2949 57)⟩,⟨⟨Z796,Z3998,Z796,Z796⟩,(R Z1627 u28 28),(R u110 Z2366 110),Z3237⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1076,Z4081,Z1076,Z1076⟩,Z1865,Z2645⟩,⟨⟨Z469,Z3854,Z469,Z469⟩,⟨(R Z1310 u28 28),Z4149,(R Z1310 u28 28),(R Z1310 u28 28)⟩,Z2051,Z2838⟩,⟨⟨(R u92 Z603 92),(R Z3943 u20 20),(R u92 Z603 92),(R u92 Z603 92)⟩,Z1511,Z2233,(R u121 Z2982 121)⟩,⟨⟨Z824,(R Z4016 u127 127),Z824,Z824⟩,Z1712,Z2388,(R u64 Z3280 64)⟩⟩,⟨⟨⟨Z182,Z3651,Z182,Z182⟩,⟨(R u21 Z1131 21),Z4100,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u101 (R Z1904 u69 69) 101),Z2676⟩,⟨⟨Z500,Z3885,Z500,Z500⟩,⟨(R u92 Z1369 92),Z4165,(R u92 Z1369 92),(R u92 Z1369 92)⟩,(R u121 Z2096 121),(R u57 Z2916 57)⟩,⟨⟨(R Z694 u46 46),Z3962,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1546,Z2255,(R u121 Z3040 121)⟩,⟨⟨Z925,(R Z4032 u20 20),Z925,Z925⟩,Z1758,(R Z2432 u127 127),Z3331⟩⟩⟩,⟨⟨⟨⟨Z35,Z3454,Z35,Z35⟩,⟨Z985,Z4052,Z985,Z985⟩,Z1800,Z2562⟩,⟨⟨Z334,Z3753,Z334,Z334⟩,⟨Z1214,Z4120,Z1214,Z1214⟩,(R u37 Z1972 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z532,Z3915,Z532,Z532⟩,(R u92 Z1437 92),Z2187,(R u121 Z2937 121)⟩,⟨⟨Z779,Z3985,Z779,Z779⟩,Z1587,(R u110 (R u101 Z2304 101) 110),(R u64 Z3173 64)⟩⟩,⟨⟨⟨Z88,Z3521,Z88,Z88⟩,⟨(R u21 Z1046 21),Z4069,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1841,Z2607⟩,⟨⟨(R u1 Z417 1),Z3791,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u57 Z1242 57),Z4136,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2026,Z2796⟩,⟨⟨Z563,Z3931,Z563,Z563⟩,(R u85 Z1481 85),Z2221,(R u57 Z2954 57)⟩,⟨⟨Z807,Z4002,Z807,Z807⟩,(R u92 Z1644 92),(R u110 Z2370 110),(R u64 Z3268 64)⟩⟩,⟨⟨⟨Z139,Z3579,Z139,Z139⟩,⟨(R u21 Z1084 21),Z4085,(R u21 Z1084 21),(R u21 Z1084 21)⟩,Z1869,Z2649⟩,⟨⟨Z473,Z3862,Z473,Z473⟩,⟨(R Z1314 u28 28),(R Z4153 u127 127),(R Z1314 u28 28),(R Z1314 u28 28)⟩,Z2055,(R Z2854 u127 127)⟩,⟨⟨Z619,Z3947,Z619,Z619⟩,Z1518,Z2237,(R u57 Z3002 57)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4020 u20 20),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1728,Z2394,(R u64 Z3284 64)⟩⟩,⟨⟨⟨Z188,Z3658,Z188,Z188⟩,⟨(R u21 Z1142 21),Z4104,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u37 Z1909 37),Z2680⟩,⟨⟨Z506,Z3895,Z506,Z506⟩,Z1393,(R u121 Z2109 121),(R u57 Z2921 57)⟩,⟨⟨Z724,Z3966,Z724,Z724⟩,Z1553,Z2259,(R u64 Z3063 64)⟩,⟨⟨Z930,Z4036,Z930,Z930⟩,Z1762,(R Z2457 u46 46),Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3417,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z956,Z4041,Z956,Z956⟩,Z1773,(R u110 Z2476 110)⟩,⟨⟨(R Z270 u5 5),Z3707,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u85 Z1159 85),Z4109,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u110 (R u101 Z1933 101) 110),Z2685⟩,⟨⟨Z515,Z3902,Z515,Z515⟩,(R u92 Z1426 92),(R Z2140 u46 46),(R u57 Z2926 57)⟩,⟨⟨Z752,Z3971,Z752,Z752⟩,Z1562,Z2265,Z3105⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1024 92),Z4057,(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z1811,Z2583⟩,⟨⟨Z365,Z3763,Z365,Z365⟩,⟨Z1220,Z4125,Z1220,Z1220⟩,(R u101 Z1995 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z548,Z3920,Z548,Z548⟩,(R u92 Z1442 92),Z2194,(R u121 Z2942 121)⟩,⟨⟨Z785,Z3991,Z785,Z785⟩,(R Z1603 u127 127),(R u101 Z2320 101),(R u110 Z3204 110)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3563,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 Z1062 85),Z4074,(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1846,Z2630⟩,⟨⟨(R u65 Z449 65),Z3823,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u121 Z1274 121),Z4141,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2043,Z2806⟩,⟨⟨(R Z586 u28 28),Z3936,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u85 Z1490 85),Z2226,(R u121 Z2975 121)⟩,⟨⟨Z813,Z4009,Z813,Z813⟩,(R u37 (R u1 Z1672 1) 37),(R u110 Z2375 110),(R u64 Z3273 64)⟩⟩,⟨⟨⟨Z156,Z3615,Z156,Z156⟩,⟨(R u85 Z1107 85),Z4090,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u37 (R Z1888 u5 5) 37),Z2658⟩,⟨⟨Z478,Z3870,Z478,Z478⟩,⟨Z1341,Z4158,Z1341,Z1341⟩,Z2064,(R Z2906 u128 128)⟩,⟨⟨Z656,Z3952,Z656,Z656⟩,Z1533,Z2242,(R u57 Z3013 57)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4025 u20 20),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1750,Z2409,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3436,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z4045,Z969,Z969⟩,Z1785,Z2511⟩,⟨⟨(R Z298 u69 69),Z3713,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1170 85),(R Z4113 u127 127),(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u101 Z1938 101),Z2689⟩,⟨⟨Z519,Z3906,Z519,Z519⟩,(R u92 Z1430 92),(R u110 Z2154 110),(R u121 Z2930 121)⟩,⟨⟨Z772,Z3978,Z772,Z772⟩,Z1571,Z2269,Z3129⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1029 92),Z4062,(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z1818,Z2590⟩,⟨⟨Z400,Z3776,Z400,Z400⟩,⟨Z1225,Z4129,Z1225,Z1225⟩,(R u101 Z1999 101),Z2765⟩,⟨⟨Z555,Z3924,Z555,Z555⟩,Z1447,Z2201,Z2946⟩,⟨⟨Z793,Z3995,Z793,Z793⟩,(R u64 Z1610 64),(R u110 Z2361 110),(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3569,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1068 85),(R Z4078 u127 127),(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1855,Z2642⟩,⟨⟨Z460,Z3835,Z460,Z460⟩,⟨Z1288,Z4145,Z1288,Z1288⟩,Z2048,Z2824⟩,⟨⟨(R Z591 u28 28),Z3940,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1501,Z2230,(R u121 Z2979 121)⟩,⟨⟨Z821,Z4013,Z821,Z821⟩,(R u101 (R u65 Z1698 65) 101),Z2383,(R u64 Z3277 64)⟩⟩,⟨⟨⟨Z173,Z3632,Z173,Z173⟩,⟨Z1128,Z4097,Z1128,Z1128⟩,(R u101 Z1894 101),(R Z2670 u20 20)⟩,⟨⟨Z492,Z3880,Z492,Z492⟩,⟨(R Z1364 u28 28),Z4162,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u57 Z2076 57),(R Z2910 u128 128)⟩,⟨⟨Z671,Z3958,Z671,Z671⟩,Z1541,Z2252,(R u121 Z3028 121)⟩,⟨⟨(R Z906 u20 20),(R Z4029 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,Z1754,Z2417,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3446,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,(R Z4049 u127 127),Z981,Z981⟩,Z1797,Z2545⟩,⟨⟨(R Z326 u5 5),Z3721,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1190,Z4117,Z1190,Z1190⟩,(R u37 Z1959 37),Z2693⟩,⟨⟨Z524,Z3912,Z524,Z524⟩,(R u92 Z1434 92),(R u110 Z2161 110),(R u121 Z2934 121)⟩,⟨⟨Z776,(R Z3982 u20 20),Z776,Z776⟩,Z1580,Z2275,(R Z3155 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1033 92),Z4066,(R u92 Z1033 92),(R u92 Z1033 92)⟩,Z1834,Z2594⟩,⟨⟨Z404,Z3784,Z404,Z404⟩,⟨Z1229,Z4133,Z1229,Z1229⟩,Z2020,Z2792⟩,⟨⟨Z559,Z3928,Z559,Z559⟩,(R u21 Z1467 21),Z2218,(R u57 Z2950 57)⟩,⟨⟨Z804,Z3999,Z804,Z804⟩,(R u92 Z1633 92),(R u110 Z2367 110),(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u21 Z1081 21),Z4082,(R u21 Z1081 21),(R u21 Z1081 21)⟩,Z1866,Z2646⟩,⟨⟨Z470,Z3858,Z470,Z470⟩,⟨(R Z1311 u28 28),Z4150,(R Z1311 u28 28),(R Z1311 u28 28)⟩,Z2052,Z2839⟩,⟨⟨(R u92 Z610 92),Z3944,(R u92 Z610 92),(R u92 Z610 92)⟩,Z1512,Z2234,Z2999⟩,⟨⟨Z830,(R Z4017 u20 20),Z830,Z830⟩,Z1723,Z2389,(R u64 Z3281 64)⟩⟩,⟨⟨⟨Z183,Z3652,Z183,Z183⟩,⟨(R u21 Z1133 21),(R Z4101 u127 127),(R u21 Z1133 21),(R u21 Z1133 21)⟩,Z1905,Z2677⟩,⟨⟨Z501,Z3886,Z501,Z501⟩,⟨(R u92 Z1372 92),(R Z4166 u127 127),(R u92 Z1372 92),(R u92 Z1372 92)⟩,(R u121 Z2100 121),(R u57 Z2917 57)⟩,⟨⟨(R Z696 u46 46),(R Z3963 u20 20),(R Z696 u46 46),(R Z696 u46 46)⟩,Z1547,Z2256,(R u121 Z3041 121)⟩,⟨⟨Z927,(R (R Z4033 u20 20) u127 127),Z927,Z927⟩,Z1759,(R Z2434 u127 127),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3456,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1017 92),Z4053,(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1801,Z2563⟩,⟨⟨Z335,Z3756,Z335,Z335⟩,⟨Z1215,Z4121,Z1215,Z1215⟩,(R u101 Z1985 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z538,Z3916,Z538,Z538⟩,(R u92 Z1438 92),Z2188,(R u121 Z2938 121)⟩,⟨⟨Z781,Z3986,Z781,Z781⟩,Z1591,(R u110 (R u101 Z2307 101) 110),(R Z3183 u46 46)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3522,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1050 21),Z4070,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1842,Z2615⟩,⟨⟨(R u65 Z434 65),Z3793,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 Z1245 57),Z4137,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2028,Z2797⟩,⟨⟨Z565,Z3932,Z565,Z565⟩,(R u85 Z1482 85),Z2222,(R u57 Z2955 57)⟩,⟨⟨Z809,Z4003,Z809,Z809⟩,(R u92 Z1649 92),(R u110 Z2371 110),(R u64 Z3269 64)⟩⟩,⟨⟨⟨Z141,Z3589,Z141,Z141⟩,⟨(R u21 Z1086 21),Z4086,(R u21 Z1086 21),(R u21 Z1086 21)⟩,Z1870,Z2650⟩,⟨⟨Z474,Z3863,Z474,Z474⟩,⟨(R u92 Z1316 92),Z4154,(R u92 Z1316 92),(R u92 Z1316 92)⟩,Z2056,(R Z2856 u127 127)⟩,⟨⟨Z621,Z3948,Z621,Z621⟩,Z1519,Z2238,(R u57 Z3003 57)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4021 u20 20),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1729,Z2399,(R u64 Z3285 64)⟩⟩,⟨⟨⟨Z247,Z3661,Z247,Z247⟩,⟨(R u21 Z1143 21),Z4105,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u37 Z1911 37),Z2681⟩,⟨⟨Z508,Z3896,Z508,Z508⟩,(R u92 Z1421 92),Z2112,(R u57 Z2922 57)⟩,⟨⟨Z734,Z3967,Z734,Z734⟩,Z1557,Z2260,(R Z3076 u28 28)⟩,⟨⟨Z931,Z4037,Z931,Z931⟩,Z1763,(R u110 Z2462 110),Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3427,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z957 u20 20),Z4042,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1774,(R Z2486 u128 128)⟩,⟨⟨Z287,Z3708,Z287,Z287⟩,⟨(R u85 Z1166 85),Z4110,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u101 Z1934 101),Z2686⟩,⟨⟨Z516,Z3903,Z516,Z516⟩,(R u92 Z1427 92),Z2141,(R u57 Z2927 57)⟩,⟨⟨Z759,Z3972,Z759,Z759⟩,Z1565,Z2266,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1026 92),Z4058,(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1813,Z2586⟩,⟨⟨Z366,Z3764,Z366,Z366⟩,⟨Z1221,Z4126,Z1221,Z1221⟩,(R u101 Z1996 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z550,Z3921,Z550,Z550⟩,(R u92 Z1443 92),Z2195,(R u121 Z2943 121)⟩,⟨⟨Z788,Z3992,Z788,Z788⟩,(R Z1604 u127 127),(R u110 Z2356 110),(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1064 85),Z4075,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z1849,Z2636⟩,⟨⟨(R u65 Z450 65),Z3825,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 Z1277 121),Z4142,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2045,Z2811⟩,⟨⟨(R Z588 u28 28),Z3937,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u85 Z1493 85),Z2227,(R u121 Z2976 121)⟩,⟨⟨Z816,Z4010,Z816,Z816⟩,(R u37 (R u1 Z1677 1) 37),(R u110 Z2377 110),(R u64 Z3274 64)⟩⟩,⟨⟨⟨Z159,Z3618,Z159,Z159⟩,⟨(R u85 Z1109 85),Z4092,(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1889 101),Z2659⟩,⟨⟨Z479,Z3875,Z479,Z479⟩,⟨Z1358,Z4159,Z1358,Z1358⟩,(R u57 Z2067 57),(R Z2907 u128 128)⟩,⟨⟨Z660,Z3953,Z660,Z660⟩,Z1536,Z2243,(R u57 Z3014 57)⟩,⟨⟨Z883,(R Z4026 u20 20),Z883,Z883⟩,Z1751,Z2412,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,Z4046,Z971,Z971⟩,Z1787,(R u121 Z2516 121)⟩,⟨⟨Z300,Z3715,Z300,Z300⟩,⟨(R u85 Z1171 85),Z4114,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u110 (R u101 Z1939 101) 110),Z2690⟩,⟨⟨Z520,Z3907,Z520,Z520⟩,(R u92 Z1431 92),(R u110 Z2156 110),(R u121 Z2931 121)⟩,⟨⟨Z773,Z3979,Z773,Z773⟩,Z1572,Z2271,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 Z1030 92),Z4063,(R u92 Z1030 92),(R u92 Z1030 92)⟩,Z1822,Z2591⟩,⟨⟨Z401,Z3780,Z401,Z401⟩,⟨Z1226,Z4130,Z1226,Z1226⟩,(R u101 Z2000 101),Z2777⟩,⟨⟨Z556,Z3925,Z556,Z556⟩,(R u21 Z1449 21),Z2205,(R u57 Z2947 57)⟩,⟨⟨Z794,Z3996,Z794,Z794⟩,(R u64 Z1616 64),(R u110 Z2362 110),(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3570,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1073 85),Z4079,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z1857,Z2643⟩,⟨⟨Z462,Z3840,Z462,Z462⟩,⟨Z1305,Z4146,Z1305,Z1305⟩,Z2049,Z2826⟩,⟨⟨(R u92 Z597 92),Z3941,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1506,Z2231,(R u121 Z2980 121)⟩,⟨⟨Z822,Z4014,Z822,Z822⟩,(R u101 (R u65 Z1703 65) 101),Z2385,(R u64 Z3278 64)⟩⟩,⟨⟨⟨Z176,Z3644,Z176,Z176⟩,⟨Z1129,Z4098,Z1129,Z1129⟩,(R u101 Z1895 101),Z2674⟩,⟨⟨Z495,Z3881,Z495,Z495⟩,⟨(R Z1365 u28 28),Z4163,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u57 Z2080 57),(R Z2911 u128 128)⟩,⟨⟨Z692,Z3959,Z692,Z692⟩,Z1542,Z2253,(R u121 Z3029 121)⟩,⟨⟨Z922,(R Z4030 u20 20),Z922,Z922⟩,Z1755,Z2421,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3451,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z4050,Z982,Z982⟩,Z1798,Z2551⟩,⟨⟨Z331,Z3722,Z331,Z331⟩,⟨Z1196,Z4118,Z1196,Z1196⟩,(R u37 Z1961 37),Z2694⟩,⟨⟨Z528,Z3913,Z528,Z528⟩,(R u92 Z1435 92),Z2167,(R u121 Z2935 121)⟩,⟨⟨Z777,Z3983,Z777,Z777⟩,Z1582,(R u37 Z2291 37),Z3158⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3517,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 Z1035 92),Z4067,(R u92 Z1035 92),(R u92 Z1035 92)⟩,Z1839,Z2598⟩,⟨⟨Z405,Z3786,Z405,Z405⟩,⟨Z1235,Z4134,Z1235,Z1235⟩,Z2022,Z2793⟩,⟨⟨Z561,Z3929,Z561,Z561⟩,Z1470,Z2219,(R u57 Z2952 57)⟩,⟨⟨Z805,Z4000,Z805,Z805⟩,(R u92 Z1637 92),(R u110 Z2368 110),(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3577,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1082 21),Z4083,(R u21 Z1082 21),(R u21 Z1082 21)⟩,Z1867,Z2647⟩,⟨⟨Z471,Z3859,Z471,Z471⟩,⟨(R Z1312 u28 28),Z4151,(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2053,Z2842⟩,⟨⟨Z613,Z3945,Z613,Z613⟩,Z1513,Z2235,(R u57 Z3000 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4018 u20 20),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1726,Z2390,(R u64 Z3282 64)⟩⟩,⟨⟨⟨Z186,Z3653,Z186,Z186⟩,⟨(R u21 Z1140 21),(R Z4102 u127 127),(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u37 Z1906 37),Z2678⟩,⟨⟨Z504,Z3887,Z504,Z504⟩,⟨(R u92 Z1375 92),(R Z4167 u127 127),(R u92 Z1375 92),(R u92 Z1375 92)⟩,(R u121 Z2102 121),(R u57 Z2918 57)⟩,⟨⟨(R Z697 u46 46),Z3964,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1549,Z2257,Z3052⟩,⟨⟨Z928,Z4034,Z928,Z928⟩,Z1760,Z2435,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3458,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,Z4054,Z1018,Z1018⟩,Z1808,Z2565⟩,⟨⟨Z346,Z3757,Z346,Z346⟩,⟨Z1217,Z4122,Z1217,Z1217⟩,(R u101 Z1986 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z542,(R Z3917 u127 127),Z542,Z542⟩,(R u92 Z1439 92),Z2191,(R u121 Z2939 121)⟩,⟨⟨Z782,Z3987,Z782,Z782⟩,Z1596,(R u110 (R u101 Z2310 101) 110),(R u110 Z3192 110)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3524,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4071,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1843,Z2616⟩,⟨⟨(R u65 Z440 65),Z3794,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u57 Z1251 57),Z4138,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2029,Z2802⟩,⟨⟨Z570,Z3933,Z570,Z570⟩,(R u85 Z1484 85),Z2223,(R u57 Z2956 57)⟩,⟨⟨Z810,Z4004,Z810,Z810⟩,(R Z1656 u128 128),(R u110 Z2372 110),(R u64 Z3270 64)⟩⟩,⟨⟨⟨Z148,Z3602,Z148,Z148⟩,⟨(R u85 Z1103 85),Z4087,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u37 Z1875 37),Z2652⟩,⟨⟨Z475,Z3864,Z475,Z475⟩,⟨(R u92 Z1325 92),Z4155,(R u92 Z1325 92),(R u92 Z1325 92)⟩,Z2057,(R Z2858 u127 127)⟩,⟨⟨Z622,Z3949,Z622,Z622⟩,Z1524,Z2239,(R u57 Z3010 57)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4022 u20 20),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1732,Z2401,(R u64 Z3290 64)⟩⟩,⟨⟨⟨Z258,Z3665,Z258,Z258⟩,⟨(R u21 Z1144 21),Z4106,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u37 Z1912 37),Z2682⟩,⟨⟨Z511,Z3899,Z511,Z511⟩,(R u92 Z1422 92),Z2117,(R u57 Z2923 57)⟩,⟨⟨Z743,Z3968,Z743,Z743⟩,Z1558,Z2261,(R u92 Z3088 92)⟩,⟨⟨Z934,Z4038,Z934,Z934⟩,Z1765,(R u110 Z2465 110),Z3375⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
