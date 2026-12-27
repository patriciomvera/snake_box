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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3473719) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499013) (lf 136351656640566) (lf 99517413499013) (lf 99517413499013)) (lf 56629748359175) (lf 55531981545509)) (node (node (lf 112711552835717) (lf 3457383) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446959) (lf 126458870415456) (lf 62126769446959) (lf 62126769446959)) (lf 16040730831) (lf 1957999)) (node (node (lf 47830836371475) (lf 10201096216) (lf 47830836371475) (lf 47830836371475)) (lf 16711688375) (lf 103367511432038939215151174) (lf 16980549813)) (node (node (lf 105014166282391) (lf 13423108168) (lf 105014166282391) (lf 105014166282391)) (lf 9298023808194401632412) (lf 6376087579) (lf 1729450434148171840))) (node (node (node (lf 2483200005) (lf 3211591) (lf 2483200005) (lf 2483200005)) (node (lf 1384585) (lf 13423370312) (lf 1384585) (lf 1384585)) (lf 1646665) (lf 9076870067985174806694)) (node (node (lf 44531361882121) (lf 3539315) (lf 44531361882121) (lf 44531361882121)) (node (lf 132503030833297) (lf 16107044971) (lf 132503030833297) (lf 132503030833297)) (lf 62128917192777) (lf 132507192107185)) (node (node (lf 118209782145159) (lf 11275567132) (lf 118209782145159) (lf 118209782145159)) (lf 1116998272919339160) (lf 53332287348821) (lf 2023607)) (node (node (lf 53330676293663) (lf 16107462768) (lf 53330676293663) (lf 53330676293663)) (lf 12819292335) (lf 16980385997) (lf 3178765))) (node (node (node (lf 10134560903) (lf 3375445) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 16643981379) (lf 1417261) (lf 1417261)) (lf 12175328519692063703106) (lf 15369576617)) (node (node (lf 29138736029715) (lf 3506557) (lf 29138736029715) (lf 29138736029715)) (lf 12550856883) (lf 123709085524113) (lf 811059)) (node (node (lf 10805780617) (lf 138548935098396) (lf 10805780617) (lf 10805780617)) (lf 35738222026781) (lf 66526963769417) (lf 16980598971)) (node (node (lf 123705863954585) (lf 1376363) (lf 123705863954585) (lf 123705863954585)) (lf 581699) (lf 53332689936415) (lf 3440925))) (node (node (node (lf 110511187370119) (lf 3408225) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449485359) (lf 125358553464916) (lf 7449485359) (lf 7449485359)) (lf 7315496973) (lf 2056427)) (node (node (lf 117110136283269) (lf 117657408552976) (lf 117110136283269) (lf 117110136283269)) (lf 34638307581975) (lf 14698569875) (lf 2007157)) (node (node (lf 1286173) (lf 131951999451166) (lf 1286173) (lf 1286173)) (lf 139101174472891) (lf 123709622493337) (lf 137455464071358)) (node (node (lf 303139) (lf 15772057652) (lf 303139) (lf 303139)) (lf 97926681079912863791333380) (lf 14967038111) (lf 3260715)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 109964048269376) (lf 56628540203047) (lf 56628540203047)) (lf 98531217785703672605851654) (lf 13134604253569890156580)) (node (node (lf 17043571204103) (lf 3195245) (lf 17043571204103) (lf 17043571204103)) (node (lf 11216124826914795126800) (lf 136354475212896) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 13893165199) (lf 16175194343)) (node (node (lf 47832446984199) (lf 117657945423896) (lf 47832446984199) (lf 47832446984199)) (lf 12953493673) (lf 103367511432038939215052822) (lf 8121147495)) (node (node (lf 8191210140627843104910) (lf 14362632278) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738356211759) (lf 1794259) (lf 3195139))) (node (node (node (lf 13221568645) (lf 3424585) (lf 13221568645) (lf 13221568645)) (node (lf 876591) (lf 14362894422) (lf 876591) (lf 876591)) (lf 12101460473106039095364) (lf 15504023721)) (node (node (lf 7674638256168252850316) (lf 3449251) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132504104607889) (lf 16912449643) (lf 132504104607889) (lf 132504104607889)) (lf 101553901283135817486237712) (lf 974965)) (node (node (lf 7896026205551489900678) (lf 10469531676) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 8254906427) (lf 53332287348809) (lf 2039929)) (node (node (lf 35736342732817) (lf 16912769148) (lf 35736342732817) (lf 35736342732817)) (lf 1581121) (lf 14295867549) (lf 3358995))) (node (node (node (lf 11208417415) (lf 3490133) (lf 11208417415) (lf 11208417415)) (node (lf 4094009381) (lf 116561655005256) (lf 4094009381) (lf 4094009381)) (lf 1925325) (lf 16711753897)) (node (node (lf 15944596496389) (lf 3211649) (lf 15944596496389) (lf 15944596496389)) (lf 33538661834789) (lf 8855378520966094717072) (lf 2056437)) (node (node (lf 17044376608787) (lf 98966650126366) (lf 17044376608787) (lf 17044376608787)) (lf 35738221977629) (lf 123709622509781) (lf 2072701)) (node (node (lf 106113677893785) (lf 16912810108) (lf 106113677893785) (lf 106113677893785)) (lf 1630403) (lf 123710025195735) (lf 3522847))) (node (node (node (lf 92919001391241) (lf 3539297) (lf 92919001391241) (lf 92919001391241)) (node (lf 4228243471) (lf 131955623329876) (lf 4228243471) (lf 4228243471)) (lf 13758931085) (lf 68726792429613)) (node (node (lf 7822230220957885309060) (lf 15771762704) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11437512780695877238806) (lf 12544182333624451366932) (lf 8121131061)) (node (node (lf 10478020865789331144716) (lf 1376419) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 106115557138605) (lf 136904298930377) (lf 8389599345)) (node (node (lf 1351843) (lf 105565330604086) (lf 1351843) (lf 1351843)) (lf 125907571875973) (lf 6510338129) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3277119) (lf 1335443) (lf 1335443)) (node (lf 127005338427527) (lf 125357211287616) (lf 127005338427527) (lf 127005338427527)) (lf 118210990497927) (lf 1892455)) (node (node (lf 96217938927759) (lf 3244399) (lf 96217938927759) (lf 96217938927759)) (node (lf 106114751783057) (lf 131956697071716) (lf 106114751783057) (lf 106114751783057)) (lf 8781650092566125265038) (lf 16040911055)) (node (node (lf 87421443301511) (lf 10201423896) (lf 87421443301511) (lf 87421443301511)) (lf 16711590057) (lf 122609976533143) (lf 7986798647)) (node (node (lf 18144022470681) (lf 15302156388) (lf 18144022470681) (lf 18144022470681)) (lf 11732417495893935505438) (lf 16980386011) (lf 3293443))) (node (node (node (lf 1105927) (lf 3162443) (lf 1105927) (lf 1105927)) (node (lf 1417379) (lf 15302418532) (lf 1417379) (lf 1417379)) (lf 13490512069) (lf 16711999689)) (node (node (lf 82814444134824463330082835) (lf 3187075) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3691421747) (lf 138555109113976) (lf 3691421747) (lf 3691421747)) (lf 123709085573265) (lf 958515)) (node (node (lf 84628054144109948558278664) (lf 117658213859356) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12819341499) (lf 48934106505241) (lf 2040025)) (node (node (lf 53328528744465) (lf 1376323) (lf 53328528744465) (lf 53328528744465)) (lf 11806208975238779502624) (lf 1135030266031145116) (lf 3375385))) (node (node (node (lf 1122313) (lf 3473751) (lf 1122313) (lf 1122313)) (node (lf 12685025453) (lf 126457259802696) (lf 12685025453) (lf 12685025453)) (lf 1794243) (lf 1117019166727536808)) (node (node (lf 46730922074117) (lf 86871082516496) (lf 46730922074117) (lf 46730922074117)) (lf 11363716799950764785684) (lf 5704933395) (lf 2023651)) (node (node (lf 10404369013426501148690) (lf 13087522846) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723839311901) (lf 123709622509769) (lf 139105067180221)) (node (node (lf 123708011454621) (lf 13087703092) (lf 123708011454621) (lf 123708011454621)) (lf 46734412161093) (lf 123710025162911) (lf 3227941))) (node (node (node (lf 15944059559941) (lf 3391845) (lf 15944059559941) (lf 15944059559941)) (node (lf 16040468655) (lf 125358687682646) (lf 16040468655) (lf 16040468655)) (lf 1695823) (lf 132507057823917)) (node (node (lf 47830433718291) (lf 85772107743256) (lf 47830433718291) (lf 47830433718291)) (lf 12819292311) (lf 12544308436063486509076) (lf 7852564565)) (node (node (lf 1302559) (lf 12215148598) (lf 1302559) (lf 1302559)) (lf 139101174472877) (lf 9150593986187843240136) (lf 8389533761)) (node (node (lf 1351717) (lf 116560447045686) (lf 1351717) (lf 1351717)) (lf 8412634141899923931268) (lf 15101272273) (lf 3375413)))) (node (node (node (node (lf 872488965) (lf 3522881) (lf 872488965) (lf 872488965)) (node (lf 8486322021408760414342) (lf 131954281152576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 127008023044231) (lf 13208400238163494748198)) (node (node (lf 927837190414786694) (lf 3457393) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318390276241) (lf 15772467302) (lf 97318390276241) (lf 97318390276241)) (lf 62128917192783) (lf 8855513644349823500462)) (node (node (lf 118208171532435) (lf 138548666662936) (lf 118208171532435) (lf 118208171532435)) (lf 16711688345) (lf 9076770979996205891734) (lf 16712130775)) (node (node (lf 18144022437905) (lf 1925155) (lf 18144022437905) (lf 18144022437905)) (lf 12953575599) (lf 16980336797) (lf 3514795))) (node (node (node (lf 2617434119) (lf 3293515) (lf 2617434119) (lf 2617434119)) (node (lf 1925295) (lf 1925187) (lf 1925295) (lf 1925295)) (lf 7969930299079227113608) (lf 16175112393)) (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (lf 3691405331) (lf 132506252353741) (lf 1007715)) (node (node (lf 10330573015638421438472) (lf 10469859356) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 16845889723) (lf 53332287332377) (lf 8255135803)) (node (node (lf 88521357631633) (lf 14362673238) (lf 88521357631633) (lf 88521357631633)) (lf 12953559201) (lf 1826911) (lf 3522841))) (node (node (node (lf 40133852209157) (lf 3244383) (lf 40133852209157) (lf 40133852209157)) (node (lf 15906218125) (lf 136352864600136) (lf 15906218125) (lf 15906218125)) (lf 5436448837) (lf 1007723)) (node (node (lf 46732801122309) (lf 100065222246416) (lf 46732801122309) (lf 46732801122309)) (lf 12148170901) (lf 14698586323) (lf 2056403)) (node (node (lf 981871590655615122) (lf 123155906297886) (lf 981871590655615122) (lf 981871590655615122)) (lf 95507501207548606221221916) (lf 119311441666201) (lf 16846282943)) (node (node (lf 7084274890716363292816) (lf 123157382692916) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 55530236715013) (lf 14967070935) (lf 3326247))) (node (node (node (lf 95117487743109) (lf 3539301) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452239) (lf 131955757547606) (lf 16040452239) (lf 16040452239)) (lf 6375989319) (lf 139104127590573)) (node (node (lf 30238247673863) (lf 11275534360) (lf 30238247673863) (lf 30238247673863)) (lf 12282405017) (lf 9002984002601856041108) (lf 16712114389)) (node (node (lf 52231030431759) (lf 1597475) (lf 52231030431759) (lf 52231030431759)) (lf 139100905971869) (lf 9150593986187708924056) (lf 8120967233)) (node (node (lf 10773348923200854310916) (lf 126456051843126) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 47834058006599) (lf 6913040483) (lf 3506485))))) (node (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855906) (lf 138550679928886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 56630687948871) (lf 59930162274341)) (node (node (lf 112711552966797) (lf 3506535) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605713) (lf 15033262176) (lf 35737416605713) (lf 35737416605713)) (lf 14027448463) (lf 62129856897103)) (node (node (lf 47832446984211) (lf 13087473688) (lf 47832446984211) (lf 47832446984211)) (lf 12282306713) (lf 103366625961301253300994070) (lf 16443547829)) (node (node (lf 7010483411371519295630) (lf 14227767331) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 9298023808193998979228) (lf 6107586587) (lf 1729448235124916288))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (node (lf 483373) (lf 14227767363) (lf 483373) (lf 483373)) (lf 44535120453701) (lf 16175128805)) (node (node (lf 82209907429036952849072136) (lf 3252619) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 106114751733905) (lf 16108052592) (lf 106114751733905) (lf 106114751733905)) (lf 53331750363153) (lf 16175194321)) (node (node (lf 6715326495144419672198) (lf 98966515908636) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4228358203) (lf 48934106603593) (lf 16577781975)) (node (node (lf 18143888220177) (lf 16643981347) (lf 18143888220177) (lf 18143888220177)) (lf 12819292319) (lf 15101173917) (lf 3244301))) (node (node (node (lf 13355786375) (lf 3391829) (lf 13355786375) (lf 13355786375)) (node (lf 3288703013) (lf 16644595832) (lf 3288703013) (lf 3288703013)) (lf 1695949) (lf 16712081609)) (node (node (lf 46730922074131) (lf 3539325) (lf 46730922074131) (lf 46730922074131)) (lf 12550824083) (lf 132505178546321) (lf 679987)) (node (node (lf 14563942553) (lf 10603487262) (lf 14563942553) (lf 14563942553)) (lf 33539064504349) (lf 53332287234073) (lf 2056411)) (node (node (lf 106113677910161) (lf 1925288) (lf 106113677910161) (lf 106113677910161)) (lf 680003) (lf 52232909938719) (lf 3490077))) (node (node (node (lf 92918464454789) (lf 3440993) (lf 92918464454789) (lf 92918464454789)) (node (lf 4228243495) (lf 126458065109076) (lf 4228243495) (lf 4228243495)) (lf 12249124497688531337228) (lf 1941613)) (node (node (lf 6641530511650192507012) (lf 123154966773776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11437260579116744491030) (lf 8043744303020015894674) (lf 8389599349)) (node (node (lf 33537051025429) (lf 136350046027806) (lf 33537051025429) (lf 33537051025429)) (lf 103916399665309) (lf 136903762026697) (lf 137454927200446)) (node (node (lf 319523) (lf 131953475846196) (lf 319523) (lf 319523)) (lf 125907840344261) (lf 14966972575) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3178813) (lf 1204359) (lf 1204359)) (node (lf 56628540137479) (lf 116561118134336) (lf 56628540137479) (lf 56628540137479)) (lf 98531217821735768159698950) (lf 15906676933)) (node (node (lf 25840603766799) (lf 3342701) (lf 25840603766799) (lf 25840603766799)) (node (lf 106114751783081) (lf 138553498501216) (lf 106114751783081) (lf 106114751783081)) (lf 16040845519) (lf 16175194319)) (node (node (lf 84023517438318590189256710) (lf 123155503644696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953493657) (lf 103367511432038389123694614) (lf 8121147479)) (node (node (lf 8191210140627843072142) (lf 15033172003) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738356211743) (lf 2056411) (lf 3227907))) (node (node (node (lf 13221601413) (lf 3457353) (lf 13221601413) (lf 13221601413)) (node (lf 483363) (lf 15033172035) (lf 483363) (lf 483363)) (lf 12101460469257547055112) (lf 16712081639)) (node (node (lf 7674638256168252850312) (lf 3473785) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 7084346957107568115856) (lf 16913358972) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 123709085573321) (lf 1007733)) (node (node (lf 1253401) (lf 13087506460) (lf 1253401) (lf 1253401)) (lf 3959840795) (lf 66526963769431) (lf 1693419988264583256)) (node (node (lf 53328528777233) (lf 12080971828) (lf 53328528777233) (lf 53328528777233)) (lf 35738356260897) (lf 16980287645) (lf 3490067))) (node (node (node (lf 13355901063) (lf 3539285) (lf 13355901063) (lf 13355901063)) (node (lf 7315234853) (lf 117661166649416) (lf 7315234853) (lf 7315234853)) (lf 1695939) (lf 1117024664420122824)) (node (node (lf 29139004497941) (lf 3342721) (lf 29139004497941) (lf 29139004497941)) (lf 33538661720085) (lf 1728595) (lf 2007251)) (node (node (lf 32437673631771) (lf 100066161770526) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311925) (lf 119311441764553) (lf 8389615725)) (node (node (lf 123705863938201) (lf 100067638165556) (lf 123705863938201) (lf 123705863938201)) (lf 1728707) (lf 15101321435) (lf 3211553))) (node (node (node (lf 110512261243017) (lf 3309923) (lf 110512261243017) (lf 110512261243017)) (node (lf 7449600047) (lf 136353669906516) (lf 7449600047) (lf 7449600047)) (lf 1941709) (lf 110016382146554406048989228)) (node (node (lf 1237015) (lf 131951059927056) (lf 1237015) (lf 1237015)) (lf 11437512784544503480342) (lf 12544308436063486623764) (lf 8389566565)) (node (node (lf 10478020867438799912972) (lf 12080021539) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 106115557138589) (lf 123709622395033) (lf 8389599329)) (node (node (lf 1368227) (lf 12214362166) (lf 1368227) (lf 1368227)) (lf 125908377247941) (lf 12986944728738332016672) (lf 3211569)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 126456722931776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023109831) (lf 56631493189671)) (node (node (lf 113810124972175) (lf 3285391) (lf 113810124972175) (lf 113810124972175)) (node (lf 132504104607919) (lf 136354743648356) (lf 132504104607919) (lf 132504104607919)) (lf 1712209) (lf 16040911023)) (node (node (lf 118208171548823) (lf 15771828248) (lf 118208171548823) (lf 118208171548823)) (lf 16711590041) (lf 9076798002144061571270) (lf 7986667575)) (node (node (lf 18144022470673) (lf 15435874339) (lf 18144022470673) (lf 18144022470673)) (lf 12953575611) (lf 15101288605) (lf 3326211))) (node (node (node (lf 1543577607) (lf 3195211) (lf 1543577607) (lf 1543577607)) (node (lf 1532077) (lf 15435874371) (lf 1532077) (lf 1532077)) (lf 13490512009) (lf 16711999657)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (lf 3959857203) (lf 132505178595473) (lf 1007735)) (node (node (lf 10330573015638421454868) (lf 123155772080156) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 16845873339) (lf 66526426882073) (lf 2056315)) (node (node (lf 53330676293657) (lf 1597608) (lf 53330676293657) (lf 53330676293657)) (lf 12953575613) (lf 1135030266031079580) (lf 3408153))) (node (node (node (lf 40133315338247) (lf 3490135) (lf 40133315338247) (lf 40133315338247)) (node (lf 15906250925) (lf 13422649416) (lf 15906250925) (lf 15906250925)) (lf 1925339) (lf 893035)) (node (node (lf 46732801155093) (lf 10939924496) (lf 46732801155093) (lf 46732801155093)) (lf 11363716796102272647188) (lf 6107619411) (lf 2023635)) (node (node (lf 87421711769747) (lf 109961766567966) (lf 87421711769747) (lf 87421711769747)) (lf 33538661785629) (lf 136904298930391) (lf 16980549869)) (node (node (lf 123705863905425) (lf 109963242962996) (lf 123705863905425) (lf 123705863905425)) (lf 55530505183301) (lf 15101321423) (lf 3309861))) (node (node (node (lf 24740957921293) (lf 3424613) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745419407) (lf 126458199326806) (lf 11745419407) (lf 11745419407)) (lf 5436465223) (lf 139104396091597)) (node (node (lf 17044108140551) (lf 86871619387416) (lf 17044108140551) (lf 17044108140551)) (lf 9076653868811560468630) (lf 14295916741) (lf 7852564533)) (node (node (lf 52231030448159) (lf 12885426211) (lf 52231030448159) (lf 52231030448159)) (lf 139101174472861) (lf 8265118743802991411352) (lf 8389402689)) (node (node (lf 55528894341157) (lf 117659958689846) (lf 55528894341157) (lf 55528894341157)) (lf 8412670170696942895236) (lf 15101272225) (lf 3391797)))) (node (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 1384615) (lf 136352327729216) (lf 1384615) (lf 1384615)) (lf 7896134315035445444742) (lf 13208400242012120989734)) (node (node (lf 927837191354310790) (lf 3482023) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 132503030833321) (lf 131956831289446) (lf 132503030833321) (lf 132503030833321)) (lf 53331750412305) (lf 1974385)) (node (node (lf 118209782145171) (lf 86871887822876) (lf 118209782145171) (lf 118209782145171)) (lf 16711491737) (lf 9076798002144061472918) (lf 16712130743)) (node (node (lf 35736342749209) (lf 1335403) (lf 35736342749209) (lf 35736342749209)) (lf 12953575583) (lf 15101239501) (lf 3547567))) (node (node (node (lf 4764917767) (lf 3342667) (lf 4764917767) (lf 4764917767)) (node (lf 1532067) (lf 1597547) (lf 1532067) (lf 1532067)) (lf 647245) (lf 16175112361)) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 123709085556881) (lf 1007699)) (node (node (lf 88520954929301) (lf 15771861020) (lf 88520954929301) (lf 88520954929301)) (lf 9224227824150620029082) (lf 66526426865737) (lf 13946297033705294348346)) (node (node (lf 106113677910173) (lf 15033761888) (lf 106113677910173) (lf 106113677910173)) (lf 869299194305052832) (lf 53332690034775) (lf 3244315))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707709976289488437388) (lf 138551887888456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 7315529805) (lf 1941739)) (node (node (lf 99516339626131) (lf 105562780467216) (lf 99516339626131) (lf 99516339626131)) (lf 9002857884217955877012) (lf 14295916691) (lf 2056371)) (node (node (lf 981886983952629915) (lf 125354929586206) (lf 981886983952629915) (lf 981886983952629915)) (lf 95509714830349899919622172) (lf 136903762043033) (lf 16040845503)) (node (node (lf 8264866511433774596240) (lf 125356405981236) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 55531042086981) (lf 14967070879) (lf 3162411))) (node (node (node (lf 95118293082253) (lf 3359079) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959783715618958) (lf 136353804124246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 7449862223) (lf 130307497500845)) (node (node (lf 47830433718279) (lf 98966247473176) (lf 47830433718279) (lf 47830433718279)) (lf 16711606453) (lf 1761367) (lf 16712114357)) (node (node (lf 86440483642843358226989070) (lf 1335363) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 139100905906333) (lf 1794139) (lf 7584096321)) (node (node (lf 95119098552453) (lf 12214689846) (lf 95119098552453) (lf 95119098552453)) (lf 56630151028807) (lf 106993846205060452603936802) (lf 3522869))))) (node (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 12885450816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 56630687883271) (lf 13134604257418382426180)) (node (node (lf 918828892453707908) (lf 3539303) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 62126769446929) (lf 15772418144) (lf 62126769446929) (lf 62126769446929)) (lf 14966972615) (lf 62129856897071)) (node (node (lf 47830836371463) (lf 109961363914776) (lf 47830836371463) (lf 47830836371463)) (lf 16711606441) (lf 103367511432038939215151126) (lf 16443416757)) (node (node (lf 8191075032088930599054) (lf 14228414548) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1564735) (lf 8255135771) (lf 3162371))) (node (node (node (lf 4630814725) (lf 3375433) (lf 4630814725) (lf 4630814725)) (node (lf 385059) (lf 14228676692) (lf 385059) (lf 385059)) (lf 40136939708425) (lf 16711999717)) (node (node (lf 6493974569610265067656) (lf 3375481) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 132504104607913) (lf 16643981419) (lf 132504104607913) (lf 132504104607913)) (lf 62127843385361) (lf 16175194289)) (node (node (lf 7895918115861830975622) (lf 100066027552796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4094124083) (lf 66526426882133) (lf 16577781943)) (node (node (lf 35736342732825) (lf 16644333688) (lf 35736342732825) (lf 35736342732825)) (lf 12819226783) (lf 16980385949) (lf 3326221))) (node (node (node (lf 11208351879) (lf 3424597) (lf 11208351879) (lf 11208351879)) (node (lf 3288702989) (lf 16912449603) (lf 3288702989) (lf 3288702989)) (lf 1679555) (lf 16712081577)) (node (node (lf 29139004465171) (lf 3383707) (lf 29139004465171) (lf 29139004465171)) (lf 6863008549520194945170) (lf 132506252353681) (lf 111830139851395718072385586)) (node (node (lf 7969714099905612644488) (lf 10940039198) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570860085) (lf 66526963769369) (lf 2056379)) (node (node (lf 123705863954577) (lf 16107503728) (lf 123705863954577) (lf 123705863954577)) (lf 811075) (lf 52232641437727) (lf 3522845))) (node (node (node (lf 110510650499205) (lf 3490145) (lf 110510650499205) (lf 110510650499205)) (node (lf 3154436111) (lf 14227955796) (lf 3154436111) (lf 3154436111)) (lf 1712333) (lf 68727060930661)) (node (node (lf 7822122132367603810436) (lf 125353990062096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11437512784544503578662) (lf 1744981) (lf 8121131109)) (node (node (lf 85835946946058649289785356) (lf 138549069316126) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139100906021045) (lf 119311307448473) (lf 135255903944894)) (node (node (lf 417827) (lf 136351522422836) (lf 417827) (lf 417827)) (lf 112713432342661) (lf 8265145767599913156766) (lf 3326251)))) (node (node (node (node (lf 1335431) (lf 3277117) (lf 1335431) (lf 1335431)) (node (lf 10846928735012479320070) (lf 117660629778496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 118211393167559) (lf 15369543845)) (node (node (lf 43432789811215) (lf 3162479) (lf 43432789811215) (lf 43432789811215)) (node (lf 97318524493969) (lf 15301697636) (lf 97318524493969) (lf 97318524493969)) (lf 14966972559) (lf 16175194287)) (node (node (lf 87421443301523) (lf 125354526933016) (lf 87421443301523) (lf 87421443301523)) (lf 16711688373) (lf 135804653084887) (lf 8121147447)) (node (node (lf 8191210140077751713934) (lf 15033720928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 34638576148511) (lf 1794203) (lf 3252619))) (node (node (node (lf 13221798021) (lf 3490121) (lf 13221798021) (lf 13221798021)) (node (lf 10994736881380318609442) (lf 15033983072) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 12101460473106039095304) (lf 16175128777)) (node (node (lf 7674638256168252833928) (lf 3506553) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8855234388183685070992) (lf 136355548954736) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 132505178595529) (lf 958563)) (node (node (lf 18143619768329) (lf 109961632350236) (lf 18143619768329) (lf 18143619768329)) (lf 8254873627) (lf 53332287348761) (lf 2040055)) (node (node (lf 53330676293661) (lf 12215189558) (lf 53330676293661) (lf 53330676293661)) (lf 4362592317) (lf 16980222109) (lf 3522835))) (node (node (node (lf 13356032135) (lf 3359063) (lf 13356032135) (lf 13356032135)) (node (lf 7315365933) (lf 123158724870216) (lf 7315365933) (lf 7315365933)) (lf 1794255) (lf 1117024664420122792)) (node (node (lf 46731190542357) (lf 83572547584016) (lf 46731190542357) (lf 46731190542357)) (lf 11363464594523139899412) (lf 5839167571) (lf 2007219)) (node (node (lf 50029859676187) (lf 105563719991326) (lf 50029859676187) (lf 50029859676187)) (lf 35738221912093) (lf 136903762043093) (lf 8389615677)) (node (node (lf 106113677893777) (lf 105565196386356) (lf 106113677893777) (lf 106113677893777)) (lf 1859779) (lf 123710025162959) (lf 3178789))) (node (node (node (lf 7379454317793297612932) (lf 3342691) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 91277957943850287122137102) (lf 138552693194836) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1679501) (lf 110016824881924623630434348)) (node (node (lf 17044108140563) (lf 136349106503696) (lf 17044108140563) (lf 17044108140563)) (lf 93696104730988573316399126) (lf 102762974708232082422267924) (lf 8389566549)) (node (node (lf 10805813397) (lf 12080930868) (lf 10805813397) (lf 10805813397)) (lf 139101174472885) (lf 136904298930329) (lf 8389599297)) (node (node (lf 1466531) (lf 13087719478) (lf 1466531) (lf 1466531)) (lf 125908377182341) (lf 15101321425) (lf 3244337)))) (node (node (node (node (lf 873787397950718084) (lf 3375425) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707362447522) (lf 12885778496) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 118211393151111) (lf 13208400242012121219142)) (node (node (lf 113811198713999) (lf 3309935) (lf 113811198713999) (lf 113811198713999)) (node (lf 132503030849681) (lf 138553766936676) (lf 132503030849681) (lf 132503030849681)) (lf 53331750412361) (lf 131407143362735)) (node (node (lf 118207768879239) (lf 131951596797976) (lf 118207768879239) (lf 118207768879239)) (lf 12953395353) (lf 8191327264458147414166) (lf 2040055)) (node (node (lf 35736342749213) (lf 15436374118) (lf 35736342749213) (lf 35736342749213)) (lf 106115691372703) (lf 16980336853) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3244363) (lf 2617319431) (lf 2617319431)) (node (lf 1925293) (lf 15436636262) (lf 1925293) (lf 1925293)) (lf 13490495625) (lf 15503794345)) (node (node (lf 12013707411) (lf 3277179) (lf 12013707411) (lf 12013707411)) (lf 3557187603) (lf 123709085556937) (lf 974931)) (node (node (lf 10330573011789929414664) (lf 125354795368476) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12819325107) (lf 53332287332425) (lf 8389615707)) (node (node (lf 87046201075363972919820304) (lf 13423149128) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12953575585) (lf 1135026967093543068) (lf 3473689))) (node (node (node (lf 40133852209159) (lf 3539287) (lf 40133852209159) (lf 40133852209159)) (node (lf 12684992677) (lf 15772221512) (lf 12684992677) (lf 12684992677)) (lf 1053962173398220994) (lf 909419)) (node (node (lf 29139004465157) (lf 11275468816) (lf 29139004465157) (lf 29139004465157)) (lf 93091568025196665124454420) (lf 5839151123) (lf 2023603)) (node (node (lf 102815008792731) (lf 116558836432926) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810925) (lf 123709622509721) (lf 16980484285)) (node (node (lf 123708011454617) (lf 116560312827956) (lf 123708011454617) (lf 123708011454617)) (lf 55531042054213) (lf 123710025097375) (lf 3211559))) (node (node (node (lf 42333143965709) (lf 3457381) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040452263) (lf 14362173526) (lf 16040452263) (lf 16040452263)) (lf 6376005711) (lf 139104396091565)) (node (node (lf 30238650343447) (lf 10200834072) (lf 30238650343447) (lf 30238650343447)) (lf 12953510069) (lf 14564368581) (lf 7852433461)) (node (node (lf 52228882915351) (lf 12886237248) (lf 52228882915351) (lf 52228882915351)) (lf 103915996946589) (lf 9150562459341049888920) (lf 8121098337)) (node (node (lf 55528894275589) (lf 123157516910646) (lf 55528894275589) (lf 55528894275589)) (lf 8412670172895966150788) (lf 15101206689) (lf 3424565)))) (node (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (node (lf 1384613) (lf 138551351017536) (lf 1384613) (lf 1384613)) (lf 8486430125394151096454) (lf 15504007367)) (node (node (lf 1187857) (lf 3359091) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 136354877866086) (lf 106114751766673) (lf 106114751766673)) (lf 44535388905489) (lf 13577312605488510795824)) (node (node (lf 118208171532423) (lf 10469269532) (lf 118208171532423) (lf 118208171532423)) (lf 864791196094234776) (lf 9076798001593970114710) (lf 2023655)) (node (node (lf 53328528793625) (lf 1925283) (lf 53328528793625) (lf 53328528793625)) (lf 12819325111) (lf 16980386005) (lf 3383707))) (node (node (node (lf 4765048839) (lf 3391821) (lf 4765048839) (lf 4765048839)) (node (lf 1925307) (lf 16107044931) (lf 1925307) (lf 1925307)) (lf 745549) (lf 16711983305)) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 132505178579089) (lf 1007667)) (node (node (lf 10805780631) (lf 131951865233436) (lf 10805780631) (lf 10805780631)) (lf 1548349) (lf 48933972287513) (lf 2072827)) (node (node (lf 123705863954589) (lf 15302197348) (lf 123705863954589) (lf 123705863954589)) (lf 1597507) (lf 53332690001999) (lf 3277083))) (node (node (node (lf 9740205138888510980100) (lf 3342687) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 117661971955796) (lf 1433647) (lf 1433647)) (lf 5436448781) (lf 1958123)) (node (node (lf 117110136283283) (lf 13087408144) (lf 117110136283283) (lf 117110136283283)) (lf 1499191) (lf 14698602707) (lf 1728691)) (node (node (lf 981886983818403986) (lf 126454441230366) (lf 981886983818403986) (lf 981886983818403986)) (lf 106115557187765) (lf 123709622493385) (lf 137455464202462)) (node (node (lf 8265006124671624773784) (lf 126455917625396) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 46734412128261) (lf 14967038159) (lf 3195179))) (node (node (node (lf 112710479126669) (lf 3408231) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450033) (lf 138552827412566) (lf 1450033) (lf 1450033)) (lf 14027448519) (lf 8855504637150434525356)) (node (node (lf 47832447000599) (lf 100065759117336) (lf 47832447000599) (lf 47832447000599)) (lf 12953510057) (lf 52232641470487) (lf 16980549861)) (node (node (lf 86441664369572614550798358) (lf 1597603) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7084401006900703232156) (lf 6376087635) (lf 1729450434685173856)) (node (node (lf 125905692598437) (lf 15772074038) (lf 125905692598437) (lf 125905692598437)) (lf 56630687899719) (lf 8634112179769926238370) (lf 3359031))))) (node (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 13087801408) (lf 1368103) (lf 1368103)) (lf 98530627489893313900199942) (lf 13134604257418382426148)) (node (node (lf 1171471) (lf 3178861) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333678124) (lf 131956428636256) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 16040714439) (lf 13503521126143666798638)) (node (node (lf 47832447049751) (lf 116558433779736) (lf 47832447049751) (lf 47832447049751)) (lf 16711606425) (lf 103367511405016791359471638) (lf 2023543)) (node (node (lf 8191210140627843104918) (lf 14362001443) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356244535) (lf 1827035) (lf 3187075))) (node (node (node (lf 10000343173) (lf 3408201) (lf 10000343173) (lf 10000343173)) (node (lf 483375) (lf 14362001475) (lf 483375) (lf 483375)) (lf 44535120453641) (lf 15504023753)) (node (node (lf 7674638247921714299016) (lf 3408249) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 132503030800529) (lf 16644923512) (lf 132503030800529) (lf 132503030800529)) (lf 62128917192721) (lf 1085498367919390896)) (node (node (lf 7896026205551489900690) (lf 105563585773596) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 4228341787) (lf 48934106603545) (lf 16577650871)) (node (node (lf 53328528777241) (lf 16912449571) (lf 53328528777241) (lf 53328528777241)) (lf 7084410014100092207262) (lf 16980287693) (lf 3457297))) (node (node (node (lf 13355835527) (lf 3473749) (lf 13355835527) (lf 13355835527)) (node (lf 7315267629) (lf 16913031292) (lf 7315267629) (lf 7315267629)) (lf 1794253) (lf 16174882985)) (node (node (lf 46732801122323) (lf 3178881) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 8265082710607389065360) (lf 2023669)) (node (node (lf 1269787) (lf 11275583518) (lf 1269787) (lf 1269787)) (lf 35738221977645) (lf 66526426767385) (lf 16846119099)) (node (node (lf 123708011454623) (lf 16644374648) (lf 123708011454623) (lf 123708011454623)) (lf 1614019) (lf 12913153249393756454942) (lf 3490079))) (node (node (node (lf 110511187370117) (lf 3514795) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449468967) (lf 15772319828) (lf 7449468967) (lf 7449468967)) (lf 1679557) (lf 68726792429645)) (node (node (lf 7822230220957885309074) (lf 126453501706256) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11437512784544503578646) (lf 12544308436063486623812) (lf 8121131093)) (node (node (lf 10478020867438799962132) (lf 1376291) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 139100906021021) (lf 136903762026649) (lf 1126035162746568894)) (node (node (lf 811043) (lf 138550545711156) (lf 811043) (lf 811043)) (lf 117111478853765) (lf 1843297) (lf 3440943)))) (node (node (node (node (lf 1597575) (lf 3162431) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 123158187999296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 127008023060679) (lf 9003074083391570215076)) (node (node (lf 113809185431687) (lf 3211631) (lf 113809185431687) (lf 113809185431687)) (node (lf 132503030849705) (lf 15772450916) (lf 132503030849705) (lf 132503030849705)) (lf 16040714383) (lf 132507191861423)) (node (node (lf 118207768879251) (lf 126454038577176) (lf 118207768879251) (lf 118207768879251)) (lf 12148088985) (lf 122610110881943) (lf 7986798679)) (node (node (lf 1318945) (lf 15301640227) (lf 1318945) (lf 1318945)) (lf 34638307647519) (lf 15101288661) (lf 3260675))) (node (node (node (lf 7231862348606289805445) (lf 3539273) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1433773) (lf 15301640259) (lf 1433773) (lf 1433773)) (lf 12101460473106039078920) (lf 16175128745)) (node (node (lf 5570207763) (lf 3539321) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 138554572243056) (lf 1466419) (lf 1466419)) (lf 132506252353743) (lf 958547)) (node (node (lf 10330320810210796666888) (lf 116558702215196) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 94905178124558541550665754) (lf 66526426882121) (lf 2040053)) (node (node (lf 35736342700049) (lf 12886278208) (lf 35736342700049) (lf 35736342700049)) (lf 4362575905) (lf 1008926177527169180) (lf 3277079))) (node (node (node (lf 7305658333200028598407) (lf 3408215) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315234829) (lf 125357748158536) (lf 7315234829) (lf 7315234829)) (lf 1925327) (lf 1080990369708572840)) (node (node (lf 29138736029701) (lf 85771570872336) (lf 29138736029701) (lf 29138736029701)) (lf 11363716799950764785700) (lf 6107603027) (lf 2056439)) (node (node (lf 10404369013426501156891) (lf 10603749406) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 68723839311917) (lf 119311441764505) (lf 14020088513050675347516)) (node (node (lf 123705863938193) (lf 12080144436) (lf 123705863938193) (lf 123705863938193)) (lf 1613893) (lf 15101321431) (lf 3195173))) (node (node (node (lf 1155085) (lf 3375461) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 123159664394326) (lf 12819243183) (lf 12819243183)) (lf 15906480269) (lf 139104396091621)) (node (node (lf 30238247673875) (lf 138548129792016) (lf 30238247673875) (lf 30238247673875)) (lf 12819292339) (lf 12544308434414017740820) (lf 8389566517)) (node (node (lf 6936696433977169445004) (lf 12214255651) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557073053) (lf 136903761928345) (lf 8389533793)) (node (node (lf 1859747) (lf 109963377180726) (lf 1859747) (lf 1859747)) (lf 7822338331541218279556) (lf 15101321377) (lf 3309873)))) (node (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 15772155968) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127007486173319) (lf 13208400242012121219110)) (node (node (lf 113810124955783) (lf 3342703) (lf 113810124955783) (lf 113810124955783)) (node (lf 106114751766697) (lf 15435915366) (lf 106114751766697) (lf 106114751766697)) (lf 44535523123217) (lf 16040714415)) (node (node (lf 118209782161559) (lf 136349643374616) (lf 118209782161559) (lf 118209782161559)) (lf 16711688361) (lf 9076798002144061571222) (lf 16712130791)) (node (node (lf 53328528793629) (lf 876579) (lf 53328528793629) (lf 53328528793629)) (lf 12953575607) (lf 14698586269) (lf 3416479))) (node (node (node (lf 4764803079) (lf 3260747) (lf 4764803079) (lf 4764803079)) (node (lf 1532079) (lf 876611) (lf 1532079) (lf 1532079)) (lf 14564270217) (lf 16712081637)) (node (node (lf 10403111059) (lf 3309947) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 132505178579145) (lf 974899)) (node (node (lf 10330573015638421454856) (lf 126454307012636) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12819325083) (lf 66526963769429) (lf 8389615675)) (node (node (lf 88521357631641) (lf 14228455508) (lf 88521357631641) (lf 88521357631641)) (lf 106115691323553) (lf 1135030265628426396) (lf 3490073))) (node (node (node (lf 13745036271621) (lf 3211615) (lf 13745036271621) (lf 13745036271621)) (node (lf 15906349229) (lf 131954818023496) (lf 15906349229) (lf 15906349229)) (lf 1679437) (lf 876643)) (node (node (lf 46732801187861) (lf 98965710602256) (lf 46732801187861) (lf 46732801187861)) (lf 11363716799950764670996) (lf 14430150867) (lf 2056419)) (node (node (lf 120407194837147) (lf 117658348077086) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810909) (lf 136903762043081) (lf 1139548161054703804)) (node (node (lf 123708011454609) (lf 117659824472116) (lf 123708011454609) (lf 123708011454609)) (lf 46734143692805) (lf 15101321375) (lf 3309863))) (node (node (node (lf 9887797121270329483268) (lf 3506533) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16040583343) (lf 15772336214) (lf 16040583343) (lf 16040583343)) (lf 7449747535) (lf 132507057627309)) (node (node (lf 47830836387863) (lf 10939990040) (lf 47830836387863) (lf 47830836387863)) (lf 12282405033) (lf 14564368533) (lf 16980582645)) (node (node (lf 52231030431767) (lf 548899) (lf 52231030431767) (lf 52231030431767)) (lf 139100905971885) (lf 9150593986187843141784) (lf 8121098305)) (node (node (lf 10773132750418740527108) (lf 125356540198966) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1630279) (lf 1013431976446263456) (lf 3473717)))) (node (node (node (node (lf 2483134469) (lf 3342661) (lf 2483134469) (lf 2483134469)) (node (lf 1450153) (lf 13422362691) (lf 1450153) (lf 1450153)) (lf 8486466154191170060422) (lf 16040911047)) (node (node (lf 26939175837705) (lf 3391859) (lf 26939175837705) (lf 26939175837705)) (node (lf 132504104607917) (lf 138553901154406) (lf 132504104607917) (lf 132504104607917)) (lf 62128917192781) (lf 16175194349)) (node (node (lf 118209782210711) (lf 10940022812) (lf 118209782210711) (lf 118209782210711)) (lf 1116992775226982552) (lf 1777753) (lf 2023639)) (node (node (lf 53328528793617) (lf 16107044899) (lf 53328528793617) (lf 53328528793617)) (lf 12819325087) (lf 15101239453) (lf 3178761))) (node (node (node (lf 9597689991) (lf 3342673) (lf 9597689991) (lf 9597689991)) (node (lf 1053944579064430754) (lf 16107724912) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 876635) (lf 16711983273)) (node (node (lf 15944596496403) (lf 3473789) (lf 15944596496403) (lf 15944596496403)) (lf 12148170899) (lf 132506252353737) (lf 811091)) (node (node (lf 14563877015) (lf 136349911810076) (lf 14563877015) (lf 14563877015)) (lf 35738222026805) (lf 66526426865689) (lf 16980599003)) (node (node (lf 106113677910169) (lf 15436415078) (lf 106113677910169) (lf 106113677910169)) (lf 565315) (lf 53332690001951) (lf 3391773))) (node (node (node (lf 110510650499207) (lf 3375457) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288719399) (lf 123159530176596) (lf 3288719399) (lf 3288719399)) (lf 7315497029) (lf 1925347)) (node (node (lf 99516339626117) (lf 116557896908816) (lf 99516339626117) (lf 99516339626117)) (lf 34638307680295) (lf 14430134419) (lf 9224480056518695862450)) (node (node (lf 981886983952621714) (lf 10604077086) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557187741) (lf 136904298930389) (lf 137455464202430)) (node (node (lf 1335331) (lf 12080472116) (lf 1335331) (lf 1335331)) (lf 55531042021381) (lf 122609976598687) (lf 3244331))) (node (node (node (lf 112711552868493) (lf 3424615) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416622097) (lf 125359358771296) (lf 35737416622097) (lf 35737416622097)) (lf 14966989007) (lf 9298226494919463764140)) (node (node (lf 30238650327059) (lf 105563317338136) (lf 30238650327059) (lf 30238650327059)) (lf 12953510041) (lf 52232641372183) (lf 16980549845)) (node (node (lf 86441664369572614550765582) (lf 13422362659) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 9298023808194401697948) (lf 8255168603) (lf 1729450434685173824)) (node (node (lf 125906229469349) (lf 131953610063926) (lf 125906229469349) (lf 125906229469349)) (lf 47833655336967) (lf 1876069) (lf 3408183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x292239dc6590e75 0x1402559c5410a6e 0x140255ac3fd0a52 0x297a55bc4030b7a) (w 0x29ba55cca5d0a56 0x2ae655c85370a4a 0x141255dc5ab127d 0xe6411f4abd899a)) (q (w 0x22ec4384abf8726 0x142435a85029583 0x1ec43ce884d0a07 0x140a561c1370a13) (w 0xb42562c5bf0a5a 0x2b1e15886f501a6 0x2b2638f85dd0a25 0x1ff2565c8c51099))) (q (q (w 0x2b3e3d88acd918a 0x2b46158813305ce 0x22ec45c4ad381a6 0x1e1c3e681f89173) (w 0x4ca56ac0010f0a 0x29a56bc0fd0a4e 0x2b6622a8085011e 0x2b6e36986d90eb9)) (q (w 0x141456ecacb0f61 0x16c298813715bf 0x1adc361850495c3 0x2b9615882e695c7) (w 0x148c2754ae7820e 0x1c7c28b4ae9899a 0x141a089c11315d7 0x1c4c2918aed820e)))) (q (q (q (w 0x1b4c28d4aef899a 0x173420685158a2a 0x2bc606582d08a37 0x2bce36186af0692) (w 0x26ba562c0f71589 0x276a57aca1b0636 0x2bde4f189e70cde 0x2be637d87011561)) (q (w 0x2a2c50e81c712c9 0xc3c18589ae95f7 0x2bfe2fc861495fb 0x159e2b3856f1491) (w 0x159c52c856514d5 0x24142b189068acf 0x29322b3c567122e 0x29622b7c56f0ada))) (q (q (w 0x15be2b78a890ad6 0x245c48285691215 0x22ec3df456f8ade 0x274c2b289d48f7f) (w 0x2c0e18d89aa9603 0x23144204b0593ca 0x71c50d484d909a 0x1f02583ca8912c6)) (q (w 0x205a584c7f51152 0xc6457a4b0b9176 0x2c3e346827a961b 0x2c34588c315138d) (w 0x6fc4ac4af595ea 0xe6c0c14b1383aa 0x26dc2b089ba8307 0x2c5e42684ec962b))))) (q (q (q (q (w 0x22763ce889d0d89 0x2c661878313138d 0x2a2258dc3a5047d 0x2c765408a4d0c62) (w 0x2baa3fac8a90fe9 0x25244ea84d70bc2 0x10440274b1f93ae 0x2c8e1cd87609643)) (q (w 0x2c96440889b10a1 0xb94593cacd0fe1 0xe5c344875e9653 0x1822392c7250e7a) (w 0x22ec4214b2b8d7e 0x28243208a10965b 0x15945054b2f935e 0xc0c4f44b319412))) (q (q (w 0xc544d64b33935e 0x23fa599cb3305fe 0x23f447c8b3585fa 0x2c2416a4b379666) (w 0x219c43242d582d6 0xec458587f290cb 0x161419681509613 0x23fc18b89168b0b)) (q (w 0x2112585caf511f2 0x2ce63e088459152 0x60a59dc16b09de 0xc2447f4183837e) (w 0x2c1259ecafd11f2 0x1cf43ab4b3f9632 0x2d0e20885149683 0x2d164f7856513e1)))) (q (q (q (w 0x13ba5a1c5cf1685 0x2b3440a4b478dce 0x24fc18d89209693 0x16062c085ea9697) (w 0x24825a6c297047d 0xc544a34b4f862a 0x26145338abe96a3 0x9a413282e496a7)) (q (w 0x9a615882d284cb 0xb3616b86b10599 0xb5e37d86f713cd 0x2d5636686db0ead) (w 0x26aa3ccc7990f85 0x1f0e57e89cd062a 0x11043f1885b1071 0x104400a4b57845a))) (q (q (w 0x13a435784f096b3 0x8b43ca87e489d3 0x1f96594826889e3 0x2ca63f988bb114d) (w 0x1f96158870d0fc9 0x44a5adc39b0315 0xc3c4eb41138bc2 0x41c4a34b5d9372)) (q (w 0x26ac18189ca96bf 0xc3c17c89ac96c3 0x24925b0cb6116c7 0x1fca5b2c9210606) (w 0x290c00a4b679176 0xc0c4fd4a43934a 0xc6c5004b699382 0xc6c52c4b6b8606)))))) (q (q (q (q (q (w 0x219c3fc4b6d936a 0xb4c5b8c84916df 0x2dce37a82b109da 0x2dd643a889b108d) (w 0x8fa5bbc60909da 0x219c4244b79873a 0x27640ea89cc9093 0x2d661e48b5896f7)) (q (w 0x2df653781d51419 0x2dfe0e581c9141d 0x2e060e581b712b1 0x13b45c1cb2d114d) (w 0x21ee462887a970b 0x8b25c3c6c309d9 0x175c2fb47e38fc6 0xc6c5444b898382))) (q (q (w 0x1ddc48a4b8b9376 0x2e3e2d288f0971b 0x2d6e0e385d716b5 0x525c8c6c90ec1) (w 0x140a4a8c94512a2 0x1fd445e4b938a56 0x2e5e45488bc972b 0x26da5ccc31b1371)) (q (w 0x1e6c42a4b9b8a6a 0x1b7a5cec8050a16 0x1b0c16847478e8e 0x6860d088f2973f) (w 0x1d72414c8a91051 0x228c3c54ba18e7a 0x2e9600087df1747 0x2e9e1b28377047d)))) (q (q (q (w 0x11040008ba31069 0x2ea615882ce9747 0x2eae42188bb104d 0x8fa5d6c2b105c9) (w 0x1e4a1b3c36706f6 0xafc05d47938f2a 0x2ebe35f86048f2b 0x1e5c421887109ce)) (q (w 0x2ec6433885290e3 0x1cfc36f4bb39006 0x1bd406b84ea8e7f 0x28441ea8a08976b) (w 0x27a418b89ac976f 0x2eee38985009773 0x28345dec3171371 0x2f0619e83ba977f))) (q (q (w 0x28625e1c76f13c5 0x13345dd4bc58ede 0x2f1e26684ea9777 0x140a5e4c76f1389) (w 0x1c4c5734bcb9766 0x2f363a185e495cf 0xba25e7c745047d 0xac42818bd19766)) (q (w 0x219c4164bd381fa 0x1ee63cd87b8905b 0x248a5eac3d509cd 0x211445e4bd7819a) (w 0x1e343c58000908b 0x1e3636184ea8f17 0x5540c348bd85a6 0x2f6e26e874697b3))))) (q (q (q (q (w 0x2f764e983d513b5 0x27ba5efc0eb0265 0x20125f0c9f707aa 0x34c13448058f36) (w 0x1e6e3cd87fa97c7 0x1fee1ef83d7149d 0x26aa527cba50459 0x1f7c1164ba5862e)) (q (w 0x20d641a84408fbf 0x8fa1aec35d047d 0x22621b1c37506c6 0xf5421448999136) (w 0x2f9e18889c897cb 0x1fce3f988bb0f65 0x2fa637a80d305a5 0x1ed4415c89b1055))) (q (q (w 0x2f5e0698bd697d7 0x2fb63cb884309d1 0x249a5f7c05b11a9 0x1eca5f8c1b3034e) (w 0x1e140004bf3965a 0xc5c4e447858f0e 0x210c2754787943a 0x2b2c3f847978f2e)) (q (w 0x2b5c56e85069087 0x2fd6266871301fa 0x1d7a5e8cbd10a0d 0x19845e74bf7872e) (w 0x2fe65f98132979f 0x2fcc2754bfb89d6 0x7840f28be897fb 0x1c4c1c582ea97ff)))) (q (q (q (w 0x300e39e875e9803 0xb8e17586b705c5 0x3dc4a542eb870a 0x301e18889ae980b) (w 0x2832604c77b135d 0x1c4c5e94c0b8ef6 0x3036361850697a7 0xcce12b83330701)) (q (w 0x1e763ce87fd05d1 0xb423fec07b0151 0x1aa45b7c7b716de 0x30465f58136981f) (w 0x2722609c39f0ecd 0x1dec4f14c15860a 0x2f463898bd0982f 0x304a60cc4d70a2d))) (q (q (w 0x2ecc2834c138e8a 0xd72176c71305da 0x8cc1c1435d86d2 0x1dc4507437f86fe) (w 0x306e3b889fe8707 0x23ec4ea852713ad 0x307e59382d0983b 0x2fd2610c4d709f1)) (q (w 0x340924bf58a4e 0x1afc30a41258022 0x3345744c238a0e 0x52c0a68b56984b) (w 0xa7c34f825a984f 0x30ae5d5842e9853 0x144a439cb9710e5 0x17242894b978b9a))))))) (q (q (q (q (q (q (w 0x173c3b04c2d89ba 0x13aa617c727072e 0x3092618cabd109a 0x2aac1ae4c258dda) (w 0xdbc11f435d86da 0x1a244f1435f86be 0x30d62eb87609867 0x13b261bcbfd0261)) (q (w 0x2fac0984c398de2 0x1afc30c4c3b885a 0x2ba44268506987b 0x133438783fd0a46) (w 0x219c4418618987f 0x141c17688530d82 0x21143a742ed8e1e 0x2dd4302484589de))) (q (q (w 0x220644d888090a7 0x17da441c4af0bed 0x17342fb4c418ba2 0x29a2622c4af1887) (w 0x309a623ca490c86 0x22c5274c498116 0x5fc0a581490112 0x1d72044c19302fa)) (q (w 0x2dc4277408b8d02 0x21d644d88749897 0x229261ecc3d0a0d 0x313e2818c4d9596) (w 0xcea628c3f70c31 0x152460c4c5382aa 0x2e0e5c184ea98ab 0x295a62bc66f0ead)))) (q (q (q (w 0x10ba62cca7907fa 0x1e4c0004c5b894a 0x5ac0398c268f27 0x1452039c19302ce) (w 0xe845bc4c5d8b9e 0x2de611b83808743 0x2baa62fc5f90c2d 0x206c40c4c618b9e)) (q (w 0x318e26280ac9033 0xff4632c5f90c31 0x2f3c3af4c678e1e 0x31ae2988a5898d3) (w 0x49e094800b024d 0x21fa094c5231579 0x1294466487f9152 0xdc41b0823e9153))) (q (q (w 0x30c62668c3098db 0x1f22637c3fd0a01 0x1a345e747c99036 0x2aba638c7650ec2) (w 0x31c2639c76d0eee 0x1c743448c131636 0x25940838a029637 0x31d636b860e9827)) (q (w 0x2f3c11f839f0ec1 0x1d8c367876498ef 0x296c1ea8a948ec7 0x8660f582188ecb) (w 0xb1210ac1eb0429 0x197434c42c583da 0x10761e4841c8d33 0x106a2fec3cd0bf9))))) (q (q (q (q (w 0xf2c271441b8792 0xfd61e383f489c7 0xfc21f7c3c707dd 0xf1c1f943f1878e) (w 0x146e2a8851a87e7 0x85a109c1eb0425 0xf2420f421783d6 0x19f632d867c883f)) (q (w 0x81233fc65b0cfd 0x7a4101420583d2 0xcce3a883328407 0x19aa336c6530cd9) (w 0x78c106466b8ca6 0x83e0f1820e841b 0x101a1f0c3bf07c1 0xf0420544078782))) (q (q (w 0x10261e084088817 0x1a1a0fbc1e103ed 0x195c2fd46878caa 0x7e60f081f88bf7) (w 0x2d0a134c6e904d1 0x1bd45f147518aa2 0x2ad63878ab49687 0x2c3255bc70f156d)) (q (w 0x1ba43f24b0d8e52 0x2f8e0838c008fcb 0x2b62600c6ed09d5 0x78456a4ad9801e) (w 0x1e463c8800095ab 0x23c4c7890001 0x1ea405840018f1e 0x1ea63d580b08f1f)))) (q (q (q (w 0x8b2058c7ad0161 0x1f7411647ab8fb6 0x8b63f0822c8f5b 0xcba136c7e704d9) (w 0x202419747db900e 0x1f764188440865f 0x11023f0c8330881 0x20e422047e7906e)) (q (w 0x110641d8440900f 0x17ea231c83d08c5 0x21ac2fd480990da 0x20c644f86c48bf7) (w 0x1cea362c8a10d89 0x22dc39d4833916a 0x1e3e462878e8e77 0x118a3edc8bb0fb5))) (q (q (w 0x22ec41844639176 0x1e9e44d87a69063 0x1f1a3dbc8670f6d 0x219c3d447c790ce) (w 0x1f1640d87c48f53 0xcba058c81b0161 0x22c4407432f9036 0x206e458888c901f)) (q (w 0x1f723d5c8b10f55 0x22cc3e747dd9162 0x20de45988888f9f 0x1eb23c4c8b30f11) (w 0x22cc3f047ad9166 0x1f4645187d08fc3 0x8b2000c8930001 0x224c3f3422d9126)))))) (q (q (q (q (q (w 0x1e4642d87908fcf 0x1f62403c85b100d 0x204c3d247d99026 0x112e22580148f4b) (w 0x521e5c3cb0029 0x25e400a43c7878e 0x20e651d80149027 0x521dec3bd0029)) (q (w 0xf3400a43c98792 0x11162228014879b 0x52228c4510029 0x28c400a483b9366) (w 0x216e5108014907b 0x52433ca250029 0x291c00a486b940e 0x222651f801490db))) (q (q (w 0x52446ca290029 0x28d400a489393da 0x227e48180149137 0x52450ca2d0029) (w 0x237400a48a393a2 0x5649580149163 0x1152009c01308a9 0x2422a48b392fa)) (q (w 0x3e00784548013 0x17f222ac99d1165 0x77c40945fd83de 0x20e64cd88389027) (w 0xf321dec97b0779 0x79c40443cd83de 0x17ee0f385fa9013 0x20f241dc9691075)))) (q (q (q (w 0x260442d483d9322 0x219e4c2886690b7 0x21b2435c97510d5 0x2684444486d9352) (w 0x22364c4888c9113 0x226a449c9711125 0x23dc44f489b932a 0x22864c688a0913f)) (q (w 0x22c2451c96d1145 0x247c00a48b191a6 0x22ce0018ad8802b 0xe2c5738b490761) (w 0xd241a58940916b 0xad41598a4e916f 0x3c0098a429177 0xb9a462caa70012))) (q (q (w 0xb9a469c38b020e 0x174c00748dd900a 0x2ca416849038b96 0x25e61e784f89257) (w 0x29224becb850e55 0x29824cec5250a5e 0x2d5a4d9c6e70dca 0x1824329824708be)) (q (w 0xff44ee49d18c0e 0x9dc1d349ed93a6 0x281e39e8ba10ec2 0xf4c03a849d08c5) (w 0x149455e44638cce 0xd44491449d8e16 0x1b9454a4a218696 0x1ba44ed4a258dc6))))) (q (q (q (q (w 0x5243c74a298dca 0x31240bf478f856a 0x2360bf808d02fa 0x2b9a0bec3491169) (w 0x5fe1c582b1183e 0x2e8a45ac53914d5 0x13a2516c4d1099e 0x2fcc2744a31819a)) (q (w 0xb4251dc139146b 0x28fe5b38b2d170e 0x8fa523c73d0ec1 0x1e2a148c29d0522) (w 0x127c2204ad981de 0xaf462944998932 0xeec1488741093f 0x293e15b8a4e9693))) (q (q (w 0xafc26f81190175 0x13aa06dc0db02a6 0xae41734153819a 0x2f7a5c2c0ef057f) (w 0x17845234ba3831e 0x1c7c5234bdf8e3e 0x31e63318b409893 0x31ee1cb839b1295)) (q (w 0x31f606180ed0265 0x231263fc46b0cf9 0x31242458c818bb2 0xb9a641c71f1806) (w 0x2b3427586c30d6a 0x4cc3d987b1165a 0x1b0c1734c8581ea 0x17841cd8c48990f)))) (q (q (q (w 0x21623480849913 0x11a646d81b9124d 0x322e5a0846b1905 0x2312646c40d1591) (w 0x323e5a0846b0b2a 0x21aa05fc0bf0f21 0x3246004800f0026 0x263a649c39b0775)) (q (w 0x32560f081e70c0e 0x234256cc0f915b1 0xb9a64bc1cd0376 0x19943024c9981ea) (w 0xf145178a451937 0x8b44084c9d877e 0x144a64fc3230722 0xefc2734ca18e46))) (q (q (w 0x19d45a04ca38786 0x324a653cabf194b 0x221c3364ca98376 0x144a3eec6530fba) (w 0x19b2443c723081e 0xe8c523466d848e 0x32b63448ba09957 0x21c2657c6570c0d)) (q (w 0x324a658c66707b6 0x17844a64cb38386 0x32de01d8618996b 0x97e130825f18bd) (w 0x1cac30388751155 0x98637287090bf2 0x13ac27483db1459 0x11ec30a4cb99946)))))))) (q (q (q (q (q (q (q (w 0x32da65ec4791977 0x1ad43954cb78072 0x33063dc88ae997f 0x1d82661c72b026e) (w 0x1cf41d1871f0bc2 0x28744a689e9198b 0x33262f08964998f 0x2d02665c5f90c09)) (q (w 0x222a666c70106da 0x19b6329866d09e2 0x3192445c6890ec5 0x194c6574c658e12) (w 0x333e251842e995f 0x24009800f1079 0xdb44d4835c99a3 0x334e075851486bb))) (q (q (w 0x21c2648ca171921 0x287222dc45908b6 0x2c8a66ac7790ed6 0x20fa66bc9651992) (w 0x117403b84a90f4a 0x194c32b86048953 0x1e9607a82e88ca7 0x22aa41fc68b1741)) (q (w 0x329266cc72b1102 0x2d021bbc70106ee 0xf1c27c4cdb88d6 0x24c25980a899bb) (w 0x338600983c899bf 0x6ec638829f0775 0x2441e4ce38736 0x24007888c99cb)))) (q (q (q (w 0x1d82673ca770026 0x33a639e83770742 0x139a675c4d70a39 0x16644624ced899e) (w 0x2afc6384cef8b5a 0x1ed4415842e99e3 0x33d609b84a319e7 0xa7c1498abf18d1)) (q (w 0x33de1ec842a98d3 0x221a67cc4730bd5 0x2312443c54b09ae 0xfc267dc4ad096e) (w 0x37467ec4f908ce 0x1d043ab4cff800a 0x2e8413b8c768e83 0x1d5a680c3771892))) (q (q (w 0x340e11f8ba70cea 0x119c682c00907e1 0x20144424d0789f2 0x342e1d28c709a13) (w 0xb8a628cc510a39 0x3d4567c137159e 0x2a3c0078ce49a1b 0x34361c58d0c99cb)) (q (w 0x4ba687c5e1129d 0xa4c11f412f8f6e 0x19843ae4d11853e 0xddc55f4d138cba) (w 0x3960b680e49a2b 0x33820b6cac10c09 0x2222670c40d0822 0x345e5518013001e))))) (q (q (q (q (w 0xf2268cc4590c09 0x197c2fe4d1b81ba 0x197e06e84f88bfb 0x34763bd8773155d) (w 0x2f1668e8bc51439 0x2e8468ec2770d31 0x48428a4d1f9892 0x137c1e544118822)) (q (w 0x348e1fa84389a43 0x1d7a692c68d0ebd 0x255a693c68d074a 0x16c6674d2981ea) (w 0x34ae0668c00999f 0x181265dc3fb1975 0x199e37583d30cce 0x34b62a2854314b1))) (q (q (w 0xb9a697cca31445 0x102a698c0f50716 0x102e217842900aa 0xb92203c03d080d) (w 0x34ce38883890412 0x2b6469ac20b05d1 0x34de3f187df0f22 0x11de23b84730c29)) (q (w 0x144a69cc88f0d0d 0x92c0fb4d3b8bb2 0xf7c06884e89a7b 0x34de3888d369a7f) (w 0x187c6a0c4870839 0x2cc00483c89a87 0x12c27c859b0b1e 0x16dc22385b09a8b)))) (q (q (q (w 0x16de2df89468b63 0x17546a3c4ab0bed 0x2c8e38a8b229a93 0x1dc44e24d4b8b16) (w 0x353e37c84f89a9b 0x300a6a8c7691389 0x1dc44e44d538e42 0x355e3b689c89aab)) (q (w 0x21126acc67f0d4d 0x1d3a422c6b90d7e 0x21242774d5b8d76 0x1d3c30286bb10ee) (w 0x31a2422c6eb108a 0x1d7243bc71d0d12 0xf542154d5d9a86 0x35863b589c89abf))) (q (q (w 0x1a626b1c1170a2d 0xf2a6b2c4870c3e 0x1dac4e3406180c2 0x1a0c1fd86149acf) (w 0x35ae35a84ea9ad3 0xf82156c2710559 0x1d8240ec785103a 0x1dbc4e44d6d8b72)) (q (w 0x35c63bd89c49adf 0x27225eac6f117a9 0x135c28c4d738ee6 0x35de2ab89b49aeb) (w 0x35e607080dd1075 0x28c26bdc4930d4d 0xff42814a3187aa 0x35fe12587dc9afb)))))) (q (q (q (q (q (w 0x36062818b250c29 0x326e2fc86eb1935 0x18623e8c7d11069 0x110c2d74d83964a) (w 0x361e38a8a469b0b 0x27225bbc3d516ed 0x16c62d4d898ed2 0x2b2c43d8c2298b7)) (q (w 0x28c629e8a309847 0x14d46c5c3d509d1 0x2e141048a4e8a6b 0x17da527c2e305ce) (w 0x363e2a88d8d897e 0x36460f181e505c9 0x22926c9c0fd0a0d 0xc444d84d95959a))) (q (q (w 0x28d40994d97939e 0x3340d38539146b 0x1924319841c9b33 0x367606581329b37) (w 0x26c26cfc1b30265 0xb426d0ca3d0c8a 0x35c5da8da396e2 0x369e34687629b4b)) (q (w 0x36a63ba8a3d0732 0x36ae3b182790315 0x32126d6c3151361 0xc244d84daf8322) (w 0x2b2c452872a9b63 0x36d61a489289b67 0x2bb61e183c115d9 0x36de38e86890eb9)))) (q (q (q (w 0x44e26b854f0225 0x29126dcc7791455 0x229c3954dbb8eda 0x328c6dfcb2d1b7b) (w 0x147c2b08a230dce 0x174c3b14dc18e1a 0x328a6e2c68b1b87 0x1c342928aed109a)) (q (w 0x241de4aed8dce 0x119425783bd8026 0x2dc45a34dc79472 0xac406b834905a2) (w 0x2d1e37383bf0786 0x288a6e4c3e90871 0x1b8c3738a450b3a 0x37362e68d469b97))) (q (q (w 0x1d8a6e7c0d705a1 0x178c3b14dd18bae 0x2842544dd38d16 0x37561b887568953) (w 0x375e33c86fd0e7a 0x28126ecc59f1251 0x237442a4dbb9b76 0x376e2d2892891bb)) (q (w 0x17da6eec73d1a4d 0x1e6c43c4ddf8962 0x364c56e813290f3 0x145c24285189bc3) (w 0x1c642a685169bc7 0x379e0698bf49bcb 0x32626f4c4871741 0x20145734deb8562))))) (q (q (q (q (w 0x35c62582d09bdb 0x312e1df83c30dea 0xf040d3852d1bc1 0x378607e87130786) (w 0x2b226f7c46709f1 0x1a0430a4df18826 0x2b9c3898b9c9be7 0x253c513838b020e)) (q (w 0xf0c1e085d70b9e 0x1ccc0454b9d8b72 0xf0443d889d0c2a 0x288a045c3c50786) (w 0x376606980cb1bb2 0x145a6fac1c50bed 0x1534025c5130096 0x2b1a6fbc71909ae))) (q (q (w 0x16340af4df98696 0xc5c3bd8a049bf7 0x37fe02d81369bfb 0x38063ae8d1d0ec1) (w 0x38166a48e038e2a 0x381e15886ef05a1 0x1472704c215009d 0x1c7c6804415882a)) (q (w 0x1b3c36c804a9c17 0x383e15888309c1b 0x363a708c2b105a1 0x1da451e8e138b9e) (w 0x385e2cf8d2e9c2b 0x364a70cc59f0ae9 0x36ce2a48a271b66 0x1db470dc59d1489)))) (q (q (q (w 0x36fc6d98d2e9c3b 0x147c38683c30782 0x24026d9cdcb13d6 0x36ce4f58db31b82) (w 0x28126e0c76d1409 0x3c6e34e1f8612 0x3886386872a9b8f 0x24046e0c1d51b81)) (q (w 0x2cb470e8d2e9c47 0x372c386872b114e 0x34bc6d88a049a5f 0x3c1de4d2f93d6) (w 0x1d063378740877b 0x11942578a391b8d 0x253c083850a9b8f 0xf0462285d5144e))) (q (q (w 0xef2285c5b90786 0x142c2fb43bd9472 0x1a9a285cdc7077a 0xc3c4804dcb84de) (w 0x3896511853f1c3b 0x385451385331c39 0x3896712859d148a 0x389450f85471c39)) (q (w 0x389632389b09c3b 0x288c0ea859d1b75 0x287c2a3853b1202 0x34bc4d88e1d1c4a) (w 0x36ee292872a9a5f 0x1ddc70f4e1d8dce 0x34be6978a3d1362 0x25f270fc7691489))))))) (q (q (q (q (q (q (w 0x1c341df83c30a7e 0x315e37e8c569c4b 0xf0c4be80d71bb5 0x273c374870d077e) (w 0x376e4f58d2f1446 0xf0c6d1cda309d9 0x2b2c2854e27877e 0x168c70b85931082)) (q (w 0x35c480892903aa 0x142e374870d01a6 0x389c420874d1139 0x1db4502850b09da) (w 0xefc1e18ddb148a 0xac46d9870d078a 0x34bc4e786e913d6 0x169470f450b9446))) (q (q (w 0x25f2285c50b147a 0x1c341df83c301ae 0x142c494497d8dd2 0x273c4f58a2312fa) (w 0x25f62cf850b9a5e 0x253c6f580cb183d 0x37040e383851202 0x174c34585f70ec6)) (q (w 0xef43b68357140a 0x163c2cd8dc7148a 0xac46d9870d0b3a 0x34bc4e786e913d6) (w 0x253e4be89290a16 0x25f623f84810ec5 0x28f46e0c7691c35 0x142e285894f1bb7)))) (q (q (q (w 0x104c26b85cd1941 0x1ccc41887fe929f 0xe143ae80eb05ce 0x17343b1871f18c2) (w 0x32861e283c309ae 0x17dc51385331c45 0x28f43458ca10ba6 0x166c52283bd1b82)) (q (w 0xac4386859d0b1e 0x2d1c5024ca18dd2 0x2d1e0e581d51252 0x24a4625c3571895) (w 0x37062d085a3148a 0x14ec50f8e151489 0x24045a38525144e 0x38566508a230a7e))) (q (q (w 0x38542c88c430779 0x289c4808b471b82 0x328451185250a7e 0x12ac50f4b478562) (w 0x164451183bd0a76 0xef2621c4650b3a 0x287c49484ab0b26 0x2914232853b1896)) (q (w 0x371c6ed4a1f9886 0x2d1c50f8a230b1e 0x34bc4e7850b0562 0x27aa285c9eb1b66) (w 0x1c440454a1f973a 0x28bc15886f3143e 0x18fc4e78a051466 0x26c418883170c66))))) (q (q (q (q (w 0x1c542858a4113d6 0x37d2045c50b1482 0x16946da4a1f8bae 0x1bcc6ec8c9d05a2) (w 0x18fc4808a05145e 0x21bc3f8831b062e 0xac42858a410116 0x29046cb89b113d6)) (q (w 0x142c5208da10a16 0x142e26e804a8117 0x26c40458dfd1455 0x2d1e1a582ce9467) (w 0x2b25cecb67059d 0x310e25e807d80fa 0x315a625cbf30269 0x368264ec73d06f2))) (q (q (w 0x34c7124a339466 0x28cc52089eb0dce 0x32846d889ce9943 0x29040458db89943) (w 0x32845024d2f9466 0x5b44274ca19a5e 0x1c7c2dc8a270a02 0x1b943458c030ec6)) (q (w 0x19d451783bd157e 0x315c2d385950cc6 0x25ec1e0873d1682 0xf141df83c31472) (w 0x27ac5198a410e1a 0x15146508a230dfe 0x28cc520808b1456 0x3d46878da882db)))) (q (q (q (w 0x1fe451387b70266 0x32c0d382d11bc2 0x273c49482b10dd2 0xcf41b68c6d06e6) (w 0x28e44bd8a4502da 0x22c515854513d6 0x1dac5028a331482 0x28cc520808b1456)) (q (w 0x28cc3bc8a4082db 0x5b60458a2b02da 0x28ac0b687751479 0x5b65198a410116) (w 0x1a9a1dec41d0a25 0x36b4480492992fa 0x28ac3bc8a0502da 0x22e5198a410116))) (q (q (w 0x26c20b6c4dd0a2d 0x1cf4617497b8606 0x27ae1338686939f 0x1d72517c7271831) (w 0x174c41f4a338b9e 0x25ee4bd808a907f 0x28e639083a305e5 0x10e251ec37905b5)) (q (w 0x148c5364c1980ca 0x2ac2650ca5b14fa 0x343e5568a1b0ee2 0xba2697c0d315ad) (w 0x4c4334d9795c6 0x3686533800f0012 0xd8c24fc39f093d 0xa8414a823f179e)))))) (q (q (q (q (q (w 0x145c20c8d209b53 0x2d3220cc7230a2a 0x99c1064b4d8516 0x682690c6150c32) (w 0x1aa417341a18366 0x71c64946a98d62 0x31c06c87929b5b 0x3c009889e9b63)) (q (w 0x1e526d9c9130012 0x5723cac4db01ba 0x12d40074337866e 0xe846a94db58956) (w 0x36e6374872a9aa7 0x1c4c6e0cae305cd 0x371e5658acd01fa 0x34c49e85ab14d1))) (q (q (w 0x2468b4dd98196 0xb641624d179546 0x6446ce40b5816a 0x22ee45d82d085b3) (w 0x34ee38f84dd1a75 0x376e08b85550a29 0x9e613c848f0d31 0x2b2c174803d0a0d)) (q (w 0x42445788a5100a 0x37d618889669bc3 0x2d1e0f081e5168d 0x41c4018bb10251) (w 0x259a094c71315ce 0x1bbc5a34dfd8636 0x4cc660872a968f 0x319c59285029c2b)))) (q (q (q (w 0x19244b34b2587fa 0x264c31989669c2f 0x1c3c1fe86189c37 0x259a70fc1e703c6) (w 0x173c6ed4e238c8e 0x38963b689a29bb7 0x79c0f083d50c11 0x38a63bc89729c4f)) (q (w 0x4e2715c6631929 0x1da44cf4cc19982 0x38be17b89669c5b 0x2d02718c7090c2d) (w 0xc3c4b34e338ce6 0x1c7c2e78a469c6b 0x1c346c883851c6f 0x3c00988129c73))) (q (q (w 0x3f44c348138012 0x7940f18e3905d2 0x173c6804e3b8e1a 0x3d44c389430e3e) (w 0x694066813315ae 0x1ddc4cf85a5123a 0x1edc4cc81df0a7e 0x38d447a8e3b1006)) (q (w 0x260a680ce2f12de 0x34066808e2f8b3a 0x38d64b9830912cd 0x37d44d14d019a02) (w 0x3f41744d019a02 0x259c1848e289c77 0x37d44d18d011316 0x250c1c28bde9a03))))) (q (q (q (q (w 0x7940f187a51b22 0x1a2438e8c029c53 0x3f471489869c7b 0x38a60f281e305d2) (w 0x38fe34085b90ec5 0x79437684cd1061 0x78c71d4e4183ce 0x1c743b04e4383ca)) (q (w 0x269c6fa8e249c8b 0x4e2680ce351a02 0xc544b34df58346 0xd2c723c9731c6b) (w 0xb3a724cd0112d6 0x784680896b0dde 0x392672481e516ce 0x267a725c76b1315))) (q (q (w 0x19144c78c950cca 0x34044b586ef0c7e 0x34045a3896a992b 0x393617e8966968f) (w 0x268c3b5859f1315 0x32c48e8967062e 0x23d45a3897305a6 0x1bbc0f081e51c92)) (q (w 0x2d9c4c18d0112d6 0x393e64a89669c93 0x259a3a6c74d059d 0x394e4d18e51860a) (w 0x393672689730eda 0x78c7268e3b12dd 0x38ee72487ff03ca 0x2e242eb86a30ec5)))) (q (q (q (w 0x1dc44c5899f0ac2 0x23d44c189730ee6 0x250c6c883851c76 0x1ffc4b782e9020e) (w 0x39260f281e31c92 0x3922726c4bf1711 0x38d671d88f51c6a 0x23d471a830312cd)) (q (w 0x387c70d4e359c76 0x385e70b897e9c37 0x386a71dcac11c9d 0x385e70b8e3b10fa) (w 0x1dac4c5856b1c99 0xba408389431c5a 0x7940f18e171346 0xfe46b685009287))) (q (q (w 0x1c7440883d10fce 0x387c1c8899309ce 0x21ec5a387330e6a 0x1e6c5968e411596) (w 0x1cac45788a7114a 0xe14083894312fe 0x268c2928d9105d2 0x8940f281e31c2e)) (q (w 0x1bbc4cb89770456 0x38d42668d0112d6 0x2d9c3a68e40844b 0x7840f282250ffe) (w 0x38d4680896b0dde 0x8ae17f8972844b 0x1d36112896f0eda 0x25bc3a683071345))))))))) (q (q (q (q (q (q (q (q (w 0x2c9c7214225844a 0x34044b581e11686 0x2046728896e8e9b 0x250e3fc884909d5) (w 0x23d4069852717fe 0x1bbc71a84cd044a 0x25ca112cd0112d6 0x13aa392c7790e4a)) (q (w 0x1bd4292897781a6 0x265e2668d0112d6 0x25cc4b783ad1759 0x25ac0f183150606) (w 0x1bd42754b279a02 0x24726b6cd0112d6 0x262c6b680d70b4a 0x259c18a89730ef2))) (q (q (w 0x25ac2928225134e 0x265c47a84cd1a02 0x2c9c4b349979346 0x7945ff82cf11ea) (w 0x34044b586f503c2 0x265c42588050f36 0x25fc713898e932f 0x35b66fe88f4964f)) (q (w 0x265c40889970e9a 0x20462d5891c8e9b 0x32c40849978692 0x37f63cd88849023) (w 0x1e6c408c81105a5 0x264c3798c67110a 0x18fc319897f131e 0x7840f281e30c92)))) (q (q (q (w 0x1d344c18d0112d6 0x23d2442c225134e 0x259c4428e178636 0x34044cb896a910b) (w 0x1de42ce898a932f 0x1d344c18225134e 0x31b270dc8851346 0x386c7234e1f8d1a)) (q (w 0x1ae03581449c37 0x8aa70dce1b11e9 0x2d9c6de422b8ef2 0x14cc680896b0dd2) (w 0x204444289a31c36 0x260c0f081e51c36 0x1ba411289a70e9a 0x34044b588851346))) (q (q (w 0x1c841cb8c02844b 0x1c2c729896e8e9b 0x3252112c2250e26 0x2e72408cb4710f2) (w 0x269c71487ff132e 0x25cc4b787111022 0x7840f28317060a 0x263c37986331326)) (q (w 0x34044b589670c7e 0x221605e89789023 0x20464b388111c2d 0x1bd431f8649164d) (w 0x34044b588111306 0x259e3fb887512ce 0x260c6808bff12d5 0x20466b689671022))))) (q (q (q (q (w 0x268c3bc85a51315 0xb4c06b891d1022 0x79440889a30dd2 0x25ac37f898303c2) (w 0x204a4b3ce471a02 0x1ba471348139332 0x34044b588111346 0x25bc38682e892f3)) (q (w 0x7940f180eb022e 0x20444d18225130e 0x20443ba89a2932f 0x16842408812964f) (w 0x7543ae85f70b22 0x25cc38f873d0b9e 0x261c593898b0eee 0x2d1e40889a3044a))) (q (q (w 0x17646368e331025 0x300c624868d0d16 0x8944c3899903be 0x1de44b9871f194e) (w 0x8944c3899903be 0x264a5cec8111346 0x1c34384896f0e4a 0x32562d589828e4b)) (q (w 0x329e29f8e2f1315 0x30bc4b94d6d8a8a 0x261c3ba87771316 0x36f640889a3044a) (w 0x34044b587251b71 0x1c9640889a30a8a 0x1c344b7873d1b79 0x25ac40889a31b72)))) (q (q (q (w 0x2d9c4538d6d1a02 0x1ba40f081e505a6 0x34044b588111346 0x1554593898a9adb) (w 0x267c1128987168e 0x34c64a891c964f 0x34044b58d6d0196 0x2c9c47a499f933e)) (q (w 0x8ac4d1499f933e 0x268a115c98b1022 0x1d5a593c8110ef2 0xcf436c8c571c56) (w 0x265c16789670a2e 0x229c402879b1582 0x261c0f081e5115e 0x20444d186e9044a))) (q (q (w 0x259e4cf8d0112d6 0x1bfc67883711739 0x259c39585371306 0x268c374899903be) (w 0x267c680896b1022 0x1c3459389730e3e 0x8944c3822b12de 0x8ae4c588111346)) (q (w 0x261a4cbc37318ad 0xeea5a3c2250e3e 0x1bf43a081c91a22 0x35c19e898f123a) (w 0xb4c1678979070a 0x20143cd8ac11b22 0x1cac4b988af114e 0x77c0f2870d164e)))))) (q (q (q (q (q (w 0x268c37481e11332 0x267c680896b1022 0x153c4c1851f1316 0x261c115855912fe) (w 0x32fc5da4741844a 0x1fe45b38849114e 0x7840f280d705a6 0x25ac40889a30dd2)) (q (w 0x32b44c94b279a02 0x267c40889a30e12 0x1b646288992992b 0xcf44c78c570c46) (w 0x2b0443d82cf12f2 0x22bc45388a50f36 0x1d044b781170e56 0x79c0f081e503c6))) (q (q (w 0x25ac40889a30dd2 0x2d1c64a899f1a02 0x153c4c1855912fe 0x8ac28f8225130e) (w 0x32544b3872a8457 0x25ac40889a30dd2 0x8944c385551a02 0x388c4cf47418456)) (q (w 0x25e626285f692cf 0x1644409498f83a6 0x15544cf8c450b42 0x2d1e11289870456) (w 0x16743a0853b1305 0x2b3471c896f0e4e 0x268c11289870fe2 0x8ac4b3897f1022)))) (q (q (q (w 0x25cc48e8349059e 0x8ac5a381d50396 0x268c37481e103ca 0x8ae680896b1022) (w 0x34044b58bff1c5d 0x259e3838c948e83 0x260c4c586ff1739 0xb3c5ff8741067a)) (q (w 0x267c37481e103ca 0x20444d1822b11ea 0x1caa3a0cd0112d6 0x2d9c4538725194e) (w 0x8ac47a89670e82 0x25ac40889a30dd2 0x300a115c99f1a02 0xdc46368abf0d1a))) (q (q (w 0x1c7c4cf899903be 0x2c9a0efc225130e 0x2e7437f89830a6e 0x204c2d6891d03be) (w 0x1de44b985d90bba 0x20444d18225130e 0x77e4d3822b133e 0x17342e485a11025)) (q (w 0x269c11581df1316 0x38920efc225130e 0x1072115c1df1022 0x34ec285875d0d12) (w 0x311425c88130e86 0x15546c787258bee 0x1dac4c585cf03aa 0x25cc0ef88111346))))) (q (q (q (q (w 0x8944c3871f0456 0x363c38f87248e83 0x1c9611289870b9e 0x1a043448e311325) (w 0x268c0f381e30ec6 0x1f944b748139022 0x21ec4098385072e 0x260c0698bff0fe2)) (q (w 0x78c2e787250a92 0x25cc112898703c2 0x268c3a088f50456 0x392c680896b1022) (w 0x1c9640889a303be 0x32c48e81d11c95 0xe141cb896f0fca 0x20444d181e103c6))) (q (q (w 0x185a3f2cd0112d6 0xb3c38487f110f6 0x1a0434483571326 0x173c0e88763123a) (w 0x79c0f081e503c6 0x268c11289870dd2 0x1f94680896b1022 0x77c3a088f50e4a)) (q (w 0x268c725822b12e6 0x77c71681df1022 0x24020efc8111346 0xf142fd41e192f6) (w 0x7961e2880883c7 0x37920f3c6f71681 0xaa4659422589ae 0xf163858e1c8457)))) (q (q (q (w 0x1e3a2fdc7150ec1 0x1c4c4694725818a 0x5f60ca817c8e83 0x333a3c7c70519fd) (w 0x1c4c6c947e58a86 0x204637a8a3e9013 0x33a2409c6ff191d 0x1bc443848d38e42)) (q (w 0x23d63768cb090e3 0x347a22dc6f108b5 0x1c3c61149018e3e 0x259e3898de0923b) (w 0x365a4b5c7011a05 0x6ec5a4496f8e26 0x39c00280e892e7 0x3a626d878e81cf))) (q (q (w 0x3923c7c37312e5 0x2fa072c0030016 0x229a05fc1df0192 0x24ac6dc40c99022) (w 0x7d4169492b8dd2 0xf5461584e692e7 0x20724bdc4cd0a46 0x1694493481d83be)) (q (w 0x2b34565896e92ff 0x1354078850692df 0x260e38783fd0a62 0x1bcc16988790c11) (w 0x261e3908caa90f3 0x262e0998add1579 0xfc24c9c0fd187d 0xb66f7802d0c1a))))))) (q (q (q (q (q (q (w 0x1836385870f1539 0x17e44ccc3fd0c29 0x268e39e8e44933f 0x1b7a4d3ca8f19a1) (w 0x83251fc73d0e42 0x3654173420d806a 0x171a56ec0f50e56 0x2c9e3f0885790ae)) (q (w 0x2d1e38783fd0a0d 0x1c4c6338d0905d1 0x2e760708d1a9693 0x2ffe38f84dd0a39) (w 0x1274611cc4d0789 0x30ae3ba8aae893b 0x30aa626c76f1561 0x1c344f94c2b8ed6))) (q (q (w 0x1c4c53d4c518e16 0x246a647cc511402 0x233a64ac8d10356 0x67e64a8197033e) (w 0x325625384a314ad 0x329e38f85cf0a39 0x42a655c39b1869 0x42e17382e50072)) (q (w 0x136024804d0a29 0x10602080430a29 0x32c6391840f1859 0x348a60cc3e71831) (w 0x1412659c00300be 0x102265fc0f70b86 0x3443c98ccf9046 0x31f409b8133006e)))) (q (q (q (w 0xf742764cd183be 0x20843f0878901a2 0xb8c5c2803d0812 0x2b2c4048cd102e6) (w 0x170c40287b9165a 0x127445788a7114a 0x3dc37384cd078a 0x66c09b43dd83be)) (q (w 0x21c44534cd181ee 0x2260ef808899d3 0x1ca613c1df184d 0x77c4e8407383be) (w 0x1e160ef878493a3 0x1e22000c1df0001 0x77c516478983be 0x1e4e0ef8792945b))) (q (q (w 0x1e423c5c1df0f15 0x77c3f1479183be 0x2360ef808c8fc7 0x1f7a278c1df09e1) (w 0x77c3d547df83be 0x1eb60ef87ac8f57 0x32e2116c1df0459 0x77c5ab4cb983be)) (q (w 0x19b60ef866c96af 0x2b6264fc1df193d 0x77c69b4ad983be 0x293e0ef8a4e99ff) (w 0x36c245dc1df1175 0x161c2f241df83be 0x1e443eb820e9a03 0x24641818a029a07))))) (q (q (q (q (w 0x347e3c887e29a37 0x1102448c78b1121 0x1e143cf4d2383be 0x1c545d0405d80ba) (w 0x2dde2fc8b768f3f 0x34de38980fd1315 0x4c004800f1141 0x1e4c2204d6d950a)) (q (w 0x364e3ba89149b23 0x2cf26cbc1cd0775 0x36543954db18752 0x23f457388f29b7b) (w 0x37861c283970736 0x137c393811b0a2d 0x385e70f8c029bcb 0x22a648a88a91209))) (q (q (w 0x386e0cc81a31235 0x38764db853d1369 0x387e2a3853d14d5 0x34c711c0cb125d) (w 0x1340208b209c4b 0x45c517404d822a 0x2c862938abc945f 0x389e12b82530775)) (q (w 0xff41ff81df03c9 0x66c07b898a83cb 0x8bc11b837c9317 0x16f42dd8834846f) (w 0x1bd41a48dce9c53 0x1ddc3b48a1c9c57 0x292c29d8a5c9c5b 0xf446c8499d933a)))) (q (q (q (w 0x1c4c07e82e69c5f 0x2cb445e4e318562 0x22f645788a70f36 0x196c33086ff0ead) (w 0x11243b58d6c9c67 0x1d5a229c453089e 0x38d632d86610e02 0x4e271cc7751ad9)) (q (w 0x3d40994e3b8332 0x27841b687569c83 0x198437186e91556 0x135c1de4e438cb6) (w 0x139a722c7191bee 0x1b044cc4e47965a 0x392e38a875e9c93 0x24ea726c7b705b1))) (q (q (w 0x38d2727c92b0196 0xd7611c8aab06ba 0x10a2370c6e11c85 0x1e4c6674e3587fa) (w 0xba43618808999f 0x394626a88309c87 0x2aaa729c1030a09 0x1de45534e558eda)) (q (w 0x3f464388089caf 0x229456588af100a 0x39663bc8a84990f 0x181a72dc2cb09d1) (w 0x28ca126c249049a 0x28ce32e86610e3e 0x30f620281091879 0x397639083a31869)))))) (q (q (q (q (q (w 0x270a10fc21f1385 0x175c3ae4e5f862e 0x398632e86610e2a 0x1f5a731cacb168d) (w 0x399e6908e658f22 0x39a655186451385 0x39ae29e80d31021 0xdf2736c91d0f61)) (q (w 0x39842d283a705f6 0x39be023841c9cc3 0x2a145a08e611805 0x285c3b8877b1556) (w 0x8f411c865d046a 0x39a4396872f0cb6 0x18bc4e142359cbe 0xcf41b98e4e8473))) (q (q (w 0x13b211ec235154e 0x299c26680d307aa 0x151c519859d14ee 0x14d2396c235154e) (w 0x8f47198a6701a6 0x2a1417e89fd0562 0x36e44538b2d0e5a 0x1b84555835d13c2)) (q (w 0x8d45538a550a8e 0x19843908bf68e5b 0xff453b46618cba 0x131c02d8a33085a) (w 0x124c227844911d2 0x8d45538a550a8e 0x112426284528893 0x27846dc88ad105a)))) (q (q (q (w 0x2a3c2a3872d0612 0x1a9c323863b14aa 0x1c2410f865b0cba 0x8d455382391532) (w 0xe1471842399386 0x113e0608cfe8893 0x8e65518239142d 0x244a229c33d05a1)) (q (w 0x3bc09942398472 0x182469e8604898f 0x34c1ea88108e5b 0x20461ea8cec8e5f) (w 0x151c54284bf14a9 0x2fde11a8aa70a8a 0x8d4553876d0471 0xf542ce8a669a7b))) (q (q (w 0x1314474805b085e 0x20b472c8bf70926 0x1c24372872b115a 0x2fdc52a8a99151e) (w 0x1a9c323862f0c76 0x8e469e8aab1386 0x87c32d865d1546 0x87e4898235154e)) (q (w 0x8e607880fb0f25 0x323c06980fd1861 0x14fc4f089fd14ee 0xd743308a330dc2) (w 0x1ddc2ce8a1714ce 0x244c11a8aa71556 0x2a9c3b48a85043e 0x2a9c3ba821f046a))))) (q (q (q (q (w 0x8f232ec21f046a 0x14fc4fe89e10562 0x1c1c3908b4106ba 0x344c50b8a670d8e) (w 0x196c54287770b3a 0x87c4898235154e 0x8f6555865d0b72 0x3f401b80351c85)) (q (w 0x2a9c3ba823c806f 0x1e4a11ec21f046a 0x1eb43ea435d807a 0x1da411e465b841e) (w 0x87e11a8aa7043e 0x36ec26685251705 0x8f611a8aa70dd2 0x197610f830f1385))) (q (q (w 0x1a9a330c5a51275 0x35c33046e1898a 0x1c2c2ce8a67047a 0x285c72a8235154e) (w 0x2a9c32e89e1150a 0xc544e1423d846a 0x29da11ec21f047a 0x8f6542823d1466)) (q (w 0x8d611e82351cad 0x87c11a8315142d 0x82c61e421f9386 0x98c1358616846b) (w 0x42c00087ae847b 0x19761ea8b2a8217 0x2cb471586c31769 0x175c4c346618f36)))) (q (q (q (w 0x66c07b8e148e0f 0x101428347ad8e16 0x33b23d7c2390f26 0xf8640f844107c2) (w 0x62c0228273042d 0x1160de8a390746 0x31ca10bc3db09cd 0x9ce543893d0b4a)) (q (w 0x2e82022c5d70089 0x23a6344881f8e3a 0x2582139c77704e5 0x31cc54389ff0e0e) (w 0x1b9c27549138eee 0x2cb449dc4cd0a4a 0x2f1a4e1c3c5114e 0xe8c3b149e1965a))) (q (q (w 0x285e34485d713fb 0x208c22088110811 0x16946ab44098f26 0x270c06689211376) (w 0x28ce10b84409023 0x26b2408c7791021 0x20444d78a5585ea 0x2f3c629823e94cf)) (q (w 0x317c10487e30482 0xeec3b182710d02 0x74415782b70736 0x15fc4dd8947113a) (w 0x11043c885bb197e 0x17e43d78405042e 0x21ec4b489c11362 0x16e4266880908f2)))))))) (q (q (q (q (q (q (q (w 0x87c56580fd1642 0x268e1cd89a294ef 0x16944dd85bf128e 0x338c6a84a858b72) (w 0xf744a389690e3a 0x202423c840907fe 0x2a144e485b9099a 0x3440618a77137e)) (q (w 0x33449086e70a4a 0x27044538b2d1276 0x2b2c07e8b211362 0x23d438583c5114a) (w 0x29dc4df8a851392 0x344061892106d6 0x3f4590893b019a 0x22945968acb14ce))) (q (q (w 0x20444d783c5114e 0x1026292870b0dce 0x20460dd81d112b1 0x355a49dc0fd14a9) (w 0x26b44dd8a558e0e 0x10ec21e85c694cf 0x1de453389468877 0x3f407b893b135e)) (q (w 0x295652a89ac9277 0x20742028627137d 0x189e4de89b1136a 0x1ca452a82dd0641) (w 0x1e2442b4a55935e 0x29544a3485788f2 0x9ca52ac9bb0256 0x334421289b50c72)))) (q (q (q (w 0x1ee420489bd14aa 0x141c4e180cd115e 0x229456585251276 0x26bc266870b078a) (w 0x229c59686e709ce 0x1de426683c50a4a 0x25f42644a55935e 0x2742fb8ce30b46)) (q (w 0x251c0da839b0e3a 0x1e4c3e58441197e 0x15d44df81370f12 0x10841fe842507fe) (w 0x13ec27287290c4e 0x25a44e089b10256 0x30c06888af0f72 0x149428384790b72))) (q (q (w 0x2b2c49d8b21099a 0xea438583c5114a 0x26ec0e8840906d6 0x270c066892114aa) (w 0x229c59686e709ce 0x6d61e284cd0a4a 0x16944e486391aa1 0x10244de83d1136a)) (q (w 0x270c06689211376 0x133437384e7036a 0xf144538b2d0a4a 0x1d8c15683ba836b) (w 0xdac64e8dd70f1e 0x358410f81bb0736 0x29540da85bf128e 0x248449d8b210b72))))) (q (q (q (q (w 0x229456589c3019a 0x10244b489bd078a 0x1c1c4ec41b58e16 0xab64e5894913ce) (w 0xd6e1ad822d1019 0x31c2204c0131145 0x1022212cce306de 0x1102204c009001e)) (q (w 0x3c411c881d07f2 0xb3211cc3c101f6 0x27121e0c34703e6 0x25dc4d544c98eea) (w 0x6d41e288a7165a 0x6d629284cd0dce 0x3642313c26b18bd 0x23ea1fcc3d707f2))) (q (q (w 0x1694492478f9b62 0x2272406c9f50f97 0xbca40ec6590cae 0x25d41d0493b8e42) (w 0x24ec4bbc21f072e 0x29fc2d289349277 0x29342d2892c94ab 0x25fe4bf8a0e94cf)) (q (w 0x339253bc5a51235 0x61c16185990bc6 0xeec68881550676 0x256c508873d06e6) (w 0x87c4c88a91126a 0x248c4cb89e28587 0xf441ff83f8932f 0x141c08281de87f3)))) (q (q (q (w 0x13341e883f90882 0x15ac6c64105818e 0x17142e18104950b 0x2a660e0891a951f) (w 0x2a8e3908397148d 0x2532553c9f71422 0x242a555c9e9130e 0x2dfc5424b2b971e)) (q (w 0x23fc4938a0f1412 0x1c841cb876096ff 0xcac1928166971f 0x52408087a88657) (w 0x168441f84088203 0x87c4ec89e30b22 0x272c55189cc8813 0x24b40e08a848f53))) (q (q (w 0xafa5fbc91b127a 0x1a4468b42bf8206 0x30f638e8ba10d12 0x8fa55fc21f157d) (w 0x87c459423f843e 0xd9e10f83669167 0xd7a1b1c21f06c5 0x87c58d435f843e)) (q (w 0xe8610f83a09637 0x2e9a629c21f18d9 0x87c63b4ba7843e 0x2610f800898bf) (w 0x3a148c21f0521 0x87c009400f843e 0x240e10f89028027 0x382a469c21f11a5)))))) (q (q (q (q (q (w 0x87c6344c6d843e 0x25ae10f896a98d3 0x33c263bc21f1a0d 0x87c6824c9d843e) (w 0x339610f8d1099c7 0x3452678c21f1a89 0x87c43b4d05843e 0x338610f8ce090ef)) (q (w 0x2d32683c21f1aa5 0x87c6d44b4d843e 0x344e10f8db49a23 0x277210fc21f1c2d) (w 0x268e4a489cd1346 0x345617a830b11f9 0x2c4c48581c711e5 0x34f600488a29627))) (q (q (w 0xd626a2c2ff1125 0x2c6c4874359849a 0x2c6e47b88f3122a 0x224a5bfcb7f1431) (w 0x27726a9c0090026 0x4c4364c339866 0x4c007889a9aaf 0x16442d08c3d0012)) (q (w 0x6d60da88f89b53 0x11026dac76b1231 0x328c06183db0f5e 0x133469f84eb09ce) (w 0x328e292870b0dce 0x233a705c6d70eb9 0x11a623481c30376 0x385e3b483091439)))) (q (q (q (w 0x293c3f182df0c4d 0x202c1ac874f0cd2 0x20c43c28791056e 0xb7404585f9080a) (w 0xb7e45c8ac101fa 0x28641acc6471411 0x229c5968bd50612 0x385c2668525078a)) (q (w 0x1da448a4627836a 0x2cb45658ca29017 0x6d2527c8a7114a 0x328c1ee4e178612) (w 0x22945968acb17aa 0x133457683c5114e 0x279a1eec5250e16 0x270c0698aed8ed6))) (q (q (w 0x272a6dac6271b6a 0xf12719c0d305fa 0x13ac721cb2d114e 0x2cdc719ce331c9f) (w 0x6d429286e7099a 0x1a2c2c98db29cab 0x1da448589150b46 0x229c5968bb511e2)) (q (w 0x23ec1cd8e210ec6 0x1b9c266891911e6 0x30ca72bc5b90a4a 0x15fc3b1876905be) (w 0x279c4a48b270736 0x33406183db08f2 0x13ac273880901a6 0x2cb4565887b1a7e))))) (q (q (q (q (w 0x22bc45388a5100a 0xb740458e57078a 0x1c2c37384cd1caa 0x36d431385b90a4a) (w 0x34c5c18db885bf 0x1b9c4e688ff1867 0x23d469184ea9b6b 0x38844b388a7165a)) (q (w 0x246447d8b370562 0x133429286e703c2 0x39541ee8e329cab 0x36d416f85c50b86) (w 0x1b9c26681b50c4e 0x259a16fc5250e16 0xc544e443dd8562 0x2712313c2df0ed6))) (q (q (w 0x2f543b489b5150a 0x27244dd88a7165a 0x14942668315078a 0x189c0958b130b72) (w 0x229c6dd462785be 0x1b9c2668bd5165a 0x2dfa4b3c5250e16 0x273406b89670ed2)) (q (w 0x393c09585b915fa 0x13343138a1d19aa 0x189e16f85250dce 0x26b24b3c3dd03bd) (w 0x11040ef82ff07ba 0x229c59688f509d6 0x13344e489ab078a 0x4ac0f085250dce)))) (q (q (q (w 0x21364268b4696ff 0xb7c57e831516fd 0x2dfe31385c30b8a 0x229c0ef88f50881) (w 0x133459b83c507ba 0x393c09581e10a4a 0x2dfc50e8afd139a 0xb7c31385c50b86)) (q (w 0xb7e29286e7099a 0x1d8c654868d06bd 0x2452313c39b054a 0x246448687690c76) (w 0x34f25bfc2df036a 0x278a6ddc013001e 0x276c31d8e338ed2 0xb7c5bf80d313ce))) (q (q (w 0x13347278e17036a 0x324a5bfc5250dce 0x1d8c346835f0d4a 0x2a144da4e178736) (w 0x251c2df8a8f1376 0x4ac0f085b91c2e 0x35c49081c912d2 0x385e029842c8393)) (q (w 0x2bf44d581c91aa1 0x2cb456584eb09ce 0x27241e288a7114a 0x149438586e7099a) (w 0x1da44f34d5196fe 0x343b4886c9cab 0x351272bc011000e 0x35160088007001a))))))) (q (q (q (q (q (q (w 0x2dfe5bf83151aa1 0x26bc31d8e2d1431 0xb7e16f8b7f1422 0xc241e28a4f1345) (w 0x28ca4d1c1b50f1e 0xf7445381df165a 0x268c06988fd1c42 0x22c29286e7099a)) (q (w 0x16ec727873d171e 0x1b9c26685bf0b7a 0x268e2dc82df0a4a 0x28ce4ec85a517ad) (w 0x293e0da878f0612 0x293c06980d71655 0x268e16f89a31386 0x35c47886271b25))) (q (q (w 0x6d447b878f11e6 0x265a527c5bf0b72 0x34c18489db0eea 0x1cf40da8a4f019a) (w 0x149437384cd1c9e 0x1e3a4cbc2df1346 0x28ca4d1cb2b01ae 0x393c4d1830901a6)) (q (w 0x149437384cd132e 0x20ea4cbc1b505be 0x344c4d1c0090026 0x26ac0e484c89467) (w 0x2b2c27584e715fa 0xf1445388a5165a 0x149438586e7099a 0x24820e4c997062a)))) (q (q (q (w 0x2cae06b8a4f8b4a 0x2cb4275830b1356 0x13344dd83c5114e 0x72418a85250dce) (w 0x284a0e4c99705be 0x282431a8b2f1946 0x2b2c273880907f2 0x27a445388a5165a)) (q (w 0x270c06182f7078a 0x281437385bd0b76 0x14946da88ff135e 0x393a4cbc4cd0e16) (w 0x283c2d28927019a 0x1b9c26688ff132e 0x265e16f81c90a4a 0x369a597cd2718bd))) (q (q (w 0x1dd450c4b7f874a 0x349e1d2823e9947 0x284450486391945 0x77c22083db07a2) (w 0xf7459684eb09ce 0x1f0c59b83c5114e 0x1b9c26685bd0b76 0x4ac0e48a050a4a)) (q (w 0xaf45034ca3932e 0x35c4bf4d518daa 0xf144538b2d09d6 0x7244cb8ca30f86) (w 0x149437384cd05be 0x272c06988fc8393 0x1494266896685bf 0x265e65b8d2092cf))))) (q (q (q (q (w 0xbe617c82f70369 0x141a651c7790391 0x41c5f182bf06ba 0xd7659384410716) (w 0x3486004800f1aad 0x355e2fb86470ae9 0x6f42d18d21095e 0xd742bd85c312ca)) (q (w 0x334404894108f2 0x133427d84e51232 0x16e4292870b0e52 0x18ec54a4db59516) (w 0x8c1878db507b6 0x2cb456584eb09ce 0x22bc45388a5100a 0x31cc4e48a03078a))) (q (q (w 0x149437384cd0eda 0x36d60458ca30392 0x83a035c56b00d5 0xb9c17483890c26) (w 0x18ec3b24e4f89fe 0x24644a081cb150a 0x279c54580d301ae 0x139c3b68c731392)) (q (w 0x1cac4538b2d09d6 0x1c2c37384cd1b6a 0x328c0e485b90a4a 0x39661a889209b6b) (w 0x397e48580d313b1 0x36d2730c76d0391 0x34c68d4e6985f2 0x279c4538b2d09d6)))) (q (q (q (w 0x39844e48e690e56 0x1b9c2668db505ba 0x36ca68dc5250e16 0x1a345d34db58b42) (w 0x1ddc32389149cc3 0x229c5968bd5120a 0x72429284cd078a 0xbac61a4e69836a)) (q (w 0x24dc667871d007a 0x39c63238a4c85d7 0x39c42d286471259 0x13ac0668bd5036a) (w 0x13341e288a7165a 0x9cc3bc85250dce 0x2cb427580cd0ef2 0x133473483c5114e))) (q (q (w 0x346c0e485250dce 0x243431d8b8c9cd3 0x39ce73481b50392 0x29fc73ac6411499) (w 0x78c15788309cef 0xffc1fe82db0f22 0x24cc73b81ff06f2 0xbaa0f1c70114fe)) (q (w 0x1c2c37383e10f5e 0x3f429284cd1012 0xff4314893685d7 0x169449a891b05d6) (w 0x10f42e1857f03c6 0x1cf4596870b0dce 0x78e29284cd1012 0x9cc52a863914cd)))))) (q (q (q (q (q (w 0x203440481e307f2 0x20143bc808b1a36 0x2f44528acb115e 0x13ac06180cd0046) (w 0xf144538b2d09ce 0x149437384cd0392 0x78c23c880883c7 0x2b2c27580cd101a)) (q (w 0xf1445388a5165a 0x13347348e730ef2 0x346c0e485250dce 0x28ca0f1c2f9036a) (w 0x15ac0e08b891a92 0x17142e1835c84e7 0x1684139894705d7 0x22944028acb0b22))) (q (q (w 0x26b44da83c5115e 0x149438584cd1376 0x4ac0f08d1b0392 0xf7c1878ca303c6) (w 0xd760f183d507b6 0x139a1f0c5f90c11 0x1b9c266835d1c86 0x9e40c5435d8a4a)) (q (w 0x8fc38e839f0ec6 0xe946d5443d98be 0x10f433c87568c13 0x1c040e08609174e) (w 0xe945af443d8e7a 0x1a344df8763168e 0x16845d389b5187a 0x1cf462b86390b22)))) (q (q (q (w 0x25a44dd89bd138a 0x22945658777061e 0x328c1ae8b63078a 0x7242dc8525099a) (w 0x78e17c81e31a36 0xd7648a80d313c5 0x2f5c47880d711f5 0x397c5afc5a51467)) (q (w 0x13ac68d877916c7 0x78c1e288a7165a 0x133429286e70392 0x27d406b87ca9b57) (w 0x229c59684eb1396 0x149437381e3078a 0x39a66518d1b099a 0x26ea739c5a513b1))) (q (q (w 0x23a45404e778b4a 0x23a6075806b150e 0x11e423d850715fe 0x23a4283447b8b72) (w 0x15fc4188e4f0bf2 0x1d042dc847b164e 0x2f5473b877714ce 0x21ec5658d1b0e16)) (q (w 0x10ec0b080bd114a 0x1e443eb896710ba 0x22c273802307ba 0x229c59684eb018e) (w 0x2e0426685250dce 0x201473482b10e82 0x328c0e483c5115e 0x5847398a551b56))))) (q (q (q (q (w 0xf766518d1b03c6 0x164408681111a79 0x7046a4806b0b42 0x15ac1ed82eb1292) (w 0x26ac4ec8bdd13b6 0x1ddc5fb410d899a 0x1d0449a893317aa 0xf7408682b101ae)) (q (w 0x22c68d85b90e16 0x229456588af100a 0x13ac2738023017a 0x78c1e288a7165a) (w 0x133429286e70392 0x4367348ca31b56 0x1d8a088c63b13c5 0x1ddc08843dd8d02))) (q (q (w 0x4340e481e31356 0x2e0454c89328223 0x11ee3bb89c48877 0x2a1a2bfca4f1375) (w 0x18ec49e485d8c76 0x15fc3bb885d0b4a 0x328c086811101ae 0x229c59684eb1a36)) (q (w 0x149437381c9078a 0x2d8c275410d899a 0x13341e288a7165a 0x1022088c5250dce) (w 0x72c5b2485d8e42 0x23a418189ba91d3 0x35b2474c0d705ba 0x1a2c2d689678b32)))) (q (q (q (w 0x271252aca871266 0x2a145334a998606 0x295453b8a8f1532 0x13ac27380d711d2) (w 0x229c4528b2d1596 0x261c5d0885d078a 0x149438586e7099a 0x44409581e10e42)) (q (w 0x346c0f1810d0ef2 0x7243bb85b90392 0x44618489e8821b 0x14942668c231011) (w 0x78e18789c88393 0x1f0a42ec30f1375 0x1ddc54348e98eda 0x29de3b6886a94cf))) (q (q (w 0x2a3e147829b047d 0x27d254cc0f705b1 0x283a593c9bb0606 0x2cd447e4b63862a) (w 0x3dc0c88e14966b 0x26ba5c0c70b16cb 0x72c4934bf785fe 0xc0c5fb4c2383aa)) (q (w 0x328e3b88a5697ef 0x27244d68707128d 0x36ae18a8a089a37 0x4423c7c78f11fd) (w 0xbf44e6411185f2 0x6d408889cb1c9f 0x30ca734c7790223 0x133459b8c338dce)))))))))) (q (q (q (w 0x1de473485250e16 0x39ce07e849c9cd3 0xdcc1dd82a51b25 0x6ec0da876b1232) (w 0x14945da88f111e6 0x41c6f088ff099a 0x229c24e8805165a 0x23fc3c78e21115e)) (q (w 0x1de473985250dce 0x1d726c9c10d1cd2 0x122c2f24e69890e 0x324273cca471806) (w 0x3c04c4e7b8b32 0x60c0c3857b091a 0x33941ed8155106a 0xeec62b82c30526))) (q (q (w 0x24841b985ad0456 0x26ac4df8bb5156e 0x271439e8afd1c7a 0x1e2c3b587751392) (w 0x133427584e70046 0x4ac0f085250dce 0x6fc1cd8acb12d2 0x42459689af128e)) (w 0x229407581070206 0x2ccc1e2849d114e 0x11c10d1b26 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(17,50779349013315155703537728),(22,604180029024783605412608123028),(27,6937351642939786918192336760545287),(32,999917878961578119),(34,569520426900938313425690534038),(37,9076798002144061571207),(38,67103352950436192794558599),(46,21763099804354644795244548),(48,63778253305456582278062212),(53,68009493705636830541693076),(57,386578382675346380550001040468561434411025),(62,62871706577752443885592712),(66,887303695062114436),(68,389300641935207681905832873525591345864708),(69,1491011),(70,3189150858733424164177580376726053472253952017),(88,130869245464505973024653331),(90,102266796662933),(95,14942159953224739758086),(100,113944505508479128345944084),(109,968373436358566035),(114,954851641890349191),(115,954862087519273109),(116,8412688192242479177875),(128,1062178850868924119162109984787),(130,255925562459827751795647079214808910571453469908262933),(133,3456776133339973017135667135255494038388785156),(134,544993835404157013),(136,45943645649281647471149108),(137,118211795476633),(146,963859941059395735),(147,963870386419859607),(148,232759024658503399257558917151),(151,15827450544176243048456),(169,102762974708232082421948441),(182,9076798003793396162710),(190,26296534901074886576562205),(191,287228385649131817761157406740),(207,711654512695975969),(208,711652310518341665),(218,756688308402839637),(228,4464503925739234975769),(239,15089819494550180372486),(240,548888),(241,138550613057660),(242,2028486098790218399601680219283477),(243,139104932954300),(251,1315079681447600132),(252,1315106069726666756),(257,1026919682631073957),(258,1026915284316102788),(262,1324087980348203017),(263,1324114368627269638),(265,819750800968704134),(266,1035927981531660455),(267,102762974766780527046967373),(268,1035927981128999046),(271,76473634974183186220163234),(274,1121518367436087446),(278,1806001728584532012),(282,886468435639804848163634208775),(283,864795044384989340),(284,17614299407966004495187798652459606020),(286,13208400238163494690863),(287,102266259734690),(294,13134604253569890099245),(303,13208400238163695902767),(304,4464598511229095051300),(306,11437512780695877312527),(308,11363739315200122454036),(310,126941269622481847775969294),(313,68010121052583864619491481),(316,131957436235919),(328,869296994543485073),(342,6641386365669414961182),(351,11437512798288868728851),(354,837769598330101906),(358,1387141674136010772),(362,2352908082848419961259257281806348),(363,136905640345652),(364,84628054238688839737745430),(367,6715425574331791884309),(369,1396149973036613654),(373,2096685880224169764640542431934736045875092452128250388484),(374,2089306092920198438527284512342038),(380,824258245731999829),(405,10478016374284734406676),(407,130870721258093759498174490),(409,1130533811484336284),(411,981889732597473426),(428,1085473074654543936),(429,307041168638452088749129302044),(430,8855247886883912065045),(431,869298643609600157),(433,851279847053607069),(435,1139514621251829917),(443,139104395632813),(447,1135012671898681500),(449,1008911878036791392),(464,105015642783906),(478,4990042282019735149658621567631494),(480,11363649248705133256724),(482,206716306907221),(483,887298196832829572),(484,896305396087570564),(485,950348591616016516),(486,124804368744580),(494,14899724399),(496,13134604254669603110948),(503,954875284611965060),(504,1026932878649892996),(505,1026937276696404100),(506,1026937276964839556),(508,2150158273491421285300415744196626),(515,12027664488512367419431),(516,9335160485768929738804),(517,54504960145278708789063705730763751449),(520,8191327264457543311495),(522,74357129229057803783684231),(524,69823657410009289765077124),(525,963883583378350214),(526,1035941177416278150),(527,1035945575462789254),(530,609139345300262544577746165917),(541,725163659088871452),(542,42041703712047389142711743747259048086),(544,15053020595190753755202),(546,923326993851793540),(548,11437841561061196996633),(549,932334193106534532),(551,28317776302989068642130713966038496449290116964356),(552,986377388634980484),(553,11364045593509888409620),(554,119860593524899),(557,15385039469420347007053),(561,126035128835749417312296977),(564,725166955476254736),(571,13208400238163494838351),(573,131952670613569),(588,123314603042287727034376258),(590,544987237797502998),(591,9224218816401206665373),(596,277323052425788736680180654084),(611,84628054247696588479823891),(612,131952670613601),(625,981902380739747986),(628,1531272257522401300),(632,1842030525603495980),(641,12617996333166656798742),(644,10367493556174091501590),(645,9076798003793396162695),(650,999917878962077846),(653,1013428127551529110),(666,12544240887016878317588),(691,977347095474798616),(695,977347096280104984),(703,139099495989276),(704,106389051204313616998465563),(706,1270082716897075218),(728,138553499222172),(731,756691605327175767),(765,137455665397950),(766,15436906723),(772,999895335282401430),(774,136354877857879),(787,72845971855437782504956061),(809,1603345246199783492),(813,32040297616812779986280454),(814,107598678045237394344058916),(815,73752444949314404689027219),(816,130881604954204582743285789),(819,13134644785966536564809),(821,13429734148748914294828),(822,307042983687456031321362907180),(830,1080994217999302828),(831,1135037413527748780),(835,1648379043718479918),(844,1080995317645164718),(852,1396180210076278806),(866,130568490055422470280331314),(880,8892402629996791070865),(899,139103321907359),(914,124824616379946375282081811),(918,881501563836122166201543983108),(919,1032472521387962221729939890201),(925,1819522427433730106),(927,76473634987712128990462130),(928,11437373174605322534943),(931,74357940935341590908985522),(934,139104194404535),(936,1013428127148458119),(945,15973728446),(946,9298185943824139460677),(962,1751936540138848260),(963,138555176222784),(964,1769950938648330244),(965,1787965337157812228),(966,12544308436063486369812),(967,83567179104280),(968,1823994134176776196),(969,1842008532686258180),(970,959366236768223379),(971,15385107023414757572628),(972,3514653),(973,3547445),(974,15237542059880044871702),(975,139104932970718),(978,93696104699460626340372505),(979,3481873),(980,9335052399374651277364),(981,1751958533056086060),(982,299616551602849656648325341204),(983,556758779173054506858215528194726961496068),(987,3514649),(988,3547417),(991,3416349),(993,10268180532),(994,3547421),(995,3514655),(996,3547423),(997,1139534412997115932),(999,3219749),(1000,10810269458237556883522),(1004,3350823),(1005,126035017979635242799349786),(1006,307042983687519092713074475052),(1007,1783483730447679532),(1008,14499618272979467206722),(1009,1819512527466643500),(1010,12101501001654058819601),(1011,14794766178158820032578),(1017,2531609),(1018,3449141),(1021,1026930671908069381),(1022,62870636653085369849487502),(1026,3547447),(1027,14942340130748496445506),(1028,103366404595866019574505497),(1029,1080947481842229272),(1030,1139510767725756444),(1031,3187007),(1032,869283249305419806),(1033,9335169511116435325048),(1036,3547457),(1037,3187055),(1038,15237542093418975084594),(1039,139104194715870),(1044,3449161),(1045,3481929),(1046,3514697),(1048,126035018231867610875183154),(1049,1801508028924248122),(1051,3219821),(1052,80273342496875),(1053,92368775725188),(1054,1026900988382969956),(1055,1139545961830031567),(1057,2810165),(1058,940872212773703596302479622164),(1060,3514709),(1062,103064726547790922779271190),(1065,12581201935207095877700),(1067,1947346557761475259192859433156612),(1069,900800198816596040),(1070,123157450268768),(1074,3514721),(1075,954843394345042004),(1077,864771401797632064),(1078,1134987379439861884),(1080,15385071001764765540420),(1081,3121509),(1082,3481957),(1083,1085494516742758562),(1084,30528992813381748808515604),(1085,3383655),(1087,3449191),(1088,3481959),(1089,8892344075504450134176),(1090,9002984002601855000597),(1091,1040453574143418569),(1092,1080944183911415920),(1093,132506655113406),(1094,963850593599782998),(1096,1652857348336697348),(1097,819735405523927094),(1100,3481969),(1101,1035908187637710950),(1102,124826092412252981700476978),(1103,684627416702812184),(1104,1008886589873487968),(1105,810728206269186100),(1108,8855337958878606925848),(1112,657604719426961424),(1113,4422080338314117699579800034803847),(1114,9150539889658148102169),(1115,1134992872366907445),(1116,3416445),(1117,419247152002633912475140212974032112369668),(1118,113945538539667400341880852),(1122,1117012568181407864),(1129,9335137990865302495394),(1134,12654997893409333985302),(1140,84121029124148),(1146,15385147562958430838861),(1152,9335133491666339160270),(1153,123710025072775),(1161,8854982143716417257502),(1166,124825649622825824359596054),(1172,8892402629995583226032),(1173,36574359871293684103659540),(1181,6752310066280509128768),(1185,11400610303493494423572),(1191,8523409190731657158863),(1192,711649014467035166),(1203,9335061420876953264224),(1205,76473782548131927001776290),(1207,124825059259460919339827222),(1209,93091568209844249846513669),(1211,105015642783808),(1212,8892344075504449749137),(1213,35062575402987037590626312),(1214,14027448510),(1215,1139516265283977244),(1217,12618036865012607426579),(1219,139103120580767),(1221,2393557092557860909349828527595540),(1223,8892344075504449691793),(1225,287233222164179615407499583508),(1227,886453928529969478109955014679),(1228,108203214782563297027350601),(1230,963886881912594521),(1231,108203214782563297228677193),(1233,981897982156013702),(1235,1026940575633997924),(1241,125358553636981),(1249,66526292647956),(1255,1139534415212847287),(1256,484581366350121286672230124211884259655716),(1264,15385107023414891814932),(1269,1648379043718479911),(1270,8486403092793753395252),(1278,130856783372447),(1283,76473634888614243275817118),(1291,1085494518890291359),(1295,1013428677374107793),(1296,810733703222796349),(1298,138553766912117),(1300,125356406153333),(1302,262468981064678267941168398340),(1303,8191327264458348617881),(1304,12544240880419002884121),(1305,810733705034899477),(1306,26599504284276740992450580),(1308,824256599485046934),(1309,26599504284276740992434184),(1310,76473560916982665657426068),(1311,9335151503865019818162),(1313,1116972980930379896),(1315,139104731513022),(1319,139103321784348),(1322,9335128984760793956380),(1331,1080987063992188993),(1339,7084207323526202368121),(1346,8892344075503443116185),(1351,1085469776657326242),(1356,84628054391823321830498329),(1361,139103120662711),(1363,9335079444064575684662),(1365,9335052405971721043998),(1369,954873080286290009),(1370,103366958043230825345597513),(1371,103366958043227526810714191),(1372,1008923978503233625),(1373,1139547059461750812),(1374,103367511432038939215175702),(1375,106115691282594),(1376,3416421),(1377,232759326963731751916120752136),(1378,12618009843414641926169),(1379,11363577188362450542617),(1380,972895731106570438),(1381,3383639),(1382,3383607),(1383,217896187293743957622208512008),(1384,2393542229418190921537392270819348),(1385,2393542236369772647757286555721750),(1386,30225580658762184805892100),(1387,84628017489329074735357972),(1388,14647012062339038109700),(1389,15973728467),(1390,2454463750953219146077129368920089),(1391,84931392682915844300881942),(1392,2393557092255444932944096265420817),(1393,12617996333166656643094),(1394,11437512784544503603222),(1395,11437373172956055117855),(1396,12544308435513730736148),(1397,999917878962176150),(1398,1135006070264832052),(1399,103366367693365725098336287),(1400,93091568025196665124397081),(1401,11363568183911840456729),(1402,10268639296),(1403,8744567407048492089396),(1404,134702322122872),(1405,9297884160865784561694),(1407,13208400242012121243718),(1408,8006697660041149349940),(1409,136901278507060),(1410,98966315139124),(1411,9150310206077084893214),(1412,11400380605617169367072),(1413,8053587992),(1414,16711360576),(1415,8892186424225972928654),(1416,136352395108472),(1417,869283245211238424),(1418,977373488384573524),(1419,103669669072943054303297556),(1420,12147957880),(1421,67101729353181998138769432),(1422,1008872294074548296),(1423,65288635762643739615854622),(1424,103367511432038389324652566),(1425,1126036810940031135),(1426,255046176938117856474140295190),(1427,123155570753590),(1428,3088693),(1429,9335065903577872900117),(1430,3416405),(1431,75566940609488156049555615),(1432,8006751703236677795904),(1433,10268180534),(1434,761191904204734488),(1435,4295409688),(1436,2793757),(1437,2352969988615760613352108355387404),(1438,12147228696),(1439,10268639284),(1440,139104597409980),(1441,11363577185613537116185),(1442,8006706667240404090934),(1443,103366958002694580072947734),(1444,255046176679795867854066466838),(1445,85772175605788),(1446,869296994543542434),(1447,106113342316572),(1448,106113476534302),(1449,954869236693827668),(1450,139104060145843),(1451,262470492037476332793191841836),(1452,7933005284632488460420),(1453,1013416029701980302),(1454,117658012532788),(1455,9335065910179439222805),(1456,10268098612),(1457,1008899235531980864),(1458,2454463750953219258653924504313876),(1459,3416373),(1460,10268532790),(1461,92919001186358),(1462,109961431416904),(1463,10367592619970448998420),(1464,2793781),(1465,217903139613466042355362856980),(1466,2924885),(1467,2353014560200310512591923113656340),(1468,9298023808193663434908),(1469,6641553030194527731764),(1470,7895931627206777421888),(1471,132506050748575),(1472,299616551602849637956493451284),(1473,13909367497517993443348),(1474,11437512784544503373843),(1475,102762974708232081482604564),(1476,1013428677374107801),(1477,123155570950240),(1478,1080947481573335064),(1479,137453853221047),(1480,135256373706942),(1481,103367622126017478889357334),(1482,3121461),(1483,74357239914028594649227462),(1484,136903560208470),(1485,954855486489567305),(1486,7859209291242790887558),(1487,11363716812595618291732),(1488,139104731644126),(1489,10330901843836389236756),(1490,136902151143476),(1491,1139514621721690274),(1492,11363716799950899028004),(1493,2793801),(1494,11437512784544503603238),(1495,13134604257418382303300),(1496,3514711),(1497,2810167),(1498,12544182333624451244061),(1499,8412616123095850721344),(1500,136901411995702),(1501,103366625961301253502320695),(1502,136903560536150),(1503,136903559659584),(1504,869299193499615293),(1505,1080962875004821556),(1506,138554572800097),(1507,12544308436063620866068),(1508,131952670646369),(1509,11474298200596664598550),(1510,9261274453928635383966),(1511,138000387637410),(1512,217903744076384856869003640854),(1513,232759326963731764562383650841),(1514,12544240882069076066377),(1515,810733700538114069),(1516,67102393593621030745907350),(1517,74357940935341591244529842),(1518,8412616116498780954676),(1519,139102650876063),(1520,8412616117598292582454),(1521,11437373174605322436639),(1522,99135643847065983477424198),(1523,138555176689788),(1524,11363577184513824161817),(1525,2695449),(1526,1878049428829929492),(1527,756683907134595081),(1528,864776896871931929),(1529,2793753),(1530,26297272838392927807021076),(1531,12282175552),(1532,12581075792630986752020),(1533,287228688618555550912372457492),(1534,10367592635365759533076),(1535,999919528229519510),(1536,12544348968460132958228),(1537,139104731644094),(1538,6715326459403781218327),(1539,136902084042816),(1540,105564391481441),(1541,963875880957648982),(1542,103367511405016790554009622),(1543,10367606130769331109908),(1544,12138353934861957513224),(1545,9297978755151536250903),(1546,138555176706172),(1547,1080962873125511220),(1548,65289853509024612403519621),(1549,1080963974516187190),(1550,7896161325634938413108),(1551,11474397264393022095380),(1552,9002984003701568995476),(1553,1013398437112578076),(1554,102763306745121808962527257),(1555,2150128559605231334346751075393563),(1556,72846599044746734728413324),(1557,138554572218465),(1558,9076811514592278274246),(1559,1126023616330735799),(1560,292188911588502819581324345364),(1561,36574359871307429945188377),(1562,1126035161873891487),(1563,2352977417163207073074155171774472),(1564,102762421305909871135719444),(1565,1785050137593111554417577196421128),(1566,9335092954871377789040),(1567,35062649189963331958652948),(1568,8302007728900270194847),(1569,72845344589573134576918664),(1570,8892344072205848141984),(1571,1121512862964678728),(1572,139103120842942),(1573,12581075788782494711816),(1574,1135043453593198689),(1575,13909268418326325411862),(1576,117659958976631),(1577,1139516821281816738),(1578,9076811516241478590614),(1579,1139548160853319868),(1580,8855401035659521876039),(1581,99136086568917154631196689),(1582,1013428677844189334),(1583,9076797979051431313567),(1584,1013428677844287638),(1585,72846082459336082153635976),(1586,13208413748962578186278),(1587,13208332683068834390054),(1588,9076883582630132850850),(1589,9150485846462082768921),(1590,76473450421186150228312223),(1591,846786653983331405525146026057),(1592,9076883573833838461090),(1593,138554572218433),(1594,9261364533069014925476),(1595,4949472509843348838667799039115412),(1596,139104597016685),(1597,106115690315806),(1598,84628054382804577703632915),(1599,131957302001836),(1600,9150589481488167305336),(1601,9335169512215812751480),(1602,2352977417162469306897847113949204),(1603,933442456179874167462123986969),(1604,139102650900639),(1605,76473708774682374568378488),(1606,972895731106570441),(1607,136353804632183),(1608,981897982156210240),(1609,869298093987987615),(1610,1080973868241920017),(1611,869283249304879120),(1612,93696104730988573316341785),(1613,13134644792563942072388),(1614,9076883573834039787682),(1615,32038895686789422668677150),(1616,9298122900031526633561),(1617,1080973870120894529),(1618,1139544862318100653),(1619,1013428127752831126),(1620,869298093987979421),(1621,1126035161873916063),(1622,1139545961830080734),(1623,1603345246199783460),(1624,8523409192380991725769),(1625,4624924243810295344893577338691719),(1626,1004420927289032734),(1627,13208400238163494363143),(1628,56494542842846765144636671431842775044),(1629,108203214751035350655295561),(1630,13208400238163494953039),(1631,846786653540582525608260788249),(1632,13909241365938074451976),(1633,299617157098781617547930419208),(1634,139102650818719),(1635,7932964710997578661918),(1636,1135029716073283614),(1637,13134604257418516668484),(1638,139104060186805),(1639,252563344724350999821138575364),(1640,84628054391829918900232200),(1641,999917878962077719),(1642,138551350992993),(1643,76171551115762211568451614),(1644,1616858794599284824),(1645,139104597156028),(1646,4949442797771027124376360593703044),(1647,72845418376549429549342860),(1648,65894390187793823386845316),(1649,8412697195593711812805),(1650,1085473625552068770),(1651,981902380337037398),(1652,13909331475868001411140),(1653,9076798001594171441302),(1654,12544308437712955416644),(1655,1139547058992291960),(1656,40546017948455235769150623125876261015),(1657,10367466530177341227016),(1658,1967611631066531367341206005751816),(1659,99135643847059385736036357),(1660,106389051217824415813787680),(1661,9150670547930928717944),(1662,604183655912936430039030988932),(1663,3456759802610970293228846808983953707041439748),(1664,1008928926440472734),(1665,30830043577577798159613956),(1666,9335137974922920763554),(1667,1139541559890772130),(1668,2941239),(1669,74357830236838558336041119),(1670,217897093988108668594492219400),(1671,1135043461646909560),(1672,72844459150362295791755409),(1673,1013429776953188487),(1674,106115019227160),(1675,1080983771162443888),(1676,107598678076771388835373133),(1677,1013402283457036318),(1678,1080995317645164735),(1679,262463237744553761983627837444),(1680,1135026966690889852),(1681,2150158272886700134584118252052486),(1682,1126035162947633327),(1683,860289794953199775),(1684,7895918079571503816727),(1685,102763306749625409193877529),(1686,1117002665260949529),(1687,84628017489329076144701465),(1688,93696104744499372198453273),(1689,11437445232199360462895),(1690,93696104915636158038458375),(1691,232759326963799318555384815636),(1692,1765472634030112814),(1693,120411020517574),(1694,65894058146388948185825332),(1695,12544240882069075599365),(1696,1076486768202145926),(1697,131405062922374),(1698,106113812078646),(1699,8302034751047723458720),(1700,8302007724501753921695),(1701,1121518367704359071),(1702,131952670646337),(1703,9187451443338951557268),(1704,76472749309785218502516894),(1705,8043708269823003770934),(1706,138549740314689),(1707,41210956487186993070161266809295339672),(1708,623994626362140554120622637228),(1709,14020088509751603388476),(1710,9224480044422323036294),(1711,99135643847065983007637512),(1712,138549740380257),(1713,74357129233564152391721113),(1714,131957435981998),(1715,136350717157473),(1716,108203214796074095909396553),(1717,12544321962255732875284),(1718,1008926177124515936),(1719,138549740314721),(1720,131952670416961),(1721,138549740183617),(1722,9076770979996407218326),(1723,1121515618656649288),(1724,959366237707739270),(1725,1085498367919128657),(1726,103366958029716727928528918),(1727,307042983687519092713074475045),(1728,2393596711172995733988151103373334),(1729,12654997915952208199718),(1730,1008926177527193756),(1731,139104932839614),(1732,138549740380273),(1733,12544240882069075992596),(1734,8892344075504450085024),(1735,8892344075504382976160),(1736,262470492037476332790507159556),(1737,5608355192243242066005),(1738,3088695),(1739,7121298999746992775313),(1740,3579051193653321211926),(1741,1121509570268962950),(1742,84628054238689389493559318),(1743,84628386437726844896854036),(1744,981901280825409620),(1745,2352977417163207235222985291218964),(1746,287228688618555566307414523933),(1747,132506050871471),(1748,9335065933272807506022),(1749,900812844474892352),(1750,1013416031648350367),(1751,2352977417162469306897297223917588),(1752,12953493528),(1753,981897982155882520),(1754,9335065931073784578072),(1755,137455128600798),(1756,1693419988264353845),(1757,981897982156111924),(1758,1400686012485501016),(1759,1535794001306615896),(1760,6937351642940008283642415571984406),(1761,130856984895678),(1762,132506252337342),(1763,124825059259460919809728537),(1764,69218973103236599478550661),(1765,8892402629995650343087),(1766,8302007728900203421856),(1767,93091568137790504300855325),(1768,130856984756383),(1769,132505044238495),(1770,9335178535360133603501),(1771,139103590424749),(1772,9335133426783810166805),(1773,1013428126947401881),(1774,1139545961829621919),(1775,8302034751047723122833),(1776,93698872323617310477033496),(1777,9076770979996205965462),(1778,999917878961954963),(1779,26297272838392929216364569),(1780,1139545960554815687),(1781,93696104730988573517668377),(1782,15975272215088604815391),(1783,9002984002601856114836),(1784,1040450275608510671),(1785,13208945181965079560262),(1786,84628054130599149541924872),(1787,1121518367436087431),(1788,93091900179186579986096153),(1789,102265185853586),(1790,2941237),(1791,84628054328761381772509201),(1792,9224480054319941140686),(1793,9224493565118823252174),(1794,41543425782550670687824657675776688287),(1795,11363757332347545362452),(1796,4665444488107986224187216522969223),(1797,135255903985886),(1798,1130525566757953671),(1799,1032478869355459468289500438581),(1800,11363716799950899027988),(1801,1085491219684466848),(1802,299617157098781617547930419220),(1803,99135164195684672268804103),(1804,74961702828338958436638872),(1805,711654505246302225),(1806,954873083440341017),(1807,1117009261793714201),(1808,1693419988130136119),(1809,7822122094977765023765),(1810,954848886466486293),(1811,1067459227310989472),(1812,119687567288493311217205314),(1813,11363577191111095369757),(1814,138551350993009),(1815,17614096571487847391846150224063021060),(1816,11437373172956055117849),(1817,1080962875005018164),(1818,99135717634043377827258436),(1819,139103322169534),(1820,8265123243004034752625),(1821,84628054139606348796665864),(1822,139104396042430),(1823,12751593567),(1824,84628054247696588882518036),(1825,187474853421141),(1826,616563660990074482535658275016),(1827,15385107023414757572676),(1828,108203214782563296289038387),(1829,137455665529022),(1830,129660541019333776495550486),(1831,824257699197222964),(1832,1032478869355459468289835941907),(1833,846786653651262990050518294547),(1834,1135006070264963124),(1835,138549404835953),(1836,756690507694350397),(1837,102761941677043808547020837),(1838,137454054465695),(1839,8264952076524132671509),(1840,9335138000211553984674),(1841,124825391300854247923982358),(1842,1328598175166021636),(1843,59485346390753485567765724349962698756),(1844,1126035161672704199),(1845,126033652970117782307250201),(1846,84931097575543061594292246),(1847,1035941177416278159),(1848,1085490666840784968),(1849,4464535452037144829977),(1850,1031447471312339016),(1851,139099496489056),(1852,76473634897635738060832926),(1853,9334980354983343661120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60e01183151b25 0x6fe2ed85e31921 0x2e9c547868d0d4d 0x19cc3ab846506ca) (w 0x2eda115c7010e7a 0x2cb427386470c76 0x1dd450c83c5114e 0x8c29286e7099a)) (q (w 0x3c00a40238306 0x8a0c1c0090026 0x39cc3c740238ef2 0x300a088c10d0222) (w 0x442161c71d0d26 0x1db415641118f86 0x54c40642ad81ee 0x149437384cd1406))) (q (q (w 0x2cb417c876d11fa 0x23ea0a9c3c5114e 0x43424e8153055a 0x24120a9c1110046) (w 0xddc58d83fd0c8e 0x246447985d7122a 0x2b2c280876d0eee 0xf1424e88a5020e)) (q (w 0x54c739890b11f6 0x149438584cd036a 0x54e0888023021a 0xab62ed85e31ad9) (w 0x2f544de866f0879 0x16845a08273136a 0x7043048ba70b22 0x27244a387010bae)))) (q (q (q (w 0x229c596830f12d2 0x3ac5b08107078a 0x1494266885d093a 0x8c08881530eda) (w 0x1ddc2044273821a 0x1ac4f6871d13ce 0x13ac28081c1017a 0x41c5968acb1292)) (q (w 0x127445388a501d6 0x26ac4ec8b61078a 0x1c2c37384cd04e6 0x4440a9876d0a4a) (w 0x283a088c10d0046 0x242a0a9c9bb05fa 0x149438584cd1866 0x26ea139c0230222))) (q (q (w 0x2c9c139440996c6 0x1ce43f1443d8046 0x17e469984411062 0x7cc167457b8806) (w 0x18b45334739868e 0xf6c39c857b1502 0x229c38586e7099a 0xf14457879b100a)) (q (w 0x3643c881df0562 0x190453f457b9456 0x133427389bb0af6 0x229c59685250dce) (w 0x8840a2457b878a 0x2f42bd880d8ae2 0x26ec39484fb09ca 0x1e6c1588e2b0876))))) (q (q (q (q (w 0x40c27583c5115e 0x140401d843d020e 0x22940758b2d1596 0x10241e2849d114e) (w 0x1c2c37384cd04e6 0x444011810d0a4a 0x270c0698b348077 0xeea139c111036a)) (q (w 0x10f61af8155169a 0x182421e8a3309d5 0x2c4c6f085d7030e 0x41c4028b2d11e6) (w 0x127445788a701d6 0x39cc71088f711fe 0x149437384cd04e6 0x4441638023021a))) (q (q (w 0x24620dac1b50076 0xb1c0698a330b4a 0x4440da876d0076 0x229c59686e709d6) (w 0x6d62668525078a 0x168c00742739666 0x55c1dd82910132 0x1d8c247835f02aa)) (q (w 0xe6c5ad8609030e 0x26bc4a389210bae 0x1cd4418409992d2 0x139c5ea83f903ca) (w 0x140404c806b1b56 0x229407581071596 0xac4710849d114e 0x1c2c37384cd04e6)))) (q (q (q (w 0x4ac0f0810d0a4a 0x35c61180c7017a 0x390c01d81b50222 0xc544bf8a1c82ab) (w 0x127407581070132 0x35c61181551666 0xec0888023021a 0x2e0c7104099836a)) (q (w 0x149437384cd04e6 0x293c4e440998132 0x35c3e58a0282ab 0x35c3b681550606) (w 0x12c425d8d2082af 0x18bc63941e591de 0x1ac52d83fd153e 0x1db40aa85a501d6))) (q (q (w 0x55c083843b017a 0xf144528acb0a02 0xec266870b0a4a 0x35c0868099093a) (w 0x9ce0da80230222 0x24dc6db87771279 0x24b439e85d707fa 0x1ac13989411236)) (q (w 0x55c083843b02aa 0x1db407580bd01ae 0xf144528acb0a02 0x1274266870b0a4a) (w 0xec0da8099021a 0x268a011c0230222 0x1ae2d0803b801e 0x2b5204cc00f1aa5)))))) (q (q (q (q (q (w 0x13aa086c025068e 0xf144538b2d0046 0x8e29286e7099a 0x38ba088c3d70855) (w 0x3443c9415587ae 0x2cb410b41578186 0x9ce12481f8836b 0x27ea148cce50775)) (q (w 0xbe601189df05f2 0x1eb401b801d10ad 0x2a321a3c4ed026a 0xfe60f881ff195e) (w 0x33416d83791271 0x2aa41a38701017a 0xae41fc876d0ef2 0x2b044188acb055e))) (q (q (w 0x72440287b9165a 0x22bc45388a501fa 0xc241e28911142a 0x1c2c37384cd061e) (w 0x195c21f86590a4a 0x8c4ef89c1146e 0xc3c48841c985f2 0x277c17c81c91ce6)) (q (w 0x22920e4c0231382 0xae61588e21103a 0x2a5c4cc864714a5 0x1cf44528db710f6) (w 0x1db41e28aa11552 0x270432b86550eee 0x2a0a17cc0230e16 0x1de417c895f0bae)))) (q (q (q (w 0x244450a80d30f5a 0xae44fd8b6905fa 0x149401189c10392 0x8e26686e70e16) (w 0x72649f80cd122d 0xae649980cd1215 0x622106ce650419 0x164c46242f984f2)) (q (w 0x17dc2d184af068f 0x8fc5e7849e878b 0x13b406882ea87f3 0x2cb447a8acd1596) (w 0x2b8466887b30f62 0x3f41ea84cd00b6 0x168c46242eb8336 0x73c1e285d30b96))) (q (q (w 0x13b45f98ad68857 0xa8c476443f899a 0x127e6c18808893b 0x12ee0d28bf91801) (w 0x212c3dc80fd0265 0x72448b8c01034a 0x1a9a2bdc93f099a 0x2e9c3aa828f0d1e)) (q (w 0x7240d28bfa8cb3 0x2312347c917127e 0x21345ea47358bb6 0x27843ff47ad899a) (w 0x110411a87928f97 0x38a241ac713156e 0x19f40f3484d8f16 0xf4667467d99b6))))) (q (q (q (q (w 0x21763ff82e690af 0x25fe06681a5087d 0xbb6202820b05d9 0x2666565887b1069) (w 0x1a1634282090c2d 0x268e2c985a30025 0x139a429c85309cd 0x6c62549c38de2)) (q (w 0x6f41e249e189da 0x23b417589630bae 0x139452c85750856 0x15ec54486f109f6) (w 0xbae01189170a4e 0x1aa22bdc8050d51 0x299e5fd87b1159a 0x340a55bc6970ecd))) (q (q (w 0x33cc09b4ad5806a 0x2b8639e8c3495af 0x280257ecd0b18bd 0x2a1a589c02305ee) (w 0x1dc448a4b1b8ee2 0x2c4e1888b12964f 0x2cd62dc8db71539 0x3f426686f10d1d)) (q (w 0x1a4440f4b5b922e 0xff43148a9c903f 0x2d8e31d8a9296c3 0xb74045871305d6) (w 0x168c1a342eb8046 0x172c2e988c4868f 0x343c32382ea9707 0x8c1848a1b0e92)))) (q (q (q (w 0x2fd45b08a9297e7 0x24fc0e48b5b034a 0x149c5448a590b4a 0x2a4a5b0cab1122e) (w 0x16945ad8bf98c82 0x149c5f98ab116c2 0x2cfc18489171436 0x2d6e0118b131512)) (q (w 0x1dcc5b0c3091435 0x2cd455e4bf38046 0x2f544208acb0f5a 0x178c39a4b35899a) (w 0x308e3238a588e6b 0x3f431d8a93166a 0x2ab439e830f122e 0x2ac429087130ef6))) (q (q (w 0x8c5898b5b17e6 0x16be2c385ae9627 0xc440118b1316c1 0x214e1ea88529627) (w 0x27325adc76f14ad 0x16c46b4b61862e 0x1dc432289e297e7 0x27944f38317139a)) (q (w 0x248a619c0231626 0xb9a625c97f0b4a 0x214440288811c92 0x32be3898b4710aa) (w 0x2c4c011864513c9 0x272c62588fa999f 0x2f742918305167e 0x27644ed86f113a6))))))) (q (q (q (q (q (q (w 0x1dec324802313ca 0x2d844f1802313ca 0x32ba5b0c02313ca 0x361c5d083850d02) (w 0x16846dd4c4b8e2a 0x18fc4f24caf8b22 0x30cc6678b610046 0x7d45b94b139626)) (q (w 0x2dce02a813496c3 0x2f1a619c1af11d9 0x2b1c667c7f91092 0xba423c885699e7) (w 0xac42668507157a 0x342e5b88e2a90af 0x2ad26a9c2b1176a 0x2ad626683d5162e))) (q (q (w 0x360e2df838b0251 0x13b26c9c8051c61 0x944f046018c02 0x27863d587cd03f2) (w 0x245a6d5c263193d 0x139a717c0230606 0x170c5968bb1020a 0x4a43ff88030b8a)) (q (w 0x13340bf838b15ce 0x343a082c34b0dea 0x258c09f85d7078a 0x13ec6478a41020a) (w 0x28046a9893f0396 0x13345898ab11436 0x343a094c0231512 0x4a4721ca590c8e)))) (q (q (q (w 0x4a601189171c5e 0x2f626d1c6f51b45 0x12bc4624bd9873e 0x21d46658a9c9c93) (w 0xf545ea88470c5e 0x39943388a929ccb 0x17c434586a70cc6 0x13341e28a8f068e)) (q (w 0x18245ec823f0dea 0x258c54481cb0bae 0x4146878023134a 0x24fc27d8c8f1482) (w 0x286c7178a011aa6 0x245c2668b131562 0x8c72181290046 0x8c5588a1b0ee6))) (q (q (w 0x1ecc3978b62820b 0x10ac47681af0266 0xd2c26684bb127e 0x13ec210857501a6) (w 0x28e2094c4e50256 0xe8c3b086db0436 0x3ac07b89630bae 0xbac50087210252)) (q (w 0x2a24589812b0842 0x66c5fd41298046 0x8c0948c228437 0x286c0828ab11a1e) (w 0x2ac450d87730046 0xea458541058046 0xbae38e82f88253 0xbe601181290209))))) (q (q (q (q (w 0x2a7225dc76f1511 0x28043b186891326 0x182617e839b0bae 0x16e447681991a6d) (w 0x2fea1e2c3c50856 0x28041e2893f0322 0x34c37a84cd05fa 0x16c61b43c581ee)) (q (w 0xf140c781d711da 0x1334304896301ee 0x15d406986f50046 0x139409584fb0842) (w 0x10ae19e8ac6878b 0xa9417e8c931402 0x25ec11c842c8c13 0x1d403885810262))) (q (q (w 0x59c02d84a30fca 0x24fc476835702d6 0x18240c781bb0386 0x212c3e2879b0f72) (w 0x2cb443088471056 0x2a2426680d309d6 0x8c58986f5078a 0x30dc21385ea80e3)) (q (w 0x3dc2df819d158a 0x2b2c430807112c6 0x2a242758841165a 0x1bd401184cd078a) (w 0x2802038cb1301a6 0x1c4611423985fa 0xbe408280231562 0x16341758caa80e3)))) (q (q (q (w 0x11944be88c50e86 0x175c3b181c70bee 0x10f40c442eb8736 0xd1c34b848f0313) (w 0x175c3b181c7134a 0x2b1c11c43c58736 0x2ed41ab884b0f36 0x2c4c26683c5127e)) (q (w 0x8c17c81051562 0x212c0b98dec8473 0x13342758c3117f6 0xf1607b80d30dea) (w 0x13ec17e8a01191e 0x414011823912c6 0x2ab425d8b1305f2 0x1c60118ab100e2))) (q (q (w 0x2daa082c5231c85 0x414038423982fe 0x149c48b83150046 0xc14038c02300e2) (w 0xbe62b48d8c820b 0x10f606986f519e5 0x368a25dc19b0265 0x1914038458187aa)) (q (w 0x182618289e88b1b 0x2fea3f2c0fd17f5 0x1e5c3ff497b81ee 0x13341d587979c62) (w 0x10f45fd80d30dea 0x30de15887409473 0x324e387871313f1 0x2c2c593831b00e1)))))) (q (q (q (q (q (w 0x1d02593c58d0046 0x2462577caef1766 0x1c45938cf38636 0xd2c21e8c1a964f) (w 0x18cc5094c1b9626 0x38126c6c0fd0f5a 0x19245044ded8bae 0x306c4f480711b1a)) (q (w 0x3636082858d164e 0x38c4174826313c1 0x1f2c1a283551686 0x3f46c6843d199e) (w 0x306c4f487130562 0x163437a84cd020a 0x4165898b2701a6 0x10fc42583ab1b25))) (q (q (w 0x13341ea843d09da 0x2b4a21ec0d30dea 0x28e221fc19b0716 0x28741828a0301fa) (w 0x133459380d3020a 0x4160388b130dea 0x280a2c6c3551b55 0x16fc4c547cb860a)) (q (w 0x1c418b810493c3 0x28e62408e02820b 0xc6c593c6491209 0x333e29185271837) (w 0x1c26c6c20b1a3d 0xb42038c105199e 0xe1c19f82ed03be 0x20c422087e71066)))) (q (q (q (w 0x1bd42668b67036a 0x2c4c15880710e92 0x2ecc55e41058bf2 0x2172176c5bf0e82) (w 0x41658982b1020a 0x2aa176c10705d9 0xf7c5b0433f8126 0x8fa0efc1df0f26)) (q (w 0x2af2146c299051a 0x4345f4485d91ba 0x43606986f505a2 0x237606b85a5127d) (w 0x8c54480711626 0x16442d088c496c3 0x250e4a18e2a9767 0x280415885a5127e))) (q (q (w 0x1bd42668b611c5e 0x8c54480711626 0x35242c888c496c3 0x333e52c856f0b42) (w 0x2d860118b611615 0x364e105840517a1 0x8d41c383891a3d 0x21ec173873910ae)) (q (w 0x2104402879b1596 0x290437a84e71096 0x280415884fb191e 0x8c2668071130e) (w 0x215e58980d9018e 0x2cd468fc77b1559 0x1c44c38c8f0e7a 0x16e401185bf12c6))))) (q (q (q (q (w 0x1a446774b3589f6 0x364c54e871d1742 0x215c1ed8e290f16 0x290406380d9166a) (w 0x28046a9893f0562 0x16fc4b18071130e 0x8c2668b130b72 0x20141d682e690af)) (q (w 0x13342768da31096 0x13ec64782b10dea 0x16fc4b189871402 0x8c58980710b72) (w 0x53c05886c4875b 0x364c1c3878b0e76 0x1bd426685f9020a 0x2c4c15880710e92))) (q (q (w 0x2a746db8d1e8163 0x201c3f387bd0162 0xeb41ed83df1c52 0x29042668d5310ae) (w 0x323c39e85bb0b7a 0x1c44c38a0109f6 0x8c2dc85bf12c6 0x34cc34340b19626)) (q (w 0x2ab46db8a9d15fe 0x201443d877b020b 0xf6c273884b1082 0x290437a88970882) (w 0x42408181df0562 0x323c58580b109fe 0x258c39e89871402 0x2d842df85bd0b76)))) (q (q (q (w 0x2c4c26684fb0b72 0x2c60118a4100e2 0x2daa081c5a500e1 0x1cd20a7c963020e) (w 0x1c7452381df8b5a 0x3643c88d93153a 0xac452084cd018e 0x1e6c39c87e31862)) (q (w 0xe141c3838912c6 0x2174176893f10aa 0x323c1588d53157a 0x133427d83031402) (w 0x1c458986f50046 0x2c401189171616 0xe9460142ed96c2 0x20321d6c71d0d26))) (q (q (w 0x2ab432384fb09ca 0x3ac2f380230ef6 0x6dc0a743db817a 0x2c4c06b893f07b6) (w 0x77c6db414f8046 0x1cf437a8ab5153a 0xf6e0118b6a836f 0x258c49f81b71845)) (q (w 0x13341ed81071aa6 0x53c01180711626 0xbb458580231a3e 0x8c48b80b116c2) (w 0x245c0e08cce8163 0x35c4a1414f9512 0x6de37a85a5127e 0x347a176c6791681)))))))) (q (q (q (q (q (q (q (w 0x2c454983db8c76 0x8c5858b610046 0x8c0818a888163 0x13fe38380708207) (w 0x1a3a362c0231512 0x1b14347c96301ee 0x8c37a84cd0206 0x1b1658980b10256)) (q (w 0x280403881df130d 0x109c25441df8046 0x14042f5877b08e6 0x5ac2dc80190d6e) (w 0x261c09c83c11c56 0x1e6c3e28acb10c2 0x212c4208b2d0f72 0x77c49f8349176a))) (q (q (w 0x2c4c0698071099a 0x8c50086c50366 0x25ec4b141df8162 0x133436281b303be) (w 0x2c4c05880d30dea 0x28020efc0231402 0x1a3c0118a8909fe 0x4ac37a84cd0206)) (q (w 0x40e0118b130162 0x40a213c5b9130d 0x8c0ef8a9307b6 0x21543cd8ac68207) (w 0x34dc590885d0756 0x3f4158871301a6 0x38ac3f98d2e83bf 0x2a221d5c2b1034a)))) (q (q (q (w 0x6de15884cd036e 0x3f40db81b317f5 0x1c437a84cd0206 0x2c4c05880d30046) (w 0x40c17e8a1a8207 0xe145e041b78046 0x38c456382a307b7 0x68c402879b11da)) (q (w 0x2fec275893f1096 0x1bd426681c70b4a 0x12a607e8a8901a6 0xf1625483c512c5) (w 0xc8c124c24906b5 0x280464783c48953 0x2c403884fb036e 0x8c0818a1b1626))) (q (q (w 0x16fc2138962836f 0x9e41458188878b 0x6ec1b986270776 0xe6c523871d0ec6) (w 0x6ee0d38bfa8313 0x16e42df818912c5 0x12741dd4189934a 0x21740c781b1070a)) (q (w 0x24fc1b981891a6e 0x323c15880fd0376 0x286c0db82fd1402 0x13ec05880d30206) (w 0x2c4c37a8023099a 0xc6c47e40b180e2 0x6de2b685f68313 0x270a0c4c3050311))))) (q (q (q (q (w 0x1f5c4cb41bb965a 0x3c407d879110fa 0x17e43d681f50376 0x1bd42668b7707aa) (w 0x3ee1fe870f01a6 0x86a213c0f70975 0x34c37a84cd01ee 0xc1431989f88437)) (q (w 0x3ec31f89f6893b 0x12740c483050116 0x27ba0c4c0b11626 0x2c40c483050c92) (w 0xc6c319890e8313 0x16e43408ba0893b 0x213c43e8bbb133e 0x1c4c26683d50376))) (q (q (w 0x243225dc3fd0e2a 0x306c25d831b0c7e 0x1dec48a449d893a 0x2c424e807089ff) (w 0xe143cb449d8312 0x16e438a8a470c4f 0x62424e80d303be 0x1c458986f5099a)) (q (w 0xf540dd40718162 0x77e2d68e7a8313 0x30c224ec7291615 0x1a3e38980d30dea) (w 0x1a3c2dc86270ec1 0x1bd4266873d0e2a 0xc6447c462781a6 0x1b1618389ac8d1f)))) (q (q (q (w 0x1d8439ccdd7157d 0x1a963528c688e77 0x1cf43af848b148d 0x1f5e19a86de8f2f) (w 0x1f9e2d085910075 0xefc0aa48079a92 0x189e07e862682ab 0x189c406c3011359)) (q (w 0x2e9c1768c5e90af 0x383a176ca47074a 0x19d455f49438dea 0xc6442b88f892f7) (w 0xc3418b89ab062e 0x182630489ae90af 0x182255acc071399 0x215c24e8ab50c4e))) (q (q (w 0x189e3f98134893b 0x2d0242bc1c7128d 0x23124bdce3d12f6 0x2c44e34ab58b0e) (w 0x2c4e25185ea957b 0x26fa590c309138d 0xc2c4d54b35862a 0x2dae18a88f696c3)) (q (w 0x1ce0b5807500e5 0x1d624e8aa51579 0xb0a24ecb2113c9 0xb0e6298371157e) (w 0x4c004800f10b5 0x2dde18489c4957b 0x9ce5a18273158d 0xbf44b84bbb8f9a)))))) (q (q (q (q (q (w 0x1d601180749783 0x8fa603c30912d1 0xeb460dc675073e 0x341a1d6c1e71c7a) (w 0xdee1b3837b0d1a 0xe843458ab50ec1 0x2d0433a86731a0e 0x2ad6390873d134a)) (q (w 0x201a611c735130d 0x26d2403c9470382 0x34be4e38ccf8c86 0x26fa693c39f1a4d) (w 0x23e407d8d938c56 0x3ee4d882dd060e 0x360c4a389690759 0xeb607d89ad00ea))) (q (q (w 0x1c5c1d68ddd06cd 0x13346a9892112d2 0x26b403a8d83128e 0x26b425d89bf01f6) (w 0x16e40db43ad81f6 0x10a428081c10926 0x2bbc413884f128e 0x18ac4df83fd0312)) (q (w 0x10f447c83ad1376 0x3ec4d687130562 0x26ac03a84cd07aa 0x3ec31b89bc81f7) (w 0x300a07dc9c71a5e 0x1dec03a41898d32 0xf7c3d743ad938a 0x6d40dd8acb0882)))) (q (q (q (w 0x1ec42e185c50e4a 0x109c4c580f70f66 0x1d2426683ab1a36 0x26c44e080750dea) (w 0x7046f641b58e1e 0xc1c4d6817f128e 0x1bd439e81b511f2 0xd2431889bf0ad2)) (q (w 0x26ec2d2892100ea 0x6d64de89b5075a 0x35c49083ad1ced 0x261a0dac0fb036a) (w 0x18f44da41bb855a 0x6cc69b41b5836a 0x6d60da89aa855b 0x31ba0c4c7970311))) (q (q (w 0xcc41be443d8e1e 0x2e2451c8ba08977 0x86c68d47258bae 0x248410dc7490756) (w 0xeae03a89bb0b4a 0x26b44de82b10b01 0xeac47c83070c4a 0x13342d289210692)) (q (w 0x1d21d5c9bb00ea 0x251a10dc9bb0436 0xc1c4d6817f0e4a 0xd2410d88f90ada) (w 0x1d41d58e771242 0x1cf41d689bb0dea 0xeb44dd8b2b0e2a 0xeae12a860e8437))))) (q (q (q (q (w 0x1ec21d6c2b11c55 0x86c4d545819b8e 0x271c07dc0fb036a 0x86e3488ada836b) (w 0x336a042c02b0109 0x154465847258dee 0x262e2ec8bfe904f 0x3882517c54f145d)) (q (w 0x15640264a398dd2 0xafe38982be809b 0x3842489c7791225 0xf0c5164b2b8dd2) (w 0x28b62f08c6c8787 0x32fa336c2470cd9 0x1bcc4b94bff89a6 0x267e387899e92e7))) (q (q (w 0x402636c54d1c89 0xd8c1fc410189aa 0xfe637b867c86c7 0x6ea33ec7110d09) (w 0x1bd445e41bb8e0e 0x22f63898c868d0b 0x1cba11ac7130469 0xaec6a8472f8a7a)) (q (w 0x10fe07a843e98df 0xda643c70f1b01 0x1bc410b40378e26 0x10961cd8424842f) (w 0x21725c0c0cb1701 0x1bc465c485d8e26 0x1ebe38787ae9963 0x2e02046c1930119)))) (q (q (q (w 0xbec07d4b818a66 0x32fe3788bfa9973 0x30e268dc6311369 0x367c2bf4c3987aa) (w 0x15fe03a80fd12fe 0x15fc4bfc31311f1 0x1bc461c884b0f72 0x26f22bfc4cd07aa)) (q (w 0x346c4d6857f0c4a 0x36ca2bfc0fb1972 0x20d268dc5e30bb6 0x270c10b82bf07be) (w 0x2b2c43d8385137a 0x291c1768b2d159a 0x16ec4a387b30f62 0xab44f08d9f0b72))) (q (q (w 0x25a44e08075099a 0x69465f421781fa 0x169431e8921137a 0x23e407e82171376) (w 0x13344da89bf135a 0x324c04580750dee 0x3ec2bf8cb90e2a 0xbb2156c0fb0626)) (q (w 0x69452742ed8bae 0x1bdc10b8bf51376 0xff44bf871500ea 0x324c15689bf135a) (w 0x3ec2bf8cb90116 0xab617d89ac842f 0x1d43248a5300e1 0x194c038457f842e))))))) (q (q (q (q (q (q (w 0x20d654680708ca7 0x30e442388750ca5 0x1d426683d50de2 0x20d22bfc57f042e) (w 0x85c03a857f0c7e 0x6bc02d8138842f 0x194e4248ae88aff 0x26ea41ac52711f1)) (q (w 0x5fc40349c38a42 0x201e2d28b4b0692 0x85c28f86f10d8a 0x85c4e188351356) (w 0x278610b8523136a 0x293e482863d1219 0xc1c37a88071359 0x148c29389e1149e))) (q (q (w 0x26ac10b851f1386 0x201e10b8523136a 0x26ba41ac835042d 0x201c41a89c38632) (w 0x201c1898834900f 0x149c2918b26900f 0x201c18d8807042e 0x1b3c36d82f2842f)) (q (w 0xe2c083885c8d9f 0x85c4e348078562 0x12d42558008906b 0x293e684861893c3) (w 0x269455a8e611a0d 0x271a574c3770e02 0x1d410b8aa50206 0x2c9e0d281328207)))) (q (q (q (w 0x351a5a5c79d0f61 0x29645d98bf58ba6 0xd2411c4cb99512 0x258c41a89e50dea) (w 0x286c0e5893f029e 0x147c2918cb903aa 0x14845448527122e 0x245c58c82170206)) (q (w 0x40e10b81030a4e 0x2f420a7c0cd1241 0x3f4389849f0d82 0x149c290890a842f) (w 0x3c62f89508473 0x1a3422a80090026 0x127e38a8ba10d16 0x127c1b185e308a9))) (q (q (w 0xddc38a81711bba 0x127a41ac5ad0b32 0x138a58cc5b90b7e 0xb6c36f8205000a) (w 0xe1458c885d055e 0x16642d688351cf2 0x1cf427284fb06f2 0xddc38a87010a42)) (q (w 0x23dc066891e86f3 0xde431585fc89c7 0x26b429080751ae2 0xde431b8d7086f3) (w 0x26b406680fd1242 0x40c05e82fb11f2 0xc4c29081b500ea 0x2ada0dac521036a))))) (q (q (q (q (w 0x271a1bcc5e3074a 0x23e20dac9bb036a 0x1694189814f829e 0x3ec0da8103106b) (w 0x217606b892481f7 0x24d255bc0d7126d 0x35c5824b1981ae 0x40c47c85a51242)) (q (w 0x3ee07d8527036a 0x62465fc331074d 0x20d407d4d2f846e 0x3ee4e38103036a) (w 0x1dec1ae41b58c8a 0x1d40818e5f036a 0x240c0098d3c80eb 0x1d20dac5d30b96))) (q (q (w 0x1d60818a330b4a 0x28cc03a85a50471 0xc4407d831b0206 0x2c407d407581f6) (w 0x2cfa058c075154a 0x1484544810311ba 0x1d40588527122e 0x1ddc3bc8a8680eb)) (q (w 0x3ee2e58d168163 0x2b7a03ac02300e9 0x26da081c42701ee 0x2b7c099423980ea) (w 0x4ca078c4d501e2 0x7d445d45098a12 0x20d637983c1059a 0x23762ca85a70075)))) (q (q (q (w 0xbca56fc3970f2d 0x24c0c54d37855e 0x16442d08da08317 0x16542d388c49a7b) (w 0x354e137823e9aa3 0x36062ca85a70305 0x16746c1c5a5125d 0xd041a687e29b47)) (q (w 0xd0c1a987e28683 0x377615982d0869b 0x368a6f6c6331435 0x2b82702c075164e) (w 0x167453589550e2e 0x2b347188741070a 0x3f46f68e050f62 0x1c92570c2b100ea))) (q (q (w 0x14146b686af08a6 0x361c3cb85b90bb6 0x38c43a0838512b2 0x1ec45b38acd1596) (w 0xac407e87130f66 0xba401e8b9288a7 0x31aa084c7130212 0x4c1e34c6b8a66)) (q (w 0xfb41f58455001e 0x1541ff8ac287d7 0x38160d188d69bdb 0x3012707c1af1bfd) (w 0x178c3cf4c0581fa 0x38862d38dba9c23 0x129470b4e298b2a 0x135626a8e529c2f)))))) (q (q (q (q (q (w 0x2aea1a6c7910699 0x1dec5854e2f8692 0x1dec5044e43955a 0x394e32389c69c8b) (w 0x271a730c4d9147d 0x394c52c4e658606 0x39ce29585291ca7 0x390a73bc72115bd)) (q (w 0x390e295852d1ce6 0x39ce48a831b1389 0x14ac2968b0b0ef6 0x390e72186431c86) (w 0x14b47218b6d1209 0xb6a5b6c5290a56 0x3544b94e43840a 0x39f62ca8e789cf7))) (q (q (w 0x271273fc721072e 0x1dd450c8e81862a 0x3a163bc8d1e9d07 0x3a1e565885f0bd5) (w 0x3542744ce8515e9 0x3a0c7444e8b8bc6 0x19f41a64e839d0a 0x21ec4b982d1046a)) (q (w 0x1ecc3d88b671596 0x28041588a9901e2 0x2a4c73f86f30bf2 0x2ab45528a4109f6) (w 0x2a742d5893f0196 0x16fc32089630c1a 0x24fc0d385e712c6 0xd4c64f40f18b56)))) (q (q (q (w 0xb44718867d069b 0x1ec45b38acd10f6 0x3f415881330f66 0x2fe42fc86f30196) (w 0x3c40b882fd1402 0x24fc0d38aad154a 0x3c654e8a1b0b56 0x258c2df8e871589)) (q (w 0x12842d5893f034e 0x25ce54e83fd155a 0x1ec474583dd1239 0xbf450080fd0266) (w 0x29641fe89730736 0x69c0658a9d01e2 0x3c650d85ab127e 0xe1409985b90b01))) (q (q (w 0x1a443cb80fd1742 0xb0c17e88131402 0x32c4d280f10e3a 0x286c2d5893f034e) (w 0x3a145b689c7122e 0x1ba45c040f19d06 0x36aa4b9c9150b03 0x38c45fcc2e906a6)) (q (w 0x1ec45b38acd1656 0x3f415881330f66 0x271264fc0cb0e16 0x327c743c9ff05fa) (w 0x24f40d38aa112e6 0x25ce48a8a190b56 0x3a1474180f10eea 0xd4c16840f196da))))) (q (q (q (q (w 0xe3c1c686af09e2 0x2d9c5658dc70a0a 0xac454c87b30f62 0x87a64fc0f70196) (w 0x26943908ab5072e 0x327e2df8c9e9d07 0x594379801f03f1 0xc8c19382d1059a)) (q (w 0x98c64f83910446 0x2d9c5668e3105d2 0x4cc3d987b10f7e 0x3a0c50080fd0562) (w 0x2c4448b80cb034e 0x231c46587cf101e 0x16ac3bf893f1192 0x2db437f87490752))) (q (q (w 0x183455280f10d36 0xb443798b62803f 0x2c9c3d989c716ce 0x59615880fd0196) (w 0x2bca111ce2f1576 0x2a6408187b316ce 0xb0c4bd41038196 0x3c437f801f0723)) (q (w 0x40c49f401f934a 0xf14611837b12c6 0x1bfc1118a01156a 0x183450d89a50b4e) (w 0x140c1fe8e528447 0x41c3a088031762 0x10a21e2c2b10b7e 0x1e6c41482d1110a)))) (q (q (q (w 0x17ac379886910c6 0x1a9c31d84931526 0xe7c547823f0cea 0x1a2c3b18adb074a) (w 0x165452c88c507fa 0x38bc4d286ff0c8e 0xf144b187350562 0x1a2c6a847cf8b4e)) (q (w 0x8b4419480f8ec6 0x13f4122889d065a 0x203c1c282e70762 0x205c699816b02ce) (w 0x1fe45b38acd0f32 0x2a943a482d10fe2 0xac43068a9d1c5e 0x8d44488104848b))) (q (q (w 0x2014196cacb10f6 0xff4214882f104a 0x33ec27c8a59079e 0x19d434586a715b6) (w 0x2a3c11f85951aa2 0x35440783a5073e 0x17e412280bd018a 0x16ec31d8a930de6)) (q (w 0x1bfc3e785e90b7a 0x2694520873d0d36 0xf144b187350562 0x169c5b68a9d0c1a) (w 0x7c50d81ad01e2 0x1a9a1d2cabb138e 0x1a2c5d083c588fe 0xe8433a82511aa2))))))))) (q (q (q (q (q (q (q (q (w 0x1bfc55a8721134a 0x17a67328a008b7b 0x2db41118917074a 0x271a111c01f01e2) (w 0x3c411183a58c5e 0x32c0d38e148447 0x30143e7c6e90e16 0xb2c70a480f85ba)) (q (w 0x2d0449a866304c2 0x1ba439e833d18ae 0x4cc3f98b2a8597 0xe340f98cfe905f) (w 0x21ec6e382cf047a 0x22bc45288050f36 0x18ec49a85f91b72 0xb2c41780cf0182))) (q (q (w 0x24e448d85bf033a 0x1ba438586ff101e 0x30142d5808b0562 0xe3c32d42cb85ba) (w 0x25bc1a983430212 0x20bc5668acb1b8e 0x65c54c80cb0f62 0x2a5c4ae89370b7e)) (q (w 0x42616e8c050562 0x42440782cb1241 0x108c48241098b56 0x191c30285030bd6) (w 0x22b45608acb10ca 0x1cac2fc88a7114a 0x315c5a0890d0cc6 0x243c385873d0dfe)))) (q (q (q (w 0x2d9c4538a388597 0x1d544948db28847 0x314c55f868d0b2a 0x169c15282cb06e2) (w 0x65c08388f90dd2 0x42447888f30b7e 0x2e0448f41098b56 0x1ba408488f7128a)) (q (w 0x3f43e741098b56 0x267c23886868597 0x191c2ca892d0306 0x33c0608791112a) (w 0x1ba42d3869b1c2a 0x2b2c11a82dd0116 0x38c4452887b047a 0x36e445788050bf2))) (q (q (w 0x1c2c2d5863b126a 0x24458747cf81fa 0x6c41dd88cf18a6 0xba410387cf031e) (w 0xa946dc88af100a 0xe6c2d582b10e16 0x24dc48f892101fa 0x36ca3e7c5ab0596)) (q (w 0x1d8a407c68b0b2a 0xe6c3e7880f1a36 0x2d5a084c5a70212 0x134c4e089bd1a32) (w 0x8242f584030c26 0x25bc43285030a0a 0x22944568ac11596 0x2d04331872b114e))))) (q (q (q (q (w 0xcf41a9834318ae 0x22c374870b0e7a 0x18e44de440385ba 0x27043f189b503e6) (w 0x8241c6879107fa 0x25bc57382350a06 0x22944028acb10f6 0x1ba4385872b115e)) (q (w 0x35408382dd0116 0x100c59582cf018a 0x65c0838423062a 0xac437486ff0b7e) (w 0x16ac5a78b3516a2 0x108e6e988dc8807 0x100c18a86138736 0x1f3e5b589688807))) (q (q (w 0x249a084c4030211 0x1ba45c084038b56 0x140c1fe8358901f 0x1c2c39588a51596) (w 0x1ba44d781070b7e 0x374c2ca8c9086b3 0x38d450448338b4e 0x1a9c1e78493095a)) (q (w 0x2cac05e84f904a2 0x22bc456879b105a 0x2d0456d833d0e56 0x8fc64886750d16) (w 0x2dfc419839f0b2a 0x284c1ac894d037e 0x169c37f810912ea 0x2492084c6e90e16)))) (q (q (q (w 0x1ba417e8b371702 0x25c4092893a86b3 0x49611881ed03d6 0x26b43908adf11b9) (w 0x39f21acc5ab06b2 0xd6463d894b0e42 0x17aa1acc5e709f6 0x1792442c7551af6)) (q (w 0x1d8c2ca87551252 0xd66084835891e7 0xbfc1e580e319b9 0x26400780090026) (w 0x16ac2d386ff0b2a 0x1152494c39b1ba6 0x7b40f789711cc2 0xd641cd8dd31252))) (q (q (w 0x4242d382c70dfe 0x1d5412883c486b3 0x1a2c4bb89299742 0x24de3908c911cf2) (w 0x203c47f8303135d 0x4241ac89e9129a 0x203c1d18832901f 0x426084835913d2)) (q (w 0x188431684850835 0x7ae00681eb03de 0xd6656688a51471 0x38f41c2841b95ce) (w 0xe442d381bf129a 0x1a2439e8db703d6 0x42437f84fb0e3a 0x203e2ca8936890b)))))) (q (q (q (q (q (w 0x27a44bb86751682 0x7ac1c881bf090a 0x1c7471e86891b6e 0x169c11187790212) (w 0x179c37f84fb0e7a 0xb42078c0f116da 0x2b2c2828ae30d5e 0x4263d987b116ce)) (q (w 0x4ca111c2fd138d 0x97c33641098212 0x88e1118a00890b 0x19b607b80cb0211) (w 0x41c7188e4d1005 0x24e634688f2926f 0x179c27d8c53157e 0x191c2bb493b86e2))) (q (q (w 0xea42f384fb12e6 0x339449d496f862a 0x1c8418f493b86c2 0x165433a8abf1cf2) (w 0xb1c37f893b1682 0x25cc4b485e709f6 0x24e24bdc96f0752 0x24e66298abf19ca)) (q (w 0x19d455f81430775 0xff44da41439682 0x2ad656581070a06 0x239e47384a314a1) (w 0x2b8e46884a312a5 0x2ad446c84a31689 0x16e42f588e715c6 0xaa4350819f0ec6)))) (q (q (q (w 0x2d0433a8abf0286 0x1bfc03a82ff1276 0x22b443288a50b56 0x1ba438585650e56) (w 0x35142df8ab48d43 0x27143508995128a 0x25ec2b2872b114a 0x1596374870b12de)) (q (w 0xe4434481eb1b6d 0x27fa350c71d0e7a 0x39e473f83850836 0x1c7435089610b2a) (w 0x179c37f84fb0aca 0x2641658db28acb 0xc5417e85951b02 0xe6c6e985a70b56))) (q (q (w 0x3a044b940998c26 0x1dd42b283a90132 0x7e0788b6d003e 0x2660838c4f1471) (w 0xff404c880f13d1 0x25342d384fb1426 0x19b420145658c5e 0x159459888ff033a)) (q (w 0x179c03a833d135e 0x25342df8a190e16 0xff471e8a128807 0x159620d8099070a) (w 0x15945988b8111fd 0x32443458d0713d2 0x19d42d58595124e 0x25342df84031682))))) (q (q (q (q (w 0x25d437486ff00ea 0x2662201ca190b4e 0x13f401083d30b76 0xb3c59584290bd6) (w 0x20b443282e7057e 0x28440d588050f36 0x236c45788a5115a 0x124c259872b0c1e)) (q (w 0x2e8435383fd0da2 0xcf412882551662 0x32445a088ff0d16 0x165427a86750596) (w 0xac42d5823f124e 0x2dfc1c2839f1426 0x6fc4198db71556 0x28142d3840302e2))) (q (q (w 0x1dd450c8975142a 0x1d438586e90ef2 0x1cf40788b6d0dfe 0x2f2c3a041ab803e) (w 0x39f2165c2b1020e 0xb2c50087210b7a 0x286c27d8a9d07fa 0x40c55d42cf92c6)) (q (w 0xe9430682cf0ace 0x16fc4b18a1b00ea 0x2242167c5e712c6 0x41415f823507b2) (w 0x2b2c43d88290852 0x21a442f8863100a 0xcb2082c3fd1482 0x213215fca41159a)))) (q (q (q (w 0x10b4214805307a6 0x31406a82bf104a 0x41444285bb048a 0x2a4c47686f30bf2) (w 0x1a9c30784930966 0x1b4411f825104aa 0x374c5d08385073e 0x13d43aa84710d16)) (q (w 0x2a9452086ff1aa2 0x5942b383fd0562 0x308c50084fb191e 0x16ac49f81ad1c5e) (w 0x2a7403a89a516fe 0x1cf42d387351b6e 0x2d0460d8dd280a7 0x1cd45bf80531026))) (q (q (w 0x1dec74285a7059e 0x7c0d589a51436 0x7e5b686ff01e2 0xdc41b0896d1271) (w 0x13ec2f3805386da 0x50c1528b6081e3 0x414185896c820b 0x41627d84210aee)) (q (w 0x8620a1c30b1601 0x191c21b827b1166 0x76c2f284c3091a 0xa4c34683bb0ec6) (w 0x6ae32389aa82cb 0x86613081f105b6 0x2d0433a83091c85 0x91410c8af6848b))))))) (q (q (q (q (q (q (w 0x8fc19d8159000a 0x1b540a1857702ca 0x1d43a48abf1cf2 0x1cf462b84fb0d42) (w 0xb745a086750cc6 0x25b210cc5e7020a 0x9560f68007048a 0x1411f81590675)) (q (w 0x2774528824502ca 0x1d408282190286 0x39e439086d50d42 0x1cf462b8255157e) (w 0x13ec2f38b410cea 0xb6c0f88260820b 0x1b544e589f913ee 0x39e439081050287))) (q (q (w 0x198c33a8255157e 0x2d0462b859509ee 0x16ac39e85e701e2 0x13ec37f86a10b4e) (w 0x2f404284f881e3 0x76c1108e15014e 0xc54152878f0776 0x25f43b1848d1356)) (q (w 0x36ec08381970d16 0x16ac4a489231452 0x1b4c39e8c570b4e 0x2d0433a8abf1cf2) (w 0x179c38580530b2a 0x3852042c4fb0dfe 0x251c16d819d017a 0x1c2c372826103e2)))) (q (q (q (w 0x1e3c4de82dd180a 0x1b5404283090616 0x1cf462b8abf1cf2 0x2d0433a86630b2a) (w 0x1bfc27d85e700a6 0x9541848d78810b 0x1bfc042800d12da 0x13ec2f3805318ae)) (q (w 0xc244df40858e7a 0x13ec350808513ba 0x301470a40858dfe 0x2f40cb86e51a2a) (w 0x50c4a5892513ee 0x1a8438587211396 0x198c39e8c5709f6 0x25c455f41059682))) (q (q (w 0x2140828e79072e 0x14c5a085950cea 0x179c37f84fb01e2 0x2ddc4f140538b56) (w 0x2db40298775010b 0x14e3ba8779003e 0xa3c34684fb11e5 0x25d45d380f1935e)) (q (w 0x20145658dc0820b 0x1c2c39588af114a 0x5961ec87888287 0x41410cc3850285) (w 0x41c2df85e70dca 0x41650c89cd129a 0x18e45658d7d1411 0x3c4137888510be))))) (q (q (q (q (w 0x16fc2f381051422 0x41c2d58927032e 0x27345d3868d129a 0x26ba078ca1912ea) (w 0x3c4082ca130c5e 0x385459e40f19432 0x9840f882db017a 0x300a122c6d50dca)) (q (w 0x41c38582450432 0x1b9437f8b410cc6 0x1a2c39e8c571422 0x169c4e685951922) (w 0x16fc50c80f1020a 0x25342d58927032e 0x1c844bb8e7c81e3 0x28641bb80f113d2))) (q (q (w 0x179c27d8053139a 0x1dd43bc801f16da 0x36ec184861280a7 0xe6c2d38dd30b2a) (w 0x14c3ba801f010a 0x8661cf8dd281e3 0x2dfc2ca896b1922 0x25d439e85a7037e)) (q (w 0x14c07889cd1432 0x14e00f87790eea 0x12b45658d7d14b1 0x3544442865910be) (w 0x16ac49f81970b7e 0x3c64d28365151e 0x6fe476805b14b1 0x2ba4500810701e1)))) (q (q (q (w 0x2e9c4b189c70d1a 0x2a72078c9a513ca 0x271c07882458c5e 0x2fc44a868681e3) (w 0x2c946f68c870412 0x29043238a5907fa 0x1ec421385f90d36 0x16fc59f89171b8e)) (q (w 0x41c2d5893f032e 0x11c45748a010716 0x315c54989e51026 0x271c07882450e7a) (w 0x258c5b68b211436 0x3c6029801f13ca 0x286c1848053138d 0x7c4f280f11d0a))) (q (q (w 0x86411f40f180a6 0xddc39a8b7f1aa2 0x286a10cc9a50b4e 0x279410c8e851642) (w 0x7e078801f00a6 0x14e1b88abf043d 0x1154078c4d90dbd 0x31c210cc1ed03de)) (q (w 0x19d42ca8abf0bca 0x1bfc10c805303ce 0x87e2d387150e7a 0x247c0928c9f11ed) (w 0x91627d899b128a 0x14c55f867503cd 0x9144b642558e2a 0x2b7c3cb8c9304aa)))))) (q (q (q (q (q (w 0x1dfc4658319043e 0x1d241d486a10b56 0x2db42f386ff09f6 0x1a6c00f87150e52) (w 0x281c1e587d6843f 0x17940098009001e 0x39e439e86ff0432 0x26d41fe82ca848b)) (q (w 0x26fc4e18261928e 0x19144d686430c8a 0x1a2c3cf85b91356 0x18dc2ca85fd048a) (w 0x13ec31583070c8a 0x9162d387150bce 0x39f2149c2c1147d 0xc142d58237197e))) (q (q (w 0x1c542f384fb11ba 0x127c49b8892846f 0x3c6d983850742 0x39e42f280130012) (w 0x19d42d585951b02 0x13ec10c823703ce 0x1c5439e85e70dfe 0x1a9a10cc2450b4e)) (q (w 0x26ba11bc67504a2 0x19144df826184c2 0x19144d686430c56 0xc144b4837a857f) (w 0xcc411b837d057e 0x11fc2dc87150f2e 0x8de10c868b0f3e 0x2db400f82450639)))) (q (q (q (w 0x1c3c08142bf843e 0x247c47b81eb132a 0xafc4bb83a1128a 0x1c543cb824509f6) (w 0x864345879f0b72 0x8dc2d581e70cea 0x19145b6801f043e 0x19144d541eb803e)) (q (w 0x39f20f5c01f03d6 0x86638a85e709f6 0x247c092893711ed 0x2352092c4fb128a) (w 0x200c43285eb192a 0x2a40cf894715ce 0x79c12c8253076a 0x49455f839918a6))) (q (q (w 0x239210fc3a9070a 0xf3c3028a91094e 0x1afc36f80b51a9e 0x14142f586af0996) (w 0x200c5608bb110ca 0x1c4c0838ae70ffe 0xed4054819f128e 0x1bfc2fe821f0ac6)) (q (w 0x1ce41c983970e7a 0x79c12c82530cc6 0x49455f839918a6 0x16ac38a8319070a) (w 0x24dc46740b58752 0x67c2f58c951152 0x67c1da80a8833f 0xe14573880310ca))))) (q (q (q (q (w 0x94c05a8631128e 0x2afc62981e704b2 0x13ec2f2848d08fe 0xc641c281250b2a) (w 0x8641cc83a90b56 0x24dc6d9419f8bce 0x120405a41838306 0xe5c4d68691091e)) (q (w 0x3c0c18950816b 0x1e7a0c1c0130012 0x26b40c1819f016a 0x314c3928595072e) (w 0xe141cc83a9024a 0x16dc2d583190432 0x23fa05acba5062e 0x1dec509412589fe))) (q (q (w 0x1dec4b041839536 0x86400f419f929a 0x8bc11983a68433 0x27fc3bd89e8843f) (w 0x18f41308182846f 0x8dc25d83f90c4a 0xc1c18d85ab043e 0x7c05a819f0b7e)) (q (w 0x60e10c81eb16da 0x249a122c4bb07f1 0x98606582538ef6 0x42409986b7181d) (w 0x345c3bd8c908213 0x37641a48108857f 0x3024160ca19127a 0x67c2df80f7033a)))) (q (q (q (w 0x2d40c181250b56 0xb2e0f58b6d003e 0x8dc160893704a5 0x67416585ab060a) (w 0xe140c1812501ee 0x2d40cf85bf0432 0x60e0f58b6d003e 0x60c0cfcc171399)) (q (w 0x7c5b681eb016a 0x60e18b88dc816b 0xb120f5c68b1c21 0x108a10cc39f0746) (w 0xf2c36f82190c8a 0x3c1e6871508aa 0x4c39e86ff0012 0x7c2d3859503d6))) (q (q (w 0x1e5c0c14219816a 0x28420c1c39b0e2a 0x35c44d742538ef6 0x7c05a81830583) (w 0x9846ec42cb8432 0x3f440187b70266 0xc6c0928bf11c62 0x261c1c282370596)) (q (w 0x169c15f85e30f2e 0x60c0cf85ab0b2a 0x2db438a80b50432 0x304421640b5803e) (w 0x32c5b78d9e8307 0x293a10cc2b10692 0x8de5e882e90d7e 0x11c415780f10075)))))))) (q (q (q (q (q (q (w 0x22541c2868705ce 0x99c05f88051806 0x142459288550d02 0x1bfc6f68503190e) (w 0x22c07e87130e7a 0x18442fe83fd05ba 0x251a078c9bd0bf2 0x25a42dc85bf165e)) (q (w 0x98431b80f084c3 0x1c5439e869b1242 0x16ac5f883770b4e 0x190c4da897f061a) (w 0x986315899481e3 0x3c615680f11b25 0x85e10b86c3046d 0x7c05a8b6d01e1))) (q (q (w 0x7c18682c081e3 0x2d418880f1016a 0x14bc526401f803e 0x3c600f89ba816b) (w 0x1c840dd83a11cf9 0x341a0ddc5a7131a 0x8de34587211252 0x2dfa156c5cb1b6d)) (q (w 0x14cc5b242cb8bc6 0xcb62ce80f0859f 0x25641b0c39b1ba5 0x276418a890b1702) (w 0x16ac4998a7f0dca 0x7c2d385951ada 0x7c544832d0612 0x1a1c4cf8a4c86cb)))) (q (q (q (w 0x8243c4888f0c8e 0x36dc5d68a810416 0x25646e985e3070a 0x2cac3a080d5018a) (w 0x1c2c515869b0562 0x20141a484710e7a 0x229443d88af0f36 0x6ec11b8ca486e3)) (q (w 0x39c20ddc98d0dfe 0x27d41b8872b0a5e 0x1c2c27d89d90376 0x35b41878a0f0dca) (w 0x29fc2d585951266 0x3f441742378b4e 0x6ec1a480cb13ea 0x69429984fb13b2))) (q (q (w 0x90c3f141bb941e 0xec436082b713a2 0x25641c58d3117fe 0x28ac12e82cb0682) (w 0xb2e23881a51506 0x25ac15e821d05b5 0xdc05f82cb174e 0x1ee45608acb026e)) (q (w 0x229405e8819100a 0x1cac70a88af114e 0x1cf4372870b1456 0x27d407e81a50a66) (w 0x1a2c4c683771a0e 0x16544998d6d0376 0x169c11b890b0b56 0x1bfc53f8365141e))))) (q (q (q (q (w 0xde00f8a89065a 0x16540ddc5a71ad9 0xcb431d8036846f 0xb2e1cc8dc2806f) (w 0x2caa196c1a31bfd 0x14bc48243418196 0x201422443658a66 0xde2ce803686e3)) (q (w 0x32c1bdc2b11255 0xbf448589f50a66 0x242a1d2c70b062a 0x24cc5c083d3862a) (w 0x283c53f86e50b56 0x38c21ecc01f0162 0xc541d2890b069a 0x201443d867d07b2))) (q (q (w 0x2a0c39588af114a 0x1b942d589330e16 0x8dc73b89f51376 0xdc54380b1141e) (w 0x29fc54085f91512 0x14cc1e943a5803e 0x2c450789bb074a 0xe9600f8a89006e)) (q (w 0x106c29786351499 0x1e5c1c2839b12b2 0x39dc4fa83a50e3a 0xdc0588a0f046e) (w 0xe9600f89bb1512 0x26ec1d2830913b1 0x2a2401b80b1141e 0x3f410b43a5803e)))) (q (q (q (w 0x38c45fc892a842f 0x242c5c080cb01fa 0x28e44578805062a 0x1c2c54186e90562) (w 0x39dc4fa85ab1266 0x14bc73a43d3941e 0x8dc18489d907a6 0x2c450783a51376)) (q (w 0xde01b801f1512 0x1882165c6970595 0x84634a8211082e 0xf721d2cb8d11fd) (w 0x229445e891d070a 0x2cc07143d381fa 0xf76340891c87b3 0xda201cc1f1c61))) (q (q (w 0xc5c4dd40378b3a 0x27d418289ba8847 0xdc18d80f0886f 0x32c22981328893) (w 0x283a229c0fd034a 0x7c01b848d8846 0x276438a8452893f 0x11244858531006e)) (q (w 0xdc4dd8311003e 0x10dc00f85ab1266 0x293400f8037093e 0x1924078401f803e) (w 0xf2a00fc037003e 0x167400f403788aa 0x2e4a078c239003f 0x241c07e83d30b72)))))) (q (q (w 0x28e44528acb062a 0x14a4078830913aa 0x29a43508a6307fa 0x13ec3bc8a0b0eea) (w 0x27c211cc01f00ea 0x3c411c844985fa 0x7c03a87791416 0xe6c04c89548473)) (q (w 0x1a045d08c030b72 0x28e4452887b133e 0x2661fe801f00ea 0x264229c62f14c5) (w 0x8e436382fd13e2 0x29a4078830913aa 0x7c3bc87751416 0x4cc52900ea))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,16980287575),(17,8120885333),(22,604180029024783605412608123028),(27,65894242622850078675615876),(29,119860593524904),(32,999917878961578119),(34,569520426900938313425690534038),(37,9076798002144061571207),(38,8191322753158112985223),(41,9335160519309470965922),(46,21763099804354644795244548),(48,63778253305456582278062212),(53,1139534415414280360),(56,6235476926858680508481),(57,386578382675321619935310031556661039235089),(58,16979255381),(62,62871706577752443885592712),(66,131954348261428),(68,389300641935207681905832873525591345864708),(69,1491011),(70,389300641935232441916208542080267184160785),(76,9334597492383792422985),(88,131956428709953),(90,8265042131474249883735),(95,14942159953224739758086),(100,113944505508479128345944084),(109,968373436358566035),(114,954851641890349191),(115,954862087519273109),(116,8412688192242479177875),(120,16979918935),(125,8855450587906115731568),(128,129660504112334830194294803),(129,2393557092557860819271238910451737),(130,132504036884544),(132,1906764406486521671394827677384724),(133,3456776133339973017135667135255494038388785156),(134,419244493120719170420776521546877722836998),(136,99135164218202670405582853),(137,118211795476633),(146,1080969473886527512),(147,963870386419859607),(148,12952993816),(151,15827450544176243048456),(161,299616551824215101229175857174),(167,756690509506453525),(169,123157584019520),(170,262470492295739760873408970758),(171,15089819494548301324294),(178,118780688348240916122845190),(182,9076798003793396162710),(190,26296534901074886576562205),(191,287228385649131817761157406740),(193,217901628124159125295114403848),(196,9335160518762198188206),(197,67103020796430335752716433),(207,1080969475765575732),(208,711652310518341665),(213,132504641503284),(218,1013432525396541492),(219,9187491980683265704089),(221,9335061427474627412064),(223,9150485859658302169097),(228,9150287705672744869909),(239,1139523968308584512),(240,548888),(241,138550613057660),(242,9298172442926566572048),(243,139104932954300),(245,1139547611097325727),(251,1315079681447600132),(252,1315106069726666756),(257,1026919682631073957),(258,1026915284316102788),(262,163424407381511098843497807876),(263,1324114368627269638),(264,9076838540037728886919),(265,819750800968704134),(266,1035927981531660455),(267,292184982358223630204502589465),(268,2352999700989981488929754174398486),(269,127008492904655),(271,864796144030818462),(273,136352394838070),(274,1121518367436087446),(277,9335137981519319343266),(278,1806001728584532012),(282,108211478892374874439213063),(283,1139533865322922080),(286,13208400238163494690863),(287,102266259734690),(290,5132066196407398493607060273725596),(292,307041168638452088749129244700),(294,13134604253569890099245),(297,1026926275740860513),(298,9335174030108353093794),(303,13208400238163695902767),(304,136905372229734),(306,11437512780695877312527),(308,11363739315200122454036),(310,126941269622481847775969294),(313,762659319474357768217977626628),(316,131957436235919),(326,837766848812695697),(328,72844901930781155439952032),(329,9335151503865019850935),(342,1126032413497762011),(348,8264843990133075779605),(351,8855419053362740985953),(352,131954281611361),(353,1139537712271302818),(354,837769598330101906),(357,123708951240879),(358,1387141674136010772),(359,299617157098777113398815694868),(362,2352908082848419961259257281806348),(363,136905640345652),(364,84628054238688839737745430),(367,6715425574331791884309),(369,1396149973036613654),(373,74962256266691065784033400),(374,626472017819351274785336475807),(380,9187564039927510933664),(405,10478016374284734406676),(406,84628054328759732505067537),(407,130870721258093759498174490),(409,1130533811484336284),(411,981889732597473426),(415,62871780364728738858016904),(416,93091752492638501932867609),(419,1117016416471720056),(422,262462633466178954350228127773),(428,1400686010471735349),(429,307041168638452088749129302044),(430,8855247886883912065045),(431,869298643609600157),(432,132505044263071),(433,6678505075586893078685),(434,900803496478711895),(435,1139514621251829917),(440,15975740603193746694169),(443,139104395632813),(444,1126035160665809055),(445,36574359871293684237901844),(447,1135012671898681500),(449,1008911878036791392),(456,9335151512112766394530),(464,105015642783906),(466,1080969473886724120),(469,73753182891143743202107565),(470,11363577191111229612061),(478,4990042282019735149658621567631494),(480,11363649248705133256724),(481,32039670540121858879045636),(482,8892402629996657107120),(483,887298196832829572),(484,896305396087570564),(485,950348591616016516),(486,124804368744580),(489,933473888804590982977965973529),(492,6641530511650326749316),(493,869291495843684413),(494,124830408882796841423912982),(496,13134604254669603110948),(501,1031444175731146949),(503,954875284611965060),(504,1026932878649892996),(505,1026937276696404100),(506,1026937276964839556),(508,9335174029560946065580),(513,2352974934330993486388430870093844),(515,12027664488512367419431),(516,123155570753600),(517,54504960145278708789063705730763751449),(520,8191327264457543311495),(522,74357129229057803783684231),(524,69823657410009289765077124),(525,36573253062146761549062175),(526,1035941177416278150),(527,1035945575462789254),(529,136904231624800),(530,74357830236848453269577885),(531,84628054391829918900232212),(533,11364045576467592421401),(539,136904230830134),(541,725163659088871452),(542,103366958029716727928602697),(543,292180448775620523464566497305),(544,15053020595190753755202),(546,923326993851793540),(548,954869235216711734),(549,932334193106534532),(551,28317776302989068642130713966038496449290116964356),(552,986377388634980484),(553,1085484069771067476),(554,119860593524899),(557,15385039469420347007053),(561,126035128835749417312296977),(564,725166955476254736),(571,13208400238163494838351),(573,131952670613569),(578,59485468122353541335731024260529340465),(582,136904230830144),(588,123314603042287727034376258),(590,136352394838068),(596,307041168638461097597651427356),(605,7084410015749225414812),(611,84628054247696588479823891),(612,131952670613601),(618,103367511432038939214929939),(625,734172511369601045),(628,1531272257522401300),(632,1842030525603495980),(641,12617996333166656798742),(644,232759326963731751916120752148),(645,9076798003793396162695),(650,999917878962077846),(653,1013428127551529110),(666,12544240887016878317588),(695,977347096280104984),(701,1950122964242849814),(703,84628054328779523714351121),(704,4464503908144431472665),(706,1270082716897075218),(710,309517048717031858147919454238),(727,1008928926306238620),(728,138553499222172),(756,136349710483510),(765,137455665397950),(766,15436906723),(768,6896306497859711949325325142630420),(772,136902083084342),(787,11400484168065083408392),(809,15827828880634030923796),(813,32040297616812779986280454),(814,107598678045237394344058916),(815,73752444949314404689027219),(816,130881604954204582743285789),(819,13134644785966536564809),(821,13429734148748914294828),(830,13208377720165357772847),(831,1135037413527748780),(834,13909241395077011767316),(835,1648379043718479918),(839,136902151045144),(844,1080995317645164718),(850,1108018012437749922),(852,1396180210076278806),(866,136900473200694),(871,1130507972356915350),(880,8892402629996791070865),(899,139103321907359),(914,139104932700348),(918,881501563836122166201543983108),(919,126034243319974085320417305),(924,1139536612759691426),(925,76473782570673567390245026),(927,76473634987712128990462130),(928,11437373174605322534943),(931,74357940935341590908985522),(934,139104194404535),(936,1013428127148458119),(945,15973728446),(946,9298185943824139460677),(962,1751936540138848260),(963,138555176222784),(964,1769950938648330244),(965,1787965337157812228),(966,12544308436063486369812),(968,1823994134176776196),(969,1842008532686258180),(970,959366236768223379),(971,139104731390142),(972,3514653),(973,3547445),(974,15237542059880044871702),(975,139104932970718),(978,93696104699460626340372505),(979,3481873),(980,9335052399374651277364),(981,1751958533056086060),(982,31133566493744192247373846),(983,67963718123630520544414784668303507460),(987,3514649),(988,3547417),(991,3416349),(993,10268180532),(994,3547421),(995,3514655),(996,3547423),(997,1135044006637436982),(999,12953346072),(1000,10810269458237556883522),(1004,3350823),(1005,126035017979635242799349786),(1006,307042983687519092713074475052),(1007,1783483730447679532),(1008,14499618272979467206722),(1009,1819512527466643500),(1010,2352977417767780888542386730508308),(1011,139103322095784),(1017,2531609),(1018,3449141),(1021,1026930671908069381),(1022,62870636653085369849487502),(1026,3547447),(1027,232759326963799324054486687775),(1028,103366404595866019574505497),(1029,1080947481842229272),(1030,136902151045174),(1032,869283249305419806),(1033,9335169511116435325048),(1036,3547457),(1037,3187055),(1038,15237542093418975084594),(1039,139103724880079),(1043,1040455223679312073),(1045,3481929),(1046,3514697),(1048,126035018231867610875183154),(1050,51177428023221085793878941840464576518),(1051,3219821),(1052,80273342496875),(1053,92368775725188),(1054,1026900988382969956),(1055,1139545961830031567),(1057,2810165),(1058,940872212773703596302479622164),(1060,3514709),(1065,287234733838021522801342169161),(1067,1013416030306050078),(1069,900800198816596040),(1070,6715317451105015078933),(1074,3514721),(1075,954843394345042004),(1077,864771401797632064),(1078,1134987379439861884),(1080,15385071001764765540420),(1081,3121509),(1082,3481957),(1083,1085494516742758562),(1084,30528992813381748808515604),(1085,3383655),(1087,3449191),(1088,3481959),(1089,8892344075504450134176),(1091,1040453574143418569),(1092,1080944183911415920),(1093,132506655113406),(1094,963850593599782998),(1097,819735405523927094),(1100,3481969),(1101,1035908187637710950),(1102,124826092412252981700476978),(1103,684627416702812184),(1104,1008886589873487968),(1105,810728206269186100),(1112,657604719426961424),(1114,9150539889658148102169),(1115,1134992872366907445),(1116,3416445),(1117,419247152002633912475140212974032112369668),(1118,113944505517487427246546969),(1122,1117012568181407864),(1129,9335137990865302495394),(1134,139102516789416),(1140,84121029124148),(1146,15385147562958430838861),(1152,9335133491666339160270),(1153,123710025072775),(1161,1080930435384918046),(1166,124825649622825824359596054),(1173,36574359871293684103659540),(1179,217903743338447538825424248857),(1185,1032478869355378396349382189109),(1191,8523409190731657158863),(1192,711649014467035166),(1203,9335061420876953264224),(1212,8892344075504449749137),(1214,14027448510),(1217,12618036865012607426579),(1219,139103120580767),(1221,120410953269398),(1223,8892344075504449691793),(1225,287233222164179615407499583508),(1227,886453928529969478109955014679),(1230,963886881912594521),(1231,13208364209366677250121),(1233,123708883837075),(1235,1026940575633997924),(1241,125358553636981),(1255,1139534415212847287),(1264,1013429776953188485),(1269,1648379043718479911),(1270,8486403092793753395252),(1278,130856783372447),(1283,76473634888614243275817118),(1291,1085494518890291359),(1295,1013428677374107793),(1296,810733703222796349),(1298,138553766912117),(1300,125356406153333),(1302,9335137987016877424799),(1303,999917329071923353),(1304,12544240880419002884121),(1305,810733705034899477),(1306,26599504284276740992450580),(1308,1693419986250817589),(1309,26599504284276740992434184),(1310,76473560916982665657426068),(1311,9335151503865019818162),(1313,1116972980930379896),(1315,139104731513022),(1322,9335128984760793956380),(1331,46690918414464883328204257694746591252),(1339,7084207323526202368121),(1346,8892344075503443116185),(1351,1085469776657326242),(1356,84628054391823321830498329),(1361,139103120662711),(1363,9335079444064575684662),(1369,954873080286290009),(1371,8486204891529061244949),(1372,1008923978503233625),(1374,981897982156275784),(1375,106115691282594),(1376,3416421),(1377,232759326963731751916120752136),(1378,12618009843414641926169),(1379,11363577188362450542617),(1380,972895731106570438),(1381,3383639),(1382,3383607),(1383,217896187293743957622208512008),(1384,2393542229418190921537392270819348),(1385,2393542236369772647757286555721750),(1386,30830043577577798159638532),(1387,217901628124150118095859662856),(1388,14647012062339038109700),(1389,15973728467),(1390,2454463750953219146077129368920089),(1392,2821358725909590797099172865834028298699743252),(1394,11437512784544503603222),(1395,11437373172956055117855),(1397,999917878962176150),(1398,1135006070264832052),(1399,215427259202862901175739891743),(1400,93091568025196665124397081),(1401,11363568183911840456729),(1402,10268639296),(1404,134702322122872),(1405,9297884160865784561694),(1406,9076883573832630419615),(1407,13208400242012121243718),(1409,136901278507060),(1410,98966315139124),(1411,9150310206077084893214),(1412,11400380605617169367072),(1413,8053587992),(1414,16711360576),(1417,106389051217824415410814993),(1418,977373488384573524),(1419,103669669072943054303297556),(1420,8412417914134711410709),(1421,1080987064260624449),(1422,1008872294074548296),(1423,65288635762643739615854622),(1425,1126036810940031135),(1427,84628054292730935486103572),(1428,3088693),(1429,11363739317949035880468),(1430,3416405),(1431,75566940609488156049555615),(1433,10268180534),(1435,4295409688),(1436,2793757),(1437,2352969988615760613352108355387404),(1439,10268639284),(1440,139104597409980),(1441,11363577185613537116185),(1443,103366958002694580072947734),(1444,255046176679795867854066466838),(1445,10367601624420723245078),(1446,869296994543542434),(1449,954869236693827668),(1450,139104060145843),(1451,262470492037476332793191841836),(1452,7933005284632488460420),(1453,1080973870121099336),(1454,117658012532788),(1455,9335065910179439222805),(1459,3416373),(1460,10268532790),(1463,10367592619970448998420),(1464,2793781),(1465,84628054328757533280468999),(1466,2924885),(1468,9298023808193663434908),(1469,6641553030194527731764),(1470,7895931627206777421888),(1471,132506050748575),(1472,36574286079809939870818329),(1473,1117016417612955768),(1474,11437512784544503373843),(1475,102762974708232081482604564),(1476,1013428677374107801),(1477,123155570950240),(1479,137453853221047),(1480,135256373706942),(1482,3121461),(1483,74357239914028594649227462),(1484,136903560208470),(1485,954855486489567305),(1486,7859209291242790887558),(1487,11363716812595618291732),(1488,139104731644126),(1489,10330901843836389236756),(1490,136902151143476),(1491,1139514621721690274),(1492,11363716799950899028004),(1493,2793801),(1494,11437512784544503603238),(1495,13134604257418382303300),(1497,1139547060267761784),(1498,12544182333624451244061),(1499,8412616123095850721344),(1500,136901411995702),(1501,960734561463297070718536327172),(1502,136903560536150),(1503,136903559659584),(1504,106114214813750),(1505,1080962875004821556),(1506,138554572800097),(1507,12544308436063620866068),(1508,131952670646369),(1510,9261274453928635383966),(1511,138000387637410),(1512,217903744076384856869003640854),(1513,232759326963731764562383650841),(1514,12544240882069076066377),(1515,810733700538114069),(1516,8191196629828961018006),(1517,74357940935341591244529842),(1518,8412616116498780954676),(1519,139102650876063),(1520,8412616117598292582454),(1521,11437373174605322436639),(1522,99135643847065983477424198),(1523,138555176689788),(1524,11363577184513824161817),(1525,2695449),(1526,1878049428829929492),(1527,756683907134595081),(1528,864776896871931929),(1529,6641476425017444212745),(1530,1013428677307343008),(1531,12282175552),(1533,287228688618555550912372457492),(1534,10367592635365759533076),(1536,12544348968460132958228),(1537,139104731644094),(1538,819741999438700567),(1539,12953493667),(1540,105564391481441),(1541,963875880957648982),(1542,103367511405016790554009622),(1545,9297978755151536250903),(1546,138555176706172),(1548,65289853509024612403519621),(1550,7896161325634938413108),(1552,9002984003701568995476),(1554,102763306745121808962527257),(1555,2150128559605231334346751075393563),(1556,72846599044746734728413324),(1557,138554572218465),(1558,9076811514592278274246),(1559,1126023616330735799),(1560,292188911588502819581324345364),(1561,9150233644881338966041),(1562,1126035161873891487),(1563,11437373174605322559519),(1564,102762421305909871135760404),(1565,1785050137593111554417577196421128),(1566,9335092954871377789040),(1567,35062649189963331958652948),(1568,8302007728900270194847),(1569,72845344589573134576918664),(1570,8892344072205848141984),(1571,1121512862964678728),(1572,139103120842942),(1573,42041886236365784276101195128734408726),(1574,1135043453593198689),(1576,117659958976631),(1577,1139516821281816738),(1578,9076811516241478590614),(1579,1139548160853319868),(1580,8855401035659521876039),(1581,99136086568917154631196689),(1582,1013428677844189334),(1583,9076797979051431313567),(1584,1013428677844287638),(1585,72846082459336082153635976),(1586,13208413748962578186278),(1587,13208332683068834390054),(1588,9076883582630132850850),(1589,1117002664724062233),(1590,75264118773201901591314632),(1591,9335052405979573805214),(1592,9076883573833838461090),(1593,138554572218433),(1594,9261364533069014925476),(1595,4949472509843348838667799039115412),(1596,139104597016685),(1597,106115690315806),(1598,84628054382804577703632915),(1599,131957302001836),(1600,9150589481488167305336),(1601,9335169512215812751480),(1602,2352977417162469306897847113949204),(1603,272377942098623962375451623446),(1604,139102650900639),(1605,76473708774682374568378488),(1606,972895731106570441),(1607,136353804632183),(1608,981897982156210240),(1609,126456051982423),(1611,869283249304879120),(1612,93696104730988573316341785),(1613,13134644792563942072388),(1614,9076883573834039787682),(1616,9298122900031526633561),(1617,1080973870120894529),(1618,1139544862318100653),(1619,1013428127752831126),(1620,869298093987979421),(1621,1126035161873916063),(1622,1139545961830080734),(1623,1139534414608760884),(1624,6896281739058520399835554216198148),(1625,4624924243810295344893577338691719),(1626,1004420927289032734),(1627,13208400238163494363143),(1628,76473708648551343733866568),(1629,108203214751035350655295561),(1630,13208400238163494953039),(1632,13909241365938074451976),(1633,299617157098781617547930419208),(1634,139102650818719),(1635,7932964710997578661918),(1636,1135029716073283614),(1637,13134604257418516668484),(1638,139104060186805),(1639,136905372270664),(1640,84628054391829918900232200),(1641,999917878962077719),(1642,138551350992993),(1643,76171551115762211568451614),(1644,1616858794599284824),(1645,139104597156028),(1647,72845418376549429549342860),(1648,65894390187793823386845316),(1649,8412697195593711812805),(1651,981902380337037398),(1652,13909331475868001411140),(1653,9076798001594171441302),(1654,12544308437712955416644),(1655,1139547058992291960),(1656,40546017948455235769150623125876261015),(1657,1135044006637436952),(1658,1967611631066531367341206005751816),(1659,99135643847059385736036357),(1660,106389051217824415813787680),(1662,604183655912936430039030988932),(1663,3456759802610970293228846808983953707041439748),(1664,1008928926440472734),(1665,30830043577577798159613956),(1666,9335137974922920763554),(1667,1139541559890772130),(1668,2941239),(1669,12581062299975925776413),(1670,217897093988108668594492219400),(1671,1135043461646909560),(1672,72844459150362295791755409),(1673,1013429776953188487),(1675,1080983771162443888),(1678,1080995317645164735),(1679,1117024657037074497),(1680,1135026966690889852),(1681,2150158272886700134584118252052486),(1682,1126035162947633327),(1683,105014904504479),(1684,7895918079571503816727),(1685,102763306749625409193877529),(1686,1117002665260949529),(1687,42041825433741201967518567135987351708),(1689,11437445232199360462895),(1690,93696104915636158038458375),(1691,9076653868810755031091),(1692,1765472634030112814),(1693,120411020517574),(1694,1139534415011627092),(1695,12544240882069075599365),(1696,1076486768202145926),(1697,131405062922374),(1699,8302034751047723458720),(1700,8302007724501753921695),(1701,1121518367704359071),(1702,131952670646337),(1703,9187451443338951557268),(1704,1139547059462455416),(1705,860289795288826018),(1706,138549740314689),(1707,41210956487186993070161266809295339672),(1708,623994626362140554120622637228),(1709,14020088509751603388476),(1710,9224480044422323036294),(1711,99135643847065983007637512),(1712,138549740380257),(1713,74357129233564152391721113),(1714,131957435981998),(1715,136350717157473),(1716,108203214796074095909396553),(1717,12544321962255732875284),(1718,1008926177124515936),(1719,138549740314721),(1720,131952670416961),(1721,138549740183617),(1722,9076770979996407218326),(1723,1121515618656649288),(1727,307042983687519092713074475045),(1729,1139534415010627612),(1730,1008926177527193756),(1731,139104932839614),(1732,138549740380273),(1733,12544240882069075992596),(1734,17614360195764928077432756408097587204),(1735,8892344075504382976160),(1736,262470492037476332790507159556),(1738,3088695),(1739,7121298999746992775313),(1740,3579051193653321211926),(1741,1121509570268962950),(1742,84628054238689389493559318),(1744,981901280825409620),(1745,139103321096220),(1746,287228688618555566307414523933),(1747,132506050871471),(1748,9335065933272807506022),(1749,32038895686789422534418462),(1750,1013416031648350367),(1751,2352977417162469306897297223917588),(1752,12953493528),(1753,981897982155882520),(1754,9335065931073784578072),(1755,137455128600798),(1756,1693419988264353845),(1757,981897982156111924),(1758,1400686012485501016),(1759,1535794001306615896),(1761,130856984895678),(1762,132506252337342),(1764,69218973103236599478550661),(1765,8892402629995650343087),(1766,8302007728900203421856),(1767,93091568137790504300855325),(1768,130856984756383),(1769,132505044238495),(1770,9335178535360133603501),(1771,139103590424749),(1772,9335133426783810166805),(1773,1013428126947401881),(1774,11363716799951167463444),(1775,8302034751047723122833),(1776,93698872323617310477033496),(1777,9076770979996205965462),(1778,999917878961954963),(1779,26297272838392929216364569),(1780,1139545960554815687),(1781,93696104730988573517668377),(1783,9002984002601856114836),(1784,1040450275608510671),(1785,13208945181965079560262),(1786,84628054130599149541924872),(1787,1121518367436087431),(1788,93091900179186579986096153),(1789,102265185853586),(1790,2941237),(1791,84628054328761381772509201),(1792,9224480054319941140686),(1793,9224493565118823252174),(1794,6641476413471297085465),(1795,11363757332347545362452),(1796,4665444488107986224187216522969223),(1797,135255903985886),(1798,1130525566757953671),(1799,84628054328779523714367505),(1801,1085491219684466848),(1802,299617157098781617547930419220),(1803,99136086568917154765348871),(1804,74961702828338958436638872),(1805,711654505246302225),(1806,954873083440341017),(1807,1117009261793714201),(1808,9335034403127614144564),(1809,7822122094977765023765),(1810,954848886466486293),(1811,1067459227310989472),(1812,1139527817538994228),(1813,11363577191111095369757),(1814,138551350993009),(1816,11437373172956055117849),(1817,1080962875005018164),(1819,139103322169534),(1820,8265123243004034752625),(1821,84628054139606348796665864),(1822,139104396042430),(1823,12751593567),(1824,84628054247696588882518036),(1826,900825486174462024),(1827,15385107023414757572676),(1828,74962293160180313788874872),(1829,137455665529022),(1831,824257699197222964),(1832,1032478869355459468289835941907),(1834,1135006070264963124),(1835,138549404835953),(1836,756690507694350397),(1837,102761941677043808547020837),(1838,137454054465695),(1839,8264952076524132671509),(1841,124825391300854247923982358),(1843,59485346390753485567765724349962698756),(1844,1126035161672704199),(1845,126033652970117782307250201),(1846,84931097575543061594292246),(1847,1035941177416278159),(1849,136905304703000),(1851,139102114029751),(1853,11363649242107862032389),(1856,131954348597360),(1858,136355548766273),(1859,131954348261430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x297c04c864514d5 0x1d400f8a4914c2 0xc5c505423981e2 0x3c411c8a690ef6) (w 0x292452f809914d6 0x26603a801f14c2 0x8e625785d50bed 0xe144aa81070285)) (q (w 0x127e2e9881e8287 0x11dc26a81650851 0x8d413386871976 0xff42fc899f18ce) (w 0x2b2c43d882d08a6 0x28e440d88a5115a 0x1e044ea88c9118e 0x288c3a483a90612))) (q (q (w 0x1a6c3858075003e 0x12bc33a86a682cb 0xe7c69e8a8f047e 0x26142eb8b7f0ec6) (w 0xe7e3618b46846b 0x2554229c1070e82 0x1d44cf8681046a 0x16e40a144a7803e)) (q (w 0x1a246db8e3d046a 0x2b2c43d84a714c6 0x1cac45788a5100a 0x1d439e81651416) (w 0x50e38585e7003e 0x172c35384b91b41 0x341c5d086750536 0x229443d899f0d02)))) (q (q (q (w 0x18bc41f8a630e56 0x27c438589850e42 0x50e00f80750286 0x26740a186110c95) (w 0x29244d980f109f6 0x7c04c8a6b14c2 0x127c69e414380ea 0x50c11aca6302cb)) (q (w 0x50e00f80750132 0x1d41c589371b45 0x38c4684899e894f 0x30d43cf83850d02) (w 0x1cf425389550bae 0x7c03a8a630e2a 0x1ec41ee879e8967 0x1c3c0818a990b72))) (q (q (w 0x1c1c4aa8da301ee 0x298c1fe84b313e2 0x59400f807514c2 0xc5c505831b120e) (w 0x241a081c075003e 0x7c08185310636 0xc444ea410380ea 0x3c403a801f0206)) (q (w 0x7c52480990286 0x18ec534409980ea 0x29aa0a1c7750207 0x297c07881430c7e) (w 0x50e04c801f00ea 0xf4c56585b90a05 0x11241e9c0fd114a 0x241c18489d51b72))))) (q (q (q (q (w 0x59453183fd062a 0x3c40a180751492 0x7c27d899d0e16 0x282c3bb810282cb) (w 0x26400f807502ca 0x1fc4579409981e2 0x1694340892f123a 0x25542eb879f1896)) (q (w 0x282c07e83fd094e 0xc6c4838531062e 0xc444ea830513e2 0x2645358a4901e2) (w 0x40e00f80750286 0x298c57080cb1b05 0x241c29883170206 0x275418289f10636))) (q (q (w 0x3c404c8a6b0622 0x7c03a8a490286 0x1dd43238a688133 0x3c452f809914d6) (w 0x3c418b8075003e 0x1dec6238a6a8207 0x297c0818a0b0ef2 0x2642108075003e)) (q (w 0x3c432380988207 0x2e041a68b2a8287 0x38c433e8da30196 0x1e6c40285f914ca) (w 0x36e4452887b115e 0x282c18a89070a66 0x7c08180f10eee 0x282c224870b00ea)))) (q (q (q (w 0x1d400f80f10eee 0xd3618480f082cb 0xd344ea81650469 0x50c53487771416) (w 0x26cc03a8a610206 0x19245354103803e 0x26400f80750206 0x264078864101e2)) (q (w 0x2661c28e3e803f 0x8fa05ac52b0169 0x267c54b40f1852a 0x99c69c41038caa) (w 0x40c4cf8c670fc2 0x50e1fe83d28207 0x27ea0b2c0fd1b39 0x26ba11ac95f130e))) (q (q (w 0x27b41e9429590ae 0xf760658e14869b 0x112625684b70011 0x399a253c05919ed) (w 0x186a256c3fd1306 0xb8643d891d05c2 0x4da07dc5d301f5 0x25d2259c0f70322)) (q (w 0x21ec25644b78612 0x154428944ad9596 0x273c55444c38b9e 0x13563ba87691506) (w 0x1c9c61786d90985 0x29d426a8aa089ef 0x18bc4e044d593f6 0x285226aca9709aa)))))) (q (q (q (q (q (w 0x32b455444fd8ef2 0x173c3bb876d1542 0x135450a84fd1506 0x2a5c4fd8a750e4e) (w 0x13f618289c089ab 0x135626a8aa513f6 0x151427fc4fd1549 0x158c5b489108ac7)) (q (w 0x2e44678456393f6 0x1034178883907ce 0x135c62a84c30822 0x14fc2a38a6514a6) (w 0x173c6f287271336 0x2da448884ff0a3e 0x27ec53a85631506 0x13fe17e89c08823))) (q (q (w 0x13f45528779142a 0x2441c44fd93f6 0x37940b685a1001e 0x8322b1c5cf0e4e) (w 0x21ec09c861700b2 0x229407980ed0f72 0x294c6dc8e15115e 0x299406985630aa2)) (q (w 0x20fc0cd82f118aa 0x2aa455082351892 0x1c243b687770dd2 0xc1417b8aa513be) (w 0x195c32a82291382 0x28542e78727146e 0x8364fd891109fe 0x8a626b85490a25)))) (q (q (q (w 0x29d427e820d1505 0x8365b4841109aa 0x144a11accc10e55 0x5dc09944118d96) (w 0x2e7c275417782e6 0x14e4069813289ab 0x1de230807689fb 0x140222fc45f0cd5)) (q (w 0x118623b84750d7e 0xb4427fcb950e9d 0x14061ab86ef01ae 0x29e22b1c6ed1b49) (w 0x38522b2ca0d0eee 0x12c20e456781ea 0x14fc29d89048aef 0x16ee5cc8a7a8b6f))) (q (q (w 0x16f64f982fd1371 0x179638680f507b9 0x1b7a306c71f1955 0x275a309c1ed03de) (w 0x26e2325c9d500ea 0x172c5c74655803e 0x196600f89888caf 0x26da335c40d0a25)) (q (w 0x1a1e17e866d8b3a 0x1a5629f8e1f14b1 0x1a5230ec61d0bf9 0xf54665469589ca) (w 0x1b4602d82348d43 0x29c2369c4870d4d 0x1d44dc47079462 0x1a1e17e86870e6b))))) (q (q (q (q (w 0x19ae2e685510cd5 0x26d2343c9cf0d0d 0xbd44d5474197de 0x15446e6475585fa) (w 0x1cd639a89b68eff 0x1e3e67380751b41 0x2e823ebcd951759 0x3c20e480f8e3e)) (q (w 0x329434c481b88fa 0xe641d984810d96 0x31244078513157e 0x7542fb881b0e3e) (w 0x207e2c885a10aaa 0x207e40f85cd0fcd 0x1f9e40f849f0fcd 0x7542fb85cd0075))) (q (q (w 0x207e2c885a10aaa 0x1f9c22a8481101d 0x207c2c885a10bda 0x1f9e2e68dde8bdb) (w 0x17b2208c6c70821 0x1c7c26145ed862a 0x168418a803a8987 0x7542f6877f0b22)) (q (w 0x1b9c37489d48bdb 0x209629f8e14903f 0x1caa414c53f0469 0x2e8c28d482f8a7e) (w 0xc09148338efe 0xd061ab83409073 0x1c4c1058405042d 0x21362a288b4880b)))) (q (q (q (w 0x4cc09c80331961 0x741e148579a7e 0x4e427484eb0066 0x1b7428948638266) (w 0xf2c28946d58daa 0x14ec6af46dd8792 0x223e18b883a910b 0x29a2448c31b1075)) (q (w 0x15f408148958ef6 0x2b2c43d8667168e 0x1ecc3d884751582 0x14c456181370306) (w 0x11d61fe85f90c22 0x2d1a201c2b10805 0x1ec45b38acb15e6 0x14c40658b270f66))) (q (q (w 0x17742ec8dba8afb 0x22ce00f89d69153 0x26a245ac59308a9 0x4444848cb8ee2) (w 0x20ea448c00d000e 0x224447b48d98c7e 0x1bfc3094891934a 0x15542fb48e589ae)) (q (w 0x22d62d188b491cf 0x7c479c76d1351 0x2392494c989123f 0x1c53b48e58e7a) (w 0x203a49bc011001a 0x1de44c649398b9e 0x4448f886a9277 0x247e448800d000e))))))) (q (q (q (q (q (q (w 0x10a623b83fb0851 0x26a44a5c71f11c9 0x1cf462b496b8eda 0x1bf4337860e92df) (w 0x26320f7c1ef03d2 0x1db43bc89a90b42 0x31c06c810a92e7 0x25cc43540c78562)) (q (w 0x224400680070022 0x164441f84548217 0x26a44c688890e3e 0x443b687790eee) (w 0x2234085800d000e 0x444358891123e 0x186a085c00d000e 0x186e388820b0802))) (q (q (w 0x395a448c4d109d5 0x1472472c71f11ca 0x1b64345891f883a 0x25ce38f87610ec6) (w 0x11524bbc47d0839 0x17dc2c7859b0956 0x172c2cd845492f7 0x25ee0ea897b0ba6)) (q (w 0x239a3e7c7cf0215 0xc4441d48e78b9e 0x266618b896892ff 0x1dd44d2877b12ea) (w 0x26ce4a586589337 0x34c2718a3d12d9 0x4ac0f481ed017a 0x185c203861483d3)))) (q (q (q (w 0x7a4380896c880f 0x210c40441e981a6 0x270e2e78c549087 0x25dc4e8c1c71881) (w 0x27ee28b85130246 0x444cc88cb10d5 0xfe2465c00d000e 0x8c434d85a506fa)) (q (w 0x266c4c689990476 0x4400388d91196 0x1c008897f001a 0x1ddc52148cb801a) (w 0x4400688cb12ff 0x12dc41d4999800e 0x3400880071332 0x20ee00f8e56896f))) (q (q (w 0x26662cd858f08a9 0x34465883b1485 0x326241dc011000e 0x288e1588a391b2a) (w 0xe144a8853f0e1a 0x38dc644889f1126 0x263472b85ed139e 0x228c4658a431336)) (q (w 0x1c41d888d096e 0x21aa25bc00d0022 0x290c4c284b70eee 0x3400880071196) (w 0x290c41d888d11ca 0x3400880071196 0x121c1cb8762896f 0x173c38f841d13f6))))) (q (q (q (q (w 0x1c642a985129077 0xafe15f8d6c9147 0xf242e788a312fd 0xea415f84b70796) (w 0x12dc22884450896 0x1c0451f42bf8d36 0x3443c842bb8576 0x15346a740c38186)) (q (w 0x23960ce84fc9197 0x111422585cf1c71 0x21b24bfc4b708a2 0x1cc428c499b8ede) (w 0xe4c3b085e10246 0x1c7c1868301058a 0xf2c1e483cd0dbe 0x114422582bf1922))) (q (q (w 0x4ac38f84b7088a 0x273c39e899a939f 0x273c37b899a939f 0x273e2e788a29337) (w 0x35b44cd83191b65 0x32441e583c9139e 0x1114228844b057e 0x25fc521499b896e)) (q (w 0x2a8c091497f9336 0x21b42aa89fb9912 0x14743ba87691ada 0x266c521897f0a26) (w 0x114415f8c910e3e 0xf2c222844b0792 0x223c648497f896e 0x21b43b488c50ee2)))) (q (q (q (w 0x112c4bf8ce7003e 0x223e25b8451088a 0x12a4bfc5cd0095 0x1aec283499b8b92) (w 0x7c55846b38d66 0x28f600f8d0e946f 0x1aec35c86ab10a5 0x38ac06b8b868d57)) (q (w 0x1e2235ccb2d16ce 0x21fc13648538182 0x24447426d8c2e 0x344c00986179a2e) (w 0x210c563487f896a 0x158a421c527099a 0x1974273456386ae 0x19763788b2d1582))) (q (q (w 0x16402a870f0959 0xb601684f8895b 0x73405684830149 0x82c5a58136947f) (w 0x135c4654a4f80aa 0x163c2cd881a9197 0x122c28a4a778bee 0x104c5cb448b890e)) (q (w 0x151c6dc4a8f8e46 0x197e382865e952f 0x2de05980b702dd 0x2aae06583570599) (w 0x5b232fc4db0cbd 0x19844304ab58b92 0x187c62e466190d2 0x173c3b0875d05e2)))))) (q (q (q (q (q (w 0x350c17887629577 0x1b647068c61139e 0x154c38d86311576 0xc144d5471b8b9e) (w 0x2b7e66c8afe9577 0x16ce221844d0b65 0x2b86670840d0011 0x161c23f84651b75)) (q (w 0x2b8e2c78dba88ff 0x278a574c63f1355 0x382c3104af78ee2 0x1e7c2ee8dba9603) (w 0x1c945a0869f0b2a 0x16ac10f84bb048a 0x279c16b83070226 0x464162411395d2))) (q (q (w 0x36ec19a821f1bc6 0x169c2ca86df048a 0x191431985fd0b56 0x1cf438a82d7063a) (w 0x2ba426b854d13ce 0x187428c41138226 0xbbe17782f10dbe 0x323456484130c9d)) (q (w 0xecc39285951b76 0xbbc089831704aa 0x1cf438a82d712da 0x2ba426b854d13ce) (w 0x1e5c2ec8e208227 0x279c38a81131b0e 0x272a089c9e71166 0x6042fb42559576)))) (q (q (q (w 0x1204245821f05af 0x19142d28901048a 0x24e455d831d0c66 0x192c2a98b030b9e) (w 0x91657489e70226 0x9144ec8645033d 0x67a122cba51356 0x3d412a419f8d1a)) (q (w 0x2ba44ed83d51b32 0x38dc4ec8bdf1292 0x27544f3864b048a 0x18c40c442558226) (w 0x23ea177c7150c86 0x1c941b3892304aa 0x274c4b68d871152 0x44c325824505de))) (q (q (w 0x67c3948b3f13ce 0x300c71b89d9174a 0x1c54089864b048a 0x46436e411393ce) (w 0x38a08cc419023a 0xf6467e419f8006 0x12bc25c8dba848b 0x228c4bb85f684ab)) (q (w 0x154c38c85cd12fe 0x248c3f38e0485df 0xece0c785a5195e 0x12ee4e687710225) (w 0x2c0c55d86450639 0x2e9425dc4bb13c6 0x38346a189ce8c3b 0x173c2a9864b8db2))))) (q (q (q (q (w 0x25fe1da85f68d3f 0x279255dc59b15c5 0x17842124ae3974a 0x1b646b2851295d3) (w 0x2c7a587c7150ec2 0x262a588c0eb01ea 0x11dc2f54b1f87ee 0x119c1d586509643)) (q (w 0x2c963ba89d88757 0x2cc669d850b0839 0x2cd602c80550f15 0x22cc240847f101d) (w 0x27643bc87c2967b 0x2d2e59e8b45995e 0x25225a7c7271ac5 0x291c6448385190a))) (q (q (w 0x1de43d489cd0e3e 0x28cc0d385371166 0x248c5a588fb0f53 0x16644ea881f13b2) (w 0x2cf46dd8e29195e 0x2d3a59ec46508fe 0x1dac4ec4b4b8ab2 0x2d4659e8aec969f)) (q (w 0x2d864f18b3d1ca9 0x11fc12a858b1b6d 0x2cf44f38b4f16c2 0x163c12a8e3296c3) (w 0x2d444ec8b3d13ce 0x38cc25f8b4e96a3 0x25da5a7cb3d13ce 0x34ec2c4c5891336)))) (q (q (q (w 0x27642f882550e3e 0x2d8459e89e70ed6 0x2b6c564499b969e 0x279c4cd8e32969f) (w 0x2d444ea499b967a 0x266e4cd89d70046 0x272c1d184271291 0x1ee458188fb1012)) (q (w 0x13ac4208acb1096 0x2cf608986ed099a 0x44c2fa82f915ed 0x279457189cd08fe) (w 0x199442242f99336 0x18ac4ed8bdd13c6 0x2cf417c89ed0c4a 0x133427588491182))) (q (q (w 0x30745108a330dda 0x163c2c9876113aa 0x2734089847f0b16 0x276438a8b0315c6) (w 0x230627d899b13ca 0x44c460825515ed 0x27944ec8ae3139a 0x11f45a742559336)) (q (w 0x10846a148c18902 0x288417c89d29443 0x162c2858d3b0eba 0x9544eb88c11b76) (w 0x11fc4ec85f10e2a 0x9564cd89e508ca 0xbe631286371c05 0x1c642a684d70a25)))))))) (q (q (q (q (q (q (q (w 0x27343b9825488ff 0x266c4f28ae30226 0x44c3bb89e484ab 0x266e65b8d348b17) (w 0x18e4510c77513c5 0x2bde3a4811313ca 0x2c0e38f87390f2d 0x279239dc71f0e75)) (q (w 0x2cf63a481130eea 0x1c3407a8bd71049 0x275440f818f1292 0x1dfc4e889cb11f6) (w 0x17b42ce85a5195e 0x2bdc4ec85510d0e 0x44c4f288b304aa 0x278c3bb89cd0e92))) (q (q (w 0x1d2408989e50c72 0x162e3a4858a95ef 0x24025a8c4c1143d 0x19c0304b618b9e) (w 0x3d45af882480c3 0x95438689d11292 0x17b44e588fb0766 0x2cf44ec85510d0e)) (q (w 0x28a445984d713aa 0x1d2408989e515ee 0x252259ec58b139a 0x274429f8a330ace) (w 0x28a42d384b513aa 0x1c342a883b315ee 0x17b447d86871396 0x1d2408989e51166)))) (q (q (q (w 0x32346dd43b38b4a 0x22cc2a885910766 0x2c9459e858b139a 0xece3a4811313ca) (w 0x27322c5ccaf13b1 0x191c4f14af78ef2 0x162a1d9c9ab0766 0x22cc4ec871f107e)) (q (w 0x16b42cc8dba8b17 0x2cf61548d96964b 0x203e34585dd101d 0x1d240898b4513c9) (w 0x2c943d48922968b 0x1d2408989e511f6 0x32bc71489d913aa 0x44c4f28b451452))) (q (q (w 0x22cc57647a98e92 0x2c964598e5495db 0x2bb25afc2550bed 0x203c5a24aed89f6) (w 0x3441e184e6968b 0x2d9638f8c9c96c7 0x1c7c5b280531949 0x1b8615486e096d3)) (q (w 0x2c125b5c5cf16bd 0x203c4f148e991d2 0x2dde7148b6d8eea 0x23a44f3859d13b2) (w 0x2cc1e448e9960a 0x2c1623f8df7044a 0x279a0cfc00b033d 0x6c46ff4b818b3a))))) (q (q (q (q (w 0x2e363a18e00970f 0x2e461cd83970245 0x23ec2a28abb13b1 0x147c26b8c8d11d2) (w 0x279c3218bc29727 0x279455d89d90766 0x147c26b8c8d1726 0x279457184ba8767)) (q (w 0x23ec1d989d30a8e 0x2e7c5da43b391d2 0x2cb4434879b01ae 0x203c69e44bb90c2) (w 0x297c534801f14ba 0x1db43bc877714da 0x2b762a28adc91d3 0xf543328baf1871))) (q (q (w 0x27225c9cac1165a 0x33c4294b9599e6 0x1186239846090a7 0x94619882511aa5) (w 0x48a239ce1f120d 0x173c2898c5d09be 0x1d0409a4b978e3e 0x242406589308e83)) (q (w 0xcb446b4b9993ae 0x40a46bc0cb13a6 0x13843a341038c22 0x1d1e447888889c3) (w 0x1cfa444c4b71341 0x151c525473f89ba 0x223e6358a7b06ca 0x28625cfca3d14f5)))) (q (q (q (w 0x29ea5d1ce2d18e6 0x2e8c68745658aca 0x241c03a89089747 0x24c25880a6974b) (w 0x183e233860e9763 0x29ea5e1c4cd0ac5 0xea5e5ca6b00ea 0x1f9a5fcc58f0b36)) (q (w 0x32c6fa4bff83ae 0x2e44630898c981f 0x135c3e7812b0a8a 0x2e4628f800d0022) (w 0x2e444c2853f0f9d 0x2b94603896c9723 0x22944174c0781ea 0x1b9c3e78c07159a))) (q (q (w 0x1c341cd8945070a 0x301a608c39712e2 0x1b8c3868c079b7a 0x268260bc94b1352) (w 0x301a60dc4b70c5a 0x262400f89a90dc6 0x2d4c3e7870d182e 0x25c41cd8945070a)) (q (w 0x2afc6088397157e 0x26344bd889e928b 0x14ac2998b5310b6 0x2e444c485250a5e) (w 0x1c00689450a3e 0x2662292cabf0022 0x22344c284d7191a 0x1514299853f131a)))))) (q (q (q (q (q (w 0x3400380110a3e 0x25d44b589288a57 0x1a2c2068b4e9253 0x26842e78551116a) (w 0x132c27548b5896e 0x1e3449546138c26 0x20bc4538b2d0a56 0x306c4ca87090dce)) (q (w 0x5445a893a8f1b 0x1c044b6878d0692 0x20bc4538b2d0c26 0x1cf40f4888d0e3e) (w 0x1b9c49b89a900ea 0x1c242958929130a 0x1c0088c1b132a 0x14ae0858975001a))) (q (q (w 0x184c37e8d8b1321 0x7a437389810a8e 0x26342e78db68c27 0x20bc3848779132a) (w 0x229c37384b71342 0x252c4c28613165a 0x1cf400f888d0e3e 0x12de00680070022)) (q (w 0x1c2463289eb15fd 0x14ac25b88f28c27 0x270a295c10b12ea 0x134461c478d8e3e) (w 0x1f343e987850186 0x1462479c05500b2 0x2d8c2744929883a 0x163c2cd88c4926f)))) (q (q (q (w 0x98613088889277 0x34f20f7c1ef1111 0x167411b49458b3a 0x1de1278076846f) (w 0x239a447c12b111d 0x1d0c32b48e783aa 0x86e2e9821a8caf 0x1a82460c5dd1181)) (q (w 0x1b9c41746a18de2 0x4663918118905f 0x2e1a4b5c5dd169d 0x15bc65c49718a86) (w 0x118638784608adf 0xbb232ec3d50cb9 0x1c2c16742ed8e02 0x85e3878216859f))) (q (q (w 0xb821eec6e907b9 0x1b9c41442e18e22 0x209637388249053 0x1b424bdc7111335) (w 0x3e452746d18a8e 0x4361df810c9323 0x1ca1bfcd2f06fd 0x20ec20f40738326)) (q (w 0x31e0f080c68327 0x279a0f0c80b1231 0xab21dfc91901a6 0xe8463842ad8e86) (w 0x202e2d1803a883f 0x124220fc721083d 0x8bc5bc483b895e 0x17444f08118932b))))) (q (q (q (q (w 0x466413855113a2 0x266e538807514c1 0x55a4d0c5310afd 0x270e09c813701f2) (w 0x1543c98157098d 0x181a0abc9c300b2 0x46c48f44c78486 0x1b248fc7270016)) (q (w 0x28324e1c0050016 0x278650d8a0b0046 0x27ae377835715e1 0xc8e192832305cd) (w 0x1bf43378c7518ad 0x1b9c29d872a864b 0x1c7c2e7804a949f 0x2d3e18b8a0895e3))) (q (q (w 0x31025a9c79b1c55 0x7c4a04b6388ca 0x2e1e00f89c896f3 0xb741d486490639) (w 0x29b25c8c2c70256 0x2cc39783f11196 0xb9c09187ff000a 0x110c17783850302)) (q (w 0x3ac6a18d9b0ec6 0xb7463088a30096 0x154c2e787150562 0x1c4431f8a950256) (w 0x12e52d8633153e 0x3ac3d9818f0265 0x34c397853d0bee 0x380c53684810916)))) (q (q (q (w 0x12c36c84d715b6 0x1914319863f152a 0xb1c52d82dd063a 0x12e09585530b9e) (w 0x17dc075818f15a5 0x2a7c240848b0e22 0x14f432286330d32 0x29b41c28277063a)) (q (w 0x1b6426b8adb0ec2 0x173c38a82c705ba 0x2b4a059c12b0aa6 0x1d8c0c78711070a) (w 0x104c24385f7153e 0x3482177c5cf08fa 0x14f417785930b46 0x3184075804b116e))) (q (q (w 0x296c05988a30aa6 0x29b2059c5cf0752 0x12c45b80b30b3e 0x1fe2025cb910752) (w 0x12c3c340b3825e 0xbbe46085f6825f 0x164c2d181d11a42 0x25fa465c5cf0aa6)) (q (w 0x2f9c089497f9182 0x81407282da97cf 0xc19881130622 0x48c10f83a7025e) (w 0x60417883b51406 0x1d8417c891904ee 0x1b6426f8adb027a 0x11fc28a89cf0daa))))))) (q (q (q (q (q (q (w 0x173c2a987190822 0x380c32289c881cb 0x1c643ae84430c3e 0x44e22180e50b9e) (w 0x2e54097c12f17cd 0xbc1178202840b 0x39c4368763161e 0xbe17d8de505e2)) (q (w 0x280c5f38b910f0d 0x10cc2d1846d005e 0x18f42cd86430862 0x1b646308b950256) (w 0x173c0898e0d1b36 0xbe22180e50aa6 0x107438d82051405 0x3940898e0d005e))) (q (q (w 0xbe2e785530886 0x2e54501804b17cd 0x12e4658a1d182a 0x1c641128ab50b69) (w 0x2b8445140e58aa6 0x1d8c36c87430d3e 0x173c38c82f10ec2 0x39c0978a0281cf)) (q (w 0x173c4d4804b01ca 0x11942fb404b972a 0x173c025802f01cb 0x2c5c5a3402f8aa6) (w 0x15dc208404b899a 0x44e18b8a1c81cf 0x2872097cbed0ffd 0x2e5418b852700e2)))) (q (q (q (w 0x8164e482039552 0x2724017820314f9 0x15f42cf89408407 0x192452d8633153e) (w 0xc5c50e820314da 0x2e5407e831113ce 0xc14501802f14fa 0x149c213402f9392)) (q (w 0x8be2b48b508407 0x2bc5c283291061 0x1f343d58785056e 0x332c010824b0e5a) (w 0x8656085f907c2 0x2ac2057c1a707b9 0xca601782f98046 0x10ce50182fd1391))) (q (q (w 0x15de3a185db0ec1 0x1f922edcb9505f1 0x34c37a8521099a 0xca454587cb0366) (w 0x44c2ed89c905f2 0xbe2089c9c905f2 0x43c4364205840a 0x9bc15542f9822a)) (q (w 0x1a9c305867e8557 0x133c26881548653 0x31820aac4e909d6 0x14862aa810f09be) (w 0x96612c846f0cfd 0x279a237c76b15c5 0x11be571846f16ee 0x2da45a0846b1151))))) (q (q (q (q (w 0x288438f896d00a6 0x6d45af45db95c6 0x2b8c4e641b58b36 0xb9a30fc7710ed2) (w 0x1c4c5668acb181a 0x1b5625281828d3f 0x39a078c2a101e1 0x30c3f140e78d96)) (q (w 0x187e30f89e28187 0x34ea3c3c0050245 0x1f2e226862b083a 0x1f8e26b8b0519f9) (w 0x1d9a3f2c7771399 0x203c65746cf8d9e 0x162c4f347679166 0x1ddc3b6877913c6))) (q (q (w 0x275a2c5c61d13ca 0x228e1fb89ed0452 0x1b3a1d9c3b313ad 0x185430c8681040e) (w 0x162c72746198e42 0x3dc281458b9356 0x232e07588248d9f 0x27622edc6fd0bb5)) (q (w 0x273e30e89e515da 0x1dd44f38b4513c5 0x276430e89e50ed6 0x28ca4f6c9cf13ae) (w 0x67445488250b5a 0x2db44a487a901ea 0x1dac4f385db1912 0x279447d89cb0e1a)))) (q (q (q (w 0x11bc4ea858b0c3a 0x27b44e789d713b2 0x18744f289d915ee 0x11bc2b081b488df) (w 0x173c2aa8b5e836b 0x6d44ea802313ae 0x6d6237861d13ca 0x27943b6876713cd)) (q (w 0x176e4e6846f0c3a 0x124c2628bf3085d 0x2f7435086630d4e 0x279429f846f13b6) (w 0x272a249c9d30c3a 0xd364ee858b069a 0x24da3b3c059085d 0x228c1fd89d517ba))) (q (q (w 0x276c2fc866715fe 0x186c237870d13be 0x18744f2858b1396 0x207a3d4c9dd13a6) (w 0x18744f286e31702 0xecc4ea481f88de 0x18744f2853f0a66 0x19ac3dc88d68767)) (q (w 0x2aec4578e151246 0x2c440c781d103ae 0x15245b584d70e56 0x11bc38684fb0e3e) (w 0x162c4e5861d13ca 0x5ea451c4e50766 0x20ec3a7808702c6 0x229c1fb87c91172)))))) (q (q (q (q (q (w 0x1cac16788bd115e 0x1ccc1c286630322 0x1d743b186a71292 0xd842e9892318d2) (w 0x95455d859f0d16 0x11bc2ed870d12da 0xecc40f861d13ca 0x275c2c589cb01fa)) (q (w 0x207c45188b313ce 0x6ac1a640878bb6 0x275c043871d0e56 0x27942ed870d1146) (w 0x207c2c589cb0c3a 0x18ec3d440878766 0x1a043458caf13ce 0x229c5608b2d0e3e))) (q (q (w 0x1cac452887b0c8e 0x272c386881f0766 0x275c2e7862f0b16 0x26ac30e89e50046) (w 0x58e043846f13aa 0x191c0b1863b0925 0x229c4568ac1105a 0x162c4e5870d0e56)) (q (w 0x277415283b3103e 0x26ac30e89e50c5e 0x21e2ed808713aa 0x20920b1c0f51291) (w 0x3e45b9417b8322 0x6d212ac1550357 0xea404388fb16f6 0x21e23785e70bb6)))) (q (q (q (w 0x6d602d81991985 0x278c30e8b2513c9 0x11345c642cf810e 0xece043861e869b) (w 0x6444ea8a331049 0x23ec4a48a291146 0x25b42f68c890e76 0x173c2c589cb0e1a)) (q (w 0x279c39e846f059e 0x248c30e89e50766 0x18744f289e30fca 0xecc4f385a5010e) (w 0x58c47d449388de 0x11bc5b582ce82c7 0x279c64487e48bb7 0x23ec07a89490766))) (q (q (w 0x162c4e585db0aaa 0xb3c249808713c6 0xb3e30e89e508de 0x27345bd81c702c5) (w 0x11bc2f3858b1396 0x18744f282cf0eee 0x21e249808713c6 0x24520b1c4891cdd)) (q (w 0x26e2167c93d019a 0x2fd43c743b3862a 0x12262d0846f8b22 0x168454285d30f1d) (w 0x29bc2ce8591133a 0x15943b6877914fa 0x124e39483b3141a 0x17dc2c785d319cd))))) (q (q (q (q (w 0x223c28f84bf0b36 0x29742a28a6f0e52 0x162e24989090a7e 0x29e43b4859d14f9) (w 0x14fc5378a5d0b16 0x124e24989090a8a 0x1a7441084590fc1 0xeec340827d080e)) (q (w 0x101e5138a750ec6 0xe141cd8c9912ad 0x101c3638c788b17 0x1afc267858b0f2e) (w 0x226427484eb0d86 0x22ac4028b2d10f6 0x1cac45788a7114a 0x314c5398931019a))) (q (q (w 0x174c165849f0b4a 0x1084628898908e2 0x27cc2ce8a5d0dce 0x164467344078d0e) (w 0x15ac48484070b17 0x16842ce8a7908de 0x16843c7440794de 0x176e4a284e50b22)) (q (w 0x2cb449887390e0d 0x17dc45385a512fa 0x167452e8575149e 0x262448485db0ba6) (w 0x292c3438c510e52 0x124c20383b38766 0x1da453e87290aca 0x101e53c877514de)))) (q (q (q (w 0x176e539862f1371 0xecc30ec6471371 0x69442b43b3880e 0x15ac2388909019a) (w 0x1684498846f19ce 0x297453a85910b4a 0x2cb431c8a710b3a 0x1cac45788a70f72)) (q (w 0x1c242ce8a5d0dce 0x1b1c128875688df 0x20fc33187630d4e 0x1a842e9868b095e) (w 0x16442d08a5d19ce 0x1cac4538ac10b3a 0x1cf44c48a710dca 0x11be2378a4b0e12))) (q (q (w 0x12bc3b182510d4d 0x168467385d30d16 0x26243378c570b22 0x1684673461f8e7a) (w 0x29cc156849f0cdf 0xecc506861f08de 0x21a1d9c4070926 0xe34227430b8616)) (q (w 0x35c1ab80c8889f 0x26e418480871472 0x29744f9893107aa 0x339c2c786570b26) (w 0x12fc25784651496 0x17dc2b0890888df 0x339c49885d313d6 0x1a762cd858f0b3e))))))))) (q (q (q (q (q (q (q (q (w 0x339c2e983151aad 0x35c1ab8b2a8e0f 0x168c2c987068f53 0x1a7452e87a91262) (w 0xac451c88af0f36 0xc2417e808713e6 0x26e453e846f0e52 0x2834203849314e2)) (q (w 0xece1d98a7d0eda 0xecc237c63b1371 0x2b7448443b3880e 0x255c6288385062a) (w 0xac439c8a290736 0x27cc4c48d05010e 0x28e234ec9b9072e 0x2e6449547078fae))) (q (q (w 0xeec158833d06e6 0xbf4152808713e6 0x1c244dc83150612 0x29f434e8e3d14e6) (w 0x29bc3bc876b141a 0xece20384930766 0x2092203c59d14b9 0x24c40c78493819a)) (q (w 0x255c07a8c5103a2 0xecc0ea8909038e 0x1a76203868713e6 0x1f262a280f507b9) (w 0xe6c3a983c51a01 0xe4434488771b6e 0x14d21e2c73d1c7a 0x32f42f547d781ae)))) (q (q (q (w 0x21ec432885708ee 0x229445687b9165a 0x28e406988af114e 0xc2418a80871212) (w 0x63c53a85f91372 0x29bc1e28a730766 0x2ae452e870d1312 0x11bc53843c58d3a)) (q (w 0x1f2448443c5878a 0x63c1848315010e 0x16ac498870d0766 0x1654673836112ae) (w 0x1a7453783c50b4e 0x29721e2c5bd1372 0xecc0c7859d0926 0x314407a877514de))) (q (q (w 0x2424498895713e6 0x2df40e881c70d0e 0xf1453c877514de 0x6d21e2c3a90766) (w 0x1c243948a4b111e 0xc24043446f81ea 0x1b8c30e846e8613 0x2df4484876914f2)) (q (w 0x23840e389570752 0x29f43b58a6f03ae 0x176c2de83b3078a 0xf1453e876914f2) (w 0x1cf42f78db688df 0x1db42d08a7c8927 0x11bc506877914de 0x162e6e2858a8b7b))))) (q (q (q (q (w 0xac41a48b0905a1 0xa9c5ae81d88bb7 0x1b1c2d28ca51a4e 0x9442c88ce7107e) (w 0x1db453e85bd0b16 0x29bc4c487290aca 0xecc2378a0d0ef2 0x1a7606b85da8bdf)) (q (w 0x17bc155898f0641 0x27cc2f989310d3a 0x1b1c39085a5194a 0x164467385d3107e) (w 0xe14128859d14ba 0x262413e85bd0b16 0x29c437283b3031e 0x29f43bc8a6f0c3e))) (q (q (w 0x11bc2b28a0d0eda 0x164433742ab8e52 0x1de42ce8a6e8643 0x11bc506876d14fa) (w 0xf546748a4e8b17 0x1a9c525899d0cc6 0x17d4673868b0c8e 0x8ac2c58a5d0b22)) (q (w 0x187c53889891372 0xecc2498a730e12 0x29f43bc8a6f0556 0x283439485650eda) (w 0x293a115c08708de 0x1c24525899d0192 0x29f41d9849314e6 0x28343bc8a6f0eda)))) (q (q (q (w 0x8ac394846f0aca 0x29c452583d514ba 0x29f43bc8a6f0c3e 0x11bc2b28a0d0eda) (w 0xc82064ca5d0e52 0x1db453e8721107e 0x1594506877914de 0x322155c72908de)) (q (w 0x28341a480d70c3a 0x8ac394846f0aca 0x14fc21f40c989ca 0x72c0de890912ae) (w 0x29cc38480c91262 0x29f43bc8a6f0926 0x11bc2b28a0d0eda 0x101c11583b30e52))) (q (q (w 0x1de453782ab13e6 0x11bc506876d14fa 0x8ae1b680868193 0x2b3445686a90e55) (w 0xaae38687b10f6e 0xa761b4829d0775 0xdb638e87430ec1 0x175c0c385f315d5)) (q (w 0x124e00f8a4a8767 0x27122b2c5dd1901 0x814536458b862e 0xc3404345bd94fa) (w 0x3ec6a38d168bdf 0xd3230ec5a30b26 0x5dc6d5461f8bb2 0xd541748505103a)))))) (q (q (q (q (q (w 0x381c07e87131c62 0x1ee440284cd0562 0x2104565884b0f36 0x141637a80d3178e) (w 0x2c8a22fc45f09d1 0xc5c4da466f8bc2 0x27ac3f98c0e8e3b 0x26b428289b68f93)) (q (w 0xea44dc85271372 0x190c38e47e1936e 0x20ca40ec58b0fcb 0x38dc5b083850556) (w 0x207e0ce8e148557 0x1ba438682ab150e 0x29e4644896101ea 0x167453442ab803e))) (q (q (w 0xaac2a2853f150e 0x323468b42ab9bb2 0x1c7c26b861f0b36 0x14fc53c8a8714d2) (w 0x208628f85330a8a 0x130c30f859b15c1 0x135c38f8889150e 0x74430e44c39856)) (q (w 0xd5c495461d8aa2 0x2a1c30e893d1067 0x130c53480d31856 0xaac55782b10e1a) (w 0x130447544c39042 0x32c41944c18bee 0x24f2419c2b10e1a 0x8c53488330b3e)))) (q (q (q (w 0x130c53c8c2b150e 0x295c1558aaf1042 0x207a155c81d155a 0x32246ec896101ea) (w 0x1514615801f14f2 0x207455686e90e1a 0x29e42e78da88987 0x207e308801f093e)) (q (w 0x32c0c8882514d1 0x24f44b0888701d6 0x4642e7855118ba 0x1c34444840f0c3a) (w 0x63c0d184c08233 0xd043fc87b71b3a 0x103e2ae859f127a 0x29a4207859b01f5))) (q (q (w 0x29e407e85330046 0x2a1c40f8aaf0232 0x295c40e8aad0986 0x98c12440fb8556) (w 0x46617482e70646 0x2b9417482631b19 0x5b2155c2b10e1a 0x24520b6c71f0bb2)) (q (w 0x8207dc0fb1d02 0x212191c209100a 0x2f3c19d408581f6 0x3a1a07dc23f0a4a) (w 0xad47284085810a 0x48408d8746881f 0x130e2e7841e8983 0x16d230ec46b0cfd))))) (q (q (q (q (w 0x29b240fc5cd0452 0x22410c9190a7e 0x7442c98c450b46 0x1134206881e904b) (w 0x2aac490481f8886 0x388a41dc7b316ce 0x26da42bc08717ae 0x20ec42b81330a7e)) (q (w 0x37f457f483b810e 0xd5c3848a33059a 0x23c44878907121a 0x7c44e480871076) (w 0x11b46308c2901d6 0x63c1dc86390b36 0x241fb86d90d02 0x30bc3b184c31b1e))) (q (q (w 0xe5c2e7865709ee 0xbd417f8825103e 0x154439382fd0c5a 0x29ca166c0070d0e) (w 0x26da17fc70b0e12 0x130e4dc83b98046 0x166c16684f785fa 0x195c6e28008859b)) (q (w 0x386c4674639872e 0x209607b84b3026e 0x1a1241dc5870bed 0xb3431c485781a6) (w 0x191c01d42cd810a 0x2141cb86571b8a 0x21de55a84548c73 0x1d42443c2fd12d1)))) (q (q (q (w 0x154463041218242 0x484222811b09be 0x8c531411b910e 0x166c27b412194e6) (w 0x46e16686390236 0x46e08d82fd1369 0x1b6470681930a25 0x173c6178de51116)) (q (w 0xf12166c727072e 0x7c53743c5803e 0x18e63b889e889ef 0x4a443cbab09d1) (w 0x34c5e344e189c2 0x2a2a44cc52d0dde 0x172c1b648a3805e 0x22a63b889ae86db))) (q (q (w 0x280a455c77111fd 0x13b2459c9ff0ede 0x1bcc16f8be10a7a 0x2ebc4f789f7010e) (w 0x27dc04386f317c2 0x1a44209896a85bf 0x233e31989ac917b 0x233c3b88301135d)) (q (w 0x1c6c39a48d78c66 0x235c01788cf0c66 0x271446b802f0b3a 0x18cc4e2471b8c66) (w 0x235c3198c0891af 0x5ba467c8cf0602 0x1ca458e48d79bf6 0x1c6c46789ba91c3))))))) (q (q (q (q (q (q (w 0x296a38dc62b0c66 0x1dcc28244938926 0x233e18880868a0b 0x2b1c3fc88490a69) (w 0x1fe442484e891f7 0x95c33f4923958e 0xba42c682d08cff 0x1c4c40187f91c62)) (q (w 0x163637782b101fa 0x348a131c26315a9 0x5fc2e185c507fe 0xb74045880715de) (w 0xe406343ff8562 0x31e15882e705ca 0x176439f83351b0d 0x1dbc48c42e58dee))) (q (q (w 0x1a3e319868e900f 0x6da4a2c6331375 0x1a446e1494988ca 0x25b64a4803a92d7) (w 0xffc3ff83d11c8d 0xffe37684cd186e 0x145420985a10011 0xafc3c744198832)) (q (w 0x1674004800f0026 0x164424f82bf8b42 0x2c024bec62b138a 0x27124c4c69108fa) (w 0x272e31989ab8c56 0x25144be88a30ee2 0x18cc34789af0c66 0x25f631989ae8d1f)))) (q (q (q (w 0x273631988f90632 0x34ec2ec850b1ab9 0x274e31989c8939f 0x27564da83d5136d) (w 0x18cc4e68d710d1d 0x3f4694468f8c56 0xde0048036939b 0x27224ebc3111375)) (q (w 0x178c3ae49d99cb2 0x26ec5e489c893b7 0x277e2e787e293bb 0x7624ecc9d9135d) (w 0x17dc248808f012e 0x1240c283a6812f 0x17d44c484830422 0x25c19c83370dae))) (q (q (w 0x105c481896b0eba 0x4ac38d82dd0e2e 0x1ec2024c6910d1e 0x14c407e832d0d3e) (w 0x295c53c893d11d6 0x2ec431083f71152 0x2654128821f0426 0xa401582db0702)) (q (w 0xe1419c86d70db6 0x25ac3ae8d4f005a 0x1c6c16e87170436 0x179c45188890d1e) (w 0x1d1c07083110d22 0x1bec315862501d2 0x166c2c780490ba6 0x1894074859d0b3e))))) (q (q (q (q (w 0xae00786168053 0x3a4015894f0051 0x166c2c7862b0c4a 0x135c6f84029861a) (w 0x16542d389b90056 0xa407489dd003e 0x18c431586250622 0xb416d4029810e)) (q (w 0x1263ae8adb0db6 0x21c18882c11375 0x6162c882be81d3 0x168c4d185930055) (w 0xae009802a8423 0x228c2658a8f0309 0x179c5968b9309da 0x38744da89af01d2))) (q (q (w 0x18c44ea89c50d1e 0x26dc31289bd0de2 0x61601480870622 0x179c3b885a51145) (w 0xc444e289af01d2 0x174420c4213810e 0x3d44518ab5128e 0x1ecc593877101d6)) (q (w 0x84c0a78921030a 0x1c6c444812b0e2e 0x26dc4d780e90bce 0xa44e2868f1c3a) (w 0x3a604383110c62 0x271407487351aa9 0x21c1888029135e 0xa63158087061a)))) (q (q (q (w 0x3a629c85431491 0x61650580751419 0x84e0438311136d 0x86e50785531419) (w 0x94634885dd1741 0x26e215fc9d7010d 0xc4401482bf0aa6 0x35344d742c1810e)) (q (w 0xb0403a88a3065b 0x18ac04383110426 0xb0658d8a0e8427 0xa4109855f057d) (w 0x29f2014c087061a 0xda109ca790ede 0xafe2708037801e 0x17bc4d7877b1355))) (q (q (w 0xa604383110052 0x29e2188cd771371 0xc4219bca570aae 0x1c940154311803e) (w 0x1c942c3802a8673 0x105e00f8c0a8703 0xc5c20b85571c89 0x18ac19b43118622)) (q (w 0x29ba188c01f0622 0x7c3a484930ad2 0xcdc2a988e0866f 0x2ef2188c6110622) (w 0x34c6c54337803e 0x339c0f58a788833 0x27342ca85a70ef6 0x147c38d89310432)))))) (q (q (q (q (q (w 0x157c5378a710de6 0xa400f8337141a 0xc820f5c5ab0d1e 0x10840f58573093e) (w 0x1a3c095801f0622 0x16b401541eb8c4a 0xc5c4db43218b32 0x1c944b389328907)) (q (w 0x283c491833d0692 0x29fc1ea89bb062e 0x154c188851f0e36 0x1c5c0f582510c4a) (w 0x1246014868f01a6 0xa424880d311f5 0x124e188868f0e36 0x1dec31583211279))) (q (q (w 0x7ac12884930692 0x124e24880290e2e 0x102c5f284790bd5 0x28640ab84a11046) (w 0x32240ef862b17e2 0x1c6c16e808b0c22 0x7ac128851f003e 0x1ee424983d50e2e)) (q (w 0x2184423882b1096 0x34c2488535165a 0x55e18880290d1e 0x251c49080f505b1) (w 0x361c1fc821f062e 0x147c16e85af0c56 0x18940f5854d0aa6 0x212c3dc87250e36)))) (q (q (q (w 0x1a3c06984910a6a 0x55e0ab83110052 0x55c0ef83910641 0x94430882610dee) (w 0x55e249871703d6 0x1c6c0ab833d11f5 0xa434780d30622 0x18bc4de41578922)) (q (w 0xb0c508877b1522 0x256c64482528623 0x69c5488385190a 0x176449a862b1b0e) (w 0xc4439289a70b32 0x34c37a849102ae 0x147c347871b0052 0x94430882610c4a))) (q (q (w 0x22520abc71703d6 0x26dc18b8a0b0c56 0x15340ab855314be 0x18cc18e415783d6) (w 0x1a3c095871b05ba 0xaa0f5c029058e 0x22f4129c5950b4e 0x26e40ab862b04c3)) (q (w 0x120c0f5801f062e 0xcdc20b431183d6 0xe46315801f14f2 0xce2205c58b1431) (w 0x18c40f589cf0586 0x1c5c1c8873d04a2 0xce60ab862b1112 0x38741c8cbfd0e81))))) (q (q (q (q (w 0x2ffc265851501d6 0xac54784130b9a 0x164437a80d309ca 0x11e60e38b62882f) (w 0xcdc4dd85a1082d 0x18ac3478029062e 0x7ac19c831102ae 0x2f1416041578c62)) (q (w 0x27220f5c1570c56 0x842160c31702ae 0xc46210881d0d36 0xce64db88431371) (w 0x282220bc633136d 0x1dcc03b805b103a 0x1e842c2874f0ede 0x6400087850f7a))) (q (q (w 0x59c07a80ef01f2 0x230c09c813302d6 0x1fe43cd87b70f32 0x22c37789eb06ae) (w 0x18c438d82b105ba 0x1a3c0d380290196 0x14d43128a948003 0x55c3188a5b1092)) (q (w 0x38ac1608a1c8923 0x453684910ff2 0x55c38d82b101d2 0xa434780cb0c62) (w 0x2d8c5ff8da08583 0x255446f8553156a 0x12465058a5f14ba 0x89c193820f1759)))) (q (q (q (w 0x1f5403b816902a2 0x2b643c487a30f76 0x133c28086250ff6 0x158c27486b50d76) (w 0x3e40c781a50922 0x4e407580f501de 0x1c5c30887c9026a 0x32c31882dd0116)) (q (w 0x1edc3f88acd06ae 0x27ac3fc88490f32 0xac40ab82c11146 0x5a6347871b0052) (w 0x89c1938d031759 0x2b640b387bb02a2 0x22c07a80f9025a 0x2b341ab80cb05ba))) (q (q (w 0x27ac3fc87990fe2 0x98c572412d8562 0x134400e812d05d2 0x158c27486b5099e) (w 0x32c16e808b0c22 0x1fe442487f1159a 0x1c6c01482b113d6 0x228c0b484170d1e)) (q (w 0x29a2096c1570582 0xc5c505862b0ee2 0x55c45186311c3a 0x18cc4da41698d1e) (w 0xb0431881690a7a 0x282a096c12d0d1e 0xfac67141698906 0x3154678858f0b36)))))))) (q (q (q (q (q (q (w 0x222431887170452 0x135c54786f90c56 0x18cc4dc420f8b9e 0x2514096820f044f) (w 0x157c2a68a6e84c7 0x2131c12d04c6 0x1a3c5258a7d0a86 0xb06131863102ae)) (q (w 0x42a1862b16b5 0x892000c6310d1e 0x86407580f51992 0x1bcc4e48317143a) (w 0xa438d8625152a 0x18c40008a5b0a86 0x98c160868f02ae 0x55c4e94001825a))) (q (q (w 0x4b43b9897c825b 0x98e18b89aa8433 0x4b6131876f0259 0x26dc4ea80d31469) (w 0x11a448d40e981d2 0x4e407a805b192e 0x98e1d4818f0266 0x1c72096c12d0431)) (q (w 0x132c1c842198c62 0x334c54782c197fe 0x168c01d85cd0826 0xa406986310b26) (w 0x24842a9868f0a7a 0x55c45186ef1376 0x86618b80290432 0x24ba193c59f0905)))) (q (q (q (w 0x108c2a98327041e 0x18ac49e420f8432 0x84210cc9270ee2 0x8642a988bd0c56) (w 0x7ac0ab88a3041e 0x4b410781571146 0x1e72000c2270002 0x4dc0c187b1007a)) (q (w 0x381a096c0f900aa 0x27aa09bc1330fe6 0x28220c1c0cb0c4e 0x7ae3b886310e3a) (w 0xd54566865b05d1 0x4dc3d8838d071e 0x6643a0812d15a2 0x2704158809d094a))) (q (q (w 0x14c4389894711aa 0x209448d409d81fa 0x2d9c3db8bef13d6 0x17dc3ff88030962) (w 0xe141cd83b51c62 0x163c01585d312d6 0x18cc18e859f0b36 0xb1c09582dd0abe)) (q (w 0x1a6c38d80290562 0x1a3c00081eb0a62 0x34c0cc88de825b 0x81c5f7809d159e) (w 0x3f430889890962 0x251c1c285d30a62 0x1dc44d7896b0736 0x27439885f6813b))))) (q (q (q (q (w 0x174c2da89af03a2 0xa438b8443089a 0x1dc438d863102ae 0x4b4347800103d6) (w 0x13342b18920813b 0xac404e8211136e 0x14c4014869b0e36 0x4b4347800103d6)) (q (w 0xa60c881368003 0x1dc424686330001 0x272c0ab89d30ede 0x2761c284028003) (w 0x1c403a87711941 0x192452b8a5309ca 0x228a038c4fb0c8a 0x295c2f387710b3a))) (q (q (w 0x192432280711492 0x1d84325876280e3 0x4b62e785530e2a 0x24e446082d70915) (w 0xba0abc5cf16c2 0x191400081571946 0x1c45258553025a 0x39a407341eb8c92)) (q (w 0xfe2073c6c90822 0x1dc44518a070662 0x173c09681eb043e 0xea418280711496) (w 0x295c31f87150bce 0x39a038c6450c92 0x110c2da41eb8b9e 0x2d3a107c34d1c02)))) (q (q (q (w 0x16d2038c64900e2 0x113422185f70396 0x89e5fa8bf88433 0x2bd216bc7191859) (w 0xec25789c50ee2 0x1ca42eb8b891292 0x72c2f380751146 0x2c32193c56d0b26)) (q (w 0xff4193894715de 0x1b141588001137e 0x1b12193c729167e 0x248404385630562) (w 0x228c26683270626 0xc9e29185e700ea 0x251c1d185d70c31 0x1b0407580f710f6))) (q (q (w 0x30942b18c3f1082 0x228c37684cd0e1e 0x26fc1fe85e700ea 0xe4606985230002) (w 0x251c02286db1cb9 0x11600080eb01ee 0x1bb41c88921187e 0x26fc2f380751146)) (q (w 0x30fa1c8c0d30002 0x179c03a88a30dda 0x11600089bf008a 0x11406982fb010d) (w 0x164c405404591f2 0x17da1f5c5530fce 0x26d42a884b50b9e 0x1c7c1a643f9876a)))))) (q (q (q (q (q (w 0x172441384bf0827 0x1dfc1fc803b1076 0xfe64da83b50aa2 0x27544908d991375) (w 0x31b4212812d136e 0x25a42f083610736 0x26f432187190002 0x2fbc67a44178c6e)) (q (w 0x2b4c043442391aa 0x108c59e830d070a 0x36640ce892106de 0x14f400089bf0e22) (w 0x131446a44698fca 0xed456985f70332 0xc340968087070a 0x14f423489bb0aa6))) (q (q (w 0x44df871107aa 0x18dc4de87e50c86 0x25a464e8417128e 0x37dc3c344838e32) (w 0x1be42a682250fc6 0xb744b48483136e 0x105c32186370256 0x73458988d4844b)) (q (w 0xd5c43483bb1242 0xe1409b87b9067a 0x2f456889c90266 0x21c2a1819d0b4e) (w 0x251c4dd803b18ee 0x173c2ec85dd061a 0x18dc26b854d082e 0x1a9437c87e50c86)))) (q (q (q (w 0x1c442dc871512d2 0xea20bc001137e 0x1e4c22084710b52 0x1d0c418840f09a6) (w 0xe144908e4b0e66 0x21c1588e3113d6 0x1c444e089b1061a 0x44df8531080a)) (q (w 0x2b044158667094e 0x213c42888050f36 0x140c375868110aa 0x14c41fe89c9190e) (w 0x1f9420b89b9003e 0x26fc31b89bd0bf2 0x103e40685b90002 0x248455f836b1679))) (q (q (w 0x36642348423010e 0x103c4db89d501d2 0xc044de89ad01ea 0x23e42a1819d0c6e) (w 0x1f9421089690632 0x17844a385cf1376 0x1fe43d58bba81d3 0x194c10489d507ae)) (q (w 0xd141aa8bd10096 0x133408986ed01a6 0x27044db87350672 0xff407e82b10842) (w 0x16e421241139372 0x25a45628503128e 0x24404a8bcc8673 0x3274346827b1c96))))) (q (w 0x81c59e836f06be 0xac471882e9070a 0x17bc15480fd0e2a 0x20143dc897111aa) (w 0x1c544b4833910aa 0x44df83fd0e1e 0x26e407e87e50a62 0x919376))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,2072663),(16,2556434542484047939486663361653138223460731825335312752646),(17,8120885333),(20,20770972434753861260879126160298131476),(21,131956026753228),(22,73752444949314404957331604),(23,138555177050236),(27,981900731069595794),(29,119860593524904),(32,999917878961578119),(34,5050877119641499417213331548315721),(36,40878710367656016152157949531050647700),(37,2353014556271264705351282738774036),(38,8191322753158112985223),(41,9335160519309470965922),(46,21763099804354644795244548),(48,7785431311701242953865),(53,1139534415414280360),(56,136904298537032),(57,47189743978921096183509524786616369169),(58,16979255381),(59,1207024624592855044),(62,62871706577752443885592712),(66,131954348261448),(67,1474612),(68,389300641935207681905832873525591345864708),(69,1491011),(70,389300641935232441916208542080267184160785),(72,5050916746115943463025246015512601),(75,323986202349344652955480628069182574100615),(76,7449862207),(78,472928157065787804300762882068),(87,299617156397805354292108009494),(88,131956428709953),(89,11400231966485950660616),(90,1008916275814670423),(91,6936696433976968110220),(95,14942159953224739758086),(97,2150145887743171632728846970822662),(99,51509978373950099690528759772688351253),(100,14362288214),(109,968373436358566035),(114,1013431976446238880),(115,74357977846845786507894984),(116,9187564038827529478312),(120,1085469776657268881),(125,477901681245503284826908868729),(128,129660504112334830194294803),(129,59485224696296771090072243376925253698),(130,132504036884544),(132,1906764406486521671394827677384724),(133,12886237208),(134,51177306289150289321057413483997577222),(136,99135164218202670405582853),(137,4340960592536799321411781583609881),(140,421970740409485156754903997205410333556758),(141,8301904128510815764552),(144,1035945576267456614),(146,1080969473886527512),(147,963870386419859607),(148,12952993816),(150,1121520016703422654),(151,1400667868328656916),(155,2535519096039289704697708442468372),(161,113945058924322584747499545),(167,756690509506453525),(169,123157584019520),(170,6896306499370463381959342223949830),(171,626470203914094999433677103263),(177,126457260597391),(178,693273021577825671729526317081),(180,136903425425472),(182,120411020517526),(187,84628312650749450949697556),(189,299617155954826778149910659092),(190,26296534901074886576562205),(191,287228385649131817761157406740),(193,309511608144956658305802092552),(194,1139528367697559616),(196,9335160518762198188206),(197,67103020796430335752716433),(201,38219868955830725928237839825434198150),(207,810733705035423879),(208,711652310518341665),(213,84628054328774026156212231),(218,2454463750953219195603529452666897),(219,9187491980683265704089),(221,9335061427474627412064),(223,9150485859658302169097),(228,9150287705672744869909),(239,1139523968308584512),(240,1135039057694236696),(241,138550613057660),(242,9298172442926566572048),(243,139104932954300),(244,1139500321626857493),(245,74357977846847435775336648),(247,139103590449315),(251,1315079681447600132),(252,1315106069726666756),(257,84628017489334572226387988),(258,138546787311701),(262,7181353014),(263,623997346740436647506983157916),(264,131956496515229),(265,1135039061854789718),(266,1035927981531660455),(267,31133086873885328309272601),(268,623989790068512244248981659801),(269,9187455935386055524416),(271,864796144030818462),(273,136352394838070),(274,5050916745511517446706072001912854),(275,8302007727800288870560),(276,9076811516241478590662),(277,139101174472756),(278,1806001728584532012),(279,1121520015763562641),(282,299617157098781617547930402824),(283,139102516789344),(284,8892344072205310886047),(286,13208400238163494690863),(287,102266259734690),(290,332153477494243710764112797055557597061252),(292,307041168638452088749129244700),(294,13134604253569890099245),(296,1139545961158861007),(297,139104328786126),(298,462830544345350766277167698485753610969108),(300,138554371768461),(303,13208400238163695902767),(304,9335133492215692320981),(305,5679552582540143070730149832106004),(306,11437512780695877312527),(308,11363739315200122454036),(310,2393596711172995589850970110345230),(313,762659319474357768217977626628),(316,131957436235919),(326,837766848812695697),(328,72844901930781155439952032),(329,9335151503865019850935),(330,1013402285940146206),(334,7121298995898500776081),(341,3456780220052196516919280683034774613589639172),(342,132506655138011),(348,8264843990133075779605),(349,1139534964633034933),(351,4990076945549834728880645088960690),(352,168384721290241324924014853003473150255886328460918804),(353,1139537712271302818),(354,837769598330101906),(357,123708951240879),(358,596755108982868439118982340760),(359,8855139800492855173141),(362,2352908082848419961259257281806348),(363,9187491979034535583942),(364,84628054238688839737745430),(367,484618587310121851557505166491518371282969),(368,1022571721710189153153811210295),(369,1396149973036613654),(370,76473745677183770502553787),(373,74962256266691065784033400),(374,76473634920157582273560735),(375,8302034751048260378784),(380,9298127371192272715900),(383,126458199482487),(388,12953395252),(389,12953264180),(392,9187491971886703190173),(400,139104328728733),(401,2654594324005164362607068442060633540061279955915206991878),(402,9335137994714465665188),(403,75263934062532691300622409),(404,623994626362050479928582209708),(405,10478016374284734406676),(406,131954281611389),(407,130870721258093759498174490),(409,1130533811484336284),(411,139104932774081),(415,62871780364728738858016904),(416,93091900341310668878880793),(419,1117016416471720056),(422,1108017465165332699),(428,1400686010471735349),(429,307041168638452088749129302044),(430,8855247886883912065045),(431,869298643609600157),(432,132505044263071),(433,6678505075586893078685),(434,900803496478711895),(435,1139514621251829917),(438,127008694296766),(440,15975740603193746694169),(443,139104395632813),(444,1126035160665809055),(445,36574359871293684237901844),(447,4990067043237486935668854621454492),(448,9335174029560610668732),(449,1008911878036791392),(456,5050877119641499101924523053064217),(463,103366958002694579468787734),(464,105015642783906),(466,1080969473886724120),(469,41211017361652903183780462132112761000),(470,11363577191111229612061),(473,68010010399134972208431254),(476,116559507824727),(478,4990042282019735149658621567631494),(479,9297969744653746610197),(480,11363649248705133256724),(481,32039670540121858879045636),(482,139102583791737),(483,887298196832829572),(484,896305396087570564),(485,950348591616016516),(486,124804368744580),(489,113945058924322584546172953),(492,6641530511650326749316),(493,869291495843684413),(494,299617156065606323433506021398),(496,13134604254669603110948),(501,75263934274210125023781009),(503,954875284611965060),(504,1026932878649892996),(505,1026937276696404100),(506,1026937276964839556),(508,8302003213204874133576),(511,170158797516480854247553116847219757457439),(513,287228385538451353318900047892),(514,3800425643783823237127),(515,1139534415144861780),(516,123155570753600),(517,136905304703040),(519,616566985572958388016776421398),(520,1103503968993730758),(521,1080990369306075351),(522,74357129229057803783684231),(524,102762421305909870531616793),(525,36573253062146761549062175),(526,1035941177416278150),(527,1085489568269303970),(530,74357830236848453269577885),(531,84628054391829918900232212),(532,7261914762440181370545341903478852),(533,11364045576467592421401),(537,138551418126390),(539,136904230830134),(541,725163659088871452),(542,103366958029716727928602697),(543,292180448775620523464566497305),(544,15053020595190753755202),(546,923326993851793540),(548,1085487370991116421),(549,932334193106534532),(551,231979223474086451147102306175359783477467349650677764),(552,986377388634980484),(553,6937351638406315094647375644778527),(554,119860593524899),(557,15385039469420347007053),(559,7383638928809866882729763399893012),(560,108211478892374874439426127),(561,126035128835749417312296977),(567,117660697174102),(569,9150539907249797234761),(570,170159794741748499914795756004939950899208),(571,13208400238163494838351),(572,8302007728900069138591),(573,131952670613569),(575,1121518367436087494),(578,59485468122353541335731024260529340465),(580,76472860098353646083317920),(581,1076479072627450006),(582,136904230830144),(588,123314603042287727034376258),(590,136352394838068),(591,139103724904655),(595,99135643847059385736175621),(596,307041168638461097597651427356),(598,8376890211578125316253144548843529),(601,84628054391811227068342280),(603,9334953310840825585689),(605,106691983621979625763545117),(608,1080982120351064196),(609,117661972627577),(611,107598678076771388835110957),(612,131952670613601),(618,841892318282209901978952572948),(625,734172511369601045),(628,1531272257522401300),(632,1842030525603495980),(635,139103255052384),(638,84628386424209449414762518),(639,11400650854583919018044),(640,37783433354946639397535773),(641,12617996333166656798742),(642,309514329519489540355665600537),(644,232759326963731751916120752148),(645,9076798003793396162695),(650,999917878962077846),(653,1013428127551529110),(656,123709487784083),(658,106115691282553),(661,12886237305),(666,12544240887016878317588),(689,37782178872765186451062813),(690,1117015317564457080),(691,2454463750953219114539286318489620),(695,76473708396327772757753880),(699,135254628614303),(701,1950122964242849814),(702,255041944922882352690147565590),(703,84628054328779523714351121),(704,4464503908144431472665),(708,4990042282926540199340384313737415),(710,71116233338163040485664876147972972564),(727,1008928926306238620),(728,138553499222172),(729,138553499181212),(731,900803496478711893),(733,117658012811350),(734,138552828133500),(749,2352920464969080453205648971374612),(754,2454458790729363741599718413934617),(756,136349710483510),(758,1139534415212847257),(759,16711688244),(765,137455665397950),(766,15436906723),(768,6896306497859711949325325142630420),(772,136902083084342),(774,1126023616330735775),(775,9003074083391570288804),(777,906280312082370396164899586118),(781,13208364209364797939719),(782,138554371768492),(783,1108017465165308119),(796,864791192402796598),(809,15827828880634030923796),(810,16980295848),(811,123709756547255),(812,16980295843),(814,15385039469420346941476),(815,972894630655205523),(816,13023797679539758735389),(819,13134644785966536564809),(821,9076811512392852299977),(822,139103321784404),(823,1126036810470269087),(830,13208377720165357772847),(831,1135037413527748797),(834,13909241395077011767316),(835,139103321989303),(842,1117002664724045849),(844,1080995317645164718),(846,2352969983477604496554597858672669),(847,124824837894019089818902550),(848,13134568225872584286281),(852,1396180210076278806),(853,4538385486423549190217),(857,12618126937555850543126),(860,1032477054859785773840901513245),(871,103366625961301252495368217),(872,299617157098714063553519845393),(873,8892393607403165769904),(874,2292130184725031881100656864534536),(878,609133602681357510002217107588),(880,8892402629996791210129),(899,36574359871294783749529638),(914,139104932700348),(918,881501563836122166201543983108),(919,126034243319974085320417305),(922,139102583947432),(924,1139536612759691426),(925,76473782494108524964487330),(927,76473634987712128990503090),(931,131951194325124),(934,139104194404535),(936,1013428127148458119),(938,12953509940),(945,15973728446),(946,9298185943824139460677),(947,99135164195684672134651909),(959,1013428127551529120),(962,1751936540138848260),(963,6715326495144419573893),(965,1787965337157812228),(966,123709488275606),(967,9335034403677772824780),(968,1823994134176776196),(969,1842008532686258180),(970,959366236768223379),(971,139104731390142),(972,3514653),(973,3547445),(975,139104932970718),(978,93696104699460626340372505),(979,3481873),(980,93091900341327161687711773),(981,1751958533056086060),(982,31133566493744192247373846),(983,67963718123630520544414784668303507460),(987,3514649),(988,3547417),(991,3416349),(993,10268180532),(994,3547421),(995,3514655),(996,309511608144956658305802051592),(997,75264524588061274209321094),(999,1335320),(1000,10810269458237556883522),(1003,102762421346442267177951261),(1004,3350823),(1005,126035017979635242799349786),(1006,307042983687519092713074475052),(1007,1783483730447679532),(1008,529902417003845292954518724633),(1010,136905372475464),(1018,3449141),(1022,62870636653085369849487502),(1026,3547447),(1027,1134990676565172248),(1028,103366404595866019574505497),(1030,136902151045174),(1031,139104395911375),(1032,869283249305419806),(1033,9335169511116435325048),(1036,3547457),(1037,8486484173537817460935),(1039,76171403447234030657413276),(1040,9298113859841822761049),(1043,1040455223679312073),(1044,36574359857767490179465224),(1046,3514697),(1047,1693419988264329241),(1049,37783396371370006756433945),(1050,51177428023221085793878941840464576518),(1051,3219821),(1052,6715326495144419672197),(1054,1026900988382969956),(1055,1139545961830031567),(1057,26297272838395678129823769),(1058,940872212773703596302479622164),(1060,3514709),(1062,1117009262330716185),(1065,14499438108649850052614),(1067,13909241395077011767321),(1069,900800198816596040),(1070,6715317451105015078933),(1073,462830544345350766277167698487401334906900),(1074,3514721),(1075,954843394345042004),(1077,864771401797632064),(1078,1134987379439861884),(1080,15385071001764765540420),(1081,3121509),(1082,3481957),(1083,609134509375722245167246499990),(1084,30528992813381748808515604),(1085,3383655),(1087,8855450585157538005193),(1088,3481959),(1089,8892344075504450134176),(1090,99136381775375726545518600),(1091,1481732661621325844),(1092,1966243),(1093,132506655113406),(1094,963850593599782998),(1095,1117010368754556953),(1096,12544308436063486115859),(1097,819735405523927094),(1100,102763306790158905553362969),(1101,1035908187637710950),(1102,124826092412252981700476978),(1103,684627416702812184),(1104,1008886589873487968),(1105,138555176222816),(1109,864774699728379928),(1112,657604719426961424),(1113,1135039059707306038),(1114,1013428127148564637),(1115,1134992872366907445),(1116,3416445),(1117,419247152002633912475140212974032112369668),(1120,118761685917903),(1122,1117012568181407864),(1125,45641414333989576478236692),(1127,16711491636),(1129,9335137990865302495394),(1131,465521675725584822268471689356),(1132,1121522211095625860),(1134,139102516789416),(1138,84628386424209449347653654),(1139,1013428127618572441),(1140,116556353404993),(1145,6896744728633213132055620796751881),(1146,15385147562958430838861),(1152,9335133491666339160270),(1161,1080930435384918046),(1166,124825649622825824359596054),(1167,569519521387309359252769267859),(1172,4990042280206309504228332823298182),(1173,36574359871293684103659540),(1179,56494542842842836025010933151085830150),(1180,139104194666711),(1181,1117016416941883512),(1185,1032478869355378396349382189109),(1188,9187491980683064377497),(1189,139102651064483),(1192,711649014467035166),(1205,127008694198462),(1206,616562149832808966497622032537),(1207,139104396026044),(1208,10330613570575056158737),(1209,596756620361503886289763745926),(1211,1035942826683719814),(1212,8892344075504449749137),(1213,108210298300759652438523911),(1215,68010268680587349023269055),(1217,12618036865012607426579),(1219,139103120580767),(1221,120410953269398),(1223,8892344075504449691793),(1224,2393579375478051402244477753171975),(1225,287233222164179615407499583508),(1227,886453928529969478109955014679),(1228,123709354000547),(1229,1139536064413335652),(1230,963886881912594521),(1231,13208364209366677250121),(1232,84628017435291376295247889),(1241,16980287651),(1249,900812294652584073),(1254,963857185367072791),(1256,8302007728900270465183),(1258,954873083440439365),(1260,1135012670489198653),(1261,1126035162746445983),(1263,41377170841317465513162996999439794308),(1264,1117010369560707136),(1269,11363757328498918924313),(1277,626464763194360261014361096326),(1278,130856783372447),(1283,76473634888614243275817118),(1291,1085494518890291359),(1295,1013428677374107793),(1297,299617156065646868476146737177),(1298,138553766912117),(1302,9335137987016877424799),(1303,999917329071923353),(1304,12544240880419002884121),(1305,810733705034899477),(1306,26599504284276740992450580),(1307,136347764326487),(1308,1693419986250817589),(1309,26599504284276740992434184),(1310,1117024661869101143),(1311,62569032400989367489888392),(1313,1116972980930379896),(1315,139104731513022),(1319,1693419988264329289),(1322,9335128984760793956380),(1331,46690918414464883328204257694746591252),(1339,569520428339955512702639071392),(1355,13872496543860580065305),(1356,84628054391823321830498329),(1361,139103120662711),(1363,9335079444064575684662),(1369,954873080286290009),(1371,8486204891529061244949),(1374,981897982156275784),(1375,106115691282594),(1376,3416421),(1377,232759326963731751916120752136),(1379,11363577188362450542617),(1380,972895731106570438),(1381,3383639),(1382,3383607),(1383,217896187293743957622208512008),(1384,2393542229418190921537392270819348),(1387,217901628124150118095859662856),(1388,14647012062339038109700),(1389,15973728467),(1390,2454463750953551187470456140849177),(1391,299617157098880735777496170566),(1392,8043748802220925706402),(1394,11437512784544503603222),(1395,11437373172956055117855),(1396,74357830205323255877984413),(1397,999917878962176150),(1399,215427259202862901175739891743),(1400,1013428677844287623),(1401,11363568183911840456729),(1402,10268639296),(1404,134702322122872),(1405,9297884160865784561694),(1406,9076883573832630419615),(1407,13208400242012121243718),(1409,9335083943823094063266),(1411,9150310206077084893214),(1413,8053587992),(1418,977373488384573524),(1420,8412417914134711410709),(1423,120410952876103),(1424,59490092511740453427638156251319885856),(1427,84628054292730935486103572),(1428,3088693),(1430,3416405),(1431,75566940609488156049555615),(1432,609136020754375712235035672776),(1433,10268180534),(1434,14647043593583743614985),(1435,4295409688),(1436,2793757),(1437,2352969988615760613352108355387404),(1438,8892199942722308776081),(1439,10268639284),(1440,139104597409980),(1441,11363577185613537116185),(1443,103366958002694580072947734),(1444,255046176679795867854066466838),(1445,8191322758109136871577),(1446,869296994543542434),(1449,15975263209538483273757),(1450,139104060145843),(1451,262470492037476332793191841836),(1452,7933005284632488460420),(1456,9335133491666540486862),(1458,8892330560855733534882),(1459,3416373),(1460,76473561187222835978313890),(1463,10367592619970448998420),(1464,2793781),(1466,2924885),(1468,85770229178396),(1471,132506050748575),(1473,1117016417612955768),(1474,11437512784544503373843),(1475,11275305047),(1476,1013428677374107801),(1477,123155570950240),(1479,137453853221047),(1483,557138307605672078167529160838),(1485,954855486489567305),(1486,7859209291242790887558),(1487,1117024663346086008),(1488,139104731644126),(1489,138555110064320),(1490,1139528367697231896),(1491,1139514621721690274),(1492,11363716799950899028004),(1494,11437512784544503603238),(1497,1139547060267761784),(1498,12544182333624451244061),(1499,8412616123095850721344),(1500,136901411995702),(1502,136903560536150),(1503,136903559659584),(1504,106114214813750),(1505,37782178881774034973245469),(1506,138554572800097),(1508,131952670646369),(1509,1139547059529613432),(1513,232759326963731764562383650841),(1514,12544240882069076066377),(1516,8191196629828961018006),(1517,74357940935341591244529842),(1519,139102650876063),(1521,11437373174605322436639),(1524,11363577184513824161817),(1525,2695449),(1527,756683907134595081),(1528,864776896871931929),(1531,12282175552),(1532,123709354000552),(1533,287228688618555550912372457492),(1535,8302007728900203356305),(1536,12544348968460132958228),(1537,139104731644094),(1538,819741999438700567),(1541,963875880957648982),(1543,84628054238687739957616648),(1545,9297978755151536250903),(1548,65289853509024612403519621),(1552,9002984003701568995476),(1554,102763306745121808962527257),(1555,2150128559605231334346751075393563),(1557,138554572218465),(1559,1126023616330735799),(1560,292188911588502819581324345364),(1561,9150233644881338966041),(1562,1126035161873891487),(1563,11437373174605322559519),(1565,1785050137593111554417577196421128),(1566,9335092954871377789040),(1567,35062649189963331958652948),(1569,72845344589573134576918664),(1570,8892344072205848141984),(1572,139103120842942),(1574,1135043453593198689),(1579,1139548160853319868),(1580,8855401035659521876039),(1581,99136086568917154631196689),(1582,1013428677844189334),(1583,9076797979051431313567),(1584,1013428677844287638),(1585,72846082459336082153635976),(1586,13208413748962578186278),(1587,13208332683068834390054),(1589,1117002664724062233),(1590,75264118773201901591314632),(1591,9335052405979573805214),(1597,106115690315806),(1598,84628054382804577703632915),(1599,131957302001836),(1601,9335169512215812751480),(1602,2352977417162469306897847113949204),(1604,139102650900639),(1605,76473708774682374568378488),(1606,972895731106570441),(1607,136353804632183),(1608,981897982156210240),(1609,126456051982423),(1612,93696104730988573316341785),(1613,13134644792563942072388),(1614,9076883573834039787682),(1618,1139544862318100653),(1619,1013428127752831126),(1620,869298093987979421),(1624,6896281739058520399835554216198148),(1625,4624924243810295344893577338691719),(1626,1004420927289032734),(1634,139102650818719),(1635,7932964710997578661918),(1636,1135029716073283614),(1637,13134604257418516668484),(1638,139104060186805),(1639,136905372270664),(1640,84628054391829918900232200),(1642,138551350992993),(1643,76171551115762211568451614),(1644,1616858794599284824),(1645,139104597156028),(1647,72845418376549429549342860),(1652,13909331475868001411140),(1653,9076798001594171441302),(1654,12544308437712955416644),(1655,1139547058992291960),(1660,106389051217824415813787680),(1663,3456759802610970293228846808983953707041439748),(1666,9335137974922920763554),(1667,1139541559890772130),(1668,2941239),(1669,12581062299975925776413),(1670,217897093988108668594492219400),(1672,72844459150362295791755409),(1678,1080995317645164735),(1679,1117024657037074497),(1680,1135026966690889852),(1682,1126035162947633327),(1683,105014904504479),(1685,102763306749625409193877529),(1686,1117002665260949529),(1689,11437445232199360462895),(1691,9076653868810755031091),(1693,120411020517574),(1695,12544240882069075599365),(1696,1076486768202145926),(1700,8302007724501753921695),(1701,1121518367704359071),(1703,9187451443338951557268),(1704,1139547059462455416),(1708,623994626362140554120622637228),(1709,14020088509751603388476),(1712,138549740380257),(1715,136350717157473),(1716,108203214796074095909396553),(1717,12544321962255732875284),(1718,1008926177124515936),(1719,138549740314721),(1721,138549740183617),(1722,9076770979996407218326),(1727,307042983687519092713074475045),(1730,1008926177527193756),(1731,139104932839614),(1732,138549740380273),(1733,12544240882069075992596),(1735,8892344075504382976160),(1736,262470492037476332790507159556),(1738,3088695),(1744,981901280825409620),(1747,132506050871471),(1748,9335065933272807506022),(1750,1013416031648350367),(1751,2352977417162469306897297223917588),(1752,12953493528),(1753,981897982155882520),(1754,9335065931073784578072),(1755,137455128600798),(1756,1693419988264353845),(1759,1535794001306615896),(1762,132506252337342),(1764,69218973103236599478550661),(1765,8892402629995650343087),(1767,93091568137790504300855325),(1768,130856984756383),(1769,132505044238495),(1770,9335178535360133603501),(1771,139103590424749),(1773,1013428126947401881),(1774,11363716799951167463444),(1776,93698872323617310477033496),(1779,26297272838392929216364569),(1780,1139545960554815687),(1781,93696104730988573517668377),(1783,9002984002601856114836),(1785,13208945181965079560262),(1788,93091900179186579986096153),(1792,9224480054319941140686),(1795,11363757332347545362452),(1796,4665444488107986224187216522969223),(1798,1130525566757953671),(1799,84628054328779523714367505),(1801,1085491219684466848),(1802,299617157098781617547930419220),(1803,99136086568917154765348871),(1804,74961702828338958436638872),(1805,711654505246302225),(1806,954873083440341017),(1807,1117009261793714201),(1810,954848886466486293),(1811,1067459227310989472),(1813,11363577191111095369757),(1814,138551350993009),(1816,11437373172956055117849),(1819,139103322169534),(1821,84628054139606348796665864),(1822,139104396042430),(1824,84628054247696588882518036),(1826,900825486174462024),(1828,74962293160180313788874872),(1837,102761941677043808547020837),(1839,8264952076524132671509),(1841,124825391300854247923982358),(1845,126033652970117782307250201),(1846,84931097575543061594292246),(1849,136905304703000),(1851,139102114029751),(1853,11363649242107862032389),(1858,136355548766273),(1859,131954348261430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe146c3858d1391 0x2b443db85b90b7e 0x21c06581650a12 0x24449081a7061a) (w 0x1c3c1d489c11376 0x14c400089bf07fa 0x2464dc80fd0fca 0x4dc5f7818f12f1)) (q (w 0x16744e483570306 0x44c065855f081e 0x14c400089bf0562 0x2444dc80fd0fca) (w 0x167c08940958bde 0x254490830d010e 0x14c400089bf0122 0x2c2c40687e51372))) (q (q (w 0x145a048c7290752 0x251c33786d90e62 0x26b411280eb01ea 0xc6407488f90602) (w 0xea048c7150122 0xa542c7859b0472 0x1f2204ac3a9128e 0x24844e488d517de)) (q (w 0x167c5fc859d0962 0x17545fc40e98bee 0x44c158855f01d2 0xc344d68531010e) (w 0xea427d83011616 0x71c00089bf0e52 0x453b847e81d3 0x3ac16041838aa6)))) (q (q (q (w 0xb5c28a85130076 0x154c58580d30dea 0x21c1d487290e32 0x162440d4207861a) (w 0x60c4db8e1d040e 0x27442e884791616 0x3a44dc87190aa6 0x439483a90842)) (q (w 0x352c01d40e9838e 0x15a46a485f708ca 0x175c07489b5038e 0x1ccc27f89ea81d3) (w 0x199437582b106ae 0xed44de80870bf6 0x16744e4863d061a 0x26b404889c50ba6))) (q (q (w 0x24840ea88f90602 0x135c335418383a2 0x60c11342078e32 0x172c1a641838abe) (w 0x2fe2112c0010e2a 0xe1409641838306 0x14c456689b91bd6 0xd5c4f581370fe2)) (q (w 0x26fc38881910196 0xac407a89b50002 0x89c2cf8920844f 0xc34043859d1392) (w 0xc044d681831616 0x3a44a387290752 0x17dc46082108307 0x4b411383b51242))))) (q (q (q (q (w 0x21c08985530b9e 0x2c2c18689ad1c3a 0x26fc39483a90602 0x3a44a380910002) (w 0x1f82074c9b50306 0x173c70042278306 0x8e636586c9191a 0x323428083111241)) (q (w 0xfe42fd86d90e66 0x21c15882270b9e 0xc04585830d135a 0x15a431e89bd0cca) (w 0x1ca41d480e90842 0x60c4db8091138a 0x173c4bf8c4881d3 0x272439a855316c2))) (q (q (w 0x60c048800101d2 0x35bc2a6865481d3 0x26ec04889c5136e 0x1d46b7418381d2) (w 0x3a44dd8091138a 0x2f244dd42278306 0xe0213dc09101d2 0x361c3cb82d1067a)) (q (w 0x2b443d9838516ce 0x251c0ce80f509fa 0x3a44dd80911912 0x26fc38887150a3e) (w 0x23e406986f50002 0x60c11389b90ab6 0x26b418680870562 0x1f4c13941838602)))) (q (q (q (w 0x60c6b742278f22 0x3a44dd8091138a 0x19f468487a48307 0xe02139c7110412) (w 0x361c3cb8b670856 0x2b4427e83850f66 0x32244a3819d01ea 0xc044d687110122)) (q (w 0x14e438c8001137e 0x21c06980e91376 0x272418c88f9061a 0x7d443c40e984f6) (w 0x323401d42c187be 0x26dc26b85a70b2a 0x244000864f01d2 0x60e13d89c90306))) (q (q (w 0x3a45818253136d 0x9ec4e4809112d2 0x9ec4e486550306 0x17746f48ac88123) (w 0x135c46e80e98e3e 0x35840c1c01f1372 0x358213dc091138e 0xb5e04889c700ea)) (q (w 0x1322186c0911acd 0x1c0423585af16d2 0x271c2f38969199a 0xfdc56f43118122) (w 0x36dc3408411137e 0x2444e38ba116d2 0x14c39e8c57137a 0xf0a19cc71f12d2)))))) (q (q (q (q (q (w 0x18b44df847712f6 0x13a42f586bf13aa 0x21ec43281f5176a 0x22b43428805165a) (w 0x270445788a7114a 0x2444e385370e1a 0x115c4db80d70562 0x176401d872b069b)) (q (w 0x315c4de83390b72 0x1dd44e2880f00a6 0x251c0cb8311010e 0xc344e4873d1912) (w 0x14dc16b89b90e3e 0x25a413d89b70dce 0x58404889c70e1a 0x1b9c28f872a84f7))) (q (q (w 0x390216bc091138e 0x251c47c814f032e 0x147c0b085e10ab2 0xc4639a8d60861b) (w 0x1cf40298c570ca1 0x1434186876b1392 0x1ee44b480231372 0x271c38682d7115e)) (q (w 0xd343e143398122 0xec2bc89bd032e 0x17641868623128e 0x179c1d485e10bba) (w 0x22bc3dc85b909ca 0x2444e3870d05ae 0x18b42b842d78672 0x13942f3833905ae)))) (q (q (q (w 0x2444e384c90122 0x24418889c685af 0x32246b0430d89ca 0xc461868091138e) (w 0xddc4de87d7010d 0x2d943b589c91bae 0x2444e38775138a 0x2cb416b830d12d2)) (q (w 0x53c72042d7914e 0xb5c4da855911f2 0x147c0b088af0f72 0xc444a38197061a) (w 0x271c38686e70e56 0x237216bc51f0122 0x1dac4e289c9101e 0xc3604889c70eea))) (q (q (w 0xc464dc876b170d 0x26dc04889c7061a 0x24418889c68673 0x9ec16b83388623) (w 0x16b42cc803a84f7 0x1cd43ba89c5101e 0xb5e04889c70b56 0x1f60e682a900f9)) (q (w 0x9ec49082d71ac1 0x195213dc091138e 0x39dc01d42d79912 0x1dac4e485ad0b32) (w 0xce64d68091138e 0x21944318cf915fd 0x22b43dc8b2d10f6 0x33445788a7114a))))) (q (q (q (q (w 0x26f422b8197105e 0x1a044a38709166e 0x26fc62b85b90b5e 0x300c16b86e70a6e) (w 0x38f4029873d1546 0xc344e289c9136e 0x25a44e087750ed6 0x179c04889c70752)) (q (w 0x24844d683970e42 0x178c0c542d78672 0x1b2436c84f88317 0x9ec16b8310861b) (w 0x164067813484f7 0xc463438d8885af 0x9ec4dd85a51b11 0x362219cc091138e))) (q (q (w 0x26ec04889c71c6e 0x1da45c3434d84f6 0x271c1a6836b9372 0x174c5fc434d8122) (w 0x16746c443818bee 0x2444e3827b1376 0x53c28f8dae87bf 0x173c47385f711f2)) (q (w 0x26dc01186e71372 0xe5c4a389ad07be 0x271c1a683850736 0x248413d89bb0122) (w 0x16446c4434d8672 0x17c423288c10076 0x26ec01189b9069a 0xd3604889c704f6)))) (q (q (q (w 0x26b21efc70d0acd 0x271c0c883df0622 0x26ec19c89210122 0x15241b5431184f6) (w 0x9ec4dd8091138e 0x36221b5c34d136e 0x26dc1b583f98306 0xd3604889c7069a)) (q (w 0x1b9c0a7853f0621 0xa5419c8091138e 0xd340ea88f90752 0x271a188c27b1376) (w 0xc444db809107f2 0x3dc37181b48673 0x26e44da870b170e 0xce428f85490aba))) (q (q (w 0x23e446a8311136e 0xd340ea829503ae 0x26ec04889c70752 0x3dc0da431184f6) (w 0xd845fc43398e16 0xc444e28339128e 0x26e45c386e30a3e 0x2444e389bb0a92)) (q (w 0x9ec58a88f911aa 0x12cc490434d89ca 0x95c0af894702de 0x25a455f83930736) (w 0x5be6e28bf882bf 0xfc036802702be 0x2b405480511386 0x1a24370862304b2))))))) (q (q (q (q (q (q (w 0x7c58a88f9055a 0xd3415481d7098a 0x1cac45787b9136a 0x1b8c3858311138a) (w 0x26ec2a489b9170e 0x2444e384e504f6 0xe5c0b740278a3e 0x26fc1fe83d3135a)) (q (w 0x2e1c371872b004e 0x2c544dc88f90e16 0x2444e3851f0a92 0xc444e2827b1376) (w 0xe02013c4e5136a 0x9ec4dd84c503ae 0x2fe201fc311138a 0x6d2036c381095e))) (q (q (w 0x26e2054c70d01ea 0x272437180950672 0x151c01f88d50306 0x9c03681d511f2) (w 0x9ec4dd8311138a 0x57e04889c7136a 0x3ac4d6870d0369 0x151c0af878d059a)) (q (w 0x235403681d511f2 0x2544e486e3007e 0x2444e380270306 0xc444e2827b1376) (w 0x1c244144027936a 0x222c04389bf01a6 0x2a44d6839705ea 0x14ec373805b0332)))) (q (q (q (w 0x8c4dc85cf136a 0x271404889c7136e 0x9ec4dd80270622 0x1b5c1d5803a807f) (w 0x222c1dd8e270d92 0x195c1cb8c2f1b8a 0x173c4b48b65053e 0x9c4db80231372)) (q (w 0x26ec0eb8091138e 0x25618889c504f6 0x30a0afc29d063d 0x26fa061c2090416) (w 0x2f5406189bd0c46 0xb8c36182b709d6 0x2cb40af83851932 0x20bc45788a7100a))) (q (q (w 0x2544d6870d01ea 0x26c401f88d503ae 0x26d429d86e71382 0x173c4b48b650482) (w 0x271c4db80231372 0x9c18889c50122 0xfe095827b1376 0x47c48f815d0765)) (q (w 0x15dc36c8369063e 0xd846d684251116 0xfc4a3839b0c1a 0xa7c119871f0256) (w 0x26e42e7896916ca 0x271c01389b70046 0x271413d89bb0122 0x25dc69d403f8622))))) (q (q (q (q (w 0x12e401d82ad0a16 0x15540ea88e7188a 0x173c38f803f11f2 0x9c4db80231372) (w 0x9ec4dd8091138e 0x130a013c311138a 0x7542b588e700da 0x9c25f8091138e)) (q (w 0x9ec4dd8311138a 0x2562ae8380807f 0x26dc0118e131371 0xf7a04ac4bf012a) (w 0x26b4373853f029e 0xfc47c84210236 0x7441d48295031e 0xc444e28027012a))) (q (q (w 0x9ec4dd8091138e 0x2fe41da8dc4807f 0x9c04a803f136e 0x9ec4dd8311138a) (w 0x2fa2013c091138e 0x1e6c36086bf0c02 0x34c4538b2d115e 0x2940218976807f)) (q (w 0x10e0b1807b0ffa 0x15a42ae83b9138d 0x6dc4a4881a812b 0x72c2e7875118ba) (w 0x156c08a816d0002 0xfdc6f98ada814b 0x17e40758c5d18c2 0x2b3443d89bd05ce)))) (q (q (q (w 0x26e43f886370b9e 0x1bbc158817f1c0e 0x26fc1898711010e 0x26ec4e380010ada) (w 0xea43b9876d065a 0x173c4b6411b8716 0x26e408a8c450f96 0x1b44db89b5064e)) (q (w 0x456321856d027a 0x24416383910639 0xc8c025411f91f2 0x101410b8855109e) (w 0xbec4d6880901fa 0x1334387811f010e 0x26fc4e089b107fa 0x12e1ea88f90002))) (q (q (w 0x8208fc1cf07d5 0x1ec4104820b159a 0x6bc7078acf0f66 0x53c08f88d517de) (w 0x2444d789c11362 0x26fc38883d511f2 0x6bc51d40218002 0x2444d788d517de)) (q (w 0x32120afc9b507aa 0x287c4908947034a 0x840af811f098a 0xcb432189b511f2) (w 0x21c17d89ad0dda 0x2444d787731376 0x2cb451889208043 0x2bfc2fb887d037a)))))) (q (q (q (q (q (w 0xfdc56d86810d46 0x3d462e8c61128e 0x26b4388802101d6 0x44df808705f6) (w 0x18dc4de89b511f2 0x190c09683850b9e 0x26bc19687731376 0x1adc2b140218122)) (q (w 0x47c340892115fe 0x23541fb84cb15b6 0xbc42bf8c5d18c2 0x39ac18e87b310fa) (w 0x84163834b01a6 0x12c4dc85cf025a 0x1bb431b89bd07aa 0x44df89b71c3a))) (q (q (w 0x26ec32189b511f2 0x24419689af0ee6 0xbc40c087868043 0x1e3457889df025a) (w 0xcb431b864300da 0x1be42a9809112d2 0x2722025c9b709ae 0x12e4db804b0b3a)) (q (w 0x26b208fcc4500d5 0xbc42658b2714ce 0x69424580e901d6 0x1684490814f0076) (w 0x24e471b83850b4a 0x23e404889af1c3a 0x164402584e50aa6 0x7646598b96825b)))) (q (q (q (w 0x55c2d282f102bf 0x1dfc460851b081a 0x18f45b08e370886 0x244000812d0c86) (w 0x4b602584e50aa6 0x4b4010c0211391 0x12e2a9804b09ca 0x864dc801f0041)) (q (w 0x1fbc1448669098d 0x21bc1d88427017e 0xe2c34f88150f62 0x71449089d9128e) (w 0x82402d8bef039e 0x3f4202821708ea 0x14c404889af1362 0x2724375818f07fa))) (q (q (w 0x4b600089bf0bf2 0x5be1d18dd317f1 0x11d449081cf17dd 0x5bc4a380f70afa) (w 0x4b44d682fb010e 0x1b431b818f137a 0x23e432189b50042 0x1dc400089bf1362)) (q (w 0x26e400f89c9065a 0x1102010c091135e 0x2343c985c30b8a 0xa0c23187c70416) (w 0x3143ff88031692 0xe2c083817d01aa 0x2354490817f186e 0x74c0e589bd128e))))) (q (q (q (q (w 0x1b431b89b50382 0x26fc4e089b10c86 0x26bc1a586ef0002 0x1ca459f82b10122) (w 0x333a036c307135a 0x8403689b7064e 0x26e400f89c9065a 0x91c3a740218122)) (q (w 0xadc061834f0762 0xe2c5f182030d7a 0x2064376819b15de 0x22e442a87b9100a) (w 0x13341fe8809109e 0x1ec66f803a80db 0xd8c68885930b46 0x1b44a385d716fe))) (q (q (w 0x34ac46a8921039e 0x213c3dc8b2d1c1e 0x3f4404808710aa 0x25a44e089b10226) (w 0x26fc1fe8091135e 0x26e44db84cd0002 0x13140e280ac80db 0x2354028806f0542)) (q (w 0x5ac2eb8b7f18be 0x1f144a389a10272 0x30fc42580f70f72 0x53c4ec81a5184a) (w 0x1b44d680451242 0x26d44db88f90dda 0x147c04a855f0ada 0x272419687150042)))) (q (q (q (w 0x26fc4b489b9003e 0x8604889af0002 0x251c49080d70235 0x1a8c20e8b89014a) (w 0x121c4d689b70c86 0x1454183878d15b6 0xd2c2e7811515d6 0x2444d78001065a)) (q (w 0x154c0258313010e 0x231c3be40458042 0xb9c4bd80ff0f0a 0xb043f88acd10f6) (w 0x24841c580d71c56 0x7040e585f9128e 0x1a6c31b811f137a 0x26bc39485e71362))) (q (q (w 0x26fc38885910122 0xc1c4d682b10002 0xc4c04380451392 0x1b601085530096) (w 0x2304245813d036d 0x45b089390b9e 0x12c02289c90aa6 0x1b433640218042)) (q (w 0x8602289c90042 0x164423d880f00d5 0x844e38027135e 0x9e01389ae808b) (w 0x1144dc404b8eda 0x271c02589c9003e 0x1de401340218042 0x1d7a013c0211376)))))))) (q (q (q (q (q (q (q (w 0x1212022c68d1b96 0x38ac35086b70656 0x1f1443d88750762 0x210442388190f36) (w 0x18dc4de85351096 0x1d2400089bf070a 0xcf422b8643136a 0x2e9c04380d7035a)) (q (w 0x1c6439e8465008a 0x1c944b4801f1372 0x16b449085a7136e 0x26bc3bd89c50ce6) (w 0x271c01089bb0122 0x5343ee404b804e 0x21d41e081670d42 0x212c423879b0f8a))) (q (q (w 0x26f406b81ad0a6a 0x251c2f584950c6e 0x12c6c38bdf0b72 0x1145d380870cc2) (w 0x16b42328921035a 0x19cc39289b7067a 0x25a44d884570b4e 0x1c643a48001137e)) (q (w 0x271432189b50e7a 0x26ec04889af0ef6 0x26e401389c70042 0xabc5a9404b803e) (w 0x17f429a873f1096 0x26dc06b89b5137a 0x2714321880f18da 0x166449080010ef6)))) (q (q (q (w 0x26ec04889af0bb2 0x7c4dc87190042 0x18dc01389c70dee 0x361c13b8ba7010e) (w 0x1c644b485d91742 0x1dec4e2880f0076 0x2444d7801f1372 0x844dd8027138e)) (q (w 0x17f4172823e80d7 0x9dc0358637194a 0xec2ec8d871742 0x1c6437b800112d2) (w 0x26bc3bd89c5101e 0x271c01089bb0122 0xee00f89b9004e 0xec2d38b9b0095))) (q (q (w 0x1dec4e28643136a 0x9c4e38091135e 0x26bc6b980211376 0x26ec01389c70122) (w 0x178457e40218042 0x11342ec8b30804f 0x12e1d185768077 0x271a035c8c111cd)) (q (w 0xdd4043406d8c82 0x236100808680df 0x21a048c2c70589 0xb1c071409585b6) (w 0x30e06f8086814b 0x21a062c0dd010d 0x1c0404340dd81c2 0x386382808681bf))))) (q (q (q (q (w 0x21a071c703010d 0xbdc04340ff861e 0x456163837c8227 0x21a08dc2bd010d) (w 0xb1c18e411f83fe 0x53e57c8086825b 0x21a0b7cba7010d 0x234c04340db81b6)) (q (w 0x60e1bb808682ff 0x21a0d6ca2d010d 0x1e5404341b79a0a 0x7fe5ce8086837b) (w 0x397a100cdb1010d 0x31bc0434203858e 0x9661638a3284af 0xd7213dc363010d))) (q (q (w 0xbb40434295858e 0xa86163837e853b 0x21a154c2c707b1 0xb1c12242ad8cbe) (w 0xade15d8086848b 0x67a15dc2c7077d 0x78c043419f858e 0xaf616382de83c7)) (q (w 0x2fa2024c049010d 0x7400d84ed0d86 0xb160648a7a810f 0xea163c4bd0159) (w 0xac46e742cd8aaa 0xb7e02d8c0e85b7 0x1a84171cb751461 0x23e2172c7570cc6)))) (q (q (q (w 0xbb6210891700e2 0x146a0afc3b502bd 0xbd671b8b6105e2 0x108403880010e6a) (w 0x1674038873485ef 0x16940af42fb805e 0x110c255877f090e 0x38dc5b081571272)) (q (w 0xbc2ce82f705f6 0x108400085690c7a 0x24e43488bb2805f 0x2d04150816e82bf) (w 0x10e41fa860b1606 0x173c5cb80030082 0x121c255844302ae 0x154411c85a516c2))) (q (q (w 0x24e413b88890e3e 0xa3432640419c6e 0x1e421c80a707d2 0xe741d081d900ca) (w 0x169402084c11546 0x12ac3bf84870a36 0x57c5b0815704f2 0x38dc2e785511272)) (q (w 0x2ac42ce88891796 0x32c201402f805e 0x55e31e806c80cb 0x57e01787491745) (w 0xe3c3fc879900e5 0xd5c06584031c0e 0x2a9413cc49d0473 0x11c454986eb1482)))))) (q (q (q (q (q (w 0x1d52146c1d711da 0x21d445f874f06ae 0x25ac3998a9d1996 0xa345008397171e) (w 0x17dc49f8665079e 0x24ec40f8a7b0956 0x15742cf8a930dd6 0xa363a4859b1706)) (q (w 0x1a4411c83090c99 0xc345c7875d1402 0x1d2440f8a7b051a 0x24fc5568a41154a) (w 0x75c47684710b3e 0x258c49d84ab0bee 0x157454986eb05d6 0x29ea11cc59b1706))) (q (q (w 0x1c8438f8a0104f2 0x17dc0eb88ed0472 0x258c49d84710956 0x57c2cf82eb127e) (w 0x29045c18a930dd6 0x157401782ed154a 0x1d1a0afc1570b36 0xf9c21a80bb009e)) (q (w 0xc34243848f02b6 0x1d8c36c86db0e8a 0xb2c1da82150bf6 0x17dc21080710002) (w 0x174c2cf855d0956 0x13e2cd82250056 0x2ee3a2811b0dbd 0x25c04786971c11)))) (q (q (q (w 0x2ec0ad81bd0e8e 0xf9c2798431086a 0x12ac2fb859f03b2 0x1d1a047c5d30aba) (w 0x121c60c843900be 0x23c6a782ad15b6 0x49c027812d03b2 0x1be421080710002)) (q (w 0x12ac2fb82070e2a 0xac2e9859f0aba 0xcb2027c59b044a 0x13c0e3842100e2) (w 0x12ac2fb80010bfa 0x89401585d30aba 0xc04196404f8b36 0x55c0af8071009e))) (q (q (w 0x21fa017c02f0842 0x1c4010404f8956 0x1334695405f8842 0x209c209408f8a4e) (w 0x173c2fb8d8f009e 0x46e3bf8346812f 0x33aa093c4271435 0x21cc422412d8e3e)) (q (w 0x32320abc6eb1996 0x28620adc4d70a96 0x56c0154085810a 0x2fe20afc59b0b1e) (w 0x57e0af815b0c8e 0x6f62c885a115c1 0x1d72103c247098d 0x85638f87430bb2))))) (q (q (q (q (w 0xaa102c0750409 0x1dfc112c5a10b22 0x166c2c78c908473 0x9e62e782ee848f) (w 0x8ce119836f11ad 0x1352146cb6f0265 0xa8637a8b67165a 0x21244618d5b09d5)) (q (w 0x239a156c7f90f36 0xc6c53d42cb88ca 0xc841bc836685df 0x297217bc73d0eae) (w 0x9ac38342fb875a 0x2a2a135c70d04ce 0xc1e1a588b70b3e 0x27ca187c3a91745))) (q (q (w 0xda188cc05139a 0x4da01bc4db09b2 0x7c53d431381fa 0xd5c0658312863b) (w 0x1dbc51b431f834e 0x17da193caad0647 0x23404a432b9706 0x3a4129406f80de)) (q (w 0xcb6069857e811b 0xa82063c0d3018d 0xf443e8433981ae 0x13a401281f9099e) (w 0x2cb4069885709d6 0xe457241f9914e 0x11644314039975a 0x2f404a434d89d2)))) (q (q (q (w 0x2cb472d865c869f 0x187c6c2890086bb 0xafa1b1c7190002 0x17f405d8bdb0b42) (w 0x37c12b8689140e 0x20fc49c817f035a 0xaa15fc5cf0e3e 0x16842c8815508e2)) (q (w 0x28e4594826886cf 0x1684348802a86d3 0xdae0af89390082 0x22bc0c888050231) (w 0x28e41b483df1256 0x1b7208cc2b101ea 0x4c22a800f0012 0x1c7c2e7880f0b42))) (q (q (w 0x16441b585510b22 0x19b21bac12b05ba 0x2f2a1bbc42100e2 0x1d45de43798b3a) (w 0x11ba1bbc37906ee 0xf141bb437980ea 0x754244437586ea 0xde42ce89070ad6)) (q (w 0xdac4078db486ef 0xbb21b5c5ed0b22 0xc642b742ed86ee 0xdac1bb82ed03aa) (w 0xb741ba84210bce 0xdae002883885db 0x385a145c28b0041 0x20b41748155007a))))))) (q (q (q (q (q (q (w 0x229c4568805165a 0x14ec3868a4f115e 0xba4407891485d3 0x1ba423882b101d6) (w 0x24144838ba51222 0xba4245893885d3 0x241c5ff8259119a 0x16942ce82ed174a)) (q (w 0xc5618a802085d3 0xba41bac5ed0789 0x362c2d2825885d3 0xbb44828b03121a) (w 0xdd45d2890711ee 0x2cb42ce82e90a3e 0x24143868a4f114e 0x16741ba890705da))) (q (q (w 0xc5c01041298252 0x167419b8bca84b3 0x9644d28b0285d3 0x96454942e985d2) (w 0x34c09742e985d2 0x32244b1412f87aa 0x326218bc59d1796 0x2a741c28711025e)) (q (w 0x173418b849f1892 0x2f2c5358a590d2a 0x4a42ce82b105da 0x26d2097c25905d2) (w 0x32241e242e980e2 0x1c8c1284317825e 0x167418b895484a3 0x4642d28e24862f)))) (q (q (q (w 0x1c341d48749062e 0x4bc09485470dd2 0x7ba18bc59d14ca 0x1674581800707de) (w 0xc5c1bc82ed0886 0xf541ae4337825e 0x2a3412a435d914e 0x229c3dc8b2d06ba)) (q (w 0xac4417892b115e 0x34c2a386e90e1a 0xc5c2388129066e 0x32244a94255825e) (w 0x1c34529853f0232 0xea409480d30dd2 0x167452483790e92 0x46612a82ed025e))) (q (q (w 0x4645d94129844a 0x8963228020825f 0x14ec239412f825e 0x16dc52442558e52) (w 0x16446d0425584aa 0xf54192883c862f 0x24009800f079e 0x7c42c884e9157a)) (q (w 0x2b1c0698b43067a 0x22bc3cd811905da 0x1c3439588a7165a 0x36ca192c12f0dd2) (w 0xc5c08c83250b22 0x46417682550b42 0x16740978375025e 0xc2401041198252))))) (q (q (q (q (w 0x24a208cc1190253 0x245a097c00306d6 0x2342176c5b70d2a 0x1c341ef89530da2) (w 0x233c00f82c48613 0x6162ce8184862f 0x24c2192c0fd0a11 0x34c2d284e91a16)) (q (w 0x2e9400f8a5d07aa 0x16744cd8bcb0636 0xc5c1588119030a 0x229c1ae872e830b) (w 0x6160648184862f 0xd601a803d1109 0x242201ec01f0309 0x1d429e853b05de))) (q (q (w 0x8400f803d080e 0x1d61c68ae6807b 0xe8434b86910311 0x14720c2cd070e42) (w 0x1d5a177c513027e 0x7f4010433798fe 0xd7631d802083fb 0x82089c1130041)) (q (w 0x2b6c57543758c5e 0xdde2a985cf05e2 0xddc178848b1a39 0x1e12178c0010aa6) (w 0x27ca077c0ef01f2 0x821bbc9f10046 0x1b0c5fd406980d2 0xc1401043798d62)))) (q (q (q (w 0xdfe467802086fb 0xe065378bbd1815 0x89453c842100e2 0x30d41c040718042) (w 0x1c54112873d14f2 0xe2c18289f28703 0xe044ab8bbd141a 0x29ba182c021070a)) (q (w 0xbec49843918ef6 0x1dec53785a50b3a 0x1c4457287ff16ce 0x453989f30622) (w 0x2424182822514f2 0xbee1be87290b76 0x292c010863f0079 0xe041d189f300e2))) (q (q (w 0x89453c839105f6 0xf601088cf177e 0x1c637a80d30519 0x8217dc2a1114d) (w 0x112421c43058c8e 0xe0631f80208623 0x56208fc11f0041 0x821c8c5e10bb2)) (q (w 0x3a1450d43ab8c82 0xee65a680208767 0x8218dc31b0041 0x19c435343bf8c92) (w 0x169c2ca800e8783 0xf66323874687a3 0x821f3c3151215 0x1b0412642fd85fa)))))) (q (q (q (q (q (w 0x936124835b05a6 0x1cf438f85e10eb9 0x169c2ca8ae086b7 0xa7e14f825a87d3) (w 0x1aa1f5cabf0775 0x19d46ea406b8aaa 0xdc149823e87f3 0x38f4339868d0bfa)) (q (w 0x66c48540378dfe 0x245a0d0c1a112b2 0x245a149c9630336 0x2a5a203c93f034a) (w 0x2492206cdeb1b2a 0x21da207c5810b3e 0x21b2209c5510a36 0x119c1fa44178eda))) (q (q (w 0x28d2211c15f07eb 0x104c0c784e301d6 0xf3c38f8097116a 0x1f3c29f812b0aa2) (w 0x108c1f186371486 0xf1c3a3815f10ce 0xf8e06988ca879f 0x152411481930a55)) (q (w 0x173c23383ef09ae 0x290c1e783c70e3e 0x188c09587470c6e 0xfbe1e387cf0e8e) (w 0x104e34381191125 0xfbc1f9859b07e1 0xedc19443cf879e 0x174c6e2868b0bee)))) (q (q (q (w 0xf1c11884f51332 0xca6209874708ce 0xca425f835d07e1 0x290a194c74708ce) (w 0xf1c3a386430a56 0xede23383f10652 0x18dc521801f082d 0x1d1c1948975076e)) (q (w 0xca61e7888d078e 0x219c01188d91349 0xf1c1e7888d0652 0xfd2194c32907ea) (w 0xf1c4d4888d1296 0xede19488a10ed6 0xf3e01086450e8d 0xf1c1db83ef934a))) (q (q (w 0x7c3b5886c876f 0xfbc1db83291142 0xd743a34329878e 0x12da194c329076f) (w 0x21b44ba802107b2 0x16b408a410b8216 0x233c40784550e4a 0x269437b87190e7e)) (q (w 0x8c41e687470216 0x84436823b03da 0x82085c86d0cb2 0x20f437883df1782) (w 0x14e40f4832903de 0x254420988a1033a 0x269208ac88d1912 0x1f3c102811504b2))))) (q (q (q (q (w 0x2612085c86d0216 0x42e436810b1366 0x2ec37285e51125 0x2d0411f883d006e) (w 0x14c6928c0312de 0x2234644871f12a2 0x964521801f0a8a 0xfe400a8abf034e)) (q (w 0xf2c1e6873d0b56 0x1d1c37f810b0896 0xde43684131142 0x112c01b83151b65) (w 0xde085844508a2 0x1d1c11287791485 0xdc435859d1142 0xf64010403790da))) (q (q (w 0x11142288abd022b 0x48a0f4c10b0896 0x1c7c644851905fa 0xf2c1e4877910d6) (w 0x111443684510f1e 0x4ac2bc810b0896 0x179c0f48421006e 0xc5443541ed8e52)) (q (w 0x7b46d9877903df 0x42c225844508a2 0x6942d2801483db 0x1c2444f80d31c2a) (w 0x1b74075889b0aaa 0x1c7c2e78ca71b6e 0x1e3c1e583c90e7a 0x42c225844508a2)))) (q (q (q (w 0xdc433853b0dea 0x104c435874703d2 0x69643681ed1142 0x11440d283cf1189) (w 0x696085844b088a 0x12fc02741e986fe 0xf600f803c809f 0x812085c0110215)) (q (w 0x1dd4191408f811e 0x12e390804a8463 0x187a11dc70d15c9 0x226410243238e3e) (w 0xee38f803a878f 0x25a03ec4bd00f9 0xe6469240978aa2 0xf2639e873a8733))) (q (q (w 0xb3216dc6f505b5 0x1c7c01342cd8e3e 0xe63868038804f 0x1ae211ccd8f0471) (w 0x1bd425d43d98dea 0xfc629e88f287df 0x1412057c545015d 0x1c3438343f38a4e)) (q (w 0x39e36380e687eb 0x7aa01fc6ad007d 0x36416041eb8e3e 0xb0629e832c81b3) (w 0x2a2196c7111321 0x222417b40a98a8e 0xfe63868adc85ef 0x277a0dac5470369))))))))) (q (q (q (q (q (q (q (q (w 0xffc102441382be 0x21e068808687ff 0x1eb2068c2bd11f9 0xa5c01042bd8a46) (w 0xa6614c8020852f 0x8214dc29b0041 0xa8c01041fb83f6 0xa9615280208547)) (q (w 0x8220bc6290041 0xa9c01044238c6a 0xa3e1478020854f 0x82031c0630041) (w 0x88401043038606 0x87610e80208443 0x122010c0ff0041 0x7b4521404981c2))) (q (q (w 0x46415f40ff83d2 0x6943a380ff1142 0x111422584510f1e 0xde01b886d0216) (w 0xf3401b82b71125 0x21b40d2810b0796 0x1dac01bc74706ba 0x45608a885a81ff)) (q (w 0x22820d2c76d006d 0x1db40f741e981fe 0xc6c52141ed806e 0xdd444d41ed83da) (w 0x227c3a3882f0e12 0x2cb420c41ef83da 0x215c30184e8856f 0x229c596853f01a6)))) (q (q (q (w 0x18141ea8114857f 0x229c01f8ac1057e 0xdc377853f03de 0xedc41e81ed113e) (w 0xfc1128a42807f 0x3fc52141158e8e 0x69452140ff879e 0xaa418641a5879e)) (q (w 0x173c6308db70b3e 0x152426b81ed0652 0x3fc450811510ce 0x64c11441ef8e8e) (w 0x57c26b871f0b9e 0x69443581ef0a92 0x45443380ff1142 0x64408440ff83da))) (q (q (w 0x14cc2eb895101ee 0x32c2dc80ff111a 0xdc1ab81ed113e 0x167c00a83cf1486) (w 0x2e3c1bd8892822b 0xd5c521870b0a66 0x5418683cf0196 0xdc08a859f014a)) (q (w 0x22340f6889f0652 0x69443540a581fe 0xbf444940a5814a 0x224a08ac0371c0e) (w 0x227c1c283951c62 0x64e07f888d03da 0x45419e82a50775 0x20140c9879b0e8e))))) (q (q (q (q (w 0x22343858db8822b 0x4544a8419381fe 0x64c45787b91532 0x54065876d10d6) (w 0x157c52185f30b3e 0x7b444f80a50a3e 0x5607f888d006e 0x96452140a583d2)) (q (w 0xdc3b9886b014a 0x216a00ac0151142 0x6bc1fe88b1045e 0x10fc189884312a2) (w 0x226c387852701a6 0xd2c07f888d0002 0x5443387731142 0x29601b81ed113e))) (q (q (w 0x21ac052837d1125 0xfc43340a584b2 0x2945214015802a 0xf3c5214015802a) (w 0x1db4094886a807f 0xde01f8037002a 0xfe1cd888b12e5 0x184c26987af112d)) (q (w 0xff443d85330206 0x2242052cacb1306 0x73c63140ff8dce 0x21c0884103854e) (w 0x229c59688af0f36 0x252043c8ad105a 0xa9c163409581c2 0x1b24061806e8223)))) (q (q (q (w 0x6b4742406f8db6 0xa2456c87ec8187 0x4e404f8d330032 0x1ffc3d9869d0562) (w 0x28041c28241153a 0x2cbc6db86f50542 0x178439e898717be 0x3a143bd80c30e3e)) (q (w 0x2f2c4d28a411436 0x258c066853909ca 0xb543618b3a813f 0x1bd400d801d0032) (w 0x412c8a128033 0x762c181508037 0xac473d8b711a7d 0xa6c147823e8187))) (q (q (w 0x5461a58e06822b 0x29ec44783fd0d9d 0x35ac173419394b2 0xe141bc81a58d52) (w 0x2a242e7871f148e 0x2cb41d48e851746 0x4cc3d88acd0f66 0x1ecc596808f14f6)) (q (w 0x4ac20381c90266 0x93c11641e9927e 0x134400e874f0f7a 0x30040b3816b0d76) (w 0x6b455883510dda 0xe241c5838712c6 0x26941bc81e9034a 0x2b3445c87bf154a)))))) (q (q (q (q (q (w 0x29ec5b383ad0f62 0x4cc3d98b2d011e 0x24fc09581c9080e 0x23e1d48b9e803b) (w 0x27d20f4c01f1231 0x1db40a941ed85fa 0x14fc2d48a5e82a7 0x29340ad85971ada)) (q (w 0x14cc2a38a5f14de 0x1db420441ef8a7e 0x8be27b822d9516 0x242c127c0b10811) (w 0x8b2147c30503de 0x14ec52f890b0b56 0x7be0f7828f149a 0xefc544422d9716))) (q (q (w 0x2a1a15fc1ef051f 0x9645078771044a 0x16ac45142c79512 0x293429e8a5f058e) (w 0x2a24116890b057e 0xefc52641ef83de 0x2a2c07481ba845b 0x2320ddc4d70eda)) (q (w 0x1db4545408d89ae 0xfa454542bf89ee 0x26340dd876d1a76 0x2a2a147c28f057e) (w 0x147c3b681bb0b2a 0xa3c5c580b514de 0xc1405840b58a3e 0x297c5c5853b149a)))) (q (q (q (w 0x35b205ac409016a 0x2a2c13085a70646 0x2a2434d815b0ed2 0x6ee5268a0f04b2) (w 0x29340dd8305150d 0xa3e1828a4c8377 0x96454485470375 0x283c05a890b0a3e)) (q (w 0x4bc1548dee8377 0x11fc56485e11ada 0x1be426b871f1aea 0x1072097c0010076) (w 0x67e2218def033e 0x1774243879f0b65 0x1be426b819f1ada 0x4ba0cfc0010076))) (q (q (w 0x2a241bf819f06fa 0x7bc28f8a4d0a8e 0xefc097c0b51216 0x2a243b681ba833f) (w 0x8dc545419f833e 0x4be097815b033e 0x14c40cfc22d1511 0x242c0978a6f0a66)) (q (w 0x14f40cf412f816a 0x242c0978a5f0a7e 0x134467f40b5816a 0x67e1a28ddc825f) (w 0x6ee18d822f1511 0x260c59a41ef89f6 0x19a40f98606845b 0xdd4540422f8dde))))) (q (q (q (q (w 0x17646b642a9950e 0x94437e83c919b6 0x24ca15fc98d0586 0xf5427480d70642) (w 0x982163ca7f016a 0x9441638a5f0a9e 0xa8c1dd4261857e 0x238c1c28933039a)) (q (w 0x3d40548ae505b2 0x1ee459682611216 0x28e445788a7100a 0xb0c6448959016a) (w 0xafc53f86e5131a 0xbf44fa870d09ee 0x24cc15c817a84c3 0x3d411b832114be))) (q (q (w 0x1c34130830b0402 0x108c52682fd13ea 0x283c644895904a2 0x1da454584f70162) (w 0x37ac1f3417b950e 0x27d451c88af100a 0x2d43cb8e77070a 0x1c2464489590e3e)) (q (w 0x5ec54084f70252 0x283c54387691516 0x3ac69b42018162 0x24cc06582d91256) (w 0x22bc3dc833d06e6 0x297a130c0b51b72 0x1bfc0c782f307c6 0x98466d83bb0d9a)))) (q (q (q (w 0x1d340c4827104ea 0x32244ac871f072e 0x2a0427b81290e12 0xb642d689328313) (w 0x1ee40c489f501ea 0x93c4858db9115e 0x1c2409482011ada 0x25640bd8a810646)) (q (w 0x283c54584f71912 0x2d454380b10ed2 0x214c126892a8163 0xb644bd838d071e) (w 0x17e407a82b115ca 0x22bc3cd87b9100a 0x229443d88a71582 0x4a438686e50e56))) (q (q (w 0x14c4648c5714fe 0x1c7c154878112b2 0x2a0c515873d1912 0x2c434d80b5131a) (w 0x5ee27b87490752 0x7b20c4c47d0da5 0x14a0bdc3e702f6 0x7cc53f42018e3e)) (q (w 0x37ac1c6835d19fe 0xdbc12e802712b2 0x304067893306be 0x381c15883411752) (w 0x22bc402879b0252 0x242c17e89f50e56 0x2a0c515833d062a 0x2a2c37180b5131a))))))) (q (q (q (q (q (q (w 0x9361ba8a810e12 0x238c40881b5051d 0xe141528b3d0776 0x201438486e315ca) (w 0x22bc3cd89eb1266 0x6d615880b51472 0x6d407a8ae912b1 0x2a044c689eb1266)) (q (w 0x1e6c158871f06ea 0x6d605a8a39115e 0xf9a127c71f15d1 0x9340f68129036a) (w 0xff414741b59516 0x1b8c05a872b07a6 0x242c1ba8a810e12 0x27d20f6ca8b03de))) (q (q (w 0x6d453781ed02a6 0x54e0bd80b11516 0x336c0b784650089 0x11606f873d0ce6) (w 0x16b46b68a550429 0x13dc499880f0d36 0x203c11b417b9516 0x5ec1a48338836b)) (q (w 0x1cac45381b514be 0x13dc1ba8a810e12 0x283c05a86e91516 0xcc44b785fc82f7) (w 0x5fc12b8a070dbe 0x35b426e85d91892 0x5ec0d680df008a 0x1cf4407871f06ea)))) (q (q (q (w 0x283c3b68a8b09ee 0x2c64c680b102a6 0x5bc648868d0429 0x804407871f008a) (w 0x1c006810a82a7 0x15e4087898a8217 0x18520bdc03b083a 0x232c4c583f719b2)) (q (w 0x14dc3848bf1019a 0x15640878aea82ff 0x282c0bd817f11fe 0x176410a85950d02) (w 0x77c49384df0e52 0x36fc29a410f8c22 0x35c29b83051412 0x32442d380451416))) (q (q (w 0x1c7c38485f9021e 0x42c1ae8a110dca 0x41440781df124e 0x10a43ee4105806e) (w 0x21ec4168ced03e6 0x22b4596865d10e2 0xf542fc88a7114a 0x29c0ed83ea821f)) (q (w 0xc5410e8221053e 0x16b4232846d054a 0x42c0bfc2010ce6 0x1c7c39e83990136) (w 0x41640781051912 0x36dc2ca830502f5 0xdc08280130bb2 0x416407873d0e52))))) (q (q (q (q (w 0x31241c283590475 0x19c188417b81d6 0x24091806787ca 0x17642f085110a1e) (w 0x5ee002880f02f6 0xe4419d813d0521 0x1cf410085ad16aa 0x28220dac6731892)) (q (w 0x28445098a0b021e 0x115c2d381b503b7 0x2f7c2ec81230012 0x201417383851892) (w 0x42c0bd872b115e 0x22c3748005101e 0x5ee07582b10e1a 0x242d380671565))) (q (q (w 0x147c40785d90a22 0x169c1828ab280cf 0x29820dac80f0012 0xfdc1f48a6315fe) (w 0x22040da803b1a76 0xe14340823b1002 0x1c3438f8c491742 0x48a0dac5370a3e)) (q (w 0x5ec0da85e100ce 0x42c3ba877901d6 0x1400f80c90ed6 0xe6404d817e80cf) (w 0x336c10081da8137 0x24365872b08ae 0x4b44c5851d1566 0x203c38f810b083a)))) (q (q (q (w 0x1c3404583050dd2 0x1c7c39e809a8247 0x10a46bf409b901e 0x5ee2fc86a107c2) (w 0x28245db8ced1426 0x20b404d8a111416 0x22b45968ac110f6 0x2acc39588a7114a)) (q (w 0x2422b85a7060a 0x19c09185d90bc2 0x42c1ae880f0e1a 0x1dac00f80c9020a) (w 0x1ba405887790eea 0x322404d40678116 0x262c17789fa8137 0x176426e871f083a))) (q (q (w 0x27a404d8009060a 0x14085880f00ce 0x1dac00f80c9020a 0x2bfa002c0b10ef2) (w 0x385443d80eb163e 0x36e40ce80d3114a 0x19e29b87090dd2 0x2d2c08b841d1315)) (q (w 0x282a091c5d909ba 0x48c47f80670b2a 0x2a9c3408a13129a 0x176410a804b171e) (w 0x12e16e880f0e7a 0xcf4033c2fb1b71 0x2040fd829b04b6 0x14dc3848673083e)))))) (q (q (q (q (q (w 0x282c2d6892701ae 0x126c2f540818b4e 0x2cb44328cb100ba 0x22b408780f301da) (w 0x36e40578235114e 0x2042dc8bf711fe 0x1c2429b80d7032e 0x284c6638a0b124e)) (q (w 0x1ba400b8a051422 0x16b42d3845705ba 0x42c407804b0012 0x83402580090136) (w 0xd74407800505ba 0x7c06481050216 0x2c43bc87750ed6 0x1cfc5b28256800b))) (q (q (w 0x60c02280090bb2 0x17f400281ad01be 0x42c1ae880f0e3e 0x1dac00f80c9020a) (w 0x161ba80b10ef2 0x11b407d821d053d 0x19cc2d68b5502b2 0x1cf41cc8c89088e)) (q (w 0x241a00bc2010e3e 0x255415883f9062a 0x14d2025c6e913e2 0x2d6457f8a51156e) (w 0xb9c075898b07ee 0x22944028b2d10f6 0x1c3451c88af114e 0x2c82040c51f0562)))) (q (q (q (w 0x21940fa8cb10b82 0x22b43428b2d10f6 0x1ba439588a7114a 0x26e0cb85f90e12) (w 0x27e463d885d124a 0xc0058081041a 0x1cf45c783750062 0x6dc1c282150d02)) (q (w 0x1c7c285851f1892 0x2432001c5d90b32 0x24d40cb8c85062a 0xc4ad8aa71632) (w 0x1cf45c78c890096 0x1c7c285851f070a 0x166462481b70dd2 0x5c00785d90b2a))) (q (q (w 0xd74002800b101e 0x1dac085801f0192 0x281a001c0b10ef2 0x1cfc624841f066a) (w 0x1d4c013800f0b5e 0x203c38f86750ce6 0x82411e826c802f 0x1f7c132826b04be)) (q (w 0x21ec07f83430f16 0x7cc4028b2d0542 0x36445788a7114a 0x1c241588a3906d2) (w 0x331a013c0d70bf2 0x249c06b80270136 0x2814018853703be 0x28441ba8a13142a))))) (q (q (q (q (w 0xf42013c80f06ba 0x77c00b4031901e 0x9c06f81531682 0x17f400180311416) (w 0x203c1ae800506ea 0x42c3bc801f0192 0x9a2001c0b10ed6 0xe3c12487b316ce)) (q (w 0x321414684fd071a 0x246415d819d01ea 0xbf450182b1062a 0x58437385371552) (w 0x13942de824f12ca 0x13942d881290216 0x1de43b5800319aa 0xc5448c40058162))) (q (q (w 0x33543b58545002f 0x23bc1c28b3c804f 0x32a44b280a91bd6 0x2ea4065833d1282) (w 0x22bc3cd880506d2 0xc637487090e56 0x4b40ae80470319 0x93c2bb811d0e8a)) (q (w 0x259466b8cc90736 0x2e38f800b0216 0xf7c6f5838f089d 0x7d40f9800b033a) (w 0x50c01888050192 0x246450188af0562 0x4a418a82fd0e56 0x1c241528aa9148a)))) (q (q (q (w 0x3354013830514b6 0x7cc155400b8ed6 0x37ac01880c1071a 0x3d43848aa9148a) (w 0x2a54512800a804f 0x2e3b58a6d06ba 0x1dac0058375153d 0x160588003000a)) (q (w 0x2e4b28cc9007d 0xf7a01fc3171b71 0x2014374819d004e 0x7d43848a97115e) (w 0x2502013c5450062 0x2c12780eb015e 0x50c064802712ca 0x2a5c2a28cd50216))) (q (q (w 0x10cc384876b14b6 0xdd41828a95153e 0x3354152876b06ba 0x4a40588003000a) (w 0x16058800319aa 0x2e2a782f915d5 0x33543b58005002d 0x3a1a001c0030162)) (q (w 0x1b9c042854107be 0xf146448961033a 0x1dd43bc8a191856 0x4a406980b10006) (w 0x1dd43bc8a19122a 0x286418a80030162 0x2c43ba87790006 0x5e5818252800b)))))))) (q (q (q (q (q (w 0xe142a783f91229 0xabc129879701d2 0x258438f873d0dbe 0x1b9426b86ff1912) (w 0x94a013c9ff1522 0xbf4013403184a2 0x29a400b80310bfa 0x286461583c5000a)) (q (w 0x1dd43b5810b0006 0xd3a001c0b10ef2 0x5bc14e815504ae 0xea41d6861b023e) (w 0x163a4810b0dfa 0xb3c70a80f306cd 0x244c6ed8195074a 0x2cb443d800513fe))) (q (q (w 0x22bc45388a50f36 0xea452b853b149e 0x9dc34086e71542 0x11c42d2893d1c6e) (w 0x1c2449c802b090e 0x16442d08c3d1536 0x7c06485cf0e3e 0x161d587770006)) (q (w 0xf6406f816f1681 0x1a8433185a5127a 0x1c2452788a71582 0x24e413b87490216) (w 0x7c06487771c6e 0x5e1ea853b0006 0x5c54d82511b51 0x7c06485cf14ae)))) (q (q (q (w 0x1ddc0028a910006 0x87c1988336802f 0x60417a8027874e 0x164462e8411187a) (w 0x8e42a881bd0b42 0x1d240858005002e 0x1cf42e78a690752 0x1ddc71b893904ee)) (q (w 0x16001801f0192 0x1340308dc9006d 0x4c01b401789be 0x1644023c009001e) (w 0x136407804b8b42 0x1400f80c90006 0x284408c8aa6800b 0xe5c08c88fc80c3))) (q (q (w 0x27e2040c003074a 0x1c243868a130d0e 0x9e409e8c5c8137 0x24e45b084870aaa) (w 0x2a6001801f0192 0x36e4033835303f1 0x27a2057c0cd0dce 0x6441ef8679030a)) (q (w 0xa740b7894d1682 0x282449380cd015e 0x2c0c37e8a05142a 0x1c7c3a4810b0bfe) (w 0x2d84238893904ee 0x32471b80810136 0x2be3738003003e 0x180c08c868701a1))))) (q (q (w 0x2cb456084e9176e 0x36e471288a70d0a 0x2c612a80050006 0xf5408c868713dd) (w 0x1cac4538871176e 0x37c0b78b410cc6 0x1b9c05780610162 0x9dc2e787490216)) (q (w 0x24e4002809b0b4a 0x38dc054808104aa 0x186001801f0192 0x282c08c868713e1) (w 0x26e128804a8103 0x324002808100c2 0x2c003003e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,1835129),(2,1139542661348786297),(4,119860593524869),(5,623988883115879604343081566332),(7,119860593524871),(9,119860593524883),(10,80273342496821),(11,311735538557995516332089481682975127183502),(12,210467942521307869116020891653),(13,16710942784),(14,5030423855268892902022241113546774),(15,2072663),(16,1253428),(17,8120885333),(19,42041906573286160531211430751028756638),(20,20770972434753861260879126160298131476),(21,131956026753228),(22,73752444949314404957331604),(23,72543851171088151530864760),(24,1139542662623977685),(26,99136381775375726545264647),(27,9798992004),(28,11437526295343385714695),(29,1035948325315731656),(30,16980582614),(31,299617156545379324476923486233),(32,5132043910464266230855434606395544),(33,569512871704852527901645709457),(34,9335160519310276050996),(35,14631420108),(36,4990062089060363706730321932353588),(37,16980385998),(38,139104395993303),(39,123709689569481),(41,9335160519309470965922),(46,21763099804354644795244548),(47,16711950537),(49,9731907717),(50,287228385538451353318900080665),(51,36574359871307428468793364),(52,10268844169),(53,1013428127551463577),(54,136354811420792),(55,1130498624762978356),(56,217903138801741746367543582742),(57,47189743978921096183509524786616369169),(58,11437373171306787676191),(59,1207024624592855044),(62,8892253987565024190600),(66,131948912115776),(67,7646755649265298264867522060951557),(68,389300641935207681905832873525591345864708),(69,1491011),(70,1139542661617344725),(71,1117024663345496129),(72,837769598262722613),(74,7859159749997756579892),(75,123709488177312),(76,7449862207),(77,139103724904663),(78,472928157065787804300762882068),(79,23112760194056318374187030020315855992343041859597),(82,4605268598773444692211625389576671958753550340),(89,11400231966485950660616),(90,15033172057),(91,6936696433976968110220),(93,9076897086833086128180),(95,14942159953224739758086),(97,250090487439872557020600279045),(98,117107988783156),(99,6287839156976330528628998995689493),(100,14362288214),(108,3726683702385613094917),(109,968361341596360756),(110,117107988668468),(111,16980549684),(112,16443416628),(113,16443547700),(114,1013431976446238880),(115,9039940546092263465160),(116,1139529467410661583),(119,14351864157159685283844),(120,1085469776657268881),(127,12544330954061622968339),(128,129660504112334830194294803),(129,8892344039765556953224),(132,1906764406486521671394827677384724),(133,1335420),(134,51177306289150289321057413483997577222),(136,8892253969422276984968),(137,1499188),(138,132503634845858),(140,139103321989175),(141,74961702819324609671962744),(144,1035945576267456614),(146,1080969473886527512),(147,5679688765314820223766069048975380),(148,1581108),(150,999917329072046230),(151,28317776302992226065708179424734441930310205775876),(155,2535519096039289704697708442468372),(161,113945058924322584747499545),(167,134698496884788),(168,11363757335096324431892),(170,6896306499370463381959342223949830),(171,309517654618958853192838250516),(173,118211795869897),(175,123709488275657),(177,126457260597391),(178,693273021577825671729526317081),(180,136903425425472),(182,120411020517526),(183,1139514621251829812),(187,84628312650749450949697556),(189,17979801889247713653753706506142873347234615668812499022020674),(190,26296534901074886576562205),(196,1085497266461532336),(197,7637807818416556523665),(201,6937198167393267421107041014636569),(207,11363757363134139375636),(208,1008893188150665249),(210,6896786814665429137180292183932948),(213,84628054328774026156212231),(214,9335137987015602331700),(221,123159664861280),(222,9335065929424181977250),(223,9150485859658302169097),(228,9150287705672744869909),(240,1135039057694236696),(241,138548733771828),(242,9298172442926566572048),(243,139104932954300),(244,83571205922840),(245,9039940547741530906824),(251,1315079681447600132),(254,15369347237),(255,7859209280796557885492),(257,8264825944947502260245),(258,8322211925),(259,13134604253569890000941),(263,623997346740436647506983157916),(264,131956496515229),(265,1135039061854789718),(266,15973703895),(267,31133086873885328309272601),(268,623989790068512244248981659801),(269,9187455935386055524416),(271,864796144030818462),(272,137),(273,136352394838070),(274,2040049),(275,51177306289149382257757807293560307716),(276,9076811516241478590662),(277,139101174472756),(278,983027758150590121552694681609),(279,13134644785966536368173),(280,136347025940567),(281,477897147109524877472645136524),(285,11437526295343385714710),(286,13208400238163494690863),(287,102266259734690),(290,332153477494243710764112688966967449649205),(291,1013427027972718656),(295,8892299023561633554589),(297,139104328786126),(298,954873082366861401),(299,9335052405979439415348),(300,2040001),(305,5679552582540143070730149832106004),(313,279805582334160582745973317657),(316,1013428677844263072),(317,6420241645857945133108),(325,12953460911),(326,2352977409606350870395089460576276),(329,9150296712871999447073),(330,8855121764102300934165),(331,12953460909),(332,11879686289),(334,76473634920157580998467636),(336,15384980920974245797908),(338,16174817457),(339,16174686353),(342,765084727490359029293956694036),(347,126034243333491482144710681),(349,9297843628468399939605),(350,3800484190580992712726),(352,84627943648315083336130577),(354,16644751446),(357,1013428127417245849),(358,8486515704233505390745),(363,84628054328772926644600837),(364,84628054238688839737745430),(365,11363577188362450542621),(367,84628054328772926913060881),(368,1022571721710189153153811210295),(369,13171430178925127639065),(370,42041906573270439883460536296846630937),(372,136904298790984),(373,74962256266691065784033400),(374,1117002668951937109),(376,9187559536327413719223),(378,76473413563732299668332727),(379,76473634987719826712289437),(382,1581239),(383,126458199482487),(385,1499289),(386,1974473),(387,9298118332651164639285),(388,33233904871903579386795993982736474132),(391,138555110064193),(393,2535519104199723463555937063870484),(394,1581209),(395,113944985137345190397648921),(397,2039961),(398,139104865665144),(399,309514329519489523862856769561),(401,131956832166103),(402,232759326963731764560974258196),(403,1117024657037074519),(405,74961702823832060542845048),(406,255042247154292218702101422087),(407,130870721258093759498174490),(409,1130533811484336284),(412,15384980920974245797917),(415,62871780364728738858016904),(416,93091900341310668878880793),(419,1117016416471720056),(422,462830544345350766277167711999299728646164),(429,139104194584735),(430,1974501),(431,869298643609600157),(432,132505044263071),(433,626472924366119513522418909340),(434,900803496478711895),(436,4464508412845046923284),(437,819742003801809029),(438,127008694296766),(440,15975740603193746694169),(442,1974503),(443,963886880704634934),(444,26599504207715547327152148),(446,2039991),(447,2039860),(448,2040037),(449,1008911878036791392),(463,103366958002694579468787734),(464,105015642783906),(469,1876169),(470,11363577191111229612061),(473,1117024661869101153),(476,106115355779234),(478,4990042282019735149658621567631494),(479,2040009),(480,8892402626147359522989),(481,32039670540121858879045636),(483,12544222867120810532889),(489,113945058924322584546172953),(493,869291495843684413),(494,299617156065606323433506021398),(495,299616551602705523318307627028),(503,13023797679539423191069),(504,841887784256970507512711421961),(505,37782510923167361879416857),(506,4464508416693471977510),(511,17614056011622515865813131335651729439),(513,287228385538451353318900047892),(514,3800425643783823237127),(515,9150287705672744706081),(517,136905304703040),(518,299617155512244546264860188697),(519,4564069578288950713759561679101977),(520,1103503968993730758),(521,5050924174965510926899779906846852),(522,74357129229057803783684231),(523,1892581),(525,36573253062146761549062175),(527,1085489568269303970),(529,1892553),(532,7261914762440181370545341903478852),(539,136904230830134),(541,725163659088871452),(542,103366958029716727928602697),(543,292180448775620523464566497305),(553,6937351638406315094647375644778527),(557,15385039469420347007053),(559,7383638928809866882729763399893012),(560,108211478892374874439426127),(561,126035128835749417312296977),(570,170159794741748499914795756004939950899208),(581,1076479072627450006),(582,136904230830144),(588,123314603042287727034376258),(591,139103724904655),(595,99135643847059385736175621),(596,307041168638461097597651427356),(598,8376890211578125316253144548843529),(628,1531272257522401300),(632,1842030525603495980),(638,84628386424209449414762518),(640,37783433354946639397535773),(641,12617996333166656798742),(656,123709487784083),(658,106115691282553),(661,12886237305),(666,12544240887016878317588),(689,37782178872765186451062813),(690,1117015317564457080),(699,135254628614303),(701,1950122964242849814),(702,255041944922882352690147565590),(704,4464503908144431472665),(710,71116233338163040485664876147972972564),(734,138552828133500),(749,2352920464969080453205648971374612),(756,136349710483510),(766,15436906723),(772,136902083084342),(775,9003074083391570288804),(777,906280312082370396164899586118),(781,13208364209364797939719),(782,138554371768492),(796,864791192402796598),(809,15827828880634030923796),(814,15385039469420346941476),(819,13134644785966536564809),(831,1135037413527748797),(835,139103321989303),(844,1080995317645164718),(847,124824837894019089818902550),(848,13134568225872584286281),(853,4538385486423549190217),(857,12618126937555850543126),(871,103366625961301252495368217),(874,2292130184725031881100656864534536),(918,881501563836122166201543983108),(919,126034243319974085320417305),(924,1139536612759691426),(927,76473634987712128990503090),(945,15973728446),(946,9298185943824139460677),(947,99135164195684672134651909),(965,1787965337157812228),(966,123709488275606),(971,139104731390142),(972,3514653),(973,3547445),(979,3481873),(980,93091900341327161687711773),(981,1751958533056086060),(987,3514649),(988,3547417),(993,10268180532),(994,3547421),(995,3514655),(999,1335320),(1004,3350823),(1005,126035017979635242799349786),(1007,1783483730447679532),(1018,3449141),(1022,62870636653085369849487502),(1026,3547447),(1027,1134990676565172248),(1031,139104395911375),(1033,9335169511116435325048),(1036,3547457),(1037,8486484173537817460935),(1040,9298113859841822761049),(1044,36574359857767490179465224),(1046,3514697),(1047,1693419988264329241),(1049,37783396371370006756433945),(1050,51177428023221085793878941840464576518),(1051,3219821),(1057,26297272838395678129823769),(1060,3514709),(1062,1117009262330716185),(1065,14499438108649850052614),(1067,13909241395077011767321),(1080,15385071001764765540420),(1082,3481957),(1085,3383655),(1089,8892344075504450134176),(1091,1481732661621325844),(1092,1966243),(1095,1117010368754556953),(1102,124826092412252981700476978),(1105,138555176222816),(1109,864774699728379928),(1113,1135039059707306038),(1115,1134992872366907445),(1117,419247152002633912475140212974032112369668),(1120,118761685917903),(1122,1117012568181407864),(1138,84628386424209449347653654),(1139,1013428127618572441),(1140,116556353404993),(1146,15385147562958430838861),(1152,9335133491666339160270),(1166,124825649622825824359596054),(1173,36574359871293684103659540),(1179,56494542842842836025010933151085830150),(1180,139104194666711),(1181,1117016416941883512),(1185,1032478869355378396349382189109),(1205,127008694198462),(1207,139104396026044),(1208,10330613570575056158737),(1211,1035942826683719814),(1213,108210298300759652438523911),(1223,8892344075504449691793),(1225,287233222164179615407499583508),(1227,886453928529969478109955014679),(1230,963886881912594521),(1231,13208364209366677250121),(1261,1126035162746445983),(1264,1117010369560707136),(1269,11363757328498918924313),(1278,130856783372447),(1291,1085494518890291359),(1295,1013428677374107793),(1297,299617156065646868476146737177),(1298,138553766912117),(1303,999917329071923353),(1304,12544240880419002884121),(1306,26599504284276740992450580),(1307,136347764326487),(1308,1693419986250817589),(1309,26599504284276740992434184),(1310,1117024661869101143),(1311,62569032400989367489888392),(1315,139104731513022),(1319,1693419988264329289),(1339,569520428339955512702639071392),(1375,106115691282594),(1376,3416421),(1377,232759326963731751916120752136),(1379,11363577188362450542617),(1381,3383639),(1382,3383607),(1384,2393542229418190921537392270819348),(1387,217901628124150118095859662856),(1389,15973728467),(1400,1013428677844287623),(1401,11363568183911840456729),(1402,10268639296),(1405,9297884160865784561694),(1409,9335083943823094063266),(1411,9150310206077084893214),(1413,8053587992),(1427,84628054292730935486103572),(1430,3416405),(1433,10268180534),(1434,14647043593583743614985),(1436,2793757),(1438,8892199942722308776081),(1441,11363577185613537116185),(1443,103366958002694580072947734),(1451,262470492037476332793191841836),(1456,9335133491666540486862),(1458,8892330560855733534882),(1459,3416373),(1464,2793781),(1466,2924885),(1468,85770229178396),(1471,132506050748575),(1473,1117016417612955768),(1474,11437512784544503373843),(1476,1013428677374107801),(1488,139104731644126),(1489,138555110064320),(1492,11363716799950899028004),(1497,1139547060267761784),(1499,8412616123095850721344),(1500,136901411995702),(1502,136903560536150),(1505,37782178881774034973245469),(1506,138554572800097),(1509,1139547059529613432),(1513,232759326963731764562383650841),(1514,12544240882069076066377),(1516,8191196629828961018006),(1519,139102650876063),(1525,2695449),(1528,864776896871931929),(1533,287228688618555550912372457492),(1535,8302007728900203356305),(1545,9297978755151536250903),(1552,9002984003701568995476),(1555,2150128559605231334346751075393563),(1560,292188911588502819581324345364),(1561,9150233644881338966041),(1563,11437373174605322559519),(1565,1785050137593111554417577196421128),(1567,35062649189963331958652948),(1569,72845344589573134576918664),(1570,8892344072205848141984),(1572,139103120842942),(1574,1135043453593198689),(1579,1139548160853319868),(1580,8855401035659521876039),(1581,99136086568917154631196689),(1582,1013428677844189334),(1586,13208413748962578186278),(1587,13208332683068834390054),(1589,1117002664724062233),(1597,106115690315806),(1598,84628054382804577703632915),(1601,9335169512215812751480),(1602,2352977417162469306897847113949204),(1604,139102650900639),(1605,76473708774682374568378488),(1607,136353804632183),(1609,126456051982423),(1612,93696104730988573316341785),(1613,13134644792563942072388),(1614,9076883573834039787682),(1626,1004420927289032734),(1634,139102650818719),(1635,7932964710997578661918),(1637,13134604257418516668484),(1640,84628054391829918900232200),(1652,13909331475868001411140),(1654,12544308437712955416644),(1655,1139547058992291960),(1663,3456759802610970293228846808983953707041439748),(1670,217897093988108668594492219400),(1678,1080995317645164735),(1679,1117024657037074497),(1680,1135026966690889852),(1683,105014904504479),(1686,1117002665260949529),(1689,11437445232199360462895),(1695,12544240882069075599365),(1696,1076486768202145926),(1704,1139547059462455416),(1708,623994626362140554120622637228),(1716,108203214796074095909396553),(1731,139104932839614),(1736,262470492037476332790507159556),(1747,132506050871471),(1756,1693419988264353845),(1762,132506252337342),(1768,130856984756383),(1773,1013428126947401881),(1776,93698872323617310477033496),(1779,26297272838392929216364569),(1781,93696104730988573517668377),(1788,93091900179186579986096153),(1792,9224480054319941140686),(1795,11363757332347545362452),(1798,1130525566757953671),(1799,84628054328779523714367505),(1804,74961702828338958436638872),(1805,711654505246302225),(1807,1117009261793714201),(1810,954848886466486293),(1813,11363577191111095369757),(1814,138551350993009),(1816,11437373172956055117849),(1819,139103322169534),(1821,84628054139606348796665864),(1826,900825486174462024),(1828,74962293160180313788874872),(1841,124825391300854247923982358),(1846,84931097575543061594292246),(1849,136905304703000),(1858,136355548766273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac6ed8017004d 0x3a446082770e7a 0x104449c804b091e 0x154462e81810b9e) (w 0x38dc3a4810b037a 0xbd40204017812e 0x14025849f002e 0x134001801f0192)) (q (w 0x16001801f0192 0x144a00bc1150d4d 0x167400240618312 0x22dc19c40058006) (w 0x9e469040819282 0x229c04081cb0b46 0x15540f182cd1b72 0x14ec54f87090006))) (q (q (w 0x206002876d14b6 0xf5441480550219 0x13a407f83af0592 0x14ec15d806710ae) (w 0x229c59688af0f36 0x1db40028919105e 0x1ca41ae8ba280cf 0xfc40fb40a9800a)) (q (w 0x92c0bd845b085e 0x19744388d3f19da 0x296c5228a950eca 0x19c0548ac1165a) (w 0x2294456887b105a 0x20448c882f114e 0x296c37387090a76 0x38b43b688e9153e)))) (q (q (q (w 0x12bc10c4067800a 0x173c57883bc8103 0x2a45db40af8e3e 0x2cb405784cb09ce) (w 0x15540408a4f114e 0xc2e787291746 0x14ec0028a1d0dda 0x282450987091416)) (q (w 0x100463240b180ce 0x23d42148937006a 0x28545db8a110bf2 0x2824384853b0dda) (w 0x21ec41680a9165a 0x20bc45388a5115a 0x284c38480b111fe 0x140338a0b143a))) (q (q (w 0x143948ba3060a 0x16f43b689e0806b 0xd60028729006a 0x9bc1f6861d0311) (w 0x19e10f83a71842 0x135c517800b0276 0x121c3ae87450302 0xccc04a400b8e3e)) (q (w 0xf740c481ff005a 0x76448c80f10a8e 0x296c4a087090016 0x3ac0f58af1153e) (w 0x37140c0852b031e 0x2e8c2cf82790f1a 0x1d743a286db0e52 0x135c0578229090e))))) (q (q (q (q (w 0x1c7c01a815f0a92 0x2e00280030b9e 0x28bc09d8067006d 0x60426b8af10a42) (w 0x152413c878d1b8a 0x8a4243875d0e8a 0x122016c5cf0e3e 0xf740c481ff0666)) (q (w 0x76447f80f10a8e 0x284c4938709005a 0x1d14005876d1412 0x1d7429581810b3e) (w 0x3ac2438dc5031e 0x2bc405781eb04f2 0x15240af878d0452 0xc2e7871f09ae))) (q (q (w 0xd400287291746 0x9f41e0841e8017 0x259420d83b11406 0x1a2c0d48b89070a) (w 0x34845bc84af1b8a 0x163c2cd859f060e 0x2e8c2f3898f11de 0x1f3c00185610e52)) (q (w 0x36e445788190256 0x1db40f180c90a5e 0xd4002800b05fe 0x172c2cd8d20805b) (w 0xc01680678ba6 0xb6002876d006a 0xacc0a586b3065d 0x1f642788453132e)))) (q (q (q (w 0xec444b89650506 0x12bc0d486131712 0xc1c6908b7908e2 0xe142c7859b0b3e) (w 0x179c4c7876311de 0x158471687291746 0xff455480350006 0x2b2c45788051032)) (q (w 0x1a0463382670bf2 0x21ec0168a95133e 0x78c2978db9114a 0x296c00580c905fe) (w 0x19c002876d153e 0xd400180050eda 0x14bc20d8b32805b 0x25343e183851412))) (q (q (w 0x91c2578dc51712 0xc2b087291746 0x2c0648005006a 0xe142bd402d805a) (w 0x34842838dc510aa 0x1cac2c7859b0d5e 0x2e8c00180fd0286 0xff417f80350e52)) (q (w 0x1db454f800b0192 0x27f44b24035800a 0x12b44cf8cd10d02 0x22bc45287b910f6) (w 0x289454a872b0bf2 0x2c17f80c90152 0xd45018a9f148a 0x44a033c76d000a)))))) (q (q (q (q (q (w 0x1b3c56588a51b72 0x19c2dc85d712ca 0x7a41fe80351406 0xc3b68a9f14b6) (w 0xb41b282ff000a 0x1caa01ac00b0192 0x292033c9e90286 0x199c253842d08c2)) (q (w 0x2b2c43d84ad105a 0x229c45288ad1582 0x284439585f907fa 0xb745028e2d0152) (w 0x23fc50e86e300ce 0xd9401a8a091426 0x2c06482ff005a 0x1ca45d18305000a))) (q (q (w 0x1ca45d18375000a 0xf7c57d400b800a 0x24ac19e83bb031e 0x280c38482bb0562) (w 0x179c54f8a6d1232 0x2c1d480050006 0x98c1dd402d8dd2 0x22bc19e83570f72)) (q (w 0x1c241588a391256 0x2a6c4ff8915052a 0x2c016876914d2 0x1d6434c828b0252) (w 0x183a01ac2550016 0x2c292867b03fa 0x2143b48a5a80cf 0x25600583a9000a)))) (q (q (q (w 0x29619182cb0055 0x16f4011876914d1 0x1d8a054c0050192 0x29404a8067006a) (w 0x1b24191802b0016 0x173c38f8e010dae 0xfa01ac0030152 0x246454a803f8e12)) (q (w 0x2a42033ca9f14da 0x29a454d8915007e 0x4a400280670ed2 0x29412a8095006a) (w 0xbf400180a90016 0xaec0aa40358016 0x1cac4538b2d1552 0x186c09486e7000a))) (q (q (w 0x1b9c39588a510f6 0x2a7c5368a030e12 0x552033c00b000a 0x186c09480a581a6) (w 0x229c4528b2d10f6 0x27fc48a87090e56 0x1b8c5508a691536 0x11c434080670ed2)) (q (w 0x2c00180a900d6 0x2594384840c80cf 0x2c654f89191406 0x24544b087091445) (w 0x2c43b48a9b13fe 0x1d8c1c2839b0252 0x1403585cf00ce 0x95400580a90006))))) (q (q (q (q (w 0x2c054800300d6 0x2c17e8095006a 0x71c0eb8308806b 0x19e0058003031e) (w 0x1d143498297047d 0x3363b087630776 0xe141cd8deb12c9 0x2b1c19e8067019a)) (q (w 0x1c7c2e788890576 0x1cac457879b100a 0x29b437389190e1a 0x2a401a831504aa) (w 0x4a4001800b000a 0x34600580051406 0xe141cd8deb12c1 0x22bc19e8805019a))) (q (q (w 0x222439580671256 0x1b8c12a871f0b9e 0x245453480d30e1a 0x2c0548035062a) (w 0x1da44ff82b10006 0x4a4005403581a2 0xd600582fd006a 0x2a066c00503c1)) (q (w 0xed43b140d1862a 0x8a4057848714ee 0x173c38f84d70a92 0xd4074c00b0006) (w 0x2a7c0a18a0281db 0x2a6c0a189fe81e3 0xbfc6dc80f10ed2 0x3342a380ed0192)))) (q (q (q (w 0x4a404a800501a2 0x121c05740d18016 0x135c2a482290ec6 0xbf400540ed8b9e) (w 0x163c0f240d181a2 0xf7403381a30bee 0x280c4a0870d0196 0x3ac2e785490b3e)) (q (w 0x3342a380350f1a 0xc0058005062a 0x24f2033c6e9012a 0x19c3b489ff1066) (w 0x3342a380350b3e 0x254001800b062a 0x8ea033c00b0252 0x2c1c2839b1826))) (q (q (w 0xaa078c0051406 0x3ee4b5836d0b36 0x28e4457880501e2 0xd400280031406) (w 0x19c064852f01a2 0x3ec00140f1812a 0x258201ac0d1006a 0xd41c2839b0836)) (q (w 0x2c078876913fe 0x25403380c90a5e 0xaa01ac00b0252 0xd2015c96b06da) (w 0xb201ac00b05fa 0x3172016c00b062a 0x239c16582cd1036 0x8ec05880eb0aaa))))))) (q (q (q (q (q (q (w 0x201401683850736 0x280c29d8a39115e 0xc52d8a6d0b7a 0x2c01a82a5000a) (w 0x4c0078014805b 0x10a41e140098012 0x201443d882d12f6 0x229c45288ad1286)) (q (w 0xf542fc80d9115e 0x243438482b11472 0x2444483890f11fa 0x27e401f89f6801f) (w 0xadc49a401393e2 0x1e6c1a085a3125e 0x4c51c88af114e 0x2422b835d001e))) (q (q (w 0x1d0c057851f0aaa 0x1c7c3b086d90e66 0xd46e2802d0b9e 0xf4c48340158006) (w 0xddc01183fd0e56 0x5406482ff0242 0x2c18a82550dd2 0x96c041892c802b)) (q (w 0x19dc0f8833d06ae 0x1d0c00483691256 0x173c38f876116ca 0x8c06982b10192) (w 0x27bc4c089050e12 0x95400a8a511492 0xa940018dc5062a 0x56016800b006a)))) (q (q (q (w 0xfe03582cd0011 0x1a9c48686630d41 0x24257868b06ba 0x2b043d488f10b26) (w 0x28e445788a70f36 0xa94483890f11fa 0xfc12a8035005a 0x4a033c0030016)) (q (w 0x33fa009c25506ba 0x8240cf83fb010e 0x25544ae80c7014a 0xe464c8b8512be) (w 0x229c402879b165a 0xac41fa8a39115e 0x95403380130e1a 0xb4374808b007e))) (q (q (w 0x1494120839b070a 0xc01a800b002a 0xf54674403989f6 0x3c4868a390e96) (w 0x256a007c90711fa 0x201464c8955062e 0x1c341588a39115e 0xd7412a800f0026)) (q (w 0xb401c84570596 0x2c00a839b070a 0x2552007c003006a 0x26741bb80230836) (w 0x288c48240138192 0xb2c01f402384aa 0x27bc4a987090046 0xe6c009800f14a2))))) (q (q (q (q (w 0x2c0018015070a 0x3a4007c00b0252 0x37142c780088027 0x3c2cd8003006a) (w 0x103c63d40098006 0x22bc4028de11c62 0xbfc00780030e56 0x1ba400980c906ca)) (q (w 0xc54004800b070a 0xdd400581290016 0x2600582fd006a 0x31142c7859b008d) (w 0xc14054400f8a92 0x4e0018009012e 0x15742fb858f009d 0x174c2e58046802b))) (q (q (w 0x4c00ac59b002a 0x280a009c0090006 0x259441082fd07be 0x21406687691c4a) (w 0x2421083a9000a 0x71c0e8818f0dd2 0xc005801303aa 0x2502011c009060a)) (q (w 0x3343b489650b02 0x10841d48005010a 0x4c0ea81c703a2 0x240af80c90016) (w 0x2401183050006 0x144a001c00b0252 0x1d8c36c8e0d1a82 0x11a002c71f0ec2)))) (q (q (q (w 0xb3404081cb01ca 0x11a004c5cf0aaa 0x1a9a005cdc50aee 0x3401b40138d16) (w 0xee2003c011000e 0x363b083bb0e8a 0x2392008c5d9008d 0x8bc67f402381ea)) (q (w 0xd60dd890a805b 0x203c0228215008d 0x1ec14c80ac8073 0x9e45b0403f8372) (w 0x32d40ce88fe809f 0x24e4245804a80cf 0x203c022801080d7 0x11a008c71f1892))) (q (q (w 0x1c7c6e287610e86 0x1a340b740838b9e 0x21638f896f0072 0x1ff2043c11d0829) (w 0x24c2408d270532 0x222470087610eba 0x203c2ca80468127 0x2e404840958b4e)) (q (w 0xe4c24386df0a3a 0x1bfc5238ba10bfa 0x135c38f873d1606 0x201c48a4091800e) (w 0xdac12240a59216 0xd7430e821f062a 0x167c3a281150312 0x3b434581810eba)))))) (q (q (q (q (q (w 0x25426b80af01ce 0x8a42a4878d02be 0x256003800f0e3e 0x91403c8063014d) (w 0x28bc08a835d03b2 0xe741d083a3072e 0x39c007878d012a 0x2bc44bb816301da)) (q (w 0xdd42cf871f0452 0x1c2a4815f09ae 0x1e6048890080c7 0x24616884a905a5) (w 0x2a4a04ac37d13fd 0x1c4421f40a786ba 0x1c4429e843e8153 0x24544b089ff14ae))) (q (q (w 0xb045f58c5a8163 0x35c2ce8a6a8173 0x2465b38090818f 0x2802064c6651525) (w 0x1d9a066c1190d0e 0x945a140d187ae 0xd4c5b38acd19fe 0x28d43d987b109a2)) (q (w 0xe3c1c68bfb00e2 0x258c64280f505b2 0x177403c40259912 0x1e6129822305ba) (w 0x290455282b10049 0x1bd454e80cb034e 0x1e4535884d0446 0x9649f8a89122e)))) (q (q (q (w 0x16e427884990bd5 0x291c267835310d2 0xe345fd80710f72 0x3d40118385071e) (w 0xac46448963190a 0x69c5568a41154a 0x88c37a87230196 0x940188a6b109a)) (q (w 0x313448b893f1512 0x242012caad1512 0x8c64287b3071e 0xac46448963033a) (w 0x1d240b083a9154a 0x34c37a8a89109a 0x245c01285ab14d6 0x2a245568c4d0446))) (q (q (w 0x2b340978bfa804b 0x30c1c7838d06a6 0x2b4403887b10de6 0x3d416c8a9314d6) (w 0x203c4b18c571026 0x1c7c644873d00a6 0x32c0d38a41154a 0x1c38882b1127e)) (q (w 0x70c18281be8063 0x17841cd8147030e 0x1e644b1813902ce 0x1fe407580f50f6e) (w 0x1bbc1ab89eb051a 0x32c0d380311562 0x34b2018c2b1127e 0x2a741118031060a))))) (q (q (q (q (w 0xdd401289171512 0xe146414031804a 0x14e07a819d15a2 0x1e606985ab14d5) (w 0x1c44048c3751539 0x16ac426405380a6 0x322402989628187 0xc406180790b5a)) (q (w 0x88c48b8a89004a 0x16a42cb804680a7 0x1f6110807c80f3 0x1c012824f0061) (w 0xd141aa87de8187 0x28c0bc85ea81b3 0x67452c81bf0946 0x56c03c40a391da))) (q (q (w 0xa1c18280a280f3 0x21a459e87ab0fd2 0x1ee41c2838f0f4e 0xcf41a283550f6a) (w 0x2a9409b813315a2 0x3d40ce869b0752 0x3961ba8a9d0e22 0xa1c12180d91751)) (q (w 0x21a46f580a3071e 0x1ee45b38acd0f4e 0x25c43d987b10f6a 0x3d43778aa511da) (w 0x1f42b240a394b2 0x1c59e835f1b4e 0x159405b812c80fb 0x1ec02185a90466)))) (q (q (q (w 0x73403e8abf06de 0x214c3c587eb0146 0x29ac03c8a59065a 0x2f406980cf0182) (w 0x1a6c1d48a4101ca 0x1c440ce82b1054a 0x1c4b18375153a 0x34b403c884c8087)) (q (w 0x2a2448b80c30086 0x14c5588031004a 0x2a241d980258446 0x10e4078d508063) (w 0x286c029c7731562 0x1e6404f816a80f3 0x2ac407a807d8ff2 0x29ac3b9801d075a))) (q (q (w 0x286c1a481b300f2 0x7648b893f0196 0x774462846d0221 0x144662880f02da) (w 0x13f409c88ed01d6 0xa8455887b305be 0x1e453585790ee6 0xd24065801d1402)) (q (w 0x9450d81b3127e 0x29640188a89122e 0x2ac44078cee803b 0x2a2400e80798ee6) (w 0x7601880251436 0xd241d6802300f9 0x286c0d984fd0196 0x1f043fa88ba80fb)))))))) (q (q (q (q (q (q (q (w 0xec40b3824104fe 0x16e40bb8175083e 0x32c09c80330692 0x2ce40b5409f800e) (w 0x17ac24d80a1069a 0x258c63e805d013e 0x6403e8a01198a 0x1ecc27e81390066)) (q (w 0x1bd41f782a1102e 0x1dcc558804314d6 0x290455283490196 0x662108a1b0366) (w 0x7400c8079127d 0x286c54489170062 0x14c7424019804a 0x9450d8019109a))) (q (q (w 0x24ea00cca89122e 0x381a00ec54917fe 0x961ab80cb0166 0xbac70d80eb0446) (w 0x7447681bf0f1a 0x33455889170a92 0x2a7200ec93f0032 0x6ac0aa8d69082e)) (q (w 0x1afc3d9887d1092 0x158c15087f90d6a 0x1bbc55282b105b6 0xc655683570196) (w 0xb6c01880c90559 0x29ac70f82fd1402 0x24fc0658357003a 0x33455886ef122e)))) (q (q (q (w 0x7652c8aad0032 0xc61eb888701a1 0xce47681bf1c75 0x1ec45968acd0349) (w 0x28fc1a340538f66 0x3e4029405d80a2 0xf5c0068227070a 0x13a419e84d107aa)) (q (w 0x2d9c59682a109d6 0x1c06982b10f66 0x554238834680fb 0x2a9470387f91092) (w 0x28040668ab10dde 0x34c70f801905fa 0x17204fc91714d6 0x3d4019813500f6))) (q (q (w 0x2afc1cd829712c6 0x6ac04f833d001a 0x29ac70f80d300fa 0x173c17e8a010b3e) (w 0x290400e81d10e3e 0x33455886ef122e 0x1c52c80191436 0xeac0648500801b)) (q (w 0x1ccc17e8a010562 0x25c0e8893f041e 0x2ac438f85cf0846 0x29ac5568a1b019a) (w 0x3600c800d02be 0x5ba00ec0070741 0x1c0d6405d800e 0x27e0038c9c812f))))) (q (q (q (q (w 0xa72050c00704f5 0x1c39c40a3800e 0x2de0038d268167 0x104a061c007083d) (w 0x1c02240c9800e 0x33e003824e808b 0x5a068c0070229 0x1c01c4017800e)) (q (w 0x4600380108073 0x40a003c0070109 0x3d403d813500a2 0xab2019c9630066) (w 0x29ac70f8a3108be 0x27c03188370482 0x1e0c38f85cf1192 0xd5c4f587f91092))) (q (q (w 0x2ac437785e70196 0x1a6c00c8a1b019a 0x1ee48b82b1001a 0x33c03e8033013d) (w 0x387c069871f0b9e 0x24fc0e8800f14d6 0x1bbc48b8a4100f6 0x286c00680cd1562)) (q (w 0x286c1118a590032 0x552006c00d060a 0xa343fc80f91092 0x387c23886f5075a) (w 0xac42ce804b14d6 0x32c2038019154a 0x3449f8349122e 0x17cc14c80aa801f)))) (q (q (q (w 0x1ac247801d0902 0x173c5d08e370096 0x4e40758051037e 0x387c15087b3164e) (w 0x2804393859d14d6 0x101c52c8019001e 0x24fc1a489170196 0x341d48ba3001a)) (q (w 0x762d28018801f 0x341d48ba3001e 0xce2e78062801f 0xd74007407b8032) (w 0x2a7403b8cca80fb 0xad459a83750f46 0x16402d8e2b02d6 0x28ec3cd87c510ea))) (q (q (w 0x28c41ea884b108e 0x32c52c8a4105da 0x1de3798349122e 0x2a4c03b807b14d5) (w 0x3449f840700fa 0x167c00c4077801e 0xd1c331801280f7 0x2a7426282a702ae)) (q (w 0x1ecc160837511da 0x29ac06983d50e5e 0x74558834b00f6 0x3c03b807d1526) (w 0x296448b800d0032 0x57c2118040801f 0xbd2009c019001e 0x6400780130846)))))) (q (q (q (q (q (w 0xc3a009c019009a 0x340098019860a 0x3e57a800d801e 0x176a009ca891d0a) (w 0x29ac47686f5050a 0x16741c2818f03a6 0x24043cb80c7009e 0x155438f85cf1746)) (q (w 0x4c00783a9001a 0x2e8a00ecaad127e 0x74500811700d6 0x3c1d4800d0aaa) (w 0x26c5d1401d8026 0x4c007801d0752 0x1dcc5588043003b 0x212429a80a6809b))) (q (q (w 0x35c52c83ad0ff2 0x24fc007804d14d6 0xcc00e404d803a 0x23b403989628067) (w 0x1734622898f0382 0x29045528bb308e2 0x155449f8349003a 0xf540534073801a)) (q (w 0x20405784cb09de 0x212469980730b9e 0x1fc43fc8acd0f32 0x29ac37a80d7075a) (w 0x296400e893f0066 0x2a242aa800f0562 0x17a40068a9d009a 0xdd400e4033801a)))) (q (q (q (w 0xc1400e40338066 0x3c03c801d8066 0x2e8a009ca890026 0x4c00783a90b4a) (w 0x18c004400f803a 0x4c00785a50b9e 0x46a004c00d003a 0x7400980090396)) (q (w 0x260078375001a 0x100407980551875 0x29a43bd8168801b 0x236c0498bf0801f) (w 0x6cc12c8067129a 0x40c7819d0362 0x1a82009c73d0e32 0x2844423801d90ea))) (q (q (w 0x11c4331867902aa 0xbdc158832d016e 0x331c1b18d871202 0x1bd438c8cb5129a) (w 0x284c50a86f70e92 0x134411340338002 0x28d45fd8b6707aa 0x1bd401180f50f66)) (q (w 0xc4019800d0c12 0x1dec12c8a051426 0x1284004800f0002 0x211c00e8a90801b) (w 0xbdc0aa86630cf2 0x2dc68e836308e2 0x2c45ef835b0bc2 0x1c6416e82b1065a))))) (q (q (q (q (w 0x454d86f70dea 0x96450c80951542 0x360068013001e 0x154c2a6851f0026) (w 0x9645e2401d8012 0x7600e80238012 0x74007c0d3001d 0x49200ec0090a9a)) (q (w 0x74018c00904b2 0x391412c8008803b 0x7600e803394ae 0xbda026c76f14b5) (w 0x178405b83630cf2 0x27d4054895917be 0x2a0452f871906fa 0xec2031c6f70002))) (q (q (w 0x15441a8281047a 0x21ec40c85f91476 0x1e6c16886b71082 0x1bd41ea84e91096) (w 0x2b1c4fa8cc50342 0x1a8433181e7067a 0x212c423879b10ea 0x18c53f83d509d2)) (q (w 0x147c27d82590436 0x2a045418a2b1216 0x297c1018a870002 0x326a031c5530a9a) (w 0x19e1ea84e916ea 0x2a2c12c87710435 0x745268a8700c6 0x76004855309f6)))) (q (q (q (w 0x4c046800f0019 0x150c2f3801d0012 0x3601980310046 0x24f4425879b0759) (w 0x27fc1ea85a509d2 0x14f41c0837d1522 0x2a1c50c8a6901a6 0x3e0468259122a)) (q (w 0xd8c4808481007d 0x2f7c1ad80b711c6 0xf544ac80b90bc2 0x2d452f8a7f0152) (w 0x60401340138002 0x38dc49c806b04ee 0x242a011c73d009e 0x2a0450789f50026))) (q (q (w 0xe04110837d0046 0x1bdc12c808d001e 0x3400e80090002 0x6041b580c8801f) (w 0x4e13c80050702 0xe0c3c680af0b9e 0x1be426b800105ba 0x18e2011c00904b2)) (q (w 0x964451802306fa 0x2400e800d001e 0x173c1be80128047 0x8c543878d015e) (w 0x2400084d70df2 0x19a009c00d003a 0x284a011c0d30a7a 0x8c50840278ee2))))))) (q (q (q (q (q (q (w 0x96401387711416 0x22aa011c0010702 0x37e2011c02304b2 0x286427489ff16e2) (w 0x1412c83d505e2 0x173c069853d1522 0x24545438a690702 0x3c45180130046)) (q (w 0x3400e80090002 0x141748a4c800b 0x2f12002c00d0012 0xc6c004400d8632) (w 0x1600483bf000a 0x1600282250011 0x14004ca3714f5 0x4e0658028801f))) (q (q (w 0x25ac49f838500c9 0x1453d893b0b3e 0x7648b8a010dde 0xd5c011c59f127d) (w 0x2a74007801d004f 0x29ec55682311512 0x5cc718401d800a 0x30c45fd88030b1a)) (q (w 0x29ac06984cd0ca6 0x280464780fd003a 0x223c52c8a7b154a 0x3c3778917000a) (w 0x27aa00eca1b05fa 0x1a0449f891d0fe2 0x258c1cd8dd10b3e 0xff4007888f1436)))) (q (q (q (w 0x3f41588a59003a 0x8c454489171402 0xa6556800514f6 0x3f444780130045) (w 0xa4013800514f6 0x2a245008917001e 0x2ab40028a7b0462 0x29ac0698c3e804f)) (q (w 0x245c50080fd004e 0x1453d800f0dde 0x286a00eca59003a 0x7600e802785fa) (w 0xa6002832714f5 0x24fc01583570139 0xbc2cf859b017a 0x2ac4377801d122e))) (q (q (w 0xae0028a7b003e 0x13ac4b583711095 0x149c2b1893f0422 0xac53580d3099a) (w 0x29ec00f8ab10dde 0x2a2448b82b1000a 0x9c54e8a010052 0x21d4080802c8053)) (q (w 0x1fdc3fc838d159a 0x27ac20180570fe2 0x24fc4768357004a 0x7440eb80bd04e6) (w 0x54017818f160e 0x2a4c2fc82311512 0x2ab45528a4100da 0x1bbc07e82b11436))))) (q (q (q (q (w 0x1453d8029001e 0x38c200ac917003a 0x20143dc858d02ee 0x13ac618884b1092) (w 0x29ac06984cd0a4e 0x3f400786ef002a 0xa43878917154a 0x42200ac00514f6)) (q (w 0x9c500401d86ae 0x140474015802a 0x398a00ac015004b 0x49c14687b10d86) (w 0x3dc1a586ef0752 0xc72013c00514f6 0x24ec5444029800a 0x32c1ab8313034e))) (q (q (w 0x245c002888f14f6 0x165c2d488c48057 0x541b0802b127e 0x286c0148ab10446) (w 0x2b1c15283da8053 0x200c3fc8b071c62 0x54500865307e6 0x245c06986f51436)) (q (w 0xbf40028a7b040a 0x5c450d802914d6 0xa600a830514b2 0x3642015c3050029) (w 0x5340a4845d092a 0xd5c0b3816b0bd6 0x15402c801f1562 0x2a9452080cb0262)))) (q (q (q (w 0x245c0ce852d01ee 0x29ec01489630b7e 0x7cc053402d800a 0x2ac41aa86ef1752) (w 0x82406085ab19fe 0x1d45e9813305ae 0x3dc5528a410562 0x16fc48b819d0a5a)) (q (w 0x29ec1fe802912c6 0x24fc1118015000a 0xf1c5358a1b005a 0x1e6c3e28b2d10be) (w 0x213c56588050f72 0x245c54e819310aa 0x29ec01489630b7e 0x52016c00514b2))) (q (q (w 0xb6015802d06ea 0x8c009c3570025 0x258c0028a7b01ee 0x245c0668ab10052) (w 0xbe0168a891436 0xff40178de714d5 0x245c0028a7b14b2 0x15d42d1832a8063)) (q (w 0x66447684c5005e 0x4c49f81d10062 0x245c014896301ee 0x2a240668ab1002a) (w 0x1453d8a1b005a 0xdd450d8a9d0446 0x72014c02b002a 0x7607b80cb0322)))))) (q (q (q (q (q (w 0x29ec014802b18d5 0x22014c917000a 0x140148a890ee6 0xb63b98a368013) (w 0x1a041ae899f1525 0xdd41d18a9d0ec6 0x296400a87b110f6 0x32c1898a010b72)) (q (w 0x223c2038a7b127e 0x3c1a58917000a 0x1fc005402f8052 0x2b406187210746) (w 0x1440e284c5054e 0xbc16f813911da 0x16e40048a59002a 0x24fc06583131402))) (q (q (w 0x14447840714f6 0xa4007834b122e 0x258c0138090805f 0x24fc20380cb005e) (w 0x144478a59002a 0x9e014800f122e 0x3f4038859f14d5 0x223c53d8a010562)) (q (w 0xd2c0048917000a 0x2a017c029001e 0x2e39083a30b46 0x240138015005e) (w 0x2b2c1cf82d08063 0x4d43d987b116ce 0x131470c8a1e8067 0xc40d788ed007f)))) (q (q (q (w 0xa400a8917000a 0x29a018c0270012 0x24434d8a4108ea 0x29ec48b80f714b2) (w 0x13e00a800f000a 0x73c02ace190bed 0xa4c02781bf098a 0x14013803112c6)) (q (w 0xa40048917002a 0x30cc01740278b72 0x2a72005c00b007e 0x2b2c579843d142e) (w 0x28043d987b116ce 0x74189813912c6 0x29ec49f84070196 0x144478a59002a))) (q (q (w 0x3c1a58009122e 0x2a017c0270052 0xa400a8917000a 0x242005c02f0012) (w 0xa4c07b8ac307fa 0x5453d800b12c6 0x245c002888f14b2 0x15d2005c0270052)) (q (w 0x287c1d1818b1276 0x258c50080eb038a 0x32c00e83130212 0x223c53d893f080e) (w 0xa4007834b000a 0x2c0df84c5004e 0x3e0048015122e 0x73c6218b8300a9))))) (q (q (q (q (w 0x6fc26282a7001e 0x14004800b00a2 0x260158015122e 0x22005c59f1511) (w 0x29ec016800f95ea 0x940074015800a 0x166c2c78e48803b 0x2a2400e85611712)) (q (w 0x1f6a012c009002a 0x118c5ab8c270e6e 0x170c2e2835d1526 0x74c476808904fe) (w 0x245528a41028a 0x7415880151512 0x200c3e381070716 0x90c0a880d5017a))) (q (q (w 0x30dc3ff8b671752 0xd2400f8ab10dde 0x29ec500800f02fa 0x220c49d4027800a) (w 0x2242dc81410053 0x2a94520806911da 0x545448561003a 0x1f1c083838b0012)) (q (w 0x90c0a880d51006 0x30dc3ff8b671752 0xd2400f8ab10dde 0x3c012896302fa) (w 0xae0028a7b1402 0xa2017c13d0011 0x9c017859b1706 0x7401289630056)))) (q (q (q (w 0x54544856114b2 0x5454480230012 0x198c355889c8047 0x2f5434580171082) (w 0x2a4c2fc83470be2 0x133437a8bd906ba 0x175c1ba8a9d0876 0xffc4b18009191e)) (q (w 0x2a2400e834b154a 0x148c5e1893f002a 0x2804158800f14b2 0x29ec0118a6b040a) (w 0x5e004813f000a 0x175c00b8081068d 0xffc5e18963127e 0x2f2c10285230696))) (q (q (w 0x2a9452c802314d6 0x54544800914f6 0x280400782b1000a 0xc0c00e8305003a) (w 0x1401e40098012 0x15f200ac009001f 0x3f4736401781fa 0x14109401d82ca)) (q (w 0x243c18f8a9e8047 0xc9404c8ad0804b 0x29406580fd003a 0x4294802507fa) (w 0x201a00ec009001a 0x324c00e81a7001a 0x2400080150046 0xc7c0068914803b))))))))) (q (q (q (q (q (q (w 0x8c294801d155e 0x544598009002a 0x241808bc4801b 0x2502006c015001a) (w 0x54006893d0ede 0x295c00a804c801b 0x15f4246400d801a 0x10dc0008a8101fa)) (q (w 0xd45268a6f1266 0x360068009000a 0x3600683bf0011 0x283400480051779) (w 0x3c451401d800a 0x3e004800d0bce 0x216426986830b8d 0x2d1c17080130a06))) (q (q (w 0x14c41fe8033045a 0x100c07e8a091426 0x381c3f88acb0dde 0x412c83570196) (w 0x102c0458bb90bce 0x3400e8009001e 0x8e1be80088027 0x2c2c004837d0025)) (q (w 0x3e3b8800e8027 0x5c4ff40258026 0x9454d8a7914ae 0x4c0048001000a) (w 0xc6c00440138046 0x17c0098025122a 0x264a006c00d0012 0x96400440138dde)))) (q (q (q (w 0x5c0078926802f 0x2872006c00d127a 0x140048259007a 0x545e288a2801f) (w 0x3e00780090752 0x1dc4004848d0ede 0x1dcc2054015801e 0x545438009001e)) (q (w 0x36006859f002b 0x282a011c771001d 0x4a00bc00d002e 0x2400d8bb901a6) (w 0xdf40078017003a 0x2417480091616 0x2400a805f002a 0x210c04a40138046))) (q (q (w 0xd2c0008a9b18b2 0x29e40068a690816 0x24009800f000a 0x39cc00a800900be) (w 0x2411280090026 0x162ef80868003 0x182000c0030001 0x26023867f0b9a)) (q (w 0x4a2006c0010041 0x4089400f8002 0xc1c08ab08027 0xe040038aac802b) (w 0x1dec50d40178002 0xc1c08015002e 0x2a2200bc0010252 0xc1c080170b3a))))) (q (q (q (q (w 0xc558831d002a 0x5e000837e802b 0xc48b4015802a 0x4a450d401b801a) (w 0xc1ae8aac803b 0x843b880148043 0x560008003003a 0x5200ec00f1435)) (q (w 0x29ea00ac00106fe 0x1dcc1028ab1000e 0x54535800f1436 0x1e0018001155a) (w 0x2cc53d822b1915 0x1dec1188ab11436 0x1c00080e30ede 0x1a2c4ed40078006))) (q (q (w 0x41bf80068043 0x8e0018a6a800f 0x372012c0010189 0x406f40278002) (w 0xae00080e08053 0x172017c001029d 0x406d40318002 0xd600080968067)) (q (w 0x28201ec00104ad 0x4051403f8002 0x13e000872c809b 0x2ea024c0010091) (w 0x402240558002 0x15e000806e808b 0xe2008c0010021 0xc54440018002)))) (q (q (q (w 0xfe5bf803e8073 0x2ab202ec0030039 0x17e1ae80030702 0x2ac2030c0031401) (w 0x3448b40639146 0x1043b88062801b 0x4ac02f869b002a 0x296400e8423000e)) (q (w 0x6c00380390006 0x3c51e4065858a 0x17c34d80650006 0x19e3b8805e80cb) (w 0xc01c85a500c6 0x18e001801d000e 0x3d41bc8053164d 0x291c026838512c6))) (q (q (w 0x1a6c1d484071746 0x8c0e4893f00be 0x18c00e812b002a 0x1c7c2e7801b1c3e) (w 0x1c01c800314f6 0x812003c065002a 0x1c00a802300ce 0x7400789e0803b)) (q (w 0x5c00a800709f6 0x1c1c08060800f 0x9c01b40078026 0x1401b400f804a) (w 0x81c144400580ae 0x760018a92802b 0x960e483d51475 0x1bac59688f5126d)))))) (q (q (q (q (q (w 0x29ac70f8024804f 0x5c00640258256 0x76003801c801b 0x1cfa006c0030019) (w 0x1143ad8047007a 0xa40008011101e 0x347c01c40018e3e 0xa63bd80388023)) (q (w 0x2ac4021859d0021 0xa2008c00314f6 0x4014caad0082 0x4ac30885fd0752) (w 0xde0038a7b1562 0x184401b80350051 0x29ec558801b0256 0x2014c0110006))) (q (q (w 0xc41724001806a 0x24e42d28277127e 0x474280391c6e 0x44011802914b2) (w 0x18442fe83a914f6 0x1cf4017801b003a 0x7c00380031562 0x1dcc000c0031562)) (q (w 0x43a480188023 0x34400480488033 0x173c11484870886 0x135c578800f0e3e) (w 0xec5d180070a92 0x135c2a48055015e 0x18442fe83a90056 0x6438f80010e92)))) (q (q (q (w 0xc53d80110072 0x125c0134009800e 0x343456b87b30416 0x3d41ea805b1c1e) (w 0x87c6ac400f8336 0x168c1a380830d16 0x3c47684c5054e 0x1d2400e83a902e2)) (q (w 0x28043b88aad154a 0x3470f8a7b0002 0x24011801914b2 0x1c00880390006) (w 0x8456d8004800f 0x168c01f80470d16 0x1c4b180330b26 0x1c7c0008771155a))) (q (q (w 0x29ec00880390b9e 0x3bc3e640058006 0xb8c02c8a35009e 0x24fc20380250392) (w 0x8c70f83d5000a 0x280400c8a590012 0x22c006812b0006 0x7400086eb0bf2)) (q (w 0xec43f78014800b 0x167c49f8351017e 0x21bc70781330ee2 0x1a7c54488150f62) (w 0x22c0cd838b0ee6 0x101400086eb0bf2 0x82407e82bd0046 0x3463583fd042e))))) (q (q (q (w 0x7400c8a59000a 0x11d2003c0031402 0xff40d7805b0daa 0x6cc00584068013) (w 0x14419f400b8256 0xa9c23a81c51276 0x28f43b88a89098a 0x24476800b005a)) (q (w 0xaf4011800712c6 0x3f400c8a5918d6 0x140018a01001a 0xea4045801d0002) (w 0xc04880018026 0xe424f804a800b 0x454e8ab10ef6 0x1dc40018005155a))) (w 0x5c0018005155a 0x1700ba 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h20 h64 h92 h110 h116 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3577,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z926,Z4062,Z926,Z926⟩,Z1775,Z2551⟩,⟨⟨Z292,Z3789,Z292,Z292⟩,⟨Z1191,Z4134,Z1191,Z1191⟩,(R u101 Z1987 101),Z2806⟩,⟨⟨Z525,Z3926,Z525,Z525⟩,(R u92 Z1427 92),Z2191,(R u121 Z2979 121)⟩,⟨⟨Z756,Z3994,Z756,Z756⟩,Z1550,(R u37 Z2291 37),(R u64 (R Z3288 u63 63) 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u92 Z1035 92) 116),Z4080,(R u116 (R u92 Z1035 92) 116),(R u116 (R u92 Z1035 92) 116)⟩,Z1818,Z2646⟩,⟨⟨Z366,Z3841,Z366,Z366⟩,⟨Z1224,Z4154,Z1224,Z1224⟩,Z2028,Z2889⟩,⟨⟨Z558,(R Z3943 u20 20),Z558,Z558⟩,(R u92 Z1445 92),Z2224,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z787,Z4010,Z787,Z787⟩,(R u127 Z1597 127),(R u110 Z2369 110),Z3372⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3707,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1076,Z4097,Z1076,Z1076⟩,(R u37 (R Z1888 u5 5) 37),(R u116 Z2689 116)⟩,⟨⟨Z462,Z3878,Z462,Z462⟩,(R u121 Z1274 121),Z2055,(R u57 Z2927 57)⟩,⟨⟨(R u92 Z608 92),Z3959,(R u92 Z608 92),(R u92 Z608 92)⟩,Z1503,Z2240,(R u121 Z3138 121)⟩,⟨⟨Z810,(R Z4028 u20 20),Z810,Z810⟩,(R u37 (R u1 Z1672 1) 37),Z2391,Z3454⟩⟩,⟨⟨⟨Z176,Z3759,Z176,Z176⟩,⟨(R u21 Z1133 21),Z4116,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u37 Z1915 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z505,Z3908,Z505,Z505⟩,Z1358,(R u121 Z2109 121),Z2946⟩,⟨⟨Z671,Z3977,Z671,Z671⟩,Z1530,Z2262,(R (R u127 Z3260 127) u128 128)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4045,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1735,(R u127 Z2427 127),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,Z4067,Z954,Z954⟩,Z1788,(R Z2565 u52 52)⟩,⟨⟨Z305,Z3811,Z305,Z305⟩,⟨(R Z1205 u20 20),Z4138,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u101 Z1997 101),(R u127 Z2837 127)⟩,⟨⟨Z532,Z3930,Z532,Z532⟩,(R u92 Z1431 92),Z2195,(R u57 Z3001 57)⟩,⟨⟨Z774,Z3998,Z774,Z774⟩,Z1558,(R u110 (R u101 Z2307 101) 110),Z3319⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1052 21),Z4084,(R u21 Z1052 21),(R u21 Z1052 21)⟩,(R Z1839 u52 52),(R u116 Z2677 116)⟩,⟨⟨Z403,Z3861,Z403,Z403⟩,⟨Z1228,Z4158,Z1228,Z1228⟩,Z2034,(R u57 Z2914 57)⟩,⟨⟨Z563,Z3947,Z563,Z563⟩,(R u21 Z1462 21),Z2228,Z3052⟩,⟨⟨Z791,Z4014,Z791,Z791⟩,Z1606,(R u110 Z2373 110),Z3401⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3713,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u21 Z1081 21),Z4103,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1892 101),(R u116 Z2693 116)⟩,⟨⟨Z470,Z3888,Z470,Z470⟩,Z1293,Z2060,(R u121 Z2931 121)⟩,⟨⟨Z619,Z3964,Z619,Z619⟩,Z1512,Z2250,Z3158⟩,⟨⟨Z815,(R Z4032 u20 20),Z815,Z815⟩,(R u101 (R u65 Z1698 65) 101),Z2409,Z3467⟩⟩,⟨⟨⟨Z184,Z3764,Z184,Z184⟩,⟨(R u21 Z1143 21),Z4120,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u101 Z1938 101),Z2771⟩,⟨⟨Z511,Z3913,Z511,Z511⟩,(R Z1365 u28 28),(R Z2139 u46 46),(R u57 Z2950 57)⟩,⟨⟨(R Z696 u46 46),(R Z3982 u20 20),(R Z696 u46 46),(R Z696 u46 46)⟩,Z1537,Z2266,(R u64 Z3275 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4050,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1754,(R u64 Z2443 64),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3610,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,Z4071,Z981,Z981⟩,Z1800,Z2594⟩,⟨⟨Z334,Z3821,Z334,Z334⟩,⟨Z1216,Z4144,Z1216,Z1216⟩,Z2009,(R u127 Z2849 127)⟩,⟨⟨Z543,Z3934,Z543,Z543⟩,(R u92 Z1435 92),Z2214,(R u57 Z3014 57)⟩,⟨⟨Z778,Z4002,Z778,Z778⟩,(R Z1577 u63 63),(R u110 Z2358 110),Z3325⟩⟩,⟨⟨⟨Z88,Z3661,Z88,Z88⟩,⟨(R u85 Z1061 85),Z4088,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u116 Z1847 116),(R u116 Z2681 116)⟩,⟨⟨Z429,Z3866,Z429,Z429⟩,⟨(R u57 Z1239 57),Z4165,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2046,(R u57 Z2918 57)⟩,⟨⟨Z587,Z3951,Z587,Z587⟩,(R u85 Z1475 85),Z2232,(R u116 (R u92 Z3098 92) 116)⟩,⟨⟨Z795,(R Z4020 u20 20),Z795,Z795⟩,(R Z1627 u28 28),(R u110 Z2378 110),Z3432⟩⟩,⟨⟨⟨Z141,Z3721,Z141,Z141⟩,⟨(R u85 Z1104 85),Z4107,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 Z1898 101),(R u116 Z2697 116)⟩,⟨⟨Z474,Z3897,Z474,Z474⟩,(R Z1311 u28 28),(R u57 Z2074 57),(R u121 Z2936 121)⟩,⟨⟨(R Z644 u5 5),Z3968,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1516,Z2254,Z3193⟩,⟨⟨Z819,Z4037,Z819,Z819⟩,Z1723,Z2415,Z3491⟩⟩,⟨⟨⟨Z258,Z3776,Z258,Z258⟩,⟨(R u85 Z1159 85),Z4125,(R u85 Z1159 85),(R u85 Z1159 85)⟩,Z1958,Z2792⟩,⟨⟨Z516,Z3918,Z516,Z516⟩,(R u92 Z1373 92),(R Z2143 u46 46),(R u57 Z2954 57)⟩,⟨⟨Z724,Z3986,Z724,Z724⟩,Z1541,Z2270,(R u64 Z3279 64)⟩,⟨⟨Z883,Z4054,Z883,Z883⟩,Z1761,(R u110 Z2472 110),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,Z4075,Z986,Z986⟩,Z1811,(R Z2618 u52 52)⟩,⟨⟨(R Z349 u69 69),Z3829,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1220,Z4149,Z1220,Z1220⟩,Z2019,Z2855⟩,⟨⟨Z551,Z3938,Z551,Z551⟩,(R u92 Z1439 92),Z2220,(R u121 Z3028 121)⟩,⟨⟨Z782,Z4006,Z782,Z782⟩,(R u127 Z1588 127),(R u110 Z2365 110),Z3337⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3668,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 Z1068 85),Z4092,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1866,(R u116 Z2685 116)⟩,⟨⟨(R u65 Z446 65),Z3874,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1251 57),Z2051,(R u57 Z2923 57)⟩,⟨⟨(R Z591 u28 28),Z3955,(R Z591 u28 28),(R Z591 u28 28)⟩,(R u85 Z1488 85),Z2236,(R u57 Z3124 57)⟩,⟨⟨Z805,(R Z4024 u20 20),Z805,Z805⟩,(R u92 Z1644 92),Z2382,Z3439⟩⟩,⟨⟨⟨Z156,Z3753,Z156,Z156⟩,⟨(R u85 Z1112 85),Z4111,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u37 Z1906 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z479,Z3902,Z479,Z479⟩,(R u92 Z1317 92),(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨⟨(R Z666 u69 69),Z3972,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1521,Z2258,(R u127 Z3252 127)⟩,⟨⟨Z824,Z4041,Z824,Z824⟩,Z1728,(R u127 Z2420 127),Z3506⟩⟩,⟨⟨⟨Z285,Z3783,Z285,Z285⟩,⟨(R u85 Z1171 85),Z4129,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u37 Z1969 37),Z2797⟩,⟨⟨Z520,(R Z3922 u20 20),Z520,Z520⟩,(R u92 Z1423 92),Z2167,(R u121 Z2975 121)⟩,⟨⟨Z744,Z3990,Z744,Z744⟩,Z1545,Z2275,(R u64 Z3283 64)⟩,⟨⟨(R Z906 u20 20),Z4058,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1770,(R u57 Z2490 57),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z931,Z4063,Z931,Z931⟩,Z1782,Z2560⟩,⟨⟨Z293,Z3791,Z293,Z293⟩,⟨Z1196,Z4135,Z1196,Z1196⟩,(R u101 Z1988 101),Z2812⟩,⟨⟨Z528,Z3927,Z528,Z528⟩,(R u92 Z1428 92),Z2192,(R u121 Z2981 121)⟩,⟨⟨Z771,Z3995,Z771,Z771⟩,Z1552,(R u37 Z2294 37),(R u64 (R Z3289 u63 63) 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1046 21),Z4081,(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z1819,(R u116 Z2674 116)⟩,⟨⟨Z378,Z3854,Z378,Z378⟩,⟨Z1225,Z4155,Z1225,Z1225⟩,Z2029,(R u116 Z2891 116)⟩,⟨⟨Z559,Z3944,Z559,Z559⟩,(R u21 Z1449 21),Z2225,(R u121 Z3039 121)⟩,⟨⟨Z788,Z4011,Z788,Z788⟩,(R u127 Z1598 127),(R u110 Z2370 110),Z3375⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1077 21),Z4098,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1889 101),(R u116 Z2690 116)⟩,⟨⟨Z463,Z3879,Z463,Z463⟩,(R u121 Z1280 121),Z2056,(R u57 Z2928 57)⟩,⟨⟨(R u92 Z610 92),Z3961,(R u92 Z610 92),(R u92 Z610 92)⟩,Z1506,Z2241,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z811,(R Z4029 u20 20),Z811,Z811⟩,(R u37 (R u1 Z1677 1) 37),Z2395,Z3456⟩⟩,⟨⟨⟨Z179,Z3760,Z179,Z179⟩,⟨(R u21 Z1140 21),Z4117,(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R Z1931 u46 46),Z2753⟩,⟨⟨Z506,Z3909,Z506,Z506⟩,(R Z1362 u28 28),Z2112,(R u57 Z2947 57)⟩,⟨⟨Z677,Z3978,Z677,Z677⟩,Z1532,Z2263,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4046,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1750,(R u127 Z2428 127),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3598,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,Z4068,Z956,Z956⟩,Z1791,(R u116 Z2579 116)⟩,⟨⟨Z308,Z3817,Z308,Z308⟩,⟨Z1213,Z4139,Z1213,Z1213⟩,(R u101 Z1998 101),(R u127 Z2840 127)⟩,⟨⟨Z534,Z3931,Z534,Z534⟩,(R u92 Z1432 92),Z2196,(R u57 Z3002 57)⟩,⟨⟨Z775,Z3999,Z775,Z775⟩,Z1559,(R u110 (R u101 Z2310 101) 110),Z3321⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1053 21),Z4085,(R u21 Z1053 21),(R u21 Z1053 21)⟩,(R Z1842 u52 52),(R u116 Z2678 116)⟩,⟨⟨Z404,Z3862,Z404,Z404⟩,⟨Z1229,Z4159,Z1229,Z1229⟩,Z2042,(R u57 Z2915 57)⟩,⟨⟨Z565,Z3948,Z565,Z565⟩,(R u21 Z1464 21),Z2229,(R (R Z3076 u28 28) u52 52)⟩,⟨⟨Z792,(R Z4017 u20 20),Z792,Z792⟩,Z1609,(R u110 Z2374 110),Z3408⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3715,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1083 21),Z4104,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1894 101),(R u116 Z2694 116)⟩,⟨⟨Z471,Z3892,Z471,Z471⟩,Z1305,Z2064,(R u121 Z2933 121)⟩,⟨⟨Z621,Z3965,Z621,Z621⟩,Z1513,Z2251,(R u64 Z3160 64)⟩,⟨⟨Z816,Z4034,Z816,Z816⟩,(R u101 (R u65 Z1703 65) 101),(R u127 Z2411 127),Z3470⟩⟩,⟨⟨⟨Z187,Z3773,Z187,Z187⟩,⟨(R u21 Z1144 21),Z4121,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u110 (R u101 Z1939 101) 110),Z2776⟩,⟨⟨Z512,Z3914,Z512,Z512⟩,(R Z1366 u28 28),(R Z2140 u46 46),(R u57 Z2951 57)⟩,⟨⟨(R Z697 u46 46),Z3983,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1538,Z2267,(R u64 Z3276 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4051,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1755,(R Z2457 u46 46),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z983,Z4072,Z983,Z983⟩,Z1808,Z2610⟩,⟨⟨Z335,Z3823,Z335,Z335⟩,⟨Z1217,Z4145,Z1217,Z1217⟩,Z2011,(R u127 Z2850 127)⟩,⟨⟨Z545,Z3935,Z545,Z545⟩,(R u92 Z1436 92),Z2217,(R u57 Z3015 57)⟩,⟨⟨Z779,Z4003,Z779,Z779⟩,(R u127 Z1583 127),(R u110 Z2359 110),Z3327⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3663,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1062 85),Z4089,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u116 Z1854 116),(R u116 Z2682 116)⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1242 57),Z2047,(R u57 Z2919 57)⟩,⟨⟨(R Z588 u28 28),Z3952,(R Z588 u28 28),(R Z588 u28 28)⟩,(R u85 Z1482 85),Z2233,Z3105⟩,⟨⟨Z796,(R Z4021 u20 20),Z796,Z796⟩,(R u92 Z1633 92),(R u110 Z2379 110),Z3433⟩⟩,⟨⟨⟨Z148,Z3722,Z148,Z148⟩,⟨(R u85 Z1106 85),Z4108,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1901 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z475,Z3899,Z475,Z475⟩,(R Z1312 u28 28),(R u57 Z2076 57),(R u121 Z2937 121)⟩,⟨⟨Z645,Z3969,Z645,Z645⟩,Z1517,Z2255,(R u110 Z3201 110)⟩,⟨⟨Z821,Z4038,Z821,Z821⟩,Z1724,(R u127 Z2416 127),Z3495⟩⟩,⟨⟨⟨Z261,Z3778,Z261,Z261⟩,⟨(R u85 Z1167 85),Z4126,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u37 Z1959 37),Z2793⟩,⟨⟨Z517,Z3919,Z517,Z517⟩,Z1393,(R u110 Z2148 110),(R u57 Z2955 57)⟩,⟨⟨Z734,Z3987,Z734,Z734⟩,Z1542,Z2271,(R u64 Z3280 64)⟩,⟨⟨Z901,Z4055,Z901,Z901⟩,Z1762,(R u110 Z2474 110),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u92 Z1024 92) 116),Z4076,(R u116 (R u92 Z1024 92) 116),(R u116 (R u92 Z1024 92) 116)⟩,Z1813,(R Z2619 u52 52)⟩,⟨⟨(R Z352 u69 69),Z3830,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1221,Z4150,Z1221,Z1221⟩,Z2020,Z2859⟩,⟨⟨Z554,Z3940,Z554,Z554⟩,(R u92 Z1440 92),Z2221,(R u121 Z3029 121)⟩,⟨⟨Z783,Z4007,Z783,Z783⟩,(R u127 Z1589 127),(R u110 Z2366 110),Z3339⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3670,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1069 85),Z4093,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 Z1873 37),(R u116 Z2686 116)⟩,⟨⟨Z455,Z3875,Z455,Z455⟩,(R u121 Z1265 121),Z2052,(R u57 Z2924 57)⟩,⟨⟨Z592,Z3956,Z592,Z592⟩,Z1496,Z2237,(R Z3129 u63 63)⟩,⟨⟨Z806,(R Z4025 u20 20),Z806,Z806⟩,(R Z1656 u128 128),Z2383,Z3445⟩⟩,⟨⟨⟨Z159,Z3756,Z159,Z159⟩,⟨Z1128,Z4112,Z1128,Z1128⟩,(R u37 Z1908 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z491,Z3903,Z491,Z491⟩,Z1339,(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨⟨(R Z668 u69 69),Z3973,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1524,Z2259,(R u127 Z3257 127)⟩,⟨⟨Z825,Z4042,Z825,Z825⟩,Z1729,(R u127 Z2424 127),Z3517⟩⟩,⟨⟨⟨Z287,Z3784,Z287,Z287⟩,⟨Z1180,Z4130,Z1180,Z1180⟩,(R u37 Z1972 37),Z2798⟩,⟨⟨Z521,Z3923,Z521,Z521⟩,(R u92 Z1424 92),Z2170,(R u121 Z2976 121)⟩,⟨⟨Z745,Z3991,Z745,Z745⟩,Z1546,Z2276,(R u64 Z3284 64)⟩,⟨⟨Z921,Z4059,Z921,Z921⟩,Z1771,Z2511,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,Z4065,Z932,Z932⟩,Z1785,(R Z2562 u52 52)⟩,⟨⟨(R Z298 u69 69),Z3792,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1202,Z4136,Z1202,Z1202⟩,(R u101 Z1995 101),Z2813⟩,⟨⟨Z530,Z3928,Z530,Z530⟩,(R u92 Z1429 92),Z2193,(R u121 Z2982 121)⟩,⟨⟨Z772,Z3996,Z772,Z772⟩,Z1553,(R u37 Z2296 37),Z3317⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1049 21),Z4082,(R u21 Z1049 21),(R u21 Z1049 21)⟩,Z1822,(R u116 Z2675 116)⟩,⟨⟨Z400,Z3858,Z400,Z400⟩,⟨Z1226,Z4156,Z1226,Z1226⟩,Z2030,(R u116 Z2892 116)⟩,⟨⟨Z560,Z3945,Z560,Z560⟩,(R u21 Z1452 21),Z2226,(R u121 Z3040 121)⟩,⟨⟨Z789,Z4012,Z789,Z789⟩,(R u127 Z1599 127),(R u110 Z2371 110),Z3380⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1079 21),Z4099,(R u21 Z1079 21),(R u21 Z1079 21)⟩,(R u101 Z1890 101),(R u116 Z2691 116)⟩,⟨⟨Z465,Z3881,Z465,Z465⟩,Z1282,Z2057,(R u57 Z2929 57)⟩,⟨⟨Z613,Z3962,Z613,Z613⟩,Z1507,Z2242,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z812,(R Z4030 u20 20),Z812,Z812⟩,(R u37 (R u1 Z1678 1) 37),Z2400,Z3458⟩⟩,⟨⟨⟨Z180,Z3762,Z180,Z180⟩,⟨(R u21 Z1141 21),Z4118,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u110 (R u101 Z1933 101) 110),Z2764⟩,⟨⟨Z507,Z3910,Z507,Z507⟩,(R Z1363 u28 28),Z2117,(R u57 Z2948 57)⟩,⟨⟨Z692,Z3979,Z692,Z692⟩,Z1533,Z2264,(R (R u127 Z3262 127) u128 128)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4047,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1751,Z2430,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3602,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z957 u20 20),Z4069,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1796,(R u116 Z2583 116)⟩,⟨⟨Z309,Z3818,Z309,Z309⟩,⟨Z1214,Z4142,Z1214,Z1214⟩,(R u101 Z1999 101),(R u127 Z2841 127)⟩,⟨⟨Z539,Z3932,Z539,Z539⟩,(R u92 Z1433 92),Z2202,(R u57 Z3003 57)⟩,⟨⟨Z776,Z4000,Z776,Z776⟩,Z1565,(R u110 (R u101 Z2311 101) 110),Z3322⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3658,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4086,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R Z1843 u52 52),(R u116 Z2679 116)⟩,⟨⟨Z405,Z3863,Z405,Z405⟩,⟨Z1231,Z4162,Z1231,Z1231⟩,Z2043,(R u57 Z2916 57)⟩,⟨⟨Z570,Z3949,Z570,Z570⟩,(R u21 Z1467 21),Z2230,(R u116 (R u92 Z3087 92) 116)⟩,⟨⟨Z793,(R Z4018 u20 20),Z793,Z793⟩,(R u64 Z1610 64),(R u110 Z2375 110),Z3410⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1085 21),Z4105,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1895 101),(R u116 Z2695 116)⟩,⟨⟨Z472,Z3895,Z472,Z472⟩,(R Z1309 u28 28),(R u57 Z2067 57),(R u121 Z2934 121)⟩,⟨⟨Z622,Z3966,Z622,Z622⟩,Z1514,Z2252,(R u64 Z3162 64)⟩,⟨⟨Z817,Z4035,Z817,Z817⟩,(R u101 (R u65 Z1704 65) 101),Z2413,Z3488⟩⟩,⟨⟨⟨Z191,Z3774,Z191,Z191⟩,⟨Z1154,Z4122,Z1154,Z1154⟩,(R u110 (R u101 Z1940 101) 110),Z2777⟩,⟨⟨Z513,Z3915,Z513,Z513⟩,Z1367,Z2141,(R u57 Z2952 57)⟩,⟨⟨(R u110 Z710 110),Z3984,(R u110 Z710 110),(R u110 Z710 110)⟩,Z1539,Z2268,(R u64 Z3277 64)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4052,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1758,(R u110 Z2463 110),Z3547⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3614,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z984,Z4073,Z984,Z984⟩,Z1809,(R Z2615 u52 52)⟩,⟨⟨Z336,Z3824,Z336,Z336⟩,⟨Z1218,Z4146,Z1218,Z1218⟩,Z2016,Z2851⟩,⟨⟨Z547,Z3936,Z547,Z547⟩,(R u92 Z1437 92),Z2218,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z780,Z4004,Z780,Z780⟩,Z1585,(R u110 Z2361 110),Z3328⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1064 85),Z4090,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u116 Z1860 116),(R u116 Z2683 116)⟩,⟨⟨(R u65 Z440 65),Z3870,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1245 57),Z2048,(R u57 Z2921 57)⟩,⟨⟨(R Z589 u28 28),Z3953,(R Z589 u28 28),(R Z589 u28 28)⟩,(R u85 Z1484 85),Z2234,(R u57 Z3111 57)⟩,⟨⟨Z801,(R Z4022 u20 20),Z801,Z801⟩,(R u92 Z1638 92),(R u110 Z2380 110),Z3436⟩⟩,⟨⟨⟨Z150,Z3724,Z150,Z150⟩,⟨(R u85 Z1107 85),Z4109,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z476,(R Z3900 u20 20),Z476,Z476⟩,Z1313,(R u57 Z2080 57),(R u121 Z2938 121)⟩,⟨⟨Z647,Z3970,Z647,Z647⟩,Z1518,Z2256,(R u110 Z3204 110)⟩,⟨⟨Z822,Z4039,Z822,Z822⟩,Z1726,Z2417,Z3500⟩⟩,⟨⟨⟨Z262,Z3780,Z262,Z262⟩,⟨(R u85 Z1168 85),Z4127,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u37 Z1960 37),Z2794⟩,⟨⟨Z518,Z3920,Z518,Z518⟩,(R u92 Z1421 92),(R u110 Z2154 110),(R u57 Z2956 57)⟩,⟨⟨Z737,Z3988,Z737,Z737⟩,Z1543,Z2273,(R u64 Z3281 64)⟩,⟨⟨Z903,Z4056,Z903,Z903⟩,Z1763,(R u110 Z2476 110),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u92 Z1030 92) 116),Z4077,(R u116 (R u92 Z1030 92) 116),(R u116 (R u92 Z1030 92) 116)⟩,Z1814,(R u116 Z2623 116)⟩,⟨⟨Z353,Z3833,Z353,Z353⟩,⟨Z1222,Z4151,Z1222,Z1222⟩,Z2024,(R Z2882 u52 52)⟩,⟨⟨Z556,Z3941,Z556,Z556⟩,(R u92 Z1441 92),Z2222,(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z784,Z4008,Z784,Z784⟩,(R u127 Z1592 127),(R u110 Z2367 110),Z3341⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3672,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1073 85),Z4095,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u37 Z1875 37),(R u116 Z2687 116)⟩,⟨⟨Z459,Z3876,Z459,Z459⟩,(R u121 Z1268 121),Z2053,(R u57 Z2925 57)⟩,⟨⟨(R u92 Z597 92),Z3957,(R u92 Z597 92),(R u92 Z597 92)⟩,Z1500,Z2238,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z807,(R Z4026 u20 20),Z807,Z807⟩,Z1659,Z2387,Z3446⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3757,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1129,Z4114,Z1129,Z1129⟩,(R u37 Z1909 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z495,Z3905,Z495,Z495⟩,Z1341,(R u121 Z2102 121),(R u121 Z2944 121)⟩,⟨⟨(R Z669 u69 69),Z3974,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1527,Z2260,(R (R u127 Z3258 127) u128 128)⟩,⟨⟨Z826,Z4043,Z826,Z826⟩,Z1730,(R u127 Z2425 127),Z3519⟩⟩,⟨⟨⟨Z288,Z3786,Z288,Z288⟩,⟨Z1182,Z4131,Z1182,Z1182⟩,(R u101 Z1985 101),Z2802⟩,⟨⟨Z522,Z3924,Z522,Z522⟩,(R u92 Z1425 92),Z2183,(R u121 Z2977 121)⟩,⟨⟨Z747,Z3992,Z747,Z747⟩,Z1547,(R u37 Z2287 37),(R u64 (R Z3285 u63 63) 64)⟩,⟨⟨Z922,Z4060,Z922,Z922⟩,Z1773,Z2537,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,Z4066,Z936,Z936⟩,Z1787,(R Z2563 u52 52)⟩,⟨⟨Z300,Z3810,Z300,Z300⟩,⟨(R Z1204 u20 20),Z4137,(R Z1204 u20 20),(R Z1204 u20 20)⟩,(R u101 Z1996 101),(R Z2830 u63 63)⟩,⟨⟨Z531,Z3929,Z531,Z531⟩,(R u92 Z1430 92),Z2194,Z2999⟩,⟨⟨Z773,Z3997,Z773,Z773⟩,Z1554,(R u110 (R u101 Z2304 101) 110),Z3318⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3653,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 Z1050 21),Z4083,(R u21 Z1050 21),(R u21 Z1050 21)⟩,Z1825,(R u116 Z2676 116)⟩,⟨⟨Z402,Z3859,Z402,Z402⟩,⟨Z1227,Z4157,Z1227,Z1227⟩,Z2031,(R Z2909 u128 128)⟩,⟨⟨Z561,Z3946,Z561,Z561⟩,(R u21 Z1461 21),Z2227,(R u121 Z3041 121)⟩,⟨⟨Z790,Z4013,Z790,Z790⟩,Z1600,(R u110 Z2372 110),Z3395⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1080 21),Z4100,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1891 101),(R u116 Z2692 116)⟩,⟨⟨Z469,Z3887,Z469,Z469⟩,Z1288,Z2059,(R u121 Z2930 121)⟩,⟨⟨Z618,(R Z3963 u20 20),Z618,Z618⟩,Z1511,Z2243,(R u121 Z3150 121)⟩,⟨⟨Z813,(R Z4031 u20 20),Z813,Z813⟩,(R u101 (R u65 Z1692 65) 101),(R Z2406 u63 63),Z3465⟩⟩,⟨⟨⟨Z182,Z3763,Z182,Z182⟩,⟨(R u21 Z1142 21),Z4119,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u110 (R u101 Z1936 101) 110),Z2770⟩,⟨⟨Z508,Z3911,Z508,Z508⟩,(R Z1364 u28 28),(R Z2138 u46 46),(R u57 Z2949 57)⟩,⟨⟨(R Z694 u46 46),(R Z3981 u20 20),(R Z694 u46 46),(R Z694 u46 46)⟩,Z1536,Z2265,(R u127 Z3263 127)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4048,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1753,Z2435,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3606,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z959 u20 20),Z4070,(R Z959 u20 20),(R Z959 u20 20)⟩,Z1799,Z2592⟩,⟨⟨Z333,Z3820,Z333,Z333⟩,⟨Z1215,Z4143,Z1215,Z1215⟩,(R u101 Z2000 101),Z2842⟩,⟨⟨Z542,Z3933,Z542,Z542⟩,(R u92 Z1434 92),Z2203,(R u57 Z3013 57)⟩,⟨⟨Z777,Z4001,Z777,Z777⟩,Z1570,(R u110 Z2356 110),Z3323⟩⟩,⟨⟨⟨Z87,Z3660,Z87,Z87⟩,⟨(R u85 Z1060 85),Z4087,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R Z1844 u52 52),(R u116 Z2680 116)⟩,⟨⟨(R u1 Z415 1),Z3864,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1235,Z4163,Z1235,Z1235⟩,Z2045,(R u57 Z2917 57)⟩,⟨⟨(R Z586 u28 28),Z3950,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1470,Z2231,(R u116 (R u92 Z3093 92) 116)⟩,⟨⟨Z794,(R Z4019 u20 20),Z794,Z794⟩,(R u64 Z1622 64),(R u110 Z2377 110),Z3427⟩⟩,⟨⟨⟨Z139,Z3718,Z139,Z139⟩,⟨(R u21 Z1086 21),Z4106,(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u101 Z1896 101),(R u116 Z2696 116)⟩,⟨⟨Z473,Z3896,Z473,Z473⟩,(R Z1310 u28 28),(R u57 Z2070 57),(R u121 Z2935 121)⟩,⟨⟨(R Z642 u5 5),Z3967,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1515,Z2253,(R Z3183 u46 46)⟩,⟨⟨Z818,Z4036,Z818,Z818⟩,Z1712,(R u127 Z2414 127),Z3489⟩⟩,⟨⟨⟨Z247,Z3775,Z247,Z247⟩,⟨(R u85 Z1157 85),Z4124,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u101 Z1941 101),Z2790⟩,⟨⟨Z515,Z3916,Z515,Z515⟩,(R u92 Z1368 92),(R Z2142 u46 46),(R u57 Z2953 57)⟩,⟨⟨Z718,Z3985,Z718,Z718⟩,Z1540,Z2269,(R u64 Z3278 64)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4053,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1760,(R u110 Z2465 110),Z3550⟩⟩⟩,⟨⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨Z985,Z4074,Z985,Z985⟩,Z1810,(R Z2616 u52 52)⟩,⟨⟨Z344,Z3825,Z344,Z344⟩,⟨Z1219,Z4148,Z1219,Z1219⟩,Z2018,(R u127 Z2852 127)⟩,⟨⟨Z548,Z3937,Z548,Z548⟩,(R u92 Z1438 92),Z2219,(R u121 Z3027 121)⟩,⟨⟨Z781,Z4005,Z781,Z781⟩,(R u127 Z1586 127),(R u110 Z2362 110),Z3331⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1066 85),Z4091,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u116 Z1864 116),(R u116 Z2684 116)⟩,⟨⟨(R u65 Z443 65),Z3871,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1248 57),Z2049,(R u57 Z2922 57)⟩,⟨⟨(R Z590 u28 28),Z3954,(R Z590 u28 28),(R Z590 u28 28)⟩,(R u85 Z1487 85),Z2235,(R u57 Z3112 57)⟩,⟨⟨Z804,(R Z4023 u20 20),Z804,Z804⟩,Z1640,(R u110 Z2381 110),Z3437⟩⟩,⟨⟨⟨Z152,Z3752,Z152,Z152⟩,⟨(R u85 Z1111 85),Z4110,(R u85 Z1111 85),(R u85 Z1111 85)⟩,Z1905,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z478,Z3901,Z478,Z478⟩,(R Z1314 u28 28),(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨⟨Z648,Z3971,Z648,Z648⟩,Z1519,Z2257,(R Z3206 u128 128)⟩,⟨⟨Z823,Z4040,Z823,Z823⟩,Z1727,(R u127 Z2418 127),Z3505⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3782,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u85 Z1170 85),Z4128,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u37 Z1961 37),Z2795⟩,⟨⟨Z519,Z3921,Z519,Z519⟩,(R u92 Z1422 92),(R u110 Z2156 110),(R u121 Z2973 121)⟩,⟨⟨Z743,Z3989,Z743,Z743⟩,Z1544,Z2274,(R u64 Z3282 64)⟩,⟨⟨(R Z904 u20 20),Z4057,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1765,(R Z2486 u128 128),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3641,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u92 Z1033 92) 116),Z4079,(R u116 (R u92 Z1033 92) 116),(R u116 (R u92 Z1033 92) 116)⟩,Z1815,(R u116 Z2626 116)⟩,⟨⟨Z365,Z3835,Z365,Z365⟩,⟨Z1223,Z4152,Z1223,Z1223⟩,Z2025,(R u116 Z2886 116)⟩,⟨⟨Z557,Z3942,Z557,Z557⟩,(R u92 Z1444 92),Z2223,(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z786,Z4009,Z786,Z786⟩,(R u127 Z1595 127),(R u110 Z2368 110),Z3351⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3696,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4096,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u37 Z1885 37),(R u116 Z2688 116)⟩,⟨⟨Z460,Z3877,Z460,Z460⟩,(R u121 Z1271 121),Z2054,(R u57 Z2926 57)⟩,⟨⟨(R u92 Z601 92),Z3958,(R u92 Z601 92),(R u92 Z601 92)⟩,Z1501,Z2239,(R u121 Z3137 121)⟩,⟨⟨Z809,(R Z4027 u20 20),Z809,Z809⟩,(R u37 (R u1 Z1666 1) 37),Z2389,Z3452⟩⟩,⟨⟨⟨Z174,Z3758,Z174,Z174⟩,⟨(R u21 Z1130 21),Z4115,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u37 Z1911 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z502,Z3907,Z502,Z502⟩,Z1352,(R u121 Z2106 121),(R u121 Z2945 121)⟩,⟨⟨(R Z670 u69 69),Z3975,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1529,Z2261,(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z830,Z4044,Z830,Z830⟩,Z1732,Z2426,Z3521⟩⟩,⟨⟨⟨Z289,Z3787,Z289,Z289⟩,⟨Z1190,Z4133,Z1190,Z1190⟩,(R u101 Z1986 101),Z2804⟩,⟨⟨Z524,Z3925,Z524,Z524⟩,(R u92 Z1426 92),Z2188,(R u121 Z2978 121)⟩,⟨⟨Z749,Z3993,Z749,Z749⟩,Z1549,(R u37 Z2290 37),(R u64 (R Z3286 u63 63) 64)⟩,⟨⟨Z924,Z4061,Z924,Z924⟩,Z1774,Z2541,Z3574⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
