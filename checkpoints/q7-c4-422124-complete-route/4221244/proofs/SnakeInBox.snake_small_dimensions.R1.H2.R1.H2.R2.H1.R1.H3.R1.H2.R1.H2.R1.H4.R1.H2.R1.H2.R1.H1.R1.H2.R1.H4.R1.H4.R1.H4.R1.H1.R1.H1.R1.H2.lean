import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s1884193 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 123710025162911) (lf 138550545711156) (lf 141838207991812)) (node (lf 106113677910173) (lf 9445818463007429755056) (lf 106113677910173) (lf 106113677910173)) (node (lf 101717107974313) (lf 8657838145) (lf 101717107974313) (lf 101717107974313)) (node (lf 14832738501) (lf 3482023) (lf 14832738501) (lf 14832738501))) (node (node (lf 3556974613) (lf 134156258181349) (lf 131955757547606) (lf 3556974613)) (node (lf 55528894308389) (lf 137455464251602) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472885) (lf 3383707) (lf 139101174472885) (lf 139101174472885)) (node (lf 712787) (lf 92369177608216) (lf 712787) (lf 712787))) (node (node (lf 118209782210711) (lf 7047274537) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464596172608782356) (lf 16577650871) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 6778593349) (lf 3522869) (lf 6778593349) (lf 6778593349)) (node (lf 9076798001593970114710) (lf 131951865233436) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 85837127663781805736280084) (lf 128108474212521) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515577) (lf 9445872513900345000124) (lf 1515577) (lf 1515577)) (node (lf 12101532530700077006856) (lf 3391829) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 8389369885) (lf 1867876) (lf 8389369885) (lf 8389369885)))) (node (node (node (lf 4764803079) (lf 14967038159) (lf 123157516910646) (lf 4764803079)) (node (lf 123705863954577) (lf 1007699) (lf 123705863954577) (lf 123705863954577)) (node (lf 101717107875993) (lf 17249050817) (lf 101717107875993) (lf 101717107875993)) (node (lf 14966989007) (lf 3219847) (lf 14966989007) (lf 14966989007))) (node (node (lf 10470228117) (lf 1892455) (lf 131956697071716) (lf 10470228117)) (node (lf 127555698237576) (lf 2023543) (lf 127555698237576) (lf 127555698237576)) (node (lf 11732417495893935505438) (lf 3408153) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 186923151409172) (lf 117657945423896) (lf 186923151409172) (lf 186923151409172))) (node (node (lf 10330320810210796666888) (lf 57731139051561) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1098981675520925844) (lf 7919697976) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 13691846853) (lf 3522871) (lf 13691846853) (lf 13691846853)) (node (lf 123709622395033) (lf 100066161770526) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 1302559) (lf 132507057823949) (lf 1302559) (lf 1302559)) (node (lf 31339772715033) (lf 1153058960071049438) (lf 31339772715033) (lf 31339772715033)) (node (lf 8560262142083443769540) (lf 3539285) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 123709890863261) (lf 98967321215016) (lf 123709890863261) (lf 123709890863261)))) (node (node (node (lf 79791760605864921497911300) (lf 9445746397716005191888) (lf 117660629778496) (lf 79791760605864921497911300)) (node (lf 106113677893777) (lf 679987) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115288604825) (lf 141304224686305) (lf 106115288604825) (lf 106115288604825)) (node (lf 1712209) (lf 3383707) (lf 1712209) (lf 1712209))) (node (node (lf 30238650343447) (lf 130857454854342) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243495) (lf 7986798679) (lf 4228243495) (lf 4228243495)) (node (lf 12819292319) (lf 3195163) (lf 12819292319) (lf 12819292319)) (node (lf 1761367) (lf 138548666662936) (lf 1761367) (lf 1761367))) (node (node (lf 10330428900450345582600) (lf 132506789404901) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 93694038668630720082395158) (lf 16980599003) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 56630687899719) (lf 3227973) (lf 56630687899719) (lf 56630687899719)) (node (lf 6376087635) (lf 138549069316126) (lf 6376087635) (lf 6376087635))) (node (node (lf 105014166282395) (lf 138554371768524) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362543157) (lf 1153056760510791870) (lf 4362543157) (lf 4362543157)) (node (lf 1794253) (lf 3539287) (lf 1794253) (lf 1794253)) (node (lf 53332690001951) (lf 125355600674856) (lf 53332690001951) (lf 53332690001951)))) (node (node (node (lf 13825605775) (lf 9445746396616225063072) (lf 126457259802696) (lf 13825605775)) (node (lf 123705863905425) (lf 2007251) (lf 123705863905425) (lf 123705863905425)) (node (lf 68723839311925) (lf 3350935) (lf 68723839311925) (lf 68723839311925)) (node (lf 132505178579145) (lf 123154966773776) (lf 132505178579145) (lf 132505178579145))) (node (node (lf 47832446984211) (lf 1908841) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691421747) (lf 2023639) (lf 3691421747) (lf 3691421747)) (node (lf 9445602264933595545760) (lf 3260715) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8191327264458147414166) (lf 100066027552796) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 17044376608787) (lf 132506789404841) (lf 17044376608787) (lf 17044376608787)) (node (lf 135252682408119) (lf 14020102025499227553884) (lf 135252682408119) (lf 135252682408119)) (node (lf 117661570236615) (lf 3342667) (lf 117661570236615) (lf 117661570236615)) (node (lf 9224371956933029675162) (lf 1572928) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 18144022437905) (lf 1974385) (lf 18144022437905) (lf 18144022437905)) (node (lf 4362543145) (lf 8658067521) (lf 4362543145) (lf 4362543145)) (node (lf 100344827939109294114897932) (lf 3514795) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 123710025195735) (lf 105565196386356) (lf 123710025195735) (lf 123710025195735))))) (node (node (node (node (lf 872488965) (lf 15101321423) (lf 105565330604086) (lf 872488965)) (node (lf 123705863954589) (lf 1007735) (lf 123705863954589) (lf 123705863954589)) (node (lf 101717107974297) (lf 70926084087873) (lf 101717107974297) (lf 101717107974297)) (node (lf 15906480325) (lf 3359091) (lf 15906480325) (lf 15906480325))) (node (node (lf 1946329093) (lf 129757943210180) (lf 126458870415456) (lf 1946329093)) (node (lf 56628540153895) (lf 16980549861) (lf 56628540153895) (lf 56628540153895)) (node (lf 139101174472861) (lf 3326217) (lf 139101174472861) (lf 139101174472861)) (node (lf 14698602707) (lf 98966247473176) (lf 14698602707) (lf 14698602707))) (node (node (lf 100066162573463) (lf 7584161893) (lf 100066162573463) (lf 100066162573463)) (node (lf 11363446580124630417428) (lf 8590901352) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6778560517) (lf 3359031) (lf 6778560517) (lf 6778560517)) (node (lf 123709622509769) (lf 138548935098396) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 85837127663780156267462668) (lf 132506789159081) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 31339772813337) (lf 9445872513899808129212) (lf 31339772813337) (lf 31339772813337)) (node (lf 114912455614661) (lf 3424597) (lf 114912455614661) (lf 114912455614661)) (node (lf 139103322218715) (lf 1884262) (lf 139103322218715) (lf 139103322218715)))) (node (node (node (lf 1122313) (lf 14967038111) (lf 126456051843126) (lf 1122313)) (node (lf 123708011454623) (lf 1007667) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288703145) (lf 17248952545) (lf 106115288703145) (lf 106115288703145)) (node (lf 14966972615) (lf 3416479) (lf 14966972615) (lf 14966972615))) (node (node (lf 1237015) (lf 57731273482311) (lf 131956831289446) (lf 1237015)) (node (lf 1044936280432255112) (lf 974951) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 106115691372703) (lf 3473689) (lf 106115691372703) (lf 106115691372703)) (node (lf 186922480205844) (lf 123155503644696) (lf 186922480205844) (lf 186922480205844))) (node (node (lf 10330428900450345598996) (lf 7584161865) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 134152768102548) (lf 8590786616) (lf 134152768102548) (lf 134152768102548)) (node (lf 15302459589) (lf 3277119) (lf 15302459589) (lf 15302459589)) (node (lf 119311374549144) (lf 105563719991326) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 52231030448159) (lf 139104127590605) (lf 52231030448159) (lf 52231030448159)) (node (lf 3825655849) (lf 1153058960071049406) (lf 3825655849) (lf 3825655849)) (node (lf 8560226109437932765320) (lf 3359063) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139103322218653) (lf 100066832859176) (lf 139103322218653) (lf 139103322218653)))) (node (node (node (lf 110512261243017) (lf 9445746397716005191840) (lf 131954281152576) (lf 110512261243017)) (node (lf 123705863938193) (lf 13651140118577370775602) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228358203) (lf 141304224555201) (lf 4228358203) (lf 4228358203)) (node (lf 101553901350691461298454544) (lf 1179664) (lf 101553901350691461298454544) (lf 101553901350691461298454544))) (node (node (lf 47830836387863) (lf 135255501365446) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751733905) (lf 7986798647) (lf 106114751733905) (lf 106114751733905)) (node (lf 105565935550622) (lf 3326235) (lf 105565935550622) (lf 105565935550622)) (node (lf 12618104422856248672278) (lf 86871887822876) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 88520954929301) (lf 128108608659657) (lf 88520954929301) (lf 88520954929301)) (node (lf 93696104730989123407855638) (lf 2056411) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 56630687883271) (lf 3457353) (lf 56630687883271) (lf 56630687883271)) (node (lf 14967087323) (lf 1376296) (lf 14967087323) (lf 14967087323))) (node (node (lf 8191210140627843072142) (lf 16175194343) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 31339638497305) (lf 2105473) (lf 31339638497305) (lf 31339638497305)) (node (lf 1794255) (lf 3211615) (lf 1794255) (lf 1794255)) (node (lf 52232909938719) (lf 131952670539816) (lf 52232909938719) (lf 52232909938719)))) (node (node (node (lf 82814444134824463330082835) (lf 1876069) (lf 131954818023496) (lf 82814444134824463330082835)) (node (lf 123708011454617) (lf 2056439) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311901) (lf 3449251) (lf 68723839311901) (lf 68723839311901)) (node (lf 132506252353737) (lf 85772107743256) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 47832447049751) (lf 7047274597) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959873587) (lf 2023607) (lf 3959873587) (lf 3959873587)) (node (lf 9445602264933327044768) (lf 3375413) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076798002144061571222) (lf 105563585773596) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 10404369013426501156891) (lf 128108608430249) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1107989974287310998) (lf 14020102025499227422780) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 126457663258823) (lf 3457357) (lf 126457663258823) (lf 126457663258823)) (node (lf 1810525) (lf 1638472) (lf 1810525) (lf 1810525))) (node (node (lf 35736342749209) (lf 132507192107217) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362543129) (lf 70926889394241) (lf 4362543129) (lf 4362543129)) (node (lf 14027432133) (lf 3457381) (lf 14027432133) (lf 14027432133)) (node (lf 15101321435) (lf 117659824472116) (lf 15101321435) (lf 15101321435))))) (node (node (node (node (lf 4630585349) (lf 15101321375) (lf 109963377180726) (lf 4630585349)) (node (lf 106113677910169) (lf 974931) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288719529) (lf 17249050865) (lf 106115288719529) (lf 106115288719529)) (node (lf 6375989319) (lf 3252619) (lf 6375989319) (lf 6375989319))) (node (node (lf 3557007381) (lf 134155989721284) (lf 131956428636256) (lf 3557007381)) (node (lf 1384489) (lf 16980549813) (lf 1384489) (lf 1384489)) (node (lf 139100905971869) (lf 3490067) (lf 139100905971869) (lf 139100905971869)) (node (lf 14631485651) (lf 100065759117336) (lf 14631485651) (lf 14631485651))) (node (node (lf 117658348617879) (lf 7047258185) (lf 117658348617879) (lf 117658348617879)) (node (lf 103366442524820) (lf 70376663875640) (lf 103366442524820) (lf 103366442524820)) (node (lf 11953940561512800755716) (lf 3408183) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 123709622509721) (lf 1294366) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 85837127663781805736230924) (lf 68727060930661) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 3825655861) (lf 9445872510601273245884) (lf 3825655861) (lf 3825655861)) (node (lf 110514274869385) (lf 3473749) (lf 110514274869385) (lf 110514274869385)) (node (lf 123709890977949) (lf 1966192) (lf 123709890977949) (lf 123709890977949)))) (node (node (node (lf 40133852274697) (lf 1843297) (lf 131953610063926) (lf 40133852274697)) (node (lf 106113677893785) (lf 811091) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288703129) (lf 17248952513) (lf 106115288703129) (lf 106115288703129)) (node (lf 16040714439) (lf 3441021) (lf 16040714439) (lf 16040714439))) (node (node (lf 30238247673875) (lf 57731273252903) (lf 138554572243056) (lf 30238247673875)) (node (lf 163831125229612) (lf 974935) (lf 163831125229612) (lf 163831125229612)) (node (lf 12953575607) (lf 3490073) (lf 12953575607) (lf 12953575607)) (node (lf 1531274456344330260) (lf 126454038577176) (lf 1531274456344330260) (lf 1531274456344330260))) (node (node (lf 10330428896601853558792) (lf 7584161833) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 134153036538004) (lf 8389615675) (lf 134153036538004) (lf 134153036538004)) (node (lf 15302492357) (lf 3350935) (lf 15302492357) (lf 15302492357)) (node (lf 1794139) (lf 123155906297886) (lf 1794139) (lf 1794139))) (node (node (lf 52228882915351) (lf 131957302001868) (lf 52228882915351) (lf 52228882915351)) (node (lf 3825655833) (lf 1153058960070918334) (lf 3825655833) (lf 3825655833)) (node (lf 8560262142083443753096) (lf 3408215) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1135028616763637916) (lf 105564391079976) (lf 1135028616763637916) (lf 1135028616763637916)))) (node (node (node (lf 15944059559941) (lf 9445746397716005126304) (lf 138551351017536) (lf 15944059559941)) (node (lf 123708011454621) (lf 2023669) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228341787) (lf 141303419248833) (lf 4228341787) (lf 4228341787)) (node (lf 123709085573321) (lf 100065222246416) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 47830433718279) (lf 1108016365787996358) (lf 47830433718279) (lf 47830433718279)) (node (lf 132504104607913) (lf 7986667575) (lf 132504104607913) (lf 132504104607913)) (node (lf 1581121) (lf 3440925) (lf 1581121) (lf 1581121)) (node (lf 12618104419007622332438) (lf 1277980) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 119307280507029) (lf 128108608659625) (lf 119307280507029) (lf 119307280507029)) (node (lf 93696104703966975552176150) (lf 2072701) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 118211393167559) (lf 3195211) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832853203) (lf 1474612) (lf 14832853203) (lf 14832853203))) (node (node (lf 1318945) (lf 16175194319) (lf 1318945) (lf 1318945)) (node (lf 3825639465) (lf 8658067569) (lf 3825639465) (lf 3825639465)) (node (lf 14631420108) (lf 3277151) (lf 14631420108) (lf 14631420108)) (node (lf 52232641437727) (lf 138549740404776) (lf 52232641437727) (lf 52232641437727)))) (node (node (node (lf 1220629) (lf 57731139018789) (lf 125358687682646) (lf 1220629)) (node (lf 123708011454609) (lf 2023635) (lf 123708011454609) (lf 123708011454609)) (node (lf 68723570810909) (lf 3514795) (lf 68723570810909) (lf 68723570810909)) (node (lf 132506252353681) (lf 86871619387416) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 100615985504407) (lf 7584161895) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691405331) (lf 16577781975) (lf 3691405331) (lf 3691405331)) (node (lf 9445602263833815416992) (lf 3424565) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076770979996205891734) (lf 123155772080156) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 10404369013426501148690) (lf 132506789388489) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 135252279746710) (lf 9445872513900345131228) (lf 135252279746710) (lf 135252279746710)) (node (lf 1646665) (lf 3260753) (lf 1646665) (lf 1646665)) (node (lf 8389402717) (lf 1753174) (lf 8389402717) (lf 8389402717))) (node (node (lf 18143888220177) (lf 132507057856721) (lf 18143888220177) (lf 18143888220177)) (node (lf 3825541145) (lf 8657969249) (lf 3825541145) (lf 3825541145)) (node (lf 14832771277) (lf 3539301) (lf 14832771277) (lf 14832771277)) (node (lf 123710025162959) (lf 123157382692916) (lf 123710025162959) (lf 123710025162959))))) (node (node (node (node (lf 2617319431) (lf 14967070935) (lf 117659958689846) (lf 2617319431)) (node (lf 123705863954585) (lf 974899) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288719513) (lf 17249050849) (lf 106115288719513) (lf 106115288719513)) (node (lf 14027448519) (lf 3449251) (lf 14027448519) (lf 14027448519))) (node (node (lf 99516339658901) (lf 134156258156740) (lf 138553498501216) (lf 99516339658901)) (node (lf 127555698294953) (lf 16443547829) (lf 127555698294953) (lf 127555698294953)) (node (lf 1564735) (lf 3375385) (lf 1564735) (lf 1564735)) (node (lf 186923151409220) (lf 105563317338136) (lf 186923151409220) (lf 186923151409220))) (node (node (lf 1253401) (lf 7047258153) (lf 1253401) (lf 1253401)) (node (lf 134153036562613) (lf 8590901304) (lf 134153036562613) (lf 134153036562613)) (node (lf 125907840344261) (lf 3506487) (lf 125907840344261) (lf 125907840344261)) (node (lf 119311441666201) (lf 98966650126366) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 103914654638235) (lf 139104396091621) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362543159) (lf 16040845503) (lf 4362543159) (lf 4362543159)) (node (lf 128107132035271) (lf 3490133) (lf 128107132035271) (lf 128107132035271)) (node (lf 139103322218701) (lf 2064508) (lf 139103322218701) (lf 139103322218701)))) (node (node (node (lf 40134926082057) (lf 70925010329693) (lf 138550679928886) (lf 40134926082057)) (node (lf 123705863938201) (lf 811059) (lf 123705863938201) (lf 123705863938201)) (node (lf 101716973658265) (lf 17248821441) (lf 101716973658265) (lf 101716973658265)) (node (lf 16040714383) (lf 3506557) (lf 16040714383) (lf 16040714383))) (node (node (lf 47830433718291) (lf 135255904026855) (lf 47830433718291) (lf 47830433718291)) (node (lf 4094009381) (lf 974903) (lf 4094009381) (lf 4094009381)) (node (lf 12953575583) (lf 3522841) (lf 12953575583) (lf 12953575583)) (node (lf 186923151294484) (lf 131951596797976) (lf 186923151294484) (lf 186923151294484))) (node (node (lf 10330428900450345598984) (lf 7047028777) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1499191) (lf 2072827) (lf 1499191) (lf 1499191)) (node (lf 1630279) (lf 3547567) (lf 1630279) (lf 1630279)) (node (lf 6376104027) (lf 131951999451166) (lf 6376104027) (lf 6376104027))) (node (node (lf 88521357615255) (lf 138554573168844) (lf 88521357615255) (lf 88521357615255)) (node (lf 35737953542169) (lf 1153058959534047422) (lf 35737953542169) (lf 35737953542169)) (node (lf 181425459019852) (lf 3490135) (lf 181425459019852) (lf 181425459019852)) (node (lf 1826911) (lf 109962437656616) (lf 1826911) (lf 1826911)))) (node (node (node (lf 42333143965709) (lf 9445746397715736690848) (lf 117661166649416) (lf 42333143965709)) (node (lf 106113677861009) (lf 2056437) (lf 106113677861009) (lf 106113677861009)) (node (lf 1548349) (lf 3326211) (lf 1548349) (lf 1548349)) (node (lf 132505178595529) (lf 117657408552976) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 47832447000599) (lf 135255904018630) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607889) (lf 2023655) (lf 132504104607889) (lf 132504104607889)) (node (lf 106115691389089) (lf 3522845) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076798002144061571270) (lf 98966515908636) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 7969822190145161560200) (lf 132506789404873) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 93696104730989123407757334) (lf 70926889492541) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 127008023060679) (lf 3244363) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846135515) (lf 1490998) (lf 16846135515) (lf 16846135515))) (node (node (lf 18144022470681) (lf 131957436235982) (lf 18144022470681) (lf 18144022470681)) (node (lf 3825639449) (lf 8658067553) (lf 3825639449) (lf 3825639449)) (node (lf 6241755205) (lf 3342687) (lf 6241755205) (lf 6241755205)) (node (lf 12913153249393756454942) (lf 100067638165556) (lf 12913153249393756454942) (lf 12913153249393756454942)))) (node (node (node (lf 1946361877) (lf 13134550210374361710628) (lf 126458199326806) (lf 1946361877)) (node (lf 7084274890716363292816) (lf 2056403) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557138589) (lf 3547567) (lf 106115557138589) (lf 106115557138589)) (node (lf 8855378520966094717072) (lf 1245208) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 118209782161559) (lf 7047274569) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482805) (lf 16577781943) (lf 1482805) (lf 1482805)) (node (lf 1613893) (lf 3506485) (lf 1613893) (lf 1613893)) (node (lf 9076798002144061472918) (lf 125354795368476) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 10604478619) (lf 132506789388457) (lf 10604478619) (lf 10604478619)) (node (lf 135252682399894) (lf 9445872513900345131196) (lf 135252682399894) (lf 135252682399894)) (node (lf 40136939708425) (lf 3375445) (lf 40136939708425) (lf 40136939708425)) (node (lf 6510321693) (lf 1835104) (lf 6510321693) (lf 6510321693))) (node (node (lf 53330676293657) (lf 9445818464106941382832) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288719541) (lf 8657969217) (lf 106115288719541) (lf 106115288719541)) (node (lf 15906513101) (lf 3285391) (lf 15906513101) (lf 15906513101)) (node (lf 15101321431) (lf 131953475846196) (lf 15101321431) (lf 15101321431))))))
set_option maxRecDepth 65536 in
private def p1884193 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102e205823d0819 0xb8a0d9c1a10365 0x302171c2e5052e 0x322172c0b90042) (w 0x6da064c11f021a 0xdaa217c2b90412 0xe441a144318722 0x12a193c3270687)) (q (w 0xa7c1744433806e 0x2e40694435853a 0x6840d444378076 0x6e414e81be8873) (w 0x6fe0fe81550373 0x109c20a808b07a1 0x43c08683ec8877 0xb3c18482e087db))) (q (q (w 0xdac1c8835e887b 0x26c04283cc86d7 0x10fe16782e08723 0x110609082a50879) (w 0xa4e19083830525 0xc8615d813101b5 0x8ca1b0c38b06c1 0xe2e0ab8383857a)) (q (w 0xd8a190c3210805 0x6b419a8387870e 0xc1c21f41ad80ca 0xcc61c48330866b) (w 0xfa221fc0b50279 0x110e1f683f90222 0x1116152812105c1 0x216042812f0275)))) (q (q (q (w 0xb1a223c2bb01b5 0x1ca224c2af01ca 0x4241fb4073825e 0x40c1f543e987d2) (w 0xd921f4c3e9021e 0x87c0d5837b0702 0xfae1bc836686f7 0x112e1fe809b07f1)) (q (w 0x372226c0b50155 0xb440ec429d853a 0x114615682c6889f 0x5d2229c2bb01b9) (w 0x8640c581d30302 0x2d409d418b842e 0x22c102807283a7 0xf5c16080dc80e7))) (q (q (w 0x1136131844c88ab 0xba222bc28305b5 0xe141ab4459859e 0x9ae135822086af) (w 0xdba18bc319062d 0xad421b431986f2 0xc7c197436f81c6 0xe160a081a6865f)) (q (w 0xe321dbc01f076d 0xa240d44387870e 0xc741c6836705b6 0xa2619e833f0636) (w 0xa4418d83630351 0xa2416d80c1071a 0xb6e01080ef0232 0x30a18dc31f0691))))) (q (q (q (q (w 0xc7601080e30172 0x30218fc31f0681 0x464010828b0512 0x6a2060c2db01de) (w 0xa0c14282d9070e 0x46601080c281df 0xa0e195838106a5 0x142144c021076d)) (q (w 0xd8419440518506 0x46618f81188507 0xa2e0d482830095 0xbaa16cc2830351) (w 0xa1c06842db859e 0x4c02b40d181ae 0x8940c1822080af 0xa1e0f081a881af))) (q (q (w 0xbae0d181f9036d 0xb0409681ff05d9 0x6cc1b581a88653 0xcf610282ec8657) (w 0xf2a024c2d90091 0xb6601580330642 0x54421c836b0369 0x85a190c1a10562)) (q (w 0xfc22a43418402 0xd4e09680d88693 0xc3c19443638576 0xd9e18781388653) (w 0xb0a16fc26705bd 0xaf411b436b855a 0x618b8000846f 0xe0a18bc2b7045d)))) (q (q (q (w 0xbd4161438384a2 0x9341238428870f 0xede096813a871b 0x111a214c3870825) (w 0x6841434437825a 0xd2606783488873 0x3841b180eb07ad 0xdaa223c0f907b2)) (q (w 0x94143445585ea 0xcae0d0832a88b7 0x5140b7835706a1 0xbe417f842c828b) (w 0x93c126841a86a3 0xbbc14d82f086af 0x660c780188537 0x10da0c7c1c3037d))) (q (q (w 0x9c06441bf81fe 0xb9607182e48193 0xb62135c2a304d5 0xc9400d42d9806e) (w 0x2b619c80ac8037 0x5ba177c35502dd 0xd6c0bc416f86b2 0xde419641798702)) (q (w 0x6e1bc801a85e3 0xbba192c34f066d 0xdfc1ae42ef8712 0x2b61bf80ac865b) (w 0xc8a199c34d0665 0xafc1194323869a 0x9b613682dc857f 0x560a180150359)))))) (q (q (q (q (q (w 0x8ba0d6c2f9058d 0x1440b0433784e6 0x58614181ae80a3 0x34a0d7c2cf05d9) (w 0x36a016c02d017a 0xb0407f80410256 0x4b409783c881b7 0xce618481ae8507)) (q (w 0xd2a1a6c2fd0595 0x2b60898129015a 0xb22089c131035d 0xabc16441298556) (w 0x48408f83c28697 0xa9409080c6869f 0x104a1acc0ff06ab 0x10521adc3050612))) (q (q (w 0xd6e1ad842d061a 0xb2a1aec2730535 0xbdc16543798602 0xe0609083e686ff) (w 0x8d615c82730469 0xd661eb835907cd 0xf5c1c4c0ff06c5 0xb2c18083d88787)) (q (w 0xc0417b84148827 0xb241578358886f 0x11761a583d686b3 0x104c16582f706b1) (w 0x104e13a845886b3 0xd661ac824707c1 0x8d612b81570469 0x13e027832701a1)))) (q (q (q (w 0x4f2193c11f0189 0x9dc22c40b7816e 0x117e10381b6827b 0xb1a230c259066d) (w 0xaac16144638556 0xa1614282c288cb 0xb720cac195042d 0xe3c22b446784ce)) (q (w 0xb0a1c7c3eb0586 0x9a41404457855e 0xfc412183f288d3 0xfc14e81bc87e3) (w 0x9e0138326837b 0xa7617e824b08ad 0x1192193c24b07e5 0xaec06c43f3847a))) (q (q (w 0x11b60cd821688d7 0x7440d4446f8386 0xdc0da41cf839e 0x10fe085843e83a3) (w 0xb1a0b0c1610095 0xabc163447185ee 0x66c0e1821088e7 0x11de157847088eb)) (q (w 0x11e615b827305d1 0xa6a23dc0e7058d 0x21223ec2750406 0xa5421e447f816a) (w 0x120608580c4887b 0xb22241c24f0595 0x98c0534485848e 0xb22243c0b50216))))) (q (q (q (q (w 0x7ac19a4489848a 0xc7c1be41eb824a 0xdf607180d2866b 0x882245c0950429) (w 0x92c165448d84ce 0x124612782c8891f 0x84a233c2a308cd 0x1202189c3130136)) (q (w 0x39c1644493823e 0x125e11f82c8892b 0x121615780eb0909 0x113a24cc24d0589) (w 0x3b4164444f83f2 0xb7e15182de8937 0xb2a0cbc19704fd 0xc04161427f8472))) (q (q (w 0x127e0d181ba893b 0xca2248c0f50921 0xab416444a1859e 0x129617c82ca8947) (w 0x32a253c2fd0585 0x80c20944a9854e 0xaec09880de8407 0x12ae08084a88827)) (q (w 0x562256c0fb091d 0x12be1178231057a 0x113a258c1250775 0x10aa227c1e30346) (w 0xb22215c23f0496 0x68c22f44b381ee 0x95415f445f8572 0x12d617b836a857f)))) (q (q (q (w 0xdaa25bc2ff0595 0x3ec0d644b985f2 0x9cc15b82da8977 0x12f615782c485b7) (w 0x12ba24cc2f50931 0xb0a118c231030e 0x6340ac44af85ee 0x9d40cb4159845e)) (q (w 0x65e07282c8831b 0x86202bc1c900ad 0x3dc16341898312 0x13060ce8216897f) (w 0x118216dc30505b5 0xb040de4461856e 0x74615a81d0837b 0xcaa09ec2b90279))) (q (q (w 0x90c1c344c3855a 0x560118014898b 0x1162011c0f907a5 0xcd410f40f9860e) (w 0x66c0e540c38186 0x44a10ac213042a 0xdc02641138576 0xaec150421f81da)) (q (w 0xdcc0fb4335859e 0x5440da42ef85de 0x2f406a41518562 0xabc20340398072) (w 0xbf42164459855a 0x62410944c785ee 0x132608283628313 0xbaa24cc0f50931))))))) (q (q (q (q (q (q (w 0x44a175c2bd02ae 0x38425144cb860e 0x133e1578196899b 0x1052268c101018d) (w 0x34a269c2ff05ea 0x2e415a80e3006e 0x38e128822e81a7 0x346051803101a1)) (q (w 0x135606a829103a1 0xb2226bc44707a5 0x77406044d98472 0xbc01a80008183) (w 0xd607d82ca805f 0xdc004800709a9 0x2608a805a800f 0xb2a02dc2f90585))) (q (q (w 0xa8c11041158046 0x132e10284ca89ab 0x6d20d7c307035d 0xbe017800102a6) (w 0x10341e782050225 0xbcc17f8351084a 0x81618582148227 0x12c20f5c2a503d5)) (q (w 0x6fc1dd43518242 0x3f425143cf8772 0x1e4004801a8963 0x4401680bd00fa) (w 0x5bc19983230002 0x5dc0a08143000e 0x6ac219821f039e 0x6840e881850352)))) (q (q (q (w 0x1e15680370366 0xf32004c4b107a5 0xd9a008c081012a 0x1141e7401b825a) (w 0x57c0a2402d826a 0x6d40268185000a 0x6ac0bb81b3039e 0x114a002c1a10352)) (q (w 0x66c0b4404d8206 0x434013408184ae 0x50e22384a2817b 0x103a0a2c12d07b1) (w 0x724236415f86c6 0xaec096833882d3 0x4b4083846a82ef 0x10541d8840f0393))) (q (q (w 0xadc13980e2839f 0xaec09682ec81c7 0xeac10a83ae8647 0x83e10782c2842b) (w 0xfdc1fc82cf0645 0xf62199c3f90612 0x2ec14943398882 0xf9407183e28177)) (q (w 0xe0409c429387c2 0xd9e187812f0273 0xe7205dc2cd0175 0xb361c883ab0116) (w 0x236046809b0779 0xf5a1c8c4d70945 0xc2c10a43cd8392 0xd9c1e84215875e))))) (q (q (q (q (w 0xccc2004367884e 0x14c02a82128667 0xa9418380cb009a 0x241d0404d8206) (w 0x4ac23540098286 0x38417b8437081e 0x4ae15684a30586 0xab409584af07a1)) (q (w 0xe8625783b08257 0xe841e7c0ed0945 0x74a095c2ad0256 0xd8c1e4840d0116) (w 0x4c406c41d38506 0xf2c20182bb0263 0xb0c07082f303a6 0x74e1ef82ad0946))) (q (q (w 0x134c21d82830271 0xb0c07082f305ea 0x2415681d30946 0xc3421241398256) (w 0xf3c1cf41d3861e 0x9c209cc1390743 0x98c140816b0306 0x6fa0c1c0b50336)) (q (w 0x25421f4271808a 0x2742604281823e 0x10140e5800d072a 0x10c40da814f0306) (w 0x6a4024835f0016 0xa04016801f00ee 0xf7c0e983e504e2 0x1a415681a10362)))) (q (q (q (w 0xe1c20741838066 0xab40d8818304e2 0x241cf80690436 0x7bc1cf83cf07b2) (w 0xe9a09cc13903e2 0xd8a0e5c3f90966 0x12cc25183f701c2 0x4e40e5839f079e)) (q (w 0x11fc2164139855a 0xfb425a83d106b6 0xe4415684a70286 0x2141e2435b8272) (w 0x74c1f28363816a 0x74c1c3836683a7 0xd6c02382cd07a6 0x4e40a182ad07da))) (q (q (w 0x131c088847e83a7 0xdac1fa83d105e6 0xd6e09c8143096a 0xd9e1e3847f07fd) (w 0xa0c09d80b507c9 0xf4c1568367032e 0x6403943678286 0x103c14d80b3007a)) (q (w 0x109c0cb812f010a 0xd9c17a840107a2 0x13341b582f307a6 0xab40e9835b059a) (w 0x4e402381ef0286 0x26c1ef401987b2 0x10c40a883e2807b 0x29c01d835f04b2)))))) (q (q (q (q (q (w 0xf6c05a83d7070a 0xf7c02b83e50392 0xab40d08387007a 0x740a183ed0722) (w 0xc841f1403d87ce 0x29c1ed803b04b2 0x72405a816907ae 0x1ce1ef809b07ca)) (q (w 0x1cc042c2f507cd 0xe4401e836b05e6 0x108a01ec14307da 0x5bc000846102a6) (w 0x1b402c8017036a 0xc94218806100ca 0xda41af8015084a 0x116c08e84550732))) (q (q (w 0x26c0468097004a 0xab40d080750896 0x60f981f503e2 0x65c05a83b70811) (w 0xdac17982f5084a 0xf5200ac2ad07fa 0x4ec09683d7099e 0x5418783e5016a)) (q (w 0x7c400082ad070e 0x10040cb81ce8003 0xe4402382ad0002 0x640f881ef007a) (w 0x4e41c881110272 0x47c1e0400187b2 0x741d78481003e 0x120400f834e802b)))) (q (q (q (w 0x7c409540178762 0xef404583b28033 0x124c1de40118022 0xf600e83ab003e) (w 0xe7c00f84a9077d 0xc3c22a80150502 0x2401e801d0216 0x24000801d002e)) (q (w 0x9c41e440158032 0x42c141813b0116 0x2ac0058048802f 0x60c016825f00ee) (w 0xa0400b80690066 0x3b41ef83e5016a 0x42c0d081b1073e 0xec4076815e802f))) (q (q (w 0xbcc085801705ea 0x6400a836b0946 0xf5200ac00903de 0xab400a839f0966) (w 0x5e25483e0802b 0x2d41f0825f014d 0x66042811107ca 0xdaa016c1970799)) (q (w 0x400a83910032 0x65c1d2400187b2 0xd5419940158966 0x38416a839f01da) (w 0xc2419180150946 0x40f782ad059e 0x660888354802b 0xe4400c802d07a9))))) (q (q (q (q (w 0xf6400a8001055a 0x40c08080088003 0xb6180836a802b 0x128a01ec2550449) (w 0x12e4000404981ce 0x18607d84a280b3 0xe7a02cc05907cd 0x1b6000806580c2)) (q (w 0xf5a039c2a50195 0x23600084a301ce 0x1340f181a50669 0xb415281b107be) (w 0x40f7806d011a 0x941d1402d80b2 0x128a012c2890736 0xb41ea805981e2))) (q (q (w 0x39c1d240018002 0x83c000402d81f6 0x494268406d855a 0xb4251408d854a) (w 0xe9c01681ac812f 0xe1c10a40ab812a 0xf5c1e783ab0156 0x76c0f782ad0362)) (q (w 0xf3c1cd40ab8002 0xec2055c0ab0772 0x2ac059c40f079e 0x2ac0f080b28157) (w 0x25c20140ab8002 0x40ed80ab0882 0xf3c04b83a68167 0x76c05584410166)))) (q (q (q (w 0xf6204bc06d0002 0x1cc1f340ab804e 0x12419c83e680e7 0x40e03683de8167) (w 0xee4013805b0805 0x4760a182ad07d2 0x2aa01ec2a70079 0x4741c88049021e)) (q (w 0xed4000809703c2 0xf9a04bc00103c2 0x2cc1eb40ab8882 0x25e00081db012e) (w 0x2ce1ce80610795 0xeec07d82f908a1 0x4405980830736 0x6a008c00103c2))) (q (q (w 0x4c4059401b823e 0x5400882bb0036 0x4600081e1076a 0xf6200dc04501b9) (w 0xab402d8103012a 0xe6c03083ba808b 0x81415684288107 0x1a41388083008a)) (q (w 0x78403680970022 0x7bc00081db0206 0x46156805b0362 0xab4013805b07b1) (w 0x78400883b5002a 0x1052008c0970002 0x132c00d404580c2 0x2ac022401b8576)))))))) (q (q (q (q (q (q (q (w 0x540d8839f0036 0x6c02683e68037 0x40ed81030022 0x61ea809703de) (w 0xab400380370009 0x4626483d8800f 0x1640a183d707a6 0x600084cf0002)) (q (w 0x5600a810b0805 0x541fb81050395 0x31a00ac009055a 0x6e1f382a506a2) (w 0x130c01581bf05b1 0xf541eb801b003e 0x127425a8015073e 0x2341dd4015855a))) (q (q (w 0x76c1f384410806 0x241ea81df03ba 0x4156849d002a 0xab4259839e802b) (w 0x561d080150037 0xf9a022c3cd07b1 0xd541ea405b85ee 0x128c072805b00c3)) (q (w 0xf5202dc11106d6 0x16c02240698882 0x12741ec8391002a 0x440044015855a) (w 0x7c1cf400987ae 0xe840044011876a 0x5c0a083da8013 0xf641ef809b00ae)))) (q (q (q (w 0xdb400e8361034e 0xab40d081b30986 0xf9400c808480af 0xf641b582f306c6) (w 0xed200cc0570076 0x76c01380ab03c2 0x50c221801907b2 0x5400480450722)) (q (w 0xf5a004c3d50002 0x194004401988a6 0x38400e8072804f 0x6202bc4a30986) (w 0x15c015814307d2 0x2401384b90092 0x1ca000c3d50002 0x5d202bc14307d2))) (q (q (w 0xb3c15282dd02fe 0x84c10c81fb07ce 0x15c02980550312 0xfa400c836b05e6) (w 0x41ef81db0286 0x5400480270972 0x61ea80090092 0x133c02240098036)) (q (w 0x402c80090002 0x2600f84388003 0x8ca003c0ed000d 0xc64002401582b2) (w 0xd141a3836105e2 0x6e18884668033 0x9e133825f0441 0x11613481470445))))) (q (q (q (q (w 0x10c417883eb0009 0xb94002c33b067e 0xa541124049806e 0x15617d80c080a7) (w 0xda4035831b06dd 0x6840d4832b0516 0x12a02bc0330042 0x84024404b80f6)) (q (w 0x2c405780ac8093 0xcc025405981aa 0x12e01383e48067 0x6aa02dc0f307a5) (w 0xc7c1b0831d043a 0xdc0d9837106da 0x882032c0210342 0x1ae151826704a2))) (q (q (w 0x1232036c0f507a5 0x91c1f080738546 0xfc2041c23907a6 0xd5c1f74085871a) (w 0xf4c1268292811b 0x20c042821b012f 0x2ae00980a8810b 0x2be08880ad87b6)) (q (w 0x41cf8239010a 0x2be057839e810b 0x21412582450525 0x44405540858002) (w 0x2c605783d28157 0x412080010472 0x8fc00040b3810a 0x21604280b30183)))) (q (q (q (w 0x934052808307c9 0xd52059c0010107 0x1941f040d58216 0x41416f83d507ae) (w 0x2d405382cf0216 0x411c82ad07a6 0x7540d2406587ca 0xadc15182e10542)) (q (w 0x90c1f183e1059e 0x40d88065047a 0x42c06340658166 0xc7402c80d281bb) (w 0xab400280190092 0x1605c803701da 0x49c0ed843d05d9 0x1416780d300ae))) (q (q (w 0x11e41f240058032 0x1411d824307c6 0x3dc01083d7006e 0xab41ea82cf02ee) (w 0x21403281ef0002 0xa9406e83d2800b 0x1a002c0b3000a 0xd0c21882f107d6)) (q (w 0x1e172833b067e 0x1c024c4c907ad 0x48414483d307aa 0x2cc00281170246) (w 0xa4a002c309010a 0x1e1258245047e 0x9b2002c00507b1 0xbaa02bc2dd02fe)))))) (q (q (q (q (q (w 0x97402240598386 0x1961838202808b 0x44a01cc2b50071 0xa8c01340858602) (w 0x2ce07480d0804f 0xba055c25b0155 0xa8c025402f8562 0x34615684708097)) (q (w 0x232069c1410355 0xf4a046c357064e 0x5ec0a440838106 0x20c00040dd82c6) (w 0x40e07883d481d3 0xf8a089c46101d1 0xf84000811d8476 0x47608e83e08243))) (q (q (w 0x3a402581130241 0x9cc18b411384f2 0xf8412280ac8247 0x21416341258472) (w 0xab41b4832f0066 0xbfc1f2403381f6 0xf9412183e0810b 0x4c608980010257)) (q (w 0x40e002810308a1 0x40c17f811307c9 0xafc0164103800a 0x2a40a4801302ca) (w 0xf4135845101c2 0x40c0008239000a 0x892016c0e90262 0x4c20d403d8546)))) (q (q (q (w 0x4c1d64139875e 0xcc09c823d0832 0x2a401e813f0356 0x140d080cf0202) (w 0x40c09880e90472 0xce08980010856 0xcc01ec47b0815 0x400282ad005a)) (q (w 0xb401e40338226 0xab4019801d0956 0x40c0898001000a 0x44c04280e90262) (w 0x9041644005800a 0x20c025811c805b 0x444009844c8067 0x3dc07d83f88027))) (q (q (w 0x21606383d4807b 0xf6a063c01307b5 0x6da074c3e1048a 0xca414f81ff0386) (w 0x96c11941038582 0xa441bd411382ae 0x28412481410186 0x4c611e82ca8187)) (q (w 0x6da09cc3150915 0xfc06f41438532 0x3ec17f82c681bf 0x127a0a4c3a90842) (w 0x6e40b1816700a6 0x54e154833c82a3 0x15c0a884110292 0x84404380050336))))) (q (q (q (q (w 0x84c045807100de 0x122202bc2d103c6 0xea420b841d01f6 0x6e415e815a82a3) (w 0x5420acc173093e 0x6c0ac841102a6 0x1bc0388057033e 0x21c002817102e6)) (q (w 0x84410980890116 0xf7202bc2d103c6 0x15e0028057089e 0x10440a8819b0291) (w 0x1bc03881bb02a6 0xa5414c82a303b2 0x22c043800500ae 0x78c109821105a2))) (q (q (w 0x17e02f844e80af 0x84c047806f80ae 0x141ee407183c6 0x22402c813c8113) (w 0x78c108819b02e6 0x11e4094841e80b3 0x1254203408f81e2 0x23c1fd804d08b2)) (q (w 0x104420b841d048a 0x2640cf801b00e2 0xb440b881730626 0x140f182130422) (w 0x8c40ad404d80b2 0xa5413e827b036e 0x113c03382e105c6 0x84410981730346)))) (q (q (q (w 0x27c04481e305a2 0x13402c80570426 0x19e0f18211033a 0x1ba038c04d073d) (w 0x1be0f18213012a 0x34122814100a1 0x10741fd80f7082e 0x94038806f072e)) (q (w 0x6740338445012a 0x84c03a82d10036 0x140f182110322 0x12b200dc059009a) (w 0xea4210841705fe 0x24c02f80050822 0x13400d819f013a 0x8440b8817300b2))) (q (q (w 0x6e02b81e30426 0xc8a012c03d058d 0x7f40ca404d83f6 0xae407c40518386) (w 0x6e0fc801a80af 0x6ba02cc2950285 0x34a02fc2b903fe 0xf72033c0c3051a)) (q (w 0x7940ba406f8716 0x22605a80a680e3 0xd22047c1070379 0xd241eb40938212) (w 0x123c15780e1012b 0xf9417f824b0586 0xaf4117809984e6 0xf6c1f3800507ba))))))) (q (q (q (q (q (q (w 0x1c60f48070813f 0x34e07080e70129 0x48c1f2824b094a 0x3c615783d681cf) (w 0xf8c04f80e707b5 0x27c15b8014813f 0xf7200ac3e307b2 0x5411c809f8002)) (q (w 0x15e0ff805681cf 0x15e02b837907bd 0x8e402b84a507cd 0x541ec80e701a6) (w 0xf6c04c83d880af 0x8e404f83e300ae 0x96c08a4015802a 0x4037405785f2))) (q (q (w 0x8a02bc0570133 0xb1c04fc0e1015a 0x15c11c806f055a 0x5741f183d905f2) (w 0x17c1ef4057802a 0xfc17381b880bf 0x34c25e83d701be 0xbfc1ec800507ba)) (q (w 0x55c11c825707ca 0xf7403782bd038e 0xf6402b83e7000a 0x8da01fc01507c6) (w 0x8e4000405782ae 0x15c1ee82b7045e 0x561f18015007e 0x141f382f908c6)))) (q (q (q (w 0x494000403f87b2 0x384011809f04c2 0x8e1ec803f02ba 0x5401180c107b5) (w 0x43c0564023873e 0x8e411f824107a6 0x81c1048174807f 0xa8c133822680af)) (q (w 0x2b601683d2813f 0x34c00a82ab0126 0xf9a049c3d907ba 0x17e17c830100be) (w 0x71404381e70425 0xbe418083e707be 0x34c231408785e6 0x82c04380c1802a))) (q (q (w 0x8c1ee80930266 0xf92043c39f07b2 0x8f408e83db008a 0xb14022c229047e) (w 0x54155808700be 0x8c1ec83dd01a6 0x3041ee405f873e 0x21e1cf802307b2)) (q (w 0x71400d806502e9 0xf9c1ef83e50572 0xbcc17c830105fe 0x8c1ee805f010e) (w 0xf6a00dc39f07b2 0x9040584023892e 0x6c0008239047e 0xf9411e82c880bf))))) (q (q (q (q (w 0x2b2032c0e50566 0x6c1cf80650026 0x702009c0e50566 0xa6c14f827502b6) (w 0x8a032c2b905da 0x4e15980e50026 0xba2011c18702b5 0x21e13b817503ae)) (q (w 0x6c1cf80130799 0x16406481ec8027 0x84c0be802308be 0x26c18781ff042e) (w 0x8e1cf801b038a 0xf7a02cc2850351 0xf540ae8023095e 0x12bc1f3402387ce))) (q (q (w 0x4c1ea82ab007e 0x5f40434093873e 0x85c23780510426 0xf7c04d830f03fe) (w 0x8c1ed81c70126 0xfc15582290572 0xe7c00d805f07ba 0x434030801307aa)) (q (w 0x6c1cf801307aa 0x88406b826e8027 0x6c18184ac8047 0x2341a6403f826a) (w 0xb0406c80e1020a 0xfc1ec815d04f2 0xf74125800080a3 0x41c1a4405180a2)))) (q (q (q (w 0xf5c0a2805080bf 0x19a01fc29d007e 0x1841ec40518042 0x19e07080fb01ee) (w 0xb2a043c2fd07e5 0x1bc11c82fd00ce 0xf6c04383e3000a 0x434030408d807e)) (q (w 0x12141eb406187aa 0xe7c00d81c7011e 0x94c1e983e1011a 0xf8c037815704b6) (w 0xf6c00283dd010e 0x94c04c4087807e 0x1b603682ca811b 0xf8426282af0799))) (q (q (w 0x2ac1e9824d011a 0xe7c00d801307c6 0x21c1f3803f07b6 0x24e07e8358811f) (w 0x42c062811f0021 0x11c00e809307a6 0x26401a83d88133 0x90c10d808f05fa)) (q (w 0x266047802107aa 0x5c01180e104fd 0xf8401083d5054e 0x9e400e808f0132) (w 0xf8a00bc08705fa 0x8c11c825308ca 0xfc1ed8279054e 0xb1a047c08705fa)))))) (q (q (q (q (q (w 0xabc024409981de 0xb2c163823d012e 0xf5407b805507b2 0x21c1f382fd011e) (w 0x9341e9405587c2 0x4c1f180ab011a 0xf8402a839f0036 0x25202ac03f07b6)) (q (w 0x404c83dd01d6 0x1b41ea810d03ba 0x4c1f180ab07a6 0xf52046c39f0036) (w 0xf4c036808f8126 0x90c132808d0436 0x21c1f3801700aa 0x1b601f83db05fa))) (q (q (w 0x90c13280350119 0x21c1f3801700aa 0x24e01f83db05fa 0x23404ac0ed0091) (w 0x5c02a824304ca 0xf6c17e808707ce 0x24c1ec806d007e 0xbf402a82430596)) (q (w 0xfe03783e2802f 0x33202ac08b0681 0xbfc09840298052 0x1b609a801b00ce) (w 0xbfc089848f07b5 0xaf409a801b00ce 0xb2a043c00507ba 0x19c17f80870106)))) (q (q (q (w 0x1b41f181350036 0xe04030802880db 0xb5405f806d07b2 0x8c0954029854a) (w 0xe3c14340238472 0x25426b406d83c2 0xabc1e140838596 0x4ac1538022810f)) (q (w 0xf9a045c0010047 0x9e40148023070e 0xa14036408d810e 0xf6400d811b003e) (w 0xf9c17a8023011a 0x8e13c83b50052 0xf62014c2f50069 0xa617a80290106))) (q (q (w 0xf7c01481eb07cd 0x44a014c023002e 0xf8c1ed83d3057a 0xd611e824b049a) (w 0x1b61cf80bd0035 0x8c03680350051 0xf74002808a8047 0x92011c2790046)) (q (w 0xf9c17a801b055a 0x122012c023000a 0x8f412180970892 0xf9c17a80250002) (w 0x9601183d5000a 0xf4c08180f10931 0x5c1ef811302ae 0xf7415c802307aa))))) (q (q (q (q (w 0x135c2474029804a 0x1b4267804880db 0xf541f3802907b6 0x941ee80350046) (w 0x128426783d68053 0xaac07b82c480db 0x1b401483e30026 0xf5401283dd006a)) (q (w 0xbd400b83df0046 0x5c1ef806d07ce 0xf7401a802307aa 0xf425b4017804a) (w 0x8c00b83d90036 0x5e01283dd006a 0x127a011c0b906f9 0x42c044402583f2))) (q (q (w 0xd60ab80808053 0xb201ec091016d 0x664234406d8556 0x20e21a842e8103) (w 0xd7202cc38f00b1 0x1ac1f2408b861a 0xa4a035c3e7002e 0x8a410d808d802e)) (q (w 0x24e00b83e48123 0x48c12c848507a5 0xf9400983e30526 0x13640914095802e) (w 0xf8a04bc01707ca 0x3b41578097092e 0xf5424383d2812f 0x5c1f280230166)))) (q (q (q (w 0xbdc1ef40238062 0x12c09b83e708de 0x4741e9808900ae 0xb1c0168239008a) (w 0xf6c11a83e30592 0xc3404a80ed012e 0xf5c157801707ca 0x95c091402d825a)) (q (w 0xf52025c01707ca 0x8c01480190042 0x90407683db07a6 0xf8c009823f0476) (w 0xec00082390246 0xf94093802d07ba 0xabc09783c5002e 0x20a00cc12d07ae))) (q (q (w 0x844038827502aa 0xc2c0cd81ff0386 0xf62011c01707ca 0x12c1f182ab0976) (w 0x5c019402d8036 0x99c12e84d48067 0xb2201dc01707ca 0xaac01683e70066)) (q (w 0xf6407d804b07c6 0x7fc23c402d8036 0xaac18083e307be 0x5c1f282c90596) (w 0x48c019405781f6 0xc141ee80570472 0x5c1f282cf000a 0x3ec00382ca802f))))))))) (q (q (q (q (q (q (w 0xf6c00b83e705f2 0xb600d83d9005a 0x24a019c1230125 0x2bc00d4057813e) (w 0x20e063809280e3 0x132044c0890125 0x974040404d85a6 0xd60e180348103)) (q (w 0x6a028c0f300a1 0xf6204ac13501f6 0x411c80978112 0x25604a84d701c2) (w 0x26c0b4409988a2 0x79409c409f862a 0xb5c0bc82ee8157 0xc02e819300c6))) (q (q (w 0xddc0178331065a 0x2ec09f837306ea 0x8ac0b581f70072 0x2c0a78185045a) (w 0xc94218821f03a2 0x1f403b831b065e 0xa2c1b4835f06ca 0x784004801f0986)) (q (w 0x684156820d076a 0x57404a80010472 0xdc049819b04f2 0x12c0cd80ab07c6) (w 0x2640fd8093039a 0xe04c82f907b2 0x260fd809f073d 0xc00481ad07b1)))) (q (q (q (w 0xf9c0498095055a 0xb2001c3d7000a 0x24c001830b009a 0x1600283e68007) (w 0x5d2004c30b0125 0x8e40408003031a 0xe00480930002 0x1405a82f907b1)) (q (w 0xab400182c70126 0xf8a001c3d3012a 0x12c00080030482 0x2600c802c8007) (w 0xe02580030241 0xc003c00707b5 0x1c00040038002 0xda41478118800f))) (q (q (w 0x8405080510186 0xf5200fc0a500b6 0xc1ee402181fe 0x135c1318088805b) (w 0x414044402f81c2 0xf4c036803e806f 0xde01781b1006e 0xf8a012c02502e9)) (q (w 0xfe1e9803980da 0xdc017826304ae 0x1ba017c093005a 0xbc1ed403784ae) (w 0x1361c483d4805f 0xf52028c11f07a9 0x42c1ea405b854e 0x18e08083d480bb))))) (q (q (q (q (w 0xf5203ec0db07a9 0x32c1ea408181aa 0x21e04383d48113 0x24a014c02907a9) (w 0x15204ac1ff08de 0x1560e1819b062a 0xf4a048c091011d 0xc2c23e409981fa)) (q (w 0x28608883d2813f 0x8e4127802907a5 0x4c1f140298126 0x7fc00c808b014b) (w 0xf741ef8093008e 0x2b602f83d68157 0x11da057c05f07b9 0x2ac05783d701d6))) (q (q (w 0x1841f340af87a6 0x5740414061815e 0xf5c01484568107 0xf9c02f82f707b6) (w 0x18405580830102 0x91c000405f87ba 0xa41ed406187c2 0x1e003805e8103)) (q (w 0x11c003804b0149 0x4c01983e2800f 0x17e09a801a8097 0x17c03d84130789) (w 0xf7c020802c8107 0xf1402f807f0106 0x5d2020c05f00f6 0x11d202fc1f903fa)))) (q (q (q (w 0x63c012407b8616 0x7fc03d40258386 0x1ee049814d0302 0x38404c81650151) (w 0x76c0f6816108be 0x84403a80110056 0xc2c04a8023004a 0x66c0e1813f0572)) (q (w 0xdc052805f008e 0x3ec04b40118362 0x42011c0e10132 0x1ec01d814704ba) (w 0x8c16440118126 0xaac00883db047e 0x9604980e307c6 0x26c1c180dd0315))) (q (q (w 0x6c05281c5062a 0x960498025073e 0x94426b812907c5 0x24c012823904be) (w 0x4601680110296 0xdc1f1811d08c9 0x342012c14b0126 0x8e41e980710046)) (q (w 0xf7c002800100c2 0xb60a5815d0022 0xf641f384b300d1 0x47418082f70556) (w 0xdc01280a507c6 0x52c0a68181005a 0x9600883df0126 0x8e4074806f0239)))))) (q (q (q (q (q (w 0xaac01182c6805b 0xf9c00883df05ee 0x86c046809300e6 0x8e11c804b004a) (w 0x12bc01bc2ab0119 0x264164403b8436 0xf9c0358027014a 0x86c01b80230126)) (q (w 0x441ef803b004a 0xf62008c0250046 0x5e1f3801b002e 0xd2c16d8049007d) (w 0x24c033802d0032 0xb6a011c01100ae 0x9604980a50032 0x5c01280050045))) (q (q (w 0x2d41e9400587ce 0x8e12f83d2802f 0xf4a012c25907a5 0x18c1e9402780ba) (w 0xfe05383d28077 0xf8a024c05b0449 0x1341eb404b88c6 0x3ec07b80ed07b2)) (q (w 0x284012803e80af 0x11c0098015014a 0x56023801b002e 0x6a01fc0230091) (w 0x232003c047000e 0x1242009c0470026 0xd405683db055e 0x4404980a50036)))) (q (q (q (w 0x1841ee8007008e 0xf7a00dc0130436 0x4c123801b06fe 0x54003800501ea) (w 0x3cc03640078126 0xf6a009c007073e 0xf8c049801f046a 0x234003839f0026)) (q (w 0x6417640138026 0xbdc1ec83df00be 0x12fc00282f305f2 0x88c14b8269006e) (w 0x86c0118053044a 0x1c1cf80110126 0x6c401640158026 0xf8c01283368037))) (q (q (w 0x24c15c82c90556 0x6c003839f01ee 0xca009c013002a 0xf7a00ac093004a) (w 0x1407b800301a2 0x4c1ee8007073e 0x127c02281748007 0x1540e183e30086)) (q (w 0xae40ff809f006a 0xb2417c83d90102 0x1c0088093058e 0xabc06780050006) (w 0x2541ed4013824e 0xabc0d68004803f 0x4bc04580648047 0x8c1ec831500aa))))) (q (q (q (q (w 0xac01883c50402 0x1c1cf8093009e 0xabc24b40138026 0x9cc004829a8047) (w 0xc2c0ff802307c6 0x6c16440098126 0xd41f180a3007e 0xabc009800907b6)) (q (w 0x2600180110126 0xf8c1ec82ab0359 0x24c0ae8035005e 0x241eb80050022) (w 0x120c01f801a8027 0xc00880930596 0xf6401083528047 0xc002802305f2))) (q (q (w 0xf5c00983db0582 0xd402540098012 0x44049802307b6 0x5b415784d88027) (w 0x1340cd81c307ae 0xc008809307b6 0xbe41ec80090016 0x4ea005c0050026)) (q (w 0x5c1c9809d0032 0x2c007800d004e 0x4c17982f907b2 0xe7c04980050012) (w 0xe7c02b8003000e 0x14401e4009800e 0x1dc03c83b50726 0xc003839f0126)))) (q (q (q (w 0xf5c043849a8017 0xe7c00583c500fa 0x24c18a8009000e 0x1172005c0030052) (w 0x38400180290042 0x24c18a801f0016 0xf5a005c00900ea 0x3ec020800d88e6)) (q (w 0xe7c00583d905f2 0x260048005000e 0xe7a005c01507c5 0xb2a007c00700ae) (w 0x44049803f0036 0xf7c00282f70006 0x162009c00f0012 0x224042801d022e))) (q (q (w 0x23c1f1805b0482 0xc0ee80130122 0x241ef800505ee 0xe2009c007073e) (w 0xc009803b0122 0x1c1cf800907be 0xbdc007800d001e 0x16002800907be)) (w 0x8e400180110091 0xe00283dd0002 0xf84030823b0015 0x141ee80010006)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1884193 : (runProg 5 (evenMask 217) (s1884193,get4 s1884193 0) p1884193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h44 h60 h81 h106 h127 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u42 := (R (R u81 Z3996 81) u106 106)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have good : Claims4 f s1884193 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2415,Z4048,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z806,Z2911,Z806,Z806⟩,⟨Z1422,(R u60 Z3283 60),Z1422,Z1422⟩,⟨(R u101 Z1936 101),Z3830,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z2589 u82 82) u113 113),Z4129,(R u42 Z475 42)⟩,⟨Z898,(R u121 (R (R Z2945 u89 89) u113 113) 121),Z898,Z898⟩,⟨Z1539,Z3341,Z1539,Z1539⟩,⟨(R u57 (R u42 Z2067 42) 57),Z3922,(R u57 (R u42 Z2067 42) 57),(R u57 (R u42 Z2067 42) 57)⟩⟩,⟨⟨Z557,(R u60 Z2656 60),Z557,Z557⟩,⟨(R Z1311 u58 58),(R u121 Z3041 121),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u42 Z1726 42),Z3570,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2222,Z3957,Z2222,Z2222⟩⟩,⟨⟨Z694,Z2689,Z694,Z694⟩,⟨Z1394,Z3207,Z1394,Z1394⟩,⟨(R Z1844 u44 44),Z3708,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u42 Z2348 42),(R u81 Z4002 81),(R u42 Z2348 42),(R u42 Z2348 42)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z2425 127),Z4056,(R u1 Z92 1)⟩,⟨Z812,(R u57 Z2924 57),Z812,Z812⟩,⟨Z1428,(R u127 Z3294 127),Z1428,Z1428⟩,⟨(R u101 Z1986 101),Z3868,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),Z2594,Z4144,(R (R (R Z507 u66 66) u73 73) u106 106)⟩,⟨(R (R Z1039 u82 82) u83 83),Z2999,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R Z1577 u63 63),Z3433,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R u42 Z2140 42) u44 44) u58 58),Z3930,(R (R (R u42 Z2140 42) u44 44) u58 58),(R (R (R u42 Z2140 42) u44 44) u58 58)⟩⟩,⟨⟨(R Z587 u44 44),Z2663,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1337 u89 89),(R (R u60 (R (R Z3076 u44 44) u58 58) 60) u188 188),(R Z1337 u89 89),(R Z1337 u89 89)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u106 106),Z3579,(R (R (R Z1760 u66 66) u97 97) u106 106),(R (R (R Z1760 u66 66) u97 97) u106 106)⟩,⟨Z2267,Z3965,Z2267,Z2267⟩⟩,⟨⟨Z724,Z2791,Z724,Z724⟩,⟨Z1402,(R u127 Z3258 127),Z1402,Z1402⟩,⟨Z1865,Z3715,Z1865,Z1865⟩,⟨Z2370,Z4017,Z2370,Z2370⟩⟩⟩,⟨⟨⟨Z164,Z2482,Z4069,Z164⟩,⟨Z817,(R u57 Z2928 57),Z817,Z817⟩,⟨Z1437,Z3304,Z1437,Z1437⟩,⟨Z2011,Z3881,Z2011,Z2011⟩⟩,⟨⟨Z518,(R (R Z2643 u83 83) u113 113),Z518,Z518⟩,⟨(R u21 Z1140 21),(R u57 Z3013 57),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u127 Z1598 127),Z3443,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2170,Z3938,Z2170,Z2170⟩⟩,⟨⟨(R Z591 u44 44),Z2674,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1362,(R u121 Z3137 121),Z1362,Z1362⟩,⟨Z1773,Z3635,Z1773,Z1773⟩,⟨(R u37 Z2287 37),Z3979,(R u37 Z2287 37),(R u37 Z2287 37)⟩⟩,⟨⟨Z753,(R (R Z2804 u86 86) u117 117),Z753,Z753⟩,⟨(R u60 Z1407 60),(R u127 Z3262 127),(R u60 Z1407 60),(R u60 Z1407 60)⟩,⟨(R u101 Z1891 101),Z3724,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2389,Z4026,Z2389,Z2389⟩⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),Z2487,Z4107,(R (R (R Z349 u67 67) u69 69) u87 87)⟩,⟨Z821,(R u121 Z2933 121),Z821,Z821⟩,⟨Z1513,Z3328,Z1513,Z1513⟩,⟨Z2049,Z3909,Z2049,Z2049⟩⟩,⟨⟨Z528,Z2647,Z528,Z528⟩,⟨(R u57 Z1239 57),(R u127 (R u121 Z3037 121) 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1655,Z3522,Z1655,Z1655⟩,⟨Z2218,Z3945,Z2218,Z2218⟩⟩,⟨⟨Z619,Z2680,Z619,Z619⟩,⟨(R (R Z1389 u83 83) u89 89),(R Z3179 u58 58),(R (R Z1389 u83 83) u89 89),(R (R Z1389 u83 83) u89 89)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3670,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2325,(R u81 Z3988 81),Z2325,Z2325⟩⟩,⟨⟨Z782,Z2859,Z782,Z782⟩,⟨(R u60 Z1412 60),(R u60 Z3277 60),(R u60 Z1412 60),(R u60 Z1412 60)⟩,⟨Z1931,Z3763,Z1931,Z1931⟩,⟨Z2409,Z4035,Z2409,Z2409⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u127 Z2416 127),Z4050,(R u1 Z36 1)⟩,⟨Z807,(R u57 Z2919 57),Z807,Z807⟩,⟨Z1423,Z3284,Z1423,Z1423⟩,⟨(R u101 Z1937 101),Z3833,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u42 Z477 42),(R (R Z2590 u82 82) u113 113),Z4134,(R u42 Z477 42)⟩,⟨Z945,(R u121 Z2977 121),Z945,Z945⟩,⟨Z1542,Z3359,Z1542,Z1542⟩,⟨(R u121 Z2102 121),Z3923,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u60 Z2658 60),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1312 u58 58),(R (R u60 (R (R Z3073 u44 44) u58 58) 60) u188 188),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u42 Z1732 42),Z3572,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2254,Z3959,Z2254,Z2254⟩⟩,⟨⟨Z696,Z2692,Z696,Z696⟩,⟨Z1397,Z3208,Z1397,Z1397⟩,⟨Z1845,Z3710,Z1845,Z1845⟩,⟨Z2358,(R u81 Z4004 81),Z2358,Z2358⟩⟩⟩,⟨⟨⟨Z141,(R u127 Z2427 127),Z4058,Z141⟩,⟨Z813,(R u57 Z2925 57),Z813,Z813⟩,⟨Z1431,(R u127 Z3298 127),Z1431,Z1431⟩,⟨(R u101 Z1995 101),Z3875,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨Z512,Z2597,Z4150,Z512⟩,⟨(R Z1041 u82 82),(R u60 (R u57 Z3001 57) 60),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1585,Z3436,Z1585,Z1585⟩,⟨(R (R (R u42 Z2141 42) u44 44) u58 58),Z3931,(R (R (R u42 Z2141 42) u44 44) u58 58),(R (R (R u42 Z2141 42) u44 44) u58 58)⟩⟩,⟨⟨(R Z588 u44 44),(R u60 Z2664 60),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1338 u82 82) u89 89),(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u188 188),(R (R Z1338 u82 82) u89 89),(R (R Z1338 u82 82) u89 89)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u106 106),Z3610,(R (R (R Z1762 u66 66) u97 97) u106 106),(R (R (R Z1762 u66 66) u97 97) u106 106)⟩,⟨(R (R Z2273 u106 106) u124 124),Z3966,(R (R Z2273 u106 106) u124 124),(R (R Z2273 u106 106) u124 124)⟩⟩,⟨⟨Z734,Z2796,Z734,Z734⟩,⟨(R u60 Z1403 60),(R u127 Z3259 127),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z1867,Z3716,Z1867,Z1867⟩,⟨Z2371,Z4018,Z2371,Z2371⟩⟩⟩,⟨⟨⟨Z187,Z2484,Z4075,Z187⟩,⟨Z818,(R (R u57 Z2929 57) u58 58),Z818,Z818⟩,⟨(R u21 Z1449 21),Z3306,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2036,(R u81 Z3899 81),Z2036,Z2036⟩⟩,⟨⟨Z519,(R (R Z2644 u83 83) u113 113),Z519,Z519⟩,⟨Z1225,(R u57 Z3014 57),Z1225,Z1225⟩,⟨(R (R Z1600 u87 87) u93 93),Z3449,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2193 u44 44),Z3940,(R Z2193 u44 44),(R Z2193 u44 44)⟩⟩,⟨⟨Z592,Z2676,Z592,Z592⟩,⟨Z1364,(R u127 (R u121 Z3143 121) 127),Z1364,Z1364⟩,⟨Z1785,Z3656,Z1785,Z1785⟩,⟨(R u101 Z2304 101),(R u81 Z3982 81),(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨Z775,(R u127 Z2837 127),Z775,Z775⟩,⟨Z1408,Z3264,Z1408,Z1408⟩,⟨(R u101 Z1895 101),Z3752,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2395,Z4030,Z2395,Z2395⟩⟩⟩,⟨⟨⟨Z429,Z2541,Z4110,Z429⟩,⟨Z822,(R u121 Z2935 121),Z822,Z822⟩,⟨Z1516,Z3333,Z1516,Z1516⟩,⟨Z2054,Z3918,Z2054,Z2054⟩⟩,⟨⟨Z531,(R u60 Z2649 60),Z531,Z531⟩,⟨(R u57 Z1248 57),(R u127 (R u121 Z3038 121) 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1657,Z3563,Z1657,Z1657⟩,⟨Z2219,Z3946,Z2219,Z2219⟩⟩,⟨⟨(R Z642 u5 5),Z2683,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1390 u89 89),(R Z3181 u58 58),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3675,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2329,(R u81 Z3994 81),Z2329,Z2329⟩⟩,⟨⟨Z783,Z2888,Z783,Z783⟩,⟨(R u60 Z1413 60),Z3280,(R u60 Z1413 60),(R u60 Z1413 60)⟩,⟨(R u101 Z1932 101),Z3780,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u127 Z2411 127),Z4040,(R u127 Z2411 127),(R u127 Z2411 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u127 Z2418 127),Z4053,(R u1 Z39 1)⟩,⟨Z809,(R u57 Z2921 57),Z809,Z809⟩,⟨Z1425,(R u127 Z3292 127),Z1425,Z1425⟩,⟨(R u37 Z1969 37),Z3854,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z2591 u82 82) u113 113),Z4137,(R u42 Z478 42)⟩,⟨Z989,(R u121 Z2979 121),Z989,Z989⟩,⟨Z1545,Z3408,Z1545,Z1545⟩,⟨(R (R (R Z2112 u73 73) u97 97) u106 106),Z3924,(R (R (R Z2112 u73 73) u97 97) u106 106),(R (R (R Z2112 u73 73) u97 97) u106 106)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u60 Z2661 60),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z1335 u82 82) u89 89),(R (R u60 (R Z3074 u58 58) 60) u188 188),(R (R Z1335 u82 82) u89 89),(R (R Z1335 u82 82) u89 89)⟩,⟨(R Z1735 u33 33),Z3574,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2256,(R u81 Z3962 81),Z2256,Z2256⟩⟩,⟨⟨Z697,Z2764,Z697,Z697⟩,⟨(R u60 Z1398 60),Z3210,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z1848,Z3712,Z1848,Z1848⟩,⟨Z2359,(R u81 Z4010 81),Z2359,Z2359⟩⟩⟩,⟨⟨⟨Z159,Z2435,Z4061,Z159⟩,⟨Z815,(R u57 Z2926 57),Z815,Z815⟩,⟨Z1432,(R u127 Z3299 127),Z1432,Z1432⟩,⟨(R u101 Z1996 101),Z3876,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨Z515,Z2604,Z4163,Z515⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u60 (R u57 Z3002 57) 60),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u127 Z1586 127),Z3437,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R u42 Z2142 42) u58 58),Z3933,(R (R u42 Z2142 42) u58 58),(R (R u42 Z2142 42) u58 58)⟩⟩,⟨⟨(R Z589 u44 44),(R u60 Z2665 60),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1339 u82 82) u89 89),(R u57 Z3112 57),(R (R Z1339 u82 82) u89 89),(R (R Z1339 u82 82) u89 89)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u106 106),Z3613,(R (R (R Z1763 u66 66) u97 97) u106 106),(R (R (R Z1763 u66 66) u97 97) u106 106)⟩,⟨Z2276,Z3972,Z2276,Z2276⟩⟩,⟨⟨Z737,(R (R Z2802 u86 86) u117 117),Z737,Z737⟩,⟨(R u60 Z1404 60),(R u127 Z3260 127),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z1870,Z3718,Z1870,Z1870⟩,⟨(R Z2380 u106 106),Z4019,(R Z2380 u106 106),(R Z2380 u106 106)⟩⟩⟩,⟨⟨⟨Z258,Z2485,Z4077,Z258⟩,⟨Z819,(R u121 Z2930 121),Z819,Z819⟩,⟨(R u21 Z1461 21),Z3310,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2042,Z3902,Z2042,Z2042⟩⟩,⟨⟨Z521,(R Z2645 u83 83),Z521,Z521⟩,⟨Z1226,(R u57 Z3015 57),Z1226,Z1226⟩,⟨Z1606,Z3454,Z1606,Z1606⟩,⟨(R Z2194 u44 44),(R u81 Z3942 81),(R Z2194 u44 44),(R Z2194 u44 44)⟩⟩,⟨⟨Z595,Z2677,Z595,Z595⟩,⟨Z1365,Z3158,Z1365,Z1365⟩,⟨Z1796,Z3663,Z1796,Z1796⟩,⟨(R u101 Z2307 101),(R u81 Z3984 81),(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨Z777,(R u127 Z2840 127),Z777,Z777⟩,⟨(R u60 Z1409 60),(R u60 Z3275 60),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3754,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨Z2400,Z4032,Z2400,Z2400⟩⟩⟩,⟨⟨⟨Z459,Z2557,Z4125,Z459⟩,⟨Z823,(R u121 Z2937 121),Z823,Z823⟩,⟨Z1519,Z3337,Z1519,Z1519⟩,⟨Z2057,Z3919,Z2057,Z2057⟩⟩,⟨⟨Z544,(R u60 Z2652 60),Z544,Z544⟩,⟨(R u57 Z1251 57),(R u121 Z3039 121),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1658,Z3566,Z1658,Z1658⟩,⟨Z2220,Z3952,Z2220,Z2220⟩⟩,⟨⟨(R Z644 u5 5),Z2685,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R (R Z1391 u83 83) u89 89),Z3205,(R (R Z1391 u83 83) u89 89),(R (R Z1391 u83 83) u89 89)⟩,⟨Z1818,Z3692,Z1818,Z1818⟩,⟨(R u42 Z2341 42),(R u81 Z3998 81),(R u42 Z2341 42),(R u42 Z2341 42)⟩⟩,⟨⟨Z788,Z2897,Z788,Z788⟩,⟨(R u60 Z1414 60),(R u60 Z3281 60),(R u60 Z1414 60),(R u60 Z1414 60)⟩,⟨(R u101 Z1933 101),Z3783,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2413,Z4041,Z2413,Z2413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u127 Z2420 127),Z4055,(R u1 Z91 1)⟩,⟨Z810,(R u57 Z2922 57),Z810,Z810⟩,⟨Z1426,(R u127 Z3293 127),Z1426,Z1426⟩,⟨(R u101 Z1985 101),Z3861,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨Z497,(R (R Z2592 u82 82) u113 113),Z4139,Z497⟩,⟨(R (R Z1037 u82 82) u83 83),(R u121 Z2981 121),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1553,Z3432,Z1553,Z1553⟩,⟨(R (R (R u42 Z2138 42) u44 44) u58 58),Z3925,(R (R (R u42 Z2138 42) u44 44) u58 58),(R (R (R u42 Z2138 42) u44 44) u58 58)⟩⟩,⟨⟨Z565,(R u60 Z2662 60),Z565,Z565⟩,⟨(R (R Z1336 u82 82) u89 89),(R (R u60 (R (R Z3075 u44 44) u58 58) 60) u188 188),(R (R Z1336 u82 82) u89 89),(R (R Z1336 u82 82) u89 89)⟩,⟨Z1750,Z3578,Z1750,Z1750⟩,⟨Z2258,Z3964,Z2258,Z2258⟩⟩,⟨⟨Z700,Z2790,Z700,Z700⟩,⟨(R u60 Z1401 60),(R u127 Z3257 127),(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨Z1850,Z3713,Z1850,Z1850⟩,⟨Z2369,(R u81 Z4014 81),Z2369,Z2369⟩⟩⟩,⟨⟨⟨Z161,Z2438,Z4063,Z161⟩,⟨Z816,(R u57 Z2927 57),Z816,Z816⟩,⟨Z1434,(R u127 Z3300 127),Z1434,Z1434⟩,⟨(R u101 Z2000 101),Z3878,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩,⟨⟨Z516,(R (R Z2642 u83 83) u113 113),Z516,Z516⟩,⟨(R u21 Z1081 21),(R u60 (R u57 Z3003 57) 60),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u127 Z1589 127),Z3439,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R u42 Z2143 42) u44 44) u58 58),Z3936,(R (R (R u42 Z2143 42) u44 44) u58 58),(R (R (R u42 Z2143 42) u44 44) u58 58)⟩⟩,⟨⟨(R Z590 u44 44),(R u60 Z2667 60),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1341,(R u127 (R u121 Z3132 121) 127),Z1341,Z1341⟩,⟨Z1765,Z3620,Z1765,Z1765⟩,⟨(R u37 Z2278 37),Z3977,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨Z751,(R (R Z2803 u86 86) u117 117),Z751,Z751⟩,⟨Z1406,(R u127 Z3261 127),Z1406,Z1406⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3722,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨Z2382,Z4022,Z2382,Z2382⟩⟩⟩,⟨⟨⟨Z262,Z2486,Z4104,Z262⟩,⟨Z820,(R u121 Z2931 121),Z820,Z820⟩,⟨Z1500,Z3327,Z1500,Z1500⟩,⟨Z2043,Z3908,Z2043,Z2043⟩⟩,⟨⟨Z522,(R (R Z2646 u83 83) u113 113),Z522,Z522⟩,⟨Z1228,(R u127 (R u121 Z3036 121) 127),Z1228,Z1228⟩,⟨Z1638,Z3458,Z1638,Z1638⟩,⟨Z2217,Z3944,Z2217,Z2217⟩⟩,⟨⟨Z617,Z2679,Z617,Z617⟩,⟨Z1366,Z3173,Z1366,Z1366⟩,⟨Z1799,Z3665,Z1799,Z1799⟩,⟨(R u101 Z2310 101),(R u81 Z3986 81),(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨Z778,(R (R Z2855 u87 87) u117 117),Z778,Z778⟩,⟨(R u60 Z1410 60),(R u60 Z3276 60),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨(R u37 Z1910 37),Z3757,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2406 u63 63),Z4034,(R Z2406 u63 63),(R Z2406 u63 63)⟩⟩⟩,⟨⟨⟨(R u42 Z472 42),(R Z2565 u58 58),Z4126,(R u42 Z472 42)⟩,⟨Z824,(R u121 Z2940 121),Z824,Z824⟩,⟨Z1538,Z3339,Z1538,Z1538⟩,⟨Z2060,(R u81 Z3921 81),Z2060,Z2060⟩⟩,⟨⟨Z548,(R u60 Z2655 60),Z548,Z548⟩,⟨Z1288,(R u121 Z3040 121),Z1288,Z1288⟩,⟨Z1712,Z3569,Z1712,Z1712⟩,⟨Z2221,Z3953,Z2221,Z2221⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u93 93),Z2686,(R (R (R Z665 u69 69) u73 73) u93 93),(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨(R (R Z1393 u83 83) u89 89),Z3206,(R (R Z1393 u83 83) u89 89),(R (R Z1393 u83 83) u89 89)⟩,⟨Z1822,Z3707,Z1822,Z1822⟩,⟨(R u42 Z2342 42),(R u81 Z4000 81),(R u42 Z2342 42),(R u42 Z2342 42)⟩⟩,⟨⟨Z796,Z2910,Z796,Z796⟩,⟨Z1421,(R u60 Z3282 60),Z1421,Z1421⟩,⟨(R u101 Z1934 101),Z3823,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u127 Z2414 127),Z4046,(R u127 Z2414 127),(R u127 Z2414 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1884193 ok1884193)
