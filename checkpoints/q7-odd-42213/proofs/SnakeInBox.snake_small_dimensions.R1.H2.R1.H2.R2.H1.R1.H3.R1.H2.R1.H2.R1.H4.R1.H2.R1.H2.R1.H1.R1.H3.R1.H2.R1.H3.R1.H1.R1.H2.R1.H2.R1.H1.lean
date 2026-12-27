import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s1562888 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116560447045686) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920724719606218129416) (lf 53331750412361) (lf 3490077)) (node (node (lf 7674638247921714299016) (lf 15033204832) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 6863008549520194945170) (lf 68725987057749) (lf 3342673)) (node (lf 7896026202252887867526) (lf 95509714830349899919622172) (lf 1958055) (lf 13087408144)) (node (lf 18143888220177) (lf 811075) (lf 16980598971) (lf 139648580960286))) (node (node (node (lf 4630683653) (lf 12885778496) (lf 4630683653) (lf 4630683653)) (lf 7315234829) (lf 5839151123) (lf 3506473)) (node (node (lf 46730922074131) (lf 17047576702) (lf 46730922074131) (lf 46730922074131)) (lf 93694038668630720082395158) (lf 139103053717709) (lf 3211615)) (node (lf 720660063086346376) (lf 139100905906333) (lf 110016824868412175078228012) (lf 105563317338136)) (node (lf 123705863954577) (lf 47834058006599) (lf 115457101795695841518534718) (lf 14362001443))) (node (node (node (lf 10134610055) (lf 1597547) (lf 10134610055) (lf 10134610055)) (lf 11879702695) (lf 12618104422856248672326) (lf 3408183)) (node (lf 99516339658901) (lf 31339772813337) (lf 69825364418591) (lf 3178861)) (node (lf 51129237069845) (lf 140200686117051) (lf 958515) (lf 10469310492)) (node (lf 811043) (lf 1695949) (lf 8389402689) (lf 12214255656))) (node (node (node (lf 84122371432581) (lf 17046683720) (lf 84122371432581) (lf 84122371432581)) (lf 91882494649641645491191824) (lf 6376104027) (lf 3211591)) (node (lf 47830836371475) (lf 12685107355) (lf 12986944728738600452128) (lf 3441021)) (node (lf 52231030431767) (lf 9371806279240076607646) (lf 137454121795762) (lf 10603487262)) (node (lf 1368103) (lf 7315496973) (lf 3244301) (lf 12080144436)))) (node (node (node (node (lf 1597573) (lf 12214689846) (lf 1597573) (lf 1597573)) (lf 1417379) (lf 62128917192777) (lf 3490079)) (node (node (lf 1812127763) (lf 138553498501216) (lf 1812127763) (lf 1812127763)) (lf 93091568025198314593337380) (lf 51132995575837) (lf 3473749)) (node (lf 13745439023113) (lf 103916399665309) (lf 909419) (lf 123154966773776)) (node (lf 53330676293661) (lf 1859779) (lf 8389501021) (lf 12080930868))) (node (node (node (lf 11074117765) (lf 139650862661696) (lf 11074117765) (lf 11074117765)) (lf 15906250925) (lf 14430134419) (lf 3244331)) (node (lf 29139004497941) (lf 93696104730989123407757334) (lf 8265136760400524181660) (lf 3440993)) (node (lf 50029859676187) (lf 35738356211759) (lf 13503521126143666798638) (lf 116558433779736)) (node (lf 106113677893777) (lf 14430101703) (lf 140204511707358) (lf 819235))) (node (node (node (lf 13356032135) (lf 16912449603) (lf 13356032135) (lf 13356032135)) (lf 16040452263) (lf 12618104422856248573974) (lf 3178813)) (node (lf 117110136348821) (lf 35737953542185) (lf 140202833862863) (lf 3342703)) (node (lf 121506840682651) (lf 106115691307167) (lf 1007715) (lf 10469531676)) (node (lf 1859747) (lf 1695939) (lf 3195139) (lf 589864))) (node (node (node (lf 95118293082253) (lf 14227955796) (lf 95118293082253) (lf 95118293082253)) (lf 97318457409680) (lf 8255135771) (lf 3375433)) (node (lf 84022336846697872777953286) (lf 16845889723) (lf 15101304993) (lf 3359103)) (node (lf 122606352326807) (lf 96716463925156082222497824) (lf 7852564565) (lf 100066161770526)) (node (lf 10846928735012479320070) (lf 15906611405) (lf 3490067) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 139650191573046) (lf 1335443) (lf 1335443)) (lf 1925295) (lf 101553901350691461298487312) (lf 3309861)) (node (node (lf 10403094675) (lf 917604) (lf 10403094675) (lf 10403094675)) (lf 93091568025198314593222676) (lf 123709890977949) (lf 3408215)) (node (lf 10330428900450345598996) (lf 106115557138589) (lf 1958123) (lf 139647641436176)) (node (lf 88521357631641) (lf 55531042054213) (lf 139105000063196) (lf 12886237248))) (node (node (node (lf 1543577607) (lf 14228676692) (lf 1543577607) (lf 1543577607)) (lf 15906349229) (lf 12544200348022960848916) (lf 3178801)) (node (lf 46732801155093) (lf 105015642742935) (lf 53332690034719) (lf 3539297)) (node (lf 120407194837147) (lf 34638576148511) (lf 7584211053) (lf 10201423896)) (node (lf 123708011454609) (lf 40136939708425) (lf 8523849841) (lf 1925283))) (node (node (node (lf 40134925950983) (lf 14227767368) (lf 40134925950983) (lf 40134925950983)) (lf 8781505959783715618958) (lf 1761493) (lf 3408193)) (node (lf 1237015) (lf 1531963) (lf 140202699579599) (lf 3359091)) (node (lf 103914386137229) (lf 140200551866551) (lf 811059) (lf 117658213859356)) (node (lf 29139809902597) (lf 1925339) (lf 3293443) (lf 819240))) (node (node (node (lf 96217938927759) (lf 139652204838996) (lf 96217938927759) (lf 96217938927759)) (lf 3557187603) (lf 14967070875) (lf 3539273)) (node (lf 100615985488019) (lf 35738222026805) (lf 59930162274341) (lf 85771570872336)) (node (lf 18144022470681) (lf 106115624304800) (lf 8523800631) (lf 10603790366)) (node (lf 26940786663461) (lf 6376005711) (lf 3408153) (lf 15772057652)))) (node (node (node (node (lf 872488965) (lf 116561118134336) (lf 872488965) (lf 872488965)) (lf 4094042157) (lf 5839167571) (lf 3375401)) (node (node (lf 12013756563) (lf 1925232) (lf 12013756563) (lf 12013756563)) (lf 846776247694688404) (lf 139103322218709) (lf 3539287)) (node (lf 10268893333) (lf 139101174472861) (lf 68727060930661) (lf 10939990040)) (node (lf 88521357598865) (lf 55531042021381) (lf 139104060407996) (lf 589859))) (node (node (node (lf 2617434119) (lf 15033983072) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 12544308438262509764628) (lf 3473717)) (node (lf 83418980732527781374738436) (lf 104465886920854) (lf 53332689936415) (lf 3424613)) (node (lf 981886983952629915) (lf 69823216672799) (lf 974965) (lf 139648178307096)) (node (lf 1335331) (lf 1477224663142154248) (lf 8523751489) (lf 16912769148))) (node (node (node (lf 40133852274697) (lf 876616) (lf 40133852274697) (lf 40133852274697)) (lf 35737416605737) (lf 1745049) (lf 3547567)) (node (lf 47830836387863) (lf 4228341787) (lf 8265145767599913156766) (lf 3449251)) (node (lf 8117414157133615890572) (lf 140200551833759) (lf 2056403) (lf 15771861020)) (node (lf 88255274378863047984037892) (lf 6241787981) (lf 3514795) (lf 16912449576))) (node (node (node (lf 26939175854089) (lf 15772336214) (lf 26939175854089) (lf 26939175854089)) (lf 12550840499) (lf 53332555816989) (lf 3260747)) (node (lf 118209782145159) (lf 33538661785629) (lf 107598678076771388835266596) (lf 9664004112)) (node (lf 35736342749209) (lf 1597507) (lf 8523833435) (lf 10604019742)) (node (lf 10920724719606218145828) (lf 16040845519) (lf 3522841) (lf 105565330604086))))) (node (node (node (node (node (lf 1106053) (lf 117659958689846) (lf 1106053) (lf 1106053)) (lf 483375) (lf 62127843434569) (lf 3522845)) (node (node (lf 7674638256168252850316) (lf 15033262176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 53332555767837) (lf 3375445)) (node (lf 7896026205551422750854) (lf 106115557187765) (lf 1630375) (lf 9664266256)) (node (lf 35736342732825) (lf 1614019) (lf 17114816699) (lf 327715))) (node (node (node (lf 4630814725) (lf 15772155968) (lf 4630814725) (lf 4630814725)) (lf 11879686309) (lf 14430150867) (lf 3522857)) (node (node (lf 29139004465171) (lf 16912449648) (lf 29139004465171) (lf 29139004465171)) (lf 93696104730989123407855654) (lf 121510330736797) (lf 3318163)) (node (lf 1269787) (lf 7084401006900703232156) (lf 138554371817676) (lf 10201096216)) (node (lf 123708011454623) (lf 47833655336967) (lf 140204578824415) (lf 14362632278))) (node (node (node (lf 11208351879) (lf 1925315) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 12617996332616565440534) (lf 3473719)) (node (lf 99516071190661) (lf 35737953558569) (lf 105785658228184424664121374) (lf 3309933)) (node (lf 85837127663781805736280084) (lf 106115691372719) (lf 974947) (lf 98966515908636)) (node (lf 1351843) (lf 1679555) (lf 7584096321) (lf 12885426216))) (node (node (node (lf 79174032212100) (lf 117661971955796) (lf 79174032212100) (lf 79174032212100)) (lf 106114751783057) (lf 6241869851) (lf 3227975)) (node (lf 47832446984211) (lf 16845873339) (lf 15101321437) (lf 3473789)) (node (lf 86441664369572614550798358) (lf 1581121) (lf 8389566565) (lf 10940039198)) (node (lf 30239724216359) (lf 14027432077) (lf 3457297) (lf 13087703092)))) (node (node (node (node (lf 1204359) (lf 15772074038) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 53331750363153) (lf 3522847)) (node (node (lf 5570224147) (lf 139653010145376) (lf 5570224147) (lf 5570224147)) (lf 93091568025198314593337364) (lf 68725718556701) (lf 3490133)) (node (lf 18143619768329) (lf 139100906021045) (lf 876643) (lf 9664495632)) (node (lf 35736342700049) (lf 1613893) (lf 8389500989) (lf 12214255651))) (node (node (node (lf 13221601413) (lf 589891) (lf 13221601413) (lf 13221601413)) (lf 12684992677) (lf 8043744303020015894674) (lf 3260715)) (node (lf 46731190542357) (lf 93696104730988573316399126) (lf 9298154428528259072156) (lf 3473761)) (node (lf 10404369013426501156891) (lf 35738356211743) (lf 17114718415) (lf 117657945423896)) (node (lf 123708011454621) (lf 14430036103) (lf 140204511707326) (lf 1335396))) (node (node (node (lf 1122313) (lf 16913031292) (lf 1122313) (lf 1122313)) (lf 12819226767) (lf 103367511432038389123694614) (lf 3277117)) (node (lf 117110136283269) (lf 35737953542169) (lf 140202833862815) (lf 3408241)) (node (lf 121508719730843) (lf 140200686117039) (lf 1007699) (lf 13087506460)) (node (lf 1351717) (lf 1794255) (lf 3227907) (lf 14227767336))) (node (node (node (lf 918828892453707908) (lf 15772319828) (lf 918828892453707908) (lf 918828892453707908)) (lf 1466419) (lf 104576584825608357357961242) (lf 3408201)) (node (lf 100615985504407) (lf 12550824091) (lf 1013431976714698912) (lf 3383707)) (node (lf 7010483411371519295630) (lf 106115691421873) (lf 7852564533) (lf 105563719991326)) (node (lf 12282355879) (lf 15906480269) (lf 3178773) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 12885450816) (lf 1597587) (lf 1597587)) (lf 1532067) (lf 123709085573265) (lf 3211559)) (node (node (lf 14161191059) (lf 16912449636) (lf 14161191059) (lf 14161191059)) (lf 103366241173668) (lf 139103053766869) (lf 3424599)) (node (lf 10330428896601853558792) (lf 139101174472885) (lf 1925347) (lf 85772107743256)) (node (lf 88521357631633) (lf 46734143692805) (lf 139105000063164) (lf 1597475))) (node (node (node (lf 2617319431) (lf 14362001475) (lf 2617319431) (lf 2617319431)) (lf 15906218125) (lf 12544308438262509879316) (lf 3375413)) (node (lf 46732801187861) (lf 104465887019174) (lf 53332690001999) (lf 3342691)) (node (lf 102814874558611) (lf 69823216705591) (lf 7584194609) (lf 15771828248)) (node (lf 8264866511433774596240) (lf 1477224663142154308) (lf 8523849825) (lf 917539))) (node (node (node (lf 22541666164741) (lf 14362001480) (lf 22541666164741) (lf 22541666164741)) (lf 1450033) (lf 1843415) (lf 3440961)) (node (lf 30238247673875) (lf 4228358203) (lf 140202699579551) (lf 3391859)) (node (lf 6936696433977169445004) (lf 140200551866527) (lf 679987) (lf 123155772080156)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 3326211) (lf 876584))) (node (node (node (lf 927837190414786694) (lf 123159664394326) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959873587) (lf 16846119067) (lf 3162443)) (node (lf 118209782145171) (lf 68723570860085) (lf 13134604257418382426180) (lf 86871082516496)) (node (lf 35736342749213) (lf 869299194305052832) (lf 7986667575) (lf 116558836432926)) (node (lf 22542605918217) (lf 6375989319) (lf 3424537) (lf 12080513076)))) (node (node (node (node (lf 1409359877) (lf 117660629778496) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 6107603027) (lf 3408169)) (node (node (lf 14161240211) (lf 16912449643) (lf 14161240211) (lf 14161240211)) (lf 103366241058964) (lf 139103322218701) (lf 3359067)) (node (lf 10805780631) (lf 103915996946589) (lf 62129722662989) (lf 10200875032)) (node (lf 106113677910169) (lf 97926681079912863791333380) (lf 2089087) (lf 1335368))) (node (node (node (lf 4765048839) (lf 819267) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 14832803989) (lf 3506485)) (node (lf 99516071190675) (lf 855784546461073558) (lf 69825364451415) (lf 3457381)) (node (lf 981886983818403986) (lf 96114251527134608856825886) (lf 1007733) (lf 86871887822876)) (node (lf 303139) (lf 1477224663142137864) (lf 8523620417) (lf 17046683683))) (node (node (node (lf 40134926016521) (lf 1925192) (lf 40134926016521) (lf 40134926016521)) (lf 62125695672361) (lf 1843353) (lf 3178821)) (node (lf 30238247673863) (lf 8254873627) (lf 9371954918371161129118) (lf 3187075)) (node (lf 1302559) (lf 140200551768223) (lf 2056371) (lf 10469900316)) (node (lf 99517413499013) (lf 7315529805) (lf 3547567) (lf 17046683688))) (node (node (node (lf 44531361898505) (lf 14362214486) (lf 44531361898505) (lf 44531361898505)) (lf 12148170899) (lf 68725718605909) (lf 3293515)) (node (lf 6715326495144419672198) (lf 68723570810925) (lf 13134604257418382180388) (lf 98965710602256)) (node (lf 53328528793625) (lf 565315) (lf 8523833403) (lf 15771877406)) (node (lf 10920688686960707141640) (lf 14966972559) (lf 3244315) (lf 12214362166))))) (node (node (node (node (node (lf 1204357) (lf 123157516910646) (lf 1204357) (lf 1204357)) (lf 10994736881380318609442) (lf 53331750395977) (lf 3359007)) (node (node (lf 7674638256168252850312) (lf 15772418144) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 33538930286629) (lf 68725987057693) (lf 3391829)) (node (lf 1253401) (lf 106115557187741) (lf 130857051930790) (lf 116557896908816)) (node (lf 53328528777241) (lf 1630403) (lf 2072701) (lf 1335336))) (node (node (node (lf 10000343173) (lf 12885819456) (lf 10000343173) (lf 10000343173)) (lf 12685025453) (lf 14698586323) (lf 3162411)) (node (node (lf 46732801122323) (lf 17046683760) (lf 46732801122323) (lf 46732801122323)) (lf 93696104730989123407855638) (lf 139103053717661) (lf 3375457)) (node (lf 17044376608787) (lf 1564735) (lf 130307833036972) (lf 13087473688)) (node (lf 106113677893785) (lf 12027628456416746422278) (lf 140204578824383) (lf 15033172003))) (node (node (node (lf 11208417415) (lf 917571) (lf 11208417415) (lf 11208417415)) (lf 16040468655) (lf 12618104422856248672278) (lf 3506487)) (node (lf 117110136316053) (lf 35737953558553) (lf 123710025162959) (lf 3342701)) (node (lf 85837127663780156267462668) (lf 106115691372703) (lf 974931) (lf 100066027552796)) (node (lf 1368227) (lf 1794253) (lf 3162371) (lf 548904))) (node (node (node (lf 83572078723204) (lf 123159530176596) (lf 83572078723204) (lf 83572078723204)) (lf 106114751766673) (lf 6376087635) (lf 3293511)) (node (lf 47832447049751) (lf 12819325107) (lf 15101321377) (lf 3506557)) (node (lf 86441664369572614550765582) (lf 4362592305) (lf 8389566549) (lf 10603528222)) (node (lf 30239321546759) (lf 14832738501) (lf 3358995) (lf 12080185396)))) (node (node (node (node (lf 1335431) (lf 12214730806) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 62127843385361) (lf 3178789)) (node (node (lf 82814444134824463330082835) (lf 876644) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 93091568007182266614972436) (lf 105181121531399715726917660) (lf 3539285)) (node (lf 84626873552489231146975240) (lf 139100906021021) (lf 1007723) (lf 9664593936)) (node (lf 53328528744465) (lf 46734412161093) (lf 8389369917) (lf 12215148598))) (node (node (node (lf 11074183301) (lf 1597512) (lf 11074183301) (lf 11074183301)) (lf 11611185293) (lf 1744981) (lf 3309867)) (node (lf 29138736029701) (lf 105015642841255) (lf 1826911) (lf 3490145)) (node (lf 10404369013426501148690) (lf 69823350956087) (lf 17114718383) (lf 123155503644696)) (node (lf 106113677861009) (lf 963883583311200390) (lf 140204511576254) (lf 1925155))) (node (node (node (lf 22541666164743) (lf 17046683715) (lf 22541666164743) (lf 22541666164743)) (lf 16040583343) (lf 14967038103) (lf 3277119)) (node (lf 7822122132367603810436) (lf 31339638497305) (lf 140202699612375) (lf 3457393)) (node (lf 88521223348365) (lf 140200686117023) (lf 1007667) (lf 10469572636)) (node (lf 29140078370853) (lf 1925327) (lf 3252619) (lf 14362001448))) (node (node (node (lf 1171471) (lf 14227996756) (lf 1171471) (lf 1171471)) (lf 3691421747) (lf 14967087323) (lf 3457353)) (node (lf 100615582834823) (lf 16845856923) (lf 13060772240729089523746) (lf 3408255)) (node (lf 8191210140627843072142) (lf 106115691323553) (lf 7852433461) (lf 10603749406)) (node (lf 12282290311) (lf 1695823) (lf 3162391) (lf 12080414772)))) (node (node (node (node (lf 873787397950718084) (lf 13087801408) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064430754) (lf 123159329751244) (lf 3227943)) (node (node (lf 10403111059) (lf 17046683748) (lf 10403111059) (lf 10403111059)) (lf 103366241173652) (lf 121510733455517) (lf 3473751)) (node (lf 10330428900450345598984) (lf 106115557073053) (lf 2056427) (lf 86871619387416)) (node (lf 106113677910173) (lf 55530236715013) (lf 139104999932092) (lf 1335363))) (node (node (node (lf 4764803079) (lf 14362894422) (lf 4764803079) (lf 4764803079)) (lf 8707709976289488437388) (lf 12544308434414017740820) (lf 3391797)) (node (lf 46732801122309) (lf 104465887019158) (lf 69825498701911) (lf 3375461)) (node (lf 102815008776339) (lf 34638307647519) (lf 7583965233) (lf 10201464856)) (node (lf 8265006124671624773784) (lf 12101424440460528091144) (lf 8523849793) (lf 1335408))) (node (node (node (lf 40133852209157) (lf 15033172040) (lf 40133852209157) (lf 40133852209157)) (lf 35737416622121) (lf 1761433) (lf 3506497)) (node (lf 47830433718291) (lf 4094124083) (lf 140202699514015) (lf 3506547)) (node (lf 8117414157133615939732) (lf 105015642808479) (lf 111830139851395718072385586) (lf 10469802012)) (node (lf 55528088969221) (lf 1679437) (lf 3350935) (lf 1925160))) (node (node (node (lf 927837191354310790) (lf 14362116182) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691405331) (lf 1810525) (lf 3195211)) (node (lf 100615985488007) (lf 35738221977645) (lf 13134604257418382426148) (lf 9663963152)) (node (lf 53328528793629) (lf 106115624206496) (lf 2056315) (lf 117658348077086)) (node (lf 31339370061861) (lf 14027448519) (lf 3473689) (lf 138550545711156)))) (node (node (node (node (lf 4630585349) (lf 123158187999296) (lf 4630585349) (lf 4630585349)) (lf 4094009381) (lf 5704933395) (lf 3424553)) (node (node (lf 1220629) (lf 16913358972) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 123709890863261) (lf 3178845)) (node (lf 10805780629) (lf 139100905971885) (lf 68726792429645) (lf 98966247473176)) (node (lf 123705863954585) (lf 112163408068740) (lf 8523604031) (lf 14227767331))) (node (node (node (lf 10134560903) (lf 1597540) (lf 10134560903) (lf 10134560903)) (lf 4228243495) (lf 990909030104334484) (lf 3522869)) (node (lf 99516339626131) (lf 35737953558581) (lf 52232909938719) (lf 3506533)) (node (lf 981886983952621714) (lf 106115691405495) (lf 958563) (lf 10469269532)) (node (lf 319523) (lf 647245) (lf 8389533793) (lf 17046986878))) (node (node (node (lf 40134926082057) (lf 917576) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446953) (lf 123159665344664) (lf 3227973)) (node (lf 47830433718279) (lf 12819341499) (lf 1843297) (lf 3219847)) (node (lf 52231030448159) (lf 7084410014100092207262) (lf 1859763) (lf 138548935098396)) (node (lf 94569074278532) (lf 6241755205) (lf 3383707) (lf 100067638165556))) (node (node (node (lf 82209907429036952849072136) (lf 138552827412566) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12550856883) (lf 51133398294557) (lf 3342667)) (node (lf 7895918115861830975622) (lf 68723570810909) (lf 1859751) (lf 100065222246416)) (node (lf 53328528793617) (lf 581699) (lf 17114833147) (lf 10604118046)) (node (lf 10920724715757726105608) (lf 16040714383) (lf 3277083) (lf 13087719478))))) (node (node (node (node (node (lf 1335429) (lf 12214632502) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 62127843418185) (lf 3440927)) (node (node (lf 7674638256168252833928) (lf 15033303136) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 93089501971846011145191444) (lf 68725718556749) (lf 3424597)) (node (lf 18143619768341) (lf 139101174472891) (lf 893035) (lf 117657408552976)) (node (lf 53328528777233) (lf 1728707) (lf 68727732019293) (lf 12080021539))) (node (node (node (lf 11074084997) (lf 138551351017536) (lf 11074084997) (lf 11074084997)) (lf 11879686285) (lf 14698602707) (lf 3195179)) (node (node (lf 15944596496389) (lf 139654889193596) (lf 15944596496389) (lf 15944596496389)) (lf 93696104703966975552176150) (lf 139103053652125) (lf 3408225)) (node (lf 32437673631771) (lf 35738356244535) (lf 1957999) (lf 10201137176)) (node (lf 123705863938201) (lf 12027664488512300269574) (lf 140203773386943) (lf 15033720928))) (node (node (node (lf 13355901063) (lf 1597552) (lf 13355901063) (lf 13355901063)) (lf 12819226791) (lf 12618104419007622332438) (lf 3522871)) (node (lf 99516339626117) (lf 31339772715033) (lf 140202833862871) (lf 3285391)) (node (lf 85837127663781805736230924) (lf 140200686117047) (lf 974899) (lf 105563585773596)) (node (lf 1466531) (lf 1925325) (lf 3187075) (lf 1597480))) (node (node (node (lf 9887797121270329483268) (lf 14227898452) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 105564995961004) (lf 6376087579) (lf 3342663)) (node (lf 47832446984199) (lf 12819325083) (lf 15101305041) (lf 3539325)) (node (lf 105014166282391) (lf 4362575905) (lf 8389566517) (lf 98966650126366)) (node (lf 10846892702916925472774) (lf 15906480325) (lf 3391763) (lf 116560312827956)))) (node (node (node (node (lf 1597575) (lf 138550679928886) (lf 1597575) (lf 1597575)) (lf 1532079) (lf 62128917192721) (lf 3227941)) (node (node (lf 10134659219) (lf 1925220) (lf 10134659219) (lf 10134659219)) (lf 93091568025196665124454420) (lf 139103322218715) (lf 3359063)) (node (lf 10330320810210796666888) (lf 106115557138605) (lf 1941739) (lf 138548129792016)) (node (lf 53330676293657) (lf 55530505183301) (lf 114852565098911132447113276) (lf 12885426211))) (node (node (node (lf 13221798021) (lf 14227767363) (lf 13221798021) (lf 13221798021)) (lf 15906218149) (lf 12544308438262509879364) (lf 3326251)) (node (lf 46730922074117) (lf 100617327796375) (lf 53332690034775) (lf 3514795)) (node (lf 87421711769747) (lf 69823350956063) (lf 1144045712696787118) (lf 10201366552)) (node (lf 123708011454617) (lf 44535120453701) (lf 140203706269886) (lf 1335403))) (node (node (node (lf 40133852209159) (lf 17047249022) (lf 40133852209159) (lf 40133852209159)) (lf 16040452239) (lf 999917328870719638) (lf 3375425)) (node (lf 7822230218758660702340) (lf 35737953443865) (lf 140202699612319) (lf 3482023)) (node (lf 121506840682645) (lf 105015911309471) (lf 811091) (lf 116558702215196)) (node (lf 55528357437477) (lf 1794243) (lf 3260675) (lf 15033172008))) (node (node (node (lf 17043571204103) (lf 138552693194836) (lf 17043571204103) (lf 17043571204103)) (lf 3959857203) (lf 14832853147) (lf 3490121)) (node (lf 118209782161559) (lf 1548349) (lf 55531981545509) (lf 83572547584016)) (node (lf 1318945) (lf 106115624304816) (lf 8523800663) (lf 13087522846)) (node (lf 819750800901554310) (lf 5436465223) (lf 3375385) (lf 12080472116)))) (node (node (node (node (lf 1089541) (lf 12885491776) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 1728595) (lf 3309863)) (node (node (lf 14161207443) (lf 917611) (lf 14161207443) (lf 14161207443)) (lf 99517749035156) (lf 139103053766813) (lf 3490135)) (node (lf 10330428900450345582600) (lf 139101174472877) (lf 1941613) (lf 10200834072)) (node (lf 123705863954589) (lf 55531042086981) (lf 1139548160517701820) (lf 1597603))) (node (node (node (lf 2617368583) (lf 15033172035) (lf 2617368583) (lf 2617368583)) (lf 1433647) (lf 102762974726246480931749908) (lf 3424565)) (node (lf 83417800140907063963435012) (lf 100617260679318) (lf 53332690001951) (lf 3391845)) (node (lf 981871590655615122) (lf 69823216672815) (lf 13577312605488510795824) (lf 138548666662936)) (node (lf 8265006124671624773776) (lf 1477220814650114056) (lf 8523751521) (lf 16912449571))) (node (node (node (lf 22541666230281) (lf 819272) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688745) (lf 1843413) (lf 3522881)) (node (lf 30238650343447) (lf 8254890043) (lf 9371954918371161194702) (lf 3252619)) (node (lf 8117414155484147122316) (lf 140200551833775) (lf 2056419) (lf 10469859356)) (node (lf 55528894341157) (lf 5436448837) (lf 3416479) (lf 917544))) (node (node (node (lf 1187857) (lf 14362173526) (lf 1187857) (lf 1187857)) (lf 12282405043) (lf 53332555817045) (lf 3244363)) (node (lf 118209782210711) (lf 35738221977629) (lf 13134604253569890156580) (lf 10939924496)) (node (lf 18144022437905) (lf 106115489988768) (lf 8523849851) (lf 123155906297886)) (node (lf 31339370061833) (lf 14966989007) (lf 3490073) (lf 139650057355316)))) (node (node (node (node (lf 2483200005) (lf 12885721152) (lf 2483200005) (lf 2483200005)) (lf 7315365933) (lf 6107619411) (lf 3457321)) (node (node (lf 29138736029715) (lf 17046683755) (lf 29138736029715) (lf 29138736029715)) (lf 34638307581975) (lf 139103322218653) (lf 3277149)) (node (lf 10268876937) (lf 139100905971869) (lf 110016824881924623630434348) (lf 100065759117336)) (node (lf 106113677910161) (lf 1630279) (lf 69827243532351) (lf 14228414548))) (node (node (node (lf 11208302727) (lf 1925187) (lf 11208302727) (lf 11208302727)) (lf 7449468967) (lf 1761367) (lf 3359031)) (node (lf 117110136283283) (lf 31339772813353) (lf 69825364418639) (lf 3539301)) (node (lf 1286173) (lf 106115691405471) (lf 958547) (lf 10940022812)) (node (lf 417827) (lf 12175328519692063703106) (lf 8389533761) (lf 12080021544))) (node (node (node (lf 84122371432583) (lf 16912449608) (lf 84122371432583) (lf 84122371432583)) (lf 62125695639569) (lf 1794139) (lf 3260741)) (node (lf 47832447000599) (lf 12685107379) (lf 6510338129) (lf 3416479)) (node (lf 52231030431771) (lf 9371810785588751483038) (lf 1728691) (lf 139648446742556)) (node (lf 98967120789636) (lf 5167947789) (lf 3178765) (lf 105565196386356))) (node (node (node (lf 6493974569610265067656) (lf 139652339056726) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282388627) (lf 53332555767885) (lf 3178833)) (node (lf 7896026205551489900690) (lf 95507501207548606221221916) (lf 1958087) (lf 105562780467216)) (node (lf 53330676293663) (lf 680003) (lf 16980599003) (lf 138549069316126)) (node (lf 10920724719606218145800) (lf 1712209) (lf 3293467) (lf 12214403126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1112454c2770569 0xd2c10a48ab8832 0x1b7c35b43418682 0x11242a28442915b) (w 0x17bc2ee868f0887 0x22be25b8449822a 0xa2a458c4b70885 0x22ce136856d0162)) (q (w 0x1a3a45ac3110529 0x22e633488b78dd6 0x1bac31f48bb8886 0xa9445fc5ef117b) (w 0xa8a460c26d0222 0x764102833703c6 0x171c2e6860d0c52 0x15c400085c50b96))) (q (q (w 0x1ce12780728c1b 0x17ba461c0df0221 0x154c22248c5916e 0x9b415248c78a8e) (w 0x15f42c848c981ca 0x233620c84329197 0xa2a374c6eb0dd1 0x36445848cf8152)) (q (w 0xcfc1a482149163 0x234622d88548693 0x15f42ca48d38e4e 0x1a3c375868291ab) (w 0x236618988d491af 0x155246dc8d70869 0x18da368c5dd0da2 0xd342d646378db2)))) (q (q (q (w 0x237e367869491bb 0x13da470c8bd0c65 0xd6415a48e38a9e 0x239e36f868491cb) (w 0x4b2356c6af0d59 0x1fe216dc46905b6 0xa32234c82911ca 0x1a1a474c5d70c6a)) (q (w 0x15f42c946878db2 0x23b60d2873a91d7 0xa1e1488541050d 0x3163e580c50f7d) (w 0x19ea148c5d90c01 0x8141df862d0d46 0x180613d82948bb3 0x1652477c0bf0029))) (q (q (w 0x14fc21c48f18626 0xd341ba44318862 0x175431744398336 0xd340b6462f840a) (w 0x23d62a884f691e7 0x85247bc31f0b29 0x88c10a48f98b02 0x23f636f863491f7)) (q (w 0x1a2c47fc6af0c75 0x240e21a828d1203 0x852482c45510a5 0x1b3c344490786ae) (w 0x242e21a89098d76 0xc7c14a490d89ee 0xd461a88214921f 0x24461478553086d))))) (q (q (q (q (w 0x240a489c6af0d15 0x6bc3ef49158ada 0x6443bb49178fd6 0x145c2cc41a7834e) (w 0x246e11482149233 0x81248ec5530869 0x127c47b462d8c5a 0x68c26588f2923f)) (q (w 0x1d8c3b7801491e7 0x248624281468edf 0x7140e382b70f19 0x243e13b890e9247) (w 0x24960d2831906ed 0x23ba31bc6370dc1 0x1b7c30d48ef8196 0xa240fc89278c6a))) (q (q (w 0x16a2494c1d304ba 0x16c377492b8afa 0x24be36b85ca925b 0x852498c0010c52) (w 0x1b6430e4933863a 0x24d623a843c8c3b 0xa54499c30b1265 0x44978676926f)) (q (w 0x1b5c33b492f877e 0x24ee13b82969273 0x24f62b784b50881 0x24fe34286df0cd5) (w 0x8524a0c26d0545 0x13da186c30d0642 0x17542e9494383a6 0x17562a784f28ba7)))) (q (q (q (w 0x175c34286b7085e 0x8524a2c66b0baf 0xa5c14a834f0456 0x524a3c2771152) (w 0x1abc34b4949817a 0x18024a5c6450d2f 0x74c0fc4601817a 0x253e13e8214929b)) (q (w 0x10ca4a8c0c7121d 0x254e2b684830166 0x255640f8391102d 0x11024abc5bd10f5) (w 0x16f43f949598ae6 0x25762de882492b7 0x23224acc41912b1 0x160c10a48c98ae6))) (q (q (w 0x252e4a582a692bf 0x19ba457c0d9115d 0x258e31089618d5e 0x17e24b2c5b31149) (w 0x25a608b89678bb6 0xddc1ba83150691 0xe44217496b832a 0x25be055874292db)) (q (w 0x2343c6870dc1 0x45a2e5c5cd0b96 0x6a43a645cd8be2 0x91c120836e92e3) (w 0x215c28c885c92e7 0x25de02b811492eb 0x1fb24bcc05d076d 0x1ffa4bdc7e50722)))))) (q (q (q (q (q (w 0x1d324bec8070722 0xad24bfc74100ba 0x253e0e281eb129e 0x15824c0c2770525) (w 0x8544a7827d05d2 0x1fc2174c1eb038a 0x176c311498384ee 0x261633881ff0c47)) (q (w 0xee2323c5db0c8d 0xa324c3c05d0812 0x262605882c104da 0x215a4c5c5db0c79) (w 0x8124c6c3990726 0x10241d949319262 0x18a63148204931f 0x85233bc677077d))) (q (q (w 0xc2410a43038606 0x1b3c36643098636 0x26461c883b28d9b 0x17c24c9c5c31149) (w 0x45c31ac6350dbe 0x265e456866a932b 0x25324ccc5b710b9 0x2ac3a6499b84ba)) (q (w 0x267e456861a933b 0x1924d0c02d0529 0x8ac14a49a3804e 0x15b4058828c934b) (w 0x26a6367866c934f 0x2c44b749ab8bea 0xa0604c828092df 0x10d24d6c9ab022d)))) (q (q (q (w 0x105404349af927e 0x17402c86f89363 0x63c0c287469367 0x26de47385f0936b) (w 0x171400049b9886a 0xb44a445c58b8e 0x9dc1848981052a 0x2526367861e8b8f)) (q (w 0x231422349bb8bea 0x15cc06f89bd9186 0x111a4e0c419137f 0x262c4d349c39296) (w 0x257e28a895e938b 0x271e21989b70221 0x269a4e4c9b70865 0x171a4e5c1bb037e))) (q (q (w 0x4524e6c1c503d6 0xb3c3e049cf81b6 0xb1c3e149d18ff2 0x1f7a4e8c9d1058a) (w 0x208c3a382cd139a 0x27343a049d38f86 0xb2c16787d50f7e 0x5ec45749cd93a6)) (q (w 0x17ce36c85f2915f 0x274e2b9832b0551 0x16aa2edc5db0d19 0x106449e49d58afa) (w 0xaa42a382a093af 0xaa62e1880c8543 0x1fca4ecc0d90ed1 0x16dc43d49db8b6e))))) (q (q (q (q (w 0x277e2db882493bb 0xa324f0c2310645 0x279608b89e38c6a 0x20624f3c0a90eb5) (w 0x170c40d49e98b86 0x27b62db87da93d7 0x7140f78277126d 0x27be0e981fc926f)) (q (w 0x17762ee863f054d 0x23fe2fb88ff0515 0x26ac08a49f18a72 0x1dc402e876493e7) (w 0x1f3425a87da93eb 0x27e62e187f293ef 0x18fe31f86eb0c31 0xc0a4e1c5731385))) (q (q (w 0x25c2154303861e 0x27f62de88a493f7 0xa2a4ffc5bf1039 0x16fc4434a0191c2) (w 0x7fc4b183b69407 0x2702502c05d0722 0x13ca4e0c0ab0306 0x154427a4a078a86)) (q (w 0x1ae4505c28d1413 0x1b8432c86d90c7a 0x26ec08b463d8dce 0x117235cc05d03fe) (w 0x1740ff43a98752 0x31c11181dc8dc3 0xc4414a829306ee 0x68c1b04a0d8356)))) (q (q (q (w 0x81c105837706de 0xa5401681dd0446 0xae41a28766941f 0x852508c0d101b2) (w 0xacc131826505be 0x332509c37506e2 0xb40478a15941a 0x9dc18182951302)) (q (w 0x210c4fd8560942f 0x27ee28a83d10a26 0x2866008800d01f9 0x114c22b89fb142e) (w 0x285e13b83450686 0xdd41b882630605 0x287605587449437 0x287e0b781ab021e))) (q (q (w 0x2886055848b1199 0xd02511c08f0199 0x28961b8837704ca 0x276450f4a278622) (w 0x176c5104a1f8346 0x6ac50f87450bf2 0x88c14945db8aca 0x8a42c9855b0bf3)) (q (w 0x19ac20683b8943f 0x98c36f86fd101a 0x10ca514c3750d0a 0x26dc0874a2b8916) (w 0x28be50b82b2945b 0x1bec37f8a3184ee 0x4140b7817700fe 0x33e22b80ce9467))))))) (q (q (q (q (q (q (w 0x17440b4a3584ee 0x1bac2f7810f146f 0x115c40c88ab0d1e 0x13042b780d11466) (w 0x285c020803d013a 0xc0678a350566 0x10fc04780ff01fa 0x99a51cc10502b6)) (q (w 0x28ee121835f0416 0x28f6103820b06bd 0x26040a884570199 0x28ec51c8a3d03ba) (w 0x28d415980cf142e 0x3fc07e800d0006 0x56c21f8105011e 0x24ec4e841518b36))) (q (q (w 0x9ec07f4a398fbe 0x85251dc93b052e 0x6ac509833d0686 0x10d4206896f0df6) (w 0x1bac33486830776 0x25ec2b4805d0d1e 0x1f9c3f284191156 0x1fc43ee87ed0fe6)) (q (w 0x41451c84571476 0x34421f82c7059a 0x1400180fc947f 0x9ec13b80fe9483) (w 0x77c0ee822b052a 0x562521ca411432 0x1bec0d5831500d2 0x10bc206896f08ea)))) (q (q (q (w 0x19a434183bb086a 0x15a402e868f0dd6 0x1f9420c88ab12f6 0x1fcc3f684570fce) (w 0x3441668a391476 0x28fc082843f1486 0x286416681511486 0x15bc082843f02b6)) (q (w 0x28d415940698982 0x546520808f01fe 0x16ac51ac52d0429 0xd1c159855b04fa) (w 0x28ec3f887dd0fee 0x28fe0828a191472 0xb7441189071051 0x3fc0678981142e))) (q (q (w 0x77451f808f02a2 0x241e0828a411432 0x28fe36f85f1021d 0x88c11686851466) (w 0x15a402e8981086a 0x205c18d841912aa 0x207c22b80cd1032 0x33c01e8041142e)) (q (w 0x23c0a880ff01fa 0x56c52080d1013a 0xdc2067c105087e 0x16b42728375044a) (w 0x1fdc1a382b30ab6 0x290c51c8a3b0fba 0x56c0348907019e 0x10fc16382cd020a))))) (q (q (q (q (w 0x1d9c518876a80d3 0x89413440cf8ed2 0x3fe1ba8371048a 0x1fc43ef81a31426) (w 0x71c2ae82770a0a 0x19ac1dd41518566 0x1a1420686df0637 0x15a402e8a210dfa)) (q (w 0x25f4407874504c6 0xc4418188010ffe 0xdd41b884570626 0x202c403880d0346) (w 0x5443c687dd13a2 0xeea0a8c2c7059a 0x24fe21a8907927e 0xa6c37e809d081a))) (q (q (w 0x99420c856900ba 0x20043ff897d0446 0xd24187845706ee 0x27444058807101a) (w 0xb1c166878d0fba 0x28c62d888269427 0x8540ed8981063a 0x208c4128829002a)) (q (w 0xd5440a87910fbe 0xd6407880f5069e 0x5440b38a13068a 0xb341638069019e) (w 0x68c5094069820a 0x9dc3ef40cf93a2 0x5440678345056e 0x552078c2cd00d2)))) (q (q (q (w 0x25bc23a81ab062a 0x1a0c21a842f013a 0x25ec2b4868f0dd6 0x1f9c455813d0832) (w 0x115c2b784c10796 0xd1c10a87f70a5e 0x28443f68767049a 0x9f428287f10fbe)) (q (w 0x71c2ae827f04ee 0x10d20a8c2b9056e 0x2740bb8167945a 0x88c132829b0dfa) (w 0x13a446a880e83b7 0x76c1bb852f8bb6 0x93410a830306c2 0x1e342ae82e50a0a))) (q (q (w 0x10643b480d91016 0x5c4055816685cb 0x2834172837082cf 0x59c3a281ab0622) (w 0x25f420c856900ba 0x36422b88010ffe 0x1f744e888070ed2 0x1a407881510f1a)) (q (w 0x200a034c2c7059a 0x28bc15b40f188a6 0x1fa4172c27702a3 0x114c40d4a1388a6) (w 0x3c40828a13145f 0x1a4509c2cd058e 0x89418282149467 0x29160d5837506e2)))))) (q (q (q (q (q (w 0x43a523c4530fd1 0x5c405586cf0bea 0xc440fd87510c3e 0x23c51d82950396) (w 0x344082877501fa 0xdc412083029477 0xac451d81a306ea 0x9dc0e281e1008a)) (q (w 0x17422b886310f2 0x10c251dc45310a6 0x1664344887d0916 0xe4430f84e90d9e) (w 0x21d40fd83770ea2 0x72c111809d141a 0x8544c08295045e 0x22a4123833d0606))) (q (q (w 0x218c429805d1476 0x784229887908ae 0x260251dc277038a 0x28ba4d0c2771342) (w 0x28cc1668a471476 0x292e47184349493 0x29361bb82230535 0x235e45588d70865)) (q (w 0x293e02e80570e05 0x10aa510c5651441 0xf4442185610126 0x260449d83030a2a) (w 0x2274181442b84ee 0x3643bf48438626 0x5bc274810f0b32 0x8bc4548377068a)))) (q (q (q (w 0x3340ee808f0446 0x288442189a1052a 0x283422b81050156 0x27414a4a5184ee) (w 0x15a41c88303086a 0x17d452887550eb2 0x7ec30f86cf0d12 0x9dc50681e100ba)) (q (w 0x7ac27e842b0396 0x10640e2843f08ae 0x7ec4dd810e94a3 0x6c43b88a4f01b2) (w 0x22a41bb834502de 0x3340ee808f0446 0xc0c05589a1052a 0x414528885b0e9a))) (q (q (w 0x72c13b8a0d03c2 0x115c0f584fd0856 0x1dca528c1c5087e 0xd140b7810f01b2) (w 0x1b3c45483770bea 0x27430f808f0446 0xa540fd80cd03ba 0x2144181805d1342)) (q (w 0x10ac0e58a5110d6 0x4140f584fd141a 0x9dc21f81c503c2 0x16c43f9442b88ae) (w 0x85418b87f5141b 0x1fc41a3833d0fee 0x85418a874294a3 0xb8c2b4841902ce))))) (q (q (q (q (w 0x1fb43f3805d0722 0x13f422b87e50ac2 0x85227ec7f1038a 0x13f2529c305062a) (w 0x4140ad80fd012e 0x16b204bc0d1087e 0x28343fb44fd8996 0xb8c18387f509fa)) (q (w 0x68c1ba8225042a 0x294415a80970ece 0x25e21581c50fe2 0x16ac3fa85b10fed) (w 0xba428087f3062e 0x156c2ae855f055e 0x7140f68a51012e 0x7ac166842b0fe2))) (q (q (w 0x99420686fa812f 0x6ac33483770776 0x59c34787430dd6 0xe442b484191156) (w 0x1f943f687e700ba 0x15bc26084570fe6 0x1d9c3fb821501b2 0x1fc41a28347067a)) (q (w 0x15a420c8166855f 0x1f943f687e70722 0x43a171c0d908ae 0x15c17142e99392) (w 0x6c43a187670df6 0xabc1b881ab0346 0xb34215809712e6 0x15a421a42e3838a)))) (q (q (q (w 0x283640f89551393 0x283252ac4690ed5 0x7ec30f86cf0d12 0x206440b841900ba) (w 0x2744c081cb08ae 0xb343ef8277052a 0x28cc52482e303c2 0xc740f582148c3f)) (q (w 0x208c0e28a578616 0xb8c3ef8a319462 0x36452a4a59859a 0xd642d74a5581a2) (w 0x15a40b3876b0996 0x2734280881f12aa 0x205c02e8a5503da 0xb1c4128a591052))) (q (q (w 0xb8c3ef8277102a 0x20624e6c419059a 0x187c4e68a5988ae 0x187e5198a4905c6) (w 0x273618985b1101d 0x82c13c81dd0525 0x3c406783609493 0x33414d4a5b858e)) (q (w 0xdbc1b882230356 0xc524821514b6 0x27344b981ef0016 0x4142cd880d08ae) (w 0xb343ee880b038a 0xdda52dc2c713a2 0x59c0ed87450356 0x15a410a876901b2)))))))) (q (q (q (q (q (q (q (w 0x201c4be8a4911e6 0x7bc00180450086 0x106440581c512e6 0xdd20edc4571002) (w 0x203c12082470bb6 0x1740ed83130606 0x204422b88010ffe 0x274440580f114b6)) (q (w 0x28cc0e2861f0fba 0x28a20edc2c7059a 0x200402e8a210bb6 0x1d141a584570ffe) (w 0xc4c1888303101e 0x1f7440580f11022 0xe7c16382cd0f1a 0x54404b8a3a8c3f))) (q (q (w 0x25e30f8277020a 0x9fc02384fd01f9 0xb8c15982b90ab6 0x1fdc1a38a47087e) (w 0xb34082861f012e 0x11c00a409783b6 0xacc15c8a4104fe 0xdc421f82e30346)) (q (w 0x1e243fb8347148e 0x76c1c282cd020a 0x10ac51d4151812e 0x544215c10505ca) (w 0xee44d5810e82a3 0x364206809d02ee 0x1da4406829b0dfa 0xd041a6822304ca)))) (q (q (q (w 0x174297837106ee 0x204422b87ff1002 0x1e343ee880b01e2 0xb1c166809702a2) (w 0xa4a04bc1db073e 0x237c2234151941e 0xedc06c852f8cda 0x1064067897d0ed2)) (q (w 0x115c3ff880100ba 0x15bc16380f1073e 0x203a067c2c701e2 0x156c27485db0b2a) (w 0x20344e6815106e2 0x115c3ff880100ba 0x1e343ee80f1019e 0x33e2cd82c7059a))) (q (q (w 0x1260238049056d 0x76c04b842b019d 0x10ae29783b682a3 0x1fb43f383910832) (w 0x291c17184571422 0x76c04b80cf073e 0x33e02e82cd02a2 0xd0c3c48a51055d)) (q (w 0x1f942b780ce855f 0xb3404b8151148e 0x33e45c83b6812f 0x54620c89550855) (w 0xb7411583550429 0x23bc51c82951486 0x1e4408281511032 0xadc06882b31046))))) (q (q (q (q (w 0x10fc4e887df04ee 0x1241c2839f00ba 0x274416687df04ee 0x23c5218a3882a3) (w 0x15bc414835901fa 0x124082843f02a2 0x9dc15b82b3102e 0x284c4e882cd0fbe)) (q (w 0x76c04b85030093 0xbf42458910812f 0xd0c52941518166 0x163a0edc37506ee) (w 0xb8e21b822b8d0e 0x164a215c90909e5 0x1a54220452f8a2e 0x10644bd84348bb7))) (q (q (w 0x204415f87f68c3f 0x201c15f87ec8d0f 0x149c1cf850491bf 0x7ec29b83b503c2) (w 0xaca0fdc05b081a 0xed61a385ab0a02 0x23be10a826503b5 0x546344863902a1)) (q (w 0x1682479c901086d 0x1b3c35d45318a62 0x2736060829a9223 0xd24120c24106e9) (w 0xd22507c30f0606 0x28461b8837704ca 0xd24131807104a1 0x28441878303141e)))) (q (q (q (w 0xc0c132837684a3 0x6c450d834b0682 0x284e188829a941f 0x72c245809d0e26) (w 0x1a2427d842f086a 0x19b435786cf0d7a 0x16c20683bb0cde 0x16c439c8a0f0dde)) (q (w 0x106439987190a32 0xa52336c5690722 0x2742ca866f8ab6 0x28a6217843508ea) (w 0x72c2ad852f09f5 0xdda297c29b052a 0xfa427485250452 0xdda519c5930b2a))) (q (q (w 0x145c111859909d2 0x72c01684fb03ba 0x14bc519855b0526 0x28a434586af0d7a) (w 0x15a433687370626 0x1ca420c872f0722 0x115c469872b0e6a 0x1ccc38c84dd08a6)) (q (w 0x130429884fa8cdb 0x1abc38a86ed0d7a 0x1a2c19283450dbe 0x13a421783710d0a) (w 0x15bc2b4841908ea 0xdc41a188ee8a63 0x1bbc05981b10e26 0x1b2c34481fb086a)))))) (q (q (q (q (q (w 0x1b7c367861b0cd6 0x145c27d86b70d76 0x15f439c85310b32 0x28cc2ab85750b02) (w 0x106439a87330e32 0x1cbc0e985690722 0x89c17382148a63 0x5640aa83710486)) (q (w 0x11d404e81ab03b6 0x54421784350e26 0x13ec35d86cf0d12 0x74c29887370a32) (w 0x106439783910ad2 0x234c39587350e52 0x1c6426e845308ae 0x1c7c336871d0e66))) (q (q (w 0x89e336871d057e 0x1544298c63b051d 0x1aec34589430d5e 0x122c05986cf085e) (w 0x5460e9839102a2 0x7ea35dc1eb0565 0x1b2c15986ef0aba 0x7ac131861b0cd6)) (q (w 0x76c52986df06d6 0x13ec38986b70356 0x1ccc38c851902a2 0xe440e9856905de) (w 0x9ac357853083f7 0x7ac21a82b30d16 0x1c4c10a80b30686 0x1cdc18b8319060e)))) (q (q (q (w 0x15a40e9839103f6 0x1cac39484190e5e 0x1cd4229845711a6 0xafc38f822705de) (w 0x1ccc390866d0e3a 0x25c26e845b0e32 0x89e19e821483f7 0x13da298c3470565)) (q (w 0x9c14d466d8716 0x23c4544025804a 0x1140f746b7802a 0x2272158c2470562) (w 0x85428a850f0b26 0x210c4c083770446 0x23be12188fa8d97 0x23ba47dc30f1499))) (q (q (w 0xddc14a829b04f2 0x14142ab85aa9473 0x290e20683ba9477 0xeea2e9c5d30001) (w 0x9041594a4d80b6 0x7b415b4a518686 0x229412f871094b7 0x297e12f870694bb)) (q (w 0x298640680e50ef9 0x1f2531c2dd06bd 0xd5c1a8406f80de 0x10bc0a0816280fb) (w 0x1b643418607086a 0x111434786930dd6 0x5062b484190722 0x16ac124c2490565))))) (q (q (q (q (w 0xada1a8c57d06ae 0x181e13b88a9048e 0x28f4454468f842a 0x22a43038a628d27) (w 0x26964d282968db3 0x40e00280030205 0x22a232bc6590cad 0xa40ac4a6380fa)) (q (w 0x299e0b9814094cb 0xa5430389470db1 0x8bc2cc4a6984ee 0x1bbc12f873494d7) (w 0x29be1a388a894db 0x28c4024c04900d1 0x206c22d8721104a 0xd444994a3188a6))) (q (q (w 0x257c2d54a7184ee 0x9dc4d281eb0a02 0x29d628085ae94e7 0x29cc04780fd0996) (w 0x114c22d80450562 0x206c22d87210092 0x11c034404988a6 0xa540478015008a)) (q (w 0x1244148a311342 0x1c8440a84531036 0x228a023c27708b6 0x21b2024c70f04be) (w 0x21ea034c70504be 0x7ac18142b194be 0x114c22b89fb1463 0x11c13b845b05ca)))) (q (q (q (w 0x27ec50b836e93f7 0x11c22d81fb04a6 0xfc021807e808f 0x209c2d88824807f) (w 0x10e41186071266 0x27ee2cd8a3d03b9 0x21c36f83ff0635 0x255450680650d0a)) (q (w 0x68410a822d007e 0x97c37f89fb069e 0x206440b8419104a 0xa4c22984571036) (w 0x29a404e80431342 0x7ec0fb82530b36 0xadc454882308b6 0xfe023860704ee))) (q (q (w 0x171a021ca2d1441 0x15a40b3874703da 0x206420c881f12aa 0x114c40d845714aa) (w 0x181c01f84690ed6 0x1c8440a8823056e 0xa7422d81fb03ee 0x28b201fc04704ee)) (q (w 0x28840b880ab01b2 0x1d6443c886b0ef6 0xc4418188430e66 0x217412f870280cb) (w 0x36428c877c8343 0x17c435e810f09f6 0x1a1434586df0d5e 0x10642b28391086a))))))) (q (q (q (q (q (q (w 0x224412f870a8637 0x171c18d82b08b8f 0x16640248a6d0342 0x13a403481dd045e) (w 0xddc04e816f0362 0x1944d082950526 0x22a43038457068a 0x9dc023803f08a6)) (q (w 0x7ec0fa81f704a6 0x2744390403f88b6 0x68c1a48374808f 0x283c2d8873880cb) (w 0xc4c39b8a6d0e6a 0x6c453641f58e66 0x94c0fa83770563 0x3640b88a3e83eb))) (q (q (w 0x2ac51087690d0a 0xc3c407874500ca 0x19640583130622 0x6c437e825f1019) (w 0x115c400806506ee 0x7d416380f104a6 0x7ec0fb803f008e 0x299c397403f88b6)) (q (w 0x16d439b831f0e26 0xcbc26086d901a2 0x1c541b1859b0ade 0x2c00180cc808f) (w 0x3c61ab86ba80cb 0x1cda0fac0450565 0x1ce453881f78b7e 0x234c3998735008e)))) (q (q (q (w 0x1c7c22b872909ba 0x116c01f82cf0586 0xc6e1aa86ba808f 0xcbe13b87331266) (w 0xd642658a750565 0x7da342c71f0e72 0x1c7c39a8047065e 0xfc167845b0586)) (q (w 0xacc02286b6808f 0x166c0ee8a3d0d26 0x26044d0872506c6 0x14920fbc277052a) (w 0x23ac46a822f07d2 0x260439981f70e72 0xe4448584fa83ef 0x1cdc2b2872f0a32))) (q (q (w 0x115c394841903ee 0x2744c081cb0e6a 0x13744698277052a 0xb3c161871f008e) (w 0x1a12023c45b007e 0x9dc39a80470b72 0xb3c22d82c30e3e 0x72c49d4047807e)) (q (w 0xcbe20686ee83ef 0xb3c02384530e55 0x1e3201fc45b007e 0x116c38c82c705ca) (w 0x11e01f81c50f22 0xb3c172c45b0e31 0x257a01fc03f008e 0xc1c10a4047848a))))) (q (q (q (q (w 0x2cc5154685862e 0x9144ea468b8ada 0x156c2d546938d0a 0x235e20c88d68d6f) (w 0x16aa45cc8b90771 0x1964305490b8a02 0x1bec12f87f28c17 0xb3c3ef80970362)) (q (w 0xabc1ba49fb807e 0x25c12982c70fba 0x116c38e82cf0fbe 0x116c38e89fb007e) (w 0x25e01f8a47007e 0xb2439082b103f5 0xabe22d8097059a 0x1a1439b85b10e69))) (q (q (w 0xddc1a383430e72 0x94c39982af06ea 0x1c8415f871f03f6 0x25c22d82cd0592) (w 0x1e2416682e4812f 0x141201fc03f012e 0x197204bc5a90aae 0x7ee1cd83bf1272)) (q (w 0xabe3bf80e5101d 0x257c10a83530b59 0x156c28785928563 0xc4c1b882951472) (w 0x217c1c8889285cb 0xa411681dc86a7 0x1ce1fe8072845b 0xeb2116c1c30459)))) (q (q (q (w 0xe0c1ce43ad870a 0x7be0e281ee8707 0x14921cec50f0a45 0x70c0ee43fd8a1e) (w 0x77e0e181de83bb 0x23ba140c2eb0501 0x30445a45238386 0x148628385208a4b)) (q (w 0x7a228fc5070a3d 0x6f40f341e9837a 0xe6e1bd839a83cf 0xe921d3c37d074d) (w 0x142429443a586fa 0x13b628584ec8a13 0x22ca0ecc1bb03b1 0x15b44c445298582))) (q (q (w 0x22ce164899a8cbb 0x274a45ac56b1285 0x159451548ef81ca 0xc7618e8a1e9273) (w 0x18f24c4c0df14a9 0x84c524463d8ad6 0x266e0cf8a108427 0x942494c2c91251)) (q (w 0x181c4a34251833e 0x5462b38150928f 0x2306c1bb0c19 0x172400045d18ba2) (w 0x62e780008b93 0x2322e7c5e50119 0x17a404645e58bce 0x179e3128204811b)))))) (q (q (q (q (q (w 0x8122f4c6270409 0x19cc1df42058c56 0x189e33a83be8c4b 0xefa315c679077d) (w 0x19f41df46738cf6 0x11ae34d846a877f 0x1552276c6b309d9 0x1b542aa46758da6)) (q (w 0x181637586048aab 0x11aa2e7c6eb0b9d 0x1b7c2f2446b8dd6 0x19d636f86748bcb) (w 0x17da2f1c6cf0bc5 0x1abc30445f78d5e 0x236357808c8c13 0x17b2301c6590c05))) (q (q (w 0x1b6c2f345ed8db6 0x189636d86248bcf 0x17a22e4c6dd0b91 0x1b7431345e98dba) (w 0x183e36b860e8c4f 0x198a30ac6d70c29 0x1b1c32f46598dae 0x636380008cbf)) (q (w 0x18aa102c6c70409 0x1a8c2ff462b8d8e 0x198e35186648bff 0x19ca2e8c6a30ba1) (w 0xf2400a46658d46 0xe1e1c380148793 0x52339c7930029 0xde400a46799082)))) (q (q (q (w 0xe161c2801486f3 0x521c4c3890029 0xf3c00a43c38786 0x19ee3e38014879f) (w 0x5233ec83d0029 0x20c400a469b905a 0x1abe40a80148d47 0x52359c84b0029)) (q (w 0x211c00a46c7909e 0x1b4e41a80148d9f 0x5236ac7fd0029 0x20e400a46d78e4a) (w 0x1b763f180148db7 0x5236fc7010029 0x4c1e940158e96 0x1bae3cb83d28027))) (q (q (w 0xf4a004c00907a5 0x1ec4375400f801e 0xa060e3828087a7 0x19e2339c1b90ce5) (w 0x1e541bc46798f5e 0xe260e4838886f3 0x19ea276c1c109d9 0x1eac33e467b8f0a)) (q (w 0x1a6e3cd869a8cfb 0x1aba351c79f0d45 0x1ee435946af8f22 0x1b1e3de86c68d67) (w 0x1b4a367c7b50d9d 0x1e3436a46d38f46 0x1b5e38c86d68dab 0x1b7236dc7a70db5))))) (q (q (q (q (w 0x1bdc36f46dd8f12 0x5639f80148dbf 0x24a2375c94f0571 0xdac34946f78ad6) (w 0x54617e81508d27 0x13ea380c1d31415 0x23d4144472583a6 0x9c0ee474b83a6)) (q (w 0x1d2a013c297134a 0x1d2e2b588fd115a 0x1e4e19580e50549 0x16523cbc6470549) (w 0x1f1e1fe87b18462 0xd723f1c07d0569 0x15f449585ad049a 0x10841d185ca8ffb))) (q (q (w 0x218240ac4450886 0x1642416c8950722 0xcac3ff47c78f8e 0x4942e748318ee2) (w 0x2804464483584e2 0x20e619582bd04da 0x16bc023c225008d 0xdd441ec3710b5a)) (q (w 0x13d2420c4d3069a 0x211e2a486391222 0x1a4c425c34b06e9 0x994113484f8d0a) (w 0x89e1bb837104c6 0x1a14131834306e9 0x213c1b848f5844e 0x90c125807e9253)))) (q (q (q (w 0x253e016829280ff 0x854109c21304f2 0xddc1b8831d0486 0x8b40ac49d385ca) (w 0x106c49749fb8536 0x2ac218492f883a 0x282e20483ba9403 0xd4c42f8a1180ba)) (q (w 0x26b41dd4a1790de 0x17420489550156 0x205c40c89b50e8e 0x10c24d6c313063e) (w 0x28ae08b8a1f936e 0x13da516c4830156 0x2742a7829b0396 0x28e62b48431085e))) (q (q (w 0x28e251fc22f07f9 0x28fa51cc8e7115a 0x24741454a4987d2 0x23e248ec8fd11ce) (w 0x23e62cc85950452 0x274a52ac57d0b59 0x8bc0ee49d38626 0x156c1498295005a)) (q (w 0xa5252fc5990b2a 0x852109c2790426 0x172a539c26504c6 0x29c08b4a7781a6) (w 0x29ee1f484a894f3 0x29f608a829f03fd 0xa8c0ea82731261 0x6ec0fc493183fa))))))))) (q (q (q (q (q (q (q (q (w 0x1e345394a7f837a 0x29f2540c6fd1016 0x148253ec62312ce 0x174a290c6650d86) (w 0x45405780a101b6 0x28408846c3822e 0x9d41524a8381a6 0xad2543c0d3150b)) (q (w 0x2a2e07b8a89868a 0x11dc2174a8d84ee 0x20441a68768951f 0xd141a387809523) (w 0x15141524a919522 0x239c45e84330aa6 0x35c08885f10bde 0x2a562c085949527))) (q (q (w 0x134c54bc34d14a9 0x2a6e256892a9533 0x64e37f81930e8d 0x13d254ec3e90b29) (w 0x4c3574a9f839e 0xeea550c009001e 0xa9a551c05d0722 0x3c3634aa583ca)) (q (w 0xdca553c8a10012 0x25f45084aa9869a 0x13d43d44a118ffe 0x29da555c1bb0382) (w 0x17408a4a7781b6 0x6a40ca86f2955b 0x2ac606b82a4955f 0x13ca559c60b02c5)))) (q (q (q (w 0xe0441d88490a32 0x8143264ab586f6 0x10ba19dc2d30676 0x2aa2326c37f06f6) (w 0x1b0428f4aa9832a 0x18c255bc5070c4a 0x19fa130c2610bce 0x86c28f45e78c4a)) (q (w 0x18c613b82948437 0x13d233fc35914a9 0x228452b4ab98a16 0x8ec1514a57838a) (w 0x6f40dd81fc8477 0x14741cb85d69577 0x14c0578116957b 0x10c41cb892e957f))) (q (q (w 0x1d72560c64d0866 0x18c2561c3130622 0x134c2d64ac58626 0xa92563c57d06b2) (w 0x134c3bf4ac98aa2 0x1740fe4acb914e 0x2b3e1898980959b 0x1652568c34706dd)) (q (w 0x2b5614c8ad38ab6 0x164256bc21b09f5 0x141c55c4ad98a2e 0x2b6e20083b89573) (w 0x273a56ec05d022d 0x22c21949cf809a 0x3c33e408b8142 0x80256fc0090026))))) (q (q (q (q (w 0x1aca570c1d500a6 0x26ec10040cb8196 0x1ee44214ae3822e 0x65409e48438626) (w 0x2a864118aa095cb 0x2182573c1cb09f5 0x175a574c85f11aa 0x13ca1ebc3d707b6)) (q (w 0x8521edc5070a16 0x196433b4aeb8426 0x9643164aed874e 0x3c3694aef84aa) (w 0x2bc643c80130012 0x7f203ac0750101 0x106c2174af383c2 0x2bae4998aea95eb))) (q (q (w 0x27ca57bc9670229 0x26a41dd4af981ae 0x4542058afb8bea 0x2bfe35684e095fb) (w 0x452580c3911459 0x7744c04b038bee 0x772582c951063e 0x2602583c9811342)) (q (w 0x7f2584c1cb05de 0x2c1a585c1171376 0x1b6645486d9147a 0x28f608a88bf0541) (w 0x1014332841b151d 0x7fc5518aef0802 0x17d447389491352 0x19961c885690be2)))) (q (q (q (w 0x70455d899f09ed 0x73c100499f8376 0x198433185e915de 0x2a8c1db8401074e) (w 0x4542fa89491352 0xe444cf8327053e 0xa7e0f281e30ad2 0x19864508013154d)) (q (w 0x1dca331c9a912f1 0x1dc2553c87109a6 0xf6a586c86109a6 0x25e4577866b115a) (w 0x174433383a7140a 0x273c5418abf0d86 0xf6e2b48391133e 0x86c23b894512f1))) (q (q (w 0x199c36283bf074e 0xf6a4a2c3910ad2 0x29f433883bb0802 0x267c19383650cca) (w 0x24c21b2c5690722 0x7fc12c821b140e 0x19ac3238623115a 0xef42008aa30ce2)) (q (w 0x86e2b48391133e 0x11fc20286ab09c1 0x28144bc89451352 0xf6e3338391074e) (w 0x86c55182551309 0x34c36283db0802 0x7f210dca3d01b6 0x174c2fa81d51292)))))) (q (q (q (q (q (w 0x34c06d821b0d86 0x267c2e08365147a 0x2b5a10dc5690722 0xbbc56a41f183e2) (w 0x7c410083690396 0x22b435584e108ea 0x19ac4d486570c46 0xef42008aa30ce2)) (q (w 0x7c61c885690b82 0x95623f840509c1 0x9541df892f151d 0x19ac4d488e70d56) (w 0x1b140f883a712f2 0x2afc361809d0cce 0x15a41c8899f022e 0x7c610d829f03ca))) (q (q (w 0x205c10dc5c310b9 0x45214fc05d04ab 0xef60ff83659376 0x26021edc5c310d9) (w 0x23ac5828665845e 0x1ed444c88a314e2 0x28b43ad85c1114a 0x170c448880d0722)) (q (w 0x11441ed46ab8b76 0x1b1622888188d87 0x27448746c38d86 0x16f44b38827022e) (w 0x28b41dd87470ce2 0x20943fc89550812 0xa7c12a86c30d56 0x145c23a85d68d57)))) (q (q (q (w 0x1b0e2be88eb0b2a 0x19ac0f884df1545 0x145c23a85d70be2 0x15f418f88eb0b2a) (w 0x17042dd88a3114a 0xe442b48a2d0eb6 0x211444b845110da 0x1b0a0f8c5c31122)) (q (w 0x16f44148827135a 0x10241dd866b0b6e 0x209440c89550ad2 0xa7c22881f1103e) (w 0x21b20f8c6ab04aa 0x2ac549429f88a2 0x286c126830289bf 0x9460cf899b04a2))) (q (q (w 0x17c447388ad1495 0x18c40e5809d022e 0xada355c5691302 0x16a4450490f95e6) (w 0x70c14949318a2a 0x14444984945838e 0x26160a780cc9263 0x9dc1a38a750a61)) (q (w 0x26b643087ff1337 0x2816400899b10e1 0x11d424088d9101d 0x2034508866b1472) (w 0x14b42d74a078d56 0x284618783030682 0xc443554a4b940e 0x1cfa53ac8110ebe))))) (q (q (q (q (w 0x29d45038a4b0622 0x292e02e8391145a 0x292c403899b1129 0x137a4cdc9ad140a) (w 0xdbc4bf83250906 0x84c5128a730352 0x137e527825113ea 0x29544bfc5bd10bd)) (q (w 0x120457449ad90ba 0x2ac4b849f588ea 0x23ec0e582010342 0x27d4549809d0536) (w 0x35c08a85f51292 0xc941a0834d0ee2 0x15a450884df135a 0x215c3cd885110c2))) (q (q (w 0x25c622889311336 0x14b42ad85f90429 0x28442d785ad06de 0x23642de886e935b) (w 0x292e4368a0588ea 0x12c625884b915d9 0xeec1c78a4b09c2 0x7944d486a9130e)) (q (w 0x45451e85f50be6 0xc941a6877301ae 0x10245088213135a 0x219c434882f10e2) (w 0x174498886d0f3e 0x228c57c8a168973 0x11d424088d90efe 0x3441cf844e942f)))) (q (q (q (w 0xa5408a83b70abe 0x28e404e85f10cd6 0x12c2525c3911456 0xeec1dc84e1071a) (w 0x17cc0f289a90d52 0x35c08a8a3d0bea 0x20ec44887790812 0xd3450b8a4b111a)) (q (w 0x84c4a289ad064a 0x266c4b884b900ba 0x12c60f884511262 0x1c0e180cd052d) (w 0xc445088011038e 0x24c422881050962 0x14bc45344b183e2 0x28e408b8481013a))) (q (q (w 0x19ac1888967115a 0x28b41dd875f0ce2 0x225441684090ad2 0x17425c84b1114a) (w 0x1144498899b12e2 0x16dc43644b183e2 0x228a4b8c4510973 0x26b62db899b8b66)) (q (w 0x292c508c5b71121 0x1744d68a5f08ea 0x2244580875a935b 0x26b418885b71497) (w 0x12c44cc805d12e2 0x29ec47544b183e2 0x217c5748a250352 0x138420785bd0e06))))))) (q (q (q (q (q (q (w 0x27d408a85f30d52 0x216c3cd84dd09be 0x215c428856910c2 0x137c189897e89bf) (w 0x133453787ff01ae 0x12b442e8861161a 0x1aa450284e089bf 0x200406b81150be6)) (q (w 0x2a9c438840914de 0x17c22f9c4ad10da 0x35c50b81151472 0x134c1888a070efa) (w 0x22444528a4b0722 0x35c40746a980ba 0x45423a8a5f1596 0x19c433589671472))) (q (q (w 0x1741c88aa30d56 0x23641f48ade8d57 0x224c26684d111d6 0x1aae355888f112a) (w 0x2b0c18983531459 0x1aa420485bd0d56 0x113426f805d0be6 0x29242c944df88a2)) (q (w 0x1a9c27045f38ab6 0x11d42058a390d53 0xc440d48a5f0e1a 0x292c451839113a6) (w 0x16cc44888990f6a 0x266402e89710b6e 0x7c425884ad09be 0x120428c85d683e3)))) (q (q (q (w 0x15a436144b18ad2 0x137c2db882889bf 0x19ac2588827063e 0xe4441284091546) (w 0x26d440f88171032 0x1c0a258c451031e 0x1e6c42d877104a2 0x1dcc12887048d57)) (q (w 0x1bca361c79f10d6 0x1d8c3c0873b144e 0x228412849718ef6 0x2512420c8410e22) (w 0x25c24d6c73f0622 0x16dc3be48419082 0x6140bd818d1082 0x944386497182de))) (q (q (w 0x25c42db89f59132 0x63425889ad1082 0x7c40b7818502f6 0x4c00786ce83e3) (w 0x22f415244b19132 0x253e4a782949083 0x170c4b8c5c11145 0x28144ae8826940b)) (q (w 0x281e54e88ea92bb 0x50a50bc5c310f5 0x29c458346038c06 0x7c450b881a944f) (w 0x289c33285929497 0x1c1a332c57d14e2 0x7c44ab4a2784a2 0x634513877494eb))))) (q (q (q (q (w 0x16dc43f4a2782f6 0x29d443e866514f7 0x7c443d87a310f2 0x1e8c43c8a2694fb) (w 0x218c2b48a92944f 0xd3404e843b0eea 0x8bc1b7829b064a 0x23ac50383fd063a)) (q (w 0xc4c23a88750afa 0xc4c5138a5f14f6 0x29f44018a7510fa 0x289e0f88a4b10f6) (w 0x13ca49cc0ab1271 0x292e2b1838f0a3a 0xe0a53ac64d105d 0x13c1d34a7d87ce))) (q (q (w 0x10ba541c3bb0766 0x592547c6bd1226 0x20aa54ec0d70656 0x2a9e1be837b0766) (w 0x1f4255fc5bd0fad 0x1a44473842f0722 0x2b5e20c8acb9156 0xad2574c8fb0681)) (q (w 0x9dc2c0860706be 0x13042b7814095db 0x24a61a3892895df 0xb8e2a4854f05c5) (w 0x1b8c21b854b0b1d 0x13cc35e89111226 0x1b8e01781dc886f 0x196e2e2865b0735)))) (q (q (q (w 0x2bce14b89a503b9 0x2be618c81a506e1 0x2be4580c34713d9 0x1f6a57cc45b0f9e) (w 0x13842db816f1252 0x22a2586c7850faa 0x27da587cac50232 0x1a9c58684ad14aa)) (q (w 0x2c3c3df895311ce 0x120c22a87cd0832 0x1d0458084590f96 0x1f3c3e4840915f2) (w 0x16f43ec4af988b6 0x116c3e78af91603 0x20f421c4af98fae 0x12dc3b2819b069a))) (q (q (w 0x116c3e787850f9a 0x27da41ec455095a 0x116c3e7883d08aa 0x140358082907b) (w 0x135c09d83c107ee 0x1c40b6816b08e2 0x1f62038c2630692 0x1f3c189816b957e)) (q (w 0x213c3ec44d788b6 0x213e3c287d5157e 0x1be4205818709c1 0x394353876500e2) (w 0x254c46b88e701a2 0xc643a084830166 0x1f6418b8685060e 0x15b442787db0b66)))))) (q (q (q (q (q (w 0x1f343e585730832 0x135c3df845508b2 0x116c3e787850faa 0x20f457c87c10f92) (w 0x120c05988d680e3 0x1f343e580e50ada 0x116c3e7845508b2 0x1d0441e8af90f82)) (q (w 0x135e0cd8765034a 0x1f343e580e51155 0x1f32427c45508b2 0x213a4fbc57308aa) (w 0x121427086a5116e 0x135c3df83130fb2 0x1d0437c87650816 0x5bc0d281ad0336))) (q (q (w 0x1f2422d87cf00e2 0x2be43e089f7107a 0x213e1a6837080e3 0x2b5c07287650336) (w 0x11643e687cb0aca 0x14ba56bc9f708aa 0xe4408e842f1212 0x10643e889d30ad2)) (q (w 0x115422c87cd0f96 0x1e143ea8ad70fb2 0x20f457c87c10f92 0x16c43ec4ad780e2) (w 0x1d940cd89d30fae 0x1a0c45b88ab01ca 0x1f542b48391085e 0x1f5a586c4190f0a)))) (q (q (q (w 0x22dc4554b0f8b6e 0x1f2c58687d09623 0x20f422a84590f9a 0x1f6c57c87c113ee) (w 0x29f256bc7c915ae 0x165c017c43d005e 0xa6c14a855b0abe 0x165e14187cb018a)) (q (w 0x156c24185250e81 0x165e23a85950b2e 0xdc41bb82790a45 0x3140d2829b052a) (w 0x1f6424284810e82 0x1f541418ad70b2e 0x316038845b0f9e 0x165e22d8abf0f9d))) (q (q (w 0x8a43eb88eb13d9 0x29f63ea8785042a 0xcfc3b280e51595 0x90c47c847514fa) (w 0x165c3ec837106ee 0x1f343e584190ada 0x1efc26b845508b2 0x20f44fb8071018a)) (q (w 0x1e143ea8af90f82 0x1c63e4845b0f9e 0x1f3c062c5c30fad 0x1c603887c308b6) (w 0x25b219fc07d13a9 0xd6c2d644d78ad2 0x20f629685aa8b2f 0x3f2124c24d0491))))) (q (q (q (q (w 0x7d4454496d8636 0x3d452d41f584ee 0x15f4538859493ef 0xd1c28089d494e3) (w 0x2040d94a7d8a62 0xc5c18c869300d6 0xf14236841511aa 0x290426c8041007a)) (q (w 0xf60b4844d01fa 0xf4020c5010571 0x29541fc8a7d04fe 0xd1c0b589d51252) (w 0x137403887850faa 0x9a201ec0c50f86 0xdbc122822914e6 0x5ae3c287d513aa))) (q (q (w 0xc012841500e9 0x12a40d980cd0796 0xa6c4e9843b029e 0xd04117831d0466) (w 0x9ec0b5834b069a 0x1c43c287d504f2 0xa4a012c8d90626 0x23ac5038025147e)) (q (w 0x16f43ec857d0626 0x2802012c4dd0fae 0x943df40758722 0x1c6c01e87c10582) (w 0x9606287c300e2 0x7ac29686b70a61 0xc6425288d4807b 0x23c022867a82d7)))) (q (q (q (w 0xdba13fc2b50566 0x29cc1bb44158452 0x2c3c3ed46938352 0x15bc46b4025804a) (w 0x16bc1228a528d6f 0x25ac0ca834d06e2 0x16b4124895e9403 0x18c2124c07d0b5e)) (q (w 0x9fe13b894f04fe 0x1f3a53ec0591485 0x1f5a55fc02508ae 0x29bc3e04acb8b62) (w 0x16408780d101be 0x283c37c87c90302 0x1a344b38acb0fb6 0x2ac2b284190866))) (q (q (w 0x1f3455f87cb0916 0xc4c3a087d908a6 0x1c6c3c287d50622 0x2b5e01287cf00e2) (w 0xdbc27282450b5d 0x257a57cc34b06e2 0x14da2fcc55b0bf2 0x239c36688cd0b12)) (q (w 0x103408785f10bea 0x1f5c06f8177013a 0x149c3e0876511f6 0xd1c1a6834106da) (w 0x1642b285ad0b52 0x283c37c80710e36 0x2be42fc82530faa 0x1e1456b80250f9e)))))))) (q (q (q (q (q (q (q (w 0x17e658885ee86db 0x5dc3e0810f0ae6 0x1d941a3809d01b2 0x1394265837115d2) (w 0x1c6c02c8ad7095a 0x1f5450786f900e2 0x2be601287cf0f0a 0x1d0406f80ab0085)) (q (w 0xd1c0b781ab0f82 0x943e7836f06ee 0xdb2021c0710e36 0x1be402c804315f2) (w 0x2b5c3c287d5141e 0x943e780710e36 0x1f642be8a328087 0x1f343e487d50086))) (q (q (w 0x943e78ad708a6 0x10c22b87ca8087 0xdda021c0250f9e 0x82c18e83610346) (w 0x2ac0874361840e 0x6ac37c874100b2 0x1c438d816f0362 0x274c087c0250f9e)) (q (w 0x1304455869912ce 0x1f541b083490eca 0x15bc3e48ad70f0a 0x37c14e80430fb6) (w 0x943e784530f9a 0x2c421b0c0710e36 0x43c3b285ef0982 0x15bc01287cf0346)))) (q (q (q (w 0xdb656587da821f 0xe4449f4a0f8086 0x1f6249fc40d0fa2 0x43c1b88361141e) (w 0x2b5c038871b01be 0x1f3c22987cd0f92 0xd8602187db004a 0x148c06c810f06ed)) (q (w 0x9fc1a2833d0eca 0x1f241b087c11302 0x1c6c3ea84530f9a 0x2b5c01287cf00e2) (w 0x1a3a021c0430fb6 0x16542cc8581045e 0xcf4291427f9302 0x2afc02187ca86c3))) (q (q (w 0xd861b089808087 0x43c23a88f906ed 0x1f243e680d90d6e 0x1e143ea868508a6) (w 0x115c3e580b10ada 0x1f6c1a180250f9e 0x1f041a28765068e 0x1c6c02187bf0582)) (q (w 0xd1c1b6410f80e2 0x10c3df82c10f82 0x1f621b6c0710e36 0x1f32087c36d021e) (w 0xd143b284c108a6 0xb043e083470fb6 0x1c438d80430f7e 0x43e08780250f9e))))) (q (q (q (q (w 0x1d021b6c42b0869 0xa142c7848b148a 0x13cc27d803d0a92 0x16c448886e50fb6) (w 0x146421a86891226 0x15b43c287d50722 0x10643e4810f0162 0x115c3e584530f9a)) (q (w 0x1f0401287cf0fae 0x1c6c02187bf0582 0x23d2087c7d100e2 0x16449f42858362) (w 0x1f5c20c82850df2 0x1f6422987c90f9a 0x1f2c2b680b1021e 0x1efc16087c108ae))) (q (q (w 0x1c6c3c287d50086 0x9601287cf00e2 0x1f6433285b90fb5 0x1f5c3c287d50b7e) (w 0x1f0c4e882cb0f7e 0x96038871b004a 0x10ca021c3910861 0xa8a038c46108ca)) (q (w 0x111a087c1bd037e 0xb9c291446581be 0x17d2347c37706e2 0x35c0bd81150cc6) (w 0xdec1be81310eda 0x17422988370ff6 0x4c622a87231056 0x1d24331c1851459)))) (q (q (q (w 0x1c8c417805d0262 0x1154228882b106e 0x442098c37b08a6 0x61424188f5943e) (w 0x1154391493f8156 0x1fec09882c7141f 0x159432641318f8a 0x1743e2464d8902)) (q (w 0x28b60548110943f 0x2916162818f0221 0x287c1bd837d076d 0xdfc23286951352) (w 0x20cc415857306fa 0x2ac2418430943f 0xecc2048844957f 0x2b2e4d4837b06fa))) (q (q (w 0x1db256bc82b0d2a 0x24f4072884d0b2e 0x85456b8597888e 0x16442ca823105c2) (w 0xdfc41f879506fa 0x15cc237847108e6 0xdfc1be859688df 0x1a2432644718ae6)) (q (w 0x11ce22c8acb105e 0x1c8c23788491056 0x1fec0988833143e 0x287c391845b106e) (w 0x1192098c7fb0262 0x165e2b9837f06fa 0x5b2326c9010515 0x1a62127c5af049e)))))) (q (q (q (q (q (w 0xdfc1be844b1566 0x2ace26485ae8897 0x4da57cc0b30515 0x1662586c1a50336) (w 0x4bc3a44b118632 0x2c5618c85949627 0x247a347c68f0535 0x1e5c34c4b178afa)) (q (w 0x2c4e589876c8f2f 0xd6c58cc52d13a9 0xb84186813d1637 0x20fc3ca84a50b2a) (w 0x13540044b1d8afa 0x83c17082b1140e 0x1e5409d81370416 0x2c7409bc57d107e))) (q (q (w 0x16ec4264b1d86f2 0x112a58ecb1d163f 0x20da225c0e5096e 0x275a58ec457163a) (w 0x10bc4198683116e 0xdec1bf837d08aa 0xe041bd894293af 0x1a24488883b1287)) (q (w 0x15b41bd837f085e 0x2c8e2e188449643 0x15c44264b259026 0xdfc2ba857d0da2) (w 0xbbc2ca8b278702 0x1a34341898b0a52 0xdec1bf80b1086a 0x13f2594c56d04da)))) (q (q (q (w 0x10d2595c57d06b6 0x2c4294863b1226 0x2cb62b6837b06fe 0x1f84596845b0e45) (w 0xbbc170813b063e 0x2745328298965b 0x150413684350fc2 0x1a4432388e7054a)) (q (w 0x20cc06f85970d32 0x116c39182c508a6 0x15c4196813d032e 0x23542ca884d0b02) (w 0x2cb41bd837f093e 0x60c05588f48ae3 0x20cc39180df058a 0x29961bd845308b6))) (q (q (w 0x4dc42685b91089 0x20bc59288370ae2 0xde409887fb163a 0x14ac2d441379026) (w 0x16ec42684d50ae3 0x20fc47b84a70012 0x204c2ad891f106e 0xa04175813d0276)) (q (w 0x4de1bc8131026e 0x23c406381490d1d 0xa0618c855b0502 0x12944178b210f89) (w 0x90c47c4b1d88ea 0x4f40ca896b06e2 0x1e5458e85950b02 0x10d24b5c319107e))))) (q (q (q (q (w 0x15b40588b270d06 0x2c76136837b06fe 0xa044a7896b0fc1 0xde4098883f0632) (w 0x262c35f4281826e 0x13e4590c28d12d7 0x15ac1c0837b03a6 0x164c28b87c51076)) (q (w 0x2316462811089f3 0x9b416080a909f1 0x1c8c586837089f3 0xb9c4a787e109f2) (w 0x4ec17582e105da 0xde409b82810e92 0x22c209bc1310ff6 0x20cc16080a9118a))) (q (q (w 0xdf414a84510fc2 0x116439180d702ea 0x23d2140c499106e 0xa543f042eb86f6) (w 0x5c417582c109f3 0xdc2175c0ab01ae 0x12a41758723035e 0x1db43a48281105e)) (q (w 0x24417381350266 0x4ce1f484750132 0xdc41bb82431235 0x4e209ac83f0f2a) (w 0xa0609a81a50336 0x12a422889bf1065 0x1d2409c80a90346 0x1f840b781490582)))) (q (q (q (w 0xdfc1be8295026a 0x4cc140872307d2 0x26404885950b26 0x134458f88368267) (w 0x114c1d44135898a 0x41409a844f08a2 0x4c04a809b1026 0x164a04dca0f107e)) (q (w 0x26c09ac59507d2 0x52615e84f88137 0x21343b684d50b59 0xa06192832d0656) (w 0x5fe0bf81891625 0x13e2175c5730895 0xcb632382a504da 0xa5441789530fc1))) (q (q (w 0xcb406f872308b2 0xdfc34c869111ce 0xcb63a488370ae6 0x1c8c22c84a90b29) (w 0x1db4097832d08ca 0xdf441b817f05d6 0x5242b9812306fe 0x26409a80130502)) (q (w 0x1d2209ac83f0122 0x20bc23a849f14ca 0x20cc09a84570b2a 0x26e09988130136) (w 0x115c39189c1105d 0xa2a099c37d08b6 0x20aa09ac6d10c66 0x2b5c49e41499596))))))) (q (q (q (q (w 0x20ba140c37f06fa 0x116c3918457163a 0x15f44268281106e 0x1c8a140c2950fc2) (w 0x114422a882f163a 0xa543f082811066 0xa9204cc0910132 0x114441742818582)) (q (w 0xea622c882e865b 0x18a04cc0990135 0x66c1ba812114e6 0xc6418b81390692) (w 0x18e170883f0f2a 0x116c04dcb23106d 0x2cc479828a8273 0xb861bd837f0ada))) (q (q (w 0x80209cc1391025 0x1154419444b8c36 0x140318138898b 0x18e04c80950122) (w 0xc7c0a58b290fc1 0x120c301868c8123 0x2443a480ab157e 0x114441b882f02fe)) (q (w 0xbbc091837b08a6 0xc7c4e087488123 0x1a644c585290fc2 0xb14177837d0b2e) (w 0x1d24099809a812b 0xbac41b409b858a 0x1db4195817908ae 0x254417809b025e)))) (q (q (q (w 0x24609180911066 0xdfc1be81851379 0x1a4204ac0df0ae6 0x20bc2cb856d123a) (w 0xdec04a883708ae 0xb8204ac0a90582 0x114c41b832d0906 0x9b416080951066)) (q (w 0xc6418987490fc2 0x18c39180911026 0x1fec09b809905de 0x16f442240638262) (w 0x2460318849106e 0x16b204ac52b0b5d 0x211204cc2ed05ce 0x16fc422409b956a))) (w 0x158c55a41239092 0x12f9076 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(18,466984),(19,99517748904073),(23,8744747599968431546516),(30,1148524020603740335),(31,15099961385),(32,131404391702678),(33,12544240884268099248148),(35,9408970012502665863330),(36,1134986279256465449),(49,1139510771685834819),(50,954848893111279751),(52,954842291477291049),(55,673463561658670725436381659143),(56,12544308439912179998740),(57,131401304367238),(58,102762421323924269040902169),(62,9408893424920318804130),(63,7047444454062500708488),(69,102762974726246477106176019),(70,129660319644891343849947155),(72,1008906382492090435),(74,140202632405182),(75,1148548761762971814),(76,140202632241307),(77,195729982128195),(98,6510092328),(101,76170185763930494244798588),(103,1544774809060671496),(120,140200014921903),(127,1076466426565623952),(129,963870386419851397),(135,11437512784544570728483),(145,16911982657),(151,1603420014198530115),(154,20273120547284908781218140492195577876),(160,160630060596891669320068071977207424327702),(164,28522061891),(168,309515538334606165947242061853),(179,2352969988615760482746069625782280),(181,1148557007496159389),(201,7084274891259944075280),(208,79169669439529),(211,725165861937872926),(236,10773348923201055662084),(237,70729281714923758312226973),(238,11544076420),(239,12080947332),(243,1324083581899038726),(244,1324087980348203014),(247,100067236438150),(248,64986440962537447611506713),(250,104465887043719),(251,100617461858341),(253,2150183033198643116711202311913476),(258,14794766160564486242338),(265,12617998517),(269,6510149697),(275,70729281737445604739776657),(277,103065538357668497993728060),(278,1351821),(285,767558489734897463724165423142),(288,869299193432563872),(292,77077655076558840494653602),(295,77077212210581484134981782),(296,8633945520740827914385),(298,12885696584),(304,2271892338242268744948661323317264),(319,626468390156264044685287506070),(320,767558489956258394258014412822),(322,76473192180267822683013265),(323,11363464596172608667668),(328,3514653),(335,14429323348),(336,11437260579666835849238),(340,100062068219958),(343,9297978755151536250903),(344,77077655076553892289593503),(365,1270082716897075218),(369,2535588435190223010516664742019092),(370,9334921795541790883988),(372,2352987320683521356116354364768264),(385,8633945525140149616802),(388,8633927506343123763357),(390,9335106447525364908189),(397,100617260753055),(398,139100369068205),(407,5608458778881888428056),(413,2555846072693576652367855465283614),(415,77078356124919273377595554),(416,9408893426020367302818),(420,8633945526239057166495),(424,1148557005482770607),(425,138546787295301),(432,70729281750959153810415793),(434,10957618198956470353928),(438,287234733838021521151873286164),(444,80273342496835),(449,13691822212),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(461,11953940561512800755716),(462,16913375436),(466,1468216364308684806),(467,1468220762757849094),(468,10268344387),(470,117661570228358),(474,1148555356886458546),(478,138663793022602134762685644808),(479,15053020595190753755202),(481,923326993851793540),(484,932334193106534532),(487,986377388634980484),(489,119860593524899),(491,126034796794364337683308621),(493,116554742792257),(510,15906472108),(522,1067459227311112365),(533,12581201935207095877700),(536,1531274456545656852),(539,20771540461078911586454788309500002324),(540,1148524019664019609),(545,1540282755446259734),(548,232759024105024499357919133704),(549,15347943297296510517256),(562,103367511400510442147602457),(564,58035007098547253566505014),(565,124826092304153396034289690),(567,76472638462640854479167543),(568,846826552926068574348403826743),(569,689119468974579779),(600,981897982155718768),(604,116556756164692),(610,10268360771),(619,12544240884268099321929),(623,126039925673816749930881092),(630,224307083763778),(638,1148555359033999519),(644,1648379043718479918),(655,13429788193594314162220),(656,2515288693821595319438654726225964),(657,1053947328648847525),(658,869294245831483545),(660,11363577188362450542617),(663,881489779466072385642467991620),(664,1148524020133937318),(682,129359564235807841105625138),(696,140204511576271),(715,1540278905813262361),(738,14351864145614343290884),(739,79171548487721),(740,14499438098204019703812),(741,14647012050793696116740),(742,15347943288499343622152),(743,124824616366432827151122451),(744,14942159955973048942596),(745,15089733908562725355524),(746,13134604257418382303300),(747,126034796825894483347021892),(748,2150158270771006118241827568320546),(749,15643370450944615137350),(750,124825944559043676800860182),(753,3481873),(754,126033542186047456325828627),(755,12433582936723997425730),(756,14499618255385133416482),(758,3186967),(761,1139532214377537701),(763,3514649),(764,10367601645863683399702),(767,3318043),(768,103366241001619),(770,3383583),(771,100617462079638),(772,3514655),(773,3547423),(774,231981141728482844655400983932343267865469223761395716),(775,3252517),(778,3252519),(782,3449129),(783,102765336017575406524071956),(785,3547433),(786,14352044320389790793794),(787,14499618272979467206722),(788,14610298719827390726178),(789,14794766178158820032578),(790,14905446625006743552034),(791,15089914065743839068194),(792,103366375415956),(794,2531609),(795,3121461),(798,115154169269907702400974868),(799,2548009),(803,3547447),(806,103065206037019005284663316),(811,3547457),(812,3252551),(813,2028429149014349121198275170451460),(814,11363577185613537116185),(815,3285317),(816,1144034165945630846),(817,29319587378422851043532808),(818,9408979016952738914466),(822,13134969053386245947428),(823,138001327235220),(825,80273342496803),(826,126035018231867610875183154),(827,14610298737421724516418),(828,80273342496875),(829,80273342496808),(830,80273342496868),(831,1148557008100057247),(834,9335106449725394895010),(835,9371765743541136334889),(837,12544348966810663952413),(839,70729281737444505093890196),(841,70729281737447254007193745),(843,3514711),(845,80273342496840),(849,954843394345042004),(852,15348127970173423058976),(853,869294238716903440),(854,3514721),(855,864771401797632064),(857,1134987379439861884),(859,314471832295657678928018063380),(860,180756172468212224497425784852),(861,104465887019183),(865,7822288781492372094992),(866,118210385576000),(867,1143994578694602878),(869,477901076967092444546320302204),(870,3481969),(871,80273342496880),(872,124826092412252981700476978),(873,963850593599782998),(874,819735405523927094),(875,684627416702812184),(876,9371810781190369296534),(877,1008886589873487968),(878,810728206269186100),(879,657604719426961424),(880,89463204128345290686382105),(881,13221855397),(884,3383679),(885,1053946778691666070),(891,279804976653788186214161260582),(896,7221300425027028185613078895075348),(914,107598678076771386821877801),(933,126034243243405744561102889),(951,711649014467035166),(969,767558490878640635589368889375),(971,103669742742809814099181590),(984,1139548160584810669),(995,139104999932108),(1009,77077654900915705845399702),(1022,77078356052838589796892830),(1034,65969876167093161302309371872576454660),(1046,139646433140805),(1048,819741998432395327),(1050,1022563257384520706310814203923),(1052,287228385649131817761157406740),(1054,140204511314095),(1056,124825944586065824656539670),(1057,869298644079460476),(1059,11400641844085592465444),(1061,1148524019664150688),(1063,1148524020469334175),(1108,104465887043734),(1109,12618104422856248696854),(1110,3416421),(1111,29319661174406345270697992),(1113,89464680070542517336350758),(1114,13134536697924198768681),(1115,3383639),(1116,1544778657552711688),(1117,1481735960290443286),(1118,3383607),(1119,2547993),(1120,2393477854722759352341153754300436),(1121,84628017358724685541613588),(1123,1540282755446104086),(1124,93694961032856553415680031),(1125,140204713017564),(1126,12544308438262644121620),(1127,762606125262424593148619759641),(1128,10268442696),(1129,6443040792),(1130,140204712886460),(1131,292188911588520833979833827348),(1132,1148557007965921461),(1133,12654988898856275050516),(1134,1148555358832697503),(1135,819754094939283497),(1136,2548021),(1137,13134604253568883523620),(1138,1148518522240098454),(1139,3416405),(1140,126034796591680911625715732),(1141,140204713017532),(1142,7121168378863580069916),(1143,93694961046367352297668639),(1144,1139548159443738805),(1146,227806659411186194648897077268),(1147,1139548159443640477),(1148,76473192157747075364536482),(1149,869294245495963796),(1150,3416373),(1151,84931318742799567664070676),(1152,2793781),(1153,2352969988615760595349256127414292),(1154,10268360776),(1155,1535771458297954312),(1156,2924885),(1157,140204511314087),(1158,287232618107098182663197196308),(1159,732915818180908952998807633928),(1160,3481957),(1161,3514709),(1162,210474592166826171374978236436),(1163,6641553030194527731764),(1164,139102986403949),(1166,1032477054749028743806328414228),(1167,1139548159779184797),(1168,703187724824897537175839735820),(1169,10939973686),(1170,1139516820409262233),(1171,2531625),(1172,77078356106882334879662240),(1173,140204713033950),(1174,5608458756888971116553),(1175,2150145892881844370974053398265860),(1176,15772401790),(1177,9335106447525834768546),(1178,959382182505381981),(1179,76473191982098992644391046),(1180,12544348966810663755801),(1181,100617461989524),(1182,12618144956902162448454),(1183,29319587378422851043532822),(1184,93696104730989123407880230),(1185,13134604253567809658921),(1186,12617949347),(1187,70728912771027388083650708),(1188,3481897),(1189,103669742715787666243502102),(1190,89464237146016167670128678),(1192,1139511323186667653),(1193,12544222866021097578525),(1194,105558821085248),(1195,117656133574742),(1196,12617996332616766767159),(1197,98964435902516),(1198,16913006689),(1199,1148555905367113890),(1200,3514697),(1201,2695465),(1202,139646366253153),(1203,3547417),(1204,15975132587005468377096),(1205,2924853),(1206,529893651738219230689976533126),(1207,810733700538114069),(1208,138545982087233),(1209,106115489980583),(1210,8389501000),(1211,84626873593025476285349905),(1212,12101392913613734617113),(1213,98961751318580),(1214,100061262946358),(1215,138546049196104),(1216,103366375415972),(1217,129204898652212),(1218,66800973678358627643179140),(1219,99136086609449551411879961),(1220,58035006949893827085934615),(1221,3547445),(1222,5704818693),(1223,12101573072442572193860),(1224,12101519022650443767878),(1225,139646433239105),(1226,11400340056725499576328),(1227,2924873),(1228,8523620424),(1229,138546988843105),(1230,702608275946020885),(1231,35062575317402699134427144),(1232,103366375415941),(1233,90719910961286),(1234,99517749108884),(1235,93090424309049696622772249),(1236,3481929),(1237,2695449),(1238,106115020120092),(1239,12138480064792407605268),(1240,554659404806624820135881441416),(1241,79169736351753),(1242,864776896871931929),(1243,2793753),(1244,10367592633716290650132),(1245,2433305),(1249,215426352397754669868924583958),(1250,130869356172006858332340249),(1251,2352987320683521464206593913700372),(1252,12544240880419607183380),(1253,11363577186163292921881),(1254,846776246755106969),(1255,84626873656080819340648455),(1256,105565330546713),(1257,9335106449724857925792),(1258,140204713033918),(1259,46246098595725177422258243),(1260,6715326459403781218327),(1261,98964570120244),(1262,117656267792470),(1263,105561639886912),(1264,8744621485983115149468),(1265,84931318724783519685705748),(1266,2352898179328105678217057820377096),(1267,702623118077927445),(1268,954868681702907988),(1269,963875880957648982),(1270,139645560823848),(1271,89464237146016167200342024),(1272,84931429423264009921380372),(1273,12138209819673881657352),(1274,7121258453055554060304),(1275,100617260621959),(1276,98962556592180),(1277,8117414168678689382548),(1278,139646433468513),(1279,1008911878036791392),(1280,77077655076564336978944157),(1281,123153691705409),(1282,16912228417),(1283,1148557009979285692),(1284,13134604257418382041124),(1285,12101573072442572177416),(1286,12544650707985697865748),(1288,8523645025),(1289,869294244891959444),(1290,37388837730186298704814355421993255044),(1291,117654254436417),(1292,963859941059395735),(1293,70729281746451704482889873),(1294,6715317451105014849557),(1295,117652240916505),(1296,12544348967910376710169),(1297,7822122132367738052740),(1298,77077654945957199006138513),(1299,6678158251129471049753),(1300,841875698208940199251429441604),(1301,227806659411186194648897060872),(1302,84626873647068672082255894),(1303,123707943731264),(1304,70729281741949205642272930),(1305,9335178529861837267132),(1306,9408915966558156980386),(1307,864726315578892297),(1308,126037453485803870320500804),(1309,1148548760152293542),(1310,153521491862174761383691993096),(1311,15906472101),(1312,963857191877664901),(1313,12101573059248096681992),(1314,84628386334138555909193748),(1315,123707138424884),(1316,15906611365),(1317,13134644785966536564809),(1318,12101424440460393652241),(1319,79167588868105),(1320,869295345343258784),(1321,8633945525139679756445),(1322,140204712902846),(1323,76776124449311196661997694),(1324,123707943714880),(1325,100617260548231),(1326,1143993478645424169),(1327,139102986404021),(1328,819742001116930071),(1329,77077654900917355112841366),(1331,160630060596891669320068085504498980855830),(1332,628944269201794618008427217044),(1333,1139531664621674661),(1334,684626311486185496),(1335,1148524020133961878),(1336,77078356106897178286792866),(1337,8633945523490613641361),(1338,1531340429323894851),(1339,119988322814686348131360772),(1340,84626873552491430371459077),(1341,1144031960680374358),(1342,12101573059248096747537),(1343,1333096279248805923),(1344,7121280982050014674960),(1345,812187196398708364145649549337),(1346,93696104730989123407626259),(1347,93696104730989123407650835),(1348,869295345343127702),(1349,968380035039117471),(1350,968380035039142047),(1351,13171497736768634634308),(1352,869299739899117598),(1353,19275672131033363205785930835484155924),(1354,139102986404027),(1355,1148557008100139167),(1356,1148557007630377119),(1357,140204713033823),(1358,708130114626322906183918362638),(1359,107598678076771388835078185),(1360,981897982156210240),(1361,99135643833552435346219033),(1362,767558489734897463723628347399),(1363,22012362819),(1364,9408708775685859303581),(1365,195720855257123),(1366,84627500849882925092773910),(1367,869283249304879120),(1368,767558489956262898957153460249),(1369,1148548761964372158),(1370,1603420013594550339),(1371,307042983687519092713074475052),(1372,1603345246199783460),(1373,1333096278778994696),(1374,126035128903316607137914957),(1375,12544222866020157857817),(1376,462803294968600701273789431991982708801540),(1377,869298644079050780),(1378,1139516820879220884),(1379,1148557007630295199),(1380,93696104897625608222597142),(1381,233652731060291),(1382,89463204128341442194341913),(1383,1139516820879220900),(1384,1148524020469522608),(1385,139102986404019),(1386,9335043396581295685780),(1388,139104999932013),(1389,12101501004952929615880),(1390,84627500849882925092773908),(1391,1053962173398220900),(1392,89464237146013418421166085),(1393,138663793022593127563430887432),(1394,65893578449967793822720146),(1395,13134824938198639878212),(1396,631420149317294895502663614612),(1397,9335106443127318479010),(1398,628950013776194121692167258262),(1399,21103543171882767503887609989498642454),(1400,981902380337037398),(1401,99517748904068),(1402,12544308438262912557124),(1403,15975132587005468393480),(1404,762606126184779812882075762717),(1405,1265555480655724552),(1406,1967574491353752809556903534403592),(1407,15827743316089871400992),(1408,138546049196072),(1409,15827558634415791980552),(1410,1139511323186790557),(1411,103366375415980),(1412,100617461145637),(1413,138661677291728337520117841928),(1415,8523620392),(1416,1139540462862344349),(1418,1139548159443738781),(1419,1148557008301367453),(1420,140204712640687),(1421,140204712517791),(1424,107900909297461474005123092),(1429,1148557008301318303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562888,get4 s1562888 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562888 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13aa098c45b0121 0x2c446d41338356 0x115c419882f0b2e 0x4de1bd837f08a6) (w 0x119434888ad0135 0x250c0e98b208137 0xdfc1be809a8273 0x20cc2b988490ac6)) (q (w 0x4c4391883b08a6 0x18e3fd80630122 0x20dc39182c703e1 0x24621f845308aa) (w 0xb1c13680b10271 0x115404887230fc2 0x1f14048c83b0ad2 0x26e228882f0ff6))) (q (q (w 0x4c61bd837d131d 0x2462288091105d 0xdf44158acb0bb5 0x1c8a09cc57306fe) (w 0x16cc41b845b026e 0x274579414b8aca 0x239c33a843504d6 0x116c39185970d22)) (q (w 0x15cc1c0837b06fe 0x52c3f085650aee 0x117424089d68297 0x20cc2b2814b106e) (w 0x12d409c414b905e 0x28a20f8c83302ff 0x10d40558749063e 0xdec1bf81370fc2)))) (q (q (q (w 0x165c34888e71092 0x4de41b845b0e46 0x4de09b85691075 0x20cc417814b03e2) (w 0x115c0bf88368297 0x10d20a5c8330296 0xdec1bf856d0162 0x52e001814a82ff)) (q (w 0x4ea0a4c149106d 0x2642388a290612 0x1a542be846f0ad2 0x212441d84ad0d12) (w 0x20dc23981391596 0x116422d882f1056 0x20fc3ca8a1f0e46 0x20cc005837b06fe))) (q (q (w 0x22d204cc14b109a 0x1f1441d8131132e 0x20dc1c0837b108a 0x52209dc45b1056) (w 0x239c0bf882f08ae 0x1c8c23286910d2a 0xdf404c87e10276 0x266419857306fe)) (q (w 0xdf41d989971569 0x264031413b86f6 0x452031c7fb0136 0xc440aa409980b2) (w 0x2ac3f087490356 0x10d40bf8475013a 0x20bc1bd837f14ea 0xdfc4dc81108137))))) (q (q (q (q (w 0x193421a414986f6 0x4be09788488297 0x159404d81231025 0x1a4447380631092) (w 0x15cc1be837f08ca 0x1c8c3fd84531066 0x18e22b882f08b6 0x20bc0318585026d)) (q (w 0x137422984571066 0x4c441b40638ff6 0x26e41589a900c6 0x137a091c56b1285) (w 0x24ac296882f1266 0x1c8c426812f08b2 0x165c49e88ad095a 0x2a9c419866b0272))) (q (q (w 0x1e541be883b0122 0x1fec1bd837f107e 0x20ac204809b0d2a 0x2a9a048c063106e) (w 0x20ec45a86bd12c2 0xe041bd80910fc2 0x18c41b882b0812 0x26dc08940638f8a)) (q (w 0x18e03188448123 0x11d428b88cb1099 0x22dc26b84f3127a 0x19a409d88e7115a) (w 0xdf409884090cd6 0x15a41c0837b06fe 0x26e1d4882b1076 0x4be279847515b1)))) (q (q (q (w 0x26e262809b1089 0x26e04d845b106d 0x23aa098c3c509b5 0x16fc4374137882a) (w 0x2c446141399032 0x2400986a282ab 0x17620f8c86b001e 0x1f7a170c333066e)) (q (w 0x2ac058874711ee 0xbae18f874685cf 0xbb62a085390549 0xcb605280b50ba5) (w 0x2400780130dad 0x231c15243a98e66 0x22dc45e80df0ae6 0x8c416e8214882b))) (q (q (w 0x1fca118c5950b22 0x1ed4499830d13ce 0x1294436446f9132 0x11c605480b10eb6) (w 0x11ce14d814f06ed 0x12c644c80090961 0x1a32262c1711459 0x12c226dc2a50c8e)) (q (w 0x269224ac4a3092a 0x2a940ec44a38186 0x18a42e8860f01ce 0x156c52844eb8c5a) (w 0x15061f783a489f3 0x1d8404e81990241 0xa9c3c9843501a2 0x1af437a86471226)))))) (q (q (q (q (q (w 0x13dc025805b0d7e 0x1ea41c88569133e 0x7040dd81bf037a 0x11643d0879d0832) (w 0x1a5c455419988aa 0x15cc46480e50c8a 0x1eb40dc8a688aef 0xc4c21d8a5e8bb7)) (q (w 0x3442ed4603958a 0x176e08b8115013a 0x268414a808f0ce5 0x1e8457787988c1f) (w 0x19a622b84530f3a 0x5cc33485bb0f49 0x1eec3d48b050e7a 0xd5c3c780d10ec2))) (q (q (w 0x81c1a1860706aa 0x84c1af4669864a 0x23c33980f506c6 0x24cc4d08277052a) (w 0x166c0dc87ad0cd2 0x3340a78a5e8e93 0x1e3c301836106ee 0x23c33980ed0e92)) (q (w 0x24cc4d08277052a 0x53e0dc87ad0cd2 0x180e0dc87ad0cc9 0x13a43d985b70f49) (w 0x56c576837704fe 0x1eec0a78aeb0446 0x19a449982930c06 0x9fe13b81b90f5a)))) (q (q (q (w 0x1e643d9825d0d71 0x1d260de8183059e 0xd142c9827f0ec1 0x1cf438b87490f1e) (w 0x27433980bd0176 0xa54575822f0f06 0x19a449982931342 0x7b413b81b90f5a)) (q (w 0x9dc3dd814f056e 0x7ac49b414f8c06 0x180e1ff808084ff 0x17455d89bb0bb5) (w 0x6e43328783059e 0x60c3c787990f5a 0xacc0fa827e8bb7 0x9fe0a787ad04ee))) (q (q (w 0xc4c39e85db0f1d 0x19cc38b89a112a2 0x7d413f808f0232 0x1e920a7c14f1152) (w 0xe444cf427f8b82 0x1e0c3d482cf00ba 0x115c3ce87990aca 0x1edc13f814f0f6e)) (q (w 0x6e4518427f829e 0x183c13f878f0f5a 0x28522edc277008a 0x23c2d987a508ae) (w 0x1eec18189a1052a 0x176c15985310686 0x1edc13b87ad0372 0x9fc3c78105029e))))) (q (q (q (q (w 0x1eec2d887b28bb7 0x176c13f878f14de 0x1eca13fc14f0f6e 0x176e22d87a50b7a) (w 0x9fc38b814f0f6e 0x9fe1c884f6829f 0x2aaa307c1c10376 0x45a334c8ad0a2e)) (q (w 0x37c153467380ae 0x22f422987a10ae6 0x1e6402e81fd0c32 0x6ec0df81bd058e) (w 0x116c38b814f0f16 0x1743cc47498f06 0x190c4a481fd0edb 0x6f416380df054e))) (q (q (w 0x15cc3c181bb037e 0x5923e2c14f0f16 0x1bd407284b700f2 0x5bc0cd81ad0ec2) (w 0xc4c1b78377064a 0x1d243d2814f0f16 0x9743d9407984a6 0x7f453f80790f1e)) (q (w 0x190c32289490c12 0x1c5c3c181bb037a 0x6643cc40798f8a 0xc4c0cd83708333) (w 0xc943b081990f1e 0x1e4153810f01ca 0x15cc3c181bf037a 0x1f1438b814f0f16)))) (q (q (q (w 0xdc418e834880f3 0x1eb40dc819b06ee 0x914575410f8626 0x1eec18e857d0b56) (w 0x6e4192833906de 0x43c3b083130f5a 0x1e2c03c82c30f1e 0x1f1438b8783029e)) (q (w 0x182622c879c8333 0xaac32286971156 0x1d8407284b70332 0x1e4161878f021e) (w 0x6f42b987c50e2e 0x1e940a7878b037e 0x289a03cc7830e92 0x115438b810f858e))) (q (q (w 0x1d243d2814f0f16 0x1e603c87a10f06 0x2aea0a7c53f0889 0x16f43db41998eda) (w 0x1d243d287b300f2 0xaae24088cc80f3 0x1bd63d485191555 0x2aaa3a4c181022d)) (q (w 0x23f40dd82890b16 0x1e43c38567115a 0xb343c14761837e 0x1e43c387610edb) (w 0x1e1c2b386f48ec3 0x1d8438b46f580f2 0x6f456647618c12 0x1e0c16687c58376))))))) (q (q (q (q (q (q (w 0x1e643f0c0790f0e 0x186c30487170ff7 0x16f43d247618ec2 0x161c555483f88b6) (w 0x1b4448889130866 0x272c31986390c76 0x159c0e081bf059a 0x1e0c03c87870162)) (q (w 0x1d842ed87170832 0x176e17789188b0f 0xfae1f5823307f9 0x1ad43cc860f0f51) (w 0x7040df85750da2 0x1ad603c87870ada 0x1cf23b0c90909ad 0x11d405985950632))) (q (q (w 0x1af448984d7086a 0x1e1c2b6860f0722 0x106435a87a900f2 0x183e3cc85870f6e) (w 0x1eca35ac49f0b29 0x183e307878f0b86 0x272c31c89490ff5 0x1e9422d803f0e2e)) (q (w 0x1e43c387830c1e 0x1cf6252873c8c1f 0x18223d2c5590879 0x1cf42cc46098c1e) (w 0xa2428b80a905de 0x1ea42b584f5051a 0x1f1430d88fd115a 0x6ec0df87830f32)))) (q (q (q (w 0x1edc03c87870382 0x1c5c307879d0b0e 0x182438b876d0c12 0x19d20ddc0790f0e) (w 0xf434241c18af2 0x1eb40dc834711d6 0x182611483fc8b0f 0x1a142c3836f140e)) (q (w 0xf43d681b90afa 0x1eec2b9878b068e 0x1c5a0dcc1bb0ade 0x1afc31187e1107e) (w 0x6e43db86f50f32 0x19a447541b98f66 0x22cc17787b70c36 0x1ea43c186f70b7e))) (q (q (w 0x1e43c381bf037a 0x1ecc0dc878f0a72 0x6e60dd856f0f76 0x1e43c382cd1395) (w 0x6e422887a08377 0x6661668198837b 0x6fe0dc84550f41 0x1e1c22a81990e2d)) (q (w 0x25240dc87a100f2 0x1e0a03cc7830c72 0x1e740df87170376 0xa2203cc079037a) (w 0x26c391419985de 0x6e61c084ec8137 0x26a0ddc5970135 0x28c41a417f82fe))))) (q (q (q (q (w 0x6f62b987928147 0x273a0dfc56b0e49 0x5e454e4381858e 0x14e62be8a0689db) (w 0x552232c57308c9 0x15b448e41558582 0x148628385208b0f 0x2af22cbc5690bad)) (q (w 0x15a41eb45d78aca 0xb8e29e82e287af 0x26a29ec7b513e9 0xc4423941498292) (w 0x183e2b5870088e7 0xf5a2ebc4870bad 0xd5c01e43d787b2 0xc0058984807b))) (q (q (w 0x11dc23f83be8017 0xbcc17d826086af 0x156401743d980f2 0xc7c47b8ad50b32) (w 0x1c9a017c4a50192 0x56223fca4f125a 0x19a62cc83eb87d6 0x10ba37ac1b90da1)) (q (w 0x10641c886f7920e 0x196e03c865a8e03 0x1d1a38bc901050d 0x125c47b4723893e) (w 0xf9c2cc47258afe 0x10d4196835687cf 0x1cf603c856d09ae 0x15ac146896b09ed)))) (q (q (q (w 0x17e62fc81108edb 0x2b7a3c1c0df0225 0x123c24d8787911e 0xc6424f86688f17) (w 0x189c35084c28f1f 0xe3c28d84f28987 0x113a350c54f0a7e 0x9d41534427884e)) (q (w 0x17ac05b479381c6 0xee205bc0790b8a 0x1e661d0895907e2 0x61e37981870e75) (w 0x61c0ba817d0de1 0x14142888a3482eb 0x103c205885c82fb 0x38c07380b6830f))) (q (q (w 0xd3427e46f381be 0x1e86456860e8f3b 0x12f606c84bd0889 0x4523d4c6670749) (w 0x1ece06c87ad82f2 0x22e2c0790b89 0x1e42e4400180f2 0x1ede03c892e8b93)) (q (w 0x172a2e9c0790ba5 0x1e42e845cb80f2 0x18b603c862c8ba3 0x18a2317c0790c5d) (w 0x1e42f4462980f2 0x81603c82048bd3 0x2b023ddc0791029 0x1e42ec47c580f2)))))) (q (q (q (q (q (w 0x98603c82608bb3 0x29da19dc0790675 0x1e417047e180f2 0xcb603c832c85c3) (w 0x136203cc07909d5 0x116439544eb88da 0x115439447fb88a2 0x1164436481590c6)) (q (w 0x185c0f348358e6a 0xb24012483f8ba2 0x20563fd88148593 0xb4014813d02ad) (w 0x17443084029800a 0x24ac407413d83b2 0x37c2fc41d99022 0x222a308c0ab0ae6))) (q (q (w 0x16ec44348b19326 0x22c645888c58b72 0x4c004800f0db5 0x174c1df46db910a) (w 0x129c24b83a891b7 0x241e1d083b291e7 0x11b41d449198802 0xfa44ea8a550a56)) (q (w 0x246e18988eb11b2 0x139448ec43b0951 0x11b41bb84730536 0x8a446c83e91256) (w 0x1c6448d8341045e 0x24b618988eb0e66 0x11cc14d8a331239 0x14ac1d444738626)))) (q (q (q (w 0xc4c47588d907d2 0x27414d491d925a 0x1ca425b856911ae 0x247424784930e5a) (w 0x236423a857301ca 0x23ac11783470e3e 0x1cbc1a687150626 0x1ccc38c891b0682)) (q (w 0x3ec27f8426923b 0xa4c14d827b0016 0x15f4239845106ee 0xc4c47588d907d2) (w 0x24b42d3891d0e56 0xd041a68229045e 0xc4c475891b068e 0xf9a005c7190e66))) (q (q (w 0x15fc25440fb87ca 0xa3213dc5930b32 0xcbc39343e583a6 0x2a43a7432f8e6a) (w 0xe8c19681b887cf 0x5e406c85f887d3 0x81c1078322884f 0x12cc2578676841f)) (q (w 0x15b417b8af888e7 0x17e61c688da8b4f 0xdac2c985b11139 0x246e44c850f0a2a) (w 0xeb422985bd0db5 0x77400181ef0a0a 0x144c1088511041a 0xeb61e683c707a2))))) (q (q (q (q (w 0x39401f84db0869 0x21e426c84190ae6 0x136e3bd83d1079a 0x114c1d4810f0db5) (w 0xf341e3843f08aa 0xe4426d450587a2 0x141426c845710d6 0x2744508931069a)) (q (w 0xa4c14d891b04d6 0x1f542b1880b075a 0x1e1c583889910b6 0x14541068593113a) (w 0x143c1e883cd078e 0xa921d6c36b064a 0x9b42b982c101be 0x130406c844489b7))) (q (q (w 0xd14450877b0ade 0x22dc26d880b068e 0xc9434686830c8e 0x10d41c8888e8983) (w 0x216c1d480b10982 0xf441e683c708b6 0x2272260c4190ada 0x145444c85930b7a)) (q (w 0x130443c45058a1e 0x1416282888508a6 0x144e44e85bd1131 0x21ac22b85930db6) (w 0xf341e385150a0a 0x1fc41b5850f07a2 0x258c10043ad875a 0x74c10045058776)))) (q (q (q (w 0x19dc32c83a49237 0x24c41a684d8923b 0x24b61e883cd1142 0xbf42458519086d) (w 0x14542c944378ada 0x5dc08a492f8a1e 0x250e0588112926f 0x24ba4a7c9670225)) (q (w 0x2616108889d1086 0xaca4c7c5f70989 0x8040f081d31306 0x16dc36d498383fe) (w 0x16ac450803f1327 0x226428a8511075a 0x1f541e683c707a2 0x1d640548286932f))) (q (q (w 0x1fc4177831903a6 0x16c444e8985125e 0x265c4c1861b11fa 0xeb42d588a104a6) (w 0x1e1c44c85150a22 0x1741e683c707a2 0xa224c1c85b0faa 0x74c1368201124e)) (q (w 0x1fc417789278ad6 0x16c444e8985125e 0x1744c1880b058e 0x94c44c87870faa) (w 0x22841e883cd078e 0x145428883ad0b56 0x174c3d4498390b6 0xf1c4c183a88f53)))))))) (q (q (q (q (q (q (q (w 0x22121e6c3d1079a 0x228444c85b708b6 0xeb428885150b56 0x38c22243ad879a) (w 0x260e01f8024879b 0x99a4c2c4571109 0x8361d68211041a 0x199a108c66d0879)) (q (w 0x115439942678ba6 0x19b602e8200875b 0x16a24cbc2cf0dc1 0x16a628885150996) (w 0x1cca30bc5d10c2d 0x2cc054886b08b2 0x116422d84a8933f 0x26121e3c3d1078e))) (q (q (w 0x1d408b886b030a 0x244c1e3873300ba 0x267c143863b0bee 0x1f54447885b03a6) (w 0xbbc3f8875908ea 0x24bc2c883190626 0x144c1e3c50f0a2a 0xc440b3875887a3)) (q (w 0xddc40587f101ca 0x13941a384c10ef6 0x228449885ab0b52 0x106410685110a2a) (w 0x1f5402e845710d6 0x16c422d873310b6 0x114c43c85631132 0x115c435885b0722)))) (q (q (q (w 0xf4444283c7113a 0xb1c1d6420d911e 0x16ac1a3892d1016 0x1f5428885151142) (w 0x226444285b71306 0x2262106c20d1306 0xeb610688230b86 0x227449884e30b21)) (q (w 0x143c28a85bf0b72 0x221444c820d1046 0x2384144420d875a 0x74c2b58288875b) (w 0x74c2b583ac878f 0xf461c88434875b 0xa22260c0d30221 0xf6413084e384de))) (q (q (w 0x2c41c8858687b3 0xe4423d8af48a1f 0x73c12c82008a23 0x144e2f3841084b3) (w 0x14560ea839909ed 0x172a2c3c05d0775 0x172a2d4c62903ca 0x17a430945e780a6)) (q (w 0x6f2399c1e70bd3 0x12dc3acc0e5118e 0x1f5607385ca8ef7 0x28e23f8c1e50ba1) (w 0xe44471480b8722 0x216e05a85ca9047 0x21ae02680dd0225 0x150233fc4cb0cfd))))) (q (q (q (q (w 0x1a7c246426784ce 0xe5c21745418c56 0xbaa315c357077e 0xd1445442eb8626) (w 0x21e640788270efe 0x7f4100823903d1 0x223e02b8200910b 0x111c44cc03b03f9)) (q (w 0x297a44ec0dd009a 0x6ac3bb48a18626 0xec40fd48e1832a 0x111c08983f3003a) (w 0x10d41ee88ab00e2 0x1fda038c4190866 0x1d9c3fa87eb0cfe 0xc04102864a83f7))) (q (q (w 0xec61d083be840b 0x1ce43898b170e6d 0x27ea325c71d0e5a 0x236a471c0c10622) (w 0x1b42496c3930742 0x2a7c31642d785ae 0x1cdc0058738925f 0x694471400b8e3a)) (q (w 0xd1c15a48e38eba 0x229c537880e9263 0xd0c0e28214930b 0x83415a82b7067a) (w 0x2b5428b8ae6933f 0x142c36849b98b32 0x864143450d8a1a 0x87c1804219839a)))) (q (q (q (w 0x26f645684fb0e96 0x24b41f485790da1 0x29420c8391071a 0x26fe1a2837087d3) (w 0x74c13681cd0c19 0x7fc11f85368c1b 0x19fc3bc423f84ae 0x27064038881112a)) (q (w 0x189432f83a10735 0xf74246869d0d3e 0xcfc1a387908737 0x1f2246c20d13aa) (w 0x189610683470f22 0x197e12d82570c51 0x1a76243847b0ced 0x1d5234fc6250575))) (q (q (w 0x1d324e5c881093e 0x20724e7c855093e 0xbcc27147238e46 0x220c24f875689c7) (w 0xe341d1892c93af 0x6760ce873a871b 0x7f244cc0351131 0x226422380390062)) (q (w 0xe61a38a548063 0xaca44cc807103e 0xa1a496c1c7038a 0x111a4f3c1cd05f2) (w 0x167c37a49f581c6 0xd1c2d6459f854a 0xe8c02883b68deb 0x494070808c93f7)))))) (q (q (q (q (q (w 0x1f7401c87de811b 0x14b449540e18fee 0x281e0718a84824b 0x8521a0c20d0681) (w 0x8341a44215841a 0x1bae10686ea8693 0xc324a3c20d128d 0x834184430d841a)) (q (w 0xc0e10683028613 0x76a507c20d14a5 0x83429141db841a 0x1f6106807c8a47) (w 0x24ca342c20d0d09 0x8341584933841a 0x28561068a688563 0x286a50fc20d14c5))) (q (q (w 0x8343f14a1b841a 0x2610680088fc7 0x89a4e9c20d13a5 0x8345124227841a) (w 0x23e610688f8944b 0x3a516c20d14e5 0x834009400f841a 0x28c61068ae88027)) (q (w 0x1992128c20d04a1 0x8345384665841a 0x24a610689289467 0x1a3a124c20d0491) (w 0x834500468f841a 0xa1610682849403 0x1a4a1b0c20d06c1 0x8341184693841a)))) (q (q (q (w 0x836106833e8463 0x1d9c3ef8a970fed 0xb5e13982d6867f 0x1d4a51ac3110c61) (w 0x1b720d7c1a5035e 0xca43164a518012 0x298e129837494a7 0xb842ec83310985)) (q (w 0xcfe19f87f485c3 0xc4c261c94513a5 0x38607087f48bb3 0x228a532c3190cd1) (w 0x4c36a4a6984ba 0x6543ad4a718012 0x6543784a73904a 0xeca0c9c193033e))) (q (q (w 0xd021f8c3f307e2 0x68c39d4a75861e 0x2942470c8e10ea6 0x1d92528c013001e) (w 0x2cc0d74a779192 0x23244024917922e 0x2a164d682e494ff 0x2a5e00480130cf5)) (q (w 0x1c7a476c19b11d9 0x18b254ec7dd0162 0x1faa178c2f105ea 0xea254fc72d0162) (w 0x14b429582310936 0x15f438c892b14aa 0x2aae1d18446954f 0x2ad60e381c3052d))))) (q (q (q (q (w 0x93a55dc35b14a9 0x2c43f9424f86b6 0x2cc38e4abd8e6a 0x2aaa560c96f0e26) (w 0x6743a94aab81ce 0x146427d419d834e 0x71450c82b6834f 0x2b3618688d49597)) (q (w 0x1daa56bc0d90989 0x1d9256cc8ed0322 0x2b7e3ec87c10cfe 0x1f643e080390f85) (w 0xd541a7821495cf 0xd560058720869f 0x1fd24c4ca6f1311 0xfe426c4985930a))) (q (q (w 0x2a82574ca5513aa 0x3c00a4aeb892e 0x1c7a576c0090026 0x9dc4c44a1d943a) (w 0x29bc390898981a2 0x156c27e4aef81a2 0x2be623e838c95eb 0x29c254bc00f152d)) (q (w 0xbd409e4a71801e 0xcf410a40238046 0x70c56787b8827b 0xc4c33788f085eb) (w 0x4f61a1813c8cdf 0x174a2fcc3930bf1 0x1c2478c0a1015e 0x702567c4350722)))) (q (q (q (w 0xbe414741c18372 0x243427d8551156e 0x1a24488868d1316 0x67409042f9886a) (w 0xdc20cec09d0166 0xc644df4b058d0a 0x2c360c086fe937f 0xe442fc85d30381)) (q (w 0xbf411541c18726 0x1e22115c68b0916 0x1ce2589c1c31276 0x1cb258bc75f0156) (w 0x1c5258ec7530156 0x285258fc73b0156 0x267e13b89a5133e 0x10d2590c3dd0a81))) (q (q (w 0x26dc4614b238122 0x1c2461c419086a 0x191447385f70d2e 0x9ac1494b258c82) (w 0xc7c4e64b27854a 0xa6c55d8932939b 0xc2c1898ab50ffa 0x24245144abb8536)) (q (w 0x23aa514c5690a5e 0x13da1fec53907fa 0x290a547c569151e 0x2ca634480591352) (w 0xefa1b6c56906d9 0xec3d44b2d91e2 0x253e4a78698965f 0x230a598c31f1451))))))) (q (q (q (q (q (q (w 0x230e05582c50306 0x2cce2b28481138d 0x2cd6248849d0025 0x1d9a215c42b085d) (w 0x4bc2174b3791ba 0xc643ef412f8ad2 0xe8c0674b398e86 0x1192555c5731556)) (q (w 0x2bec08a40cf819e 0x24ac126823095f7 0x2cee2be824d94aa 0x22c259ec52d0619) (w 0x47422e4b3f88b6 0x2d0e295892a9683 0x13ca598c0c11661 0x16c442e45898b12))) (q (q (w 0x16c44434b4590be 0xe442154b479112 0x12b425b8b369693 0x256e4ad87ea966f) (w 0x111c25f80351239 0x17c434881131156 0xe8c46d40358832 0x17dc48980709697)) (q (w 0x1c6319863b116e 0x2cba5a6c5f10225 0x111c45582a707e6 0x18d40884b2f8832) (w 0x2aac01989c2969f 0xcac2bb4aab8746 0x2d4e1ab842e96a3 0x52a19dc23d0675)))) (q (q (q (w 0x164174414b8ada 0xbbc29442e98916 0x2d5e0bc811096ab 0x22924b4c9690d19) (w 0x1cd25acc5b50b7e 0x12c0ce4b5b8b7e 0xd6457a88e4833b 0x2bd617d833a91cb)) (q (w 0xdda171c2e3086d 0xdc221bc1a5141e 0x26bc50548e191c2 0x2d7623b838c935f) (w 0x269a3cbc7971155 0x2c42b6828b0046 0x271434640238596 0x24342a8828e934f))) (q (q (w 0x10d44808b5f8ada 0x2d8e196835696c3 0x2b32529c32714a5 0xbbc0ac4acd893e) (w 0x169c31a815482b3 0x55613682cb0306 0x271a102c21d0409 0xeca5b2c483030a)) (q (w 0x239c4d4873d0746 0xe4420c86910d2a 0xe442e981b88767 0x15b40a581350726) (w 0x239c456812e826b 0x123c24d8a70825f 0x295429581250462 0x1e3440281d90afa))))) (q (q (q (q (w 0x2d5a0ecc5851022 0x118c2f2469581b2 0xe441d1839b0046 0x169c21a84430726) (w 0x17bc47e88e7116e 0x5244e385470be2 0x3640bc84270d2a 0xb2c058856d0832)) (q (w 0x133c26a8a708047 0xb2e18685948293 0x2a7c56087191599 0x1c542568b508727) (w 0x2a7c1c98b2b024a 0x8c215ec2bd0506 0x29545538125091e 0x2d0a1cdc7190afa))) (q (q (w 0x129c575442789aa 0x16544c58b5488c7 0x235c22284750d32 0x15cc058856d0832) (w 0x18360e8860c8bcb 0x23e24a5c94b0889 0x2a9e1b88a718486 0x2bae38d845b0f9d)) (q (w 0x15b40e983911205 0x2d4622d872e9207 0x10644818b559102 0x2d5e57582bf04da) (w 0x6725b3c3190d69 0xa94464820101a2 0x10bc34686470c46 0xdc41298475064a)))) (q (q (q (w 0xe4418c89250cd2 0x116c440875303a6 0x15b41418419122e 0x2cc04e82bf04da) (w 0x2b040d5878e833b 0x2d5c04e819d153e 0x24f20cec28315d6 0x18cc2bc88b7071a)) (q (w 0x1064145814b026a 0x10d209ac56f0ada 0x244c49e843316ba 0x1064319863b116e) (w 0x191c16b860c8297 0xb5e15f868d0d06 0xe342aa86970881 0x10d418084770af6))) (q (q (w 0x192416b89530866 0x7442e985c50372 0x4d40a5828d043a 0x15bc2b680e301ce) (w 0x9b415f8903096a 0x81414641358832 0xcdc34c898b0516 0x1e5c45584830666)) (q (w 0x15bc2b6813511ae 0x4d615f84b504da 0x24f43cc83e916a5 0x18ec45b89a91226) (w 0x15b420c86330c72 0x52e196826d0ade 0xfa41df84050775 0x26a449e87990af2)))))) (q (q (q (q (q (w 0x1a0c34488b70da2 0x9b42b7856d0832 0x78c2844205865a 0x15e415185a10b6e) (w 0x7042fc86410dda 0x7063648357085e 0xe8420088b90881 0x8141b883250382)) (q (w 0x106447681210096 0x12d4136856f0ada 0x294059809d057e 0x39c19680e501a2) (w 0x6e43aa83190e5e 0x26c073832d0166 0x25843cc873c8373 0x186431088e7116e))) (q (q (w 0xddc12982010c36 0x12c0a5828905de 0x15b420c88ed0242 0x2cc04e82bf04da) (w 0x39c0dc839103a6 0x117404d80d101ca 0x52e216843f09ba 0x262c1b8860d0331)) (q (w 0x1a640f288ed0c8e 0x252c19283330672 0x11740a587971156 0xafc09a80b3014a) (w 0x67426e84b5161e 0x161420c843f085a 0x9b42b7856d0136 0x52e1298200826b)))) (q (q (q (w 0x4d609a899911a5 0x270a0ccc517037d 0x26f20dcc1e50746 0x171419986910c92) (w 0x10640dc87971156 0xafc136856f0ada 0x74c05280b50166 0x16dc28441c18722)) (q (w 0xc0410183330b42 0x244414481bf043e 0x15241f6898b0dd2 0x2a8434686830d12) (w 0x129c24b84d7151e 0x9b42b6858508ea 0xe440e98747057e 0x2464489873c840b))) (q (q (w 0x1d2c144866b0c76 0x1924102866905de 0x2b6419685c50d92 0xe440e080e501ce) (w 0x15b42c2841903a6 0x1f0c15f826d0ade 0x29405a809d102e 0x207c25a80b30e8e)) (q (w 0x70422d881c8383 0x1064481881e8383 0x70440b82bf04da 0x26c09a87210f86) (w 0x29b41978504826b 0xe4401f828508fe 0x1c9c397845d03a6 0x76a0e0c719085a))))) (q (q (q (q (w 0x70438f4205954e 0x203210ec43f0e36 0x16c38042a38b6e 0x89c23a870d0816) (w 0x1ed418c81a50cd2 0x15b415185b70eb6 0x28440598999013a 0xa8e5878135043a)) (q (w 0x1c2402d840d0e01 0x19a4443822708ea 0x2014440831910aa 0x2bac0d787530f4e) (w 0x274059845b0546 0xa8e09a821d0ada 0x203416bc05b1485 0x1e343a286930dfa))) (q (q (w 0xe362058a4c8603 0x7143ad86930e19 0x156c18082b70b6e 0x3a2180c38d0b02) (w 0x1b0404481290bda 0x16dc17c851f08d6 0xc0409f827b07aa 0xbbc2c9859908ea)) (q (w 0x2d7c28b821f0a92 0x10b40e981bf116a 0x262c26e809b0b0a 0x24444d486830d1a) (w 0x15b41c884350d12 0x24641d18b0f01a2 0x22dc4d4893d088a 0xe4421a86830d12)))) (q (q (q (w 0x12d42b7856d0832 0x89a044ca111332 0xbbc16b8709035a 0x15444c589a9051e) (w 0x10d4486868d0d12 0x1e9c402839103a6 0x116c42a8881110e 0x1064151808915d6)) (q (w 0x22609a821d0ada 0x3a622d89df1039 0x672044c0890e42 0x10fc0e0871f0ae6) (w 0x1c9c22e84dd0e36 0x23aa094c43f085a 0x1e6c43083410452 0xc6449281a506e2))) (q (q (w 0x11cc45541358e9a 0x4842e5851b01a2 0x150c025805109f6 0x2a3c38083b31222) (w 0x135c0e984090d12 0x106444a882d114a 0x129c33083ed0ada 0x90c47c8475092e)) (q (w 0xc6449281a506e2 0x1f6c3de875f1116 0x4d405280b5013a 0x6fa0cec45b0166) (w 0x145c23a81c18ec2 0x8761c888eb11aa 0x87e34283411079 0x15f418b83190e7e))))))))) (q (q (q (q (q (q (q (q (w 0x249411483fc8547 0xc06475874105f3 0xc0410e82f90ea9 0x67417cc2a311d6) (w 0x67605981350832 0x11b415f86f50ffd 0x235428b84a90c1e 0xc062be88eb0a72)) (q (w 0x215c1808317043d 0x24442be879b08b6 0x254c34686891316 0x10b446887c910c2) (w 0xc0609a813f0832 0x6b434382ef044d 0x262c3888903051e 0x2434346805b0aa2))) (q (q (w 0x22940e98435135e 0x15b41418895105a 0x10643ed888b0f7a 0x1de2147c45b0602) (w 0x87446f88991192 0x15f437a82830832 0x9453b8ae68767 0xc941a686470766)) (q (w 0x11b421985ad0d1a 0x14e446a84a908ea 0x15b42c28419085a 0x74c5b043b38afa) (w 0x87a1eac56d0722 0xfa618b857d0f56 0xfa41ea8785043d 0x4fc1d982ef062e)))) (q (q (q (w 0x15f422d841905f2 0x674180828f05f3 0x4a6044809b0252 0x7020cec909037d) (w 0x70640b881f12aa 0x15f42d583f914a9 0x145c23a81c0851f 0x1f0c2be88eb0b2a)) (q (w 0xafc2bb41c18832 0x1dac19284ad0ff2 0x2c6c2d5892b091a 0xc84186857d0a5a) (w 0x1f0c05987470382 0x66447541c18f22 0xf5434482ef1222 0x205c40f8955141a))) (q (q (w 0x4a43e188290382 0xa52044c4190112 0x4a6337829b0be6 0x274a0ccc7e50626) (w 0x6643f2811d0f36 0x11720ccc0890e4e 0xb9433781c189d2 0x1faa172c7190e3a)) (q (w 0x4a6094830193b6 0x4a21d9c3911451 0xecc44a412988b6 0x4a620c81290fee) (w 0xc4c180c3010fed 0xb9422d812907ab 0x297a094c43f085a 0xb9618989d309d2))))) (q (q (q (q (w 0x117218ec31d0691 0x1c7438c843f05ca 0xf5426183008693 0x4a41a4845b023a) (w 0x4a6044842d0332 0x11b4117811d1575 0x12a433283fd0986 0x236418988eb0a72)) (q (w 0x4d43f2879b027e 0x50209ac45b0b36 0x1d0c2b984b701ca 0x38419f87eb0fda) (w 0x474192846d0536 0xddc1b784a902de 0xff4114822f124a 0x1614475853911aa))) (q (q (w 0x10b409a845b0b36 0xc4c3c4821e81c3 0x15f41aa80e1062e 0x2242c281290b36) (w 0x8cc1e589b08253 0xff4254811d0452 0x23ac29c85950766 0x111208ec57d085a)) (q (w 0x24ac3b584ad01ca 0x474499852d1636 0x12c02d88b70dfe 0x120c21786f70d06) (w 0x2cc43fc87470ae6 0x207c4aa86650ad2 0x10243c887c30832 0x209440b845b103a)))) (q (q (q (w 0x1c843ef80e91052 0x197a044c0890252 0x6344bb40e98b96 0x7cc27787d08253) (w 0x239c089865d086a 0x1a5c2aa89671316 0x252c2ba86990d22 0x37c13685e51156)) (q (w 0x4d6058856d0832 0x50621f842d08b9 0x66626e8089020a 0x1df43ad8a73137d) (w 0xc061668024843f 0xcfe48185511219 0x201c4be87ff03a6 0x15b420c81350693))) (q (q (w 0xe5c21a43d58162 0x18ec47e8913006a 0x74c32e40358cba 0x136c3208b2511fa) (w 0xfa6058856d01be 0x10640e989030069 0x37c058856d0ade 0x18bc2cf403584da)) (q (w 0x197408981cd0bde 0x215c592807100ba 0xfa41998337006a 0x15bc20c80df04da) (w 0xd2425d80b10ada 0x18c058856d0832 0x79c0eb85e8806b 0xa9c32e8333066e)))))) (q (q (q (q (q (w 0x1a34323898b09b6 0x10641c884351556 0x37c058856d0ade 0x253c455407184da) (w 0x80430a865e83af 0xd41ea4333910a 0x1c43e840358ade 0xd601a87c10f92)) (q (w 0x174527879b0509 0xdc418b86ea80e3 0xcfa19bc3450346 0xcfe2b681d30722) (w 0x36419b87710ef2 0xcde058841901a2 0x1ae21a4c89d1109 0x1c2c2e381e90302))) (q (q (w 0xa141d183af047e 0x22443d588570a42 0x279c309834903a6 0x111c1ee8b210c4e) (w 0x1b340bf84350866 0x23f447388b71292 0x17bc2fa84bf0976 0xcdc08981d70be2)) (q (w 0x15bc2c2841900e2 0x5fe14e80b10ada 0xe4437c8b290869 0x1f5c3e487d1050a) (w 0xd422e817f0f0a 0x41420c843f085a 0xd618080b10ada 0x89c1ba83071459)))) (q (q (q (w 0x2c120bfc345033e 0xdec2fc419f925a 0x2a143c7896e83d3 0x25ba11fc0ab013a) (w 0x8fc27481ab1142 0x174048861e847f 0x15a43ee87e501be 0xc4c4a282e4860f)) (q (w 0x1fb21a4c307066f 0x117411f8349066e 0xd4082843f085a 0x1e1417287ce87ab) (w 0xf5601a83d50f7e 0x944c182c71009 0x26a416b43d587aa 0x15a421a86fb0d12))) (q (q (w 0x1fb44bd87f3050a 0x8fc19b87890fca 0xb9219bc419047f 0x117419b87bf0f0a) (w 0x10b40cc803507aa 0xd60448105087e 0x1a244c589110c1d 0xc4c14a43378d1a)) (q (w 0xf562ad857d0fee 0x2182200c4dd0281 0x2954235c895067e 0x2c420c8135095a) (w 0xfa419285730602 0xd414e857300c6 0x272a09ac0890602 0xcdc4b389c115ae))))) (q (q (q (q (w 0x145c23a84330d1a 0x15b420c88eb11aa 0xcfc3ff43e98162 0xf4342446d900e) (w 0xfa42368347125a 0x4d4058841908d6 0x66401a80890602 0x222c17287f6826b)) (q (w 0x25bc1a443e98f7a 0xa743f587ed16ce 0x7044e943498afa 0xd24189894514be) (w 0x41421f842d07d2 0x4d40cc80350112 0x1e3417287dc8383 0x10b40e0845d047e))) (q (q (w 0x2240828419087e 0x260c22e4135826a 0x10fc21681350383 0xd4209ac089020a) (w 0x14a414587c104d6 0x11d446a82ef0d0a 0x1e1420c856d0866 0x4442f888e711fa)) (q (w 0x1d04055802502e2 0x1e743b280d916ce 0x1efa11fc7cf0afa 0x1e143e7823f05ca) (w 0xd40cc81350fb6 0xcfc40b40358112 0x2c418087c30832 0xd440f80350112)))) (q (q (q (w 0xa1c2ed860e826b 0x7740cb80288333 0x16042cc822f0cd2 0x1c8c48f802995aa) (w 0x1c94175809d103a 0x1f7c04480ab0e8e 0x20942db8035026a 0x1740484197806a)) (q (w 0x8fe20c8817141a 0x8fa1a4c569103d 0xd43e18089032e 0x188c51b81fc832f) (w 0x11d42b484330d1a 0x72c1178599103e 0x2740f089331302 0x251c15b8607069e))) (q (q (w 0x1fe43b582771152 0x65c06880df01b2 0x1e443e180890832 0x65e01a81350fbe) (w 0x82c1a7c42706b9 0x1e4433283fd040e 0xbac01a81350fbe 0x118c14781350fbe)) (q (w 0x15f417380ab0e8e 0xd40cb88290112 0x281c3d4846485cf 0x17402987f90ae6) (w 0x1dac435811306b2 0xc943238967116e 0xa3c346868302f6 0x118c21989c707da))))))) (q (q (q (q (q (q (w 0x2d943a388f708ea 0xd242be88130832 0x1f7c3e1808905ce 0xd40cb8829026a) (w 0x2ac11f87c285cf 0x15f440e891f0e8e 0x4d43ef808905ce 0x8fe01a81971052)) (q (w 0x8fc06f89890ff1 0x1f7c04481971052 0x10b40e08035026a 0xd60448105087e) (w 0xd02044c5b7112d 0x249447583710452 0xbe209ac319034a 0x4d43ab88590166))) (q (q (w 0x4d601a87af1042 0x4d43f7831301c1 0xd44108089113e 0xe441b640e18802) (w 0x106442c8135911a 0x1cc4058850b0a0e 0x275c337419788b6 0x216409a809d0156)) (q (w 0x1cc428585070832 0x1fba09ac88308b6 0x3844418135032e 0x44a01ac0351042) (w 0x7944a540e18c6a 0x103c354413581ce 0x199a0cbc4b711ce 0xd0458c41c1865a)))) (q (q (q (w 0x1a6a11fc685062e 0xb9e0098009001e 0xa1a17cc3451259 0x11d44dc43498c6a) (w 0x15a447388ad09ae 0x125c2ca43518722 0x10cc17b871686db 0x20221f4c475139e)) (q (w 0x27ec144873d04da 0x19ac4c589131232 0x13ec3a586bf0d7a 0x18c20c81d30722) (w 0x154414444018ada 0x1a341ab898b151e 0x24644fd873d0ba6 0x10043a585070cd6))) (q (q (w 0x18c20c81d30722 0xcfc05280b50ada 0x60c4b444018832 0xd410d8854881f) (w 0x11b659e820c88d7 0x74c40387ab112a 0xc84145828704da 0x15f4458447785de)) (q (w 0x12ee296820c891b 0x1ed4452846d1019 0xc8423644bf8642 0x130e2e1885488db) (w 0x1d7c4758517066d 0x74c14382ef05ee 0x2322277c68d1316 0x20c43b887ff117a))))) (q (q (q (q (w 0x2cac296820d0c66 0x2354566832108ee 0x15b424f879b10c2 0x217223bc0350592) (w 0x141e01a85058b72 0x99a23bc46b08ee 0x150c2208537011a 0x149c3b880330aa2)) (q (w 0x22cc10084f5095a 0x1b3452a89d509fa 0x8c445b89491222 0x145c31986390c76) (w 0x16441438399041e 0xbdc1f484350b2a 0x9740e984ef0afa 0x217442b88610e9a))) (q (q (w 0xd8c20c879b1056 0xb2426e856d006a 0xd423b8505006a 0x2c4469408d88d6) (w 0x23623584dd011a 0xd2133c4ad1685 0x2343e443e98b86 0x22cc31f8940811b)) (q (w 0xc2235c32903c6 0x1f9223bc61b0d22 0xfa43f9408d811a 0xd42dc87f289df) (w 0x14262dc80348a0b 0xfa420c833f1121 0x100228fc0350592 0x87417784bf053a)))) (q (q (q (w 0x1d6c45284191122 0xb2428f83e90166 0x100601a80c5006a 0xb2420c833f1129) (w 0x116c39c451f806a 0x1004445851f0162 0x83441c88068a3f 0x2cac29682ef0ef2)) (q (w 0x15f456686b5040e 0x28c57c45218f56 0x17bc4e381670892 0x5cc02e869501b2) (w 0xa7422d89c10e5e 0x20ec440856d006a 0x28e20c833f111a 0x233423a8b2b0461))) (q (q (w 0x1de431d84fd1226 0x201c13688390b4e 0x14843aa82f70146 0x15b401a88810f56) (w 0xb2420c833f0afa 0xc9453f40a3806a 0x19044ea820d0eee 0xc843a5852d1636)) (q (w 0xe4410e82ef061a 0x87620c88810f4e 0x116c38c84bb0725 0x116c15e8a9c8727) (w 0x87435a83210726 0x876058857d006a 0x874560845b0ea5 0x100416480a30166)))))) (q (q (q (q (q (w 0x8c2051c51f006a 0xaf644087ab0f16 0x8c4247849b15d9 0x2cc10e87530e7e) (w 0x15f420c82bd067e 0x24ac52a852b0a5a 0xb2428f80a3095a 0x8c2051c401006a)) (q (w 0xb74191421d88ea 0x83441c87c08643 0x2cac29682ef0eca 0x1e1456686b5040e) (w 0x49410e43938afa 0x87625689c714aa 0x60c56f802301b2 0xb242c2841902aa))) (q (q (w 0x1d042be87850fa6 0xd42b687cf0726 0x55622d871a8047 0x1f6c20087cf0046) (w 0x2c40aa40238146 0x100405187cf0046 0x28e46280348047 0x142444841558046)) (q (w 0xd4164833f0046 0x784370433f8832 0xd42dc8abc8727 0x55422d833f0046) (w 0x4ae233812a82ab 0x55419fc5b90fad 0x187a011c0350046 0x1a540fd41558ad2)))) (q (q (q (w 0x7ee01a8585060e 0x259c0fd845b0e39 0x1fb43f581550d1a 0x1fcc1f487eb1306) (w 0x55604680230f7e 0xc943ee84150bdd 0x12b44ea820d0f66 0x2cac092852d0ece)) (q (w 0x2b0402e8acd040e 0x7ee3c480350e3a 0x1e5c3488551025d 0x15cc1c884191156) (w 0x260c22d81fa825f 0x1fdc0aa84ef0fd6 0x55604680230f7e 0x14120fdc9631415))) (q (q (w 0x8e04681550046 0x6e2046c1cd0511 0x15cc3c9415581ce 0x8362b98a068373) (w 0xd82183c37f0f6d 0x107c25e436186d6 0x2de04d80b686d7 0x14521bdc37b0cb5)) (q (w 0x15a428844018ad2 0x12ee0e38aca88cf 0x251a0d3c563034d 0x15a438044bd956a) (w 0x14161be891c89df 0x8aa284c59b15dd 0xbd4365422b8ace 0x144655a8a1485eb))))) (q (q (q (q (w 0x10aa28ac5691219 0x15cc4a5442b8ad2 0x14862b987968a3f 0x1f1209ac5730269) (w 0x15cc03c45438ad2 0x6ee0dd8b2e80f3 0x6ea2aac31f0c01 0x3d41af41bb8ae6)) (q (w 0x81c0f681f5056e 0x84c3328b070d8e 0x25142aa895104ee 0x199443040f5863e) (w 0x174571435f8f36 0x1ce22aac2cf0306 0x9742aa8575967e 0x72c33288a50ebe))) (q (q (w 0x19922aac981128a 0x22c22bbc8a50f6a 0x195c0b983691306 0xc6c192868d0f02) (w 0x15a449982b3086a 0x1ef43af8a57105a 0x5ce1778277112a 0x2c4c49181190199)) (q (w 0x5cc3328011000e 0x10b42aa857704ba 0xd8c07a829d0506 0x1f6c3c2866481eb) (w 0xd420c835f01ea 0x2c6c49940f58046 0x23ac11783fc8233 0xd20b9c31f139a)))) (q (q (q (w 0x874308435f8986 0xd420c80df0306 0x116c393421d8afa 0x215c3a68569043a) (w 0xfc48f87ff0f36 0x21842be885d06be 0x1743c1435f8f92 0x1a344b385750987)) (q (w 0x22544168569086a 0x2044161835f0832 0x247c22e4555806a 0xbb410e4575885a) (w 0x295419287b50eb6 0x75c2f784ad117a 0xfc02e80df0986 0x50440687350ae6))) (q (q (w 0x8762be843f0aea 0x28a408ec11f0239 0x1df43868b1b1266 0x22dc4d4877b071a) (w 0x1a3434186890c8e 0xe442b482c3086a 0x224440687b5110e 0x106410e845b02e6)) (q (w 0x10fc2ba411f806a 0x15a4461421d8afa 0x22043a9872d0722 0x15d601a83e9100a) (w 0x17426589d91645 0x25f438f81d90ad2 0xfc26e8419100e 0xaf417683d083b3)))))))) (q (q (q (q (q (q (w 0x2954092852b064a 0x12b447388bd1256 0x130c0eb85f10bde 0x15f420c805d01be) (w 0x4962b9803f09ba 0x1c5419580e5025d 0xe6c39784ad0996 0x15d401f81d9024a)) (q (w 0x47c2be8035043a 0x4be2e18804824b 0x14ba0ebc3911391 0xe440b9845b023a) (w 0x12b43ac411d8ad2 0x24cc58d87fd0eee 0xb5c384811d0616 0x191c45b89a91222))) (q (q (w 0x75c34686830d12 0xfa444087a70722 0x49422d812f0586 0xd41b18419023e) (w 0x1f3a08ec35f0aaa 0x230c5228741123e 0x2baa08fc03501be 0x259c3eb811f0b86)) (q (w 0xe442b481d70d1a 0x1f442be80350832 0xd7c08e87c10fb6 0xea207ac02301ea) (w 0x127c52f411d8a72 0x11842a0411f863e 0x7662dc8734824b 0x75a10ec50701e9)))) (q (q (q (w 0x16e4448875b081e 0xb3c02e8419023e 0x76215ec0a3006a 0x28c15e803508b6) (w 0x28c19f80348147 0x28e01180f5043a 0x3d62c9860906ed 0x17ba10ec55b0575)) (q (w 0x22c401a42bd8bba 0x22cc3f882f0867f 0x1cfa1afc2bf08d6 0xaa21e8c7190156) (w 0xc7c1fe82090cca 0x28741e886648553 0x137c22542a98552 0x8400f801b04ba))) (q (q (w 0x37c379872f0e6a 0xa7403180350586 0x174444b862c8037 0x4d419383290b86) (w 0x18c16184190a42 0x170c258401f853a 0x7c256892b0a56 0x7e01a80af0142)) (q (w 0x7c010c5c30e69 0x8bc14c826b0036 0x23ac29c83fd042e 0x27409f831f0e4a) (w 0x6e01a82a90506 0x7e05585c30eb5 0x6c00f80210069 0xcfc01180a3006a))))) (q (q (q (q (w 0x7e18582128037 0xeca097c12f1019 0x10644488a610232 0x8bc14d4119956a) (w 0x24cc10a88eb0533 0x170c08c42a9956a 0x46601a809d0436 0x120c0db860309c1)) (q (w 0x40c05b81210312 0x8b40ee81e5002e 0x1a9414b80270542 0x22dc13582750c8e) (w 0x92c22285210d32 0x12b408c83250486 0x2c6c29687fd0b56 0x15cc16182a9040e))) (q (q (w 0x199400f8173025e 0xd8c2be8419087e 0x2ad40828283006a 0x8c051801b013a) (w 0x31401a4017867e 0x7ec1004017802e 0x82c1a7828e8037 0x14e41fe86db040e)) (q (w 0x199458e831f0e4a 0x39453340278f4e 0x1ddc2568325016f 0x14b458d892b0b56) (w 0x5cc46882a90ea6 0x20142b98027003e 0x28c04e88810cca 0x8c00b87a70afa)))) (q (q (q (w 0x5e01a8363067e 0x247c18f87250051 0x26743934027893e 0x1904564842a8053) (w 0x164c1a884750a2e 0x1d6a081c3910b2a 0x76401a80ab0b72 0x274013845b006a)) (q (w 0x1c6c05587408233 0x116c08c8b16825f 0x5c051809d004e 0x24cc08141198046) (w 0x15f427e8b2b064a 0xbbc32a836882e7 0x1ecc08181898bee 0x5cc58f832b02f2))) (q (q (w 0x1743aa875b04ba 0x27420c80ab01be 0x15f448f83d1006a 0xcac05b41038ae6) (w 0xe6c25684cb163e 0x16140818b550c96 0x166c141803509ba 0xa42b9857d123e)) (q (w 0xf440978665143a 0x15f448f898308b6 0x5c05180230232 0x24cc54a8214802f) (w 0x1740e989e48047 0xa63e788810fd6 0x74c47e88ad0331 0x3545a7828c806b)))))) (q (q (q (q (q (w 0x23f43d040a384e2 0x94167871c816f 0x128454b41038592 0xe5430b41198926) (w 0x44c505888501aa 0x17c430d866b10d6 0x115c43640d580ba 0x20720b9c887025f)) (q (w 0x66600b881908ae 0x2b8c034879f0509 0x219c43281d300e2 0x25240188332836f) (w 0x9bc2f785f5116e 0xa408b85470aa6 0x21542b581d300ba 0x6dc22b88811106))) (q (q (w 0xd42e64029802e 0x20143ff849900ba 0x5c01488071002 0x1dcc17c82848053) (w 0xc60c081710e0a 0xd41bb861b0295 0xc43a7849f0632 0x219c43281d300e2)) (q (w 0x5fc3bb403182de 0x1e9c0c081710e12 0x129418c82048297 0x115c3d3814b0ea6) (w 0x2012018c16f0062 0xa4018880108ae 0xc600b81730332 0x23520b9c4a51621)))) (q (q (q (w 0x1ec4465417f847e 0x126c0f841998afa 0x29c41bb41b7891e 0x90c10a41d986e2) (w 0x124c2508aec83bb 0x126424f874e83f7 0x107c3508676840b 0x12ea10dc4450f76)) (q (w 0x12840a4424385f2 0x2044548817f14aa 0x15f4265824c8293 0x1da43c68148849b) (w 0xaa62b583e48293 0x2d2a164c4a50595 0xb2e1dd83b9071e 0x1e217cc1ab03b1))) (q (q (w 0x238203cc1d3039a 0xc6417c431f89ba 0x1e7c40c845d040a 0xdb40f842f98e9e) (w 0x18c1368078864f 0x2c6c1644079853a 0xf1426c42c98afa 0x14e419343298782)) (q (w 0x1e7c58d8427061a 0x125c0bf430d8afa 0x6f4192881915d2 0x1dcc3cf843f09b6) (w 0x6f6160826d002e 0x2e2193c41f0889 0x26e04d85c50bd6 0x278205cc4210799))))) (q (q (q (q (w 0xaec2ca859104fa 0x39c552421d843a 0xaee50483c681cf 0xf1a19fc13d0dd5) (w 0xeb4464434f84da 0xdb617783c686a3 0x1fda1cdc5c3102d 0xd521d6c7f30b6e)) (q (w 0x1cd42e183558b6e 0x1e3450c869e8767 0x71610481c7038a 0x23f445b814f0515) (w 0x2a408885f10bde 0x9b406f82c1030a 0x231c29f828a829f 0x17bc47e88b7088a))) (q (q (w 0xb2a1e6c1110be2 0x13841ca83a108f2 0x16c205838d0772 0xb044c7864487a3) (w 0x8421f2c0e509b6 0x17c2108c4170a9e 0x12b427043e9806a 0x105e06f8128881f)) (q (w 0x7241e984250ac1 0xca4249817f038e 0x10fc52a8ae9051e 0x1c621e9c57d09ba) (w 0x1d8c39f81c507ca 0xf9437841c5887e 0x5d42708187065e 0x1cd4204872682eb)))) (q (q (q (w 0x5bc02584e1022a 0x1ab40ba80830102 0xc9446486450bee 0xafc012408181ca) (w 0x105431982a88107 0x1c543b287790152 0x9b404180810e76 0x23ac119822908ea)) (q (w 0xfec1fb83410d0a 0x8c4249843f09b2 0x5ac22c8325038a 0xf4c1a5857d06c6) (w 0x2dc2f8408189ba 0x36418084c50152 0x1c7c3e08745100e 0xf941d440e58ed2))) (q (q (w 0x24007876f15da 0x2045a141758026 0x23ac28b80e502ea 0x15f41188493068e) (w 0xd8c0e286850a72 0x11641e983250696 0x3940ba826702d6 0x8c42498539068e)) (w 0x1a1447585170afa 0x5ac22c8325038a 0x2061e9834b06c6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(5,7121127828872801714200),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,16979255381),(13,2292152467645665339068346926399496),(15,16980074677),(16,83569393803288),(17,9335043392732535292066),(18,466984),(19,1139534412930850964),(20,23112146907228642075071820688823997985654367789076),(23,139102516584605),(24,344395664901221628494350847640416261709844),(26,1032518465439120061345619582996),(28,1148557008100139191),(30,140200686051503),(31,15099961385),(32,131404391702678),(33,12544240884268099248148),(35,9408970012502665863330),(36,1134986279256465449),(49,1491011),(50,954848893111279751),(52,954842291477291049),(55,673463561658670725436381659143),(56,76472859994753800746508297),(57,131401304367238),(58,102762421323924269040902169),(60,3456759799952352037430425803351889702669139972),(62,1148522920622260386),(63,7047444454062500708488),(64,631425892452816822490133880885),(65,3825655861),(68,8523702369),(69,102762974726246477106176019),(70,762606125262424593148619890729),(72,12580931673594418855944),(74,140202632405182),(75,1148548761762971814),(76,84627500849877976820662289),(77,25388475337673277540712452),(81,2352974932517346416969515704418323),(91,126034501646439364973371412),(92,12618104422856248451091),(98,6510092328),(101,76170185763930494244798588),(103,215426352508498191853126098952),(106,38000302700197387743761728475641357804624859570196),(112,11400340052877007552520),(115,767558490878600102642631122951),(116,2292174748450383325177172637827076),(120,140200014921903),(122,9335178513367015325856),(125,139101979844796),(127,1076466426565623952),(129,98966247579705),(135,6678158251129403940889),(140,1139532216055480360),(142,77078356034831888002777112),(143,139103321890973),(145,1603336997177827369),(146,2515281263158860604190494181310492),(148,84628386293598462681464849),(149,10404391531424638009371),(151,15100411988),(152,9371954918370355814558),(153,8302034753246813757597),(154,232759024547746369773009969159),(155,9408978994413220364461),(156,1135023667215736916),(157,9297681492834165268547),(158,869299743725289634),(160,123155503571029),(164,76472417272895487665946654),(165,626465366845568262295209091097),(167,2393564522011485238457934918426649),(168,309515538334606165947242061853),(170,215426352508435134311181918215),(172,8117288054694178029629),(179,2352969988615760482746069625782280),(181,1148557007496159389),(185,1139540462392582301),(190,77077359820568918949675170),(191,1148557007965921442),(196,84934011989955626131652640),(201,725166955476254736),(203,844309262526116190051662815249),(204,140204712886445),(206,12581165902559571255337),(207,9334921800491002609824),(208,79169669439529),(211,13134644792563807584292),(215,869283249036984348),(219,9335065932723455115348),(220,11437373169657520111635),(221,465557787297460590595076363145437876731908),(222,421992509256333629828404107502860823339033),(223,13134568224770857803817),(224,12064553466461813907462),(235,12544240880419607224340),(236,9335043399330544500896),(237,7121267467951591915677),(238,860289795288826018),(239,12080947332),(243,1324083581899038726),(244,262470492295739760873408970758),(247,100067236438150),(248,981901280825409620),(250,104465887043719),(251,100617461858341),(253,9335047913926496059420),(258,1139534415614607388),(262,11437373172956122243091),(263,864795044384989340),(264,881479806750249132256358195236),(265,12617998517),(266,102266259734690),(268,93089354384380423227908116),(269,32522225018673593348898117115159058527139943071748),(270,5131994381376608113087519202181270),(271,76471679358058055942258716),(275,7121289989798019465361),(277,37783433354946641343717405),(278,1351821),(280,9335178522162974015650),(285,767558489734897463724165423142),(287,1148557006153949346),(288,869299193432563872),(289,963876435411624088),(292,9408839377326408302754),(294,9408979012007419461791),(295,9408839372927153725590),(296,869294244757758097),(298,12885696584),(300,89464237186550213382578184),(304,277330607695589446404865884176),(317,76473265962750964663812252),(319,107598678045244541303857188),(320,767558489956258394258014412822),(322,9335065917328345809041),(323,11363464596172608667668),(327,140204712779966),(328,3514653),(332,1067456477927940244),(335,14429323348),(336,11437260579666835849238),(337,1148557006153949212),(340,93091014604860055328464916),(341,102763306875732796166021140),(343,9297978755151536250903),(344,9408839372378203242655),(349,59156893081821414896560358357039652900),(350,84931392511760914035556374),(356,9408979005406457356445),(357,3657466509065925752195006043365936717879115780),(363,12101573059248096878609),(365,1270082716897075218),(368,144295676237479092629783422816950273032236),(369,170159960996660022559138226499208536629268),(370,1139534413736353954),(371,119860593524808),(372,170160458990615973552756127524692401750033),(373,1139514621720789020),(374,11437508280944943357974),(376,14905446628856040955950),(378,58337533809459526922141820),(380,76472454251935532512182300),(384,3825639449),(385,869298644079460514),(387,32039670540121858879045636),(388,851279847053607069),(390,9408979004856500199508),(397,100617260753055),(398,76471679394124793696764063),(399,8301904132363602083868),(400,7084410015749225414812),(403,12618104422856517148694),(404,1008928926440464542),(406,15089819494550180372486),(407,83572548050968),(409,49183728018787919755362350849167785990),(411,103064911073761410653954068),(413,311992928795602618697113722910),(415,869295344940499094),(416,1148524020670759074),(420,10367340416192292880404),(423,93091014622876103441031209),(424,16783268169942781415701884447402303519),(425,138546787295301),(426,45943756446846277109841944),(427,123314344747336099095494722),(431,27039096188413661461428653334690322376466584715268),(432,869299743725363377),(434,10957618198956470353928),(437,12618104421206980812825),(438,93094261434480660910063657),(444,80273342496835),(445,30225949719762040749342724),(448,10330424401798990340103),(449,13691822212),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(454,12101501001654058950673),(457,89466672192796740263682073),(461,105560700362824),(462,16913375436),(466,1468216364308684806),(467,1468220762757849094),(468,981897982155882520),(470,139650057117748),(472,1010191111911895880212456988738),(473,684615319591223320),(474,1148555356886458546),(478,138663793022602134762685644808),(479,15053020595190753755202),(481,923326993851793540),(483,93091014622876103306788905),(484,932334193106534532),(486,19608019699749955171575437080408539156),(487,986377388634980484),(488,263427633051966916757319367289642729525668698338246673),(490,9335183010916308336692),(491,1878056575655616589),(492,28135300473104418932717606120429603590046044422160),(493,116554742792257),(498,26296424220610443178385433),(499,7822122094977765023765),(500,695798774753496626573057794068),(501,8744747586221180690580),(504,1477232909882040388),(510,140204712624300),(512,13134536697925339521029),(519,12987512183940916576288),(522,124825059254943575884357657),(523,693275741660924309344912351249),(531,140204712779935),(536,1531274456545656852),(539,7121235941654688669849),(540,1148524019664019609),(545,1540282755446259734),(548,232759024105024499357919133704),(561,9335047910077265846336),(562,12617964804669589348377),(563,12544348975607361216585),(564,58035007098547253566505014),(565,2393604138207550880198691016532009),(566,9408978992213727133853),(567,9334903777291634155541),(568,9335047858390890127381),(569,119687567288493311217205314),(571,1030001779207217815060708884487),(575,83572547723273),(582,139105067073601),(586,995412629462950000),(593,815249400700018821),(600,119860593524848),(604,116556756164692),(606,824258248282652820),(607,9334903767946725556278),(608,84626873656075871068520467),(609,693272718829866438708108140564),(610,84626873647068122326442006),(619,12544240884268099321929),(621,11437373172956055117849),(623,126039925673816749930881092),(625,93091900318794869966807076),(629,8265145769249180598430),(630,86441664383096057816621070),(631,30528771538038851413549064),(636,1130509621624430752),(638,1148555359033999519),(642,32039854985043498058178566),(644,77075773323998688860176407),(646,15237542093418975084594),(647,1032472521277227706945060118553),(648,9371810781190369230996),(649,2271892347914856037619194541916176),(650,30528992889958886600376340),(655,232759024547746369773009944598),(657,105015844151461),(658,869294245831483545),(660,11363577188362450542617),(664,1148524020133937318),(668,140204712763580),(670,869294244556046352),(673,6896281739058667973788143892611076),(696,140204511576271),(707,12101424440460393652249),(708,107599010154193512626364484),(715,15385071001765033975876),(724,17613609726801645310645872814238875652),(738,1751936540138848260),(740,1769950938648330244),(741,1787965337157812228),(743,124824616366432827151122451),(744,1823994134176776196),(745,1842008532686258180),(746,13134604257418382303300),(747,1878069770868924493),(748,139101174407328),(750,124825944559043676800860182),(753,3481873),(755,119988322751631005075972102),(763,3514649),(767,3318043),(768,103366241001619),(770,3383583),(771,100617462079638),(773,3547423),(782,3449129),(785,3547433),(786,1148522920622260288),(788,1783483730447679532),(789,555397317357814419137704059915254924689474),(790,1819512527466643500),(792,103366375415956),(794,2531609),(795,3121461),(798,115154169269907702400974868),(799,2548009),(803,3547447),(806,103065206037019005284663316),(812,3252551),(814,11363577185613537116185),(815,14610330271413866733609),(817,29319587378422851043532808),(818,1148557005482795170),(820,9335043396579886342292),(822,89463204128345290686365721),(825,84626873593025476285333521),(826,126035018231867610875183154),(827,14610298737421724516418),(828,80273342496875),(829,80273342496808),(830,80273342496868),(831,1148557008301383839),(834,1139516821281816738),(835,9371765743541136334889),(837,12544348966810663952413),(839,7121289988698373578900),(841,7121289991447286882449),(843,3514711),(845,80273342496840),(846,119688268305299409180672066),(849,954843394345042004),(853,869294238716903440),(855,864771401797632064),(857,1134987379439861884),(859,314471832295657678928018063380),(861,104465887019183),(865,7822288781492372094992),(866,118210385576000),(867,1143994578694602878),(870,3481969),(871,80273342496880),(873,963850593599782998),(874,819735405523927094),(875,684627416702812184),(876,9371810781190369296534),(877,1008926177124515936),(878,810728206269186100),(879,657604719426961424),(881,13221855397),(890,1148555358832697527),(891,287229897544375191933047832584),(914,139102919237789),(921,32038674249289998237229062),(932,84626873538978432130621448),(950,250093509127236798688449036308),(951,711649014467035166),(963,119860593524836),(974,1148555359034024095),(978,1130524467044843668),(982,84627205701972247712022536),(985,84628017399257631876653064),(989,8052963399303364416785811996065796),(995,139104999932108),(1002,119989097627488584571437060),(1008,14647012062339038109700),(1009,9408663734191759048854),(1021,14294892568),(1022,77078356052838589796892830),(1029,126037453485803870320500809),(1034,5772050456),(1041,107598678045237394344058916),(1046,139646433140805),(1050,7516880920),(1055,19948973304261589440970756),(1056,124825944586065824656539670),(1057,869298644079460476),(1059,11400641844085592465444),(1061,1148524019664150688),(1063,1148524020469334175),(1069,119989023840511190087385094),(1077,84628017358716988490416135),(1084,76169005032684438986080286),(1095,89462576903014138916315153),(1104,139102986444981),(1108,104465887043734),(1109,12618104422856248696854),(1110,3416421),(1111,29319661174406345270697992),(1112,17047486529),(1115,3383639),(1117,1481735960290443286),(1118,3383607),(1119,2547993),(1120,2393477854722759352341153754300436),(1121,287228386387037615004250775577),(1123,1540282755446104086),(1124,93694961032856553415680031),(1125,140204713017564),(1126,12544308438262644121620),(1127,762606125262424593148619759641),(1129,6443040792),(1130,140204712886460),(1132,1148557007965921461),(1133,262470492037476332790507159556),(1134,1148555358832697503),(1137,76170444072408314362691612),(1138,1148541612319826070),(1139,3416405),(1140,126034796591680911625715732),(1141,140204713017532),(1143,93694961046367352297668639),(1144,15089819494548301324294),(1145,9335047910074916995096),(1146,227806659411186194648897077268),(1148,9335043396581027332258),(1149,869294245495963796),(1150,3416373),(1151,84931318742799567664070676),(1152,2793781),(1154,10268360776),(1155,12101455969506814402628),(1157,140204511314087),(1159,732915818180908952998807633928),(1160,3481957),(1161,3514709),(1162,210474592166826171374978236436),(1165,89464237146016167670128648),(1167,1139548159779184797),(1168,703187724824897537175839735820),(1170,1139516820409262233),(1171,250082023889224098342498541576),(1172,9408978994412750389408),(1173,140204713033950),(1174,12752183459),(1175,67133234612191885598815661598680924201),(1176,1148524020133937302),(1177,1139514621721690274),(1178,959382182505381981),(1179,84626873547985631519580168),(1180,12544348966810663755801),(1181,100617461989524),(1183,29319587378422851043532822),(1184,93696104730989123407880230),(1185,84627943571747290721992712),(1186,12617949347),(1188,3481897),(1190,89464237146016167670128678),(1193,12544222866021097578525),(1194,105558821085248),(1195,117656133574742),(1196,12617996332616766767159),(1197,123157382930484),(1198,16913006689),(1199,1148555905367113890),(1200,3514697),(1202,139646366253153),(1203,3547417),(1205,2924853),(1206,529893651738219230689976533126),(1207,810733700538114069),(1208,138545982087233),(1209,106115489980583),(1210,8389501000),(1212,12101392913613734617113),(1213,98961751318580),(1214,100061262946358),(1215,138546049196104),(1216,103366375415972),(1217,1843257),(1218,76169447754543311553478708),(1219,99136086609449551411879961),(1221,3547445),(1222,5704818693),(1224,12101519022650443767878),(1225,8265123243004034801777),(1226,11400340056725499576328),(1227,89463204168877687332716569),(1228,8523620424),(1229,138546988843105),(1231,9371770247692936200340),(1232,103366375415941),(1233,90719910961286),(1234,99517749108884),(1235,103064062320870387314098201),(1236,3481929),(1237,2695449),(1238,106115020120092),(1241,79169736351753),(1242,864776896871931929),(1243,2793753),(1245,2433305),(1250,130869356172006858332340249),(1251,2352987320683521464206593913700372),(1256,105565330546713),(1262,117656267792470),(1265,84931318724783519685705748),(1268,954868681702907988),(1269,963875880957648982),(1270,139645560823848),(1271,89464237146016167200342024),(1272,84931429423264009921380372),(1273,12138209819673881657352),(1274,103367511400510442147602451),(1275,100617260621959),(1276,98962556592180),(1277,12101455965657785245703),(1278,139646433468513),(1279,1008911878036791392),(1280,9408839382822892593309),(1281,123153691705409),(1282,16912228417),(1285,12101573072442572177416),(1287,869298643609600157),(1289,869294244891959444),(1291,117654254436417),(1293,7121298995897762578577),(1295,9408663735841026490518),(1296,12544348967910376710169),(1297,7822122132367738052740),(1298,9408708775684919787665),(1299,6678158251129471049753),(1301,227806659411186194648897060872),(1302,869296994543485073),(1303,123707943731264),(1304,77076142303932107277467796),(1305,9408979009256157520034),(1306,869295345544437908),(1308,126037453485803870320500804),(1309,1148548760152293542),(1310,153521491862174761383691993096),(1311,15906472101),(1312,963857191877664901),(1313,12101573059248096681992),(1314,84628386334138555909193748),(1315,123707138424884),(1316,15906611365),(1317,13134644785966536564809),(1319,79167588868105),(1320,981897982156111924),(1321,14905446628856175190060),(1322,140204712902846),(1324,123707943714880),(1325,100617260548231),(1326,1143993478645424169),(1327,139102986404021),(1329,106115624075313),(1330,9335043399328665411732),(1332,1134975280180764713),(1333,1139531664621674661),(1334,684626311486185496),(1335,1148524020133961878),(1338,9408708777335999340706),(1340,84626873552491430371459077),(1341,1144031960680374358),(1342,12101573059248096747537),(1344,7121280982050014674960),(1345,812187196398708364145649549337),(1347,93696104730989123407650835),(1348,869295345343127702),(1349,968380035039117471),(1350,968380035039142047),(1353,19275672131033363205785930835484155924),(1355,119860593524776),(1356,1148557007630377119),(1357,140204713033823),(1359,8264952076524132671509),(1360,981897982156210240),(1361,99135643833552435346219033),(1364,9408708775685859303581),(1366,84627500849882925092773910),(1367,869283249304879120),(1368,767558489956262898957153460249),(1369,1148548761964372158),(1370,12148039828),(1371,307042983687519092713074475052),(1372,1603345246199783460),(1375,12544222866020157857817),(1376,810733705034899477),(1377,869298644079050780),(1378,1139516820879220884),(1379,1148557007630295199),(1383,2096708343687157076980366292966844686019994746247885013012),(1384,1148524020469522608),(1385,139102986404019),(1389,12101501004952929615880),(1390,84627500849882925092773908),(1392,89464237146013418421166085),(1393,138663793022593127563430887432),(1394,65893578449967793822720146),(1396,77078356061860084581908638),(1400,981902380337037398),(1401,99517748904068),(1402,2555893127108827505275501581492254),(1403,15975132587005468393480),(1405,198092471690878224163793977352),(1406,1967574491353752809556903534403592),(1407,15827743316089871400992),(1408,138546049196072),(1409,15827558634415791980552),(1411,103366375415980),(1412,100617461145637),(1413,138661677291728337520117841928),(1414,7084198277837396090905),(1418,1139548159443738781),(1419,9371648634557662142485),(1421,140204712517791),(1422,8264843990133075779605),(1426,3467926510924654703377131268278102849885487124),(1427,6288012497296733535484001506484246),(1430,2150158272886700134584116373004294),(1433,2535541386516779351824868166516756),(1434,1013431426018943123),(1435,631424985020523768239476105268),(1436,9334903780586948034588),(1437,1148557008100360354),(1440,1008923978503561365),(1441,140204712902863),(1442,16912474184),(1443,138553498525792),(1444,287234733838021525000365424713),(1446,15347943284650851598344),(1447,11400340056725499592724),(1448,15100313624),(1452,17046675521),(1453,83571272851480),(1457,2150175606465360032561456377667590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562888 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10fc574849302fd 0x396040878909ba 0x17bc08a805d0fc9 0x15f459b82c7082a) (w 0x1efc1a387dd064a 0x2c06c817b01ca 0x161422c80810ece 0x84390400b8b36)) (q (w 0x1dac2e1877c8043 0xca424987c68103 0x137421f8a5515d2 0xca43e340e58afa) (w 0xd720c3c7fd02eb 0x1fe20e2c2070416 0xff2105c80d0b86 0x170c25f42338642))) (q (q (w 0xca43fe829d0c4a 0x1f1c16e859b09ba 0x3940cc85950642 0x99e2be843f0016) (w 0x1d1a190c5c30f69 0xd7623780a90b86 0xf34088854713e1 0xf4e177835d079b)) (q (w 0x1b41ff80850de1 0x594270804b00f6 0x182c3528115098a 0x5ec34c88b712ce) (w 0x12c42e18aa080db 0x11c417b83cc80f7 0x3520b2c8250eb6 0x205c40f81d3016e)))) (q (q (q (w 0x8a4036844306fa 0xa741e988eb0a2e 0xc941198207038a 0x13740da847501ca) (w 0x170c3a380a90f86 0x3640bd830102ca 0x99c2528081096e 0x1b600584590042)) (q (w 0x1b4072c9f90fbd 0x15cc0a7400b8016 0x5fc0a482a30e32 0x1b646a82ef0b36) (w 0x1164036892d02fd 0xd340ad8a55095a 0x4641808adc80db 0x102427086b112ce))) (q (q (w 0xea4054818505ce 0x11d425081fb0962 0xa3c22c816b00da 0xd3452a84cf095a) (w 0x294411f853880db 0xa3c267806d0f12 0x207a036c34d14aa 0x52644881198b86)) (q (w 0x1e420a7c9b507a5 0xd6c118415b8642 0x3143e141658afa 0x7e4074885c818b) (w 0x45c0f0805d00a6 0x17dc10e8ab90246 0x18ec10589491222 0x34406f80dd0c72))))) (q (q (q (q (w 0x53c16880a3050e 0x83c19189b506ba 0x15f42ca82ef0332 0x5240e9856b095a) (w 0x1b40ad816514aa 0x8418082c90016 0x1b4062815b08b2 0x2c03680e50016)) (q (w 0x1284213807a81bb 0x2c03680dd0926 0x1b619c83e48017 0x131406ec6350551) (w 0x2d3c15440e98152 0x982091c0a9030a 0x7f41e8826f0472 0x26a435882a90432))) (q (q (w 0x17d44b388fd1292 0xd2408b414f8be2 0x53a0b2c2f70152 0x2a408b8ae30146) (w 0x28e02e81d30ad6 0x1ce20a7c4a51629 0x29120b5c8110582 0x27cc1dc41b58c6a)) (q (w 0x2c22c8738838b 0x83e1f484c283f7 0x10f40b7838b15f5 0x1564107809d07d6) (w 0x129418c8173029e 0x9b444a81230ebe 0x2294204805d01be 0x1374458882910c2)))) (q (q (q (w 0x14cc05b42198016 0x2a40c280d515c6 0x4a206ac1d300ba 0x8044a480d90bea) (w 0x6a43c0871114ba 0x129418c81d9032a 0x22540e980d50ebe 0x17442687bd114a)) (q (w 0x1374458882910c2 0x2c3ed83010432 0x116439a40d583f6 0xe2c57e870c83f7) (w 0xfac21e816f0352 0x217402e820f013a 0xc640b9814f0ab2 0x2244091875b094a))) (q (q (w 0x20c0fd80df04da 0x28a0fdc7d7104a 0xdac16540a3830a 0x26a4205809f015a) (w 0x17d438680b7116e 0xe840d485f10bde 0x22bc0ec8517022a 0xc640b980d902f6)) (q (w 0x28c3ad821f094a 0x20943da8897108a 0xc0442e889100ba 0x7ec40684590e6a) (w 0x15bc25a85b70fae 0x137400588b101aa 0xa62005c00b075a 0x236447583fd0876)))))) (q (q (q (q (q (w 0x35606280a38626 0x20419284b70829 0x1ea040c427051e 0x61a0b9c4930942) (w 0x1654011830b1636 0x17bc04081730332 0xb1c12a805d022a 0x10fc14e80df01aa)) (q (w 0x26d40ad857d09ba 0xa0c22c83b30146 0xbe005802f0b0a 0x56c01786650415) (w 0x164a017c00b0146 0xf5414d8081947e 0xa0c52f84a10876 0xbc45888290626))) (q (q (w 0x202017c00b09ba 0x10ec14a829b0ab6 0x2061898a5f0942 0xbc2dd85b7104a) (w 0x13942d7400b8016 0x28e02e87b2805f 0x13da06ac53f0421 0x1b6a0adc1d5072a)) (q (w 0x2620b9c4930942 0x107c46d41878302 0x15442e8892e83f7 0x8345708037024e) (w 0x58c17682a511de 0x22f4456861d09da 0x193c32886530c0a 0x60c2b9825d06d2)))) (q (q (q (w 0xde19580df058a 0x55a093c57d0f8d 0x14015866915ca 0x10f43a983830632) (w 0x16042ac809d0152 0xc2015c7c70afe 0x1fac180802b041e 0xd8c44087cf0102)) (q (w 0x2c42a84590e5a 0x53c07d87a48057 0x27405487530632 0x1164396820f01f7) (w 0x1f3c04087eb0106 0x2154015800b1102 0x3ec018414f8016 0x1f3c04087eb059a))) (q (q (w 0x53c22c872d06c6 0x1eca015c00b0056 0x1f1a07dc4150bde 0x2c015881d091a) (w 0x2c6c194892a829f 0x249c3f580230a5a 0xb0c22c872d00ba 0x66444087a7087e)) (q (w 0x1f3c12e853905de 0x22b415d4157910e 0x74c100861b11fa 0x1fac081805d0ad6) (w 0x201422c8a330e5a 0x1e9c3e7825d02ae 0x232c28b88871102 0x53c458853905de))))) (q (q (q (q (w 0x2c42a802b103a 0x40e4f184c28057 0x15ac13681d30152 0x5920a7c2c70fd6) (w 0x55e0c182cf03a6 0x37605480dd0985 0x22043e78081029d 0xc0401440818016)) (q (w 0x2a43f588870f9e 0x52c21d8ac50fd6 0x11643968081100a 0x215401584a50ea6) (w 0x2a6c20a40298016 0x37c08a85ef0a56 0x55c3f58665100a 0x1e9c3e782cf00ba))) (q (q (w 0x116439681831102 0x2074458828f064a 0x12940b987530052 0x115c00588550056) (w 0x16c31f82008017 0x1dcc38280691192 0xdbc21c81ad064a 0x8a429c857d01ea)) (q (w 0x219c0e988eb07fa 0x1912014c0170016 0x6f425b817b15fe 0x48c3a7830d0ee6) (w 0x20c014872901be 0x8fc20487cb04da 0x21c4433817f08ea 0x1e7c432886d0b6e)))) (q (q (q (w 0xa6a014c0170016 0x2002015c5d91682 0xac3f3802915a2 0x23ac1fe822f0452) (w 0x21b42db8871047e 0x2144432879f087e 0x2062014c0170016 0x2194014802b87b6)) (q (w 0x2d0a014c0170016 0x6dc0bf40818992 0x52e00b879f0102 0x1ca20a7c26d06a1) (w 0x8dc256803708b6 0xc2c499874f0ffa 0xcac0a787e7123e 0x16443b982ef0a2e))) (q (q (w 0x2040db824d0b2a 0xa743cf8869105e 0x2c00b88190afa 0xa44c1886d0296) (w 0x5c00588670f96 0x6ac04e8668806f 0x8143a782ef041e 0x260c19c806d029e)) (q (w 0x5c00588670f96 0x2a4532874e80db 0x2c433820f013a 0x3741024081802e) (w 0x1b43b981a30102 0x5c3e5886704da 0x1f9a036c9830016 0x116c394806d05ca))))))) (q (q (q (q (q (q (w 0x1b600580170f3e 0x2064040c5b910d9 0x214401b887100da 0xde014800b002e) (w 0x1f9c17c80a90061 0x1e7c21f836305ca 0x1ca43e5898309ba 0x2c014803708b6)) (q (w 0x17dc3d94031802e 0x80433f86210ee6 0x21b42dc825d10e2 0x174433898303a6) (w 0xdc400845b0e52 0x20643e588510052 0xa600580170062 0x1f9c332808110e1))) (q (q (w 0x200401888190052 0x5c005879f006e 0xdf41bf84408017 0xc61758b388053) (w 0x29e201bc9450f11 0xe8410d406d80a6 0x37607187d48103 0x38e06c81710229)) (q (w 0x110a0a5c25f111d 0x29ac01140818102 0xb3c51340239266 0x1cc41818821029f) (w 0xacc07787d303d6 0x269414a807d143e 0x114c44182770f5e 0x1144434407d90ee)))) (q (q (q (w 0x115439841578162 0x27403e87ef02ae 0x1f644f880910ee 0xe443b685530a29) (w 0x21a4446815783a6 0x1cc4180845110b2 0x58e28587d308aa 0x1ebc2de86651135)) (q (w 0x1fbc2298883112e 0x21dc404807d02c6 0x224441407d913e 0x1f643b807d08a6) (w 0x2260ae81610221 0x16a20aec0b10221 0xf84033416183c6 0x5843f082a680cf))) (q (q (w 0xb04136809f015a 0xa2c31b858e82c7 0xbf42b380b30916 0x244c34b8ace82cb) (w 0x1a2a0b9c4190bee 0x6662b280b30c9a 0x9020dbc4cb1401 0xf143e341bd848e)) (q (w 0x1582105c48f0afe 0x1fa20e4c1c70392 0x23fa106c7e7002e 0x344159810d04d6) (w 0x218a086c33f03d6 0x83e005845308ae 0x25bc0c0856d0219 0x1a1409e87510fd2))))) (q (q (q (q (w 0xbbc18b83190626 0x2b4a086c0170f46 0x25cc1b882b309d2 0x13a447c413d8686) (w 0x67e09e836f033e 0x1ba108c03510e9 0x21ec12981e9081a 0xddc20e841b07da)) (q (w 0x13a4218843315e2 0x1f410584750936 0x1e8c1428707053a 0x22843f4406f802e) (w 0x1f63e689830422 0x1bc17a856d0fd1 0x239c2f1807d09d2 0x161408b85f10bea))) (q (q (w 0xd143ba833d027a 0xa14383810d033e 0x1cac3e6885300e2 0x83c00b87a31306) (w 0x2c456287e880df 0x1cac0378017013a 0xc7a037c20f002e 0x6040868775068a)) (q (w 0xa14038870702ee 0x1e8c39587cd00de 0x1be4c1820f002e 0x145c2ea407188a6) (w 0x239c4568599086a 0x26cc23f87c880fb 0x4f602b8936821b 0x1e7a038c45b00e1)))) (q (q (q (w 0x29520cfc7a3002e 0xbec04641e9898e 0x200c00b8800811b 0x83e005886e8417) (w 0x16fc43642118b66 0x16c443642199032 0x156c156890a8437 0x257c16f83b4843b)) (q (w 0xdd41b88225042a 0x27a410fc347007a 0xae2114c79f0236 0x8764988347043a) (w 0x219411485c31032 0x844438886d08b6 0x116c4328105102a 0x8a62de820e8423))) (q (q (w 0x21bc2ad8a890431 0x1dcc1ac867f09fa 0x84439480d101b2 0x20640d1821e8467) (w 0x8de3cf886d0b7e 0x14c4280802f043d 0x1e7c43685bf1032 0x8e65078370805f)) (q (w 0x9062df88190356 0xbe005802f10dd 0x21b210cc3470431 0x16ac3a7852d0482) (w 0xbc135855b01d2 0x21bc11b87730432 0x844394879f0016 0x3f2017c03f0466)))))) (q (q (q (q (q (w 0x132c4d280e9811e 0x14042d585af12be 0x22a40fa82b303d6 0xd1c09c41eb84ee) (w 0x1f9c332886d03d6 0x84421f879f005e 0x21b2017c8670f96 0xbe01788650452)) (q (w 0x84421f84dd08b9 0xdc41b081da83d7 0xdba0fac1ab0622 0x86c43742198446) (w 0x1be21f821100de 0x206400585b510dd 0x2194017887100de 0x27425e402f83d6))) (q (q (w 0x1be08a811701a2 0x7ae0ab854f03ad 0x86e26884cd14a1 0x67e22b8453033d) (w 0x722114c00b0f71 0x216a0e4c57d0846 0xc4c01b4233814a 0x16dc3de40378f12)) (q (w 0x82436a892d0c4a 0x170c00680070022 0x9062de8228846f 0x1e4401b85bd0f71) (w 0xb0449f40378b86 0x1b5c1c880d7002a 0x11543cf876f0632 0x1ee40e48a9907fa)))) (q (q (q (w 0x8242db85bd0f7a 0x1b4c11b85c30f22 0x4433e80370482 0x7aa01bc00d000e) (w 0xdc3cd41c98162 0x44c2338b2c806f 0x19ac4b388e70bae 0x8263d787950ce2)) (q (w 0x6fc04e82970f11 0x1a242f889110226 0x70c0e384d70b2e 0x75a0e3c05d0722) (w 0x26b447886dd066e 0x71c23d848b077e 0xe8c1048587080e 0x1b5406f80cf0742))) (q (q (w 0x1e8c121805d0832 0x1e5422d84530dae 0x67c3dc85190f5e 0x115c3cf8391007e) (w 0x1c34d80370f4e 0x4433e8011001a 0x67e3c2800d000e 0x74c0e489010cb9)) (q (w 0x67c2df86ae838f 0x1e00680070022 0x3601b84530f4d 0x343d180070451) (w 0x360c58672800f 0xd8c229807b0db5 0x1c1e783c30792 0x197c02685e68023))))) (q (q (q (q (w 0x25340fe827104de 0xa5201bc1d30552 0xa4a03dc2770606 0x114c4c9419f8432) (w 0x1c1e483c3079e 0x82602e894283fb 0xdda10cc26d0501 0x1b7a114c3710a46)) (q (w 0x3d433581a914fa 0x49c254831909be 0x1b1c34d8391085a 0xf240088aa103fa) (w 0x4600383c3079e 0x44093c5bd0d65 0xf3c1e4878709ba 0x114435180070786))) (q (q (w 0x442be81268023 0xea2008c1fd0d8e 0x114c36d801108aa 0x1c1e183cf0792) (w 0xdc411282488023 0xd340d1855b06ea 0x40607e81010f3a 0xd1c37a855b0569)) (q (w 0xdd40238370824f 0x1b7c05582e8808f 0x5bc0d581b1002a 0x11c2d740158aca) (w 0x16940f78096808f 0x1a6c00a80470696 0x106436a80df070a 0x2ac2023c4570d46)))) (q (q (q (w 0x27413581730c8a 0x71c36e88fb0ac2 0x5433d89830cfa 0xe1c1bc86790712) (w 0x106436a80df0ae6 0x1dbc22b86a30aca 0xc941a082e70f3a 0x16fc55080470b5a)) (q (w 0x16c436385bd0db6 0x44578800b0d66 0x1c1e783c30792 0x16f436d8101024e) (w 0x2a842d886c70dae 0x2bc400586b30b7e 0xf0c1e783c90022 0x16341454047800e))) (q (q (w 0x239c45b8433118e 0x44c2f885ef11fa 0x159420c803f00ba 0x122c17141018162) (w 0x19ea0f7c5190722 0x1a8c34d84ad0202 0x132c3b780d908ae 0x1b5c2d886c7008e)) (q (w 0x2c35985bd0db6 0xf0c1e4801115e2 0x286a080c007079e 0x4f404e86df1462) (w 0x22ac34c89670986 0x1b5433d89830ae6 0x5408086dd14de 0x2a8422b86a30832)))))))) (q (q (q (q (q (q (q (w 0x36407e84ad0b7e 0x1b1c02384cb0ede 0x1acc2de86db0b62 0x2bc436b869b0016) (w 0xf3c1e183c90022 0x116c36d4015800e 0x2c35980150b7a 0xf0c1e4801115e2)) (q (w 0x3f2008c007079e 0x9dc50f82490996 0x130c4db81d6802b 0x78c17040478832) (w 0x37422282a7054a 0x12042b984190d3a 0x256206ec47b090e 0x154406e83a107e2))) (q (q (w 0x69c27981d5039e 0x191c45b89a91222 0x159434686830d12 0xb3410440dd8722) (w 0x152429d8b488203 0x114298413d8a96 0x1b4a0fec27714de 0x4202fc06100be)) (q (w 0x662004c4b10012 0x11cc222406185fa 0x26e04d85cb01be 0x239c4568823085d) (w 0x27f445341998ad2 0x8de1b282008413 0x90625983a10891 0x40a121c5bd114d)))) (q (q (q (w 0x98c507410384da 0x1741b289ee848f 0x2a417e82868493 0x9561798160849b) (w 0x7ea130c3f30a09 0x13dc33a81d50842 0x154c11541fb915a 0xf7c1bd422b8a9a)) (q (w 0x10c4045804d00ba 0x4440368117028e 0x2ac2fb82911226 0x1b62dc88a2809b) (w 0x16aa045c00b0fd1 0xbbc51240ff81fe 0x1fd4228808a84c7 0x22c229820c8117))) (q (q (w 0x3943f542678fea 0x125c528426784ce 0xb1c5498ac10a56 0x5ec49584750ad2) (w 0x1fb43f387bf0e3a 0x2a643b38455064a 0xd2c11883470fba 0x83429c821b0afa)) (q (w 0x1e241a083170116 0x1faa118c7f504ce 0x22c106823108a6 0x1e2411f42318fea) (w 0x8c452a821b0a72 0x3943fa808b041a 0x83411881e90fd6 0xe9a045c7f50116))))) (q (q (q (q (w 0x10244c88a0b00a2 0x22e04583ac81cb 0x22c3f5800b148d 0x7a62df808b8fea) (w 0x8363f985b10115 0x86e206817715f5 0x8c63f985bd0115 0x9c64c182678fd6)) (q (w 0xa0625a85650d6d 0x3643f9897b0435 0x1d9c02e821b8df6 0x1efc3f287e7144a) (w 0x115c0d581b70e3a 0x1e2411887eb08b6 0x28b410d423184e2 0x1f9c1ba876700ba))) (q (q (w 0x6dc38e87bf0fca 0x9c422d84570356 0x8c4507834b060a 0x6de3f482670f12) (w 0x10da10dc27302c1 0x256a118c1a51096 0x22c0db826788a6 0x99e133808a836f)) (q (w 0xe0406d81e50579 0x1faa142c5450aa6 0x132c09342878b7a 0x44c3ee876701a2) (w 0x9c402e84c301c6 0x99c3f481b70e86 0x117434689670f7e 0x22c082896f1442)))) (q (q (q (w 0x99c3f481b70e86 0x256a0dbc7e50fce 0x22c0db871d08b6 0x115c143808a836f) (w 0x89a0dbc7f3036e 0x1fda0edc1db048e 0x23320dbc1b7041a 0xa9a106c4c3136e)) (q (w 0x89e2a9841d02c2 0x24aa098c3c10261 0x63404c424789a2 0x6de0db87de8133) (w 0x1464133c5d503ad 0x9c645688e70722 0x77616e822503b9 0x1d42086c10d0225))) (q (q (w 0xa1e3f4872b0152 0x10d421983dd06f5 0xa5e00886ce851f 0x5f2003c0070f69) (w 0x28c42e42998b06 0x296a051c87b0fae 0x1f8c28840ed81da 0x243a151c277134a)) (q (w 0xa5a156c2770396 0x1caa05ec0bd018e 0x1f32063c729002e 0x1d2215dc7cb002e) (w 0xb1c20b42bd8152 0xb4622988628587 0x2bc2e5402f805e 0x19a16ec69d0142)))))) (q (q (q (q (q (w 0x15cc05c40678442 0x8e0e180228173 0x71a073c57301cd 0xb340e441c3858e) (w 0x7262b4827e838f 0x32046c5670119 0xb1c142400d859e 0x9fe2ab82988443)) (q (w 0x130a142cab5133d 0xafc2354299858e 0xb8e15f892685bf 0x11a0ccc3910331) (w 0x2ad41514047858e 0xb9e01487ba8547 0x432091c2cd0245 0xafc03c410d820a))) (q (q (w 0xa6014808080f3 0x23c2040c37f044d 0x89e08b811501b6 0x13c2e988f10981) (w 0xa2a02ac22700aa 0x89e13682c10ace 0x233a0fcc23b03f1 0xa9211dc56705fa)) (q (w 0xb8215fc2d505a6 0xa9c22283f3047a 0x22f445b846509b6 0xb4e06f857304da) (w 0x1114243847b04c1 0x22dc21980e708ca 0x17c42f788e7117a 0x159406f85730832)))) (q (q (q (w 0x150a130c0b104da 0x196442b89130d3a 0xfcc32e83a50c76 0xa9c232844503e6) (w 0x106441588bd116e 0x14c435826d0ae6 0x5c42f82610226 0xb5605880df10b2)) (q (w 0xa3c0f98b250371 0x18cc341865d0552 0x21ac089805305aa 0x216413680b104c2) (w 0x37c2b984191056 0x98600b885f0aca 0x67a147c31106e1 0x14b42ad827f0606))) (q (q (w 0x67e2d785ad09fe 0x9fe02980af0225 0x229a16ac0171689 0x74c44942e980da) (w 0xc9454942eb8fb2 0x29f44d5811285db 0x10640eb42f580b2 0xcac02e80fa85f3)) (q (w 0xc1622d873681f7 0xfc265877f01f6 0x3ee17484ad0fb2 0x15a426b88c30249) (w 0x212444d889306a6 0x9ac42041258832 0x186c45681c885d3 0x9cc0b08259039e))))) (q (q (q (q (w 0x9ce15282a10aa2 0x22ac1d083d70249 0x37c02e80cf1546 0x239c1c884190ae6) (w 0x1a5c32189a90c82 0x1f6426e83050c8a 0x85c296895e824b 0xc9452985ad0b5e)) (q (w 0x28413983a30ba2 0x17402380cf015e 0x49422d873701be 0x1ee4424889b0722) (w 0x3ec2b987d9007e 0x224c20c806d114e 0x55c2a8891480db 0x1b4229887c81f7))) (q (q (w 0x1b622b886f10be 0xa6a092c1c31125 0xa3c1bb82130a46 0x1d7456181ab0387) (w 0x224c023809d0156 0x21f443781250116 0x209c42f845308ae 0x116c39b87d900da)) (q (w 0xc244b682a280db 0x1d7400280031586 0x2740558af3052a 0x22c13b87370f72) (w 0x7845348996824b 0x34406c82b710f2 0x1a344b386230226 0xfc449812505f2)))) (q (q (q (w 0x1cdc3ec885f00ba 0x21bc229887d08b6 0x203c045827708ae 0x74c07d408b80da) (w 0x22c058889306a6 0x115c43e886f0832 0x1cdc3ec803f08a6 0x271201fc85f08b6)) (q (w 0x71c0ab868d0aa2 0x1452045c0b103a6 0x6e207dc9150aa2 0x2814444412583c2) (w 0x16dc45341b9807e 0x9ce01f8889038f 0xc1601f85b71111 0x262c08981f30cb9))) (q (q (w 0x22ac28f869912ce 0x15cc20c80df0162 0x23243bf41f384da 0x6941b88325069a) (w 0x1d74449835f104e 0x254c17780b5014a 0x262c4738289051a 0x1a6434886470c46)) (q (w 0x15b42b988491136 0x7cc39b826d0832 0xfc44487d90106 0x209a185c8a705d6) (w 0xbbc1af830d909e 0xc7e45388491136 0x484129804b05c5 0x1ee418f895d0462))))))) (q (q (q (q (q (q (w 0x12e0c880d1114e 0xbbc18682df05e1 0x12c30d88fd0512 0x2d43ae85d10322) (w 0x212444d809d0166 0x12e453826d0ada 0x9b402583531229 0x22ac05c82af1126)) (q (w 0x7cc39b82eb0616 0xfc4448419026a 0x20c2b9829d0fb2 0x135c0dd40b984da) (w 0x39c196804b06ae 0x186447388bd116e 0x1d740c8831f0c36 0x1cdc05980b5014a))) (q (q (w 0x226c32e83c70552 0x20c2b984191092 0x12dc3bf84b304da 0x224c0e9803f1112) (w 0x7aa025c7d90172 0x27d2090c4d716c6 0xe641cb85d30a0a 0x15cc20c832d122a)) (q (w 0x11dc090862b04da 0x18ec47e88b71226 0x224c0e9804b0c66 0xc1405c84b3095e) (w 0x222420c88491136 0x15b42b987d9007e 0x12e45187f50106 0x2e623a848311c5)))) (q (q (q (w 0x286c512834b1085 0x1c3c2db81ad114e 0x102405c84ef00b6 0x209c22e889310be) (w 0x10b421f87b90372 0x12c3ec803f1112 0x46c10f404b9146 0x254a08dca6f0173)) (q (w 0x1dfc3878483032e 0x6940cd81ad0eba 0xfc444841902de 0x3fc27c82688243) (w 0xd1c1ba8371044a 0x1fd4090821e81ff 0x203c45187b90236 0xb344e3404b8096))) (q (q (w 0xfc0a0411b8ada 0x228c0e388270096 0x12e0dc803f1112 0x2222090c8431301) (w 0x115443e4135807e 0x50622c886f0096 0x64622d85bd10e5 0x1e8c05cc0b91261)) (q (w 0xca427587c6832f 0x21f41fc89290336 0x64437a85ab08b6 0xd1c3d181970ab6) (w 0x4de18b81368323 0xfbc27985b9156d 0x96455189790a9e 0x22b44a489a903ae))))) (q (q (q (q (w 0x17d4244847d11ce 0x60c08b8a2b0be2 0x20cc43e82e51036 0x1741c885690f46) (w 0x11744c1808b0fd2 0x14f20cbc42d020a 0x5c440d87750b62 0x122c51581810306)) (q (w 0x1fa402e8391032e 0x41422e89830116 0x19ac5214197885a 0x1a4c383887b04e2) (w 0x15a43d183110426 0x16fc43d419b8722 0x6e40cd881a8373 0x260c04587e900ba))) (q (q (w 0x66e216810508ba 0x1fa40cd811f10f9 0x41422e89830116 0x145c133419b885a) (w 0x11d42c888e7115a 0x45c515857d0be2 0x206c0cb818310fe 0x1e8c0cd82e50ea2)) (q (w 0x1fa402e83910ad2 0x41422e89830116 0x10041834197885a 0x25e42a7822107de) (w 0x22b44d481d71546 0x17c42fa848911ce 0xe440c181171456 0x65c43e41bb80ba)))) (q (q (q (w 0x71e2438512832f 0x25e4218846707de 0x2584489800d1546 0xe4435f86bd12ce) (w 0x75c2a78588801b 0x341c885690862 0x20cc43b84dd0b7e 0x71e23d81c6801b)) (q (w 0x45c0c1819b0ea1 0x260c02e868d12ce 0x34216810508ba 0x65c216810508ba) (w 0x1c1c1288774801b 0x122c515818102e2 0x3440d819b0ea2 0x1741c887a3032e))) (q (q (w 0x11744c1808b0fd2 0x70a006c42d020a 0x21cc0cbc1ab0622 0x2c43f4809d144e) (w 0x66e40d80ab0ea2 0x66c16386311005 0x1fa404e881b0622 0x66e05587510162)) (q (w 0x27405580270ea1 0x21cc0dc887d001a 0xb3c04587e9029e 0x6e6180808a804f) (w 0x135a013c0270335 0x9c006419b8a9e 0x9e0f481b6801b 0x1fca0dbc3a115b5)))))) (q (q (q (q (q (w 0xfbc1d34027804e 0x23c41db83bb0cce 0x76c07f41098212 0x75e15f82fe8387) (w 0x7a63ad80ab0e69 0x1fc04283e300d5 0xc0c18781dd0496 0x28944ee887e80d7)) (q (w 0x6b405d805f00d6 0x30443980c30f46 0x1e8c0d68a1b08b6 0x1ae189837080bf) (w 0x78c323862303f1 0x36006886280ff 0x1aea042c0bf0195 0x77613b80cb8686))) (q (q (w 0x77403d81ed0109 0x16dc45140858f72 0x22240428531114e 0x2164078277007e) (w 0x1b3429b85271475 0x17d427881e1073e 0x8dc1de8afb038a 0x1c3c024818d0586)) (q (w 0xb1c3dc8251069a 0x50439b805d01be 0x228c2db88a70812 0x22b445b80288093) (w 0x2bec2f885ef072a 0x1dfc0bd84b7155a 0x224c45184090092 0xb1c44d885f00ba)))) (q (q (q (w 0x1cdc06f85730fb2 0x21403688890282 0xb1c0368889144e 0x5043ec8737010a) (w 0x1b61c1843c8093 0x2252042c5b11129 0x69c41241dd8b6e 0x7b613a821a83d7)) (q (w 0x94c18a814d0469 0x1d6c0ef806d073a 0x13ac194845d046e 0x1740e981231482) (w 0x5bc0b480270016 0x9f43eb82151122 0x87c135855f04ee 0xd1c49683b5007a))) (q (q (w 0x10fc26e85a307f2 0xd1c02080d1020a 0x10240ff87d68083 0x11d41b784e104a6) (w 0x23c01e806d141e 0x117452080fd0652 0x12b40b4844d0366 0x24b42d585af0ab2)) (q (w 0x3fc0b784dd068e 0x259c4a486b10a02 0x11406881150bea 0x41415982b503c2) (w 0x26cc0138301068e 0x14da022c0ff02de 0x1f443ec84090a32 0x16f4449406d8fae))))) (q (q (q (q (w 0x1b448d8891029b 0x2524366836f04a6 0x4540d985f5141e 0xae409b80d102d2) (w 0xf427f850102fa 0x13741a3892d020a 0x3fc0b789b30602 0x9f42d685ab0a4e)) (q (w 0xd1c022855b0aba 0x4dc1fe4045804e 0xa5a07fc0070d0a 0x7a205dcaf30176) (w 0x1df20bec09d146a 0x36606880d91512 0x6ce43e804b10dd 0xcea0efc4810865))) (q (q (w 0xa9c222850d0112 0x15cc26d82fb0502 0x1204136822701be 0x262c4b386470832) (w 0xaac34188b70d1a 0x6ca0f9c56d0162 0x2341ec41f98016 0x188c4c581290402)) (q (w 0x134c46e412992ce 0x8ec31a82bc83ff 0x11d42a9811a8403 0x17c447e80350552) (w 0x23a208dc0b102ba 0x57459985f10aa6 0x292414d415d8162 0x86e18988eb11b2)))) (q (q (q (w 0x3ce07c80f3052d 0x3e6013896f07cd 0x222a0a0c1410e6d 0x672110c8a50b7a) (w 0x1f3c17c85190722 0x67642a88731102 0x2072112c2110e51 0x16fc3e142319406)) (q (w 0x92e2df8720846b 0x203a12cc01710e5 0x16f440242678b7a 0x6e02d801a84d3) (w 0x28ac2f8847500f9 0x203a02dc569022e 0x16f4025407d8b7e 0x53c4024275802e))) (q (q (w 0x10b4105801708a6 0x201c045802700fa 0x1ffc4e887f90f82 0x9f623a8a3880fb) (w 0x9c335831314be 0x25f420481b91546 0x82c22988050ffe 0x1f421688070f82)) (q (w 0x9a622982688417 0x163c131c1b104c5 0x103440886e50dfa 0x4f437b85b11226) (w 0xe4428c856909ae 0x29f2140c5bd100a 0x84c1388a810cd6 0x65c1888377013a))))))))) (q (q (q (q (q (q (q (q (w 0xa0424587450356 0x200c20c85bd100a 0xe440dc802704d2 0x201c2b487c100ba) (w 0x1f4105880f0ffe 0x201203ec80d000e 0x1c7c406827508b6 0x1154401420b80fa)) (q (w 0x1f603e871f0416 0x1144401800b04cd 0x1f4400880d100a 0x1f603e880108ae) (w 0xb5c10f81b10ddd 0x16fc33587390e42 0x1c24585970b62 0x1cbc1c885190e36))) (q (q (w 0x89422d84dd11a6 0x7da105c07d08ae 0x22b413881a7013a 0x92a0fbc3910ad2) (w 0x246a125c00703ea 0x76c311847f14da 0x6fc39086bf0356 0x1c12580270b7e)) (q (w 0xe4428c871b1306 0x894397820b0e26 0x1f422b88d308b6 0x70c042420b89ba) (w 0x16fc003881f0356 0x1c0c0d581da810b 0x2dc30d814b102e 0x1f400381d30372)))) (q (q (q (w 0x70a112c0b11306 0x1c3e187db0356 0x14642df85b1044a 0x21603e820b010a) (w 0x89604285bf14b1 0x70c22b85b110e1 0x1f400382250356 0x7d411a4085810a)) (q (w 0x16c441441c3800e 0xc6c22980fc844b 0x2bcc18480050006 0x7d413b82a3052a) (w 0x7dc5a64235800e 0x207c40b881900ba 0x296c06885bf03ef 0x70c11a809d017a))) (q (q (w 0x9c13b81f508ae 0x260c03e8007010a 0x59a042c20b020a 0xe4402e84190a12) (w 0x206c36c876b0ac6 0x207c40b87471032 0x11fc5854167820a 0x26040b781b10396)) (q (w 0x59c1b0830306ee 0x22a430382b703c2 0x27413b898301d2 0x11a20b3c10500ca) (w 0x7da0e1ca890b62 0x23c06689a10606 0x59c18d81c301a2 0x82c0828983000e))))) (q (q (q (q (w 0x27403e8277010a 0x3f418d830282cf 0xc00a8285044a 0xa5457989a5000a) (w 0x414003845302ce 0x115c03e82770416 0x2c242c740038b7e 0x244437284fb000b)) (q (w 0x4f403a86891226 0x1f243e583910916 0x1d0428c84570ac6 0x82c03e80030fa2) (w 0x211c2c74003810a 0x122c126863d002b 0x207c40c851903a6 0x3f617e85670f86))) (q (q (w 0x17448d81b114c5 0x21c44288705068e 0x13d42a8854902ca 0x186c31c814b1222) (w 0x74c05b824d0b62 0x1de20b3c5670a32 0x4040b880d111ca 0xe4a026c5f7009a)) (q (w 0x9ac11585310a66 0x134310863b0516 0x219c24585b1112a 0xbf42b3816710ae) (w 0x1f2c0f787c8809b 0xbf44c1804d0fa2 0x1342df80fc809b 0x6e43a6404d9306)))) (q (q (q (w 0x1343aa87410e9e 0xc013845701f2 0xe03e820b010a 0x246a026c45310a5) (w 0x81412e80350c36 0x13402e81b91032 0xd4058802e806b 0xbe005802700e2)) (q (w 0x2c017845310e9 0xbc22982ba805f 0x114c063402f9306 0x1f422d802f006b) (w 0x1d42017c003007e 0x47c026c74f002e 0xc01f802f08a6 0x1bc0c18b0c805f))) (q (q (w 0x11fc15686210bee 0x268c04780870db2 0x13a42738065019a 0xa54583822d0446) (w 0x260c4c089a114be 0xaec13b813f00e2 0x19622d8453018e 0xc6c5208a2315e5)) (q (w 0x114c03289330c0e 0x4fc22d82770cca 0x218c0dc885280cb 0x1be15d8875018e) (w 0x207c40c81b9102d 0x2c229806e80e3 0x1c0178065004e 0xc01f807d08b6)))))) (q (q (q (q (q (w 0x116c39a400388ae 0x9c42e81b9005f 0x115c43687d71122 0x2ac0c18a2a80cb) (w 0x27dc14b40858916 0xc6c18489a10c02 0xec2043c277000e 0x10d44fd897911e2)) (q (w 0x239c2eb89a908ce 0x1df405185f10bea 0xfc042875b010e 0x114c43d80170832) (w 0x15a444b88451306 0x1f5c02e88910722 0x115c436806510ba 0xbe406c8090807f))) (q (q (w 0x2094229817d10f6 0x260c082805d007e 0x217413b87d71122 0xbc22b886d00ca) (w 0xa12001c07d0006 0x1164108402f943e 0x12040cc403f8e6a 0x5c45581410d22)) (q (w 0x2244452803f0ade 0x2174068893b0396 0x221c077887b096e 0x128c01780eb0efa) (w 0x9dc07680bb0186 0x2572017c735000e 0x1cd401786650172 0xbe13b8887000e)))) (q (q (q (w 0x1ec2d7816901d1 0xf4298821f0a02 0x9dc53781fd068e 0x1c21f895d007f) (w 0x2602032c105110e 0x1ec18180f3005a 0x21ec0a7882514de 0x1c33280f100ca)) (q (w 0xbc13b87d7110e 0x16cc13d88a2805b 0x2fc049844f0262 0xadc05e82970a06) (w 0x2c1c11780f314b6 0x1ec18189811342 0x53c4128a8b0196 0x1f5c443800710f6))) (q (q (w 0xb4452802f04ee 0x221c005899a805f 0xb601688a5005e 0x78410f816f0491) (w 0x3644b2802f8a62 0xc044b8882510ba 0xb40138887000e 0x1f5c448807d0006)) (q (w 0x8e2032c00b1146 0x8843ad8347034a 0x21b420c85b302a2 0x1f5c448800708b2) (w 0x1c3203dc88710ba 0x32c03d408583b6 0x2c451802d004e 0x221c032895d0e6a))))) (q (q (q (q (w 0x196005807d0006 0xd1c2d580410b59 0x20d418085b3114a 0x228c216885d12ba) (w 0x212020c55b0016 0x1d6c33581a5071a 0xe440a881990e6a 0x74c003885d0372)) (q (w 0x209203dc4810832 0x104436807b12e2 0x224400588a300ca 0xb401387d7110e) (w 0x722020c07d0006 0x18e448884810336 0x1cd2032c63b1226 0xa7c42e81b908aa))) (q (q (w 0xb401387d71122 0x10443d807d0006 0x106005895c805b 0x125c54b84d10ae1) (w 0x15f423685390b2a 0x1a9c207812680f7 0x170c47380d10f86 0x1d042418075127e)) (q (w 0x5ec2db87db00f6 0x1ee1c88409004a 0x1ec3b28ac713d9 0x2c043e484510f96) (w 0x1c6a03dc7d1000e 0xb403e807b08aa 0x1344266811c80f7 0x1ce439b8317024e)))) (q (q (q (w 0x842db85bd067e 0x1f40168455000e 0x2140778020810b 0x16dc39c402180fa) (w 0x1cdc010844d0072 0x214077802d0b7a 0x16dc438402180fa 0x21e4ca82a8810b)) (q (w 0x21c4437834701fd 0xcfc10385b70b7a 0x8a047c451000e 0x484335830f04fa) (w 0x16f42c38027130a 0x218441684090372 0x1c19f82070b6e 0x1ec010808f043a))) (q (q (w 0xb40ee807d005a 0x90a011c07d043a 0x2afc3a3408f8b6e 0xa8c4738a5b017a) (w 0x9c3358277029e 0x10240dc83911546 0x10fc016807d0736 0x464011807b0042)) (q (w 0x11444f48023005a 0x8da011c02d0046 0x1b1402e818f04ba 0x246068830103a6) (w 0x24e21f814f0d89 0x462051c45110a1 0x24c01380a30122 0x1ec0118021005a))))))) (q (q (q (q (q (q (w 0x24e0dc81188123 0x209c4738abf0061 0x255455185bd0cd6 0x9c0a789a1103e) (w 0x2441cd84090126 0x3cc010843f005a 0xc603d807d0046 0x9dc4d080cb0605)) (q (w 0x24e228886e8123 0x217c3bf817b1559 0x46c0bd87708147 0x6e404940bf8372) (w 0x212049c89310be 0x113401c81dd017e 0xe607b80d108a2 0xc0401c85bd0125))) (q (q (w 0x3cc0188091004e 0x1c03d80210046 0x532010c02d00fa 0xb401088750016) (w 0xc62de802c8047 0x261c137803b0665 0x25244d4828d006e 0x44c2f885f511fa)) (q (w 0xde02e856b03a6 0x21fc1a3803d01fd 0x1d7201cc81b10fa 0x3440d480370152) (w 0x229c10e8045043e 0x2c4ae813b1136 0x102401885b70072 0xc042e1807d000e)))) (q (q (q (w 0x15ac01682830042 0x2c4bf40238046 0x84016802310a6 0x257400589ea8047) (w 0x3ea018c02d0042 0x1cda01bc1570a9e 0x2c01081b308b2 0xe601680230b7a)) (q (w 0xe4395819114f5 0xb403e80210046 0x2c3e640238062 0x8c01680211602) (w 0xc6005808e8047 0x2e401f403994f6 0x19944ae803d84ee 0x8401180270072))) (q (q (w 0x86016807d000e 0x8e003803d13fd 0xe613b80ed0175 0x8e01185b11115) (w 0x21cc011800b1111 0x244458881c8047 0x4c4227403d800e 0x2074546827b0a06)) (q (w 0x260411784291162 0x24cc10a8011017a 0x2bcc15b860714b6 0x199400f803d01e6) (w 0x8c2288277000e 0x1b9400281a68023 0x1d434489131222 0x2f43a9848b027a))))) (q (q (q (q (w 0x2bcc01c8a5b0e5a 0xe442b4827701e6 0x27fa002c8810a32 0x4409a80050122) (w 0x8c42a845110ca 0x100c4834005800e 0x119c1968487077e 0x67420c89fb085e)) (q (w 0x2584489845510e6 0x20dc1c881a70d7a 0x1f3c2b581d31106 0x1401388551102) (w 0x93424580148023 0x76a00ac56b05fa 0x1c2400a87530352 0x2dc31e861b0296))) (q (q (w 0x443968a9f0602 0x1c2df8519103a 0x2204002802703a6 0x115439640118f9e) (w 0x5c43988550372 0x1f3c44080111112 0x2192008c005004e 0xb4008801588b2)) (q (w 0x7e010800300fa 0x17c41b788fd06d9 0x8dc08a826b04a6 0x87c068816f005e) (w 0x2d1c445821d068e 0x1c2c285bf103a 0x9c180888103a6 0x7c396805d000a)))) (q (q (q (w 0x1f401688550f9e 0x21ca002c0210006 0x2224005801f88a2 0x1f40088865000a) (w 0xe0018021005a 0x1caa002c0710e41 0x4643a88530372 0x862b2856310cd)) (q (w 0x225443081b90e71 0x143e140238fb6 0x1d940dc8770800b 0x163a017c779005b) (w 0x292c28e854906ce 0x23c40e386810822 0x25e455189fb0742 0x244c4d489110dca))) (q (q (w 0xe60c585690d12 0xde1c881d3006d 0xf624b84a703e1 0x217c01fc00b10a5) (w 0x17040b581f2808b 0x1ce400b804b053a 0x5c5ac804a80e3 0x5c104407590fe)) (q (w 0x1ee43f845b1116 0x11c04e8197162d 0x1ce4430845d112a 0xc03a882900f6) (w 0x1d63ed887f085a 0x734243847b05a5 0x404081820d0bde 0x159420c829d00c6)))))) (q (q (q (q (q (w 0x2c406f80170096 0x1ce403888610097 0x1a1c013887f113e 0xc14e87db00ea) (w 0x23403f862880e3 0x135c03284e30d1a 0x196136856503a6 0x8a038c07b00e1)) (q (w 0x1c2011c07108aa 0x1154038407588a6 0x1ce408787da80f7 0x9c03a888b00f6) (w 0x1c421f80030046 0x1c625783268047 0x1d6011845710e1 0x229403a80311115))) (q (q (w 0x9b403f81288063 0x101404d40758ace 0x1afc4fd83bb01aa 0x2b403a86710d32) (w 0x74c0918103013e 0x9b42b9829d00c6 0x1ee2b380df00ba 0x74c154896b034d)) (q (w 0xc4228887e80fb 0x284a011c02310e2 0x55404d40318192 0x18c03d80d5071e) (w 0x2741368123053a 0x15ac08180ad013e 0x74c03a86bf0d32 0x1d606f857300ba)))) (q (q (q (w 0x136c1538af50515 0x37c2b986450c76 0x8a03dc56704da 0x8cc32f407f8b66) (w 0x5844f7894d00a2 0x188c4c5808d09c6 0x13ec05280b50d7e 0xa74031851900fa)) (q (w 0x74c1c8826d0aca 0x1154229872c80fb 0x23e041807c810b 0x30410982290535) (w 0x2460d787530622 0x1c2417781ad1449 0x1b9401182d70b1e 0x4f448985b10cd6))) (q (q (w 0x24424584d70b2e 0x14641c887a70aca 0x220c3e7808f004e 0x106439688870006) (w 0x2204469808510e6 0xcbc06e86f6811f 0x27434982f908fe 0x18c18881970426)) (q (w 0xe4438c8565053a 0x1f401385190832 0x1c6c39889830e6a 0x163c13186ee80fb) (w 0x19ac01186e505ae 0x10bc2cb85b11226 0x1f4389848b027a 0xe4420c87350a32))))) (q (q (q (q (w 0x234c38d87190e56 0x2142b2800308b6 0x2d44047407d811e 0x115c394407d80fa) (w 0x1cb2047c45b010b 0x5603e808f002a 0x116c22a825910c9 0x10b401a407d88b2)) (q (w 0x1f43968035810a 0x1cda00ac015026a 0x1f600a872116b6 0x18c15281ed0541) (w 0xd403e4085853a 0x14ac55940358e5a 0x16fc005813480fb 0x5c5018134811f))) (q (q (w 0x115422c887310ca 0x5600a881d006a 0x24629583f5012d 0x5601a845b0029) (w 0xa7403182fb04a9 0x2572049c289006b 0x116440d8819002e 0x19204bc01508aa)) (q (w 0x18c01b81550466 0x10642b9826d053a 0x83c40a40658902 0x74c00d409b88b2) (w 0x1a4c01387070106 0x3d42ad85810a4a 0xc6412981d9094e 0x21d43d181a5124a)))) (q (q (q (w 0x2cc01b401b90f6 0x17c38340a58106 0x19ac01182d70436 0xc4c241880b0b6e) (w 0x6c02680a5004e 0x241443a887b0722 0x10b40d980170576 0x115400a80030136)) (q (w 0x11544ab401b812e 0x20c032404d802a 0x19653a8a1a80bf 0x6b4512805f004e) (w 0x1a244d4838d0e1a 0x10641c88023085e 0x1f5c44884810b66 0x540018835112e))) (q (q (w 0x1c22c8021009a 0x17e0328a24809b 0x6c00a85bd0099 0x16f442e404d812e) (w 0x6c00a804d00cb 0x542de87348037 0x6c0058737009b 0x13600d804c812f)) (q (w 0x8a04dc0970ff5 0x1cdc38c817f0b6e 0x1cd402680150e42 0x70407240a58036) (w 0x23cc50583ed00a2 0xdc0cc8ac10cd6 0x18c141808303a6 0x11d41c8871b053a)))))))) (q (q (q (q (q (w 0x26c39480a506aa 0x54001804d0e6e 0x1cbc00d8735012e 0x99403940378036) (w 0x6540b682b106e6 0x1c9a026ca0f069a 0x5200dc01b006e 0x6a01bc01b0b82)) (q (w 0x7e2028c0150b86 0xde01b845508b2 0xdc00d8a170029 0x14439a401588aa) (w 0x22bc3be4015802a 0x1f3200dc88710f6 0x23c4434037821e 0x3c004405190e6))) (q (q (w 0x3e05581ba8013 0x1ce4408a270fa1 0x135c346803915ed 0xe841d185cb0d3a) (w 0xe4405780a1019e 0x2b8201cc891008e 0x22041c27f1376 0x23e24e8b350922)) (q (w 0x22006c00d10e9 0x42408b40098026 0x17c433581150702 0x4e02e829d00c6) (w 0x83204bc0d70f59 0x135a04dc0ab0916 0xe8420c82f905ba 0x4e443640a58746)))) (q (q (q (w 0x219422988630016 0x2d6517881c8167 0x220205cc52b048d 0x1b6c3928753001e) (w 0x24ac29689330a72 0xb1400380b3004e 0x215444180150006 0x221c2df81350172)) (q (w 0x25a007c4531162 0x14e419581790312 0x133426986db0eee 0xb1412e805d001e) (w 0x2e442a80150006 0x22c444385bf026a 0x2d443987cf08a6 0x3600687cc801f))) (q (q (w 0x3c229809790a6 0x18c01c400f802a 0x225c20c80df053a 0xe62df885d00ba) (w 0x7ac2c781cf03ad 0x191c48886e5027a 0x1a2448980dd0c92 0xe8c05285c50d1a)) (q (w 0x33c05580af0142 0x255428c805d008e 0x20844128817103e 0xa744e880630072) (w 0x159420c80df0ae6 0x1f0c2df87d68073 0x5401c8002814b 0x3c00b8135014a))))) (q (q (q (q (w 0x1144028400f8166 0x3e0078457103a 0xa94042855102b5 0x5bc34781528073) (w 0x293c163825f046e 0x1a4c3e7822d0e12 0xc414a81cb04f2 0x221c00383110192)) (q (w 0x5406f8027001e 0x60411b40518006 0xe8417040a584be 0xe40e2836b0052) (w 0x22f445b8395071e 0x17c42f78afb115a 0x45412b825b0a6a 0x8c02f816f046e))) (q (q (w 0x220c14e8063168e 0xb1c06f8573110e 0x1ddc00a805d0006 0x3c013800704a2) (w 0x37c44380a50e12 0xc16380510ea6 0x5442a87cf00ba 0x2c02488810ac6)) (q (w 0x67a052c00f004e 0xc9425685af0a02 0x22f445b80390052 0x17c42f78023115a) (w 0x9c00380e30b62 0xc16380df0ae6 0x2ce2b1801500ba 0x12b42ce819f0045)))) (q (q (w 0x22dc01c8029064a 0x17bc0f088ad117a 0x61c0c083bd0be2 0x1ddc128870904be) (w 0x2940ea81cf0166 0x2204163805d0ac6 0x1c3e7800b0092 0x9c00788871106)) (w 0xc00a80df0ae6 0x146028875310aa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979735667294212),(1,54),(2,954868684319883317),(3,163),(4,14631420108),(5,2072663),(6,963886874261790745),(7,12885688372),(8,7895891057975753089065),(9,69121600278513411518386466156431278105),(10,24),(11,16979255381),(13,554661820960875314752803512328),(15,123159597285462),(16,14228103285),(17,2080894),(18,466984),(19,1474612),(20,484618917385840316845448570179328858570756),(21,116561118240852),(22,5829626037587383926809),(23,711615473925734425),(24,959372835650044061),(26,2535563662182935433296210846433284),(27,7896021668412327911449),(28,32521868206750915319426265539336045811425924685846),(30,9335047913376740253780),(31,16980295752),(32,12885696599),(33,12544240884268099248148),(34,14362312776),(35,250090185208498719256916205588),(36,1135024217039216764),(37,17614218270899345079135987768102297625),(38,42373990411243180731742029564653781126),(40,1008923420962512948),(42,8296198800007900205062366265868313),(45,42040648709793031112945639961688965128),(47,9408708771836629090449),(48,37782068178775651660480541),(49,1491011),(50,8389402696),(51,1207024624592855044),(52,954842291477291049),(53,1139516821348982944),(54,111230473059008323911024680),(55,9335016388175724199989),(56,12618104424505784590358),(57,8264956551535786393625),(58,11049004834027712364374399498989192207682499651742105958948889),(60,421967749017621098016838501415330152333316),(61,4772530995569819090252438557388883972264763412),(62,140202833731774),(63,17046675553),(64,3456776136663428424374814765077279076367122436),(65,250089579675565157978835435525),(66,51509978423460749717120252819319996420),(67,2048662035273330644375847187939336),(68,84628312538155611974737940),(69,30528513220555479965835289),(70,93091900048575593386975273),(71,123709890871453),(72,1148539964797608102),(73,28135300473103420997578003423429186484380100608004),(74,140202632405182),(75,117661971955737),(76,84628386370167902683971601),(77,20771540409080593310691008480488431641),(81,5679698658559412654551864820572182),(89,17630757450704168782725423498262738967980488761348),(91,126034501646439364973371412),(92,140204712845519),(95,42040040237508548967481075483745132566),(98,12885696552),(103,215426352508498191853126098952),(112,11400340052877007552520),(113,84628017358711491200753672),(115,93694961005834405560000519),(124,954862087518232597),(128,84627943648308485461057558),(129,19275570689272970578952772159350710292),(134,10330825230411693735956),(135,6678158251129403940889),(140,105560700387425),(145,250093206342352544623625445398),(146,11437733474670207229971),(149,10404391531424638009371),(151,15100411988),(153,8302034753246813757597),(154,16912449632),(155,1148557006153957549),(164,12885721185),(165,89464679867867338824163345),(170,215426352508435134311181918215),(172,8117288054694178029629),(174,20771540433839393469195794227499573270),(176,2150098843603716459575852614696964),(177,4427119891651573693960647503465179189317148693),(178,309521886043722871594081992733),(185,4783670477637961436540692719312803947744509972),(186,76473782471591076919165086),(191,1148557007965921442),(195,84627500849876327553220625),(201,725166955476254736),(203,1013416031178432660),(207,77077212224100530763645090),(208,79169669439529),(218,93393098526344617425813524),(219,12101501009351378804744),(222,106114617499808),(223,13134568224770857803817),(226,198092471764665200458632183816),(239,102763306875732796031778836),(243,1324083581899038726),(244,702645112270397461),(253,2556293864182445016095036379966750594044293214305956208646),(255,1148555358362935455),(256,309501936738399741272404402184),(262,19275672135992075313584050803642146836),(265,12617998517),(268,93696104730988573517619222),(269,1148557006153883796),(275,93091900066591091609247764),(280,123158188236896),(285,93091900048575593386844185),(287,1148557006153949346),(288,1967609157000026101533576614035464),(292,2048704126141471392483906901188630),(295,9408839372927153725590),(296,869294244757758097),(304,215427259165906357135845171225),(312,1032479775976023693817130065940),(313,139654889177201),(323,7896017197252722999317),(327,869299193835159709),(328,3514653),(332,84628017435285879810891796),(340,93091014604860055328464916),(356,9408979005406457356445),(357,3657466509065925752195006043365936717879115780),(360,123709285908564),(362,69824827531336),(363,12101573059248096878609),(365,1270082716897075218),(370,1139534413736353954),(371,983027758704023976658423955460),(372,124828195341047694956617750),(374,31737671386685549027807404725985550356),(378,279796514283713318458644135953),(385,869298644079460514),(398,76471679394124793696764063),(416,1148524020670759074),(423,93091014622876103441031209),(425,138546787295301),(510,140204712624300),(522,124825059254943575884357657),(536,1531274456545656852),(561,9335047910077265846336),(569,119687567288493311217205314),(586,995412629462950000),(604,116556756164692),(610,84626873647068122326442006),(621,11437373172956055117849),(631,30528771538038851413549064),(647,1032472521277227706945060118553),(657,105015844151461),(660,11363577188362450542617),(668,140204712763580),(670,869294244556046352),(738,1751936540138848260),(740,1769950938648330244),(741,1787965337157812228),(743,124824616366432827151122451),(750,124825944559043676800860182),(763,3514649),(767,3318043),(785,3547433),(788,1783483730447679532),(790,1819512527466643500),(794,2531609),(803,3547447),(817,29319587378422851043532808),(822,89463204128345290686365721),(827,14610298737421724516418),(841,7121289991447286882449),(846,119688268305299409180672066),(853,869294238716903440),(865,7822288781492372094992),(870,3481969),(881,13221855397),(921,32038674249289998237229062),(963,119860593524836),(1008,14647012062339038109700),(1029,126037453485803870320500809),(1055,19948973304261589440970756),(1104,139102986444981),(1109,12618104422856248696854),(1110,3416421),(1115,3383639),(1117,1481735960290443286),(1118,3383607),(1119,2547993),(1120,2393477854722759352341153754300436),(1123,1540282755446104086),(1139,3416405),(1146,227806659411186194648897077268),(1150,3416373),(1161,3514709),(1165,89464237146016167670128648),(1168,703187724824897537175839735820),(1178,959382182505381981),(1180,12544348966810663755801),(1184,93696104730989123407880230),(1188,3481897),(1195,117656133574742),(1198,16913006689),(1203,3547417),(1210,8389501000),(1217,1843257),(1221,3547445),(1222,5704818693),(1224,12101519022650443767878),(1228,8523620424),(1235,103064062320870387314098201),(1236,3481929),(1241,79169736351753),(1242,864776896871931929),(1251,2352987320683521464206593913700372),(1262,117656267792470),(1271,89464237146016167200342024),(1289,869294244891959444),(1293,7121298995897762578577),(1298,9408708775684919787665),(1309,1148548760152293542),(1310,153521491862174761383691993096),(1314,84628386334138555909193748),(1322,140204712902846),(1342,12101573059248096747537),(1345,812187196398708364145649549337),(1347,93696104730989123407650835),(1353,19275672131033363205785930835484155924),(1356,1148557007630377119),(1364,9408708775685859303581),(1366,84627500849882925092773910),(1367,869283249304879120),(1392,89464237146013418421166085),(1405,198092471690878224163793977352),(1408,138546049196072),(1409,15827558634415791980552),(1422,8264843990133075779605),(1426,3467926510924654703377131268278102849885487124),(1427,6288012497296733535484001506484246),(1437,1148557008100360354),(1443,138553498525792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1562888 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1afc05389670531 0x37c2b98039010a 0x10fc028845c8073 0x9c2028c015020a) (w 0x22845098135013a 0x202c0a584750396 0xb5c338866b0c46 0x84c34982c70e12)) (q (w 0x1c00a80030f9e 0x114443283910ad2 0x221c028887310aa 0x29600780270622) (w 0x5bc011805f0e11 0x19ac0098b4714fa 0x15a4003858504e2 0xb1c0828b1d0722))) (q (q (w 0x219442a80a50f9e 0x221c028887308a2 0x54001800f004e 0xddc18e87768027) (w 0x16c0b7817100d6 0x17400981350626 0x2c743a987cf058e 0x4140018391014a)) (q (w 0x9c0078007002a 0x21cc42a845110ca 0x2c9a009c88100a2 0x2741928523164a) (w 0x65c14783770426 0x26c3aa81ab0622 0x22343e8857301be 0x18c433885710ea)))) (q (q (q (w 0x114c00a8003053a 0x17a028c0211306 0x16c437880230362 0x1d5c34e84ef081a) (w 0xe8c0cb85cb03d2 0x27405780a10742 0x18c02e8047019e 0x540828003053a)) (q (w 0x4d402883910832 0x4c22b800705ca 0x1be2023c027001e 0x84c04e869305ea) (w 0x1f5c3a08311032e 0x1444c18391008e 0x115c00382e5026a 0x37c013800f0026))) (q (q (w 0x212023c003002a 0x20c2f78217117a 0x68408683250682 0x65c02f828f013a) (w 0x1f243a680230356 0x260c023885905aa 0x1c172813500a2 0x9c007801308ae)) (q (w 0xc00a80df0ae6 0xa4c17485ee808f 0x27419285230532 0x65c14783770426) (w 0x1f2c3a781ab0622 0x260c22b804710a2 0x15cc009800f004e 0x11e001801501be))))) (q (q (q (q (w 0x16e12d81cf0cd9 0xee4011839f1475 0x10342d881bd048a 0xdd41b887050606) (w 0x1c17281351436 0x9c3e5805d10da 0x4c22b8851001e 0x2b84059405f802a)) (q (w 0x68c0d8877300d2 0x16c01c832500be 0x17d445e89491352 0x260c00a80030bde) (w 0xb9409a80510042 0x21b44348047000e 0x3c01387cb10a2 0x1b0a01cc01308ae))) (q (q (w 0x17401c80e3030e 0x260c22b88510f96 0x37c009800f004e 0xe60238003002a) (w 0xa6408682510ec9 0x6040b889670d56 0x122c49c89c70d1a 0x11c01c84190156)) (q (w 0x260c00a800301be 0x1c17281350042 0x4c22b8027001e 0x4c2298457012e) (w 0x43c001400f802a 0x4e013800f002a 0x1d9409b817b05d9 0x2a6423a83fd013a)))) (q (q (q (w 0xc45083130436 0x94013800f002a 0x8c58084510f96 0x1f2c03985690b6e) (w 0x943e687d708a2 0x9c00784dd002a 0xb1c01240218026 0x63450d86f0804b)) (q (w 0x67a01cc16f030a 0xe5401182cb024a 0x224425684b5095e 0x1ac42de84e1112e) (w 0x17d44b388bd1352 0x2641208afb0bde 0xa7403180590816 0xc01280df000e))) (q (q (w 0x10fc22e800b0092 0x137400a81050042 0x7ea023c027001e 0x152c2a78405075e) (w 0x1ac4463844509c2 0x259c25b83a3116e 0x6c12085f10bde 0x17455685630efa)) (q (w 0x225c3eb88910a7a 0x16f400dc43f09ba 0x15cc14e8063008e 0x124001802501be) (w 0x8421f845d0016 0x3c26e8015020a 0x16f43ad4047804e 0xe4023848500a3)))))) (q (q (q (q (q (w 0x11740058049000e 0x540828021087e 0xe6013800f09ba 0x117400580510091) (w 0x540828021087e 0x146013800f09ba 0x117400585bd0091 0x540828021087e)) (q (w 0x16e013800f09ba 0x10542398a870b95 0x7941ca838f117a 0x102c51e8afb0bde) (w 0x224400d805d155a 0x121402d88970fae 0xe41928051030a 0x37c2b9829d00c6))) (q (q (w 0x2c0248003004a 0x414010843f08ba 0x9c00784dd002a 0x19140b78b028037) (w 0xc9429182a506ee 0x11c37189348073 0xdc41b7816f0446 0x157c34989b30072)) (q (w 0xc414a821304d6 0x9400d83110192 0x10fc2b980df08ba 0x41400180070042) (w 0x3c26e8027002a 0xe8445d81b68037 0x6c02040218966 0x540018037001e)))) (q (q (q (w 0x4a012c00f004e 0x6c0628025087e 0x6e42e8013801e 0x54001810f0f91) (w 0x96009800f004e 0x3e00785bd0035 0x214400dc45110a5 0x217c00b8024804f)) (q (w 0x217a00bc013001e 0x4c00b80270016 0x35c05f400f801e 0x12009c2c1005a) (w 0x215c0098a990b86 0x9c00d8003020a 0x54007800b0f92 0x21740118585008a))) (q (q (w 0xfc22988548027 0x114c42a89990026 0x2c4ee4013807e 0x1d440c28086802f) (w 0x115c037401b850e 0x2c00b802590e6 0x5e0078015020a 0x414007800b0049)) (q (w 0x6c4394025802a 0x1bc24c84a500ba 0xb04136817f0f9a 0x21d43d180130006) (w 0x41400782830016 0x6e00b8023002a 0x17dc08b805d0f99 0x1d4417b828b0c76))))) (q (q (q (q (w 0xc160826d050e 0x63c43a856b0026 0x6c40d845710e6 0x41400782830016) (w 0x5d459d401b802a 0x115c00d82c9094a 0x8c2be800b0f46 0x13740124017802e)) (q (w 0x54082801708ba 0x125c2538008802f 0x114c25c88648037 0x1f3a012c01708a2) (w 0x22c3eb40278116 0xb042db80319122 0x4c00a8003001e 0x9c4404037804a))) (q (q (w 0xb0401280370073 0x4c00a8003001e 0xe2012c01708a6 0x114c00980030582) (w 0xde0078015002e 0x11d459d84d30ec9 0x291448980d70086 0x143c29485f10c76)) (q (w 0x940118007002e 0xb0404580370162 0x4c00a8003001e 0x170c00d875a8073) (w 0xe417782f70b2a 0x9401180b90afa 0xe601b800f002e 0x2a0c4c883f309c1)))) (q (q (q (w 0x209402a84090cce 0x18c54c8463136a 0x2c00182c1053a 0x5c01280230172) (w 0x1a344b380390722 0x239c35386891352 0x2c401b84750086 0x2e009800f002a)) (q (w 0xb43a080d70989 0x259c00182c10116 0x2c423a80430d1a 0x2c009800f002a) (w 0x94011857d0b2a 0x2e42be85950036 0x2e00b80250046 0xe4005823f0f85))) (q (q (w 0x4c00182c10116 0x540128023000e 0x35c0da400b801e 0x134c17787790a52) (w 0x5fc59d8595103e 0x52200dc0b10afa 0x2a6408c4039847e 0x22441928a930ef2)) (q (w 0x13343aa8a55030a 0xe429c8787092e 0xdc005801b08ea 0x3c16080b10ada) (w 0x2e400380150006 0x2e00b80250046 0x1f2c00dc05d010d 0xf407c874f030a))))))) (q (q (q (q (q (q (w 0xc160826d0506 0x8c05c8013002a 0x219c2298865004a 0x3c00b84510016) (w 0x4c0bf802a8027 0x8c003800b10ca 0x5c2298451004a 0xaa408382a68017)) (q (w 0x186c30c88fd117a 0x174160826d13de 0x5e07082a88027 0x402012c2c11181) (w 0x5843f082a7117e 0x9b414e80630c52 0x9c42a402b8582 0x257411840279102))) (q (q (w 0x14c00b40378016 0x24c1534039815a 0x159c13686471316 0x19c02c885c807b) (w 0x177c16d858f0b7a 0x6400085c50bfa 0x50c06b80d301b6 0x1b9c08b81111242)) (q (w 0x18ec4c585f70522 0x159c11d82fd090a 0xb04136829d00c6 0x61400780a90006) (w 0x1743ec4001802a 0x66005885f002a 0x21bc00c83530cc5 0x2c00182c10002)))) (q (q (q (w 0x219200cc00f002a 0x114c013403f85a2 0x25040f38011004f 0x514096820305b2) (w 0x17842fd861300ce 0x5944c687e10b92 0x10c42a2854b0836 0x36c01f848b00c2)) (q (w 0x80408980d701a6 0x2a4082829d00c6 0x17dc31988bd05fa 0x8ec31d89130522) (w 0x9b40058019026a 0x54001800f0582 0x15c41f89408023 0x4b4033820305b2))) (q (q (w 0x50c0a385e10bf6 0x35c06d810b0fc2 0xbf4054829d00c6 0x18ec1488633117a) (w 0xfe160826d0476 0x8f441f805d12e9 0xfc15382190066 0x106c20e801d02ca)) (q (w 0x18421885450a96 0x2a414e80630916 0x18ec4898633117a 0x3c160826d0476) (w 0x1f2a00ec0150006 0x4400e885100ba 0x540058019026a 0x4422b801e8023))))) (q (q (q (q (w 0x224c00d87d88023 0x2a400182c104da 0x442f8185001e 0x600880150016) (w 0x224c160808b0fb1 0x54007800b10be 0x1144005886f0006 0x4426e80368023)) (q (w 0x5e02e80168033 0x5c124809f0069 0xb0413680d702f6 0x6c47e834e8037) (w 0x734015401b8be2 0xcc419a8545083a 0x5ec54989c702ba 0x2c42b382c101ae))) (q (q (w 0x1514040401d8902 0x14a404681df05e6 0x17bc47e88e7117a 0xb0413681010be2) (w 0x1dca00fc0b10ace 0x269c218402b805e 0xbe058898d03a2 0x132019c07f0021)) (q (w 0x16bc127844f0756 0xd3426981950ab2 0x7c3bc80d103fe 0xb04136802f003a) (w 0x1c00a8003001e 0x1f44240888d10ae 0x114400888670eaa 0x64c39d401d8066)))) (q (q (q (w 0x45c06b8059155e 0x7e1b1816f0222 0x16bc129852700d9 0x2c1a684d306e6) (w 0x35c0bd88f4805f 0xbbc00f802f005a 0x259c4c586cd044e 0xe44021868d0d12)) (q (w 0x3c16080b10902 0xcc00a80110006 0x1f2422887cb003a 0xe400d8aac803f) (w 0xb0413680d702f6 0x22c2de886c8037 0xb0400e801f00ca 0x11440088003001e))) (q (q (w 0x60008019002a 0x5400182c1004d 0x11444324011801e 0x600084530022) (w 0x214c00a84570019 0x255c43e400d8002 0x400688730016 0x17bc01d85dc8003)) (q (w 0x36c0278115038a 0x44431a8226801b 0x57c09540118582 0x1e417384210b9e) (w 0x58c2ff810303a2 0xa7403186290c5a 0xa9c0f184db116e 0x9b406f8573117a)))))) (q (q (q (q (q (w 0x38411d40198582 0x115c428401d8152 0xb0442a87c904c2 0x400a8003001e) (w 0x1ccc153401f8b7a 0xcc419a82fb117a 0x3401280110bde 0x1dc2068177021a)) (q (w 0x1be43e982c104da 0x223400c400d8eca 0xbcc2c5800d016e 0x17bc47e822705f6) (w 0x159c2b9810d0be2 0xb0406f89b3003a 0x5dc382400d84da 0x3451e80118162))) (q (q (w 0x24420981e11366 0xc9426480df0582 0x1403e834d0056 0x45200cc1050b7e) (w 0x28944d9800d0022 0xc5401586450bee 0xd041a681ab09b6 0x1f42558005064a)) (q (w 0xb0408283c10796 0xc06f800b001e 0x16c401185bf000e 0x115c00a8001003e) (w 0x219c00b87ca800f 0x8340308740801b 0x23c07c800d0832 0x9b41418475000e)))) (q (q (q (w 0x159c00180df0582 0x54000801f001e 0x2234025400788ae 0x22aa008c2c10116) (w 0x1a4403d84db0112 0x9c40b986410be2 0x3400887d10fa6 0xb04136829d00c6)) (q (w 0x362b380df0ae6 0x242c783e302b1 0xe84165845f08c2 0x4cc22383ff0032) (w 0x13d425685490a9e 0x1a6435f86e70052 0x1740e9803d0ce2 0x1f2c43481ab0a32))) (q (q (w 0x27c05680f910ce 0x14006809d0162 0xa0c082829d00c6 0x159c06f85730582) (w 0x1c2d885bf0b7a 0x3c00080150006 0x115c00f85b10046 0xd40098248800b)) (q (w 0xe8433b84610b1e 0x153c0aa84470b96 0x6fc27a838f0a92 0x1a6435f86e70052) (w 0xe40e9809f007a 0xa740318519002e 0x37c2b982c104da 0x220c3e788810ace))))) (q (q (q (q (w 0x3c2de801f000a 0x1600080150006 0x13ea003c00b04e6 0x146c1c7866b115a) (w 0x1c42e586770596 0x18c45e88b701ce 0x842048573053a 0xbbc55480a28013)) (q (w 0x18cc48d834f04a6 0x1c00485ef0c32 0x48c413809f0eba 0x170c00b803903a6) (w 0x224c2b587d900ba 0x1409a885f1136 0x2c00782c104da 0xc00a800101be))) (q (q (w 0x1400588a2800b 0x2600287d6800f 0x4ba005c5b3000d 0x3c16088870062) (w 0x2c0028003002a 0x2e002885d0046 0xd3424a84d50129 0x17043be882500ea)) (q (w 0x1d6c22b88870036 0xc402e886d003a 0x9b400488971122 0xc06f800f0582) (w 0x40058007000a 0x2885d002a 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h64 h92 h115 h116 h122 h124
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u114 := (R u124 (R u116 (R u115 Z2675 115) 116) 124)
  have u120 := (R u124 (R u116 (R u115 Z2678 115) 116) 124)
  have u100 := (R u124 (R u116 (R u115 Z2681 115) 116) 124)
  have u84 := (R u124 (R u116 (R u115 Z2682 115) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u44 := (R u108 Z2223 108)
  have good : Claims4 f s1562888 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4054,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1015 u52 52),Z2016,Z3456⟩,⟨⟨Z402,(R Z4133 u114 114),Z402,Z402⟩,Z1282,Z2341,Z3696⟩,⟨Z562,Z1524,(R u116 (R u115 Z2627 115) 116),Z3905⟩,⟨Z788,(R u37 (R u1 Z1678 1) 37),(R u121 Z3138 121),Z3980⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4073,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1086 21),(R u57 Z2080 57),Z3514⟩,⟨⟨Z463,Z4161,Z463,Z463⟩,Z1362,Z2372,Z3752⟩,⟨(R Z612 u92 92),Z1546,Z2778,Z3925⟩,⟨Z812,Z1770,Z3237,Z3997⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4093,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1156 85),(R Z2191 u44 44),Z3574⟩,⟨Z497,Z1397,Z2401,Z3810⟩,⟨Z678,Z1583,(R u57 Z2918 57),(R Z3943 u84 84)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1889 101),(R u64 Z3280 64),(R Z4018 u84 84)⟩⟩,⟨⟨⟨Z178,(R Z4113 u100 100),Z178,Z178⟩,Z1206,(R u37 Z2278 37),Z3644⟩,⟨Z525,(R u85 Z1481 85),(R Z2457 u44 44),Z3876⟩,⟨Z743,Z1605,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3961⟩,⟨Z936,(R u37 Z1915 37),Z3375,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4059,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1061 85),Z2028,Z3465⟩,⟨⟨(R u1 Z417 1),Z4139,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1310,Z2347,Z3712⟩,⟨Z567,Z1532,(R u37 (R u21 Z2716 21) 37),Z3909⟩,⟨Z793,(R u101 (R u65 Z1704 65) 101),(R u64 Z3172 64),Z3984⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4078,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1106 85),(R u121 Z2106 121),Z3521⟩,⟨Z471,Z1366,Z2377,Z3760⟩,⟨Z622,Z1558,(R Z2829 u51 51),Z3929⟩,⟨Z817,(R u115 Z1808 115),(R (R Z3258 u123 123) u128 128),(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4099,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1168 85),(R Z2195 u44 44),Z3598⟩,⟨Z504,Z1405,Z2416,Z3825⟩,⟨Z701,Z1587,(R u57 Z2923 57),Z3947⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1894 101),Z3319,(R (R Z4022 u84 84) u100 100)⟩⟩,⟨⟨⟨Z287,Z4118,Z287,Z287⟩,(R (R Z1231 u84 84) u120 120),(R u37 Z2296 37),Z3652⟩,⟨Z533,(R u85 Z1488 85),(R u108 Z2474 108),Z3880⟩,⟨Z757,Z1627,(R u57 Z2954 57),Z3965⟩,⟨(R Z962 u51 51),(R u101 Z1939 101),Z3408,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1068 85),Z2035,Z3495⟩,⟨⟨(R u65 Z437 65),(R (R Z4144 u114 114) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1314,Z2359,Z3718⟩,⟨(R Z588 u44 44),Z1538,(R u101 (R u85 Z2742 85) 101),Z3917⟩,⟨Z804,Z1726,(R (R Z3205 u122 122) u128 128),Z3988⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4082,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1111 85),(R Z2139 u44 44),Z3545⟩,⟨Z475,Z1384,Z2386,Z3764⟩,⟨Z648,Z1565,(R u64 Z2861 64),Z3934⟩,⟨Z823,Z1822,(R u64 Z3266 64),Z4008⟩⟩,⟨⟨⟨Z151,(R Z4103 u100 100),Z151,Z151⟩,Z1180,(R u124 (R u108 Z2252 108) 124),Z3615⟩,⟨Z512,Z1447,Z2425,Z3833⟩,⟨Z714,Z1592,(R u57 Z2927 57),Z3951⟩,⟨Z897,(R u101 Z1901 101),Z3325,(R (R Z4026 u84 84) u114 114)⟩⟩,⟨⟨⟨Z334,Z4123,Z334,Z334⟩,(R u57 Z1245 57),(R u101 Z2317 101),Z3660⟩,⟨Z550,Z1501,Z2560,Z3896⟩,⟨Z778,(R (R Z1655 u92 92) u128 128),(R u57 Z3012 57),(R Z3969 u100 100)⟩,⟨Z990,(R u37 Z1960 37),Z3433,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4068,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1078 21),(R u57 Z2067 57),Z3508⟩,⟨⟨(R u65 Z449 65),(R Z4155 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1339 u122 122),Z2367,Z3724⟩,⟨(R u108 Z595 108),Z1542,Z2764,Z3921⟩,⟨Z808,Z1732,(R (R Z3210 u122 122) u128 128),(R Z3993 u100 100)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4086,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1130 21),(R Z2143 u44 44),Z3568⟩,⟨Z481,(R (R Z1392 u92 92) u123 123),Z2391,Z3778⟩,⟨(R Z668 u69 69),Z1572,(R u57 Z2914 57),Z3939⟩,⟨Z830,(R (R Z1843 u44 44) u52 52),(R u64 Z3273 64),Z4014⟩⟩,⟨⟨⟨Z159,(R Z4108 u100 100),Z159,Z159⟩,Z1193,(R u124 (R u108 Z2265 108) 124),Z3620⟩,⟨Z519,(R u21 Z1461 21),Z2430,Z3861⟩,⟨Z723,Z1598,(R u121 Z2940 121),Z3956⟩,⟨Z906,(R u37 Z1907 37),Z3337,(R Z4032 u84 84)⟩⟩,⟨⟨⟨Z359,Z4128,Z359,Z359⟩,(R u121 Z1268 121),Z2333,Z3666⟩,⟨Z558,Z1517,Z2566,(R Z3900 u84 84)⟩,⟨Z783,Z1659,(R u57 Z3117 57),(R Z3973 u114 114)⟩,⟨(R Z1011 u52 52),(R u101 Z1998 101),Z3439,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4055,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1050 21),Z2017,Z3458⟩,⟨⟨Z403,Z4135,Z403,Z403⟩,Z1288,Z2342,Z3707⟩,⟨Z564,Z1527,(R u116 (R u115 Z2630 115) 116),(R Z3906 u100 100)⟩,⟨Z789,(R u101 (R u65 Z1692 65) 101),(R u121 Z3144 121),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4074,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1103 85),(R u121 Z2093 121),Z3515⟩,⟨⟨Z465,(R Z4163 u120 120),Z465,Z465⟩,Z1363,Z2373,Z3756⟩,⟨Z618,Z1547,(R (R Z2800 u114 114) u120 120),Z3926⟩,⟨Z813,Z1774,Z3251,Z3998⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4094,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),(R Z2192 u44 44),Z3577⟩,⟨Z499,Z1399,Z2406,Z3816⟩,⟨Z694,Z1584,(R u57 Z2920 57),Z3944⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1890 101),(R u64 Z3284 64),(R Z4019 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4114,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1216,(R u37 Z2285 37),Z3645⟩,⟨Z528,(R u85 Z1482 85),(R u108 Z2462 108),Z3877⟩,⟨Z747,Z1606,(R u57 Z2951 57),Z3962⟩,⟨Z941,(R u101 Z1935 101),Z3395,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),Z2029,Z3467⟩,⟨⟨(R u1 Z421 1),Z4140,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1311,Z2348,Z3713⟩,⟨Z570,Z1533,(R u37 (R u21 Z2719 21) 37),(R Z3910 u114 114)⟩,⟨Z794,Z1712,(R u64 Z3173 64),Z3985⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4079 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1107 85),Z2112,Z3522⟩,⟨Z472,Z1367,Z2380,Z3761⟩,⟨(R Z642 u5 5),Z1559,(R u115 Z2849 115),Z3930⟩,⟨Z819,(R u115 Z1811 115),(R (R Z3259 u123 123) u128 128),(R Z4002 u114 114)⟩⟩,⟨⟨⟨Z141,Z4100,Z141,Z141⟩,(R u85 Z1169 85),Z2196,Z3602⟩,⟨Z505,Z1406,Z2418,Z3827⟩,⟨Z707,Z1588,(R u57 Z2924 57),Z3948⟩,⟨Z883,(R u101 Z1895 101),Z3321,(R Z4023 u84 84)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4119,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1235,Z2299,Z3653⟩,⟨Z544,(R u85 Z1490 85),(R Z2485 u128 128),Z3881⟩,⟨Z771,Z1634,(R u57 Z2955 57),Z3966⟩,⟨(R u115 Z980 115),(R u101 Z1941 101),Z3412,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4065,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1069 85),Z2046,Z3500⟩,⟨⟨(R u65 Z441 65),(R Z4146 u114 114),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1336 u92 92) u122 122),Z2361,Z3719⟩,⟨(R Z589 u44 44),Z1539,(R u101 (R u85 Z2745 85) 101),Z3918⟩,⟨Z805,Z1727,(R (R Z3206 u122 122) u128 128),Z3990⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4083,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1112 85),(R Z2140 u44 44),Z3563⟩,⟨Z478,(R (R Z1389 u92 92) u123 123),Z2387,Z3774⟩,⟨Z650,Z1566,(R u64 Z2874 64),Z3935⟩,⟨Z825,(R (R Z1839 u44 44) u52 52),(R u64 Z3267 64),(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z155,(R Z4104 u100 100),Z155,Z155⟩,Z1182,(R u124 (R u108 Z2255 108) 124),Z3616⟩,⟨Z515,(R u21 Z1449 21),Z2427,Z3835⟩,⟨Z718,Z1595,(R u57 Z2928 57),Z3952⟩,⟨Z898,(R u101 (R Z1904 u69 69) 101),Z3327,(R Z4028 u84 84)⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4124,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1248 57),(R u101 Z2322 101),Z3661⟩,⟨Z554,Z1507,(R Z2562 u52 52),Z3897⟩,⟨Z780,(R Z1656 u128 128),(R u57 Z3015 57),Z3970⟩,⟨Z992,(R u37 Z1969 37),Z3434,(R Z4046 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4069,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),(R u57 Z2070 57),Z3509⟩,⟨⟨(R u65 Z450 65),Z4158,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1340 u92 92) u122 122),Z2369,Z3733⟩,⟨(R u108 Z598 108),Z1543,Z2765,(R Z3922 u84 84)⟩,⟨Z809,Z1735,Z3211,(R Z3994 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4087 u114 114),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),(R u108 Z2156 108),Z3569⟩,⟨Z488,(R Z1393 u123 123),Z2394,Z3780⟩,⟨(R Z669 u69 69),Z1577,(R u57 Z2915 57),Z3940⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1844 u44 44) u52 52),(R u64 Z3274 64),Z4015⟩⟩,⟨⟨⟨Z160,(R Z4109 u100 100),Z160,Z160⟩,Z1195,(R u124 (R u108 Z2268 108) 124),Z3632⟩,⟨Z520,(R u21 Z1467 21),Z2432,Z3866⟩,⟨Z724,Z1599,(R u121 Z2941 121),(R Z3957 u120 120)⟩,⟨Z926,(R u37 Z1908 37),Z3339,(R Z4033 u84 84)⟩⟩,⟨⟨⟨Z360,(R Z4129 u120 120),Z360,Z360⟩,(R u121 Z1271 121),Z2335,Z3668⟩,⟨Z559,Z1518,(R Z2567 u52 52),Z3901⟩,⟨Z784,(R u37 (R u1 Z1666 1) 37),(R u57 Z3118 57),Z3976⟩,⟨(R Z1012 u52 52),(R u101 Z1999 101),Z3445,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4056,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2022,Z3460⟩,⟨⟨Z404,Z4136,Z404,Z404⟩,Z1299,Z2345,Z3708⟩,⟨Z565,Z1529,(R (R u115 Z2646 115) u123 123),Z3907⟩,⟨Z790,(R u101 (R u65 Z1698 65) 101),Z3158,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4075 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1104 85),(R u121 Z2096 121),Z3517⟩,⟨⟨Z469,(R Z4164 u120 120),Z469,Z469⟩,Z1364,Z2374,Z3758⟩,⟨Z619,Z1553,(R (R Z2802 u114 114) u120 120),Z3927⟩,⟨Z815,(R Z1788 u51 51),Z3252,Z3999⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4095 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1159 85),(R Z2193 u44 44),Z3578⟩,⟨Z501,Z1400,Z2413,Z3817⟩,⟨Z696,Z1585,(R u57 Z2921 57),Z3945⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1891 101),Z3317,(R Z4020 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4115,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,Z1222,(R u37 Z2287 37),Z3649⟩,⟨Z531,(R u85 Z1484 85),(R u108 Z2468 108),Z3878⟩,⟨Z749,(R u64 Z1615 64),(R u57 Z2952 57),(R Z3963 u84 84)⟩,⟨Z944,(R u101 Z1936 101),Z3401,(R Z4038 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4061 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),Z2030,Z3488⟩,⟨⟨Z429,(R Z4142 u114 114),Z429,Z429⟩,Z1312,Z2353,Z3715⟩,⟨Z586,Z1536,(R u37 (R u21 Z2720 21) 37),(R Z3914 u120 120)⟩,⟨Z795,Z1723,(R u64 Z3174 64),Z3986⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4080 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1108 85),Z2117,Z3524⟩,⟨Z473,Z1378,Z2382,Z3762⟩,⟨(R Z644 u5 5),Z1560,(R u115 Z2850 115),Z3931⟩,⟨Z820,(R Z1813 u100 100),(R (R Z3260 u123 123) u128 128),Z4006⟩⟩,⟨⟨⟨Z149,Z4101,Z149,Z149⟩,(R u85 Z1170 85),(R u108 Z2203 108),Z3610⟩,⟨Z507,Z1408,Z2420,Z3829⟩,⟨Z708,Z1589,(R u57 Z2925 57),(R Z3949 u100 100)⟩,⟨Z894,(R u101 Z1896 101),Z3322,(R Z4024 u84 84)⟩⟩,⟨⟨⟨Z300,(R Z4120 u120 120),Z300,Z300⟩,(R u57 Z1239 57),(R u101 Z2304 101),Z3656⟩,⟨Z546,(R u85 Z1493 85),(R Z2511 u51 51),Z3882⟩,⟨Z775,Z1640,(R u57 Z2956 57),Z3967⟩,⟨(R u115 Z982 115),Z1958,Z3422,(R Z4042 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4066,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2058 u100 100) u120 120),Z3501⟩,⟨⟨(R u65 Z443 65),(R Z4147 u114 114),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1337 u92 92) u122 122),Z2362,Z3721⟩,⟨(R Z590 u44 44),Z1540,(R u101 (R u85 Z2746 85) 101),Z3919⟩,⟨Z806,Z1728,(R (R Z3207 u122 122) u128 128),Z3991⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4084,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1128,(R Z2141 u44 44),Z3564⟩,⟨Z479,(R (R Z1390 u92 92) u123 123),Z2388,Z3775⟩,⟨Z656,Z1570,(R u64 Z2879 64),(R Z3936 u120 120)⟩,⟨Z826,(R Z1841 u52 52),(R u64 Z3268 64),(R Z4010 u120 120)⟩⟩,⟨⟨⟨Z156,(R Z4105 u100 100),Z156,Z156⟩,Z1187,(R u124 (R u108 Z2259 108) 124),Z3618⟩,⟨Z516,(R u21 Z1452 21),Z2428,Z3840⟩,⟨Z720,Z1596,(R u57 Z2929 57),(R Z3953 u114 114)⟩,⟨Z899,Z1905,Z3328,(R Z4029 u84 84)⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z4125 u114 114),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1251 57),Z2329,Z3663⟩,⟨Z555,Z1511,(R Z2563 u52 52),Z3898⟩,⟨Z781,(R (R Z1657 u92 92) u128 128),Z3105,Z3971⟩,⟨Z1000,(R u101 Z1985 101),Z3436,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4070,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1081 21),(R u57 Z2074 57),Z3510⟩,⟨⟨Z459,Z4159,Z459,Z459⟩,Z1341,Z2370,Z3742⟩,⟨(R u108 Z604 108),Z1544,Z2770,Z3923⟩,⟨Z810,(R (R Z1761 u100 100) u114 114),(R u64 Z3221 64),Z3995⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4088 u114 114),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1140 21),(R Z2168 u122 122),Z3570⟩,⟨Z491,Z1395,Z2395,Z3782⟩,⟨(R Z670 u69 69),Z1580,(R u57 Z2916 57),Z3941⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1873 37),(R u64 Z3278 64),Z4016⟩⟩,⟨⟨⟨Z161,(R (R Z4110 u100 100) u120 120),Z161,Z161⟩,Z1200,(R u108 (R Z2271 u100 100) 108),Z3635⟩,⟨Z521,(R u85 Z1475 85),Z2435,Z3868⟩,⟨Z734,Z1600,(R u121 Z2943 121),Z3959⟩,⟨(R (R Z932 u84 84) u114 114),(R u37 Z1910 37),Z3341,Z4034⟩⟩,⟨⟨⟨Z378,Z4131,Z378,Z378⟩,(R u121 Z1274 121),Z2336,Z3670⟩,⟨Z560,Z1519,(R u116 (R u115 Z2624 115) 116),Z3902⟩,⟨Z786,(R u37 (R u1 Z1672 1) 37),(R u121 Z3132 121),(R Z3977 u120 120)⟩,⟨(R Z1013 u52 52),(R u101 Z2000 101),Z3446,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4057 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),Z2023,Z3463⟩,⟨⟨Z405,(R Z4137 u120 120),Z405,Z405⟩,Z1309,Z2346,Z3710⟩,⟨Z566,Z1530,(R u37 (R u21 Z2710 21) 37),Z3908⟩,⟨Z792,(R u101 (R u65 Z1703 65) 101),Z3166,Z3983⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4077,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1105 85),(R u121 Z2102 121),Z3519⟩,⟨⟨Z470,Z4167,Z470,Z470⟩,Z1365,Z2375,Z3759⟩,⟨Z621,Z1554,Z2806,(R Z3928 u100 100)⟩,⟨Z816,(R Z1791 u51 51),Z3257,Z4000⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4096 u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1166 85),(R Z2194 u44 44),Z3579⟩,⟨Z502,Z1402,Z2414,Z3823⟩,⟨Z697,Z1586,(R u57 Z2922 57),Z3946⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1892 101),Z3318,(R Z4021 u84 84)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4116 u114 114),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1230 u84 84) u120 120),(R u37 Z2291 37),Z3651⟩,⟨Z532,(R u85 Z1487 85),(R u108 Z2472 108),Z3879⟩,⟨Z756,(R u64 Z1622 64),(R u57 Z2953 57),Z3964⟩,⟨(R Z959 u51 51),(R u101 Z1937 101),Z3403,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4063,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1066 85),Z2031,Z3491⟩,⟨⟨(R u65 Z434 65),(R Z4143 u114 114),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1313,Z2358,Z3716⟩,⟨(R Z587 u44 44),Z1537,(R u101 (R u85 Z2736 85) 101),Z3916⟩,⟨Z796,Z1724,Z3183,Z3987⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4081,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1109 85),(R Z2138 u44 44),Z3525⟩,⟨Z474,Z1381,Z2383,Z3763⟩,⟨Z645,Z1563,(R Z2856 u120 120),(R Z3932 u114 114)⟩,⟨Z822,Z1819,(R (R Z3262 u123 123) u128 128),Z4007⟩⟩,⟨⟨⟨Z150,Z4102,Z150,Z150⟩,(R u85 Z1171 85),(R Z2222 u123 123),Z3614⟩,⟨Z509,Z1411,Z2424,Z3830⟩,⟨Z710,Z1591,(R u57 Z2926 57),Z3950⟩,⟨Z896,(R u101 Z1898 101),Z3323,(R Z4025 u84 84)⟩⟩,⟨⟨⟨Z305,Z4122,Z305,Z305⟩,(R u57 Z1242 57),(R u101 Z2311 101),Z3658⟩,⟨Z548,Z1500,Z2551,Z3895⟩,⟨Z777,(R (R Z1654 u92 92) u128 128),(R u57 Z3011 57),Z3968⟩,⟨(R Z983 u84 84),(R u37 Z1959 37),Z3432,Z4044⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4067 u100 100),Z35,Z35⟩,Z1076,Z2064,Z3505⟩,⟨⟨(R u65 Z447 65),(R Z4154 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1338 u92 92) u122 122),Z2365,Z3722⟩,⟨(R Z591 u44 44),Z1541,Z2753,Z3920⟩,⟨Z807,Z1729,(R Z3209 u122 122),Z3992⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4085,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1129,Z2142,Z3566⟩,⟨Z480,(R (R Z1391 u92 92) u123 123),Z2389,Z3776⟩,⟨(R Z666 u69 69),Z1571,(R Z2882 u52 52),Z3938⟩,⟨Z827,(R (R Z1842 u44 44) u52 52),(R u64 Z3272 64),Z4013⟩⟩,⟨⟨⟨Z158,(R (R Z4106 u100 100) u114 114),Z158,Z158⟩,Z1189,(R u124 (R u108 Z2261 108) 124),Z3619⟩,⟨Z518,(R u21 Z1456 21),Z2429,Z3854⟩,⟨Z722,Z1597,(R u121 Z2939 121),Z3955⟩,⟨Z901,(R u37 Z1906 37),Z3331,(R (R Z4030 u84 84) u120 120)⟩⟩,⟨⟨⟨Z353,Z4127,Z353,Z353⟩,(R u121 Z1265 121),Z2330,Z3665⟩,⟨Z557,Z1512,(R Z2565 u52 52),Z3899⟩,⟨Z782,(R (R Z1658 u92 92) u128 128),(R u57 Z3106 57),Z3972⟩,⟨Z1006,(R u101 Z1986 101),Z3437,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4071 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1085 21),(R u57 Z2076 57),Z3512⟩,⟨⟨Z462,Z4160,Z462,Z462⟩,Z1358,Z2371,Z3746⟩,⟨(R u108 Z606 108),Z1545,Z2777,Z3924⟩,⟨Z811,Z1765,Z3227,Z3996⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4092,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1142 21),Z2170,Z3572⟩,⟨Z495,Z1396,Z2399,Z3783⟩,⟨Z671,Z1582,(R u57 Z2917 57),Z3942⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R Z1888 u5 5) 37),(R u64 Z3279 64),(R Z4017 u84 84)⟩⟩,⟨⟨⟨Z172,(R Z4112 u100 100),Z172,Z172⟩,Z1201,Z2276,Z3637⟩,⟨Z522,(R u85 Z1478 85),(R u64 Z2443 64),Z3875⟩,⟨Z740,Z1603,(R u121 Z2944 121),Z3960⟩,⟨(R (R Z933 u84 84) u114 114),(R u37 Z1912 37),Z3372,Z4035⟩⟩,⟨⟨⟨Z400,Z4132,Z400,Z400⟩,(R u121 Z1277 121),Z2340,Z3689⟩,⟨Z561,Z1521,(R u116 (R u115 Z2626 115) 116),Z3903⟩,⟨Z787,(R u37 (R u1 Z1677 1) 37),(R u121 Z3137 121),Z3979⟩,⟨(R Z1014 u52 52),Z2011,Z3447,(R Z4053 u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
