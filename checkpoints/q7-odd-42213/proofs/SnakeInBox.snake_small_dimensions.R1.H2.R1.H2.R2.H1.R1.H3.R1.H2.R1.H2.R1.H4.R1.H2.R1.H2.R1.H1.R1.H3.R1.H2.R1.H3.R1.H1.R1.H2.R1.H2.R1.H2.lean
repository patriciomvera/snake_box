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
private def s1562888 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 12080414772) (lf 548869) (lf 548869)) (lf 10846892702916925472774) (lf 5704933395) (lf 3391763)) (node (node (lf 927837190414786694) (lf 138552693194836) (lf 927837190414786694) (lf 927837190414786694)) (lf 6863008549520194945170) (lf 68725718605853) (lf 3375433)) (node (lf 118209782145171) (lf 7084401006900703232156) (lf 123709958095056) (lf 3506559)) (node (lf 8191075032088930599054) (lf 48933166964805) (lf 8389566549) (lf 13087522846))) (node (node (node (lf 4630585349) (lf 12214730806) (lf 4630585349) (lf 4630585349)) (lf 1433763) (lf 117112149942421) (lf 3522847)) (node (node (lf 14161240211) (lf 1925220) (lf 14161240211) (lf 14161240211)) (lf 11437260579116744491030) (lf 123709890928845) (lf 3391829)) (node (lf 10330573015638421438472) (lf 140200686117039) (lf 130857051930790) (lf 9664593936)) (node (lf 35736342732817) (lf 1794255) (lf 9372081034554964132026) (lf 12885426211))) (node (node (node (lf 2617368583) (lf 1597512) (lf 2617368583) (lf 2617368583)) (lf 8707709976289488437388) (lf 122060220809366) (lf 3260715)) (node (lf 99516339626131) (lf 4228358203) (lf 69825364451415) (lf 3473761)) (node (lf 981886983952629915) (lf 12953559217) (lf 13503521126143666798638) (lf 123155503644696)) (node (lf 123705863938201) (lf 15906611405) (lf 140204511576254) (lf 1925155))) (node (node (node (lf 22541666230281) (lf 17047249022) (lf 22541666230281) (lf 22541666230281)) (lf 62125695639569) (lf 6241869851) (lf 3178813)) (node (lf 30238650343447) (lf 68723839311925) (lf 122610245099679) (lf 3482023)) (node (lf 8117414157133615890572) (lf 46734143692805) (lf 974931) (lf 10469572636)) (node (lf 1466531) (lf 1712209) (lf 3227907) (lf 14362001448)))) (node (node (node (node (lf 1106053) (lf 138550545711156) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 14698586323) (lf 3408153)) (node (node (lf 82209907429036952849072136) (lf 14362173526) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11363716799950764785684) (lf 68725987057693) (lf 3490121)) (node (lf 7895918115861830975622) (lf 35738356211759) (lf 123709823778976) (lf 86871082516496)) (node (lf 18144022470681) (lf 12101424440460528091144) (lf 7852433461) (lf 123155906297886))) (node (node (node (lf 10000343173) (lf 13087801408) (lf 10000343173) (lf 10000343173)) (lf 1925307) (lf 117112082825364) (lf 3227943)) (node (node (lf 29139004465171) (lf 917611) (lf 29139004465171) (lf 29139004465171)) (lf 11437512784544503480342) (lf 123709890863261) (lf 3359063)) (node (lf 10268876937) (lf 140200551833775) (lf 1007723) (lf 86871619387416)) (node (lf 53328528744465) (lf 5436448837) (lf 114852565098911132447113276) (lf 1335363))) (node (node (node (lf 9597689991) (lf 14362894422) (lf 9597689991) (lf 9597689991)) (lf 4228243495) (lf 53332287348821) (lf 3375413)) (node (lf 117108257235077) (lf 94905178124558541550665754) (lf 69825364418591) (lf 3342691)) (node (lf 51129237069845) (lf 565315) (lf 1144045712696787118) (lf 10201464856)) (node (lf 123705863905425) (lf 6376005711) (lf 8523849793) (lf 1335408))) (node (node (node (lf 79174032212100) (lf 819272) (lf 79174032212100) (lf 79174032212100)) (lf 106114751766673) (lf 14967087323) (lf 3408193)) (node (lf 47832447000599) (lf 95509714830349899919622172) (lf 140202699579551) (lf 3506547)) (node (lf 52231030448159) (lf 97926681079912863791333380) (lf 1007667) (lf 10469802012)) (node (lf 55528357437477) (lf 44535388905489) (lf 3326211) (lf 1925160)))) (node (node (node (node (lf 1204359) (lf 13087719478) (lf 1204359) (lf 1204359)) (lf 1333091880732508168) (lf 1744981) (lf 3244315)) (node (node (lf 7674638247921714299016) (lf 139652339056726) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170901) (lf 105181121531399715726917660) (lf 3244363)) (node (lf 18143619768341) (lf 69823216705591) (lf 13134604257418382426180) (lf 100065222246416)) (node (lf 35736342749209) (lf 647245) (lf 2056315) (lf 138549069316126))) (node (node (node (lf 11074183301) (lf 123158187999296) (lf 11074183301) (lf 11074183301)) (lf 7315365933) (lf 52232641470535) (lf 3408169)) (node (node (lf 29138736029701) (lf 17046683755) (lf 29138736029701) (lf 29138736029701)) (lf 1499317) (lf 139103053717661) (lf 3490135)) (node (lf 17044376608787) (lf 1581121) (lf 1941613) (lf 98966247473176)) (node (lf 106113677910173) (lf 7315496973) (lf 1139548160517701820) (lf 14227767331))) (node (node (node (lf 13356032135) (lf 1597540) (lf 13356032135) (lf 13356032135)) (lf 16040452239) (lf 53332287348761) (lf 3506485)) (node (lf 117110136348821) (lf 16845889723) (lf 123710025195679) (lf 3457381)) (node (lf 103914654638235) (lf 1614019) (lf 62129722499121) (lf 10469269532)) (node (lf 8265006124671624773784) (lf 16040730831) (lf 8389533793) (lf 17046986878))) (node (node (node (lf 86321394720901) (lf 16912449608) (lf 86321394720901) (lf 86321394720901)) (lf 105564995944592) (lf 14967070875) (lf 3547567)) (node (lf 47832447049751) (lf 139100906021021) (lf 1843297) (lf 3187075)) (node (lf 86441664369572614550798350) (lf 47834058006599) (lf 111830139851395718072385586) (lf 139648446742556)) (node (lf 55528894341157) (lf 62128917192721) (lf 3547567) (lf 100067638165556)))) (node (node (node (node (lf 1597587) (lf 123157516910646) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 102762974708232082422267924) (lf 3490077)) (node (node (lf 82814444134824463330082835) (lf 15033303136) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 846776247694688404) (lf 123709890977949) (lf 3178833)) (node (lf 84628054144109948558278664) (lf 96114251527134608856825886) (lf 13134604257418382180388) (lf 9664266256)) (node (lf 53330676293663) (lf 1695949) (lf 16980599003) (lf 12080021539))) (node (node (node (lf 1105927) (lf 12885819456) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 103367511405016791359471638) (lf 3522857)) (node (node (lf 46732801122309) (lf 139654889193596) (lf 46732801122309) (lf 46732801122309)) (lf 1482905) (lf 53332690034775) (lf 3277149)) (node (lf 87421711769747) (lf 11806208975238779502624) (lf 68726792429645) (lf 13087473688)) (node (lf 106113677910161) (lf 14027432077) (lf 115457101795695841518534718) (lf 15033172003))) (node (node (node (lf 40134925950983) (lf 1597552) (lf 40134925950983) (lf 40134925950983)) (lf 35737416605737) (lf 48933972287513) (lf 3473719)) (node (lf 7822230220957683957892) (lf 35738222026781) (lf 140202833862863) (lf 3285391)) (node (lf 121506840682645) (lf 1613893) (lf 958547) (lf 100066027552796)) (node (lf 417827) (lf 16040845519) (lf 1729451534465237056) (lf 548904))) (node (node (node (lf 87420906365063) (lf 14227898452) (lf 87420906365063) (lf 87420906365063)) (lf 3557187603) (lf 1810525) (lf 3211591)) (node (lf 87421443301511) (lf 139101174472861) (lf 106389051217826615441096736) (lf 3506557)) (node (lf 105014166282391) (lf 14430101703) (lf 1859795) (lf 98966650126366)) (node (lf 94569074278532) (lf 114912791199888) (lf 3211535) (lf 12080185396))))) (node (node (node (node (node (lf 548871) (lf 12080472116) (lf 548871) (lf 548871)) (lf 10846928735012479320070) (lf 6107619411) (lf 3490067)) (node (node (lf 927837191354310790) (lf 139652204838996) (lf 927837191354310790) (lf 927837191354310790)) (lf 1482805) (lf 53332555767885) (lf 3408201)) (node (lf 118208171532423) (lf 9298023808194401632412) (lf 123709958095008) (lf 3211649)) (node (lf 8191210140627843104918) (lf 40136939708425) (lf 8389566517) (lf 10603790366))) (node (node (node (lf 2483200005) (lf 138550679928886) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 121510330671253) (lf 3227941)) (node (node (lf 1220629) (lf 917604) (lf 1220629) (lf 1220629)) (lf 11437512784544503578662) (lf 139103322218709) (lf 3473749)) (node (lf 10268893333) (lf 140200686117023) (lf 893035) (lf 138548129792016)) (node (lf 53328528777233) (lf 1794243) (lf 2072701) (lf 12886237248))) (node (node (node (lf 2617434119) (lf 14227767363) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 118211594469526) (lf 3309867)) (node (lf 117108525670547) (lf 4094124083) (lf 52232909938719) (lf 3490145)) (node (lf 981886983818403986) (lf 12953559201) (lf 17114718415) (lf 10201366552)) (node (lf 106113677893777) (lf 15906480269) (lf 140203706269886) (lf 1335403))) (node (node (node (lf 40133852274697) (lf 14227767368) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446929) (lf 6376087635) (lf 3277119)) (node (lf 47830836387863) (lf 35738221912093) (lf 140202699612319) (lf 3539313)) (node (lf 1302559) (lf 55530236715013) (lf 974899) (lf 116558702215196)) (node (lf 1859747) (lf 53331750412361) (lf 3252619) (lf 15033172008)))) (node (node (node (node (lf 1204357) (lf 139650057355316) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 14295916691) (lf 3473689)) (node (node (lf 82209907429036952849055752) (lf 15772336214) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11363716796102272647188) (lf 68725718556749) (lf 3539273)) (node (lf 7896026205551489900690) (lf 35738356211743) (lf 13060772240729089523746) (lf 10939924496)) (node (lf 35736342749213) (lf 12101460469257547055112) (lf 8523800663) (lf 10604019742))) (node (node (node (lf 13221568645) (lf 12885491776) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430754) (lf 990909030104334484) (lf 3309863)) (node (node (lf 46732801122323) (lf 1925232) (lf 46732801122323) (lf 46732801122323)) (lf 12819292339) (lf 139103322218653) (lf 3408215)) (node (lf 10805780617) (lf 140200551833759) (lf 1941739) (lf 10200834072)) (node (lf 53330676293657) (lf 6241787981) (lf 139105000063196) (lf 1597603))) (node (node (node (lf 13355786375) (lf 15033172035) (lf 13355786375) (lf 13355786375)) (lf 12819243183) (lf 48934106603593) (lf 3391797)) (node (lf 117110136316053) (lf 12819341499) (lf 105785658228184424664121374) (lf 3375461)) (node (lf 85837127663781805736280084) (lf 581699) (lf 7584211053) (lf 138548666662936)) (node (lf 123708011454617) (lf 6375989319) (lf 8523751521) (lf 16912449571))) (node (node (node (lf 83572078723204) (lf 876616) (lf 83572078723204) (lf 83572078723204)) (lf 105564995961004) (lf 16846135515) (lf 3440961)) (node (lf 30238650327059) (lf 106115557187741) (lf 140202699514015) (lf 3539315)) (node (lf 52231030431771) (lf 117111747289221) (lf 811091) (lf 15771861020)) (node (lf 29139809902597) (lf 62128917192777) (lf 3350935) (lf 917544)))) (node (node (node (node (lf 1335431) (lf 12214403126) (lf 1335431) (lf 1335431)) (lf 1333091880732491784) (lf 102762974726248130400632900) (lf 3277083)) (node (node (lf 7674638256168252850316) (lf 15033204832) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685058213) (lf 105181121517887267174711324) (lf 3260747)) (node (lf 13745439023113) (lf 34638307647519) (lf 13134604257418382426148) (lf 105562780467216)) (node (lf 53328528793625) (lf 647235) (lf 8523849851) (lf 139648580960286))) (node (node (node (lf 13221666949) (lf 12885721152) (lf 13221666949) (lf 13221666949)) (lf 7315234829) (lf 103367511432038939215151174) (lf 3424553)) (node (node (lf 46730922074117) (lf 17047576702) (lf 46730922074117) (lf 46730922074117)) (lf 1581239) (lf 139103053652125) (lf 3539287)) (node (lf 32437673631771) (lf 35738356260913) (lf 68727060930661) (lf 100065759117336)) (node (lf 123705863954589) (lf 14027432133) (lf 139104060407996) (lf 14228414548))) (node (node (node (lf 1122313) (lf 876611) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 48934106505241) (lf 3522869)) (node (lf 117110136283269) (lf 12550824091) (lf 123710025162959) (lf 3506533)) (node (lf 103914386186389) (lf 1630403) (lf 7583965233) (lf 10940022812)) (node (lf 1335331) (lf 14027448463) (lf 8389533761) (lf 12080021544))) (node (node (node (lf 1171471) (lf 17046683720) (lf 1171471) (lf 1171471)) (lf 1466419) (lf 14698569883) (lf 3178821)) (node (lf 47832446984199) (lf 139101174472885) (lf 53332690051105) (lf 3219847)) (node (lf 86441664369572614550765582) (lf 47833655336967) (lf 2056419) (lf 10603487262)) (node (lf 55528894275589) (lf 101553901350691461298487312) (lf 3383707) (lf 105565196386356)))) (node (node (node (node (lf 873787397950718084) (lf 12214632502) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417379) (lf 102762974726246480931749908) (lf 3359007)) (node (node (lf 10134659219) (lf 138553498501216) (lf 10134659219) (lf 10134659219)) (lf 1499191) (lf 139103053766869) (lf 3211601)) (node (lf 10330573015638421454868) (lf 140200686117051) (lf 1958115) (lf 116557896908816)) (node (lf 18143888220177) (lf 1679555) (lf 16980598971) (lf 12080930868))) (node (node (node (lf 1543577607) (lf 138551351017536) (lf 1543577607) (lf 1543577607)) (lf 15906218149) (lf 103367511432038939215052822) (lf 3162411)) (node (lf 83417800140907063963435012) (lf 1581209) (lf 53332690001999) (lf 3211615)) (node (lf 120407194837147) (lf 12953575613) (lf 110016824881924623630434348) (lf 10201137176)) (node (lf 123705863954577) (lf 14832738501) (lf 140203773386943) (lf 15033720928))) (node (node (node (lf 22541666164741) (lf 16912449603) (lf 22541666164741) (lf 22541666164741)) (lf 62125695672361) (lf 53332287234073) (lf 3506487)) (node (lf 1237015) (lf 68723570860085) (lf 123710025097375) (lf 3342703)) (node (lf 121508719763613) (lf 46734412161093) (lf 958515) (lf 105563585773596)) (node (lf 811043) (lf 14966972559) (lf 3162371) (lf 1597480))) (node (node (node (lf 113809185431687) (lf 14227955796) (lf 113809185431687) (lf 113809185431687)) (lf 3959873587) (lf 53332555817045) (lf 3227975)) (node (lf 118208171548823) (lf 139100905971885) (lf 123710025212113) (lf 3539325)) (node (lf 122606352326799) (lf 118211393151111) (lf 1728691) (lf 100066161770526)) (node (lf 1368103) (lf 1728595) (lf 3244303) (lf 116560312827956))))) (node (node (node (node (node (lf 548883) (lf 15772057652) (lf 548883) (lf 548883)) (lf 11745419399) (lf 5839151123) (lf 3178773)) (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 11363464594523139899412) (lf 68725987057749) (lf 3424585)) (node (lf 118209782145159) (lf 1564735) (lf 1013431976714698912) (lf 83572547584016)) (node (lf 8191210140627843072142) (lf 12101460473106039095364) (lf 7852564565) (lf 116558836432926))) (node (node (node (lf 4630683653) (lf 139650191573046) (lf 4630683653) (lf 4630683653)) (lf 1925295) (lf 120960574963908) (lf 3309861)) (node (node (lf 29138736029715) (lf 16912449636) (lf 29138736029715) (lf 29138736029715)) (lf 11437512784544503578646) (lf 123709890928797) (lf 3490133)) (node (lf 10805780631) (lf 140200551866551) (lf 909419) (lf 139647641436176)) (node (lf 53330676293661) (lf 1053962173398220994) (lf 8389501021) (lf 548899))) (node (node (node (lf 4764917767) (lf 14228676692) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 122060220711062) (lf 3326251)) (node (lf 117110136283283) (lf 4228341787) (lf 69825364418639) (lf 3514795)) (node (lf 981886983952621714) (lf 869299194305052832) (lf 17114718383) (lf 10201423896)) (node (lf 123705863938193) (lf 1695823) (lf 8523849841) (lf 1925283))) (node (node (node (lf 40134926016521) (lf 14362001480) (lf 40134926016521) (lf 40134926016521)) (lf 91882494649641645491191824) (lf 6376087579) (lf 3350935)) (node (lf 30238247673863) (lf 68723570810925) (lf 140202699579599) (lf 3359091)) (node (lf 18144022454295) (lf 55531042086981) (lf 1007715) (lf 117658213859356)) (node (lf 1351717) (lf 62127843434569) (lf 3260675) (lf 819240)))) (node (node (node (node (lf 1335429) (lf 105565330604086) (lf 1335429) (lf 1335429)) (lf 1333091880732508196) (lf 14698602707) (lf 3490073)) (node (node (lf 114908697059465) (lf 14362214486) (lf 114908697059465) (lf 114908697059465)) (lf 93091568025196665124454420) (lf 51132995575837) (lf 3162443)) (node (lf 7896026205551489900678) (lf 69823350956087) (lf 55531981545509) (lf 9664004112)) (node (lf 53328528793629) (lf 12101460473106039095304) (lf 8523800631) (lf 15771877406))) (node (node (node (lf 11074117765) (lf 116561118134336) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 120960574849172) (lf 3326247)) (node (node (lf 29139004497941) (lf 16912449643) (lf 29139004497941) (lf 29139004497941)) (lf 12819292311) (lf 139103053717709) (lf 3424599)) (node (lf 720660063086346376) (lf 140200551768223) (lf 1958123) (lf 10939990040)) (node (lf 88521357631641) (lf 7315529805) (lf 139105000063164) (lf 589859))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (lf 12819226767) (lf 48934106603545) (lf 3424565)) (node (lf 99516339626117) (lf 12685107355) (lf 123710025195735) (lf 3391845)) (node (lf 85837127663780156267462668) (lf 680003) (lf 7584194641) (lf 139648178307096)) (node (lf 123708011454609) (lf 14027448519) (lf 8523751489) (lf 16912769148))) (node (node (node (lf 9887797121270329483268) (lf 1925192) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318457409680) (lf 14832853147) (lf 3506497)) (node (lf 47830836371475) (lf 139101174472891) (lf 8265145767599913156766) (lf 3252619)) (node (lf 52231030431767) (lf 112163408068740) (lf 811059) (lf 10469900316)) (node (lf 55528894308389) (lf 53331750363153) (lf 3416479) (lf 16912449576)))) (node (node (node (node (lf 1597575) (lf 116560447045686) (lf 1597575) (lf 1597575)) (lf 483375) (lf 102762089264516544363790356) (lf 3293467)) (node (node (lf 7674638256168252850312) (lf 15033262176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12685058197) (lf 123709890978005) (lf 3293515)) (node (lf 18143619768329) (lf 69823216672815) (lf 13134604253569890156580) (lf 9664225296)) (node (lf 35736342749201) (lf 745551) (lf 8389615675) (lf 327715))) (node (node (node (lf 13221798021) (lf 12885778496) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 103366625961301253300994070) (lf 3457321)) (node (node (lf 46732801155093) (lf 16912449648) (lf 46732801155093) (lf 46732801155093)) (lf 1499289) (lf 9298154428528259072156) (lf 3178845)) (node (lf 10404369013426501156891) (lf 4362592305) (lf 62129722662989) (lf 105563317338136)) (node (lf 106113677910169) (lf 14832771277) (lf 2089087) (lf 14362001443))) (node (node (node (lf 22541666164743) (lf 1925187) (lf 22541666164743) (lf 22541666164743)) (lf 35737416622121) (lf 53332287332425) (lf 3359031)) (node (lf 6641530511650192507012) (lf 16845856923) (lf 140202833862871) (lf 3539301)) (node (lf 121508719730843) (lf 1728707) (lf 13577312605488510795824) (lf 10469310492)) (node (lf 303139) (lf 14966972615) (lf 8389402689) (lf 12214255656))) (node (node (node (lf 9961593105863934074886) (lf 117661971955796) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3691421747) (lf 16846119067) (lf 3227973)) (node (lf 87421443301523) (lf 106115557073053) (lf 6510338129) (lf 3416479)) (node (lf 88521357615255) (lf 12027628456416746422278) (lf 2056403) (lf 10940039198)) (node (lf 88255274378863047984037892) (lf 123709085573265) (lf 3178765) (lf 12080144436)))) (node (node (node (node (lf 872488965) (lf 12214689846) (lf 872488965) (lf 872488965)) (lf 1532077) (lf 102762974726248130400518164) (lf 3440927)) (node (node (lf 10403094675) (lf 139653010145376) (lf 10403094675) (lf 10403094675)) (lf 34638307680295) (lf 121510733455517) (lf 3342673)) (node (lf 10330573011789929414664) (lf 106115691372703) (lf 1859783) (lf 117657408552976)) (node (lf 35736342732825) (lf 1794253) (lf 17114816731) (lf 12214255651))) (node (node (node (lf 2617319431) (lf 139650862661696) (lf 2617319431) (lf 2617319431)) (lf 15906349229) (lf 103367511432038389123694614) (lf 3195179)) (node (lf 83418980732527781374738436) (lf 105565331554456) (lf 69825498701911) (lf 3318163)) (node (lf 837756402579759250) (lf 12953575601) (lf 130307833036972) (lf 116558433779736)) (node (lf 123708011454623) (lf 15906480325) (lf 140204511707358) (lf 819235))) (node (node (node (lf 40133852209157) (lf 16913031292) (lf 40133852209157) (lf 40133852209157)) (lf 35737416572945) (lf 1794139) (lf 3522871)) (node (lf 30238247673875) (lf 35738221977645) (lf 140202833862815) (lf 3441009)) (node (lf 8117414157133615939724) (lf 55530505183301) (lf 1007735) (lf 10469531676)) (node (lf 1351843) (lf 16040714383) (lf 3187075) (lf 589864))) (node (node (node (lf 113810124972175) (lf 15772319828) (lf 113810124972175) (lf 113810124972175)) (lf 3691405331) (lf 68725718605909) (lf 3293511)) (node (lf 118207768879239) (lf 139100905971869) (lf 123710025113761) (lf 3359103)) (node (lf 105014032031895) (lf 13893165191) (lf 137454121795762) (lf 105563719991326)) (node (lf 30239724216359) (lf 5839167571) (lf 3522833) (lf 117659824472116))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080513076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 819750800901554310) (lf 14430150867) (lf 3375385)) (node (node (lf 44531361898505) (lf 14362116182) (lf 44531361898505) (lf 44531361898505)) (lf 11363716799950764785700) (lf 53332555767837) (lf 3457353)) (node (lf 6715326495144419672198) (lf 35738356244535) (lf 123709957996704) (lf 85771570872336)) (node (lf 1318945) (lf 99135164195684672269221896) (lf 7852564533) (lf 117658348077086))) (node (node (node (lf 4630814725) (lf 12885450816) (lf 4630814725) (lf 4630814725)) (lf 1532067) (lf 120960574963860) (lf 3211559)) (node (node (lf 46730922074131) (lf 17046683748) (lf 46730922074131) (lf 46730922074131)) (lf 11437512780695877238806) (lf 139103322218701) (lf 3539285)) (node (lf 10805780629) (lf 140200551866527) (lf 876643) (lf 85772107743256)) (node (lf 35736342700049) (lf 1679437) (lf 8389500989) (lf 1597475))) (node (node (node (lf 4765048839) (lf 14362001475) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 999917328870719638) (lf 3178801)) (node (lf 117108525703317) (lf 8254873627) (lf 52232641437727) (lf 3539297)) (node (lf 1286173) (lf 1597507) (lf 16040714415) (lf 15771828248)) (node (lf 123708011454621) (lf 5436465223) (lf 8523849825) (lf 917539))) (node (node (node (lf 40134926082057) (lf 15033172040) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783057) (lf 8255135771) (lf 3375425)) (node (lf 47830433718279) (lf 68723570810909) (lf 122609976598687) (lf 3391859)) (node (lf 34636831121431) (lf 55531042021381) (lf 1007699) (lf 123155772080156)) (node (lf 29140078370853) (lf 53331750395977) (lf 3293443) (lf 876584)))) (node (node (node (node (lf 1597573) (lf 12214362166) (lf 1597573) (lf 1597573)) (lf 1333088032240467976) (lf 14430134419) (lf 3522841)) (node (node (lf 7674566190327676371080) (lf 138552827412566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11363716799950764670996) (lf 68725718556701) (lf 3195211)) (node (lf 1253401) (lf 34638576148511) (lf 64328208785445) (lf 98965710602256)) (node (lf 18144022437905) (lf 12101460473106039078920) (lf 7986667575) (lf 10604118046))) (node (node (node (lf 13221601413) (lf 117660629778496) (lf 13221601413) (lf 13221601413)) (lf 7315267629) (lf 1761367) (lf 3375401)) (node (node (lf 46731190542357) (lf 16913358972) (lf 46731190542357) (lf 46731190542357)) (lf 855784546461073558) (lf 121510330736797) (lf 3473751)) (node (lf 1269787) (lf 7084410014100092207262) (lf 2056427) (lf 10200875032)) (node (lf 88521357631633) (lf 6241755205) (lf 139104999932092) (lf 1335368))) (node (node (node (lf 13355901063) (lf 819267) (lf 13355901063) (lf 13355901063)) (lf 16040583343) (lf 53332287348809) (lf 3473717)) (node (lf 117108525670533) (lf 12819325083) (lf 140202833862875) (lf 3424613)) (node (lf 85837127663781805736230924) (lf 811075) (lf 7584194609) (lf 86871887822876)) (node (lf 7084274890716363292816) (lf 14966989007) (lf 8523620417) (lf 17046683683))) (node (node (node (lf 9887797121271134789636) (lf 917576) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 105564995960976) (lf 16846151899) (lf 3522881)) (node (lf 47832446984211) (lf 139100906021045) (lf 9371950412022486253726) (lf 3449251)) (node (lf 86441664369572614550798358) (lf 1630279) (lf 679987) (lf 138548935098396)) (node (lf 55528088969221) (lf 62127843385361) (lf 3514795) (lf 17046683688)))) (node (node (node (node (lf 1335443) (lf 117659958689846) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 102762974726248130400632852) (lf 3440925)) (node (node (lf 7674638256168252833928) (lf 15772418144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148056213) (lf 139103322218715) (lf 3342667)) (node (lf 10330320810210796666888) (lf 69823216672799) (lf 107598678076771388835266596) (lf 13087408144)) (node (lf 53328528793617) (lf 12175328519692063703106) (lf 17114833147) (lf 1335336))) (node (node (node (lf 7231862348606289805445) (lf 15772155968) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906250925) (lf 103367511432038939215151126) (lf 3506473)) (node (node (lf 46732801187861) (lf 17046683760) (lf 46732801187861) (lf 46732801187861)) (lf 1581237) (lf 1826911) (lf 3244381)) (node (lf 10404369013426501148690) (lf 4362575905) (lf 62129722662957) (lf 10201096216)) (node (lf 123705863954585) (lf 15906513101) (lf 69827243532351) (lf 14362632278))) (node (node (node (lf 40133852209159) (lf 917571) (lf 40133852209159) (lf 40133852209159)) (lf 62125695688745) (lf 53332287332377) (lf 3408183)) (node (lf 7822122132367603810436) (lf 1548349) (lf 123710025162911) (lf 3342701)) (node (lf 103914654638229) (lf 1859779) (lf 974965) (lf 98966515908636)) (node (lf 319523) (lf 13893165199) (lf 7584096321) (lf 12885426216))) (node (node (node (lf 9961593105864873598982) (lf 123159530176596) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3959857203) (lf 9224371956933029675162) (lf 3260741)) (node (lf 118207768879251) (lf 139101174472877) (lf 6510321697) (lf 3441021)) (node (lf 105014166282395) (lf 12027664488512300269574) (lf 2056371) (lf 10603528222)) (node (lf 98967590576290) (lf 123709085556881) (lf 3244301) (lf 13087703092)))) (node (node (node (node (lf 1409359877) (lf 15772074038) (lf 1409359877) (lf 1409359877)) (lf 1925293) (lf 121510330785989) (lf 3490079)) (node (node (lf 10403111059) (lf 876644) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 139103053766813) (lf 3375445)) (node (lf 10330573015638421454856) (lf 140200686117047) (lf 1958087) (lf 123154966773776)) (node (lf 53328528777241) (lf 1695939) (lf 17114816699) (lf 12215148598))) (node (node (node (lf 4764803079) (lf 589891) (lf 4764803079) (lf 4764803079)) (lf 15906218125) (lf 122060220809414) (lf 3244331)) (node (lf 117108257235091) (lf 1531963) (lf 53332690001951) (lf 3375457)) (node (lf 981871590655615122) (lf 12953575585) (lf 1957999) (lf 117657945423896)) (node (lf 106113677893785) (lf 13758931085) (lf 140204511707326) (lf 1335396))) (node (node (node (lf 40134925950981) (lf 17046683715) (lf 40134925950981) (lf 40134925950981)) (lf 62126769446953) (lf 6376104027) (lf 3359035)) (node (lf 47830433718291) (lf 35738221977629) (lf 140202699612375) (lf 3457393)) (node (lf 8117414155484147122316) (lf 55531042054213) (lf 974947) (lf 13087506460)) (node (lf 1368227) (lf 8781650092566125265038) (lf 3195139) (lf 14227767336))) (node (node (node (lf 113810124955783) (lf 14227996756) (lf 113810124955783) (lf 113810124955783)) (lf 12550856883) (lf 51133398294557) (lf 3342663)) (node (lf 118208171532435) (lf 139100905906333) (lf 123709890896033) (lf 3383707)) (node (lf 122606218076311) (lf 14430036103) (lf 8389566565) (lf 10603749406)) (node (lf 30239321546759) (lf 6107603027) (lf 3358995) (lf 123157382692916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8aa45dc3fd086d 0x1b3245ec31b0642 0x158421a48bf8dea 0x17cc35484358876) (w 0xa2221dc11f0c0e 0x230613a8589016a 0x1aa2461c4e5087d 0x231e34088c58dfe)) (q (w 0x1bfc32a48c9886a 0xa94466c6071197 0x2d4467c2750236 0x234e128808091a3) (w 0x2356074844d0235 0x51246bc5750b79 0x231430348d9859a 0x237608f843711b7))) (q (q (w 0x10da46fc06308a6 0x109a470c5630ade 0xa92471c5ab0aea 0x239e07888e584ea) (w 0x105a474c5970b55 0x1102475c3fd0896 0x1bfc37e48ed81f6 0x23be07884388dfb)) (q (w 0x202a478c0ad0511 0x1e42479c80911d2 0x23d644d883b037a 0x1a7a47bc5970b5d) (w 0x185a47cc6a90dfe 0x19a230bc64d0dde 0xaec3eb48fb8dea 0x72c0da878891fb)))) (q (q (q (w 0x17cc372857091ff 0x6f426e85028dcb 0x1936377864c9203 0x1922481c3230b81) (w 0x15ac28a49059196 0x242637a86a0920f 0x192a361c6c50d85 0x242e19c88fb91f6)) (q (w 0xb1e23382c7026d 0x119e2f6864b0515 0x1102486c8fd0e5d 0x165c2d6490f89ae) (w 0x244e0df874e9223 0xa1248ac8cb0ccd 0x1862142c28f0ab6 0x32c441428f8bde))) (q (q (w 0x1af434a40cb9016 0x17be10b83970c86 0x105620a85590839 0x107610b85eb0c89) (w 0x61230cc407084d 0x15b428a46458646 0x246617e85ae922f 0x23b248dc59b0455)) (q (w 0x12c421348ed89d2 0x247e37a864a923b 0x1a94490c6c50ca1 0x249620c828b1247) (w 0x249e36886e10d45 0x8aa494c5150832 0x1b143524325864a 0x24ae2c489248d4b))))) (q (q (q (q (w 0x6fe0e081bf1061 0x24b60e081ad0f11 0x1112497c5310b65 0x15bc20c493189ae) (w 0x190e32182169267 0x141a49ac4790a11 0x140a49bc1b709ba 0x12ac48c493988da)) (q (w 0x11a41dd83a49277 0x11a6283850907aa 0x19160de84dd0c89 0x1e063ba87810035) (w 0x1bda49ec489029d 0x23ec144464d8c9a 0x1cf415c87fa91f7 0x1cc41588732927f))) (q (q (w 0xad415c87f09283 0x115439e49419282 0xc3415149438e76 0x192c37a8630928b) (w 0x97c143820d128f 0x17c4359494983da 0x6a4a5c65d087a 0x109c22080330136)) (q (w 0x101c235846f084a 0x11be377868488d7 0x1d22342c5970b79 0x194382494d8b96) (w 0x254637685e0929f 0x8aa4a9c0070c7e 0x1bbc31942fb85f6 0xbee17782fa8c67)))) (q (q (q (w 0xe5c00389510d21 0x255613a828692a3 0x10ca4abc6ed0d21 0x1a0a4acc58b097a) (w 0xa8a4adc6a10dea 0x257e2c6895d84ea 0xbc617882ff0455 0x17a24b0c1ed0a29)) (q (w 0x15ac28845e98bd6 0x1a8436684130bd7 0x258e34186cd8bda 0x196c358c6c50d61) (w 0x259e0f6820c92cb 0x15f24afc30d12bd 0x2dc20b49698b32 0x20aa4b5c589090e))) (q (q (w 0x22324b6c83306be 0x163c219496f8ba2 0x25ce2e8880692e3 0x25c24bac5d11071) (w 0xff420b497187fa 0x239e2c788e692ef 0xa9a4bcc59f0455 0x1b14344496592ca)) (q (w 0x183a4bdc6370d13 0xd7c209460f8be2 0x25fe057875692fb 0x17862f185e1000d) (w 0x178e20a895b070d 0x21ba4c0c6090241 0x47a4c1c8690a66 0x19c1c5498580c2)))))) (q (q (q (q (q (w 0x1fe41af8800930f 0x206c1af88129313 0x18e62f886389317 0x19724c6c68b0422) (w 0xfac1c6465d8be2 0x9d4145498f80ce 0x17c43294991816a 0xd9c1b088688be3)) (q (w 0x254e4a982169327 0x85a4cac3eb0709 0x1a441cb463f8c7e 0x1b7e37086de8d23) (w 0xa624cbc35f0709 0x266617e89190aee 0x18224cdc5d7116d 0x484325c64b0dea))) (q (q (w 0x267e45f8682933b 0x7de149823903ed 0x1d8211cc25f12cd 0x22fc3184293815e) (w 0x162405a828a9343 0x25162c689449347 0x182c343c6e10d0d 0x25fe05a897e934b)) (q (w 0x10524d3c9a50241 0x1c324d4c5ed0d42 0x178a4d5c06700c6 0x67c3ad45e3815e) (w 0x242430449ad8356 0x1a4d8c419135f 0x105a2edc5dd0bb6 0x18d22eec5ed0d42)))) (q (q (q (w 0x18d630585ed8dc2 0x3a446a88db0871 0x10e2350c3fd0b1e 0x17c44d149b392ca) (w 0x25e62978978936b 0x26de20b89af0235 0x268a4dcc9af082d 0x47a4ddc1d503b2)) (q (w 0xc2c15449bd81ca 0x165c2df49bf8b1e 0xaa42b182a09383 0x20bc15988168543) (w 0x270e071877a8553 0xc024e2c5cb1071 0x192c14549c7847a 0x272e056876c9393))) (q (q (w 0x11024e6c5d71059 0x15bc21c49cf880e 0x274e058812093a3 0xa9a4eac1ed041d) (w 0xa222f9c5f30caa 0x24862ab860d1242 0x201a4d2c9a5023d 0x1bfc31749d78bae)) (q (w 0x102c48e46558caa 0x276e12e872293b3 0x23ea4d9c58f1365 0x257247dc589016e) (w 0xb4c2be49dd8616 0x241414449df85aa 0x20c42e9889a93c3 0x174c44c49e39132))))) (q (q (q (q (w 0x8444bd838a93cb 0x25ee033835f08b2 0x1a824f3c3590859 0x10a24f4c0af033a) (w 0x11344f449eb880e 0x27b62af851093d3 0xa2c4f7c56d0a25 0x1bbc32986cf13e3)) (q (w 0x194e37d86f70ce2 0x19c10886350241 0x1a8622686a08d9f 0x42237bc0670421) (w 0x1d624f9c0170026 0x123c20b49f5815e 0x27e64d7811893ef 0x42600580090211))) (q (q (w 0x10624adc95b071d 0x27e60c480af13f2 0x10fa4fdc4d3087d 0x105a4fec40d099a) (w 0x1c6247cc8bb11f2 0x8aa4ffc06700c2 0x1702175c2eb05ea 0x161420c42f589ba)) (q (w 0x280e419896d1403 0xe2a4cfc99f0715 0x1b143694a05918e 0x28264938510940f) (w 0x1062505c6af0865 0x28361fe89890896 0x1422507c4d70a0d 0x12642814a118952)))) (q (q (q (w 0x248c20d4a13899a 0x285e2a585b8942b 0x1452368c6e10da1 0xfbc1c746e186b2) (w 0x286e1db85089433 0x11122f4c5e9000d 0x1941c74a1d89aa 0x2084078878e943f)) (q (w 0xc9619483249443 0x5ba194c2230605 0x187420c84130292 0x1ab437f86ef0d3e) (w 0x112c1af84370d52 0x11020a4c58507fa 0x974390461d89aa 0x19c433746a984be))) (q (q (w 0x5260c581488cdf 0x1ab638282610e91 0x1bbe39182611169 0x288e38d826110fd) (w 0x20e2512ca070c19 0x281c28a4a278b8a 0x27e408c856b0c1a 0x42a08cc1890b0a)) (q (w 0x1d2a085c10d0022 0x112c45d410d8ba6 0x1c161f78704940f 0x8aa514c4a3084d) (w 0x27da176c2f705da 0x23e24fbc589016e 0x98441c48f987fa 0x1882516c7131457))))))) (q (q (q (q (q (q (w 0x147c2de46218ce2 0x16f42b98520945f 0xa9418285c09463 0x19d2519c5690b22) (w 0x19d61b4839712ae 0x25e411583270b81 0x21c41af88a4864f 0xf761ee88d292af)) (q (w 0x1682140c1e10501 0xd441b645a18a5e 0x81e0ef820686db 0x14f22a4c52d0a91) (w 0x7740fc453d8a56 0x7de0ee81f683f3 0x80a29dc5230a75 0x75c100420383ae))) (q (q (w 0xda61a483688403 0xdd21bbc34b06ed 0x14942a043758696 0x142e293850a8a4b) (w 0x26420fac1d503e9 0x161c4b045418b12 0x263e22d898e91a7 0x11a24c8c0f1137d)) (q (w 0x161c329446986a2 0x11ae1d1846a8ca7 0x4622aec55d1465 0x179c0034119815e) (w 0x177e2ef80068bcf 0x262003c5e5000d 0x180404c45e58bfe 0x26630180988bff)))) (q (q (q (w 0x85a300c63b042d 0x190410b46038c7a 0xb2632f82c8842f 0xe5a31dc68d072d) (w 0x1a4c1cb463d8d1e 0x197e34a83968c83 0x142a1cbc697072d 0x1b9c2b8450b8d92)) (q (w 0x1a3e37585708d1b 0x186a2b8c6e90ae1 0x1bfc2f2461b8dfe 0xb2637f82c88bcb) (w 0x1a322ffc6f50bfd 0x1b14306468d8dea 0x187e362861e8c1b 0x17f204cc6c50131))) (q (q (w 0x1bc430045fd8ce2 0x18ee378863a8c03 0x180a2efc6f30bbd 0x1bcc31e46038de6) (w 0x188e37686228c7b 0x19ea314c6ed0c51 0x1b6433b46718dda 0x1e36c80068cef)) (q (w 0x190210bc6d9042d 0x1af430a46418db2 0x19ee35e867c8c2b 0x197a2f3c6bd0bcd) (w 0x1994316465f8d7a 0xe7e1cf801a8c5b 0x6a1aac3550035 0x1e9c00d435186a2))))) (q (q (q (q (w 0xd1e1a3801a8ccb 0x6a1a9c3530035 0xe6c00d435786ae 0xe8e1d1801a8737) (w 0x6a33ec7db0035 0x210400d469390a2 0x1a5e422801a8d2b 0x6a35ec8290035)) (q (w 0x218400d46c590ba 0x1b6642c801a8d93 0x6a373c8490035 0x1ce400d46e99022) (w 0x1bb6426801a8dd7 0x6a378c7f70035 0x1d7c00d46f38e2e 0x6600c83a48037))) (q (q (w 0xe9237ac7ab0749 0x541d2400f801e 0xe963e286f4802b 0xd1a332c1d30cc9) (w 0x78c1ab43478f52 0x142e0ed850a86af 0x1a4a33ec7970cf9 0x1ebc34a46938f7e)) (q (w 0x1a5e3d986968d2b 0x1b1235ec7a30d79 0x1f4436446c58f9a 0x1b663e486d88d93) (w 0x1ba2373c7b70dcd 0x1cb437546e98f3e 0x1bb63dd86ec8dd7 0x1bca378c79b0de1)))) (q (q (q (w 0x1d4c00d46f38e16 0x1bd62c389488037 0xce237fc1ed13e1 0x1c2e18588e7122a) (w 0xa1a38bc1ed0a31 0x1dba39cc1ed122e 0x1ce23afc2df05c2 0x1ce62c3891f117e)) (q (w 0x1e9e18580f10549 0x523d5c65d0549 0x16ba3e2c4cf09b2 0x1fde29e87db847a) (w 0x109c21683bd0aea 0x20a6251881191c6 0x1a142e0824f065d 0xdcc2f048418b2e))) (q (q (w 0x211621b8435080a 0x2126453835f10e5 0x204a3fbc7f70b55 0x1fda426c7830616) (w 0x165c428c425077a 0x179242cc4a311d2 0x1c2a42ec2790262 0x2784473470b85be)) (q (w 0x25a430c30b04ea 0xffc4a848e3847e 0x2bc20a49158802 0x25261f5838e922f) (w 0x25b405789a7071d 0x26b43ad806707d6 0xbcc17e882b105a 0x269e4d7841492a3)))))) (q (q (q (q (q (w 0x121c05789bf8242 0x2424499828893e3 0x8dc48d4933923e 0x170248dc5b30b5e) (w 0x99c1154a338b2e 0x3742f04a3584d2 0x47c14f8210946f 0x14fc25b85bc9473)) (q (w 0x7bc13d89529477 0x8324a9c20f0546 0x28e251ec1d703aa 0x1d6251cc6390c1e) (w 0x105a51fc7110386 0x3942f44a4189e6 0x48408f80b3014e 0x374053811a9487))) (q (q (w 0x291e13e82a4948b 0x11ec2094a4981ba 0x29362748a329497 0x293e41283230ef5) (w 0x293c18e831f0f25 0x16b41e0853c863b 0x15bc2b082a4949f 0x181c48488cb082e)) (q (w 0x2946070811b0c12 0x28ca529c59b0b5d 0x47a52ac4e90646 0x12dc3424a5781c2) (w 0x1c4c0d7875a94b3 0x3140698346835f 0x29761e085ae94b7 0x144a52fc0d3084d)))) (q (q (q (w 0x6435e4a6183d2 0xe3a531c00f002a 0xa9a532c06706be 0x543644a6783fe) (w 0xd12534c8b3001e 0x144c3de4a6b8646 0x29be0ea81db14db 0x47a51bc0e5146d)) (q (w 0x6c43844a7180ce 0x3841524a738386 0x29de310816e94eb 0x213c42d85330a21) (w 0x198a53cc349069e 0x85e1608319042e 0xc661a683490825 0x191a331c1b114d5))) (q (q (w 0x1a62132c2650c02 0x8bc29d46018c76 0x14ee1958a32845f 0x191e1a58349130d) (w 0xa8a34cc5270a25 0x7541074247848e 0x13a441e4a6b83ae 0x2cc0904a7b8efa)) (q (w 0xd9448a4a7d80b6 0x29fe18c8417082a 0x1e42540c56d0549 0x83a541c8b909d2) (w 0x15dc2d74a8580ce 0x8bc28c4a878532 0x2a2e29885aa9513 0x148c34c4a8d8b2e))))) (q (q (q (q (w 0x2a3e1f1838c8d33 0xe3a548c0670241 0x1544de4a9387da 0x6400a8692937b) (w 0x16c1094a95801e 0x18d41094a9783de 0x6c40a24a998242 0x2a7606d84449537)) (q (w 0x1462531c83714c5 0xeb43664a9f83ca 0x2a0c48143a98752 0x203a1d6c8b90f22) (w 0x2a0e2ef860303fa 0x2a8629185270a21 0x2a8e12a82590c85 0x1b9a552c2fd11ed))) (q (q (w 0x222c00c800f002a 0x2aa60418090954f 0x47a555c3ff0825 0x3844d24aad8c1e) (w 0x1a1c1c74aaf871e 0x47c1f68ab18c16 0x144c2b285a89567 0x2ade36184f8956b)) (q (w 0x109c21483bb06d9 0x2aee00580c51573 0x110421f804f020d 0xe2a55ec4071576) (w 0x34c343842906b2 0xdbc08f83530c16 0x110421f80db0206 0xdb255fc4071576)))) (q (q (q (w 0x10a41dd8ac1801e 0x23341504ac3884e 0x2afc55e4ac5823e 0x197c1ff8a4a958f) (w 0x299455183e307ce 0x24242f686870422 0xd7c2c286090c16 0x2b2633f83768cbf)) (q (w 0x76c53589a10a29 0x7a410949a183aa 0x19e433d86031546 0x29941c583e306ee) (w 0x47c30585ed0d0e 0xd7c4d08307053e 0xa7e0ff81fd0b0a 0x19e6459801914d1))) (q (q (w 0x1a8c33dc687130d 0x1a0c45f8aa094d3 0xddc4bd89871546 0x29f452185e70cfe) (w 0xd7c4d089bd148a 0x258c4c34a458b0a 0xe5c1bb822f08f6 0xd7c2c2867f0dae)) (q (w 0x217c274877e92c7 0xe3c1f18a449543 0xcd432f8a390d16 0x16141af89a1060e) (w 0x8bc4f68952866b 0x18e445f821104b2 0x299434586830cba 0xd7c4d0839107c6)))))))) (q (q (q (q (q (q (q (w 0x1b0427c422f8b0a 0x258c343848307ce 0xd7c1bb897b130e 0x9544c6465f8cfe) (w 0x197c1f1822f14ca 0x2b1407280dd0dae 0x7bc2f6820e845f 0x8bc52185e90c16)) (q (w 0xcd456280dd01ca 0x16141af89a10baa 0x8261048a88845f 0xce40f282d7150d) (w 0x13e423c82090426 0x19bc31c88bf0d82 0x299434586830d0e 0x16142ea839107c6))) (q (q (w 0xf9c27c420986be 0x245452542558906 0x24243608255072e 0xddc4c386830d0e) (w 0x28c33f86d70412 0x26840908a7d1486 0xa7c0ff858506be 0x139c5314209845e)) (q (w 0x183408b422f89c2 0x21ba14fc65b04ab 0x138641583358bae 0x2afc3c7465f80ce) (w 0x182c343898f0f92 0x11041b780db023e 0x47a337c407087e 0x1b0610886358c6a)))) (q (q (q (w 0x208236bc5d710fd 0x20324a9c5d70562 0x25ee4a989638562 0x1b324c6c10f158d) (w 0x16bc4d0c53108f2 0x29924f6c5971222 0x1824341820909ea 0x16bc29884790d9a)) (q (w 0x22dc2cb82fd1222 0x1db42ea85cf116a 0x21fc1af858513e2 0x215c45487c9131a) (w 0x19ba4c6c29b1146 0x19be0878abd02c6 0x27b24c6c5d71319 0x174441e883b12a2))) (q (q (w 0xfac1c786830b96 0x20e4416896d0b0a 0xa6c337898d1066 0x19be4bd84e10cbe) (w 0x1b642d784ad0029 0x139456180d3052a 0x22d445b859709be 0x101c55d85d50b9e)) (q (w 0x18224a8c8ab10fe 0x82448c89111342 0x22d445b859705fa 0x27c43b685d50b9e) (w 0x20e44a8835f0b0a 0x197c45188571152 0x19bc25b897b09c2 0x12b414a85ae8413))))) (q (q (q (q (w 0x13942cb8a631586 0x174441e883b09be 0x254641b84070b96 0x172c3078a5714f5) (w 0x25444168a650d16 0x8241f585d71066 0x25ec32f84e10cde 0x82422d84e08413)) (q (w 0x14bc2de88b28413 0x56406b465f8a5a 0x25461bf84428cdf 0xadc104498d8206) (w 0x1f41e6808e8413 0x298c21f80710056 0xeec24e822f06da 0x101c06884290c32))) (q (q (w 0x121429986cc80e3 0x1c4389422f8b0a 0x61c15b89ad0efa 0x1c60d481930356) (w 0x20f24d0c58513d9 0x20ec17e89a10b96 0xfac5328683045e 0x20b41af845b1072)) (q (w 0x6ac4d688331056 0x1c610482b700e2 0x22ac00c80150db1 0x8be06283528413) (w 0xd4c0f089690749 0x974515496986ae 0x28ae062842893db 0x28e62eb85d51169)))) (q (q (q (w 0x25d651c89751075 0xd52521ca5d1221 0x175c4464a45881e 0x1c6038882f1497) (w 0x152252bc0e10f0d 0xadc0384a5d87a2 0x29f60318a9294f7 0x15fc1ae85390a21)) (q (w 0x2a4e18c88429513 0x104a551c3bd06d9 0x5ca55ec6d30d4a 0xe1255fc0e10616) (w 0xe1441f4ac786de 0x10fa565c34b0692 0xc2c1504acd89be 0x3c1a94acf81c2))) (q (q (w 0x10a425084950136 0x202568c04f084a 0x2060c18181049a 0x140a0c1c4a30859) (w 0x2b1c21f424d88f2 0xda227ac4b709ea 0x2a8a339c5db0ce6 0x1faa563c42b006a)) (q (w 0xc944e04ad38bae 0x25f62c2897c95ab 0x16fa56bc32d0b81 0xd7c48b4ad98a8a) (w 0xbe425888f6922f 0x2b762c588f895b7 0x16ca56fc0631431 0x282420c4ae18946)))))) (q (q (q (q (q (w 0x245e22c891695c7 0x2b9622a835f0829 0x118e22f8463082d 0xa8e0eb81d90545) (w 0x1c52573c0e90871 0x61c0e2811f00c6 0x1a2427a816e95d3 0x234c36a86d30c42)) (q (w 0xd3c1a487d9109e 0x13d641f830b0332 0x13d422a84271085 0xcc56844f5907e) (w 0x116c421884b0c32 0x1944306811b08b2 0x20fc42785870512 0x1d7416f80ad033a))) (q (q (w 0x1ea439b81070276 0x9d423683a110aa 0x36c21f8347101e 0x2bae23984710882) (w 0x13d4576c5031095 0x1dfc092812301b6 0x4bc575844101f6 0x203c236847108e6)) (q (w 0x11c42398441013e 0x11cc04f844089eb 0x67c5764aeb88e2 0x1064353860f0236) (w 0x16240568349069a 0x2bbe281884b08ae 0x2bc62128033084d 0x4ec3ae8aef1086)))) (q (q (q (w 0x110406d810702ea 0xaec39b8aeb068e 0x11c423984f5104e 0x27c457644f588da) (w 0x20fc1a4806708b2 0x1d740ce8a5f1086 0x110408381750276 0x209c236847108e6)) (q (w 0x1f645758347056e 0x13d43fa82b90e6e 0x19ee33d860a89eb 0x46a4f8c19f13e1) (w 0x121c22b89a7934e 0x217a575c0af033e 0x72c2814aef8b92 0x2bd60e0850295e7))) (q (q (w 0x47c57bc0670fb1 0x1d7409d877e95f3 0x2bf6056811a95f7 0x2bea57fc1ab0235) (w 0x109a580c193033e 0xd2c1c54a5b94b6 0x1abc3438af70692 0xd2c1a6845315ce)) (q (w 0x2bde423883f0b1e 0x215a581c44d1085 0xd241a5838507d6 0x113c3578b058d0e) (w 0x2b5c3bf4b07907e 0x10e44ac80f110be 0x8ac41f844f160e 0x16ac2d7823d059a))))) (q (q (q (q (w 0xd3442a87a90696 0x163c236847108ea 0xaec2ea882692b3 0x2bdc39b895910b6) (w 0x256640784f5108e 0x1c2a56bc1270a05 0x1dfc3ae871504ba 0x61c0db81c10392)) (q (w 0x140c41387f50fb2 0x256442582bb0572 0x1cdc423846d08e2 0x13d640784f515ee) (w 0x2b9a4acc1b70a05 0x163c1a6834b089a 0x1604247831895ef 0x2c264918288960f))) (q (q (w 0x9462e182510309 0x2bea585c0e10efd 0x23ba0ccc199034a 0x1aca0d2c34d0696) (w 0x101c47648ef94ee 0x7040db813e91db 0xd2c477843c94ef 0x13642e148ef869a)) (q (w 0x64007834695f7 0x141c1e98184961b 0x2c4605b8288961f 0x16ba589c2f90b65) (w 0x12c42d84b1585f2 0x27406783468b63 0x2c662cb893a962f 0x27023d5c7ab0d65)))) (q (q (q (w 0x2c761968b1b8a8a 0x16bc16682f1028a 0x165c42a87a90962 0x290c275800e963f) (w 0x87411182cd064e 0x21543d48143027e 0xd1c58f8b218b2e 0x2c7c2e7885e963f)) (q (w 0x136c1db8ac0963f 0x2c5c28185090306 0xb340a281430366 0x2bc42ba85af0b56) (w 0x60e1a388550946 0x2c8e07884bf11dd 0x60e0c18b1f1095 0x25861a7834912c1))) (q (q (w 0x104c35186d1109e 0x2c7e2c48349069a 0x209c592c5d710ad 0x1b942c6885e964f) (w 0xd3c1a685910b2e 0x165c19682f49653 0x136c1db800e9657 0x2cbe4ac8b2d8a12)) (q (w 0x2bdc42384d70a05 0x2cc64608649118a 0x14c3408389107d 0x16ac1f0812d1652) (w 0x2564597850902fe 0x9d42c48b310e6e 0x12ac17e81530fea 0xb340a281430366))))))) (q (q (q (q (q (q (w 0xd2442a834b05ae 0x2566596850282a7 0x16bc2cd81450366 0x54c42a84ab0b66) (w 0x2cb62e6885682a7 0x54c5908b2f90be 0x60c4218b271096 0x209c1a384f5101e)) (q (w 0x2ca434f841882a7 0xd1c42a89588307 0x60a4acc59b028a 0xd241a68589016a) (w 0xbc215418384ea 0x60a58bcb1702c2 0x2c5c4218b2188ae 0x5140d889591096))) (q (q (w 0x16cc2d785750b36 0xaec39b82f9068e 0x210c22b8b1e92b3 0x11e425584b11096) (w 0xaec39b87d912b2 0x13d440782b70fea 0xfd4283495982a6 0x2c7e2f886d4962f)) (q (w 0x7b428b8b278516 0x213c2c3834f0692 0x145e2d685310fb2 0x2b9c598c8db0235) (w 0x9d405685169667 0x145c15d87368a2f 0xb3416a82b70fea 0x54c4ac875d0286)))) (q (q (q (w 0x20fa0a9c4f5101e 0xf54221451788b6 0x2cd642389598882 0x10e259bc459107d) (w 0x2ce61a6834b0b1e 0x67c28b8b310871 0x1aaa28bc34d0696 0x210c57b844d1352)) (q (w 0x2b428b884b0946 0x3a42c784790692 0x64c05a86a08a2f 0x12c43bf884b1086) (w 0x145c3ae81390956 0xadc3fa8b350696 0xf0400c82bb0e6e 0x28442a85af0b5a))) (q (q (w 0x256400c4517813e 0x26a604f80a110aa 0x2cd62d783c10b59 0x136c58b49a99352) (w 0x62c0d0877f0e2a 0x2bc35041a1830e 0xa2430b814a8d43 0x9d416f8589016e)) (q (w 0x1a8439b82b90fea 0x128c3ae88430342 0x11e4592884b0956 0x6862d7812f0696) (w 0x6230bc58f1645 0x26a44238b350342 0x68642a8517104e 0x2dc37286490511))))) (q (q (q (q (w 0xd3413a82df0b12 0x173c4254517869e 0x2b4598843c8d43 0x1fd4074819f08a2) (w 0xd2c15d82b70e6e 0x26a62c684bd069a 0x28a4421844d0305 0x26a442582bb0e6e)) (q (w 0xadc3fa859710be 0x26a625686188307 0x1cdc00c8b211086 0x215422082bb09ce) (w 0x60c423890f1096 0x27c050875d0282 0x2cbc41382b70fea 0x60e04e859b0b2e))) (q (q (w 0x186253ac27514e9 0x1a342c488430962 0xaec39b8a750cae 0x2c8613a834f069a) (w 0x10f4359865d11cd 0x2c8442380f10992 0x60c09c877f062e 0x2cbc41382b70fea)) (q (w 0x16442cb885f0b1a 0x2741a6834b0342 0x686592884a8307 0x28404e8a290d41) (w 0x1a9423c841a9643 0xa242c886510b56 0x210c2c480b70a2e 0xb5c1a4834d1642)))) (q (q (q (w 0xae43fa82750b1e 0x2dc50a82888a2f 0x28561a4834d0b12 0x210c256836d0851) (w 0x165c2d58479142a 0x9d411e851710be 0x1d7415c87f50602 0x28404e800b0272)) (q (w 0x145e41382cd05ae 0x10f425b84bf15d9 0x9d43d3865b0d62 0xbf40a881550fea) (w 0x145c3bf814101e2 0xb341a6834b0b1e 0x18c41094155904e 0x1ce40f6825f0a2f))) (q (q (w 0x14c1a4884f10ae 0x5443fa812d0fb2 0xaec41382d705fa 0x2a820a8c09f013a) (w 0x5040b1890f0d42 0x27c05084410d43 0x209c0aa884702a2 0x5460c182cd0576)) (q (w 0x23040b7861f0ca1 0x1fd418580e10322 0x1a8409c82fd0efe 0xf5400c89a91086) (w 0x21542208443096e 0x27c050809d025e 0x1d7209cc2cd05ae 0x23043fa82fd13d2)))))) (q (q (q (q (q (w 0xd2c57b86b30be2 0x28a40d0415585ae 0x4e442381551086 0x2cca09cc0a1013a) (w 0xd341a5819f08a2 0x1aaa0aac0e90b1e 0x2bdc22685891266 0x5544258a291086)) (q (w 0x28520aac0ad0692 0x139c00c41a1890e 0x68442184411352 0x554423890f1096) (w 0x1d740a087f504ea 0x4e441382f905e6 0xb5c16681510e6e 0x274050809f0306))) (q (q (w 0x13d4407885502a6 0x109c1dd8428813b 0x212c2e888568143 0x2c7c143413990b6) (w 0x5461bc88c28283 0x170a09cc09d0271 0xc8c41341538a86 0x174442d41558bae)) (q (w 0xb5416785c08307 0xf5653c88568343 0x3c4473858f1295 0x13543bf88470616) (w 0x12dc1a6834b09ba 0x215a350caef0c3f 0x27442d894b8ba6 0x213c2bf8a7893d3)))) (q (q (q (w 0x2bb615d88269543 0x1b2c53c49e993d2 0x1fd413a85830dca 0x164c1a7834d056e) (w 0x215a590c58d10b6 0x2c8e04e885b0b8a 0x216a592c0e90879 0xd2c5924b318b8a)) (q (w 0xc5c53a4b25869a 0x211c26b877f1667 0x1a3c358865d164a 0xd3413a85830ae2) (w 0x12dc2c9858d069e 0x2cd60e385048d1f 0xd3413a85830ae1 0x2cee2c9858d069e))) (q (q (w 0xf5259ec5c9104d 0x20fa1eac6ab117e 0xf545738b3f88a6 0xd341a5858f07ab) (w 0x50c2528af09683 0x101c30e809f068e 0x25840f68b269687 0x19c22c899e964f)) (q (w 0xd2c42b883f14f2 0x2d1642d857f0692 0x2d0c3ec8b479086 0xf525a1c4d50342) (w 0x216c2bf834d0696 0x2d0c42383d58b1e 0x1cdc591885f109e 0x13d404e813913d2))))) (q (q (q (q (w 0x101c421409d901e 0x213c1bf8b45087e 0x10340a2413989aa 0x4e609c809c89eb) (w 0x13e21f804f0881 0x216c59e8b2110ad 0x4e6407813910be 0x215a4f4cb050d45)) (q (w 0xe2c34188bf1542 0x212c41f845b00ce 0x216c1a4834b0272 0x11c427481448273) (w 0x44203804f13be 0x4e609c87d893bf 0x121422a89e90631 0x12a428143198b02))) (q (q (w 0x29dc09682b901b2 0x20fc00a83191096 0x1114206804b06f6 0x240088855009e) (w 0x217a025c84301fa 0xc6442584d50b8a 0x12c4218857107e 0x101c4a8404b90b6)) (q (w 0x4e439b80fd0096 0xef429e404b813a 0xb5425885b1084a 0x51409f821d059a) (w 0x11c41bf844302fe 0x2740088407009e 0xa643fa40d98096 0x22fc08e89610146)))) (q (q (q (w 0xe2c34586830c1e 0x1cdc22c80670273 0xd241a580db01fa 0x38409c417f8b0a) (w 0xd241a5845900ce 0x61c0b841398b0a 0x14c0328075025a 0x2a0c10981fd0bf2)) (q (w 0xb7412f89dd0616 0x1e941c982bb104e 0x14001800110a6 0x18842f88287101e) (w 0x1b54051865d0c72 0x9d446981ed164e 0x4e439b82b90fea 0xb4c16681f902fe))) (q (q (w 0x1dfc0a2821d057e 0x4bc407834f0692 0x215c04e80090022 0x213c2c2883f0fb2) (w 0x2662000c0d91086 0x14543ae87f503ca 0x28c23c848712c2 0x1a0c20c897d117e)) (q (w 0xfac58289970d46 0x426b884b08aa 0xd241a6834b096e 0x1f6442b804b069e) (w 0x210c4278585107e 0x8740fc400181b2 0x15ec081817f028a 0x24008804f088a))))))))) (q (q (q (q (q (q (q (q (w 0x2362001c84f0fb2 0x422280030206 0x20fc04e837f0022 0x13a000c0d91086) (w 0x274000847308e2 0xd2c22a89948003 0xdec22240038692 0x12e203804e800b)) (q (w 0x16fa03ac04d0885 0x40c2388145059e 0x15e428d8443009e 0xdfc42f80110ae6) (w 0x144423c8a8c81b3 0x242445f897d14f2 0x210c22a80030d06 0x213c41f80d913be))) (q (q (w 0xd3c1a4834d10ae 0x68427a400390be 0x287426a8103009e 0x217c1bf80031096) (w 0x203c00085570b1a 0x2bd2000c09d0022 0x42c0a2813d08da 0x19142e988268007)) (q (w 0x216c00a807f10ae 0x6cc28184ab0952 0x68400888550286 0x17040bb850281b3) (w 0x36606c847508da 0x140c2a281c7065d 0x11d423685bd0b82 0x68406c8145027a)))) (q (q (q (w 0x209a06cc09d0022 0x61c0e388ef0616 0x5ba085c0f10b1e 0xd1209cc30b032a) (w 0x1c5409c882704da 0x1884085850907ee 0xb34167843d0d66 0x12a4078821d0446)) (q (w 0x1f143bf8145027e 0xd2c25b847109ba 0x44097834d10aa 0xf54427410b8b1e) (w 0x3e40be87371466 0x42c0d080d90006 0x211c04e8011101e 0x28cc0c140038002))) (q (q (w 0x175c41340d990ae 0x215c0aa80d88217 0x4fe57687368273 0x51430b8b010332) (w 0x36409c83050efe 0x44097880f0342 0x212c0008847013a 0x2c1450540d98006)) (q (w 0xd341a5883f089e 0x212c06c84b70b1e 0x4423880f0006 0x36659d87f48007) (w 0x114c1c588c715cd 0xae43ec873700ce 0x163c1a4834d0696 0x212c2278a92825f))))) (q (q (q (q (w 0x8740a184ab0962 0x11e423683c10a7a 0xa1c16b85af0b5a 0x1b4c2f88b290d4a) (w 0x7b446986d50d96 0xd243ec884f0b0e 0x1fd45988275069e 0x6cc2814139825e)) (q (w 0x20fc09c885682ab 0x44407800310be 0x60008847013a 0x2b9a001c063023d) (w 0x163c1a6834b08a2 0x4e6063891c813b 0x15d40274171880e 0x5f650d85b282ef))) (q (q (w 0x36c07e8b39108d 0x60e238893882ff 0x66623c84a51525 0xb360d98b0b15d1) (w 0xd241a689b10235 0x1cdc0db877e85a7 0xd341a58ae7034a 0xdee20584268633)) (q (w 0xe4e42a80151619 0x4b2002c0fd0009 0x10621e0c0db00a6 0x134c1c943d59612) (w 0x167423b446d899a 0xf442e14473899e 0x23404044f5879e 0x604096804907a6)))) (q (q (q (w 0xde420389fa8093 0x2361738a148103 0x129c254885b0eba 0x15d42d5451b88f2) (w 0x16c61d983b7084a 0xae43fa82750119 0x210c046c85b0eba 0x11e425084a70952)) (q (w 0x13ba30bc5010bf3 0x23ec19c4645836e 0x1f644d4825d1086 0x187c42d84ef024e) (w 0x1d7418582df0d42 0x704413877f0e2a 0x61c0e581b70392 0xae43fa82750a12))) (q (q (w 0xe741cc86170bf2 0x2c9407487aa8bf3 0xaf230fc2750c2f 0xa7a350c2830662) (w 0x16343ec8a7500c2 0xa7e07084d510be 0xa7c423858f0c3d 0xd0c47b429f896e)) (q (w 0x2b414f831710be 0x71c38a877f0eba 0x1a8441381cd037a 0x129c2808509030e) (w 0xa7e40785f90e6e 0x217c26a8b41108d 0x216c2c1880f0d1e 0x128428d88428c3f)))))) (q (q (q (q (q (w 0x146c30f85008a37 0x17e439b8275053e 0xc2c30b429f901e 0x1374423877f0b1e) (w 0x209c596885f09aa 0x17e439b84b7056e 0x12845818a928a37 0x2be441f461788f2)) (q (w 0x185c2848187167e 0x1acc355860f1212 0x17e439b8b2501d2 0x185e22c8af88bf3) (w 0x17e442384d5165d 0x156c2b182b7104e 0x209a28dc4b70a36 0x129c42d82b71296))) (q (q (w 0xa7c3fa851b0a02 0x2cdc20a429f901e 0x36c30b451b8692 0x1a9c3078379088a) (w 0x2bc57b88470a36 0x125c25183931086 0x140423c85d310b6 0x209c0ce883f118a)) (q (w 0x146e15c8737056e 0x1d7425584a5168d 0x211c23685010a36 0x20fc15c8737025e) (w 0x71c15e451b909e 0x112c42145f98382 0x11b42528199108e 0xa7c2fc85070a12)))) (q (q (q (w 0x2b416f813e8333 0x1a9414381990eba 0x1b543698b270be2 0x9d4469858703da) (w 0x20fc427851b0fea 0xa7c407834f0692 0x112c423413f8fb2 0x146e18682a48333)) (q (w 0x2aec0dd81070881 0x210c38a804b080e 0x141c1c4845907de 0x1cdc23680670c8e) (w 0x1fd409782b9108e 0x20fc42787d911a6 0xd2c09f86810d96 0xa7c407834f0692))) (q (q (w 0x11642f1412f90ae 0x125424c88430eba 0x4fe1a4834b08f2 0x2c1c3ae82cd0a05) (w 0x2424345860f101e 0x4bc1f083870d06 0xa7e033834b0692 0x11cc52d80d910bd)) (q (w 0x1a2414f88430812 0x203c1a4834b070e 0xf84033813f0002 0x11ac23b40d9825e) (w 0x11644238843081a 0x43d480d908a6 0x4bc1f08067027e 0x4fe206804e81b3))))) (q (q (q (q (w 0x114c57388c7070d 0x36409f88470b1e 0xd241a6834b00ce 0x36609783e1101e) (w 0x1dfc0c0807907f1 0x231418c817f034a 0x5fe407858f0002 0xf840bf86811595)) (q (w 0x11cc577882682ff 0x210c24a840915e6 0x4fc423817f0896 0x20fc1d0812f0002) (w 0x109c05f8346827f 0x5fe24a840915e2 0x23623c84990119 0x209c000847315dd))) (q (q (w 0xc6428141a595e6 0x112c5658681118a 0x69420688470b1e 0x4fc0bf8843011a) (w 0x203c41f80d90e6e 0x4fe2d1812f07c2 0x8440bfc1fb0a41 0x1941c4868b0c72)) (q (w 0x215c41f871504c2 0xe4c1fa83d1079a 0xf841a4834b027e 0x22fc550413f825e) (w 0x1c5403283890d06 0xe4c1fa8857107e 0x168c1f083490696 0x1cdc06c883e834b)))) (q (q (q (w 0x11dc24a8843011a 0x409f85730af2 0x203c09781a50b46 0x25f421f81988003) (w 0x7ec290884f0af2 0x1a0c31c89090422 0x98403283890d16 0xf3442b883f0e2a)) (q (w 0x210c1c983f507a2 0xd2c23c84a3092e 0x2361f08349069a 0x7ec29085730fed) (w 0xe2434586390422 0x20fc38a826100ca 0xfd41e883cd10ae 0xf841a4834b0726))) (q (q (w 0x4fe2cc87f681b3 0x216c097808d01b2 0x152c42b40018002 0x15a42dc884f0a22) (w 0x22fc38082a50ab6 0x1acc35586b10cba 0x1dfc0788317087a 0x163c26784d110be)) (q (w 0x11b41e788470726 0xd341a58001096e 0x4bc407834f0692 0x2cb441340018fb2) (w 0x234c42f87f5056e 0xd242d5884f0b2e 0x2361db83b5069e 0x22fc0468aa110b5))))))) (q (q (q (q (q (q (w 0x1f6403283890d06 0x20fc1f083490696 0x41fb871510ae 0x234c4274001825e) (w 0x1cdc15c87d90fea 0xd241f58acb08b6 0x1a1c000884b069e 0x2582046c83f0da2)) (q (w 0x27453d40d98b0e 0x212c40782b90e6e 0x23604686af0002 0x263c39b82bb0215) (w 0x213c46986d30d12 0xd241a5808d0fea 0x4425883f069e 0xb8414340018fb2))) (q (q (w 0x2764d7811c811b 0x1102000c00110ad 0x11e4545410b881a 0xad4000412f8a22) (w 0x69625184248333 0xa6214fc4d50b79 0x112c44042cd85fa 0x235218cc871111e)) (q (w 0x23841534347816a 0x3c00c8696870f 0x29121c4c87d002a 0xe4e222844106fe) (w 0x11ae18883150bdd 0x2d43ad89190fe5 0xbf43ad446d815e 0x156c2ab82a488ef)))) (q (q (q (w 0x2ac05c85e88a97 0x5400c86ea8ab7 0x50a2b4c747001e 0x23841524143859e) (w 0x231446580e90b1e 0x8f4165822a859f 0x201a2f1c5af0b56 0x1f2417d82f11396)) (q (w 0x12c443f45f99156 0x185e05680b50eda 0x826455800f0411 0x82230fc18915f9) (w 0x2b32323c4af093a 0x50c0c04681881a 0xe842758a330d1f 0x3cc53381f48d43))) (q (q (w 0x190c31f85e70c46 0x1c061e383748c47 0x2360ea81d90119 0x3c432d86b1140d) (w 0x23238ac58f11ce 0x174c3e3408d8b06 0x1dfe1af85148ebb 0x29ba3d2c1db03aa)) (q (w 0x4823ecc8bf0a62 0x97c51e480f80c2 0x14c42ab8a6c9097 0xbec18289110546) (w 0x1f3c26e8b2b1466 0x76456789450ee6 0x22fc0ed87c103a6 0x83c31788cb0c62))))) (q (q (q (q (w 0x7540eb87ad00ce 0xac43ce82b90e56 0x214e07482a683a7 0x1e540e982b70f41) (w 0x215603387ac83a7 0xa9c32c85ed041e 0x7540ec81d701d2 0xac43ce858f0f2a)) (q (w 0x215c15c872a90af 0xadc038872a90af 0x1ee43ca88570572 0x156421b407183a6) (w 0x215e3ae87a083a7 0x1c603887cb056e 0x29aa3aec75d0f95 0x217e2f6885590aa))) (q (q (w 0x482463c48512ed 0xaec3d048d38336 0xa1c2d38a6e91b3 0x160c45f891f03aa) (w 0x23be0ec80710f32 0x23ee0ea81d71509 0x236038808d0f31 0x1e7249cc2b310ad)) (q (w 0x7640eb893910a6 0x215a477c8ef0cae 0x215e477872b0576 0x23be3d688fb0f29) (w 0x214e0ec81d710a5 0x214a49cc5d10f71 0x1e640ea8541120a 0xb5c497494580e2)))) (q (q (q (w 0xf0c11f853c925f 0x1eb43d287bc9297 0x7642c886e50d96 0x1c43cc858903b6) (w 0x249e493897c8d97 0x2dc2d782f90ea1 0x1a944be841908f2 0x16243d2835f0da6)) (q (w 0x1b2c3de80710f32 0x1eb442b87cb07fa 0x1f3c32b895e8d97 0x75c2c885970d1a) (w 0x1c43cc81db03b2 0x19642f6884a8d1b 0x258625585ae8f4b 0xa1c05b82d70ea2))) (q (q (w 0x16240ea81d90516 0x1dca4bbc0710f32 0x27743e7830505ea 0x1924465895f12ba) (w 0xaec3d0868d12ee 0x1cac15a879d0d1b 0x75c224844d0f72 0x1c43cc858907fa)) (q (w 0x1a324cac8570f96 0x1c43cc858903ae 0x1cac42b87cb07fa 0x175c3e3468d928a) (w 0x1ee44ca86cb0f42 0x17b4477468d8d1a 0xad439589bb0c9e 0x1c43cc868d0f3a)))))) (q (q (q (q (q (w 0x1b2e25887508d1b 0x279a477c5750855 0x1b2c2d949458146 0xa1c29880ad05ae) (w 0x161c365c5130516 0x18c448f88bf0f7a 0x7643ca87ad11f6 0x1c43cc81db03aa)) (q (w 0x1a343d888570f96 0x1e823d6c2b50e56 0x28c3b9812d036a 0x36c07880530666) (w 0x29ac51e828b050e 0x18e42f882a3054e 0x7540ec81d70cba 0x1eb43ce80710f32))) (q (q (w 0x1bd43e342a38f2a 0x16b415d82d70f42 0x1e540ec81d70aea 0x144c29888570f96) (w 0x7540ed82a30daa 0xcce03887990b0e 0x257c09386a10f9d 0xa9c06d80710f32)) (q (w 0x1fc46c81d903ae 0x232c15380f10ee6 0xa2c3328649002a 0x32405f84ad0936) (w 0x4e421484250146 0x1b5428a83590666 0x1f040ec81d70546 0x1a343d881db03aa)))) (q (q (q (w 0x215c3e587ad0f3a 0xa8e03887990b0e 0x195c48f88bf0d95 0x161c151872b10a6) (w 0x1e640ed81d503b2 0x1e7434687b100e2 0x1ef442b87cb0f5a 0xa8e1e7850883b7)) (q (w 0x76c2c782b30f39 0x18c43ec89108667 0x174c11c82d70f96 0x75c3de87950dea) (w 0x155c038879903b2 0x1f3c3e383330f42 0x1ee20edc1db0b16 0x1bd43de43338bae))) (q (q (w 0x1c44dd87988aaf 0x129449c87ca8ccb 0x2b421387510962 0x1f1c03887990146) (w 0x1a360ed87b5080e 0x1a3414585870f79 0x1c43cc81d503b2 0x75442f864e83ab)) (q (w 0xb7c2ab41d58f2a 0x1d443ca82bb0f42 0x1e640ec81d70272 0x1ed420387c700e2) (w 0x1d740ea872b03b6 0x4e60ea872b11b2 0x193c2f6884b0f8d 0x215439541d58f2a))))) (q (q (q (q (w 0x1e8432785ed0576 0x257a0eac79503aa 0xad43ce87950f4a 0x1e640eb89bb0e56) (w 0x4e43d887c700e2 0x25dc199407183aa 0x1f1c03887cf0b2e 0x1c60ea81390f62)) (q (w 0x754038808d0f95 0x1994395407191b2 0x75409c87b100e2 0x236253817c80e3) (w 0x1cda09cc053071d 0xd3c285417d8332 0x7561da85b08333 0x27c2054c0a910b9))) (q (q (w 0x163c3d341d788ae 0x76e2c3871683b3 0x2afa199c18b0e15 0x116c53e434f8322) (w 0x155e2cb8a428a17 0x24ca2d8c58f15cd 0x161436646658b12 0xea62c283a88d1b)) (q (w 0x1bfa169c2d302f9 0x163c1c346a18b0e 0x9bc10c8270870f 0x9c62058aba84df) (w 0xea2365c45914c9 0x4433743a98756 0x120c1cb43ab8012 0xb94132447b88f6)))) (q (q (q (w 0x2b1a241c07105b6 0x246454385b30aea 0x19be25880d105fa 0x1b364ff894f0e75) (w 0x16cc37fc94b02c1 0x6660cc86e48e17 0x104a0f9c1f30515 0xff4225835f12b6)) (q (w 0x19ce03886728e2f 0x105c395c9230509 0x16ac2d6847905ae 0x1d46255875a8e6f) (w 0x1d762cc849f1231 0xe1a3b9c3bd0b65 0x11ea1c3c8cb118a 0x16244be84190ab6))) (q (q (w 0x2c7c28a479580e2 0x22ea3ccc5870516 0xdb23cec11b11b6 0x3a408e4035806a) (w 0x1e964508a948f43 0x1c2a3d3c497094e 0x1b223d6c2f90956 0x132a3d8c0fd01ee)) (q (w 0x1442265c63d0d76 0x15ac2ac835d0a6a 0x8be069822e8d77 0x1ed6077827d054d) (w 0x1c42ed86050175 0x144c2b584368177 0x1c240d1874e8f73 0x6340cb87068347)))))))) (q (q (q (q (q (q (q (w 0xfb4437418d8346 0xa8c281419787e2 0x3bc07980ba8347 0xc8c17a40bb81d2) (w 0xfb645f86a08547 0xdd21f8c1bb0301 0xfd400747bd8cfe 0x64408f47c187ee)) (q (w 0x1c42ed47c781c6 0x1e03880068bb7 0x24522efc0710bbd 0x1c42f447cb80e2) (w 0x178603885e08bd3 0x190a2f3c0710bcd 0x1c420e464380e2 0x18fe038863e883b))) (q (q (w 0x2112301c0710c05 0x1c453f47cf80e2 0x17be03885ee8fb3 0x85a132c07104c9) (w 0x1c451b421780e2 0x11ae038846a908b 0x188a2adc0710ab5 0x18ac100407180e2)) (q (w 0x179c32146238bce 0x221c0f687e09097 0xb40a2815e90a7 0x1892016c00b0062) (w 0x208a018c1f50bce 0x1e720fac8250d0a 0x2bc312c58f01d2 0x215e4cd889c90ab)))) (q (q (q (w 0x21762e685cf1131 0x54376485790ae 0x217e44b8019001e 0x15a246cc5e9072d) (w 0xe1246dc4b3093e 0x1dca1f1c3e306e2 0x7b414543bb8776 0x243439982750ee7)) (q (w 0x16aa47dc7350566 0x1c1439d49158aee 0x66c3a747058e92 0x11643ee4933831e) (w 0x2b43b149398fbe 0x256e4cf8510929f 0xfe24afc44d1175 0x38c3ce4977879a))) (q (q (w 0x88c180479d8322 0x12e434849958432 0xb7c588499b8976 0x3a4152499f8b12) (w 0x84a4d8c2750b1e 0x19c41ba49bb83da 0x289428849cb8d22 0x14ac29785ac93bb)) (q (w 0x279e0c7811e93bf 0x4724f4c0b50239 0x183430f49f18c1e 0x28562e5885e9417) (w 0x9d41098947050d 0xe1a512c58703da 0x17a43de438781d2 0x28de07784368f7b))))) (q (q (q (q (w 0x2bc251ec4070349 0x10aa521c4a3080e 0x14bc14f46e18dc2 0x17a433f429f8a5a) (w 0x296e2518508948b 0x1d2532c0670425 0x13742de405180a2 0x18aa03ac52d0a5e)) (q (w 0xdb4212462b8bce 0x14d42f74a6b95e2 0x12ac2d54a6d8a6e 0xa1a537c52b0a5e) (w 0xac41804905920a 0x1d603a8a6f065e 0x29be0f68587050d 0x21f432886a5122d))) (q (q (w 0x11e4251876b050e 0x277c2d582f905ae 0x207c13a852b0a5e 0x161c3f481ed0566) (w 0x24123b5c2b7100a 0x1ee243ec1ed0b0e 0x21b40f6853308a6 0x197c25b87e91142)) (q (w 0x160c191878d01c2 0x1ac432b88bf0b1e 0xa7c44589b10cb6 0x277c45785d1112e) (w 0x16fc18288ab0676 0x2014296852f1166 0xa7e159881f056e 0x225c450876b10d9)))) (q (q (q (w 0xa7c2e288af0b96 0x1d44e0429f9156 0x22bc44b88b31222 0x20dc2e985d70b9a) (w 0x8a4112852d043e 0x1d1a03ac8ab0a56 0x1d603a82bb053e 0xa1a10fc35f0831)) (q (w 0x120c132822584ee 0x2d41af86648453 0xd7c23e8aaa84cb 0x7a412c821284ef) (w 0xa7e30083f284b3 0x120e0f783670a29 0xe3a13ec27d0dc9 0x7fc2f0452b80ce))) (q (q (w 0x180c313452d8c7e 0x2c4a300c2010a5f 0xd7c48346038956 0x199605c85e08cbf) (w 0x15602a80e70239 0x1c0229dc4dd0a75 0x12ac4cc4701948a 0x190435c84908e8f)) (q (w 0xe5c1b284128c83 0xbcc23b476b88f6 0x84c122820288ef 0x12a4531478d841e) (w 0x18410947b98932 0x2016023820e8fd3 0x19d240fc25f0421 0x4741e580210706)))))) (q (q (q (q (q (w 0xebc4af84630872 0x118e1fe84170832 0x20243ff853b1015 0x2c643a546758ef2) (w 0x1cc43a0874d0e4e 0xd841b888d8906f 0x222e530864290db 0x2a7a44bc2b70e61)) (q (w 0x22862d98a870a62 0x14a629485270dc9 0x146439c823105d1 0x14ec3c548ab917e) (w 0x22be40d8893114e 0x18ec33b837106d1 0xebc24886b50d72 0x6560ca833886d3))) (q (q (w 0x12463ac82f91019 0x270456a831f0f45 0x1e8c192463b80ea 0x18fa33bc075063e) (w 0x1a4212bc25b04ae 0xaba12dc48b08fa 0x12ac3b446b58cee 0x12ac3b046b99126)) (q (w 0x1d4441848b390ce 0x89616d82248ea3 0x5960b381650591 0xdc41cb862d0405) (w 0xd6c1b9886c82cf 0xb260db874e8407 0x83a1adc03f1009 0xd6c21c80430076)))) (q (q (q (w 0x10e07784388077 0x66615285b70331 0x83e1b980590715 0x26609880ed0131) (w 0x291a076c5450d09 0x1d445e40ef81de 0x8ae03a822a86b7 0xbc2234c07508d1)) (q (w 0x1d417542f180ea 0xc9603a832485d7 0xbea176c07505d9 0x1d419342fb80ea) (w 0x3e03a800e864f 0x28d22dbc0751235 0x1d400a462d80ea 0x6603a8018802b))) (q (q (w 0x2b0a3e2c0750f89 0x1d4560480580ea 0x22f603a8ad090db 0x2b522f1c0750bc5) (w 0x1d43e0490580ea 0x1f0613d86e480eb 0x1f0214ec29d0dc9 0x6f439445958b2a)) (q (w 0x1bc2372c8ff0e82 0xc2432147c1801e 0x17bc18784ca91ff 0xbe4385446b88d6) (w 0x3c00c86e88997 0x241e00c86c48bdf 0x6bc0dc81b10e0d 0x6e6484897c835f))))) (q (q (q (q (w 0xe161e583c90709 0xf2600c80150f81 0x19f23e0c8e71031 0x244a48dc00f0032) (w 0x1a3c0c241b5836a 0x1cca347c0f900fe 0x241a489c7f1016a 0x1ffa483c00f002a)) (q (w 0x15a24ccc741016a 0x15142a185e3094e 0x165c39686851466 0x28d61b9843893bf) (w 0x201a128c32d04a1 0x1cc2522c749016a 0x291e4bf8727016e 0x1d9a51ac0f31469))) (q (q (w 0x1462164c92d0592 0xbc447b492d8a66 0x29d6071861e94c3 0x6b60da81ad0ef9) (w 0x6d60e581c10eb5 0x1fb43ea853b0eed 0x29e644b873494ef 0x28cc4e083d909d9)) (q (w 0x29fe24f8a6294fb 0x3c00c80150035 0x27d64fa87329507 0x246a23fc47f0405) (w 0x542f7491b802a 0x9c16e80308bdf 0x29c05985e8804f 0x10641af84628063)))) (q (q (q (w 0x134426d83c885bb 0x1dc4057874c950b 0x1d9c05787409517 0x1d3c0578728951b) (w 0x2a5604e84189527 0xff420c89af11a9 0x16ac1db850491ab 0x2a7e2cb84dd0fee)) (q (w 0x118a550c68d0d55 0x196c484860d0d62 0x19142804aab8cae 0xe641ce83b70a12) (w 0x2442322c7f70b56 0x145229ec5570a7a 0x2b8a28ac585157a 0x27c43594abb8b0a))) (q (q (w 0x2bc0ce88d493e3 0x160424289b691ab 0x12642548018957b 0x28265048412957f) (w 0x104a560c9030ef1 0x2812097c585025e 0x28d62c78a3506e6 0x47a502ca050b61)) (q (w 0x93c2f14ab19562 0x165c561ca330d0a 0x2b2e2a282f0958f 0x1442566c5430d09) (w 0x153428845a58b4a 0x12dc25f8ac0959f 0x25ce4b987fe9583 0x2b4624b84a70791))))))) (q (q (q (q (q (q (w 0x10e4262803f1395 0x1824355811d12be 0x7043b6403f87fa 0x23661b988d8898b) (w 0x231430686a508c5 0x46a231c6490ca2 0xf44d94ad58c96 0x1c5251ac373146a)) (q (w 0x92410b4ae38616 0xf562c483d4842f 0x46a573c2d71181 0xd7c1ea4ae98322) (w 0x2bb62e988b687ab 0x174c3a44aef8b92 0x55626e815495ef 0x22ea57cc2e5042d))) (q (q (w 0x9c4d147ab8f56 0x9e05a85890512 0xa324d1c9b50d4d 0x248c2c489290ada) (w 0x9d428d428d8832 0x2bf62ad847a8a37 0x298247fc30711fd 0xb5c0b04a618956)) (q (w 0x267c32583469603 0x26da581c275033a 0x195a582c487033e 0x22fc09745dd8bba) (w 0x129c2f7412f9212 0x150c07685e3092e 0x20640fa85971466 0x7d62d188250f3e)))) (q (q (q (w 0x17fa574c0e315d1 0xdcc1b4802708c2 0x106421a836106be 0x247c48488c5133e) (w 0x26dc2b186090c0e 0x6443ce8ae905a6 0x2d42c483fd01c6 0x138c27585ee804f)) (q (w 0xd8617885ae85a7 0x2664523872d14c1 0x1ca425b8ae286d3 0x26641b48b2b01da) (w 0x125c2f144618506 0x165c51989df01da 0x2dc3b845ff8e5a 0x277e2758acc8f3b))) (q (q (w 0x2b9a53fc4b314fd 0x11e435985af0be2 0x16241fe88f9086e 0x1772571c58f016a) (w 0xc1446889b109e6 0x165c57184b70b82 0x163c05a858907fa 0x17764b2843689e7)) (q (w 0x16240f6835f1249 0x249617c896091a3 0x76a4b2c1c70f59 0xaec39d4ae78a62) (w 0xf0c0d18568960f 0x12ac4b081610b32 0x25344cc81c70c06 0xa0c0518a4705f2))))) (q (q (q (q (w 0xdcc4d941618576 0x23443a1460383fe 0xff45838161129b 0x58615d890d04ea) (w 0xc4435586611155 0x180c3d588bb0bb6 0x9d42c5858907fa 0x7b405580b9016e)) (q (w 0x172c29248ab86be 0xba410a83110b72 0x1b4414381db0462 0x15941e285f10dfa) (w 0x298c353869f0d46 0x12cc24f897d0a2a 0x9d42c485a308f2 0x8c61af81ed0eb6))) (q (q (w 0x19441f186a50f29 0xb5c39c82870d06 0x1b6c33082310e16 0x3cc0d6855b0bb6) (w 0x7b41af88ab01e2 0x162c2c485a307fa 0x28c41587d704ea 0x2dc3ad80ab0172)) (q (w 0x4e20d6c833097a 0x36c39c812d0d06 0x25b438588ab05ae 0x142425b83e11066) (w 0x20c43a881bf0a06 0x28c05b875b035a 0x4e641587d70b46 0x9d41fe88d11065)))) (q (q (q (w 0x1cd43eb81391056 0x1cca09cc17d02c2 0x19450c41618566 0x58615d8160835b) (w 0xad440641bf8272 0x4e40df82318e6a 0x12dc38a87288273 0x16fc34283050646)) (q (w 0xacc39985430b2e 0xbe447b88db0e76 0x25320dfc283148e 0xff4159873304ea) (w 0x1cbc3a681bf0e76 0x249c0ed41bf8272 0x23dc298847905d3 0x2b62292c35f1222))) (q (q (w 0xbe43a982ed06b6 0xa322dcc59705ee 0xa362c4835f03da 0xba20dfc2bb037d) (w 0xba6415883312da 0x165c2df83d91465 0x14c423c82e887b3 0x1f5c2cb89110b5e)) (q (w 0x1c5440642e987fa 0x18ec3be8305096e 0x151458e85bf0d0a 0xba417f82f10b2e) (w 0x1e8c05b875b1056 0x1b44573891085d3 0x280c14686a305ae 0xba4415883312da)))))) (q (q (q (q (q (w 0x4e40df87d7107a 0xaec44b413987fa 0xae43f941bf8272 0x4e40df8735051b) (w 0x6fe2f082568273 0x3a431284f715b9 0xba605a8589097a 0x20820d4c1a91309)) (q (w 0x16da174c80705d2 0x99c134859b149e 0x1c3a133c3450c5a 0x1acc0e1860f0352) (w 0x3a442a88bb0eae 0xba227bc1870fe2 0x14343f242e98b96 0x4742a084190416))) (q (q (w 0x15c430785f11212 0x164435986ab0d62 0x9d457188bb0bba 0x2d42c483fd01d2) (w 0xadc15982e88ae3 0x15b449442e98272 0x204c0f6859191a2 0x15c42dbc81b1316)) (q (w 0x189605a858907fa 0x1a9401f83650831 0xfe2a08651123e 0x2aac48f81ed0a81) (w 0x162407489b10cae 0x234401f462d816a 0x16242c583fd03da 0xfe13a80e9016a)))) (q (q (q (w 0x79c303841d0331 0x118c0338541023a 0xc5401f88691556 0x3a413a862d0622) (w 0x2d42c4858b07fa 0x16241fe85b70982 0x14ba01fc001016a 0xc4418a820103e2)) (q (w 0x17c44d882a70a82 0x106451a86a70cba 0x16242c583fd06be 0x66613a80e9016a) (w 0x95a0f8c9f11175 0xc463c682130c52 0xfe2c5803f0c49 0x1f543ee81990fc9))) (q (q (w 0xd7c2c8403f807e 0xfa0ccc58903da 0xadc3ff403f8566 0x10760e3870a862b) (w 0x28c15b896512fd 0x19c04e8a0c88c7 0x16143f887f901d2 0x20022c8c2b70a5f)) (q (w 0xc542318591056e 0xadc3e94315807e 0xfe01f831508c7 0xfa18ac6870359) (w 0xfe09c82e90566 0x18343528a41068d 0x229c0f685410ca2 0x163c074857109e6))))) (q (q (w 0xba605a858907fa 0x1a8c2f886d10d41 0x124447b43478d4e 0xd1c4b5841708f2) (w 0x165c0f687370a62 0xacc2c488251036 0x2d401f83fd05d2 0x3a427942e98272)) (w 0x124415987d48923 0xfc09c82e90fde 0x124615b880a85d3 0x4f38b2e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,84628054328761381772509201),(2,999917328669024391),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(19,11327819759494068850763373958611950436188221071385),(22,544759510679549850211432243333),(24,15089819494548301324294),(26,13691822245),(29,6937316980618686927559484066004999),(31,626455995235149249623714603072),(33,846786653429897554816791928851),(36,549708549720457967030062203028),(37,122060220833927),(39,122060220809351),(40,118211594215559),(42,84628054391816724358004743),(56,231980319633811849511895247523618401842687926962634756),(58,1013429776952729733),(64,123709488275663),(70,1139534414541717664),(76,1062178850868924119162109984787),(78,12581075788782494711816),(80,117112082899092),(84,124824616379946375282081811),(93,215421516141055859897210675204),(101,9371635122109512581172),(108,1603336997177827369),(118,140204712902831),(119,11437512798288868728851),(132,963857191877664901),(133,122060489285782),(134,1134990676564910104),(140,16783288509300043988161167763106349064),(151,8458391277944215378823463190544452),(156,76468469196733523394297880),(159,139102986657996),(160,13171497719174300844068),(161,981889732597473426),(164,160630060596891669320068085504498980855830),(168,140202162667727),(169,140202632405182),(170,1148541614802854045),(176,12952453144),(178,1022575346901097381969671741463),(179,144294679154188313281223648958407906746374),(184,1139528917520195737),(187,138003609215111),(190,548888),(191,130857051930663),(193,123709756276891),(198,711654512695975969),(202,96716463925156081685487633),(203,6510223377),(204,250090487439994165207266304020),(208,140202632241307),(209,123709823770784),(210,1139534415078768836),(212,84628386437713650757320721),(214,99136086568917154631327761),(215,725166955476254736),(218,1013398437112578076),(220,126034243351507530727178313),(223,2292174748450383325177172637827076),(233,103367511535625029246705686),(234,139102516814029),(235,3579051193653321211912),(236,11437373174605322534943),(237,13134568224770857803817),(248,2393557092557860909327837691019272),(249,93091568209844249846513669),(250,9335052400478323998774),(251,1548453),(252,11544076420),(256,1324083581899038726),(257,2150158273491421285300415744196626),(259,100067236438150),(260,119860593524848),(263,99135164227209869526376455),(267,311992928795602618697113722910),(271,841834289289466077568756686868),(274,11363757363134139375652),(276,3434484921033254264247754542674273854319525904),(277,102266259734690),(279,7859209291242790887558),(280,105557411676184),(284,89464680070542517336350758),(291,93696104699460627078701094),(294,123709957603421),(296,9408839372927153725590),(298,15827450544176243048456),(299,14610330271413866733609),(300,10920927390935567114248),(301,119688268305299409180672066),(306,1032472521387962221729939890201),(307,76471679389625041353441425),(311,12886352016),(312,14295670931),(315,841837009926021082789779775561),(318,1022575349041176426090307444755),(320,837769598330101906),(322,1387141674136010772),(326,105563384447028),(327,3514653),(329,702608275946020885),(334,8376937259345317282531799124598823),(335,2271892347914856037619194541916176),(336,1396149973036613654),(337,1148555359034024095),(340,117653516058678),(355,1270082716897075218),(356,725163659088871452),(358,9334867750697129189524),(359,124825059259460919809728537),(361,9408843892471176093750),(366,2096708343687157076980366313254206956855244326288335486996),(372,5131927506619150058547340089229365),(373,869298643609600157),(374,1139516821281816738),(376,1139514621251829917),(378,1148555359033999519),(381,1139514621721690274),(392,6003873049168447226747659302797318),(394,128452537694571912117952529),(396,1135024768069632089),(398,869299739899117598),(402,1148522920622260386),(403,9408839372378203242655),(404,9298023808193663434908),(409,26296534901074886576562205),(410,6510149697),(419,12581165902558564524052),(423,86441664383096057816621070),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(429,1148524020670759074),(432,9335178522161833066653),(436,5172640900999136394721537443430421),(438,13691822212),(442,1468216364308684806),(443,1468220762757849094),(445,120960574455955),(450,12101492002701879877700),(451,124825059259460919339827225),(452,981901280825409620),(457,999917325649100932),(459,15053020595190753755202),(461,923326993851793540),(463,932334193106534532),(465,986377388634980484),(466,119860593524899),(468,15385039469420347007053),(469,8154415732221512163463),(470,76171550976138523995766814),(477,139101979844796),(480,720660062951104521),(484,981897982156111924),(490,2048741273108432201381774658781204),(492,140204712779966),(494,131401304367238),(497,99135496273114493245530180),(502,126041880375618785197236244),(504,68010268423848631332905102),(522,12544200349672429617172),(526,76472860116356498109735060),(538,12617996333166656798742),(541,232759326963731751916120752136),(560,2843689403825257686933440363238797802802970645),(561,12952436776),(563,15385107004170954899476),(564,1013424278723928224),(565,144295676237479092629783422816950273032236),(566,626473225859560463716573192213),(567,3449161),(569,9408852908469007302810),(571,1139514621720789020),(573,123314344747336099095494722),(575,17614157423670534124192277618212708370),(577,107598678045244541303595013),(584,139650929770548),(610,1013398437112971292),(613,9335043399328665411732),(624,12885696584),(633,1139548707387064372),(634,140201759989950),(635,17631393113147140027593215182097134953222868639769),(645,12101501001654058819601),(650,250093510012824647008917159972),(651,1873523836016951304),(653,93696437024588977114882070),(658,42374274280769900716684169475827081257),(660,15237542093418975084594),(661,99135164195684672134783001),(662,17613609726801645310645872814238875652),(663,30243587987925980923032561881918414868),(669,1148557008301383839),(670,140204712624300),(672,11363577185613537116185),(676,139654017433774),(677,1396180210076278806),(683,140204712763580),(685,15089819494550180372486),(686,11438129865658947002390),(692,981897982155882520),(696,5131741811986147746764189772193817),(712,32071317046949447551616144484306460692),(714,1022576255735541137062188507191),(720,1144052860663316666),(722,107599010154193512626364484),(728,103366404595866019574505497),(732,1148557006153949212),(749,1751936540138848260),(750,2393557092557860895833533362520086),(751,1769950938648330244),(752,1787965337157812228),(753,9335178522162974015650),(754,124824616366432827151122451),(755,1823994134176776196),(756,1842008532686258180),(757,13134604257418382303300),(758,3481897),(759,981897982156128310),(760,3547445),(761,15237542059880044871702),(764,9334903777291634155541),(766,3547409),(767,9408979012007553597464),(768,32038674249289998237229062),(769,1785067471473855427935320284512263),(774,3514649),(775,3547417),(778,3318043),(779,9335047858390890127381),(780,120960709206164),(781,3383583),(782,1148541614467727510),(783,84628054238688839737745430),(784,3547423),(785,19948973304261589440970756),(789,1328598175166021636),(790,160630891242694577270320359908550518317081),(793,3449129),(794,10957762314144546209800),(796,3547433),(798,14499618272979467206722),(799,1783483730447679532),(800,2515281263158786803703400460992540),(801,1819512527466643500),(802,76776124724053866293411993),(803,995412629462950000),(805,2531609),(806,3121461),(809,14056905428455328612372),(810,2548009),(814,3547447),(815,107598678045237394344058916),(817,9408708775685859303581),(818,119989023840511190087385094),(823,139102516584605),(824,3252551),(825,247610980104290664207699984388),(826,55314997642757549393870878),(827,1148522920622260288),(828,1144034165945630846),(829,84930285783685932672950297),(830,80273342496808),(832,140202431144134),(834,140204713033950),(835,3481929),(836,3514697),(838,126034501646459158531842116),(839,4503234736435614099234905578946695),(840,14610298737421724516418),(841,80273342496868),(842,80273342496840),(843,954843394345042004),(844,1603345246199783460),(848,107605761626495690282967060),(850,3514709),(852,79169199677481),(854,684626311486185496),(856,3514711),(858,77075773310498890396647488),(860,1139532208471277596),(861,13134590742770001485897),(862,864771401797632064),(864,217891955536866472356229595144),(865,3514721),(866,1134987379439861884),(868,1143994578694602878),(869,99135643833552435346219033),(870,83572547723273),(871,217899511581506994918392012820),(872,3481957),(875,116554742792257),(876,80273342496880),(879,3481969),(880,7221082576900328431832661941305380),(882,869283245211238424),(883,963850593599782998),(884,819735405523927094),(885,684627416702812184),(886,1008886589873487968),(887,1134986279256465449),(888,810728206269186100),(889,657604719426961424),(890,279804976653788186214161260582),(891,10920801280799883444249),(894,3383679),(895,8744747586221180690580),(896,24483404498134713598263300),(898,83572548050968),(901,9335043396579886342292),(906,232759024658503399257558917151),(907,287232617885746262628010369032),(917,1535760461839237140),(924,15385039458423552778281),(931,9335065910730000933012),(936,9335047902374241239068),(942,139102919237789),(943,1134992872366907445),(949,4549814823795215721576071658839280791474257986),(953,93091568209844249846685716),(959,107598678045244541303857188),(960,711649014467035166),(966,89471357580214822426968070),(970,31058091870267404045425355146334599523536998932486),(972,30528992813381748808515604),(974,9371648620261259255829),(976,84628054391824420939399176),(978,119860593524836),(979,1139534415615606884),(981,2393557092557860909348180870971414),(982,9335065917326802264212),(984,9371914347487110922366),(986,11437512798288398827539),(988,8302030241949530955840),(990,23576710133423741717233668),(992,767590530917881425898661912607),(994,1148541615004549255),(995,84628054391829918900232200),(997,262468981064678267941168398340),(999,65969876167093161339265914265216925700),(1004,462803294968600701273900144005811613515780),(1005,1139548160584810669),(1012,10920688686960572833809),(1019,139104999932108),(1026,981901830849675412),(1031,84628054184646193696636945),(1032,139102986608788),(1039,10920981434130827100168),(1044,139103322153108),(1051,45943830283361617287807000),(1056,77078356052838589796892830),(1058,14647012062339038109700),(1060,139646433140805),(1061,262463237744553761983627837444),(1062,819741998432395327),(1064,9335178531510769328338),(1065,117653515968549),(1066,232759326963799318555384848409),(1067,17047486529),(1068,1148557008301629650),(1070,15033425985),(1071,1008926177124515936),(1072,287228385649131817761157406740),(1078,119860593524933),(1086,11474329710398611537961),(1093,67133234612191885598815661598680924201),(1099,106113073053720),(1104,7221164283057729943153544014897220),(1111,9334620009832106082334),(1113,1139532208202645532),(1117,103367511432038939215175702),(1118,557137400726875964603970633879),(1119,3416421),(1120,11363577188362450542617),(1121,1148536116574019782),(1122,3383639),(1123,841837009926003066741935742996),(1124,12138380987250208456726),(1125,3383607),(1126,2547993),(1127,2393542229418190921537392270819348),(1129,84628054130599149541924872),(1130,2352977417767780825497491048996889),(1131,140203706269907),(1132,17614096576439607659686152916426702852),(1133,9335047910074916995096),(1134,2393557092557860895820887300947976),(1135,2393557092255444932944096265420817),(1136,12617996333166656643094),(1137,71636529450430094686429320),(1138,11437512784544503603222),(1139,11437373172956055117855),(1140,140204713017564),(1141,102762974726247580644745236),(1142,1148536116774953113),(1143,1130524467044843668),(1144,93091568025196665124397081),(1145,8707854093673433104436),(1146,9297884160865784561694),(1147,140204712886460),(1148,2393611563733162676467502080507924),(1149,762617007661039129097408806932),(1150,10268180520),(1151,14905446628856175190060),(1152,1148541614803132575),(1153,1148555358832697503),(1154,9408979019151762096290),(1155,1135026966690889852),(1156,3416405),(1157,11400380605617169367072),(1159,1013428127752511638),(1160,140204713017532),(1161,6715425574331791884309),(1162,139104060407987),(1163,102762421323924269040902169),(1164,1139548159443640477),(1165,119860593524776),(1166,1139527817807241364),(1167,3416373),(1168,10367606130769331109908),(1169,2793781),(1170,1139548159779283101),(1172,2353009607533459006359851300585492),(1173,217903139613466041255649902612),(1174,107599010154200109897252900),(1175,139102985756733),(1176,1013428126947205270),(1177,711654505246302225),(1178,123709018079325),(1179,1148541613997547673),(1180,116554205560857),(1181,1139548159779184797),(1182,703187724824897537175839735820),(1183,116553870114840),(1184,3624304664),(1185,954846690396545048),(1186,120960573808661),(1187,2531625),(1188,99136086609457797950636040),(1189,1941645),(1191,7822122094977765023765),(1192,118211594076295),(1193,99512312406070),(1194,11363716799950899028004),(1195,138546787295301),(1196,118211594543254),(1197,2353026939601072314781997174652936),(1198,11437512784544503603238),(1199,103367511432038389324652566),(1200,1139548159779242141),(1201,105565263495222),(1203,10920927384338698674214),(1204,626461136084909589234153734276),(1206,105558821085248),(1207,117656133574742),(1208,103366625961301253502320695),(1209,123157382930484),(1210,16913006689),(1211,114912656941200),(1212,1148555905367113890),(1213,105565263765558),(1214,102762421323925919114084425),(1215,810733700538114069),(1216,15348087403687419478024),(1217,8389501000),(1219,99135164164157825475747865),(1220,98961751318580),(1221,100061262946358),(1222,118211594150023),(1223,99136086609449551411879961),(1224,11437373174605322436639),(1225,5704818693),(1226,864795044384989340),(1227,99135643847065983477424198),(1229,119687567288493311217205314),(1230,11400484171913575432200),(1231,11363577191111095369757),(1232,1032519071119906815433979371588),(1233,12581062293378654568473),(1234,12138353934861957513224),(1235,227807566732794247322431307796),(1236,1139528917520588948),(1237,79169736351753),(1238,864776896871931929),(1239,2793753),(1240,11437373172956055117849),(1242,15975263202941212065817),(1243,2352987321590326626475598363672596),(1244,84931318886932350073716756),(1245,10920927384338698674184),(1246,84628054247701536751951879),(1247,227807566732794247322431291400),(1248,140204713033918),(1249,6715326459403781218327),(1250,105561639886912),(1251,8744621485983115149468),(1252,10367592616121956859924),(1253,262470492037476336092599304198),(1254,954868681702907988),(1255,122060220833942),(1256,103367511405016790554009622),(1257,84628054238689389224984581),(1258,10920927384338228887560),(1259,98962556592180),(1260,1139527814250397843),(1261,9297807599670038765609),(1262,10367592646361949683780),(1263,140204712779935),(1264,11474397264393022095380),(1265,138553499058272),(1266,123153691705409),(1267,84628054139606348930883592),(1268,84628054382816122173046792),(1269,118211795779732),(1270,105556404936721),(1271,13134604257418382041124),(1273,963859941059395735),(1274,6715317487940734992405),(1275,102763306749625409194074141),(1276,19275591001400993670816077920654770184),(1277,1013428127752904902),(1278,123709756727494),(1279,79167588868105),(1280,102762421305909871135719444),(1281,102765778613331286274080788),(1282,1785067471473855495499211239268360),(1283,103367511432038389325045782),(1284,2353026939601072332804643028090948),(1285,129660541019333776495550486),(1286,841853632655977730246607011860),(1287,1013428127618302111),(1288,1013424279126278301),(1289,1013430327111319709),(1290,8265123243004034801777),(1291,945824577910340335370110746686),(1293,1067476821510561952),(1294,1148541614467629206),(1295,99135164195684672134782993),(1296,819742001116930071),(1297,954842291477291049),(1298,30527590802285351592599560),(1299,105561640116288),(1300,1139534415078768788),(1301,959382182505652371),(1302,864770297587703849),(1303,140204511576263),(1304,1148548761762971814),(1305,140204712902846),(1307,846786653651262990050518294547),(1308,16912228417),(1309,140204510666847),(1310,1139534415213011140),(1311,7121262956098378498064),(1313,1139534415213011077),(1314,810731503327289365),(1315,810733705034899477),(1316,11437512784544503373843),(1317,117654254436417),(1318,1148557007630352543),(1320,19275672138467954986321925487148081172),(1321,139102986404027),(1322,1148557007630377119),(1323,7895918079571503816727),(1324,140204713033823),(1325,1139534415078752416),(1326,139654017458350),(1327,990909030104211589),(1328,9408979012004332454045),(1329,981897982156210240),(1330,10920801280799883427865),(1331,93696104699460626541625351),(1332,103064173077905370293542937),(1333,120960574963916),(1334,2292182188181463838263381710028846),(1335,11363649245956354228265),(1336,84628054328766330044620822),(1337,869283249304879120),(1338,84628054391823321830498329),(1339,9408852855681374814238),(1340,83567179104280),(1341,815204864639705113),(1342,77078356061860084581908638),(1343,9335047910077265846336),(1344,11437512804885938495510),(1345,981897982155915292),(1346,8302039248048468779060),(1347,9335043396581295685780),(1348,13134644785966536564809),(1349,9371648634557662142485),(1350,8264843990133075779605),(1351,99135496273110094796341256),(1352,84628054328766330044620820),(1353,5829873772402676318229),(1354,2352977417163207235203741757112328),(1355,10920927381589449711621),(1356,217891955536857465156974837768),(1357,65893578449967793822720146),(1358,122060220710935),(1359,9408979012007419445407),(1360,103669373983588518799777860),(1361,15906414724),(1362,1148557007965823133),(1363,981902380337037398),(1364,4219251282054889266484086431613062),(1365,3467926510924654703377433573605556692495548436),(1366,15975276702193544249352),(1367,1785050137593037871027922682454024),(1368,217901628124150118095859662856),(1369,1967611631066531367341206005751816),(1370,7708197100478817945882237258399780),(1371,129660873245408227054190624),(1372,117112082432132),(1373,267425577478545610713900548116),(1374,2535541387423584514093872616488980),(1375,1013431426018943123),(1376,631424985020523768239476105268),(1377,9408979025751449501858),(1378,217896187293743957622208512008),(1379,1148557008100360354),(1380,1837515932202229766),(1381,9408979019701920481437),(1382,140204712902863),(1383,107598678099289386972225604),(1384,9335065932723052249140),(1385,6510092328),(1386,11400484171913575448596),(1387,1013431976714248341),(1389,1148557007496159389),(1390,2576153250166027710283027342082068),(1391,99136086568917154631196689),(1392,1139540463198052540),(1394,102762421346446116274118676),(1396,84628054391829918900232212),(1397,3579051193653321211926),(1398,139646433468481),(1399,17046675521),(1400,120960574963845),(1401,1013431976714576025),(1402,1013431976714281113),(1403,83571272851480),(1404,2555893127108827505275501581492254),(1405,1148548761964372158),(1406,2150175606465360032561456377667590),(1407,84628386437726844896854036),(1408,8117288054694178029629),(1409,26297272815874931079487513),(1410,2352999700990719480276698087473172),(1412,12581201908815595192340),(1415,68010268640041205327192214),(1417,1139540462862344349),(1418,1139548159443738781),(1419,1013431975841890449),(1421,140204712640687),(1422,140204712517791),(1423,2924853),(1429,1148557008301318303),(1433,93696437024583479422345241),(1434,8302034753246813757597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562888,get4 s1562888 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562888 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6c3bc832304cd 0x14c1f088e284cf 0x47c27c833d06b6 0x99c0b1819314fa) (w 0x183c35f81a90e1e 0x10dc24f86b3118a 0x2b043cd897f09ee 0xff421782b71016)) (q (w 0x3a42c7829b09e2 0x13cc2d784790b5a 0x99e09c803f05d2 0x99c17c82f312fd) (w 0x161447c42678272 0xadc19ecac11002 0x13ce2cb88f708f2 0xbcc3ab84870679))) (q (q (w 0x12442cb84f305f2 0x163c174803f04ce 0x1fc2133c13901d2 0x99c179c2b70566) (w 0x99e174846305d2 0xba6453819910e5 0xff42b884b71466 0x18b4182858f016a)) (q (w 0xfc14d858f0002 0x29d435c433d8272 0x1a9c1a3860f115e 0x23dc2988479082e) (w 0x2d42c483fd1222 0x16fc2a282ec890f 0x165c159833b0f3e 0xff4174848709e7)))) (q (q (q (w 0xfc09c833d016a 0x25fc2c842e984ce 0xa6c3ff8801124a 0x4e424882b70b2e) (w 0xcf61748267007e 0xbca243c2b31031 0x13ca174c2e9067a 0x11e447b82d71182)) (q (w 0x247c1fe8589082e 0x62408d86091212 0x38c4928755015e 0x1f8c2cb82a30eee) (w 0x99c17487ef08c6 0x20aa01fc139007e 0x2d43eb83fd0332 0xfc419803f0272))) (q (q (w 0xa1449786a084cf 0x7e40d9802c8547 0x166c2d9823b0e16 0x1d4449d802d950e) (w 0x1d7423b80a31062 0x1fcc09c80af0eb6 0x20e42e5803f04ce 0x19c04e42e9807e)) (q (w 0x2761fe882b1406 0x27219ec5851065 0xfc3eb813905d2 0x118e074896285d3) (w 0x99c3f9813905d2 0x277c19742e9807e 0x13ce10c821d0923 0x99c3f982b10a7a))))) (q (q (q (q (w 0x99c3f98477007e 0x2bc3ad8a7f07b2 0x20f409c859708da 0x16c2236c03f05d2) (w 0x20342c780ef0f7a 0x474195806700b6 0x183c462877d00aa 0x1a7c0c983050cba)) (q (w 0x26dc1e283d90d4e 0x246423c8a7f082e 0x209c1fe8b050eb6 0x4e4236833d0b2e) (w 0x20f413387f30fae 0x1f5a195c03f05d2 0x24ec3ad80af013a 0x4e419585971062))) (q (q (w 0xba441e82670fe6 0x1fcc09c8463007e 0x2aea01fc03f04ce 0x21ac44f809d86be) (w 0x2d4293852307fa 0xadc40182bb0e8a 0x47201fc03f106a 0x7fc2ee41398c96)) (q (w 0x156c33f426781e6 0xbdc1ad8b1a85d3 0x5434a432b85da 0xa1219ec019001e) (w 0x136c58744638c96 0x25f423c88a088db 0xd7c2c28909117e 0x125c2538a6288ef)))) (q (q (q (w 0x149e24f85ae89ef 0x22cc20b82df0e55 0x9d440e457188f2 0xf8c10782870f2a) (w 0x1b4c34185f10d4a 0xd7c28c87390daa 0x162400083fd03da 0x14542b682868b23)) (q (w 0x17a4353847b0be2 0x1a0c1f1820f0f2a 0xd7c2c887390a46 0x162400083fd03da) (w 0xff40cc80ab0172 0xfc19a886687c7 0x11ee5658904866b 0x7b440d87bf114e))) (q (q (w 0xbfc144828504ea 0x165c42b451585ae 0x16462a289048a47 0x1f2445b847b1041) (w 0x175c433447b85fe 0x244429883468b6f 0xa1416b82df0ee2 0xd1e35385f103da)) (q (w 0x1e0c40988cb11cd 0x15144828649109a 0x298417f85151656 0x12ac3d7887311ee) (w 0x21ba28ac03f0b12 0x189601f85bf8b9a 0x1c0228ac3350a2a 0x157c21985550132)))))) (q (q (q (q (q (w 0x14fc3c1803d0ada 0x8e41098513096e 0x1b7c51989c105ea 0x178c46285ed0da2) (w 0x14c4324864f0ca2 0x16ac1428367132a 0xb7c2b884190b5e 0x97c0f683470b2e)) (q (w 0x21bc43488730ec2 0xcc41fe87af107e 0x16fc2788589007e 0x26619a803f0a2a) (w 0x8e62d58a1b0fed 0x1cec2cb83478382 0x26405a84ab10e6 0x1d8401f85bf066a))) (q (q (w 0x2b3204cc099016e 0x175c01f4335896e 0x26604c87dc8a2b 0x15c603081a71531) (w 0xee31886ab0075 0xc1418582f50ef1 0x26604c87f88c53 0x201a316c515100d)) (q (w 0xfa31dc03f0b9a 0x66445146618b9a 0x1ae628a86a187fa 0xb5c23d829b07c5) (w 0x22dc1fe88a30a4a 0x1ae428a80b70eda 0x1fda1f1c03f15a6 0x12ac1a346b9876e)))) (q (q (q (w 0x2dc522876d068f 0x22642cb86a10db7 0x229a350c3e3116e 0x1c92380c3fd0332) (w 0x1ce41fb8683035a 0x21242cc82d70cf2 0x1914284870b114e 0x1dc425581c10346)) (q (w 0x28c05a80b70e9a 0xf8c217889d0e02 0x218440d47018d42 0x151416b878b120a) (w 0x29844b082191656 0x11fa395c7bf0b2e 0x26dc4fc843b0152 0x19c57480e30c0e))) (q (q (w 0xad445787430316 0x213c2c4803f0536 0x2a61fe8199113e 0x23ac23c8b2b0bc5) (w 0x1e2c32882f50d4a 0x206c13a8861133e 0x1cac3b482df0152 0x162401f88930f7e)) (q (w 0x2a61fe81990b2e 0x24143c483050f81 0x151458e86571382 0xb5c17882ff0e72) (w 0x224c3dd835f0a4a 0x16441b4443b87fa 0x14221b4c2b50e5a 0x1184489447f8382))))) (q (q (q (q (w 0xbfc1db836908fe 0x12ac4b085ab0fee 0x2d42cb803f0876 0x281c16483c085ff) (w 0x18c435581d90426 0x163c13a87390cae 0xd7c292875905ae 0x291c3b482b503da)) (q (w 0x28c01f83fd05fe 0x97c1f180a9016e 0x2a6380803f0d42 0x224c3df87a70bc5) (w 0x125c2538a828593 0xbfc3b387530bc6 0xff41648199016e 0x28cc2a185450b2e))) (q (q (w 0x1c0405484b70d0a 0x11e42f140a987c6 0xda6165830085ff 0x1ddc48288610fa9) (w 0x864595854505ae 0x165c3cb8a6112c2 0x28cc07682fe8783 0x38c17fc4b7136e)) (q (w 0x2c0c0ce8a77004e 0x1e5c3f385a307fa 0x1f8c1e087550b2e 0xf52013c03f0b12) (w 0xad43ea87e504ea 0x1d5416f80270e5e 0xfc2c483fd0782 0x2a43f783e30fc6)))) (q (q (q (w 0xf0635c85aa804f 0x2dc39783470ea9 0x1f8c2cb8027016a 0x9e1f180a90fde) (w 0x2a6013885d007d 0x66401386611145 0x1734451419987fa 0xfc2e68a44868f)) (q (w 0x287a1eac199004e 0xfdc39c87210d06 0x1c2c1f0820905ae 0x7041af847f0346) (w 0x1db445185990956 0x173405b80a30db6 0x664013803f07aa 0x119409a40a98152))) (q (q (w 0x6662e687ea826b 0x9e01f80270152 0x19d2054c5851419 0xfc2d1852f15d2) (w 0x1a141e88ad087ab 0xf8e26e8a9f126e 0x130c04e84c714d9 0x281c2b6827b03fa)) (q (w 0x1de407881d91322 0x7244a0858f07c6 0xf540d687310e1e 0x197430788c50d0e) (w 0x2a4353869f0d46 0x200c01f83fd06be 0x1ffc40588070fea 0x1f4c40385151002))))))) (q (q (q (q (q (q (w 0x181a04ec099004e 0x1f1c18287f1059e 0x1de425b89c1120a 0x86459580ed0a8a) (w 0x1cc4523806714c2 0xf8a054c79b007e 0x15b409741ad836e 0xff450387ab0d56)) (q (w 0x178a097c58f06be 0x28cc076854315a2 0x3c409784b70d0a 0x250431481ad0ef2) (w 0x1e6c01f80a9021e 0x18b43ff88010b2e 0x9c3e9880b013a 0x9c31d409d8132))) (q (q (w 0xa1a013c099013a 0x150c46b409983ce 0x2a62388144813b 0x1ed20a2c0f30c05) (w 0x163c07741ad8b1e 0xf562c6851a81df 0x7ca1f1c34d0f95 0xd2433941f38b0e)) (q (w 0x10ee2c284828693 0x24b213bc58504ed 0x161438b44618afe 0x11c6226885488cb) (w 0x992241c34b1395 0xd2c101426588b2 0x130e008868e8407 0x24a2263c58711f5)))) (q (q (q (w 0x1614504451b8b0a 0x14be22b8abc8a4b 0x1eaa2eec58f0bb9 0x163c13346038b1e) (w 0x18a62c287d884cf 0x1c20b3c37302cd 0xe8426140718b1e 0x59e1a581668987)) (q (w 0xfa316c2b1004d 0xbfc23845b78b6e 0xfc1fe80e9033a 0xae439d42ff8b2e) (w 0x21a43b0858505fe 0x16dc49d88130f5e 0x11c6439859710de 0x1d322dbc0670f41))) (q (q (w 0x183c2db863b8572 0x21242c284190d4e 0x209423883fd114e 0x19c0d589be8cc3) (w 0x228c3a4889906be 0x19ce49d891908f2 0x1f243b6854b05fd 0x12dc4658a33060a)) (q (w 0x3a42db81f10c0e 0x20843a4858f00ce 0xae42cb803f0ce6 0x19ce28a881885ff) (w 0x16dc44981b90c11 0x20da0dcc3fd0a2a 0x11e433981b90bae 0x168c0a3893b1232))))) (q (q (q (q (w 0xbfc2cb8283007e 0xd7c2c288d48373 0x206444987670e82 0x2a5228ac03f0a2a) (w 0x161403384dd1386 0x206c4c5873303ea 0x87a0fac4f107fa 0x150c18282c90a96)) (q (w 0x232c3428a3301da 0x182430384b71212 0x19c07485b703e2 0x163c278859707fa) (w 0xc2c078812e843f 0x1d0c25b84dd0e52 0x14540fa821f0bfe 0xbfc2cb803f0372))) (q (q (w 0x6e61af8a00825f 0x11c433082b9025d 0x1d5449d87e2825f 0xfc07488d515fe) (w 0x7d415c872e83eb 0x16140dc86a70c1e 0x1f942cb83fd06be 0x11c409787d50fde)) (q (w 0x155a097c0270c5a 0x1d0a0fac56905f6 0x2342f7421f8572 0xbfe22f86408593) (w 0x4ba238c5cd0e91 0x173441045158c4a 0x80a312c03f0562 0x152c2d88419113e)))) (q (q (q (w 0x232c46281b901de 0x182430384c11212 0xc3407485b703e2 0xfc1fe80670c4a) (w 0xae423841f18b16 0xfa0f8c1f1007e 0x4bc28a81f10332 0x18c090412f804e)) (q (w 0x112c39d41f1834e 0xad44094203889a 0x125c253833c8983 0x1374342850307a2) (w 0x7643c181b7126e 0x9d414586491196 0x1f743fc887303da 0x112c2c282030982))) (q (q (w 0x1124225886710d2 0x112c43344c1825e 0x16fa2c5c4490a2b 0x130609784c10896) (w 0xb5c16f89610ea9 0x80e101812e8c4b 0x20aa316c31711cd 0x112c26082030576)) (q (w 0xae4101412f825e 0x15dc157412f825e 0x13060ce811a8407 0xfa330c5f30c0d) (w 0x1d4a2c5c58b10ae 0x145a339c72d015e 0x8c00f825f1342 0x2ec3a18749004a)))))) (q (q (q (q (q (w 0xa6c000803f01d2 0x179c4548642803f 0x99c18383090bae 0x422483fd0c06) (w 0x175c10440238536 0x8c25b86850a86 0x112401f80b3014e 0x962eb87488047)) (q (w 0xa64139801f0046 0x155c29e822d0476 0x51c17e875d1222 0xfc4a982830146) (w 0x175c3b6401f8892 0x9401f4023815e 0xfc00f80230892 0x1124013812f0892))) (q (q (w 0x112401382b90b16 0x1124569803e803f 0x12441ec401f803e 0x14f442f8219043a) (w 0x2a3417e875d0aae 0x3c40a440238562 0x4bc15c80228177 0xcc42c58027003e)) (q (w 0x7e00f8515007e 0x24ec17e875d0059 0xa4c39d40238956 0x195c5408524805b) (w 0x16b423b84790a62 0x1db20a4c35f0b5e 0x11c401f80af0b9a 0x28c01182b9007e)))) (q (q (q (w 0x1cbc05787548477 0xae411d8a8a84cf 0x7c09780a30046 0x11c43a6423b804e) (w 0x6660cc87ee84e7 0x2cac18282fb0291 0xce2149c59705ea 0x52430682d70cda)) (q (w 0x2a4c18581910f8e 0x1da43b6825f0526 0xff405780e900ce 0x24ec339803f0146) (w 0x2ea0a4c58f0b2e 0x12dc26e8a930616 0x52410f88370bfe 0xa0c01f84f10b46))) (q (q (w 0x163c2cb893b0b6a 0x99c15889f5005a 0x8ec2cb893b0572 0x9e00f812f004e) (w 0x21cc15d85bf1055 0xfe226844b0e76 0x2ee3b080b70ff1 0x9a0a4c79d1015)) (q (w 0x1ae423f403f807e 0x165c25585ab0e76 0x113400f803f0176 0xfe09780270896) (w 0xfc01182b90059 0x9c225801f0146 0x1344281401f825e 0x294c1154027892e))))) (q (q (q (q (w 0x22fc151402d85f6 0xa2a01fc1ed123e 0x2ee13c80df15aa 0x246a097c91f07d9) (w 0x68c3bb81d5004e 0x128c0c381910a12 0x1de40ea8a84843f 0x61c0c885090a06)) (q (w 0x12b448d423b8946 0x30c4ec42798936 0x37c1b1862a8517 0x15408e89490f1a) (w 0x114430486310d06 0xd8c295429380ce 0x189c28485df07c2 0x4743c6818701be))) (q (q (w 0x18c434180550242 0x19c0f6803f0c12 0x20ac41984a308a6 0x7c41688271062) (w 0x19c01f898081bf 0x206440984a308a6 0x7c159881b102a 0x75409f85ee8547)) (q (w 0x206425185090346 0xa8c0c382b3102a 0x2c4a09fc01f01be 0xcac47b42a38962) (w 0x165c3ed88e8860f 0x125c25383888613 0x8ae125822a87db 0x2a0a125c3cd0a41)))) (q (q (q (w 0x1d8a238c49b095a 0x164223bc4a30956 0x12462518a610612 0x15dc2bd88511229) (w 0xb6417186428a2b 0x100c35d869085b3 0xdb2171c4370f9e 0x12b416945258766)) (q (w 0x209418e83071466 0x165c26e8ac285a7 0x1dec3cf82d2863b 0x162e2c3877285a7) (w 0x68c28481d50ad1 0x13c439486e5004e 0x195c3a6862d0946 0x1cbc15e803f060e))) (q (q (w 0x1cc414d84a30e86 0x9e00f873d0e5a 0xdb21b0c4b106c1 0x10aa2c8c3f900ea) (w 0x3c436801906aa 0x23622d6c3a5002a 0x17fe1c7838d06ba 0x1c2301c187023d)) (q (w 0x1c3a038c1ed03ce 0x149c1c4462b8336 0x413a80708a4f 0x2c741b040718536) (w 0x3a44e143618b2e 0xe641ce84ec8c5b 0xbc42ab85268ceb 0x165c3d98b1d13be)))))))) (q (q (q (q (q (q (q (w 0x29f424f830685e3 0x26c40ec8305105a 0x7c3c287b3085e 0x128c18e41d984ea) (w 0x1a3e20184368a4f 0x5f42ed86050179 0x18162028a36817b 0x98e12f82630e19)) (q (w 0x16bc2d5827f138d 0x1bb2101c203055e 0x23a13fc0bf0192 0x3cc533408f80f2) (w 0x1a864f78a6e81e7 0x1ae639c89450509 0x15d435dc36d0349 0x49c284864503aa))) (q (q (w 0x191641484a30192 0x239a36dc27514dd 0x175c41546e590fa 0x21bc39d87018576) (w 0x20f238bc44f08a2 0xa32395c74d0576 0x172c405428d8576 0x175c53c4737900e)) (q (w 0x1c04437475d8e92 0x1dce20484248e03 0x1ad23c6c0bf0db1 0x7840ef879f13e6) (w 0x74c14446b58436 0x1824303891f118a 0x3a40cf80ad0236 0x156414441d384ea)))) (q (q (q (w 0x247c462843711c2 0x1e5608d86090c0e 0x3c44d88a0b0cb5 0xfec2b586e08f3b) (w 0x1e7e01f86088dc3 0x78c1d284090af9 0x2c55147a183c2 0x203416f87588f4f)) (q (w 0x126c3d083068f57 0x28cc53e83d90cea 0x1e862cb84f1085e 0x1d4c35a879d0e59) (w 0x1c1a35ac42f0eea 0x13e40cb87050f3a 0xfac39d418d831a 0x14c27c811f0e92))) (q (q (w 0x6340498091030e 0x239c32d860d0d86 0x162a049c0f1060a 0x1e2c05682cf0c92) (w 0x24c3a787290eee 0x8fc11b847904ea 0xf3c1ad82ed1222 0x126c21784ed07b6)) (q (w 0xaec18286b50bc6 0xc842cb833115b6 0x1822049c4f10f42 0x38c30f80ad025e) (w 0x1ccc3ea87591036 0x1e742b4418d8ef6 0x3c00a87811506 0x24c56641978032))))) (q (q (q (q (w 0x2444298818d032e 0x165c2f1849b063e 0xcc435a82ed0aae 0xaec3d083050642) (w 0x6340cb833515b6 0x178c24d8557063e 0xbb448885310b2e 0x2b6c15d83050d6a)) (q (w 0x24e3d083210662 0x10bc53e849b060d 0x636049879b09e2 0x181c08f80670ff1) (w 0xc142cb8ac1059e 0x6343e9831f0fe2 0x1de444b80e30326 0x1cd2049c2bb0126))) (q (q (w 0x175c3c74025804a 0x126c3fb418d8efa 0x10bc5198a7d0cea 0x1fda0cbc59709e2) (w 0xb2c11fc8410cea 0xcba176c5970b5e 0x203219ac219043a 0x14f21e7c8210bae)) (q (w 0x13b619a83db86d2 0x10bc15a82ed0962 0x65c38b809309e2 0x19dc2eb847a85db) (w 0x13c433a88410536 0xda43fb82cb0b6a 0x24c0cb83090b5e 0xda62cb842f0e2e)))) (q (q (q (w 0x1d6a23dc5d70f91 0x17e62fc80ad0bae 0x1e5408d85631241 0x19de16b85f90ac7) (w 0x1cc1f080950e0d 0x5cc27c8053010e 0x188435f811f0c3e 0x64c35988c50c1e)) (q (w 0x8242eb8a6280a7 0x185c16f856280e7 0xa4a043c8390eda 0x20ac41981ed025e) (w 0x8dc02984350696 0xa6c33b89110a62 0xc141ed8219066a 0x13c40e88479032e))) (q (q (w 0x175c3ad80ad0fae 0x12fc0718193010e 0x941b484b1031a 0x14e38b809305da) (w 0x14c043c9d70fe5 0x74a029c7170126 0xb4c2dc872d0b1e 0x23dc16b85b5060e)) (q (w 0x28cc25b82bb0566 0x9e2049c32302c6 0x13e4363860f1522 0x2b40cf833d07d6) (w 0x12b423882090ad2 0xaec56d809308f2 0x28cc27184b707b2 0xcac2ab40938646)))))) (q (q (q (q (q (w 0x138c049879b0792 0x24e1918a3307b2 0x176204acad311f9 0x84c38186a904ae) (w 0xd8c1c185df0bc2 0x181421981ed03b6 0x231429485ed0da2 0x161c14486490c9e)) (q (w 0x20ca0b9c2750b1e 0x1c020cbc8a30bae 0x9ac15f809702e6 0x163c4ca83010076) (w 0x4a409381ed007e 0xf3c1fd80a3018e 0xad4212842d012a 0x16d42d1810f02fa))) (q (q (w 0x16bc16b85310612 0x1fdc1e183bd0782 0x24c0cb88e90b2e 0x28cc25b871700a6) (w 0x5ce4d68676812b 0x178a0bec47b0f45 0x1f5a0e8c597065a 0x6fc43741d395a6)) (q (w 0x7ec033805b041a 0x80c34c80d90242 0xf3c2f686d10c1a 0x3a4073864f0ca2) (w 0xafc05d828501b6 0xc044d685f902e6 0x16bc16b8309132a 0x7b42c384b70b2e)))) (q (q (q (w 0x5f40e88a33032e 0xd8438b80530126 0x5f40e88095004a 0x1c5c029809303a6) (w 0x1c5c0298093010e 0x12b44ef8072812b 0x14c04980950936 0x2a8c21240538e2e)) (q (w 0x1e72049c5ab15e2 0x192c2c54095862e 0x67c56a858a8177 0x118c09040d9815a) (w 0x2c52073c2df015a 0x26941c641738962 0x13c442b872a832f 0x1e7c2db41d180a6))) (q (q (w 0x61c1ac8ab08407 0x80c05186ff0856 0xbe415181730aea 0x229c06c87710962) (w 0xfac03380e904ea 0x20f438b8873116e 0x8de02984f110ae 0x20f213cc54f025d)) (q (w 0x209427888570566 0x74402987ef046e 0x8de15d874883a3 0x2acc39042939072) (w 0x10ac0c381c306b2 0x19c10180a30dfe 0xa8c0b9857510de 0x3643b684b105f2))))) (q (q (q (q (w 0xa4c07482751146 0x20820e1c7eb1072 0x172c41c81c30566 0x14c42b871703a2) (w 0x14e029873709e2 0x10b20e1c49b0ad1 0x165c47487f7077a 0xa4e15b81d283a3)) (q (w 0x63418284bf059d 0x1ca0c6c9df07b2 0x8fa15fc49b095a 0x16bc01682ef163a) (w 0x181c0c682bf0612 0xa4c2708067023e 0x13c4217829b01d2 0x26b40be85970e2e))) (q (q (w 0xa0c15c875d056e 0xadc4bd80530cde 0xadc41e418d80a6 0x14c278818d10ae) (w 0x172c15b8838831b 0x14e029818d0b9e 0x10920c6c8571079 0x19c3e3423f8aea)) (q (w 0xafe2ac86e08527 0xb4e24d84ad10bd 0x1aea001c19b0005 0x1482176c4a315e2) (w 0x8162a3820506fa 0x4cc2b685e71115 0x26440778a970082 0xd3c0b7854b054a)))) (q (q (q (w 0x186c46588bf0c66 0xce433386690cd6 0x3a40ce858f04be 0x26c06a40418616) (w 0x4ce4f089b081df 0x1c2c196ca9b02bd 0xdb417c800b005e 0x28c056842b0ece)) (q (w 0x1fdc2cc859b0aea 0xd3c101813e869f 0x224c3f182b70ffe 0xaec3a084530662) (w 0x23ba1a7c05310ce 0x1d9c17c81730776 0x80c1b0c0a3015a 0x1ffc15d874108a6))) (q (q (w 0x14c44987e3056e 0xda60298867069e 0xadc3ff8361027d 0xaec3a083310fc6) (w 0x4fe029834f06d2 0xd3e16786070f8d 0x4fc41885230fed 0x19438f436180a6)) (q (w 0x18c43c48213011e 0x161c0f6803f10c2 0x28c13f8129024e 0x224c15c81d10ffe) (w 0x226412f85970782 0x19d4342408f8fc6 0x1ffc0168545163a 0x23c3a08067144a))))))) (q (q (q (q (q (q (w 0xc2444987bb085e 0x155c16b88e90786 0xb644c87e304be 0x18c448f88bf0d41) (w 0x19c2c381ed0426 0xad415887410ffe 0x1f8c12f802d1032 0x23a429888991126)) (q (w 0xd8442b855705ae 0x14c433813f1062 0x23e4e485b6805b 0x161c13a81ed015a) (w 0x7b407341298ffe 0x2ec2db40e7833a 0xadc09440bb815a 0x14c22988930fc6))) (q (q (w 0x1d9c15d8741090e 0x14c433802d0962 0xad427983da8253 0xb3a09fc3d90572) (w 0x47c303854314b2 0x1ffc158881901d2 0x224c3f1806701ce 0x4fc3a0819d08a6)) (q (w 0x20c442b83d9060a 0x12c416987670252 0xb60298867005a 0x8c2094c3d910bd) (w 0x165c11c413f82c2 0x20a42518645024e 0x1cd415b802682c3 0x4fc41480a302c2)))) (q (q (q (w 0x15d41764027885e 0x8c61a18508827f 0xeea11cc5af0782 0xbb421281d50462) (w 0x8c625182390aea 0xa6c41480a301bd 0x8c43eb87f3057a 0xb4013810f00a6)) (q (w 0x2a8c2ba81a4804f 0x34c06fcae10b5e 0x9c41481a5852a 0xcca013c02d0946) (w 0x42406a423984ba 0x7ec192840b055e 0xc2442c84910a4e 0x18c43a689670213))) (q (q (w 0x1d2401f85cd04be 0x1cbc39682bd0e62 0x145441481610146 0xcc401684a3085e) (w 0x12dc2b1427f804e 0xc9431280e31466 0x1fbc2cb830914ee 0x1f7410f85cd08a6)) (q (w 0x128c2d187970fd6 0x84a10fc29b005a 0x13ba157c6a90d9a 0x75428085090376) (w 0x24c17685990732 0x2aa2167c4a310b2 0x35413580090052 0x14240dd81c5132a))))) (q (q (q (q (w 0xf0411e83c30732 0x102c2d785ab0fee 0x20a425182cf0aea 0xfc31882ae8053) (w 0xb4251821f03da 0x424405421f821e 0x1aa42e684530d9e 0x1f4c40387f90476)) (q (w 0x28c014821f0f36 0x43c15e85151052 0xb4251842f04fe 0x692013c0270662) (w 0x9c41481098946 0x73c2844027805a 0x58c2cb84910782 0x173414d88af114e))) (q (q (w 0x8c441982bd0052 0x20a445181610212 0x14c21780270f7e 0x4fa013c02d0946) (w 0xa625183c103aa 0x1e4a016c5bf10e5 0x145a029c78f0b9a 0x1f5a084c26100c2)) (q (w 0x9cc39a413f8332 0x201c2e6880a82c3 0x64c55b865a8333 0xbc43c281d9097e) (w 0x1cf407480d90ec6 0x1f7c22782750576 0x21e4183847907d6 0x21dc43f85cb1106)))) (q (q (q (w 0x75600f80270f66 0x7540ecc2b31029 0x9c43182b70ff6 0x1b5c41641d5803e) (w 0x9c43b81d5043f 0x136456641d5803e 0x8ec1f683068477 0x1b9211ec01f0f66)) (q (w 0x10449f426b84ea 0x1d8c4208243096e 0x1fec49d82ef05f6 0xb5c298830b04d6) (w 0xc742d785ab0f0a 0x21ec421823b07da 0x20b42cb829b0f66 0x21fc11e8027003e))) (q (q (w 0x9c43c87df03aa 0x28c3854041803e 0x1d8c16b8203038e 0xc5c04a826b08ee) (w 0x7c01388790fbe 0x132c3b1409588a6 0x21e410180a3015a 0x80e229801f004e)) (q (w 0x6f410180bb08ed 0x21e413a80950f0a 0x114c013801f0fbe 0x25415b87fa812b) (w 0x9c00f82bb0e7a 0xc34264834e812b 0x80e2e6887e8177 0x1044418095105a)))))) (q (q (q (q (q (w 0x754013801f10c6 0x7c01381d90083 0x1e1430687c6812b 0x220c109853b0c6e) (w 0x7b443f85cd04be 0x1cf4033845310f2 0x7540208815056a 0x25441687df10c6)) (q (w 0x1fea04ac027003e 0x10440a80950562 0x10ca013c01f004e 0x16ba020c34b069a) (w 0x3243c64095847e 0x7661b882e283ab 0x1d3211ec5e705b1 0x62408f40cb8196))) (q (q (w 0x9843f4423f81c6 0x7660ec84348487 0x146a135c0650a2d 0x7b41af87990ade) (w 0x9fe203843e84e7 0x46a167c1c70a05 0x46a0b4c16902da 0x14b20b6c457016a)) (q (w 0xec403642d983fa 0xb6442282a680db 0xb8e13a80a50162 0x123c144864d0b51) (w 0xbbe1738583016e 0xb72178c58d1665 0xff430686a50d62 0x2c244fb42dd8896)))) (q (q (q (w 0x1fda17dc581016e 0xc7624b8599073a 0x15f2192c0db0239 0x1c221a5c1e103c6) (w 0x1c4a1b0c1a70322 0xd861b0877d031e 0xda63fd801f0ff9 0x101c52180d51451)) (q (w 0x275412282128707 0x17aa122c1ed00ce 0x22fc2d984190a62 0x1b343ee43b19212) (w 0x1844f343db9356 0x2a9c00f83888867 0xe941a88a3c886b 0x1d41c480150032))) (q (q (w 0x134c58b444f87ee 0x11c626a8a3288c7 0x87610e822304d9 0x50a04cc2e50131) (w 0x9b62818183094a 0x10fa23dc0d10c31 0xd5421f44878af6 0x25a4221449186a6)) (q (w 0x1c2c04685750246 0x12ac0e089610346 0x1b1416b82df0036 0x1b2224bc6d90ba6) (w 0x12fe182830d08e2 0x187426a851f11ad 0x173406d86c9143a 0x195c3bf855f054a))))) (q (q (q (q (w 0x193c368835f0e72 0x161c13a81ed050e 0x12fe2e986c5097e 0x12fc34b844f14b5) (w 0x19437981c908c6 0x1b1418e8497144a 0x1ba433e85d304be 0x125e34986d9056a)) (q (w 0x632099c2750265 0x12fe2788857138a 0x26243fc852b0fa5 0x15ac0dc44c98ff6) (w 0x137c1e444cb84e6 0x174c3e644e389ca 0x13ce2e987c889df 0x1af424b817d0f75))) (q (q (w 0x4c15c86f10d2a 0x1f320bec017001a 0x1edc2798497804e 0x5c35e872d02fa) (w 0xd2a0bec013001a 0x1a121a5c597080e 0x2ac33244f389aa 0xf5e1eb81848a2b)) (q (w 0x1ba42eb82b30f45 0x145e009800d002e 0x6a291c5d1092d 0x1bac1af80e115d6) (w 0xaec3d9878105f2 0x1f341a58a550a7a 0x86c2e585d10fa2 0x1b9c28b85d70f46)))) (q (q (q (w 0x3400b86930a46 0x2d4265401b8026 0x19cc166879a8437 0x7740f080a3016a) (w 0x6c3d741dd821e 0x78622c821a8037 0x7b40f089230a81 0x2c4052884a8437)) (q (w 0x162c04c81ff05b6 0x17c412289d512aa 0x7b43e187a90c72 0xb3613a80670b0e) (w 0x1d4c1a5c4a50859 0x162c17380a30a2f 0x9d42c381ed12aa 0x28c05685168a47))) (q (q (w 0x149e26a89ce8a2f 0x4742db80db0dce 0x6c3dd85c50fa2 0x3410d869700ce) (w 0x352296c013002e 0x1094214853b894a 0x14b422986e7080e 0x148c328860d0a2e)) (q (w 0xb3436a81db06b2 0x1eec11887cd0a66 0x1ba410d86970036 0xaec375867d0566) (w 0x1a4c34a82b70de2 0xb360098017001a 0x140a28bc1bd141d 0x174c35e4523876a))))))))) (q (q (q (q (q (q (q (q (w 0x4c0068017059a 0x13cc2e687d08a5b 0x1af428f852d0f9a 0x5c00d87bb059a) (w 0x26da2a3c013001a 0x61c2c2845903ba 0x1ecc06d83fb08f2 0x111421f85010a0e)) (q (w 0x152452e84d304fe 0x129c54f41dd8442 0xab442083a502f2 0x11c426a8543143a) (w 0x5f4113831d03ba 0x4c00680170d26 0x13bc0ef81e30a42 0x6c3dd86950a8e))) (q (q (w 0x3400b82cd0d7a 0x14b424b400d8026 0x37a006c00d0f6e 0xa406a850902ae) (w 0x140a009c4a31052 0x6e2668017892a 0x203a06fc3e507c5 0x129423d41dd834e)) (q (w 0x78e07d893083bf 0xd4c110c4d5087d 0x217a113c00d06aa 0xe7c198822700e6) (w 0x89e00683a30736 0x89e11385cd0d91 0xe8c11382b314c5 0xb36006839f0736)))) (q (q (q (w 0x41a1d2c06713d1 0x10fc26b84430576 0x89c531835506a6 0x341cd83a3073e) (w 0xe8c1cf8a15059a 0x1b12166c00d0736 0x41c221447b8ba2 0xa0418d85c109d2)) (q (w 0xd5c2be82b70566 0x89c531835506a6 0x341cd83a3073e 0xa0608782cd0d92) (w 0x1b24140859708f5 0xaec2b44281859a 0xd4c110885f0502 0xe7c1138a6306aa))) (q (q (w 0x1b24006839b0746 0x14ec2124281859a 0x1a4c10d8697100a 0xadc378835506a2) (w 0x217c15986e90cfa 0x174c53186eb0ba2 0xa0455380270d8a 0x341cd83a3073e)) (q (w 0xe8c1cd839f067a 0xaec53142cd801a 0x9c36282cd0ba6 0xe6c1cf8281154e) (w 0x1092140c00d0746 0x26bc0dc42cd894a 0xd5622583fd0b6e 0xd5e1b8838512e1))))) (q (q (q (q (w 0xe1626d81b70985 0x13a1cdc4d3009d 0x100c2ca404f899a 0x163c2f482d9072e) (w 0x3c140439783fe 0xd421443a38412 0xfdc33c40358142 0xb9c17d40a187ea)) (q (w 0x3a44cd843685f7 0x104a05ec0bd0bc2 0x161448488bf0cbe 0x11ee31a82128807) (w 0x23a24bc5d11171 0x174c45c408f84ea 0x136e57688b88987 0x13be033863513a9))) (q (q (w 0x14b6257849d001d 0x25a29dc37913f5 0xa120bdc09102f6 0x28aa142c0ad05ce) (w 0xb6c16c45478816 0x153e1e584828a97 0x44041806b0121 0xe0c4ca81cf046a)) (q (w 0x11a42cd81570602 0x28a425185ab0b66 0xecc1cc8a431546 0x110c51e82ed077e) (w 0x101c118844109ae 0x55e266810a8107 0x109a180c45b14e1 0x31c1a54383893a)))) (q (q (q (w 0x102c0628426818f 0xd2e18588e6818b 0x2872205c5cd1169 0x17042de82ad0a3e) (w 0xab42e1446989aa 0x15d430e82210a3e 0x26fa234c4d508d2 0xed41e44559948e)) (q (w 0x16562e988088ac7 0x166e1fb83f50791 0x140409283cd0889 0xda2dcc4d30346) (w 0x9c3fe4037824e 0x142409580368b7f 0x7dc1de83c3076e 0x66201bc5af0b56))) (q (q (w 0xc741e480370b2e 0x202414685bf0b72 0x4941bc8444806f 0x13cc0cc412b89a6) (w 0x134c095850707a2 0xdc2518ad106d2 0x201a01bc809051a 0xde14680370ba6)) (q (w 0x4ae1db85d311e5 0x174c40481d106d1 0x201c0958509024e 0xa32095c28d1016) (w 0x74640488070ba6 0x13641e4812b15a2 0x4ae40584cf09aa 0xa320fbc4650ff5)))))) (q (q (q (q (q (w 0x4ae09585b50332 0xf042ba81250881 0x4ac280850306d2 0x4ac57987f30b2a) (w 0x103c29d43c3900e 0x2b441b480050de2 0x4ac01b83c303a2 0x128c56b8828800b)) (q (w 0x201c095828d0b2a 0x5c42764005800a 0xaf440482b511da 0x15f428e8442806f) (w 0xf22095c2ab055a 0xc242ab849b02a2 0x4ac01b835b0676 0x101c40485970f36))) (q (q (w 0xf242568092806f 0xdc51983d909be 0x16fc4048597080e 0x11a415e40379012) (w 0x202401b8369000a 0x24c04387fe8127 0x150c24f83c88127 0x11e42c28a51148e)) (q (w 0x1cc40c984570d0a 0xaec18288010ff6 0xc7c3f88a550ef2 0x138c2cb83210bc6) (w 0xbdc01b83690aae 0x2024049879b06b6 0xcfc1e885068257 0x1a1409587ff15a2)))) (q (q (q (w 0xbdc2f1855709c6 0x1e6c049835b0642 0x202401b83690b2e 0x155c3cd832a8127) (w 0xda40498a3309c6 0x1ffc0438809006e 0xdc1b4809308e2 0x3fc24840379012)) (q (w 0x352043c3930206 0x1641bb40938012 0x3561f589971292 0x10945788aa30545) (w 0x1cda07fc4070962 0x12ac2ac4103806e 0x30c077412b88f2 0x290c04188290026))) (q (q (w 0x1d5c231862a8027 0x20e0c384ab15a2 0x166c3bc818f0e1d 0x20c281850909ae) (w 0x1de2041c31d030e 0x142426b83e1155e 0xfbc55740ef8a06 0x7340de870f0ef2)) (q (w 0x4ac40382f301de 0x1fec22c89890106 0x1fe43e980670026 0x1439880270ffa) (w 0x20e40481030ffe 0xdc04181990fe5 0x20e2ce859a806f 0x1c3a077c5d3006d))))) (q (q (q (q (w 0xf841f78507039a 0x201c2e280368207 0x16f404185068257 0x66652383548107) (w 0x12a425087fb1002 0x1ff41e4859b0a12 0x20c26a84d9099e 0x14398880b039a)) (q (w 0x10141cb83868107 0xdc41b1850d03d2 0x2ac423d88df0c0e 0x63c21983a7032e) (w 0x137426787790792 0x200c3fa84b709b2 0x3a4229858f00ce 0xf340bf41d18afe))) (q (q (w 0xed40c783f9158a 0x15cc28385030ef2 0x16f4182833f0646 0x3a440081d10b86) (w 0x202c033803708a6 0x1c3c13080050e62 0x158a155c8070106 0xcfc2838503079a)) (q (w 0x16f446b859d087e 0x1ff217bc4d50b86 0x1c3c17b83ef0556 0x20e40588070106) (w 0x1d5c155c4a5059d 0x183c23780030992 0x7442aa86e30dba 0x3a422983ef04c2)))) (q (q (q (w 0x1439888010a66 0x12540fb41d1806e 0x141c281859b08f2 0x12840fb4309839a) (w 0x166c1e4850908f2 0x7de0e68309099e 0x128425481990ff5 0x40c28484cf0792)) (q (w 0x1c3c0e681f707c2 0x19c2a1880703a2 0x1600287311002 0xfbc081c18f1561) (w 0x15d428f82208333 0x7de19f850683a3 0x1a042cd83b507f1 0x150c28f85030a0e))) (q (q (w 0x13540e885c1067e 0x112456e42f785ee 0x25ca184c4bd0b02 0x198218fc03705ee) (w 0x15bc4de80e503fe 0x14fc00243218ac2 0xc7c3fe85b50106 0x1ffc3fc87d305e6)) (q (w 0x1601b88070ba2 0x16002812b1015 0x20e2db89af11d5 0x15bc20082d9054d) (w 0xc7e46b88c28257 0x1a1219dc3d1079a 0xf8c209435b89ca 0x26c1a943698166))))))) (q (q (q (q (q (q (w 0x26e13f804b139e 0x1862008c0110125 0x24e2038af10136 0x25da002c0050fe5) (w 0x16ec2808503038a 0x14cc2f581b886a7 0xe1e45f890906be 0x8ae16582350455)) (q (w 0x1d9211ac3db0239 0xe5e3fe873f015a 0x223a1e1c4d1120d 0xebc1a443c98666) (w 0x1b621a4c419082e 0x343e443af8502 0x4ec26883f0801b 0x1fac149886e8277))) (q (q (w 0x207c4464293911a 0x3341d743d98fc2 0x7c39f40c18182 0x7c3f043db8e7a) (w 0x1aa451643f18fbe 0x242108c6cd0422 0xbea03ec07d07ea 0x22d43b6888d07fa)) (q (w 0x1274008409190fe 0x462048429084a 0xe7e05f80c9073d 0x234a1fcc1cd08c5) (w 0xda420a4413815a 0xfb625183ec86d3 0x1b2169c4a305a5 0x1034027406d8466)))) (q (q (q (w 0x27626c809c809f 0x3ca119c4e50675 0xfd422740f38b1e 0x10ce2c2877e8677) (w 0xe9204cc5830131 0x139418f43a588b2 0x110e22688d4863f 0x1f3a201c35f0805)) (q (w 0x9742b8444f8082 0x11c62298a0488df 0x66211ac10f0469 0x1134041419980c6) (w 0x12462268aaa8107 0x4aa020c04103b1 0x864194412b869a 0x9d42c1828883b3))) (q (q (w 0x836123820c8433 0x91e2c182e711e1 0xb0616182c10549 0xcf2161c4a502a9) (w 0x2bd2194c3f507ee 0x174c437434d8932 0x1254250833c893b 0xdee061837a867b)) (q (w 0x10dc1e5824908d5 0x23142d889b1054e 0x3a42c782751196 0x122c23e854e88d7) (w 0x105c07985b1086e 0x181c48488cb118a 0x163c22683fd0c12 0x2d413a858101d2))))) (q (q (q (q (w 0x1a9412d8628897b 0xdd4328867110d2 0x10dc10583cb0a82 0x232c46282a70b62) (w 0x9d42c783fd107e 0x12f408e805b00aa 0x3a4435801f10e2 0x6b21bac44d016a)) (q (w 0x162c1a4820b0922 0xdd4324869f0a82 0x12f402a811d00b6 0x20fc4358275016a) (w 0x3a42c7844d07fa 0x15600f88710b02 0x6b626b8523141d 0x140c2ce83b5120d))) (q (q (w 0x22e426e893705ea 0x6dc182830d08da 0x241c1e8824a85eb 0x105a125c5730b3a) (w 0xff432886a50632 0x22042c280a30512 0x125445280490ebe 0xf444838183069a)) (q (w 0x11e41da824b0b7a 0x9d426e89370a06 0x25740fd842f036e 0xda024c58f05ea) (w 0x134400b41838572 0x92e20588b8802f 0x1a217ac50309ba 0x604096826d0016)))) (q (q (q (w 0xfd42368385073e 0x13ec1da890707a6 0x1f340db801705ea 0xf22034c2bb1076) (w 0xfd41e686ef04fe 0x125425289070ede 0xf22096c4fb076a 0x31c212876f080e)) (q (w 0x9b61fb83b30dde 0x68c48384cf0495 0xbd615d883b0a06 0x273c3918239111d) (w 0x4940e484fd0ede 0x4b413682f50382 0x1fb415a88230f22 0xae440482bb1076))) (q (q (w 0x8e626b8092825b 0xa0c136c29b0579 0x141a17ac331021e 0x273c4768125025a) (w 0x1674517431989aa 0xed4119890713fa 0xd2626a85030a0e 0x19a419c825d0fd9)) (q (w 0x1d7c185899f123e 0x1dbc41d87910e46 0x7040e581b70392 0xc644408349030e) (w 0x19420e5c2750e96 0x7b4452425584aa 0x182448f85410fda 0x38443884590c3e)))))) (q (q (q (q (q (w 0x8cc28343198ede 0x126425481c7120e 0x7da1a4c4d5059e 0x147c48385c30466) (w 0x24c13f84a1092a 0x20ec1a483191102 0x7de26a87cd05ea 0xa640bc83350605)) (q (w 0x8cc2bb859f0a0e 0x241c2de85c3006a 0x128424a851f045e 0x9fc4e7804b03be) (w 0x13543e684070126 0x26fa025c037056e 0x21c422c806712ae 0xa6c02588810fda))) (q (q (w 0x2bc0c3847903bf 0xa6c02588810ede 0x27c1a9813c845f 0x16f42e081750342) (w 0x27f4206859d08e6 0x140411989070216 0x255c0cc409f89aa 0x22d42ba861d01b6)) (q (w 0x220422c83f70e46 0x140443887cd0126 0x36c558410b89aa 0x42c5178957088a) (w 0x1d2c3c8845900c6 0x22040c381c10366 0x21c41f087cd0126 0x140404f83f70e46)))) (q (q (q (w 0xa6406b83ab09aa 0x24165803703f2 0x41c19a832f03ee 0xab419f87911046) (w 0x17043a5824f02f2 0x15d420788d7024a 0x9fc2228221090e 0x135451740d789aa)) (q (w 0xad4411413d81ae 0x5d63a581830396 0x2afc0ba81f7045d 0x5e43c881070216) (w 0x147c23485c31046 0x4f42ba81770c3a 0x43c26a839901ae 0x15ec29d40d782ea))) (q (q (w 0x42e23d81e50532 0x974085845910e1 0xbd401b87ed00c2 0x22040ba882301c2) (w 0x241c1198507030e 0x1c8c234879109aa 0x7140d9815902b6 0x241c41d82330a0e)) (q (w 0x135425284990692 0x273c0ab84b48217 0x17040e885c2827b 0x141a0acc4d5055a) (w 0x8cc0fb82f511ea 0x13c425a89070096 0x4f40ac882302ea 0xbda025c4d50216))))) (q (q (q (q (w 0x16d415b83ad03ee 0xbd40ef415b82ea 0x2bc0ad883b033a 0x12c2ce84951102) (w 0x1dbc09e81591046 0x5d426a84790216 0x12c04f85028097 0xed4283404b89aa)) (q (w 0x12c06b809f8a06 0x6ec391404b89aa 0x42e025824a81af 0xc2c0338453069d) (w 0x7244ed8332827b 0x11fc28481598ede 0x1c54440812d0942 0xc2c09e874b0306))) (q (q (w 0x13642678791120e 0x92c25b87ed09ba 0x2bc1aa88a482b7 0x128425488810ede) (w 0x56c28141758fda 0x110c17f417782ea 0x22944ab858512fa 0xff4229885b115a)) (q (w 0x257c2d8837102f3 0x114c074858f07fa 0x181c46286091212 0x14341fd829c8343) (w 0x84421283390a1e 0xecc12f8ab1055e 0x22d445283e107ee 0x15740d088810a02)))) (q (q (q (w 0xcc42c784f11172 0x232c0ba83a702b6 0x19b430585ed0c0e 0x5dc0c3811f0c1a) (w 0x1d2c03380e908a6 0x97406b41a18fda 0xc3405d83390f22 0x47c306866d0342)) (q (w 0x19c0748177030e 0x2ee3a584530fda 0x69c28283f70e45 0x143413e40d7830e) (w 0xb6402084310a1e 0x65c55882af0422 0xfdc12f8259152e 0x140445a88a507c2))) (q (q (w 0x23142f682c10aba 0x181c30588bf1196 0x22e406b811f0c12 0x114c0ba80bb0816) (w 0x22b43a580e900ce 0xcc42c787ed10b6 0x2ee141818302b6 0x7a431888bf0865)) (q (w 0x15b413d82d904b2 0x5e206bc2a50542 0x1b2c45d83710752 0x163c074806708e2) (w 0x24241af844b07fa 0x1ac432c86870cae 0x7043af41758cb6 0x1d2c0c185030e72)))))))) (q (q (q (q (q (q (w 0x24244be847902ea 0xff40ad84f10cae 0x5d61af87ed0896 0xa94483830509e9) (w 0x140c06d834d0952 0x24dc0db80490ede 0xd2c4958791016e 0x1fb40c1827503da)) (q (w 0x102c45c815b0b1e 0x5d41af844b07fa 0x8b42a289788093 0xc1447f85c10b86) (w 0x29c06b83730bce 0x19c1aa84710166 0x5d4024874b01d2 0x1f3442d88ad06be))) (q (q (w 0x22e40ad858f0fda 0x12645283fd0816 0x1a649b82c300d1 0x241a06bc04910e1) (w 0x142426c84cf0942 0x4b409281758a0e 0x208c06b883a82ef 0x12c44782b50576)) (q (w 0x22920bcc88101af 0x1c8c12e8065144a 0x1b143af807510e2 0x3d400b82c31076) (w 0xaec092893701f2 0x220415a81771046 0x35e0c187ed01ae 0x35c034812d02e9)))) (q (q (q (w 0x3d40e0815881eb 0x208c15d87911076 0x60c3f682b500d2 0x5e406b804b111e) (w 0xaec205883a80d3 0x1422034c0691172 0x96416c40d7824e 0x5fa07ac25f152e)) (q (w 0xc142de8ac50ae6 0x13d41e683d1033a 0x125425289070ede 0x114c05d85070a06) (w 0xcc415e815b00ce 0x223c07487ed0536 0x1d2c20588b90096 0x3d207cc87100d2))) (q (q (w 0x3d652482a504f6 0x170c2ce8543120d 0x1bdc07a83050b82 0x182c46585ed114a) (w 0x22d408f825f0c0e 0x3a40ad84530176 0x12c44782bd0b1e 0x22b4033840b1172)) (q (w 0x1a43a587ed10b6 0x3e40c383310536 0x195415040bb90e2 0x42c44740f58dee) (w 0x2204438804901f3 0xadc01b40498176 0xecc20485ac8177 0x14240d18427085a))))) (q (q (q (q (w 0x2b43b781c7094a 0x114c047410b8146 0x145c00b8074825b 0xbc43c884d7010e) (w 0x4b4447804b1172 0x17b410986ef039a 0x162c324864f1196 0x7b42c388810216)) (q (w 0x2ec45282750436 0x19c024883b0f9a 0x1a43a587ed10e2 0x1a9c2b689b4802f) (w 0x2d40f681e104e6 0xac401b404988b2 0x21c400b88230092 0x2294034874b0fda))) (q (q (w 0x5c1588822806f 0x76c2a6838e8097 0x22fc344842d06b2 0x1dbc3188637094a) (w 0x12c40480ad1376 0x1a43a5806704be 0x220443887ed114a 0x20ea025c0a3006e)) (q (w 0x12c45a40bb8566 0x12e00b88230176 0x68c3c883f70785 0x1c8c25285090a06) (w 0x11bc3b781870322 0x20240f680e71532 0x1a43a580670562 0x2ec43887ed114a)))) (q (q (q (w 0x5c41180371102 0x2ec3f6825f0096 0xde45a80171046 0x2ec01b845301f1) (w 0x1d2c43880171046 0x15b428d401780d2 0x28e444d40379256 0x172c45c404b802e)) (q (w 0x1502034c0171136 0x183c2f8811d0416 0x2d445d85dd0d66 0x9d42c783fd01d2) (w 0x1d2c15d89748177 0x226c22480bb01f3 0x3e205dc7ed002e 0x7b400b889b0a82))) (q (q (w 0x132a07cc7ed114a 0x10a085c97d15fa 0xd9c1b285e90906 0x163c1fe855b1256) (w 0xec085876b04ea 0x194448f88c50d4a 0x22940f680f90c92 0x22b405d84bb0972)) (q (w 0x226c22483fd10b6 0x16242c787ed002e 0xadc41d403b9012 0x208a01dc03b0096) (w 0x12c41d803b0566 0x12e00b889a8087 0x2ee07b840f0c39 0xf8a07bc5d31119)))))) (q (q (q (w 0xc841e380f98876 0x6e436589870ad6 0x123448488bf0d0e 0x4844df86090c16) (w 0x42e033835f033a 0x16920acc48b053d 0x56e20a81b90ad6 0x1ff20acc47d02b1)) (q (w 0x20bc05a8175856e 0x68c0468aa682ef 0x30403c813b02f3 0x1e1c25582fd0046) (w 0x64406d871d0eca 0x4740ee8187033a 0x221403384590242 0x183c02487fd14f6))) (w 0x3cc0f7111e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,84628054328759732505067537),(2,12080119860),(3,1805979735667294212),(6,163),(7,119860593524869),(8,8080633278769633886343),(9,9335065929424987127960),(10,119860593524871),(11,16913277052),(12,119860593524883),(13,1013430327111753888),(15,16979255381),(17,1139534412930850964),(18,105563317608472),(19,2072663),(20,139103322153169),(22,17046241345),(24,15089819494548301324294),(26,117112082571412),(27,250090487439994162458487193620),(29,1134975281657454647),(31,126039851738173835412054036),(32,3969998171224803875597914686913573309043097604),(33,138546787311701),(36,3726625148993387438105),(37,16912449632),(39,123709756727431),(40,118211594215559),(41,139648580460574),(42,26297272847400128471179289),(52,139654889177201),(54,1207024624592855044),(56,421967749017621098016838501415330152333316),(57,981897982156210273),(58,1013429776952729733),(60,71948805957603636055433102946629525524),(62,68009715098090362155139208),(64,123709488275663),(65,2352987321288095131052189881147412),(67,999917325649174660),(70,1139534414541717664),(71,19275591006350033265347205977769975828),(72,623986465153303151583282241586),(73,999920077985456290),(74,1139531666299584700),(76,11363757328498919055401),(77,8191322759755786788996),(78,140202833764559),(79,123709957972128),(80,9371959419221404950654),(84,1004404982089474194),(93,1148541614467260563),(94,17174873765240725465646167734978189669675404543548283047428100),(98,120960574726291),(99,1013427027301343385),(101,9371617095063800545304),(106,3657765959542881302987086723299640416064274473),(107,1013430876397314197),(108,2048763556934763688188181169250326),(111,2292174754193703449684779915591684),(115,250090486701993780275893706760),(118,140204712902831),(119,98963630334004),(121,11437373169107428777991),(122,180757986115227590320183255062),(123,117656133484609),(124,59152795997940253175832060721264664582),(127,1139528917520490653),(129,1785050137593037762937682730819592),(132,15348199998626644303889),(133,144296506862987210064686288486382845501460),(134,1134990676564910104),(140,16783288509300043988161167763106349064),(148,77078356061860083910819936),(149,421969743245047415084816250992950400696324),(150,2352974937655355013874126740987924),(151,15385071001762416369684),(153,287228385538451353318900047892),(154,10404391531424638009371),(156,11400484168065083408392),(158,232759024215745508842280312857),(159,17047224360),(160,13171497719174300844068),(161,981889732597473426),(162,217903744076398367667885776903),(164,9371756723147742289941),(168,140202162667727),(169,140202632405182),(170,1148541614802854045),(171,123709756727446),(172,20771459326487225480858085001590751248),(173,59157542141214070308916115609441828884),(176,139650862874648),(178,1022575346901097381969671741463),(179,2150158273491089243907087965470759),(180,84628312650749450949697556),(182,84628386424209449414762518),(184,1139528917520195737),(185,1139548158973976733),(186,117660696887348),(187,7895593819849181306901),(188,626465670073305036801365508182),(189,67405289081771194986889352),(190,12886237208),(193,10268672052),(198,139653010686078),(202,96716463925156081685487633),(203,217901628124159125295114403848),(204,279801047940058360549409472529),(209,123709823770784),(210,9335065932173766205589),(212,84628386437713650757320721),(214,1013428127416975519),(215,725166955476254736),(218,1013398437112578076),(220,102762421305909871135760404),(223,2292174748450383325177172637827076),(225,76472712510885858941009944),(233,12885696552),(234,959350843269759088),(235,3579051193653321211912),(236,1135012671898640540),(237,13134568224770857803817),(241,1013428126947205273),(248,84628054328779523714351121),(249,11363649242107861958661),(250,5172640912485112403328507330101272),(256,1324083581899038726),(257,116556756058177),(258,124258706907271),(259,100067236438150),(260,119860593524848),(262,6288279873300615822231879528267812),(263,99135164227209869526376455),(267,311992928795602618697113722910),(268,11363757332347545362452),(270,12550807696),(271,116561118240852),(274,11363757363134139375652),(275,7932757550916841644097),(276,3434484921033254264247754542674273854319525904),(277,105016045478050),(280,139103322153153),(281,140202162659535),(282,10330825248003879780372),(283,12952928280),(284,8302025743299115237535),(285,140204712927439),(286,2150098845719558013830938960642052),(287,84628054391811227068342280),(289,10920981420936351916049),(290,89464237222577361268318233),(291,11363757328498918924313),(294,123709957603421),(296,9408839372927153725590),(298,11400231966485950660616),(299,14610330271413866733609),(301,119688268305299409180672066),(305,79172421034033),(306,126034243319974085320417305),(307,702645110458089493),(309,15348019858490175815697),(310,105565197107255),(311,12886352016),(312,14295670931),(313,250093509865237177021342490644),(315,102763306808175503287689289),(316,126034686113878452533010452),(319,122060220833990),(320,80273342496881),(322,11363757328497979400217),(325,139102516387987),(326,10268180532),(327,3514653),(329,84632703083939131056971801),(337,1139540462392582301),(340,117653516058678),(341,1013431976244813981),(351,107602515472442520020607012),(353,1148541614333091997),(355,1270082716897075218),(356,626465669999464003016945041462),(358,1013427028241186973),(359,1013431976714576029),(361,1139532216055480416),(364,2150098843603716459575852614696964),(366,583944150102290214421471279212986682753044),(369,4427119891651573693960647503465179189317148693),(372,12064553466461813907462),(373,869298643609600157),(374,1139534415078768844),(375,37783433354946639397535773),(376,11437553313092724842521),(377,12952453172),(381,37782178872765186451062813),(384,84628386370159656816549910),(387,1148557007965921442),(388,314474552489432276285918461972),(392,6003873049168447226747659302797318),(394,128452537694571912117952529),(398,16980386011),(399,1148548761293283526),(400,26599430438758599270539271),(402,10330856773201271357448),(403,9408839372378203242655),(404,1013429776952729672),(405,1148557006153949346),(406,36558191927280464109599749622318907532),(409,26296534901074886576562205),(410,864796144030818462),(413,76472860107361394892087380),(414,1013431426489106504),(419,8523644993),(421,11437373174605322559519),(422,1013431976647172249),(424,887298196832829572),(426,250090185208498719256916205588),(427,6937396199714220642290365006118967),(429,1148557009174061263),(432,864777999537676313),(436,462803294968578417144156475555498315423750),(438,13691822212),(443,1468220762757849094),(445,120960574529683),(449,986405430476644500),(451,8458074324795586099751579573362708),(452,981901280825409620),(457,999917325649100932),(459,7896017197252722999317),(461,1013428127752904839),(465,981897982155833478),(466,84627943648308485461057558),(471,9798992004),(472,69291141274668904826916947245710999572),(477,139101979844796),(480,139104999932113),(487,105565330874422),(490,11437553318590417379350),(491,67103020836979225140650134),(492,10921436309239674224648),(493,1139528367697231896),(494,131401304367238),(502,1139534415615606868),(504,139102583947304),(508,1013428127551463569),(513,126034243351507530727104548),(521,84628054238687739957616648),(522,12544200349672429617172),(526,76472860116356498109735060),(537,13134536697925339783204),(538,9335034403677772824780),(551,8052963399303364421297108674592772),(560,13134644792563807584292),(561,1013428127551193233),(562,30528771538038851413549064),(563,15385107004170954899476),(564,140202833797303),(565,37726193083782838196819537885029680833363750256665),(568,215426352508498191853126098952),(571,1139534415614607388),(573,217891955536857465156974854152),(575,1013430876397346969),(587,1144052852273848417),(590,8389197889),(607,17047224417),(608,84628054292730935486103572),(609,1144052852273848385),(610,1013398437112971292),(611,93092896375423604449542164),(621,139654889193537),(624,12885696584),(631,2048741269480584687254327867416598),(634,140201759989950),(635,9335065932723052347456),(645,12101501001654058819601),(650,14647097636781151133702),(658,14027366532),(659,1148541614467752086),(660,15237542093418975084594),(661,99135164195684672134783001),(662,995412629462950021),(663,309514329408786528776199782420),(669,123709488251087),(670,140204712624300),(675,117111143178387),(676,139654017433774),(677,170158797070203461017491916287379673071620),(683,140204712763580),(692,981897982155882520),(709,11363649242107862130708),(712,8302016732800856195269),(720,1144052860663316666),(731,693273021577906737622934560788),(732,1013430876867518617),(749,1751936540138848260),(751,1769950938648330244),(752,1787965337157812228),(754,124824616366432827151122451),(756,1842008532686258180),(758,3481897),(759,981897982156128310),(760,3547445),(761,15237542059880044871702),(766,3547409),(767,29961965642268063782281230876102828140299580145668),(768,32038674249289998237229062),(769,10330901809197545078792),(774,3514649),(775,3547417),(778,3318043),(780,120960709206164),(781,3383583),(785,19948973304261589440970756),(790,819741999438700567),(796,3547433),(797,139650124464152),(798,14499618272979467206722),(799,1783483730447679532),(800,2515281263158786803703400460992540),(801,1819512527466643500),(803,995412629462950000),(805,2531609),(809,14056905428455328612372),(814,3547447),(817,9408708775685859303581),(828,1144034165945630846),(829,84930285783685932672950297),(832,140202431144134),(834,140204713033950),(835,3481929),(836,3514697),(838,126034501646459158531842116),(839,103367511432040588549742614),(840,14610298737421724516418),(850,3514709),(852,79169199677481),(854,684626311486185496),(860,8458527442285725207711897794977828),(864,217891955536866472356229595144),(866,1134987379439861884),(868,1143994578694602878),(869,99135643833552435346219033),(870,83572547723273),(872,3481957),(877,11363649245956488470569),(879,3481969),(883,963850593599782998),(886,1008886589873487968),(890,279804976653788186214161260582),(891,10920801280799883444249),(894,3383679),(901,9335043396579886342292),(917,139646432968728),(924,15385039458423552778281),(931,9335065910730000933012),(936,9335047902374241239068),(953,120960977641668),(972,30528992813381748808515604),(978,119860593524836),(979,15906414739),(981,7084369465202650300469),(982,9335065917326802264212),(984,9371914347487110922366),(988,8302030241949530955840),(994,1148541615004549255),(1019,139104999932108),(1026,981901830849675412),(1032,139102986608788),(1044,139103322153108),(1058,14647012062339038109700),(1060,139646433140805),(1065,117653515968549),(1067,17047486529),(1078,119860593524933),(1118,557137400726875964603970633879),(1119,3416421),(1120,11363577188362450542617),(1122,3383639),(1123,841837009926003066741935742996),(1124,12138380987250208456726),(1125,3383607),(1126,2547993),(1127,2393542229418190921537392270819348),(1131,140203706269907),(1133,9335047910074916995096),(1134,2393557092557860895820887300947976),(1135,2393557092255444932944096265420817),(1138,11437512784544503603222),(1139,11437373172956055117855),(1140,140204713017564),(1152,1148541614803132575),(1153,1148555358832697503),(1156,3416405),(1157,11400380605617169367072),(1159,1013428127752511638),(1163,102762421323924269040902169),(1165,119860593524776),(1166,1139527817807241364),(1167,3416373),(1177,711654505246302225),(1178,123709018079325),(1179,1148541613997547673),(1180,116554205560857),(1181,1139548159779184797),(1182,703187724824897537175839735820),(1184,3624304664),(1185,954846690396545048),(1186,120960573808661),(1187,2531625),(1188,99136086609457797950636040),(1189,1941645),(1191,7822122094977765023765),(1192,118211594076295),(1195,138546787295301),(1196,118211594543254),(1197,2353026939601072314781997174652936),(1198,11437512784544503603238),(1199,103367511432038389324652566),(1203,10920927384338698674214),(1206,105558821085248),(1207,117656133574742),(1210,16913006689),(1214,102762421323925919114084425),(1215,810733700538114069),(1217,8389501000),(1219,99135164164157825475747865),(1221,100061262946358),(1222,118211594150023),(1223,99136086609449551411879961),(1225,5704818693),(1230,11400484171913575432200),(1231,11363577191111095369757),(1233,12581062293378654568473),(1235,227807566732794247322431307796),(1236,1139528917520588948),(1237,79169736351753),(1238,864776896871931929),(1239,2793753),(1240,11437373172956055117849),(1243,2352987321590326626475598363672596),(1244,84931318886932350073716756),(1245,10920927384338698674184),(1246,84628054247701536751951879),(1247,227807566732794247322431291400),(1254,954868681702907988),(1255,122060220833942),(1256,103367511405016790554009622),(1257,84628054238689389224984581),(1258,10920927384338228887560),(1262,10367592646361949683780),(1265,138553499058272),(1266,123153691705409),(1269,118211795779732),(1270,105556404936721),(1274,6715317487940734992405),(1279,79167588868105),(1283,103367511432038389325045782),(1287,1013428127618302111),(1288,1013424279126278301),(1289,1013430327111319709),(1291,945824577910340335370110746686),(1296,819742001116930071),(1297,954842291477291049),(1298,30527590802285351592599560),(1299,105561640116288),(1300,1139534415078768788),(1303,140204511576263),(1304,1148548761762971814),(1305,140204712902846),(1308,16912228417),(1309,140204510666847),(1310,1139534415213011140),(1311,7121262956098378498064),(1313,1139534415213011077),(1315,810733705034899477),(1317,117654254436417),(1318,1148557007630352543),(1320,19275672138467954986321925487148081172),(1322,1148557007630377119),(1323,7895918079571503816727),(1327,990909030104211589),(1329,981897982156210240),(1330,10920801280799883427865),(1332,103064173077905370293542937),(1333,120960574963916),(1335,11363649245956354228265),(1337,869283249304879120),(1340,83567179104280),(1341,815204864639705113),(1343,9335047910077265846336),(1347,9335043396581295685780),(1348,13134644785966536564809),(1349,9371648634557662142485),(1351,99135496273110094796341256),(1355,10920927381589449711621),(1356,217891955536857465156974837768),(1358,122060220710935),(1360,103669373983588518799777860),(1361,15906414724),(1362,1148557007965823133),(1366,15975276702193544249352),(1367,1785050137593037871027922682454024),(1368,217901628124150118095859662856),(1370,7708197100478817945882237258399780),(1372,117112082432132),(1375,1013431426018943123),(1378,217896187293743957622208512008),(1379,1148557008100360354),(1380,1837515932202229766),(1383,107598678099289386972225604),(1391,99136086568917154631196689),(1394,102762421346446116274118676),(1399,17046675521),(1400,120960574963845),(1403,83571272851480),(1404,2555893127108827505275501581492254),(1405,1148548761964372158),(1408,8117288054694178029629),(1423,2924853),(1434,8302034753246813757597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562888 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c05780230ec9 0x221407b888f00f2 0x1e602487fd14f6 0x1d9453d80231109) (w 0x28c05a80af0ffa 0xf1c1f486408183 0x6e4365898707fe 0x182430589090d0e)) (q (w 0x11641af8121137e 0x5e209dc4f100ce 0x61c0bcc93b0b32 0x30444488470276) (w 0x1ff417e84ab028e 0x5e209dc88f0092 0x1c740e282fd0956 0x223c02487fd0276))) (q (q (w 0x5d602481748277 0x20bc08582b1102d 0x221409d876502ea 0x222444780c114f6) (w 0x30602487fd08b2 0x1e435386d502b5 0x30422c835f0b0a 0x15ac54480f88277)) (q (w 0x4ec15b882e81f3 0x25f209dc0490ffa 0x11407c85e104b6 0x1b543658987078e) (w 0x5dc03c868b0d4e 0x222442380a70166 0x116060845906be 0x25f207cc0311591)))) (q (q (q (w 0x56e544848b0ad6 0xa9c32c85ed07b1 0x15b42af82b1102e 0x11402487fd00ce) (w 0x1b2c1e380f9008e 0x1e43458987108e 0xd7c22c813b02ee 0x69c12e86c082eb)) (q (w 0x5d4288853307e6 0x11c0ad863d0d36 0x261c13b83c701f2 0x1a2c35386d50d96) (w 0x5dc022807914f6 0x1243fe80c10276 0x2224423845900ce 0x12022c35f0b0a))) (q (q (w 0xdc4547400581de 0x16002880680f3 0x232c46289d10549 0xdac21640c18b1e) (w 0x4ee1fb850881df 0x2ae20bac1b31421 0x25f204dc4070136 0x11141fd836f14d2)) (q (w 0xf1c1bb41778882 0xc41c5838f0cfe 0xf5c27b41138226 0x8320bcc2bb01f6) (w 0x5fe0fe865d0c72 0x52022c04510e9 0x1702027c04f0736 0x175c45141a18b3a))))) (q (q (q (q (w 0x6e620382ec8367 0x2b7c04585fd0d15 0xeba045c06307de 0x2fc1d741cb92a2) (w 0x7462038a291486 0x25420eec4a101dd 0x14cc2aa41df81fa 0x1fac3f287ed07d6)) (q (w 0x223c021888083c3 0x7e6242841683ef 0x10dc2948169042d 0x26c41728309054e) (w 0x9d410c80e90b1e 0x183c32e83fd090a 0x1a7c46286a70be2 0x82e2c480b5118e))) (q (q (w 0x6a410980990451 0x6a630786390be2 0x104a106c4e91205 0x952108c2470c96) (w 0x1b34056824701c2 0x6f40e687610f06 0x85e13a8187038e 0x14bc304856f08cd)) (q (w 0xeba0b6c0b502da 0x1db2080c1050202 0x25fc4a74105894a 0x24cc383421b800a) (w 0x38e071823f023e 0xb5421587a70659 0x57e0af857508ea 0x250a110c5d31019)))) (q (q (q (w 0x2794418422988b6 0x68626781a0845b 0x2212117c5d30fad 0x24743ac423f803e) (w 0x2062125c0a3015a 0x102403a424f879e 0xdec284828115e2 0x11c4c78819094a)) (q (w 0x28fc3ac83110072 0x90c14282250e22 0x18e42f8868913aa 0x7b428986d50da6) (w 0x43c40e8005057a 0x1f54033857f0a66 0x95615b822080eb 0x17ba03ac81b00ea))) (q (q (w 0x7343b981a30276 0x11e40ed871106b2 0x18c42d486d10486 0x91c09786530c9e) (w 0x15fc29982e7015a 0x63c46f425983da 0x17bc316813b0e22 0x1354267877b102e)) (q (w 0x97625b81a302aa 0xaac12e85c51049 0x9643ac81c7094a 0x206212cc81b000a) (w 0x95415e82590ba2 0x15b42af85650ad6 0x208408787d500ea 0xa541dd40759026)))))) (q (q (q (q (q (w 0x206441481b9147a 0x18220dcc81714f6 0x9560908a9904f2 0x20643ac845b033e) (w 0x8c40f6824b01fe 0x101c0dc8005057a 0x204c0138067102e 0x43c40d88210faa)) (q (w 0x208a03ac0751046 0x208440685d3004e 0x25440e8824e81ff 0x20342e98823080e) (w 0xde418f41b99042 0x21b4412824b8a86 0x27ac40c85cf0936 0x48c0e886191352))) (q (q (w 0x3fc40b81b901fa 0xaec40685d31046 0x1d641080750e66 0x118c2f784a70275) (w 0x12ac2d940ff8392 0x76c16b87ab0a62 0x84c31888bf0e72 0xc7407f871100ca)) (q (w 0x204c4c5824f03da 0x208c12f8075102a 0x208415d880d0ba6 0x206c08789410faa) (w 0x27d40f2874681ff 0x18e40f88a650146 0x2b7c411868b0c1e 0x12400284590ba6)))) (q (q (q (w 0x2b3a0dcc25f0e66 0x1a1c20c86cb0ad6 0x18243058909117e 0x1d644fa819d0242) (w 0x116403385850046 0x206c3998049000a 0x11e41d842138faa 0x161409089bf0c12)) (q (w 0x61c23182c8849f 0x84c0518295049e 0x1422c8067063a 0xbcc40681b90e22) (w 0x206c3ea87330092 0x6e42e988228373 0x1453d8819102e 0x1ccc02482f3101a))) (q (q (w 0x206c3ea88131316 0x3fc03a88151042 0xaec11040ff902e 0x1ccc02488128373) (w 0x8820dcc7d50372 0x7c02181b905e6 0x206c03a881501fe 0xacc39a40759042)) (q (w 0x3fe03a85d3056a 0x26ea0dcc5d31065 0x20ca109c6cd0d5a 0x20aa110c5d30566) (w 0x1d402482598566 0x9e615987d684bb 0x3fc11085d304ba 0x98454c425d80ea))))) (q (q (q (q (w 0x10b438983610146 0x20bc1d983f708a6 0xb0c234806714c6 0x68c41e8259099e) (w 0x12942e285090a06 0x974416822103da 0x9ee03a80ff0ba6 0x22fc097894503b5)) (q (w 0x71438982430c62 0x174c41684a504f6 0x8840f6825d0a66 0x1d4159807501fe) (w 0x88603a85d304f2 0x1d411082b10009 0x97615880748443 0x962117c2b3045d))) (q (q (w 0x174c3ad42598ba6 0xe34240816684f3 0xd742b284530b52 0x154c28c85130552) (w 0x26ec4ea86d108d2 0x1a0c327883d048a 0xa1432985c50c62 0x20d429981ed025e)) (q (w 0x2b417385d31066 0x96403382b304f2 0x88407f8075045e 0x3fe12e80050b06) (w 0x229a0b3c5cd1105 0x7c3b242218b9a 0x124432422f8ec6 0xfc444383db10ea)))) (q (q (q (w 0x124016882a848b 0x964110883284b3 0x8840b3882c8443 0x59e0b08005027e) (w 0x20cc41680491055 0x91423481668443 0xad41588005004e 0x3fc00b80750566)) (q (w 0xac415a801282cf 0x97c3188a6484b3 0x1cfc4298865007e 0x9643f082a9110e) (w 0x9c15880a3000a 0xad40b388290946 0x3fe03a80ff002e 0x2234024825910fd))) (q (q (w 0xad4013874910de 0x1d220b3c0051146 0x144378049056a 0x96643f87eb1146) (w 0x9760f6891f0d71 0xa4c3b682c30f1d 0x11a4446845301ce 0x1fac03382b31072)) (q (w 0x20e43048aef10de 0x96415a87490566 0x143f58167002e 0xa1408242799146) (w 0x1d2413c891f04ba 0xacc41c82e1056a 0x7b40b3801704b2 0xac43f588a3000a))))))) (q (q (q (q (q (q (w 0x72a07fc07501fe 0xa2c57881018202 0x12443741058962 0x1d2400288a310fe) (w 0x12c44ba4167856a 0x116c03380e70eda 0x20e44518af110de 0x39c3b641cb880e)) (q (w 0x2ae422d80670186 0x101c0e5810110de 0x25d2073c8391146 0x39c4468101804e) (w 0xad4159874902ce 0x22643f582b1000a 0xaa2073c0ff00ea 0xacc07385d70202))) (q (q (w 0xad4012410180ea 0x1f5a012c0750566 0xac400282b30442 0x1da20b3c02500ea) (w 0x59a0e5c7610092 0x4120b3c0e70bae 0x19c12a4105880e 0x20ac0f680ad08b6)) (q (w 0x26b43eb88330eb6 0x39c0b381050bae 0x1d415880050566 0xacc4ba80250202) (w 0x26742c5402580ea 0x1e440c983008203 0x252c0af416790e2 0x12c40b982a30e16)))) (q (q (q (w 0x21d4447839705f2 0xda0afc0a3105e 0x10f201bc2730ad6 0xb4a0b9c0410702) (w 0x18c4203825d02a2 0x219c0248a6510ee 0x97c0f6874110ae 0x174c44d8027110a)) (q (w 0x1244334255800a 0xb7c3b3810510ee 0x226c013888504aa 0x1d0400288310ba6) (w 0x1f8c15a82b10566 0x3fc07380251126 0x1724025402580ea 0x39e110873480eb))) (q (q (w 0x221c43280490e7d 0x21cc024874c81ff 0x912082c7ef114e 0x39c3eb4221804e) (w 0x1ddc024878281cf 0x16a212cc78b04ab 0x2a2429c8565066e 0xc40ac869d07e6)) (q (w 0x261c365820f06e2 0x1a9434386d10df2 0x69c22c85850d46 0xd7c0f680368063) (w 0x5662968af0806f 0x7c02185d50415 0x2bbc02141a78e9a 0xadc41e8891003e))))) (q (q (q (q (w 0x122c23e846a8417 0x4b4041860703ce 0xff414d8001074a 0x113400f80430b02) (w 0x21cc12ec0b501d2 0x22c43a6844d034e 0x1fbc10580051122 0xdc45341a7804a)) (q (w 0x1fbc44888730896 0x1caa139c20b000a 0x9d413cca6f05c2 0xd5c348427b804a) (w 0x1b44352815b04ee 0x193c32888c50d0e 0x212428a827b0c92 0x21cc2258145114e))) (q (q (w 0x9d40d3810f04e6 0xff43f7820b000a 0x4448801f0086 0x10e45880250536) (w 0x193c3688461116d 0x7b4024827906be 0x229c012827510e6 0xb5c0328a2482b7)) (q (w 0x19e4050808d0e4a 0x12ac0e085b908fe 0x28449a41a7863a 0x1a94392841b0392) (w 0x2894328856b00ca 0x52416f899f0f32 0x227418e81a70ee2 0x20f445b825f0bae)))) (q (q (q (w 0x212408281ed0576 0x10c0ad88b9114e 0x9413a828310e6 0x174c00b40a18b12) (w 0x52624b889c820b 0x20f2050c0a10fdd 0x28400282b709b6 0x2a2c085877082b7)) (q (w 0x69e22c810f1162 0x1c940ccc0e10331 0xedc0ba81c500a6 0x15d429d8679011a) (w 0x12ac49d82fd0b66 0xc744538849034e 0x20f4012845902b6 0x10c45b87ef056e))) (q (q (w 0x18ec43980a1000a 0x12029c0a1000a 0x69e050815b8572 0x69c3a68a7b0fdd) (w 0x2840028053113a 0x1e62021c043085e 0x1a3a029c27503da 0x20a426d40a18972)) (q (w 0x7060218883034f 0x8f2105c02709b5 0x5bc54b83390262 0x7f430d85ed0cda) (w 0x3d4303860b0c1a 0x36c18588a7022e 0x8e44a884b70f26 0x67410588910126)))))) (q (q (q (q (q (w 0x1b243b880670072 0x108401980d10196 0x1fbc12f81c10146 0xa6c0008283018a) (w 0x21cc45887d1004a 0x220c0c688b7107a 0x35c00940338086 0x21b41d985d31172)) (q (w 0x1f44049853b099a 0xcc0c688b7107a 0xce02188830842 0xcc44880270985) (w 0x20f40d388b7107a 0xce0218883031a 0x3cc5328225037d 0x2c432e86390be2))) (q (q (w 0x76c09686d5014a 0x160c299827503da 0xadc39588b9000a 0xa6c00088a7004e) (w 0x21cc19888b1004a 0xcc1ac88b70073 0x5fc0d440cb8fde 0x2f206bc58304ea)) (q (w 0x83c1c782bf07ce 0x35c34586b30daa 0x36409680a50162 0x163c14d800103da) (w 0x160c074806704ea 0x4c22d889c81eb 0x11842a888b90a56 0x1a1c36889bb0a32)))) (q (q (q (w 0x9d42c5864f0bda 0x14033858703da 0xadc39587ef114e 0xcc443980250576) (w 0x4e0218883116e 0x7b42c58b1f08c1 0x186405180128263 0x220c01980cb1122)) (q (w 0x2012019c3590086 0x16da065c4950a76 0xe4448416f88a6 0x1fbc45b83590026) (w 0x22e441488568027 0x4c0bfc83d15de 0x10c44180330846 0xcc211817e8027))) (q (q (w 0x5220bfc0431106 0x1dc406581498962 0x1401c80ad1122 0x5fc19882b70e56) (w 0x108c00988b70fde 0x220c1ac8033083e 0x12940a440138086 0x2ad2019c0431106)) (q (w 0xe62c3853305ce 0x256422d80db01b1 0x128c2568679113a 0x101c01c88b90936) (w 0x17c444886d10df6 0x2b42c5812d0c9e 0x1413a858703da 0xcc3b882b70e56))))) (q (q (q (q (w 0x1fbc198802508f2 0x10c45388731106 0x32e20384248067 0x28c00281ed0259) (w 0x9421682b70e56 0x15fc3f7833110e6 0x32c44880271172 0x10c00988a71106)) (q (w 0x51405e40338066 0x407a82bf06ba 0x28c13a80d90536 0x161c04780b1014a) (w 0x7b406b86d50d66 0x23e074858f00ce 0x20f2019c033116d 0x13a05ec0330416))) (q (q (w 0x34c44e86c90942 0x43c15e8a7b0a8e 0x1fbc44884070536 0x1ec44a886c8809f) (w 0x13c3a680bf0192 0x224420389eb0196 0x220c0128033017a 0xa22009c0430026)) (q (w 0x19444d882a715f2 0x9d4074858f0cb6 0x14b407740338b06 0x171c0094043801e) (w 0x2f607e83ae809f 0x259c02c851504ad 0x26411282d913aa 0x2e436a86390be2)))) (q (q (q (w 0x14cc09885190156 0x9d42c0829b0002 0x1d24055c1ed06be 0xadc002873b0e86) (w 0x9415d87450e5e 0x32615d87408173 0x874054c0a902b9 0x14242b4813b0772)) (q (w 0xdec16182ab0346 0xb9c1a28727094a 0xd8c0b940d785ae 0x1ca439f80f10abe) (w 0x140c48080cb096e 0x15942b585a908f2 0x1bec0ed851306b2 0x193c2f888c50da2))) (q (q (w 0x15fc3a28a6f0c92 0x3be0f682750a66 0x35c1dc831b0151 0x68c28484cf0ad2) (w 0x12941bd82c30556 0x3bc16b82e70e4e 0x1cbc01285c50026 0x2892054c2b7000a)) (q (w 0x1ab439380d785ce 0x2a40e681c70d9a 0x1d0c39d82b7000a 0x9415d872f0e7a) (w 0x2a605c82370192 0x131a05cc23f10ed 0x1ab452389bb128e 0xcc40e681c70d9a)))))))) (q (q (q (q (q (q (q (w 0xfdc10940c9800a 0x11e40d185090ad2 0x15ac2f686a50836 0x131c029864f0ca2) (w 0x14e39d835f0b12 0x14c05187ad148d 0xc7400287430192 0x1cbc1988025056e)) (q (w 0x14c118873c80a7 0x2a402582bb0e82 0x20a40d282bc80a7 0x2a6012829b0946) (w 0x32639a8749021a 0x14c39a8af70e95 0x135407681f481df 0xaf40b0831d0476))) (q (q (w 0x5f406483db0536 0x14c3a080ef004a 0x135c0bc85028193 0x20ba076c1b703c6) (w 0x3b641880ed004e 0x3b40258a270025 0x4c18683170efa 0x298a076c305004a)) (q (w 0x24dc28184f5076a 0x1aba077c1b709ba 0x281c4b6844b062a 0x35c3ad40f59056) (w 0x20b415c80c7000a 0x984032804b01ea 0xedc415871311d2 0x20cc27d83b307ee)))) (q (q (q (w 0x20bc2c784b70fae 0x112c55040c789aa 0x20cc415896d140e 0x12c416853301eb) (w 0x142423c84a70942 0x20bc2c780f1018e 0x298c04f84b709aa 0x31e41c8833004a)) (q (w 0x35a078c54315f5 0x12c415828d00ca 0x98441980251466 0x35c025410d9072) (w 0x19415c8027000a 0x1f5c13088331056 0x1c4c08684d5105e 0x1df406381c9036a))) (q (q (w 0x943eb883901de 0x12a032c0f10342 0x1e1c06bc5d3004e 0x3be26a84dd0f1e) (w 0x822086c5d30f1d 0x4340db809f0ba6 0xc2c0778a330096 0x940d080f100ca)) (q (w 0x9c4424065860a 0x22642e9804b149a 0x20c41858789060a 0x3240768065004a) (w 0x174c025406580a6 0xb7c4858a6e81db 0x3ac16c410d8316 0x159429b82a502ca))))) (q (q (q (q (w 0xd7c21985190abe 0x221419c817110ee 0x17c46586d10cd2 0x1924327891f004e) (w 0x453786f5144a 0x7b42c388950536 0x97c13a810d0ece 0x127c19a812880bf)) (q (w 0xb5c2d785570a7a 0x58c086876700be 0x9413a825f0536 0x224c2e9804b0b2e) (w 0x111202fc8311132 0x221407d84e9145e 0x219c02f8789004e 0x22642e9804b0b2e))) (q (q (w 0x20c415c80050fc6 0x215c02980650192 0x140202fc0531062 0x15d400784a70782) (w 0xe4c222844106f2 0x247c4cf876c81d7 0x140c32b887f0956 0x3f409283d503a2)) (q (w 0x3ee13a80eb01b6 0xb5c16f84c50119 0x724354833881fb 0x6543904125830e) (w 0x49428483f70d52 0x3f4537891f0cd2 0x135c104878f094e 0x228c18e80fb09a6)))) (q (q (q (w 0x4fc01385cd111a 0x942d1818304ea 0xa428440fb8026 0x89c21a40298946) (w 0x128c00780150032 0xccc4434129894e 0x98c1f8822f021a 0x724093882901de)) (q (w 0xf0426a850908fe 0x60c13a8129158e 0x165c11d80250b46 0x19a4092410d863a) (w 0xa1c1e0891f0a12 0x161c0f684a701fa 0x4343f588a30412 0x3ec11d8597063a))) (q (q (w 0x942d1818304ea 0x3bc1a5888c81f7 0x19a4092850309aa 0x1b6c324891f1196) (w 0x28c2077c0251146 0x21fa07ec543079a 0x8cc21982090036 0x1354283809f10de)) (q (w 0x228c2af858f111a 0x1374510888c8037 0x112c437410d89aa 0x55c048887f111a) (w 0x3f4104834d092a 0x36c0868507013e 0x6c4ae82a503f6 0x232c3688669024a)))))) (q (q (q (q (q (w 0x1b6c324864f123e 0xa6c07788a303da 0x172400982e104ea 0x14c0be80fb0096) (w 0x32402f802500ca 0x2f41c9401b8fd6 0x32400d815a8123 0x5f407d804b0ba6)) (q (w 0x32402f806500a6 0x27c119800e8037 0x1d6c0da834d0a0e 0x1b542f88a6f05ce) (w 0x20cc29981ed0a26 0x135405d88390122 0x16342c78013105e 0x160c01282750abe))) (q (q (w 0x20b4055882a801f 0x20d43eb8503094a 0x1df2048c1b50eb6 0x136426784dd018e) (w 0x24601281b50122 0x239c28184dd0ef9 0x149c216882f024e 0x16a406d835908f2)) (q (w 0x1b4437d82a503b6 0x192432785f11196 0xbbc173882d14de 0x9413a80650122) (w 0x32402f800f0b06 0x6c3eb853302fa 0x1714009400f80a6 0x6c41c800f013f)))) (q (q (q (w 0x14c00d883300a6 0x144c1738140801f 0x20cc299809103da 0x15942c980131072) (w 0x9413a8583001e 0x6c3eb80c900be 0x3e064815b00a6 0x1c4c39c826104d5)) (q (w 0x25b404683f705ae 0xa42cc882d14c6 0x6d423f81a30782 0x20e441587510eb6) (w 0x285a048c83303da 0x146406d80eb096e 0x232c37e86d1054a 0xc74324864f0aca))) (q (q (w 0x2dc417858b0f32 0x9d441c801f12da 0x163441981ed0b0e 0x49c01440ab804a) (w 0x13dc56340299052 0x20bc00984d50476 0xa4416801f0156 0x3c41d81830122)) (q (w 0x19402f801b0fae 0x3e029817d0192 0x1a14563854314fd 0xa658f81da8037) (w 0x23a416b853114de 0x137c5318a7f0aae 0x9413a801b09ca 0xdc05b875b097e))))) (q (q (q (q (w 0x7c4b68455105e 0x20ac41987d702fa 0x54425f401b801e 0x126c2568a6300a7) (w 0xd4202fc407001e 0x2bc409180bf12a2 0x17c40880658196 0x20b4013882f080e)) (q (w 0x20ec0be81830036 0x101c03286188037 0x20e42e8801a80bf 0xb942a5401b801e) (w 0xa1c032c29b0002 0x2ae05b80368123 0x6a05bc5d110dd 0x17443a4401b8576))) (q (q (w 0x9c3a580bb801e 0x6c05d40bd8036 0xde4273827e8177 0x31e2e5800e817f) (w 0xc1c2ab81510385 0x101c06380130656 0x1d2c05e873f0e5a 0x4a063c01b0e6a)) (q (w 0x1cb418380c98b96 0x2ec00787350e96 0x352077c01b0e92 0x25241e2805905d2) (w 0x100c523868311b6 0x414181ed006e 0x11e41af872f0536 0x1cf411480ef14f2)))) (q (q (q (w 0x9405d874b018e 0x6c3a480bd001e 0xf7202cc01b0e86 0x614193834504d2) (w 0x2ee17583230362 0x6e00d80590e75 0x3a02cc4090705 0x28ba05ec01b0baa)) (q (w 0x3a063c68109be 0x3a06ac01b0366 0x1f7a077c01b1472 0xa207dc7dd06be) (w 0xb5c47486db0a62 0xd7c03985570966 0x1fac437887f018e 0x175c12581830b2e))) (q (q (w 0x6c198800f097e 0x3bc06a80bd004a 0x115405581828053 0x1fac437887f0eda) (w 0x175c06a80bd001e 0xa600d800f0052 0x26a424d805310d9 0xa420389eb00be)) (q (w 0x6c198817d001e 0x77c0ea402981de 0xdc0c14053880e 0x21bc029887f08aa) (w 0x35405e800f0fd6 0x3c2eb80290146 0x9c52540298036 0x3c2eb801a806f))))))) (q (q (q (q (q (q (w 0x6c01b800e80a7 0x1d22007c02901de 0x295a007c00f00a6 0x19c238401b81d2) (w 0xa63f18867110a 0x278a01bca7b0fc1 0xadc408805392ea 0x17e06283af01a6)) (q (w 0x20c4442802700e9 0xadc2038073897e 0x14403940758026 0x168411185490a42) (w 0x15f41cc839d0776 0x1094148829506da 0x2400980751572 0x14a028c2b700be))) (q (q (w 0x109414a836d0aae 0xadc02f80091572 0x35c44c405180a2 0x101c15b8831110a) (w 0x9c01b407380a2 0x101c039807592ea 0x14600782b700a2 0xef42d582b700a5)) (q (w 0x15cc2bc842506da 0x14602f800900a2 0xa4039c2b700e9 0xdbc007802506b2) (w 0x17c02883fb06fe 0x1d404a89e28053 0xdfc00782b7052a 0xa4216805f00a2)))) (q (q (q (w 0x5bc229867a8053 0x1cc3f18867110a 0xdfc1b7800f004a 0x10941ac805f00a2) (w 0xa601484270146 0x1f5c41589ff08e1 0x20ac46f871280a3 0x1ce2e48a2680bf)) (q (w 0x43c05480758096 0x1401484f1001e 0x2ae00282b70026 0xa41cc809d14d5) (w 0x12dc0c388dc817b 0x298a06ac5010a12 0x297c069840903ba 0x17c51d855481df))) (q (q (w 0x1d6c305819b0dbe 0x28c06889ed02de 0x14941fb842d0e26 0x102406a8a6307c2) (w 0x19c41c857507f6 0x114c074858f01de 0x15ac4ee405f9056 0x149405180d502de)) (q (w 0x17c212842706b2 0x20cc2c780e908a6 0x17e077882b00ce 0x20bc04dc4d50135) (w 0x15fc29980ef00be 0x943eb88331072 0x43c054804b001a 0x2f401484f1001e))))) (q (q (q (q (w 0x3404d80f680bf 0x904193409b8052 0xee41db826f039e 0xa5c14a854507ee) (w 0x10b446b801501a2 0x140c29284250ee6 0x34007810f0a02 0x3141d780bd056e)) (q (w 0x41401440c58052 0x1fac09e886e81a3 0x12dc26e80d10f1e 0x12c012809b018a) (w 0x13c4007810f0152 0x17e15b805f0052 0x102421681dd10d9 0x2f402f8a5f01a6))) (q (q (w 0xa600280290156 0x150c02fc0730025 0x73a039c4f10096 0x141c1ef807b00fe) (w 0x13c402f804a80f7 0x1340c0832e80ff 0x13fc07e83d3040a 0x1ec16881430ae6)) (q (w 0x1fc3e280f10b7a 0x43c012829b06fa 0x181a026c073001e 0x114c07480030182) (w 0x21bc446876d0e42 0x114c2b5895a8007 0x1444ff857f0a66 0x1f5c419882b105e)))) (q (q (q (w 0x14841b780030ba6 0x8ac19a820700fa 0xbc14c830303b2 0x15cc2bb83590056) (w 0x10a401a830505a2 0xa6c04e80f10b7a 0x12c006800f004a 0xebc069807309e2)) (q (w 0x13c4025805f04e2 0xc26c805e8007 0x12942508495009a 0x9c427884a30096) (w 0xae00a83a28007 0x9c401580810005 0xe15b84a1092a 0x20c2017c0371109))) (q (q (w 0x4fc53d88990b9a 0x101c0a88013006b 0x126c256802f0056 0xc1388053004e) (w 0x14014800f056e 0xa6057810a8007 0x16d421780350009 0x224c53d87e4806b)) (q (w 0xd601a800e806f 0x3e41b4853512b5 0x25f42b5858506be 0x13a43c4404d88b2) (w 0x2ac406d80e10882 0xfec190804d07ca 0x10bc14d800112fa 0x116403389bf112a)))))) (q (q (q (q (q (w 0x44c08f404d86be 0x1a8c3078687137a 0x44df804d0d4e 0xd7c22c842f0536) (w 0xf9407c404d80ce 0x1bdc365898703fe 0x183c31c8687023a 0xa6c00086a70d46)) (q (w 0x97c033835f08b2 0x1a14299804a80a3 0x10fc1b7851f12b6 0x1444be83fb0ad6) (w 0x1e24274817701b6 0x10bc012804d0322 0x19c2c2835f08b2 0x2a94076404d801e))) (q (q (w 0x116444a80290ece 0x9453d804d08f2 0x20c4007842f006e 0x29ec43b88671132) (w 0x1f8a01bc00f085e 0xd4009803703a6 0xea01ac0050006 0x1f7c3f583f10ba2)) (q (w 0x26bc08f40378fc6 0x20e445181ab12fa 0xec1fe84850ba2 0x19c22880e9003e) (w 0x7da026c4e1043e 0x2e444c88310ba6 0xd40178037009a 0xc002800f004a)))) (q (q (q (w 0x12dc3018506805f 0x1a3407a83e10c12 0x174c41a825b08ca 0x11c41b883730bc2) (w 0xd7c29980b3014e 0x163c14d800106aa 0xff4229806701d2 0xec007802f0372)) (q (w 0x2ab201ac01f004a 0x96c4be86a70062 0x11c41b883730bc2 0xd541af80b3014e) (w 0xd441c88a91146 0x400f803b07fa 0x3a401784f10536 0x3c2298067004a))) (q (q (w 0x20b406b887e8063 0xbc27880030062 0xd62e9803a8063 0x20ac4378863003e) (w 0x7e01280030062 0x1354018c129158d 0x12c18e802d0476 0x344378865093a)) (q (w 0xc74018402d89e2 0x92c082803189aa 0x2afc24c802a806f 0x2abc3c7403b8952) (w 0x140c0aa83e1030e 0xa43b6803b0a02 0x21fc451845906be 0x92c26a80371152))))) (q (q (q (q (w 0x3c033800d004a 0x1160228886806f 0x2a1a00cc0190055 0x384051847b03ca) (w 0x7143c7824f0d52 0x2341db8175030e 0x16cc2ba853b0412 0xc7417e893b0956)) (q (w 0x4ea015c00f004a 0x118c00c404d838a 0x1460e2804d1426 0x1db40158aef002d) (w 0xd7c2e688a90052 0x1164012801300ce 0xb40228347001e 0x4c1018013001e))) (q (q (w 0x3c0168045006e 0x1bc1c880768053 0x211405785f70bf6 0x22c090808901c2) (w 0xfbc14d8001023e 0x2b7c34585fd0c1e 0x934346402b88b2 0x33401180170a66)) (q (w 0xd843ad84d7010e 0x7a401581870336 0x299454b81ff03fa 0x1a2c34186390dee) (w 0x3438989ed15be 0x11644198839004a 0x14200bc00f00ce 0x298a015c4630f72)))) (q (q (q (w 0x20ec18e8463035a 0x5dc3048324805b 0x135c016848f070e 0x116405781890efa) (w 0x61c2c2800f00ce 0xb4015875a805b 0x5c4198839030e 0x26f40898120805b)) (q (w 0x43048683023e 0xde03384590536 0x1a1c28483e10d95 0x245c09084790c16) (w 0x1164015875b015e 0x2424419800f00ce 0x7bc19080de8057 0x46420c848d1562))) (q (q (w 0x1df4057891701c2 0xac0e281bb0eb6 0x5c01680371212 0x20bc22c80670b0a) (w 0x20ac41c883312da 0x7c0148835105a 0x94002800f0006 0xc409f4017805e)) (q (w 0x106402583fb0a76 0x13c40068909070e 0x24e43ee87d7005e 0x161407d87eb001e) (w 0xc00b87df0fca 0x1a0c01180a3003f 0x13c42e98adf0096 0x24e43ee87d7005e))))))))) (q (q (q (q (q (q (q (w 0xc07d87eb001e 0x8e00280170fca 0x174c02584ab00a1 0xbc27880230e1a) (w 0x8e00b87eb0fae 0x55c3bb84d701d5 0x174c06d80e10096 0x1d5400f86090982)) (q (w 0x34087802304ce 0x1f5c01784f1004a 0x1fac00789390fbe 0xd200fc0170006) (w 0x1fac00f87e107e2 0xc00b87d70fbe 0xe00282b7004a 0x1622b845b10c5))) (q (q (w 0x1f8200bc54306b5 0x232403c401f808a 0xa011c4bb06e2 0xa6007810f0442) (w 0x1f8a015c5570031 0x192c0f9402d8092 0x1faa017c05d13a6 0x402018c8a30092)) (q (w 0x2c4017403580ce 0x3940ff84ee805f 0x11652a80c8806f 0x273443f802710ea) (w 0x9443f80e10f0a 0x124c27c4053801e 0xd7436383950796 0x65c558860f06ee)))) (q (q (q (w 0x19fc02980670602 0xdc2f085e90d6e 0xbc3ef8035014a 0x9413a829b0002) (w 0x3c00180270b46 0xbe43f83eb028e 0x232c2c58111054d 0x2754318862f123e)) (q (w 0x162a01bc06704ea 0x1143c240538272 0xbc0d58193105a 0x21fc007802710ea) (w 0xbe007800510c6 0x3c087826d0049 0x2a8a02ec0030506 0x20441518095019e))) (q (q (w 0x174037c4b105f2 0x1143b6402f805e 0x67c4d687650e9e 0x1ce00780270326) (w 0x1de24d84ad0031 0x114390850b10dd 0xa2404b864f0d0e 0xefc16b83430682)) (q (w 0x2a8c035836d0b66 0x2bc405183590a4a 0x2fc03b86190196 0x9413a810f131a) (w 0x101c0018587001e 0x116c07080d8808b 0x21bc3b6878f0fd6 0x940018275001e))))) (q (q (q (q (w 0x92c03b830680f3 0x1f6064807b801a 0xd2022c04500f2 0x21940af87e108b6) (w 0x9413a8331008a 0xc14180270b46 0xbc039800f021e 0x1401a404580ba)) (q (w 0x9413a87df10c6 0x67c00182830436 0x3c01780450ec6 0xcec1f68508805f) (w 0x1072022c1cd07f2 0x28c056821b08ee 0x18c416b891f0b16 0x1c6c5118243144a))) (q (q (w 0x1f7c03381ed008a 0x21dc18e886300ba 0x9413a887510fe 0x3c0018283004e) (w 0xefc0bd4045805e 0x2bc4292836d00d6 0x263403b80930196 0x1e24129871f017e)) (q (w 0x17b417889bb0486 0x162c324864f1196 0x19c0f680ad0026 0x1f8c3b3840700f6) (w 0x8c444288671132 0x9c012827500de 0x34007810f0006 0xbe017804500ba)))) (q (q (q (w 0x11602e82311125 0x9c443807d1145 0xbc43c805d008a 0xbc2088028805f) (w 0x11646683a48053 0x18fc16c8845054e 0x1ae13a829b0002 0x4c2e5803110dd)) (q (w 0x1be017800f0006 0x174063832b0055 0xa40378597002e 0x31c015406f801a) (w 0x174122832b002e 0x43c00180270b2e 0xbc208800d001e 0x224c0168866802f))) (q (q (w 0xae4dc8234804f 0x7b42c589470485 0x116443788690e32 0x36c23c802b1272) (w 0x15d41fd84450fee 0x14ec1bc84d307f2 0x2d420882750032 0x6b2016c31d0b12)) (q (w 0x61c0464073837a 0x230449c811b05ae 0x196c48f803f0c1a 0x95407082f10cae) (w 0xfe25380b50822 0x1f94070804505e1 0x1cc01f878b10d2 0xc0148027005a)))))) (q (q (q (q (q (w 0x1bc017800f004a 0x5e02e80170026 0xa600b89750459 0xb6058805b00a5) (w 0x19742f88091054d 0x21ba017c58304ea 0x16a42e8806d00c6 0x176c30985f5058e)) (q (w 0x374072801d000e 0x46c49e814b01c2 0x183414786fb0242 0xb9c24486510be2) (w 0xa6c0008583048e 0xc056802504ea 0x1fb2003c00f033e 0x5c438800f00ce))) (q (q (w 0x744ab81d6803b 0x5c00280071102 0xfe41c4401d801e 0x1e1438d8157035a) (w 0xfe416887710ea 0x3fc013890f04b1 0x854162895d0402 0x189c036814d026e)) (q (w 0x21142ef85f70c22 0xfec1ff82ef1326 0xbec20a85610ace 0x61c0ce803f091e) (w 0x36c07080dd01ca 0x4108811d0242 0xb9c056810f0536 0xa3c30686491196)))) (q (q (q (w 0x12c12386510d4a 0xc13a8017003a 0x257201fc00f004a 0x85416280610c46) (w 0x17dc308813700da 0x454422814b029e 0xa6c00080e101ca 0x192446582e7015a)) (q (w 0x9d41238651051e 0x188c0338982808b 0xa9c472803d0492 0x100401082ef008a) (w 0x10542b0856707fe 0xa6c000848f05f6 0x1a9432488cb015a 0xc13a82470ca2))) (q (q (w 0x1f7a010c00f004a 0xfc010886300ce 0x3c00b801d0096 0x218c03389388043) (w 0x7b401c403d801e 0xfe3ee886f10d2 0x1b4401e848f08b2 0x91c2f886fb0c9e)) (q (w 0x9d400b801d0096 0x8400780250006 0x193c368803e807b 0x9d412385f10df6) (w 0x123c00780250006 0x5c00e804b08b2 0x27a010c021001e 0x11142ba887f145e))))) (q (q (q (q (w 0x3843c284d7121e 0xfe012800f01b6 0x7b443f84790071 0x135c3ef850310f2) (w 0x45c0c381890f0a 0x8443b8875007e 0x1b4430686fb007a 0x91c32786510be2)) (q (w 0x9413a801d0096 0xc00780ad002e 0x1254250886c803b 0x9fc4e78093117a) (w 0x86203853b001a 0x4c17885c50f1d 0x9401084d709aa 0x45a01ec003001e))) (q (q (w 0x1e1c3f0818900ce 0x2b401284dd0036 0x27c4328003001e 0xf444686510c1a) (w 0x9d412386491196 0x74001800f004a 0x1c740e685028037 0x221c01c824308f2)) (q (w 0x6c3f08853057a 0x43c14d803d111a 0x1924465801d0506 0x1bec32786d10bda) (w 0xc13a82470be2 0x32a00dc00f004a 0x4c401c835908f2 0x193c36880ad03da)))) (q (q (q (w 0x9d412385f10df6 0x1f8c00780250006 0x226444980170096 0x12c00e801b110a) (w 0x116c05b401b802e 0x1fb2003c00f000e 0x9d4452801d806a 0x67c00180ad004a)) (q (w 0x5c003887108b6 0x41a003c01b001e 0x240ac8959017e 0x43c012829b0016) (w 0x72004c407001e 0x1b144c687910326 0x229455c80a30186 0x116c012800304ea))) (q (q (w 0x101c007801710e2 0x1243f6400b8012 0xc00b8871114a 0x2c00b8881001e) (w 0xa2005c0170ede 0x6e003800b09e2 0x14c1d780db12a1 0x19c55c80a30186)) (q (w 0x228c3f5800908b6 0xc13a876d10de 0x76203800f004a 0x7201ac06700a5) (w 0x19200ec00b0ba2 0x64c01a84ef014a 0x1b6a01cc27501c2 0xe63048039123e))))))) (q (q (q (q (q (q (w 0x158420081e700d5 0x26dc0b6830f0626 0x160c070819314a2 0x4aa01ec485016a) (w 0x2640fc82db0ac2 0x247c48488cb1182 0x9d41d286090c0e 0x1e1201fc0b50b06)) (q (w 0x268c20a404584b2 0x14e05a899303d6 0x2ea027c04f0015 0x170c128844706fe) (w 0xc8c27481b10aea 0xfc3c580db041a 0xc13a8053007a 0x21a4006800f004a))) (q (q (w 0x1da43f28485113e 0x74002800b10f2 0x1d3a006c04f001e 0x3840318a73035e) (w 0xcc40c3811b0242 0x94c29f81e0807b 0xc8c27483450b86 0x64c4d3403f802e)) (q (w 0xf401f825501c2 0x17c436f821905ae 0x2b9435386a30c1e 0xc05a848506be) (w 0x74002800b004a 0x1f7c006804f001e 0xc02002c7dd003a 0x3840c9802d0072)))) (q (q (q (w 0x174443f403984ea 0x3400280b70092 0x3c00e800b0006 0x142002c0070036) (w 0x90c38c83f90076 0x21a40f6812f0c62 0x1d8443787dd1306 0x12c007800310ce)) (q (w 0xf343d2400b802e 0x135c0d68a0f088a 0x3606d80e10f16 0x68c1fd84790055) (w 0x4a00dc53b07f2 0xb3c3c584d505e2 0x6c3d284a9035a 0x341d286071196))) (q (q (w 0xc05a80250092 0x71c509800f08b2 0xf840708102801b 0x142412a89ab0e1a) (w 0x116425481ad009a 0x6a00ec7e506be 0x246c2698379153a 0x71c509800d003a)) (q (w 0x116400180b5004a 0x72c3aa400d801e 0x12c2c18027001a 0x3c05a800b002e) (w 0x92c00c400b8006 0x1e2417884af0026 0x263400888cb0196 0x4c4376864906b2))))) (q (q (q (q (w 0x226405180c30b16 0x101c0048ab90fc6 0x43c43b87671126 0x9400182750506) (w 0x2c00b804b001e 0x242928508801b 0x2620384a5059a 0xec16784d5013d)) (q (w 0x92c04f401b90fe 0x71c004887f0036 0x135404f876c8013 0x3400487630042) (w 0x2600b804b0016 0x2e3ad85d30ed9 0x36004801700e9 0x1c4c22c835f0331))) (q (q (w 0x20cc41688390efa 0x18240f8401b9056 0x1c8422c8265016a 0x174c43788a310fe) (w 0x554028801b05c2 0x34009824b0076 0x2c00780250006 0x2e00b804b0012)) (q (w 0x2c01084d500bd 0xa400480170096 0x1400480170096 0x4bc0844005800e) (w 0x10b402680a30e3a 0x1b9c2928011002a 0x12941bd8283021e 0x10240214009910e)))) (q (q (q (w 0x14cc0048af1019e 0x1f84429888d110e 0xc25285090346 0x71c00b888f001e) (w 0x7c00380050eca 0x1e0028865001e 0x223c00380f7105d 0x223a003c017000a)) (q (w 0x1c442801712de 0x11c2f94005800a 0x15c08f81970c0e 0x192c10c400781ca) (w 0x5ac09a40098236 0x1c422784050bca 0xb8c30a812d03d6 0xa6c000863f0c86))) (q (q (w 0x7f44d888c508a6 0x3a42c788cb054e 0x4e4123400b84ea 0x133c00c400d815a) (w 0x561d980188023 0xc1405682e70265 0xcf425280f10ec2 0x4bc318401b8b06)) (q (w 0x1c6421682430146 0x133c00c83290766 0x6c28485030346 0x218c434898303da) (w 0x20ac3ee8055042e 0x94001810f10ce 0x174c2e88005001e 0xa9a00dc5c50026)))))) (q (q (q (q (q (w 0xc4c17288cb0c02 0x233c0048607061e 0xfbc0c78235000e 0x1e3f38275010a) (w 0x142428183f70021 0x1c3864009839a 0x227c00540078eee 0xb6c2d38007025e)) (q (w 0x181c48f821905ca 0x160c2c782350c12 0x3a422989ab001a 0x5406a400784ea) (w 0x10b421383fb0812 0x244d580070146 0x240422980e90b1e 0x68c19f80f08013))) (q (q (w 0xa0c14d82bd0012 0x38c3a74009821e 0x247c30689ab048e 0x141c32b865b07ea) (w 0xc14191833f1362 0x125400c84d901e2 0xaf400484a50942 0x9d4141810f0536)) (q (w 0x171400980250006 0x3c002801b08a6 0x2d40c7871a8013 0x7ec4d58007158a) (w 0x114c07480fd07ea 0xc8c022830509b2 0x43c2e980e701e2 0x39c0e38507000f)))) (q (q (q (w 0xe641d084d9096a 0x9400b8003021e 0x6c2e280130ba6 0x2e004800f000a) (w 0x4643c80350fbd 0xff404182fb0ea9 0x2c01d821b0022 0x3a413a828308f2)) (q (w 0x114c0018583004a 0x2400780050036 0x12444f825c8017 0x26c40b4895e802b) (w 0x195c30486ab0066 0x1f943f3838705ba 0xa6c0008011002a 0x160c074858f04ea))) (q (q (w 0xee4580401188a6 0x117422f80190b52 0xf8400383710bfe 0x15942b58b350872) (w 0x1bec0208513096e 0xbc34586b30daa 0x71c299806703da 0x86c43c87df10f6)) (q (w 0x28c05a80a50162 0xa6c00080e70022 0x3a42c78283021e 0x17142e985d10b06) (w 0x3c012800b08a6 0x17140098003000a 0x13ba003c0090036 0x117c2d48065006e))))) (q (q (q (q (w 0x10e42f083710d22 0xd742b2856b028a 0x1bec02081db0a26 0x29401786b30daa) (w 0x14cc01a802d03da 0x163c13a829b0002 0x224c229858301d2 0x6c00388950fc6)) (q (w 0x3c01280030ba2 0x5c0348007800a 0x1a0c45f85188013 0x1a442ff853506ba) (w 0x231407980a10bc2 0x163c14d80011196 0x59a000c02307d6 0x1b6c12982d70cc6))) (q (q (w 0x181c31786491376 0x2943b780090002 0xb40f680d91076 0x1fb403385d7006a) (w 0x22b422d88a50b0e 0x9d4003804b10e2 0x1407480170006 0x22d2000c025001e)) (q (w 0x1faa003c001002e 0x171c00340098002 0x4600088a88017 0x129425b82bf086d) (w 0x1db435986d50556 0x3405180a5005e 0xb40f6887f1072 0xc42e48067006a)))) (q (q (q (w 0x4400488991146 0x163c001827508a6 0x94007800501d2 0x4c00580070002) (w 0x1642005c00110de 0x109c06a809d0766 0x129402c82bf085a 0x1db4451800b0b1e)) (q (w 0x140748007001a 0x3c001802504ea 0x13ac0a940118002 0x20e404783230c8e) (w 0x226401c85d50f1e 0xbc3b686d50022 0x21fc00680a3014a 0x19c01a802d03da))) (q (w 0x2445488a30062 0x3a42c7800304ea 0x2c0038001004a 0x21bc007800508a6) (w 0x2 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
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
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R u116 (R u92 Z3096 92) 116) 124)
  have u108 := (R u124 (R u116 (R u92 Z3098 92) 116) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1562888 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4042 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z959 u51 51),(R u57 Z2074 57),Z3403⟩,⟨⟨(R Z349 u69 69),Z4122,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1282,Z2339,Z3652⟩,⟨Z554,Z1547,(R (R Z2482 u108 108) u128 128),Z3885⟩,⟨Z772,Z1820,(R u57 Z2952 57),Z3968⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4061 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1065 85),Z2152,Z3467⟩,⟨⟨(R u65 Z450 65),(R Z4143 u114 114),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1362 u28 28),Z2366,Z3708⟩,⟨(R Z591 u28 28),Z1588,(R (R u115 Z2646 115) u123 123),(R Z3914 u120 120)⟩,⟨Z791,(R u101 Z1895 101),Z3155,Z3987⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4080 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1128,(R (R Z2219 u108 108) u123 123),Z3522⟩,⟨Z491,(R u21 Z1449 21),Z2394,Z3761⟩,⟨(R Z668 u69 69),(R u92 Z1643 92),(R Z2829 u51 51),Z3931⟩,⟨Z816,(R u101 Z1939 101),(R (R Z3260 u123 123) u128 128),Z4006⟩⟩,⟨⟨⟨Z158,Z4102,Z158,Z158⟩,Z1201,(R u37 Z2285 37),Z3598⟩,⟨Z518,Z1513,Z2421,Z3830⟩,⟨Z723,Z1727,(R u57 Z2921 57),(R Z3949 u100 100)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2011,Z3321,(R Z4024 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4048,(R u65 Z19 65),(R u65 Z19 65)⟩,Z990,(R u121 Z2096 121),Z3433⟩,⟨⟨Z378,Z4127,Z378,Z378⟩,(R Z1311 u28 28),Z2345,Z3658⟩,⟨Z560,Z1558,(R (R Z2487 u108 108) u128 128),Z3897⟩,⟨Z778,(R Z1841 u52 52),(R u57 Z2956 57),Z3972⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4066,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1073 85),(R (R Z2167 u108 108) u122 122),Z3501⟩,⟨⟨Z465,(R Z4154 u120 120),Z465,Z465⟩,(R Z1366 u28 28),Z2370,Z3716⟩,⟨(R u92 Z605 92),Z1597,(R u37 (R u21 Z2720 21) 37),Z3919⟩,⟨Z795,(R u37 Z1906 37),Z3183,Z3991⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4084,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1140 21),Z2224,Z3563⟩,⟨Z500,Z1470,Z2401,Z3774⟩,⟨Z678,(R u37 (R u1 Z1666 1) 37),(R Z2856 u120 120),(R Z3936 u120 120)⟩,⟨Z821,(R u37 Z1960 37),(R u64 Z3268 64),(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4106 u100 100) u114 114),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1222,(R u101 Z2304 101),Z3615⟩,⟨Z522,Z1524,Z2427,Z3840⟩,⟨Z734,Z1735,(R u57 Z2925 57),(R Z3953 u114 114)⟩,⟨Z896,Z2024,Z3327,(R Z4029 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4052,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1014 u28 28) u52 52),Z2117,Z3445⟩,⟨⟨Z402,Z4132,Z402,Z402⟩,(R u92 Z1317 92),Z2353,Z3665⟩,⟨Z566,Z1566,(R Z2562 u52 52),Z3902⟩,⟨Z783,(R u37 Z1873 37),Z3105,Z3979⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4070,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1085 21),Z2181,Z3509⟩,⟨⟨Z473,Z4160,Z473,Z473⟩,(R u124 (R u92 Z1424 92) 124),Z2374,Z3722⟩,⟨Z619,Z1606,Z2753,Z3923⟩,⟨Z806,(R u37 Z1915 37),(R Z3209 u122 122),Z3995⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4088 u114 114),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1171 85),Z2230,Z3569⟩,⟨Z504,(R u85 Z1488 85),Z2412,Z3780⟩,⟨Z700,(R u101 (R u65 Z1692 65) 101),Z2875,Z3941⟩,⟨Z826,(R u101 Z1987 101),(R u64 Z3278 64),Z4016⟩⟩,⟨⟨⟨Z284,(R Z4112 u100 100),Z284,Z284⟩,(R (R Z1234 u84 84) u120 120),(R u101 Z2317 101),Z3620⟩,⟨Z531,Z1536,Z2435,Z3866⟩,⟨Z748,Z1770,(R u57 Z2929 57),Z3960⟩,⟨Z901,Z2031,Z3339,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),Z2141,Z3456⟩,⟨⟨Z429,(R Z4137 u120 120),Z429,Z429⟩,(R Z1339 u122 122),Z2359,Z3689⟩,⟨Z587,Z1577,(R Z2567 u52 52),(R Z3906 u100 100)⟩,⟨Z787,(R u101 Z1889 101),(R u121 Z3137 121),Z3983⟩⟩,⟨⟨⟨Z88,(R Z4075 u120 120),Z88,Z88⟩,(R u85 Z1107 85),Z2194,Z3515⟩,⟨⟨Z479,Z4167,Z479,Z479⟩,(R u124 (R u92 Z1436 92) 124),Z2383,Z3746⟩,⟨Z645,(R Z1627 u28 28),Z2770,Z3927⟩,⟨Z811,(R u101 Z1935 101),Z3237,Z3999⟩⟩,⟨⟨⟨Z151,(R Z4096 u120 120),Z151,Z151⟩,Z1193,Z2238,Z3577⟩,⟨Z510,Z1503,Z2416,Z3823⟩,⟨Z710,Z1712,(R u57 Z2917 57),Z3945⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1998 101),(R u64 (R Z3286 u60 60) 64),(R Z4020 u84 84)⟩⟩,⟨⟨⟨Z331,(R Z4116 u114 114),Z331,Z331⟩,(R u57 Z1245 57),Z2329,Z3644⟩,⟨Z543,Z1542,Z2457,Z3878⟩,⟨Z756,(R u115 Z1808 115),(R u121 Z2942 121),Z3964⟩,⟨(R (R Z932 u84 84) u114 114),(R (R Z2060 u100 100) u120 120),Z3384,(R Z4038 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4044,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z962 u51 51),(R u57 Z2076 57),Z3408⟩,⟨⟨(R Z352 u69 69),Z4123,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1288,Z2340,Z3653⟩,⟨Z556,Z1550,(R (R Z2484 u108 108) u128 128),Z3888⟩,⟨Z773,Z1822,(R u57 Z2953 57),(R Z3969 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4063,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),Z2161,Z3491⟩,⟨⟨Z459,(R (R Z4144 u114 114) u120 120),Z459,Z459⟩,(R Z1363 u28 28),Z2367,Z3712⟩,⟨(R u92 Z594 92),Z1589,(R u37 (R u21 Z2710 21) 37),Z3916⟩,⟨Z792,(R u101 Z1898 101),Z3158,Z3988⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4081,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R (R Z2220 u108 108) u123 123),Z3524⟩,⟨Z492,(R u21 Z1452 21),Z2395,Z3762⟩,⟨(R Z669 u69 69),(R u92 Z1644 92),(R u115 Z2849 115),(R Z3932 u114 114)⟩,⟨Z817,(R u101 Z1941 101),(R (R Z3262 u123 123) u128 128),Z4007⟩⟩,⟨⟨⟨Z159,(R Z4103 u100 100),Z159,Z159⟩,Z1202,(R u37 Z2287 37),Z3610⟩,⟨Z519,Z1514,Z2424,Z3832⟩,⟨Z724,Z1728,(R u57 Z2922 57),Z3950⟩,⟨(R u85 (R u65 Z875 65) 85),Z2016,Z3322,(R Z4025 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4049,(R u65 Z21 65),(R u65 Z21 65)⟩,Z992,(R u121 Z2100 121),Z3436⟩,⟨⟨Z379,Z4128,Z379,Z379⟩,(R Z1312 u28 28),Z2346,Z3660⟩,⟨Z561,Z1559,(R Z2511 u51 51),Z3899⟩,⟨Z780,(R Z1842 u52 52),(R u57 Z3011 57),(R Z3973 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4067 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z2168 u122 122),Z3505⟩,⟨⟨Z469,(R Z4155 u120 120),Z469,Z469⟩,(R u92 Z1368 92),Z2371,Z3718⟩,⟨(R u92 Z608 92),Z1598,(R u101 (R u85 Z2736 85) 101),Z3920⟩,⟨Z796,(R u37 Z1907 37),(R (R Z3205 u122 122) u128 128),Z3992⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4085,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1157 85),Z2225,Z3564⟩,⟨Z501,(R u85 Z1475 85),Z2406,Z3775⟩,⟨Z694,(R u37 (R u1 Z1672 1) 37),(R u64 Z2861 64),Z3938⟩,⟨Z822,(R u37 Z1969 37),(R u64 Z3272 64),Z4013⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4108 u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R (R Z1230 u84 84) u120 120),(R u101 Z2310 101),Z3616⟩,⟨Z524,Z1529,Z2428,Z3841⟩,⟨Z740,Z1756,(R u57 Z2926 57),Z3956⟩,⟨Z897,Z2028,Z3328,(R (R Z4030 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4053 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1015 u28 28) u52 52),Z2138,Z3446⟩,⟨⟨Z403,(R Z4133 u114 114),Z403,Z403⟩,(R u92 Z1325 92),Z2354,Z3666⟩,⟨Z567,Z1570,(R Z2563 u52 52),Z3903⟩,⟨Z784,(R u37 Z1878 37),(R u57 Z3106 57),Z3980⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4071 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1086 21),Z2191,Z3510⟩,⟨⟨Z474,Z4161,Z474,Z474⟩,(R u124 (R u92 Z1427 92) 124),Z2375,Z3724⟩,⟨Z621,Z1608,Z2764,Z3924⟩,⟨Z807,(R u101 Z1932 101),(R (R Z3210 u122 122) u128 128),Z3996⟩⟩,⟨⟨⟨Z141,Z4091,Z141,Z141⟩,Z1182,Z2232,Z3570⟩,⟨Z505,(R u85 Z1490 85),Z2413,Z3782⟩,⟨Z703,(R u101 (R u65 Z1698 65) 101),(R u64 Z2879 64),Z3942⟩,⟨Z830,(R u101 Z1988 101),(R u64 Z3279 64),(R Z4017 u84 84)⟩⟩,⟨⟨⟨Z300,(R Z4113 u100 100),Z300,Z300⟩,Z1235,(R u101 Z2320 101),Z3632⟩,⟨Z532,Z1539,Z2439,Z3868⟩,⟨Z749,Z1774,(R u121 Z2939 121),Z3961⟩,⟨Z903,Z2035,Z3341,Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4057 u114 114),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1061 85),Z2142,Z3460⟩,⟨⟨(R u65 Z434 65),Z4139,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1341,Z2361,Z3690⟩,⟨(R Z588 u28 28),Z1583,(R u116 (R u115 Z2621 115) 116),Z3907⟩,⟨Z788,(R u101 Z1890 101),(R u121 Z3138 121),Z3984⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4077,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1109 85),Z2195,Z3517⟩,⟨Z480,(R u124 (R u92 Z1439 92) 124),Z2387,Z3752⟩,⟨Z648,(R u92 Z1633 92),Z2777,(R Z3928 u100 100)⟩,⟨Z812,(R u101 Z1936 101),Z3257,Z4000⟩⟩,⟨⟨⟨Z155,Z4099,Z155,Z155⟩,Z1195,Z2241,Z3578⟩,⟨Z512,Z1507,Z2417,Z3825⟩,⟨Z713,Z1723,(R u57 Z2918 57),Z3946⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1999 101),Z3317,(R Z4021 u84 84)⟩⟩,⟨⟨⟨Z333,Z4118,Z333,Z333⟩,(R u57 Z1248 57),Z2330,Z3645⟩,⟨Z545,Z1544,Z2463,Z3879⟩,⟨Z759,Z1809,(R u121 Z2944 121),Z3965⟩,⟨Z936,Z2064,Z3385,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4045,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u115 Z981 115),(R u57 Z2080 57),Z3412⟩,⟨⟨Z353,Z4124,Z353,Z353⟩,(R Z1309 u28 28),Z2341,Z3654⟩,⟨Z558,Z1553,(R Z2485 u128 128),Z3895⟩,⟨Z775,(R Z1839 u52 52),(R u57 Z2954 57),Z3970⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4064,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1068 85),(R (R Z2164 u108 108) u122 122),Z3495⟩,⟨⟨Z462,(R Z4146 u114 114),Z462,Z462⟩,(R Z1364 u28 28),Z2368,Z3713⟩,⟨(R u92 Z597 92),Z1592,(R u37 (R u21 Z2716 21) 37),Z3917⟩,⟨Z793,(R u101 (R Z1904 u69 69) 101),(R u64 Z3172 64),Z3989⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4082,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),(R (R Z2221 u108 108) u123 123),Z3525⟩,⟨Z495,(R u21 Z1461 21),Z2399,Z3763⟩,⟨(R Z670 u69 69),(R Z1656 u128 128),(R u115 Z2850 115),Z3934⟩,⟨Z818,Z1958,(R u64 Z3266 64),Z4008⟩⟩,⟨⟨⟨Z160,(R Z4104 u100 100),Z160,Z160⟩,Z1206,(R u37 Z2291 37),Z3613⟩,⟨Z520,Z1518,Z2425,Z3833⟩,⟨Z725,Z1729,(R u57 Z2923 57),Z3951⟩,⟨Z883,Z2017,Z3323,(R (R Z4026 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4050,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1011 u28 28) u52 52),(R u121 Z2102 121),Z3437⟩,⟨⟨Z386,(R Z4129 u120 120),Z386,Z386⟩,Z1313,Z2347,Z3661⟩,⟨Z563,Z1560,Z2551,(R Z3900 u84 84)⟩,⟨Z781,(R Z1843 u52 52),(R u57 Z3012 57),Z3976⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4068,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R (R Z2169 u108 108) u122 122),Z3506⟩,⟨⟨Z471,Z4158,Z471,Z471⟩,(R u92 Z1373 92),Z2372,Z3719⟩,⟨(R Z613 u108 108),Z1599,(R u101 (R u85 Z2742 85) 101),Z3921⟩,⟨Z804,(R u37 Z1908 37),(R (R Z3206 u122 122) u128 128),(R Z3993 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4086,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1169 85),Z2227,Z3566⟩,⟨Z502,(R u85 Z1481 85),Z2409,Z3776⟩,⟨Z696,(R u37 (R u1 Z1677 1) 37),(R u64 Z2873 64),Z3939⟩,⟨Z823,(R u101 Z1985 101),(R u64 Z3273 64),Z4014⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4109 u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1231 u84 84) u120 120),(R u101 Z2311 101),Z3618⟩,⟨Z525,Z1530,Z2430,Z3854⟩,⟨Z743,(R (R Z1761 u100 100) u114 114),(R u57 Z2927 57),(R Z3957 u120 120)⟩,⟨Z898,Z2029,Z3331,(R Z4032 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4054,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1050 21),Z2139,Z3447⟩,⟨⟨Z404,Z4135,Z404,Z404⟩,(R u92 Z1326 92),Z2356,Z3668⟩,⟨Z570,Z1571,(R Z2565 u52 52),Z3904⟩,⟨Z785,(R u37 Z1879 37),(R u57 Z3112 57),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4073,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),Z2192,Z3512⟩,⟨⟨Z475,(R Z4163 u120 120),Z475,Z475⟩,(R u124 (R u92 Z1430 92) 124),Z2380,Z3742⟩,⟨(R Z642 u5 5),(R u64 Z1615 64),Z2765,Z3925⟩,⟨Z809,(R u101 Z1933 101),Z3211,Z3997⟩⟩,⟨⟨⟨Z149,Z4092,Z149,Z149⟩,Z1187,Z2234,Z3572⟩,⟨Z506,(R u85 Z1493 85),Z2414,Z3783⟩,⟨Z707,(R u101 (R u65 Z1703 65) 101),(R Z2882 u52 52),(R Z3943 u84 84)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1995 101),(R u64 Z3280 64),(R Z4018 u84 84)⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4114,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 Z1239 57),(R u101 Z2322 101),Z3635⟩,⟨Z539,Z1540,(R u64 Z2443 64),Z3875⟩,⟨Z751,(R Z1788 u51 51),(R u121 Z2940 121),Z3962⟩,⟨Z906,Z2046,Z3372,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4059,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1062 85),Z2143,Z3463⟩,⟨⟨(R u65 Z437 65),Z4140,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1352,Z2362,Z3696⟩,⟨(R Z589 u28 28),Z1585,(R u116 (R u115 Z2623 115) 116),Z3908⟩,⟨Z789,(R u101 Z1891 101),(R u121 Z3143 121),Z3985⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4078,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1111 85),Z2196,Z3519⟩,⟨Z481,(R u92 (R Z1441 u84 84) 92),Z2388,Z3756⟩,⟨(R Z665 u69 69),(R u92 Z1637 92),(R (R Z2802 u114 114) u120 120),Z3929⟩,⟨Z813,(R u101 Z1937 101),(R (R Z3258 u123 123) u128 128),(R Z4001 u114 114)⟩⟩,⟨⟨⟨Z156,Z4100,Z156,Z156⟩,Z1199,Z2276,Z3579⟩,⟨Z515,Z1511,Z2418,Z3828⟩,⟨Z721,Z1724,(R u57 Z2919 57),Z3947⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z2000 101),Z3318,(R (R Z4022 u84 84) u100 100)⟩⟩,⟨⟨⟨Z335,Z4119,Z335,Z335⟩,(R u57 Z1251 57),Z2335,Z3649⟩,⟨Z547,Z1545,Z2470,Z3880⟩,⟨Z762,(R u115 Z1810 115),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3966⟩,⟨Z941,(R u57 Z2067 57),Z3399,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4046 u120 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z983 u84 84),(R u121 Z2093 121),Z3432⟩,⟨⟨Z360,(R Z4125 u114 114),Z360,Z360⟩,(R Z1310 u28 28),Z2342,Z3656⟩,⟨Z559,Z1554,(R (R Z2486 u108 108) u128 128),Z3896⟩,⟨Z777,Z1840,(R u57 Z2955 57),Z3971⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4065,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1069 85),(R (R Z2166 u108 108) u122 122),Z3500⟩,⟨⟨Z463,(R Z4147 u114 114),Z463,Z463⟩,(R Z1365 u28 28),Z2369,Z3715⟩,⟨(R u92 Z603 92),Z1595,(R u37 (R u21 Z2719 21) 37),Z3918⟩,⟨Z794,Z1905,(R u64 Z3173 64),Z3990⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4083,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),(R Z2222 u123 123),Z3545⟩,⟨Z498,(R u21 Z1467 21),Z2400,Z3764⟩,⟨Z671,Z1659,(R u115 Z2851 115),Z3935⟩,⟨Z819,(R u37 Z1959 37),(R u64 Z3267 64),(R Z4009 u120 120)⟩⟩,⟨⟨⟨Z161,(R Z4105 u100 100),Z161,Z161⟩,Z1216,(R u37 Z2296 37),Z3614⟩,⟨Z521,Z1519,Z2426,Z3835⟩,⟨Z730,Z1732,(R u57 Z2924 57),Z3952⟩,⟨Z894,Z2022,Z3325,(R Z4028 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4051,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1013 u28 28) u52 52),(R u121 Z2106 121),Z3439⟩,⟨⟨Z401,Z4131,Z401,Z401⟩,(R Z1314 u28 28),Z2348,Z3663⟩,⟨Z565,Z1565,Z2561,Z3901⟩,⟨Z782,(R Z1844 u52 52),(R u57 Z3015 57),(R Z3977 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4069,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1080 21),Z2170,Z3508⟩,⟨⟨Z472,Z4159,Z472,Z472⟩,(R Z1393 u123 123),Z2373,Z3721⟩,⟨Z618,Z1600,(R u101 (R u85 Z2746 85) 101),(R Z3922 u84 84)⟩,⟨Z805,(R u37 Z1910 37),(R (R Z3207 u122 122) u128 128),(R Z3994 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4087 u114 114),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1170 85),Z2228,Z3568⟩,⟨Z503,(R u85 Z1487 85),Z2411,Z3778⟩,⟨Z697,(R u37 (R u1 Z1678 1) 37),(R u64 Z2874 64),Z3940⟩,⟨Z824,(R u101 Z1986 101),(R u64 Z3274 64),Z4015⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z4110 u100 100) u120 120),(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R Z1233 u84 84) u120 120),(R u101 Z2316 101),Z3619⟩,⟨Z528,Z1533,Z2434,Z3861⟩,⟨Z747,Z1765,(R u57 Z2928 57),Z3959⟩,⟨Z899,Z2030,Z3337,(R Z4033 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2140,Z3454⟩,⟨⟨Z405,Z4136,Z405,Z405⟩,(R u92 Z1328 92),Z2358,Z3670⟩,⟨(R Z586 u28 28),Z1572,Z2566,Z3905⟩,⟨Z786,(R u37 (R Z1888 u5 5) 37),(R u121 Z3132 121),(R Z3982 u84 84)⟩⟩,⟨⟨⟨Z87,Z4074,Z87,Z87⟩,(R u85 Z1106 85),Z2193,Z3514⟩,⟨⟨Z478,(R Z4164 u120 120),Z478,Z478⟩,(R u124 (R u92 Z1433 92) 124),Z2382,Z3745⟩,⟨(R Z644 u5 5),(R u64 Z1622 64),Z2766,Z3926⟩,⟨Z810,(R u101 Z1934 101),Z3227,Z3998⟩⟩,⟨⟨⟨Z150,(R Z4095 u120 120),Z150,Z150⟩,Z1189,Z2236,Z3574⟩,⟨Z507,Z1500,Z2415,Z3817⟩,⟨Z709,(R u101 (R u65 Z1704 65) 101),(R u57 Z2914 57),Z3944⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1997 101),(R u64 Z3284 64),(R Z4019 u84 84)⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4115,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u57 Z1242 57),Z2325,Z3637⟩,⟨Z542,Z1541,(R u64 Z2451 64),Z3876⟩,⟨Z753,(R Z1791 u51 51),(R u121 Z2941 121),(R Z3963 u84 84)⟩,⟨(R (R Z931 u84 84) u114 114),Z2052,Z3375,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4060,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1064 85),Z2148,Z3465⟩,⟨⟨(R u65 Z443 65),(R Z4142 u114 114),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1358,Z2365,Z3707⟩,⟨(R Z590 u28 28),Z1586,(R u116 (R u115 Z2626 115) 116),Z3909⟩,⟨Z790,(R u101 Z1894 101),(R u121 Z3144 121),Z3986⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4079 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1112 85),(R (R Z2217 u108 108) u123 123),Z3521⟩,⟨Z489,Z1447,Z2389,Z3758⟩,⟨(R Z666 u69 69),(R u92 Z1638 92),Z2806,Z3930⟩,⟨Z815,(R u101 Z1938 101),(R (R Z3259 u123 123) u128 128),(R Z4002 u114 114)⟩⟩,⟨⟨⟨Z157,Z4101,Z157,Z157⟩,Z1200,(R u37 Z2278 37),Z3589⟩,⟨Z516,Z1512,Z2420,Z3829⟩,⟨Z722,Z1726,(R u57 Z2920 57),Z3948⟩,⟨(R u85 (R u65 Z868 65) 85),Z2009,Z3319,(R Z4023 u84 84)⟩⟩,⟨⟨⟨Z344,(R Z4120 u120 120),Z344,Z344⟩,(R u121 Z1274 121),Z2336,Z3651⟩,⟨Z551,Z1546,Z2476,Z3881⟩,⟨Z763,(R u115 Z1811 115),(R u57 Z2951 57),Z3967⟩,⟨Z944,(R u57 Z2070 57),Z3401,Z4041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
