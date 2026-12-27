import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1712209) (lf 3326251) (lf 9518817198302440767492)) (node (lf 30238650327059) (lf 1810525) (lf 1335350) (lf 30238650327059)) (node (lf 1433773) (lf 1044962122311188646) (lf 1433773) (lf 1433773)) (node (lf 46734412161093) (lf 1859795) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 13221798021) (lf 132506252353737) (lf 3342667) (lf 13221798021)) (node (lf 120407194837147) (lf 139103322218653) (lf 1597494) (lf 120407194837147)) (node (lf 16040583343) (lf 132506789404873) (lf 16040583343) (lf 16040583343)) (node (lf 98531217821735768159698950) (lf 16980598971) (lf 98531217821735768159698950) (lf 98531217821735768159698950))) (node (node (lf 13490004101) (lf 9003002018649834406036) (lf 3539313) (lf 13490004101)) (node (lf 18144022470673) (lf 140202699612375) (lf 17047249022) (lf 18144022470673)) (node (lf 1396149973036613654) (lf 132507057823949) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 7969930299079227113608) (lf 140203773386943) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 7674566190327676371080) (lf 123709622509781) (lf 9664659472) (lf 7674566190327676371080)) (node (lf 1859747) (lf 9445746397716005191888) (lf 15301804132) (lf 1859747)) (node (lf 12819226783) (lf 131407143362735) (lf 12819226783) (lf 12819226783)) (node (lf 15906480325) (lf 3227907) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 1597573) (lf 53331750363153) (lf 3506485) (lf 1597573)) (node (lf 14429642887) (lf 68725718556749) (lf 983075) (lf 14429642887)) (node (lf 7315234853) (lf 57731273498665) (lf 7315234853) (lf 7315234853)) (node (lf 125907840344261) (lf 16443547861) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 11208302727) (lf 14430150867) (lf 3318163) (lf 11208302727)) (node (lf 33537050976269) (lf 139103053652125) (lf 15033172022) (lf 33537050976269)) (node (lf 62125695672361) (lf 131957033566408) (lf 62125695672361) (lf 62125695672361)) (node (lf 118210990497927) (lf 208915598770268) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 86321394720901) (lf 1761367) (lf 3506553) (lf 86321394720901)) (node (lf 1297054836638056464) (lf 140202699579551) (lf 131954818023496) (lf 1297054836638056464)) (node (lf 68723570810925) (lf 139104127590605) (lf 68723570810925) (lf 68723570810925)) (node (lf 1695949) (lf 1153061708313116862) (lf 1695949) (lf 1695949))) (node (node (lf 12013707411) (lf 15101272279) (lf 109961632350236) (lf 12013707411)) (node (lf 55528894308389) (lf 15504023779) (lf 139653412798566) (lf 55528894308389)) (node (lf 140200551768223) (lf 1974385) (lf 140200551768223) (lf 140200551768223)) (node (lf 1695823) (lf 3416479) (lf 1695823) (lf 1695823)))) (node (node (node (lf 1597587) (lf 132506252353743) (lf 3506487) (lf 1597587)) (node (lf 1237141) (lf 123709890977949) (lf 14227767336) (lf 1237141)) (node (lf 1433647) (lf 66527500738601) (lf 1433647) (lf 1433647)) (node (lf 125908377247941) (lf 991287) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 13355901063) (lf 14430134419) (lf 3391845) (lf 13355901063)) (node (lf 8117414157133615890572) (lf 53332690034719) (lf 1925174) (lf 8117414157133615890572)) (node (lf 11879686289) (lf 1958123) (lf 11879686289) (lf 11879686289)) (node (lf 8486430125394151096454) (lf 9445872513900345131228) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 112710479126669) (lf 972895731106496662) (lf 3441021) (lf 112710479126669)) (node (lf 1319071) (lf 9371954918370892693662) (lf 15772319828) (lf 1319071)) (node (lf 139100906021021) (lf 110621361574202983892762670) (lf 139100906021021) (lf 139100906021021)) (node (lf 1695939) (lf 17249067261) (lf 1695939) (lf 1695939))) (node (node (lf 46732801122323) (lf 14564368585) (lf 10469965852) (lf 46732801122323)) (node (lf 30239724216359) (lf 1603338648727093284) (lf 138554572243056) (lf 30239724216359)) (node (lf 1153025970829394080) (lf 9445818464107209818288) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 14966989007) (lf 3440925) (lf 14966989007) (lf 14966989007)))) (node (node (node (lf 10000343173) (lf 114912724066449) (lf 3457353) (lf 10000343173)) (node (lf 32437673631771) (lf 123709890928845) (lf 14227767348) (lf 32437673631771)) (node (lf 11879702671) (lf 62129453998121) (lf 11879702671) (lf 11879702671)) (node (lf 8412634141899923931268) (lf 712759) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 40134926016521) (lf 1531272257522401300) (lf 3342703) (lf 40134926016521)) (node (lf 8191210140627843104918) (lf 140202833862875) (lf 17046683702) (lf 8191210140627843104918)) (node (lf 33538661720085) (lf 68727060930661) (lf 33538661720085) (lf 33538661720085)) (node (lf 99135754527523827993837576) (lf 9335178535360133824700) (lf 99135754527523827993837576) (lf 99135754527523827993837576))) (node (node (lf 927837190414786694) (lf 53332287332425) (lf 9664118800) (lf 927837190414786694)) (node (lf 1843361) (lf 12986944728738600452128) (lf 14362280022) (lf 1843361)) (node (lf 139100905906333) (lf 140203907735759) (lf 139100905906333) (lf 139100905906333)) (node (lf 14027432133) (lf 141304224686305) (lf 14027432133) (lf 14027432133))) (node (node (lf 14295408787) (lf 14967070931) (lf 10604183582) (lf 14295408787)) (node (lf 10920940888539839889416) (lf 9003074083391570215076) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1630403) (lf 2007267) (lf 1630403) (lf 1630403)) (node (lf 16040714439) (lf 3506473) (lf 16040714439) (lf 16040714439))))) (node (node (node (node (lf 1106053) (lf 53331750412361) (lf 3391797) (lf 1106053)) (node (lf 30238650327047) (lf 68725987057749) (lf 1597603) (lf 30238650327047)) (node (lf 1532077) (lf 1071984270166769830) (lf 1532077) (lf 1532077)) (node (lf 55531042054213) (lf 1126034062429536434) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 4764803079) (lf 8855446076609906966728) (lf 3391829) (lf 4764803079)) (node (lf 981886983818403986) (lf 139103053717709) (lf 13422362678) (lf 981886983818403986)) (node (lf 16040452239) (lf 132506789388489) (lf 16040452239) (lf 16040452239)) (node (lf 118211393167559) (lf 17114816731) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 13490069641) (lf 9002984002601856041108) (lf 3408249) (lf 13490069641)) (node (lf 53328528793629) (lf 122610245099679) (lf 116561655005256) (lf 53328528793629)) (node (lf 12819341499) (lf 139104396091597) (lf 12819341499) (lf 12819341499)) (node (lf 8560262138234951729288) (lf 1153061709118554334) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 7674638256168252850312) (lf 119311441764553) (lf 138548129792016) (lf 7674638256168252850312)) (node (lf 1351717) (lf 9445746397716005191840) (lf 138553766936676) (lf 1351717)) (node (lf 17114325167) (lf 9372026984762366017742) (lf 17114325167) (lf 17114325167)) (node (lf 13758931085) (lf 3252619) (lf 13758931085) (lf 13758931085)))) (node (node (node (lf 1335431) (lf 62128917192721) (lf 3522869) (lf 1335431)) (node (lf 118208171532435) (lf 68725718556701) (lf 1335416) (lf 118208171532435)) (node (lf 15906349229) (lf 66527500754985) (lf 15906349229) (lf 15906349229)) (node (lf 112713432342661) (lf 1040505) (lf 112713432342661) (lf 112713432342661))) (node (node (lf 13355786375) (lf 14698586323) (lf 3408225) (lf 13355786375)) (node (lf 85837127663781805736280084) (lf 8265136760400524181660) (lf 15301640246) (lf 85837127663781805736280084)) (node (lf 62125695639569) (lf 893035) (lf 62125695639569) (lf 62125695639569)) (node (lf 127007083520135) (lf 208915598770236) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 95117487743109) (lf 122609976533143) (lf 3539321) (lf 95117487743109)) (node (lf 88521357631633) (lf 140202699514015) (lf 13422755912) (lf 88521357631633)) (node (lf 68723570810909) (lf 139104127590573) (lf 68723570810909) (lf 68723570810909)) (node (lf 1679555) (lf 1148555359906676926) (lf 1679555) (lf 1679555))) (node (node (lf 10403111059) (lf 14564384969) (lf 125354795368476) (lf 10403111059)) (node (lf 125905692565637) (lf 8634112179769926238370) (lf 983147) (lf 125905692565637)) (node (lf 1564861) (lf 13577312605488242360368) (lf 1564861) (lf 1564861)) (node (lf 6376005711) (lf 3449251) (lf 6376005711) (lf 6376005711)))) (node (node (node (lf 873787397950718084) (lf 123709085573265) (lf 3547567) (lf 873787397950718084)) (node (lf 1777815) (lf 139103053766869) (lf 983080) (lf 1777815)) (node (lf 7449468967) (lf 57731139051561) (lf 7449468967) (lf 7449468967)) (node (lf 117111747289221) (lf 1040439) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 13356032135) (lf 1744981) (lf 3424613) (lf 13356032135)) (node (lf 1302559) (lf 53332689936415) (lf 16107044918) (lf 1302559)) (node (lf 16174686381) (lf 1925347) (lf 16174686381) (lf 16174686381)) (node (lf 1646665) (lf 9445872513900345131196) (lf 1646665) (lf 1646665))) (node (node (lf 87420906365063) (lf 999917878962077846) (lf 3539325) (lf 87420906365063)) (node (lf 10805813393) (lf 12986944728738600517712) (lf 131955623329876) (lf 10805813393)) (node (lf 12684992669) (lf 140203907735783) (lf 12684992669) (lf 12684992669)) (node (lf 1794255) (lf 141304358904033) (lf 1794255) (lf 1794255))) (node (node (lf 46732801187861) (lf 15101272265) (lf 138548935098396) (lf 46732801187861)) (node (lf 30239321546759) (lf 13134568226422339960868) (lf 16912449656) (lf 30239321546759)) (node (lf 565315) (lf 9445818464106941382832) (lf 565315) (lf 565315)) (node (lf 16040730831) (lf 3293473) (lf 16040730831) (lf 16040730831)))) (node (node (node (lf 13221568645) (lf 132506252353741) (lf 3490121) (lf 13221568645)) (node (lf 50029859676187) (lf 139103322218709) (lf 983092) (lf 50029859676187)) (node (lf 12819226791) (lf 66527500509225) (lf 12819226791) (lf 12819226791)) (node (lf 8412670172895966150788) (lf 206716307046488) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 13490004103) (lf 121510330671253) (lf 3408241) (lf 13490004103)) (node (lf 8191210140627843072142) (lf 123710025162959) (lf 14228676692) (lf 8191210140627843072142)) (node (lf 169328817643556) (lf 68727060930637) (lf 169328817643556) (lf 169328817643556)) (node (lf 99135754527527676485877768) (lf 9445872510601273245884) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 927837191354310790) (lf 66526963769429) (lf 109960827043856) (lf 927837191354310790)) (node (lf 1351843) (lf 12986944728738332016672) (lf 15033368672) (lf 1351843)) (node (lf 34638576148511) (lf 140203907735727) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832771277) (lf 17249050865) (lf 14832771277) (lf 14832771277))) (node (node (lf 10537312389) (lf 16846151899) (lf 138549069316126) (lf 10537312389)) (node (lf 10920940892388331929608) (lf 1892455) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1728707) (lf 2007251) (lf 1728707) (lf 1728707)) (node (lf 13893165199) (lf 3522857) (lf 13893165199) (lf 13893165199))))) (node (node (node (node (lf 1204357) (lf 62127843434569) (lf 3424565) (lf 1204357)) (node (lf 14429642899) (lf 53332555767837) (lf 14228414548) (lf 14429642899)) (node (lf 1532079) (lf 1071983720075411622) (lf 1532079) (lf 1532079)) (node (lf 46734143692805) (lf 16980549861) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 4765048839) (lf 8855378520966094717072) (lf 3424597) (lf 4765048839)) (node (lf 981886983952621714) (lf 121510330736797) (lf 14227767350) (lf 981886983952621714)) (node (lf 1450033) (lf 131957033582820) (lf 1450033) (lf 1450033)) (node (lf 113812943986823) (lf 17114816699) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 24740957921293) (lf 9003002017000365523092) (lf 3449251) (lf 24740957921293)) (node (lf 53328528793617) (lf 140202699579599) (lf 125357748158536) (lf 53328528793617)) (node (lf 1548349) (lf 139104396091565) (lf 1548349) (lf 1548349)) (node (lf 8560262142083443769480) (lf 1153061709118554302) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 7674638256168252833928) (lf 14564384981) (lf 86871887822876) (lf 7674638256168252833928)) (node (lf 29140078370853) (lf 9445746397715736690848) (lf 15436021862) (lf 29140078370853)) (node (lf 17114325151) (lf 8855513644349823500462) (lf 17114325151) (lf 17114325151)) (node (lf 15906611405) (lf 3326211) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 1597575) (lf 123709085573321) (lf 3408183) (lf 1597575)) (node (lf 118208171532423) (lf 123709890978005) (lf 17046986878) (lf 118208171532423)) (node (lf 15906218125) (lf 62129454227529) (lf 15906218125) (lf 15906218125)) (node (lf 125908377215173) (lf 991335) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 11208351879) (lf 14295916691) (lf 3490145) (lf 11208351879)) (node (lf 85837127663781805736230924) (lf 9298167940976811278492) (lf 15435874358) (lf 85837127663781805736230924)) (node (lf 11879702673) (lf 909419) (lf 11879702673) (lf 11879702673)) (node (lf 127008023109831) (lf 208915598639164) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 112709673787525) (lf 999917878962176198) (lf 3391869) (lf 112709673787525)) (node (lf 10805829789) (lf 9371954918371161194654) (lf 138551887888456) (lf 10805829789)) (node (lf 12685107357) (lf 8855504637150434525356) (lf 12685107357) (lf 12685107357)) (node (lf 1794253) (lf 141304359002353) (lf 1794253) (lf 1794253))) (node (node (lf 12013723795) (lf 123709622493385) (lf 126454307012636) (lf 12013723795)) (node (lf 94569074278532) (lf 1876069) (lf 1925240) (lf 94569074278532)) (node (lf 12685025441) (lf 13577312604388730732592) (lf 12685025441) (lf 12685025441)) (node (lf 7449862223) (lf 3547567) (lf 7449862223) (lf 7449862223)))) (node (node (node (lf 1409359877) (lf 123709085556937) (lf 3342663) (lf 1409359877)) (node (lf 1777801) (lf 121510733455517) (lf 442420) (lf 1777801)) (node (lf 11879702695) (lf 66528037642313) (lf 11879702695) (lf 11879702695)) (node (lf 125908377182341) (lf 843863) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 1122313) (lf 1531274456747122756) (lf 3457381) (lf 1122313)) (node (lf 52229017165847) (lf 69825498701855) (lf 983094) (lf 52229017165847)) (node (lf 16174686353) (lf 2056427) (lf 16174686353) (lf 16174686353)) (node (lf 40136939708425) (lf 9445872513900345000124) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 96217938927759) (lf 999917328870719638) (lf 85771570872336) (lf 96217938927759)) (node (lf 1319069) (lf 106389051217826615441096736) (lf 14228062292) (lf 1319069)) (node (lf 16980091053) (lf 132507192058063) (lf 16980091053) (lf 16980091053)) (node (lf 1794243) (lf 17249067249) (lf 1794243) (lf 1794243))) (node (node (lf 46732801122309) (lf 14967087323) (lf 10603642910) (lf 46732801122309)) (node (lf 95668720124038) (lf 9003074085041039229124) (lf 17046683768) (lf 95668720124038)) (node (lf 581699) (lf 9445818463007429755056) (lf 581699) (lf 581699)) (node (lf 14027448463) (lf 3408169) (lf 14027448463) (lf 14027448463)))) (node (node (node (lf 13221601413) (lf 123709085556881) (lf 3244363) (lf 13221601413)) (node (lf 87421711769747) (lf 139103322218701) (lf 17046683700) (lf 87421711769747)) (node (lf 11745419407) (lf 132506789404901) (lf 11745419407) (lf 11745419407)) (node (lf 1630279) (lf 17114833147) (lf 1630279) (lf 1630279))) (node (node (lf 9731907717) (lf 9003002018649834406084) (lf 3457393) (lf 9731907717)) (node (lf 8191210140077751713934) (lf 140202833862871) (lf 983107) (lf 8191210140077751713934)) (node (lf 169328817643540) (lf 68727060930605) (lf 169328817643540) (lf 169328817643540)) (node (lf 99135754527527676485861384) (lf 2089087) (lf 99135754527527676485861384) (lf 99135754527527676485861384))) (node (node (lf 82209907429036952849055752) (lf 66526426865737) (lf 116557896908816) (lf 82209907429036952849055752)) (node (lf 1368227) (lf 12986944727638820388896) (lf 126459138850916) (lf 1368227)) (node (lf 34638307647519) (lf 140203773452495) (lf 34638307647519) (lf 34638307647519)) (node (lf 15906513101) (lf 17249050849) (lf 15906513101) (lf 15906513101))) (node (node (lf 14295474325) (lf 14967070875) (lf 1335348) (lf 14295474325)) (node (lf 10920940892388331913224) (lf 1071984270166999238) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1859779) (lf 2056419) (lf 1859779) (lf 1859779)) (node (lf 16040845519) (lf 3244331) (lf 16040845519) (lf 16040845519))))) (node (node (node (node (lf 1335429) (lf 62128917192777) (lf 3473717) (lf 1335429)) (node (lf 14429708439) (lf 68725987057693) (lf 1925283) (lf 14429708439)) (node (lf 1053944579064430754) (lf 1908841) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 117111747322053) (lf 16980549845) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 10134560903) (lf 8855446076609906966672) (lf 3490133) (lf 10134560903)) (node (lf 1286173) (lf 139103053717661) (lf 14362001462) (lf 1286173)) (node (lf 62125695688745) (lf 128108541542600) (lf 62125695688745) (lf 62125695688745)) (node (lf 127008023060679) (lf 2072701) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 42333143965709) (lf 9003002018649834291348) (lf 3473785) (lf 42333143965709)) (node (lf 53328528777233) (lf 122609976598687) (lf 126457259802696) (lf 53328528777233)) (node (lf 68723570860085) (lf 132507057627309) (lf 68723570860085) (lf 68723570860085)) (node (lf 12175328519692063703106) (lf 1153061709118423230) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 10134659219) (lf 123709622509769) (lf 10469425180) (lf 10134659219)) (node (lf 29139809902597) (lf 9445746396616225063072) (lf 138553901154406) (lf 29139809902597)) (node (lf 140200551866527) (lf 9372026984762365821102) (lf 140200551866527) (lf 140200551866527)) (node (lf 15906480269) (lf 3350935) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 1335443) (lf 132505178595529) (lf 3473719) (lf 1335443)) (node (lf 10134659209) (lf 139103322218715) (lf 442408) (lf 10134659209)) (node (lf 8707709976289488437388) (lf 62129454227497) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 117111478853765) (lf 991319) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 11208417415) (lf 14698602707) (lf 3514795) (lf 11208417415)) (node (lf 8117414157133615939732) (lf 1826911) (lf 876598) (lf 8117414157133615939732)) (node (lf 16174686383) (lf 1941739) (lf 16174686383) (lf 16174686383)) (node (lf 127008023044231) (lf 1711436585126035516) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 95118293082253) (lf 999917878962176150) (lf 3416479) (lf 95118293082253)) (node (lf 10805829777) (lf 9371954918371161129118) (lf 125358553464916) (lf 10805829777)) (node (lf 16980091067) (lf 1957999) (lf 16980091067) (lf 16980091067)) (node (lf 1925325) (lf 141304359002337) (lf 1925325) (lf 1925325))) (node (node (lf 1220629) (lf 15101272277) (lf 131951865233436) (lf 1220629)) (node (lf 1368103) (lf 1603340847951945764) (lf 16107110512) (lf 1368103)) (node (lf 2105521) (lf 9445818464107210014896) (lf 2105521) (lf 2105521)) (node (lf 14027448519) (lf 3490065) (lf 14027448519) (lf 14027448519)))) (node (node (node (lf 9463472261) (lf 132505178579145) (lf 3408201) (lf 9463472261)) (node (lf 972865490509791368) (lf 139103053766813) (lf 1597492) (lf 972865490509791368)) (node (lf 12819243183) (lf 66528037642281) (lf 12819243183) (lf 12819243183)) (node (lf 7822338331541218279556) (lf 843831) (lf 7822338331541218279556) (lf 7822338331541218279556))) (node (node (lf 40134925950983) (lf 1531274456747122708) (lf 3539301) (lf 40134925950983)) (node (lf 52231030448159) (lf 123710025195735) (lf 16912449590) (lf 52231030448159)) (node (lf 102266595197074) (lf 1941613) (lf 102266595197074) (lf 102266595197074)) (node (lf 99135754527527676485877828) (lf 9445872513899808129212) (lf 99135754527527676485877828) (lf 99135754527527676485877828))) (node (node (lf 113810124972175) (lf 1777753) (lf 86871082516496) (lf 113810124972175)) (node (lf 1319057) (lf 12986944728738600517664) (lf 126458199326806) (lf 1319057)) (node (lf 16980091037) (lf 132507192058031) (lf 16980091037) (lf 16980091037)) (node (lf 1053962173398220994) (lf 17249067233) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 10537312403) (lf 16846135515) (lf 131951999451166) (lf 10537312403)) (node (lf 10920940892388331929636) (lf 9003074085041039229092) (lf 139654889193596) (lf 10920940892388331929636)) (node (lf 1614019) (lf 2056437) (lf 1614019) (lf 1614019)) (node (lf 14966972615) (lf 3457321) (lf 14966972615) (lf 14966972615)))) (node (node (node (lf 13221666949) (lf 132505178579089) (lf 3293515) (lf 13221666949)) (node (lf 102815008792731) (lf 123709890863261) (lf 548918) (lf 102815008792731)) (node (lf 16040452263) (lf 128108608659657) (lf 16040452263) (lf 16040452263)) (node (lf 43435608825863) (lf 16980599003) (lf 43435608825863) (lf 43435608825863))) (node (node (lf 110510650499205) (lf 8117540287063797563540) (lf 3482023) (lf 110510650499205)) (node (lf 1318945) (lf 140202833862863) (lf 1597560) (lf 1318945)) (node (lf 169328347742228) (lf 139104396091621) (lf 169328347742228) (lf 169328347742228)) (node (lf 8560262142083443769540) (lf 141304358756543) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 6493974569610265067656) (lf 66526963769417) (lf 131951059927056) (lf 6493974569610265067656)) (node (lf 1466531) (lf 123710025212113) (lf 131956697071716) (lf 1466531)) (node (lf 17114325179) (lf 140203773452463) (lf 17114325179) (lf 17114325179)) (node (lf 14832738501) (lf 17248952545) (lf 14832738501) (lf 14832738501))) (node (node (lf 14295408773) (lf 9224371956933029675162) (lf 442403) (lf 14295408773)) (node (lf 10994736881380318609442) (lf 1071984270166999206) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 1613893) (lf 2056403) (lf 1613893) (lf 1613893)) (node (lf 16040714383) (lf 3309867) (lf 16040714383) (lf 16040714383))))))
set_option maxRecDepth 65536 in
private def p2570404 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10cc1f584510751 0xce40c1830d05e6 0x57c0b18106861b 0xfae227843082bf) (w 0xede1dd8377076d 0x11321ddc2c50499 0x11362158431889e 0x66227cc37f0785)) (q (w 0x8f4120833f003e 0x8ac1c3839f0762 0x91c1bd823e89f7 0xe1c1ce83b0847f) (w 0x13f6043824e848f 0x13fe15d81a304a5 0x14061ce83d10769 0xfc6202844507e1))) (q (q (w 0x1012281c3d705c5 0xf4427a4405888a 0x113c211450589e6 0xc02284c42b0a0f) (w 0x10bc216450b834e 0x942286c2d9085b 0x1114212450f834e 0x14461ce83b2884b)) (q (w 0x8fa289c0d508c9 0x8841734515830e 0x146619f83b68a2f 0x107a28dc38709a9) (w 0x3fc0e383ff0852 0x3fc1f38400883f 0x13f616484fc8803 0x4a28ec44f0805)))) (q (q (q (w 0xed225fc48b097e 0xd0c1db451f86f6 0x10bc20445218552 0x148e09f8427884e) (w 0x9ac26c42398472 0xffc07f45258996 0x1016202845087ff 0xeb2222c44508a1)) (q (w 0xa1c1d64405880a 0x14a615285148a4f 0x100e201844f07e9 0x52c14384050275) (w 0x14ae1ce83c2889f 0x9fa296c44d0759 0x41a050c0a1052e 0xf920a8c15102b2))) (q (q (w 0x108c11a415987ce 0x3a407b423587d2 0xa14039823687cb 0xfa628482d687cf) (w 0xb5a211c14502e1 0xe9408345098a5a 0x106e217841a874b 0x2212c42508a1)) (q (w 0x4f21f0c3e307c2 0x4540b843e3880a 0x27c05c41158236 0x11460a283ac880b) (w 0x6ea1fdc3ed07f5 0x102a296c2070632 0xcdc1d443ed87da 0x3fe1fe80fe8a5f))))) (q (q (q (q (w 0xff61d48425046d 0x10f220ec41d038d 0x10fc20c4425887e 0x81c105845a8833) (w 0x12602480b0887b 0xfda05cc09d0171 0xcd41d243f7887e 0xe961ce83c4866b)) (q (w 0x116e074831301f1 0x88a204c4090279 0x34c02f806300a2 0x14c6153824080c7) (w 0x14ce0a5807307c5 0x16229ac3390751 0x8a41214537823a 0x14ce14585328a73))) (q (q (w 0x114c209840b027d 0xdcc0ee836e8817 0x47608e805a8827 0x107a29dc28b046d) (w 0xc9204cc0990136 0x99c0e081c30442 0xc9622284328137 0x932219c2bb0499)) (q (w 0x41a222c22f056e 0xb9a0a6c14d02a6 0xb9229ec29d042a 0xb8a108c2110576) (w 0xc12148c2b70522 0x15061a7853f833a 0x3d221ac43f0869 0xeca21fc11b005e)))) (q (q (q (w 0xac1804543867e 0x151e0ee82e68a8b 0x262000c1590001 0x30405580ad008a) (w 0x26601c81bc808b 0x93a055c1ab0389 0xcd41e24159857a 0x117409584d28a93)) (q (w 0x5540a781068a97 0x14ee039853a8a9b 0xcd22a7c2e905f9 0xcd61e483c706b6) (w 0x154618d83170991 0xbe61d8837d05f1 0x14da08ec02d0239 0x37421f402d805a))) (q (q (w 0x37e06f8136887f 0xd9209bc33106c5 0x5e40d843638662 0x5f60be82ea8363) (w 0x65a0cdc1770335 0x5dc0cc419782ee 0xbae13384fe8333 0xd9a07ac0dd01e9)) (q (w 0xcbc1a643318662 0x3b606d80ec865f 0xd420bac1750341 0xe1417c41a1865a) (w 0x7560ea84fa85f3 0xfba0e3c421038d 0x10a41f9434d885e 0x7460e8801286a3)))))) (q (q (q (q (q (w 0x4a0bdc17b0025 0x5e4009417782ee 0x72e0e5801282f3 0x4a1b2c4bb0025) (w 0x128400943678982 0x4e24b801287df 0x75a008c01103ad 0x240eb43f38906)) (q (w 0x3600681d68013 0x5f20ebc48707e5 0x12141b240e181c2 0xd96246836682fb) (w 0x4a1b3c48107dd 0x7340ea401388fa 0xfbe074813e83ab 0x14741f9c0e90275))) (q (q (w 0x3400884be8843 0x4ea214c4ed0012 0xce41d5845307da 0x42c1da43ab81d2) (w 0x784217c3b1065e 0x5141d54481847a 0xbbe1f582ee8907 0xf1a1f5c39309e9)) (q (w 0x4b40834487873a 0xdfc128412d8262 0xb0c11780a0891b 0xc3c27040a1873e) (w 0x59423a430f862e 0xb0421444978972 0xb240b284868943 0x6940e044bb87a2)))) (q (q (q (w 0x7960f283b4834b 0x130616382c30851 0x66227dc33905dd 0x9320f1c1e3003a) (w 0xf3429544ff834e 0x154e1e684868a6f 0x11ee27b82c908f5 0xbf21e4c3530791)) (q (w 0xd4c19084f7834e 0x155e11482448aab 0x156625c82c908e9 0x143a2adc02102ed) (w 0xc0a2aec22904c6 0x36c2ad430386a6 0x90c0ef82ac81b7 0x157e1a285108ab7))) (q (q (w 0x5c22b0c01102f1 0x59406683350266 0xa5c214456387aa 0xe841dc45658552) (w 0xf540af83348acf 0x4bc0af85488ad3 0x104a2a4c3d50266 0xd4c2a4832106a6)) (q (w 0x8a427f456b87aa 0x85c21444ff84c6 0xe841d94217841e 0x36e00680da8adb) (w 0x90c0ef80090331 0xce41b641998482 0x4cc09781068adf 0x15ce14184b68ae3))))) (q (q (q (q (w 0x15822bac2830469 0x3d22b0c1a30352 0x15de18082fd023e 0x6fa070c33301c1) (w 0x6fa00dc1c50036 0x4841b141c58336 0x15e601381c08667 0xfc0c582190381)) (q (w 0x62e118817a807f 0xf12028c0510161 0xa8c123457b86b6 0xa0c186457d8686) (w 0x15fe20a8174861b 0xbf22c0c2c10499 0x2922c1c3530642 0x81c16940a580d6))) (q (q (w 0x161e21684488b0b 0xec22c4c20d05c9 0xd4c2a4458b867e 0xa601485448b1b) (w 0x142216cc44d05b1 0xb6a226c2870296 0xf441d245098b0e 0x151601d817a874b)) (q (w 0x163e12781f70361 0xbda02cc0590175 0x8a4128459185d2 0x1656114823c8b27) (w 0x2f405d80cd0145 0x9b40c6823c8147 0x165e1108374817b 0x1666133822105c9)))) (q (q (q (w 0x7e11e801f0481 0xf0a213c4270279 0x99427e459b86a6 0xe4424f459d8452) (w 0x167e0c68242893f 0x99c1a1801b0389 0xeca0e2c5970442 0xd2c1c2839d02aa)) (q (w 0x2c400b80968687 0x84c172401780f6 0xece1f684368697 0x10de12781f704a1) (w 0x90a24fc49f0979 0x9022cbc24103be 0x6b41dd455b8ab6 0x168e14c823e8b43))) (q (q (w 0xc61268031049d 0xf1a2d2c02f04a1 0x167a199c3c30666 0x1f4298459f8712) (w 0x14c61148265070e 0x70a28fc37f0a3d 0xe142c545a78356 0x151e2a383b68b17)) (q (w 0x16a61ee80d905c5 0xdc22b6c33f0ad9 0x8b42cf4117822e 0x150e1c28542845b) (w 0x77411e837f0761 0x7022d5c38703b2 0x8bc01845ad8082 0x16c6118850e8b5f))))))) (q (q (q (q (q (q (w 0x94c01d81f10381 0x4d403245b38112 0x16560c685948b6b 0x8b22dbc22f049d) (w 0xe1c11e422d80f2 0x73416745b98536 0x6c0f0819a839b 0x440be45bb837e)) (q (w 0x5f6268800d0012 0x94c12781af0315 0xf9c06183e88317 0x8407643e9850a) (w 0x41c0a8856681db 0x1c403a800089a3 0x83410a800c8acf 0x42c0a181068b7b))) (q (q (w 0x1652085c3b50762 0x8bc2c041438712 0x149e0a585268b03 0x165610480c505b5) (w 0x52409d8109075d 0xbc2084c4310a3a 0xba42aa43af8306 0x13de17484f68b7f)) (q (w 0x17061e5837f04a9 0xcba139c2730a2d 0x1532086c1e7021a 0x7c417341e786b6) (w 0x12241c8847e865f 0x122604285b088ff 0xbf2010c021032d 0x143a0cbc1ad06c2)))) (q (q (q (w 0xa742a3436184d6 0x145e0ab85208a1f 0x2c411f838903c5 0x1fc2ad41e38482) (w 0xd0e1e883428a43 0x8b20a1c2630285 0x9ac244422d84e2 0x12261ed851684c7)) (q (w 0x16aa05ec3890179 0xe142b6451783b6 0x75614981d48a8f 0xb420e2c3d90389) (w 0x15aa166c2cd03a6 0x4406d41cf839e 0x43608680b081b7 0xf3c29542d1876e))) (q (q (w 0x15ae0f083b6879f 0xbc2010c1df0041 0x139209fc13f0766 0x12e2178c38f072a) (w 0x129a1cac38b0722 0xf2a1d9c38f0722 0xe6426c44b986be 0x15b61d98399896a)) (q (w 0x115e22b80c708c9 0x115c06180c508a9 0x82c10484c888ab 0xcbe19782e288af) (w 0x94a232c2610b71 0x1112015c0270056 0x84c00444c9834e 0xc541cd45ab843a))))) (q (q (q (q (w 0x11623f8044862b 0xf82000c47f0001 0x11fc1ff43e188fe 0x100623f840087ff) (w 0x107a07fc47f01fd 0x11fc2b3441f88fe 0x159e13284d888ff 0x1de03b807b097d)) (q (w 0xdaa27bc31f09ed 0x40e345b1840e 0x77e0ef856a8b87 0x13a20f3c1e70749) (w 0xb9a2b5c38b071a 0x17a2e2c0d904d2 0x171e01e812d0096 0x8fa0c0c1810b85))) (q (q (w 0x170e0c7807f04e2 0x63c11f80190381 0xc36074830c8b93 0xbd229fc0ef0a7d) (w 0xbfa076c2f701da 0x3a407e45cb863a 0x173e19e841e8b9b 0x100e07e84030275)) (q (w 0xe4425845d181d2 0x9242b644b189da 0xbe01780f489db 0x94a232c22908c9) (w 0xcc2d245d3810e 0x100620084388b4b 0xf8221cc0e301f9 0xf822eac0ff01e6)))) (q (q (q (w 0x7ac1b545d780ea 0x54c19a41eb83da 0xc8c1ba41538ac6 0xf6c28c41ed867e) (w 0xc0e1908302866b 0xdae18e83530a9d 0x158e094812701fd 0x172a2ecc3530789)) (q (w 0xbd22e5c2e906a6 0xc7417a45db86fa 0x12c40af45dd85d2 0x41e258810682bf) (w 0x5320a8c4b102a1 0x12c42a6414d8962 0x2625880088a9b 0x32096c4b10259))) (q (q (w 0x12c4008400d8962 0x152625885488023 0x15a20ccc4b10331 0x12c42b845698962) (w 0x1636258858c8ae3 0x42a2b0c4b10ac1 0x12c42de410b8962 0x134625884d08b7b)) (q (w 0x36a2d5c4b10b55 0x12c42e340db8962 0x79e25881e68b8f 0xd9a009c0090025) (w 0x4a258c0090022 0xd9a009c011001a 0x177e00780070016 0x12e2289c0d10a25)))))) (q (q (q (q (q (w 0xce4179416982d2 0x13c04f810685e7 0x27e0a880b1015e 0x6020a8c00d0961) (w 0x8742144181830a 0xcec2e741858426 0x12e61ae83ce8963 0x326064835107fd)) (q (w 0xb9a0b3c1670809 0xa7421443518436 0x176c1d843ff851e 0x10161c283490312) (w 0x148e0748523046d 0x57a04cc2090131 0x173e1e383438686 0x14b22edc1570a01))) (q (q (w 0x7f4243452d8072 0x6022f0c39d078a 0x83c1ba417382e6 0xe7c2b8818901b6) (w 0x151c1be82f705ea 0x36e19f83850a86 0x1120c0c35f0749 0x602022c0ad008e)) (q (w 0x11e2a6815502be 0x7b2056c32301b5 0xd5c2a640db8442 0x151c2b8418186de) (w 0xe7c14b83b883db 0x88618e8590841f 0x1322024c07b0091 0x29c28942f584ce)))) (q (q (q (w 0x36e1ec80da814f 0x12c217bc0070b8d 0x36c0e243238656 0x54e0b2815281b7) (w 0x54a0e2c0d705ed 0x6d407d415387aa 0x7960f28510836b 0x25a0d0c4010341)) (q (w 0x1cc23342f7807a 0x14741f7432b892a 0xdd6023850086af 0x5f202bc0570175) (w 0x10a21d2c28f053a 0x5da200c2930546 0x6440eb800d0022 0x81c28444b1832a))) (q (q (w 0x32c04f4315862a 0x5ec0bb85b8813f 0x34004801103ae 0xb9c19781d50436) (w 0xf64137829b04e6 0x7561c282208197 0x79a110c06f06ad 0xe4424a41e782be)) (q (w 0x79e0aa81e684e7 0xe0c122806901bd 0x91615c859a81bf 0x12e2170c20d05c1) (w 0x1bc16842bf857e 0xdf40aa80ec86af 0x3b619f858b0a32 0xf660c682710479))))) (q (q (q (q (w 0xe6a24ac2710b3d 0x60c2ba44b98b0e 0xc4c0c1813e8993 0xd542a7450181d2) (w 0x14261bd824c86ab 0x1752288c01b02ed 0xc642d8451381e2 0x1cc213853a8a8f)) (q (w 0x14ee14785a8884f 0x5561a28155076d 0xb821a2c1a30499 0x99c1a242e18576) (w 0x44402243458576 0xeda022c1450a9a 0xb9c2dd80db02da 0x132c10b81a704ce))) (q (q (w 0xc2418984ef09ca 0xc1c1ee84e1061e 0x1014170842881b7 0x13bc18c84cb04ce) (w 0xf7406d838501da 0x8da06dc3070926 0x4461fa80ed8a0e 0x5b613382bb0b11)) (q (w 0xb8612683810609 0xb9e0f7800d0361 0x1392182c56b07fd 0x124a202c3970ad6) (w 0x15ac25a454f8722 0xe2c24d4405880a 0x157c1b1438b893a 0x58c0b581f306f6)))) (q (q (q (w 0x121c1e7824d02be 0xb94173840507ba 0xa7413480d907ba 0xaf4182416b851e) (w 0x5420b5c16b0576 0xa741ff82e78722 0xfc40224305851e 0x11e403980c1027a)) (q (w 0xe44275847108c2 0x44407d4045828a 0xcac12e80390256 0x128c24784590966) (w 0x1141c540c1896a 0x1292022c49f0182 0x11426a80c18722 0x3bc0178307022a))) (q (q (w 0x21c04482e10aee 0x93412981f30702 0xaec0d682bf05ca 0x5ac18281e90422) (w 0x3641ee82810542 0x38c201402f84d2 0xc642e884cf05f2 0xe40a284d30a96)) (q (w 0x143c10d81dd03b2 0x5f4248845d0932 0xadc19785c50986 0xf7406c826905c6) (w 0xb8c15b80da808b 0x36e1ee80d904d2 0x101c17c83f70871 0x1cc2e8813d09c2)))))))) (q (q (q (q (q (q (q (w 0x55c27784710256 0x7740ec8039028a 0x1184265850f0436 0xe4406d84930852) (w 0xb8c15b832f0b8a 0x1141ee80d904d2 0x36c1ca84b481b7 0x36413482e3057a)) (q (w 0xaf41c580db87ba 0x9a406c802f05c6 0x4c10e802f87ba 0xadc19785c508fa) (w 0xf7406c826905c6 0x61410e82e68027 0xcbc15b801301b6 0x9a406c85c505c6))) (q (q (w 0x932009c23307ba 0x75c06dc17902f6 0xb7c2d5800d0022 0xa3c14e82690426) (w 0xaf41ca83fe81c7 0x9a406c82e50576 0xb8420240ef87ba 0x75c0f781f3079e)) (q (w 0xb7c071802f01ba 0xa3c14e823304d2 0x4e00980ef0026 0x121415d834b005d) (w 0x3641ee829b074a 0x1192017c01304d2 0x3400881d702ee 0x38e10e85ab02fa)))) (q (q (q (w 0x11406585170449 0xb8c19782b701c6 0xf74009802f0b8a 0x14ea009c26901b2) (w 0xb9c214402f856e 0x4c29e816d008b 0xf7406c8269005e 0x94413c82ce8027)) (q (w 0x6b417e402f84a6 0xcc2e540cb86ba 0x52c1d5403386d6 0x6fc2d2851081c7) (w 0x3be0d3826304d6 0xb92088c33f03a9 0xe441b3411584d2 0xe741e6854282d7))) (q (q (w 0x7ec0ff85c082db 0x1c42eb417b8176 0x3c1cb836682fb 0xb4a003c00b000e) (w 0xaf408a400b8566 0xe442ef400f87ae 0x9320c2c48b022b 0xcec1d441bf84ca)) (q (w 0x5ae0b584be83ab 0x75e15b828d05c5 0xb4a0eac28903a9 0x88416841e98506) (w 0x954049824c83f7 0x84e15d80308127 0x140a10ec2b70061 0x1fc121422181b2))))) (q (q (q (q (w 0x97621883ac84ab 0xd5213cc14b084d 0x7d402f4289835a 0xb0c2db405f80ca) (w 0x9d40fb84b0851f 0xa6e114818b04a2 0xd4214ec1ad0865 0x51c28942a18532)) (q (w 0x4fe074813e857f 0x89a12ac18f04a9 0x68c00441f183e2 0x6442d140098ac2) (w 0x89e03d80968323 0x1782091c12300b5 0x22c06d42c38686 0x54a046c18b011a))) (q (q (w 0x4a41b640db8592 0x9cc24d41298632 0x4bc2a681ec82a7 0x93c13d8382825f) (w 0xe0a034c06700d2 0x90c13b829b00da 0xe2411480690482 0xd042ee406985d2)) (q (w 0x14034406d8962 0x16042d781b0800b 0x48e0ff812280d3 0x6fa0f6c4b905b9) (w 0xf542cd41bf8452 0x7bc27c83ba83ff 0xf6c09741ef83e6 0x9ce1e885ce825f)))) (q (q (q (w 0xc0213bc3d10585 0x69c174831f023e 0x70208fc1370662 0x1042a241378076) (w 0x7360e481cc84f7 0xa6e1ac82c50a6d 0x5d2144c31d0511 0x5d60db81bd0046)) (q (w 0x16d2161c1af04a1 0xe8c19942df81ae 0xb9e1ea83c885c7 0x14aa17cc3cd0af9) (w 0xe741e3810b0242 0xf9a085c387079a 0x902090c42b0a0e 0xc6c1cd43058ace))) (q (q (w 0xcbe29984708657 0xcfc2ee80210221 0x44608a815e8043 0x122081c1030389) (w 0xe241ec404981a6 0x3e06c800e822b 0x7ba0e2c22f0439 0xf6c05641ef858a)) (q (w 0x5ee165817a815b 0x8d206ec0dd01dd 0xc2409f40ef8306 0x18408c805a827f) (w 0xe8c122406180ca 0xc7c285411987a6 0xaf4018421d85d2 0x8d618985cc845f)))))) (q (q (q (q (q (w 0x2f2113c041044d 0x56205ec22b051a 0x56613480850462 0x31610580c505b9) (w 0xf0a0c9c193047d 0xd3c2a3420b86ee 0x4a619e81288457 0x5ee043816502f5)) (q (w 0xb8a0ecc1d9047d 0x52c09e423183a6 0x84c006424580e6 0x9840eb400d838a) (w 0x75e1d183c6838b 0x5aa109c2c50941 0xa640c942cb80f2 0xb0e04482c28327))) (q (q (w 0x8da171c2c10461 0x48416a43098506 0xb5620583a88243 0x5aa198c39109dd) (w 0x9ac13181a7026e 0x25c01d816a826f 0xb042db4227844e 0xcee14c85148667)) (q (w 0xfa2199c3330ab5 0xcc4259433d84b6 0xe3c1c684d68663 0x9b6136833a8683) (w 0x74219dc3890aad 0xae40eb40198032 0xae607482ee83a3 0xd0e2038435075d)))) (q (q (q (w 0x5aa1a5c2c90119 0xd460c5834f8112 0x52624f8149057d 0x62e1a880850315) (w 0x26604c80ef082d 0x52603880750291 0x70a055c0290155 0x14aa014c1ab0052)) (q (w 0x117a0d5c35d058a 0xaa402241c388ae 0xa8c02242bf852e 0xd461ba82938526) (w 0x8f21aac2150089 0x7e429543638962 0x170a0fcc2c50776 0x14bc1b8436783b6))) (q (q (w 0xe0e03e852886db 0x594164808b0171 0x153c247408b819a 0x3360d185b28173) (w 0x45e1ad81170789 0x1a20d1c0cf05ed 0x1b2034c1d30582 0x1fc0c9406d8712)) (q (w 0xf6c0aa419384de 0x3c1eb81ee82ab 0x9be134806883a7 0xbde07d853f0375) (w 0xa5614a82a50089 0x8c2106c20d06a9 0xb942cc820d05ea 0xe241b14231857a))))) (q (q (q (q (w 0x69c2d6813685cb 0x141402383b6826f 0xd561de848b09e6 0xf2a1adc2c90ba5) (w 0x94c1ae82e1087e 0x9360d3824d06fe 0xb6614382d90a4d 0x99c2e484450419)) (q (w 0x12b41c884e485c3 0xd121b1c2f506bb 0xe44256438b8452 0xe2c1b18044874b) (w 0x704013816a86c7 0x15740d382e100ce 0x8540c3826d06ba 0x164a013c26706c6))) (q (q (w 0x5e2033c1a90af2 0x5e62e18079000e 0x170c03c80070395 0x8540c3826d00ce) (w 0x26a033c02704ce 0x5e40bb8593011e 0x50c1148267001a 0x1e42e1806705f6)) (q (w 0x5da047c027000e 0x8fc0c78027000e 0x19c114808f001a 0x1ac13f400784ce) (w 0x1c00882b70b6e 0x23c1208377068a 0x1e114826700ce 0xa34008808505d5)))) (q (q (q (w 0x62006c0070532 0x4611d81c10056 0x44121818f069d 0x2417582bb0a12) (w 0x99c0c28045041a 0x1c14c828d0452 0xb041e14007801a 0x76c11040098746)) (q (w 0x25a006c2bd001e 0x4601d826b0112 0x125200cc3b309b1 0x8a42b6402780fa) (w 0x19e0ed82ac8057 0x12d2035c50d0811 0x26e272808f872e 0xa642de81a50089))) (q (q (w 0xec08a818d017a 0xac12a822d02d6 0x169a05ec38904e2 0x9d40334143863e) (w 0x33412981c10526 0xec13880890352 0xec0a1834100cf 0x954116816b017a)) (q (w 0x9c08a838904e2 0x13620bbc18d0056 0x50c033817705e2 0x8b40b5803b017a) (w 0xe2412a8027031a 0x9e015811504e2 0x2015c3d50af5 0x81c0f440018046))))))) (q (q (q (q (q (q (w 0xee0be82368047 0x112033c2b70851 0x5400040bd8692 0x1292000c1bd036e) (w 0x940dc40158ae6 0x15e0678056804b 0x702066c19b0199 0xd92067c1e103ba)) (q (w 0xe4c27441158726 0x70a08ac11504c6 0x8dc2524143887a 0x22425f41778722) (w 0x60c04c4179810a 0x33204cc31304b2 0x702017c02f039a 0x33612581cd03e2))) (q (q (w 0x12a423a80c508b1 0x63615a82d8818b 0x40c03281f500b5 0xf406b81010262) (w 0xa7c10d85c480b7 0x40624083b081af 0x7fa081c39109b5 0x32e16280cb06fa)) (q (w 0x12a2081c1030951 0x57c0b841318722 0x9a40e9418f87aa 0x6961ce81e48337) (w 0x546154829702a1 0x5ea056c1850159 0x724036417b81a2 0x6e6162824c80db)))) (q (q (q (w 0x320dec2670461 0x58c015400d84d2 0x58e12f83148057 0x9ca010c3850041) (w 0x6140c541c3873a 0x68619681a08317 0x16a09bc26b026d 0x964011405b8006)) (q (w 0x57e0af81d68047 0xb32080c3870201 0x46c07a40cd819a 0xdc01280f88237) (w 0x172012c41707ea 0x13ca02ec0c70152 0x26426a82a709f6 0x1412054c3130502))) (q (q (w 0x15bc27982d10726 0x1bc02e84710152 0x14741a6844107de 0xfd41fc83fb028a) (w 0xda409582350ba2 0x3a417682090072 0xaec033405d8626 0x2a619c82b880cf)) (q (w 0x7cc055801b02d5 0x13dc18f82e9023e 0x2a4221401b834e 0x31e2c785928157) (w 0x15a08fc1950a71 0x98c00d4057858e 0x31e11480c68037 0x5b2025c04b00b5))))) (q (q (q (q (w 0xa14291405b83ce 0x12aa0b6c25b00e6 0xe4425b41958722 0x72e1c684e68393) (w 0x7361ac81ef06e5 0x60428c80ad0041 0x86097831d067e 0xa4c16080bd048d)) (q (w 0x37a056c2770386 0x91c1da81e1029e 0x2f61c3839d085e 0x37e1c381ab06a1) (w 0x7440af81650095 0x340c58045044a 0x6140cd8269001e 0x9bc022400f857a))) (q (q (w 0xe8c022404b8336 0x53e1a38370825f 0x8440e282a10089 0x35c022415f84c2) (w 0x35e06c82110522 0x2a0c0c17f0ae9 0x96c081400b8406 0xb8c0d280448337)) (q (w 0x6141e88277070a 0x7461c683a4838b 0x17c08781dd0445 0x48a02fc04f00ca) (w 0x47417f8301035e 0xb0415f82aa80cb 0xe140e18375034a 0xf440d58185008e)))) (q (q (q (w 0x240658044821f 0x32e209835307aa 0x8da08ec38d0959 0x5440fd412380e2) (w 0x6ac0b6846701aa 0x11c08783d10956 0xe6c22181d1030a 0x12a405c819b062e)) (q (w 0x11401f80c4834b 0x16040dc818b06b6 0x3f2062c1a704d6 0xec20f8037024e) (w 0x127c00582b1083a 0x3dc08981a08077 0x322089c54703d6 0xec08981270256))) (q (q (w 0x7b41d681470272 0x75401181770252 0xef406284a3040e 0x141c22583fb05f6) (w 0x112421684430862 0xc5c1cd8447084a 0x66c25b8533095e 0x7440d284a9002a)) (q (w 0x60409b403b8172 0x8c16984a30402 0x12dc00a803b055e 0x110c0e884a9034a) (w 0xc5c1cd8449085a 0x18a00ac0b90336 0x34c028403b80ca 0xdc0cf81ba80a3)))))) (q (q (q (q (q (w 0xe4400a4063840a 0x6f400740158662 0x744007c3d701b2 0x54c1c78019002a) (w 0xe8c14e8044802b 0x5a402c406586fe 0x5600a84a480b3 0x3d2062c10f0389)) (q (w 0xc7c174802906be 0xa60c484f7043a 0x5ac075803d00bd 0x22c0a6812d020e) (w 0x2ec029805502ce 0xf6068808702ca 0x119a00ac3910029 0xb0419e80450912))) (q (q (w 0x642a9829b055e 0x12a425b84ed002a 0x12b42df84aa80a7 0x11440b8405f8946) (w 0xa0c12e408b8b1a 0x14c2ac40c98886 0x12dc2a98153077a 0xb9c08e4053802a)) (q (w 0x22c08e40d1802a 0x10c421682d7017e 0x6141cd84430892 0xa0c00a83d5055e) (w 0x66c02980d10206 0x5440aa408b8722 0x6540b6856908ce 0x2e40c2829b00b6)))) (q (q (q (w 0x119a02dc153002a 0x11424b8489067a 0xef402d82af0582 0x5425b829b02a6) (w 0x346045805b8952 0xbdc069c03702e5 0x128c15982b1036e 0x24c2aa82d3033a)) (q (w 0xdb427c837d0402 0x4cc0e883530b36 0x48c1ea8569092e 0x141c218841b085a) (w 0x112c221844907f6 0x2e40c283bd0736 0x54c14184af002a 0x4442a4814e81d7))) (q (q (w 0x540c282d30402 0x1141e083bf055e 0x3ac25c82c1058a 0x66c06881030506) (w 0xcc08d408b8116 0xe4404540338b96 0x12a045c38f0032 0xf4c00680d9037a)) (q (w 0x34032404b802a 0xf4c15e859b04d2 0xe3c00c80150096 0x52025c08b001b) (w 0xc2c256405f80be 0x7dc09740658172 0xb9c0e7836b0bb2 0xcc25184ab07aa))))) (q (q (q (q (w 0x540c280650956 0x2e402583110636 0x354211404b8722 0x5423383d50192) (w 0xeb2032c04b024a 0x16c029408b828e 0x661c8838f0032 0x9e41cd803300c9)) (q (w 0x540e8819b0032 0xc84251403382a6 0xbbc19b83d506de 0x110c25584c901d2) (w 0x7441a981250736 0x2e4025819b0032 0xe440a98033002a 0xbec02f40158206))) (q (q (w 0x129c05c83110636 0x540e884ed0722 0x7a006c0c1001a 0x9940c585a10526) (w 0x37a00ac3870452 0x47a00cc18507a2 0x2ac19540338712 0x12cc25184ab04be)) (q (w 0x724025c3910aa2 0x62c03f8033002a 0x74427f80b904ca 0x73200ac131001a) (w 0x662029c1b1064e 0xd4c2d0820b0012 0xf542b4813300a6 0x2140b5807f0066)))) (q (q (q (w 0x9940df824f0062 0x61400a800d0452 0x5427f81d0802b 0x3a00ac153001a) (w 0x74414e80450232 0x8bc0ac816b0326 0x3400a82610452 0x14e1c884a2802b)) (q (w 0x14202dc0ad0201 0xf4402d405f80fa 0x8a41ce82f90546 0x38405e405b830a) (w 0xa8c1e88019015a 0x660c2822905f2 0x13c2032c4b10675 0xabc00681630032))) (q (q (w 0x5416282c1008a 0x51421084e28033 0xa5403e805f00ca 0x1654061846308e6) (w 0xef4132805b08f6 0xb141608045055e 0x110c00a800d0032 0xc6c1cd8449085a)) (q (w 0x137a00cc25f0172 0x17c03281450842 0x50c140846f00fa 0x58c16d82d7089a) (w 0xb0402282af001a 0x110c0d98015058a 0xc6c1cd8449085a 0x17e00c825f0172))))))))) (q (q (q (q (q (q (q (w 0xa5403e80650095 0x6cc00a82c1058a 0x12e00680190172 0xb4c235828105c9) (w 0x19623782070152 0x30c143858508ed 0x9940258064810b 0xb04162800d0452)) (q (w 0x6402f80850886 0xc6c1cd8449085a 0xabc164825f0172 0x72200cc153002a) (w 0xb14160804505f2 0x12e00c800d002a 0x7841bb81170299 0x35411f859703c6))) (q (q (w 0x17e0c283d500fa 0x99402f839108cd 0xb04022800d0452 0x80422681b3058a) (w 0x10b416b828105b6 0x2e418d839b0892 0x6400a82af04be 0x76402f404b8096)) (q (w 0xae202fc2a500fa 0x1b41b8846b066e 0x119c1cb846d06a6 0xe6c221800d0186) (w 0x1562032c25f0636 0x87c09a80650722 0xef4132805f08aa 0x114164800d0452)))) (q (q (q (w 0x6cc00a82c50582 0x12c00c83d50172 0x5415e810302a6 0x6a41c684c68033) (w 0x5ac161808904a2 0x34114807900fe 0x5aa025c2570032 0xb0c131813706ce)) (q (w 0x1960c382650452 0x16c00c84cd0396 0xb14160804504ca 0x14a02dc00d002a) (w 0xe3426e40538032 0xb0402280650756 0x340138015058a 0x52c1c6846c804f))) (q (q (w 0x14c1c18065004e 0xb0402282650662 0x9e0068015058a 0x1314032c0e9089d) (w 0x113402585970712 0xabc114805f08d2 0x5416282c1008a 0x9c00682650032)) (q (w 0x640e781d08033 0x11405c805b004e 0x61400a82c50582 0x25c02682ca8033) (w 0x7040d4824b00c2 0xe0c22a80430432 0x341328053030e 0xb1416080450592))))) (q (q (q (q (w 0x54c00c80bf002a 0x3600a82bd0206 0x560db80d30375 0x11404e82c70145) (w 0x29c0438051015e 0x28404f810500aa 0x15c15f4019830a 0xee200cc0870032)) (q (w 0xbe4109402786f6 0x5aa021c1850216 0x12e11480790586 0x136144806d0851) (w 0x55424482130ad1 0xeac2704053830a 0x13d428280ac80ab 0x12d409f84e10726))) (q (q (w 0x1bc025817f09ca 0x159c182801f047a 0x92426a851b0452 0x15e0c284f30502) (w 0x13d402dc3930969 0x11c41c285db00c3 0x15c14084f3050a 0x27a036c4db0926)) (q (w 0x1184037801902c2 0x13bc140805d0472 0xa1423880d502ae 0x14940c1825701d2) (w 0x12d40c280b30492 0xdf40cb80448033 0x6141dc820f09a2 0xbf40fe8092808b)))) (q (q (q (w 0x2540b7803b035a 0x1141bc837b04d6 0x2c4168810d009e 0x8e4230806f00a2) (w 0x60c00c84b500ba 0x95c13585250652 0x13cc0ab82810492 0x3a4142847101aa)) (q (w 0x1b4270808f09ca 0x136c277849300ae 0x118403780508033 0xee06a805d0a02) (w 0x9ec067848d004d 0x132c13181a706c2 0x5c0c584c10076 0x55c2778281010e))) (q (q (w 0xa1423884b501aa 0xdec21b4017830a 0xf4413e82cf008a 0x4340bc818b009e) (w 0x12405780b105a2 0xca4280846100de 0xa040d9805d0076 0x11c425a80d502ae)) (q (w 0x23c2728017050a 0x9e26d84e109de 0x1dc048802f0315 0x292017c1a700f6) (w 0x89c1dc820f0742 0x176c01780af021a 0xbe13180d502ae 0xb4400e83d10199)))))) (q (q (q (q (q (w 0x1dc02480410162 0x142412882c302f2 0x132c0d3802f06f6 0x139400c8017004e) (w 0x35403684e1011e 0x8cc142847102ae 0x136c140849300ae 0x5e421b401789e6)) (q (w 0x159c00f823d0962 0xe7c238828509aa 0xcd42c5815706fe 0xf6c1408249070a) (w 0x5fc09f84e48033 0x7c11e806f0096 0x146c1148567060a 0x76140824909aa))) (q (q (w 0xa14238805300c1 0x2e400c84e1003a 0x136c14084f3002e 0x13fc1098114802f) (w 0x78c16183830b86 0xeac1cb814509ca 0xc141c484e1096a 0x35424982290502)) (q (w 0xa0c26a856700fa 0x5c14384710492 0x5e42ae401989b6 0xac1f5401d8b86) (w 0x139400e81e3029a 0xddc00c84ef072e 0x1f406a8305096a 0x135423882290ace)))) (q (q (q (w 0x136c00b8283050e 0x5e0c282810492 0x9a403f804b0135 0x4c279828b09aa) (w 0xf7c0af4019802e 0x101c21a82f309de 0x13841f9831301d2 0xc1411f838902fe)) (q (w 0x8a400384cb0032 0x924145814b09aa 0x13cc06c82690502 0x1e00b84930026) (w 0x6613483df01ad 0x6404d800f07d5 0x5c0038471096a 0xa6c2008042800f))) (q (q (w 0x7624184e0802f 0x11a00fc1850b19 0x6140464027830a 0x160c280048057) (w 0xd2a017c1850385 0x6140c7403b830a 0x10e0c280ac8083 0x82022c18501b5)) (q (w 0x61401e4021830a 0x16002816a807b 0xa4a023c50109c1 0x159c021810103f2) (w 0x10e1ce82490452 0x138401782af0241 0x135403982590a02 0x12ec23c80c30086))))) (q (q (q (q (w 0x124c02d84f50a0a 0x81c2388007074e 0xbe26d84ef0996 0x31c034852102f1) (w 0x10e12485670452 0x1260bc804b0665 0xa3c09e806f0ab5 0x114c1f6814b010e)) (q (w 0x136c27984710a4e 0x12e12485670452 0x1382028c0c30319 0x12c1c4805781c6) (w 0x81c279805108f2 0x12e23884db0996 0x12c028c53309a9 0x1aa025c4f308e2))) (q (q (w 0x156c018806f055e 0x52c00380690086 0x9242b3822909e6 0x136c2ce84790186) (w 0x1fc019403188e2 0xe2401880490067 0x15c12485670452 0x136c279820708e2)) (q (w 0x14402584f50996 0x11c401784f30926 0x76c1aa402f89de 0x10a40ef813703ba) (w 0x14140dc80270b02 0x26c0d3805b09ea 0xc6017826b074e 0x13bc135801b00ad)))) (q (q (q (w 0x10a401480548087 0x124c02181b90b02 0x13cc0a5809b034e 0x11c4017826b0062) (w 0x19c0c5402f89de 0x135403780330322 0x52c1348245027a 0xeb4270845307da)) (q (w 0x52c249809b0756 0x13bc003801309e6 0xfaa017c02f08e2 0x5e01784d5002e) (w 0x8cc0398021008d 0xbc23883db002e 0xcc00240178996 0x9242b382c3009a))) (q (q (w 0x19427040058452 0x136c0178471000a 0x5c279805109e6 0x11c425a809b0926) (w 0x57c19784d4800b 0x13cc06c802f07be 0x372002c0050026 0xc0c2c08381042e)) (q (w 0x69c03080178b06 0x9ac017809b0642 0x1bc11b4005800a 0xa6c2b280528043) (w 0x20c04083e0805f 0x22c0ea841e8063 0x15042a340338862 0xfec20d84410a5a))))))) (q (q (q (q (q (w 0xc22021c12b07f2 0x10c4045851300e2 0x8ac17b40478a0e 0xc6410384170876) (w 0x3f407280e7008e 0xe4095804301f6 0xba401e8461005a 0x2ec18684b509c2)) (q (w 0xb240bd816509e6 0x12f400380870976 0xc6426d809b09d6 0x95c00280d509de) (w 0x124c030826509aa 0xd5c280402d8996 0x43c0d584e1057e 0x35404d802707a2))) (q (q (w 0x2013c4d5000a 0x71c00a8127036a 0x8c00582b1083e 0x10441fb8419085a) (w 0x618c8207081e 0x10b401180b505b9 0x158c09c80f707f2 0x40a08031075a)) (q (w 0x3b403a80710a26 0x10c4084808b03aa 0xc8a000c319040e 0xc61f183fd028e) (w 0x1c423f857f0029 0x50407880f30062 0x2c16e82b1016a 0x103420b842b0046)))) (q (q (q (w 0x9240008319040e 0xbec27584bd000e 0x135426d84cb0136 0xca000c4f30926) (w 0x10b403180230562 0x4e407c83f90836 0x5f42898037075a 0x3fc11b807500e2)) (q (w 0xc6428384310212 0x8c05b82dc802b 0x56c0ae80150856 0x13ac25e80070002) (w 0x132c26d82070926 0x9c000c4f309aa 0x1840168479096a 0x124c265825704ca))) (q (q (w 0xe2400e401589de 0x168414a824103c6 0x8a4279839309ea 0x26c00ec53100fa) (w 0x5425a80d509de 0xfaa016c493000a 0x162018c4b50976 0x5941bf80030346)) (q (w 0x13f401d82c902f6 0x141c010839309ea 0x1425a80d5000e 0x1182001c09b010e) (w 0x1ec0d1819d0a5a 0x8c157802b04a6 0x13cc00184170856 0x13bc04d80050062))))) (q (q (q (q (w 0x9c27a4003810e 0xc23c805b0002 0x136c265802d09aa 0x124c00a84b509de) (w 0x96400e84d48003 0x35400a84b50002 0x136c265809b000a 0x182000c4ef0926)) (q (w 0xe0008005008a 0x56002802f00c1 0x168402f80090851 0x8a4132835307aa) (w 0x26c004c4b507d6 0x32a00ec001000a 0x8600f83d506a6 0x13c01a820105bd))) (q (q (w 0x1054020845b02ea 0x11840a281490016 0x105c215802508fe 0x2641a1813b07ea) (w 0x3a40c180ef0a02 0x84183831d09c2 0x9241c984f5003e 0xbec27584bd000e)) (q (w 0x13cc00280d50136 0x7426a84b5002a 0x124c000800308f2 0x1352001c4cb09b6) (w 0x1400182590012 0x426d84cb0136 0x26c00780608003 0x1400080190002)))) (q (q (q (w 0x147c16180768003 0x3141e882bf05a2 0x14c40ab80610372 0x354000826b0136) (w 0x3a416a4003800a 0x4ac01f84608013 0x52400883e5097e 0x13ec1fa800900de)) (q (w 0x135407483390756 0xa41c184e1061e 0x1840dc85810852 0x35425a800309e6) (w 0x9ac00284eb000e 0x26c00081a704c6 0xbca001c49309de 0xc3c29a80e9064a))) (q (w 0x3c279801b09c2 0x13bc13580070026 0x83409b817f0926 0x404d800305ea) (w 0x69c13580168007 0x400180610642 0xe52000c3990136 0x54c2b68001001a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2570404 : (runProg 5 (evenMask 217) (s2570404,get4 s2570404 0) p2570404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h59 h64 h76 h92 h96
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2011,Z3525,(R (R u1 Z18 1) u5 5)⟩,⟨Z524,Z2329,(R Z3986 u91 91),Z524⟩,⟨(R u85 Z1060 85),(R Z2644 u123 123),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1723,(R u121 Z2942 121),Z1723,Z1723⟩⟩,⟨⟨(R u65 Z71 65),Z2054,Z3670,(R u65 Z71 65)⟩,⟨Z648,Z2371,(R Z4052 u91 91),Z648⟩,⟨(R u85 Z1170 85),Z2679,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1791,(R u121 Z3138 121),Z1791,Z1791⟩⟩,⟨⟨(R u76 Z182 76),Z2166,Z3832,(R u76 Z182 76)⟩,⟨Z779,Z2420,Z4102,Z779⟩,⟨(R (R Z1362 u25 25) u28 28),Z2791,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z1866,Z3257,Z1866,Z1866⟩⟩,⟨⟨Z401,Z2250,(R Z3915 u124 124),Z401⟩,⟨(R u85 (R u65 Z875 65) 85),Z2482,(R Z4145 u124 124),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u96 Z1587 96),Z2851,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u101 Z1937 101),Z3321,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z2029,Z3569,(R u65 Z23 65)⟩,⟨(R u76 Z547 76),Z2346,(R Z4011 u124 124),(R u76 Z547 76)⟩,⟨(R u21 Z1083 21),Z2651,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1750,(R u121 Z2980 121),Z1750,Z1750⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z2093 121),Z3756,(R u65 Z117 65)⟩,⟨Z688,Z2375,(R Z4056 u91 91),Z688⟩,⟨Z1195,(R (R Z2699 u84 84) u124 124),Z1195,Z1195⟩,⟨Z1800,(R (R (R Z3179 u58 58) u61 61) u64 64),Z1800,Z1800⟩⟩,⟨⟨Z284,Z2170,Z3863,Z284⟩,⟨(R (R Z798 u12 12) u32 32),Z2427,Z4110,(R (R Z798 u12 12) u32 32)⟩,⟨Z1518,Z2796,Z1518,Z1518⟩,⟨(R u101 Z1889 101),(R Z3262 u123 123),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u65 Z440 65),(R u76 Z2256 76),Z3949,(R u65 Z440 65)⟩,⟨Z898,(R u121 Z2516 121),Z4153,Z898⟩,⟨Z1599,Z2859,Z1599,Z1599⟩,⟨Z1958,Z3331,Z1958,Z1958⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2045,Z3578,(R u65 Z32 65)⟩,⟨(R u92 (R u76 Z594 76) 92),Z2359,(R Z4023 u84 84),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1129,Z2662,Z1129,Z1129⟩,⟨Z1755,(R u59 (R u57 Z3003 57) 59),Z1755,Z1755⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z2106 121),Z3776,(R u65 Z129 65)⟩,⟨Z723,Z2386,(R Z4060 u91 91),Z723⟩,⟨(R u96 Z1222 96),(R u101 (R u85 Z2742 85) 101),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1814,Z3205,Z1814,Z1814⟩⟩,⟨⟨Z288,(R Z2220 u123 123),Z3876,Z288⟩,⟨(R u96 (R u76 Z809 76) 96),Z2433,Z4119,(R u96 (R u76 Z809 76) 96)⟩,⟨Z1536,Z2832,Z1536,Z1536⟩,⟨(R u101 Z1894 101),(R u96 Z3294 96),(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩,⟨⟨Z469,(R u76 Z2264 76),(R Z3958 u124 124),Z469⟩,⟨Z941,(R (R Z2565 u49 49) u58 58),Z4163,Z941⟩,⟨(R u96 Z1656 96),Z2909,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u101 Z1986 101),Z3454,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2050,Z3656,(R u65 Z63 65)⟩,⟨Z621,Z2366,(R Z4039 u90 90),Z621⟩,⟨(R u85 Z1158 85),Z2666,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1761,(R u59 (R u57 Z3015 57) 59),Z1761,Z1761⟩⟩,⟨⟨Z160,(R (R Z2141 u41 41) u58 58),Z3825,Z160⟩,⟨Z773,Z2411,(R Z4064 u91 91),Z773⟩,⟨Z1305,Z2764,Z1305,Z1305⟩,⟨Z1842,Z3209,Z1842,Z1842⟩⟩,⟨⟨(R Z349 u69 69),Z2234,(R Z3902 u91 91),(R Z349 u69 69)⟩,⟨(R u96 (R u76 Z822 76) 96),(R Z2459 u64 64),(R Z4130 u124 124),(R u96 (R u76 Z822 76) 96)⟩,⟨Z1546,Z2840,Z1546,Z1546⟩,⟨(R u101 Z1932 101),Z3304,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R u76 Z489 76),(R u101 Z2313 101),(R Z3978 u124 124),(R u76 Z489 76)⟩,⟨(R Z1013 u28 28),Z2592,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u121 Z2932 121),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z1996 101),Z3514,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2016,Z3564,(R u65 Z19 65)⟩,⟨Z529,Z2341,Z3992,Z529⟩,⟨(R u85 Z1062 85),(R Z2645 u123 123),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1726,(R (R u121 Z2945 121) u123 123),Z1726,Z1726⟩⟩,⟨⟨(R u1 Z92 1),Z2058,Z3708,(R u1 Z92 1)⟩,⟨(R Z669 u69 69),Z2372,(R Z4053 u91 91),(R Z669 u69 69)⟩,⟨(R u85 Z1171 85),Z2685,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1796,(R u121 Z3143 121),Z1796,Z1796⟩⟩,⟨⟨(R u76 Z185 76),Z2167,Z3859,(R u76 Z185 76)⟩,⟨Z781,Z2421,Z4103,Z781⟩,⟨(R u85 Z1475 85),Z2793,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z1868,(R Z3258 u123 123),Z1868,Z1868⟩⟩,⟨⟨Z404,Z2251,Z3916,Z404⟩,⟨Z883,Z2484,Z4146,Z883⟩,⟨(R u96 Z1588 96),Z2853,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u101 Z1938 101),Z3322,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2031,Z3570,(R u65 Z26 65)⟩,⟨Z551,Z2348,(R Z4012 u124 124),Z551⟩,⟨(R u85 Z1111 85),Z2656,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1751,(R u59 (R u57 Z3000 57) 59),Z1751,Z1751⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z2096 121),Z3759,(R u65 Z118 65)⟩,⟨Z694,Z2377,(R Z4057 u91 91),Z694⟩,⟨Z1201,(R u37 (R u21 Z2710 21) 37),Z1201,Z1201⟩,⟨Z1801,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1801,Z1801⟩⟩,⟨⟨Z285,Z2214,Z3864,Z285⟩,⟨Z805,Z2428,(R Z4111 u124 124),Z805⟩,⟨Z1519,Z2797,Z1519,Z1519⟩,⟨(R u101 Z1890 101),(R Z3263 u123 123),(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨(R u65 Z443 65),(R u76 Z2258 76),Z3953,(R u65 Z443 65)⟩,⟨Z928,Z2537,(R Z4156 u124 124),Z928⟩,⟨(R u96 (R u92 Z1633 92) 96),(R Z2884 u64 64),(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨(R u37 Z1960 37),Z3333,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2046,Z3620,(R (R u65 Z34 65) u69 69)⟩,⟨(R u92 (R u76 Z601 76) 92),Z2361,(R (R Z4031 u84 84) u124 124),(R u92 (R u76 Z601 76) 92)⟩,⟨(R u21 Z1142 21),Z2663,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1756,(R u59 (R u57 Z3012 57) 59),Z1756,Z1756⟩⟩,⟨⟨(R u65 Z130 65),Z2117,Z3778,(R u65 Z130 65)⟩,⟨Z724,Z2391,(R Z4061 u91 91),Z724⟩,⟨(R u96 Z1223 96),(R u101 (R u85 Z2745 85) 101),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1818,Z3206,Z1818,Z1818⟩⟩,⟨⟨Z331,(R Z2221 u123 123),Z3879,Z331⟩,⟨(R u76 Z814 76),(R Z2456 u64 64),Z4120,(R u76 Z814 76)⟩,⟨(R u96 Z1540 96),Z2837,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u101 Z1895 101),Z3298,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z478,(R u76 Z2267 76),Z3959,Z478⟩,⟨Z944,(R Z2567 u58 58),(R Z4165 u124 124),Z944⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2910,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z1987 101),Z3473,(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2051,Z3658,(R u65 Z65 65)⟩,⟨Z622,Z2367,(R (R Z4047 u90 90) u124 124),Z622⟩,⟨(R u85 Z1166 85),Z2667,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1763,(R (R (R Z3078 u28 28) u58 58) u64 64),Z1763,Z1763⟩⟩,⟨⟨(R u76 Z176 76),Z2161,Z3827,(R u76 Z176 76)⟩,⟨Z775,Z2413,Z4082,Z775⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z2767,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨Z1843,Z3210,Z1843,Z1843⟩⟩,⟨⟨(R Z352 u69 69),Z2235,Z3906,(R Z352 u69 69)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2460 u64 64),(R Z4138 u124 124),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1565,Z2841,Z1565,Z1565⟩,⟨(R u101 Z1933 101),(R u96 Z3305 96),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u76 Z496 76),(R u101 Z2316 101),Z3979,(R u76 Z496 76)⟩,⟨(R Z1014 u28 28),Z2594,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u121 Z2933 121),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z1997 101),Z3515,(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2017,Z3566,(R u65 Z21 65)⟩,⟨(R u76 Z542 76),Z2342,Z3996,(R u76 Z542 76)⟩,⟨(R u85 Z1066 85),(R Z2646 u123 123),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1727,(R u121 Z2977 121),Z1727,Z1727⟩⟩,⟨⟨(R u1 Z104 1),Z2060,Z3710,(R u1 Z104 1)⟩,⟨(R Z670 u69 69),Z2373,(R Z4054 u91 91),(R Z670 u69 69)⟩,⟨Z1182,(R (R Z2695 u84 84) u124 124),Z1182,Z1182⟩,⟨Z1798,(R u121 Z3144 121),Z1798,Z1798⟩⟩,⟨⟨Z261,Z2168,Z3861,Z261⟩,⟨Z786,Z2425,Z4106,Z786⟩,⟨Z1500,Z2794,Z1500,Z1500⟩,⟨Z1869,(R Z3259 u123 123),Z1869,Z1869⟩⟩,⟨⟨Z405,(R u76 Z2253 76),Z3940,Z405⟩,⟨Z894,Z2486,(R Z4151 u124 124),Z894⟩,⟨(R u96 Z1589 96),Z2855,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u101 Z1939 101),Z3327,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2042,Z3574,(R u65 Z27 65)⟩,⟨Z556,Z2356,Z4016,Z556⟩,⟨(R u85 Z1112 85),Z2659,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1752,(R u59 (R u57 Z3001 57) 59),Z1752,Z1752⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z2100 121),Z3762,(R u65 Z126 65)⟩,⟨Z697,Z2379,(R Z4058 u91 91),Z697⟩,⟨(R u96 Z1216 96),(R u37 (R u21 Z2716 21) 37),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1808,(R (R (R Z3181 u58 58) u61 61) u64 64),Z1808,Z1808⟩⟩,⟨⟨Z286,(R Z2217 u123 123),Z3874,Z286⟩,⟨(R u96 Z806 96),Z2431,Z4112,(R u96 Z806 96)⟩,⟨(R u96 Z1529 96),Z2802,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u101 Z1891 101),Z3292,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u65 Z446 65),Z2260,Z3954,(R u65 Z446 65)⟩,⟨(R (R Z930 u84 84) u90 90),Z2541,(R Z4157 u124 124),(R (R Z930 u84 84) u90 90)⟩,⟨(R u96 Z1646 96),(R Z2885 u64 64),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u37 Z1972 37),Z3339,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2048,Z3651,(R u1 Z37 1)⟩,⟨(R u92 (R u76 Z611 76) 92),Z2362,(R (R Z4034 u90 90) u91 91),(R u92 (R u76 Z611 76) 92)⟩,⟨(R u85 Z1156 85),Z2664,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1758,(R u59 (R u57 Z3013 57) 59),Z1758,Z1758⟩⟩,⟨⟨Z141,(R (R Z2138 u41 41) u58 58),Z3780,Z141⟩,⟨Z731,Z2392,(R (R Z4062 u91 91) u124 124),Z731⟩,⟨(R u96 Z1228 96),(R u101 (R u85 Z2746 85) 101),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1822,Z3207,Z1822,Z1822⟩⟩,⟨⟨Z334,(R Z2222 u123 123),Z3896,Z334⟩,⟨(R u96 (R u76 Z815 76) 96),Z2457,(R Z4121 u124 124),(R u96 (R u76 Z815 76) 96)⟩,⟨(R u96 Z1541 96),Z2838,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u101 Z1898 101),(R u96 Z3299 96),(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨Z479,(R u101 Z2304 101),(R Z3965 u91 91),Z479⟩,⟨(R (R Z983 u84 84) u91 91),Z2588,(R Z4166 u124 124),(R (R Z983 u84 84) u91 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2911,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z1988 101),Z3509,(R u101 Z1988 101),(R u101 Z1988 101)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2052,Z3665,(R u65 Z68 65)⟩,⟨Z645,Z2369,(R Z4049 u90 90),Z645⟩,⟨(R u85 Z1167 85),Z2674,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1765,(R u121 Z3132 121),Z1765,Z1765⟩⟩,⟨⟨(R u76 Z178 76),Z2164,Z3829,(R u76 Z178 76)⟩,⟨Z776,Z2414,(R Z4097 u124 124),Z776⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z2768,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨Z1844,Z3211,Z1844,Z1844⟩⟩,⟨⟨Z379,Z2237,Z3907,Z379⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2461 u64 64),Z4141,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1570,Z2849,Z1570,Z1570⟩,⟨(R u101 Z1934 101),(R u96 Z3306 96),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u76 Z498 76),(R u101 Z2317 101),(R Z3984 u90 90),(R u76 Z498 76)⟩,⟨(R Z1015 u28 28),(R Z2641 u123 123),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R u121 Z2939 121),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 Z1998 101),Z3521,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2028,Z3568,(R u65 Z22 65)⟩,⟨(R u76 Z545 76),Z2345,Z4008,(R u76 Z545 76)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2647,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1749,(R u121 Z2978 121),Z1749,Z1749⟩⟩,⟨⟨(R u65 Z116 65),Z2061,Z3713,(R u65 Z116 65)⟩,⟨Z671,Z2374,(R Z4055 u91 91),Z671⟩,⟨Z1189,(R (R Z2697 u84 84) u124 124),Z1189,Z1189⟩,⟨Z1799,Z3158,Z1799,Z1799⟩⟩,⟨⟨Z262,Z2169,Z3862,Z262⟩,⟨Z792,Z2426,Z4107,Z792⟩,⟨Z1507,Z2795,Z1507,Z1507⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z3260 u123 123),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u65 Z434 65),Z2254,(R Z3945 u91 91),(R u65 Z434 65)⟩,⟨Z897,Z2487,Z4152,Z897⟩,⟨Z1595,Z2856,Z1595,Z1595⟩,⟨(R u101 Z1941 101),Z3328,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2043,Z3577,(R u65 Z31 65)⟩,⟨(R u76 Z593 76),Z2358,(R (R Z4018 u84 84) u91 91),(R u76 Z593 76)⟩,⟨Z1128,Z2660,Z1128,Z1128⟩,⟨Z1753,(R u59 (R u57 Z3002 57) 59),Z1753,Z1753⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z2102 121),Z3763,(R u65 Z128 65)⟩,⟨Z720,Z2382,(R Z4059 u91 91),Z720⟩,⟨(R u96 Z1217 96),(R u101 (R u85 Z2736 85) 101),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1811,(R (R Z3184 u58 58) u64 64),Z1811,Z1811⟩⟩,⟨⟨Z287,(R Z2219 u123 123),Z3875,Z287⟩,⟨(R u76 Z808 76),Z2432,Z4116,(R u76 Z808 76)⟩,⟨(R u96 Z1530 96),Z2806,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u101 Z1892 101),Z3293,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z459,(R u76 Z2262 76),Z3957,Z459⟩,⟨Z936,(R (R Z2563 u49 49) u58 58),(R Z4162 u124 124),Z936⟩,⟨(R u96 (R u92 Z1650 92) 96),Z2907,(R u96 (R u92 Z1650 92) 96),(R u96 (R u92 Z1650 92) 96)⟩,⟨(R u101 Z1985 101),Z3397,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2049,Z3653,(R u65 Z62 65)⟩,⟨(R u76 Z613 76),Z2365,(R Z4037 u90 90),(R u76 Z613 76)⟩,⟨(R u85 Z1157 85),Z2665,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1760,(R u59 (R u57 Z3014 57) 59),Z1760,Z1760⟩⟩,⟨⟨Z151,(R (R Z2140 u41 41) u58 58),Z3783,Z151⟩,⟨Z734,Z2409,(R Z4063 u91 91),Z734⟩,⟨(R (R Z1282 u90 90) u91 91),Z2753,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z1839,Z3208,Z1839,Z1839⟩⟩,⟨⟨Z335,Z2223,Z3897,Z335⟩,⟨(R u96 (R u76 Z820 76) 96),(R Z2458 u64 64),Z4126,(R u96 (R u76 Z820 76) 96)⟩,⟨(R u96 Z1542 96),Z2839,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R u96 Z3300 96),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R u76 Z486 76),(R u101 Z2310 101),Z3977,(R u76 Z486 76)⟩,⟨(R Z1011 u28 28),Z2589,Z4167,(R Z1011 u28 28)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u121 Z2931 121),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z1995 101),Z3512,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2053,Z3668,(R u65 Z70 65)⟩,⟨Z647,Z2370,(R Z4051 u91 91),Z647⟩,⟨(R u85 Z1168 85),Z2676,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1772,(R u121 Z3137 121),Z1772,Z1772⟩⟩,⟨⟨Z180,Z2165,Z3830,Z180⟩,⟨Z777,Z2416,(R Z4098 u124 124),Z777⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z2790,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z1865,Z3247,Z1865,Z1865⟩⟩,⟨⟨Z400,Z2240,Z3914,Z400⟩,⟨(R u85 (R u65 Z873 65) 85),Z2463,Z4144,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u96 Z1583 96),Z2850,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u101 Z1936 101),(R u96 Z3310 96),(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u76 Z500 76),Z2325,(R Z3985 u91 91),(R u76 Z500 76)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2642 u123 123),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1712,(R u121 Z2940 121),Z1712,Z1712⟩,⟨(R u101 Z2000 101),Z3524,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2570404 ok2570404)
