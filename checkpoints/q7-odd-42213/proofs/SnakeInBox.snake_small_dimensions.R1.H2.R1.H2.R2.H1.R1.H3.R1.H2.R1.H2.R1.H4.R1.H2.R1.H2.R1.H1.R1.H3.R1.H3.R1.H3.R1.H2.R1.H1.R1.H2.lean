import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s1885734 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1966192) (lf 57349) (lf 57349)) (lf 66524279136281) (lf 8255168603) (lf 2072701)) (node (node (lf 99516339658901) (lf 136354743648356) (lf 99516339658901) (lf 99516339658901)) (lf 46734412128261) (lf 6510338081) (lf 3522833)) (node (lf 85837127663781805736230924) (lf 15906480269) (lf 136904835899593) (lf 3195211)) (node (lf 1441928) (lf 9003002018649834291348) (lf 2023635) (lf 3416479))) (node (node (node (lf 4765048839) (lf 109963377180726) (lf 4765048839) (lf 4765048839)) (lf 68723839311925) (lf 105181121531399715726917660) (lf 8523735135)) (node (lf 30238650327059) (lf 56630687948871) (lf 107598678076773038304280644) (lf 3440925)) (node (lf 105014166282383) (lf 8781650092566125265038) (lf 131957302001868) (lf 3408215)) (node (lf 4228243471) (lf 53332287348821) (lf 16712114389) (lf 86871619387416))) (node (node (node (lf 25840603766799) (lf 136352327729216) (lf 25840603766799) (lf 25840603766799)) (lf 35738356211743) (lf 9298154428528259072156) (lf 8523817057)) (node (lf 31337759301641) (lf 99135754527527676485861384) (lf 108203214782563847118798918) (lf 3309867)) (node (lf 35736342700049) (lf 132505178579089) (lf 139654017630414) (lf 3309923)) (node (lf 31339638579221) (lf 66526963769417) (lf 7986798679) (lf 1277980))) (node (node (node (lf 1220629) (lf 138552693194836) (lf 1220629) (lf 1220629)) (lf 35738356260897) (lf 123710025162911) (lf 3187075)) (node (lf 972865490711117960) (lf 1695949) (lf 66528037642341) (lf 3277119)) (node (lf 123705863938193) (lf 51132995510293) (lf 958547) (lf 3457393)) (node (lf 34638307680295) (lf 136903762026697) (lf 1121531563521933528) (lf 109961766567966)))) (node (node (node (node (lf 1409359877) (lf 100067638165556) (lf 1409359877) (lf 1409359877)) (lf 66524816023577) (lf 16846151899) (lf 8389500989)) (node (node (lf 98966516727957) (lf 136354877866086) (lf 98966516727957) (lf 98966516727957)) (lf 125907840344261) (lf 8302034753247350751392) (lf 3195157)) (node (lf 121506572230805) (lf 7449747535) (lf 16712081641) (lf 3342667)) (node (lf 15570698376) (lf 103366625961301253300994070) (lf 8389599349) (lf 3383707))) (node (node (node (lf 40133315338245) (lf 126456051843126) (lf 40133315338245) (lf 40133315338245)) (lf 68723570810909) (lf 139103053766869) (lf 115457101795695841518534718)) (node (lf 47832447049751) (lf 127008023060679) (lf 130307766132933) (lf 3326241)) (node (lf 8191210140627843104918) (lf 44535388905489) (lf 69826572574823) (lf 3178845)) (node (lf 35737416622097) (lf 53332287348809) (lf 16980549813) (lf 105563317338136))) (node (node (node (lf 1187857) (lf 117661166649416) (lf 1187857) (lf 1187857)) (lf 69823216705591) (lf 69825498701911) (lf 8523620417)) (node (lf 84628054252200188107210760) (lf 119310502125705) (lf 1108016365787996358) (lf 3391797)) (node (lf 88521357631641) (lf 8855378520966094717072) (lf 7584194641) (lf 3424613)) (node (lf 93089501971846011145191444) (lf 119311441764553) (lf 16712130791) (lf 109961632350236))) (node (node (node (lf 46732801122323) (lf 131955757547606) (lf 46732801122323) (lf 46732801122323)) (lf 106115624304816) (lf 122610245099679) (lf 3260675)) (node (lf 10404369013426366930962) (lf 1679437) (lf 132506789404901) (lf 3547567)) (node (lf 123708011454609) (lf 102762974708232082422267924) (lf 974899) (lf 3252619)) (node (lf 93696104703966975552176150) (lf 123709622395033) (lf 136905708339416) (lf 131951999451166)))) (node (node (node (node (lf 2483200005) (lf 123157382692916) (lf 2483200005) (lf 2483200005)) (lf 4228341787) (lf 68725718605909) (lf 1139548161054703836)) (node (node (lf 1237015) (lf 139654083887216) (lf 1237015) (lf 1237015)) (lf 125358017413317) (lf 1013430876934635680) (lf 3408153)) (node (lf 52231030448159) (lf 14027448519) (lf 68727060930661) (lf 3342673)) (node (lf 4094042157) (lf 135804653068487) (lf 8389566565) (lf 109960827043856))) (node (node (node (lf 9740205138888510980100) (lf 139650191573046) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 139101174472885) (lf 139103322218709) (lf 1148555359906676926)) (node (lf 100615985504407) (lf 126458200129735) (lf 134155989721284) (lf 3162407)) (node (lf 18144022470673) (lf 101553901350691461298487312) (lf 13503521126143398363182) (lf 3211615)) (node (lf 16174686353) (lf 48934106505241) (lf 2023543) (lf 123155503644696))) (node (node (node (lf 82209907356971112272592904) (lf 131954818023496) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 96114251527134608856825886) (lf 69825364418639) (lf 8389533793)) (node (lf 119307817394327) (lf 8560226109437932765320) (lf 135255904018630) (lf 3359031)) (node (lf 106113677910169) (lf 5704933395) (lf 132507057856721) (lf 3408231)) (node (lf 93091568025198314593222676) (lf 136904298930391) (lf 17114783959) (lf 126454307012636))) (node (node (node (lf 29138736029701) (lf 125359358771296) (lf 29138736029701) (lf 29138736029701)) (lf 106115489988768) (lf 140202699579551) (lf 3416479)) (node (lf 14631010459) (lf 7315628109) (lf 132506789404873) (lf 3211591)) (node (lf 1315079681447600132) (lf 121510599237781) (lf 811091) (lf 3473785)) (node (lf 16510337207) (lf 8265118743802991411352) (lf 8389615707) (lf 1490998)))) (node (node (node (node (lf 2617319431) (lf 136351522422836) (lf 2617319431) (lf 2617319431)) (lf 33539064504349) (lf 53332555767837) (lf 1139544861982818492)) (node (lf 30238650343447) (lf 47834058006599) (lf 57731139264549) (lf 3162395)) (node (lf 86441664369572614550798358) (lf 16040714439) (lf 139104396091621) (lf 3473749)) (node (lf 7315365933) (lf 9076770979996205891734) (lf 7852564533) (lf 131951059927056))) (node (node (node (lf 13490135177) (lf 123158187999296) (lf 13490135177) (lf 13490135177)) (lf 138551351550108) (lf 139103322218653) (lf 8523849841)) (node (lf 100066162573463) (lf 99135754527527676485877828) (lf 57731273252903) (lf 3309863)) (node (lf 53328528793625) (lf 132506252353743) (lf 140203907735759) (lf 3318163)) (node (lf 3557187603) (lf 53332287332377) (lf 8121147447) (lf 136349643374616))) (node (node (node (lf 1543675923) (lf 117661971955796) (lf 1543675923) (lf 1543675923)) (lf 140200551833759) (lf 123710025195735) (lf 8121098305)) (node (lf 7969714099905612644488) (lf 647245) (lf 57731273498697) (lf 3522871)) (node (lf 88521223381137) (lf 14698586323) (lf 1085498367650955440) (lf 3342701)) (node (lf 16376045716) (lf 136903762043033) (lf 16577650871) (lf 1294366))) (node (node (node (lf 46732801187861) (lf 138553498501216) (lf 46732801187861) (lf 46732801187861)) (lf 55531042054213) (lf 1843297) (lf 3211529)) (node (lf 51131384569869) (lf 15906513101) (lf 15638257865) (lf 3408201)) (node (lf 1324087980348203014) (lf 8117540287063797563540) (lf 2023669) (lf 3219847)) (node (lf 31339772813337) (lf 6376104027) (lf 17114833147) (lf 1753174))))) (node (node (node (node (node (lf 155655) (lf 2031736) (lf 155655) (lf 155655)) (lf 35737953542169) (lf 14967087323) (lf 68727732019293)) (node (node (lf 117108525703317) (lf 138553766936676) (lf 117108525703317) (lf 117108525703317)) (lf 55531042021381) (lf 6510321745) (lf 3391763)) (node (lf 88521223397525) (lf 1695823) (lf 16712016101) (lf 3244363)) (node (lf 1900720) (lf 1761367) (lf 2056403) (lf 3441021))) (node (node (node (lf 1122313) (lf 117659958689846) (lf 1122313) (lf 1122313)) (lf 35738221912093) (lf 123709890978005) (lf 8523604031)) (node (lf 47832446984211) (lf 56630687883271) (lf 107598678076773038304280612) (lf 3522845)) (node (lf 122608365592731) (lf 1712209) (lf 138554573168844) (lf 3473751)) (node (lf 7449600047) (lf 48934106603593) (lf 16712114357) (lf 1245208))) (node (node (node (lf 43432789811215) (lf 138551351017536) (lf 43432789811215) (lf 43432789811215)) (lf 69823350956087) (lf 1826911) (lf 8523817025)) (node (lf 84628054144109948558278664) (lf 114912455614661) (lf 108203214782563847118798886) (lf 3326251)) (node (lf 53330676293657) (lf 132506252353737) (lf 1974385) (lf 3342691)) (node (lf 29140480991253) (lf 66526963769369) (lf 7986798647) (lf 98966515908636))) (node (node (node (lf 15944596496403) (lf 139652204838996) (lf 15944596496403) (lf 15944596496403)) (lf 35738221944865) (lf 140202833862863) (lf 3195139)) (node (lf 32437673631771) (lf 1794253) (lf 62129454227529) (lf 3350935)) (node (lf 123708011454621) (lf 102762974726248130400632900) (lf 958515) (lf 3482023)) (node (lf 93694038668630720082395158) (lf 119311307448473) (lf 136905708437736) (lf 123155906297886)))) (node (node (node (node (lf 2483101701) (lf 105565196386356) (lf 2483101701) (lf 2483101701)) (lf 4228358203) (lf 9224371956933029675162) (lf 8389369917)) (node (node (lf 116558702772373) (lf 138553901154406) (lf 116558702772373) (lf 116558702772373)) (lf 125908377215173) (lf 1013431976714764448) (lf 3277077)) (node (lf 8117288054694580748428) (lf 6375989319) (lf 16175145161) (lf 3457357)) (node (lf 385069) (lf 103367511432038939215151126) (lf 8121131109) (lf 3506559))) (node (node (node (lf 40133852209157) (lf 131953610063926) (lf 40133852209157) (lf 40133852209157)) (lf 95507501207548606221221916) (lf 121510733455517) (lf 1148555360443678942)) (node (lf 47832446984199) (lf 127008023109831) (lf 1099008067021611204) (lf 3178789)) (node (lf 8191210140627843072142) (lf 62128917192777) (lf 62129856897103) (lf 3244381)) (node (lf 35737416605713) (lf 66526963769431) (lf 16443547861) (lf 109961363914776))) (node (node (node (lf 44531361898505) (lf 123158724870216) (lf 44531361898505) (lf 44531361898505)) (lf 34638307647519) (lf 53332690001951) (lf 8389599345)) (node (lf 84628054252200188107194376) (lf 128106595147913) (lf 135255904026855) (lf 3424565)) (node (lf 106113677910173) (lf 1728595) (lf 111225344864161882050265136) (lf 3457381)) (node (lf 93091568025198314593337380) (lf 136903762043093) (lf 16712130775) (lf 117658213859356))) (node (node (node (lf 15944596496389) (lf 136353804124246) (lf 15944596496389) (lf 15944596496389)) (lf 106115624304800) (lf 140202699612319) (lf 3293443)) (node (lf 10404369013426501148690) (lf 6241787981) (lf 136904835916005) (lf 3178821)) (node (lf 7084274890716363292816) (lf 102762974726246480931749908) (lf 1007715) (lf 3375481)) (node (lf 93696104730989123407757334) (lf 136904298930329) (lf 136905574121688) (lf 138549069316126)))) (node (node (node (node (lf 4630683653) (lf 125356405981236) (lf 4630683653) (lf 4630683653)) (lf 8254906427) (lf 51133398294557) (lf 1139548161054703804)) (node (node (lf 17044108140563) (lf 138555109113976) (lf 17044108140563) (lf 17044108140563)) (lf 125358554284229) (lf 6913040483) (lf 3473689)) (node (lf 52228882915351) (lf 14966989007) (lf 68726792429645) (lf 3375445)) (node (lf 4094009381) (lf 9076798002144061571270) (lf 8389566549) (lf 116557896908816))) (node (node (node (lf 9740205143286557491204) (lf 109964048269376) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 139101174472861) (lf 123709890928797) (lf 1148553160883421374)) (node (lf 118208171548823) (lf 1646665) (lf 134156258156740) (lf 3211559)) (node (lf 35736342749213) (lf 101553901350691461298454544) (lf 13503584177088541343790) (lf 3244383)) (node (lf 132504104607889) (lf 66526426882073) (lf 8523817079) (lf 125354526933016))) (node (node (node (lf 82209907429028706310520840) (lf 136352864600136) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 106115691372703) (lf 52232641437727) (lf 8389533761)) (node (lf 119307817394325) (lf 8560262138234951729288) (lf 1908841) (lf 3408183)) (node (lf 123705863954585) (lf 6107619411) (lf 132507057660081) (lf 3457383)) (node (lf 12617949332) (lf 123709622509721) (lf 17114783927) (lf 131951865233436))) (node (node (node (lf 46730922074117) (lf 126458870415456) (lf 46730922074117) (lf 46730922074117)) (lf 1613893) (lf 140202699514015) (lf 3547567)) (node (lf 1286173) (lf 100344827939109294114897932) (lf 16175145191) (lf 3227975)) (node (lf 1315106069726666756) (lf 134705007206597) (lf 811059) (lf 3506553)) (node (lf 135252682399894) (lf 9150593986187843240088) (lf 8389615675) (lf 1572928)))) (node (node (node (node (lf 4764803079) (lf 138550545711156) (lf 4764803079) (lf 4764803079)) (lf 68723570860085) (lf 68725718556749) (lf 2089087)) (node (lf 47830836387863) (lf 56630151028807) (lf 55531981545509) (lf 3195163)) (node (lf 86441664369572614550765582) (lf 13893165199) (lf 132507057823949) (lf 3490133)) (node (lf 4228243495) (lf 9076798002144061472918) (lf 7852433461) (lf 138548129792016))) (node (node (node (lf 9887797121270329483268) (lf 125357211287616) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1564735) (lf 139103053717709) (lf 8523849825)) (node (lf 117658348617879) (lf 99135164195684672269221896) (lf 61029808365607) (lf 3162411)) (node (lf 18143888220177) (lf 123709085556937) (lf 140203773452495) (lf 3342687)) (node (lf 3959873587) (lf 66526426865737) (lf 8523800679) (lf 138548666662936))) (node (node (node (lf 3422724115) (lf 125358553464916) (lf 3422724115) (lf 3422724115)) (lf 105565935550622) (lf 140202833862875) (lf 8120967233)) (node (lf 972865490711134356) (lf 745549) (lf 66528037642343) (lf 3178813)) (node (lf 106113677893785) (lf 14698602707) (lf 1085497268139327664) (lf 3211631)) (node (lf 134153036538004) (lf 123709622493385) (lf 2039929) (lf 98966650126366))) (node (node (node (lf 46732801122309) (lf 139653010145376) (lf 46732801122309) (lf 46732801122309)) (lf 46734143692805) (lf 6510338141) (lf 3227913)) (node (lf 85835946946058649289785356) (lf 14832738501) (lf 136905372803301) (lf 3457353)) (node (lf 1324114368627269638) (lf 9003002018649834406036) (lf 2056437) (lf 3309947)) (node (lf 66524279136309) (lf 8255152219) (lf 16980599003) (lf 1835104))))) (node (node (node (node (node (lf 141838207991812) (lf 2064508) (lf 141838207991812) (lf 141838207991812)) (lf 66524816023605) (lf 14832853203) (lf 68727731888189)) (node (node (lf 117110136316053) (lf 139653278580836) (lf 117110136316053) (lf 117110136316053)) (lf 11953940561512800755716) (lf 123709890961569) (lf 3490067)) (node (lf 103914654638235) (lf 5436465223) (lf 15638241481) (lf 3260747)) (node (lf 1900680) (lf 52232641372183) (lf 137455464251602) (lf 3473789))) (node (node (node (lf 40133315338247) (lf 123157516910646) (lf 40133315338247) (lf 40133315338247)) (lf 33538661785629) (lf 139103322218715) (lf 69827243532351)) (node (lf 30238650327047) (lf 12027736546106405347334) (lf 107598678058756990325784612) (lf 3490079)) (node (lf 7010483411371519295630) (lf 53331750412361) (lf 138554371768524) (lf 3490135)) (node (lf 91277957943850287122137102) (lf 66526426882133) (lf 16980549861) (lf 98966247473176))) (node (node (node (lf 13825605775) (lf 139650862661696) (lf 13825605775) (lf 13825605775)) (lf 35738356146207) (lf 53332690034775) (lf 8523751521)) (node (lf 84628054252200188107210772) (lf 110514274869385) (lf 108203214755541699262988326) (lf 3522863)) (node (lf 87046201075363972919820304) (lf 123709085524113) (lf 7584211053) (lf 3375461)) (node (lf 33538930286629) (lf 66526426767385) (lf 7986667575) (lf 100066027552796))) (node (node (node (lf 46730922074131) (lf 125358687682646) (lf 46730922074131) (lf 46730922074131)) (lf 96716463925156082222497824) (lf 140202833862815) (lf 3227907)) (node (lf 50029859676187) (lf 1794255) (lf 66527500738633) (lf 3375425)) (node (lf 123705863905425) (lf 102762089264516544363790356) (lf 974947) (lf 3359091)) (node (lf 93696104730989123407855654) (lf 136903762026649) (lf 136905708437720) (lf 125354929586206)))) (node (node (node (node (lf 4630585349) (lf 109963242962996) (lf 4630585349) (lf 4630585349)) (lf 4094124083) (lf 1810525) (lf 68726792364093)) (node (node (lf 116560313385109) (lf 139653412798566) (lf 116560313385109) (lf 116560313385109)) (lf 125908377247941) (lf 1013431976714698912) (lf 3277079)) (node (lf 8117414157133615890572) (lf 7449862223) (lf 16712016073) (lf 3178833)) (node (lf 483375) (lf 103367511405016791359471638) (lf 8121131093) (lf 1179664))) (node (node (node (lf 40133852274697) (lf 136351656640566) (lf 40133852274697) (lf 40133852274697)) (lf 95509714830349899919622172) (lf 139103053766813) (lf 1148555360443678910)) (node (lf 84022336846697872777953286) (lf 117661570236615) (lf 134156258181349) (lf 3227941)) (node (lf 1318945) (lf 53331750363153) (lf 62129856897071) (lf 3277149)) (node (lf 12953460881) (lf 53332287348761) (lf 16443547829) (lf 116558433779736))) (node (node (node (lf 26939175837705) (lf 125357748158536) (lf 26939175837705) (lf 26939175837705)) (lf 69823216672815) (lf 69825364451415) (lf 8389599329)) (node (lf 88520954929301) (lf 119311039013061) (lf 130857454854342) (lf 3506485)) (node (lf 123705863954589) (lf 5839167571) (lf 132507192107241) (lf 3506533)) (node (lf 93091568025198314593337364) (lf 119311441764505) (lf 16712130743) (lf 123155772080156))) (node (node (node (lf 29139004497941) (lf 138552827412566) (lf 29139004497941) (lf 29139004497941)) (lf 869299194305052832) (lf 140202699579599) (lf 3326211)) (node (lf 120407194837147) (lf 7315529805) (lf 15638257893) (lf 3227973)) (node (lf 55528894341157) (lf 102762974726248130400518164) (lf 1007699) (lf 3408249)) (node (lf 93696104730988573316399126) (lf 136903761928345) (lf 2056315) (lf 139648580960286)))) (node (node (node (node (lf 4630814725) (lf 126455917625396) (lf 4630814725) (lf 4630814725)) (lf 1548349) (lf 53332555767885) (lf 1139548161054572732)) (node (node (lf 30238247673875) (lf 139654620758136) (lf 30238247673875) (lf 30238247673875)) (lf 125358554316997) (lf 194620404039779) (lf 3490073)) (node (lf 52231030431767) (lf 16040730831) (lf 68726792429613) (lf 3391829)) (node (lf 3020201997) (lf 8191327264458147414166) (lf 8389566517) (lf 117657408552976))) (node (node (node (lf 10268844169) (lf 116561118134336) (lf 10268844169) (lf 10268844169)) (lf 139100905971869) (lf 139103322218701) (lf 9408965512754617893054)) (node (lf 118209782161559) (lf 40136939708425) (lf 1892455) (lf 3227943)) (node (lf 18144022437905) (lf 123709085573321) (lf 140203907735783) (lf 3277151)) (node (lf 3691421747) (lf 53332287332425) (lf 8121147495) (lf 126454038577176))) (node (node (node (lf 7674638256168252850312) (lf 138551887888456) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 140200686117047) (lf 69825364418591) (lf 8389402689)) (node (lf 119307280490633) (lf 8560262142083443769480) (lf 62129454243941) (lf 3473719)) (node (lf 123705863954577) (lf 5839151123) (lf 1085498367919587536) (lf 3506535)) (node (lf 16376103093) (lf 136903762043081) (lf 16577781975) (lf 138548935098396))) (node (node (node (lf 46732801155093) (lf 131956428636256) (lf 46732801155093) (lf 46732801155093)) (lf 46734412161093) (lf 8265145767599913156766) (lf 3383707)) (node (lf 51131384569883) (lf 14027432133) (lf 136904835915977) (lf 3342663)) (node (lf 56628540203047) (lf 121510330671253) (lf 679987) (lf 3539321)) (node (lf 16510279830) (lf 9150562459341049888920) (lf 8523833435) (lf 1638472)))) (node (node (node (node (lf 2617434119) (lf 139650057355316) (lf 2617434119) (lf 2617434119)) (lf 35738221977645) (lf 51132995575837) (lf 8523833439)) (node (lf 47830433718279) (lf 56630687899719) (lf 57731139018789) (lf 3244315)) (node (lf 88521357615255) (lf 16040845519) (lf 139104396091597) (lf 3539285)) (node (lf 3154436111) (lf 9076798001593970114710) (lf 16980582645) (lf 139647641436176))) (node (node (node (lf 112710479126669) (lf 126456722931776) (lf 112710479126669) (lf 112710479126669)) (lf 35738356244535) (lf 139103053717661) (lf 8523849793)) (node (lf 117659959279767) (lf 99135754527523827993837576) (lf 56631493189671) (lf 3244331)) (node (lf 35736342732825) (lf 132505178579145) (lf 131957436235982) (lf 3514795)) (node (lf 3691405331) (lf 48933972287513) (lf 8523800663) (lf 139648178307096))) (node (node (node (lf 5570207763) (lf 131955623329876) (lf 5570207763) (lf 5570207763)) (lf 139650863194294) (lf 123710025162959) (lf 7584096321)) (node (lf 972861642219094152) (lf 745551) (lf 62129454243913) (lf 3277117)) (node (lf 123705863938201) (lf 119861130461395) (lf 974965) (lf 3285391)) (node (lf 134153036538004) (lf 136904298930389) (lf 8121032761) (lf 100066161770526))) (node (node (node (lf 83417800140907063963435012) (lf 126459138850916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 55530236715013) (lf 53332690051105) (lf 3326217)) (node (lf 85837127663781805736280084) (lf 15906480325) (lf 132506789388489) (lf 3490121)) (node (lf 1324114369164140550) (lf 9002984002601856041108) (lf 2007251) (lf 3342715)) (node (lf 35737953558553) (lf 6241869851) (lf 17114816731) (lf 1867876))))) (node (node (node (node (node (lf 872488965) (lf 2080894) (lf 872488965) (lf 872488965)) (lf 66524279119897) (lf 16846135515) (lf 8389501021)) (node (node (lf 117110136348821) (lf 131956831289446) (lf 117110136348821) (lf 117110136348821)) (lf 117111747322053) (lf 1013431976714764496) (lf 3178773)) (node (lf 103914386186389) (lf 6376005711) (lf 136905372803273) (lf 3293515)) (node (lf 15570698376) (lf 103367511432038939215151174) (lf 2007157) (lf 3359103))) (node (node (node (lf 40133852209159) (lf 125356540198966) (lf 40133852209159) (lf 40133852209159)) (lf 68723570810925) (lf 123709890977949) (lf 69826438225983)) (node (lf 47830836371463) (lf 118211393167559) (lf 107598678076773038304034852) (lf 3522847)) (node (lf 8191075032088930599054) (lf 53331750395977) (lf 1957999) (lf 3539287)) (node (lf 1450033) (lf 48934106603545) (lf 16980549845) (lf 100065759117336))) (node (node (node (lf 13825720463) (lf 116561655005256) (lf 13825720463) (lf 13825720463)) (lf 34638576148511) (lf 53332690001999) (lf 8523751489)) (node (lf 84628054252196339615170568) (lf 128107132035271) (lf 108203214782563847118569510) (lf 3375413)) (node (lf 87046201075363972785569808) (lf 132506252353681) (lf 62129856946257) (lf 3391845)) (node (lf 31339638464533) (lf 123709622509781) (lf 17114800375) (lf 105563585773596))) (node (node (node (lf 46731190509587) (lf 126458199326806) (lf 46731190509587) (lf 46731190509587)) (lf 106115691323553) (lf 140202699612375) (lf 3252619)) (node (lf 10404369013426501156891) (lf 14631420108) (lf 66528037642313) (lf 3522881)) (node (lf 123708011454617) (lf 102762974726248130400632852) (lf 974931) (lf 3391859)) (node (lf 93696104730989123407855638) (lf 136904298930377) (lf 1121531563521933528) (lf 126454441230366)))) (node (node (node (node (lf 4630618117) (lf 117659824472116) (lf 4630618117) (lf 4630618117)) (lf 8254890043) (lf 53332555817045) (lf 114852565098911132447113276)) (node (node (lf 116560313417877) (lf 138554572243056) (lf 116560313417877) (lf 116560313417877)) (lf 116561924391109) (lf 1013431976446263456) (lf 3375385)) (node (lf 1302559) (lf 6375989263) (lf 1941613) (lf 3260753)) (node (lf 163831125229612) (lf 103367511432038939215052822) (lf 8121131061) (lf 100065222246416))) (node (node (node (lf 9739988966106397196292) (lf 138550679928886) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 106115557138589) (lf 123709890928845) (lf 1148555360443547838)) (node (lf 84023517438318590189256710) (lf 126457663258823) (lf 129757943210180) (lf 3309861)) (node (lf 18144022470681) (lf 62127843385361) (lf 69826438291535) (lf 3342685)) (node (lf 16174817457) (lf 66526426882121) (lf 16443416757) (lf 117657945423896))) (node (node (node (lf 44532435656713) (lf 126457259802696) (lf 44532435656713) (lf 44532435656713)) (lf 69823216672799) (lf 52232909938719) (lf 8389599297)) (node (lf 119307280507029) (lf 8560262142083443769540) (lf 135255501365446) (lf 3522869)) (node (lf 88521357598865) (lf 6107603027) (lf 132507192107217) (lf 3359079)) (node (lf 93091568007182266614972436) (lf 123709622509769) (lf 17114783975) (lf 125354795368476))) (node (node (node (lf 46731190542357) (lf 139652339056726) (lf 46731190542357) (lf 46731190542357)) (lf 106115624206496) (lf 122609976598687) (lf 3350935)) (node (lf 10604478619) (lf 6241755205) (lf 136905372803303) (lf 3260741)) (node (lf 55528894275589) (lf 121510599237829) (lf 1007667) (lf 3449251)) (node (lf 12752183446) (lf 9150593986187843240136) (lf 8523849851) (lf 1474612)))) (node (node (node (node (lf 1006706695) (lf 131953475846196) (lf 1006706695) (lf 1006706695)) (lf 35738222026805) (lf 68725987057749) (lf 1139548160517701820)) (node (node (lf 47830433718291) (lf 139654889193596) (lf 47830433718291) (lf 47830433718291)) (lf 1630279) (lf 1876069) (lf 3522841)) (node (lf 86441664234464075638292494) (lf 14966972615) (lf 13429788193594314162220) (lf 3424597)) (node (lf 7315234853) (lf 9076798002144061571222) (lf 7852564565) (lf 125353990062096))) (node (node (node (lf 110511187435657) (lf 117660629778496) (lf 110511187435657) (lf 110511187435657)) (lf 105565801316508) (lf 123709890863261) (lf 8523849849)) (node (lf 118209782210711) (lf 57729259986953) (lf 57731273482311) (lf 3260711)) (node (lf 35736342749209) (lf 132505178595529) (lf 132507192058063) (lf 3293535)) (node (lf 3959857203) (lf 66526963769429) (lf 8121147479) (lf 131951596797976))) (node (node (node (lf 7674638256168252833928) (lf 139651399532616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 140200686117023) (lf 105785658228184424664121374) (lf 8121098337)) (node (lf 720660063086346376) (lf 8560262142083443753096) (lf 66527500755045) (lf 3506487)) (node (lf 123708011454623) (lf 14430150867) (lf 1085498367919390896) (lf 3309933)) (node (lf 134153036538004) (lf 119311441666201) (lf 16577781943) (lf 139648446742556))) (node (node (node (lf 46731190509573) (lf 136354475212896) (lf 46731190509573) (lf 46731190509573)) (lf 55530505183301) (lf 9371950412022486253726) (lf 3178761)) (node (lf 51131384602653) (lf 14832771277) (lf 16712016103) (lf 3375433)) (node (lf 56628540137479) (lf 9003002018649834406084) (lf 111830139851395718072385586) (lf 3187075)) (node (lf 35737953558581) (lf 1794139) (lf 13946306041455445753914) (lf 1736788)))) (node (node (node (node (lf 4764917767) (lf 105565330604086) (lf 4764917767) (lf 4764917767)) (lf 35738221977629) (lf 68725718556701) (lf 8523833407)) (node (lf 47832447000599) (lf 47833655336967) (lf 59930162274341) (lf 3326235)) (node (lf 105014166282395) (lf 16040714383) (lf 139104127590605) (lf 3359063)) (node (lf 7449468967) (lf 1777753) (lf 16712114405) (lf 85772107743256))) (node (node (node (lf 13691388045) (lf 131954281152576) (lf 13691388045) (lf 13691388045)) (lf 35738356211759) (lf 139103053652125) (lf 8523817073)) (node (lf 1253401) (lf 99135754527527676485877768) (lf 61029808136231) (lf 3260715)) (node (lf 53328528777241) (lf 132506252353741) (lf 139654084813006) (lf 3162467)) (node (lf 1482805) (lf 66526426865689) (lf 8523800631) (lf 86871887822876))) (node (node (node (lf 82814444134824463330082835) (lf 136353669906516) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1581121) (lf 140202833862871) (lf 3162371)) (node (lf 972865490711134344) (lf 181425459019852) (lf 66527500755017) (lf 3326269)) (node (lf 106113677893777) (lf 1744981) (lf 958563) (lf 3342703)) (node (lf 1499191) (lf 123709622493337) (lf 113643491687329514818043960) (lf 105563719991326))) (node (node (node (lf 83418980840616371454885892) (lf 131956697071716) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 55531042086981) (lf 6510338129) (lf 3244301)) (node (lf 85837127663780156267462668) (lf 15906611405) (lf 16175145189) (lf 3162443)) (node (lf 15637815433) (lf 9003002017000365523092) (lf 2056439) (lf 3391869)) (node (lf 66524816023607) (lf 6376087635) (lf 139654890217690) (lf 1884262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226614e83a9070d 0x226e1508447070d 0x1d1a44ec34d0715 0x159c1c447478f02) (w 0x19d438f8389871e 0x185a1c7c0c90d1e 0x73230bc6190af6 0x6d42cd861980ea)) (q (w 0x228611781d6913f 0x228e2e8846d0725 0x1bdc452c7890e3d 0x1b463c486d0914f) (w 0x3140f388a98d1e 0x1dfa455c075036a 0x1aac0b9477f8f02 0x1432f8661115b))) (q (q (w 0x27c1d380c4915f 0x18c42e9825a9163 0x160c31548b38c56 0x146414848b58b02) (w 0x169c2fd861106ee 0x40c07748b786b2 0x22e6452868e8207 0x22ee2b485750715)) (q (w 0xde61c0857d06f1 0xe0605481b503cd 0x169c45ec5f90c21 0xd341d18366917f) (w 0x230e2e883969183 0x1e243c348c58166 0xe8c054838c8f0f 0xe6a463c34d0b8a)))) (q (q (q (w 0xa9c1cac3950b02 0x15e40eb439b88ba 0x1ade3ae86b69193 0x184245ec59d1179) (w 0x55c3f548cb8afe 0x37a466c8791086 0x8c442248cf82a6 0x234e24984c091a3)) (q (w 0x23561f683eb1095 0x235443b83e910a5 0x1eac1f387b090a7 0x18523dcc8530f72) (w 0x2141bd48d78bf2 0x14342ce85ea91b3 0x206640c880d1036 0x236e38f87890e25))) (q (q (w 0x17a62f585790bd1 0x17ae0b381510fc5 0x8c446ec5a911ad 0x238646d836891bf) (w 0xd342c683a5070e 0x19d43b2857691c7 0x1d962d085e08ceb 0x1b2a472c50d0bd1)) (q (w 0x239443b46cb8ede 0x1d8c39148779096 0x1b4436348e78ea6 0x23ae12c81ee91d3) (w 0x20ea476c7810e29 0x73a420c8410a06 0x17640f948ef83f6 0x2114475881e91e3))))) (q (q (q (q (w 0x23d62ce85e491e7 0xe5a47bc76f0e2d 0xa1c1bb48f988c2 0x20cc1f4883891f7) (w 0x23fe2fc861291fb 0x238a46cc5af11b1 0x1de434d48e38b6e 0x4960a481248d37)) (q (w 0x792480c5070bd1 0x9c20cec1a1033a 0xd0c24841a1835e 0x1f241f487cc9207) (w 0x23be0da88ee920b 0x7260e885630391 0x7462e385cb10dd 0x217a483c5cd0bcd))) (q (q (w 0x1c1a484c59d0b4e 0x63c16f86c10e72 0x24362e585e49217 0x179a487c5cd0bc9) (w 0x6bc13449118a1a 0x244e118861484d3 0x15841b649158b52 0x95c137436586ca)) (q (w 0x19bc361436d82a2 0x15f41cc46c3831e 0x1b243c0876c922f 0x246e1ab837a9233) (w 0x4aa48ec5d303e5 0x16a430a491f84ae 0x11c44624921846a 0x248e3c086c8918b)))) (q (q (q (w 0x249621f851d0c2d 0x1c6c493c73d0d99 0x7dc1b481cf1253 0x1c62495c59b036a) (w 0xda4496c74b0ec6 0x8d40eb492f894a 0x1c6e39e871a9263 0x202a499c5c70bc5)) (q (w 0x1f8a49ac81102ce 0x185a0a4c15d0292 0x23b43b649378a1e 0x1d3a49dc3691273) (w 0x17ec205474f8f12 0x6142858800927b 0x250621a8486927f 0xda24a1c5d303e9))) (q (q (w 0x1b040c749458aea 0x251e2e385e48d83 0x15524a4c4391241 0xbec173494b85fa) (w 0x123c24883170806 0x25360d7826e8807 0x247e0ab8465123d 0x1b4a4a7c57f0c29)) (q (w 0x6d436481e70ce2 0x16e42c788ef03f6 0x1fe405987d88ce3 0x1fc42ec81f492a3) (w 0x25562d4893092a7 0x9c24abc3ab0711 0x1e0a4acc15b0466 0x1dbc3c146cb8d96)))))) (q (q (q (q (q (w 0xde01b80d892b7 0x17824aec28b0961 0x17e4315495f87c2 0x258e3b4866492c3) (w 0x1c0a4b2c0050d7a 0x258e16f800512c6 0xe1a4b3c7690e05 0x25ae2de89698892)) (q (w 0x25b638a87810df1 0x10b4205496f8572 0x6d40f2442d81da 0x25ce2df81f712e3) (w 0x1c92336c66f0cd9 0x25d636b866f8e7a 0x16124b9c24312e5 0x1e41b349778bf6))) (q (q (w 0x178a4bcc59b0832 0x16742f1497b8b92 0x20ec13c883292fb 0x26062cf85e092ff) (w 0x20fa4c1c5c5070d 0x144441549858ca2 0xd344c14987904e 0x26261a683669307)) (q (w 0x262e2d083cb0bc1 0x7e41c0c5c50701 0x263e2928554931b 0x22424c8c73d0df9) (w 0x19cc34b49938c76 0xd8a4cac0cb0d2f 0x1bc3e1499784f2 0x266e2d185e29333)))) (q (q (q (w 0x9aa3c1c8f70f05 0x199400248f78296 0x194444846658cce 0x12ae2cf84aa8ccf) (w 0xaee1b2896d0575 0x16f41b388db12d1 0x15d41b34969869a 0xc8c2aa499d839e)) (q (w 0x203413c8812933f 0x209c13c88209343 0x1b6633986d89347 0x1d40fc81b5039d) (w 0x19ce33986ce934b 0x1b3e141827b1099 0x63a4b2c965031d 0x1c0c16f46bd8d7a))) (q (q (w 0x1d863b187608e07 0x269e13c84e30571 0x22424d4c59f0bc5 0x1e0434849ab8cba) (w 0x1d1c37c46c98d92 0x80c0fe8808935b 0x207c0fc880a935f 0x1d40e749af935e)) (q (w 0x8d43e949b18b36 0x1bee3b186fa9367 0x1d44cc46938d26 0x26d634980ca9333) (w 0x1a424dbc96d06d1 0x197c00249b991da 0x2294363465f8cc2 0x22c445c838c8cc3))))) (q (q (q (q (w 0x26ee1a685c5013e 0x26f61b389b90189 0x26f24dfc9b906cd 0x9040f549c180de) (w 0x17e431649c38b8a 0x7ac2b481e2938b 0xe320f5c23b03c7 0x1c406549c78aea)) (q (w 0x1a663bb86989393 0x157434a89270399 0x1a4e34980c8924f 0x25a24e5c65d102d) (w 0x273603c859b0832 0x17a24e7c3e50ec9 0xd5c1cb49d187da 0x275601180d693a7))) (q (q (w 0xe324ebc03901c1 0x25d41c649d98122 0x21120f6c5c503da 0xfac2f449db8c76) (w 0x20aa4efc87b13bb 0x23a40e649e18ca6 0x27961f385e893c7 0x12b24f3c4610911)) (q (w 0x12224f4c4b105fa 0x4f44dd49eb8622 0x1d124f6c3a700de 0x16844af47898f12) (w 0x26ee1d389ba92bf 0x27be260856b0c51 0x27c61c685710981 0xafa486c3d11219)))) (q (q (q (w 0x107c1b349f3865e 0x38c072890a93eb 0x16841ee85e481c7 0x27de4b682c081cb) (w 0xe4a3a4c95b0e91 0x18ba4adc35b08b2 0x27e62ec825508be 0x27ee44e88db06cd)) (q (w 0x18ba4fec535102d 0x26fc06149ff88ca 0x28062cb8368937f 0x1f7a501c83b12fe) (w 0x14042f348f391e6 0x26c4794a0587ce 0x1e043a848f38122 0x14fe18c853e940f))) (q (q (w 0x121a504c9ad0579 0x229c15e4a0b881a 0x230446d838c941b 0xd342e0829d0746) (w 0x1cf43aa84c49183 0xe340f687250ae6 0xcec24841ed8b82 0x183a507c4350e4b)) (q (w 0x28461b587838f06 0x1d4a509c92d0941 0x107c46047538ec6 0x281e5038714942b) (w 0x254a50bc461091d 0x117424740b5816a 0x1040714a198672 0x38e04881f48083))))))) (q (q (q (q (q (q (w 0x26023a5c7630e95 0x75a4c0c5c909d6 0x1daa50dc36900c2 0x287e1c48a1d914a) (w 0x174c510c25503e1 0x274e1e389d29447 0x184a512c93906cd 0xa7442846138a32)) (q (w 0x1e2438f4a2790d2 0x9e41c684a50e3f 0xafa3c4c493053a 0xb0237ec73d0dfa) (w 0x17542684a29865e 0x19b633680049457 0x133a516c5cf0995 0x3f2517c4e90baa))) (q (q (w 0x1c8435083870226 0x1c5438b87810ede 0x44e24984c281fb 0xaf2350c45f1185) (w 0x1ba43734715936e 0x1c5e24984c48dcf 0x24723b7c5c1053a 0x1bc50a48c384aa)) (q (w 0x28561d1889c936f 0x16241d2834d13e9 0x2d60ef80b49463 0x27d2519c43106f5) (w 0x27ea4fac59b00f2 0xa741c349fb869a 0x7be12981ee946b 0x2402353c6e90d4d)))) (q (q (q (w 0x259c3764a3787ce 0x2242376c28505be 0x223a4b3c6430cb2 0x23aa51cc64f0cb2) (w 0x2a44174a3b8162 0x18fc44b4a3d8fd6 0x15fc3194a3f8c96 0x2a441446318c62)) (q (w 0x9e444146338fce 0xc7c0224a4190aa 0xe6e1e7839a9487 0x7624c5c5cb1315) (w 0x17344cd4a458b46 0x228604088a0948f 0x23ba44fc1f9113d 0x166c4d248ef8b1e))) (q (q (w 0x25762d5895c934b 0x22623b7c4d90edd 0x170444d48998b82 0x270e05489c29137) (w 0x2062524c5a50965 0xe844b4481990a6 0x23ce04f88f290a7 0x27ba455c1f91155)) (q (w 0x16a450d49698b76 0x7762d481dc93df 0x123c4c5c10f11 0x198c002466b8cd6) (w 0x1633480048cc7 0x17a334c68300bd 0x1aec0c7405f8d0a 0x63e35f818e8d07))))) (q (q (q (q (w 0xb7a0d2c6c50349 0x1c0416f46858dfe 0x1afe38282de8d77 0xb7a362c70705bd) (w 0x1c2c17942df8e12 0x1bfe3a1849485e7 0x1252380c7410929 0x1d9c2bb44958e7e)) (q (w 0x1c163be85f68aef 0x19a22fbc77b0bed 0x1e042bb46698f02 0xbce3b182f28aef) (w 0x1a9234ac73d0d29 0x1cf402f46a58e7a 0x1a8e37486a280bf 0x692340c6e90d01))) (q (q (w 0x1ddc35841a58dd2 0x1a0e3bb86828d63 0x1252342c7770d09 0x1de434444958eee) (w 0x198e3bc86628d13 0x19ea35dc7790d75 0x1da4356467b8ed2 0x1ad63b486b48d5b)) (q (w 0x1bba374c7690de5 0x1d7438746ef8eba 0x163ae80048de7 0x1afa0c7c75d031d) (w 0x1ce439b46bf8eba 0x19ae39c866a8e0f 0x1a7a362c7390d89 0x1b8c33e469f8dc6)))) (q (q (q (w 0x1b7e37186de8cfb 0x2732354c6e30d51 0xb8c45b46e38742 0x1c2e26c87888e13) (w 0x1c3e0dc81b712c9 0x1cde12080a903cd 0x79a39cc5d7099d 0x3f4460473d8db2)) (q (w 0xd3403c822913ea 0xe0207ec41f053a 0x73239fc24f03f6 0x24ec2ef47419232) (w 0xb523a1c20500f2 0x211a16ac3430a16 0x216a3aec3a5075e 0x20223b1c58d0b16))) (q (q (w 0x18ba3b3c1ff040a 0x19923b4c5f904b6 0xe2c1c48355053e 0x114c22786c48eef) (w 0x221413c88568ef3 0x1384273884c8ef7 0x216c27288468efb 0x193c32188968f03)) (q (w 0x16dc1d2889c8f13 0x22de290861090b7 0x24ee2318339090d 0x27362c5858f1025) (w 0x3f61d185c101f9 0x10c08c80410235 0x278c1c040418236 0x10e12081f7036a)))))) (q (q (q (q (q (w 0x258a08cc5350995 0xd921a8c351069e 0x26d41604a1b80de 0x292e4dc8364936b) (w 0x248c47689450399 0x16841e585e4928b 0x17e43174a4d8b96 0x149c221862a949f)) (q (w 0x25960dd896494a3 0x17ec234835b0859 0x11a6002868c885b 0x254529c1bd03cd) (w 0x295612981f2812b 0x293a52bc5d9016e 0x95c3ee4a598ba2 0x9543f64a5b9062))) (q (q (w 0x31252dca5b04a6 0x79a049c0650126 0x95c52c4a5d8aea 0xbfc30a4a5988e2) (w 0x297e15388a285ff 0x1302530c43b11f5 0x79a531c4930a52 0x63c3704a658132)) (q (w 0x1c32128c20b04a2 0x96452746e18d0a 0x299e29a89608e1b 0xd42534c01f0989) (w 0x29ae1b3836504fe 0x1f52536c30d0981 0x75a537c231045e 0x29a2538c5a90462)))) (q (q (q (w 0x1a5c3ba4a69803a 0x29d62ef80c914e7 0x128253bc5350ab1 0x8c40ea4a798926) (w 0x129a53ec5a914f7 0x128253fc2ef05e2 0x14d431842f185e2 0x13c415484c89503)) (q (w 0x124c5344a838a6a 0x16d438b4a858b6a 0x2a1e28786108e2f 0x1dca544c6950189) (w 0x8c44024a8b9322 0x46c10880e8951b 0x193442140e9822e 0x14e44b0411b8cb6))) (q (q (w 0x2a461a78362951f 0x78a13ec27d0579 0xda2454c0c91152 0x8bc0e94a9391da) (w 0x2a5e3a384a0952b 0x75254cc1b304e1 0xb9a54dc7c1045e 0x19544474a9d92ee)) (q (w 0x26144214a9f8cba 0xbfe17f88fe930b 0x10ee28e843b117d 0x29b2550c5c70bc1) (w 0x144c2504a6d8536 0xa4213bc59104ee 0x1c6c1b1451385fa 0xc142604aa38e9a))))) (q (q (q (q (w 0x1d6c29943098612 0x2a9623383928eb7 0x2a0a0b8c19702e1 0x13cc08c4a838ba2) (w 0xa0c03983648233 0x2aa62c689fa954f 0x1792555c5c70995 0x2b2556c5cb07b2)) (q (w 0x2402557c0050d1a 0xcd4247490187c2 0x2ace02281269563 0x23d255ac5a106f9) (w 0x184255bc3eb0b9a 0xfac2f24ab98a32 0x15ac2b88a109577 0xdac2b6860e9423))) (q (q (w 0x1d343a5871b0f0a 0x1c6c1b547858942 0x183c250856d0e9a 0xaf21b5c5911422) (w 0x146c2ad4a1184f2 0xfac2cf8946957b 0x14ac14d84c0957f 0x197c37582849583)) (q (w 0x54412b826a9587 0x265e2cb8996958b 0x178a563c89911b6 0x170444e4ac989f6) (w 0x286e13c8a1a9597 0x2b36119843d11ad 0x13ae2e484eb0bc5 0x2b3e04b809d0cd9)))) (q (q (q (w 0x1dde38182df0eee 0x178c2f485a107e1 0x14644658ac895a3 0x16f44fd48cb8b3e) (w 0x2b562e38a4e95a7 0xdda497c279125d 0x246a145c3db0516 0x1d3c4f8491b878e)) (q (w 0x10c430b49f1914a 0x2b661a1855a95af 0xe3256dca1306d1 0x2272060c2bd0182) (w 0x1bec0604add8886 0xda43898719114a 0xef450d40c1869a 0x9e41b24a1b883e))) (q (q (w 0x5d44b24adf876a 0x25960f181e7012a 0x2b8622e8335090d 0xf3c571c343091d) (w 0xfe41ff836695cb 0x2b9e04f838c87ff 0x312574c6d10ed5 0x4fc20c83b91496)) (q (w 0x59c2454a4b80de 0x2bb603680c495d7 0x2bbe0fe81430189 0x2362578c9290399) (w 0x1dac2ef48d987be 0xd0c1e7848695e7 0x2bde1a3848c95eb 0x2be62e785350c55)))))))) (q (q (q (q (q (q (q (w 0x23161ab83cd1189 0x2ac24f5c45d13d5 0x59c06d4ab188ba 0x2bf603c81cc95f7) (w 0x256257fc2330c2d 0x6bc1b64b01835e 0x2c160a880da9607 0x1852583c03901b9)) (q (w 0x142c0c14b098466 0x18c2586c1af1617 0x2522587c53908e6 0x1cf43934b118bf2) (w 0x28ce2d38a328e7b 0x2c4e206851d0c21 0x2bea58ac8b90189 0xf2c1cb4afb87d6))) (q (q (w 0x53c01b4b178b96 0x2c662838aa0806f 0x23e258dc06f1375 0x7e40f348f987a2) (w 0x2c7e0da8099163b 0x35a590c3e511e9 0xdf20a7c14f006a 0x75a591c37b05f6)) (q (w 0x167c56441d78b46 0x2c7e1278b1e9593 0x266a592c1630919 0x5542474b278b8e) (w 0x16742e585e09653 0x172c1e885e09657 0x2cbe28c84ac965b 0xa42598c14d0915)))) (q (q (q (w 0x322599c5190a3a 0x14f43154b35805a 0x244259cc5c7166f 0x169c530491187da) (w 0x732530c3570792 0x169455c4b3b8452 0x2cfe0da81cc967b 0x7625a0c4650919)) (q (w 0xe942ef4b4380c2 0x116449e4b458b1a 0x184e2d28612927b 0x2b325a3caf106d1) (w 0x17f42054acd8b4e 0x54c23b4b4988b6 0x2d2e2ce890c88ef 0x19d25a6c24303cd))) (q (q (w 0x119459445ef8bde 0x2d3e28485e89653 0x2d462e583d50bc9 0x15a5a9c3f10bd1) (w 0x26e4063403d807a 0x2d5654b872080af 0x254219bc3370ab1 0xabc1c94b57849e)) (q (w 0x2d6e1ad839696b3 0xb5a4fcc5f913f1 0x1db42ef42d78686 0x16942fc8ab896bb) (w 0x14ce0cf85329573 0x2d7e2d083e50bc9 0x2d86250840d150d 0x23925b1c1c30aed))))) (q (q (q (q (w 0x169c1bb4b6587da 0x10c445f4b678862 0x2142d781d896d3 0x2dae4528386810b) (w 0x28125b6c4ef12f9 0x16b40ec4a058b3e 0x2dc601c80de96df 0x1d1c5ae4b7387d2)) (q (w 0x2a3e2318a8e96bb 0x215443683a310c1 0x21942e0887c90c3 0xb3c17e829490db) (w 0x2dde03a88b096eb 0x13221bac3750529 0x17541564b798b9e 0x2de25bdc4cb099a))) (q (q (w 0x9344854b798a6a 0xf743b24b7d8492 0x1f1c490880a8ecb 0x1f1a5bfc06f00ea) (w 0x67c0bc4b81846a 0x2b02262c4c1098a 0x15740f34ac189ba 0x168c5a8455d8ac6)) (q (w 0x1a403d866c9707 0x10941ad893c970b 0x137c2738886927b 0x81c2c785de970f) (w 0x2e2e45d81e69713 0x732576c12f15d9 0xd6c552470f8e1e 0xf8c0704aa58ba2)))) (q (q (q (w 0x545574b8d8072 0x7340e481b50372 0x13b439c4b8f86c2 0x23ee21788fa9723) (w 0xe325c9c31f0a79 0x1b6445281e90042 0x2e5605587750ed6 0x2852182c3050549)) (q (w 0xe0405486d70cde 0x1b142fb4b978b8a 0x31453985de9733 0x1c2e1a6870a9737) (w 0x12925cec3eb128d 0x29cc0654b9f84f2 0x174422f8a4e94e7 0x2e8e0a8826a9743))) (q (q (w 0x2e9629a85cf1389 0x178a5d3c5a31559 0xbf41474ba98a12 0x18d42c1839c9757) (w 0x262620b89888c6b 0x2dea5d6c5cf0c5d 0x2532266c4cd0622 0xc641564b7b84aa)) (q (w 0x58c2484baf8996 0x2ec61a183db0866 0x17a219bc539066d 0x14d45554bb387ca) (w 0x2ed60fd85de9557 0x17342f14bb7874a 0x2eee1f385e09773 0x14825dec3e91205)))))) (q (q (q (q (q (w 0xfa44eb4bbf8602 0x35c01c83ee93af 0x10e430a43ef81b6 0x36601c80d89783) (w 0x2bac189c3130921 0x17d42bb4bc382ce 0x2aae2778aaa978b 0x262a5e3c3d10bd1)) (q (w 0x16745564bc98a12 0x147419f855a9797 0x184e1198612979b 0x24925e7c347091d) (w 0xbec1ba49258466 0x23fe2ce88fe86eb 0x23d258bc357162d 0x135c38b4bd18b8e))) (q (q (w 0x2a1626b8a848e2f 0x2d125e9c5cf0231 0x16ac1454b458b6e 0x23e62e588f88517) (w 0x1c22489c5a31225 0x135453147098852 0x1cde2e2873694c7 0x2b9a17fc5f905fd)) (q (w 0xf3c5704ae78b8a 0x2dde0fc8b7695c3 0x2512385c3a30e15 0x15e40ea49458b36) (w 0x2aa62db8aa897ab 0x2e524f8c5c113e1 0x166c07e4b958b8a 0x1d0e2c6874281fb)))) (q (q (q (w 0x298a060c3b10181 0x165c38545bb8b76 0x298e1d28aa88e17 0x103e207841505bd) (w 0x2aa62d380871261 0xe1a5b1cb6306d1 0x15e414e84c114a2 0x29463a887210af6)) (q (w 0x2efe30b8bbf0219 0x15e429d84630c55 0x25143b64bd78af6 0x1d025eccb89040e) (w 0x1d062c78b89040e 0x1f5c40e88a10f79 0x73a5edc5c7108a 0x27dc1b14bdd82de))) (q (q (w 0x27de1a683a304f2 0x1f1a5efc57f0bc5 0x14244be4be18872 0x2f9617e861697c7) (w 0xec41aa80970719 0x2ee21aac5c1053a 0xd0c1fa4be78a12 0x1c325f4c48b091a)) (q (w 0x22e444e470d8ba6 0x140c0c148b9818a 0x2fb604f88c097d7 0x124c5f7c29d0981) (w 0x80404f80c697e3 0x223c31b889097e7 0x17e45d64a3f947e 0x17e42e98584975b))))) (q (q (q (q (w 0xd0c1ed848697eb 0x2fe651d87ea97ef 0x157c2b98205039d 0x2ff6326889697f7) (w 0x258a5ffcae903cd 0x2b2c1c380970542 0x1aec39884569597 0x170414e838c9803)) (q (w 0x17441ad839c9807 0x28c0de81e8980b 0x197c343807c980f 0x260c18382be8d0f) (w 0x28745a24c098532 0x382605c85b143b 0x201a606c3df02ce 0xa441bf4c0f8c6e))) (q (q (w 0x304e32b888e9823 0x30562d985b91061 0x1df443f84e510a1 0x304e3268c128efb) (w 0x305e2db85b91045 0x305c41685c510d5 0xc4e189848a905b 0x27c05180ab0d0d)) (q (w 0x2d9e1e38b66982f 0x2ba60cc25713fd 0x2be0f381e5003a 0x256e2ea82a912b5) (w 0x306e04d844f0715 0x307633686f50549 0x324062801b00e6 0xa041b44c1f8126)))) (q (q (q (w 0x1bc435d866300e6 0x78c04a8021054a 0x22945738c1f0222 0x113c36c869711da) (w 0x302c3ba876d0ed6 0x26c2c6834d168a 0x6dc30c42818402 0x26c09b80c88c33)) (q (w 0x307e2e588f48de3 0x308627b850310f9 0x308e33586b902f5 0x29a433586b902f1) (w 0x289c443417980b2 0x309628484f70a1a 0x602613c4ed0995 0xd406f4c29806a))) (q (q (w 0x171c418415982b2 0x2f9a615cbb90bc6 0xfec5cc4c2d8b3a 0x29ae476857714d6) (w 0x2232497c493125d 0x22e25ccc5c70b92 0x21ea617c5c5013e 0x192443a49ab9356)) (q (w 0xae24d5c9ab0c8e 0x2f92618c3250532 0x16e45da4be585f6 0x30ce1d78386976b) (w 0x30d61e283bd10bd 0x30de0b383d30921 0x2272504ca090941 0xa646194c39874e))))))) (q (q (q (q (q (q (w 0x1bfa619c5b308a2 0x30ee14e829f170a 0x30f609b809b1171 0x30fe22384450e05) (w 0x2bf62cd821f15f9 0x310632c864b1085 0x1d7442483bb10b1 0x310e13a89628ebb)) (q (w 0x79a622c5d703e9 0x6d42e281f9013e 0x19cc476899c988f 0x132a4cec7750eda) (w 0x1ba41524c4989d2 0x67c0bd4c4b8e06 0x313e20688c0989b 0x8a420f85110f09))) (q (q (w 0x1a5c06347858b36 0xd5c5ac4c518eea 0x14044f24b598b96 0x27962b98bee8a03) (w 0x1242629c69515d9 0x15d45734c5582d2 0xfac47a4c5783d2 0x76e10a81da98b3)) (q (w 0x1a1c209841d0e05 0x29745734c5b8cca 0x22943ba86d9013e 0xd5c5b34a5d8ed6) (w 0x64c0cc84a296cf 0x128e2e3897c8333 0x27b262ec25913fd 0x19ac35c49ed853a)))) (q (q (q (w 0x9e40604c5f898a 0x80c03a89448183 0x26b415c4c61877a 0x20c06d49ad8942) (w 0x319611d8c4698c7 0x1282545ca8b057d 0x25120b8c4a502e2 0x1222633c07504f2)) (q (w 0x31a62198461078e 0x2a4613c84111521 0x2f62370c6e10661 0xf3c4f34bd980ea) (w 0x12261a2848893cf 0x315a20ac4151215 0x6604f801b0032 0x39a62bc0210cd9))) (q (q (w 0x94c13740e78422 0x2bfe21c8afe8423 0x130e0cd81a30985 0x2c1a057c469015d) (w 0xf5c5b8446987ae 0x318e0ad8c6298d7 0x1c32636c5a50959 0x26c5cd4c6f88ca)) (q (w 0xe32638c5b7026e 0x31ce567866d0546 0x1f444458b111119 0xbc41b14c7590e6) (w 0x23ac3df42f184fe 0x259c5888a3898ef 0xc263cc8750fa6 0x1cb42104c7b8282))))) (q (q (q (q (w 0x1cbc2104c7d8d7e 0xe341c38acf07fe 0xda4177876b114a 0x1db4476834d06ce) (w 0xb441a183f298ff 0x173c4b042d385a6 0x299a640c53507e7 0xb742104a678bae)) (q (w 0x31e632c8c789907 0x21d44158c6f0fd1 0x259e32c89671472 0xa92642c46515ed) (w 0x19b437a82df1522 0xb7c13f83629523 0x2e061188b80990f 0x1f5c3e288c30f8d))) (q (q (w 0x1f7c63788449913 0x290a645c839103e 0x247c2468631068a 0x1a12646c15708ca) (w 0x108463f87290616 0xd9c1b482ef07fe 0x323e3b688ed069a 0x111c5cd8acf081d)) (q (w 0x16341b385b708fa 0x1db4476834d074a 0x39c02f4c91968a 0x2540de813b026a) (w 0x1a7c33e866d0062 0x9e4141801905be 0x22c45f983ff05de 0xc2c2c6836706d2)))) (q (q (q (w 0x30e41d2834d15ce 0x2efa649c5b7013e 0x32560b1843917d2 0x1f8a5d6c2571759) (w 0x9aa64bc14b02c6 0x2ec6444c9984aa 0xad43764c8984be 0xe34063830b001a)) (q (w 0x11f400680ca856b 0xd9c3ba86971922 0x1db4476834d06d2 0x11f62c683a5168a) (w 0xbbc61c83ff0569 0xad61a6836706d2 0x1b72648c60d0391 0x7220c7c22d031e))) (q (q (w 0x8cc64a46dd81ee 0xfd41a2803e992b 0x1234086848b0a3e 0x58c21c8aff0466) (w 0x2b0c14c82de9937 0x327604e8097159e 0x327e10e816d0391 0x31ea169c4f105a5)) (q (w 0x17bc6474c7b8036 0xa9409d81b90926 0x2e6c00d80310cda 0x2b3c374838d018e) (w 0x114416f87030cfa 0x22943ba86970b6e 0xffc1b382ef0ed6 0x1d41b482790506)))))) (q (q (q (q (q (w 0x2d143b688ed069a 0x1eea152c58d074a 0x1ec43de879f1622 0x31bc3d045ef8f4a) (w 0xd0c16746e98f4e 0x68c0894b1189e2 0x32341fa848a8227 0x255604089548347)) (q (w 0x323613d829912c5 0x19d201bc3e9006d 0x24843e74ca1841e 0x7ca651c5f91572) (w 0x10744b141f384aa 0x1f124b1c0770826 0x32962fc88251292 0x17d4314863f0a61))) (q (q (w 0x17d433a453185ba 0x9e413a8c8d1876 0x9aa653c069069a 0x18dc4214ca984a6) (w 0x2ae44154cab8c86 0x1f92656c8311346 0x209c438888518de 0x1bbc14c8284995f)) (q (w 0x1084394872d0d0a 0x1b14380468585de 0x1252362c299053a 0xa1437686eb0542) (w 0x1a1430286750d8a 0xfa4248428585de 0x21443db8875068a 0x5745de44958f32)))) (q (q (q (w 0x1f14119881e8d8b 0x1bbe12a87f28dd7 0x1c0620d84110e05 0x1f22396c6ef1239) (w 0x20e2658c84b0872 0x23f45884be197c2 0x1ea441f8833107a 0xb646414cb39072)) (q (w 0xfec10787049907 0x1fac21c87be841f 0x1fac55c87e887f7 0x7941098674996b) (w 0x1f0c309881683cb 0x17e459e88008c27 0x209c38687e48f87 0x14645244cb78f86))) (q (q (w 0x9d414f8c8c9493 0x1f843868820991b 0xe340538b849973 0xd3413a8c8d05be) (w 0xfa45714cbb80d2 0x114c2278cba997b 0x1b1621c86c4997f 0x3306412870d0fc5)) (q (w 0x1b14661c1530f7d 0x1b1665c8cc1197a 0x299e3ee8a670fcd 0x1ff265cc14d17d1) (w 0x9545274cc18f86 0x10e42454cc58ba6 0x33262e981f0998f 0x332e4218a23105d))))) (q (q (q (q (w 0x6e43364ccd912e 0x17e051805e999f 0x3122668c5a50961 0x18ba624c5cf0a6a) (w 0xe32669c5d304aa 0x1a341858453015a 0xd345c2800505be 0x1eda002c06900f6)) (q (w 0x202a056c7b117d2 0x1a3640e8809198a 0x1f4c3e481531979 0x19c4b14cd58f7e) (w 0x1896312867480cf 0x1fca529c0a314a5 0x18945294cd791be 0x6ec33a41bd837a))) (q (q (w 0x7960dd81e48c4b 0x202c40e8bad1029 0x6ec6504bad8fb6 0x16602c8aae9943) (w 0x201c4008c490ffd 0x2a341354aaf8ffa 0x189266cc257151b 0x55c3d045f38be6)) (q (w 0x1f322f5c5eb0f62 0x1fc2312c15b02ce 0x6641154cdb9446 0x8ae117826a8333) (w 0x2df448582471801 0x1a36346881a96fb 0x1ef266ec06706d1 0x33c24546e98dd2)))) (q (q (q (w 0x16a40ec8943019a 0x20564fe881499bf 0x331a46ec23511b9 0x173c3ff49fd87d2) (w 0xbe445b854f12c2 0x16a43088153091a 0x19343dd4cc78bf2 0x9fc63982de99c3)) (q (w 0x2a9c1b3836300ca 0xe942db858d069a 0x20bc1298cc899c7 0x132208dc64d0236) (w 0x13262e784f30a6a 0x1faa664c4810191 0x46e5fe811b0c9a 0x9fc625801b1991))) (q (q (w 0x265c1b18ce315ce 0x1dac34b88ed114a 0x27c5a287750eda 0x111408d8ce10402) (w 0xe942c6834d088e 0x53412b822a8237 0x8460d782108457 0x1f7441581571299)) (q (w 0x7c25feca5b1446 0x33962e98cc984b2 0x1fec5fe87df103e 0x233452d8a8c97fb) (w 0x201c5fe864b1882 0x8ac3ea4a8d8236 0x44a5fec7eb10f2 0x14544b286c103c2))))))))) (q (q (q (q (q (q (q (q (w 0x6ec36d81990c1e 0xa8c2bb865f0cd6 0x1dfc3a3809f0926 0x9bc0d788008227) (w 0x78c096823b0333 0x2a4400c80210192 0x6fc2db8bfd0226 0x1dd434b86d9013e)) (q (w 0x22945738aa70e9e 0xd9c032806f0ed6 0x1db4476836304fe 0x16341a68201168a) (w 0x210a0f0c7f3074a 0x78432586db97fa 0x1db4476836700de 0xe942c68201168a))) (q (q (w 0x30042008807069a 0xd8c573827f0616 0x1db43b588ed114a 0x2a343d18201168a) (w 0xe942c6834d0236 0xb4417e85248237 0x6bc1a1850b0ab6 0x1dfe05d88c283c3)) (q (w 0x2a3611781630341 0xb43c78169179d 0xa5c0f0882107ea 0x1c4c01188a5071a) (w 0x1bc0978367137e 0x20043bf8a8d1912 0xd341c1835f0ff6 0xe942db858d0bb6)))) (q (q (q (w 0x20ba0f0c09b021e 0xe0c0f0877f0c96 0x7863d1810f092e 0x22944cb8ce30501) (w 0x2d143b6876b11da 0xe942db834d0402 0xa040f087f28503 0x114c22584430f46)) (q (w 0x46e403811b089e 0x193440d820708f9 0x1d4326881a83c3 0x78608d8ce103c2) (w 0x1d41faca231011 0x55c4a6881688fb 0x206c3ed88110c96 0xd9c476876d1712))) (q (q (w 0xd3452d87a308fa 0x26fe1d285b70b1a 0x18c432581131029 0x1f6c60082570802) (w 0x19413f830b1036 0xd8c573807500de 0x22943a78aa706ce 0x1db43b586d911da)) (q (w 0x1e8c1008b450eea 0x16dc2c6834d137e 0x78408d8443074a 0x1d45128b888227) (w 0x163440587a903c3 0x20740f087bc902b 0x2e241fa49bf8b1a 0x11f41b388ed0eda))))) (q (q (q (q (w 0x114c22787a30502 0x46c40a89bf0226 0xe942db858d069a 0x1fac581888e8227) (w 0x46e08986570c9a 0xa060d7836d0fb1 0x33643f543f59002 0x2fc2f583f50c96)) (q (w 0x2e521fac1130236 0x265a23ec1b503f6 0x2ed43f0876d11da 0x1f8c3ed8a5b13ae) (w 0x20040d7836d04de 0x18405f85eb0b1a 0x21e44eb8854944b 0x23b44cb864b1523))) (q (q (w 0x2edc6664aa78eda 0x2894553864b1036 0xe942db858d069a 0x2fc08d85eb07ea) (w 0x205a512c0610226 0x662553c7db1606 0x16345538bb714b6 0x290c48f4b958b6e)) (q (w 0x20bc31881ad0162 0x21e45db825706da 0x2e54325881b0fd6 0x28941b388ed0eda) (w 0xd341fa811b0bd6 0x110c1d285b70b1a 0xae208dc113017e 0x1fca1fac30b060e)))) (q (q (q (w 0x11f45c2411b8236 0x46e08d88069037 0x1ffa512c1670ff5 0x1c4c27988a51806) (w 0x1fc44cb81830152 0x200451187f5035e 0x192c51287fb13ae 0x201403083a5069a)) (q (w 0x13cc46087fe944b 0x1fc40c187f50152 0x200451181af197a 0x2f3e2c687fb02ce) (w 0x2f3c644c64b1009 0x1db45da4a25944a 0x236c6014bcf91da 0x1fd45e78996999b))) (q (q (w 0x112c2218a24979f 0x44e40381130236 0x46e01c850b05ad 0xb5406e829713b1) (w 0x121a4ecc3e90072 0x142c1a182d706ea 0x44e08987f286eb 0x325c3e681570f7d)) (q (w 0x325e03a87ee944b 0x18925b7cb6f0ff9 0x60a312c93500f2 0x6bc3fe893589fe) (w 0x44e64481131002 0x33663ba86d90701 0x336a49ac1af1269 0x29b46004ce1976e)))))) (q (q (q (q (q (w 0x115a2b5c56b0802 0x1fca16cc2d905b6 0x1bac47b41138226 0xb6e3e28a5b0fba) (w 0x22946718a711759 0x2d143b6876b11da 0x17e466982db0402 0x1bae3d1806f00c2)) (q (w 0x1db45c288ed190d 0x1e9c47bcbb508fa 0x16341a686eb00ea 0x1bae2fc8cd3074a) (w 0x296c415823104d1 0x18043d182010d1a 0x1e9a5d6c5f919a6 0x2eb4643cb89176e))) (q (q (w 0x23b432b876d168a 0x11143758bad86ce 0x16341a6844b088e 0x17e466983a50b6e) (w 0x2a6a375c4430226 0x338e03787ef0b52 0xd7c4088c951331 0x338c3d14ce780c2)) (q (w 0x1ec464a879e99c7 0x184671807500f2 0x110c2ed838306be 0x29f43464c95892e) (w 0x18043d1868d8402 0xd9c476876d168a 0x321c1a683a50b1a 0x32541b388ed0eda)))) (q (q (q (w 0xd342fc8cd30dd6 0x110c1d285b70b1a 0x184a375c8070226 0x1d45b788130cae) (w 0x17e403087a300de 0x16341a6844b175a 0x334c37583a50b6e 0x184e22181130bf2)) (q (w 0x204c4088c9b1331 0x29c403a806106be 0x1a325d6c0610f46 0x1db45a287a31712) (w 0x184c5d6836711da 0x16342ed834d0706 0x180422183a50b6e 0x26fa309c6eb0226))) (q (q (w 0x16dc1a6861314fa 0xb6a309c113074a 0x29f43f7807911ee 0x334c1d2858d069a) (w 0x112c22181130bf2 0x1f7216dc445088e 0x1a365ca8bb702a2 0x195c3b68a7d154e)) (q (w 0x112c16d836711da 0xe942db858d069a 0x44c2fc8cd30c26 0x275c5e742db8886) (w 0x18943fd87ef19b6 0x18962c6806114fa 0x1db453e8ce10fdd 0xb6c312836711da))))) (q (q (q (q (w 0xe942db858d069a 0x2b1216dc1130c26 0x18963e087d90466 0x23b432b876d0d19) (w 0x29f43f7862512f2 0x16dc2c6834d0896 0x17e46698613074a 0x235a309c4430226)) (q (w 0x1f042d282330872 0x1fbc03c87fb0ffa 0x23b43b68ce08d1b 0x29f43f7868d06ce) (w 0x16341a682db0c26 0x201c08983a50b6e 0x153c5df41138fe6 0x185c2bc85a512c2))) (q (q (w 0xb6e24685f90c2a 0x184e40480750f4d 0x1a363d080750fb5 0x1bae1d2834d1035) (w 0xe323edca690989 0x44a40dc66d0036 0x206c37848f78cb6 0xd3410480650136)) (q (w 0xe32378c3a50b6e 0x2a44e18a5318ae 0x206e60082df0482 0x275c0118c0910a9) (w 0x1fac048815301ae 0xd341858453071a 0x12c2534c3a50b6e 0x193c40244ed89da)))) (q (q (q (w 0x3625cac113158b 0x12f40bd40d987d2 0x79c0f4823f175b 0x1bc416f4bcf870a) (w 0x1d440846f19802 0x13244454c098f62 0xb5262bc297053a 0x27fa16ac3e90072)) (q (w 0x30742e7802103d6 0x2d0c1b341eb8fa2 0x8245a2876d11da 0xe942c6834d0f46) (w 0x2d0e5ca85a90226 0x2f3c11e85f70aed 0xc02d8a53071a 0xe32001c07d182e))) (q (q (w 0x113c40d405b853e 0x54c4eb407d88a6 0x762643c7bf0f92 0x275c4284c958b52) (w 0x338e0308c9499c3 0x129208dc3e90235 0xfa41ba4ce98926 0x23b4671836686eb)) (q (w 0x1fc40ff8b450eda 0x44c1d2858d069a 0xd745fa4ce3972a 0xd7c3fd8cdf084a) (w 0x196c40385a90706 0x44c2218b4319c6 0x1d440b4b43972a 0x1e43d24bf58f6e))))))) (q (q (q (q (q (q (w 0x1eca671c9990f3e 0x1f2675c81300ea 0x534675868d04fe 0x19645fa8be91572) (w 0x196c6048ce30872 0xe0c1af8613137e 0x2e5422185b70bb6 0x1dac45287750db2)) (q (w 0x23b41b383630026 0x2d0c3b38b450eda 0xd341d2858d0226 0xfa432c8cac937f) (w 0x57421c8bf58916 0x202441280790f8a 0x23b41b383630886 0x2d0c3b38b450eda))) (q (q (w 0xd341d2858d0226 0x32b647b8b95137e 0x20444d0815d13f9 0x21d464088729343) (w 0x234c4fec09101b2 0x110c185830d071a 0x124c4fe838c99d7 0x30042008577179e)) (q (w 0x27f639b844319d6 0xc2c18688d302f5 0x17dc600818d03ca 0x1ae43a786750802) (w 0x212c65882da82f7 0x72c10a865913fa 0x16dc4cb817b0936 0x19cc5ca86010886)))) (q (q (q (w 0x1843b5874f114a 0x1bac39d82d901e6 0x4c23e866b0d72 0x23b41b3806906c6) (w 0xd341d2858d0eda 0x32b40da87370292 0x1d9c5a287750db2 0x26fc47b81131686)) (q (w 0xd8c22189a10ffa 0x1d9c5a2876d11da 0xe942c681131686 0x23dc5ca89bf069a) (w 0x265c32c8cd48027 0x1e439b87cf0f9a 0x110c00987ef036a 0x23b41b387750db2))) (q (q (w 0x2d0c3b38b450eda 0xd341d2858d0226 0x4e65688f7137e 0x16a0bdc5270c61) (w 0x2d0c3f7418d8156 0x52466187cc83cb 0xb6e21c87c28293 0x1fec16d8a490fa5)) (q (w 0x4c0f280790cb2 0xd8c1398b9511ee 0x2d143b688ed06ce 0x16340898b430ece) (w 0x4e403834d074a 0x1e8a0f2ca670fd1 0x23b41b382db80ea 0x1fbc1028b450eda))))) (q (q (q (q (w 0x10061d2858d069a 0x2b622fbca0717e1 0x27643e447678a16 0x32fc3fd815d0fa6) (w 0xe942db834d0292 0x32da47bc07900c2 0x1fa41fd86c5132e 0xa8c00243fb8c02)) (q (w 0x32c4660827f11a6 0x338429a8cbd109e 0x1fec1fd844f197e 0xd8c030807911ee) (w 0x23b4452874f06ce 0x8145a2876d0ed6 0x1c344b085270fde 0xe942db858d069a))) (q (q (w 0x100405f85d303be 0x2e545a180130cb6 0x1f62009c4430226 0x196400943fb98de) (w 0x1f1a009c8070226 0x1e9a089c8df11ba 0x4a200c20903fe 0x8ac40f46c588f6)) (q (w 0x2872115c7dd104a 0xe941a68ae70402 0x1c3411587c48e1b 0x3004185864f0f46) (w 0x8ae009841b07f2 0x1cc34b88a50de1 0x2d1463887750ed6 0xfe41d2858d0802)))) (q (q (q (w 0x19b2378c4530026 0x32404980730032 0x2a41d285b71162 0x324c15a40938402) (w 0x78c010866500e6 0x2294049811114a6 0x1dcc36c869711da 0x2d143ba876d0ed6)) (q (w 0x16dc2c6870d0402 0x1ea2049c0a9074a 0x2b247bc1630c9e 0x1ec447b89a18c96) (w 0xe0c1af87f10126 0x1c0c20684430bb6 0xfe420d845305be 0x24c3cf48f78026))) (q (q (w 0x1c0c16f88f70f8a 0xfe420d822b08a6 0x2fa451c422b8026 0x1fac5fe814d1086) (w 0x103422185db0706 0x76a47bc7d510f2 0x6ac44182650b5a 0x30742b9896505e2)) (q (w 0x6401682410e6e 0x58406488430f36 0x16341a6812d02c6 0x27c38683a50b6e) (w 0x1dd434b86d90dce 0x22943b6874711da 0x76e1008b450ed6 0x223c6208a6f03a5)))))) (q (q (q (q (q (w 0x19447b81db17d2 0x23b41b4806100e6 0x2d1463e876d05de 0x1f5438682010616) (w 0x8ac41787bb10f2 0x176c1a6838306be 0x103422183a50b1a 0x30020e9c01307f2)) (q (w 0x8045cd830b025e 0x1eec037870d013e 0x74c20f841d105e 0xfe41d285b70b1a) (w 0x103449041d38026 0x8ae2fc801303b7 0x1994639818d03d5 0x22941b4807300ca))) (q (q (w 0x1cec39986d911da 0x1dd43b6876b05de 0xc2c5a28c7d08ae 0x1efc386809f0402) (w 0x16341a685ef0f9a 0x4c1fc83a50b6e 0x1e8a032c5f90c02 0x1074600830b0e1a)) (q (w 0xfe43f8822b00ca 0x19636281d30026 0x329440f841d0de1 0x10340e988df0f4e) (w 0xbc465140738026 0x2dfc39b857318f2 0x1b64476874706d2 0xbbc5a287750eda)))) (q (q (q (w 0xd342f78c7d0402 0x1b141fc83a50b1a 0x103446f85f90c02 0xda20f5c4530026) (w 0x1dc3d9822b8506 0x22943db807d1572 0x1dac32c86d911da 0x10045a287750eda)) (q (w 0x1c0c16f80930f52 0x114c03981eb083a 0xd340e988df00ca 0x10341d285b70b1a) (w 0x196362801307f2 0x1f32039c1130db5 0xb0454888dd190e 0xda403080030012))) (q (q (w 0x1b6447688a51322 0x1dd43b6876b0ee6 0x1adc03981ff168a 0x1cc439a87070d12) (w 0x115c20d82eb05de 0x16dc2c6834d1802 0x4c1fc840d074a 0x1b140a487f1017e)) (q (w 0x20454a400380ca 0x1f040f5c7f303a7 0x237453444018c9e 0xe0c1af808107de) (w 0xe941c680910bb6 0x2061a685b70616 0x122c482827b0571 0x28c32f80810f9a))))) (q (q (q (q (w 0x22944c8838d0156 0x1ca45a2876b0ee6 0x10040398c8303fe 0x524001830b060e) (w 0x110c1d285b7069a 0x1943628013081a 0x196465a40038fe2 0x173c3f388d30fca)) (q (w 0x2d143b587690e9e 0x54c3f587df03fe 0x2012039c5b702ce 0x335c4024081992a) (w 0x1a2664a8a688bdf 0x15440d3854b1001 0x35428781850302 0x16a4308848d0916))) (q (q (w 0x1d8434488050bf2 0x1dcc3b888a51322 0x17bc0ff8b450ed6 0xc1c18687fb00e6) (w 0x107c20e8c010616 0x103422187f10006 0x194362801307f2 0x1ce28581868007)) (q (w 0x1f1a2a5c6c50ff5 0x193c0f546898c9e 0x4c20f87c100ca 0xbc42b9873683d7) (w 0x328c36c88ed0e8e 0x2d143e987750eda 0x1f1c3ea81ff0cb2 0xe942c6834d18fa)))) (q (q (q (w 0x59c3f942f1881a 0x1e6455c87968d6f 0x99432c81ab0f36 0x312c0ba890b0446) (w 0x1dc1b48c8d0506 0x1f41c680210376 0x22944e1873714a6 0x1dac37386d911da)) (q (w 0x9045a287750eda 0xbc420e86b703fe 0x4b40b3815d02ca 0xe942db858d069a) (w 0x114c00983f9081a 0x237442142f18152 0x237c3e346db83a6 0x215236dc6db0faa))) (q (q (w 0x244eb82c1192a 0xe34010868700c2 0x26444e18a5306d2 0x1dcc36c88ed114a) (w 0x2d143ba876d0ed6 0xbbc36d81ff0482 0x16341a68c7d05d6 0x2fc20683a50b6e)) (q (w 0x237c40246878152 0xfa457b87908db7 0x19640d5848b092a 0x5d4485822304ca) (w 0x1dc1b48c8d1896 0x294c1c680210376 0x22944e1873700fa 0x1dac37386d911da)))))))) (q (q (q (q (q (q (q (w 0x4cc5a287750eda 0x10742f781ff0482 0x1fc405482f10d0e 0xc229854b03d6) (w 0x16341a68065017e 0x103422183a50b6e 0xe362801307f2 0x1a22032c64f0fbd)) (q (w 0x107c5128065029a 0x8bc64c40778026 0x4ce32787f280fb 0x174c03e8cc900c9) (w 0x192c3e9406580ee 0xd7c03b8be900ca 0x103420f85db0706 0x20fa032c4430026))) (q (q (w 0x2ec0fa40778c96 0x6ae0b187f280fb 0x1da0f5c64f0a96 0x1dfc34481eb17d2) (w 0x1b140018065021e 0x4c206854b083e 0xd7c1c185db0886 0x4c20f84010c9e)) (q (w 0xe0c672807c80cb 0xfa406e41eb8ba6 0x337c40240dd8072 0x10342a5806503d6) (w 0xe00184430026 0x1c0416f80931801 0x4c1fc84170836 0x2942032c70d0616)))) (q (q (q (w 0xc3f7409391da 0xa0c00d80308007 0xe34063813504f2 0x19ec04d80c5056a) (w 0x105c1fc87011802 0xc61a683690836 0x17a0f5c22716f9 0x543328a5301ce)) (q (w 0x6d437581cf06d2 0x16341a681fb08fa 0x1b643b983a50b6e 0x1db447687750ce6) (w 0x27c15a40e78d3e 0xe942db858d1926 0xbc604d8aec8447 0x6e40e6821714d5))) (q (q (w 0xda414184930cca 0x2e141b4440191da 0x300422b82ef0e76 0x39c39545ef87f2) (w 0x16342f78c830e5e 0xd341d2847d07f2 0x68a073c76d11da 0x1f1440f814d04ae)) (q (w 0x58c3ef41a38fba 0x288c03b467b829a 0xe0c1af867b17d2 0x152c20684430bb6) (w 0x2440d18c770026 0xd7c3b588a5071a 0x16dc2ed834d0706 0xc2c2068443074a))))) (q (q (q (q (w 0x4c1fc841b1802 0x1e8a03bc54b08f2 0x16dc03b81a39712 0x1de3278003074a) (w 0x6dc02981910459 0x72436f86a9028a 0x3c39780cb039e 0xc3c641800d002a)) (q (w 0x23b42f78369060e 0x434b86730d02 0x81c64787750eda 0x16341a680751712) (w 0xc00983a50b6e 0x1eea007c54b08f2 0x5f40d240538dd2 0x98410e86b10d06))) (q (q (w 0x1ca40db84c104c6 0x724185830f061a 0x108406581cf17f6 0x3400a800118fa) (w 0xda40078c8f05de 0x1a5c33988ed0e9e 0x81c3ba876d0ed6 0x1dc02980751712)) (q (w 0xe942db858d069a 0x11e4001801307f2 0x8ac64740018a96 0x23b445282b50062) (w 0x1dd43b6876b0d2e 0x1d45c482070136 0xe942db858d069a 0x152c23c80030026)))) (q (q (q (w 0x600087a308a6 0x322c66981570fb9 0x3e23c88cd0bf2 0x293c31885cf1725) (w 0x20bc40f8257123e 0x7bc42140778fba 0x331464541458fd6 0x3c5f48077028a)) (q (w 0x31bc445400f88f2 0x18c40b585351052 0x9944b3823b17d2 0x1c3c01d81a90092) (w 0x1a7407580fb032a 0x5426086650cfe 0x4f430c81c90ae6 0x3c12f821f15fa))) (q (q (w 0xe34048809d012e 0xda4600830b061a 0x1a8c47688a50e9e 0x1db43b586e70ce6) (w 0x14c5c482070eea 0x176c1a6838306be 0x110c1d285b70b1a 0x152c23c83f9081a)) (q (w 0x107c001807901e6 0x3e0098001083a 0x1e9c3dd8cc50f51 0x26c0978b9a8077) (w 0x234a029c5b7040e 0x1ecc3da84010546 0x1f0c339874f15f2 0x1dd43b6876b0f6e)))))) (q (q (q (q (q (w 0x8142938b450cb2 0x1c0c2e985f912c2 0x14c3d387bb0076 0x107c20e800f08a6) (w 0x16341a6800100f2 0x103422183a50b6e 0x6001801307f2 0x3e0b3815d0f8d)) (q (w 0xee47e8b711065 0x1de3f88a230fe5 0x1f0207dccc50fe5 0x193c03b414582ba) (w 0xae400d85ee82fb 0x1db447683f50582 0x122200dc7731322 0x29c02d419187d2))) (q (q (w 0x73413d8cce80b7 0xd3402d800506d2 0xb7c1d285b70b1a 0x194c428400588a6) (w 0x6961fd8bf8832b 0xd22115cc571471 0x123418a87ff17a6 0xbc024822b12c2)) (q (w 0xb04331829d0cf2 0x275c3fa805b0572 0xda4030807b00d2 0x31f417482eb05de) (w 0x174c0be81a508a6 0x16dc2c6834d0fe2 0xfe42068443074a 0x1db447680bf08f2)))) (q (q (q (w 0x1dcc4c8876b114a 0x1dc0a28205168a 0x4c001854b0002 0x435b854a828b) (w 0x130432c81e482fb 0x1fac600830b061a 0x6960a984790886 0x1e6401c837513b1)) (q (w 0x91413281a90f22 0x1bb424b8c9f1216 0x69422980050cb2 0x7242b981b7002a) (w 0x23b4452874f15fa 0x1db43b586e70ce6 0x87c3a18b450eea 0x4b40b2817d040a))) (q (q (w 0x110c1d285b7069a 0x405f854b07f2 0x107420f800300f2 0x20120bec013028a) (w 0x107c22187f101f6 0x20ba07dc013028a 0x31143f341a597ea 0xc341c684c10122)) (q (w 0x213a0d4cc010616 0x214415189610a6a 0x29c1f4838d10aa 0x1c0c32c86650916) (w 0x28ec0d48453000a 0x6e400a81a50ba6 0x1d3c57e81c90ae6 0x1dac33988ed114a))))) (q (q (q (q (w 0x1d0c5a287750eda 0x5f407d8205043e 0x51403c841f083a 0x16dc1a68001017e) (w 0xfe42068443074a 0x152c23c80030026 0x1ea40b189a08003 0x176c1c1835f0f3e)) (q (w 0x122a002c479081a 0x290a053c44307d2 0x95c1b68631035a 0x3ee41987e1123e) (w 0x23bc32f82271159 0xd8413c827b171e 0x1dd433981fb0036 0x3004183858d176a))) (q (q (w 0x29c07d841b07f2 0xc2c1c680910146 0xfe420685b71802 0x22941a6847d08f2) (w 0x16341d28bb50ed6 0x194002800f0836 0x110c00980030002 0x1bac0e640058a96)) (q (w 0xfe422982df0c16 0x1dd433981b503f6 0x106c2c683a5176a 0x6c32780048037) (w 0x1600180010026 0x1c143598bad0ce9 0x1ec03486eb0cc6 0x92c12382ef06d2)))) (q (q (q (w 0xe0463e81e9071a 0x1407384530152 0x11e400983f90b6e 0xd3423e81fb0a96) (w 0x23b43ba86d9036a 0x2ed43b588a50eda 0xc2c683a50002 0x19d424d8172800b)) (q (w 0x19b432f87050d56 0x86407a822500be 0x23bc0e68369002a 0x23b40028079083e) (w 0x1db43b587730ce6 0x7ec23e81b50eea 0xd340018001176a 0xfe41d285b70b1a))) (q (q (w 0x281c1b440018026 0x164b783688007 0x201a009c301007d 0x2e040ea40018002) (w 0x23ca00dc8050b52 0x1bc53180911186 0x1e8c3f787f10036 0x332a00dc65b0c9a)) (q (w 0x106420b840d0226 0x2024511880a80bf 0x432d801b00be 0x17e2c681e08037) (w 0x296c48e40658f46 0x26c3f880a791e6 0x1e8c1038c0b0122 0x16200dc0010036))))))) (q (q (q (q (q (q (w 0x196c00d405980f6 0x27c1008c0a8037 0x6c07ac7a301cf 0xc7423a401b8002) (w 0x2012089ca4f138a 0x29f43f741458c9a 0x7ec0d2c14502fb 0x2c0c51e41a99816)) (q (w 0x25e20dbc64d1826 0x18945538bb51272 0x6a405481b714fa 0xe942c6834d0cae) (w 0x83c33a41a983be 0x1fba0dbc66d0936 0x6a403b41e191be 0x6da00dc0010036))) (q (q (w 0xda40e781cd17ba 0x196c00d87f28353 0x1f0403787a28037 0x407a8076836f) (w 0x2dbc13c87f483cb 0x1fcc3fd816713ae 0x1c8403088ed06c6 0x16341a6889d14c6)) (q (w 0x3222107c3a50b6e 0x1fcc140880114fa 0x1f02107c20f0152 0x10340e986db083e) (w 0x79403b820f0fe6 0x74e3f780010036 0x1e8a107c9430fe1 0x83a10ccc0b0412)))) (q (q (q (w 0x74c10c82258122 0x119465c42198002 0x1e9c3e2809b0fba 0x894605422b8706) (w 0x407a8218848b 0x91e19182c08433 0x98e53180610101 0x13b44454281844a)) (q (w 0x290442a85ad053a 0x18406e8c9504e6 0x22941b38363070e 0x2d143b6876b11da) (w 0x98c048828103fe 0x16dc2c6834d0ff6 0x74c10c864f074a 0x3763f780010036))) (q (q (w 0x16a430882f905cd 0x124422d88050bf2 0x33406783130916 0x1fec206820f0102) (w 0x74c10c864f01ba 0xa8438140818036 0x11943e08cc70826 0x10342fc8b3d1292)) (q (w 0x1f842098c8c819b 0x1b3c33280cd0f7e 0x25242068b3d0236 0x33617782730bf2) (w 0x334067c6591001 0x201464a806106d2 0x2ac47688a5070e 0x1db43b580a90146))))) (q (q (q (q (w 0x2040ff8b451816 0x16dc2c6834d0ff6 0x74c10c864f074a 0x20606e80010036) (w 0xd3414c8c8d19b9 0x33620983a50b1a 0x1fea040c0810fdd 0x126c14240dd8036)) (q (w 0x5430284110cea 0x27d41b38369070e 0x72a08dc8ef039a 0x24405341cb82da) (w 0xb6c04040a78136 0x176c115896683a7 0x20a41698966841f 0x32c00a80231596))) (q (q (w 0x33409e81c91042 0xd7c107821f0826 0x19cc34b85db0706 0xe1c00f82970eea) (w 0x10342db876b114a 0xda4139836705de 0x2d143b688ed069a 0x25c04d858d074a)) (q (w 0x1faa0e4c2051816 0x193c04883fb11d6 0x7241028c0b0136 0x3740f281d30f46) (w 0x3d4000801b0102 0x2dec3f940f58002 0x7263f8864b1002 0x20403c81d3801e)))) (q (q (q (w 0x3ea0f2c0dd01ea 0x15da07dc7e108ca 0x265c6468c3b0be2 0x3ec14c870106c6) (w 0x2a4452838701b2 0x1db43b586650122 0x6d45da847d1816 0x16341a681e503f6)) (q (w 0x18400083a50b6e 0x1e4007807b00d2 0x3ee06e80f50102 0x23b43b68bb70391) (w 0x3c2db858d01f6 0x37407a808100f2 0x1fcc312880481f7 0x1dc0fd8c0b0152))) (q (q (w 0x204000807901f6 0x89453140fb81ea 0x37400081d3083e 0x46a0e4c0fb01ea) (w 0x1dac33988ed114a 0x6d45da87750eda 0x16341a681c903f6 0x6c00083a50b6e)) (q (w 0x22ba08dc0fb0102 0xda400a81930352 0x23b447781cd06ce 0x1db43b580a30ce6) (w 0x2ed423e8c0b0eea 0x46c03b81fb036a 0x16dc2c6834d01f6 0x1de0408001074a)))))) (q (q (q (q (q (w 0xa7444584c91471 0x24406c829710aa 0x119457c80ce81f7 0x1fd414e87d90ffe) (w 0x193c06c80fb0bf2 0x2a40a480610122 0x1dac4528387044a 0xd342db83a5168a)) (q (w 0x1dc1028c0b01ba 0x6c04080790002 0x2dcc42a401b81ea 0x814000824481bb) (w 0x22ba07ac08100ee 0x6a407dc015043a 0x6d405188ef039a 0x6c1b3836901ea))) (q (q (w 0x22941c3801f0c9e 0x1db43b5867311da 0x8145a28c0b0eea 0x16341a6808100ee) (w 0x600083a50b6e 0x1f5a00dc06f1461 0x4403401f8832 0x1de10082228003)) (q (w 0x2012040c6370001 0x1fcc04080f594fa 0x338c64d8ce68237 0x1e94408835f00c2) (w 0x46e08d87ee8353 0x27ba0e4c6410ff5 0xaf20e9c72111da 0x79613d83690012)))) (q (q (q (w 0x792107c27b1885 0x1dcc4c8876d11da 0x86637f8bc483cb 0x175c5c8853f184d) (w 0x4321811a8447 0x89662287fe8237 0x7402c422b8162 0x1d3c4f88369098e)) (q (w 0xae437c86f711da 0x8ac246829d0646 0x18843ec87fb02a6 0x16dc2c6834d017e) (w 0x1124221811b074a 0x76206800108aa 0x3024346814d0159 0x6fc1af807519c6))) (q (q (w 0x1ea42f580ac80b3 0xda4476876d1712 0xd7c321863f00b2 0x16342ed834d0706) (w 0x110c08d83a50b6e 0x16600084550892 0x743f840ad881a 0xa74112401d815a)) (q (w 0x2c40f787f2815b 0x17c3d184550fb2 0x1db408d8b45040a 0xd3400e836311da) (w 0x42db83a50b1a 0x275c3fa401d8fe2 0x8ae03080790292 0x2c40a981ef0075))))) (w 0x1db45a282050fb2 0xd34115836911da 0x112408d83a50b1a 0x8ae000801d08aa))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,567520080482197589),(1,108505372351401571002122260),(2,19275915527383199544349388335835807764),(7,1013398437112578076),(9,15905980557),(12,56830784658962734433836142835762536455),(13,102763306898245296610058265),(14,299612925083645240790670147638),(15,9371648620262064889941),(24,17176234751485921625811517889097838749020796287192451193708564),(27,68009493660596985775947921),(29,58034342988739000245223488),(30,62871706577752443885592712),(32,47521807583999111658370392702410997777),(33,287228385649131817761157406740),(41,20106926453279003920802055338839973908),(43,103064173001319434529439752),(44,544739560931293169295853002820),(45,846786653429897554816993058823),(47,2454463747326589378295916654927897),(50,3083225876911709982244949958737973),(51,3431477246561202905094),(57,132504641470600),(59,583981373029937081151914220967024587382804),(62,1108003168359530648),(64,563016480854827093),(66,14295670937),(73,464187522592008246537294157659621577867337),(74,93696104730989123407650835),(83,631404733040762664413680574487),(86,824241201019953223),(87,3456776133339891872641972057149234950594150404),(90,14429905049),(96,160632553102242524999852142728187121704980),(102,56494644222704111030465741333138128902),(103,16107118657),(108,8301940144665598804116),(110,76170628391214870390865992),(113,16510279703),(114,136905708282069),(115,36573843389496063554936857),(116,47525620721578901624694724067850338318),(122,12953493628),(125,247608864225815885632141148166),(126,2535556242401824443232662807896093),(129,88521290506389),(137,631425893670441575936614187166),(140,140204243296487),(141,544992735355641908),(146,57429843203460139597349006),(153,12885926009),(162,16912425057),(164,725163659088871452),(167,716156463458975889),(172,972863841443692689),(184,7221260810945623479514783197593604),(188,487303957653347351237219317528974858559492),(189,140202632265839),(190,16980123700),(198,846786653429897554816993255431),(199,37479061866046405432672284),(200,68010268698594047796912273),(202,1080973870120894529),(204,106115624075376),(206,93696104703966975552249871),(208,132504104698016),(209,113644635398973983203983413),(210,106110993047604),(212,344406965895083886101792406486083472621589),(213,123705863938112),(219,85772108210197),(222,4605525854735443687072302089335079348677828627),(228,15033426041),(229,762606126775075623240781414445),(232,136905774579798),(233,6957492948538593123541201208361028),(235,136901815607444),(237,1139548156826198109),(238,139100838862996),(240,1148557007965921332),(241,11437260579666835849238),(242,7646755654101112277840274957844485),(245,170157136123470415852999879469866263420974),(246,17282053251296826546188019068156821526),(247,106115154305174),(249,1148553157863202966),(263,27203967239142594794635270),(264,1085473625350602911),(268,69294284817879467326913182124965773362),(273,1144046262251462839),(274,12282151014),(277,37388249441254453045827519699684458550),(291,99139628415845147576139784),(296,38083524784862568542208030),(308,132504104714428),(315,107599010100150317097787465),(318,812120101569158100485777981445),(325,8449622216635707965641),(338,172883549078893677977406285548174340169753),(346,31243389005767659499933859590550784304605716201492),(349,1866199586675493380595453123526664),(362,1085491218744918169),(363,72846340934460285912645768),(364,12913288357932668919838),(365,83568588398613),(367,224306412503116),(376,693273021577830175329086578713),(377,128452353245149422426816524),(383,1148557009576632508),(386,12027736547755672788998),(388,108203214755541699263078479),(393,1013430876934627488),(411,9408924972659309617328),(424,3136320334185749331972),(426,12618036865012607426579),(434,12544200349672429617172),(437,63140865368410444705342629295335899156),(438,1148524019664019609),(444,990910679573102740),(448,93694961032856553415680031),(452,12617996333166656798742),(455,1906764406486890619787100750528520),(458,999917878962077846),(461,1013428127551529110),(503,614085967227608350223638904980),(505,1148557009174192350),(506,99135754559057272326660164),(511,102762974739760578751537172),(513,8302007725051375820960),(519,1837521980522930254),(522,240188478467466595579633975340),(534,1139531116677685405),(541,1148557009375371469),(564,968384431072133268),(571,628941550262556261794629034137),(574,933443362874238885030605004807),(586,594277715680523896082900647952),(593,140204713124072),(597,1121526065158463684),(609,108203214755541699262930991),(610,7261830582517546880698291272990726),(612,140203907670214),(614,1071984270166859976),(629,136905574113509),(640,136904567431369),(649,130307430351045),(664,63478060475118013780952904419869442094),(665,13503584177088541343783),(686,11437508280944943357974),(693,487305287266746058638849256351218436481054),(699,126035018231867610875183154),(733,13208440776058035019846),(756,16712007896),(757,869283245211238424),(761,1022576255735541137062188507191),(763,844310774163060106250831978569),(777,6715425574331791884309),(779,139104060407996),(792,140203706269886),(793,8486322015906839584791),(794,631423777755100336306609701014),(815,213856219611140),(816,2810165),(817,216055242866692),(818,218254266122244),(819,1144046255204180065),(820,126033542186047456325828627),(821,222652312633348),(822,224851335888900),(823,3514711),(824,36572293687334791498874900),(825,3547445),(830,3350793),(832,3547409),(833,213858904293420),(834,20605062413339159585956242541011763204),(841,99437395542479395497361416),(842,3514649),(843,3547417),(844,3186971),(845,3219739),(848,9408852906269715611798),(849,3547421),(850,3514655),(851,3547423),(852,3350817),(854,3252517),(858,3252519),(861,216060075294796),(862,217707194990636),(863,220458121805900),(864,222105241501740),(865,224854020571180),(868,2531609),(869,3121461),(872,3383607),(876,3547447),(878,762599173791374336295316987924),(879,3350845),(880,33853465129440271045066768),(881,38386973832974677473402909),(883,3547457),(885,1012748897858443669405427998741),(887,140200551833664),(889,3285329),(893,3481929),(894,129661131472797063147208712),(895,224307217989731),(896,1783494178157273166),(897,217709342736460),(900,9335137989218249908424),(901,31133566489239492302766102),(906,19275915527383199544317861489042161672),(907,13208413748962578186278),(909,3514709),(911,2924887),(914,8302025743848334500000),(918,140200014692416),(923,93694961046367352297766943),(924,127558852591799),(926,103669742742809814099181590),(927,93696437038111870624899103),(928,2454463747326441678224943078383636),(931,3416421),(932,3121509),(933,3481957),(935,3383655),(937,3481959),(941,14462814868921438027822),(942,963886881912594521),(945,125358553636981),(946,1121531562716569813),(947,1085497267669508272),(951,13208332683068834390054),(955,465525885967551004076928298734546093023236),(956,1824010081726464031),(957,9371972920119111884869),(958,1080989268317249641),(960,8412670170691841892436),(961,103065538357668497993728060),(962,20771479603946580317128939724305834004),(963,3383679),(964,139654889152577),(988,977347096280104984),(1005,7261830582517546880698291272990743),(1034,261366768508411777458722016411404252889152),(1036,54407307144857198919221300),(1037,17176050736783805544670700464887597263286034079613338069164036),(1046,136353804632183),(1056,1049444274347475008),(1065,314471832406338143370275766292),(1069,12618117933655130808342),(1072,9298122900031526633561),(1078,1035953272983052388),(1083,1008925071840641096),(1100,103366958043230825345597513),(1101,103366958043227526810714191),(1102,103367511432038939215175702),(1103,11363577188362450542617),(1104,1098984424098472089),(1105,9408812373322977894598),(1106,3383639),(1107,2810185),(1108,1785005566613209172068741805162504),(1109,2393542236369772647757286555721750),(1111,3689546993467687747588),(1112,693272719272588296476533399572),(1113,9408965508355497394334),(1114,140203706269907),(1115,76473782561672415852331212),(1116,19608019702233996569353263451172159508),(1117,12617996333166656643094),(1118,1148557009912430812),(1119,1148557009039884501),(1120,287233222348656069942127542292),(1122,1148536116774953113),(1123,103366367693365725098336287),(1124,135802303979668),(1125,1139547611097506012),(1127,8302007698110253547656),(1128,9372085504066173517888),(1129,108203214782563847118823494),(1130,1121515614495309896),(1131,1148557009576755388),(1132,8302025742199402438809),(1133,2810197),(1135,1148557007965921461),(1136,103669669072943054303297556),(1137,36573474423088291454156820),(1138,16711876809),(1139,2941271),(1140,2548021),(1141,140200014766230),(1142,3416405),(1143,11363739315200122454036),(1144,118210252169366),(1145,7084117225690567483415),(1146,139104933036248),(1148,9187491976835109216406),(1149,73752777004220180550230217),(1151,1148557009912430780),(1152,136905372639433),(1153,8892344074404938457248),(1155,1121530463204868279),(1156,139104663568468),(1157,3320765255823988736044),(1158,136905574064343),(1159,136905573990583),(1160,1121531563521679513),(1161,9335178538107838931125),(1162,1139548159443738805),(1163,9076901584935490994326),(1164,3088693),(1165,9003024538847128756372),(1169,3416373),(1170,1139543210634780829),(1171,84931429423264009921380372),(1172,2793781),(1173,1785062519713513864012229450694676),(1174,2924885),(1175,19275915564526236647572706930163220500),(1176,1139544858291314836),(1177,140204444647656),(1178,16175112385),(1179,139102986403949),(1180,3088725),(1181,9408924968811891458255),(1182,1139534415481462938),(1183,13489995888),(1184,9335065933273479381197),(1186,1032468592268291441402105470996),(1187,140204444647640),(1188,1139548159779184797),(1189,8892402627796627202245),(1190,132504104714400),(1191,1139546511787131068),(1192,84122773667870),(1193,14429634614),(1194,139100368904345),(1195,103367622126017478889357334),(1196,1139516820409262233),(1197,8523409192380991725769),(1198,127558718496969),(1199,1121531562716471497),(1200,1148557009711120606),(1201,28110661603829374198628358),(1204,7748766872050519959116362566647870),(1205,103367843486943064869191750),(1206,2793801),(1208,93696104730989123407880230),(1209,11437553318590417379366),(1210,2810167),(1211,1139545962031309010),(1212,102762273731957281459183645),(1213,136905574121703),(1214,139104933036264),(1215,8412616123095850721344),(1216,136904701681880),(1217,103366625961301253502320695),(1218,1135039060378394688),(1219,8855464076159572877366),(1220,841837009926003066741935742996),(1221,136904768676053),(1222,93694961032856003525468185),(1223,76171219038349435975893196),(1224,3514697),(1225,1144046255136964705),(1226,130869466852459754039705608),(1227,102762421323925919114084425),(1228,810733700538114069),(1229,136905708339381),(1230,7646755650474334818982092440109076),(1231,1085498367919587409),(1233,8412616117598292582454),(1234,11363577185613537116185),(1235,812122821652252239999162458182),(1236,136905708339429),(1237,139654084689985),(1238,19275996696640531701773554442528407620),(1239,864791196093325337),(1240,93090424309049696622772249),(1241,9335133469123598483484),(1242,17281748995341499385625023305551609864),(1243,2535588433678622982608812165505046),(1244,2793753),(1245,215427259092119380839597547540),(1246,19275672138467955724196192034754838548),(1248,19275672138467955724196192035023298582),(1250,1148557009711120574),(1251,103367511405016790554009622),(1252,693273020434118520414937350149),(1253,1080962873125511220),(1254,125356406153333),(1255,1121531562716471449),(1256,136904768561305),(1257,9076811516241478590614),(1258,720660063086346249),(1259,1013420427815624852),(1261,1144019866857775168),(1262,136904768757913),(1263,9372067513305284984928),(1264,1080963974516187190),(1265,93998262389909286474366996),(1266,886400735498763035596462563379),(1267,68010194889103605864071327),(1268,134155989721293),(1269,68010194893611054185111712),(1270,2089303616435324894044796683001881),(1271,6896645719727638112269359454502980),(1272,1022571721747150195846537592854),(1273,812122821762932697843678453768),(1274,102763306749625409194074141),(1275,2353017036080536666313911580565512),(1276,9408979012007084171447),(1277,2393611563733162676467502080507924),(1279,9408965512753745215647),(1280,102762421305909871135719444),(1281,6896583826352857004366684597256212),(1282,1121531562515243209),(1284,19275996696640531701773550594036367368),(1285,1013431976446263389),(1286,103669226351078687398985736),(1287,9335065929974206242976),(1288,812120101569158107083049582600),(1289,103065206253218178899132484),(1290,103367511432038389325045782),(1291,8302007728900270194847),(1292,8892344072205848141984),(1293,102763306808172203745714201),(1295,13909268418326325411862),(1296,140204242903223),(1297,17114341559),(1298,869283245211238428),(1299,8855401035659521876039),(1300,812122821762932697843544236040),(1301,130857387614406),(1302,140203706351847),(1303,1085494519158988998),(1305,9335065929974743187604),(1306,846786653983331405525146026057),(1307,136905372737737),(1309,140200014766233),(1311,139654890127481),(1312,9298185943824139460677),(1314,16711590036),(1315,136904768413877),(1316,139104396026052),(1317,29319587378422851043532822),(1318,16711868629),(1319,1148557009710989502),(1320,566272232668289785576306539889152041304137),(1321,93696104843582412694151187),(1322,1107991623487447190),(1323,118210453495967),(1324,1148557007630377119),(1326,7646760601025529179849719768604697),(1327,9408812373322977894601),(1328,1139528917520589001),(1329,36573474445607390108893204),(1330,767558489956262898957153460249),(1334,886400735277397600364078424137),(1336,139101174407316),(1337,113944505377854945593819144),(1338,20106967047813607907177487843408920584),(1339,9408924972660920287408),(1340,107598678076773038438522948),(1341,139104597057717),(1342,16980123829),(1343,107598678058756989990314020),(1344,1148550411634589886),(1345,1148550411634532553),(1346,13208413748962577801223),(1347,1139548161054572653),(1348,129660541032845124865015828),(1349,113945095817806883876028424),(1350,1085491218207907997),(1351,9408979023553701355727),(1353,126034796735813694035361812),(1355,126034796825896133218549828),(1356,1085473625686147217),(1357,134153372082204),(1358,9335160520959879397580),(1359,138554572021825),(1360,1148554810553598168),(1361,107900909459610304393134148),(1362,1148538315999994054),(1364,139102516584605),(1365,140204444623079),(1366,136905573982361),(1367,69276749578340),(1368,8302007728900203421856),(1369,67102983767833649421140112),(1370,9187451443338951557268),(1371,1139547610023387289),(1373,1121531563521876121),(1374,8892375604549595537584),(1375,1148554809546907801),(1376,108203214796074095909396553),(1377,30225949719762040749342724),(1378,16912425025),(1379,17115859209289541455071325853751853129),(1380,136905708413157),(1382,1148557007496159389),(1383,1842020078028251140),(1384,75264709114053204440055960),(1385,2576153250166027710283027342082068),(1386,1148557009912316094),(1387,1139540463198052540),(1388,8892393620598513279152),(1389,19275996696640531701773557191911440404),(1390,103371385356380809277906966),(1391,102762421346446116274118676),(1392,1013430876867518665),(1393,8892344075504450085024),(1394,8892344075504382976160),(1395,103366404595866019574505497),(1396,3088695),(1397,8302034753247350628505),(1398,693273020434118519865450110998),(1399,693275741697858329887904022548),(1400,103065206037019005284663316),(1401,124523824063861177390399544),(1402,8892344075504718635209),(1403,8892344075504718184593),(1404,1148555360108077278),(1405,9187491964736656031892),(1406,93090424349583742737989661),(1407,1139540463197888669),(1408,1139543209829179545),(1410,7969862721992052097172),(1411,972888030699503764),(1412,9335178535359059861661),(1413,16174882992),(1414,16174883009),(1415,1148550410023714975),(1416,72846304040972138493558980),(1417,9335178535360469246045),(1418,103668635911130597608833044),(1419,1121518367436087446),(1420,9408961008055680172233),(1421,215427259092119380839597580313),(1422,767558489956258394258014412822),(1423,93696437024583479422345241),(1424,1139547611432919193),(1425,9002984002601856114836),(1426,8302034753246813757597),(1427,140204444549301),(1428,9408852906269245431953),(1429,1139547610493419735),(1430,1121530463204942039),(1431,1139544862318461157),(1432,8302034753247350349981),(1433,1139543212782321861),(1434,693273021061321329719944331281),(1435,77078245480486929828659406),(1436,77078245493997728710770894),(1437,762608847411554062319732629524),(1438,1139548160853319900),(1439,93091568025198314727579668),(1440,9408852908468268695711),(1442,13872496536164938457144),(1443,19275591001400993670946697155134767124),(1444,9408852908469007302810),(1445,139104932864215),(1446,767561212105432901075004178454),(1447,16712081624),(1448,136905573982409),(1449,75264192569184845861290136),(1450,103669669163025493486485572),(1451,5645383799923615981623),(1452,616563660990074482535658275016),(1453,9076798003793396162710),(1454,107901094044160026238189624),(1455,136905708183705),(1456,59155777881102248614636357660047024196),(1457,4650168178185767948605416452004964240816775205),(1458,16711753881),(1459,1139534415213011140),(1460,1148557009039925461),(1461,124825944730198607066185798),(1462,1139547611433148647),(1463,12147916900),(1464,972888031169290390),(1465,1013420427815624854),(1466,586853704731496090487578239174),(1467,84628017489329076144701465),(1468,1148550411701772486),(1469,1148550409084133536),(1473,136903627710645),(1474,1842018980395655174),(1475,1080990362527146057),(1476,113643491687322916674248729),(1477,56830784658964547859598668365763633174),(1478,959377232287178900),(1480,127008962560183),(1483,1906761930002459846718472539512863),(1484,136905774579814),(1485,20106967047813607907177487843408920596),(1486,1148554810553540761),(1487,881448370657337264749968695332),(1488,1148557008301646014),(1489,869299194304913561),(1490,1148557009375518910),(1491,136903627546777),(1492,136905708437745),(1493,130306356609221),(1495,9076843046386605293767),(1496,8892344070555641061533),(1497,136904768659609),(1498,113643491678315717419524149),(1500,136905574121655),(1501,9187586568371679535305),(1502,8892344074403931488409),(1503,626470203840285489743847989396),(1504,9335178535359395365021),(1505,8302025743848468652185),(1507,136904768757975),(1508,136905372655829),(1509,139104932782233),(1510,9335137996365679403184),(1512,140204713124056),(1513,17114734823),(1514,16577429685),(1515,1148552610657870031),(1516,2454463747326441790823180771172377),(1517,616568799736059176962473820184),(1519,138005421392104),(1520,9335047902374241239068),(1521,139104933036273),(1522,139101979844796),(1523,136905574195383),(1525,16711983280),(1526,2353014557480190524965911041089556),(1527,886400735498763035597200875593),(1528,886400735498763035597402202185),(1529,693282995252875096854754394120),(1531,8892344075504718618825),(1535,113945612209534162084184086),(1536,38084705520614419095715870),(1537,103366958002694580072947734),(1538,9408839397120100843670),(1539,93696104843579114092019731),(1540,8264952076524132671509),(1541,36573843389496063554945046),(1542,8301994206003069091976),(1543,17046675577),(1544,604183656060510382628976263316),(1546,139650191532151),(1547,26296165952668867930267652),(1548,9408965512753745240223),(1549,846786653540582525608260788249),(1551,139104932790487),(1552,136904834859108),(1553,3763342978061292322820),(1554,1121524414682103879),(1556,11812413585),(1557,1121530463204130870),(1558,139104932995255),(1559,1906764406487444022121956890583060),(1560,812120101421584155593287475268),(1561,103367843595028905834700873),(1562,1117009261793714201),(1563,8302025743298779947161),(1564,103367511432038389324652566),(1565,247617931981227831982626873365),(1566,19608019702233996569393809042360705044),(1567,1783478785128718412),(1570,15503646870),(1571,11437373172956055117849),(1572,140203907670245),(1574,1324119320187691014),(1575,547204560013328044837371559956),(1576,113944505377851097101795336),(1577,1062179152141161841785389129750),(1578,8302025743848535761041),(1580,1139547611433017497),(1581,1886474566522255916040699057848324),(1582,9408965512753745158303),(1583,59485346393230877836646685712473702404),(1584,1032467685131204875410242707481),(1585,7969952812676565639318),(1586,11437841561061196996633),(1587,8458014895210186520411667782082585),(1588,68010010412655666762342557),(1589,968384431541919894),(1590,139104060506341),(1591,1148557008301383839),(1593,67963718160773255231715762716331360260),(1594,69519912916717590018785308),(1597,653654104027164259058037366788),(1598,37480242601799905253621788),(1599,34438015136444261848760160815027668764627241697284),(1600,1148557009375518942),(1602,77077913344507011067535505),(1604,16912425073),(1608,762608847153466280123480440852),(1611,98961750958101),(1614,2028463815869179212355103745040388),(1615,93091014645394101443600404),(1616,1022574140041488761575499587639),(1619,37726427271556591028104045687359086459100659359750),(1620,869298094457749663),(1621,138551351042169),(1623,76472970373431441928667166),(1624,9335047906772287815708),(1625,4016402432051002484603970919071768),(1629,3813588057181523260210046841946569308991905813),(1630,8892344075503443116185),(1636,140204242821279),(1638,103064726547790922779271190),(1640,139103792046276),(1641,1148555358832697527),(1644,113944468511401592092008479),(1645,17114341430),(1647,631425892895669318738989457561),(1649,810733705034899477),(1652,107598678058758090038738980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1885734,get4 s1885734 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1885734 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18403c814901ad 0x112411587fa848b 0x844428422b8002 0x1db40d1403b8076) (w 0x1620d1c36911da 0x2e2202cc40d0456 0x192131c3691272 0x16dc1a6822b00b2)) (q (w 0x20aa02cc11b074a 0x110c0a9863f197a 0x98a115c821104a 0x1f7411587a70c26) (w 0x16341a6801d00b2 0x46c0df83a50b6e 0x7600084550892 0xb0202cc3390919))) (q (q (w 0x29243fe422b93aa 0x2004139880504c7 0x9e400080810c7e 0x29244024281803a) (w 0x18fc142c7fd1002 0xea169c27304f2 0x2dcc14086430c7e 0x422481530162)) (q (w 0x1fec00084550fb2 0xee3f880010892 0x3400a86dd1391 0x81c15282b5159e) (w 0x46c1d285b70b1a 0xbbc16f83610892 0x1a5c0008451089a 0x1db447687750ce6)))) (q (q (q (w 0x16dc5c4876b114a 0x31f43d1811b074a 0x1144226844905de 0x20401d801d0002) (w 0x16dc1d2811b00ca 0x1c02006c03b069a 0xd8c034807b0cca 0x28341c3401d86d2)) (q (w 0x32a2032c0ad0077 0x3743e488330466 0x2c406b802300ca 0x1fca032c00f13ae) (w 0x8ec0cc80b18c86 0x129c28b818b0a62 0x1d7c2fa85770dfe 0xa745c28c7d0eb2))) (q (q (w 0x16341a6829f0532 0x71c03c80010c7e 0x1d1c08d8c0b0382 0x2274337878b0e42) (w 0x45a06ec3a50b6e 0xbc1fe804f0096 0x198c39786790842 0x1ec03c8069170a)) (q (w 0x1aa40a380e88097 0x1084394872f0d32 0x1c443548146809f 0xb741fe8331022e) (w 0x12c0128017009e 0x190c06e82bd0572 0x1e403480010c7e 0x1bec39386a70236))))) (q (q (q (q (w 0xe942db889d0e46 0x222c59e8886802f 0xa742bb8b910bda 0xae461d87fd052e) (w 0xd3400b82eb14fe 0x18fc20680810b1a 0x302c0e081c70002 0x1bec39087470236)) (q (w 0x342db889d0e46 0x2fc04887f5074a 0x1943ec800f13ae 0x34030811b00f2) (w 0x190c1a685b7074a 0x5e23c80010102 0x1fd401dc29d0075 0x5c06b8023044a))) (q (q (w 0x18403c800f13ae 0x46c1d285b7069a 0x5e0008643001a 0x1fd2025c0910159) (w 0xb5441f404f96e6 0x13e02781671066 0x229442d80910096 0xda44718713052e)) (q (w 0xd34321863f002e 0x3400083a50b1a 0x5e3f880010392 0x16341a682db0345) (w 0x5c08d83a50b6e 0x19613c8284802f 0xb4c3fa8039127d 0x5c04080010c7e)))) (q (q (q (w 0x3760f787d8815b 0x12c60540e98136 0x1e8c5c4820718fe 0x11e41d285b70b1a) (w 0x1edc52487b28097 0x32741c341178f76 0x81c3b58c0b114a 0x12c20981171712)) (q (w 0x16dc1a6827b04f2 0xd84139811b074a 0x12e000863f05de 0x1edc3d58b0d0f51) (w 0x1e8a08bcc0b040e 0x2443f980e9015a 0x190c31f804b022e 0x3408d8001015a))) (q (q (w 0x1f2200bc0170102 0x20cc42a88511602 0x5c0e480008097 0x2b635a8702802f) (w 0x207c4178b011055 0x5e00b87f081d3 0x18fc112829d009d 0x2d140488297040a)) (q (w 0x22943b6885b070e 0x16dc1a6871311da 0x3408d8001074a 0x275c032804a809f) (w 0x1e4321863f001e 0xd8c1b3827300c2 0x204000858d009e 0xd341d2811b002e)))))) (q (q (q (q (q (w 0x1eaa007c0010392 0x31143da829d1616 0x1c4c04888a5070e 0x6bc16d836714c6) (w 0x190c31f88150f6e 0x6fc000858d001e 0x46c00b805f001a 0x1fc41a685b7074a)) (q (w 0x83c3368218801b 0xfba007c27b04f2 0x4c08640178292 0x32c457f8233029e) (w 0x1f243f0883310aa 0x1e8c0a4801701b2 0xb7a009c06106be 0x79415c866d05d6))) (q (q (w 0x5e3b98991041e 0xbbc00a849b1585 0x4a025c369039e 0x5c025801380f2) (w 0x19cc23e85db0706 0x18dc321873f11da 0x15dc228844d0c82 0x294c3b6834d0c3a)) (q (w 0x79c1c28091188e 0x6d40fd80010c46 0x2ed43ba86d90b6e 0x46c2c683a5001a) (w 0xd9c1078012802f 0x311c048801706c6 0x11443118a5303ce 0x16dc2ed8383089a)))) (q (q (q (w 0xd3423e81b503f6 0x1b6439f876d11da 0x16341d28bb50eea 0x18dc321800d0236) (w 0x18a200bc0010c82 0x72a027c971189a 0x92413586bd042a 0x13c37f823b049a)) (q (w 0xbac63e85f50aee 0x2c412280230582 0xd8433286630d66 0x6d42db807b0dd6) (w 0x1dcc4c887870ce6 0xa7461980910c6e 0x1db447680cd0292 0x11f43b588a51306))) (q (q (w 0x5c60580a3069a 0x1b6439f864103f6 0x16341d28bb50eea 0x1e8c006811b0002) (w 0x30cc14e800f06d2 0xd3423e81b50b6e 0x39c000876d11da 0x2ed43b588a51306)) (q (w 0x302c05183a50b1a 0x3408d81fb002e 0x1440d08494801f 0x32cc07b80f90bd6) (w 0x67418284210066 0x1cbc33b897102ea 0x17d430f86bd0dea 0x328433686650cbe))))) (q (q (q (q (w 0x5410a81930aee 0x734025827305de 0xe0c0098369039e 0xa5c47681b5069a) (w 0x16dc2ed800f081a 0x19cc3b6834d08fa 0x1dd436c873f0d02 0x190431f86370c86)) (q (w 0x22944c180e70002 0xe942c68bb50ed6 0x5c60580a30122 0x3e006811b03f6) (w 0xd8c1b38ca70025 0x260c6058091001e 0x18dc320801701ce 0x23b4452873f0c86))) (q (q (w 0x1dd43b6876b0db2 0x7ec0da8bb508fa 0xe0c000811b001a 0x16dc2c685db069a) (w 0x8a43c14001874a 0x133a006c9f5083e 0x2eea007c4f7175e 0x1be415e40138a1a)) (q (w 0xce1f388e4802f 0x14442498b551805 0x5741f580da8097 0x140c2cf8932809f) (w 0x17e55b880480a3 0x1963e6806f0f61 0x265a040c8e70b75 0x8bc3f940938126)))) (q (q (q (w 0x3661778c7c819b 0x2ea073c50d1855 0x17341c188071992 0x3e654d87f281ef) (w 0x25ea08bc3ed16e1 0x15c1b4411b89ee 0x51e01182bc80af 0x26e4458414f8df6)) (q (w 0x31f20c5c34d06d2 0x33344cb419984fe 0x19bc15a419d869a 0x1b4c36b88ed0d2a) (w 0x146427f84ac8347 0x71e051820e8383 0x30aa0e5c29d1375 0x4460b41e58a12))) (q (q (w 0x22941b484a51806 0x1be437b88ed0e8e 0xd34249829d0572 0x110c5b587448433) (w 0xb842878b390942 0x1f5c112c8b70c22 0x165c1a6840d0832 0x124423b84868493)) (q (w 0x184417082e305f2 0x8c467424d916e 0x16ec15e80910fd2 0xd3413c829d1806) (w 0xae422281c68503 0xa7444c889b1806 0x71e1a685c5031a 0x265c1fa800918b5))))))) (q (q (q (q (q (q (w 0x264438d8983057a 0x2ac3a2874d114a 0x24bc38584a50146 0x165c1a68493053a) (w 0x148447f400984f2 0x2a8c252428585fe 0x191c41942a58b2e 0x31644288bd50462)) (q (w 0x2f444258857169e 0x2b9c2dd87b685a7 0xda438988a50e9e 0x165c1a68279053a) (w 0x223404f804a85ab 0x215c44b877b1122 0x12e2cb834d0f7a 0x267a16ec59715b5))) (q (q (w 0xa745f882b90a4e 0xbbe36981e685d7 0x3140638c7b15cd 0x7f404f86950cde) (w 0x7f409e818a8603 0x24c43e4430580de 0xc1e2d1806100de 0x75418282311065)) (q (w 0x6f4336430d8b2e 0x1a3c15182df0da2 0x26ec4de83f908a2 0x7f409e8c2f1162) (w 0x6f604f85c5069a 0x6f4187ca7d1065 0x1f24186827f0506 0x24cc2bf88571292)))) (q (q (q (w 0x124c2cb850917c6 0xc1c2d1811b109e 0x1b44452881a837b 0x26f434782a10826) (w 0x4f44588c2f1376 0x27c2e2834d03fa 0x1bc49887ce861b 0x12b2198c5a300c2)) (q (w 0x7b21bac4b11756 0x2520f6c2a302ee 0x7f433683010dae 0x164c20b89bc8547) (w 0xfd61188bd487df 0xfe62d188390bc6 0xfee2d18bdf1225 0x103a200ca1306c5))) (q (q (w 0x23b437d89971862 0x2c39087230cda 0xd3400488990076 0x70440b40098b8a) (w 0x2d841b144138b3a 0x1b5c0f143638b2e 0x2c6c18082a30042 0xb7c63e867d027a)) (q (w 0xd3413f828306c2 0x632010c09f074e 0x6361a6899711b6 0x25a2151c4391661) (w 0x1c8c33787530f16 0xa84228852f070e 0x124c1a680928603 0x173455d88748127))))) (q (q (q (q (w 0x194c43a436197ce 0x108632987b6883b 0x20ac23bc3eb169d 0x12261b0882508fb) (w 0x179424ac3eb0ff5 0x1e8c3f885a30b9a 0x200a253c0011006 0x194c06644c18002)) (q (w 0x7640ea88010116 0x168c05f835f17ce 0x2002066c7f10982 0x131e2d18be70c8e) (w 0x13b63a7854517e1 0x2fc26380f703e9 0x1bc00140f78b9a 0x20f43e3829d0b76))) (q (q (w 0x165c1a6883312fe 0x3d607a87f28007 0x140c1ba40f781ee 0x33407b87f0898f) (w 0x2002066c4a70982 0x197440040f78ca2 0x3d42d18be7094f 0x13042d18be701ee)) (q (w 0x2a5a066c0cd0fe2 0x143c200452f8c0e 0x1d3c13c849305d6 0x265c38c86fb0e26) (w 0x14ec1f94531869a 0x146c14484ae87e7 0x71e23f81c68a77 0x14fe2cb827913dd)))) (q (q (q (w 0x191c43c8477111d 0xfac43d45458c7a 0x152e4cd85e90b8e 0x17ae43a8b9d1121) (w 0x194c43c8b9d112d 0x15142a585090bd6 0x51c0c245458b46 0x1bec14e8a410bdf)) (q (w 0xd3442a8c030e46 0x27c28483750be3 0x222c4478033074e 0x18f432388790f76) (w 0x15142d1811b06be 0x124c30384a08c0b 0x164c442877b132e 0x23b43a3837510ae))) (q (q (w 0xcc42b8c030e42 0x1ef444b887b013e 0x17a42e38b99073e 0x168c1a6835f1336) (w 0x14be297872086eb 0x27c13c819d0926 0x1edc43f83b115ce 0x194c4438851144e)) (q (w 0x181e1a683830b26 0x864601854916a9 0x27c2cb8493060a 0x220c520886110aa) (w 0x181c3dd888b111e 0xdd428485030a1a 0xe0c1af85450c0a 0xdd62d1811b069a)))))) (q (q (q (q (q (w 0x15162608495169d 0x22943a786fb0501 0x265c05487130e32 0x93443f840d033a) (w 0x17a42bf83a30a06 0xcc1f58c5910a2 0xe0c2a289ab110e 0xdd42d1811b069a)) (q (w 0x191c30d80cd0982 0x1c840338a928c0b 0xc042988c0303da 0x17141a687b50f3e) (w 0x1c8a033c2790b2e 0xa746018185029e 0xd3403383050fa2 0x19e13c85970486))) (q (q (w 0x258c2068a8705b9 0x1e7c18084930a62 0x27c05180ab0f6a 0x17141a6827900ce) (w 0x1eaa033c5970486 0x168c08d8067037a 0xfc44a4839f0a12 0x15fc5a7835f0706)) (q (w 0x7f44f6406797c6 0x21343d9887d0f9e 0xd7c1f8894900ce 0x2d3c2d1811b0706) (w 0x2f52033cbe30afe 0x1134010414f846a 0xc1461789bd0043 0x53c3e68065027a)))) (q (q (q (w 0x27c0fe83010b2e 0xcc3dc887310e2 0x41a680670566 0x18042d1811b0b8a) (w 0x2d3c1cf8be30486 0x26ca032c5a30382 0xd3413c853f060a 0x131c43f4067874e)) (q (w 0x1b64476855d00ce 0x214460187270e42 0xcc1d3809f03fa 0x1944d588870f6e) (w 0x186c12186470c0a 0x168c08d834d06be 0x19606684c106ea 0x215a0dec13d0395))) (q (q (w 0x7f401987d713da 0x2e643de887b1292 0x2f8c2a28b270afe 0x33426083750a12) (w 0x13b438941cb80ca 0x7b620689970802 0x165c24983a3049a 0x22143bd88570afe)) (q (w 0x2e741f58c59111a 0x892276c34d0706 0xe8c14e81ed83da 0x17e42cb849304f2) (w 0x21cc4d588711096 0x152c281850d09da 0x168c08d834d0bd6 0x1ed41828c748a8b))))) (q (q (q (q (w 0x1ef42fc81ec8abb 0x165c24b834d0f6e 0x7b6249829d04f2 0x1d1c03385490941) (w 0x2b9c10c872111da 0xa7424981ed060a 0xd342cb82790aba 0x19e30085a30b8a)) (q (w 0x146446805110f9 0x17e409e89490f9d 0xcc444281fd1376 0x168c26341ed8f66) (w 0x14414e81ec8433 0x15142d1811b00ce 0xcc10c85c506ea 0x9fc186406786be))) (q (q (w 0x25243e483050506 0x213418385f90b2e 0x19c3d5884f10ae 0x72c2a285a30236) (w 0x3342e2837500ca 0xd7c26080330432 0xe9c5e887bc80cf 0x14341f841ed873e)) (q (w 0x26ac5e88b27060f 0x72c2a281ed00ce 0xe0c1af837500ca 0x19626080cd0b8a) (w 0x21c4298841f0f99 0x20e410c85931142 0xfac1f6887310f2 0x168c08d835f11aa)))) (q (q (q (w 0x19e28485e9073e 0x1ea420f8a8d0f3d 0x14bc2f841cb8f76 0x14c40e5809f15ce) (w 0x9e43ff829d0926 0x72e2e2834d0b2e 0x2a3404f89b70f9d 0x20ec3d9887d0b26)) (q (w 0x8643fa81cb1106 0x168c08d835f0066 0x1fec28485e9073e 0x221a033c5c500ce) (w 0xa020e5c88b0c72 0x22943a786fb118e 0x1841b487130e32 0xd3414e827903b2))) (q (q (w 0x18e442842818b2e 0x18e443f430d90aa 0xc3414088830663 0xd7c01983eb0432) (w 0x168c08d81cb019a 0x18e443a41cb8982 0xe8c186437590f2 0x19c1ba80330396)) (q (w 0x72e06684c100ca 0x124c5ed841f0801 0x1dec2f285930a22 0xfac44b888d110a) (w 0x46c3fd80bf173a 0x152c28685030b46 0x17942e38856861b 0x1434186839f0746)))))))) (q (q (q (q (q (q (q (w 0xd340e5854b0bd6 0x130403280670b46 0x22c5224067819a 0x168c1af80f901e6) (w 0xfc44a341cb8982 0x19c0e5430d90f6 0x12141fc406780ca 0x1fcc11883fb0342)) (q (w 0x21020e5c509169e 0x2f54118883d0502 0xfac62c85e905a6 0x46c06680010066) (w 0x19403381cb0b46 0x17dc29f42818982 0xd7c10c884b10e2 0x168c08d8873069a))) (q (q (w 0x20e429482310803 0x1714140887310ea 0x72c2d1811b019a 0x13045b2806500ce) (w 0xe7c1d182d28503 0x19c2608b650502 0x1ea4001883e8503 0x1840ee8231046a)) (q (w 0x8643ff87fd05aa 0x168c08d803306be 0xfe2001c033061e 0x14a411884010a1a) (w 0xc43988751072 0x72c2d1811b0b8a 0xe8c47287aa8007 0xa04001839f074e)))) (q (q (q (w 0x19c03284c1019a 0x86427687fa8007 0x46c1af8b650bd6 0x8920eec1cb0b46) (w 0x165c249819d081a 0x20f441d85f9053a 0x29f41a6884512fe 0xd7c10c85a30236)) (q (w 0x72e0f681cb061e 0x14340198b2710f5 0x7743d1809f0396 0x171403280670006) (w 0x2012001c4c1019a 0x19e00180658c76 0x225c0e5c5c71751 0x14c20eec655153e))) (q (q (w 0x215c44284190b26 0x171c5cc8bdb112e 0xe842d185091336 0xd7c5b28219017e) (w 0x7b407b880483db 0x7b62d181dd0b8a 0x171c284804b1109 0x8641f885e50bd2)) (q (w 0x168c08d838306be 0x8962e388068097 0x7b4025850d1336 0x11e426080cd00ce) (w 0x2322025c0030742 0x1fcc11881a101a6 0x74a033cb4f17c6 0x22642cb82790462))))) (q (q (q (q (w 0x221c428887f107e 0xd7c5b2821900ce 0xe842d1811b069a 0x34e53d87f280cf) (w 0x7b632481d38b46 0x165c4aa801f0a61 0x2c9c5cc8857110a 0x8641d0850917c6)) (q (w 0x71a00fc35f16ca 0x1c6400488a50df6 0x265c0c680a30e26 0x124c4aa8249033a) (w 0x289c43f85f904f2 0x19744d5888710a2 0x168c2e2834d0706 0x2605f83a108f2))) (q (q (w 0x9244d3896d132d 0x17e44aa832b0926 0x20f441f883b053a 0xd34419884512fe) (w 0x2453d83a10b46 0xd7c5b28219003e 0x7b42d1811b0b8a 0x33426080030096)) (q (w 0x2f544d588d08013 0x17945a78bd1003f 0x27020e3c5a307e2 0x165c0a787d70832) (w 0x53c0e08884829f 0xd340e9814303fa 0x1ef404f83a10b46 0x14344cd8b27003e)))) (q (q (q (w 0x12c0f68009038e 0x334260800308f2 0x300a001c38306be 0x26249819d0a5e) (w 0x1b643a989e503cd 0x171460187270e46 0x156c16684aa803f 0x8ec293801e8097)) (q (w 0x7e2e38ad512c2 0x2d8a001c0030fdd 0x300c385872111da 0x9e41d1859b069a) (w 0x70c25240cd8926 0x23b43a3857706d2 0x1be42f7414f8b36 0xd34249829d029e))) (q (q (w 0x70e13c83a30006 0x311a0e3c16f1255 0x20ac121889f11d2 0x16ea0e9c8910f6e) (w 0x1c6c15a41ed853a 0x1b1c36688a50d2a 0x92604f889f046b 0x21ea140c5790961)) (q (w 0x143442742b58c7a 0xc2c01842cd89ee 0xb4e1a68ac68063 0x2262187c92915f9) (w 0xfe61a6827911c2 0x9e4195829d0009 0x327c4854005869a 0x100611e823f1246)))))) (q (q (q (q (q (w 0x311a252c8a70571 0x144416e44c78db2 0x106c208890a89db 0x126e24d83688a5f) (w 0x224a29fc19b04a1 0x180c25045458c7a 0x9e4066819d0a93 0x1c843a3859b0926)) (q (w 0x722a5c34d1806 0x23b43378cbb00b6 0x1b4c36b8453089e 0x10c1208381172e) (w 0x7dc110859b069a 0x7dc18789f4803b 0x166c5a3405b836a 0xe0619f8490861f))) (q (q (w 0x1c7408886d91319 0xd341b389fb137a 0x157604d80750b36 0x1fca2ddc5cd001d) (w 0x17de40385ef8c7a 0x27fa301c3e71205 0x171c5f382590af6 0x181614b8b7884b3)) (q (w 0x181e26084770f45 0x300c1c686051051 0x182e12c87f08c0b 0x227c18782790469) (w 0x17140da809f0c33 0x13042cd834d0c16 0x2b8a305c00300ea 0xc41b3461f87ce)))) (q (q (q (w 0x1a5438d8ae71872 0xc636386cd114a 0x20842e2809f113e 0x166c1a682210c16) (w 0xc03a82590c36 0x182e26084650c3e 0x1d42cd834d0c31 0x186604f81b50b8a)) (q (w 0x181c4d7860b0fe5 0x130400181bf04b2 0x1d1c2a446078bee 0x14c42498a510386) (w 0x1eac3da82790b82 0x167c0198aab0f66 0xc2cd834d17ce 0x70e26084770a12))) (q (q (w 0x1eac3378add0c3d 0x1cdc054801d0dae 0x1e9c2e281f7036a 0xc3d487a10386) (w 0x181c2fb84c108ee 0x188609b80c48c17 0x319c2a586910fce 0x1896101822100ea)) (q (w 0x14409b8b151805 0x1d41a686250fca 0x9e418740518406 0x38c028856910da) (w 0x88403a834d0706 0x6e463940518406 0x229416f81cd0506 0x10442298923128a))))) (q (q (q (q (w 0x6e6348868f0836 0x170406289bd1172 0x2134427809b026e 0x88410180510fc2) (w 0xc03a859b069a 0x20f42e0854a80a3 0x23cc312c83b1066 0x167c0198aab00a2)) (q (w 0x171c30d800317ce 0x182c30384c10bee 0x7342b486048c97 0x1a443478923114a) (w 0x1f7404d8137018a 0x1d42cd834d0c32 0x30f4221861e8c0b 0x30e2331c7dd1042))) (q (q (w 0x187c4528443013e 0x10c44f87e10d8e 0x187e03a859b0cc6 0x1b3404d81371511) (w 0x15a42e281cd0fba 0x166c11086050c3e 0x2aac41e461f80ea 0xea331c83b0a96)) (q (w 0x20f40b9802b04f6 0x1b0462486ab0ef2 0x2694623824b0d06 0x198c24b82350346) (w 0xd3430c821b044e 0x106c04f80750b36 0x86e00185c50aba 0x103410d86031065)))) (q (q (q (w 0x207c3ef85c50aba 0x182c32589af0c3e 0xc0df85f70c0e 0x201a2aec4c10a12) (w 0x2dd456c46038c7a 0xe341328297034e 0x2a8433786e50b3e 0x1ee436b86d10686)) (q (w 0x1cdc12080a90f56 0x1e7c0a687a1003a 0x17140fb81b500b6 0x1ea40e182210f4e) (w 0xc000834d06be 0x130423b850908f2 0x16e2fb855d025a 0x27d401689950e39))) (q (q (w 0xd3430c87c50f1e 0x8ec13241a780ea 0x32c08089ff009a 0x1b9c34b86a30af6) (w 0x107c1f3871d1542 0x1f143c7882113ea 0x13611080750b8e 0x32e5bb86c9113d)) (q (w 0xd3411081a7009a 0x107c04f89bc809b 0x26bc02687c7103e 0xd3412c814d02aa) (w 0x4b4284859b037e 0x2aac028404d80ea 0x186c5f3859f0066 0x22ea080c4c10b8e))))))) (q (q (q (q (q (q (w 0x229424381cd0886 0x1a44347840d1246 0xf9c1a180c5137a 0xd343ee88210136) (w 0x32e06580750b36 0x88410181010c0a 0x40626085090006 0x167c0198aab0c49)) (q (w 0x7ac06541a797ce 0x106c208824b08a6 0x17144558c2f0436 0x69c4d7881f137a) (w 0x13408087df0136 0x4b42fb805b00ea 0x166c0df834d0aba 0x201423c84c10006))) (q (q (w 0x140c2cf8bb8809b 0x18f4329889080b7 0x211431c883e8197 0x1ffa080c04d0196) (w 0x69e06d80910a96 0x69c0ae86530fa5 0x1fd4001807900c2 0x10841f585e909ee)) (q (w 0x130402d80330ffa 0x221c2498a50834f 0x9e41b488ed0ca6 0x1ff40e1c59b069a) (w 0x13dc5ce805b03d7 0xcc0ca83eb0bd2 0x130400181a70842 0x17a427b87fe834f)))) (q (q (q (w 0x92e210821b87d6 0x3084443827909d9 0x92a12cc4f7059a 0x69e26081a70b82) (w 0x17042498a9714a1 0x14442f484f7107a 0x20ec4bf83eb173a 0x69c3d4883f1066)) (q (w 0xd34019805b0202 0x13426080030b36 0x152c048804e8203 0x1e403088870fa6) (w 0x21fa027c1950ca6 0x13e001804f0ca6 0x69e2e085c51051 0x69c02781eb0329))) (q (q (w 0x2afc01985e909ee 0xc26083eb173a 0x912027c0cb0842 0x2a416e8a090046) (w 0xa742a584930122 0x210441e897f0a22 0x20cc2f484f70a06 0x207c01983eb0b8a)) (q (w 0x40402787a9107e 0xc2cd8001069a 0x201402684790982 0x23ac048854a809f) (w 0x186c2e68051110e 0x1ce2080c00310fe 0x13dc08d8bd7055a 0xcc02d83830202))))) (q (q (q (q (w 0x13406586530982 0xcc0268195009e 0x317402841018982 0x1dec5dc857b0b76) (w 0x16f42e0830f04b2 0x80c08085690aca 0x1341a683830442 0x1734001804f00ea)) (q (w 0x146260803300b6 0xb7424985bb1079 0x20fc41d897f0a22 0xe0c02d803300a2) (w 0x1d402684c1069a 0x27fa028c003009e 0x1fa42bd86d118ca 0x227c0218aa10d8e))) (q (q (w 0x20ac2e3850d07ce 0x2fc2cd81d310a2 0x42a021c65300ea 0x18644f040ed81da) (w 0x922080c0030442 0x10a085c0750b36 0xc11084c10202 0x17141a680308087)) (q (w 0x10c3f94031813e 0x13402781bf135e 0x131a021c00300a2 0xda40c5871d04c2) (w 0x166c1a682790c32 0x22aa026c20300ea 0x2012027c1370482 0x105c29840438086)))) (q (q (q (w 0x166c31e887b111a 0x170444640518006 0x21ca028c0510b7a 0x15240a741018caa) (w 0x14c42498a510e8e 0x16ec02881010b82 0xd341c182b304f2 0x2f9c28480030b36)) (q (w 0x19543dc40518982 0x14242f4800100a2 0x195443840518982 0x146260805b00a2) (w 0x14602886550839 0x11143ed82770159 0x1d3c3a580ad888e 0x152c249829d05a6))) (q (q (w 0x20f438987190b82 0x105c41985bb132e 0x1ea441c883b16ca 0xc1a6838300a2) (w 0x130402d81df0086 0x15a40e180ca80a3 0x2b4418785e50a12 0xacc13c85bb07e2)) (q (w 0x17341a6838306be 0x88403a80bf0982 0xad2065c0030406 0x6e406241018caa) (w 0x26c09b8c3d137a 0x17040808cc90fc6 0x1d42e6859b069a 0xc32a82030442)))))) (q (q (q (q (q (w 0xb240c241018982 0x40443981958e72 0x32c425850d11ca 0x195443886550982) (w 0x1f7a065c4c100b6 0x29c66489fb0896 0x18ec2e081df108a 0x29e41c84170b9a)) (q (w 0x13dc2dd81950bd1 0x1d406580a7107a 0xc2cd838300a2 0x15aa028c0430982) (w 0x1bdc16c814f0e9e 0x8c15e803b0df2 0xc3c5c282450e76 0x124c048863d0156))) (q (q (w 0xa740fb81b5003a 0x209443982790a96 0x8841a687b11096 0xbaa00ec1a70006) (w 0x195400e403b8a12 0x2d9432a87b0803b 0x107200ec4c1003a 0x7432a82b51556)) (q (w 0x171c15a401d8982 0x21c4281859f0bc6 0x32e28189a8814f 0x742608655014d) (w 0x18f4018889e803b 0x1d44d78655104a 0x166c0df8221003a 0x7602880430006)))) (q (q (q (w 0x28c61f816f0cc9 0x152c1698277054a 0x17140c682790926 0x105c4cb87190e96) (w 0x2aac4c24031869a 0xc441e863b108a 0x20e4028881f0006 0x1ea45b288330086)) (q (w 0x276a053c01d0982 0x20ec2cf85e30b8e 0x130400080a71082 0x29e021801d1072) (w 0x27c1f7848113f5 0x105c0538075135e 0x7440f88390b8a 0x166c0df834d00a2))) (q (q (w 0x17c200ec0430006 0x222c2e6850901c6 0x16c1c18b650b76 0x21e454f801d0982) (w 0x743dd88430086 0x120c252889880a3 0x77444b809308f6 0x21e41a6829d0c92)) (q (w 0x20bc2e288430086 0x2d9442a827900a2 0x14600e84c10f76 0x192454f8aab112d) (w 0x10c43c80511116 0x146260801d1086 0x171c049c649112d 0x220c281859f0bc6))))) (q (q (q (q (w 0x10c43c84c100a2 0x223a028c01d1086 0x2b444458509000a 0x13441785cd0b76) (w 0x13042cd83830566 0x74421804310f2 0xc0288075017e 0x38e2258c3c814f)) (q (w 0x38c3f58cc90125 0x1d402188790b82 0xc42180510406 0x24e260801d0b9a) (w 0x239404981951115 0x7405388550a1a 0x111420040938982 0x22ac348827f0616))) (q (q (w 0x2ddc0c589bb185e 0x24c41785c5013e 0xc10180750b36 0x21e442180510286) (w 0x1052049c043003a 0x111410e8217047e 0x42c45589bd0616 0x171404f89bb185e)) (q (w 0x24c441805b105e 0x14403a82030286 0x10c00e88791086 0x1304001859b069a) (w 0x10e47287f4803b 0x18e43db40518f72 0x13dc4ee87a28127 0x1c52053c7ff0ff6)))) (q (q (q (w 0x2bec06f80610046 0x1e8c071c3eb02ce 0xa7413c859b069a 0x29c2e0854b0122) (w 0xc00080510ff6 0x2dea053c4c1003a 0x17a444681f301a2 0x16ec44385090c76)) (q (w 0x221a068c3830b9a 0x20c2080c50909ee 0x28520c6c8291556 0xdb43f386330896) (w 0x2aac4034195911a 0x18ec0c685c5032a 0x1c4c06888a5035e 0x194420b82b3132e))) (q (q (w 0x130400e8801069a 0x30fa068c0a70ca2 0x2b4169418d8d6a 0x124c018829d0a96) (w 0x1c4c3a780030b82 0xd344cb87190e96 0x3445a94031882e 0xacc32880310202)) (q (w 0x11e4260838306be 0x2d943fa4031814e 0xc4056c7a3014f 0x6bc0c140318982) (w 0x1fa20cac50901a3 0x26c288898703de 0x152c16e8ae70122 0x125c2e08493053a))))))))) (q (q (q (q (q (q (q (q (w 0x9e41b48713114a 0x6e603a859b069a 0x9420e1c6391055 0x7a40cd8111044e) (w 0x311c5bb889f1872 0x17140da809f03f2 0x1c7433986970db2 0x3a0e9c713114a)) (q (w 0x6e43ff800f8b92 0x741c182b3032a 0x6e600180310982 0x9c20eec5090305) (w 0x65400e41eb825a 0x6e43fa41ef8982 0x7ce01987fa8373 0x199a0dcc4c10372))) (q (q (w 0x194441542178c76 0x18ec10b8a2303a6 0x6e420b836703de 0x166c1a6803100ea) (w 0xc600e825f0006 0x6e643884770f65 0x213210bc9df0f79 0x1ff2120c7b316ca)) (q (w 0x140c198424580b6 0x21c44ee87b28493 0x24c4ee83748497 0x130401881ef0492) (w 0x90428185e88127 0x140c3fe42418f72 0x178c2e382168493 0x24c124824b0b3e)))) (q (q (q (w 0x18ec049c0310982 0x7bc328887e842f 0x199a124c0930062 0x140c2cf85e30b8e) (w 0x24c0f784c10492 0x28941354093842e 0x8a40f7c23b049e 0x68c30c81e7042a)) (q (w 0x85e0da809f03f2 0x85411481ef188d 0x85c0e141ef8346 0x1ff4281805b01a2) (w 0xc4260801d0b36 0x16f4001809300ea 0x21c4019884c8387 0x20940198820842f))) (q (q (w 0x7e40f7810a8493 0x85c02d8249013e 0x742cd85bd0386 0x24c03a80310982) (w 0x4b413541c38006 0x26ec10a81ef8476 0xa7430c81a303ce 0x22340da809f03f2)) (q (w 0x46c6158933034e 0x1ff4281859f00b6 0x215a0d3c0750b36 0x178c2e3887b0066) (w 0x69c10b85030b3e 0x130400e80030386 0x209a0d3c0930062 0x17a428188851446))))) (q (q (q (q (w 0x30ac2cf87fc8387 0x74c0e183f10a1a 0x11e420b83670c76 0x24c05f8075034e) (w 0xd341c1835f0062 0x7412f80030b36 0x130200ec8050982 0x741d1839f0086)) (q (w 0x22bc00582bc803b 0xc3c38c821d0df6 0x6d42cd892b06d2 0x8740b9400b83ee) (w 0xd9a018c1cd039e 0x23b457e83690332 0x1a12021c59b1246 0xda41b3838d002a))) (q (q (w 0x23b43378afd039e 0x79c36986d71246 0x560da859b069a 0x2272049c283038d) (w 0x3ec4d841998e7a 0x80c03a859b039a 0x90c02182ee81f7 0x6d41a68451089a)) (q (w 0x7dc5a641a783ee 0x90c00a41c3836a 0x560fb85c5089a 0x227a0e3c30b01b1) (w 0x66413087270ce6 0x80c03a8c2f1872 0x74e04f81b50b8a 0x4f457e86c916ed)))) (q (q (q (w 0x227a128c1b50406 0x8fc49186c3043a 0x26f4348840f047a 0x50c57784471156) (w 0x63e0c9818e843b 0x8f620c813f1379 0x26f434880d91525 0x69c00a4259818a)) (q (w 0x1e9a0d3c09f002b 0x1eda132c82508fa 0x9fe2ce8c2d06c2 0x46c2f483eb10e5) (w 0x3094152c7a30507 0x1b5c337838d1806 0x16741a683830386 0x1d413f82650b7a))) (q (q (w 0x52424a80da8387 0x5263d1807900c2 0x7422a81c30122 0x130400180750892) (w 0x1e7c15187a08387 0x2d3c42842b59812 0x1ee415a8b650593 0x740df80010386)) (q (w 0xc03c80750982 0x70e22a84490886 0xad64148ab710e5 0x70a166c3eb091d) (w 0x2a40a441c38c8e 0x70c12181990122 0x9940fb85bd036a 0x1d400e84c104fe)))))) (q (q (q (q (q (w 0x46c15a41498006 0x16ec3da41c38b3a 0x125c2bf824c856b 0x9042f2884b1962) (w 0x9063dc859d16ca 0x20a20a4c6470291 0x522169c1011772 0xca401741498c92)) (q (w 0x19dc16f82bd0572 0x10c32f866d0df2 0x6d4107800b0126 0x1ee4164400b83ee) (w 0x28c1c2800a805f 0x114422680150156 0x743008003069a 0xa0a021c1490b7a))) (q (q (w 0x12ec4b940938202 0x1b643c585770c52 0x1c9c390866f0bea 0xa7418089830016) (w 0x66405580a30126 0x7dc121802f0086 0x2fc5b28489036a 0xc2cd8001069a)) (q (w 0x74260859d0c02 0x992005c1490b7a 0x130400e827f0086 0x9cc52489a2805f) (w 0x10e2cd88ed06d2 0x404051cbb90fe1 0x7426080ab8b3a 0xda409e80d885b3)))) (q (q (q (w 0x1c8434b88ed018a 0xd3460188c10e4e 0xc206cc2030b36 0x1ae426285730926) (w 0xaf4015866b0d5e 0x1c64339874f0df6 0x83c1b4871d0e26 0x25c04e82030b36)) (q (w 0xd3416c829d01b2 0x5242de86010006 0xbc2268451003a 0x1804001802f034e) (w 0xbe00e81490b7a 0x2aa005c00b0f45 0x16c43f403183a6 0x10c41540ab985a))) (q (q (w 0x23b41b482790156 0xc414e83870e42 0xacc017800b03a6 0x74001859b069a) (w 0xbe0a485bd0982 0x173443a801310a1 0x4e124859d185a 0x2c00981a703a5)) (q (w 0x16f43008003005e 0x2e00e84c10292 0x16ec05583f905a5 0x4e159859d0706) (w 0x214c413840d1679 0xb4c2bf829d07f2 0x11242ce811b0bc6 0x2a017c82b0a12))))) (q (q (q (q (w 0x2d943d3400b8c92 0x14345dc40319042 0x70c15a87a68087 0x69e2ce811a8293) (w 0x70e3dc890f0061 0x992005c6470015 0x1d1c1b1420f84fe 0x33439085ed11da)) (q (w 0x9e42e0834d1806 0x17b41b140cd8926 0x53e4768747029e 0x1dbc469852d02f1) (w 0x124c066814f0ea2 0xa742e0834d04f2 0x171c62c417980f6 0x9144188613104a))) (q (q (w 0xacc0a4859d02f2 0x9961078383037e 0x1d444d3854711a5 0x124c16e814f0df2) (w 0x2e743d9427f84f2 0xad602d888510e2 0x20c44128b9d0f4d 0x83c132827f056a)) (q (w 0xe0c0a485c1053a 0x996159859d069a 0x2ee44188c811055 0xad62ce810105a6) (w 0x4dc2278aed04b1 0x21cc63787e70136 0xd341c185bb111a 0x80c03a86010b36)))) (q (q (q (w 0xda4181871d0d2e 0x223413c85f91672 0x1fc402d85bb10fa 0xd341c182b50a86) (w 0x110c03a82b30b36 0x1d4435c87da84b3 0x53c04b809d0cd6 0x9e424980cd02de)) (q (w 0x1d42cd834d125e 0x1fc204bc29d0b82 0x9942ce80970156 0x113c22980d8813b) (w 0x1fc206cc0750136 0x36415accaf00b6 0x170414e809d04fe 0x1674300834d04b2))) (q (q (w 0x1304005826500ea 0x188204ec003003a 0x31bc3f340d98136 0x1fc42dd888d10e6) (w 0x3ec1fe866884b3 0x9ec13c829f0d0a 0x229457e83690712 0x1a44347892311da)) (q (w 0x30f406c89bd0ad2 0x166c1a6809b026e 0xad206cc20300ea 0x27406c8259012e) (w 0x1804001838304ca 0x2c00e84c10b3a 0x1974080409d8566 0x3ee2ce8bb901b3))))))) (q (q (q (q (q (q (w 0x167407d811b1051 0x4060bc880081f7 0x1fa2055c65d0155 0x1422588911476) (w 0xfc4055810107f2 0xd7c61685cd0bca 0xacc2ce859b0706 0x9fa002c0fb08f2)) (q (w 0x32c415882702f2 0x1441885c71752 0xa742e0859d069a 0x1304001809d01f6) (w 0x1fd2002c00b003a 0x2ae5dc809d8a1a 0x39c41040fb8b3a 0x13042ce800501f6))) (q (q (w 0x1ef2002c00b003a 0x21ca073c87b18b2 0x1e8c07dcb9d0236 0x4062ce8b9901ce) (w 0x9fc21c80790fad 0x140c14e8885049a 0x17ac2bf85e910ae 0x39c23b83eb16ca)) (q (w 0xd341c1887b0f7a 0x149c4b040e78b3a 0x1d444c18bf10886 0x124c13c814f0e42) (w 0x171c2e2859d069a 0x32c4384137853a 0x1e8c12cc5c7173a 0x1ee42f2429f826e)))) (q (q (q (w 0x40407385c7053e 0x4062e2859d0002 0x128a14fc11b1119 0x4042ce829f01b2) (w 0x7426080050016 0x51c06b40d98006 0x3340a780910df2 0xa741a6849304f2)) (q (w 0x1d44287803a828f 0x2c403403b8df2 0x2ea432e887e856b 0x4dc2e380cb0b3a) (w 0x1408080d9056a 0x1304001801d0016 0x2d9432e885081b3 0xaf62ce85c71752))) (q (q (w 0x1e8a16cc65d0f6d 0x40415a80d9057a 0x1400584c1003a 0x9cc0c540d98006) (w 0x140c62382610962 0x13430c88850346 0x166c15183e710ae 0x110c03a81f70b3a)) (q (w 0x1fb412887d703a6 0x13604f85c5009e 0x17142cd834d0439 0x27c0e9807503ee) (w 0x404026887a8203 0xffc0e38ae6809b 0x23b4337836906ce 0x8ec62386d30dae))))) (q (q (q (q (w 0x40402685c7149e 0x1d40e982510886 0xd34005800501b2 0x7430080030b36) (w 0x140c4ee40058982 0x914005c827104a 0x21c200ec59d02f2 0x2a026c0cb18b2)) (q (w 0x7413f804d0b9a 0x9942de820f069a 0xe0c1598149053a 0x2e000859d0386) (w 0x16c16d827f0f65 0x16f414e800b0f4e 0x83c15982650292 0x41a683830386))) (q (q (w 0xfc4487400b8b3a 0x9e40a7401d8f4e 0x191407440d98926 0x3643fe805b0f8a) (w 0xa7444c86e30e42 0x11242ce8601069a 0x1914169405b8b7a 0x16e2ce811b00b6)) (q (w 0x22643ed83270319 0x1be439087510572 0x124c066827901b2 0xa742e08003069a) (w 0x30ac28187ff0ffa 0xd7c159801d00b6 0x11e42ce811b0706 0xc2005c0030016)))) (q (q (q (w 0x2e2ce800b0156 0x25640d7864510fd 0x200200ec83b0f9e 0x7432280318382) (w 0x1b8c4b5872101b2 0x2c2e2859d069a 0x32a02dc29d0006 0x4dc40340ab844a)) (q (w 0x16c05587fd01d3 0x221a02dc00b0006 0x16c3ff40ab8c8a 0x1eda02dc59d0236) (w 0x2d3c3de81018c8a 0xacc02d83f1128e 0x11e42ce838306be 0x176c028405b815a))) (q (q (w 0xb5401d82dc80a3 0xd34249827901b2 0x33201dc5c50b3a 0x11dc0dc87e30152) (w 0x38c3f140d98b3a 0x33413c80910152 0xa742cd859d069a 0x2a4627824c819b)) (q (w 0x1f941f5857f00f2 0x334438804d0f9e 0x166c2ce838301b2 0x1ff40478146809b) (w 0x16741af804d02a2 0x1fea026c5c5037e 0xc026850313ba 0x9fc420404d8c36)))))) (q (q (q (q (q (w 0xfac03c883f0bd2 0x13441c87c708ee 0x17142ed859d069a 0x16c028829d0f46) (w 0x2f02026c0030016 0x8cc3fd8c590afe 0x140c12640cd8b3a 0x11dc1f5857f0bd2)) (q (w 0x33441c8be118b2 0x16741c1804d01e6 0x1ffc30d87a300b6 0x39a026c59d0236) (w 0x17142ce80e904b2 0x3ec446405180a2 0x16c3d1804d00a2 0xc2ce811b0016))) (q (q (w 0x140c2868a028017 0x8c10a818504d6 0x19cc47680c7113e 0x1c9c390823b0d2e) (w 0x22e41c58199025a 0x27c0da8075069a 0x1434251404d83f2 0x16e3e487d700a3)) (q (w 0x201c4a383070945 0x13422484790b3a 0x2fc1c1835f019b 0x309405140d98b82) (w 0x16741c186e30c8a 0x1f1402187c88147 0x26c06e87f081c7 0xc1c2f140dd8122)))) (q (q (q (w 0x103430a857f11ea 0x38c11980dd13f6 0x16741c1835f0146 0x11e403a80bf0b36) (w 0x10c41940a38892 0x17042ce80a3103e 0x4c017404381b2 0x166c22480430c8a)) (q (w 0x20c2009c0d900ea 0x14341f88bd1121e 0xd7c06c80131856 0x11e405f859d0706) (w 0xd7c2e280cc8027 0x243a017c0bf0706 0x20a2051cbb9060e 0x28c08d8013005e))) (q (q (w 0xe0c2ce80bf08f2 0xf9c3fa401386be 0xbe04e85e90ff6 0x26ec10a81ef188d) (w 0xec14e86190346 0x1d405f859b005e 0xc0fc809f0b8a 0x8544a780ca819b)) (q (w 0x2fb430c883b081a 0x20e401988330076 0x2fc2cd859d019a 0x2c0fc801300ea) (w 0x14443d403b8006 0x1fd2028c59d061a 0x7c40340cd8066 0x7e404f834d019a))))) (q (q (q (q (w 0xd7c01d80510006 0x110c00980bf0706 0xc00585c5009a 0x7e2ce811b0ffe) (w 0x1fc201dc0a31049 0x1362ce8097048a 0x1462ce811b0ffd 0x2fc01d804d0199)) (q (w 0x4c028835f0706 0xc005801f0b3a 0xc5c188848c8017 0x25ec2e688288027) (w 0xc74527401f8bc6 0x22e2026c5f90c5a 0x16f404d8455025e 0x25e2e08bee80a3))) (q (q (w 0x28e00584d312f9 0x23b44d2849d06d1 0x227439387210ce6 0x1d42cd834d013e) (w 0x20941f3882081bb 0x39e2e487fe81c7 0x2c07384d90159 0x27743da40e98146)) (q (w 0x1ee42f440f390e6 0x4de2ce8b2e81f7 0x134c5cc887d0156 0x6bc02540ab8b92) (w 0xfc43d981010a32 0x171c1c1835f0f7a 0x204a025c5e908f2 0xa7422480670dc6)))) (q (q (q (w 0x2134442801d09ba 0x134c2f483ed0b8e 0x29c26e8030803b 0x1674055804b003a) (w 0x3a4051800b09a6 0x1edc1f58874803b 0x17a43dc84dd026e 0x3a400e80f30496)) (q (w 0x172400584d30bb6 0x39c051401d8146 0x10c06c88308097 0x60a021c5cd0b8e) (w 0x135440b81af09a6 0x12c26c804307ea 0x19e00580a3003a 0x12c03384d9005d))) (q (q (w 0x4b44dd402f8016 0x85411d84b904d6 0x8d40e68c4703d2 0x27c0da81f90346) (w 0x38a025c0750b36 0x4dc41584dd0086 0x17342d8804b104e 0xbc26985e901ce)) (q (w 0x7600580a3003a 0x2042021c3f51025 0x137440683e70c8a 0x17a42e38817103a) (w 0x10c09b8a7b09a6 0x7400584d30b3a 0x2e051802f01ce 0x1fca00ec3ed169d)))))))) (q (q (q (q (q (w 0x14dc2ac400b8016 0x10e00584c0805f 0x2cba025c00b1005 0xe40c240678b4a) (w 0x28e3d187f509a6 0xe43fa40a78086 0x702055c7a3030a 0x34440040d98b4a)) (q (w 0x29c27380e389a6 0x2202021c04b0086 0x38c00040a78b4a 0xd72073c63f01c7) (w 0x169430a8585080a 0x1ffc3fe85f90b9e 0x38c26d84e1100e 0x41c1835f01ce))) (q (q (w 0x2fc03a81a881c7 0x1b4c24c857681cf 0x188c30e8c470ce2 0xd340da809f0b6e) (w 0x7c2074c58d0002 0x1fc42eb80f384a6 0x135c07481018ffe 0x3a622a87d90002)) (q (w 0x1ff42d2863f0061 0xe0c3f780e701d2 0x12a073c4490886 0x37408040e381c6) (w 0x37600085b709ae 0x70426d82230ffd 0x42c2d280310fe2 0x1443ec80dd0ffa)))) (q (q (q (w 0x1fbc3e080e7040e 0x85400085b70c36 0x14611882331332 0x229434a871b00ed) (w 0x227c36386cd0da2 0x14440387ef19b6 0x85411982311332 0x12c021800b01c6)) (q (w 0x139426f8aae8017 0x12e0fd8b3e8087 0x1924005c00b0fe5 0x1de27d813680a3) (w 0x271206ec4e90959 0x25d41c540e38a7a 0x3a617c88b681cf 0x28d2071c04d01c5))) (q (q (w 0x3a430841018b82 0x42e2ce82fe81d3 0x256a041c0830fed 0x119c6024137879e) (w 0x52627e853a828f 0x2ed20a7c5c5180d 0x55464241798b1e 0x6360a68c688317)) (q (w 0x12a0c8c1650321 0xd4c60d404b8b1e 0x68e2e08bf08333 0x2d620d4c3b317e5) (w 0xe8c0ce41c18796 0x70e2ce8284833b 0x2f620e3c59713ed 0xe9c61741ef877e))))) (q (q (q (w 0x7de2cd899c83e3 0x319a107c5c514b9 0x1654006421d877a 0x13e04c804e801b) (w 0x62111c0790f09 0x1b402940198b8a 0x8962e08c7280a7 0x1dda020c1310081)) (q (w 0x240429041318762 0xbf42f484a90522 0x18441ee858106ee 0x1674072857f0862) (w 0xc62d28030846b 0x14a0d1c4d90345 0x17245b640538766 0x214427a84a2848b))) (q (q (w 0x2802125c2451122 0x16740f2424d84f2 0x946269800483cb 0x2c12884a3100d) (w 0xee028803a84b3 0x2fc2ce838306be 0x11e45dc824884c3 0x94413082498b3a)) (w 0x1ee448342618016 0x9840288265904a 0x2c128859d0492 0x26184b2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,57180443811892),(2,468422745597321281),(4,1393954483208468545276599381456186535232176150),(5,1139459090075525184),(6,309521886043736398337828888605),(7,136904701558984),(9,1013430876330582176),(10,11602052053145580661555713410501794137752492752916),(11,125732122559045669837373448),(12,6937351633872806237982882082660359),(13,102763306898245296610058265),(14,136905372541081),(15,1121530463203934262),(16,52250997303283276657176429427994933365860027506058035705414082585),(23,8892375605649107181744),(24,16980418672),(25,16711950537),(27,68009493660596985775947921),(29,2821383229397574743207445471304636242298839094),(30,62871706577752443885592712),(32,5801001902343641559859117187842065),(33,567520081019215945),(37,11363739317949035880468),(38,1148557009710866622),(39,292180448775620523464566497305),(40,9334624511781929410645),(41,299616552193145460409961259033),(43,19275591001400993670928665712114434056),(44,8892344075504718569632),(45,9335173983374611644444),(47,1121520014555553916),(50,16912474209),(51,139104396050661),(57,132504641470600),(59,139104932995301),(62,1108003168359530648),(64,12655038453846748471366),(65,86321931657300),(66,14295670937),(73,9187577511136591659104),(74,93696104730989123407650835),(75,108202919607636519910301769),(78,16712015944),(81,7047020568),(83,1139547061609234532),(85,15569846296),(86,16710696984),(87,3456776133339891872641972057149234950594150404),(88,12885942393),(90,14429905049),(96,160632553102242524999852142728187121704980),(101,16712122597),(102,16711950408),(103,16107118657),(104,16175136961),(105,139104596959296),(108,16980517093),(110,1099010816069132517),(113,9408979023553634287806),(114,136905708282069),(115,93998336330025563111178262),(116,76473782561672415852331217),(118,66499000473372251483439244),(121,135252883726495),(122,12147720256),(123,16107151457),(124,134152565817372),(125,9187523449798047367192),(126,2535556242401824443232662807896093),(128,103366958029716727928602697),(129,88521290506389),(133,1148557009912176828),(137,631425893670441575936614187166),(139,1121506818872516758),(140,140204243296487),(141,16712106215),(146,57429843203460139597349006),(152,56826890376898315890425389822840610820),(153,12885926009),(155,1040455223679312073),(162,16912425057),(163,1148538315932745878),(164,132506520756425),(167,11437373169657520111635),(172,972863841443692689),(184,7221260810945623479514783197593604),(188,13872496536165005320245),(189,140202632265839),(190,16980123700),(197,9408924968811890991249),(198,8302003224201131188381),(199,37479061866046405432614940),(200,8302034753246343667857),(202,16712081601),(204,103367511418528140332621849),(206,31133566511758590756855830),(208,132504104698016),(209,13208364209366677250121),(210,106110993047604),(211,16980582631),(212,84629271876933285769805832),(213,123705863938112),(219,85772108210197),(220,9187564041568590233624),(222,17115575225838181532014974427151409172),(224,75264118773201901591314632),(225,9408979025202901713084),(227,257522056942897136030431387656),(228,15033426041),(229,140204444647665),(232,136905774579798),(233,232759326963799324054486687769),(235,136901815607444),(237,1139548156826198109),(238,16712081584),(240,1148557007965921332),(241,11437260579666835849238),(242,1139547611096662070),(245,106115489988641),(246,108203546837467422882717769),(247,299617156656046268773577433113),(248,232759024658426834214059188244),(249,16711753824),(251,933434598162037657476048125972),(263,933433389199257004003780124697),(264,1085473625350602911),(267,1121521658252492872),(268,1121522215525351605),(269,136904298405990),(270,1032472521277227706945060118553),(273,2535581006341135292618278774939677),(274,8296352310013491277394380142559236),(277,54501593391573127256590502308038123588),(282,139104932864213),(286,19275773550515973982548310121743826964),(288,345768926677954444054568695697727662817304),(290,139104932995303),(291,99139628415845147576139784),(292,9335174025162697277494),(293,9335174024606298013768),(294,102762421305909871135760404),(296,1049387097528115265),(300,9335173966879387213909),(304,626472919938288372057043959862),(305,139104395755620),(306,5050924176174399420615267029794840),(308,132504104714428),(315,107599010100150317097787465),(318,812120101569158100485777981445),(320,135805257162948),(321,9187577554570052419680),(325,8449622216635707965641),(335,1144051210925359206),(338,9187577554566629818392),(349,1866199586675493380595453123526664),(356,1121515067893743688),(358,9187491980683265704089),(363,72846340934460285912645768),(364,1080947479962722328),(367,224306412503116),(376,693273021577830175329086578713),(377,128452353245149422426816524),(386,2352977417767780825497491048996889),(388,108203214755541699263078479),(393,1013430876934627488),(411,9408924972659309617328),(424,3136320334185749331972),(426,12618036865012607426579),(434,12544200349672429617172),(437,63140865368410444705342629295335899156),(444,990910679573102740),(448,8892344074404938490016),(452,12617996333166656798742),(455,1906764406486890619787100750528520),(458,999917878962077846),(461,1013428127551529110),(505,1148557008704356559),(506,139104798384309),(509,9335174025162362724533),(513,8302007725051375820960),(519,1837521980522930254),(521,9335174023510410264628),(534,1139531116677685405),(541,1148557009375371469),(564,968384431072133268),(571,136905372737689),(589,6896306497859711949325325142630420),(593,140204713124072),(595,16106922049),(597,1121526065158463684),(609,108203214755541699262930991),(612,140203907670214),(614,1071984270166859976),(629,136905574113509),(640,136904567431369),(649,130307430351045),(663,37782363340203724858834988),(665,13503584177088541343783),(671,38083524784862568407949342),(674,1135043454063018049),(699,126035018231867610875183154),(756,16712007896),(759,12885942397),(761,1022576255735541137062188507191),(769,17046675521),(779,139104060407996),(792,140203706269886),(794,631423777755100336306609701014),(815,213856219611140),(816,2810165),(818,218254266122244),(821,222652312633348),(825,3547445),(833,213858904293420),(841,99437395542479395497361416),(843,3547417),(845,3219739),(848,9408852906269715611798),(849,3547421),(850,3514655),(854,3252517),(861,216060075294796),(862,217707194990636),(863,220458121805900),(868,2531609),(869,3121461),(872,3383607),(876,3547447),(879,3350845),(880,33853465129440271045066768),(887,140200551833664),(889,3285329),(893,3481929),(894,129661131472797063147208712),(900,9335137989218249908424),(907,13208413748962578186278),(909,3514709),(911,2924887),(914,8302025743848334500000),(918,140200014692416),(928,2454463747326441678224943078383636),(931,3416421),(932,3121509),(933,3481957),(935,3383655),(941,14462814868921438027822),(942,963886881912594521),(945,125358553636981),(946,1121531562716569813),(947,1085497267669508272),(951,13208332683068834390054),(958,1080989268317249641),(960,8412670170691841892436),(964,139654889152577),(1036,54407307144857198919221300),(1046,136353804632183),(1083,1008925071840641096),(1103,11363577188362450542617),(1104,1098984424098472089),(1105,9408812373322977894598),(1106,3383639),(1108,1785005566613209172068741805162504),(1113,9408965508355497394334),(1114,140203706269907),(1115,76473782561672415852331212),(1117,12617996333166656643094),(1118,1148557009912430812),(1119,1148557009039884501),(1122,1148536116774953113),(1125,1139547611097506012),(1129,108203214782563847118823494),(1131,1148557009576755388),(1132,8302025742199402438809),(1135,1148557007965921461),(1138,16711876809),(1142,3416405),(1143,11363739315200122454036),(1144,118210252169366),(1146,139104933036248),(1148,9187491976835109216406),(1149,73752777004220180550230217),(1155,1121530463204868279),(1156,139104663568468),(1157,3320765255823988736044),(1158,136905574064343),(1160,1121531563521679513),(1162,1139548159443738805),(1163,9076901584935490994326),(1164,3088693),(1165,9003024538847128756372),(1169,3416373),(1170,1139543210634780829),(1171,84931429423264009921380372),(1174,2924885),(1176,1139544858291314836),(1177,140204444647656),(1178,16175112385),(1179,139102986403949),(1181,9408924968811891458255),(1182,1139534415481462938),(1184,9335065933273479381197),(1186,1032468592268291441402105470996),(1187,140204444647640),(1188,1139548159779184797),(1189,8892402627796627202245),(1190,132504104714400),(1192,84122773667870),(1193,14429634614),(1195,103367622126017478889357334),(1198,127558718496969),(1199,1121531562716471497),(1200,1148557009711120606),(1208,93696104730989123407880230),(1211,1139545962031309010),(1212,102762273731957281459183645),(1216,136904701681880),(1220,841837009926003066741935742996),(1221,136904768676053),(1223,76171219038349435975893196),(1224,3514697),(1225,1144046255136964705),(1227,102762421323925919114084425),(1229,136905708339381),(1237,139654084689985),(1238,19275996696640531701773554442528407620),(1240,93090424309049696622772249),(1242,17281748995341499385625023305551609864),(1245,215427259092119380839597547540),(1246,19275672138467955724196192034754838548),(1251,103367511405016790554009622),(1253,1080962873125511220),(1254,125356406153333),(1255,1121531562716471449),(1256,136904768561305),(1257,9076811516241478590614),(1262,136904768757913),(1265,93998262389909286474366996),(1267,68010194889103605864071327),(1268,134155989721293),(1269,68010194893611054185111712),(1272,1022571721747150195846537592854),(1273,812122821762932697843678453768),(1274,102763306749625409194074141),(1276,9408979012007084171447),(1279,9408965512753745215647),(1282,1121531562515243209),(1285,1013431976446263389),(1287,9335065929974206242976),(1288,812120101569158107083049582600),(1291,8302007728900270194847),(1292,8892344072205848141984),(1293,102763306808172203745714201),(1295,13909268418326325411862),(1296,140204242903223),(1297,17114341559),(1300,812122821762932697843544236040),(1301,130857387614406),(1302,140203706351847),(1303,1085494519158988998),(1305,9335065929974743187604),(1307,136905372737737),(1311,139654890127481),(1315,136904768413877),(1316,139104396026052),(1317,29319587378422851043532822),(1318,16711868629),(1322,1107991623487447190),(1323,118210453495967),(1324,1148557007630377119),(1327,9408812373322977894601),(1328,1139528917520589001),(1329,36573474445607390108893204),(1330,767558489956262898957153460249),(1334,886400735277397600364078424137),(1336,139101174407316),(1337,113944505377854945593819144),(1338,20106967047813607907177487843408920584),(1339,9408924972660920287408),(1340,107598678076773038438522948),(1341,139104597057717),(1342,16980123829),(1344,1148550411634589886),(1345,1148550411634532553),(1346,13208413748962577801223),(1349,113945095817806883876028424),(1351,9408979023553701355727),(1356,1085473625686147217),(1358,9335160520959879397580),(1362,1148538315999994054),(1364,139102516584605),(1365,140204444623079),(1366,136905573982361),(1367,69276749578340),(1368,8302007728900203421856),(1369,67102983767833649421140112),(1370,9187451443338951557268),(1374,8892375604549595537584),(1375,1148554809546907801),(1376,108203214796074095909396553),(1378,16912425025),(1380,136905708413157),(1382,1148557007496159389),(1383,1842020078028251140),(1384,75264709114053204440055960),(1385,2576153250166027710283027342082068),(1386,1148557009912316094),(1387,1139540463198052540),(1391,102762421346446116274118676),(1392,1013430876867518665),(1394,8892344075504382976160),(1395,103366404595866019574505497),(1396,3088695),(1397,8302034753247350628505),(1399,693275741697858329887904022548),(1400,103065206037019005284663316),(1401,124523824063861177390399544),(1402,8892344075504718635209),(1403,8892344075504718184593),(1404,1148555360108077278),(1410,7969862721992052097172),(1411,972888030699503764),(1412,9335178535359059861661),(1414,16174883009),(1415,1148550410023714975),(1416,72846304040972138493558980),(1417,9335178535360469246045),(1419,1121518367436087446),(1420,9408961008055680172233),(1421,215427259092119380839597580313),(1422,767558489956258394258014412822),(1423,93696437024583479422345241),(1424,1139547611432919193),(1425,9002984002601856114836),(1426,8302034753246813757597),(1427,140204444549301),(1428,9408852906269245431953),(1429,1139547610493419735),(1430,1121530463204942039),(1433,1139543212782321861),(1434,693273021061321329719944331281),(1435,77078245480486929828659406),(1436,77078245493997728710770894),(1437,762608847411554062319732629524),(1438,1139548160853319900),(1440,9408852908468268695711),(1444,9408852908469007302810),(1445,139104932864215),(1447,16712081624),(1448,136905573982409),(1451,5645383799923615981623),(1453,9076798003793396162710),(1454,107901094044160026238189624),(1455,136905708183705),(1458,16711753881),(1459,1139534415213011140),(1460,1148557009039925461),(1463,12147916900),(1465,1013420427815624854),(1473,136903627710645),(1475,1080990362527146057),(1476,113643491687322916674248729),(1477,56830784658964547859598668365763633174),(1478,959377232287178900),(1484,136905774579814),(1485,20106967047813607907177487843408920596),(1486,1148554810553540761),(1487,881448370657337264749968695332),(1488,1148557008301646014),(1489,869299194304913561),(1490,1148557009375518910),(1491,136903627546777),(1492,136905708437745),(1496,8892344070555641061533),(1497,136904768659609),(1500,136905574121655),(1502,8892344074403931488409),(1503,626470203840285489743847989396),(1505,8302025743848468652185),(1507,136904768757975),(1508,136905372655829),(1509,139104932782233),(1510,9335137996365679403184),(1512,140204713124056),(1513,17114734823),(1521,139104933036273),(1522,139101979844796),(1525,16711983280),(1531,8892344075504718618825),(1535,113945612209534162084184086),(1536,38084705520614419095715870),(1542,8301994206003069091976),(1543,17046675577),(1544,604183656060510382628976263316),(1546,139650191532151),(1548,9408965512753745240223),(1551,139104932790487),(1553,3763342978061292322820),(1556,11812413585),(1562,1117009261793714201),(1563,8302025743298779947161),(1571,11437373172956055117849),(1572,140203907670245),(1576,113944505377851097101795336),(1577,1062179152141161841785389129750),(1578,8302025743848535761041),(1583,59485346393230877836646685712473702404),(1584,1032467685131204875410242707481),(1585,7969952812676565639318),(1589,968384431541919894),(1590,139104060506341),(1591,1148557008301383839),(1604,16912425073),(1608,762608847153466280123480440852),(1611,98961750958101),(1616,1022574140041488761575499587639),(1621,138551351042169),(1630,8892344075503443116185),(1640,139103792046276),(1641,1148555358832697527),(1644,113944468511401592092008479),(1645,17114341430),(1647,631425892895669318738989457561),(1649,810733705034899477),(1652,107598678058758090038738980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1885734 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19242de801503a5 0x18043f78015813e 0x14407d41d38016 0x74c005825101f7) (w 0x26aa0e9c25904c2 0x9441248b2703ca 0xd7c05f803b0016 0x944124859d0706)) (q (w 0x1734488403b8016 0x192442b88310f7a 0x1674124803b04ca 0x74c0058251164e) (w 0x26f40ed805a8077 0x12e40f48563047a 0x92c4cd888d0afe 0x2c9c42b803310f6))) (q (q (w 0x26ec34786d10cba 0x27c0fe814315de 0xc01d85c5069a 0x215c019887b037e) (w 0x2c12881d3164e 0x16c4e887bc80b7 0x2c1288b2710ae 0xc2c010405b83a6)) (q (w 0xc1458d81f1137a 0x19240f94021827a 0x843e441438016 0x85c2bf85971292) (w 0x50c425899b0432 0x180404f81fd0c92 0x1714128834d06be 0x16c07d800b0486)))) (q (q (q (w 0x2c12881d30076 0x2b9c15b80048043 0x93402b8713114a 0x27c1a682790b2e) (w 0x138c002403b83fa 0x136400240579122 0x1674251829f00b7 0x2c12880210016)) (q (w 0x224426e829e81f7 0x14251888500ee 0x3ec010800b0b3a 0x7a07dc00b04a2) (w 0x140a1c59d09b2 0x1dc41541d38016 0x2ee400f882709ba 0x2c2ce800503a6))) (q (q (w 0x191c2098812803f 0x180400f80150076 0x50a00ac00b04a2 0x21c200fc00b04a2) (w 0x1dc4d541438c92 0x19243d841d38286 0x138c324809283b7 0x540ed859d09b2)) (q (w 0x24e00580050016 0x2c03b86490371 0x24c005861b1356 0x24e01080fb002a) (w 0x9442ce84d90549 0x6e623c80150016 0x167414181a70f69 0x1dc3db41db88f2))))) (q (q (q (q (w 0x6e40ed84dd0f66 0x5404989dd000a 0x2c010825101f6 0x13645cc8be2802b) (w 0x2214005800500ae 0x21cc122887480af 0x15c26c84e300a2 0x2c9c1af82b30432)) (q (w 0x2c002800b04a2 0xacc10c80570286 0x2c1288b2706be 0x136401d87b480a3) (w 0x2c002800b003e 0x1f3c0fe81bc803f 0x7c41387b310fa 0x277408d857f1292))) (q (q (w 0x864028899b148e 0x841598251002a 0x562ce835f0016 0xe841d1839f10ed) (w 0x541d180cd002a 0x14e417340159006 0x5200fc5c712c2 0x2d94010c7a3192e)) (q (w 0x94425188568077 0x137444840518016 0xa7c02b800500ee 0x146028800b0b3a) (w 0x2c02882510945 0x192442540518076 0x1de324887280af 0x186c0e9805b0015)))) (q (q (q (w 0x46c02b80770016 0x14401d800b0b3a 0xec12889dc8077 0x90201dc0210016) (w 0x2f445a7881900f2 0xec1cf83a10746 0x18041c18021017e 0x16740ec4021802a)) (q (w 0x200c010801500c2 0xb0c17a828e802b 0xee32d87fa8043 0x1ffa028cbd3100d) (w 0x54000805789ae 0x15c3fe405b8ffa 0x190c028805a80af 0xc400a83a50016))) (q (q (w 0x14d4516405b8a86 0x16c0674077900e 0x2e00a83a50016 0x5640084e10ff9) (w 0x16e42884db109d 0xa42049c08906f5 0x3cc03e40cd85ea 0x33e0b08af680fb)) (q (w 0x3ce17082e308e9 0xb9a07dc59d09d5 0xc4c3848143867e 0xf7c2188bbd0922) (w 0x6f62d280dc8373 0x1ca0e9c3ab1005 0x2392039c1af0072 0x215a0edc1d3073e)))))) (q (q (q (q (q (w 0x2d3a0f8c64517a2 0x76c0f88851073e 0x74e1d4839f03a6 0x27c20edc6571001) (w 0xc402b41f182f6 0xa744528956842f 0x142c2ef87f50ed6 0x6bc018818300ae)) (q (w 0x8663ff85b70a86 0x8f63f880bb0e59 0x134427883170559 0x90629a8af900ee) (w 0xe2c45d85610399 0x1a443478923114a 0x33640bc4245818a 0x1904403424983f6))) (q (q (w 0x7e462986d68497 0x862128c0a9188e 0x336c22580a903f6 0x8662c788010fb2) (w 0x90212cc33705cd 0x9062e785f90c36 0x8661c182191002 0x22fc318854d0305)) (q (w 0x6bc173842908d6 0x200412b843b161e 0x74c40186570432 0x2a450f81788433) (w 0x200c10c824a84c3 0x86432d87f28433 0x2e2a10cc17d1006 0x1dd43b586d9114a)))) (q (q (q (w 0x1fca132c5b70bbe 0x866401865b0432 0x9fe17383590b09 0x72a141c51306fd) (w 0x9fa142c2190b4e 0xe0c56a804d01e6 0x171c2fc84790b4e 0x8f412887a2809b)) (q (w 0x8ec1c187d90f82 0x2c84566825f009a 0x1612026c7ef0b8e 0x8f62d385f90b8e) (w 0x1fa2128c2d90f51 0x38a14fc7df0cba 0x22dc07d82190b8e 0x2b5408980f30852))) (q (q (w 0x17e423c85a70706 0x3ce14282190b8e 0x3ee415865d103d 0x44e10c85c716bd) (w 0x311a151c4a70ddd 0x3ec1a585c501ce 0x26c11d844b047a 0x3cc14f811304a2)) (q (w 0xa1410c81d3009a 0x39e07982850546 0x9140628569124d 0x200432e87f281e7) (w 0x39c4e5880a81f7 0x8640e98285009a 0xb94239801e809b 0x10ec2fc85a704fe))))) (q (q (q (q (w 0x7e02682190b8e 0x38a073c51f05cd 0x95c2e385a70236 0x7c10c804d01f6) (w 0x169c21e8b08803f 0x232c1b784aa809b 0xf945a741138a32 0x91634982be847b)) (q (w 0x1fca00fc01f100d 0x65400f82518c92 0xf8447242858432 0xa8e3228800853f) (w 0x91200fc285003e 0x75a122c38f08fe 0x75e11883fb06e2 0xb43ce81b1030d))) (q (q (w 0x21140fe82450046 0x27c14e813f09b2 0x215c3eb87bd110a 0x94428481e5111a) (w 0x72c5a7811303ae 0x2aa40e98509047a 0x7c14f85a70236 0x169c53d41138432)) (q (w 0x46c08980fa8237 0x59c0dc401f803e 0x44e54585de81f7 0x992029c0530fb1) (w 0x46e0548455049e 0x169c2e98a8f04fd 0x46a09fc43b0bf2 0x95c587418783f6)))) (q (q (q (w 0x7e00f87fa8363 0x1eaa0dcc13b1669 0x1fc20e9c3b3075e 0x174c0368741036a) (w 0x1fbc3e0821500ae 0x2b3446b824104fe 0x169c2fc843b14fa 0x75e07d87a30862)) (q (w 0x1d040f2c06d0f81 0x9b410a82330433 0x311c3ec823b02ae 0x1dd436c8187036a) (w 0x61e2db83b31712 0x13430880890505 0x60c2bf85810a16 0x6bc21885a700fa))) (q (q (w 0xd64049404d81f6 0x1fd417383db1762 0x61c26984e5179a 0x169c3f7804d0fe2) (w 0x1ff42c581af0862 0x1e8c1d981d7100e 0x24e1c185b701f6 0x6c43e0805700a5)) (q (w 0x162c1c18acd0482 0xbc02b40538ffa 0x14c403818709a6 0x13404987f10672) (w 0x1e8c2c58a7b0fde 0x6bc2d383830ffa 0xbe401801f01f6 0x2d240838bf71821))))))) (q (q (q (q (q (q (w 0xb9c11b858108b6 0x17e421d88d704fe 0x13621885a7100e 0x15cc2498c2303d1) (w 0x641bf82730942 0x324030806b00c6 0x1a5c36c809f1736 0x22943b687470eea)) (q (w 0x162c2db85df0ed6 0xa7411f820e8033 0x1fd42ef813d0032 0x15c5fb81d30f46) (w 0x116c0ff88d90ffe 0x143c3f885810b9e 0x2da409f827f05ce 0x1f042c585f90876))) (q (q (w 0x2aa43f987fd100e 0x16dc21885a7009a 0x24ec40340198162 0x4841588320809b) (w 0x18c42e788b300b2 0x17e4547853908c6 0xce42188383100e 0x14c1ed804c80a7)) (q (w 0x200c00c80b10862 0x150c018801f005e 0x1b40da87408033 0xf7c0b38490805f) (w 0x13622d82e68063 0x147c21883df15d6 0x19643f9405396d2 0x201a031c80100b3)))) (q (q (q (w 0x24e400806b8c7e 0x3a2064c3df1785 0x10c42d3803100a6 0x79402540538bf2) (w 0x177c3ba86730fde 0x85456685b70402 0x10c446f89cd11ae 0x1e8c66d83b30b4e)) (q (w 0x6d410c4015802a 0x237c56687ef0b6e 0x2e1c02d412199b6 0x16c2e7827e80b7) (w 0xa2c0e987a30242 0x5428f80e706b2 0x2da446b821500a6 0x24c21885a70bf2))) (q (q (w 0xba00ac01f0032 0x336c3e083b309b6 0x1e8c3ff88010fde 0x2b3446f821507e6) (w 0x16dc2d388d708c6 0x5404984310192 0x5ea00ac01f0032 0x1dac10789f10476)) (q (w 0x54031402f813e 0x311a00ac8030032 0x8d400f401993c6 0x5600587f7002a) (w 0xbc45284430711 0x1fda00fc09f0ed6 0x7543f7402f8016 0x14ac15088d280a7))))) (q (q (q (q (w 0x18e03987f480b7 0x2c1a064cc290f19 0x67c3ad40e787c6 0x4860d1876f0d76) (w 0x200440381ed0fe9 0x5ee015827c827f 0x61e14e835518bd 0x12fc318844304c1)) (q (w 0x110c080419f8a4e 0x1ff427287f48347 0x22943a781868363 0xaa427c84ce830f) (w 0x9344968a7883a7 0xf1c1c941d584f2 0x29cc2ef41d786ae 0x7b62be839283cb))) (q (q (w 0x44608881150189 0xe5c1cc846f055d 0x734365860e822b 0x8a42ca8079083e) (w 0x8c62df8b1e8433 0x164c03c8af113e9 0x47408280ee847f 0xb9438483488483)) (q (w 0xa2c074424585c6 0x10942fd82450686 0x217c484826186b2 0x9f62a885e884cb) (w 0x184417182e50692 0x9fe2fd84250b3a 0x74441b864710d1 0xd0c0748a050b96)))) (q (q (q (w 0x17ec212827f0b3a 0x55c2438803002a 0x746212848b02aa 0xe542d882970225) (w 0x82449e811d16b6 0xb461a87630f02 0x1eb441a879310b2 0xd241228847167a)) (q (w 0xc8c2fd82e305ca 0x5540e880150bb6 0x121c245815702a6 0x196442e4245884a) (w 0x122c0ab81d1106a 0x109424382450686 0x9862d38260848b 0x2d6a13fc65910d1))) (q (q (w 0xe5416182c70502 0x16cc4ff886e8507 0x9fc41b42858b62 0xd0c07482830517) (w 0x47424381d1002a 0x17ec212848b02ae 0xb427281e48507 0x1d74432820900de)) (q (w 0x16343e587af1092 0xe542ea82ae8543 0x1e52152c2e516b6 0xa9441b82850542) (w 0x47c1418349167a 0x5417182e5023a 0x5340ab815303a2 0x5541308245025a)))))) (q (q (q (q (q (w 0x17ec21284870916 0xa0c49e87f88507 0xd0c13f4283802a 0xa1441b87950542) (w 0x102c08e811f072e 0xa0c2bc857d0b4a 0x74400a8261048a 0x5340ab815302aa)) (q (w 0x122c09684870bf6 0x148430b411d884a 0x15f42058105023f 0x5562fd82e3116e) (w 0x1854082893d04fd 0x2c2fd81550b4a 0x121c1a2816b0686 0x474212848b04be))) (q (q (w 0x746077893c82ab 0x122c0ae8245823a 0x2c13f4283884a 0x121c1a181550506) (w 0x2645cd4155884a 0xa1600587f884ff 0xa8610381fb0f4d 0xa1449e81ab01dd)) (q (w 0x109408e848b02aa 0x219c2da85de82ab 0x21bc4a28af90eda 0x8143218079043e) (w 0x7fc5ae41ab8b1a 0x219c416882314f2 0x21942ed8af919be 0x16a4308850f167a)))) (q (q (q (w 0x7fc321886e83ff 0x139413c81ab101e 0x21243ae87cb10ca 0xd2459e8283106e) (w 0xb94575815d02ca 0x122c24385fb05c6 0x1634005835f084a 0x1334157415d82aa)) (q (w 0x15e42a8854f0726 0x24f408286150c2e 0x121c24582e506b6 0xa14082c4250bf6) (w 0x55408e848b02d6 0x1094243834702ba 0xefc1dd87aa82cb 0x6ae0ae87a282d7))) (q (q (w 0x109424581630489 0x139413c89b483ff 0x203c1038849005a 0x6ac0ff879510ca) (w 0x59448a816319c6 0x4b42fd8b3d068e 0x109424383230916 0x5540ae816b0016)) (q (w 0x744005828a82bb 0x5741a4816902c2 0x121c17182e502aa 0x55608e84250916) (w 0x9140b081050691 0x121c24582e305ca 0x9f43084105884a 0x5762fd84250b3a))))) (q (q (q (q (w 0x20dc59c864710dd 0x148443481691302 0x1674308815d0692 0xb8c172810510d6) (w 0x1094243848b0bf6 0x3a20aec1550016 0x200c1a1859d0a02 0x109424385fb02ba)) (q (w 0x5442c415582aa 0x28cc081840a82bb 0x57421285fb06b2 0x414212848b023a) (w 0x224519410382aa 0xd142808264820b 0xd0c2fd842501d2 0x2164350886281d3))) (q (q (w 0x90407480150c7e 0x98442e848b0816 0x40c1a18155068a 0x17ec2128615090e) (w 0x3a41ad815c81d3 0x121c081834504c2 0x572074c155084a 0x15e4245824116b6)) (q (w 0x3a42fd857d0816 0x121c081834504c2 0x169408f8155084a 0x121c081834301d2) (w 0x1fe2074c42505c6 0x3a43fb8015078e 0x47600a87f88207 0x2c07483d30ff1)))) (q (q (q (w 0xa14081411f8206 0x9e410f81ee82ab 0x1ff40d887ef0fe6 0x16cc2d285a904a6) (w 0x201c3e08a9d11e2 0x176405b87a30fea 0x5541e7835b085a 0x40c07482e305ca)) (q (w 0xfa05bc11f18de 0x8cc5df810d019e 0x23405b85a501de 0x245417188030b0a) (w 0x176449e85fb084a 0xf1c1e983d106b6 0x3ba046c45901d2 0x24f4046815702c6))) (q (q (w 0x2de22d8cd2811b 0xe4a046c08d0239 0xf1c0824103854e 0xc4c173410586ae) (w 0x10c4119816317ca 0x1fdc1e38b67020a 0x540468a7d0ff2 0x41613c8a78811b)) (q (w 0x134c0118c511711 0x43610381830302 0x16cc08681af0125 0x201c03a8091077e) (w 0x3d43f789531006 0x2340ef825f0c02 0x3d63d18b4b13f2 0x43637c87470209)))))))) (q (q (q (q (q (q (q (w 0x23400580f50ff1 0x11741e78102811b 0x40e1e78ab081eb 0x1fe208fc0b50ff1) (w 0x5408f4155805e 0x17444b0408d811a 0x58618882ae82bb 0x200a074c45901d1)) (q (w 0x122c19f845f0126 0x2f2c1e98435186e 0xf4c07482e702ce 0x215c31f88508127) (w 0x1df20b2c1790776 0x5920d5c4d319a2 0x5960da81fb17fe 0x5920e8c57903d9))) (q (q (w 0x1fdc60a81ab049e 0x1fbc40187d9100e 0x2cc1ca80910fe2 0xc4418a839502ba) (w 0x1174218848f051e 0x24c17083131432 0xf4c0b3808d14fa 0x3a417340939796)) (q (w 0x59c0498a0f0206 0xefc5cd409387a6 0xe6c0ab80b88167 0x24c04682e70206) (w 0x1020b2c3cf01d2 0x1a944d8889f0326 0x8c436986d71246 0x29c43f781f9036a)))) (q (q (q (w 0x1e343e08099049e 0x1fc440387f70fb2 0x58c221808b0f46 0xcec243815702d2) (w 0xba421a8a61141e 0xf3c049808d02ca 0x5961df85de8083 0x40202ac16900a9)) (q (w 0xd341d181050e3e 0x16bc043891a8357 0x7fe1dd8a1083db 0x241a102c643100d) (w 0x113408042318a12 0x6d400c410186a6 0x175415484ce8033 0x109c17342418ff2))) (q (q (w 0x8d45a58154848b 0x1fcc020880482ab 0x190432186370ff6 0x194c40242358c36) (w 0x9961ec8bd104c3 0xf641328b4f1001 0x9963f986030fe6 0x201213ec5091001)) (q (w 0x1fea132c2651796 0x1fcc40384770c92 0x13641d180048507 0x745af87f50fee) (w 0x1fe43f982830b8e 0x74156400584ca 0x13bc26784cb0a6e 0x99400287ff0b92))))) (q (q (q (q (w 0x167c48840059006 0x744e7828e803b 0x13ec25884ad05fa 0x171c301401d8b3e) (w 0x12b428c8805003a 0x143fe859f09f6 0x1fca002c8030fe6 0x7600288010c8e)) (q (w 0x20140058b5f0fed 0x9943fc87f30ca6 0x201c2e380051002 0x1640187a3003a) (w 0x161200ec5190379 0x9120dec3570b4e 0x545624245886e 0x6f2141c7f904cb))) (q (q (w 0xbdc17341bd8bf2 0x1fea145c48f0916 0x9943f942a59742 0x2c8c14842b5800a) (w 0xaf62e881bc856f 0x190c3278807100a 0x137c4ae87f48587 0x11b417342c789a6)) (q (w 0xa9440242d388ce 0x190c327865b100e 0x54c21a848a854b 0x196c40287fb07a6) (w 0x1ec05741538c9e 0x54a034c1b500d2 0x1fe412e825b08e2 0x1415a811f0fe6)))) (q (q (q (w 0x524400407b8f46 0x137c26d80570fea 0x2a140f440af896a 0x1ab4332817302ee) (w 0xa9208fc5b50d7a 0xad43f987f900f6 0xc7c31a407b800a 0xaba0a4c5d10636)) (q (w 0xb9c5ad814707ae 0x4aa0a3c2d30ba2 0x2a3c17341498292 0x20042e883d301d2) (w 0x196440388050ff6 0x1ec321864f0cb6 0x1fcc00282b50ff2 0x8ac3d140058f46))) (q (q (w 0x524125407b865a 0x143d1815108de 0x51c12541498476 0x51e3d184b50292) (w 0x15c41a784c31215 0x103c36f822c8293 0x5244bc8367082e 0x12c0e7820b0326)) (q (w 0x23b43ba8673036a 0x177c3b5874f0eda 0x76a0a4c5c30b36 0x1f040a28005124a) (w 0xba4057814900f2 0x1fe43d18951028e 0x2be002825f0fb2 0xdc0c88109011d)))))) (q (q (q (q (q (w 0xe5418d8045055e 0xf4c230812b0252 0x36c0ac808e806f 0xd7c3d1800502a2) (w 0x11bc022412b837e 0x9aa022c1250252 0x23c0958045020e 0x2bc40183d901b6)) (q (w 0x12d411d80370ff6 0x143ec8151037e 0xd7c3d189510ff2 0x145d187a2806f) (w 0x44e26f8112815f 0xaec28182790ff9 0x20142be84170bce 0x200c2e588f5072e))) (q (q (w 0x27ac3fd832d0226 0x48c1ca8297055e 0x12d40848107015e 0xd7c0478c6b0fea) (w 0x1e8c0a880df0046 0x15f447c40af800a 0x201431d87fb121a 0x1fe43ec85cb11ea)) (q (w 0x49a083c7a312a2 0x4261ca8ab30636 0x424091c4610391 0x95c40381071006) (w 0x166c2e180af008a 0x143ec81510ff2 0x23c3c687a312a2 0x76a022c1bf06be)))) (q (q (q (w 0x1fec057c181035e 0xf641e980d51006 0x1e8c00287f9008a 0x1aac6508682808b) (w 0x9d413c817306a2 0x73c03d819304f6 0x19cc4c884bd0096 0x1dd43b587730226)) (q (w 0x1fec26f85df065a 0xf641e980231006 0x1e340228b0501ae 0x5dc2cd81b50b86) (w 0x1fe463587f502ea 0x254400287d902a2 0x6b406440458f46 0x1a4022804900f7))) (q (q (w 0x1e8c01b897102ee 0xb0201bc5c3000a 0xcbc13c8511021a 0x2fac40084d30ffa) (w 0x17a2022c1dd0306 0xd43c6804502fe 0x1fd406f88050046 0x31ac2e583d911ea)) (q (w 0x1e8c0a881fb1006 0x245a024c59b000a 0x5fc15f85e7052e 0x172c1ec80df0046) (w 0x137419785df1006 0x31ac3fa81af1002 0x2012034c7a3000a 0x172c1ec88f5008a))))) (q (q (q (q (w 0x8c26985df1006 0x1fd403481810306 0x1e32022c7a318d6 0x143d1804500f6) (w 0x1b5436886fb0ed6 0x170c2cd8049006e 0x1fe400287d902a2 0xaba01bc7a312a2)) (q (w 0x37c1cc846f0596 0x5442e589cf162e 0x15a022c3cd06ae 0x49a024c4b5058e) (w 0xabc172831b01e2 0x13f44ae40698722 0x1a4091839480f7 0x5446358c63022a))) (q (q (w 0x231440383cd06ae 0x1425a80451006 0x254401b87f70f46 0xde3ec87a30ff2) (w 0x184022cb3b0f81 0x1e8c0028b0518c6 0x32632687fa80d3 0x1e8c0da806907be)) (q (w 0x1dd43398015100a 0x1a62e180490bbe 0x11603080830089 0x1ff2034c0690fb1) (w 0x8f408b8503027e 0x9c2041c6c70e9e 0x20c0e6821502fe 0x16844a381b51766)))) (q (q (q (w 0xf9406f80db00c2 0x1a440187a3000a 0x143d187d902a2 0x1fec27d82a280d3) (w 0x2f440aa8bb3100e 0x200c3fe880507ca 0x1e8c2c785990b2a 0xcbc37e87548107)) (q (w 0x14243fe8801027e 0x1fd414e84d30a06 0x34415187fa81ab 0x1e3406a80d793ba) (w 0x37c4038023006a 0x45c2d083e5128e 0x54403481fb1006 0x20c00287a30fb2))) (q (q (w 0x1406b87a280d3 0x55431c880481ab 0x142440086450ff6 0xf944a3880701aa) (w 0x1e8c0fd88030b42 0x160415b8ab481af 0x20145af8503008a 0x27c43fd86c702aa)) (q (w 0x6d4159829d0c8a 0x14a4269808306be 0x1e8c1f28947100e 0x27613e809d0b42) (w 0x110c3138631100d 0xa744f883890a4e 0x11411d8b8d0fea 0x1b6433988a503ce))))))) (q (q (q (q (q (q (w 0x177c40287750ed6 0x170c04e8803002a 0x35c041835f036a 0x54401b80690122) (w 0x134c00287a30fb2 0x20044f9878c813b 0x34414e81ad0046 0x26440558183030a)) (q (w 0x1402485df0ee6 0x35440340db8b86 0x200c2d083e5128e 0x20c06b809d01b6) (w 0x2aa041c0370f46 0x1ff204ec2b30a1a 0xcac2e381c70196 0x2004403841709ba))) (q (q (w 0x34406a87fb0046 0x143d189dd030a 0x2743fa800b100a 0xcac16687fa81ab) (w 0x6ac4d684430646 0x2004249851104f2 0x134c28185090ffa 0x2743fa829d01aa)) (q (w 0x35600588050f46 0x143d187d902a2 0x20c3fb859b006e 0x134c26f80aa81af) (w 0x35c40140db8002 0xdc04187f701b6 0x56c07e87c0806f 0x27406a87f5025a)))) (q (q (q (w 0x1e8c002800b100a 0x2d3c07b40838b36 0x20140b387fb01af 0x37e3d1800511ea) (w 0x172c47a80d71009 0x1e3206bc7a307b2 0xd601180351452 0x106c014802506a1)) (q (w 0x1e3412683651452 0x60407081ad00c2 0x1d344c8871b006a 0x1ff42888279020a) (w 0x11dc06584d31002 0x37c06b87fb13ba 0x20142cd809d0fea 0xf6400285cb11ea))) (q (q (w 0x1e8c01b80830ff2 0x20040408388804b 0x2a422a829d0ffa 0x2ecc3fc85030a12) (w 0x201c04e87f5155a 0x1fdc2d083e5128e 0x9601b87a3004a 0x27c414e80e70fe9)) (q (w 0x8ec402819f008a 0x92400a880703d2 0x1fe405e811b0152 0x43c0da81df0f46) (w 0x1dd433986d90ed6 0x7ec3fb80490bbe 0x322014c5c30b1e 0x1e8c3fa8039181a))))) (q (q (q (q (w 0x6f46444035800a 0xabc0eb40818ba2 0xf340b3845f1432 0x20440080c90ba2) (w 0x20143d184b5000a 0xd415985d1037a 0x1142e881bd100a 0x6d42e881bd100a)) (q (w 0x1242ef87750ce6 0xa42e1858f03f6 0x72201ac7f70f46 0x1431b88050126) (w 0xa401a88070f46 0x9440180370053 0x17440718c88806b 0x12d411d824f100e))) (q (q (w 0xd406d87f9006e 0x11640080251006 0x11a4635815b011d 0x1b6402281e70122) (w 0x200426d85df0eea 0x170c0df80050f46 0xd7c0fd858f036a 0x200c01a80db0ff2)) (q (w 0x143d18073004a 0x14e4157839c808b 0x174431786310b06 0x12c03c87c08093) (w 0x9a4137821502b6 0x143d1823b035e 0x177c3ba8673006a 0x7ec02287f509be)))) (q (q (q (w 0x170c01288030b1e 0x1d5c2f985168097 0x5bc08f866b06a2 0x2e7c16082ed02da) (w 0x8c2498279020a 0x6bc27f81810ffa 0x284052817501a2 0x150c02581e712e2)) (q (w 0xd401b81b5000a 0x1db43a387750db2 0x1dcc4c8876b0e9e 0x1143fa84df0bbe) (w 0x94401858f03f6 0x195c3fd40378b86 0x322400287a30126 0x200c01a80db0ff2))) (q (q (w 0x9601b8801004a 0x1fd415e8235100d 0x1fec1db83c10fee 0x1e8c00a87f90126) (w 0x18dc4024035800a 0x75a022c035006f 0xacc1dd87f702c2 0xb9c203862a8097)) (q (w 0x2b9408180738a7a 0x123c17b804b0fea 0x1e8c0b3845f0916 0x3242e8839f000a) (w 0x201425a8045100e 0xcd4173404b806a 0x122c2478423085e 0xb9c217872480f3)))))) (q (q (q (q (q (w 0x1e603c846308b6 0x1fec3fa8167181e 0x36c1d583af0fee 0xd4402804b0ff2) (w 0x941cf80050f46 0x201431c88008097 0x1e8c4ee850902aa 0xb9420481c08107)) (q (w 0x172c2c288f50bfe 0x1fdc3fc85a106ae 0xe7c15983b50752 0x201c04187fb015a) (w 0x5840e8408f896a 0x1fe40b3845f059a 0x1fd41da83a30ff6 0x251c5af87f7013a))) (q (q (w 0x12c401808f0b8e 0x143d18025073e 0x3943fb4025896a 0x12e1d483a30ff6) (w 0x3942ca80d50fed 0x1734025816700be 0x1e8c00280b50ff2 0x67420b88048097)) (q (w 0x2d7c3fe80150fee 0x1fec32288011592 0x24405a87f90096 0x2b43d185cd03ea) (w 0x1fc40028cdb100e 0x201466d8c0e8097 0x1405a87f9002a 0x12c40187a30fe2)))) (q (q (q (w 0x23e00a803680bf 0x2d43fc804b1006 0x943f88cdb100e 0x1102012c0050f46) (w 0x58455281d11142 0x117c247848b05ee 0x1404283d302ce 0x1fbc15980c90f46)) (q (w 0xbdc039404b900a 0x2b94081848b00e7 0x1fec0b3845f091e 0x12c3fa83d7028a) (w 0x201431b88070ba2 0x1fdc06d87f9096a 0x1fbc3d18005010a 0xc3fc40a1804a))) (q (q (w 0x2774052cba709a6 0x28440180850fee 0x1401287ef02fa 0x29459340a98f46) (w 0x1fdc0328807014b 0x5f40508803010a 0x943f787a3000a 0xda012c0a90ff6)) (q (w 0x190440140a182fa 0x1205ac0ad0153 0x99c0c040bd834a 0x79c048803918d6) (w 0x170c00287a30476 0x18c0714039836a 0x17443ba86d90072 0x5401a87f902f2))))) (q (q (q (q (w 0x2f40fd864d100a 0x336c3fa84b50146 0x143d180b5100e 0xd404e8802806b) (w 0x65440040358fea 0xae437b874f1582 0x1ff424984d904f2 0x2d7c3fb83b50196)) (q (w 0xd414d83250b8e 0x1e8c66d85c3004a 0x8c0574039800a 0xf042c781fb0226) (w 0xa6c19280391006 0x336c2e18025006a 0x36c3fc4039800a 0x1e8a025c4b50096))) (q (q (w 0x200a04ec7ef014a 0x2143fb809d0096 0x1e8c01c87ef02fa 0x1201ac035000a) (w 0xd412540398142 0x545e587f88097 0x200c3d1863b100a 0xd601a88070096)) (q (w 0x12e01a80830ff5 0x110c22f81ab0ff1 0x11dc4008b390a22 0x161c2d087fd0fee) (w 0x201c5ce8abf0af6 0x9418184b50096 0x27742698155100a 0x2b401a87fb0f46)))) (q (q (q (w 0x11602281788097 0x1ff402d8b5703cd 0x2dcc28288010122 0x1b643a780ab00c6) (w 0x7ec02287750ed6 0x9401c805f036a 0x1401a87fb02ce 0x28c3fa85b50f46)) (q (w 0x123a01cc04b1006 0x117c65e848b00e6 0x1fdc06d87f90ba2 0xfa401c880700f2) (w 0x9418184b50fea 0x1401a87fb02ce 0xe602588030f46 0xf4c22f8aa50515))) (q (q (w 0x95c23281f0808b 0x1a43b587d90122 0x2143f781790052 0x1fe406d83af0fee) (w 0x1fec0b38cdb008a 0xa6c3d18005006a 0xabc025880309be 0x9418180390566)) (q (w 0x24c01b4025896a 0x94403808f0ff2 0xd43fd804b1006 0x1e2012c0050f46) (w 0x27a4291402982ce 0x195c4014035895a 0x11632888048073 0x1fcc5118645100d))))))))) (q (q (q (q (q (q (q (q (w 0x2012025c7f10cba 0x17e328805b802a 0x11201ac5030069 0x18e32e87f302fa) (w 0x17c3fc85cb0195 0x292a034c6571006 0x9e404c87c103f2 0x1fdc3ec82330f46)) (q (w 0xaf452c81c31796 0x19143288807100a 0x12c32e87f30a86 0x195c401805f0ff2) (w 0x12e03487fd00c6 0x7042c282e50bfd 0x47202fc3570b96 0x24c43f74063857a))) (q (q (w 0x2fc0308075036e 0x1a42d487ee80d3 0x5f43f9406980ea 0xba039c209040e) (w 0x2d442f487f907c2 0x1fd4022850d0b3a 0x2b9a017c0390096 0xbc0f940398cc2)) (q (w 0x1fdc52687f8808b 0x1ffc01283bd0762 0x12e1cf85e909ee 0x171c03cc639100d) (w 0x1fec0aa880501ca 0x7543ff4083805e 0xd34001800f00ea 0x1e2001c7f50706)))) (q (q (q (w 0xd94206848b08be 0x1d343e0871b02c6 0x1d424981050446 0x168c27b87ef0ffe) (w 0x1fe41e8890d0bd2 0x164428884e30006 0x1fdc13c8155100a 0xbc3fd804b0106)) (q (w 0x86a001c0450fea 0x1fec00187a3004a 0x274a001c7fd005e 0x11642ff400f88be) (w 0x172c1ab858500be 0x12e0ab8a16808b 0xe5c1c980b902c2 0xbc0aa87fa80bf))) (q (q (w 0x150c001859f006a 0x76404382388007 0x1fca01ac7ef00a6 0x1fec0aa800304c2) (w 0x19644014003805e 0x14e2d480d30006 0x16cc2dc8cdb100d 0x200c0298c8880f3)) (q (w 0x17540e940538006 0x136c27387ff0fea 0x7b2041c0031006 0x5464440858866) (w 0x4e00982ac810f 0x23e217842305cd 0x21e00180871005 0x6d40bc8ae914c9))))) (q (q (q (q (w 0x8ec3ec83bf0b72 0x29643d187f10542 0x322404989f91742 0xc401802f0ff6) (w 0x1fe404180530fde 0x200c3fb8059010e 0x21c3fc80810006 0x18c2017c0031006)) (q (w 0xabc02f831904aa 0x1282029c45f0ba2 0xbc0354059926e 0xe4a001c0031006) (w 0x2c72017c5cb07a2 0x117c017405f836a 0x16842198376805f 0x2061f0837680d7))) (q (q (w 0x20e00585931125 0x133a043c34718a9 0x200204ec4e90502 0xe444f40a18006) (w 0x8fa01cc3a7069a 0x17040c340a38452 0x2b22013c02b004e 0x14344af402b8b9a)) (q (w 0x2ae2178380814b 0xda410a857100b1 0x166c476874718c2 0x2b622c8b5a80b3) (w 0x32057c2a91621 0x862006c56f0aea 0x81c00680a30ada 0x141c595400d877e)))) (q (q (q (w 0x167405340a387aa 0x2d60af8a98814f 0x155205ec3470095 0xe8456940cb8a82) (w 0x2392069c4490b26 0xcf455e40d587aa 0x11e18f804681af 0x2ca206dc8b51145)) (q (w 0x11b40ae40df868a 0x10ac07640e18a72 0x95c12a80b881c7 0x2062d0808081cb) (w 0x200a073cc350f59 0xd6c4bb40ed8c6e 0x117c0478aea81e3 0xaac3fa83c10ff6))) (q (q (w 0x1ffc29a8a2b1506 0xc40087a3004a 0x1a843fd40f7873e 0x3dc05f83c301ca) (w 0x1ffa072c39f06ae 0xeec01287f51506 0x200407287f7077e 0x1443ff40e58006)) (q (w 0x186c07ec02501ef 0x2002081c0031002 0x14ba083c00317a6 0x4144cb829b0a2a) (w 0x13fc01187fd03fe 0x6bc06888050302 0x6ec3f7817514fa 0x299402f81e30aea)))))) (q (q (q (q (q (w 0x1b6447687471322 0x177c3ba876d0ee6 0x200408387ff09be 0x8042c685b90006) (w 0x2c3440041078132 0x4363fa81098006 0x1f6411d8103020e 0x39412a87f104ae)) (q (w 0x18409780c48207 0x1fbc2d781d901f2 0x1dd436c869700be 0x16e412f84df0bbe) (w 0x3dc02fc0990402 0x42440287f50b12 0xc400861b057a 0x177c14b820e81ef))) (q (q (w 0x173c29a84e509a2 0x186c02f87ff155e 0x8042dc80031002 0x17e00a88050b12) (w 0xc40084f100ed 0x1fe402f810c81f3 0x186c3fb80fd01ee 0x1f6400188010476)) (q (w 0x17e12a87f104ae 0x1dc3ff84df0219 0x40c3fc800109a6 0xc400861b00be) (w 0x1fec01487a280bf 0xeac1d987f70fea 0x3943fc83a5075e 0x23a014c05f073e)))) (q (q (q (w 0xd0c1ab848714be 0x1fec3fc87f708be 0xe7c1e183b3077e 0xa0a02fc0031002) (w 0x36a072c7f30586 0x121c1228539054e 0x20041a1845f079e 0xc10b40db8006)) (q (w 0x146427e8c6c81ef 0xd9a07ec0031002 0x3c41a582e71626 0x1fe400188010b0a) (w 0xf3c50541038016 0x1fec1b3834308be 0x20043a0865b0aea 0x1db4476805f0006))) (q (q (w 0x1ffc2da858d02ca 0x41e104861b01f2 0x87c3e080db0075 0x40c2d487ef020e) (w 0x3dc0b2876d11da 0x1a43fc85d101c2 0x4cc402800b0bf2 0x17c07287f70b1a)) (q (w 0x186c07c87ff0b6a 0x1fcc10480031002 0x1643b6403b800a 0xd942b3840d1712) (w 0x1ff40d88279049a 0x40c2d485a50fde 0x1a42c687f5078a 0x1fec22f8af880b3))))) (q (q (q (q (w 0x5942da865b0ffe 0x163410480031002 0x134c03b80f680bf 0x164476876d00be) (w 0x174415e80e10fee 0x186c2fc80150ff2 0x10a02cc0031002 0x14cc46940438006)) (q (w 0x2b1202fc5b50e2e 0x143f9803b00b2 0x3e2e8800e8077 0x28203bca490141) (w 0x1634041407b80f6 0x39606880a08107 0x2da07bc3db11f5 0x173452a40b78bfa))) (q (q (w 0x1ae1ee806a8207 0x2ba06bc4fd01ad 0x165c08240af879e 0x41e2c68164820b) (w 0x11200cc1f90031 0x163405940458b42 0x14e02982b08167 0x3e2087c5dd0001)) (q (w 0x284068800b1956 0x32aa089c00109a6 0x59c65e411581a2 0x134c0058114822f) (w 0x201208ac0a10002 0x454403411b8016 0x47e2138b24822b 0x3fc30482f31801)))) (q (q (q (w 0x1bcc00380eb0666 0x1cd439d82250d36 0x53c2f982730e62 0x12e425b82d108ae) (w 0x2b9c01182970616 0x1a5c35188a50352 0x1c6409d812f0db2 0x298c4de871d0e26)) (q (w 0x1f0420f801b00de 0x176c04185b708f2 0x426983a5069a 0xd0c2a182b3021e) (w 0x1ffc04f861b0142 0xfdc0898343023e 0x1fcc08a845b0142 0x45c3d140078c9e))) (q (q (w 0x284003813308b6 0x1fc40058805022a 0x45405b803a800f 0x134c06b8259000e) (w 0x1e40380a10002 0x28408d81af0265 0x1e08d8637000e 0x200dc0290075)) (q (w 0x263a003c00700ae 0x3e400340839296 0x1fd2003c00b006e 0x1c30d80438086) (w 0x2c51f40078002 0x18dc0688844816f 0x4269800b0f12 0x2c4028007016e))))))) (q (q (q (q (q (q (w 0x7e42ca81cc8003 0x82c0f34007836a 0xeec2ef40b7841a 0x13ec59640d18b1a) (w 0x3ae2838b2c81af 0x3e61a683a30499 0x37a07fc5091659 0x84c2bb40df87ce)) (q (w 0x197c0dd805d012a 0x65c0b886ab0d06 0x124c6748a790022 0x271c0f340118e8e) (w 0x1762e286d1114a 0x35a04ac1a30919 0x16ac06e40d78b3e 0x43e04d838881bb))) (q (q (w 0x29da059c0910165 0x29d2089c1af09e6 0x1fd208ac02d026a 0x2c032411787da) (w 0x2d9408b82c880cb 0x47e0198874822f 0x21a2091c3f511e9 0x251c4c941259706)) (q (w 0xf84091888f0b46 0x49e51189928247 0xeb442e898b10d1 0x141c07241298772) (w 0xe2c088853e8257 0x311c11380d303d2 0x6d4003809f0b8a 0x1a5c36c834d082e)))) (q (q (q (w 0x1c4c452871d0ce6 0x34e2cd80751312 0x223a088c12b0fe9 0x224442e800b0c76) (w 0x143443a8b270246 0x49408888510066 0x223a091c11110a2 0x2172092c00b024e)) (q (w 0x4444288125014a 0x444428811f0b9a 0x29406a8868814b 0x223a052c11110a2) (w 0xa7c42e800b01a6 0x21d409480d510d2 0x7e412f80330a1a 0x48c3f780a51056))) (q (q (w 0x45c08888510f6e 0x58c219848a8017 0x2dc0cd818e814b 0x39205bc1e903ce) (w 0x1d40fb40d389a6 0x6bc292876681ab 0x2b605682e68223 0xb9c047845915e9)) (q (w 0x90208bc35701ea 0x6cc02a411f89e2 0x48e31e880480ab 0x2012092c99b0fdd) (w 0x2aac05041278caa 0x18ec4034129900e 0x4fe27b80e48257 0x20120a3c21503d5))))) (q (q (q (q (w 0x4a409f81a70bde 0x31436480068253 0xf745a7413f83f2 0x53e11787ee8293) (w 0x15ec52f845f166d 0x6cc01e41518afa 0x160c1be403d82be 0x16e413f41538af6)) (q (w 0x52c01f80e282ab 0x126c4d8403f85c6 0x1dd433985730ae2 0x38e03a876d11da) (w 0x222042c0850fdd 0x168c3f74089837e 0x5662d787ee8297 0x8da0adc5ad0fdd))) (q (q (w 0x291c3f7415d837e 0x5865b787ee82bf 0x59622f8ae50141 0x164453c874906d5) (w 0xd5c1e48a5e82db 0x5c622f8bf682df 0x20120b9c5451129 0x5c4050417f94c2)) (q (w 0x1fcc327817e8303 0x2040c081730212 0xd5c53082870fe6 0x168407541098212) (w 0x176408b80a081d7 0x4dc3ff41178212 0x298431b888a826f 0x22340b8815082e7)))) (q (q (q (w 0xf3c07b857902e6 0x4dc17340f786ae 0x3dc444413795c2 0xd5c09b82870102) (w 0x20405780a08103 0x92040c137050e 0x2fdc05040af817e 0x3d405c80ac81ef)) (q (w 0x116420540ad879e 0x2e41cd80ef05ce 0x45c1ab80ad0afe 0x118407b40b98212) (w 0x2bc04040b98172 0x201c5d880b08103 0x172c2e880a11006 0x632057c0810172))) (q (q (w 0x2bc05680a10686 0x45c1ab80810172 0x6bc3b340818212 0x2042188036815b) (w 0x28407588071006 0xde040808f02de 0x12e1e783430095 0xdc56b8b3316cd)) (q (w 0x1fec326811a8103 0x33a2057c001011f 0xd6417340b18e96 0x3ae04f813e8173) (w 0x352077c01510d5 0x1dd433980751922 0x3d6306836481ab 0x3de0bc891911dd)))))) (q (q (q (q (q (w 0x1dd409786d9016d 0x5e407b81550e82 0x2de0da80990402 0x117c070894105cd) (w 0xf3c0748343100e 0x10207bc11d0142 0x10608e80f70c36 0x1fd2049c0930239)) (q (w 0x740d840f78082 0x137c3ff80a10082 0x4a43ff401d81ee 0x3dc00e84d91006) (w 0x29c596888081ef 0x29e00e84d301ee 0x7405380d71005 0x65405040a78142))) (q (q (w 0x7600e80a701de 0x474401859d01fd 0x176c1dd80e6814f 0x39c0b5884681cf) (w 0x180405b87d881cf 0x163c2dc801d04be 0x98a05bc075014e 0xd943fa827304f2)) (q (w 0x154c13840ef881a 0x11840778617091a 0x1d410a80b702ae 0x1dd43398041113e) (w 0x7ec2ef876d11da 0x29c00e858f0b72 0x39c3fb82850f46 0x7604980a70082)))) (q (q (q (w 0x20451982330111 0x1fe407d8357078e 0x5f4050801d002a 0x13640588718803b) (w 0x1062cb8adf04f2 0x1ffa040c4d90209 0x24e0948025804a 0x24a053c0010191)) (q (w 0xd143fa4093817e 0xefc09681e48163 0x29843fb8069141e 0x2de05080a31006) (w 0x39e22c845d05cd 0xd5c17082af005d 0x35c1498291008a 0x117c065402f8252))) (q (q (w 0x1fcc56282e11282 0xd0c1e7850b015a 0x47c01b829505fa 0x1502022c3830142) (w 0x141c041848708be 0xbec02288030146 0xe0c08f829505c2 0x2841a183cf006e)) (q (w 0x2a941628184808b 0xdc06d84870882 0x20e0738343079e 0x824056c0e50fe5) (w 0x200c0418c0e81df 0xa2406b84fd100a 0x116050804501fa 0x28406b8c0f1005))))) (q (q (q (q (w 0x4b403a80b28107 0x1fdc2be815b073a 0xa344f482af091a 0x3bc17082fb05ea) (w 0x16d402287f509be 0x174406b88030ffe 0xea059c45f0142 0xd5c1e381d700a6)) (q (w 0x174422f80b3051e 0x28406b8803008a 0x20c40240b3817e 0x2ca041c0a100ce) (w 0x20e04180a11892 0x100c010854f01b9 0x59c2ea8a2f0996 0x1e8c002802507a6))) (q (q (w 0x1fc2010c0a10106 0x8200ec08d003a 0x303a010c0a109fe 0x10bc1e3848708be) (w 0xa44300802f1006 0x11401080cd0526 0xb0c401402f8142 0x201400e87f3183e)) (q (w 0x8414983c7005e 0x14242aa4021808a 0x3b405081290a82 0x201417e82f505c2) (w 0x186c01087f9002a 0x16841ee8230805f 0x20143f9864f1006 0x28401087f9002a)))) (q (q (q (w 0x171c2848764808b 0xa7400f85df1006 0x7f426487ff09b2 0xec402287f10b8a) (w 0xb8415680050fe6 0x1fd400a88050b22 0x1ff401087f9050e 0x2840178807051a)) (q (w 0x27c41008af2803f 0xa7428485271006 0x1ffc2ad855709b2 0xec404f8113035e) (w 0x1fe42e280a10b22 0x55c5a040458042 0x1fc439680bb0107 0x97c01887a3008a))) (q (q (w 0x20140178807003e 0xa343fa87fd002a 0xbec14382f505fa 0xa4200fc0210ff2) (w 0x28400f82b3126a 0x1fd403d8110805f 0x7400f80a1005e 0x200a018c5ef005f)) (q (w 0x2841b98b190076 0x13201dc3db005e 0x28401d8bf71276 0x16a01dc3db003e) (w 0xa4401d88070062 0x7e00f80210ff2 0x28427d80670245 0xc600f802f0fe6)))))))) (q (q (q (q (q (q (w 0x200a01dc0151955 0x843fc803b0062 0x171c3b24031805e 0x994401403b89f6) (w 0x7c01888070076 0x1fe4050802f0fe6 0xcc147401f8042 0x28427d859f13d2)) (q (w 0x7c3fb80011006 0xa4a017c0210ff2 0x4401802f0066 0x843fc801f0fee) (w 0x150445e81268003 0x141c00087fb0aaa 0x2c3f981290142 0xa4c19e80030566))) (q (q (w 0xbf417d82e10142 0x4047401f852a 0x8600f88030fee 0x2f940f0821503dd) (w 0x16d43f98807100a 0x15c32d86410c9a 0x8408f80250ffe 0xa5417d801f1006)) (q (w 0x9cc05087f70526 0x92a00fc0010ff6 0x1fec3fc801f057a 0x15a010c8050002) (w 0xbe26981b10482 0x176451185ff0b09 0x81c3f88159006a 0x82018c3570402)))) (q (q (q (w 0x8600087fb0c9a 0x844018a4d003d 0x13cc07240218ff2 0x51201ac025000a) (w 0x8400087fb002a 0x144c17080ca802b 0x2842848291019a 0x186c00a88030252)) (q (w 0xacc00582508043 0x43fd80030042 0x201a010c0151006 0x200c2d080210396) (w 0x5600f80a1002a 0x43fd86550159 0x5427d8067100a 0x364402401f8142))) (q (q (w 0x1fec32680150142 0x600f88030002 0x8c15380b705cd 0xd0c16b80e9059e) (w 0x1cc32d87fb079e 0x200c2da858b005e 0x47c28580a30ffe 0x403b87fd0142)) (q (w 0x16410240158706 0x1440287f3002a 0x184421f815c800b 0x384173851d0216) (w 0x1fec12888070bf2 0x142407f80f1024a 0x14401859d0b96 0x201408e88050142))))) (q (q (q (q (w 0x2840ca80a8800b 0x2014002801d0ff6 0x7e05f8034802b 0x1cc017815519b5) (w 0x403b87fd0b2e 0x1fec09c83b900d2 0x1fe452c87d9003a 0x740ca8802803b)) (q (w 0xa4401401d8142 0x1e8c0128093174a 0x46c00e40218142 0x1400a88070042) (w 0x18c3fb4005900a 0x201400a8807000a 0x561a38054800b 0x12c200ec3410079))) (q (q (w 0x157c071402182b6 0xd626b805e804b 0x2201dc3c50229 0x164c26c834d0746) (w 0x42004c2790236 0x193400240118b86 0x11631b8004807b 0x824026c10d0fe5)) (q (w 0x15e327800480ab 0x1fea02cc64f1005 0x954607405b807a 0x7e00f80a080bf) (w 0x18ba010c4ff0041 0x1fec40380e70052 0x193c32686370fe6 0x167c28d8803000a)))) (q (q (q (w 0xa0425884af0af6 0x18e00080a109fe 0x1ffa017c383005d 0x174408385b50232) (w 0x2840028637100e 0xbc00f87a3040e 0x2a0c3fa406780c6 0x16cc12687ff100e)) (q (w 0xefc05085670b6a 0x872034c01f0f46 0x1d413c808101ea 0x7ba039c74711da) (w 0x1d406a849f01ea 0x1db447683bf040e 0x1fd406d8c0e80ef 0x1f0432682790ff6))) (q (q (w 0x1a403b800d0942 0x1db401288ed0e8e 0x81c1df802f00ce 0x1e8c03a80050b2a) (w 0x3603187fd003e 0x9628782470ab5 0x6240b686fb0046 0x10456f81c50e32)) (q (w 0x136413c87fb082e 0x17a40d7800b07a2 0x1400182030fe6 0x1ff400f87a300ea) (w 0x1ffc050850900c6 0x10600688030252 0x1d2c01180250101 0x2b7c37c87190312)))))) (q (q (w 0x2c26c827900e6 0x195420b87f3035e 0x1e8c03a80050006 0x1ffc0508509003e) (w 0x2f1c3fd40258252 0x18c3fe8041004a 0x3440180a10a12 0x1fec51b87f4804b)) (w 0x200c01283b9077a 0x7c3d180a1001a 0x345e487f6801b 0x258142)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,197),(1,113),(2,124),(3,93091900066591091609247764),(4,3800484190580992712726),(5,136902150586440),(6,14429102133),(7,1148541614467752086),(8,312064763464505178987474113005296607474139985606778886),(9,8302025742748487311520),(10,8892344059556766269576),(11,125732122559045669837373448),(12,287228385538451353318900047892),(13,17114325113),(14,8892253987565024190600),(15,153),(16,132506520682548),(18,16711868469),(19,8376892688969767052955845499494409),(20,140200686116985),(21,136905372770487),(23,125358754963561),(24,76170370384528801364647961),(25,16711950537),(26,7424248318090267641827968351322182),(27,123709488275657),(28,26297272838395678129823769),(29,20106967047813607353775165082366558225),(30,991329),(31,66196547806158497378369680),(33,109959619485801),(34,1040505),(35,16040312975),(36,631422266302677912840922710166),(37,8892344071655152689311),(38,589888),(39,292180448775620523464566497305),(40,16175128702),(41,5172583969359294525661622545424536),(42,66525285785625),(43,991297),(44,16644022337),(45,1835129),(46,1022565072027804383796517068822),(47,869299743724904569),(50,69825498636373),(53,9187491975735597891741),(57,69288544836535373050657345516545155097),(60,12953002103),(62,1108003169030824088),(65,9408852908468268966047),(66,1013428127953821748),(67,8892344074404938391697),(68,85772108734517),(74,56829060906722462524092444364249907273),(75,108202919607636519910301769),(78,1085494519158849732),(80,240),(82,8302034751048126046365),(83,68727597621333),(85,8892344072205713907872),(87,8120885333),(88,123709085065288),(90,1085473625686122641),(92,117112150016204),(94,72846082639510307039600785),(96,160632553102242524999852142728187121704980),(100,15033409657),(103,8892344075504718160017),(104,113643491687322916473086008),(105,1581161),(111,9408960997607634886801),(117,2535519104199723463555937063870484),(121,15620214017937585642841472216059789332),(124,12544240881519320178708),(128,103367843513966311968006217),(129,1121502422369558678),(135,103366625961301252495368217),(144,59485508672314747789346716269643661385),(148,2040039),(149,17046675553),(152,56826890376898315890425389822840610820),(153,12885926009),(161,1085491219885859022),(163,106114683740193),(164,136905372737749),(165,16712114228),(167,106115556941876),(169,1130522268021588116),(172,16443416628),(175,136904768413748),(176,9932931124),(178,1148541614467653792),(189,812120101569158100485778120709),(197,9408924968811890991249),(204,103367511418528140332621849),(208,132504104698016),(219,85772108210197),(220,693273021061321328070676889617),(235,9076811516241478590662),(242,20106967047813607907177487843408904200),(264,1085473625350602911),(274,8296352310013491277394380142559236),(290,123709890871453),(315,107599010100150317097787465),(367,224306412503116),(376,693273021577830175329086578713),(388,108203214755541699263078479),(393,1013430876934627488),(426,12618036865012607426579),(434,12544200349672429617172),(444,990910679573102740),(452,12617996333166656798742),(792,140203706269886),(825,3547445),(843,3547417),(848,9408852906269715611798),(863,220458121805900),(876,3547447),(880,33853465129440271045066768),(928,2454463747326441678224943078383636),(931,3416421),(935,3383655),(1106,3383639),(1108,1785005566613209172068741805162504),(1142,3416405),(1177,140204444647656),(1190,132504104714400),(1193,14429634614),(1224,3514697),(1245,215427259092119380839597547540),(1267,68010194889103605864071327),(1279,9408965512753745215647),(1293,102763306808172203745714201),(1296,140204242903223),(1307,136905372737737),(1323,118210453495967),(1334,886400735277397600364078424137),(1338,20106967047813607907177487843408920584),(1344,1148550411634589886),(1370,9187451443338951557268),(1380,136905708413157),(1383,1842020078028251140),(1384,75264709114053204440055960),(1395,103366404595866019574505497),(1404,1148555360108077278),(1476,113643491687322916674248729),(1492,136905708437745),(1496,8892344070555641061533),(1543,17046675577),(1548,9408965512753745240223),(1571,11437373172956055117849),(1641,1148555358832697527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1885734 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x200a020c0510141 0x200a01ec025007a 0x200a028c02500ae 0x54a031c025008a) (w 0x117c57c80a50112 0x7c0008063100e 0x1fcc00687f7078e 0x28401e87fb00a2)) (q (w 0x117c02981d680c7 0xf1c01b83570ba2 0x1443f98063181e 0x343fb803d0ff6) (w 0x944018005003e 0x1f6460c8c0e801b 0x1ff427281e5026a 0x15ec2d582070b6e))) (q (q (w 0x1ac1bb88030af2 0x18405c83b1005a 0x2ac18987f50f1a 0x58c5d8808706f2) (w 0x7c3d180010866 0x343fc80050b2a 0x4bc07940258142 0x201c23287d90136)) (q (w 0x343fc83b30c6e 0x7c3d1806d0886 0x178201ec0050452 0x2ad4028c5810a12) (w 0x28400080538b42 0x200c103803c80c7 0x9404487c100c6 0x1e32012c01f0f46)))) (q (q (q (w 0x4ec26f848f0162 0x6d40758741025a 0x2be466987ff0fe2 0x16dc1d98637100e) (w 0x18c03682291006 0x29404487c102a6 0x40508005004a 0x343fc801f0f46)) (q (w 0x193c0298802804b 0x405080050112 0xf601287f3003e 0x2842d0805100d5) (w 0x1fcc02c8001007a 0x1fc2012c005004a 0x28400280070422 0x1fc2003c01f0f46))) (q (q (w 0x1e8c11d8253188e 0xf600687f9003e 0x1c10a81af04d9 0x1b6401e86730142) (w 0x15c3f98157000f 0xf601283dd1006 0x119412b8a810ffd 0x18dc5c4880709be)) (q (w 0x284002803d0eea 0x1fe42db801f0f46 0x200c02b87f3001a 0xe7c1ed87f507ba) (w 0x10c5c4403d804a 0x7c3d180050c6e 0x10e00687f90b6e 0x15642ab84ff0a49))))) (q (q (q (q (w 0x6bc1a38015008e 0x4d4011878d003a 0xbc406280c70f82 0x26c02187750d2e) (w 0x15c3f9803d0fb2 0x1fe400286010142 0x81c1ed839f001a 0x1e8c01283dd1006)) (q (w 0x9dc0984015803e 0xe2c08785710532 0xec3c680cf0886 0x1654050809b0332) (w 0x7c3d18207000a 0x139400687f90b6e 0x140c58c0e803b 0x20c60740238142))) (q (q (w 0xce40a1403b800a 0x1f64011803f0076 0x1c43fa87fd003a 0x1b43e080a100c2) (w 0x1d1c00f87a3002a 0x10c3b588a50eda 0xe7c1ed83dd1006 0x2543ff401d804a)) (q (w 0x12c4259809d0aa2 0x742d5837f0696 0x58c3b58013114a 0x1fe400080a10086) (w 0xf6c3fa839f001a 0x18401283dd1006 0x1e8c00a806d0f82 0x200c0028133003e)))) (q (q (q (w 0x1f62009c02507ba 0x1dd434b82f1000e 0x1b432787f30086 0x4c24284330f82) (w 0xf6c1ee8803040e 0x7c3d18025073e 0x1e00687f9000a 0x18ec002401380b6)) (q (w 0x171c2848ad0802b 0x2c1598015100e 0xc3f980131006 0x1fec006801f0142) (w 0x1fec0028655000e 0x13640604007800e 0x7e43f8802b0ffa 0x1d400285950142))) (q (q (w 0x7c3d180070fee 0xc005829d0b82 0x343fc81290ffe 0x26c08187d88027) (w 0xac3fe80090122 0x343fc801f0f46 0x4a43ff80070fee 0x5605080030016)) (q (w 0x1fc44dd81470071 0x2c14e8013002a 0x343fc8003035e 0x1e8c00387f700ea) (w 0x4a43ff80a1003e 0x1fd406f88068017 0x50414e82430f1a 0x3ac01c80190fb2)))))) (q (q (q (q (q (w 0xe9c03a8595009e 0x1fe409487ff0b82 0x19543fd8221001a 0x7c3d180070fee) (w 0x9c00b4013800a 0x9e4039829d0e26 0x1fd426c80f90926 0x17345648a370ffa)) (q (w 0x80c3fd80130fe2 0x1ffc00587f30caa 0x1d405080050252 0x1fe400387f7074e) (w 0x2e00f87a3001a 0x1fdc00680af0ff1 0x2c4014007800e 0x27c0044007800e))) (q (q (w 0x840af87fd0fe2 0x28401987f50a12 0x1c00f87a30002 0x201a004c1290ffe) (w 0x284284893300ca 0x243fd80070296 0x1424499812a8013 0x1c0a580050142)) (q (w 0x2c0a487fa8017 0x200c00487f70142 0x52c5d480a08013 0x243fc85cb000e) (w 0x34c3f940099006 0x7c3d18a750c9e 0x242dc80050b12 0x12d40248c0e8017)))) (q (q (q (w 0x2840258009000a 0x3611d84610fe6 0x343ff8a81181d 0x24400480050142) (w 0x2c04c87d908c2 0x3600f87a30476 0x160c02483cf0d41 0x174431889ff0a6a)) (q (w 0x11840068243100e 0x2c04880990fb2 0x7c3d180a10476 0x3602b80088017) (w 0x303c12b8a810091 0x118400687f30096 0x22a404880990fb2 0x1400f87a30142))) (q (q (w 0x22005c00b0012 0x9e43fb400d808a 0x24436c800f0022 0x29d43fe87750eda) (w 0x137c01085df03ca 0x4050817502ee 0x1624003801f0f46 0x2c00485b9000a)) (q (w 0x18c2005c00d100e 0x2c3ff85350036 0x284006880708be 0x5344f3400b8012) (w 0x6dc04c82450fb2 0xb3c0f28a75054e 0x1fdc010850b005e 0x1fd401b8343079e))))) (q (q (q (q (w 0x405085b90016 0x1624003801f0f46 0x1fca005c0050012 0x18dc403864f1442) (w 0x1fc42ec8009000a 0x193c026400b8016 0x460048005001f 0x1e340b4802904dd)) (q (w 0x201c008802d035e 0x2c32786370fe6 0x7c3d180a1000a 0xdc3fa400b8012) (w 0x1e8c1df83c50fee 0xc2008c009003e 0xf1c2c28377080e 0x1804000815906ae))) (q (q (w 0x8043f885d9000a 0x1c00f87a30012 0x30c04889528027 0x107c1b2871d0d2e) (w 0x1e343e0802d00de 0x804002816902c6 0x1fdc13c82090fe6 0x843fe80550026)) (q (w 0x1e8c00480110016 0x2840008007003e 0x4c02f894c8027 0x80410487f10fe6) (w 0x1e8c05080050016 0x2e0088009003e 0x1f043c6814f0169 0x1e8c050812f026a)))) (q (q (q (w 0x282008c007003e 0x286c0b040138342 0x4c0a7808b0f82 0x804068876d11da) (w 0x1f6452b87f100f2 0x7c3d180050022 0x34c1af800b025a 0x303a008c009000e)) (q (w 0x1400887f502ca 0x4cc005812d0012 0x1e32008c0050012 0x4ec3f987d9017a) (w 0x2143e0813d025e 0x2c00887f7078e 0x1c00f87a30142 0x2e00280090192))) (q (q (w 0x1fe400280a70011 0x3402040118016 0x2426b87ff001b 0xd4c53681208027) (w 0x17457383890c4e 0x25c14e88a5013e 0x1d7a00ac4930e9e 0x48401a8353044a)) (q (w 0xd5414e874f0766 0x6e403f4017914a 0xb7c3458acf018e 0x190408086e10d7e) (w 0x9c15f8309002e 0xd5413b817b002a 0x440038003053a 0x1db43a387750d2e))))))) (q (q (w 0x1dcc4c8874f114a 0x1dac00687ff0926 0x1e8c1d980130bbe 0x16dc0028589003e) (w 0x3c004800b0ff2 0xe3fe8009000a 0x18dc40385d300f9 0x80410487f10fe6)) (q (w 0x7c3d180050006 0x1c010800b0012 0xa10002 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h64 h81 h92
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u84 := (R u81 (R Z3982 u20 20) 81)
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1885734 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u81 Z4010 81),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1404,(R u37 Z2290 37),Z3158⟩,⟨⟨Z497,Z4145,Z497,Z497⟩,Z1730,(R u64 Z2445 64),Z3399⟩,⟨Z697,(R u101 Z1941 101),Z2687,Z3663⟩,⟨(R (R u84 (R (R Z1036 u82 82) u83 83) 84) u92 92),Z2169,(R u121 Z2937 121),Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4053,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1513,Z2353,(R u64 Z3219 64)⟩,⟨Z524,Z1782,Z2562,Z3454⟩,⟨Z758,Z2009,(R (R Z2802 u86 86) u117 117),Z3718⟩,⟨(R u21 Z1143 21),Z2224,(R u121 Z2975 121),Z3919⟩⟩,⟨⟨⟨Z308,Z4076,Z308,Z308⟩,Z1559,Z2380,(R u64 Z3270 64)⟩,⟨Z573,Z1844,Z2615,Z3524⟩,⟨Z794,Z2053,(R (R Z2858 u87 87) u117 117),Z3773⟩,⟨Z1291,Z2240,(R u57 Z3013 57),(R u81 Z3942 81)⟩⟩,⟨⟨⟨Z459,Z4122,Z459,Z459⟩,Z1609,Z2415,Z3318⟩,⟨(R Z617 u92 92),(R u101 Z1889 101),Z2658,Z3610⟩,⟨Z818,Z2135,(R u57 Z2917 57),Z3829⟩,⟨Z1352,Z2263,(R Z3099 u128 128),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4034,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1413,(R u101 Z2316 101),(R u64 Z3173 64)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4151,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,Z1750,Z2483,Z3413⟩,⟨Z704,(R u37 Z1961 37),(R u84 Z2691 84),Z3670⟩,⟨(R (R u84 (R Z1041 u82 82) 84) u92 92),Z2192,(R u57 Z2947 57),Z3881⟩⟩,⟨⟨⟨Z154,Z4058,Z154,Z154⟩,Z1519,Z2361,Z3237⟩,⟨Z531,Z1799,Z2579,Z3475⟩,⟨Z773,Z2024,Z2811,Z3742⟩,⟨Z1190,Z2228,(R u121 Z2979 121),Z3925⟩⟩,⟨⟨⟨Z353,Z4104,Z353,Z353⟩,Z1566,Z2388,(R u64 Z3274 64)⟩,⟨Z590,Z1853,(R Z2641 u113 113),Z3564⟩,⟨Z804,Z2060,(R u64 Z2873 64),Z3778⟩,⟨Z1309,Z2251,(R u121 Z3027 121),Z3949⟩⟩,⟨⟨⟨Z469,Z4129,Z469,Z469⟩,(R (R Z1654 u92 92) u128 128),Z2421,Z3323⟩,⟨(R Z643 u5 5),Z1905,Z2674,Z3620⟩,⟨Z823,Z2141,(R u57 Z2922 57),Z3854⟩,⟨Z1365,Z2267,(R (R Z3103 u92 92) u128 128),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4041,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1461 21),Z2335,(R Z3205 u128 128)⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,(R (R Z1761 u66 66) u97 97),(R Z2487 u128 128),Z3433⟩,⟨Z734,(R u101 Z1985 101),Z2764,Z3696⟩,⟨(R u21 Z1078 21),Z2213,(R u57 Z2951 57),Z3906⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4064,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1539,Z2367,(R Z3261 u128 128)⟩,⟨Z544,(R (R Z1815 u67 67) u97 97),(R (R Z2591 u82 82) u113 113),Z3498⟩,⟨Z779,Z2035,(R Z2829 u53 53),Z3752⟩,⟨(R u84 Z1227 84),Z2232,Z2999,Z3931⟩⟩,⟨⟨⟨Z375,Z4110,Z375,Z375⟩,Z1577,Z2399,(R u64 Z3278 64)⟩,⟨Z598,Z1867,(R (R Z2646 u83 83) u113 113),Z3572⟩,⟨Z809,(R u57 Z2074 57),Z2897,Z3786⟩,⟨Z1314,Z2255,(R u121 Z3037 121),Z3954⟩⟩,⟨⟨⟨Z473,Z4133,Z473,Z473⟩,(R (R Z1658 u92 92) u128 128),Z2427,Z3331⟩,⟨(R (R (R Z669 u69 69) u73 73) u93 93),(R u37 Z1913 37),Z2679,Z3644⟩,⟨(R (R Z904 u17 17) u20 20),Z2156,(R u57 Z2926 57),Z3862⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),Z2271,(R u57 Z3111 57),(R u81 Z3986 81)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4047,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1506,Z2342,(R Z3210 u128 128)⟩,⟨Z518,Z1770,Z2545,Z3441⟩,⟨Z747,(R u101 Z1996 101),Z2790,Z3712⟩,⟨(R u21 Z1085 21),Z2220,(R u57 Z2955 57),Z3914⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4070,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1550 u86 86) u93 93),Z2371,(R u64 Z3266 64)⟩,⟨(R (R Z559 u67 67) u73 73),Z1839,Z2604,Z3505⟩,⟨Z784,Z2045,Z2840,Z3756⟩,⟨(R u57 Z1245 57),Z2236,(R u57 Z3003 57),Z3937⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4114,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1598,Z2409,(R u64 Z3282 64)⟩,⟨Z613,(R u37 Z1873 37),Z2650,Z3579⟩,⟨Z814,(R u121 Z2096 121),(R Z2910 u128 128),Z3817⟩,⟨(R (R (R Z1338 u82 82) u89 89) u92 92),Z2259,(R u121 Z3041 121),(R u81 Z3962 81)⟩⟩,⟨⟨⟨Z478,Z4139,Z478,Z478⟩,Z1726,Z2435,Z3352⟩,⟨Z691,(R u101 Z1934 101),(R u84 Z2683 84),Z3653⟩,⟨(R (R Z957 u17 17) u20 20),Z2165,(R u121 Z2930 121),Z3868⟩,⟨Z1397,(R u37 Z2278 37),(R u121 Z3132 121),(R u81 Z3998 81)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u81 Z4012 81),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1406,(R u101 Z2304 101),Z3166⟩,⟨⟨Z498,Z4146,Z498,Z498⟩,Z1732,(R u64 Z2449 64),Z3403⟩,⟨Z698,Z1958,(R u84 Z2688 84),Z3665⟩,⟨(R (R u84 (R (R Z1037 u82 82) u83 83) 84) u92 92),Z2170,(R u121 Z2940 121),Z3876⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,Z1514,Z2356,(R u64 Z3221 64)⟩,⟨Z528,Z1785,Z2563,Z3458⟩,⟨Z766,Z2011,(R (R Z2803 u86 86) u117 117),Z3721⟩,⟨(R u21 Z1144 21),Z2225,(R u121 Z2976 121),(R u81 Z3921 81)⟩⟩,⟨⟨⟨Z309,Z4077,Z309,Z309⟩,Z1560,Z2382,(R u64 Z3271 64)⟩,⟨Z587,Z1845,Z2616,Z3525⟩,⟨Z796,Z2054,Z2859,Z3774⟩,⟨Z1296,Z2242,(R u57 Z3014 57),Z3944⟩⟩,⟨⟨⟨Z460,Z4123,Z460,Z460⟩,Z1620,Z2416,Z3319⟩,⟨Z621,(R u101 Z1891 101),Z2659,Z3613⟩,⟨Z819,Z2138,(R u57 Z2918 57),Z3830⟩,⟨Z1362,Z2264,(R (R Z3100 u92 92) u128 128),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4035,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1449 21),Z2325,(R u64 Z3174 64)⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4152,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,Z1752,(R Z2484 u128 128),Z3417⟩,⟨Z719,(R u37 Z1969 37),(R u84 Z2692 84),Z3675⟩,⟨(R u21 Z1044 21),Z2193,(R u57 Z2948 57),Z3885⟩⟩,⟨⟨⟨Z156,Z4061,Z156,Z156⟩,Z1521,Z2362,(R Z3258 u128 128)⟩,⟨Z532,Z1808,(R Z2588 u113 113),Z3488⟩,⟨Z775,Z2028,Z2812,Z3745⟩,⟨Z1196,Z2229,(R u121 Z2980 121),Z3928⟩⟩,⟨⟨⟨Z360,Z4105,Z360,Z360⟩,Z1570,Z2389,(R u64 Z3275 64)⟩,⟨Z591,Z1854,(R (R Z2642 u83 83) u113 113),Z3566⟩,⟨Z806,Z2064,Z2882,Z3780⟩,⟨Z1310,Z2252,(R u121 Z3028 121),Z3951⟩⟩,⟨⟨⟨Z470,Z4130,Z470,Z470⟩,(R (R Z1655 u92 92) u128 128),Z2424,Z3325⟩,⟨(R Z644 u5 5),(R u37 Z1907 37),Z2675,Z3632⟩,⟨Z824,Z2142,(R u57 Z2923 57),Z3858⟩,⟨Z1366,Z2268,(R (R Z3104 u92 92) u128 128),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4042,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1462 21),Z2336,(R Z3206 u128 128)⟩,⟨⟨Z513,Z4165,Z513,Z513⟩,(R (R Z1762 u66 66) u97 97),(R u57 Z2490 57),Z3436⟩,⟨Z737,(R u101 Z1986 101),Z2770,Z3707⟩,⟨(R u21 Z1081 21),Z2217,(R u57 Z2952 57),Z3907⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4067,(R Z165 u20 20),(R Z165 u20 20)⟩,Z1542,Z2368,(R Z3262 u128 128)⟩,⟨Z545,Z1818,(R (R Z2592 u82 82) u113 113),Z3500⟩,⟨Z780,Z2036,(R Z2830 u53 53),Z3753⟩,⟨Z1228,Z2233,(R u57 Z3000 57),Z3932⟩⟩,⟨⟨⟨Z376,Z4111,Z376,Z376⟩,Z1585,Z2400,(R u64 Z3279 64)⟩,⟨Z604,Z1868,Z2647,Z3574⟩,⟨Z810,(R u57 Z2076 57),Z2901,Z3789⟩,⟨(R (R (R Z1335 u82 82) u89 89) u92 92),Z2256,(R u121 Z3038 121),Z3957⟩⟩,⟨⟨⟨Z474,Z4134,Z474,Z474⟩,Z1712,Z2428,Z3339⟩,⟨Z671,Z1931,(R u84 Z2680 84),Z3645⟩,⟨(R (R Z906 u17 17) u20 20),Z2160,(R u57 Z2927 57),Z3863⟩,⟨(R (R Z1390 u89 89) u92 92),Z2272,(R u57 Z3112 57),(R u81 Z3988 81)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4048,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1507,Z2346,Z3211⟩,⟨Z519,Z1771,Z2551,Z3443⟩,⟨Z749,(R u101 Z1997 101),Z2791,Z3713⟩,⟨(R u21 Z1140 21),Z2221,(R u57 Z2956 57),Z3916⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4071,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1553,Z2372,(R u64 Z3267 64)⟩,⟨(R (R Z560 u67 67) u73 73),Z1840,Z2607,Z3517⟩,⟨Z788,Z2048,Z2849,Z3757⟩,⟨(R u57 Z1248 57),Z2237,(R u57 Z3010 57),Z3938⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4116,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1600 u87 87) u93 93),Z2411,(R u64 Z3283 64)⟩,⟨(R Z614 u92 92),(R u37 Z1875 37),Z2652,Z3598⟩,⟨Z815,(R u121 Z2102 121),(R Z2911 u128 128),Z3820⟩,⟨(R (R Z1339 u82 82) u89 89),Z2260,Z3052,Z3964⟩⟩,⟨⟨⟨Z479,Z4140,Z479,Z479⟩,Z1727,(R u64 Z2438 64),Z3353⟩,⟨Z692,(R u101 Z1936 101),Z2684,Z3656⟩,⟨(R (R Z959 u17 17) u20 20),Z2166,(R u121 Z2931 121),Z3871⟩,⟨Z1398,(R u37 Z2284 37),(R u121 Z3137 121),(R u81 Z4000 81)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u81 Z4014 81),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1407,(R u101 Z2307 101),Z3168⟩,⟨⟨Z501,Z4147,Z501,Z501⟩,(R Z1735 u33 33),Z2474,Z3408⟩,⟨Z700,(R u37 Z1959 37),(R u84 Z2689 84),Z3666⟩,⟨(R (R u84 (R (R Z1039 u82 82) u83 83) 84) u92 92),Z2188,(R u121 (R (R Z2945 u89 89) u113 113) 121),Z3877⟩⟩,⟨⟨⟨Z148,Z4056,Z148,Z148⟩,Z1517,Z2358,Z3227⟩,⟨Z529,(R Z1788 u33 33),Z2565,Z3465⟩,⟨Z771,Z2016,(R (R Z2804 u86 86) u117 117),Z3722⟩,⟨Z1154,Z2226,(R u121 Z2977 121),Z3923⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),Z4078,(R (R (R Z349 u67 67) u69 69) u87 87),(R (R (R Z349 u67 67) u69 69) u87 87)⟩,Z1561,Z2383,(R u64 Z3272 64)⟩,⟨Z588,Z1848,Z2618,Z3543⟩,⟨Z801,Z2055,(R u64 Z2861 64),Z3775⟩,⟨Z1299,Z2243,(R u57 Z3015 57),Z3945⟩⟩,⟨⟨⟨Z463,Z4125,Z463,Z463⟩,Z1627,Z2418,Z3321⟩,⟨Z622,(R u101 Z1895 101),Z2661,Z3614⟩,⟨Z821,Z2139,(R u57 Z2920 57),Z3833⟩,⟨Z1363,Z2265,(R (R Z3101 u92 92) u128 128),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4038,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1452 21),Z2329,Z3178⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4153,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1755,(R Z2485 u128 128),Z3427⟩,⟨Z723,(R u37 Z1972 37),(R u84 Z2693 84),Z3689⟩,⟨(R u21 Z1050 21),Z2194,(R u57 Z2949 57),(R u81 Z3899 81)⟩⟩,⟨⟨⟨Z159,Z4062,Z159,Z159⟩,Z1524,Z2365,(R Z3259 u128 128)⟩,⟨Z533,(R (R Z1813 u67 67) u97 97),(R (R Z2589 u82 82) u113 113),Z3491⟩,⟨Z777,Z2029,Z2813,Z3746⟩,⟨(R u84 Z1225 84),Z2230,(R u121 Z2981 121),Z3929⟩⟩,⟨⟨⟨Z365,Z4106,Z365,Z365⟩,Z1571,Z2394,(R u64 Z3276 64)⟩,⟨Z592,Z1855,(R (R Z2643 u83 83) u113 113),Z3569⟩,⟨Z807,(R u57 Z2067 57),Z2886,Z3782⟩,⟨Z1311,Z2253,(R u121 Z3029 121),Z3952⟩⟩,⟨⟨⟨Z471,Z4131,Z471,Z471⟩,(R Z1656 u128 128),Z2425,Z3327⟩,⟨Z648,(R u37 Z1908 37),(R u84 Z2677 84),Z3635⟩,⟨Z901,Z2143,(R u57 Z2924 57),Z3859⟩,⟨Z1367,Z2269,Z3105,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4043,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1500,Z2340,(R Z3207 u128 128)⟩,⟨⟨Z515,Z4166,Z515,Z515⟩,(R (R Z1763 u66 66) u97 97),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3437⟩,⟨Z743,(R u101 Z1987 101),Z2771,Z3708⟩,⟨(R u21 Z1082 21),Z2218,(R u57 Z2953 57),Z3908⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4068,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1545,Z2369,Z3263⟩,⟨Z548,Z1822,Z2594,Z3501⟩,⟨Z782,Z2042,Z2837,Z3754⟩,⟨(R u57 Z1239 57),Z2234,(R u57 Z3001 57),Z3933⟩⟩,⟨⟨⟨Z404,Z4112,Z404,Z404⟩,Z1586,Z2401,(R u64 Z3280 64)⟩,⟨Z606,Z1869,Z2648,Z3577⟩,⟨Z812,(R u57 Z2080 57),(R Z2906 u128 128),Z3791⟩,⟨(R (R (R Z1336 u82 82) u89 89) u92 92),Z2257,(R u121 Z3039 121),Z3959⟩⟩,⟨⟨⟨Z475,Z4137,Z475,Z475⟩,Z1723,Z2430,Z3341⟩,⟨Z681,(R u101 Z1932 101),Z2681,Z3651⟩,⟨Z954,Z2161,(R u57 Z2928 57),Z3864⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),Z2273,(R u57 Z3117 57),(R u81 Z3994 81)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4049,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1511,Z2347,(R u64 Z3214 64)⟩,⟨Z521,Z1773,Z2557,Z3445⟩,⟨Z751,(R u101 Z1998 101),Z2793,Z3715⟩,⟨(R u21 Z1141 21),Z2222,(R u121 Z2973 121),Z3917⟩⟩,⟨⟨⟨Z288,Z4072,Z288,Z288⟩,Z1554,Z2374,(R u64 Z3268 64)⟩,⟨(R (R Z564 u67 67) u73 73),Z1842,Z2610,Z3521⟩,⟨Z789,Z2049,(R (R Z2855 u87 87) u117 117),Z3763⟩,⟨(R u57 Z1251 57),Z2238,(R u57 Z3011 57),Z3939⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4120,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1601 u87 87) u93 93),Z2413,(R u64 Z3284 64)⟩,⟨(R Z615 u92 92),(R u37 Z1879 37),Z2653,Z3602⟩,⟨Z816,(R (R Z2112 u73 73) u97 97),(R u57 Z2914 57),Z3823⟩,⟨(R (R Z1340 u82 82) u92 92),Z2261,(R u64 Z3070 64),Z3965⟩⟩,⟨⟨⟨Z480,Z4141,Z480,Z480⟩,Z1728,Z2439,Z3359⟩,⟨Z694,(R u101 Z1937 101),Z2685,Z3658⟩,⟨(R (R Z960 u17 17) u20 20),Z2167,(R u121 Z2933 121),Z3872⟩,⟨Z1400,(R u37 Z2285 37),(R u121 Z3143 121),(R u81 Z4002 81)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R u81 Z4016 81),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1410,(R u101 Z2310 101),(R u64 Z3172 64)⟩,⟨⟨Z504,Z4150,Z504,Z504⟩,Z1749,(R Z2482 u128 128),Z3412⟩,⟨Z703,(R u37 Z1960 37),Z2690,Z3668⟩,⟨(R (R u84 (R Z1040 u83 83) 84) u92 92),Z2191,Z2946,Z3880⟩⟩,⟨⟨⟨Z150,Z4057,Z150,Z150⟩,Z1518,Z2359,Z3231⟩,⟨Z530,Z1796,Z2567,Z3467⟩,⟨Z772,Z2022,Z2806,Z3724⟩,⟨Z1182,Z2227,(R u121 Z2978 121),Z3924⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),Z4103,(R (R (R Z352 u67 67) u69 69) u87 87),(R (R (R Z352 u67 67) u69 69) u87 87)⟩,Z1565,Z2387,(R u64 Z3273 64)⟩,⟨Z589,Z1850,Z2619,Z3563⟩,⟨Z803,Z2057,Z2862,Z3776⟩,⟨Z1302,Z2250,(R u121 Z3026 121),Z3946⟩⟩,⟨⟨⟨Z466,Z4126,Z466,Z466⟩,Z1640,Z2420,Z3322⟩,⟨(R Z642 u5 5),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2664,Z3619⟩,⟨Z822,Z2140,(R u57 Z2921 57),Z3835⟩,⟨Z1364,Z2266,(R Z3102 u92 92),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4040,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1456 21),Z2330,Z3183⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4163,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R (R Z1760 u66 66) u97 97),(R Z2486 u128 128),Z3432⟩,⟨Z724,(R u37 Z1973 37),Z2753,Z3692⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2195,(R u57 Z2950 57),Z3902⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4063,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1538,Z2366,(R Z3260 u128 128)⟩,⟨Z534,(R (R Z1814 u67 67) u97 97),(R (R Z2590 u82 82) u113 113),Z3495⟩,⟨Z778,Z2030,Z2823,Z3749⟩,⟨(R u84 Z1226 84),Z2231,(R u121 Z2982 121),Z3930⟩⟩,⟨⟨⟨Z371,Z4107,Z371,Z371⟩,Z1572,Z2395,(R u64 Z3277 64)⟩,⟨Z595,Z1865,(R (R Z2644 u83 83) u113 113),Z3570⟩,⟨Z808,(R u57 Z2070 57),Z2888,Z3784⟩,⟨Z1312,Z2254,(R u121 Z3036 121),Z3953⟩⟩,⟨⟨⟨Z472,Z4132,Z472,Z472⟩,(R (R Z1657 u92 92) u128 128),Z2426,Z3328⟩,⟨(R (R (R Z665 u69 69) u73 73) u93 93),(R u37 Z1910 37),Z2678,Z3637⟩,⟨Z903,Z2154,(R u57 Z2925 57),Z3861⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),Z2270,(R u57 Z3106 57),(R u81 Z3984 81)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4046,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1501,Z2341,(R Z3208 u128 128)⟩,⟨⟨Z516,Z4167,Z516,Z516⟩,Z1765,Z2541,Z3439⟩,⟨Z746,(R u101 Z1995 101),(R Z2777 u53 53),Z3710⟩,⟨(R u21 Z1083 21),Z2219,(R u57 Z2954 57),Z3910⟩⟩,⟨⟨⟨Z185,Z4069,Z185,Z185⟩,(R (R Z1547 u86 86) u93 93),Z2370,(R u64 Z3265 64)⟩,⟨Z557,Z1828,Z2597,Z3503⟩,⟨Z783,Z2043,Z2838,Z3755⟩,⟨(R u57 Z1242 57),Z2235,(R u57 Z3002 57),Z3936⟩⟩,⟨⟨⟨Z405,Z4113,Z405,Z405⟩,Z1589,Z2406,(R u64 Z3281 64)⟩,⟨(R Z612 u92 92),Z1870,Z2649,Z3578⟩,⟨Z813,(R u121 Z2093 121),(R Z2909 u128 128),Z3816⟩,⟨(R (R Z1337 u89 89) u92 92),Z2258,(R u121 Z3040 121),Z3960⟩⟩,⟨⟨⟨Z477,Z4138,Z477,Z477⟩,Z1724,Z2434,Z3351⟩,⟨Z687,(R u101 Z1933 101),(R u84 Z2682 84),Z3652⟩,⟨Z956,Z2164,(R u57 Z2929 57),Z3866⟩,⟨Z1395,Z2276,(R Z3129 u53 53),(R u81 Z3996 81)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4050,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1512,Z2348,(R u64 Z3215 64)⟩,⟨Z522,Z1774,Z2560,Z3449⟩,⟨Z753,(R u101 Z2000 101),Z2796,Z3716⟩,⟨(R u21 Z1142 21),Z2223,(R u121 Z2974 121),Z3918⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z4075,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,Z1558,Z2375,(R u64 Z3269 64)⟩,⟨Z565,Z1843,Z2613,Z3522⟩,⟨Z790,Z2051,(R (R Z2856 u87 87) u117 117),Z3765⟩,⟨Z1288,Z2239,(R u57 Z3012 57),Z3940⟩⟩,⟨⟨⟨Z429,Z4121,Z429,Z429⟩,Z1606,Z2414,Z3317⟩,⟨(R Z616 u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2655,Z3604⟩,⟨Z817,Z2117,(R u57 Z2916 57),Z3825⟩,⟨Z1341,Z2262,Z3076,Z3966⟩⟩,⟨⟨⟨Z484,Z4144,Z484,Z484⟩,Z1729,(R u64 Z2443 64),Z3375⟩,⟨Z696,(R u101 Z1939 101),(R u84 Z2686 84),Z3661⟩,⟨(R u84 Z1034 84),Z2168,(R u121 Z2935 121),Z3874⟩,⟨Z1401,(R u37 Z2287 37),(R (R Z3155 u93 93) u117 117),(R u81 Z4004 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
