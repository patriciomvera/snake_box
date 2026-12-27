import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2611939 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 8120606761) (lf 141304224686305) (lf 9518817198302440767492)) (node (lf 82209907429036952849072136) (lf 56630687899719) (lf 109961363914776) (lf 82209907429036952849072136)) (node (lf 8117288054694580748428) (lf 6510272597) (lf 15772057652) (lf 8117288054694580748428)) (node (lf 792726454291169416) (lf 15570862244) (lf 792726454291169416) (lf 792726454291169416))) (node (node (lf 10000375941) (lf 106115557187765) (lf 3440955) (lf 10000375941)) (node (lf 99516339626131) (lf 1044949476249731208) (lf 10469687324) (lf 99516339626131)) (node (lf 35736342749201) (lf 1794139) (lf 1597526) (lf 35736342749201)) (node (lf 15906250925) (lf 1941613) (lf 15906250925) (lf 15906250925))) (node (node (lf 110510650499207) (lf 69823350956063) (lf 3375473) (lf 110510650499207)) (node (lf 10268893331) (lf 14832738445) (lf 12886237248) (lf 10268893331)) (node (lf 123705863938193) (lf 139103322218709) (lf 15772319828) (lf 123705863938193)) (node (lf 62126769446929) (lf 111225344864161882050265136) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 24740957921293) (lf 869299194305052832) (lf 3539327) (lf 24740957921293)) (node (lf 17044376608787) (lf 123709085556937) (lf 105564391079976) (lf 17044376608787)) (node (lf 11342749829) (lf 1843297) (lf 983142) (lf 11342749829)) (node (lf 3959857203) (lf 8523849851) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 1597573) (lf 8120705049) (lf 3227907) (lf 1597573)) (node (lf 7674566190327676371080) (lf 109964519030918) (lf 10201382936) (lf 7674566190327676371080)) (node (lf 86441664369572614550798350) (lf 6510272585) (lf 116561118134336) (lf 86441664369572614550798350)) (node (lf 1044931881915941000) (lf 13208337187768711561254) (lf 1044931881915941000) (lf 1044931881915941000))) (node (node (lf 13221798021) (lf 139100906021045) (lf 3424585) (lf 13221798021)) (node (lf 99516339658901) (lf 1794253) (lf 92369580261406) (lf 99516339658901)) (node (lf 53328528777233) (lf 68725718605909) (lf 983107) (lf 53328528777233)) (node (lf 11879702695) (lf 16980484269) (lf 11879702695) (lf 11879702695))) (node (node (lf 84122371432581) (lf 12953575599) (lf 3539313) (lf 84122371432581)) (node (lf 10671546515) (lf 16040714439) (lf 13423108168) (lf 10671546515)) (node (lf 123708011454617) (lf 139103053717709) (lf 14228111444) (lf 123708011454617)) (node (lf 106114751783057) (lf 8892402629997261095088) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 112710479126669) (lf 1153027620096835744) (lf 109960827043856) (lf 112710479126669)) (node (lf 102815008792731) (lf 132506252353737) (lf 11274993704) (lf 102815008792731)) (node (lf 12148056197) (lf 141302345490593) (lf 16912449656) (lf 12148056197)) (node (lf 103366241058964) (lf 141304224653533) (lf 103366241058964) (lf 103366241058964)))) (node (node (node (lf 1335443) (lf 12685107355) (lf 3440927) (lf 1335443)) (node (lf 10403094675) (lf 128107132035271) (lf 138548666662936) (lf 10403094675)) (node (lf 8191075032088930599054) (lf 5839069209) (lf 15772155968) (lf 8191075032088930599054)) (node (lf 1532079) (lf 62129454243881) (lf 1532079) (lf 1532079))) (node (node (lf 13355786375) (lf 106115557073053) (lf 3424599) (lf 13355786375)) (node (lf 117110136316053) (lf 1925339) (lf 10603905054) (lf 117110136316053)) (node (lf 53330676293649) (lf 68725718556701) (lf 123158724870216) (lf 53330676293649)) (node (lf 16040583343) (lf 69826572574799) (lf 16040583343) (lf 16040583343))) (node (node (lf 110512261111941) (lf 864796144299262110) (lf 3391869) (lf 110512261111941)) (node (lf 88520954929301) (lf 1712209) (lf 1335382) (lf 88520954929301)) (node (lf 1351843) (lf 9298154428528259072156) (lf 1925206) (lf 1351843)) (node (lf 97318390276241) (lf 1007715) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 43432789811215) (lf 117111747322053) (lf 9664659472) (lf 43432789811215)) (node (lf 981886983952629915) (lf 8855378520966094717072) (lf 138549740404776) (lf 981886983952629915)) (node (lf 11745419399) (lf 1153045214564941984) (lf 11745419399) (lf 11745419399)) (node (lf 1564839) (lf 140754468700348) (lf 1564839) (lf 1564839)))) (node (node (node (lf 9463472261) (lf 35738221977629) (lf 3309867) (lf 9463472261)) (node (lf 46732801187861) (lf 1044949476249747652) (lf 92369446043676) (lf 46732801187861)) (node (lf 18144022470673) (lf 8120868937) (lf 13422362691) (lf 18144022470673)) (node (lf 1417261) (lf 15638012073) (lf 1417261) (lf 1417261))) (node (node (lf 13356032135) (lf 139100905971885) (lf 3473761) (lf 13356032135)) (node (lf 6641530511650192507012) (lf 15906513101) (lf 11275624488) (lf 6641530511650192507012)) (node (lf 123705863954585) (lf 123709890977949) (lf 138551887888456) (lf 123705863954585)) (node (lf 35737416605713) (lf 131957436268750) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 110512261243017) (lf 106115691421857) (lf 3383707) (lf 110512261243017)) (node (lf 84122707067016) (lf 132505178595529) (lf 16107462768) (lf 84122707067016)) (node (lf 99517413531813) (lf 69825364353055) (lf 1032278) (lf 99517413531813)) (node (lf 132503030833297) (lf 8121131093) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 113810124972175) (lf 13490495621) (lf 92369177608216) (lf 113810124972175)) (node (lf 103914654638235) (lf 14765695172) (lf 109963242962996) (lf 103914654638235)) (node (lf 2751782921) (lf 15906414757) (lf 2751782921) (lf 2751782921)) (node (lf 4362510377) (lf 1720444884832075838) (lf 4362510377) (lf 4362510377))))) (node (node (node (node (lf 1106053) (lf 8120606745) (lf 141304224686273) (lf 1106053)) (node (lf 82209907429036952849055752) (lf 56630687948871) (lf 116558433779736) (lf 82209907429036952849055752)) (node (lf 1302559) (lf 5839167561) (lf 12080578612) (lf 1302559)) (node (lf 1044931881915957412) (lf 15839297700) (lf 1044931881915957412) (lf 1044931881915957412))) (node (node (lf 13221601413) (lf 106115557187741) (lf 3375425) (lf 13221601413)) (node (lf 117108525670547) (lf 12175328519692063703106) (lf 123155772080156) (lf 117108525670547)) (node (lf 53330676293663) (lf 14967087323) (lf 15033983072) (lf 53330676293663)) (node (lf 12684992677) (lf 68727060930637) (lf 12684992677) (lf 12684992677))) (node (node (lf 92919001325703) (lf 69823216705567) (lf 3408241) (lf 92919001325703)) (node (lf 87421443301511) (lf 14027448519) (lf 1597475) (lf 87421443301511)) (node (lf 123708011454621) (lf 139103322218701) (lf 131955623329876) (lf 123708011454621)) (node (lf 106114751783081) (lf 13577312605488242360368) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 42333143965709) (lf 1153027620231151792) (lf 85771570872336) (lf 42333143965709)) (node (lf 32437673631771) (lf 132505178579145) (lf 13087604776) (lf 32437673631771)) (node (lf 99517413499013) (lf 12986944728738600452128) (lf 983147) (lf 99517413499013)) (node (lf 1482805) (lf 2072701) (lf 1482805) (lf 1482805)))) (node (node (node (lf 1204359) (lf 8120508441) (lf 3440913) (lf 1204359)) (node (lf 7674638256168252850316) (lf 113263053914246) (lf 15771828248) (lf 7674638256168252850316)) (node (lf 86441664369572614550765582) (lf 8120967255) (lf 12885606464) (lf 86441664369572614550765582)) (node (lf 10994736881380318609442) (lf 1908841) (lf 10994736881380318609442) (lf 10994736881380318609442))) (node (node (lf 9597689991) (lf 106115557138605) (lf 3490121) (lf 9597689991)) (node (lf 117108525703317) (lf 1695939) (lf 105563719991326) (lf 117108525703317)) (node (lf 53330676293661) (lf 68725718605853) (lf 1597560) (lf 53330676293661)) (node (lf 12819243183) (lf 9298240007368015970476) (lf 12819243183) (lf 12819243183))) (node (node (lf 110510650499205) (lf 12953575583) (lf 3252619) (lf 110510650499205)) (node (lf 10671546503) (lf 16040845519) (lf 14227767331) (lf 10671546503)) (node (lf 123708011454609) (lf 121510330736797) (lf 15033172054) (lf 123708011454609)) (node (lf 132504104607919) (lf 9445818464107209818288) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 918828892453707908) (lf 1614019) (lf 116557896908816) (lf 918828892453707908)) (node (lf 120407194837147) (lf 123709085524113) (lf 123156577386536) (lf 120407194837147)) (node (lf 6641602578041397330052) (lf 123709890896033) (lf 1032312) (lf 6641602578041397330052)) (node (lf 12617949348) (lf 139104127525053) (lf 12617949348) (lf 12617949348)))) (node (node (node (lf 1597587) (lf 12819325083) (lf 3473695) (lf 1597587)) (node (lf 10403111059) (lf 128106595147913) (lf 10201579544) (lf 10403111059)) (node (lf 8191210140627843104918) (lf 8120885273) (lf 131954281152576) (lf 8191210140627843104918)) (node (lf 1532067) (lf 57731273269289) (lf 1532067) (lf 1532067))) (node (node (lf 11208351879) (lf 139101174472877) (lf 3473751) (lf 11208351879)) (node (lf 99516339626117) (lf 1053962173398220994) (lf 123155906297886) (lf 99516339626117)) (node (lf 88521357631633) (lf 68725718491165) (lf 13422649416) (lf 88521357631633)) (node (lf 8781505959783715618958) (lf 69826438291535) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 92919001391241) (lf 1581121) (lf 3416479) (lf 92919001391241)) (node (lf 84122774184073) (lf 62127843385361) (lf 15033172003) (lf 84122774184073)) (node (lf 1368227) (lf 69825498701911) (lf 16107044950) (lf 1368227)) (node (lf 132503030833321) (lf 1007667) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 87420906365063) (lf 112713432342661) (lf 86871619387416) (lf 87420906365063)) (node (lf 981886983818403986) (lf 8855446076609906966672) (lf 11275321384) (lf 981886983818403986)) (node (lf 783718705347707014) (lf 1153045214564843680) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1564823) (lf 139104060407996) (lf 1564823) (lf 1564823)))) (node (node (node (lf 10000343173) (lf 68723839311925) (lf 3473717) (lf 10000343173)) (node (lf 86321931657363) (lf 936859236700815496) (lf 13087506460) (lf 86321931657363)) (node (lf 35736342749213) (lf 8120868889) (lf 13423370312) (lf 35736342749213)) (node (lf 11879686309) (lf 132506789159081) (lf 11879686309) (lf 11879686309))) (node (node (lf 7305658333200028598407) (lf 9298023808194401632412) (lf 3514795) (lf 7305658333200028598407)) (node (lf 7822122132367603810436) (lf 14832738501) (lf 12080021539) (lf 7822122132367603810436)) (node (lf 123705863954577) (lf 139103053766869) (lf 13422805064) (lf 123705863954577)) (node (lf 35737416572945) (lf 131407344681134) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 6198790635083801870468) (lf 141300197744829) (lf 3408255) (lf 6198790635083801870468)) (node (lf 87971199107208) (lf 114912858284177) (lf 983075) (lf 87971199107208)) (node (lf 11611218085) (lf 123710025195679) (lf 15772418144) (lf 11611218085)) (node (lf 132504104607913) (lf 8389566549) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 113810124955783) (lf 14295867589) (lf 98966247473176) (lf 113810124955783)) (node (lf 86322065875085) (lf 14765695124) (lf 116560312827956) (lf 86322065875085)) (node (lf 3288670245) (lf 15839592644) (lf 3288670245) (lf 3288670245)) (node (lf 4362510361) (lf 1720444884831944766) (lf 4362510361) (lf 4362510361))))) (node (node (node (node (lf 1204357) (lf 4362412057) (lf 141304224555201) (lf 1204357)) (node (lf 114910844690577) (lf 113812943986823) (lf 10201251864) (lf 114910844690577)) (node (lf 17044242358287) (lf 8120885333) (lf 13087801408) (lf 17044242358287)) (node (lf 1044928033423917192) (lf 13208364209916567371846) (lf 1044928033423917192) (lf 1044928033423917192))) (node (node (lf 11074183301) (lf 139101174472891) (lf 3522881) (lf 11074183301)) (node (lf 117110136283283) (lf 1695949) (lf 10469965852) (lf 117110136283283)) (node (lf 35736342732825) (lf 122060556427418) (lf 1925315) (lf 35736342732825)) (node (lf 15906218149) (lf 68727060930605) (lf 15906218149) (lf 15906218149))) (node (node (lf 110511187370119) (lf 69823216607263) (lf 3457393) (lf 110511187370119)) (node (lf 10671562903) (lf 14966989007) (lf 1597603) (lf 10671562903)) (node (lf 106113677861009) (lf 123709890863261) (lf 14228062292) (lf 106113677861009)) (node (lf 97318524493969) (lf 13577312604388730732592) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 86321394720901) (lf 1153027620231151776) (lf 86871082516496) (lf 86321394720901)) (node (lf 50029859676187) (lf 132506252353741) (lf 109962437656616) (lf 50029859676187)) (node (lf 12148121765) (lf 141302345490653) (lf 1925240) (lf 12148121765)) (node (lf 93091568025196665124454420) (lf 14020088513050675347516) (lf 93091568025196665124454420) (lf 93091568025196665124454420)))) (node (node (node (lf 1335431) (lf 94905178124558541550665754) (lf 3522833) (lf 1335431)) (node (lf 7674638256168252850312) (lf 1646665) (lf 131951596797976) (lf 7674638256168252850312)) (node (lf 88521357615255) (lf 6510272537) (lf 123158187999296) (lf 88521357615255)) (node (lf 1433773) (lf 66528037642343) (lf 1433773) (lf 1433773))) (node (node (lf 10134560903) (lf 106115557138589) (lf 3293515) (lf 10134560903)) (node (lf 99516071190661) (lf 1794255) (lf 13087522846) (lf 99516071190661)) (node (lf 35736342700049) (lf 68725987057693) (lf 116561655005256) (lf 35736342700049)) (node (lf 12819226791) (lf 1957999) (lf 12819226791) (lf 12819226791))) (node (node (lf 92919001325701) (lf 12819325087) (lf 3449251) (lf 92919001325701)) (node (lf 711652314142883974) (lf 14966972559) (lf 14228414548) (lf 711652314142883974)) (node (lf 8265006124671624773776) (lf 139103053717661) (lf 835670) (lf 8265006124671624773776)) (node (lf 132503030849681) (lf 9445818464106941382832) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 17043571204103) (lf 1630403) (lf 9664380944) (lf 17043571204103)) (node (lf 120409073885339) (lf 132505178546321) (lf 15771959336) (lf 120409073885339)) (node (lf 11745435815) (lf 141302345474209) (lf 11745435815) (lf 11745435815)) (node (lf 12617949332) (lf 140754468831452) (lf 12617949332) (lf 12617949332)))) (node (node (node (lf 873787397950718084) (lf 104466222637210) (lf 3522847) (lf 873787397950718084)) (node (lf 84672462880915) (lf 128106595131529) (lf 86871887822876) (lf 84672462880915)) (node (lf 8191210140627843072142) (lf 8120967253) (lf 12885884992) (lf 8191210140627843072142)) (node (lf 1925307) (lf 16175145161) (lf 1925307) (lf 1925307))) (node (node (lf 13355835527) (lf 139101174472861) (lf 3318163) (lf 13355835527)) (node (lf 117110136348821) (lf 14027432133) (lf 10604183582) (lf 117110136348821)) (node (lf 88521357598865) (lf 123709890978005) (lf 131954818023496) (lf 88521357598865)) (node (lf 1450033) (lf 69826438291503) (lf 1450033) (lf 1450033))) (node (node (lf 110511187435657) (lf 11806208975238779502624) (lf 3539325) (lf 110511187435657)) (node (lf 720660063086346376) (lf 62128917192721) (lf 15033720928) (lf 720660063086346376)) (node (lf 29140078370853) (lf 53332690001951) (lf 983126) (lf 29140078370853)) (node (lf 106114751766673) (lf 811059) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 96216999387271) (lf 14295834821) (lf 10200834072) (lf 96216999387271)) (node (lf 85837127663781805736280084) (lf 5839167571) (lf 105565196386356) (lf 85837127663781805736280084)) (node (lf 1384489) (lf 1153045214430625952) (lf 1384489) (lf 1384489)) (node (lf 1368215) (lf 1153060608667254972) (lf 1368215) (lf 1368215)))) (node (node (node (lf 11074084997) (lf 68723839311901) (lf 3506485) (lf 11074084997)) (node (lf 99516071190675) (lf 1044945627757707400) (lf 109961632350236) (lf 99516071190675)) (node (lf 53328528793629) (lf 8120967241) (lf 14228676692) (lf 53328528793629)) (node (lf 12685025453) (lf 1941739) (lf 12685025453) (lf 12685025453))) (node (node (lf 1122313) (lf 9298010295745849426076) (lf 3359079) (lf 1122313)) (node (lf 7822230220957683957892) (lf 13758931085) (lf 12080930868) (lf 7822230220957683957892)) (node (lf 123708011454623) (lf 121510733455517) (lf 14227783764) (lf 123708011454623)) (node (lf 62126769446953) (lf 1974385) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 7379382255801213173892) (lf 106115691323553) (lf 3441023) (lf 7379382255801213173892)) (node (lf 87971199090824) (lf 132506252353743) (lf 1335416) (lf 87971199090824)) (node (lf 99517145063557) (lf 123710025097375) (lf 131956428636256) (lf 99517145063557)) (node (lf 8855234388183685070992) (lf 8389566517) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 927828394321764486) (lf 14295801989) (lf 105563317338136) (lf 927828394321764486)) (node (lf 121506572181645) (lf 14295793812) (lf 12080300084) (lf 121506572181645)) (node (lf 2751766537) (lf 15839592612) (lf 2751766537) (lf 2751766537)) (node (lf 8120705077) (lf 1720444884026638398) (lf 8120705077) (lf 8120705077))))) (node (node (node (node (lf 1335429) (lf 8120705065) (lf 141303419248833) (lf 1335429)) (node (lf 6493974569610265067656) (lf 113263121064130) (lf 123155503644696) (lf 6493974569610265067656)) (node (lf 86441664369572614550798358) (lf 5839167513) (lf 109964048269376) (lf 86441664369572614550798358)) (node (lf 1044931881915957384) (lf 13208364209916567371814) (lf 1044931881915957384) (lf 1044931881915957384))) (node (node (lf 13221666949) (lf 103916399665309) (lf 3547567) (lf 13221666949)) (node (lf 86321931657349) (lf 1679555) (lf 10940039198) (lf 86321931657349)) (node (lf 35736342732817) (lf 1810525) (lf 16107724912) (lf 35736342732817)) (node (lf 15906349229) (lf 16980517101) (lf 15906349229) (lf 15906349229))) (node (node (lf 110512261111943) (lf 12953575611) (lf 3482023) (lf 110512261111943)) (node (lf 10268893319) (lf 14966972615) (lf 13422362659) (lf 10268893319)) (node (lf 123705863905425) (lf 139103322218653) (lf 138552693194836) (lf 123705863905425)) (node (lf 132503030849705) (lf 9445818464107210014928) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 95118293082253) (lf 1153027620231053472) (lf 105562780467216) (lf 95118293082253)) (node (lf 87421711769747) (lf 123709085556881) (lf 116559507521576) (lf 87421711769747)) (node (lf 11611185285) (lf 123710025212065) (lf 16107110512) (lf 11611185285)) (node (lf 103915996881045) (lf 14020088513050675216444) (lf 103915996881045) (lf 103915996881045)))) (node (node (node (lf 1597575) (lf 12819341499) (lf 3522845) (lf 1597575)) (node (lf 10134659219) (lf 99135754491495030974873608) (lf 10201530392) (lf 10134659219)) (node (lf 7010483411371519295630) (lf 8120885321) (lf 12885737536) (lf 7010483411371519295630)) (node (lf 1532077) (lf 62129454243913) (lf 1532077) (lf 1532077))) (node (node (lf 11208302727) (lf 139101174472885) (lf 3359063) (lf 11208302727)) (node (lf 117108257235077) (lf 1794243) (lf 109961766567966) (lf 117108257235077)) (node (lf 53330676293657) (lf 68725718556749) (lf 13422477384) (lf 53330676293657)) (node (lf 11745419407) (lf 69826572574823) (lf 11745419407) (lf 11745419407))) (node (node (lf 110511187370117) (lf 12819226783) (lf 3375485) (lf 110511187370117)) (node (lf 1253401) (lf 8781650092566125265038) (lf 704547) (lf 1253401)) (node (lf 1335331) (lf 9298167940976811278492) (lf 876630) (lf 1335331)) (node (lf 106114751766697) (lf 9445818463007429755056) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 25840603766799) (lf 1613893) (lf 123154966773776) (lf 25840603766799)) (node (lf 837756402579759250) (lf 132506252353681) (lf 11275272232) (lf 837756402579759250)) (node (lf 11342766215) (lf 1013431976714698912) (lf 11342766215) (lf 11342766215)) (node (lf 12148048020) (lf 140754468831420) (lf 12148048020) (lf 12148048020)))) (node (node (node (lf 1089541) (lf 1548349) (lf 3244331) (lf 1089541)) (node (lf 1220629) (lf 128107132035209) (lf 10940022812) (lf 1220629)) (node (lf 1318945) (lf 6510256153) (lf 12885934144) (lf 1318945)) (node (lf 1053944579064430754) (lf 16175145129) (lf 1053944579064430754) (lf 1053944579064430754))) (node (node (lf 13355901063) (lf 103915996946589) (lf 3408225) (lf 13355901063)) (node (lf 117110136283269) (lf 14832771277) (lf 11274616867) (lf 117110136283269)) (node (lf 106113677910169) (lf 139103322218715) (lf 13422755912) (lf 106113677910169)) (node (lf 35737416622097) (lf 132507191861423) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 110512261177481) (lf 106115691421873) (lf 3359103) (lf 110512261177481)) (node (lf 87971199107220) (lf 123709085573321) (lf 1925283) (lf 87971199107220)) (node (lf 29139809902597) (lf 69825364418591) (lf 16912449622) (lf 29139809902597)) (node (lf 132504104607917) (lf 8389599349) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 96217938927759) (lf 117111478853765) (lf 10939990040) (lf 96217938927759)) (node (lf 85837127663781805736230924) (lf 1744981) (lf 13087703092) (lf 85837127663781805736230924)) (node (lf 3288670247) (lf 15906709669) (lf 3288670247) (lf 3288670247)) (node (lf 12752044182) (lf 1720444884832075870) (lf 12752044182) (lf 12752044182)))) (node (node (node (lf 13221568645) (lf 68723570810909) (lf 3391803) (lf 13221568645)) (node (lf 117108257235091) (lf 1044949476249747592) (lf 116558702215196) (lf 117108257235091)) (node (lf 35736342749209) (lf 8120770585) (lf 704579) (lf 35736342749209)) (node (lf 11879686285) (lf 1958123) (lf 11879686285) (lf 11879686285))) (node (node (lf 84122371432583) (lf 1564735) (lf 3506535) (lf 84122371432583)) (node (lf 1237015) (lf 15906611405) (lf 12885426211) (lf 1237015)) (node (lf 123705863938201) (lf 123709890928845) (lf 123159530176596) (lf 123705863938201)) (node (lf 62125695639569) (lf 13577312605488510992432) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 7379454313395251101828) (lf 106115557105825) (lf 3473791) (lf 7379454313395251101828)) (node (lf 1269787) (lf 123709085573265) (lf 98967321215016) (lf 1269787)) (node (lf 12148088997) (lf 122610177917086) (lf 15033368672) (lf 12148088997)) (node (lf 8855301943827497320592) (lf 7852433461) (lf 8855301943827497320592) (lf 8855301943827497320592))) (node (node (lf 927837190414786694) (lf 1630279) (lf 13087473688) (lf 927837190414786694)) (node (lf 121508719730837) (lf 12617996332616565440534) (lf 123157382692916) (lf 121508719730837)) (node (lf 97318121808009) (lf 129757942939812) (lf 97318121808009) (lf 97318121808009)) (node (lf 3557105689) (lf 14093884496544365527102) (lf 3557105689) (lf 3557105689))))))
set_option maxRecDepth 65536 in
private def p2611939 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15b629e830b0a7d 0x15b418a83050a95 0xfc0248014862b 0x58c11b81e88adb) (w 0xf841fd41638166 0x114027801483d3 0x10dc22984508adf 0xfe61d783f8886f)) (q (w 0x522b8c3a707d9 0x115a2b9c09d015a 0xfec227857588b2 0x15de1f0835707ce) (w 0x36a2bcc13901b5 0x2c417d457b826e 0xe361c683c28afb 0xbe22bfc39906f5))) (q (q (w 0x1164211427184e2 0x73e0e781968b03 0x160e29680b109f1 0x15122c2c4590881) (w 0x10b22c3c5030162 0xa8c20cc419086a 0x29400a442d8316 0x16260ed8262886b)) (q (w 0x7da2c5c22f07e1 0x5bc01d458d82de 0x163e0cd81968077 0x164626e852b0029) (w 0x115a2c9c16d03ed 0x52427a45818b02 0x524285459589fe 0xb5c15945978a96)))) (q (q (q (w 0xda61b483f08b33 0x166e0a881530309 0x167619f83350565 0x115a2cfc4590879) (w 0xff41c685858b0a 0xb241dd438d875e 0xc8c15d82b28b43 0x168e1b98375058e)) (q (w 0x522d2c1db04cd 0x52253c4a7095a 0x10d2256c0c70182 0xcb41f34435816e) (w 0x16a613a82fc8b4f 0x9822d5c05501b5 0x3722d6c1ad0352 0x12b42b780a7814e))) (q (q (w 0x26c2b745af8182 0x16be2d780db01ae 0x522d8c2750701 0x9140c545b3811e) (w 0x112c20442438486 0xeaa000c001082e 0x10261bd8381034a 0xeac0d081a50311)) (q (w 0x8a411c8196882f 0x16d60b281ea8897 0x9922dbc0a103d9 0x6a413145b9848e) (w 0x3a408945bb835a 0x6000818a81d3 0x65a0c5c221032d 0x1112113c237044e))))) (q (q (q (q (w 0x7b221cc439088e 0x10d417d45bd8346 0x7660ec808a8b7f 0xbe22e0c2750541) (w 0x39c04a45c384ea 0x1fe0d7807e8b8b 0x9522e3c05901b9 0x31406d45c98382)) (q (w 0x62e115818a8b97 0x7ba2e6c1a30475 0x9041fd45cf82d2 0x16d40cb43fb86ae) (w 0xa417e45d18316 0x54014c43503de 0x7ac01281ec8ba7 0x175e18385448bab))) (q (q (w 0xf842ecc3af07ed 0x91c12485d08bb7 0x38c072842c8ba3 0x116422083be81cb) (w 0x177e2c283c28bbb 0x9242f0c165032d 0x7ac26e8565048e 0x178e10581ff0a06)) (q (w 0xa6c19f83350b31 0x14da2ccc27505f2 0x179e2cc85e58622 0x10d42f181f7005a) (w 0x14ac26e856503da 0x17a610581ff0a06 0x9d4016843505f9 0x177c1fb45eb8b32)))) (q (q (q (w 0xa8c20c82428bbf 0xa8e03180610487 0x7dc18885eb0a6d 0x15142f4818b0492) (w 0x14ac26e8565060e 0x82c0ff85030a2a 0x94220cc20b0aaa 0x3320c7c18d031e)) (q (w 0x1552002c0050006 0x62c2f140cd8416 0x54c0ff8503035a 0x15aa0d6c20b0aca) (w 0xbea128c3e707c2 0x14ac014436586ca 0x3c419a82fa8053 0xd9408a45e38322))) (q (q (w 0x2542f1813d04ce 0x7b411680290b22 0x5cc21a81a9035e 0xa6295815302ea) (w 0x1594014802f0bcd 0xb9c15940298a56 0x3ec076808905be 0x66c0ee8197042a)) (q (w 0x50c1328261080e 0x62c0f581ed0176 0xc017803302e2 0x175a019c1530016) (w 0x140c0d681f50052 0x106410581ff0a2a 0x8c40cb4029819a 0xb1c1af40cd8446)))))) (q (q (q (q (q (w 0x91c2f040ed8646 0xed421641ad83d6 0x10d42d442158766 0x17440fb422389ba) (w 0x8c626e822d8aca 0x8c401c82230bad 0x8c62aa85e504da 0xc1c14482230a89)) (q (w 0x82c2aa8231006e 0x7fc281802904da 0xa610585150416 0x2b406e801d03dd) (w 0x9a412480cc8447 0x3342dc423184ce 0x8c40eb81cb032e 0xd9619883e68513))) (q (q (w 0xece1a182e106e9 0xeea1dac3e10bbd 0xeee1b983cb0596 0x9cc001828b0535) (w 0xd4405e82a5054e 0x374191808f01fe 0x1541b9837501b6 0x13c05340ff85d6)) (q (w 0x9ce03780e4814f 0x106610f83310aed 0x384036806f0001 0x464083810b01c6) (w 0x36c00d80d68003 0x7b410785cc80db 0x2742b6406f83de 0x3860a380db01ae)))) (q (q (q (w 0x91c12481d7032d 0x332071c26504d2 0x174a118c2310396 0xd5c23980cb0192) (w 0xc3c13a848088e7 0x173624282f90b73 0x72c2e9c3950799 0xeb41d7848d080e)) (q (w 0xeb423983f6875b 0x120422982d708b6 0xf9c159830f08a2 0x1734193833f066a) (w 0x11ec245847f08ee 0x12441f083d70402 0x9240fb8489090a 0x10d42dc82fc875b))) (q (q (w 0xc1424183ad02e2 0x11ec23f8477090a 0xba42e943ad8402 0x62c10b83ac886b) (w 0x11ec11784770916 0xeb6249848f0402 0x11ce24183050909 0x16ec2d6836d0b7e)) (q (w 0x11ec23f847702e2 0xc1424144898402 0x11dc18784810bd6 0x124e01b848b08fe) (w 0x7b40478485002a 0x92424481f70baa 0x80423d847f08ee 0x16e612381968913))))) (q (q (q (q (w 0x65c123849303ed 0x1214245847702ca 0x1224100847b03d6 0x17542d981ec8927) (w 0x11dc24981ad03ee 0x80423d848b08fe 0x122c0d644938912 0x80423d84770912)) (q (w 0x12020d6c48f075a 0x12142cc85b3861e 0x5cc01780390066 0xeb42448493035a) (w 0x11f4247820108f6 0x5d423b847f0916 0x31c07040298052 0x66c0ee8173001e))) (q (q (w 0x994203817503d6 0xce0a485ad04c2 0x15cc0d6c1710315 0xeb6182852084c3) (w 0x62c244c3050aa1 0xeb61d6857302e2 0x2c428e854104c1 0x6b42c84261875a)) (q (w 0x27405682610aca 0x52406b40338066 0x12b406b41ad83ea 0x6b2130c1ef02d2) (w 0xe9c1f740338066 0xe36169838c835b 0x1742019c1f10065 0x6ac2c743ad8aa2)))) (q (q (q (w 0x163e29084ac8927 0xeb62c783ad03ed 0x163e182830f0a59 0x2c404e80db0ade) (w 0x14722ccc14901ae 0x2c42cc85bb860a 0x15222ccc14901ae 0x16641d64549860a)) (q (w 0x16660f981490446 0x16ec2dfc0b105f9 0x16640fb84ad04d6 0xeb60a48223075a) (w 0xa6c19182bb06a1 0xaee174837306ea 0x39215cc2b906e9 0x46407a80f700c2))) (q (q (w 0xc8e0e5818a80c3 0x12b406d802f0459 0x14ac0a480ad0ae6 0x8b6295814904c2) (w 0xce11680330759 0x3042b9856d01b9 0x62a116c0e1018e 0x98613482670492)) (q (w 0x4521d6c5770969 0xfec2aa459980ee 0x954211845908ae 0x12d428a83e10482) (w 0x4e408b856b0b77 0x145409f84a5043a 0x9042bb45cd8066 0x3442e784ac8ba3))))))) (q (q (q (q (q (q (w 0x15cc2e740d18a56 0x14ac2e9c0c7095a 0x178618185548bbf 0x2742c3856f0a6e) (w 0x178e2ef80d701b6 0x17362e6852b03c6 0x54018802b059d 0x3c41598095076e)) (q (w 0xd0c19b836b06ce 0xff2015c3a707da 0xb3e1d782550b02 0x3640f7801d0055) (w 0xae0cb813f0272 0xe9c1f6836b0795 0x5c40fb81ab0362 0xb3c2b3802b0ae6))) (q (q (w 0x3442b0855506ae 0x8a40cb856b0482 0x14ac2b282170472 0x17342b480330a2a) (w 0x34609c84b5022e 0xd5c1df858507f9 0x15541d08391075e 0x6b42b383ef0ac2)) (q (w 0x15ac25a85150482 0x15a4019813901a2 0x14ac0f185e30b9a 0x11c40a3822c81a3) (w 0x145429580d10376 0x14142e940d18066 0xcc068820702e3 0xa640c885a0835b)))) (q (q (q (w 0xf3c1d383790476 0x68c1748435072a 0x83c015823a8363 0x6c402f802f03ee) (w 0x7bc0f681a3003a 0x17e09f80e101b2 0x6c628483050a15 0x141402f822d8162)) (q (w 0x6d40df85130a22 0x6b4070846702ea 0xcc06882070a0a 0x8e6182850880bf) (w 0x142c07883370afa 0x4fc09c8229012a 0x84404a422983da 0x68c09f82290476))) (q (q (w 0x144a114c1ed03de 0x142c0158357071a 0x8fc107823b0a1e 0x15bc017850703ee) (w 0x68c00e8229002a 0x144406c81ef03da 0x4fc28280e108ce 0x6b411681390956)) (q (w 0x17c0688033040e 0x17e2de81ee8057 0x344103802b0a2d 0x8b406b402b8066) (w 0x34410381ad0056 0x904167402b8066 0xbec11c40d186ae 0x5c60b880d706da))))) (q (q (q (q (w 0x5c428a80b10471 0x159a0b8c50b0a2a 0x16ec06885690802 0x45c0f68561042e) (w 0x15ac06b8139096a 0x115c1d085dc835b 0xe4410b83fd07e6 0x10042b380d1075e)) (q (w 0x16ea114c24106ae 0x12d41148569043a 0x1294093813906da 0x11c40dd81ad0152) (w 0x5c429585df01c2 0xc0c29b42298ac2 0x8a406d856f045b 0x6b40f18587013a))) (q (q (w 0x177c07084710376 0x15542b581710a56 0xac0198171040e 0xcc41ed85d08057) (w 0x2b42e74033843a 0xcc410e85d081c3 0x954213842482e3 0x90412a41ad88c2)) (q (w 0x8a60d481f68377 0x123a014c02b0051 0xa41038239840a 0xc1426640298056) (w 0x13440a881ef0162 0x1372015c02909ba 0xa401584770416 0xae1a082fa8053)))) (q (q (q (w 0x3742b7830f09f1 0x13dc06084ad015e 0x15bc18785828477 0x8ec06b80db013e) (w 0x5211dc4fb09ee 0xc1411d4255805e 0x80410383610b2a 0x8940cb423b8052)) (q (w 0x8ec27e436b8466 0x95211dc0290402 0x212ac0db00da 0x5f40aa80830546) (w 0x103417f81e50506 0x109c21984130836 0x11142248321088e 0xb4416283c106be))) (q (q (w 0xe841f5837106ea 0xf7c2b083af0706 0x46404c835705ea 0x145411a84a50ace) (w 0x140c25a821703f2 0x158c29484db0052 0x64411e41558ad2 0x3b415d417d831a)) (q (w 0xba42b7837506e6 0x159411883030a6e 0xbdc06081490a56 0x90a076c3e3018a) (w 0xcbc19483a50762 0x9441f281e907ee 0x1164226844f08ba 0x14a42b1842f0862)))))) (q (q (q (q (q (w 0xf84203856709b6 0x6362b584050ad2 0xe941d183b101c9 0x4641e283c301ea) (w 0x11c4221840f037e 0xbac1c58453084e 0x114422a824505a2 0x9442bb829b053a)) (q (w 0x37404c8331004e 0x9fc2d7856f094a 0x63418182ff0a6e 0x52426d85290ac6) (w 0x14ac25680c1017e 0x10142b482f507be 0x15ac1ab84070ace 0x8b2072c0c5096a))) (q (q (w 0x63629580f58b5e 0xf2c12381a7032d 0x8a4133419184ce 0x92c1d642298492) (w 0x55c0f24231847e 0x10ec208841d0002 0x6214842b089a 0x9bc14782810ac1)) (q (w 0x14dc1ba82f905a2 0xdcc165819082af 0x83410a419185ba 0x20c0408063020a) (w 0x10741ff81e502f6 0x10ec205842108ba 0x10a42158001089a 0xdf41c581570ac2)))) (q (q (q (w 0xdd41af82d10642 0x158c0c8859d06e2 0x85c26d85290a56 0xdac2b483e107ba) (w 0x129425a811906ae 0x7e428a8565019a 0x1062000c0290a06 0x5e4041408187ba)) (q (w 0xffc1c382830546 0x117c206843d05fe 0x111c21384590866 0x111422484410642) (w 0xb4416283c10566 0xe841f5837106ea 0x5541c183d307aa 0xecc06e8025004e))) (q (q (w 0x14ac2b285630ade 0x14540a484db0a52 0x5c014850303f2 0xe442b482f506ae) (w 0x4642b08567075e 0x724238822d096a 0x15942b4836b0396 0xa428181f90a2a)) (q (w 0x3fc29b4017836a 0x3b40be830303ba 0x5d4252801707c6 0x30406280bf0ad6) (w 0x99c0ce852b095a 0x7e428a814904ca 0x8ec28182f703e6 0x52429580f50052))))) (q (q (q (q (w 0xa428181f90a2a 0x7c17e40178476 0x129200fc0af01ba 0x3942b4821f031a) (w 0x7c2a28017080a 0x14540a4852b095a 0x8ec014850303f2 0x5cc11881f6802f)) (q (w 0x2f42b4800b0662 0x85c066836b094a 0xbdc114856b0aca 0x14da00fc50307be) (w 0xb4c1be8383052a 0x11c41f78569076a 0xebc1ab81d50342 0x12d40cb84930722))) (q (q (w 0x6d412582470ace 0x1594134826501c6 0x5dc031808281cb 0x10fc1ff8389042a) (w 0x113421d840b08ba 0x55c19084290856 0x167415983d503c2 0x64400082d105ca)) (q (w 0x14a429585630776 0xdac2b483e109b6 0x158429b82810726 0x12d408c856b06ae) (w 0x14542b280cd094a 0x6014850303f2 0x20e0df82d30769 0x69c0008567075e)))) (q (q (q (w 0x65c1ab81990346 0x91c12b8393096a 0x11c429b823f0496 0x9542b6856f03ee) (w 0x7c2b48545013e 0x5d411480e506d6 0x15842b5852b0aca 0xf406b809700da)) (q (w 0x14540a4801701b6 0x8ec014850303f2 0x26c0be81728003 0x96c0fb8255005e) (w 0x5ca00fc0db01ae 0x129201ec5ad005e 0x25e295808101ea 0x15bc23880830a6d))) (q (q (w 0x25c2a2809f0ada 0x8fc12584b506ae 0xebc00f803d03ee 0x101c2b485670722) (w 0x35c06d8001080a 0x5242958175002e 0xa428181f90a2a 0x155411d85610ad6)) (q (w 0x6b41fd40018476 0x105200bc24107c2 0x82c281401f884e 0x7fc247403d88f6) (w 0xf601e80838402 0x1372000c0290002 0xa400084bd0402 0xa61f083fa8003)))))))) (q (q (q (q (q (q (q (w 0x38a04bc3410af9 0x7b2066c2610646 0xe7c1dc40e5845e 0x3d6136828a81db) (w 0x5ca07fc26d050d 0xe741d5410582a6 0x5560a8816a82a7 0x105a0abc26b0b45)) (q (w 0x107c106416b873a 0x109c207417388a6 0x5e6292801482ef 0x520bdc2ab0029) (w 0x130c00a418d84d6 0x68e13680148323 0x520d3c2a70029 0x138c00a41ad855e))) (q (q (w 0x79628d801483bb 0x520f9c51d0029 0x149c00a41ff8a0a 0x8562908014841b) (w 0x52118c47f0029 0x13dc00a423b8a46 0x5624d8014847b 0xaca009c0130565)) (q (w 0x241594243898a 0x3e00782b28013 0x5e2121c4d70485 0x53c0c8417989ae) (w 0x64625c81dc829f 0x7ca0eec4c903c9 0x13040ff41e5899a 0x7fe26c820c83e7)))) (q (q (q (w 0x8c2106c4d10429 0x135411d421588ee 0x8ee25e823c8463 0x170200ac4970029) (w 0x164211ec2e9072a 0x1594004800f0026 0x31c060859084a3 0x95e0af81ee84ab)) (q (w 0x96e04f80af0321 0x986174839b053d 0x42a0aec15d03dd 0x42c038810704e6) (w 0x31c0608190820f 0x7240ea85b88217 0x99a0eac26904ca 0xdac0e4826b8492))) (q (q (w 0xaf403541d583aa 0x9be142829a84db 0x7aa138c34904e1 0x3c1064273845e) (w 0x9fe2a880130012 0xa0e16c82e304a1 0x72e0eb81cb032d 0x22a0ebc15103d5)) (q (w 0x10e41b14287839a 0xa3e05282fc8517 0x7360e680770115 0x6604680190115) (w 0x22e182809709cd 0x8416080fd00d5 0x86044808d033e 0x642035c2c701e9))))) (q (q (q (q (w 0x36c04e8097808a 0x88c08580fd81ae 0x88e0fe819f89be 0xdac0cb83a907dd) (w 0x13842028249048e 0x13bc25c84ed0446 0x36c04d8096852b 0x25e053810b01ae)) (q (w 0x96c273808109d1 0x126406b80db008a 0x2bc273425b812e 0x13c27480dd0102) (w 0x25c24c825b0216 0x372040c23f09e6 0x3f412dc04f015a 0x13c4040819e81fb))) (q (q (w 0x42a040c4a9052a 0xa5606b80dd009e 0x2bc274830509cd 0x5f42d6410b8216) (w 0x36c0fb8045020a 0x7f427080970216 0x13bc1f1819f03c6 0x8a204bc2950102)) (q (w 0x1014132836b0216 0x25c278822309c2 0x12e42768081052a 0xb3403f408189de) (w 0x92c08781f70226 0x6440fe809109c2 0x3f4022805509be 0x31403680d701b6)))) (q (q (q (w 0x15f202ac4ef0102 0x5c42e884e7064e 0xf5c279821d09d2 0x12640a484e109de) (w 0x137c09c84a9027e 0x2061b3836880ff 0x2461d3840107d9 0x137c277808b09d1)) (q (w 0x13bc0fe807f09e2 0x15602a814909c2 0x8941b581cb04d5 0xc3c274407f81c6) (w 0x15602a84e509de 0x13a2045c43706c5 0x15427584ef0616 0x1fe201807e80ab))) (q (q (w 0xfc09a80c301b5 0x35c01680dc812f 0x42e05b85ce81fb 0x13a2089c0b30b9d) (w 0x13bc02a84790626 0x5c60d4810480ab 0x16d20bec14b03a9 0x9c17d419f846e)) (q (w 0x8d41f841cb85f2 0x4d402980d483ab 0x87615c83f4826b 0x95a111c2b505f1) (w 0xba41504235813a 0xa5604f85a8846f 0xa7e063804501b5 0xbe2151c0af0b51)))))) (q (q (q (q (q (w 0x2c40f742a78682 0x392157c15f0557 0x16406d40e58162 0xad609f80d48567) (w 0xa6a15cc0470309 0x4c0f2404b8096 0xaee2a0800f0012 0xaf604e80ad03c9)) (q (w 0x73a160c15f03d5 0xc407a41cf8386 0xb1e14c82a10592 0xb2e098812308c9) (w 0x3a079c21301e5 0x442109c2d705c2 0x87c2d340f381e6 0x3840a742cd87c2))) (q (q (w 0x602169c0c70182 0x1140a742dd833a 0xb4c14a85cf01b2 0xc1426384cb0162) (w 0xb4e26d84cf061e 0x11d426d8313099d 0x2dc0ae42d385a6 0x9ce0af827285eb)) (q (w 0x53a17fc0ad02b9 0x164a0a7c0c70182 0x88416043218492 0x36c057814e8443) (w 0x131c0a480590b8e 0x11d4185830f09a6 0x7f410184b7097e 0x132c16984bb0402)))) (q (q (q (w 0x53e26d830509b6 0xbe2162c2c506e9 0x13406e42d38676 0x8761a1821c8647) (w 0xaf20a7c14f099d 0xadc11142bd8162 0xca619d85708447 0x5f2166c3dd0599)) (q (w 0x81c02a417d880a 0x13bc0238590865f 0xa0614083848687 0xd8e021816f0309) (w 0xd9e00580030179 0x14ba1b4c14901b9 0xdc218ec30b063a 0x9dc02542c5858a))) (q (q (w 0x44609d81108097 0x9de00082b300a9 0x1821b6c3a907d9 0x53c0834061829e) (w 0x53e0a7842c820f 0xde6021816f030d 0xf220fcc1f900a9 0x1520cdc1a50336)) (q (w 0x59c1bf403d807a 0x14bc18c853c82cf 0xc142a0437d8b1e 0x3721c3c0b1070b) (w 0x5e21c4c0db011e 0xfe21c6c0c1018e 0x2bc1b4439187c2 0x372027c04f06d3))))) (q (q (q (q (w 0x1342a08393815e 0x5e21cec38d0912 0x1521cfc09d015a 0x27c06b43a18002) (w 0xe9606285788747 0x3140fb43ab80b2 0x1594189848a875b 0x7840b943b18aa2)) (q (w 0xec41c3856482e7 0x36c021839e83c3 0x5e21c3c3b101ae 0x10c02680f1012a) (w 0xe1c06c8139027e 0x3c61d882b1032a 0x12241c682f50a81 0x3c20cac3b10aca))) (q (q (w 0xe842a8819503c2 0x5e404f838481e3 0x35c03680db0086 0x14440a483a1073a) (w 0x1594078850103fa 0x3c62ad85510762 0x1544078830b0ac9 0x5e6105805481e3)) (q (w 0x656117840504d1 0xdfa0f0c3a90705 0xf1a158c3a7072a 0x3c40cb42f58592) (w 0x55e0788156832f 0x1022113c0f1044d 0x3c40c5438381e2 0x33607880cc8317)))) (q (q (q (w 0xdaa071c0f101c5 0x3c4225436b81e2 0x260788008870b 0x4a007c0f1001d) (w 0x3c403f401381e2 0xa26078828880ff 0x73a0bec0f102f9 0x3c410941cf81e2)) (q (w 0x84e20380cc81e3 0x7da1c3c0090475 0x15c14d438d8196 0x1641cd823680af) (w 0x4c0078386873b 0x65411081ce870f 0x99412381ce832b 0x73c135426584d2))) (q (q (w 0x896132822506d6 0x3cc08a42658292 0x171a03dc0c300f6 0x16413040c3827e) (w 0x9a60a881ee81e7 0x362135c05301b9 0x80c243439f80b2 0xec6063858c8753)) (q (w 0x71e0e381d3032d 0x74e127824d032d 0x7aa126c09b01ad 0xe6c1e643b582b2) (w 0x91c0cb43b785d2 0xe6c16383b6848f 0x5bc1c643b983b6 0xeee0c581ec871b))))))) (q (q (q (q (q (q (w 0x8841cc81cf0311 0x92412343bf82be 0x6560eb8194848f 0xb020ebc1d30759) (w 0xf441fc43ad870a 0x93c2c942818502 0xe140d581808783 0xa262038288878b)) (q (w 0x3a60e980e9032d 0x11f21e3c1fd0a0d 0x2a406143cb83fa 0x31409c80d68187) (w 0x32c0648590879b 0x56416e81ea8193 0xb040f383c48197 0xc06380ba82b3))) (q (q (w 0xe1403740bb811e 0x5bc0ac406f83da 0xe7c04e85910762 0xcc2b482ff04aa) (w 0xeac25a805909ba 0x15ac18280c3094a 0x96c12a40c3860a 0x30c28a814901b6)) (q (w 0x123c2af853700b2 0xc1c1818301060a 0x942061c3050a06 0xdd20acc2df05ce) (w 0xd7412841e785de 0xb76021859084b7 0x6140c481a90759 0x57c02c839905ff)))) (q (q (q (w 0x57c2cd82fe870b 0xce41a2801285ff 0xa8416180f4875b 0x31c13c83c5853a) (w 0xf3e02c839904aa 0x55c1ce43d18566 0x65a079c2e901e6 0x14520e2c1d1038a)) (q (w 0x70416741d183f6 0x98e123826283f7 0x13ba167c3a10abd 0x5a41c0439d844a) (w 0x80402a416984f2 0x4dc062822887a7 0x3dc03180608453 0x176016805c80c3))) (q (q (w 0x4c004800f03b9 0x8e011826c80c7 0x1ea07bc1430511 0x9a4037407b8016) (w 0x41e08c810680df 0x1ea0a1c22f0329 0xd6c12d407b855a 0x74c2cc80e8832b)) (q (w 0x8be18082ce81d3 0x123c181853707a2 0xbd407a425b860e 0xe6413082e9074e) (w 0x15840fd85670802 0x8641e7839f06ce 0x11c428a83570482 0x51c0a484b5094a))))) (q (q (q (q (w 0x96c08b8139027e 0xc042af82f70a06 0xc0c29b822f00b2 0xe142b58307091e) (w 0x14dc183848f09ba 0x157a0fdc22f0606 0xc140fd422f8602 0xd7403c811483f7)) (q (w 0xcec1a4825080f3 0x65e0d58196822b 0x170a12dc2e10541 0xc4c2f242698682) (w 0x3c009818c84db 0x9ee13e827b0486 0x2220e8c20303a1 0x13416e408980e6))) (q (q (w 0x1d603a808684fb 0x4c121818d054d 0xca4172800f0012 0x10041a08375058a) (w 0xa2604f81fe810f 0x75201ec1e30079 0x52404342cf869a 0xb761878530810f)) (q (w 0x16ca072c0e5090d 0xd042b842e58626 0x1d601f807485eb 0x6321a6c1490589) (w 0x8c04f81c900ea 0xb3c17d81cb06d6 0x94416983f106da 0xd341ba822305e2)))) (q (q (q (w 0x8e26e83410292 0x3ca03ac14900fd 0xc2c16e407f8292 0x7240a2826681e7) (w 0x39428641c9848e 0xf4c103820b09fe 0xa22072c30b09d6 0xe6415041cb815e)) (q (w 0xbfa103c27500b2 0x1440ff42238732 0xe642d84267808e 0x3d4138800e8513) (w 0x81c169829d0586 0xdea138c27500b2 0x75c0a6427b84f6 0x3961d080e4829b))) (q (q (w 0xc615080310531 0x2205bc0b70429 0x9c20ebc2d905c6 0x121c07982cf8732) (w 0x99216ec0e50616 0xc3c28384c9080a 0xb92132c0e5059e 0x99616e826504d2)) (q (w 0x99217ac40105e9 0x15f427c426583fa 0x167c2ba828085f7 0xc3c17d4281875e) (w 0xb741a08265059e 0x170c17240e581ca 0xc4c16e834101ca 0x157c184853681cb)))))) (q (q (q (q (q (w 0x4ac098846284cb 0xd9c06581d28263 0x3ba065c3b102de 0x434049821101f2) (w 0xab419482f08127 0x151419b85c30552 0x4360fd855481f3 0x13f2077c19301dd)) (q (w 0x24c2c941938406 0x3ba049c25906d6 0x24c1f840ef8022 0x4f419b840501de) (w 0x80c2aa40938742 0x20419240ef890a 0x602040c093066e 0x174049c18706ee))) (q (q (w 0x5b42c9800507da 0x20412c825f06d6 0x52c09e8405066e 0x1372002c3a10292) (w 0x17623b84bd0406 0x1f40d9809101d9 0xdac0b68093008e 0xfc41f6825904be)) (q (w 0x4f42028337055a 0xe8402e80050296 0x52420283370b16 0x3940fd81e4800b) (w 0x17611283a0808f 0x1f6002840509a2 0x162c0ba803d0a05 0x2060678337080a)))) (q (q (q (w 0x20420284dd0739 0x7241b54081800a 0xdd426e848f01f2 0x7ec1f88233000a) (w 0x20419b840500fa 0x151404380228103 0x172011c405091e 0x7ec04080e5099a)) (q (w 0x754202800500fa 0x140a002c405066e 0x9b203ec4fb01ca 0x206072848f04d2) (w 0x1514139820300f9 0x1f61d080810906 0x155424282730325 0x1f61d0807d0103))) (q (q (w 0xe8403e81fb0101 0x13440fd84cc80fb 0xe2400380bc8103 0x1642e382250286) (w 0x10141a083470742 0x9fa043c07d0292 0x63415382bb03f6 0xb1412180130012)) (q (w 0x101414f83b3010e 0x21e03e8149000a 0x8741b5822906bd 0xdc4162837505e2) (w 0x21c0a48005080a 0x1603e817d00ea 0x39426840758102 0x1d417b8023000a))))) (q (q (q (q (w 0x16043807d019e 0x141a0808100b9 0x1603e8149080a 0x97404280ab0299) (w 0xde414f80d902b6 0xe401b83b106c6 0x9d4103829d078a 0x12f2011c0590732)) (q (w 0x7940a881fd0556 0x440f984dd060a 0x17623b800d000e 0x83203ac1510555) (w 0x34003801100ba 0x54414483d280bb 0x1644268830503ca 0x1f60068011000e))) (q (q (w 0x164403e830f03b9 0x34003801109a2 0x206182820c80fb 0x12f40a882ab099a) (w 0x44006800708ee 0x85203ec4dd00fa 0xc4c10a40878416 0x1c2c884d100ea)) (q (w 0xc140f2800d0022 0x3400880070b22 0x340088007041a 0x8ec101807c80eb) (w 0x44003859100ea 0xbac02b4007801a 0x461018590801b 0x164202bc2010b21)))) (q (q (q (w 0xef41cc8383008e 0x6b4031827f031a 0x11e00381a702f6 0x21a02bc0570322) (w 0x7940c8818d0b7e 0x11c02b823b060a 0x6b40d3817b04fe 0x5ec0d68251000e)) (q (w 0x852023c007034e 0xc3c02340118022 0x69c0bd827f0b22 0x1ea023c007035a) (w 0x60202bc35d0272 0x2b4106406382de 0x8d41064075813a 0x304063820c80f7))) (q (q (w 0x13f41578314810f 0xcbc104848503fa 0x24e05482b48123 0x71c0d581c503bd) (w 0x18c065818f041e 0x134404e820d0762 0x24c0f781eb0556 0x10c03d4063810e)) (q (w 0x94c0af80e100c6 0x82424281fd09fa 0x832031c091065e 0xa7203dc043009a) (w 0x10c1d04091806e 0xa94156834e8127 0x32e0a381e6817b 0xf1205cc0030171))))))))) (q (q (q (q (q (q (q (q (w 0x16406d82750122 0xc4c187847b09f2 0xe8428180c309f6 0x524189847a8123) (w 0x13ea048c5030122 0x13f2061c4fd060a 0xc3c27e40ed8616 0xe1c16b84f901f3)) (q (w 0x3b427f82b7066a 0x50e18284fc827b 0x170c281813d0185 0x2e00580b88187) (w 0x23c00d802d03c9 0x83c0ce81968173 0x53602381fe827b 0x446075835b0221))) (q (q (w 0x1554172831f0a5d 0x62c2da415184da 0xcbc23e415b848e 0x2cc0a64175891e) (w 0x5940f040a18142 0x5f60fc851482cb 0x63623781210965 0x15120a1c1430a05)) (q (w 0x29405b410d821a 0x63e0798264816f 0x2da0a8c0cf02a1 0x8ac1da40b78162) (w 0x1e609d80788323 0x56a03fc40700fd 0x4dc2e5413b8492 0x3a609980e8826f)))) (q (q (q (w 0x182099c38f0501 0x1441df40618232 0x26004814c8233 0x1452073c0eb01ce) (w 0xbbc143415b8362 0x65e0a3826a8327 0xc920abc157046d 0x170a075c0eb0672)) (q (w 0x73c0c1419d866a 0x6ae1cb815f0442 0x155c0d8c3050ad1 0x5142d541b38a8e) (w 0x19e03381d8838b 0x81a076c0ed0a05 0xc3c19784f90186 0x13ec27e820908f6))) (q (q (w 0x140a061c1430a06 0x24207cc4f901f2 0x13d407684ff0732 0xe8427e80f90186) (w 0xefa048c0ed09fe 0x13441be83a1008a 0x2c404e80ad041a 0x3b614f837c8187)) (q (w 0x24207cc5a50741 0xba41dc41438316 0x3ae1ad80ea838f 0xefa0e4c2850531) (w 0x15720e7c267000e 0x7562b385530616 0x72e14f81cb01ad 0x16a20ecc2030121))))) (q (q (q (q (w 0x3040a641df811e 0xc142a181cb009e 0x13e0a4829f0aa6 0x5320e5c1df039d) (w 0x7dc1dd816f014a 0x64412381cb0642 0x159c00383050a86 0x80c04881190aa6)) (q (w 0x754027848d0742 0x13e00385670a6a 0x296189831b0a79 0x127a08cc5490ab1) (w 0x7da0e5c4a1060a 0xb1a0e7c02f005a 0xedc1cd82e904ea 0x75620383a103b6))) (q (q (w 0x1fc0ea80a508e5 0xe8203fc04f0742 0x80c24040a584c2 0x91c2c441d58122) (w 0x80c04881910316 0x6aa0c5c4c90642 0x62c0ec84c903ea 0x52424084070742)) (q (w 0x62c06681d48317 0x1fc264804f080e 0x27c04981dc819b 0x2fc03680db01ae) (w 0x7c0658469020e 0x15dc23083270666 0x12bc29d835703d2 0x8fc123824b0332)))) (q (q (q (w 0x14e41eb85330a32 0x85c07b849d000a 0x3e420384c901c6 0x101c297818b019a) (w 0x14ba027c07f009e 0x1fc027852d060a 0x1b6189854a809f 0x2203fc2e902ad)) (q (w 0xeb419c8009801e 0x4c0044093868a 0x40403282f08013 0x22001c00301ce) (w 0x22009c33b0692 0x7040dd40cb85c2 0x38e0d08166819b 0x242073c0ab0b51))) (q (q (w 0x2d404840f78baa 0x2a60548090816b 0x24207cc1ef0121 0x7b4048410182c6) (w 0x2c6058809082af 0x242059c0b30121 0x2b4048409d813a 0x57e0af8090815b)) (q (w 0x2420aac1e302a9 0x16fc0484163844e 0x17e02f809082cf 0x2420c5c2570121) (w 0x15f40484191833e 0x44e08980908333 0x2420cfc2bd0121 0x78c1b341a1855e)))))) (q (q (q (q (q (w 0x38607080908357 0x2420ddc3bf0121 0x16dc048406f80de 0x766160809083ab) (w 0x2420efc2130121 0x88c048416982d2 0x79e147809083c3 0x24209dc13b0121)) (q (w 0x28404840b7816e 0x2e0f1800a8143 0x242085c10b0121 0x574048416582ca) (w 0x78e155809082bb 0x242061c0c30121 0x171c1d0407580ea 0x12140a480c30123))) (q (q (w 0x30e1be853d0636 0xd64122806108d9 0x9c2ec8391001a 0x21c258854d01ea) (w 0xe842e382b30756 0x113c14f81770aea 0x87c04c83e708aa 0xf6428f854f0662)) (q (w 0x832006c3e10292 0x29c14f8087049a 0xc6c242837d0292 0x6ac07e40618a7a) (w 0xa6c035836e8133 0xa9415682d706a2 0x9c00281b3001a 0x72c069808f041a)))) (q (q (q (w 0x46404880610132 0x12140a485530186 0x9dc29e837d0636 0xc6c242814906fa) (w 0xef4027400d8a7a 0x3629e8319001a 0x3405783230741 0x9e2a582530b2e)) (q (w 0x36c04f807b0741 0x34013808701ae 0x155412985970a96 0x1040258590804f) (w 0x12e16b80ca8083 0x5040d481af0119 0x22c166406182c6 0x7ec0d8407b865a))) (q (q (w 0xf6c10f8364810f 0x2360e584a48117 0xdfa047c00d0629 0x152a048c39902be) (w 0x6842aa831d0742 0xa8204cc0b10b52 0x1552061c39503ae 0x23c28540cb80c6)) (q (w 0x155404c80cb011f 0xd4c14583c28133 0x129409481bf075e 0x157c2b3856108e2) (w 0x22065c55509de 0x67419f80f104de 0x53402285c304ea 0x82004c2a3052a))))) (q (q (q (q (w 0x61a010c29b006a 0xe417980db010a 0xa7405e82b7006e 0xd61cc8271040e) (w 0x24022816707a6 0x170c1518295029a 0xd201cc27501ce 0xa540a68009008a)) (q (w 0x9d407385c30546 0xb0c0098382806b 0x170c15b82750522 0x9540e28514810b) (w 0x34e15b82f303f2 0x34c16d80cb0ad5 0xb44042829d0716 0xe4022832702ce))) (q (q (w 0xa8c14a814d0012 0xd413a80e70b86 0x32e0228136810b 0x15a403dc07b0ad5) (w 0x12d41aa84a5023a 0x51401040d38abe 0x32c06982d508e2 0x159c00981f90a2a)) (q (w 0x21414d82850abe 0x2401c8555006a 0x59c14a814d008a 0x16a415180e704ea) (w 0x1140d140138b86 0x1642010c2a10532 0x1ea01ac2a3052a 0x11c409484b506aa)))) (q (q (q (w 0x5f201cc4a50abe 0x15a42aa80390af6 0xa7419d80370046 0x59c01a8045001e) (w 0x170c15b82d101ce 0x8416c82ed05d2 0x9d414a82a3072a 0x8a01ac013000e)) (q (w 0xa54151802105d2 0x9d40098395000e 0x9d40b3803507a6 0xd3c1d3827a8027) (w 0x8e10184848043 0x155201ac3a90616 0xde247855f061a 0xa641748013006a))) (q (q (w 0x3d201ac39504ea 0xd8401a80e5017a 0xe400980228073 0x8c00983a88047) (w 0xe620381c68047 0x52c2d4801b00b5 0x9d4035803906e6 0x101c11e82e90026)) (q (w 0x11600d85a88073 0x8c10180390795 0x552011c0350026 0xe40e8406b82fe) (w 0xd401cc0f5017a 0x1ee0118013091e 0xf140cd806b0791 0x45414180250592))))))) (q (q (q (q (q (q (w 0x1ec16985a9074e 0x8c01a839504ea 0x941588038804b 0xd40098275091e) (w 0x2c2d440238046 0x9d417c80130046 0x3c16c81c88017 0x16a405180108047)) (q (w 0xd2c19e80230026 0x9d41ca800b0b86 0x4402280c28023 0x9d400585c3067a) (w 0x2c05a85a88017 0xbe417480208023 0x68c0d3817b0532 0x2c0f38395000e))) (q (q (w 0xc2008c01104ea 0x9d4008802305c6 0x461ca800b02d2 0x5e4242830b090d) (w 0x1554186848e8043 0x57c01080368047 0x2c008819d0b62 0x5d2005c3950026)) (q (w 0x4ec0fb401182f2 0x960e7805a8043 0x1454020801b0276 0xf410281e705fa) (w 0xa5c1cc829309de 0x2c13a80070706 0x9200dc013091e 0x145402082470216)))) (q (q (q (w 0xf410281e702ca 0xa5c1cc829309de 0x4c2478275000e 0xbc0108514804b) (w 0x16441028083005a 0x4c24780070686 0xfa40bf8262805b 0xbe40e8803d07d6)) (q (w 0x740d2802d03ce 0x1c01285b106f6 0x6c009848f04ea 0xf415f857e8037) (w 0x4c13a81e705f2 0x94022802c804b 0xc342af401b8036 0x123c2aa83a1004b))) (q (q (w 0x6c00381bb0026 0x14540098238805b 0xafc0b5402d805a 0x13bc1cc809103c2) (w 0x2c13a85c3005a 0xe6401e402d8036 0x157c0ce804b0542 0x6c009800b04ea)) (q (w 0x4c011401b805a 0xcc043401b8036 0x63c17a810c8047 0x4cc2b04033851a) (w 0x1724211856b006b 0x36c08b814708e2 0x159c1d8827d047e 0x27c2c882550066))))) (q (q (q (q (w 0x2ac2528219015e 0xd0400281990a2a 0xa340c78311091e 0xa340c783a1021a) (w 0x1540cb84708067 0x43201bc1bd0382 0xa340c780330056 0x75407b85908067)) (q (w 0xe3426e83c102c6 0x324059815c8073 0xc1403140398072 0x10623e8483007b) (w 0x4423e81fd0315 0xb941cc82b8808b 0x2dc0b7848502be 0x440fe8041008a))) (q (q (w 0x76402a401188fa 0x1160af80548083 0x16e1ac80710211 0x3e2031c18900a9) (w 0x4c0c7406b813a 0x14fc182855e80e3 0xc0404c407b8132 0x262041c54500f6)) (q (w 0x1ee03d80830616 0x1c603d80710131 0x1ee038818b0741 0x67c0a480b101d9) (w 0x20e03d8099060a 0x33c03e81df0acd 0x8b203ec0830292 0x52404c8587053e)))) (q (q (q (w 0x27403e80470106 0x8ba023c07b015a 0x11c038407b860a 0x10e0218054808f) (w 0x152038c3e10115 0x46c232407d830a 0x4ac00a4083824e 0x48c24a40858462)) (q (w 0x46c253408b8256 0x246056809d002a 0x129c093804908c9 0x12423140a3892a) (w 0x28c08d8121002a 0x35c07e80dd0182 0x20c0464015822e 0x24405d80db007e))) (q (q (w 0x5608b80150162 0x11b4238830508d5 0x2c404681270093 0xfc0e7824f00de) (w 0xe8201fc01504a6 0x49c02480730076 0xfc06a80b1011a 0x45c02b829f01fe)) (q (w 0x94201dc015018a 0x5ec0d68075060a 0x2b404e819f034e 0xec1e680cf00ba) (w 0x74a00ac253002a 0x62a01dc1cf00be 0x561d080150152 0xfe1188123094d)))))) (q (q (q (q (q (w 0xfa024c2cb0319 0x31406380c101c2 0x7407c403f802a 0xfc08b80ad01aa) (w 0xec2e28230803b 0x33c02e80a901aa 0x15e197855e8077 0x128c093846f026a)) (q (w 0x45c01f801d0076 0x21202ec01504a6 0x17404e805f812e 0xec251812708de) (w 0x5412981170966 0x4c201dc01d007e 0x2a404e808b00be 0x35a00ec01d002a))) (q (q (w 0xec00e803f022e 0x3540298056803b 0x48c02484a30152 0xfc00e81030236) (w 0x22200ac117002a 0x43c00780fb05ce 0x3ac0f8802f00f2 0x6440e9400f80e6)) (q (w 0xbe1048010803b 0x123a01dc01504a6 0x5401d855f025e 0xbac0498002807f) (w 0x640c982df05ce 0xe03b80b300ca 0x123a00cc1130191 0x5400c84b5023e)))) (q (q (q (w 0x4b423840198076 0xec00a848f0076 0xec00a848e8093 0x654034808880af) (w 0x19c0e980e9039e 0x17617784dd00e6 0x3ac0e6806904a1 0x7dc03c8039020a)) (q (w 0x164202fc05d05de 0x74c0b1810103aa 0x17402f8065849e 0x1374032405d89ba) (w 0x1714001859080bf 0x7dc01c810502e2 0xe02e80a100be 0x73c007806102ad))) (q (q (w 0x4440ac801d03ee 0x12d426e800300e6 0x640248057023e 0xe08b803b007e) (w 0xec2528125091d 0x152001c0150006 0xba4025400f8736 0x661878032802b)) (q (w 0x15200ec1210199 0x76c02a40338386 0xee1cb80548073 0x15201fc39900a9) (w 0x16402a404980a6 0x13602680548097 0x152029c16d00a9 0x14402a405782c2))))) (q (q (q (q (w 0x1660b7805480a3 0x15202ec18300a9 0x61c02a405f8302 0x774187820c80ab) (w 0x792030c14d0016 0x1862c880610102 0x6d42b580d10969 0x73c0fb805f0192)) (q (w 0x1341b4406580b2 0x36c063806080cf 0x3041d140698712 0x1244072848280df) (w 0x1a4021806080e7 0x1de00980f280eb 0x157a02ac03b00a9 0x1dc18a406d80da))) (q (q (w 0x1b4243855f0a96 0x1de1c9806880db 0x142203cc04501f1 0x19c03a4005800a) (w 0x182033c14900de 0x42026c043009a 0x29c03440118406 0x32037c13f0096)) (q (w 0x1fc052400d860a 0x3e007804b0292 0x18a03ac1fd02b5 0x146028803f00ae) (w 0x54a031c0af00c1 0xfc028837f01c6 0x1fe003814280a3 0x82040c0070279)))) (q (q (q (w 0x27c0264007800e 0x35c04d804c8043 0xc242aa408381b6 0x54424740858a6e) (w 0x155400d85d68113 0x1512044c089091e 0xc042aa400b8016 0x6e042801b0a8a)) (q (w 0x1da031c09f00c5 0x8609c83cd0042 0x15542b582410069 0x145429b85670846) (w 0x157c01084b500ce 0x15aa01ac0890036 0x8642b38035003a 0x145401084b5094a))) (q (q (w 0x157c044854500ce 0x5c2b5401d8036 0x7423840358ad2 0x2242a28077028e) (w 0xd200ec01b0abe 0x13404f80370056 0x129410c811b003a 0x19c28a85670aaa)) (q (w 0x157c2a28021096a 0x13200ec0890036 0x4fc04180770182 0x6c2af8545003a) (w 0x762aa822d0112 0x22400d855f0012 0x15d42ed85608013 0x15ac0388357089e)))))))) (q (q (q (q (q (q (w 0x242a280870ace 0x12d403784a50aaa 0x12c00d855f026e 0x15aa01ac089003a) (w 0x12c1d284b50046 0x157c00e806f094a 0x14542aa80890036 0x260048545006a)) (q (w 0x9e402b825b00a1 0x17842a2401d807e 0x6c2af808900ce 0x14dc00c8554806b) (w 0x5c0da80548033 0x145400485550ad6 0x3640318059096a 0x129410c81170042))) (q (q (w 0x6c2af8077027e 0xde01a85150112 0xccc0dc801f020d 0xd5c2e8801708c2) (w 0x2fc2b582410052 0x642b483dd006e 0x4fc23884a50432 0x14a403b8117028e)) (q (w 0xd428a85550ac6 0x157c01084b50a6e 0x53a00cc0890036 0x6e400f805b02e6) (w 0x116c1958333036e 0x17441f0801708c2 0xf7409082410052 0x4fc252856b0436)))) (q (q (q (w 0x25406b856901be 0x27c06084710056 0x12d400c804d0092 0x15542b185290042) (w 0x1454044801b0abe 0x151200bc537006a 0x155429b80170606 0x3e203800e802f)) (q (w 0x15542b580230015 0xe9425a806f094a 0x224025800f0a2a 0x2400b801b0abe) (w 0x2600d855f0002 0x2e14c803101e9 0x2200bc2030011 0x142a3401983fa))) (q (q (w 0x2418780ee800b 0x16002853e8037 0xe0a00fc08700e5 0x67400a800b054a) (w 0x13c1de803f04ea 0x6c240848708e6 0x3bc00f801107c6 0x3bc1858009002e)) (q (w 0x2e00482010012 0x4c004830f078d 0xc2c03640118016 0x240088067002b) (w 0xc7400440118016 0x2c00c850b004e 0x4600580130022 0x22009c30b0011))))) (q (q (q (q (w 0x1a200bc01100ea 0x163c025800f003a 0xf8c009806d0292 0x5c00580110012) (w 0x21c18580048017 0x4400b82530016 0x6404740058012 0x80400280110012)) (q (w 0xfc1c040058012 0x26002804504ea 0x2e00280990909 0x1140f180090901) (w 0x3e005830f000a 0x3c00580010029 0x1f404081ce801f 0x542008c05900ba))) (q (q (w 0x26007820b0012 0x1e42aa8001031d 0x24016848f0162 0x240168151000a) (w 0x1403f4009800a 0x4e00280e0801f 0x1a00ac005033d 0x140224007800a)) (q (w 0x660028046802f 0x1aa001c0050005 0x14020401b800a 0x160028078803b) (w 0x5400fc03b0021 0x5c00485430906 0x18200ac005003a 0x6e00b80130036)))) (q (q (q (w 0x6a010c3050015 0x5c2478567003e 0x5600a8021003a 0x5400482090a89) (w 0x861048014803f 0x1552011c31700d9 0x5400f8021060e 0x3c029805c802b)) (q (w 0x142401d801f8072 0x7400b80090a86 0x7c0ad4021802a 0x7400b80090076) (w 0xc142b34015802a 0x5601080150aa6 0x14b400d803f0021 0x5c2a2830f005e))) (q (q (w 0x24129853d003a 0x17a00fc03d0023 0x10c02c80650102 0x85c00b80130036) (w 0x15840018015003a 0x42001c01f0aaa 0xc2478555060e 0x2e40034003803e)) (q (w 0x3c019805300be 0x7400b80090a12 0x2a002c003000a 0x14011800500f6) (w 0x1554183848e800f 0x1c0ad800d0032 0xe00280030012 0x2418083150a89)))))) (q (w 0xc000806d0016 0x1e1058002800b 0x92004c0050aaa 0x40048005000e) (w 0x6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2611939 : (runProg 5 (evenMask 217) (s2611939,get4 s2611939 0) p2611939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h64 h91 h114 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611939 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u28 Z1409 28),Z3304,(R (R u1 Z18 1) u5 5)⟩,⟨Z378,Z1773,Z3928,Z378⟩,⟨Z719,(R u44 Z2224 44),Z4045,Z719⟩,⟨(R Z1036 u92 92),(R (R u114 (R Z2591 u113 113) 114) u122 122),(R Z1036 u92 92),(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z66 65),Z1527,Z3593,(R u65 Z66 65)⟩,⟨Z491,(R Z1870 u108 108),(R Z3951 u107 107),Z491⟩,⟨Z785,Z2276,(R Z4084 u107 107),Z785⟩,⟨(R u85 Z1106 85),Z2753,(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨Z174,Z1563,Z3826,Z174⟩,⟨(R u91 Z541 91),(R u101 Z1940 101),Z3988,(R u91 Z541 91)⟩,⟨Z818,Z2367,Z4119,Z818⟩,⟨Z1202,Z2882,Z1202,Z1202⟩⟩,⟨⟨Z261,(R Z1653 u92 92),Z3886,Z261⟩,⟨Z619,Z2048,Z4019,Z619⟩,⟨(R u114 Z925 114),Z2435,(R (R Z4151 u115 115) u124 124),(R u114 Z925 114)⟩,⟨(R u57 Z1242 57),(R u57 Z3106 57),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u28 Z1413 28),Z3321,(R u65 Z23 65)⟩,⟨Z401,(R (R Z1815 u107 107) u115 115),(R Z3933 u115 115),Z401⟩,⟨Z748,(R u44 Z2228 44),Z4068,Z748⟩,⟨(R Z1041 u92 92),(R Z2618 u59 59),(R Z1041 u92 92),(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z71 65),Z1533,Z3654,(R u65 Z71 65)⟩,⟨Z497,(R u101 Z1891 101),Z3963,Z497⟩,⟨Z792,Z2335,(R Z4097 u124 124),Z792⟩,⟨(R u85 Z1156 85),(R u114 Z2797 114),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z178,(R u91 Z1584 91),Z3832,Z178⟩,⟨(R u91 Z550 91),(R u101 Z1996 101),Z3994,(R u91 Z550 91)⟩,⟨Z822,Z2372,(R Z4123 u127 127),Z822⟩,⟨Z1216,Z2908,Z1216,Z1216⟩⟩,⟨⟨Z288,(R Z1658 u92 92),Z3906,Z288⟩,⟨Z647,Z2054,(R Z4024 u107 107),Z647⟩,⟨(R u114 Z929 114),Z2471,(R Z4165 u124 124),(R u114 Z929 114)⟩,⟨(R (R Z1335 u89 89) u92 92),Z3198,(R (R Z1335 u89 89) u92 92),(R (R Z1335 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1481 85),Z3463,(R u65 Z31 65)⟩,⟨(R u65 Z437 65),Z1850,Z3938,(R u65 Z437 65)⟩,⟨Z772,(R u44 Z2232 44),Z4074,Z772⟩,⟨(R u85 Z1066 85),Z2654,(R u85 Z1066 85),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1540,Z3719,(R u65 Z118 65)⟩,⟨Z501,(R u101 Z1901 101),(R Z3971 u107 107),Z501⟩,⟨Z797,Z2348,Z4105,Z797⟩,⟨(R u85 Z1170 85),Z2814,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z183,(R Z1603 u127 127),Z3874,Z183⟩,⟨Z592,Z2011,(R Z3998 u107 107),Z592⟩,⟨(R u85 (R u65 Z862 65) 85),Z2380,(R Z4128 u107 107),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1220,(R u57 Z2923 57),Z1220,Z1220⟩⟩,⟨⟨Z309,Z1749,(R Z3915 u124 124),Z309⟩,⟨(R Z668 u69 69),Z2060,Z4032,(R Z668 u69 69)⟩,⟨(R u91 Z979 91),(R Z2484 u108 108),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u123 (R u91 Z1385 91) 123),(R (R Z3207 u122 122) u125 125),(R u123 (R u91 Z1385 91) 123),(R u123 (R u91 Z1385 91) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1512,Z3524,(R u65 Z62 65)⟩,⟨Z478,(R Z1865 u108 108),Z3943,Z478⟩,⟨Z779,(R u44 Z2237 44),Z4079,Z779⟩,⟨Z1076,(R u114 Z2689 114),Z1076,Z1076⟩⟩,⟨⟨(R u65 Z130 65),Z1544,Z3761,(R u65 Z130 65)⟩,⟨Z506,(R u101 Z1934 101),Z3982,Z506⟩,⟨Z810,Z2359,Z4112,Z810⟩,⟨Z1196,(R (R Z2853 u115 115) u127 127),Z1196,Z1196⟩⟩,⟨⟨Z187,Z1635,Z3881,Z187⟩,⟨(R (R Z615 u92 92) u108 108),Z2043,Z4010,(R (R Z615 u92 92) u108 108)⟩,⟨Z920,Z2402,(R (R Z4132 u107 107) u127 127),Z920⟩,⟨Z1224,(R u57 Z2949 57),Z1224,Z1224⟩⟩,⟨⟨Z335,(R u114 Z1754 114),Z3922,Z335⟩,⟨Z700,(R (R (R Z2164 u105 105) u108 108) u122 122),Z4038,Z700⟩,⟨(R u28 Z997 28),(R u114 Z2586 114),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u28 Z1405 28),(R (R Z3233 u59 59) u64 64),(R u28 Z1405 28),(R u28 Z1405 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u28 Z1410 28),Z3305,(R u65 Z19 65)⟩,⟨Z379,Z1782,Z3929,Z379⟩,⟨Z724,(R u44 Z2225 44),(R Z4047 u124 124),Z724⟩,⟨(R Z1037 u92 92),(R (R u114 (R Z2592 u113 113) 114) u122 122),(R Z1037 u92 92),(R Z1037 u92 92)⟩⟩,⟨⟨(R u65 Z68 65),Z1529,Z3614,(R u65 Z68 65)⟩,⟨Z492,(R u37 (R Z1888 u5 5) 37),Z3952,Z492⟩,⟨Z787,(R u101 Z2304 101),Z4086,Z787⟩,⟨(R u85 Z1107 85),Z2767,(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z175,Z1569,Z3827,Z175⟩,⟨Z543,(R u101 Z1985 101),Z3990,Z543⟩,⟨Z819,Z2369,Z4120,Z819⟩,⟨Z1213,(R Z2884 u64 64),Z1213,Z1213⟩⟩,⟨⟨Z262,(R Z1654 u92 92),Z3896,Z262⟩,⟨Z621,Z2049,Z4021,Z621⟩,⟨Z926,(R Z2459 u64 64),(R Z4156 u124 124),Z926⟩,⟨Z1288,Z3158,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u28 Z1414 28),Z3394,(R u65 Z25 65)⟩,⟨Z403,(R (R Z1817 u107 107) u115 115),Z3935,Z403⟩,⟨Z749,(R u44 Z2229 44),(R Z4069 u107 107),Z749⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2647,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z115 65),Z1537,Z3658,(R u65 Z115 65)⟩,⟨Z498,(R u101 Z1894 101),Z3966,Z498⟩,⟨Z793,Z2339,(R Z4098 u124 124),Z793⟩,⟨(R u85 Z1157 85),Z2803,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z180,(R u91 Z1585 91),Z3854,Z180⟩,⟨(R u91 Z555 91),(R u101 Z1998 101),Z3995,(R u91 Z555 91)⟩,⟨Z823,Z2373,(R Z4124 u107 107),Z823⟩,⟨Z1217,Z2909,Z1217,Z1217⟩⟩,⟨⟨(R Z298 u69 69),(R u101 (R u65 Z1692 65) 101),Z3907,(R Z298 u69 69)⟩,⟨Z648,Z2055,Z4025,Z648⟩,⟨Z930,Z2476,(R (R Z4166 u124 124) u127 127),Z930⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z3204,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1487 85),Z3464,(R u65 Z32 65)⟩,⟨(R u65 Z443 65),Z1854,(R Z3939 u127 127),(R u65 Z443 65)⟩,⟨Z773,(R u44 Z2233 44),Z4075,Z773⟩,⟨(R u85 Z1069 85),Z2657,(R u85 Z1069 85),(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1541,Z3721,(R u65 Z126 65)⟩,⟨Z502,(R u101 (R Z1904 u69 69) 101),Z3972,Z502⟩,⟨Z805,Z2349,Z4108,Z805⟩,⟨Z1180,Z2823,Z1180,Z1180⟩⟩,⟨⟨Z184,Z1606,Z3875,Z184⟩,⟨Z593,Z2030,Z3999,Z593⟩,⟨(R u85 (R u65 Z868 65) 85),Z2388,(R Z4129 u107 107),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1221,(R u57 Z2925 57),Z1221,Z1221⟩⟩,⟨⟨Z331,Z1751,Z3919,Z331⟩,⟨(R Z669 u69 69),Z2061,(R Z4033 u127 127),(R Z669 u69 69)⟩,⟨(R Z985 u115 115),(R Z2486 u108 108),(R Z985 u115 115),(R Z985 u115 115)⟩,⟨(R u123 (R u91 Z1386 91) 123),(R (R Z3209 u122 122) u125 125),(R u123 (R u91 Z1386 91) 123),(R u123 (R u91 Z1386 91) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1513,Z3568,(R u65 Z63 65)⟩,⟨Z486,(R Z1866 u108 108),Z3948,Z486⟩,⟨Z780,(R u44 Z2239 44),Z4080,Z780⟩,⟨(R u85 Z1103 85),Z2692,(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨Z139,Z1550,Z3763,Z139⟩,⟨Z507,(R u101 Z1936 101),Z3983,Z507⟩,⟨Z812,Z2361,(R Z4113 u127 127),Z812⟩,⟨Z1199,(R (R Z2858 u115 115) u127 127),Z1199,Z1199⟩⟩,⟨⟨Z188,Z1636,Z3882,Z188⟩,⟨(R (R Z616 u92 92) u108 108),Z2044,(R Z4011 u124 124),(R (R Z616 u92 92) u108 108)⟩,⟨(R u114 Z922 114),Z2412,Z4136,(R u114 Z922 114)⟩,⟨Z1226,(R u57 Z2952 57),Z1226,Z1226⟩⟩,⟨⟨Z344,(R u114 Z1755 114),Z3923,Z344⟩,⟨Z702,(R (R (R Z2166 u105 105) u108 108) u122 122),Z4039,Z702⟩,⟨(R u28 Z1000 28),(R (R u114 (R Z2588 u113 113) 114) u122 122),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u28 Z1406 28),(R (R Z3234 u59 59) u64 64),(R u28 Z1406 28),(R u28 Z1406 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u28 Z1411 28),Z3306,(R u65 Z21 65)⟩,⟨Z399,Z1798,(R Z3930 u107 107),Z399⟩,⟨Z735,(R u44 Z2226 44),Z4066,Z735⟩,⟨(R Z1039 u92 92),(R Z2615 u59 59),(R Z1039 u92 92),(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z69 65),Z1530,Z3619,(R u65 Z69 65)⟩,⟨Z495,(R u101 Z1889 101),(R Z3958 u124 124),Z495⟩,⟨Z789,(R (R Z2325 u105 105) u125 125),Z4094,Z789⟩,⟨(R u85 Z1109 85),Z2768,(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨Z176,Z1573,Z3829,Z176⟩,⟨(R u91 Z544 91),(R u101 Z1986 101),Z3992,(R u91 Z544 91)⟩,⟨Z820,Z2370,(R Z4121 u124 124),Z820⟩,⟨Z1214,(R Z2885 u64 64),Z1214,Z1214⟩⟩,⟨⟨Z284,(R Z1655 u92 92),Z3897,Z284⟩,⟨Z622,Z2051,Z4022,Z622⟩,⟨(R u114 Z927 114),Z2464,(R Z4157 u124 124),(R u114 Z927 114)⟩,⟨Z1313,(R Z3180 u64 64),Z1313,Z1313⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1470,Z3399,(R u65 Z26 65)⟩,⟨Z404,Z1818,Z3936,Z404⟩,⟨Z751,(R u44 Z2230 44),Z4070,Z751⟩,⟨(R u85 Z1060 85),Z2652,(R u85 Z1060 85),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1538,Z3668,(R u65 Z116 65)⟩,⟨Z499,(R u101 Z1895 101),Z3968,Z499⟩,⟨Z794,Z2345,Z4103,Z794⟩,⟨(R u85 Z1166 85),Z2806,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z181,(R u91 Z1591 91),Z3861,Z181⟩,⟨(R Z560 u107 107),(R u101 Z1999 101),Z3996,(R Z560 u107 107)⟩,⟨Z827,Z2374,(R (R Z4126 u107 107) u115 115),Z827⟩,⟨Z1218,Z2910,Z1218,Z1218⟩⟩,⟨⟨Z305,(R u101 (R u65 Z1698 65) 101),(R Z3908 u107 107),Z305⟩,⟨Z654,Z2056,Z4029,Z654⟩,⟨(R u91 Z967 91),Z2477,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z3205 u122 122) u125 125),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1496 u89 89) u125 125),Z3467,(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z455 u89 89) u105 105),Z1860,Z3940,(R (R Z455 u89 89) u105 105)⟩,⟨Z775,(R u44 Z2235 44),(R Z4076 u124 124),Z775⟩,⟨(R u85 Z1073 85),(R u114 Z2685 114),(R u85 Z1073 85),(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1542,Z3756,(R u65 Z127 65)⟩,⟨Z504,(R u101 Z1932 101),(R Z3978 u124 124),Z504⟩,⟨Z808,Z2356,Z4110,Z808⟩,⟨Z1182,Z2824,Z1182,Z1182⟩⟩,⟨⟨Z185,(R Z1630 u64 64),Z3879,Z185⟩,⟨(R Z612 u92 92),Z2031,Z4000,(R Z612 u92 92)⟩,⟨Z894,Z2389,(R (R Z4130 u107 107) u124 124),Z894⟩,⟨Z1222,(R u57 Z2927 57),Z1222,Z1222⟩⟩,⟨⟨Z332,(R u114 Z1752 114),Z3920,Z332⟩,⟨Z694,(R u57 Z2067 57),Z4035,Z694⟩,⟨Z989,(R Z2487 u108 108),Z989,Z989⟩,⟨(R u123 (R u91 Z1387 91) 123),(R Z3210 u122 122),(R u123 (R u91 Z1387 91) 123),(R u123 (R u91 Z1387 91) 123)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1516,Z3569,(R u65 Z64 65)⟩,⟨Z488,(R Z1868 u108 108),Z3949,Z488⟩,⟨Z781,(R u44 Z2240 44),Z4082,Z781⟩,⟨(R u85 Z1104 85),(R u101 (R u85 Z2736 85) 101),(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨Z141,Z1551,Z3784,Z141⟩,⟨Z510,(R u101 Z1938 101),Z3984,Z510⟩,⟨Z813,Z2362,(R Z4114 u107 107),Z813⟩,⟨Z1200,Z2859,Z1200,Z1200⟩⟩,⟨⟨Z189,Z1640,Z3883,Z189⟩,⟨(R (R Z617 u92 92) u108 108),Z2045,(R Z4012 u124 124),(R (R Z617 u92 92) u108 108)⟩,⟨Z923,Z2417,Z4137,Z923⟩,⟨Z1231,(R u57 Z2953 57),Z1231,Z1231⟩⟩,⟨⟨(R Z348 u69 69),(R u114 Z1758 114),Z3925,(R Z348 u69 69)⟩,⟨Z715,(R (R (R Z2167 u105 105) u108 108) u122 122),(R Z4040 u107 107),Z715⟩,⟨(R u28 Z1003 28),(R (R u114 (R Z2589 u113 113) 114) u122 122),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u28 Z1407 28),(R (R Z3236 u59 59) u64 64),(R u28 Z1407 28),(R u28 Z1407 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u28 Z1412 28),Z3310,(R u65 Z22 65)⟩,⟨Z400,(R (R Z1812 u107 107) u115 115),Z3931,Z400⟩,⟨Z747,(R u44 Z2227 44),Z4067,Z747⟩,⟨(R Z1040 u92 92),(R Z2616 u59 59),(R Z1040 u92 92),(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z70 65),Z1532,Z3620,(R u65 Z70 65)⟩,⟨Z496,(R u101 Z1890 101),Z3962,Z496⟩,⟨Z791,Z2329,Z4096,Z791⟩,⟨(R u85 Z1111 85),(R u114 Z2790 114),(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨Z177,(R u91 Z1580 91),Z3830,Z177⟩,⟨(R u91 Z546 91),(R u101 Z1995 101),Z3993,(R u91 Z546 91)⟩,⟨Z821,Z2371,Z4122,Z821⟩,⟨Z1215,Z2906,Z1215,Z1215⟩⟩,⟨⟨Z287,(R Z1657 u92 92),Z3903,Z287⟩,⟨Z645,Z2052,Z4023,Z645⟩,⟨(R u114 Z928 114),Z2465,(R Z4162 u124 124),(R u114 Z928 114)⟩,⟨Z1331,(R Z3181 u64 64),Z1331,Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1475 85),Z3458,(R u65 Z27 65)⟩,⟨(R u65 Z434 65),Z1841,(R Z3937 u124 124),(R u65 Z434 65)⟩,⟨Z771,(R u44 Z2231 44),(R Z4072 u115 115),Z771⟩,⟨(R u85 Z1062 85),Z2653,(R u85 Z1062 85),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1539,Z3716,(R u65 Z117 65)⟩,⟨Z500,(R u101 Z1898 101),Z3969,Z500⟩,⟨Z796,Z2346,(R Z4104 u107 107),Z796⟩,⟨(R u85 Z1167 85),Z2811,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨Z182,(R u91 Z1596 91),Z3873,Z182⟩,⟨Z565,Z2009,(R Z3997 u107 107),Z565⟩,⟨Z830,Z2379,(R Z4127 u107 107),Z830⟩,⟨Z1219,Z2911,Z1219,Z1219⟩⟩,⟨⟨Z308,Z1712,Z3909,Z308⟩,⟨(R Z665 u69 69),Z2057,(R Z4031 u124 124),(R Z665 u69 69)⟩,⟨(R u91 Z970 91),(R Z2483 u108 108),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z3206 u122 122) u125 125),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z1500,Z3521,Z35⟩,⟨Z459,Z1863,Z3942,Z459⟩,⟨Z777,(R u44 Z2236 44),(R Z4078 u127 127),Z777⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u114 Z2686 114),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1543,Z3759,(R u65 Z129 65)⟩,⟨Z505,(R u101 Z1933 101),Z3981,Z505⟩,⟨Z809,Z2358,(R Z4111 u124 124),Z809⟩,⟨Z1190,Z2842,Z1190,Z1190⟩⟩,⟨⟨Z186,Z1634,Z3880,Z186⟩,⟨(R (R Z614 u92 92) u108 108),Z2042,Z4008,(R (R Z614 u92 92) u108 108)⟩,⟨Z897,Z2401,(R Z4131 u107 107),Z897⟩,⟨Z1223,(R u57 Z2947 57),Z1223,Z1223⟩⟩,⟨⟨Z334,Z1753,Z3921,Z334⟩,⟨Z697,Z2117,Z4037,Z697⟩,⟨(R u28 Z994 28),(R u114 Z2580 114),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R Z3232 u59 59) u64 64),(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1519,Z3591,(R u65 Z65 65)⟩,⟨Z489,(R Z1869 u108 108),Z3950,Z489⟩,⟨Z783,(R u44 Z2243 44),(R Z4083 u107 107),Z783⟩,⟨(R u85 Z1105 85),(R u101 (R u85 Z2742 85) 101),(R u85 Z1105 85),(R u85 Z1105 85)⟩⟩,⟨⟨Z172,Z1553,Z3791,Z172⟩,⟨Z512,(R u101 Z1939 101),Z3987,Z512⟩,⟨Z816,Z2366,Z4115,Z816⟩,⟨Z1201,(R Z2881 u64 64),Z1201,Z1201⟩⟩,⟨⟨Z190,Z1646,Z3884,Z190⟩,⟨Z618,Z2046,Z4017,Z618⟩,⟨(R u114 Z924 114),(R (R Z2434 u107 107) u127 127),(R Z4138 u124 124),(R u114 Z924 114)⟩,⟨Z1232,(R u57 Z2956 57),Z1232,Z1232⟩⟩,⟨⟨(R Z349 u69 69),Z1765,Z3927,(R Z349 u69 69)⟩,⟨Z716,(R Z2196 u59 59),Z4041,Z716⟩,⟨Z1027,(R u114 (R Z2590 u113 113) 114),Z1027,Z1027⟩,⟨(R u28 Z1408 28),(R Z3237 u59 59),(R u28 Z1408 28),(R u28 Z1408 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2611939 ok2611939)
