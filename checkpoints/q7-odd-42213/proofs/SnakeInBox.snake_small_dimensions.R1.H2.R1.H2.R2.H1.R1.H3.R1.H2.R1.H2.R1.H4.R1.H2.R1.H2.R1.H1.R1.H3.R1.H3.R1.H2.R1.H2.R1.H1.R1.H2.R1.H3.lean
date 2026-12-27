import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2614025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 126458870415456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 128107132035271) (lf 15638257833)) (node (node (lf 9887797121271134789636) (lf 123154966773776) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12819226767) (lf 1008921229322190992) (lf 9224480056518695862450)) (node (node (lf 47832446984211) (lf 12080930868) (lf 47832446984211) (lf 47832446984211)) (lf 16711590041) (lf 119311441764505) (lf 2089087)) (node (node (lf 8191075032088930599054) (lf 126456051843126) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 4362592289) (lf 140202833862875) (lf 3522847))) (node (node (node (lf 2483200005) (lf 3342687) (lf 2483200005) (lf 2483200005)) (node (lf 10920940892388331929636) (lf 16912449643) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1695949) (lf 1941613)) (node (node (lf 7674638247921714299016) (lf 116558433779736) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691421747) (lf 12544182333624451366932) (lf 16443416757)) (node (node (lf 100615985488007) (lf 15435874339) (lf 100615985488007) (lf 100615985488007)) (lf 12550824091) (lf 9150593986187843240136) (lf 8523817025)) (node (node (lf 53330676293661) (lf 16643981376) (lf 53330676293661) (lf 53330676293661)) (lf 46734412128261) (lf 1843297) (lf 3522857))) (node (node (node (lf 4764917767) (lf 3457393) (lf 4764917767) (lf 4764917767)) (lf 1925293) (lf 1941709) (lf 140203773255855)) (node (node (lf 15944596496389) (lf 10469507100) (lf 15944596496389) (lf 15944596496389)) (lf 11363716799950764785700) (lf 103367511432038939215052822) (lf 17114783959)) (node (node (lf 10268893321) (lf 11274838056) (lf 10268893321) (lf 10268893321)) (lf 103916399665309) (lf 15101288661) (lf 3187075)) (node (node (lf 123705863905425) (lf 1597552) (lf 123705863905425) (lf 123705863905425)) (lf 47833655336967) (lf 1099008066618687652) (lf 3408183))) (node (node (node (lf 40133852209157) (lf 3342715) (lf 40133852209157) (lf 40133852209157)) (lf 11611185293) (lf 14966972559) (lf 811059)) (node (node (lf 117110136316053) (lf 98966650126366) (lf 117110136316053) (lf 117110136316053)) (lf 93696104730988573316399126) (lf 66526963769431) (lf 8255135803)) (node (node (lf 981886983818403986) (lf 116560312827956) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638576148511) (lf 1008926177527169180) (lf 3244303)) (node (node (lf 11611218085) (lf 117661971955796) (lf 11611218085) (lf 11611218085)) (lf 8486430125394151096454) (lf 9076843046387410583718) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 127004935774343) (lf 136354475212896) (lf 127004935774343) (lf 127004935774343)) (lf 8560226109437932765320) (lf 16712016073)) (node (node (lf 9961593105864873598982) (lf 139647641436176) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 26941189333009) (lf 5704933395) (lf 8389566549)) (node (node (lf 84022336846697872777953286) (lf 1335360) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136351657033880) (lf 136903762043081) (lf 140204578824383)) (node (node (lf 8191210140077751713934) (lf 138550679928886) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 11806208975238779502624) (lf 123710025162911) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3228003) (lf 11074084997) (lf 11074084997)) (node (lf 11342766245) (lf 16643981424) (lf 11342766245) (lf 11342766245)) (lf 1794255) (lf 15906480301)) (node (node (lf 3422724115) (lf 10201423896) (lf 3422724115) (lf 3422724115)) (lf 3691405331) (lf 12544308436063486509076) (lf 8121147447)) (node (node (lf 7896026202252887867526) (lf 1925283) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 35738222026805) (lf 9150593986187843141784) (lf 8389599345)) (node (node (lf 53330676293649) (lf 13423370312) (lf 53330676293649) (lf 53330676293649)) (lf 13758963909) (lf 15101321377) (lf 3260715))) (node (node (node (lf 13355786375) (lf 3506547) (lf 13355786375) (lf 13355786375)) (lf 1532067) (lf 6376005711) (lf 7584211025)) (node (node (lf 46730922074117) (lf 116558702215196) (lf 46730922074117) (lf 46730922074117)) (lf 12148170917) (lf 9076798002144061571270) (lf 16577650871)) (node (node (lf 14563942553) (lf 117659019165736) (lf 14563942553) (lf 14563942553)) (lf 139100905971885) (lf 14698586269) (lf 3260675)) (node (node (lf 319523) (lf 16913031292) (lf 319523) (lf 319523)) (lf 98531217785703672605851654) (lf 108203214782563847118798918) (lf 3359035))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 53331750363153) (lf 2056437)) (node (node (lf 6641530511650192507012) (lf 109961766567966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819292311) (lf 66526426882073) (lf 16980598971)) (node (node (lf 10478020867438799962124) (lf 12080472116) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 69823216672799) (lf 53332690034775) (lf 3211543)) (node (node (lf 12148121765) (lf 14227996756) (lf 12148121765) (lf 12148121765)) (lf 40136939708425) (lf 66528037642343) (lf 3227975)))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 15435956326) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 647245) (lf 1117020816129196200)) (node (node (lf 96217938911367) (lf 10939990040) (lf 96217938911367) (lf 96217938911367)) (lf 62125695672361) (lf 14698586323) (lf 2040053)) (node (node (lf 100615985504407) (lf 13422362659) (lf 100615985504407) (lf 100615985504407)) (lf 4094124083) (lf 123709622493337) (lf 1148555359906676926)) (node (node (lf 35736342749209) (lf 13422362688) (lf 35736342749209) (lf 35736342749209)) (lf 680003) (lf 140202699612375) (lf 3326245))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (node (lf 483373) (lf 139654620758136) (lf 483373) (lf 483373)) (lf 5436448837) (lf 62129856897103)) (node (node (lf 14161207443) (lf 138548666662936) (lf 14161207443) (lf 14161207443)) (lf 12148170899) (lf 1761367) (lf 7986798679)) (node (node (lf 10330320810210796666888) (lf 16644333688) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35738221977645) (lf 6376087579) (lf 8389533761)) (node (node (lf 88521357631633) (lf 14362894422) (lf 88521357631633) (lf 88521357631633)) (lf 14295867589) (lf 13060772241828601151522) (lf 3277107))) (node (node (node (lf 13355901063) (lf 3408249) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 14027448519) (lf 958547)) (node (node (lf 46732801122309) (lf 10469859356) (lf 46732801122309) (lf 46732801122309)) (lf 1499191) (lf 9076798002144061472918) (lf 16712114409)) (node (node (lf 50029859676187) (lf 136350717116456) (lf 50029859676187) (lf 50029859676187)) (lf 1135011022429913244) (lf 15101239453) (lf 3416479)) (node (node (lf 1368227) (lf 117661166649416) (lf 1368227) (lf 1368227)) (lf 127008023060679) (lf 108203214782563297027211302) (lf 3350935))) (node (node (node (lf 110511187370119) (lf 83572547584016) (lf 110511187370119) (lf 110511187370119)) (lf 4228243471) (lf 114912858284177) (lf 2023651)) (node (node (lf 30238247673875) (lf 126454441230366) (lf 30238247673875) (lf 30238247673875)) (lf 12282405033) (lf 66526426865737) (lf 9372081034554964132026)) (node (node (lf 52231030448159) (lf 139650057355316) (lf 52231030448159) (lf 52231030448159)) (lf 140200551866527) (lf 53332690001951) (lf 3473689)) (node (node (lf 1368103) (lf 123159664394326) (lf 1368103) (lf 1368103)) (lf 99135754491495030974873608) (lf 66527500754985) (lf 3408201)))) (node (node (node (node (lf 873787397950718084) (lf 3211615) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 22542605918217) (lf 917611) (lf 22542605918217) (lf 22542605918217)) (lf 745551) (lf 1007723)) (node (node (lf 82209907429036952849072140) (lf 10201071640) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62126769446929) (lf 14698569875) (lf 16980549845)) (node (node (lf 118209782161559) (lf 14362001443) (lf 118209782161559) (lf 118209782161559)) (lf 94905178124558541550665754) (lf 136904298930377) (lf 8523849841)) (node (node (lf 18143888220177) (lf 15435874368) (lf 18143888220177) (lf 18143888220177)) (lf 1728707) (lf 140202699579551) (lf 3375401))) (node (node (node (lf 1543577607) (lf 3342701) (lf 1543577607) (lf 1543577607)) (lf 10994736881380318609442) (lf 1712333) (lf 110621361574202983892762670)) (node (node (lf 1220629) (lf 10940022812) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 103367511432038939215151174) (lf 16712130791)) (node (node (lf 10330573015638421454856) (lf 17046986878) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 33538661785629) (lf 2056411) (lf 8120967233)) (node (node (lf 123705863954577) (lf 15436636262) (lf 123705863954577) (lf 123705863954577)) (lf 1630279) (lf 1099008067021586628) (lf 3473717))) (node (node (node (lf 22541666164743) (lf 3539321) (lf 22541666164743) (lf 22541666164743)) (lf 7315234853) (lf 14966972615) (lf 974899)) (node (node (lf 117110136283283) (lf 139648446742556) (lf 117110136283283) (lf 117110136283283)) (lf 11437512784544503578662) (lf 48934106603593) (lf 8389615707)) (node (node (lf 87421711769747) (lf 12080119860) (lf 87421711769747) (lf 87421711769747)) (lf 35738356244535) (lf 16980287693) (lf 3383707)) (node (node (lf 29140078370853) (lf 13422690376) (lf 29140078370853) (lf 29140078370853)) (lf 118211393151111) (lf 131407143297191) (lf 3506497))) (node (node (node (lf 110512261177481) (lf 9664200720) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 123709085556881) (lf 2056403)) (node (node (lf 47830836387863) (lf 139648580960286) (lf 47830836387863) (lf 47830836387863)) (lf 16711606441) (lf 66526426767385) (lf 16980599021)) (node (node (lf 86441664369572614550798358) (lf 109963377180726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 860289795624386718) (lf 52232641437727) (lf 3277083)) (node (node (lf 56628540153895) (lf 14362214486) (lf 56628540153895) (lf 56628540153895)) (lf 114912455614661) (lf 62129453998121) (lf 3162443))))) (node (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (node (lf 88859811120685952352403462) (lf 15033262176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 119310502125705) (lf 136904835915977)) (node (node (lf 86321394720901) (lf 9664593936) (lf 86321394720901) (lf 86321394720901)) (lf 16040583343) (lf 1728595) (lf 8389599349)) (node (node (lf 47830836371463) (lf 12214255651) (lf 47830836371463) (lf 47830836371463)) (lf 16711491737) (lf 123709622509769) (lf 69827243532351)) (node (node (lf 8191210140627843104918) (lf 12214689846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362575921) (lf 123710025195679) (lf 3178785))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (node (lf 10920940888539839889416) (lf 16913358972) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1679555) (lf 13429788191944845393964)) (node (node (lf 7674638256168252850316) (lf 117657945423896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3959857203) (lf 12544308436063486623764) (lf 2023543)) (node (node (lf 118208171532423) (lf 15436374118) (lf 118208171532423) (lf 118208171532423)) (lf 16845856923) (lf 8265118743802991411352) (lf 8523751521)) (node (node (lf 35736342700049) (lf 16912449600) (lf 35736342700049) (lf 35736342700049)) (lf 11953832472922519257092) (lf 12986944728738332016672) (lf 3162411))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (lf 1433763) (lf 15906480269) (lf 1076488969238724782)) (node (node (lf 29139004497941) (lf 10469531676) (lf 29139004497941) (lf 29139004497941)) (lf 11363716799950764785684) (lf 122610110882003) (lf 17114783927)) (node (node (lf 14563877015) (lf 13087604776) (lf 14563877015) (lf 14563877015)) (lf 139100906021045) (lf 16980386011) (lf 3195139)) (node (node (lf 725166411895472272) (lf 16643981379) (lf 725166411895472272) (lf 725166411895472272)) (lf 56629748359175) (lf 1099008067021340836) (lf 3473719))) (node (node (node (lf 22541666230281) (lf 3375485) (lf 22541666230281) (lf 22541666230281)) (lf 15906218149) (lf 16040714383) (lf 679987)) (node (node (lf 99516339626117) (lf 100066161770526) (lf 99516339626117) (lf 99516339626117)) (lf 12819292339) (lf 53332287348761) (lf 114248139091603012690067514)) (node (node (lf 1286173) (lf 117659824472116) (lf 1286173) (lf 1286173)) (lf 69823216705591) (lf 1135030266031079580) (lf 3490065)) (node (node (lf 12148088997) (lf 123159530176596) (lf 12148088997) (lf 12148088997)) (lf 8486466157489704943750) (lf 9076870068535266164902) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 138553498501216) (lf 127005875364007) (lf 127005875364007)) (lf 8560262138234951729288) (lf 16712016041)) (node (node (lf 113809185431687) (lf 85772107743256) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688745) (lf 6107619411) (lf 8389566517)) (node (node (lf 87421443301523) (lf 1597475) (lf 87421443301523) (lf 87421443301523)) (lf 136351522816152) (lf 119311441666201) (lf 1148555360443678942)) (node (node (lf 1318945) (lf 139650191573046) (lf 1318945) (lf 1318945)) (lf 1597507) (lf 140202833862863) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 11879653543) (lf 16912449648) (lf 11879653543) (lf 11879653543)) (lf 1925327) (lf 1135037413930401964)) (node (node (lf 5570224147) (lf 15771828248) (lf 5570224147) (lf 5570224147)) (lf 92484965266054652776169490) (lf 117112149942421) (lf 8523800679)) (node (node (lf 1253401) (lf 917539) (lf 1253401) (lf 1253401)) (lf 35738222026781) (lf 1794139) (lf 8389599329)) (node (node (lf 87046201075363972919820312) (lf 14227767363) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 14295834821) (lf 15101272225) (lf 3309867))) (node (node (node (lf 11208351879) (lf 3539315) (lf 11208351879) (lf 11208351879)) (lf 1925307) (lf 6375989319) (lf 111225344864161882050265136)) (node (node (lf 46732801155093) (lf 117658213859356) (lf 46732801155093) (lf 46732801155093)) (lf 12685058213) (lf 8191327264458147414166) (lf 2039929)) (node (node (lf 14563877001) (lf 123156577386536) (lf 14563877001) (lf 14563877001)) (lf 139100905971869) (lf 16980336797) (lf 3293443)) (node (node (lf 417827) (lf 17046683715) (lf 417827) (lf 417827)) (lf 118211393167559) (lf 108203214782563847118798886) (lf 3178813))) (node (node (node (lf 79791760533807327459983364) (lf 3506559) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228243495) (lf 62127843385361) (lf 2007267)) (node (node (lf 7822122132367603810436) (lf 116558836432926) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282290327) (lf 53332287332425) (lf 17114816731)) (node (node (lf 10478020867438799912972) (lf 12080513076) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 96114251527134608856825886) (lf 53332690034719) (lf 3375385)) (node (node (lf 11611185285) (lf 136353669906516) (lf 11611185285) (lf 11611185285)) (lf 57729259970569) (lf 62129454243913) (lf 3260743)))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 136354877866086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 745549) (lf 893035)) (node (node (lf 113810124955783) (lf 92369177608216) (lf 113810124955783) (lf 113810124955783)) (lf 35737416572945) (lf 14295916691) (lf 16712114389)) (node (node (lf 118208171548823) (lf 13423108168) (lf 118208171548823) (lf 118208171548823)) (lf 8254890043) (lf 136903762026697) (lf 1148553160883421374)) (node (node (lf 53328528793625) (lf 14227767360) (lf 53328528793625) (lf 53328528793625)) (lf 811075) (lf 140202699612319) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3457383) (lf 13221666949) (lf 13221666949)) (node (lf 876589) (lf 139654889193596) (lf 876589) (lf 876589)) (lf 7315497029) (lf 62129856897071)) (node (node (lf 12013756563) (lf 139648178307096) (lf 12013756563) (lf 12013756563)) (lf 12550856883) (lf 48934106488855) (lf 7986798647)) (node (node (lf 84628054144109948558278664) (lf 16912449571) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 35738221977629) (lf 8255135771) (lf 8389402689)) (node (node (lf 123705863954589) (lf 15033172035) (lf 123705863954589) (lf 123705863954589)) (lf 13758931077) (lf 1892579) (lf 3375413))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 14966989007) (lf 958515)) (node (node (lf 83417800140907063963435012) (lf 10469900316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 30239992635415) (lf 9076798001593970114710) (lf 1121531563521933528)) (node (node (lf 10404368998033204142098) (lf 138549740404776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1135011022429847708) (lf 16980385997) (lf 3482023)) (node (node (lf 1466531) (lf 123158724870216) (lf 1466531) (lf 1466531)) (lf 118210990497927) (lf 131407277777095) (lf 3375425))) (node (node (node (lf 84122371432581) (lf 85771570872336) (lf 84122371432581) (lf 84122371432581)) (lf 7449600047) (lf 123709085573265) (lf 2023635)) (node (node (lf 47830433718291) (lf 10604118046) (lf 47830433718291) (lf 47830433718291)) (lf 12282405017) (lf 48933972287513) (lf 2072701)) (node (node (lf 34636696870935) (lf 12214337590) (lf 34636696870935) (lf 34636696870935)) (lf 140200551833775) (lf 69825364451415) (lf 3490073)) (node (node (lf 30239724216359) (lf 126458199326806) (lf 30239724216359) (lf 30239724216359)) (lf 99135754527523827993837576) (lf 57731273269289) (lf 3457353)))) (node (node (node (node (lf 1409359877) (lf 3244383) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 1925232) (lf 26940786663433) (lf 26940786663433)) (lf 745539) (lf 1941739)) (node (node (lf 82209907429036952849072136) (lf 10201096216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318390276241) (lf 8043744303020015894674) (lf 16980549813)) (node (node (lf 100615985488019) (lf 14362632278) (lf 100615985488019) (lf 100615985488019)) (lf 12819341499) (lf 123709622395033) (lf 8523849825)) (node (node (lf 35736342732825) (lf 876608) (lf 35736342732825) (lf 35736342732825)) (lf 1613893) (lf 140202699514015) (lf 3408169))) (node (node (node (lf 2617319431) (lf 3211631) (lf 2617319431) (lf 2617319431)) (lf 1433773) (lf 15906513101) (lf 140203773452495)) (node (node (lf 46730922074131) (lf 92369446043676) (lf 46730922074131) (lf 46730922074131)) (lf 29140480991253) (lf 103366625961301253300994070) (lf 16712130775)) (node (node (lf 10330573015638421438472) (lf 98967321215016) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 68723570810925) (lf 1794203) (lf 7584096321)) (node (node (lf 88521223381137) (lf 1925187) (lf 88521223381137) (lf 88521223381137)) (lf 47834058006599) (lf 1099008067021586596) (lf 3506485))) (node (node (node (lf 40133852209159) (lf 3187075) (lf 40133852209159) (lf 40133852209159)) (lf 4094009357) (lf 16040714439) (lf 1007715)) (node (node (lf 117108525703317) (lf 10603487262) (lf 117108525703317) (lf 117108525703317)) (lf 11437512784544503578646) (lf 66526426882133) (lf 8389615675)) (node (node (lf 102815008792731) (lf 12080144436) (lf 102815008792731) (lf 102815008792731)) (lf 35738356211759) (lf 14295867549) (lf 3178761)) (node (node (lf 29139809902597) (lf 136352864600136) (lf 29139809902597) (lf 29139809902597)) (lf 127007486173319) (lf 9076870068535266394310) (lf 3522881))) (node (node (node (lf 110512261243017) (lf 9664225296) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 123709085524113) (lf 2056371)) (node (node (lf 30238247673863) (lf 11274616867) (lf 30238247673863) (lf 30238247673863)) (lf 16711606425) (lf 123709622509781) (lf 139105067180221)) (node (node (lf 86441664369572614550765582) (lf 116560447045686) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1144019321196298414) (lf 69825364418591) (lf 3391773)) (node (node (lf 56627600613383) (lf 136353804124246) (lf 56627600613383) (lf 56627600613383)) (lf 119310502125765) (lf 66527500509225) (lf 3195211))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375445) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338443943) (lf 15772418144) (lf 127005338443943) (lf 127005338443943)) (lf 8560262142083443769540) (lf 136904835915945)) (node (node (lf 95118293082253) (lf 136349106503696) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 5839167571) (lf 8121131093)) (node (node (lf 47832447049751) (lf 12215148598) (lf 47832447049751) (lf 47832447049751)) (lf 100067639099544) (lf 136904298930391) (lf 69826438225983)) (node (node (lf 8191210140627843104910) (lf 12214730806) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4362575905) (lf 123710025162959) (lf 3211553))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 10920940892388331929608) (lf 17046683755) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1794253) (lf 16980484301)) (node (node (lf 7674638256168252850312) (lf 123155503644696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3557187603) (lf 102762974708232082422267924) (lf 8121147495)) (node (node (lf 118209782145159) (lf 1925155) (lf 118209782145159) (lf 118209782145159)) (lf 9224227824150620029082) (lf 9150593986187843240088) (lf 8523751489)) (node (node (lf 53328528744465) (lf 17046683712) (lf 53328528744465) (lf 53328528744465)) (lf 11953868503918561476612) (lf 15101321433) (lf 3195179))) (node (node (node (lf 10134560903) (lf 3359091) (lf 10134560903) (lf 10134560903)) (lf 1532079) (lf 1695823) (lf 1144045712696787118)) (node (node (lf 46731190542357) (lf 13087506460) (lf 46731190542357) (lf 46731190542357)) (lf 11363716796102272647188) (lf 122610110881991) (lf 16577781975)) (node (node (lf 10805780629) (lf 109962437656616) (lf 10805780629) (lf 10805780629)) (lf 139100906021021) (lf 15101288605) (lf 3227907)) (node (node (lf 1335331) (lf 16644595832) (lf 1335331) (lf 1335331)) (lf 56630687948871) (lf 1892455) (lf 3506487))) (node (node (node (lf 40133852274697) (lf 3391869) (lf 40133852274697) (lf 40133852274697)) (lf 15906349229) (lf 1712209) (lf 111830139851395718072385586)) (node (node (lf 117110136348821) (lf 10603724830) (lf 117110136348821) (lf 117110136348821)) (lf 12282388647) (lf 66526426882121) (lf 17114833147)) (node (node (lf 33537051025429) (lf 123157382692916) (lf 33537051025429) (lf 33537051025429)) (lf 34638307647519) (lf 1135026967093543068) (lf 3522833)) (node (node (lf 11342749829) (lf 126458065109076) (lf 11342749829) (lf 11342749829)) (lf 1646665) (lf 9076870067985174806694) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 127005338427527) (lf 139653010145376) (lf 127005338427527) (lf 127005338427527)) (lf 8560262142083443769480) (lf 15638012073)) (node (node (lf 96217938927759) (lf 86871619387416) (lf 96217938927759) (lf 96217938927759)) (lf 35737416605737) (lf 5839151123) (lf 7852433461)) (node (node (lf 118207768879251) (lf 1335363) (lf 118207768879251) (lf 118207768879251)) (lf 1531963) (lf 136903762043033) (lf 1148555360443678910)) (node (node (lf 18144022470681) (lf 548928) (lf 18144022470681) (lf 18144022470681)) (lf 565315) (lf 123710025097375) (lf 3260709))) (node (node (node (lf 11074117765) (lf 3342691) (lf 11074117765) (lf 11074117765)) (node (lf 11342766217) (lf 17046683760) (lf 11342766217) (lf 11342766217)) (lf 1794243) (lf 1957999)) (node (node (lf 10134659219) (lf 10201464856) (lf 10134659219) (lf 10134659219)) (lf 12282405043) (lf 14564368581) (lf 8523800663)) (node (node (lf 18143619768341) (lf 1335408) (lf 18143619768341) (lf 18143619768341)) (lf 68723570860085) (lf 6376087635) (lf 8389599297)) (node (node (lf 87046201075363972919787536) (lf 14228676692) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 117111478853765) (lf 1013431976446263456) (lf 3326251))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (lf 1053944579064430754) (lf 7449731143) (lf 974965)) (node (node (lf 46731190509573) (lf 123155772080156) (lf 46731190509573) (lf 46731190509573)) (lf 12148056213) (lf 9076798002144061571222) (lf 13872496543863466164312)) (node (node (lf 7969714099905612644488) (lf 126455112319016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100905906333) (lf 15101239501) (lf 3326211)) (node (node (lf 811043) (lf 17047249022) (lf 811043) (lf 811043)) (lf 127007486189767) (lf 108203214755541699262988326) (lf 3211583))) (node (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3154436111) (lf 101553901350691461298487312) (lf 2007251)) (node (node (lf 7822230220957683957892) (lf 117658348077086) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105015642742935) (lf 66526963769429) (lf 17114816699)) (node (node (lf 10805813397) (lf 136351522422836) (lf 10805813397) (lf 10805813397)) (lf 96114251522628260181950494) (lf 53332690001999) (lf 3408153)) (node (node (lf 12148056197) (lf 138552693194836) (lf 12148056197) (lf 12148056197)) (lf 99135754527527676485877828) (lf 62129454243881) (lf 3342663)))) (node (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 138553901154406) (lf 1384489) (lf 1384489)) (lf 876621) (lf 909419)) (node (node (lf 927837190414786694) (lf 98966247473176) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446953) (lf 14698602707) (lf 16712114357)) (node (node (lf 100615582834823) (lf 14227767331) (lf 100615582834823) (lf 100615582834823)) (lf 8254906427) (lf 119311307448473) (lf 9408965512754617893054)) (node (node (lf 53328528793617) (lf 14362001472) (lf 53328528793617) (lf 53328528793617)) (lf 1614019) (lf 140202699579599) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3506535) (lf 13221798021) (lf 13221798021)) (lf 483375) (lf 5167947789) (lf 110621361578709332567834702)) (node (node (lf 14161240211) (lf 86871887822876) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 65427317907527) (lf 7986667575)) (node (node (lf 10330573015638421454868) (lf 16912769148) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 68723839311925) (lf 1827035) (lf 8121098337)) (node (node (lf 88521357598865) (lf 15033983072) (lf 88521357598865) (lf 88521357598865)) (lf 14295801989) (lf 15906709701) (lf 3391797))) (node (node (node (lf 7305658333200028598407) (lf 3473785) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009381) (lf 16040730831) (lf 1007735)) (node (node (lf 117108257235091) (lf 136349911810076) (lf 117108257235091) (lf 117108257235091)) (lf 34638307581975) (lf 1777753) (lf 2056315)) (node (node (lf 10404369013426366930962) (lf 139649252048936) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1135011022027194524) (lf 15101173917) (lf 3514795)) (node (node (lf 1859747) (lf 126457259802696) (lf 1859747) (lf 1859747)) (lf 127007083520135) (lf 128108608413863) (lf 3408193))) (node (node (node (lf 110510650499205) (lf 9663963152) (lf 110510650499205) (lf 110510650499205)) (lf 91277957943850287122137102) (lf 123709085556937) (lf 2023603)) (node (node (lf 17044108140551) (lf 136350046027806) (lf 17044108140551) (lf 17044108140551)) (lf 16711606453) (lf 66526426865689) (lf 8389615677)) (node (node (lf 34636696838159) (lf 12214362166) (lf 34636696838159) (lf 34636696838159)) (lf 140200551833759) (lf 52232909938719) (lf 3522841)) (node (node (lf 56628003282983) (lf 14362173526) (lf 56628003282983) (lf 56628003282983)) (lf 99135754527527676485877768) (lf 66528037642313) (lf 3490121)))) (node (node (node (node (lf 2483101701) (lf 3277151) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 16643981419) (lf 57727112224777) (lf 57727112224777)) (lf 876635) (lf 1958123)) (node (node (lf 82209907429036952849055752) (lf 13087473688) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318457409704) (lf 1744981) (lf 2007253)) (node (node (lf 118208171532435) (lf 15033172003) (lf 118208171532435) (lf 118208171532435)) (lf 12819325107) (lf 136904298930329) (lf 8523849793)) (node (node (lf 53328528777241) (lf 1925184) (lf 53328528777241) (lf 53328528777241)) (lf 46734412161093) (lf 9371954918371161194702) (lf 3457321))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (lf 1417379) (lf 1679557) (lf 140203773452463)) (node (node (lf 46731190509587) (lf 98966515908636) (lf 46731190509587) (lf 46731190509587)) (lf 33538661720085) (lf 103367511432038939215151126) (lf 16712130743)) (node (node (lf 10268893333) (lf 100066832859176) (lf 10268893333) (lf 10268893333)) (lf 68723570810909) (lf 14967070875) (lf 14167666970339222224960)) (node (node (lf 123705863938201) (lf 1597547) (lf 123705863938201) (lf 123705863938201)) (lf 56630151028807) (lf 1062977070576468132) (lf 3522869))) (node (node (node (lf 40134925950983) (lf 3219847) (lf 40134925950983) (lf 40134925950983)) (lf 11879686309) (lf 13893165199) (lf 1007667)) (node (node (lf 99516071190661) (lf 10940039198) (lf 99516071190661) (lf 99516071190661)) (lf 11437512780695877238806) (lf 48934106603545) (lf 8523833435)) (node (node (lf 120407194837147) (lf 13087703092) (lf 120407194837147) (lf 120407194837147)) (lf 35738356211743) (lf 16980287645) (lf 3244301)) (node (node (lf 10773096719422698307588) (lf 138551887888456) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 127008023044231) (lf 9076870068535266394278) (lf 3547567))) (node (node (node (lf 7379454313395251101828) (lf 109960827043856) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11745419407) (lf 1008921229322191048) (lf 1859795)) (node (node (lf 47830433718279) (lf 11275624488) (lf 47830433718279) (lf 47830433718279)) (lf 12148088985) (lf 119311441764553) (lf 16980484285)) (node (node (lf 105014166282391) (lf 117659958689846) (lf 105014166282391) (lf 105014166282391)) (lf 35738356260897) (lf 105785658228184424664121374) (lf 3490077)) (node (node (lf 56628540203047) (lf 138552827412566) (lf 56628540203047) (lf 56628540203047)) (lf 128106595147973) (lf 16712016103) (lf 3244363))))) (node (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 15033303136) (lf 127005875314855) (lf 127005875314855)) (lf 7969930299079227113608) (lf 128108608430249)) (node (node (lf 918828892453707908) (lf 138548129792016) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416622121) (lf 6107603027) (lf 8121131061)) (node (node (lf 47832446984199) (lf 524323) (lf 47832446984199) (lf 47832446984199)) (lf 1116992775226982552) (lf 123709622509721) (lf 115457101795695841518534718)) (node (node (lf 8191210140627843072142) (lf 136351656640566) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4362477601) (lf 140202833862871) (lf 3178789))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 10920940892388331913224) (lf 17047576702) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1695939) (lf 16980484269)) (node (node (lf 1543675923) (lf 126454038577176) (lf 1543675923) (lf 1543675923)) (lf 3959873587) (lf 12544308434414017740820) (lf 8121147479)) (node (node (lf 6715326495144419672198) (lf 1335403) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1548349) (lf 9150562459341049888920) (lf 8523620417)) (node (node (lf 53330676293657) (lf 13422362691) (lf 53330676293657) (lf 53330676293657)) (lf 117111747322053) (lf 15101321425) (lf 3244331))) (node (node (node (lf 11208302727) (lf 3391859) (lf 11208302727) (lf 11208302727)) (lf 1925295) (lf 5436465223) (lf 7584211053)) (node (node (lf 29138736029701) (lf 109961632350236) (lf 29138736029701) (lf 29138736029701)) (lf 11363716799950764670996) (lf 118211661586583) (lf 16577781943)) (node (node (lf 10805780617) (lf 116559507521576) (lf 10805780617) (lf 10805780617)) (lf 103915996946589) (lf 16980336853) (lf 3252619)) (node (node (lf 303139) (lf 16912449603) (lf 303139) (lf 303139)) (lf 56630687883271) (lf 57731273252903) (lf 3522871))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (lf 15906218125) (lf 62128917192777) (lf 2023669)) (node (node (lf 117110136283269) (lf 10603749406) (lf 117110136283269) (lf 117110136283269)) (lf 12819292327) (lf 48934106505241) (lf 16980599003)) (node (node (lf 10478020867438799962132) (lf 126455917625396) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 69823216672815) (lf 1826911) (lf 3178773)) (node (node (lf 99517413499013) (lf 15772319828) (lf 99517413499013) (lf 99517413499013)) (lf 44535120453701) (lf 1908841) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 127005875298439) (lf 15435915366) (lf 127005875298439) (lf 127005875298439)) (lf 8560262142083443753096) (lf 136904835670185)) (node (node (lf 113810124972175) (lf 10200834072) (lf 113810124972175) (lf 113810124972175)) (lf 26941055115281) (lf 14430150867) (lf 16980582645)) (node (node (lf 87421443301511) (lf 1597603) (lf 87421443301511) (lf 87421443301511)) (lf 4228358203) (lf 136904298930389) (lf 1148555360443547838)) (node (node (lf 35736342749213) (lf 1597504) (lf 35736342749213) (lf 35736342749213)) (lf 581699) (lf 140202833862815) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (node (lf 385069) (lf 138555109113976) (lf 385069) (lf 385069)) (lf 1053962173398220994) (lf 69826572574823)) (node (node (lf 14161191059) (lf 136349643374616) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 9002984002601856041108) (lf 8523800631)) (node (node (lf 13745439023113) (lf 16643981347) (lf 13745439023113) (lf 13745439023113)) (lf 68723570860061) (lf 8255168603) (lf 8389533793)) (node (node (lf 88521357631641) (lf 14362001475) (lf 88521357631641) (lf 88521357631641)) (lf 13490495621) (lf 1859683) (lf 3522863))) (node (node (node (lf 11208417415) (lf 3375481) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 7449862223) (lf 958563)) (node (node (lf 46732801187861) (lf 126454307012636) (lf 46732801187861) (lf 46732801187861)) (lf 9002857884217955877012) (lf 9076770979996205891734) (lf 16712130793)) (node (node (lf 32437673631771) (lf 11275206696) (lf 32437673631771) (lf 32437673631771)) (lf 851282596235411612) (lf 16980386005) (lf 3350935)) (node (node (lf 1351843) (lf 116561655005256) (lf 1351843) (lf 1351843)) (lf 113812943986823) (lf 108203214782563847118569510) (lf 3277119))) (node (node (node (lf 110510650499207) (lf 3342721) (lf 110510650499207) (lf 110510650499207)) (lf 7449468967) (lf 123709085573321) (lf 2056439)) (node (node (lf 1237015) (lf 123155906297886) (lf 1237015) (lf 1237015)) (lf 9076653868811560468630) (lf 53332287332377) (lf 16846119099)) (node (node (lf 12684894365) (lf 138550545711156) (lf 12684894365) (lf 12684894365)) (lf 140200551866551) (lf 69825498701911) (lf 3424537)) (node (node (lf 6641602578041397330052) (lf 139652204838996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 99135164195684672269221896) (lf 66527500755017) (lf 3375433)))) (node (node (node (node (lf 1597587) (lf 3539287) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 139653412798566) (lf 26940786663461) (lf 26940786663461)) (lf 647235) (lf 876643)) (node (node (lf 44531361898505) (lf 100065759117336) (lf 44531361898505) (lf 44531361898505)) (lf 62125695639569) (lf 14430134419) (lf 2072821)) (node (node (lf 118207768879239) (lf 14228414548) (lf 118207768879239) (lf 118207768879239)) (lf 8254873627) (lf 136903762026649) (lf 8523849849)) (node (node (lf 53330676293663) (lf 15033172032) (lf 53330676293663) (lf 53330676293663)) (lf 1630403) (lf 122609976598687) (lf 3260711))) (node (node (node (lf 1105927) (lf 3539303) (lf 1105927) (lf 1105927)) (lf 876603) (lf 14027432133) (lf 110621361578709332567638062)) (node (node (lf 7748434236364146507923) (lf 10469269532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6863008549520194945170) (lf 52232641372183) (lf 17114800375)) (node (node (lf 10330573011789929414664) (lf 17046683683) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 35738221912093) (lf 1794259) (lf 8121098305)) (node (node (lf 123705863954585) (lf 15435874371) (lf 123705863954585) (lf 123705863954585)) (lf 7822338331541218279556) (lf 15637979301) (lf 3424565))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (lf 3020201997) (lf 14027448463) (lf 974931)) (node (node (lf 99516339626131) (lf 138548935098396) (lf 99516339626131) (lf 99516339626131)) (lf 11437260579116744491030) (lf 53332287348821) (lf 8523849851)) (node (node (lf 10404369013426501148690) (lf 100067638165556) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1564735) (lf 16980385949) (lf 3547567)) (node (node (lf 1351717) (lf 13422649416) (lf 1351717) (lf 1351717)) (lf 127008023109831) (lf 127008828350631) (lf 3440961))) (node (node (node (lf 110511187370117) (lf 98965710602256) (lf 110511187370117) (lf 110511187370117)) (lf 11879702695) (lf 114912724066449) (lf 2056419)) (node (node (lf 30238650343447) (lf 138549069316126) (lf 30238650343447) (lf 30238650343447)) (lf 12282306713) (lf 53332287234073) (lf 14020088513050675347516)) (node (node (lf 52231030431767) (lf 13087719478) (lf 52231030431767) (lf 52231030431767)) (lf 140200551768223) (lf 69825364418639) (lf 3244315)) (node (node (lf 30239321546759) (lf 15772336214) (lf 30239321546759) (lf 30239321546759)) (lf 99135754527527676485861384) (lf 66528037642281) (lf 3539273)))) (node (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 10920688686960707141640) (lf 16644923512) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12175328519692063703106) (lf 2056427)) (node (node (lf 7674566190327676371080) (lf 109961363914776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 12544308436063486623812) (lf 2007221)) (node (node (lf 118209782145171) (lf 15033720928) (lf 118209782145171) (lf 118209782145171)) (lf 12819325083) (lf 136903761928345) (lf 8523817073)) (node (node (lf 35736342732817) (lf 917568) (lf 35736342732817) (lf 35736342732817)) (lf 46734143692805) (lf 8265145767599913156766) (lf 3506473))) (node (node (node (lf 2617434119) (lf 3342703) (lf 2617434119) (lf 2617434119)) (lf 1532077) (lf 15906480325) (lf 131407143362735)) (node (node (lf 46732801122323) (lf 100066027552796) (lf 46732801122323) (lf 46732801122323)) (lf 11363464594523139899412) (lf 103367511405016791359471638) (lf 17114783975)) (node (node (lf 10805780631) (lf 11274813480) (lf 10805780631) (lf 10805780631)) (lf 95509714830349899919622172) (lf 14698569883) (lf 3162371)) (node (node (lf 123705863938193) (lf 917571) (lf 123705863938193) (lf 123705863938193)) (lf 56630687899719) (lf 1099005867595432100) (lf 3359031))) (node (node (node (lf 22541666164741) (lf 3309947) (lf 22541666164741) (lf 22541666164741)) (lf 12684992677) (lf 16040845519) (lf 811091)) (node (node (lf 117108257235077) (lf 92369580261406) (lf 117108257235077) (lf 117108257235077)) (lf 11437512784544503480342) (lf 53332287348809) (lf 8523833403)) (node (node (lf 120409073901723) (lf 109963242962996) (lf 120409073901723) (lf 120409073901723)) (lf 69823350956087) (lf 16980222109) (lf 3211535)) (node (node (lf 10773132750418740527108) (lf 139651399532616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 7896134315035445444742) (lf 8781695141208057757862) (lf 3178821))) (node (node (node (lf 9887797121270329483268) (lf 116557896908816) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452263) (lf 941365585509941392) (lf 1728691)) (node (node (lf 47832447000599) (lf 12080021539) (lf 47832447000599) (lf 47832447000599)) (lf 16711590057) (lf 136903762043093) (lf 1139548161054703804)) (node (node (lf 7010483411371519295630) (lf 123157516910646) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 4362592317) (lf 123710025195735) (lf 3522845)) (node (node (lf 56628540137479) (lf 139652339056726) (lf 56628540137479) (lf 56628540137479)) (lf 119311039013063) (lf 15638257865) (lf 3293515))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e2371c6190dc5 0x12e251ac3bf09be 0x26121e2c3c50ada 0x278a51bc9810bd2) (w 0x27c251cc9e109c2 0x13b651c84ed09b6 0x12ea51cc4850979 0xb0a25dc4c10cae)) (q (w 0x1306150868d0196 0x28ee36085950991 0x1fbc51ec869101d 0x173433082dc947f) (w 0x1d4c3aa88330f8a 0x7e425d8813102a 0x1d4e35a83bf0be6 0x1dac520c8690f7d))) (q (q (w 0xa8409a82db1487 0x219c4324a458196 0x16f433585c290cb 0xd9c0f982d88b7b) (w 0x1e1c3d381dd0472 0x1cfc3a287410e8e 0x4d22e1c6af000a 0x282335c0ff09ba)) (q (w 0x22e21780870116 0x291e33986790e15 0x12f2524ca3d0ed5 0xb6a525c6590cc6) (w 0x293e0828a4d8542 0x294624284d90945 0x44c529c6c10999 0x136408284be94ab)))) (q (q (q (w 0x134252bc4850d6a 0xf2c265c4cb0ce6 0xeb425744d18b0a 0x30c1614a5981ce) (w 0x198c328833314b7 0x1e5e41e879694bb 0x268452fc303127d 0x1a5434d8a2e94c3)) (q (w 0x299617e893e94c7 0x26844c885131325 0x147c28e89d294cf 0x282428d89da94d3) (w 0x14644524a6994d2 0x29ae53488af113e 0x20123bdc8670ef5 0x1f52536c80f10d2))) (q (q (w 0x29b42524a6f90ce 0x1d64422866494e3 0x29ce34786d2908b 0x254253ac6930da5) (w 0x1b4a53bc2fd0602 0x274c50486b90c06 0x214c3db4a799402 0x1561e980548f6f)) (q (w 0x29ee41988431025 0x201a53eca410f65 0x18244574a7f90ce 0x18344c84a81913e) (w 0x18342dc4a83927e 0x24fc17b8972950b 0x2a261e885e0950f 0x1ed2412c8271049))))) (q (q (q (q (w 0xafc537c38914de 0x14cc18b81569517 0x14ce1e884ce862f 0x222546ca611131) (w 0x146c4cb4a8f845e 0xc0c4b64a919322 0x1bfa549ca771276 0x1da40844a958dca)) (q (w 0x1da652087d28213 0x194c3eb87b7058d 0x168a3dbca8b0712 0x9b416c4a8b8a62) (w 0xa84162426d84e2 0xb1c32982be84e3 0x1adc35d89fe857f 0x1a54347896e858f))) (q (q (w 0x1df63aa877c952f 0x62532ca6512b1 0x19442544a9981b2 0x1d3c3d644a18942) (w 0x166452a44a98472 0x15242ad842e8f5b 0x24ec17b895694ab 0xbf4179893c9537)) (q (w 0x10dc2064a9b9536 0x219c3da4a9d8816 0x24c44e28018953f 0xbdc1818986938b) (w 0x2a8e41387ba9543 0x2a9e1628aa59016 0x29ca1b7c36f0499 0x22cc4588a738d6e)))) (q (q (q (w 0x22bc54687270e66 0x2aae413880a9553 0x132a556ca7f10a1 0x21a44174aaf8b12) (w 0x2ace2a5842e9563 0x129255ac7251451 0x1eac11c4ab78cc6 0x6dc2c785ac8f57)) (q (w 0x14d421e842e9573 0x2af62d684591577 0xb7a55fc7371159 0x2a62560c6af06be) (w 0xa41674a9981ce 0x156421c8353081e 0x124c2178019074e 0x1a02561c67f0922))) (q (q (w 0x6421782b10a72 0x2b0c25783ad074e 0xeac25743a79532 0x2b1635c86d29587) (w 0x1a4426a8ac78baa 0x2b2e1da84ae9593 0x2b2a55dcabb095d 0xe5c08e801901ce)) (q (w 0x10ec2dc4acb891e 0x11f623e8437159b 0x2b3e450830112c1 0x2b4644a82f5112d) (w 0x2b4417d830112ad 0x2b4e1af82d895a3 0x5fc22c853d0b39 0xeac2df453d830e)))))) (q (q (q (q (q (w 0x2b5637786808b3b 0x8ec1228a55074d 0x74417f82f50422 0xb0a1d3c6930a26) (w 0x144c3694a558cc6 0x1a4c2ea86b915af 0x65e0cb888c95b3 0x2b1a56dc1d70441)) (q (w 0x1b943854ac78d26 0x1ccc45988b115bb 0x22b256fc6b90e4e 0x2262570c8b30e46) (w 0x19c4384adf95be 0x2b96426874495c7 0x18aa573c0050f4e 0x2ba62dc85bf04c6))) (q (q (w 0xd261a183490499 0x107c0028ae50ff9 0x2bae1da8ae895cb 0x13fc1ef845915bd) (w 0x14c1cb8ad9158e 0x15bc25c4ac78bb2 0x1fc256fc6ad15b3 0x16e2576c80710ce)) (q (w 0x18942dd4aef8c4a 0x2bce15082d895e3 0xd341264af58d5e 0x157c5594345868a) (w 0x60418f837a9567 0x1d3c3a6437b830e 0x1d3e15880b68e9b 0x205257bc2b30d01)))) (q (q (q (w 0x2bee3e28af9904e 0x2bf63a087df0745 0x2bd23fcc41f0ff2 0x75c2df4af586be) (w 0x2c06373868095ff 0x2c0e34680cf0945 0x16fa582c39b0b7d 0x22b2583c52307f6)) (q (w 0x1f145794b098e5e 0x1ad425c88150eaa 0xbfc44a4b0b86ae 0x225c10884851616) (w 0xb9c2b3827b1146 0x1b4c385870d098a 0x7441dc868f0dca 0x22c2585c05303e2))) (q (q (w 0x22845708b0b1612 0x17642ea86b9158e 0x1a443694ac79592 0x2c2e39789f895c3) (w 0x267a586c6b50971 0x12145864b0f8e5e 0x2c463998b0e961b 0x1c2a589c4850945)) (q (w 0x19a43694b15898a 0x1c4c38684c5162f 0x1a4c27f86d29633 0x2c7604280a09637) (w 0x293a58fcafb0975 0x144c4f44a4f8d6a 0x9dc11582109643 0x2c8e376824c8457))))) (q (q (q (q (w 0x12ec592cafb05b9 0x15bc593c0ff0542 0x209c3fa4b298d5a 0xfd4595c79f0feb) (w 0x17e42338b2d844a 0x1ccc4d24b2f852a 0x1d5c3ba4b318e36 0x22f606288bc8eeb)) (q (w 0x1d163a387450009 0xfba3a3c6910b71 0x4ea1f7c4a115da 0x75c2de4b338eda) (w 0xb1433184a2966b 0x2ce63da8807166f 0x4e259dc15b0305 0x125456a4b3d80c6))) (q (q (w 0x1e863ab87a095ab 0x9323e3c7570f8d 0x17e41fa4b3f840a 0x2d0e0348b4188ce) (w 0x1ef25a2c0cb04e1 0x2b9c11c47578eae 0x2b9e062813a8f7b 0x2c125a3c0cb1671)) (q (w 0x2d1c2508b4983ae 0x8e25a3c0cb100e 0x198416c47a78f4e 0x2d3603483f29697) (w 0x9323fec7fd083d 0x21021a0c3470682 0x2c5436948419086 0x2cba58ac68f0dca)))) (q (q (q (w 0x18a42dd4b4f80d2 0x1bb4114842f049a 0xb9c38582110dd6 0x1b4c58c84c504f6) (w 0x1a4402981d1072e 0x1ae45118a33098b 0xf5c2eb85d90baa 0x2d4e39d8a2c96a3)) (q (w 0x219c3b64b55934a 0x2c545aa47b58f6a 0x17642ea86b916a2 0x2d5606288c696a3) (w 0x2d5e34680cb0589 0x234a569c6af15a5 0x1c9c4cf4b599566 0x1fca5adcb1116a2))) (q (q (w 0x2d763b887f39086 0xada45ec0cb1179 0x2d7409d40b38166 0x2d8657684a496bf) (w 0x2c445a8872316b5 0x1d4440384a096a3 0x1a45af8b4096b7 0x2d7e31385ba9683)) (q (w 0x2d8e2df839b0949 0x2d9635780f705bd 0x23021f7c0c507dd 0x4e25b3c1a7033a) (w 0x29fc3b64b699486 0x1d0439f800496d7 0x2db61b48b648e83 0x201e3a888070945))))))) (q (q (q (q (q (q (w 0x2941fc847715d1 0x221c06288d70362 0x9dc09a88f713ba 0xd74034806304fa) (w 0x268c4a98211034e 0x1dac3e282df05fe 0x203c40a87590eaa 0x262435a80ff097e)) (q (w 0x14c0f881d10772 0x288c56485d70baa 0x268a13bc057090a 0x1d643b58139034e) (w 0x1ad407f84bf101e 0xee417a898904ee 0x27f42428ac71592 0x28f43d9427796a2))) (q (q (w 0x3fc5a284bf07f3 0x11de34684850d6a 0x1dc43cec8430f39 0x159c3898a3296df) (w 0x1ae41dc84b915b2 0x1cfa56ccac90bb2 0x128a39fc00515fa 0x202e3dd87551016)) (q (w 0x1a34242865916ae 0x1d4459c4afd8196 0xb9c57e8ad91022 0x2b241dc84771312) (w 0x11de065868d090a 0x168435c8b070da5 0x2d4424e85d70baa 0x292425f475183ae)))) (q (q (q (w 0x121435a80ff0cd6 0x25bc3a8847695b3 0x2b1c5a889fd04ee 0x11de59284be84ef) (w 0x1d4635a80ff0542 0x2c8a13bc69104ed 0x2dac09a4afd8c3e 0x2dac2514b078946)) (q (w 0x71c0e58b569647 0x2dc607d81389673 0x2d1a13bcb1104ed 0x214c3b74b738d1a) (w 0xd7416f476f8fae 0x193459147d78d6a 0x214e24284bf026a 0x8aa5bac6e50e19))) (q (q (w 0x3fc4c2422b83a2 0x2d44563873b13f2 0x2b7e2428ade96ef 0xee439d89f9145a) (w 0x17645bb82e716ea 0x2d4435c82771592 0x219c5b94b77901e 0x258c45e81350eda)) (q (w 0x27dc34782f51566 0x2dcc560897c96e7 0x7c41dc839715be 0x69c56485d70baa) (w 0xb7c32c82d69583 0x25f416fc35705af 0x1ae44ff8b7316ea 0x22f44294adf83e2))))) (q (q (q (q (w 0x262c51382f51566 0x12fc2b386b515ba 0x2b0456f84850976 0xe5c3df880f16ee) (w 0x2b242eb85d90772 0x1a3c3698523079a 0x2d442ea86b904ee 0x2b1c0d385a1093a)) (q (w 0x2acc58188d890a7 0x27fc5138971090a 0x1ae417a82e716ea 0x2b0639d89849567) (w 0x17641cb87271566 0x1b4c29183cd1592 0x175435c82770d1e 0x20142d0849d16a2))) (q (q (w 0x2d62559c8530eb2 0x27e450d866b018a 0x1d643b58ab30e76 0x2b1c1cb81a710a6) (w 0x1a3c3698523079a 0x2d442ea86b904ee 0x2692429c5a1093a 0x1f1416b835716ea)) (q (w 0x1ad425f88150eaa 0x7c44ca848501fe 0x25cc1738b748eab 0x238a3aac755134a) (w 0x1c8c4cf4ab381f2 0x9dc429875515bf 0x176435c83b916a2 0x269213bcac71592)))) (q (q (q (w 0x144c1ef475595be 0x2d4639389ee90a7 0x1cec5acc7271459 0x2dd45bbc75516e7) (w 0x2de635c85d904f6 0x8441738b7516b1 0x176402981d116f2 0x2dd43aa873b0d72)) (q (w 0x7445bc821105ce 0x2d6635c85d900a6 0x28b25bcc0c311a5 0x11645938add0ade) (w 0x26144b583df0d6a 0x12c41dc83971642 0x26925bdc68f0da6 0x116456e87230e76))) (q (q (w 0x2df6258839707be 0x2df41f2873b14cd 0x2d6410382ff16f6 0x176402981f10d96) (w 0x1b4c13b8ac71592 0x2d6634785d50d72 0x2dee13b873b1325 0x13fc5bec73b1329)) (q (w 0x1ae43698b5916f6 0x264a5bdc68f0baa 0x27e458d8b1516a2 0x1ae413b85d916f6) (w 0xb7258acb590baa 0x1ad45934b518542 0xe5c1e683a6964f 0x175c2ea80530d72)))))) (q (q (q (q (q (w 0x12fc33182dc874f 0x2dee1da85be96b3 0x2d625bfc73b1455 0x203e35a87bf101e) (w 0x1a041588acb024d 0x133421e842f0a72 0x13fc2478abb095e 0x1a542eb86b907ae)) (q (w 0xe5c0e880531532 0x1d5254cc2470416 0x1ae4588871316fe 0xf7c22c8b150bb2) (w 0x2a6413d8053072e 0x8421d3c247074e 0x74417f83a705ea 0x2c444f643a780a6))) (q (q (w 0x2c5413b83a71533 0x1d643df82dc874f 0x2c5413b8a988eb3 0x27f4594898884ef) (w 0x28e04280a29533 0x2a8e3b98aa30585 0x2d7409c4abb8c9a 0x2ca60ac80b69597)) (q (w 0xbe44a98b4f1345 0x19458e8886969f 0x69c52e813911ae 0x1dac3d9822d1346) (w 0x9ec434824d0422 0x1c2c389880f0dda 0x8ac51980ff0ea2 0x7440f88a991312)))) (q (q (q (w 0x2d3c515422d93fa 0x2c444b789dd045a 0x114422e83d7079a 0x1ae40f8842b08b2) (w 0x2b242ec80530772 0x8b61d38b15158e 0xe5c3698b1b10a5 0x9dc11683a78d26)) (q (w 0x8b62ea80530d72 0x256413bc73b12d5 0x214e11683010857 0x2cba039c073013d) (w 0xbec1164a9980ce 0x2c564348798958f 0x143436947bf8f7e 0x2c7611685d50d72))) (q (q (w 0x2222597c72715bd 0x25540528a2d1532 0x277c4d281490296 0x2b7436983030456) (w 0x1164228845d165e 0x1ae40f88b1d07be 0x175402983970772 0x2b1c1168ac90bb2)) (q (w 0x2a6628f86d28297 0x8b42ea86b90296 0x2c7614988868297 0x23da23bc6b508ed) (w 0x116423b8187020a 0xf7c13e827b090a 0x50c10889fd13da 0x143428b851f0292))))) (q (q (q (q (w 0x262415086d30606 0x1ae40e881f10296 0x175402983970772 0x2b1c429822d1592) (w 0xd74579414b8d22 0x2b2628f83de90a7 0x1a025a7c48f0999 0x1ca191c3230642)) (q (w 0x2bec25f40738106 0xd52170c6b505c2 0x8421a8c351047e 0x14c0e883558606) (w 0x145c53a4b59845a 0x116456486d296ff 0x2c6438687130cd2 0x9ec5988ac9872e))) (q (q (w 0x8b40a58ac716b2 0x17642ea80530d72 0x283428e8ae08297 0x9ec17d8354845b) (w 0x14c0e8822d1592 0x87c0318880845b 0x16fc22181d70142 0x265c3cc82950e8e)) (q (w 0x3fc503880f10d2 0x22944a5897f13e2 0x14641ff83fb0806 0x1b4c21783df09aa) (w 0x1c4c33486eb08b2 0x9f413d8b190e1a 0x7440f88211048e 0x14c11583970772)))) (q (q (q (w 0xd5639889968457 0x25cc1ffc4850ea1 0x22644ca899312b2 0xee41aa850f0e62) (w 0x27a2201c6d309aa 0x27e42878751090a 0x22b4503896b130a 0x12144f64ac789aa)) (q (w 0x26244fe850f0ea2 0x100c4588a0b12de 0x1b9436984d5158e 0x100e1dc81f10cd2) (w 0x2b82563ca7d0585 0x1c2c22c83df0a32 0x52c11582ff0806 0x176435c85d50bae))) (q (q (w 0x2c9a564c053072e 0x27c44b289e309ba 0xe9c56488a512fe 0x100c385856708b2) (w 0xbfc02983b903e2 0x175c2ec814b0456 0x274a201c6b90baa 0x161c45289e309e6)) (q (w 0x135436986690e16 0x290c09a4ac99636 0x3dc0c880cb05ae 0x25fc4b2899713c6) (w 0x2c9e2cc858711de 0x2c9c385861f0989 0x2c641ab8b1b03e2 0x141458b870a898b)))))))) (q (q (q (q (q (q (q (w 0x2b2426288a50b0e 0xbfc20183d107ae 0x175c2ea86b90456 0x1d1a115c14b0bb2) (w 0x10bc1ef83fb0c52 0x1bac57e84590da6 0x1c34389861f0cd2 0x8ac10582e71632)) (q (w 0x14c1cb86b903a2 0x8ae2ec85d70baa 0x121426e875112e1 0xe9c36989ef0d2a) (w 0xf441e6851913fe 0x2b821d3c3b90d72 0xffc4f743fb8d72 0x1354282850f13fe))) (q (q (w 0x8921fdc3b907f6 0x28b43cc82950bf2 0x27fc07f880f10d2 0x1a426a8505134a) (w 0xbfc34a89550da6 0x277c1dc83fb12e2 0x22cc506898b074e 0x8b411581f100a6)) (q (w 0x1ae42ea85d90296 0x1e6c4338b46874f 0x28b414a85f9044a 0x27bc4ef868d00d2) (w 0x1b4c26a850f0a32 0xbd44b889a50d22 0x28341d3820712aa 0x7c4116822b1166)))) (q (q (q (w 0x17642eb85d50d72 0x10fc2dd422b8296 0x12ba1d3c5bf045b 0x2da45b243fb891e) (w 0x4ea1ffc35f01ee 0x1a42fc822516de 0xf5c1e685228807 0x175626e8ad8898b)) (q (w 0x17e42ebc0690449 0x172432d87068bb3 0x203e32f85c88ea3 0x31445f4ac9897e) (w 0x2c5e23583f495b3 0x1ae42fe85b30bc1 0x2c9e57683f69633 0x1322598c5850991))) (q (q (w 0x133a5a3c4950afe 0x2d66364811f092e 0x28e45b2ca6d0945 0x1a4031887c96d3) (w 0x2e062c7870e90fb 0x12fa5c1cb230265 0x4ca5c2c5cf14f6 0x25e2099c3f516ba)) (q (w 0x116c3224b5d8c12 0x2e2632f85cc970f 0x17725c5ca3f07e5 0x29b425f4b8d8b66) (w 0x1ac41df84d914a2 0x20d42e64a6d890a 0x205640a8661104e 0xb82323c6470ded))))) (q (q (q (q (w 0xb8635884bf102a 0x20ca40ac60913bd 0x16242d648339086 0x20be58a882e9087) (w 0x129a2dbc5b7095d 0xee42f04b15954a 0x28f44274b8f83e2 0x2d3e27d8b4e9723)) (q (w 0x842556caad0945 0x9ee13d82ed009e 0xbb64fc83bf13b1 0x17825c9c0490bc1) (w 0x11ac1fb4b958d7e 0x21e2218086972f 0x132a221c74d0009 0x19c1fb474d8b0e))) (q (q (w 0x2e6e1df82e09733 0x2e764c2810511e5 0x28a21b7c37306dd 0x28c25cfc9a10e62) (w 0x1c7c4cf4ba1956a 0x2e96394899e9747 0x161c5294ba79346 0x2eae5d189a49753)) (q (w 0x267a5d6c7251309 0x2ec643c8baf852e 0x220a5d9cb6107e5 0x1f6a5dac2950526) (w 0x2e8c4d047db8fba 0x97612e829c976f 0x1ab431783bf1709 0x221c14b8a2a970b)))) (q (q (q (w 0x2eee38c899e9773 0x2c4a5dec4d91471 0x25aa5dfc68309b6 0x2da25e0c96f0e52) (w 0xefc25c4b69890a 0x1e063ee87809787 0x1b5416d83570e1d 0x1cdc516465d8cba)) (q (w 0x28aa5e3c721178b 0x2f2e3968bc98e6e 0x2f362fd85f713b1 0x2f3e47b81051311) (w 0x1c3a5e8c6770b81 0x2f4e57e824d06e2 0x1c7e394871f1465 0x1c46388866f0e25))) (q (q (w 0xada13dc1d104f5 0x187c37842b783a6 0xf8e1cb83e28de3 0xf82321c61d0c85) (w 0xe5c1ef43e1872e 0x126e1cc849a87bf 0x13421dbc395076d 0x74410844d18a06)) (q (w 0x84e0e882128423 0x18aa322c61d0c89 0x73c0f7462b8c36 0x1c4e35d8b1a83df) (w 0x2e1a059c3210165 0x184c31143218c3a 0x80e0e482028c27 0xaaa100c1c90401)))))) (q (q (q (q (q (w 0xe341d242ab8396 0xe8e1c683a2874b 0x18da1e4c38f0791 0x185431c46238c2a) (w 0x185630a86348c6f 0x7722d8c6170b61 0x71c0ef41dd838e 0x9c6343827083bf)) (q (w 0x2bc231ac68d1689 0x1a742ce46398d2e 0x2bc634b8b5e8b3b 0x2dea039c1bb00e5) (w 0x1ac451a41bb8d3a 0xf1635883c4946b 0x1f5a58dc4f71685 0x1a2425147d7820a))) (q (q (w 0x2af61ca8abc9687 0x2baa1ffc19107fd 0x1aac3a84aeb8d3a 0x2d162f58b848ea3) (w 0x22a32ec6550cb9 0x71c2e1408b8026 0x1d2e3a580048b87 0x123a1c7430009)) (q (w 0x1e8c11c40058e92 0x1e8e3d282388e93 0x9d211cc7a90471 0x1ec415542758f5e) (w 0xc663e483188557 0x107a3d2c7fb083d 0x200420f47a98ffe 0x1ebe41485b0883f)))) (q (q (q (w 0x16c23d8c82d0b61 0x211c33245b19056 0x1fee42586648f93 0x1b8a332c8490cc9) (w 0x217c37147ff90c2 0xc6643483188dc7 0x1d8a3e4c8670f91 0x209c3b94763904e)) (q (w 0x1dfe3ee877e8ee7 0x9d23b2c7dd0ec9 0x216c3f242758fba 0x1d2642d87488fbb) (w 0x1d0a3c4c85d0f11 0x21743d1474390ba 0x1e9642e87a48f47 0x1e523c5c84d0f15))) (q (q (w 0x21343f44795909a 0x1ebe42687ae8fcb 0x1faa3c6c83d0f19 0x20f400247e9907a) (w 0x8e641e8238800b 0x1d2a3f0c81f0fc1 0x207c3d4474b903e 0x1e463e887908f53)) (q (w 0x62213c4270031 0xe5400c43998732 0x1f464858018872b 0x623f5c9bd0031) (w 0xe5c00c438b8716 0x108e2118018872f 0x62216c42d0031 0x26a400c48019286))))) (q (q (q (q (w 0x209e4d68018903f 0x62414c98f0031 0x273400c482b9392 0x20f64e08018905b) (w 0x62423c9b10031 0x26e400c484992ee 0x213644e80189097 0x6242dc9b50031)) (q (w 0x231400c485d92ba 0x5e00b842e8033 0x10ba42fc90f085d 0x4c217400d801a) (w 0x10be494885e8027 0x1f42059c1d30165 0x249c3f547d1838a 0xe2e486838a8fd7))) (q (q (w 0x16c23d8c1cd0f61 0x7343d745b1839a 0x200647e88008f5f 0x209a40fc913103d) (w 0x24244144827922e 0x20ae49a882a9053 0x20f2416c9391059 0x246c423483d925a)) (q (w 0x21264828848908f 0x2132425c9231095 0x247c42d484d9122 0x2176480885c90b7) (w 0x22a00cc8b90031 0x1da41c4408b800e 0x235a3b4c35d149e 0x1ef242fc333066a)))) (q (q (q (w 0xb0c0ed82a50546 0x5c4e24861857e 0x219e50f800d0026 0x21a61ae810505b5) (w 0x81c44ec6c70bc1 0x242e3e382da918b 0x243e4af83bf12cd 0x2b74387828306f1)) (q (w 0x136c51c49298dca 0xccc3b449438d4e 0xa845638a4e8ed3 0x121c572495d86ba) (w 0x119c1fb49778912 0x26a65b584a0931f 0x26c606289ad8276 0x2a7c53f8ab70585))) (q (q (w 0x7d40fd87bc936b 0x26f6372870e9373 0x882060c0c10275 0x2da4e0c1c9038e) (w 0x5641588497023a 0x31425140b781ae 0x272615482da81af 0x273636085991379)) (q (w 0xb6a55bc6c11379 0x290425186630cae 0x4d43b6876b14fe 0x75c1674ae581ee) (w 0x2dee0fc85cc96bf 0x28ea5c2c3cf080d 0x5c4144b878796 0xb725eac00d0026))))))) (q (q (q (q (q (q (w 0x4c4164bd783ee 0x4e25ecca27001a 0x3dc16d4bdb80d2 0xdac11c87ce97bb) (w 0x1b0438a4239861e 0x29663508a5897bf 0x2f8616782ad0611 0x2f8e153836305b1)) (q (w 0x26925f2c3751379 0x17325f3c8e50b32 0x32409d4be98082 0xfc5f44beb80be) (w 0x2fb63ba885897d3 0x1b045f7c5990e1d 0x26944b986e506ea 0xb625f8c9a311ca))) (q (q (w 0x1a41114bf386ae 0x2fde1e885da97eb 0xe525fcc06907e9 0x1a409d4bfb806a) (w 0x2dc602c8b7097fb 0x2ae05d80ab0945 0x2ffe24784fd0a65 0x892600c0e71055)) (q (w 0x2dbc1134c038f3a 0x73c5fd4c058276 0x301e07784ca97f7 0x268a5eac99d17a9) (w 0x158a604c7390e56 0x2a52605c4af087a 0x5c1cb4c0d8882 0xa1c14687aa981f)))) (q (q (q (w 0x340098846850f 0x88a4fbc9f7002e 0x121c24f4c1183e2 0x305641782249827) (w 0x132a60bc1f90445 0x290c5b64c198772 0x17725b6c0f70272 0x1f1c41b4c1b8cee)) (q (w 0x4e452182d6983b 0x289c00b8bd89487 0xd7407b8a4297b3 0x1f143b98130983f) (w 0x2dbe5b781389843 0xee42694c23844a 0xf4c6074c2581de 0x1acc5bd4c0f8796))) (q (q (w 0x5c009883c984f 0x3641cb4c299436 0x30b62478a589857 0x842617c2af059d) (w 0x30c62f085db04fe 0x30ce206802b0809 0xb5a5d7c293175d 0x3642574c359482)) (q (w 0xf4c1fe8397186f 0x28aa1fecc2d091e 0x30ee39d8c398e66 0x30f661d8b0f1345) (w 0x2b7461fc2830c85 0x14e43784c41956e 0xf4c09284ca8a73 0x311624b83989887))))) (q (q (q (q (w 0x1a02623c6b70da5 0x3dc4764c498a6e 0x313622a86449897 0x123c27e83fd0991) (w 0x2d0e0628b4287fb 0x5ee07b835d02f5 0x1acc1ad81fd05b1 0xe341f689a683fb)) (q (w 0x16442644c4f871e 0x3dc1ae82d698a3 0x315631685ca98a7 0x315e2ed822b0bb9) (w 0xf8262cc6b70e02 0x31762e98c5b88b6 0x16b262fc0b10935 0x318e2c68c6188de))) (q (q (w 0x60c0c082810129 0x253a04ac4290b06 0x1a4c25742818e4a 0x319e3618b7498cb) (w 0x2552634c5670971 0x11c5c94c6b8502 0x31b631386fe9727 0xe62637ca3d1469)) (q (w 0x11641f04c7180e2 0x1aec24b84cf099a 0x31d632b84a298e7 0x31de33386710b7d) (w 0x253a5c4cb891469 0x1cec4a74c798bea 0x176c0a585dc98f7 0x31f639d894a8297)))) (q (q (q (w 0x31fe2fe85b30e8d 0x2c62640c48f099d 0x16cc0a54c83841e 0x1ff20a5c6b90bfa) (w 0x29ec2e64c858f16 0x32262108560990f 0x26f2645c6ad16d1 0x2ac45644c8d8d6e)) (q (w 0x19458b4ac9947a 0x2d162428b44962f 0x128a647c1251901 0x72c16c452d8a5a) (w 0x3fc25f4c918392 0x3256520884e9927 0x325e34885b30d01 0x26c264cc6090da5))) (q (q (w 0x26a409a49b1833a 0x326e06181349353 0x175264ec1a70269 0x147c64c4c9f818a) (w 0xb0a651c68f1943 0x33c5818ca5954a 0x1c441428186994f 0x32ae39b89be9953)) (q (w 0x1afc31d83cd0bb5 0x123c28087ac879b 0x32ae655898c995b 0xe2e00b800d0715) (w 0x61a657c3af080d 0xb0a658c5ad08ae 0x1b142674cb3819e 0x32de13181ee996b)))))) (q (q (q (q (q (w 0x2dea299c6c50a65 0x1c425bdc393071e 0xf442054cb98b1e 0x242e48588169977) (w 0x2a5265ec609134d 0xddc5c04cbf8c4e 0x16b2660c6b70dca 0x13fc2664cc388e6)) (q (w 0xa845ee4cc58d76 0x331e305894097bb 0x1a340678b150585 0x12ba58ac38d0722) (w 0x2c644db4cc9887a 0x1acc2f98b7a9997 0x333e3488c46999b 0x1b4a668c5fd1589))) (q (q (w 0xda45ee4cd38bfa 0x33562fe89b697bb 0x133266bc1b90b59 0x263266cc4c900a2) (w 0xf642654cdb8e4a 0x336266ec12307b3 0x337e35d848f09fe 0x1b4a670c3031135)) (q (w 0x33963478ce38d76 0x4a673c5090da5 0x133c2658453092a 0x1aec284840d153a) (w 0x16fa023c047009e 0x1a446694a9d876e 0x28fc6494ce98d72 0x17e403484e707e6)))) (q (q (q (w 0xbfc18089411136 0x1ad41c68391071e 0x1a3406584a4947f 0x26fa675c38d0722) (w 0x1cec4c64a3f947e 0x1c2c61f870e99db 0x2b0a678c6b719df 0xf542054ac38d3a)) (q (w 0x16cc1048b9499e7 0x19e466c4b9587aa 0x1c844c64cf58cde 0x26ec009838a99ef) (w 0xf6608b83d88717 0x1b324ddc0b90299 0x2b0a67cc68509b6 0x16cc2df4cfb8926))) (q (q (w 0x329665284a499fb 0x1c4267fca9f0585 0x2c52680c45308aa 0x340e4618b15867a) (w 0x2c52682c077080d 0x230c180895b0542 0x182c3694b15938e 0x33543598b7a9a0f)) (q (w 0x2ac465589c312ea 0x32ac4e18cc70bce 0xa841af82da9a13 0x256c4c680ff1a17) (w 0x250418182ff1136 0x26dc31785d103f2 0x1aec35c89cb135e 0xe4c1c786a30d6e))))) (q (q (q (q (w 0x340e2a28d028ba3 0x2ac468485d115c1 0x32ac4e189751482 0x1f1c41885d09a13) (w 0x1a2c36b87fb0f92 0x174615083930722 0x1b4c66d86b71395 0x1b5e65589c30d22)) (q (w 0x239c3fdc58f19ad 0x1f1c0318c5310f6 0x2dec14a8837044a 0x226c4a0898d03f2) (w 0x335e359830105fe 0xc144298ab911cd 0x1f1c4ad8975131a 0x8540fc8b7b106e))) (q (q (w 0x1b5c2f38cd70d66 0x32ac4e18d090f32 0x1b5c4e58cc712ea 0x335466d8cab1386) (w 0x26fc65589c30dae 0x230c27983ee8daf 0xe3c2a085451356 0x1b5c2328069071a)) (q (w 0x2dee24a8cd887df 0x332a58ac5451629 0x2ac41128ccd03e2 0xfc43fb87ef0f42) (w 0x17e4663c29700ce 0x11444df89a710f6 0xe3c1c5846f08e6 0x32f2665c465071a)))) (q (q (q (w 0x1b4c58a889b07de 0x332c37985411356 0x25d465589c30dae 0x272c66d89be87df) (w 0x2c5665589c30d6e 0x256c4d582a11a05 0x2c541f786950d26 0x32ac4e189751996)) (q (w 0x331c43d43ef8dae 0x11cc22889bf134e 0xe3c2a1838b08de 0x1b4c2f38465071a) (w 0x271c36b89750d1e 0x2c5665589c307de 0xa5c66680671829 0x26fc4d3887b0bf2))) (q (q (w 0x150c1c5846f08e6 0x2c5435c89b703f2 0x270c4ba83ef138e 0x325a1f7c6d71956) (w 0x182c5704b158d72 0x250465589c3182b 0x139c6704c9787de 0x172441a87f5189e)) (q (w 0xe4c1c783e50bd6 0x18bc35d89af0d46 0x1ae44db86b71396 0x17442a189c6906b) (w 0xbfc237895b0716 0x11944ba8835134e 0x1a8c1f789410dae 0x270c64b86b71396))))))))) (q (q (q (q (q (q (q (q (w 0x26da1c5c9bf1956 0x1fbc5588ccd18fe 0xe341c7806707e2 0x26fc41a8c1487df) (w 0x25042fc83ee87e3 0x32ac4e1897507e2 0x269c21d843708ca 0x11e443d89bf08ea)) (q (w 0x256a1c5c6d70716 0x204453f8ceb147e 0x226c4d386b51926 0x147428c89af1356) (w 0xe2c26a85050a1e 0xe441c78cab1386 0x33b44d9438b92ea 0xcd4160438b8716))) (q (q (w 0xfc61ab818287df 0x11e58c80471861 0x11a299c4970a65 0x16cc30183d10d76) (w 0x17465b58136808f 0x101a1c5c38b137d 0x45c265807108a6 0x1b5e038814c88a7)) (q (w 0x133241ac3e10991 0x32dc2dc487b892a 0x2506336867d0b7e 0x270a4bac0d519f5) (w 0x12fa4d3c2fb1956 0xe441c786cd1722 0x1b2417749ab8d4e 0x269e4d3838a935f)))) (q (q (q (w 0xbba130c26103dd 0xb3a4dbc6c306ea 0x1cc44f649c38696 0x1cc45174a3f9326) (w 0x2a3260aca291342 0x19aa627c97301fe 0x292c16e4c978196 0x3400b88269957)) (q (w 0x31124f3c9e70026 0x1b1426584cd07ba 0xd6405387bc988b 0x1ef616c81fd05ba) (w 0x2ffa65ec2790c89 0x1b1c57b4bff8d8a 0x29d62878a7495ef 0x2302663c03503dd))) (q (q (w 0x16cc4624ccb8696 0x65e0d38196918b 0x3336329864d05b5 0x335605f80d10885) (w 0x2fbe372837717dd 0x3400980171099 0xc7c0b0484d9156 0x11bc23a8012863f)) (q (w 0x17bc2fa8a109157 0x319e1b78c668bdf 0xb6a343c6870d99 0x290407f86b51496) (w 0x2de44b54cd7947a 0x286c4968349068a 0x234c2ae89e896f3 0x30a266dc0c30196))))) (q (q (q (q (w 0x326a614ca1b001a 0x1f1c4064c9b831a 0x1b0424a8c5099c3 0x33ae18f818098a3) (w 0x33b608c85070995 0x772462c6011189 0x1d2c3c5810717ae 0x190a3d5c7ab0f4e)) (q (w 0x12fa5ebc28508c6 0x1f1c51e82dd0086 0x33ee0838859109e 0xa542e6882f1381) (w 0x17f4490892b077e 0x20be0e681c90bce 0x340e35b8727126d 0xfbe0e381cb07dd))) (q (q (w 0x4143e28af91779 0x24aa684c6b5149e 0xfda686c9070e76 0x182c47d4b2b9656) (w 0xfbe34583ee9a1f 0x344609a8bed0d99 0x2472689c7251255 0x18244884d158e66)) (q (w 0x3466397892a9a2f 0x173268dc7311255 0x7340e486b1077e 0x71c0e48bf49a3b) (w 0x30b627e8c2c97eb 0x24aa676c58719d9 0x1cd44954d1f8e52 0x348e39089369a43)))) (q (q (q (w 0x24bc692c7371255 0xa544954d2785ea 0x4ea695c9c11a53 0x82c5c64bed97da) (w 0x34b62fb892a971b 0x1f4268fcd1f1265 0x349c4834d2f801a 0x311422d8c3e9a4f)) (q (w 0x161c3a68add137a 0x24bc39089370d82 0x71400381170602 0x125c6974c45920e) (w 0x24943a68ba908b6 0x16b422a800c9a5f 0x34bc086813f0fa2 0x161c56e85530a86))) (q (q (w 0x2702697c9250d82 0x34ce2fb8d31852a 0xc044978d2f1a45 0x26f2622cc45120e) (w 0x172a691c6c10b0e 0x241a697c7c31066 0x325416e4d259a4a 0x32560e581c90d9a)) (q (w 0x33e469ac54f1229 0x34de35a879d10aa 0x34b469b8d331255 0xbf449788fb120e) (w 0x240c62289190602 0x1afc5c04c459a4e 0xd5c49b89211a5b 0x324456986d51a3a)))))) (q (q (q (q (q (w 0x236c3e387c91562 0x41442c8851109e 0x241c2fd8c9519f2 0x72c0e482fd11f6) (w 0x146c48884d5039a 0x121469389030d52 0x245434285071232 0x311428e892f0a22)) (q (w 0x17ee2fc892a8a23 0x24bc17f88fb1222 0x17b44954c459a4a 0x146436986b91242) (w 0x179c17f88fb188a 0x3116692892f0d36 0x135448a819b15cd 0x155c3698a75116e))) (q (q (w 0x1dcc56989370d6e 0x88c3cc879f1482 0x31140e381cb0392 0x144444782ff11f6) (w 0x349c481869b120e 0x22da573cd25125e 0x155c48c818b193e 0x245435d83b9157a)) (q (w 0x153c369840d081e 0x244443a851908f6 0x2b9c02b806900c6 0x240c49282ff11f6) (w 0x1444447869b1a4e 0x24ba43acd25125e 0x2af643a8d250c12 0x1adc1a48cbf17a5)))) (q (q (q (w 0x236c49b858f1982 0x7140e58c5315a6 0x3494497869b124a 0x1a411187991482) (w 0x7246228abd1222 0x240c288888f038e 0x3fc16e41c59a4e 0x343c0e289068a23)) (q (w 0x716692892f10ea 0x2bc243ac6bb19cd 0x2dd449b4abd83d2 0x3244316862f06ae) (w 0x343448e4ae78b96 0x2b0a0e2c1c5188b 0x2472648c48f09fa 0x16cc5fb4c959a42))) (q (q (w 0x24742828cd297ef 0x1acc48c89211a1a 0x349c48186a30d6a 0x1a546694c9f8d2a) (w 0x1d32673c5050d76 0x173407789370772 0x290455882dd15a6 0x2b4e0e681cb0392)) (q (w 0x179c56987991a55 0x141467389210da6 0x327c34a8d271206 0x241c17f88fb0d76) (w 0x71449989071a2a 0x339e21f83b695a7 0x343e0e28d191265 0x87a689cd13120d))))) (q (q (q (q (w 0x146448880691a52 0x344c49b86b70da6 0xbfc47d8695038e 0xb743e1879d120e) (w 0x2464180888f01fe 0x349c4818c9f15a6 0x34aa689c1cb0392 0x1e746898d158bce)) (q (w 0x223c07f82dd0f86 0xbfc18088fb120e 0x349c48181cb0392 0x2b4e5698919193e) (w 0x2b4e5698d0f1239 0x14460e581c90a21 0x2b4c49781c51a3d 0x2b4e0cc813a838b))) (q (q (w 0xf7a64fc5151585 0x344e2ee8d0f88b6 0x34660e283ef11fd 0x346c4834d1d953e) (w 0x347e39889069a37 0x1b4a2fdc5fb17e9 0x202c59c4d218a32 0x128a693c0cb09ba)) (q (w 0x1f9c1e44d298196 0x3496692892e8fcf 0x1f2449b87c115e9 0x72c0e486d50dca) (w 0x1b560e288ff039a 0x22da3e4c82f1221 0x72c16280cf0aae 0x71447f868d038e)))) (q (q (q (w 0x236c35b8b80905f 0x2bcc429893706ae 0x20bc3d98a4115ea 0x240c36ac9070daa) (w 0x137448e888f05f6 0x1a3424281c909ae 0x24cc69281c511fe 0x72436a48db9a36)) (q (w 0x12140e288ff0d1a 0x311468d89331a4a 0x4ec1c3821e8dab 0x1b4c28c891100d2) (w 0x1e743b989071a2a 0x32c59c87b90f76 0x343448e82fb111e 0x240c35e82f911f6))) (q (q (w 0x349434788db0daa 0x71447f81c70392 0x34d436acd1b1266 0x22da46dcd1b1266) (w 0x2ce606189378aba 0x247249bc333126d 0x311648388db1a06 0x1f143b98b391939)) (q (w 0x71447f851101fe 0x346c49986d5122a 0x1dcc59c813a8a23 0x1b5448a81c511fe) (w 0x2ce668d893300d2 0x23ec59c879f0bf5 0x2444288890305f2 0x223c26a8513034e))))))) (q (q (q (q (q (q (w 0x1a646228b7f0da6 0x346c49986d5122a 0x144648388db123a 0x18243e445fb8c16) (w 0x17ec47d89070a22 0x71449b88fe8a23 0x24542a78c948bf7 0x24bc68d89330daa)) (q (w 0x1ec0a645118a22 0x1b563638b8c80f7 0x14643e4c73b1239 0x17f42ec86d31222) (w 0x72416087b90f3a 0x71447f81c70396 0x1ac4490864d0d46 0x23ec14a82fb111e))) (q (q (w 0x241c35a890305f2 0x236e28886a7125e 0x236c2fd8d271229 0x71447f8d1f1266) (w 0x223c48386570c9a 0x240c353892f05f6 0x1a4449585110d6a 0x144628886a7125e)) (q (w 0x244406581a717f9 0x1434284891d111e 0x144448c84d50a0a 0x102a46dc1c511fe) (w 0x13dc59549378772 0x345c233806917ea 0x22dc1cd8551123a 0x23fc05c80c3095e)))) (q (q (q (w 0x1a4c247892b038a 0x179c288891909fe 0x24742fd82be923b 0x144448c81c70e26) (w 0x71447f8d191266 0xa5448345fb920e 0x1ee43ce892b1382 0xbac58c45fb8bf6)) (q (w 0x24845ff83d1008e 0x17ec2fc85ed1222 0x144448c8925042a 0x1c4c48c45fb9256) (w 0x17ec47d860b0a22 0x17ec17d888e8bf7 0x193457389028bf7 0x17f416085fb1242))) (q (q (w 0x1e745208ab10f72 0xa5419989c10f32 0x22dc30588fb120e 0x71c0e581c90aba) (w 0x1aec0e288ff039a 0x179c28889191256 0x182c69888fa8397 0x179c4958d1d0f36)) (q (w 0x1c4c48381cb1266 0x1f420e5c5111232 0x320c5ac840b075e 0x244449083d1008e) (w 0x179c2fc85ed00ae 0xa5446d89c1043e 0x71c49281c9042a 0x245449585111232))))) (q (q (q (q (w 0x1dcc3dc879d0396 0x338c48c40478f76 0x1f220e3c6910a22 0x144448c81c70a0a) (w 0x11c47d860b1256 0x20bc3e44047920e 0x11c0e589151256 0x71c1f78932838f)) (q (w 0x241c02381c511fe 0x7160868532808f 0x11c4978737120d 0xd41db40479256) (w 0x72660c85cc838f 0x226a0e5c7590f65 0xe4c2d841cd934e 0xfbe1c987ae843f))) (q (q (w 0x2a52288c3930f61 0x123c66245338d1e 0x17ee28a89748b63 0x33e20e2c50b0389) (w 0x1b2464747af8d4e 0x1f263608bee8f63 0x21a23e8c4ef1361 0x63c3b4482f8d6a)) (q (w 0x5ee0c8817a8ed3 0x324a434c00f18e5 0x1a344da488f8d6a 0x22de3608c409137) (w 0x2d121fec6a107f9 0x1ac456448db89b2 0x23fe35a8cfa91f7 0x178a481c6b51955)))) (q (q (q (w 0x227a2efc5df0ce2 0x21122f1c87d15c6 0x11c39f487d8a22 0x128c55282be8e7f) (w 0x2302483c6ff064e 0x28f448149118aae 0x292444749039482 0x3fc03483bf026e)) (q (w 0x123407984be922b 0x123635883bf09ce 0x28e248cc6c317c9 0x29b248ec1351492) (w 0xc4416c492181fe 0x2d2c2e54311861e 0x24ae1df85c8924b 0x28b2497c0ff026d))) (q (q (w 0x1c7e38f8a2b0e2e 0x24ce37286c30d01 0x3b6007800701d9 0x1e963d288190af9) (w 0x25d635883bf097d 0x127a4d3c0e71855 0xaa416e49b18e7e 0x9bc31b49b58202)) (q (w 0x1d043b380d29383 0x11241fa40d3808e 0x77a3b3c3bb161a 0x2e443d74ac984a2) (w 0x1aa44be4ae39286 0x18f438a4ae78d4e 0x261c35a89fa961b 0x41c0694ae795ce)))))) (q (q (q (q (q (w 0x132a595c0ff0202 0x132a59cc04f00a6 0x2d1a5a2c0450092 0x6025a5c6c507a2) (w 0x1fb41e44b598372 0x2e360c881388fdb 0x11c4304b9181f2 0x26e602389b890c3)) (q (w 0x123a0c0470e81 0x11c3a14005808e 0x25de02389768e87 0x1d12221c0470885) (w 0x11c3a54745808e 0x12a602384a88e97 0x1d223d3c0470f4d 0x11c3d14749808e))) (q (q (w 0xa1e02382868f47 0x1ef211cc0470471 0x11c66a47bd808e 0x11e02387aa97cb) (w 0x1eae457850113f5 0x1eac27f85171145 0x278428688a08f57 0x2fd62ff8bf697df)) (q (w 0x2fba5fbc60919c9 0x17723d5c6cb0f56 0x2fbe2d982070c02 0x1e3a5ffc7410eb5) (w 0x2b7260cc1dd0e96 0x262c4c48c2b8d6e 0x1adc35c8a169883 0x1ad407f891c988b)))) (q (q (q (w 0x2d4e5a98a0c98e7 0x323e3928727140d 0x4c42d4b5396a6 0x324e5028017001a) (w 0x213264ac443083d 0x172a655c55f0a96 0x1f1c55882dd0cc2 0x1b2408f84cc998b)) (q (w 0x1aa43664cd5892e 0x251c279894499c7 0x13e427989ea99cb 0x33ee06188c899f3) (w 0x15259fc1d1167d 0x15608b8b39168a 0x144259cc4dd1471 0x340e1df83c117ca))) (q (q (w 0x2472084c7430211 0xd3a686c19101f2 0x178268ac23b048a 0x826362820907ba) (w 0x345e39c8557140d 0x1ff2069c0a701a5 0x32ca68cc56d0ad2 0x268a68dc68d0666)) (q (w 0x325268ec7370e52 0x33405e8d1f873a 0x1a0c2728bbf093e 0x1a0e1e083bb090a) (w 0xa8435a80ff05b5 0x1d5c53f8b36977f 0x16ea59bc85910a2 0x7c42ee41c7838e))))) (q (q (q (q (w 0x2fbe3638bee9a4b 0xf22693c04907bd 0x1ff23f2c7fd0fca 0x41417043ef87de) (w 0x34c63df82249a57 0xb5a699c1f915e5 0x4da69ac1f901ee 0x1dd409b4d378196)) (q (w 0x337c24788349a73 0x19844954d3b8d76 0x34fe0fc82249a7b 0x326a6a0ca7b1469) (w 0x3fc4814c9b8ee6 0x1fb622187ec9a87 0x331e2dd8cc70b71 0x3516282851907bd))) (q (q (w 0x351e4ce87371435 0x352615182a51371 0x1aa5c4c3bf1711 0x85414e406b97fe) (w 0x1b0c1ba8b80853b 0x128c07789ba97ff 0x26724a1c4851286 0x1b4c2d28a050e76)) (q (w 0x187450d86b715ba 0x1c944ce4d4b8d1e 0x286c5118d4b144e 0x1adc2c7870a9a97) (w 0x267230fc61d0c3e 0x352e50d8d4b0e62 0x236e0fc80ff11b5 0x353627980cb1135)))) (q (q (q (w 0x155c1bc82f5069d 0x289c54a8b750c3e 0x1cec3928a23140a 0x1874120899d0e62) (w 0x1b4430d824b048e 0x90650d8d4b0d9e 0x1732123c3270585 0x2ec09b424b9372)) (q (w 0x1e9c0fb8744869f 0x18763628bf48c37 0x187e07980fd0885 0x80610087a30f25) (w 0x9061208d47143d 0x1282367c65b0b95 0x198c581499d873e 0x3443a24a059a36))) (q (q (w 0x16407e81369437 0x288e0218224943f 0x2b8c25c804101a5 0x28f426d84850d4e) (w 0x289e0e687af109e 0x304a5fac58f1231 0x304e3f1841f0746 0x61c025827d0425)) (q (w 0x12e0d989b706ea 0x280446785571429 0x23644db88b48427 0xaac422427d917e) (w 0x2f2a11bc619046e 0x281c46982ab8aae 0x12e2c7804a9a8f 0x23ca6a5c6bf15b9)))))))) (q (q (q (q (q (q (q (w 0x2f2c503898517ea 0x288a6a7c737178e 0x187c22184bf00b2 0x8de30b82369447) (w 0x26da6a8c81d0af9 0x269415681d71822 0x2f864b988e517c2 0x25cc4728bf51349)) (q (w 0x9a41014c11932e 0x2f526a9c223044e 0x25fa6aac5450aaa 0x88a6abc8bf0aae) (w 0x3f402c84bf0086 0x35660f885e08087 0x23dc51982ad136d 0x1a142514d5b9312))) (q (q (w 0x136c4288a7f1abb 0x2f826afc7af090a 0x1e843658ccb1746 0x1ebc57180ef10b2) (w 0x12c4d24be18d3e 0x10c42d18717132e 0x17141df89b1093e 0x20944288a7f0d0a)) (q (w 0x136c25c838f10ae 0x213c51e84850d4e 0x89411782029ac3 0x80e6a98ac903be) (w 0x2f841568d611345 0x3bc4b988e51182 0x1d2c3c7820315c6 0x12e41c787430f26)))) (q (q (q (w 0x28f424286a709b6 0x1ebc42c87a1109e 0xdb41c44be18572 0x77c118822f04aa) (w 0x155c477436d9592 0xab413e8a2d136e 0x1cb46ad427d930a 0xdb411181f104fa)) (q (w 0x2f8439c87370e42 0x1d0c3a587cd0f1e 0x314064812d025e 0xae40958d5f0172) (w 0x3bc42c87a10fb6 0x3e407e80f301fe 0x136c25c838f15c6 0x213c51e84850d4e))) (q (q (w 0x112420f427d8f5e 0x1439f823717f2 0x3cc07f838d0c3e 0x12146ae4be1896e) (w 0xab40254d5b89b6 0x23944cb88c1134a 0xa542364d6192e6 0x35841b682270526)) (q (w 0x1cfc20c857317f2 0x3e40778be11a32 0x200c3e68745096e 0x80c2e28005046e) (w 0x1d0c3c9874b0f1e 0xdb615c80ff01fa 0x265c46085571345 0x15f438b872108db))))) (q (q (q (q (w 0x3f43a1881901f2 0x239448c89a48f9b 0x15bc39c8c0912e6 0xdb420884130f9a) (w 0x12143538685093e 0x1e843ed884f09b6 0x1fd44288a7f10b2 0x9f42b387af10ae)) (q (w 0x3fc05d80c9018a 0x357c097812d01f2 0x1e243cb820286db 0x12c40c881d0b8a) (w 0x26cc67b89cb0afa 0x239c20d84170572 0x89220bc38b055a 0x7c44df841b852a))) (q (q (w 0x105c2b789cb136e 0x230c47382ad131a 0x3e4097836d0716 0x1e8407780ff01fa) (w 0x31413e87af10b2 0x10a1b6cd5f0192 0x1e4451184431592 0x140ef8042882f)) (q (w 0x28f411982370f1a 0xc2616883088087 0x11b2371c6e31089 0x1e3c101478d8e2e) (w 0xf043a1874b0f26 0x104c6098069077e 0x3143c687978afa 0x208413e84bf0896)))) (q (q (q (w 0x2ec1b689ab082e 0x213c51e8d5f0192 0x1a9c15c88590f42 0x12143d7885114fe) (w 0xc244cd84db0d0a 0x1e5a3c6c12b0d96 0x214453f80430e42 0x105c41084bf0896)) (q (w 0x32405d86851356 0x21643d0884f147a 0x1a9c24284db0f5e 0x4ac365878d0612) (w 0xae46af836d04fa 0xc2639a899e8087 0x7e469f8ac90445 0xdb63a587ed0f1e))) (q (q (w 0x10c39c83090085 0x23042ab8ba68087 0x3146a34417932e 0x15c420b878d8e6e) (w 0x9f46af80c50086 0x88c56482248087 0x1e5e53f8b1284fb 0x357a3e6c7af10a2)) (q (w 0x1ce4021893f0f1a 0x25c2021c043127e 0x23844b7896517ea 0x200e396878d92ae) (w 0x2f02461c73712d5 0x32c4b288bd0aae 0x1cfa473c0431abe 0xefc24f85a30862)))))) (q (q (q (q (q (w 0x1d2c3c9878f0406 0x324096812f0e86 0x21643d086851abe 0x215c412885114fe) (w 0x2b8c07e80f301fe 0x1a9c26d84b9071e 0x1ebc4278a3d090a 0x136c24286851a52)) (q (w 0x4b63d7885114fe 0x25ba097c919060d 0x23844b8812f0e56 0x4b42b785710ace) (w 0x239c02186cb0256 0x136c24286851a52 0x4b63d7885114fe 0x29fc0968d291275))) (q (q (w 0x1a1402187af10a2 0x25ca021c4db090a 0x155c458412f85e6 0xc1e452888b0407) (w 0x25e44748bf513bd 0x239e39b8a068e57 0x32524d5c7211745 0x28624dbc39f0776)) (q (w 0x2ab43d74a238e6e 0x4be09788989783 0x89a5f0c20f0bc1 0x211200dc01b0042) (w 0x250a010c6190c2e 0x127c02b83e91522 0x12e4342885114fe 0x1a9c26d884f147a)))) (q (q (q (w 0xa243d34619890a 0xb640b083f08513 0xb3c14f82af0562 0xafa158c22103ae) (w 0x21121f8c1d90662 0xe744db8d030dba 0x354a36ec0bf090a 0x1aa4a1c3e9077e)) (q (w 0x96c1138cf78132 0xb0412dc1cd04a6 0xd8c3d3808903b2 0x10c43f68d3306ce) (w 0x1f8c36e83a30822 0x3443a2876117ca 0xa8401081cd017e 0x7642e146dd890a))) (q (q (w 0xfa424f4d298542 0x4be09789589ac3 0xb5419f82530441 0x9bc3254d6386be) (w 0x266a137c28b044a 0xefc1f74d659446 0x1ea437143ef8776 0xbba371c3bb07de)) (q (w 0x24241b74d678d86 0xa2c3d34d698482 0xa3c1444d6b8522 0x1cdc68b88d28513) (w 0x155c463428f9796 0x234a6b6c9d31a2f 0x35c65038d6f8aae 0x351e39b80cf1a8d))))) (q (q (q (q (w 0x1cf4309826f0f4d 0x1ff442286d90dc2 0xfa41f38d03073a 0xaec0ec84850776) (w 0xaee488899684df 0x184e0678d47082d 0x88a30cc6191131 0x1e9c144826900d6)) (q (w 0x357a134c1cd0e8a 0x5cc0b446138c26 0x2b2419b82570712 0x26e20b9c18f03be) (w 0x5d41c483370656 0x89c110806b0132 0x5a204cc18f039a 0x2641c18287029e))) (q (q (w 0x104421884350fda 0x8dc0b989430e7e 0x140c787930f1e 0x34c08487430e96) (w 0x734342849f0046 0x357c05386130086 0x1d943bf87a10fb6 0x1044288a7f10b2)) (q (w 0x1ebc4278a3d0972 0x2b8c24286a709b6 0x1b6c19786f68083 0x184c021812e8133) (w 0x33dc11240418082 0x26e4134822081a7 0x7340694109839a 0x8840f987a681a7)))) (q (q (q (w 0xe0c1988329029f 0x9d20b9c2a10582 0xa1c1ad81f304da 0xe744db86e1008e) (w 0x356c681849f108a 0x136c1dd83bf0c2a 0x844288a7f0f8e 0x1a143538485109e)) (q (w 0x2164221883f0e96 0x5d60ec82a10f5e 0x26c211bc1f90f79 0x9b63f682698822) (w 0x7640ba84a3046e 0x1f1c26d873702e6 0x29fc42c87570f42 0x213c150802110a2))) (q (q (w 0x1a1435384850f5e 0xc4c3ff41738e8a 0x94c18987a682eb 0x89c160884503e6) (w 0xfa4137821f0446 0x136c1df8d5b093e 0x29fc42c87570f42 0x8442a884110a2)) (q (w 0x12143d7884f0542 0x1d2c3a286850d4e 0x5cc221886f1072 0x1702129c043039a) (w 0x11a137c6970dfa 0x196c36d85cb04e6 0x7e4699846d0dee 0x1cfc20884330fda))))))) (q (q (q (q (q (q (w 0x1f1c0ec82bd093e 0xa840108ab110ca 0x5cc34286a7109e 0x29fc1298d5d019e) (w 0x41c3d7885910a2 0x136c02181cd0202 0x35ac1104275890a 0x7e4136432f8622)) (q (w 0x1d1439e832f04db 0x87a197c44310de 0xcb419d88450212 0xa84010832f0dea) (w 0x9d416081cd0e96 0x73426d817304a6 0x1f1c08381010086 0x29fc42c87570f42))) (q (q (w 0x1ebc42782a110a2 0x42634286a7090a 0x5ce06881db04e1 0xcc41948287029d) (w 0x2bca0a7c2a10582 0x5cc08442538432 0x4263d788590eae 0x30a45e9864115b9)) (q (w 0x28442a9858f0d7e 0x904515892d173a 0xcbe2d9826e84eb 0x14ac5038275178d) (w 0xe74325841f0e7a 0x96431b849f07ce 0x2b24127822f0466 0x136c242868503be)))) (q (q (q (w 0x21044288a7f05a2 0x21bc41f87af10aa 0x1d2c1dd878f0886 0x8ce1df81070202) (w 0x2112127cd61044d 0x1fc1698169062e 0x127c1f4839d0446 0x4141c18293070e)) (q (w 0x1d143bb875d0efe 0x93c1df874b043e 0x4246af8a270466 0x29fc51e84b91356) (w 0x41c42c87a110a2 0x2b8c3d7884f0202 0x136c02181cd0082 0x1fe34286a7090a))) (q (q (w 0xe7442286e1083d 0x266c3d3849f054e 0x1d1403f873d0516 0x1d2c10f844310de) (w 0xeec119824f077e 0x28f425c89ab0212 0x21643d0885114fe 0x1ebc4278101020e)) (q (w 0x10c0e6804115c6 0x1a14353848509b6 0xa34148873c80ff 0x1a14119824f00fe) (w 0x214453f88590f42 0x110c43789ab0212 0x40402181cd020e 0x213c51e84b915c6))))) (q (q (q (q (w 0x1a9c26d80410f5e 0x1b64341407f890a 0x9f41698021108a 0x87c03f849f07d2) (w 0x29fc42c87a10d0a 0x4246af8a2710a2 0x4043a5878f1356 0x2b8c0838043039a)) (q (w 0x213c51e84b9077e 0x1a9c26d80410f5e 0x9b4110407f890a 0x1d2c3c7848503be) (w 0x5a2119c1070202 0xdb40ab806b033e 0x127c39f84110826 0x41426d84850d0a))) (q (q (w 0x29fc42c877f0f42 0x1d143bb87af10a2 0x55e0e681070202 0x10c4069818b0c31) (w 0x2240fc849f0e7e 0x41434287ed06da 0x29fc42c87650f42 0x213c51e84b910a2)) (q (w 0x121435384db0f5e 0x41c08087450ec2 0x192a069c1cd15c6 0x1cf40698447089a) (w 0x95412c825702ae 0x404083844310de 0x289c119822f0462 0x21042428a3d0972)))) (q (q (q (w 0x1e844288a7f10aa 0x2b8c3d7884f10b2 0x1a1435384db039a 0x10643ff884481a7) (w 0x7e416987ed043e 0x8cc11880d30442 0x29fc42c87a10d0a 0x213c51e84b910a2)) (q (w 0x121435384db0f5e 0x734080874b0886 0x1cf2069cae3020e 0xdb20abc293052e) (w 0x34c0ab806b04d2 0x29fc42c87a10d0a 0x12e40848d5f10a2 0x136c3d7884f147a))) (q (q (w 0x21bc4d584850d4e 0x10c0e681010886 0x1fc0208ae3020e 0x1bdc31186ce81a7) (w 0x8840ef8255045e 0x2640fc806b0512 0x105421987ed06da 0x1ca424f873f0822)) (q (w 0x21643d0868501a6 0x2ac4428886514fe 0x12e40848d5f144e 0x136c3d7884f147a) (w 0x1d144d584850d4e 0x1d2c3c78443107e 0x41c02181cd0202 0x10603f804115c6)))))) (q (q (q (q (w 0x127a03fc1650711 0x29fc6af80410046 0x1a1424287af10a2 0x1ce4184404189b6) (w 0x30a2020c0410133 0x2342069c54b0abe 0xf044db41098aae 0x33c6b84157873a)) (q (w 0x61c231871482cb 0x4441ba81af1852 0x23cc361854b0abe 0x15c4456898511a6) (w 0x33c2b386e502ca 0x12fc0818be482cb 0x12141ce8157083e 0x40e2bc8575017e))) (q (q (w 0x1046af81651455 0x23ba0b2ca2d0086 0x23ca0cfc97f1232 0x1c840b242319232) (w 0x67c5064165933e 0xb60168260833f 0x11b2119c73702c9 0x2392127cb13019e)) (q (w 0x93a130c9731232 0x29fc26d86850e6a 0x8cc0b287af10a2 0x76419c82be82cb) (w 0xd6412983f48467 0x1ffc225844904d2 0x1c8429788210afa 0x76411b8511108a)))) (q (q (q (w 0x1e843e3882f029e 0x215c3fa885114fe 0x1a14353884f0042 0x2fc3a2874b17ca) (w 0x136c15088ff1abe 0x1d5c0b981cd090a 0x1fb20a7c7af10b2 0x94e16e824f83f2)) (q (w 0x4142bc8103097e 0x40e05f82a1090a 0x34cc2e782730c45 0x2114681821f03f2) (w 0x1064209852f1826 0x121415080211562 0xc543ff426d907e 0x2bcc2e78511108a))) (q (q (w 0x211213ac2a11562 0x86428882c102ea 0x9a41fa827503f2 0x15f42258449089e) (w 0x16fa0bac8210542 0x1c4451942698d2e 0xc4416081d704d2 0xd5c316863306d6)) (q (w 0x7e469986110b9e 0x340c2d7821f0b8a 0x9b4609884507ca 0x5d420c84130a5e) (w 0x1d2c5f28ab10ace 0xe6c05f80050f9e 0x121415080210206 0x175947a)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(13,10920940892388331790341),(16,15237542093418975084594),(22,98967322140813),(32,50779349004306307181355049),(33,6198651001501764984857),(35,28317910111547137614676465219986985602716404957188),(37,5172583969358076896419974768468118),(42,67103352950436192794558599),(53,178283313818643190094904737796),(57,7674552683927042113669),(61,65289410611503914898604180),(63,792301272474824569175759085589),(67,1067447680156934276),(69,38884340957047103400135936313234882695),(74,557139212270719285252192338054),(76,991329),(81,62870636653085369849487502),(85,102762974708232078596694035),(89,100067639189659),(91,968373436358566035),(96,84628054144112147782762501),(105,139102046625904),(107,102762974708232082421948441),(118,954862087519248519),(129,140706207586684098156752264648099130231016607230642961187659104260),(132,139103321284636),(150,50779349004302458756079641),(151,35187996393496),(153,17281748995341499459303909360840900616),(165,136905171460193),(167,1382810916256399660752292451362513270866255896),(171,2150158273491421285300415744196626),(178,3407751859117066763501077770182697),(185,93091752605228492617228293),(186,28232041858625277452319787295744868850637508246554119336330600099625065182070185626554424168089174020),(189,86441664383096057816621070),(203,711652310518341665),(207,76472823231838710130982942),(221,1044959372659425413),(226,1040449724912705683),(227,604186074354930017551022358725),(228,59487456041162078251922751362305900582),(229,11400619292548458135574),(230,548888),(238,1315075283132653572),(239,1315079681447600132),(247,810742502202318980),(254,11437445232199360462895),(256,262474118076930293647676858374),(257,1013396238022705176),(260,8560329705974398263431),(264,819750800968704134),(265,1035896090862026780),(277,1121523314164293758),(278,9003056067342384013476),(280,9408979010355668582430),(281,11363433064927097757716),(283,28317910111549796070685366212282779531835957362692),(284,311992928795602618697247981598),(288,235),(291,11364045593509888409620),(293,32702415023542671729326757736682564768141433520132),(295,12961433468201827564956800591341862916),(297,28317910073433020318471115653714230606160942120964),(301,1814678264449886429630551740868213905272207024698354089988),(302,97318457376933),(304,9408979010347682152478),(311,1139534963693559972),(312,11363739315200122454036),(315,98962556592180),(317,105014636109975),(318,732948758678933967724783665156),(320,92367500091432),(323,14905446628855839596585),(324,14610298719827592028177),(327,8120705052),(334,97318457409577),(341,123705595207745),(344,1044819712943592667949697477655148929735300448577509996448358938779686),(347,837769598330101906),(349,139094663888924),(351,1387141674136010772),(355,136905774579798),(363,1396149973036613654),(367,1396220891536605206),(368,17282053251296826546188019068156821526),(374,963880278937100359),(387,684615319523917848),(388,8120967232),(396,124826092160020613624643610),(399,981889732597473426),(400,139654017376430),(401,9076897086833086128283),(407,1139537712472629412),(416,8633927506343123763357),(418,9335106447525364908189),(420,9335106447525834768546),(423,84628054382800728808906760),(424,138551150149788),(426,123153691844704),(439,9408893424920318804130),(445,628940642055360348704992313486),(453,1491011),(458,887298196832829572),(459,896305396087570564),(460,950348591616016516),(465,1459208065542299652),(466,1459212463857246212),(467,1099005867595505828),(475,954875284611965060),(482,103366958043227526810714191),(484,12027736546106405347334),(486,9408884439714182586569),(492,8191327264457945718919),(495,963883583378350214),(496,1035941177416278150),(497,1035945575865442438),(503,262473212563341868572330221634),(504,11363487112520941248532),(508,2810165),(509,9002984003701568995476),(510,609136927448722407158200049826),(511,314463368744842560120769683464),(513,2292130184724220264900957787332628),(523,66526896455708),(525,89464680084053315413131272),(527,15053020595190753755202),(529,923326993851793540),(531,932334193106534532),(533,12080390196),(534,986377388634980484),(535,119860593524899),(545,1842008532686258180),(553,534855084371945943980223701127),(571,217903744076384856869003640854),(574,73753035303679256004509896),(582,12618036865012607426579),(589,981902380739747986),(592,1531272257522401300),(596,1842030525603495980),(605,12617996333166656798742),(608,11363577188362450542617),(610,69823731201487537983512728),(613,999917878962077846),(616,1013428127551529110),(630,1008923978503233625),(648,27381252195),(662,102762974739760578751537172),(665,1148557009912430780),(668,139654890217658),(670,5152286701149998147341654684778638),(718,1044959372659728548),(728,1121518367436087446),(731,73753072152125359902728340),(734,129757942939812),(737,3456788386828252150479121184780894575161032708),(744,12581075788782494711816),(746,26297272838392927807021076),(747,89464347903039054343880729),(748,89464679944432381115809817),(751,1071984270166769830),(753,900803498021822473),(759,126451958227017),(765,117111478493331),(781,17613609726801645310645872814238875652),(782,130857387614409),(783,15089828501747556081668),(785,13503584177088541343790),(789,138554371571884),(794,11363577185613537116185),(795,13503584176538181550126),(796,1139538264241840292),(801,131407076245678),(802,139654017433774),(803,114852565098911132782813244),(814,93701159967618915289718806),(818,129359564235807841105625138),(821,84628017489329074735357972),(835,13872496543862660726837),(871,108203399286036679835312166),(874,1071984270166646959),(875,65289410570967669760229511),(878,765224242675664954822502250604131104853331659005936726954961609589433024739713030),(881,2531776929232029476406891715704034888708924344915905167410),(888,1144052860663316666),(904,140203706269886),(905,136904768676053),(911,17047715961),(917,76472860026247664137322526),(927,22972247214609227875139588),(928,1751936540138848260),(929,1769950938648330244),(930,1787965337157812228),(931,1121526065158439108),(932,1751958533056086060),(933,1823994134176776196),(934,9408852906269715513494),(935,7748447747163028619411),(936,7748766872050519959116362566647870),(937,255044061096568090691153240086),(938,17046446144),(939,3547445),(940,15237542059880044871702),(945,3514641),(946,3547409),(947,56831149707673279064043743775665086472),(948,26296534901074886576562205),(951,2629913),(953,3514649),(954,3547417),(957,3416349),(958,3514653),(959,3547421),(960,3547423),(964,3219749),(965,3252517),(966,54406311020664021645164574),(968,3350821),(970,3252519),(971,15385107023414891814932),(974,3481897),(976,3547433),(977,1769972931565568044),(978,2555846082366163931527589801771038),(979,1783483730447679532),(980,14942340130748496445506),(981,1121515609998917656),(982,9408812373322977501337),(983,1693419987324821589),(984,7969961830873688367239),(986,2531609),(987,160950945671151468505186172948),(991,2548009),(995,3547447),(996,1148557007630229663),(998,36574286156390378748157972),(1000,3579051193653321211912),(1003,11437373174605322436639),(1005,3547457),(1006,3187015),(1008,3318085),(1010,2150187984958800258232302042628102),(1011,14462706763836066160646),(1012,3285319),(1013,80273342496875),(1014,252563344724350999821138575364),(1017,3481929),(1018,3514697),(1020,262470492037476336092465086468),(1021,9408852906269245431953),(1022,14610298737421724516418),(1023,15053110685878018850874),(1024,756685010740740136),(1025,445696499770599206922379231262),(1027,15385107023414757572628),(1029,11400610303493494423572),(1031,108203214782563847118676038),(1034,1144051210187161672),(1039,900800198816596040),(1042,3514721),(1043,954843394345042004),(1044,80273342496832),(1045,1134987379439861884),(1046,1143994578694602878),(1047,11437373174605322534943),(1049,3481959),(1050,4990042282019735149658621567631494),(1054,80273342496880),(1056,3481969),(1057,8302007728900270194847),(1058,124826092412252981700476978),(1059,963850593599782998),(1060,819735405523927094),(1061,1035908187637710950),(1062,981897982155882520),(1065,93696104744499372399837215),(1069,1008886589873487968),(1070,810728206269186100),(1071,1134992872366907445),(1072,419247152002633912475140212974033521770502),(1075,1117012568181407864),(1076,75264118746180302954217619),(1082,1121530463204860105),(1085,9076798003793396162710),(1086,1022661787384861841762177138738),(1095,103366404595866019574505497),(1101,126033763704625420093005844),(1102,8560329705973257527462),(1109,8634089656273023344775),(1115,9408979014756333183182),(1118,810733700538114069),(1121,98964167204916),(1122,127006882062505),(1133,2576145825245690611175059018293273),(1139,123153423269953),(1149,1022571721747150195846537592854),(1151,113944505517494023846510599),(1153,124825059259460919339827222),(1155,344407298648350289697609408256735699042324),(1157,12654997893409333985302),(1159,8486403092793753395252),(1162,2089306092920198452034234164125716),(1164,1148557008100057247),(1166,2393557092557860909331686183059476),(1168,287233222164179615407499583508),(1170,7261870196599025378302320429162534),(1172,77078356160941473528201374),(1173,886400735498763035597200875593),(1175,84628054391824420939399176),(1177,77078356151936474907336882),(1179,8560262138234817019975),(1184,8560239617486827618436),(1198,287228385649131817761157406740),(1210,103366958002694580072947734),(1211,262468981064678267941168398340),(1223,812122821762973238486863740936),(1230,12544182333623846993925),(1235,7859209291242790887558),(1236,26599504284276740992450580),(1238,26599504284276740992434184),(1239,7932955736241568268438),(1242,11437512798288398827539),(1244,2150190453584585897409895756611588),(1245,7969714099905612546069),(1246,1148557009710989502),(1248,13503584176538181550119),(1249,76473560916982665657426068),(1250,1116972980930379896),(1252,11437512784544503349267),(1254,1148557007630352543),(1267,981901280825409620),(1275,981902380337037398),(1282,102770058257956385749114909),(1293,119989023840511190087385094),(1295,84628054391816724358004743),(1297,8121049153),(1306,103366958043230825345597513),(1307,1035927977974374454),(1308,103367511432038939215175702),(1309,9408812373322977894598),(1310,3383639),(1311,138552693104724),(1312,3383607),(1313,217896187293743957622208512008),(1314,2393542236369772647757286555721750),(1315,140203706269907),(1316,2810137),(1317,12617996333166656643094),(1318,11437512784544503603222),(1319,11437373172956055117855),(1320,12544308435513730736148),(1321,9408839395470833500310),(1322,11363716812595618291732),(1323,103366367693365725098336287),(1324,7969952822025367494789),(1325,93091568025196665124397081),(1326,11363568183911840456729),(1327,136899465838632),(1328,84120693112872),(1329,134702322122872),(1330,84116934918184),(1331,977347095474798656),(1332,977365239832772680),(1333,977347096280104984),(1334,35062649189963331958652948),(1335,11400380605617169367072),(1336,103669669072943054303297556),(1337,1148557009912398040),(1338,1121531562716569813),(1339,99516070953000),(1340,73752740110680898591785032),(1341,2941271),(1342,2548021),(1343,3416405),(1344,1049422284114690072),(1345,128097936998440),(1346,9003074081740625051817),(1347,84116934934568),(1348,74357498236005668642955430),(1349,106389051204313616998465563),(1350,65974992961560),(1351,9961593105315117785094),(1352,977365238221963328),(1353,84120693014568),(1354,1148557009576886460),(1355,136905640345652),(1356,9187586568371679338649),(1357,84116263829544),(1358,604184865207686419244234604676),(1359,3416373),(1360,92919001186358),(1361,10367592619970448998420),(1362,2793781),(1363,12581201904967103053844),(1364,70125667215701455227125784),(1365,3514709),(1366,13909367497517993443348),(1367,8302007728899599098006),(1368,3383655),(1369,6715326459403781218327),(1370,136347965653057),(1371,1148557008100319422),(1372,9408852906269245431961),(1373,10367606130769331109908),(1374,1139538264241643693),(1375,83571004416024),(1376,100062068219958),(1377,972894631594893460),(1378,1121530463204991192),(1379,11474397264393022095380),(1381,12138353934861957513224),(1382,9003056067342652514500),(1383,1121512861085368344),(1384,136892821962776),(1385,84628054130599149541924872),(1386,74357940935341591244529842),(1387,9187586568371679437001),(1388,6715317451105014849557),(1389,10921215642752396894246),(1390,1148557009711120606),(1391,8523620416),(1392,136905708339416),(1393,4464580491881843695638),(1394,2352977417162469306897847113949204),(1395,136353804632183),(1396,76171329700799479589470404),(1397,76170960756907506736398469),(1398,2793801),(1399,9335151507164628623556),(1400,1139538264241578148),(1401,11437512784544503603238),(1402,11437553318590417379366),(1403,75566866777478066511241399),(1404,3514711),(1405,2810167),(1406,1148555905367113890),(1407,1099005867595431973),(1408,76473634987712128990462130),(1409,12544182333624451244061),(1410,1099005867595169861),(1411,287228688618555550912372457492),(1412,83571273113624),(1413,117656133574742),(1414,77078245480481981489201327),(1415,8389402688),(1416,1024097),(1417,12544308436063620866068),(1418,1126036811544150194),(1419,812122821762932697843678519313),(1420,136904701427878),(1421,99136086609449551411879961),(1422,9297807599670038765609),(1423,11474298200596664598550),(1424,1121515617716666452),(1425,10367592635365759533076),(1426,12654997889560707645462),(1427,103064763441275221303656456),(1428,63475173286816934754680979),(1429,215421516141055859897210675204),(1430,2109588500407897883224606415044616),(1431,1040481),(1432,74357239914028594649227462),(1433,15348087403687419478024),(1434,129757942939685),(1435,113945538539667400341880852),(1436,103367511432038389324652566),(1437,67102393593621030745907350),(1438,84628054184646193696653329),(1439,8634116660276118233255),(1440,2292152472179321693110489315483668),(1441,102763306749625409193877529),(1442,999917878961578119),(1443,9076811514592278274246),(1444,1099005867594391589),(1445,8523409192380991725769),(1446,812120101089475198925517692953),(1447,9076811516241478590614),(1448,11437512780696078565398),(1449,17047486529),(1450,7379400237759766667285),(1451,11363577184513824161817),(1452,68010268423848631332905102),(1453,1878049428829929492),(1454,1121524412534292534),(1455,9002857884217955745829),(1456,99438428704291852191825940),(1457,56497139303274704194274439410517426196),(1458,12654988900505743933460),(1459,85768416796697),(1460,292188911588502819581324345364),(1461,2793753),(1462,314463368375831114154378469384),(1463,10957762314144546209800),(1464,84628054247701536751951879),(1465,17046446145),(1466,1148557009711120574),(1467,2080865),(1468,9334903777291634155541),(1469,9076798003793396162695),(1470,117655328268374),(1471,1121531562716471449),(1472,9408965512753745215647),(1473,2352977417163207073074155171774472),(1474,65289669037080275546341511),(1475,9408812373322977894601),(1476,59489889687644719326856261173129060390),(1477,103669226351078687398985736),(1478,84628054292732034997731336),(1479,9076843046387409543207),(1480,84628054391829918900232200),(1481,9076843046387410083975),(1482,9408884439712504553607),(1483,812122821762932697843544236040),(1484,812120101089506725772176728081),(1485,17282053251296826546201529867038933014),(1486,819742001116930071),(1487,16644022392),(1488,139654620708929),(1489,8523817024),(1490,8389599296),(1491,16912425024),(1492,9408852906269715611798),(1493,17046642752),(1494,100064081485878),(1495,3288670225),(1496,79169132568617),(1497,19275915527383199544317861489042161672),(1498,79169199677481),(1499,16644038720),(1500,1134986279256465449),(1501,8523849792),(1502,103367511432038389325045782),(1503,11437373172956055117849),(1504,299616552193149982704910614548),(1505,846786653983331405525146026057),(1506,139646433435713),(1507,17046642753),(1508,138546787590209),(1509,16912425025),(1510,109959283810345),(1511,9297978755151536250903),(1512,1130537662727880868),(1513,631423777607526361175199858847),(1514,119860593524800),(1515,16040902799),(1516,1144034165945630846),(1517,84628054328766330044620822),(1518,93696437024583479422345241),(1519,9408965508355497582782),(1520,74357498236005667501957255),(1521,11437553347727743967270),(1522,15089819494550180372486),(1523,1004420922859847710),(1524,108203214755541699262603271),(1525,84628054382809525573066757),(1526,13909241365938074451976),(1527,130857387352233),(1528,7932667473422172209182),(1529,11437841578103627202598),(1530,1148557008301383839),(1531,1139547609419669705),(1532,812120101089506725772310945817),(1533,108312969494662),(1534,84628054328766330044620820),(1535,1148555359033942175),(1536,76170185763930494244798588),(1537,15680200863405396246536),(1538,2109588490735310581555671108583432),(1539,999917878962077719),(1540,16912425057),(1541,5111771402567281864138860839272596),(1542,1148557009576632508),(1543,579421832775745762476176982148),(1544,9334620007630935343134),(1545,555397317357814415208252370261797075697668),(1546,16913465464),(1547,89464348038150891455676424),(1548,19948899517284195091136516),(1549,9261373541367982907558),(1550,2941239),(1551,217897093988108668594492219400),(1552,11474018942780788867080),(1553,2109588490735310590562870363340808),(1554,9076798001593969074199),(1555,108202698242201285109932073),(1556,119860593524848),(1557,1148557009912447198),(1558,968391031363379333),(1559,9002857887516692086932),(1560,609136625549358428175966994566),(1561,8560262142083443769477),(1562,1860020734655774742),(1563,73752444949314404689027219),(1564,138545982087233),(1565,16912228417),(1566,2064481),(1567,131407076245695),(1568,75264413921088933163139126),(1569,8191327264457543311495),(1570,136905774579814),(1571,1148554810553598168),(1572,9224480056518695936178),(1573,7895918079571503816727),(1574,139654017458350),(1575,6715155322618612350999),(1576,1148538315999994054),(1577,11437274089914821238809),(1578,108207678930658481849253926),(1579,75264709141079201391853694),(1580,9408961004756541432034),(1581,1076486768202145926),(1582,1076488417469587590),(1583,981902380739747991),(1584,8302034751047723458720),(1585,8302007724501753921695),(1586,9187451443338951557268),(1587,77078356124919273377595554),(1588,103371385356380809277882438),(1589,139649251549224),(1590,1139548161054310573),(1591,124825391341390493196632137),(1592,63778253305456582278062212),(1593,232759326963799318555384815636),(1594,12544321962255732875284),(1595,135805256892580),(1596,756671264898752552),(1597,92365486825512),(1598,1008898683091558440),(1599,136905037242564),(1600,9076770979996407218326),(1601,1121523314097315975),(1602,10810269458237556883522),(1603,103669742931986839857840166),(1604,1008926177527193756),(1605,314471832295639664529508581396),(1606,1148557009912316094),(1607,15033425985),(1608,118211795820692),(1609,1008926177124515936),(1610,262470492037476332790507159556),(1611,84628017489329076144701465),(1612,1121531563521802441),(1613,129660541019333776495550486),(1614,84628386437726844896854036),(1615,959382182840967316),(1616,1121531563521679513),(1617,1139547611432820889),(1618,2352977417163207235222985291218964),(1619,287228688618555566307414523933),(1620,77077212210581484134981782),(1621,1139523965959733272),(1622,1148536116774953113),(1623,7969930299079226622085),(1624,557140121031335525053537443990),(1625,93091568137790504300855325),(1626,8523368657784919343254),(1627,1067452079008948356),(1628,1148548761964232863),(1629,70126220906306276448305288),(1630,139654017433777),(1631,1148557009576493229),(1632,9408979025201894645919),(1633,8302034751047723122833),(1634,8783305932520993448434993025302550),(1635,73753182904654541010337960),(1636,9002984002601856114836),(1637,1139514621720789020),(1638,1396180210076278806),(1639,140204444549336),(1640,136905574113496),(1641,1121531563521925336),(1642,999917878961954963),(1643,124825059259460919809728537),(1644,9076798002144061571207),(1645,1139472281932865557),(1646,8191327264457945768071),(1647,1121518367436087431),(1648,2793783),(1649,13872496542763149099063),(1650,7822320299543273734169),(1651,1067469673342738564),(1652,16711999704),(1653,4503234731599910820776388678795406),(1654,9408852905718818726041),(1655,9408965512754081022158),(1656,9408965514403348463822),(1657,70126220906298579530875015),(1658,1130525566757953671),(1660,1117009261793714201),(1661,7822122094977765023765),(1662,1099005867930976420),(1663,15385107008019447037972),(1664,140201759989950),(1666,65289669010057028514816133),(1667,1121531563521802409),(1668,232759024658503399257558917151),(1669,93696437024588977114882070),(1670,2393557092557860909349828527595540),(1671,1076477972109123718),(1672,2454463750953809558968432324689940),(1673,4990047236500344315685013342699654),(1674,103915929854108),(1675,1139534414205222940),(1676,119687567288493311217205314),(1677,11363577191111095369757),(1678,16912425073),(1679,17614096571487847391846150224063021060),(1680,9187586568371679535305),(1681,1148557008301646014),(1682,9076870068535266394151),(1683,963883583378350217),(1684,3456788386828252150479121295447848218536230916),(1685,17282053251296826546188019068156821535),(1686,9408965504507408007327),(1687,93998336402091954316001318),(1688,11474343214599618478088),(1689,93696104915640006664953897),(1690,93695551328666361425813529),(1691,84628054382816122173046792),(1692,15975276698345052209160),(1693,616563660990074482535658275016),(1694,886400735498763035596462563379),(1695,89464348038150891925479432),(1696,108504892776592999338098761),(1697,124825059259460919339827225),(1698,9187491977934352736390),(1700,2150190453584401461496005454520324),(1701,1148557009174192350),(1702,126033652970117782307250201),(1703,544988335832481822),(1704,120897230973367289347948574),(1705,6004321182859828938078344638955526),(1706,123708883836992),(1707,1139510767725756444),(1708,9076843046387410583591),(1711,544992735355641876),(1713,28867958020458762706045726030857752341798705135639),(1714,991339),(1715,9408695262138332397718),(1716,1148522920622260288),(1717,14610330271413866733609),(1718,1139520663330553884),(1719,139103321325596),(1720,139095737892892)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614025,get4 s2614025 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614025 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170c1b186df0631 0x87e15081d9057a 0x7e469987050b9d 0x8bc044825a84d3) (w 0x14444228313067e 0x10c410f82c104d2 0x15dc0a9841f073a 0x6ac0ba86dd0ae6)) (q (w 0x845588a3d0206 0x2f9406784850542 0x1de43a087cb0f06 0x2fc3a1875f000a) (w 0x1c0c43e4089839a 0x40e16e82db03f2 0x1b2c0a78089093d 0x29fc3b287a10f8e))) (q (q (w 0x213c42b87f510a2 0x1046af86850d4e 0x23fc42c875702e6 0x121426d87af0542) (w 0x94a044c04302ca 0x192c4cf414f896e 0x18dc1608af3042e 0x1ffc11a8313062a)) (q (w 0x20fc1508511108a 0x9cc39a862282a7 0x54c0fc8d330b9e 0x10c42198739029e) (w 0x15a468c849f073a 0x20fc044856d0ade 0x357c05f8be50e8a 0x1f1c0208043039a)))) (q (q (q (w 0x2104558885114fe 0x21643ab817310aa 0x1a14353884f0042 0x136c3d782a111fe) (w 0x2802044c165090a 0x1afc0a7c8cf0aae 0x2e920a9c6e50e1e 0x173a044c0890e5a)) (q (w 0x964113416583f2 0xe8c3f0878e82e7 0xe401f83f504fa 0x42258449097e) (w 0x9f401f84be8073 0x1fe43c783c100ba 0x325400080390f52 0x22b2000c5750af2))) (q (q (w 0x230c39b898505e6 0xfe0448043025e 0x2b7202ec7031089 0x2722097c6bf0c7a) (w 0xaa402e81758202 0x9400f822280bb 0x268a0d5c9b50886 0x55c3f642179796)) (q (w 0x1cdc50c849f0046 0x1f5c0ba81f703f2 0x1f1c0e6868506ba 0x12fc4288a7f10b2) (w 0x213c51e84db020a 0x87e24286a70f5e 0x2a40ba83610dc5 0x15e42bd80010ff2))))) (q (q (q (q (w 0x28f408284bf0aea 0xa5c69f40018046 0x17fc02b88791332 0x16b420284070382) (w 0x2f544c88a9108de 0xe744cf85431132 0x1f1c0e680010aa6 0x41425f89970772)) (q (w 0x28f442b87f5090a 0x1ebc42c87a1109e 0x87c34286a709b6 0x159c6af85790aea) (w 0x87c4cd849f0736 0x357c4288a7f0d0a 0x1ebc26d85750af2 0x9f2000c217090a))) (q (q (w 0x85e0fb803d807a 0x41c0fb803d097d 0x7ba01ec7890e86 0x224461421f8c4e) (w 0x1f740fc83c8845f 0x1e443ef82170356 0x104c20e8c130746 0xb3c1978a108357)) (q (w 0xa1c39b822703ae 0x1444422829f054e 0x73435384430e96 0x8c1cd869b0172) (w 0x233c1ab8d2c842f 0x85c05e8175116a 0x1a9c34286e50aae 0xf0442c87a10f8e)))) (q (q (q (w 0x1ebc4278a3d12ea 0x239c1f4848509b6 0x1a1425b81ab178a 0x1f1c0e684db0d4e) (w 0x214453f88590f42 0x14bc20e80230f5e 0x19845f98710842f 0x7e40b285cd0c5a)) (q (w 0x16f42d98610846b 0x75c16786fd0b82 0xa9c16982870442 0x8d42888845053e) (w 0x1a6c05c8ab10d96 0x29c3a584430736 0x159c3428023039a 0x21643d087c70082))) (q (q (w 0x28f426d84bf020e 0x121435387af109e 0xd22129c3e50086 0xa340c382b1011a) (w 0xb6411b888906ae 0x173413e866100ce 0x24e434d80b903f2 0x75c137408d8482)) (q (w 0xb4c14382210562 0x14442d98845054e 0x23e40db808d142e 0x1e1c12988b3141a) (w 0x1d043a5873f02c6 0x29c0838b2b0886 0x14bc10b84bf01de 0x1a1420e84130a56)))))) (q (q (q (q (q (w 0x73426d84850d4e 0x22402085670086 0x28f442c87a10f8e 0x2e43d7884f1562) (w 0x236011839b0d36 0x7e43d2839d0791 0x2a44da84bf0042 0xf43f480030202)) (q (w 0x2342be8819103a 0x136c24286a70d0a 0x2240208043039a 0x28f442c87a10f8e) (w 0xe01187af109e 0x154c2a187371851 0x22040da814c811b 0x2a645288ef0a42))) (q (q (w 0x1d9c02b8067011a 0x3bc053873f07ca 0x10442258039097e 0x1b2c0118003088a) (w 0x121435384b1093a 0x21643d081cd09b6 0x215c3fa884f147a 0x46af80b90f5e)) (q (w 0x10c0208089007e 0x1214342849f045e 0x1ebc4288a7f09b6 0x30a2001c7211792) (w 0x23635f8add0c76 0x265c0dac5531332 0x5cc3254217934a 0x27043d382171ad6)))) (q (q (q (w 0x211413e82a703e6 0x1d143a085110f0e 0xf041f383e90886 0x1074295852f0356) (w 0xf440c883b0afa 0x28f42b381cd090a 0x5d41ab815282e7 0x8c2b38173017a)) (q (w 0x6ac6a84153934a 0xf1c4ba89b5000a 0x121425b815303f2 0x160118a3d039a) (w 0x77c12b825502d1 0x6b40da8d6b0442 0x9f402b80670152 0x21141f282a705a6))) (q (q (w 0x14ac29785310e7e 0x1e1c2be841d0826 0x1d043c288190a22 0x2cac01e84430e8a) (w 0x8d407780a7020e 0x12c424e8005097e 0x28f42b381cd090a 0x2e44d280231562)) (q (w 0x150c2a98bd4800b 0x15c03380a9007b 0x29c39f83e50ece 0x112c01c84bf01de) (w 0x127400284450822 0x28f40e684850962 0x932002c0230172 0x90404540238482))))) (q (q (q (q (w 0x22e1208aea8073 0xd02053c2410689 0x90457440a98482 0x5a6120836e82a7) (w 0x2f4a0b9c2410691 0x90400641ab8482 0x4e1208012801b 0x303a00bc241002d)) (q (w 0x90463341ad8482 0x85e12088aa836b 0x127a117c241167d 0x1a143658485000a) (w 0x1e843e384db0d4e 0x214453f88590efe 0x210442b87f5109e 0xc00087af10aa))) (q (q (w 0x224379803f1abe 0x610a812d0082 0x1ac10d8be30511 0x2e8a002c1cd0e8a) (w 0x85400086f30006 0x439c83090003 0x61a01fcba70003 0xdd4020c71117ae)) (q (w 0x2263948a0680d7 0xfa096c00d10b9 0x3024001421b8e5a 0x854000803f0436) (w 0x3400b88488003 0xfe00b882a8007 0x11d42378217001a 0x5c009884a8437)))) (q (q (q (w 0x154c0468237801a 0x10c44942418a86 0x2ab434340438002 0x1a144ac88990196) (w 0x94e15088fe849b 0x4b600b80130259 0x95e00680171001 0x33c12cc5571175)) (q (w 0x9b6541840a84b7 0x26441dc839b00ae 0x121424f888f02ae 0x263405d84db0d0a) (w 0x21e403c826c84e7 0x26441398139034a 0x223c1cd83b902ae 0x1dd453f8a3d093e))) (q (q (w 0x2164428884f01fe 0x2ec17887af12e6 0x16842b485251abe 0x1a1436584b1093a) (w 0x2264000893f131a 0x121435384db049a 0x23040628bc080f3 0x226403c89970aae)) (q (w 0x2e9c26d8685090a 0x9361bb802280f3 0x9b633a82af1251 0x43c0498ceb030d) (w 0x128c06782ba8127 0x29943d7885114fe 0x12145d380790612 0x1e600084db0d0a))))))) (q (q (q (q (q (q (w 0x9ce4ab80cb112d 0x9d644680cb11c1 0x10e17982f10085 0x1442143c73900f1) (w 0x180467e42898952 0x34009803e8517 0xa365e58078807f 0x259203dc51b00f5)) (q (w 0x2132148c8a50196 0x1afc56e863b0aa6 0xac655f8078852f 0x29fc25180c5051d) (w 0x121403c87af10a2 0xac615884db0d0a 0x10215ec3c1097d 0x6ac01186bf06e2))) (q (q (w 0xb4e1bb8ca88083 0xb4c0b98c6d0081 0xc26372869b036e 0x439b82fd129d) (w 0x25aa158c2b100f2 0x2252188c8ad0196 0xc4e45e888b019e 0xc5635f83771619)) (q (w 0xaf2020c2d30081 0xac446142bd820e 0x1cdc4a742b180f2 0x33c39b8d70862f) (w 0x128c14682870562 0x1e43d7885114fe 0x1e624284db0d0a 0x253a143c54b1925)))) (q (q (q (w 0x2afc44c428d85ee 0xc660008a648563 0xcbe34f81e30515 0x234a19fc0011535) (w 0x6bc47243418e6e 0xd260d988e4868b 0x2a1a1b5c1bd1181 0x2fd446f436d8002)) (q (w 0x25ca1b7c953127a 0x2b8a1c1c9590086 0x116c385438781fe 0xeee1f184590747) (w 0x26f45ba845f0b3d 0xf262a58bd48783 0xfa62c9859b17a9 0x22b2208cad9112d))) (q (q (w 0x1e32209c8d3018a 0xe1c44c441581f2 0x282a1c1c0790706 0xc641c140898112) (w 0xe0e07c88028633 0x12144c480d71aad 0x1cb444b84db0d0a 0x1ebc4288a7f0086)) (q (w 0x10c1c188948087 0xc6404c807915c6 0xe1c55f83188087 0x324a021c0790086) (w 0xc2206bc5930b36 0x254c46f83098b1e 0xcfc08282fd11fa 0x44738ae301de))))) (q (q (q (q (w 0x26418c80430e5a 0x10e18c88c300f2 0x265a18cc58f11c5 0xe0e04c833f91ce) (w 0x10c3e680cb1131 0x2afc20cc68509b6 0x2b8c07c8d4e883b 0x1e404c8419083a)) (q (w 0x80c3968418883b 0x1d5c1508d1b1116 0x10641c187af10b2 0x1e420e83870086) (w 0x26406784168407 0x95460c43878086 0x9c416184a5004a 0x2144080875714fe))) (q (q (w 0x338c1298ae310b2 0x12141c3836d0542 0x1e400084db0d0a 0x80c09581cd0086) (w 0x4439b883c8003 0xe0a03cc0150016 0x33c1a080010556 0x95a000c0430002)) (q (w 0x4c00140438026 0x121400084a28007 0x136c3d7885114fe 0x2f1c4d280018d0a) (w 0x155c18940018002 0x94e19280228407 0x1b5a12bcba30001 0xe7c68f42718a36)))) (q (q (q (w 0xd061c687f88557 0x6000872104ad 0x77203dc1bd00f5 0x155c4a5425784aa) (w 0x266c511800086db 0x344c2f040018002 0x177220bc605070f 0x31445744198642)) (q (w 0x29ec4ba441d91aa 0x236406288b2883f 0x233406288a48867 0x22d4062888c8887) (w 0x112e0f08af0888f 0x1136085810f1389 0x306a227c5d10949 0x1afc30383150c7a))) (q (q (w 0x2dac3354205840a 0x223a22cc485094a 0x3fc09a446d990e 0x14860cd8b068a23) (w 0x149645788d5083a 0xaaa295c7970f81 0x10fc31541018202 0x402297c5bf0b76)) (q (w 0xf144ba83ed0ad2 0x1ad415e83bf146a 0x34e440b4101890a 0x3140cd8458857b) (w 0x16ec0198ce6878b 0x7fc17043ed8b7e 0x155400b4531878e 0x1c9c4ac45758a8a)))))) (q (q (q (q (q (w 0x129400e85d08b3f 0x7e00f84a4803b 0x170e3b58a411999 0x190438a45d1960e) (w 0x18565c5888e8c27 0x54a30cc60f1a41 0x1b945c04623876e 0x18de3f983f48c67)) (q (w 0x1a0e00082f1130d 0x22b236bc731140d 0xbec4c546d98e62 0x1a0a36ec7250db7) (w 0x1c944d0468385fe 0x1b8631d8d4a8dbf 0x284c2d9860107d9 0x2e7a371c9db077e))) (q (q (w 0xabc01146f58002 0x18040b98af1059e 0x284c371812f0b66 0x17542b383bf03c6) (w 0x235420e819b18e6 0x276c55a8a310aae 0x13745048931093a 0x1b8e5178a63115e)) (q (w 0xd5c2df86711379 0x14944d48ccd0736 0x22bc46a819b083a 0x1dac0f1860d1482) (w 0x66c639866b0ace 0x28c42ab88d5083a 0x298c51786e3156a 0x268426e80ff0dea)))) (q (q (q (w 0x12145048a93115e 0x1a0e0008683042a 0x1a0c371c73b1451 0x1a0e00089a10002) (w 0x281a37ac7251455 0x1a0a37bca0b0e32 0x1cc44b5468385fe 0x25bc382c9590e07)) (q (w 0x34f416d47298d06 0x205c40987c71066 0xd5c31686b512ea 0x1cb635b8c8d15ba) (w 0x135439289710b4a 0x1cec4b2851912be 0x154c096473d81fe 0x316431d812d8a86))) (q (q (w 0x1d7e4b387438b66 0x311c54988950e7a 0x1c9439d897112ca 0xbe44ab8215090a) (w 0x44b6868f0c16 0x1a0c394896b12b2 0x103c22883e28d07 0x14ac5df47298816)) (q (w 0xa3614683108e7b 0x1d963dd8aab1625 0x1ec46a47678982 0x346a03dc0b9019e) (w 0xa845818779954a 0x1e0e24d8b148eff 0x20aa3c2c1f105b9 0x342208dc11b0242))))) (q (q (q (q (w 0x402090c57106ba 0x20144048a3d0fe6 0x32c34687668203 0x774012801c8ecf) (w 0x8e200ec7490f0e 0x460a478984d6 0x1e463468ca48f1b 0x28223c9c3711675)) (q (w 0x20c449547978e5e 0x1ea60c881348f4b 0x1f023d7c3570711 0x1cc451647bd900e) (w 0xbe43c647cd8e3a 0x1ac435a89808f9f 0x1b64181878c8fbb 0x1f8610a8001151a))) (q (q (w 0x1fa652b8afb105d 0x1f843fcc3031161 0x26123ffc78d0fc3 0xcd43b388038e62) (w 0x9ac00e48098d06 0xcec31a8bbf05ba 0x1d9c3b2852b065a 0x25cc35a82a101fe)) (q (w 0x85424287cf1012 0x1a0c3ff80cb0d1a 0x6441ae8a44803b 0x2efc1be8b0684d7) (w 0x262407f87670a56 0x32c00e89a305f2 0x1a0c34684850ffe 0x182c667401d8f1a)))) (q (q (q (w 0x2a323e7c5231166 0x1e223ffc2150002 0x15c468648098676 0x207607f8b069033) (w 0x33c220bc6b9082d 0x13743f0482188aa 0x201a00ec78d003a 0x2bec51c478d8d1a)) (q (w 0x1f860828571105e 0xb6a403c60d1729 0xa8434684850f7a 0x20ee4858a389073) (w 0x219a41fc7251461 0x2352422c5430aa6 0x150c43348558aae 0x276c535855318c6))) (q (q (w 0x7fc1e3847690af 0x18f41bb8b74878f 0x33c42a48658d7e 0x282400e868310df) (w 0xd7c41c487d8002 0x202c68d48898d6a 0x22ae2ab88d51017 0x20e635a835d1071)) (q (w 0x230e0008aa1115d 0x21f446182a11155 0x74341868d090a 0x61a43ec0011412) (w 0x6dc42b48ab88c6 0x1e4242bca09115e 0x33c40548c38736 0x202e346855711aa)))))))) (q (q (q (q (q (q (q (w 0x410a887d1519 0x29c65f802290fb 0xb4e34b82d30f26 0x2a3443e80010dc5) (w 0x343243ec001042a 0x2e82468c6ad0af6 0x282400e898717ea 0x155c00e48e78002)) (q (w 0x149247fc0011412 0x23fc47388f501f2 0x21f4095868d090a 0x437180010d06) (w 0x205c3ab84c091cf 0x31cc59c883b06fa 0x3fc15086b50196 0x346c3da8c9686fb))) (q (q (w 0x282247fc2a10336 0x242e15084851016 0x242c488c1a7160d 0x1a3424288e701fe) (w 0x21f40658001003a 0x674583487d8d06 0x443e89a0833b 0x222607f888891cf)) (q (w 0x250e085810f1051 0x32c4d4c3031159 0x26024d5c8e70d06 0x14742d649b185f6) (w 0x26ae39289aa936f 0x26124e0c9a911cd 0x1a3453649c985f2 0x270444489c89447)))) (q (q (q (w 0x26ae47389ab0d06 0x270617c8303112d 0xa4d5c7251355 0x260431d85430aa6) (w 0x1bcc4c5897f1882 0x29162b382f9144f 0x295e06580f91445 0xe6c2d7889b0f49)) (q (w 0x22fc2de85bb0666 0x6ac2ab862703c2 0x238c35b862d1982 0xbe44c589051882) (w 0x1ac452b819f0c16 0x1a3c3798567148a 0x239c4d589c10196 0x1ea20cfc683003a))) (q (q (w 0x2fd447845af81f2 0x25fc18c8a268f4b 0x2c1a18cc2f91316 0x12143d4c0f90322) (w 0x12e2513c0cb0d1a 0x1ac4522c3bf16ca 0x67c513831914af 0x1a3424289c10196)) (q (w 0x26ac00e88e70d06 0x262c35b8d06833f 0x2704095852305f2 0x12741f2819f0b42) (w 0x74473868f0962 0x1adc30c419f9356 0xbe44c5897f12f2 0x1cec4e446198d1e))))) (q (q (q (q (w 0x26ac0cf861914c7 0x22ca0cfc01d11ce 0x80c1484a658606 0xa5e2a1829694f7) (w 0x1b4c4528a838b4a 0x299418188a70c0a 0x2362543c68f188a 0xc0c53d4a91819e)) (q (w 0x183c44f4a7b8572 0x2a6e53586d30606 0x222c2de83331185 0x155c305862703c2) (w 0x2294660858f0356 0x1fa4181888d1122 0x1adc54d83bf14f6 0x42428a8714ca))) (q (q (w 0x2b72461c2a10d1e 0x2234655859b0c76 0x2dcc4614a659116 0x1a0c00e88e7033e) (w 0x166c0d54a7b9356 0x29c37f8cab0c4e 0x32aa550c8910dca 0x2a841bb8c8d0b36)) (q (w 0x2234550c6b70d1e 0x29ec1818aa59116 0x1214461877f0fc2 0x1ad44d588e7003a) (w 0x230e341819f0542 0x23fc53dc55711b1 0x1a342428910955b 0x2832488c0ff0196)))) (q (q (q (w 0x2efa556c911155a 0x26f455fc3570f7a 0x159c55686b71593 0x67c46180cb06fa) (w 0x1a0c34684851356 0xf2200ec8e7003a 0x2104325419f8abe 0x230e2b78b688793)) (q (w 0x239e35a80cb0d1a 0x1ad4065868d16d1 0x159c55f870e9357 0x2afe37286b71356) (w 0x2b66065868d090a 0x1ad456c88c31349 0x1b2c17c8c4f12e6 0x230e065868d042a))) (q (q (w 0x2c1c5ea818b18c5 0x15ec47285530a86 0x1a3424285191356 0x75c5b149ab8196) (w 0x32c346892095c7 0x85462789ab1322 0x1ffc46189970d96 0x2ba634182f912e6)) (q (w 0x18e420b8007076d 0x18e60eb81f10516 0x16cc575c63505ba 0x266430287650a56) (w 0x12c424e89ab15d2 0x265c065868d0d1e 0x85462787ff1186 0x25cc15086b50d96)))))) (q (q (q (q (q (w 0x2692461c68305f2 0x25cc62788c3157e 0x1a343ff80cb05f2 0x1b2c24282150d06) (w 0x230e0ed8d288fff 0xf1a55fcb250979 0x9a425c4107820e 0x1ab45208a3d1562)) (q (w 0xf1e57c84b884d3 0x2c0a553caa70945 0xb02574c7bb1556 0x34cc1b188c31ac6) (w 0xa843e387a10eae 0x14555801e8583 0xb1411082230f76 0x1e6c69983631186))) (q (q (w 0x1a340e6878d0f82 0x26d2002c1f90542 0x180c54c401f8f7a 0x1341ef47bd8d72) (w 0x2c64472845b0a7a 0x20ec0f8835706d2 0x1c0424284b1157e 0x118c1bd48c38d5a)) (q (w 0x2c621bdc63f08be 0x9fc14182850a7a 0x414472837b0c8a 0x1b4c0a181491186) (w 0x16842b785fd0296 0xa8416887010962 0x1a3c4cc87bd0d72 0x265c28e8cd286f7)))) (q (q (q (w 0x1a3c4cc86b906f6 0x250433a8b2886f7 0x1c403b86d31052 0x147c1cd814d0c12) (w 0x205c51a8991093e 0xb044728345101a 0x15bc55f80ef020a 0x2264356868d0572)) (q (w 0x33c46080b903f2 0x73406887410f96 0x1214150893f020e 0x1bcc06782bb017e) (w 0x1ffc44c837b0d1e 0x1a34242801e8583 0x2014251401f8d5a 0x141df8269068b))) (q (q (w 0x41c0fc82c1003e 0xa8444c893f06f6 0x1ab434687ff090a 0x7e2348b98800b) (w 0x25ca160c6bd1309 0x1444c837b85f6 0x14f63048c46800b 0x1f141ce8d19078d)) (q (w 0x41c579849f0e8a 0x121415081f90202 0x4061df86b10d1a 0x2392083c6b71945) (w 0xd5c2b3859b1a12 0xf1e372870d15ba 0x1c3c23383570201 0x18ec22f8999133e))))) (q (q (q (q (w 0x1b9417d8973078e 0x2fc08389910d6e 0xaec3ff893f01a2 0x34606788c1033e) (w 0x1c34080c45f1379 0x159c68443c78dca 0x1c3456e88e506ae 0x1f2e372863d10ca)) (q (w 0x14dc387831d0d01 0x189c5ea80230a6a 0x24243478a95181a 0x2302461c6b70dca) (w 0xc9c05382c315d2 0x16cc62c863b1186 0x25cc15087cb0bfa 0x2424346848505f6))) (q (q (w 0x5944b947cb8d6e 0x1c2c387862d02d2 0x28f455884b90ace 0x2a5431384a3100a) (w 0x1ac43728909090a 0x2ac463482349533 0xb0c3d98a41147a 0x1ac417d89730542)) (q (w 0x26641df8a99064e 0x34408389910f96 0x226449f89a50d6e 0x1a3c242868d000a) (w 0x592002c1cd0ffe 0x26f431685671a82 0xefc35886e50e1a 0x41e180895881a3)))) (q (q (q (w 0x1600282359132 0x2c623e5cd0f1861 0x2a6632283df04fe 0x2cf2574c06710f1) (w 0x64c48e4afb834a 0x1a3439e4b0d81f2 0x86409b473d8196 0x2afc40b86350eea)) (q (w 0x3fc1508a390eca 0x2c96065868d090a 0x2c6251cc2bd1471 0x88c595c3b903e2) (w 0x1ee451e879d0972 0x1e546b54b398f66 0x29423cacd53044e 0x1e543cd8b3b94fe))) (q (q (w 0x121459c8b570546 0x3f459285c50d1a 0x1e5606580691472 0x12a409b81030ed5) (w 0xb7431a81d90432 0x14ac3b2836306ce 0x121407f82a10e7a 0x40e065868d0d5a)) (q (w 0x348210ccb3b0ed9 0x40c59243638c06 0x2d5c1518d6a8207 0xd9e3d08757044e) (w 0x40a254c5191931 0xaf44ba41038d5a 0x1cf62a18042857b 0x1ab407c857b1471))))))) (q (q (q (q (q (q (w 0x2ce61c682aa964b 0x259c4ab891512bd 0x2da43298abe922b 0x2cf624280ff03f2) (w 0x3e42bd818d1239 0x62c2d64b3f8d5a 0x2dae631812c96cb 0x15ee2bd83691075)) (q (w 0x8e2586c5711619 0x1d9c31a81f303b2 0x14ac3b282dd05b6 0x1ad407f82a1161a) (w 0x218211cc0cb0d1a 0x3fc56c42338466 0x24fc081823895b3 0x230a11cc7ff000a))) (q (q (w 0x52c31d863d014e 0x9825b9c9090b66 0x1ac45868b690ace 0x6744608b731332) (w 0x31fc3214b8b890a 0x18940cf843d1a2a 0x166c1f4870d181a 0x3e4472826106ea)) (q (w 0x2b7c4d286e51716 0xae4347823912e6 0x8e600280cb0d1a 0x1a42d685191321) (w 0x1dd443c813708e6 0x2f54406818b0332 0xaec2a184a3160e 0x2d5a1f4c9970aa6)))) (q (q (q (w 0xe6c0ab8aff054a 0x17f42d984a5097e 0x1dac4cc8a7f147a 0x15cc09b82bd0eda) (w 0x263424287651916 0x1a435680cb0d1a 0xb9c2c688aa9717 0x176c6418b191532)) (q (w 0xefc4cc85fd0b66 0x4ec25c818b0772 0x20344028775147a 0x22ae25489910962) (w 0x17f42d98aff0f29 0x22ac252839b133e 0x2e2c0778b2511ca 0x25cc254899100d2))) (q (q (w 0x1c04356893f0206 0x1a3c3ff8239132e 0x121434680050196 0x26e418782c28f2b) (w 0x17242e787510cc2 0xd9c419886b03b2 0x205c4098af90eae 0x266431783bf0972)) (q (w 0x12941cf87450f2a 0x1a34242899f1156 0x40c4b986ad0e02 0x3cc07e80ef131a) (w 0x1a459288e51716 0x8e44cb84a91322 0x32c3ff893f0d1e 0xaac5d9430f800a))))) (q (q (q (q (w 0xc3c2bb8573096e 0x1a45c580fd01e6 0x1a3c24284a91322 0x32c346898d127e) (w 0x8e44cb87ff000a 0x16cc5718b568557 0x266454f8a7f0bfa 0x4dc15e86590eda)) (q (w 0x12a44c880691472 0x1a3449f868f090a 0x265c3ff80050196 0x159c1f4430f8472) (w 0x1a3449f8485061e 0x8e43ff80050196 0x3fc07c8c10861f 0x1411c82ab061e))) (q (q (w 0x1406282ba8473 0x1744b942ab95be 0xbd41ce815707de 0x29fc51e84a5097e) (w 0x1a409b876d0ed6 0x15cc254852b1322 0x121456f89971916 0x176356898d0d1e)) (q (w 0xee44b987851631 0x290451e84bf05ea 0x4dc15e876b1332 0x265c254899100d2) (w 0xaac02e86530e46 0x24fc002868f090a 0x8e44ac899f0ffe 0xbd44b9405d8d5a)))) (q (q (q (w 0x1402e82ab81fe 0x102202ec23912b2 0xe6c02b887908e2 0x127c13e8afb0c12) (w 0x29fc3ce87731322 0x1f0c3e283b9077e 0xb5c170878f0f82 0x25cc29881f90e96)) (q (w 0x2dcc31389991ad2 0x26343ff893f090a 0x332c54a80bb0192 0xd5c347823912b2) (w 0x314460819f078e 0xc3e02e89a5000a 0x159c4198c5515b9 0x33340fc883b0f86))) (q (q (w 0x189c4cc8d6912e6 0x194c326864f16e6 0x2a541e38357061e 0x3144608ccb033e) (w 0x1ffc49f80050d1e 0x1744d2823912b2 0xb5c127888e861f 0x17c4b986b502ea)) (q (w 0x287c09b837500d2 0x1f1c3ba8a3d11ca 0x2034402819306ae 0x128c5838445078e) (w 0x12140ce88c1033e 0x5cc461419d931a 0x52c432824f8c76 0x67a1b3c9090b66)))))) (q (q (q (q (q (w 0x2cf45b382610b36 0x98658688e5123a 0xddc0b98cbf0355 0x159c13043e9937a) (w 0x23941b3899907d2 0xc3c0ce864d161a 0x1ffc49f80050d1e 0x269411c89591212)) (q (w 0x2c8c09b419d80ba 0x1214254899100d2 0x2304062893f0d1e 0x93a130c9970aae) (w 0x159c2d98add025e 0x1a415e8a391332 0x98432684a91322 0x265c2ab88c1018a))) (q (q (w 0x143478485033a 0x256448487ff127e 0xaac02e89a50472 0x17611c8959000a) (w 0x4be02e86b70ea9 0x1dc40318baf1805 0x62c0dc813510f2 0x674631803c833b)) (q (w 0x2cfc4c888e50a32 0x267c46088db018a 0x3fc09789970aae 0x26944cc897303f2) (w 0x17435b86b90d7a 0x266c3ff8005127e 0x26442fc899e800b 0x1b4c546851f00bb)))) (q (q (q (w 0x142f3868f0d96 0x17b44cf412f9132 0xafa11cc93f033b 0x1d5c49f813b043a) (w 0x25cc40682f90eea 0x5cc4ac8ad91606 0x18f406288c3064e 0x52c5b388c10c76)) (q (w 0x24242428b730b66 0x2b644b9421d800a 0x8e417f82f912b2 0x2b7c4d2821d1332) (w 0x2baa097c005025e 0x12c424e852b0eca 0x32c34685b30d1e 0x313c10ec6b50542))) (q (q (w 0xbfc17c895912e6 0x2264365805d127e 0x1b4c4cb85190a3a 0x1a3c002812f0bce) (w 0x26642f5899e80bb 0x265c28c899100ba 0x179c347812f0da6 0x97c0f7405d800a)) (q (w 0x1b2c0ce8a8c825f 0x1411cc6b91332 0x26ac4c8424f80ba 0x32c47389971446) (w 0x67449f82ff12b2 0x266435b89a5000a 0x25cc12780ff0d72 0x8a002c05d0d7a))))) (q (q (q (q (w 0x3564111405d8122 0xa84082857a8123 0x16e410f85be833b 0x7b42df421f8d2e) (w 0x150c6144223875e 0x986631873c849f 0x2842155cbcd1289 0x1772187c94d0bee)) (q (w 0x79414543678c7a 0xebc49b43ef875e 0x102642b88f4875f 0x282213cc2790da9) (w 0x155c20e44718aae 0x193c69782dc8a63 0x3314402457b8ca6 0x15ee2bd84a3101a))) (q (q (w 0x5c0068013103d 0x18d412b84c08b73 0xafe3da82be84af 0x29422e4c58d1961) (w 0x17dc4cf464f9556 0x1d560028bb68ea3 0x6222fac5f5133d 0x8bc1b3418981de)) (q (w 0x2bba117c6bf0046 0x12645ea87658752 0xf3411782b50d02 0x16cc1f788290896) (w 0x266434b88070d7e 0x2694372899f0bd2 0x24fc2fa89910eaa 0x42f389090ea2)))) (q (q (q (w 0x2332002c0051342 0xd6402343ef8336 0x1f1c69981fd136a 0x2a9c40681d903b6) (w 0xa8434684850946 0x1c0f7404783f2 0x12664ae88f483fb 0x1af436982fb0a45)) (q (w 0xa94151824a8beb 0x932151c6610497 0x1ef4459424d86e2 0xbec4c242a593be) (w 0x2dd23aac8ad0ea3 0x1ae41b147958c86 0x18c0d18c0486c7 0x159c2b882308f7b))) (q (q (w 0x10f459a89068463 0x30a23ffc68d0c4a 0x201e48c85930b36 0x23cc432c0f9160d) (w 0xc140d387ff100e 0x12a428f8a07115a 0x182437286b70da6 0x1a3c24289d9145a)) (q (w 0x12403c0050d1a 0x201e403886b8e76 0x28344c586bd0951 0x230e06b89189157) (w 0x236e09582d10609 0x12a446187a911dd 0x1b9435b83050ffe 0x1a3c24286091156))))))))) (q (q (q (q (q (q (q (q (w 0x230e09580050d1a 0x230c4e987a90e55 0x14346848511b6 0x289402388aa8e57) (w 0x1b4c35186b7188a 0x1a8e002868f0c12 0x17f435a804713a9 0x227c17d8c4712f2)) (q (w 0x29ac35189d713be 0x1a3c403872b039a 0x2ca441646a3800a 0x6bc0a6807700e2) (w 0x11dc1d7882c835f 0x3bc0858141021e 0x19cc33a88f9035e 0x1b4c0fc82a10fc2))) (q (q (w 0x147c50b87dd1316 0x2364152860905f6 0x50624289df1166 0x1cec4ec8ca10621) (w 0x1434781af8d6e 0x1b4c28f8304854b 0x5021d7c68f0c12 0x2e4002868f054a)) (q (w 0x28320a0c0cf0196 0x18246b642a594f6 0x29ac15286b70da6 0x33c065868f0282) (w 0x12a463e41418d46 0x25144a789550d6e 0x506002868f0282 0x12152c78d0f81)))) (q (q (q (w 0xb0425446a38e4e 0x40e50c8a070206 0xb0625486bd0609 0x1434787250205) (w 0x1c944ec41038d46 0x40e00281030e57 0x28441af82a51a65 0x1ab400284850eaa)) (q (w 0x182456280050e4a 0x29ac39581030d1e 0x50435180050206 0x237c0db82608207) (w 0x1af43ff893d033a 0x146425482c10cde 0x40c4a2894b0c12 0x1ab434784850d46))) (q (q (w 0x1c946b841038282 0x40c35180cf000a 0xee461841038282 0x6760d38c728283) (w 0x986002810304ed 0xd5c1ae8b8111c1 0x984254896484ef 0x25c435b895f0d1e)) (q (w 0x21ac4b542618206 0x1a8e3928004854b 0x9823c6c72512d5 0x40e081896b0d46) (w 0x4ec5088c6f0ed5 0x148c0d3806919a2 0x16841f284b1115a 0xb4c2c98c2884c3))))) (q (q (q (q (w 0x1dfc47988d30abe 0x50c31d89850242 0x2b140a585f50292 0x1214258849d0bfa) (w 0x16841f2868f000a 0x2cec4084121925a 0x4845088a350287 0x1424e8a2d04c2)) (q (w 0x1cec242868d0d1e 0x4845164149800a 0x3441ab8d328243 0x1f1c3a885f30d62) (w 0x4845088a35102e 0x121451683110d6e 0x48600281490e76 0x234c1a686270a65))) (q (q (w 0x26141bb877f0356 0x8c447986b7191a 0x14242892d145a 0x2d020a4c5710ace) (w 0x1cec0a44231834e 0x1463d80050242 0x1db432c8cfe8243 0x16bc68683330293)) (q (w 0x2fd42ab88f311a6 0x334428e88ad060a 0x986002868d0d1e 0xc44169c51d19a1) (w 0x18ec120434d8d1e 0xd34130856715ba 0x17140908a2d140e 0x2c146a642618d72)))) (q (q (q (w 0x4ec602876d03ae 0xa542fc83330336 0x6fc052434d80d2 0x22cc1a68a7a8d47) (w 0x33442fe85b30a3a 0x22ca3d4c0050d1e 0x28343d480cb05a6 0x1ea613081210d1e)) (q (w 0x18ec2af8557050d 0x201e2fe85b318b2 0x12e431083e70c95 0xe6c51e884118fe) (w 0x346c3c887b30f72 0x25fc19986b50542 0x12c424e85f5119a 0x192e2fe83e5090a))) (q (q (w 0x6442278b491809 0x22d4445806901f2 0x113e14a85f9090a 0x2fd4227834d1505) (w 0x201c325851d060a 0x17f42d98c590c5a 0x17e4346868f19a2 0x2332325c005052a)) (q (w 0x201c3c8c3130a3a 0x1a3c32580cf19a2 0x192e3d482610242 0x1de6150877914a1) (w 0x127446685f512fe 0x1a341f2868f0962 0x2fd41a6844e8beb 0x17d428e8305052e)))))) (q (q (q (q (q (w 0x16cc66880050d1a 0xa5e34785fd100e 0x201c14b80cf0f21 0x1ea4325856719a2) (w 0x986090868f04c2 0xa5e09085571419 0x7d43b68a9f0465 0xaf4201813b01fa)) (q (w 0xccc14a80690336 0x28944e58046869b 0xd3445986db0d62 0x1a34242829711b2) (w 0x98450b8a251396 0x29ea14bc005145a 0x4845068297019e 0xd363468142852f))) (q (q (w 0x11c313816912fd 0x323414180a70a66 0xd3425c856715ba 0x280c50086b1077e) (w 0x1adc00289b3123e 0x5242d7434d890a 0xd320a4c68d1a1a 0xe7c151434d8aae)) (q (w 0x226c41983f11a36 0x205c40888130eae 0x10a42b042a38666 0x12e42b38cf10842) (w 0x17e435883bf0546 0x26cc50188cd1402 0x14242849d140e 0x16bc45642a38dca)))) (q (q (q (w 0x2fd417d877511e6 0x11c5288985101a 0x28644df8a110d62 0x1e92023c68d000a) (w 0xdf419989810292 0x52600288a7119e 0x12e2227c3c70f29 0x295c0a441438286)) (q (w 0x233a0a4c68d090a 0x12e634689b10ef2 0x52417d87dd148a 0xa8c3468005090a) (w 0x17d63588bc28293 0x192e09d876f0711 0x229c19980690336 0x3cc4dc46db919e))) (q (q (w 0xb14445832903b6 0x185c1c98d1b0586 0xfc449585cf0cc2 0x203440287571562) (w 0x1ac43468a5114da 0xe22194c6db077e 0x34cc0c588bf0666 0xbec25c89b70fba)) (q (w 0x20343ed87c70652 0x18b41ab845514a2 0x159c56e8c8d19e2 0x11c2fc82950292) (w 0x14346834d0546 0x25fa023c6b70dca 0xd5c699814985f6 0xa8c1e382868547))))) (q (q (q (q (w 0x1adc40b87c70abe 0x4144bf42a38d62 0x189c0d5816911de 0x33c432080a70a66) (w 0x25d42b38add191a 0x247c50082a30bea 0x1adc37284850522 0x2b72151c0470aae)) (q (w 0xca62c78ab91042 0x22fc15087e9116a 0x233c28e82fb077e 0x33c1518313119a) (w 0xa5c37286b7008e 0x11e090800504c2 0x1bcc47f8a2706dd 0x252c2ab88bb04c3))) (q (q (w 0xb4c4494297800a 0xa5e4a5868f052e 0x9864a582610009 0x24f44ae832911bd) (w 0x984449851d05f6 0xa5c1b688bb0666 0x4844a5868d000a 0x11c4aa86b70dca)) (q (w 0x484023894b04b6 0x4860028c8f008f 0x1c12dc3b7043d 0xa5e2ab812084c3) (w 0x66c10cc2190275 0x1a3446988ad00d2 0x1428e82a38e4a 0x11c347829719a2)))) (q (q (q (w 0xa8c00242978242 0x9a43d98d1a8547 0x26142f983bf0542 0x9a62428a1111a6) (w 0x9a21a6c2a11a35 0x155c15182fb0e4a 0x11c0028121052e 0xa5e5a9800484d3)) (q (w 0x1c9418842a38e02 0x4843928d6e8623 0x11c0028269019e 0x11e00280470502) (w 0x245415e82d10829 0x4864b383e500d2 0xb84082832911c1 0x1474568827703f2))) (q (q (w 0x243c090889504d3 0x17e41f286f312ce 0x25c435b86e512d6 0x17f43a1412192ca) (w 0x121443589650242 0x25c449d800512d6 0x80a090c103008e 0x9a213bc68f05a6)) (q (w 0x259c48782030256 0x484152896504ee 0x12144b886e50d6e 0x25ac2fc83e5000a) (w 0x1c9408180471276 0x14081804712d6 0x40e31e86d4808f 0x11c090c6e30009))))))) (q (q (q (q (q (q (w 0x2fd448589868407 0x2152134ca09000a 0x1eba13bca09031e 0x219c40683c70fb6) (w 0x1b0c2a185530946 0x23541998769130e 0x9a447a827708e2 0x1a3424282031412)) (q (w 0x14514829512da 0xa960238a3112a2 0x33c46a820308e1 0x1c94023896d054a) (w 0x80e02380051452 0x2d605a853f0935 0xa961598af7064a 0x2d2a169c68f1819))) (q (q (w 0x1ad44da43298a06 0x156285805486db 0x353a0bac6b502e9 0x1a44254436f8e72) (w 0xfc63578d0a8727 0x25da111c69f0445 0xe3439f43918722 0x105627f8d3a871b)) (q (w 0x1fb2254c6b31a65 0x1acc0b244b9871e 0x14fe26e8c7282cb 0x1f9230bc68d166d) (w 0xe3c0ab4641871e 0x9b6156826c82af 0x2a6a049c00f0125 0x3dc135438f8d96)))) (q (q (q (w 0x1b6e26e8d0c84d7 0x116239fc6b11711 0x135c3f0445989ba 0xaf627382bc8e87) (w 0x20ea3b7c6b5157d 0x10a404947798d6a 0x1d0e35a87428127 0xd8a3c8c2f5008d)) (q (w 0x3fc29047958d1e 0x1162290c005090a 0x190425c86530742 0x7c401b836d05ba) (w 0xee45208b191862 0x17542b685690ed6 0x69c07f819d0cd6 0x1e541808a0d1166))) (q (q (w 0x262c4ef8a250d6a 0x17f435c85c5000a 0x3124614436d8b66 0x5cc01182d3055e) (w 0x1b9435c868f125a 0x10bc1cb8c308743 0x157c0098017001a 0xa22cc5b30a96)) (q (w 0x8c16982af1892 0x1b94347890502e6 0x74c18e80228007 0x14d429b89bd162a) (w 0x1b9435c82d30ac2 0x17f42d98c590c7a 0x21ac48f81728ad3 0x18f455e849d0ad2))))) (q (q (q (q (w 0x15a62fe85b318b2 0x5cc16985430b71 0x11642b483631226 0x316431d863d0742) (w 0x17f42d98abd06da 0x2c1a1b6c6b90d1e 0x1a44974459999a 0x28b414a85d88ad3)) (q (w 0x223c1dc8b1903e2 0x1dac3b88a3d0f3a 0xc04459456d8ad2 0x12144c5856d0b73) (w 0x17622b6c36d000a 0x28f43ce888f1656 0x2a0c2b4876b0ee2 0x148c1d08003052a))) (q (q (w 0x3164180863b0c7a 0x17f42d98ce9157a 0x1214258849d0ada 0xdb41f286b9000a) (w 0x5cc169873c8007 0xc0431d863d0a46 0x17f42d98ce918b2 0xf94001895511fa)) (q (w 0x12c424e879106da 0x194c2514003808e 0x1dac53f8a4105ba 0x23640cd866b0eda) (w 0x121407f8b530aae 0xdb62dc800503f2 0xe8603480ff0579 0x285c4aa836d1315)))) (q (q (q (w 0x2b04002436d8fba 0x15b41c9897e8adb 0x11622b6c6b712f2 0x1dac4de8a4106ae) (w 0x6740d38c9d0ace 0x1adc00284851402 0x290416f445981fe 0xb7e2b3876b137a)) (q (w 0x3fc002819d193a 0x159c3168c2a8b73 0x3fc2428b3d0af6 0x17b4503457b83f2) (w 0x1adc0fc85b90af6 0x19061f489288af7 0x11663ee857b08b1 0x15ee35b839313a9))) (q (q (w 0x66c33582df0a7d 0x15ec0fc8393118e 0x1407f84590aae 0xb4a16fc56d0d6e) (w 0x164c1bb884d02e6 0x1cec456453f8b36 0x22922bdc0050adb 0xb7c44f857b0726)) (q (w 0xfa446f42df8d6e 0x140ce88190ace 0xe4c4a5419d91fa 0x251449e8893033a) (w 0x1adc3ee868f05be 0x11c001879106da 0x261216fc0470602 0x8c600283bf0462)))))) (q (q (q (q (q (w 0x25fc2bdc58f07d1 0xaf407c88e30462 0x1adc347848500d2 0xae44c08ad1120a) (w 0xd5c6668b828463 0x290410989bd0336 0x28e43b585a10ace 0x3fc2b483a108b2)) (q (w 0x1f7424286f300d2 0xaf600282310d6e 0xfa222cc301114d 0x1a3c448888d0a7e) (w 0x1cec496453f8d6e 0x1ea639d88f28f4b 0xb8408283010a7d 0x1adc24280d106ae))) (q (q (w 0x11640fc85f3077e 0xb861ae8d2a81a3 0x2244452857b1119 0x17cc06882e10602) (w 0xaf422c81f9077e 0x1434784850462 0x962068c36d0d6e 0x6742ea894b0336)) (q (w 0x67635b80050d1e 0xefc0ce83011125 0xb7c068894d127a 0xc3c887dd06da) (w 0x2eb40024003808e 0x1c043ca8b5281a3 0x1c94508419d800a 0x21cc23d840c8463)))) (q (q (q (w 0x68c0cd80570772 0x2be43358137111e 0x7e416b87c50ee6 0xa8c28c85570462) (w 0xd7c242819d0c12 0x34606880ff000a 0x346068872b0009 0x318a0cec7251159)) (q (w 0xc040ce4259836e 0x1e4406880050547 0x12068c0470006 0x34600180d10502) (w 0xaf600282f51759 0xee40ab8b19141d 0x333444781f1094a 0x290451e82d702ea))) (q (q (w 0x1db43b5857314fe 0x3fc2b483a11472 0x121403482bd06be 0x1415186ad000a) (w 0x17e42f98a1082af 0x3440ab828082eb 0xe00280470006 0x1417c8a6312fd)) (q (w 0x55e4eb801c81a3 0xc06885a10c31 0x29c169828681a3 0x23bc61582050c76) (w 0xdf413588cd0ace 0x2594506891f11fe 0x25c2102c6b5000a 0x7c42dc8287955a))))) (q (q (q (q (w 0x17542d983b90bc2 0x2b142918205034e 0x1434784b1093a 0x181435c830301a2) (w 0x1d0c53242058006 0x22cc45282a10efe 0x121435c8205112a 0xc18180d1000a)) (q (w 0x16e42e38682840b 0x24444b889670d6e 0xa8e00281a70baa 0xdf435b85671591) (w 0xa8c4b28a0d0d1a 0x2a92151c005090a 0x2294150877f0e86 0x81415188951166))) (q (q (w 0xc00284850606 0x183c0ab420581a2 0xa1c00241578bce 0x257c47f8d16850f) (w 0x1a3c1438c470a32 0xe3a0abc00502ae 0x16840ab88b30d6e 0xc3478303040a)) (q (w 0x1c944e440d181a2 0x3440018157800a 0x1dac2e38c34840b 0x2dac0c5866b0baa) (w 0x1e5428c868312ce 0x22244b2895f11c2 0xd7c07f872711a2 0xc0c0ce42bd800a)))) (q (q (q (w 0x34410282bd000a 0x109462f40d18006 0xc17f80d0840b 0x17ac513831881a3) (w 0x1b4c29185a1130a 0x260c35b801d0bce 0x12c424e89571316 0x4ac1f280050d1e)) (q (w 0x181456242bd85f2 0x12742d085230546 0xb7e095868f0962 0x3fc4b2821d0545) (w 0x53a151c60b05be 0xf9447f821d1446 0x53e305800501fe 0x53c4b585eb0ebd))) (q (q (w 0xa8c143860b003a 0xaf41f2800505be 0x25a447f8108829f 0x1415e82a3029e) (w 0x17ac456410987ca 0x1f3c2d08a87029f 0xf94258849d0606 0x3440848005003a)) (q (w 0xc0c454421d8006 0xc0688109043a 0x68c032813a8213 0x55c444878c843b) (w 0xa8e4e08157800a 0x1d5c57a86390589 0x16cc589880d0f8e 0x225445382a10d1a)))))))) (q (q (q (q (q (q (w 0x1a3c258849d0606 0x22a400e814f000a 0x4240ab82a30606 0xc068860b07ca) (w 0xe00182ff000a 0x229435b82fb075d 0x311a068ca0d13a6 0x2f62084c8b31502)) (q (w 0x6dc63185530a86 0x155c46c876911f2 0x277c4c58a2d052a 0x1a3c623895512e2) (w 0xd5c254414f85f6 0x1ecc4748a411702 0x27541998d1b12ba 0xa842ab8ce9118e))) (q (q (w 0x18244a2895f0d1a 0x2d7440a86b70dca 0x34408482fb029e 0x137426c84d50d1e) (w 0x2b12068c00309ae 0x129a0a7c6090d1e 0x1a3c3698c770736 0x2a7c53f82c503ae)) (q (w 0xa8e25487c102af 0xd7c150814f1402 0x1a3417d860912fe 0x252c4e98965114a) (w 0x137426c84d5090a 0xb0444f414f89ae 0xb0653e84a8857b 0xa8a162c7250ea9)))) (q (q (q (w 0x1214162835f0542 0xa043ca82310d1a 0x1354068814f09ba 0x1824068878d0006) (w 0x2a7c68d8d6c8463 0x33a44ea84a90f82 0x257c4bc82a106be 0xaf417d8231128a)) (q (w 0x135434780d1029e 0xc26b84dd09b2 0x182462389a481a3 0x1a3c00184d501a2) (w 0x34400184d91322 0xb742598164829f 0x55c0fc87c11062 0x34444c41578c5e))) (q (q (w 0x267a118c00309ba 0x256434682a102ae 0x1b4c52f82391332 0xbec4b986ad090a) (w 0x182434784d509ba 0x264426b89970f2a 0x1364068814f0462 0x30740b240d18006)) (q (w 0x4220abc2d7029f 0x136434784d5033a 0x137444c800309ba 0x34418080038006) (w 0x8c60ce88b281a3 0xe06883030005 0x282400184dd0241 0x2192068c003115e))))) (q (q (q (q (w 0x8e613488f504ee 0x9a6337867b05dd 0x1374140cba10009 0x1a3424282390006) (w 0x137406885a1000a 0xbdc001896d115e 0x1b8c50440d18406 0xa8e0018239800a)) (q (w 0xa8a140c0030501 0x3444c382a11016 0xc002896d090a 0xd74082877881a3) (w 0x11bc00642a38542 0x30742e642bd88ea 0x41407f8408858b 0xc660018a2885bf))) (q (q (w 0x261c5fa873b1411 0x1418c80030502 0x3e417988ae86db 0x261c1b6837d91ea) (w 0xc921c7c0d10006 0x219c1b882af02be 0x2af43b281730046 0x17fc2d98315079a)) (q (w 0x57e372869b1262 0xc1c7873b05bd 0xc6216fc319000a 0x1214292431590d6) (w 0x155c0028003064b 0xe3c32686da871f 0xbcc0028003115e 0x5cc65f438f81a2)))) (q (q (q (w 0x159c387837302d2 0x23d418a8a09071e 0x24c44c386c306da 0xa0437280d10d36) (w 0xe3e16f800306db 0x7e40afc15f1425 0x11660cd81348813 0x23d41ae8ccd16d1)) (q (w 0x1dd422c88570967 0x121425e88170f8e 0xe3c35a82df000a 0xc54504855711aa) (w 0x4ac192453f8006 0x194c20482dc8b73 0x11643b58a410b72 0x25444ed800510ae))) (q (q (w 0x23541c786b505be 0xa0418a8a090aae 0x14fc2b3800301a2 0x290466685248813) (w 0x121445785af0ed6 0x1e8c3f3452586ba 0xcdc0fb81f903e6 0xe243eb84bf0656)) (q (w 0x20143ed87c7147a 0xcae1ae86b5101a 0x14fc2bc82770946 0x155c46a840911ea) (w 0xb7c1c783151412 0x144a88319052a 0xcde2428003143a 0x11bc20381470b59)))))) (q (q (q (w 0x154c25088670736 0x2be425f83b90a86 0xcac19b8ccd0f8a 0x15e413b852514d2) (w 0x159c20488f506ba 0x28242ab88d50a7e 0xb7c1c786b5062a 0x28742428951052a)) (q (w 0xc4ed8319000a 0x3fc17e88ae828f 0xc06882f1130e 0xb7e3ac876a84ef) (w 0x290416e85c702bd 0x16e42ea876b0ca6 0x276c42b819b08b2 0x21f41788ae7130e))) (q (w 0x9dc2588a1d000a 0x28242ab88d5028e 0xc0688281062a 0xc920afc53f0ace) (w 0x28240a3855704ee 0xc960028003062a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,9335173963580785205268),(2,1139459090075525184),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,10920940892388331790341),(14,51081027056884454653599809),(15,812120101421584147895967621137),(16,15237542093418975084594),(17,102266259734690),(22,98967322140813),(28,4422080338314117699579800034803847),(30,139103322095680),(31,1135026966690889852),(32,77077212129509544016732310),(33,981897982156013608),(35,626472922152257967014523101269),(37,5172583969358076896419974768468118),(42,8191322753158112985223),(46,6862963503626974257287),(53,77077507502606249610174614),(57,7674552683927042113669),(60,10939736129),(61,41210631909196192239844288067940032533),(63,792301272474824569175759085589),(67,1067447680156934276),(68,138553498476640),(69,9298203972522273767557),(70,77078356093387481265307760),(72,49186425891278387641684435862515122184),(73,67103020661321796974485639),(74,557139212270719285252192338054),(76,991329),(81,62870636653085369849487502),(83,1139514621251829917),(84,851279847053607069),(85,102762974708232078596694035),(89,100067639189659),(90,117661972979867),(91,968373436358566035),(96,84628054144112147782762501),(104,76471199458972170373996564),(105,139102046625904),(107,9408848406517640323168),(118,954862087519248519),(128,9408979023553566990526),(129,1148545463831945391),(131,136899465838644),(132,616567892008793925542593757208),(141,9297983259302731743356),(144,76473708216171142742466645),(150,1139534414608760884),(151,851279296895164548),(153,17281748995341499459303909360840900616),(160,609136625549358419378934169671),(161,19608465930100859682899665421827883028),(163,626448439190441175816256159764),(164,1121519462786007094),(165,136905171460193),(167,93998041227164625228193833),(169,9298258019017209512132),(171,2231322579062277784231813463719958),(175,626445719107347042900613070868),(178,108202919607636518030991401),(180,1148522920622260386),(185,1139514621721690274),(186,126450884223017),(189,86441664383096057816621070),(196,8191210140077751648279),(203,711652310518341665),(206,83571407069208),(207,139102046625856),(213,77078097798411661318832287),(214,65894390187793823386845316),(215,5172631016821856338738261868945429),(218,9408979019151762096290),(221,1044959372659425413),(226,1040449724912705683),(227,604186074354930017551022358725),(228,59487456041162078251922751362305900582),(229,11400619292548458135574),(230,548888),(238,1315075283132653572),(239,1315079681447600132),(247,810742502202318980),(254,810742502202318983),(256,262474118076930293647676858374),(257,76471199675162544740950101),(258,963886882651480215),(260,8560329705974398263431),(264,819750800968704134),(265,1035896090862026780),(267,1013429776953188487),(268,2352977417767780847997345230651400),(269,9298172442926567202940),(270,84628054328779523714351121),(271,76473118397796776538341508),(273,1044959371854258309),(277,1121523314164293758),(278,9003056067342384013476),(279,631419546256495266526410383522),(280,139648177807384),(281,419247152002633912475140212972383449022470),(282,136893493051416),(283,1035947774888738918),(284,76473708684558148372717653),(288,77078356066365882695024742),(291,11364045593509888409620),(293,32702415023542671729326757736682542253991788879876),(294,1148522919883980959),(295,1139534414608957552),(297,619027450555899340452879679642),(299,762659318920820336917485920260),(300,8302007724501753913497),(301,5132024102214232180264296217116804),(302,97318457376933),(304,5132024102214232180264296217116807),(308,1130507972356915350),(309,292180448775620523464566497305),(310,9408979010355534913694),(311,1139534963693559972),(312,68009493665100585403318407),(313,6715425574331791884309),(314,6641539518845151330325),(315,626448741421896079473549434900),(316,1044962119425335471),(317,105014636109975),(318,732948758678933967724783665156),(320,76776124138510589262209044),(323,5152358491393713548631190121406489),(324,3911169165218134999084),(325,1099005315826131108),(326,6752319040488978317333),(327,8120705052),(328,8264952076524132671509),(331,9372085523301385560149),(334,97318457409577),(337,232759326963799324054486687775),(338,41543324348218522390642658449754120375),(341,900812292571865160),(344,10201538584),(347,837769598330101906),(349,139094663888924),(350,1013429776953188485),(351,1265544484197007380),(352,11400551742402673942569),(354,93998336375069806460190758),(355,136905774579798),(361,1148557009912176828),(363,1396149973036613654),(367,10367601624420723245078),(368,17282053251296826546188020717424263199),(374,963880278937100359),(387,684615319523917848),(388,631425892895484639266819219606),(391,1035920281392980070),(392,6641512483503492046869),(393,810733705034899477),(394,76468985746100533798281236),(395,92367097438248),(396,9334592994830807900180),(399,981889732597473426),(400,139654017376430),(401,9076897086833086128283),(402,5131825999767870002290801435541524),(404,1040455223679312073),(407,127006747828393),(415,15033376864),(416,32039854985043498058162180),(418,15200639582677662056468),(420,1013398437381013534),(422,11363577191111229612061),(423,84628054382800728808906760),(424,138551150149788),(426,123153691844704),(433,1121530463137833161),(435,77078097843478997297914022),(437,1013398437112578076),(438,5132063684254379773130753112719380),(439,66524815999006),(445,136899465838646),(446,74960153139676388554104855),(449,1835129),(451,609136625549358436973267959942),(453,1491011),(454,2804229396311381688324),(456,32039670540121858879045636),(457,136905708282057),(458,887298196832829572),(459,896305396087570564),(460,950348591616016516),(464,255041945254959775914255392788),(465,9408965512753544028359),(466,1459212463857246212),(467,1099005867595505828),(471,76473745677170024123891880),(475,954875284611965060),(477,77078245480481431196590214),(480,631425893670441575936614187166),(482,2352977417767780825497491048996889),(483,1148557009710866622),(484,128452537793670347789828144),(486,9408884439714182586569),(492,8191327264457945718919),(495,963883583378350214),(496,1035941177416278150),(497,1035945575865442438),(500,631425893670531650125970030751),(502,73753035303672658330419349),(503,8264843959344669401113),(504,11437553318590417379350),(508,2810165),(509,9002984003701568995476),(510,609136927448722407158200049826),(511,314463368744842560120769683464),(513,2292130184724220264900957787332628),(520,6715317487940734992405),(521,702645112270397461),(522,75264118773201901591314632),(523,616563963369094323334083297414),(524,628947897455209185316324098214),(525,89464680084053315413131272),(526,9150287705672744869909),(527,108504892736056754065448982),(529,923326993851793540),(531,932334193106534532),(533,12080390196),(534,986377388634980484),(535,119860593524899),(537,9371648634557662142485),(545,8264843990133075779605),(547,5829873772402676318229),(549,1139538264241578153),(550,9150301217023463555192),(551,9408979023552962871470),(553,534855084371945943980223701127),(556,84628054292730935486103572),(566,160630559239959010684460686724348699263001),(568,1139547055703654496),(571,217903744076384856869003640854),(574,73753035303679256004509896),(582,12618036865012607426579),(588,41209272787190440511231328546531483668),(589,981902380739747986),(592,1531272257522401300),(596,11437445230550093045801),(601,28319359730769258544992919267751010255272287584276),(604,30830486416546749686530052),(605,12617996333166656798742),(608,11363577188362450542617),(610,69823731201487537983512728),(613,999917878962077846),(616,1013428127551529110),(630,1008923978503233625),(648,84628054391824421409202196),(656,5131736858412564973309305320316948),(661,11474397279788466872340),(662,102762974739760578751537172),(663,9298258019017209249956),(664,76473708689079342333599765),(665,1148557009912430780),(668,139654890217658),(670,1148554810553467081),(692,693273021577906737622934560788),(694,83569393803288),(698,123708883837075),(701,631425893670531651775237472415),(718,1044959372659728548),(719,98964570120244),(727,84628054391829918900232212),(728,1121518367436087446),(731,73753072152125359902728340),(734,129757942939812),(737,1265575820882534422),(740,68010047279112320812572822),(744,46690918414464883328204257694746591252),(747,89464347903039054343880729),(748,89464679944432381115809817),(751,1071984270166769830),(753,900803498021822473),(759,126451958227017),(762,103366958029716727928602697),(765,117111478493331),(777,77078245480477032680243375),(778,17281749012675380203244990994883747848),(779,13909241395077011767316),(781,17613609726801645310645872814238875652),(782,130857387614409),(783,15089828501747556081668),(785,623995532835135331207757758596),(789,138554371571884),(793,9408979023552627327135),(794,11363577185613537116185),(795,128452205653182433972502536),(800,5172640920948995277834696613339298),(801,131407076245678),(802,139654017433774),(803,114852565098911132782813244),(805,1785012996067018126249068331171848),(807,15827828880634030923796),(814,93701159967618915289718806),(818,129359564235807841105625138),(833,761165517469425716),(835,13872496543862660726837),(849,68009751991577410062631048),(871,108203399286036679835312166),(874,1071984270166646959),(875,123153691705409),(876,83571272851480),(878,9372067469871890833462),(879,136347965653105),(880,1148557008704356559),(881,136347495702593),(888,1144052860663316666),(890,138546988941377),(891,138553498525792),(897,98964435640372),(898,12080619572),(904,140203706269886),(905,136904768676053),(911,17047715961),(916,574473699433001609407595872390),(918,2843689419944702761531007488063487188058693654),(926,9335065924476580724776),(927,7261949420530040988041536411869222),(928,1751936540138848260),(929,29319661241965289094397983),(930,1787965337157812228),(931,1121526065158439108),(932,1751958533056086060),(933,1823994134176776196),(934,9408852906269715513494),(935,7748447747163028619411),(936,136899466231862),(937,255044061096568090691153240086),(939,3547445),(945,3514641),(946,9335151507164628623561),(947,26599578147829624672264217),(948,26296534901074886576562205),(951,232759326963785807757710770198),(953,3514649),(954,3547417),(956,232759326963799322405219221526),(957,3416349),(958,3514653),(960,3547423),(961,619045283798338812550239895698),(962,11437733491712570310678),(964,311992928795602618697113722910),(965,3252517),(966,98964569858100),(969,77077212197062438848536726),(971,1117015861279785073),(974,3481897),(976,3547433),(978,10939539521),(979,1783483730447679532),(980,86867928686622),(981,1121515609998917656),(982,9408812373322977501337),(984,7969961830873688367239),(986,2531609),(987,160950945671151468505186172948),(990,2109588495873503591855074194915345),(991,2548009),(995,3547447),(996,1148557007630229663),(997,40878608940755437874414784485063458950),(998,17046675521),(1000,3579051193653321211912),(1003,11437373174605322436639),(1005,3547457),(1013,80273342496875),(1017,3481929),(1018,3514697),(1020,1135044006637436952),(1021,9408852906269245431953),(1022,14610298737421724516418),(1023,42041906573283741830553541459965288468),(1024,756685010740740136),(1025,100063947268150),(1028,2555893127108827505275501581492254),(1031,108203214782563847118676038),(1038,2352977417767780888542386730508308),(1039,900800198816596040),(1042,3514721),(1043,954843394345042004),(1044,80273342496832),(1045,1134987379439861884),(1046,1143994578694602878),(1047,11437373174605322534943),(1049,3481959),(1050,4990042282019735149658621567631494),(1052,1785067472380254644742761409069076),(1054,80273342496880),(1055,1144050652847939649),(1057,8302007728900270194847),(1058,1139547060267761784),(1059,963850593599782998),(1060,819735405523927094),(1061,1035908187637710950),(1062,981897982155882520),(1065,93696104744499372399837215),(1067,76473708391824173130383384),(1069,1008886589873487968),(1070,810728206269186100),(1071,1134992872366907445),(1072,419247152002633912475140212974033521770502),(1075,1117012568181407864),(1076,75264118746180302954217619),(1077,9334561461387146223701),(1079,76473708689061747798482965),(1082,1121530463204860105),(1085,9076798003793396162710),(1086,614069340512605500804619214913),(1095,103366404595866019574505497),(1101,126033763704625420093005844),(1102,8560329705973257527462),(1115,9408979014756333183182),(1118,810733700538114069),(1122,127006882062505),(1149,1022571721747150195846537592854),(1151,26297272815874931079487513),(1153,124825059259460919339827222),(1164,1148557008100057247),(1168,287233222164179615407499583508),(1170,7261870196599025378302320429162534),(1172,77078356160941473528201374),(1177,77078356151936474907336882),(1184,8560239617486827618436),(1185,716156463525953600),(1198,287228385649131817761157406740),(1210,103366958002694580072947734),(1223,812122821762973238486863740936),(1230,12544182333623846993925),(1235,7859209291242790887558),(1236,136900539973656),(1238,26599504284276740992434184),(1239,7932955736241568268438),(1243,9187491980683265704089),(1245,7969714099905612546069),(1246,1148557009710989502),(1249,76473560916982665657426068),(1250,1116972980930379896),(1254,1148557007630352543),(1267,981901280825409620),(1275,981902380337037398),(1282,102770058257956385749114909),(1293,119989023840511190087385094),(1307,1035927977974374454),(1309,9408812373322977894598),(1310,3383639),(1311,138552693104724),(1312,3383607),(1313,217896187293743957622208512008),(1315,140203706269907),(1316,2810137),(1317,12617996333166656643094),(1318,11437512784544503603222),(1319,11437373172956055117855),(1320,12544308435513730736148),(1321,9408839395470833500310),(1322,11363716812595618291732),(1324,7969952822025367494789),(1325,93091568025196665124397081),(1326,11363568183911840456729),(1328,84120693112872),(1331,977347095474798656),(1332,977365239832772680),(1335,11400380605617169367072),(1336,103669669072943054303297556),(1337,1148557009912398040),(1338,1121531562716569813),(1339,99516070953000),(1340,73752740110680898591785032),(1341,1144053408673546268),(1342,2548021),(1343,3416405),(1346,9003074081740625051817),(1348,74357498236005668642955430),(1349,106389051204313616998465563),(1350,65974992961560),(1351,9961593105315117785094),(1352,9371648620261259255829),(1353,84120693014568),(1354,1148557009576886460),(1355,136905640345652),(1358,604184865207686419244234604676),(1359,3416373),(1360,77078356174417635847634968),(1361,10367592619970448998420),(1364,70125667215701455227125784),(1365,3514709),(1367,8302007728899599098006),(1368,3383655),(1369,6715326459403781218327),(1370,136347965653057),(1371,1148557008100319422),(1372,9408852906269245431961),(1373,10367606130769331109908),(1374,1139538264241643693),(1376,100062068219958),(1377,972894631594893460),(1379,11474397264393022095380),(1381,12138353934861957513224),(1382,9003056067342652514500),(1383,1121512861085368344),(1385,84628054130599149541924872),(1386,74357940935341591244529842),(1387,9187586568371679437001),(1389,10921215642752396894246),(1390,1148557009711120606),(1391,8523620416),(1392,136905708339416),(1394,2352977417162469306897847113949204),(1395,136353804632183),(1396,648558482811068425),(1398,2793801),(1400,1139538264241578148),(1401,11437512784544503603238),(1402,11437553318590417379366),(1403,75566866777478066511241399),(1404,3514711),(1406,1148555905367113890),(1407,1099005867595431973),(1408,76473634987712128990462130),(1411,287228688618555550912372457492),(1412,83571273113624),(1413,117656133574742),(1415,8389402688),(1416,1024097),(1417,12544308436063620866068),(1418,1126036811544150194),(1419,812122821762932697843678519313),(1420,136904701427878),(1421,99136086609449551411879961),(1422,9297807599670038765609),(1423,11474298200596664598550),(1424,1121515617716666452),(1427,103064763441275221303656456),(1429,136904700387367),(1430,2109588500407897883224606415044616),(1431,1040481),(1432,74357239914028594649227462),(1433,15348087403687419478024),(1436,262470492295739760873408970758),(1441,102763306749625409193877529),(1442,999917878961578119),(1443,9076811514592278274246),(1446,812120101089475198925517692953),(1447,9076811516241478590614),(1448,11437512780696078565398),(1449,17047486529),(1450,7379400237759766667285),(1452,68010268423848631332905102),(1453,1878049428829929492),(1455,9002857884217955745829),(1456,99438428704291852191825940),(1457,56497139303274704194274439410517426196),(1458,1013431976446263329),(1459,85768416796697),(1462,314463368375831114154378469384),(1463,10957762314144546209800),(1464,84628054247701536751951879),(1466,1148557009711120574),(1467,2080865),(1468,9334903777291634155541),(1469,9076798003793396162695),(1470,117655328268374),(1471,1121531562716471449),(1472,9408965512753745215647),(1474,65289669037080275546341511),(1475,9408812373322977894601),(1478,84628054292732034997731336),(1479,9076843046387409543207),(1480,84628054391829918900232200),(1481,9076843046387410083975),(1483,812122821762932697843544236040),(1485,17282053251296826546201529867038933014),(1486,819742001116930071),(1488,139654620708929),(1492,9408852906269715611798),(1493,17046642752),(1495,3288670225),(1496,79169132568617),(1498,79169199677481),(1500,1134986279256465449),(1501,8523849792),(1502,103367511432038389325045782),(1503,11437373172956055117849),(1507,17046642753),(1509,16912425025),(1510,109959283810345),(1511,9297978755151536250903),(1512,1130537662727880868),(1514,119860593524800),(1515,16040902799),(1517,84628054328766330044620822),(1518,93696437024583479422345241),(1519,9408965508355497582782),(1520,74357498236005667501957255),(1523,1004420922859847710),(1524,108203214755541699262603271),(1525,84628054382809525573066757),(1526,13909241365938074451976),(1527,130857387352233),(1528,7932667473422172209182),(1529,11437841578103627202598),(1530,1148557008301383839),(1531,1139547609419669705),(1532,812120101089506725772310945817),(1533,108312969494662),(1534,84628054328766330044620820),(1535,1148555359033942175),(1536,76170185763930494244798588),(1538,2109588490735310581555671108583432),(1539,999917878962077719),(1540,16912425057),(1541,5111771402567281864138860839272596),(1546,16913465464),(1547,89464348038150891455676424),(1551,217897093988108668594492219400),(1552,11474018942780788867080),(1553,2109588490735310590562870363340808),(1554,9076798001593969074199),(1555,108202698242201285109932073),(1556,119860593524848),(1557,1148557009912447198),(1558,968391031363379333),(1559,9002857887516692086932),(1560,609136625549358428175966994566),(1561,8560262142083443769477),(1563,73752444949314404689027219),(1564,138545982087233),(1565,16912228417),(1566,2064481),(1567,131407076245695),(1569,8191327264457543311495),(1570,136905774579814),(1571,1148554810553598168),(1573,7895918079571503816727),(1574,139654017458350),(1576,1148538315999994054),(1577,11437274089914821238809),(1579,75264709141079201391853694),(1580,9408961004756541432034),(1581,1076486768202145926),(1582,1076488417469587590),(1584,8302034751047723458720),(1586,9187451443338951557268),(1589,139649251549224),(1590,1139548161054310573),(1592,63778253305456582278062212),(1594,12544321962255732875284),(1596,756671264898752552),(1597,92365486825512),(1599,136905037242564),(1600,9076770979996407218326),(1602,10810269458237556883522),(1604,1008926177527193756),(1605,314471832295639664529508581396),(1606,1148557009912316094),(1608,118211795820692),(1609,1008926177124515936),(1612,1121531563521802441),(1613,129660541019333776495550486),(1615,959382182840967316),(1619,287228688618555566307414523933),(1622,1148536116774953113),(1623,7969930299079226622085),(1625,93091568137790504300855325),(1626,8523368657784919343254),(1627,1067452079008948356),(1628,1148548761964232863),(1629,70126220906306276448305288),(1630,139654017433777),(1633,8302034751047723122833),(1635,73753182904654541010337960),(1636,9002984002601856114836),(1637,1139514621720789020),(1638,1396180210076278806),(1640,136905574113496),(1642,999917878961954963),(1643,124825059259460919809728537),(1644,9076798002144061571207),(1645,1139472281932865557),(1646,8191327264457945768071),(1647,1121518367436087431),(1648,2793783),(1650,7822320299543273734169),(1652,16711999704),(1654,9408852905718818726041),(1655,9408965512754081022158),(1656,9408965514403348463822),(1657,70126220906298579530875015),(1658,1130525566757953671),(1660,1117009261793714201),(1661,7822122094977765023765),(1664,140201759989950),(1666,65289669010057028514816133),(1672,2454463750953809558968432324689940),(1674,103915929854108),(1677,11363577191111095369757),(1678,16912425073),(1681,1148557008301646014),(1682,9076870068535266394151),(1683,963883583378350217),(1688,11474343214599618478088),(1690,93695551328666361425813529),(1691,84628054382816122173046792),(1697,124825059259460919339827225),(1698,9187491977934352736390),(1700,2150190453584401461496005454520324),(1702,126033652970117782307250201),(1706,123708883836992),(1714,991339),(1715,9408695262138332397718),(1716,1148522920622260288),(1719,139103321325596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614025 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22bc19285c30b5d 0x57c47a835d05fa 0x51c178898704ee 0x51e06880050006) (w 0xc545048bf506f9 0x57e14080d10006 0x22bc43583091411 0x261c08280ff11ea)) (q (w 0xc49880ef02be 0x57e18c828101a2 0x12ca13bc00306da 0x284c3e386bf0af6) (w 0x121425e8753102e 0x140a3869b1262 0x9dc35a895102be 0x34414083151412))) (q (q (w 0xd5c66643258006 0x290435f85210e1e 0x15a41d0876b1426 0x25440af8147090a) (w 0x1b942ab88d504ee 0xc14083151412 0x16ea0afc3250ace 0x3740f682cf0dfa)) (q (w 0x19d435f844d0c22 0x24c42bd83090ce2 0xb8206ec3e50d36 0x1b8450983bf03f2) (w 0x23d42a1855310ce 0x159c0af88af01ba 0x9dc18a8a09064a 0xc24289510bf2)))) (q (q (q (w 0xc6414080d1000a 0xd0c617415f828e 0x16cc57883ed045e 0x179c2f58a1303c6) (w 0x51c1f2815f10fa 0x24c450e849d0632 0x34434d80050006 0xc5d040d18502)) (q (w 0x23520a3c0031342 0x9de199815f88e2 0x2114140c58b18c1 0xd02170ca0913b6) (w 0x59c253843502a2 0x1f543bd8a7f02d6 0xd5c3db838903b6 0x1b0c4228445078e))) (q (q (w 0x1a341998769130e 0x23d450e848512da 0x6f446a818b10ae 0x26840e088850526) (w 0x135426c814705c2 0x135c50484dd115e 0x546001895101a2 0x8840eb8145059d)) (q (w 0x17b43eb87c30f3a 0x21143708a1303f2 0x23d42d48a2904da 0x26840e088850526) (w 0x51617989870d36 0x1afc2d985ff06cd 0x1f5c0f881f91426 0x59e1c487d31482))))) (q (q (q (q (w 0xd740a2832702e6 0xa4c0a882f3130e 0x62c0e088851342 0x51c42b88f505c2) (w 0x22bc26a893112a2 0x276c26b8a0909ba 0x51e00180d109b2 0x1a3442b82770931)) (q (w 0x13640a382f7130e 0x34426e88af09ae 0x854546800312da 0xbf406884dd028e) (w 0xc06884dd115e 0x69c4454003828e 0x1c9c45940d18342 0x11b43308476828f))) (q (q (w 0x265a0a8c0ff0d6a 0xa5c26b81a196a6 0x135c26c89d284ef 0x168c218838c852f) (w 0x208c3298b71093e 0x335c3bc876b100a 0x22e2184c4d7090a 0x2b0218ac891018a)) (q (w 0x135c101800505ea 0x15c41f488f28633 0xf1c1ab83090ace 0x152c35b8c29125a) (w 0x140d3869b0abe 0x2842184c0ff09ae 0x148c5218ce903f2 0xf1c1f2806906ae)))) (q (q (q (w 0x3fc39d8c290612 0x127406481a70176 0x135c00284b10d6e 0x142b6855f0a96) (w 0x1cec469430989ae 0xc64184856d018a 0x135c10180050006 0x1a6c320430984ee)) (q (w 0xc0418443198d6e 0x12184c4d70406 0xc2618484d718f6 0xc962cd83770c25) (w 0xa7c3cc8adb059d 0x48214fc76f1206 0x3162090c30909ae 0xc262d985fd0c76))) (q (q (w 0xc6411082af16bd 0xa7c3e185670f3a 0x28040fc85ed05ae 0x324c1e383570612) (w 0x3fc1a5854b0abe 0x2e424288a50886 0x25fc35b868f123e 0xc040028a07052a)) (q (w 0x252c001820305ea 0x88613b81211412 0x88426a8c99052d 0x484504868f0d6e) (w 0x2d5444f412184ee 0x224c06288ba8443 0xa7e39288d284ef 0xcae0fc85f31735)))))) (q (q (q (q (q (w 0x67400280c5053d 0x48400185570866 0xcde0238301000a 0xc9c1a0c7d90711) (w 0x5c24d434b8ee6 0xb4c15785430d02 0x2af431e81730046 0x16cc2fe830918b2)) (q (w 0xd9e35b86e50d1e 0xd9c10980c5114d 0x111c1ae81050656 0x9dc20882210af6) (w 0x127437984b1062a 0x1434785a1090a 0xc0435b83930aae 0xc023833705ea))) (q (q (w 0x33c4af40478242 0x2a444b84213918e 0x256406788c08443 0x113c18d8378866f) (w 0x1c944c843679a2a 0xa7a1b6c9df13b2 0x88419b878d019e 0x88609080030aae)) (q (w 0x1adc1c985570425 0x136409080030442 0x67444c4213808e 0x84c180868f0212) (w 0x11c26a84dd09b2 0x7e42bc84b8808f 0x1f5c25e84bf03ee 0xe243e98a41147a)))) (q (q (q (w 0x1fc0bc4109864e 0x484298800280ff 0x1364101419d808e 0x11c09085a110ae) (w 0x4820fbc19d0256 0x7dc41f804701ba 0x215c26c80051452 0x4ac02381210b42)) (q (w 0x33c0af40dd833a 0x4842d0800312da 0x4240a2415f808e 0x4142d08a6905c2) (w 0x1fa084c8f506ba 0x2ef440b87db0f02 0x1b84422407f831e 0xcac509807f0ace))) (q (q (w 0x33405e818f0212 0x2b9c46a810506ba 0x12c41798557130e 0x6740908003090a) (w 0xa540af80dd11ea 0x1402389511452 0x11c0028a29107e 0x2ebc1ae816680ff)) (q (w 0x22144d0832702e6 0x261c0c581c1028a 0x24c42d082f305c2 0x28c205ec9db11ea) (w 0x136451480bd0dbe 0x3740af807f09aa 0x11c4a88121033a 0x1fe065859e808f))))) (q (q (q (q (w 0x9cc03f81af050d 0x141f2868f05f2 0x51a05ec003008e 0xc18980bd1542) (w 0x1fc4b840bd800a 0x29cc554807f8196 0x12c430580bd0a46 0xa440238215093a)) (q (w 0x25c54540bd8006 0x1ddc3ad815500da 0x5e401d87450e82 0x1e045c887d702f6) (w 0x205c3b588230f8e 0x1d0c25e8cd7054e 0xbe413986b506ba 0xc4c0b18215090a))) (q (q (w 0xa442b88005032e 0x9d407c80bb0192 0x32c023895b017a 0xbe4139403b8006) (w 0x1402388950546 0xa4405e82750ae2 0xf9401d406d8006 0x29cc03f403b80da)) (q (w 0x1a0c2f3803b0a46 0x12c4148806d0196 0x155c0238003093a 0x22ca01dc0030626) (w 0x2a343078c470622 0x135426e84d9113e 0x11c10a80030076 0xee02383030d1e)))) (q (q (q (w 0x1b645380c5119d 0xee02382ff0075 0xb845d0407f8472 0xec4378002812f) (w 0x2ee01d896d00fe 0x8540018a770a61 0x2ec03f803b008e 0x1ec09f809680ff)) (q (w 0x8540018a9314c2 0x276c26b8a0909aa 0x1fc26e88af09b2 0x253a001c0470076) (w 0x281a01dc5e90be2 0xaaa023c94b0bee 0x1cf203dcbcd18f2 0x1ce4023824f0bee))) (q (q (w 0x1d9426d8005079a 0x1a5c2f3807b0b66 0xc000803b061e 0xc26d8005178e) (w 0x14ac1bf82da8077 0x1dd42d7836e808f 0x1ce4503407b901a 0x136c002807f8e6e)) (q (w 0x8146b340978006 0x5a41598af7049e 0x81c225822f08b6 0x1a5c2d988c517de) (w 0x22b205dc92d0dca 0x1214251807b05ee 0xb4426d80050d0a 0x1cdc14680030076))))))) (q (q (q (q (q (q (w 0x85400184db000a 0xdc45c0407b8076 0x33c199895d11e6 0x112c117855711a6) (w 0x179c34285b30d7e 0x1b9404b803b0002 0x26144b5892d178e 0xc26d80050e6e)) (q (w 0x3fc02340bd80f6 0x93a023c2a10ece 0x23ca066c51b04b2 0x22b40668b9d1072) (w 0x1a9c24287ff008e 0x25c34b85e70d0a 0x26144b58bc70dca 0x2f42f789d900f6))) (q (q (w 0x136c00287370002 0x33c6b740478006 0x25c39b896b008e 0x11e00184db000a) (w 0x1ee02382f10075 0x25e4ec85e913a9 0x26141e282fd1159 0x12c419780bb0736)) (q (w 0x42f38685093a 0x11c1478bc70076 0x136c002873700fe 0x207451b40bb8006) (w 0x22b4062819b00f6 0x1cdc14780bb05fa 0x1a14002803b008e 0x121400184db0002)))) (q (q (q (w 0x163404781868003 0x150c2a989e68007 0x18941d885c0800b 0x18dc3b840478d32) (w 0x1ee10e806508d6 0x2ee35c860514e9 0x153c05ec5571191 0x5a415982ee819b)) (q (w 0x268405d899281bb 0x422c80cc8177 0x23ac35c86328213 0xd5c2a789eb13de) (w 0x1dac5208bbf105e 0x407f80bb0212 0x91c16940bb8542 0x164c25e8c930ca2))) (q (q (w 0x283464683c70ace 0xfc4417835711de 0x2a7c5208a3d177e 0x3fc35a876d0ed6) (w 0x143c67441098542 0x1ae43018ad68243 0x4c00b8394828b 0x51e1da83b1085e)) (q (w 0x30aa0aac0ff1565 0x27a0afc63b0b36 0x216a015c02f0056 0x4a017c0d501be) (w 0x33a20b3c43708aa 0x1cec4c841798a3a 0x28a439d89a082f7 0x29ca0d7c4e1033b))))) (q (q (q (q (w 0x13544d281f78c12 0x2d4a101c1af15be 0x13542d0820303ee 0x5ec4ec41af835e) (w 0x6be26f81af03ef 0x80e456873b1131 0xb0a102c7390dc5 0x28f425e8a4b0ca2)) (q (w 0x4d43b6876b153e 0x2efc64d87c4840f 0x2c7c4174213820a 0x672110c2a1020a) (w 0x1944ed40998132 0x12443404239910a 0x25141df8220848f 0xf02110c93f11be))) (q (q (w 0x1adc2d084b10a8e 0x41407f888c849f 0x284439d899884b3 0x9d63d488e484e7) (w 0xde2127c24f0131 0x882143c23b047e 0x25ca110c1050ea6 0x7da146c9850e76)) (q (w 0x33a430482730442 0x2dfc17d8303051a 0x9d42b886b70a2e 0x2302110c1af0132) (w 0x2de4147c0c30e76 0x4d432c8aba8523 0x1cec5ea4207840e 0xccc103429f9852)))) (q (q (q (w 0xa8e4cf88d319b6 0x25cc29986271ad1 0x30c1038213064e 0x1574151873b1182) (w 0x3e412783570ae2 0x9d411082030326 0x81e21581af0132 0x24fa110c7a51211)) (q (w 0xefc0b2424f98f6 0x2dfc1d781f70bce 0xd5c25487c31066 0x18b421586b7078e) (w 0x166c48c828d1856 0x156414f815f04e6 0x264103824f0a8e 0x2d9c14885108547))) (q (q (w 0x189c29982a30406 0x93c25487c50ee6 0x57c139855d0856 0xc940d583c706ae) (w 0xa3411086b70dca 0x156414f859b1232 0x6bc04c82070a8e 0x4d41478cda8443)) (q (w 0x2efc07f87c50ee6 0x884181820316ce 0xf1c48c8357051a 0x151c2ac829f0b36) (w 0x1adc103842b0aba 0x4ea103c099035e 0xccc0618221857e 0xa4656583f4851f)))))) (q (q (q (q (q (w 0x11dc16e865f0589 0xaae3c285e08547 0x81c15fcb531349 0x81c5a98adf0b42) (w 0x2d4c4cf42078b42 0x159c331872c858b 0x7e43a985f30546 0xa8a170c3bf0d6a)) (q (w 0x2b5a0a8c1510cc6 0x1a6417081f70c12 0x3fc04c86b7035e 0x2641808203049e) (w 0x15c466b42f3840e 0x57c1e3827506ae 0x156414f415f8d6e 0x4e43b5815f0a8e))) (q (q (w 0x9cc0a281f700d2 0x1a6407f82f3049e 0xc041018b67035e 0x516103855d0132) (w 0x2640a282f50519 0x2cbc2d082bf040e 0x51604c820705fe 0x324a0afc4e513a5)) (q (w 0x5420d7c5470ab2 0xcfc504415181fe 0x54213ac145040f 0xefc0a842bf83f2) (w 0x2f1c5d5415183f2 0x25e2f7809685e7 0x8ba187c0ad01d1 0x2b1c5df43118c02)))) (q (q (q (w 0x9d62a782748627 0x66c06181090269 0x29041f8410981fe 0x1adc09a8a0d0ed6) (w 0x66c07f81090186 0xafe35882be8213 0x53a195c145132d 0xd5c61584a90c5a)) (q (w 0x1adc0d783c70b36 0x33a450082fb12fe 0x1574466414f8a2e 0x53c4778769065f) (w 0x33a44bf8a01077e 0x192a0a7c51705f6 0x30c199819b06ae 0x15740d788cd078e))) (q (q (w 0x53c45284e700d2 0x252c14a86b712ca 0xc240d7414f940e 0x139c07f82e11402) (w 0xc0417a88a512fe 0x5144e9894b029e 0x53e13a832b16a6 0x259426a8109065d)) (q (w 0xbfc539897f114a 0x53c30582f90606 0x51413a832b16a6 0xb8653981a0829f) (w 0x5140a785130c12 0x17e4503414f84ea 0xbfc4b2432b9296 0x265c2ae88cd0212))))) (q (q (q (q (w 0x25fc18188a509ce 0x9d40a2832b05f2 0x144c1704109829e 0x53c2f3810913a6) (w 0xe62084c275028a 0x17b44ea4145885e 0x26620a7c17513b2 0x5d64cf89910bd6)) (q (w 0x25c213acc6b127d 0x422170c96b0e4a 0x162c37041098a9e 0xcbe33189748657) (w 0x54627386b502a1 0x41ae82130199 0x84e2f98150819b 0xcde4c9873b13d1))) (q (q (w 0xdde084800113c6 0x264c1bec73713d1 0x4241c7c9eb06ff 0x115461543a18002) (w 0x23ac2c78ab919e2 0x2b3c2ab88c90ed2 0xddc0a888a10a3a 0xa544e785f90742)) (q (w 0x1c944f786e5128e 0x424000899313d2 0x192447d41518b8a 0x2e4407c876b0522) (w 0x23ac27380690322 0x25ec17d8bf51142 0xe841bb83bf02a2 0x27bc4a389cf0bf2)))) (q (q (q (w 0x44c989e90e4a 0xc2400241518212 0x1c944f7815113ca 0x4241d0899313d2) (w 0xdfa002c3770002 0x29720a8c1090002 0x18b446488fb0f66 0x163c615872d0aae)) (q (w 0xefc2f580cd11d6 0x2284273899301fe 0x258417c897b0606 0x27a44e7800505fe) (w 0x41bb815113d6 0x30c05e40cd8212 0x1c0406689e50176 0x25ec18188a109ce))) (q (q (w 0x27ac17f896105f2 0x273c1bb800502a2 0x27a2002c1090002 0x1405dc9ef0e4a) (w 0x1608480011326 0x2ea05ec58b0b59 0x27ac304851914e6 0x424000899306fa)) (q (w 0x57a002c377000a 0x332c4ac40bb89c2 0x30602f80c0819b 0x1f7a084c5ff081d) (w 0x12dc15541518e82 0x18342ce415f8772 0xaae00683988523 0x173a1bbc3bf1699)))))))) (q (q (q (q (q (q (q (w 0xb5655888fb05aa 0x276a1bec41f0b99 0x13221bfca0909be 0x1c3a1d0c5870a06) (w 0x1b242c383af85d2 0xf162828c468783 0x28621d7c679075d 0x28621f4ca210e62)) (q (w 0x1faa1f8c99b0e76 0x154c22d8013001a 0x2adc174874d10f6 0x141466a86c915ba) (w 0x359450e83e90b0e 0xfa64cd8a251306 0x102624784fb0991 0x27d41f883e91405))) (q (q (w 0x266c3928a1887d3 0x107e5f686cc87e3 0x4d2217c66d0991 0xfa20b8c17102ee) (w 0x2954251417787e2 0x13bc065813487d3 0x7ce0f9861a87e3 0x17742ed80530421)) (q (w 0x10de3578bdc80a7 0x54a221c689194d 0x27e2226c6670ce2 0x1cdc4fc446d8e4a) (w 0x3dc6884471932a 0x13d4278889e88ef 0x127e39289fe8933 0x129e4b0800112c5)))) (q (q (q (w 0x12ce43f8065139d 0x276a25bc3cb0991 0x12e624e84f519f2 0x12de2c28503096d) (w 0x12fe281858518c1 0x1b14264867d0bc9 0x137e3608adc89b7 0x1386228801307c1)) (q (w 0x10ba272c5851985 0x1b041d0442f8cce 0x144627a8d108743 0x25b228dc007024d) (w 0x154418f4107820e 0x1414674431f8a76 0x25f4000897a8a43 0x14c62fe85be8a4b))) (q (q (w 0x25d2189c2a10625 0x1dac54f8a3d14ba 0x139c06184590eda 0x7440ea85e08a7f) (w 0x15b600289628ad3 0x2c00a871d1051 0x1c9449645718022 0x24d42868bf68af3)) (q (w 0x14f22b8c9390ae2 0x15c4286853d8d22 0x164e39889348ae3 0x14ba2cdc7311259) (w 0x8f437986910bfa 0x29ca11ec1d5039e 0x248c11e89350bfa 0x3174265459f8a1a))))) (q (q (q (q (w 0x29cc2cc81131856 0xde422745a98a1a 0x1aec12482430b52 0x171400882fb0ae2) (w 0x166c49a45718b3e 0x2c00a88290ae2 0x15e449c45718022 0x2c00a88290ae2)) (q (w 0x1c9441445718022 0x24b400a800b0022 0x166e28f853c8af3 0x153c1bc873f01ad) (w 0x209c2278567008e 0x1cc449a80011856 0x207c1df85cf0c5a 0x1f144198af90b36))) (q (q (w 0x7540e784a90f86 0x1ac42e282490486 0x20b435b85711236 0xc0442e82d10af2) (w 0x20a42f681f91262 0x24b4008800b002a 0x35e35b844e808f 0x90c02383570b26)) (q (w 0x15e441685c5125a 0x5441488911262 0x23f2023c0110016 0x24c444880470606) (w 0x11c17d8848808f 0x5400580111262 0x29cc20c40479122 0x209c28b85fd1632)))) (q (q (q (w 0x1ae411e89350002 0x15c448d80471246 0x90c0ea81d11262 0x4400580151122) (w 0x7440088386808f 0x161c26f423d83aa 0x2c03c88288493 0x11e0238011002a)) (q (w 0x243419980cf0465 0x2fc50d4079924e 0x7fc1e185ce817f 0x73c1d341ff8d66) (w 0x17f4389437983aa 0xe9e2fe823c870f 0x2402227c73b1211 0x2e406583151386))) (q (q (w 0xc5609581cf03a6 0x32c18a869b1201 0x443a8846862b 0x2c00a859d122e) (w 0x1a3c0ea81cf0022 0x35c49c44df8c12 0x35e121835706be 0x2d3a1fcc3f9111d)) (q (w 0x311c19045718b0e 0x1a442fe8b190bba 0x74428285798d72 0x113c48f824303aa) (w 0x7540e885788b37 0x14641d341d58486 0x1ae4227891f03aa 0x76c6a441d58b36)))))) (q (q (q (q (q (w 0x542c988288487 0x153c1d3c0110016 0x1e22bcc44f123e 0x7d40fd876d153e) (w 0x212c0cd84030276 0x2174346831503aa 0x1a4414829509e6 0x1aec369860b1002)) (q (w 0x245c00088470a0a 0x137c40f868f0af2 0x2c1d3844f123e 0x1e602380150022) (w 0x7640fa8a9f10c1 0x155c45c43158eda 0xe9c227891f00f2 0x247c2ab83a680f3))) (q (q (w 0x16240e444df889e 0xb6446e80ef0cc2 0x29045588c5305ae 0xb3c19383890fa6) (w 0x137c00c80eb0336 0x1acc06b81f9052a 0xbd417f88491002 0x141436985e700f2)) (q (w 0x245c00088470d76 0x212c1d3868f0af2 0x20a4023812b03aa 0x4400581d3002a) (w 0x66227891f039e 0x20a203cc7371389 0x2c00c89c50e6e 0x1322008c011002a)))) (q (q (q (w 0x2aba00cc6bb0a0a 0x324a06bc5070226 0x6403c40eb853e 0x441cc83970b0e) (w 0x10b4211842701d6 0x1c9441640798022 0x9fc322407980f2 0x3192075c5e10bb6)) (q (w 0x1a469b41c989fe 0x7560c983f083a7 0x2f521d3c5870031 0x108c213842d00f2) (w 0x1cc45ea40798022 0x1e44fb80051056 0x442168423084e 0x16340db809287e3))) (q (q (w 0x108e2bf8cd88127 0x3052123c6eb048d 0x2b340a9442d800a 0x12ba26fc405089f) (w 0x341f8457981be 0x85c00b858d9852 0xfe4260459388ea 0x110a1fcc4dd090a)) (q (w 0x2dbc1134443867a 0x16763978a328b37 0x2d42147c19b051d 0xeac4a0459f83f2) (w 0xefc15145a99586 0x722151c6b503f2 0xc624780350062 0x16b42a0854d09c1))))) (q (q (q (q (w 0x116c22f84ca806b 0x16be0348c168393 0x16e636283d71661 0x107e03484f9083d) (w 0x170e24986a1186d 0x21ea1d2c4310749 0x16cc29844318afe 0x13dc5ed45318d22)) (q (w 0xeb61d685788aff 0x16403484350719 0x4ec0b584a10156 0x1df455581350182) (w 0x315a02cc0c50ee6 0xf8a055c5b3188a 0x30600380770212 0x1d32084c35d149d))) (q (q (w 0x1c3c38582e90ba6 0xba4388416b8b0e 0x33d45d483a718ba 0x1af41b1816b0cf2) (w 0x5ae36885870a0a 0xba4388860918b9 0x19e467a8ba9074e 0x190a1b1c5870a0a)) (q (w 0x1c2c1b982e90392 0x1af40b583630e1e 0x2ea21b1c5870a0a 0xe36334866d0782) (w 0x14141b183c1878a 0xdde273837686c7 0xf8e21084290ac5 0x6b60d683cb0019)))) (q (q (q (w 0x12ea21ac0ad1921 0x3fc51e8d43171e 0x1b2c38181068af3 0x41e36581068b8f) (w 0x171c4b7854f094d 0x4b6096896e8bab 0x14740e4824905c1 0xb5c0338d308bd3)) (q (w 0x2384272835d10ee 0x17a40778113027e 0x41c14a85d5025a 0x25ac4af85c712de) (w 0x24ec0fc85e70c12 0x259c17d89570606 0x1752083c51d19d2 0x147408386d30d76))) (q (q (w 0x183c56b41078d22 0x171e39d8964825b 0x17564ac830506c6 0x25642ea81070b8d) (w 0x15b4389860b12d6 0x1434182456d92de 0x182c18245c78da6 0x41c1e283630bab)) (q (w 0x129c54b842b12ca 0x16b2083c96f0ada 0x1c074436382fa 0x41c170895881d3) (w 0x33d462e83a6820f 0x161c28282e18cf2 0x1a2426b8c8a8857 0xa9c0f944a78ade))))))) (q (q (q (q (q (q (w 0xa9e33c870e83e7 0x135e6288b7b07c1 0x15b6030805b0e89 0x15be1e183bd1671) (w 0xe4a2f4ca471475 0x11442f445ef8d6e 0x33a467845f788aa 0x13fc24784c88c27)) (q (w 0x1c420346198d76 0x18de2c388b68c37 0x82203bc07718e1 0x32d2104c5b30c02) (w 0x2b41cb463987ba 0x190630c8cdf0b62 0xfca074c00f01d1 0x33ba1d2c3f5074a))) (q (q (w 0xa0c32246438dd6 0x16cc300844a8c93 0x192e3fc89528897 0x49a326ccf91141) (w 0x161c264874d092e 0x30c46546518d82 0x1da44fe46599146 0x1b1c1ea8be08ccf)) (q (w 0x5a432485dc8cd7 0x19be36382a505ce 0xbba338c2eb0e9d 0x1b1c10586d50506) (w 0x116c18d866e8ceb 0x16cc363889d05de 0x8fc00a869f055a 0x2c424b84930cf2)))) (q (q (q (w 0xd0c165852e8cdf 0x8fc34f85b3054a 0xa9624b84930cf2 0xa94173866f0bb9) (w 0x2272152c5b30d8e 0xa943408afd0832 0x1a7c36385b3055a 0xb2e11f8245002a)) (q (w 0xb2c33882cd0a5d 0xa9434083230dd2 0xab42d986c7047e 0xf3437842a58d3e) (w 0x1c7c60a42cb8852 0x1a0416580170dd6 0xbd406c80af07da 0x16ec21f8265059e))) (q (q (w 0x8c0f48abd0b7e 0xab42d986c70416 0xb2e15280150d3e 0xbbc34087090c91) (w 0x1a7c15680ad015e 0xb2c2ee889d08b6 0xb3a057c6c70b66 0x1a7c0f485bb04ca)) (q (w 0x1d94373801684cb 0x2c41ef86810a72 0x8c0818675023e 0x177422d80af04ca) (w 0x5415282cb113a 0xab42d986c7001e 0x19d432240158d3e 0x22742ee805107b6))))) (q (q (q (q (w 0x16cc15686c7041e 0x209c01d8846815f 0xee1788015015e 0x2272008c0111259) (w 0x82c36a863f07be 0x88c1f682cf02e6 0x16cc01d800703da 0x8a01dc69f055a)) (q (w 0x994167862b0686 0x16fc2dd83ed0766 0x83c1cb81ed0446 0x17742ed86d503a2) (w 0x1a7c15685b30d8e 0x5cc12940af802a 0x1b9431e8169016a 0x16cc55e803b1266))) (q (q (w 0xee057869f055a 0x7b45fd866b076d 0x109431581530b76 0x1b1c57e86810936) (w 0x5434f82ad0b66 0x19ac1ca40b18076 0x9942df803307da 0x1a7c15685b303d2)) (q (w 0xc8444e411f802a 0x74605785b3041e 0x20ac17a87171389 0xec00a81d1105a) (w 0x18aa058c11f0162 0x7b42df85bb0766 0xec34f85b30162 0x88c1ef403b823e)))) (q (q (q (w 0x19d444e8051072e 0x16cc01d820b0c7e 0x440578015055a 0x16fc0dd83948077) (w 0x83c1cb81ed015f 0x1a7c2d985dd0bb6 0x1b1c01d8011002a 0x6ee1f8883c8163)) (q (w 0x2be34f80af03da 0x7a413284ab0b7d 0xc8438481690d02 0x2274028867505de) (w 0xab42d980af041e 0xec00880150d3e 0x2ba01dc0b10d8e 0x2c600885b3002a))) (q (q (w 0x74636383dd17c1 0xb3c2dd83430c55 0xe540198bfb0766 0x20f2019c69f0b66) (w 0xcc2df81ed00f2 0x15a4105811f0046 0x1a7c15686c70bc2 0xec0e880b1002a)) (q (w 0x1bec31540338b66 0xb3c00684950d02 0x16fc2dd83ed0766 0x1b1c08f839703da) (w 0x2c400a869f055a 0xf5c1e885b303a2 0x2a7200ac03b0066 0x5400581cf06f2)))))) (q (q (q (q (q (w 0x744058803307a2 0x2e34f85b30076 0x1a8a00ac4951601 0x160c5ac403388f2) (w 0x10b44fd403b82ba 0x1bc4214864480f3 0x252420d89f88163 0x5760c888b4823f)) (q (w 0x73e31d82470025 0x74668e8bcb133d 0xf2111c47113f5 0x1cdc39a89970656) (w 0xcac2c38240807b 0xbcc01e899f00fe 0xcac422403d8b8a 0x1cec3928a091462))) (q (q (w 0x88c01e8a291342 0xf600585fd000a 0xf4120c1d11829 0x228a005c00b0bfa) (w 0x2ec201ec8a10002 0x178c1128247976a 0x10f4097826e84a7 0x1b9434b82658dfe)) (q (w 0xbbc0b4844b0c4a 0x83c00585b30d8e 0x4bc21e85c084df 0x5a42258264854b) (w 0x1b9434b800b0b66 0x174c5ba42658c4a 0x189434b85b30b76 0x4bc12f8310855b)))) (q (q (q (w 0x1b1c13282ad152a 0x189434b800b0b66 0x23141528a94825f 0x16cc13782b3025e) (w 0x4c31286970016 0x149c2a78528825f 0x4942f08b190bfe 0x1b1c0978051022a)) (q (w 0x22208ac20f0b66 0x1e5c51741259812 0x1c24177412f9452 0x454120425f8d02) (w 0x83c58c81158022 0x37401142658376 0x1804145810303c2 0x51c18580dd8d8e))) (q (q (w 0x14400585270d3a 0xa2e10783dd07aa 0x27e4152c4850885 0xab64f48a2b11a6) (w 0x19ec17185a50e1d 0x17f462c849b04be 0x1b1c14586910a1e 0xf74008820f0b66)) (q (w 0xa2e0dd826500a2 0x51c2988cb718fd 0xa2c294852305f2 0x9941ea83dd0016) (w 0x9a438642658376 0x99417d81148517 0xbec12041158376 0x87e21e821e84cb))))) (q (q (q (q (w 0xbdc00585b304ca 0x27ea132c1bb0026 0xa2a165c9eb0002 0x174c10780510d8e) (w 0x902132c1bb04ca 0x14417d801104de 0x4c13282e30376 0x33a418542658376)) (q (w 0x45613281150016 0x51e34e814701b9 0xacc2dd81e1045d 0x1b1c06e825f087e) (w 0x3765f786010b66 0x126c06e86970481 0x14408a82f9028e 0x4c107801107ba))) (q (q (w 0x91437840dd8376 0x37c21341158642 0x3040f740d581aa 0x37e0618ad28183) (w 0x15c2055c5fd0155 0xf8426741478d82 0x6be2a781ae84bf 0x2aa132c0bb06fd)) (q (w 0x6e400140ab8b8a 0x9be24a84228007 0x17da096c6930259 0x17cc1bb428b8b2a) (w 0x74e27981d28567 0x102166c5950bd1 0x17cc2d740418022 0xbbe34d857a85c7)))) (q (q (q (w 0xb52178c2930f79 0x139c30a42d58d66 0xa8e2f982a285ef 0x57a185c36706a1) (w 0x1374295415f896a 0x22c4065896e8623 0x1b2c000824086a3 0xa8418882dc86cf)) (q (w 0xde6008816886ef 0xdfe150868b0585 0x26844c983671329 0x1a2c19e8a5a872f) (w 0x43408b885a87b7 0x16cc2ff8a8887bb 0x13c436643ed8d8a 0xc044af43f18d0a))) (q (q (w 0x1b042c38cd88833 0xee458c89d48837 0xb7444781f103f2 0x1ad42428a41147a) (w 0xd1426e80ff0542 0x1a2426e84850196 0x27621a2c00113ba 0x10e442144238e62)) (q (w 0x12ae39289988927 0x12d667a83e10031 0x3bc088859f1311 0x1bac21c803e8223) (w 0x28cc35b8ab91702 0x14741ab835f0b92 0x179450a44cf836e 0x192c22a84510952))))))))) (q (q (q (q (q (q (q (q (w 0x4ac33b86eb007e 0x115430945278d6e 0x2ae421c85270e16 0x7c428e86b70b1e) (w 0x133e35a84cf15e6 0x252293c301020d 0x25610d847b0a76 0x11ee4f68a5113b9)) (q (w 0x11ec04a80ed04e1 0x1a3468d87bb1556 0xae40db89ed019e 0x28ca04ac8d70542) (w 0x2403e40ed8dea 0x3540c0814d063e 0x115c23985c90126 0x86c2d38439007e))) (q (q (w 0x147449a81b70a82 0x186433340d58606 0x235c23984511772 0x10e42a08551007e) (w 0xbec4c488f70b4e 0x25bc4d1812b0c96 0x17541e241818602 0x4ac15c82d10d22)) (q (w 0x4fc0c089b684e3 0xc7e2c385b1195a 0xa2c01f86eb0c25 0x14142c389b70872) (w 0xa6451544579162 0x346c54f87d50712 0x23dc443885f06ba 0x6dc0e088d71346)))) (q (q (q (w 0x27b422b818b037a 0xc7e15088b1063e 0xd4a22bc28b0b59 0x16b4167817d050e) (w 0x16dc145867b0dda 0x269c01f870b0e22 0x15442a6854118ba 0x18642d88cdf07fa)) (q (w 0x141435d8935091e 0x2a5c1e281070b0e 0x184c33c84b487fb 0x11ee2c3850519d2) (w 0x159225ac6bb0726 0xff425a84210852 0x19e4309452985a2 0xe9e2c38505074e))) (q (q (w 0x262223dc42108f5 0x22c4293831f05f6 0x11ec1e88cf0863f 0x11ee21083a70b0e) (w 0x14a618f82710a51 0x14a2295c6bb0725 0x26240be81270aea 0xf8462e816b0e22)) (q (w 0x33d41e28ba90a56 0xe9c23d86690cf2 0x4ac2c385050842 0x19fc2dc417d863e) (w 0x75c0fc82cf142a 0x27721d3c59b1486 0xe9c279847b8726 0xbfc4a980630526))))) (q (q (q (q (w 0x41c54b83c50bce 0x262407b827106ba 0x62c4f6831f0d76 0x141401f828b0b5a) (w 0x12da1d3c8f70b0e 0xebe2c384d1075e 0x128c11281fb0721 0x76c1ce8a7f0f3a)) (q (w 0xbc44d6876d0ee2 0xebc4ee84f3043a 0x28842f3816b142a 0x16b40c584450d76) (w 0x4ac1a885870516 0x254c149831f00c6 0xbd44b7868d05f2 0xe3436940638a0a))) (q (q (w 0x5bc44383a700c6 0x16b40df81b302da 0x27b401f89a30516 0x141435d85510a8a) (w 0x14141e040638b0e 0x16c4218856482d7 0x620b6c5050d76 0x19e4375842b035a)) (q (w 0x5ac174870f0e22 0xff200cc5870d76 0x262418f856504e2 0x161c031816d0032) (w 0x10a425a4019926a 0x10e42d640198032 0x14142c3801902fa 0x2852031c0ed0033)))) (q (q (q (w 0x29c44ba416b99d2 0x1c944d1416d890a 0x5b41f5813682df 0xbfc4b783510d1a) (w 0x25d440b87751162 0x5b64ee89ed090a 0xa220bec0631345 0xd641ad86650662)) (q (w 0x1eec5df865d0982 0x27740b6864f0f8a 0x23dc369858f0a32 0x1a3400e826b0bce) (w 0x127424284dd06a2 0x268c18186911442 0x3fc17f896f0542 0x5f44fe86b50c96))) (q (q (w 0x1adc4a982f91312 0x235a00ec16f1466 0x181450a853f0aa2 0x27b40968a7513ba) (w 0x5bc51986b7003a 0x3fc17f896f1346 0x26240be89fd0c96 0x76515895305f2)) (q (w 0x235c0e08b1d0ed1 0x5b62208c7e825b 0x84c50a817d887a 0x87618088b1003a) (w 0xedc17b80070281 0x34020a0c1530736 0x18f457e427186ae 0x8742fc81408513)))))) (q (q (q (q (q (w 0x16cc2fe83051456 0x4ac1098069142a 0xf94168801d042a 0x127437a8a330d6e) (w 0x133a0a0c691090a 0x7408488f70222 0x128a084c5270d6a 0x1e7411280571376)) (q (w 0x1f043e181b714fe 0x4240778bcf052a 0x179c0fc82a31456 0x311c150868d142a) (w 0x22c428e852719d2 0x121426c86910282 0x1bd451982d1003a 0x2ae42a880d48223))) (q (q (w 0x86c4ee40d58a3a 0x27b404a81110a8a 0x147455c852701aa 0x12bc3168a46812b) (w 0xefc4f685cf076a 0x277409e85e70222 0x20ac3488393188e 0x163c04a810f0216)) (q (w 0x7e428e86b70d6a 0x4243e18833003a 0x16042a6803e812b 0x4fc084c9b70b16) (w 0x44423d410b8302 0x1adc17d89891346 0x5aa087c01913fa 0x42c4c489a3012a)))) (q (q (q (w 0x147408789ed05f6 0x42204ac01913fa 0x42604a80d50302 0x268c08481bd0259) (w 0xbec06a898911ee 0x644fe8527003a 0x43c4f64095812a 0x2564d180ed012a)) (q (w 0x5aa06ac7251465 0x28cc00c89fd0426 0x254458801d0dea 0x17bc51940ed8a1e) (w 0x3b44ee81098e4a 0x42451540ed9456 0x17643df82d68213 0x44403189fc8217))) (q (q (w 0x3b44f6810913ba 0xbd408340639346 0x74a076c0631312 0x42624289751492) (w 0x2fe429684491671 0x28f43f984a50bea 0x1db43b5877114fe 0x43e1df85f3090a)) (q (w 0x4462428b610565 0x50a096c5771671 0xefc358868d090a 0x4f42b9812c827b) (w 0x44408480fd01e6 0x12a088c0cb0d1a 0x12e5198bff0cf6 0x268c0cd88d70222))))) (q (q (q (q (w 0x3e447b810f0276 0x42407780f301fa 0x262410a8a21142a 0x135400e806900c6) (w 0x22c4065850513fa 0x143c4f6868d012a 0x1bac2aa803e81e7 0x22c40c888f717fe)) (q (w 0x43e0318989012a 0x1db40eb8a7f16c5 0x235a088c13b180a 0xa54088819b021e) (w 0xc2451589a30bf2 0x254458801d00d2 0x43e2d985fd0d22 0xec65e8033007d))) (q (q (w 0x83c02680510bba 0x1af40758d451a4e 0x16cc2fe80631312 0x32c34680f3021e) (w 0x121404a88b101da 0x143c4f6850513fa 0xeda019c9dd09aa 0x11cc04781530056)) (q (w 0x235c47b80330842 0x68c0cd8191110e 0x1a4428780951162 0x3b407985b30bfa) (w 0x268c10c818b13ba 0x135400e89dd00d2 0x22c4065850513fa 0x27b4076868d012a)))) (q (q (q (w 0xbd44c4402b8a1e 0x7c4201403380c6 0x235c13480c30336 0x28cc2a88bff06ea) (w 0x268c14a811b02de 0x25bc00e80631312 0x22c44ee84e70066 0x2f5c0c4403b812a)) (q (w 0x1c4450a853f02c2 0x33a446b86eb0dda 0x15445ff858f06ea 0x268c4ee80951162) (w 0x35403189890056 0x25bc4d1803b0012 0x5441d2403b8066 0x28541df848d03f6))) (q (q (w 0x1e743f985d719d2 0x1dac3b881db147a 0x3e40c88b910b36 0x271c273803b11ee) (w 0x17e404a88b100d2 0xac4d1829513ba 0xcc4b7849d003a 0x6600c80d48067)) (q (w 0xce4d1803313fa 0xd4200cc0191345 0x33a4025403b85ea 0x268c00e82150e4a) (w 0xfe03189890056 0x90a025c3df01d5 0x285454f8d1b03b2 0xbd4674876d12de))))))) (q (q (q (q (q (q (w 0x66c60284030276 0x1a44e38a2111ae 0x13627982950bf2 0x28f467489751429) (w 0x23dc07c8b910ed6 0x1a401d804d007e 0x262401589a3003a 0x22c44ee84f300c6)) (q (w 0x644fe8485012a 0x5aa01dc03313da 0x3bc17a896f0212 0x13cc00c89fd0076) (w 0x22c400e803313da 0x262401589dd012a 0xe4a00cca2b00c6 0x18c4c4801d8d7a))) (q (q (w 0xd9c51740198032 0x30f4505402b8032 0x7e41bb402b8056 0xce34686b101fe) (w 0x108401dc0070c45 0xfe2d980eb1862 0x31fa026c3df1861 0x122459c4051887a)) (q (w 0x18e25084a3090e 0x28ba04ac1c90e15 0x103206ac1d10602 0x1c1408340ed879e) (w 0x98c21d80c081e7 0x14c463f815309be 0x41e3048ae08183 0x2ce05a80b30d01)))) (q (q (q (w 0x2d60118afd15ed 0x21a087c73712b1 0x1841fb408784ce 0x446214864280c3) (w 0x3cc4b6810f12d5 0xccc53782c281e7 0x154c4fb410f8542 0x162c4fb411b8a86)) (q (w 0x364600412d8b02 0x1afc375870e827b 0x1a341888bbe8283 0x54600289d08287) (w 0x7ca0b0c1170c71 0xac4f6416b8552 0x1644088416f93fa 0x7ce35d81068303))) (q (q (w 0x12f401081710f11 0x2efc19d84a705ba 0xa841bf80ff0d6a 0x1d5c3ba87c7090a) (w 0x2c4c4028a3d101a 0x37a010c68d0196 0x7ca0b8c3db0f6a 0x186c0dd41f38a12)) (q (w 0x71628581c507a2 0x866360859110f5 0x5fe0c1846102fd 0x86e07988bd19f5) (w 0x22c210ec0cb0c2d 0x9c213424381aa 0x99e00289f0804f 0x14c42dd83b10c55))))) (q (q (q (q (w 0x7bc2fe85b30d22 0xa4e15b801484d3 0x25fc28785050a49 0x331a146cce9051a) (w 0x18ac1db85bb03da 0x8341ef842102a6 0x14c2ee85db0476 0x1cc44b941ed8b66)) (q (w 0x83614689851312 0x242146caed0941 0x2c6c1cd83b915fe 0x1dc43ce87f3131e) (w 0x1c8c5f881930276 0x1a4065899f0bf2 0x142427f89911326 0x2c444d18005132a))) (q (q (w 0x16cc35c893f1132 0xbe400580f30bfa 0x135410682fb0d22 0x34c469409199d2) (w 0x1db454f8a7f140a 0x27a403480cb0276 0x13fc0d3830913b2 0x253c1018b770a12)) (q (w 0x135417c80f313f2 0xbec002873b19d2 0x8340488c3b0016 0x22c1da816c8123) (w 0x331a045c5fd0b66 0x130c38740d38c56 0x40c05a8afd02d2 0x17f42d986910d72)))) (q (q (q (w 0xaa62848cba82db 0x12a159c2eb0391 0x98c0f78421000e 0x1ae463f853102a6) (w 0x12e2fe85b30d22 0x1414175c6f71419 0x1ec44042f799d2 0x32c27985f90142)) (q (w 0x22944f189d308fa 0x150c4a58a07132e 0x8c13c86d5050a 0x34373849515ee) (w 0xbec00885b30c4a 0xc401680f30d22 0x98c0f780290552 0x17f4298800b18fe))) (q (q (w 0x26ba03dc3d70772 0x5a4115867f098e 0xbdc3808103016a 0x17f42d9869100f6) (w 0x31fc29882630022 0x2d60b68ce880f7 0x220406585f905e1 0x265c45289e313a6)) (q (w 0x1354282894b140e 0x313423180a10566 0x82c12e80b501d6 0xaa403d85e10bb6) (w 0x98c0f780310052 0x31fc29881d7005a 0x2c07985b30d72 0xa62fe82fb0022)))))) (q (q (q (q (q (w 0x1dd444d83850275 0x1a406587f70fe2 0x2d6c3cd402d9296 0xee42f081f10bb2) (w 0x1a42fc802d07e6 0x278c4e982950196 0x252c5038997114a 0x1354282850909fe)) (q (w 0x33a42fe85b30d72 0x3cc17d80290736 0xa610680910016 0x126c37882e50d01) (w 0xedc0698009047e 0x351402584210852 0x2c348850f0a32 0x17f42ee820f0bb6))) (q (q (w 0x33a437b85b30d72 0x64505402d8156 0x1ee22d8d448063 0x2c424d82e51629) (w 0x34c311823f0012 0x3ac10584210852 0x16cc34886b90bc2 0x1464287800b0bfa)) (q (w 0x331c21f80d28163 0x12c05883210476 0x17f42d986910a32 0x33a401682eb0016) (w 0x12e36b8996805b 0x109406e40b18062 0x1ec00780070c46 0x16cc62c83090d22)))) (q (q (q (w 0x1ee28c850f0bfa 0x188a05ac5810281 0x1cc444c40d3801a 0x18a421e874681bb) (w 0x1694008870f15fa 0x178417380b501a6 0x2c4287851900f6 0x1ae401683090206)) (q (w 0x33a42fe85b30d22 0xb610680910052 0x1fc408f8b2b07e5 0x17e40348d4d0f36) (w 0x27e203dc9f91292 0x155c46540b58e62 0xe6c03d833301a7 0x34a03dc9d113c2))) (q (q (w 0x1ec29881d7051e 0x143c28c89d100d2 0x26544a488a313e2 0x135401682fb000a) (w 0x2c079802919d2 0x2c52005c20d0122 0x2a014c6ef0a6e 0xb32005c20d05f2)) (q (w 0x2262016c63b07ae 0x1c8c2ce407b85f6 0x274c2848a788123 0x3ae505868f0d96) (w 0x82081c15113b9 0xbfc07940218e66 0x50634a8cd0823f 0x27fc00087cd0055))))) (q (q (q (q (w 0x1f344d24151934a 0xee01d87ca82db 0xa4a0f7c50d19d1 0x1084130420b8012) (w 0x16cc19086451862 0x2d4c2908150841b 0x4844f74151934a 0x14048420f82a2)) (q (w 0x246516820f141a 0x27fc0a8838713dd 0x1461e40918122 0xb7440482c282a3) (w 0x1ad43e287bb177e 0x83e34582a101fe 0x1032115c3031611 0x59e20585df02ce))) (q (q (w 0x80a12ec7270121 0x29d445242618606 0x1ae418188a104c2 0x1cc44d442618c0a) (w 0x98e10a86cb151a 0x98c01883030079 0x22c2131c261093a 0x98424e803d0456)) (q (w 0x22c2115c30304c6 0x2441e2868f0db2 0x1814399871d114a 0xc7464642618456) (w 0x98e3478591002a 0x2134028c62500a1 0x1ae4184822f04c6 0x112c2d9822b0c0a)))) (q (q (q (w 0x1ba415a8b148457 0x11c115823084f3 0x2a3418182611162 0xf2115c6cb042a) (w 0x37445842618a42 0x5ac16b40dd915a 0x5ae168838b05b6 0x229406e812104c1)) (q (w 0x98621c89b681bb 0xc2142c7310061 0x27c400082938dae 0x33a4286851713c6) (w 0xe22154c99701ba 0xace0c581c1176a 0x37606e81790551 0x3020bccd551181))) (q (q (w 0x16cc34886030602 0xada060c3090756 0x18a40fe42a9847e 0x14c40a9804d0602) (w 0x16cc2fe830918fe 0x2c16886b90d22 0x264c0008c3c809b 0x33a42868517132a)) (q (w 0x18fc106415381ba 0x2c16886b90612 0x54c44c420d8bfa 0x73e15481ce82a7) (w 0x3162116c22d0a61 0x2c16886b90f96 0x54c39980dc8553 0xec400781ce856b)))))))) (q (q (q (q (q (q (w 0x22c02682a904d2 0xc04539816f0182 0x8ac00582d10d72 0x17f42d98691056a) (w 0x96a026c0dd0296 0x5bc0038301043e 0x13428f85170552 0xad411585b30bfa)) (q (w 0xa4426404d83de 0x5cc01182d3055e 0xc2431e8305157a 0x22c42d985fd0296) (w 0x8ac00582d1009a 0x97415a804701ba 0x27e2014c0dd02a6 0xaf461940478e76))) (q (q (w 0x22e07f8c4a809b 0x11d423782170555 0xf545c9840a8183 0x36006814481bb) (w 0x102c21c806f0901 0x13c0b3406f880a 0x504079404f808a 0x51638e8bba8283)) (q (w 0xb3a0a9c0130b19 0x1c2c523867b0b6e 0x15d42a2815282cf 0x5c0a941cf8aaa) (w 0x16cc01d81ec82a7 0x7b607b8b8c8077 0x7be2fe85b30459 0x2c541448115007d)))) (q (q (q (w 0x126c0f781e90592 0x8f434a803b084a 0x16cc17f87cb001e 0x1ae400582d10bfa) (w 0x150c37c8782807f 0xedc2988c7f0592 0x3c003803f0aa6 0x16cc00582d10f96)) (q (w 0x3e17f85fd0d72 0xfe4c980011329 0x27840028a3f13d1 0x4560a089e30a0a) (w 0x87e4cb85051329 0x8ae31d859515b9 0x324c2d982630631 0x30ac31e817305a6))) (q (q (w 0x2c00880f305a2 0x281c39880310456 0x1ae40a0850516a6 0x6441a581ec845b) (w 0x324c47782d306ba 0x1a411685910b32 0xa400584d5052a 0xc4115850913a6)) (q (w 0x14145a98a070e62 0x27c44a586b90282 0x50410f80f305fe 0x3e00780aa83db) (w 0x146428289f90e4a 0x3cc0a0821f03da 0x24fc398894e8157 0x50428c800e83db))))) (q (q (q (q (w 0x401881450962 0x12c07981150156 0x45405580010062 0x27c40028292801f) (w 0x3c287899709fe 0x2ae597800f8282 0x30e4169854b1851 0xc2431e80a90e76)) (q (w 0x4400780f30296 0x3a054c0ab0122 0x2a4184819f187a 0x32054c0ab0122) (w 0x544007400d8026 0x11e02389948027 0x2b52009c00f0026 0xb4c011829f055e))) (q (q (w 0x18f461e8173157a 0x1c9c00880910612 0x17f42d986950d72 0x3c07980130296) (w 0x2ddc1848bd48157 0x268c1648625002a 0x3cc34a86b91622 0x14c463f85b3001e)) (q (w 0x23044c987d10736 0xa405480690156 0x50400984ff001e 0x4e08f800f049e) (w 0x4c0a08b2113b1 0x276428489f8802b 0x4c0a080010153 0x14244ee40ab802a)))) (q (q (q (w 0x2ac399811582de 0x540a08013093a 0x1cbc00ac99f001e 0x13fc4e840ab801e) (w 0x14244f0419f8a26 0x5ea0cfc19f139e 0x54007817b8a12 0xfa116c1410026)) (q (w 0x127408a822d0e76 0x3c00a80130156 0x144c4ee400f8282 0x67c00289ed002b) (w 0x2ac0098141001e 0x4e00a8114801f 0xb4435c85fd0b8d 0x3c15c868f0016))) (q (q (w 0x5ec0028b7c802b 0x27c201fc0050152 0x1437981030a32 0x2a428280ea8153) (w 0xfe37985c5007e 0x622054c20b04b5 0x2bcc16e88ed06ae 0x349435782a1086e)) (q (w 0x31fa055c45d08b6 0x3ae2fe85b3038e 0x2c642ed82290419 0x18d43d98a410156) (w 0x16cc00586b903ae 0xae400289e10bfa 0x23b2055c029001e 0x10dc15b831d02fe)))))) (q (q (q (q (w 0x126c09487c7162a 0x12840048007101a 0x2ac298839b076e 0x24407586f90166) (w 0x16ac08d85a50656 0x148c06585430aa6 0x2c16886b913c2 0x3c15c80050d1e)) (q (w 0xf9426a80290256 0x842055c5b3007e 0x18fc58c822903fa 0x14c44fb862708b6) (w 0x12b42a3855918fe 0x27c40a5800b05a2 0xae400280ab0a1e 0x157c0a940ab801e))) (q (q (w 0x8bc5bb40b38a96 0x442fe85b30896 0x68200ac0ab002a 0x17f42d9844b045e) (w 0x2ac28280150022 0x1440548152802b 0x2c16886b9002a 0xf94347800f0572)) (q (w 0x16cc05584ff007e 0x98c0a940158bfa 0x331c02986250c8a 0xae400582d10d72) (w 0x17f42d9868f001e 0x265a028c245047e 0x19140a58a070e4a 0x141435c82630122)))) (q (q (w 0x2ac00a82450b66 0xe5424b827880a7 0x18940f78c7f03ca 0x144104805302a6) (w 0x44055868f002a 0x2bd467084a4802b 0x278c4cb80cb0d1a 0x794298839b16ee)) (q (w 0x2c24184970376 0x7c4184809109aa 0x176c10682091632 0xa40958505098a) (w 0xf942fe85b30d72 0x3c15c84ff007e 0x28c0ab002a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,8301967182756440096913),(2,2072663),(5,16711999542),(6,981900731069595794),(7,16711999540),(8,163),(9,1135044009858662472),(10,1139547610426319054),(11,119860593524883),(12,138555177050236),(13,10920940892388331790341),(14,136904298799287),(15,812120101421584147895967621137),(16,309514329519489540355665600537),(17,102266259734690),(19,7637681711578803675270),(20,16711999512),(21,138546787311701),(22,1148544913069760719),(23,8265100695865148883040),(24,138555176222816),(25,255041945365559174463708405780),(26,569520428339955512702639071392),(28,4422080338314117699579800034803847),(29,343045504566658774626771640332675624386728),(30,1139528367697231896),(31,1139547610426318920),(32,9408839371277886283926),(33,981897982156013608),(35,14362091606),(37,15033409632),(38,70125999554385140944257157),(39,574474001738252496559116836999),(40,1139547610426319059),(42,8191322753158112985223),(44,8701440948655185068350039644151833),(46,6862963503626974257287),(48,812120101089506725772176596997),(49,6896306499370463381959342223949830),(53,77077507502606249610174614),(54,8486204919017993052181),(55,574471886044236158666949558407),(57,7674552683927042113669),(59,7785431311701242953865),(60,16644751480),(61,136901479104536),(63,15033376833),(67,130302598029444),(68,138553498476640),(69,963857185367072791),(70,77078356093387481265307760),(72,139654688727166),(73,8301967165713808564359),(74,631424986976067856666034036886),(75,126457259958377),(76,2031713),(81,62870636653085369849487502),(83,1139514621251829917),(85,1139547610426319062),(87,70126036425336046155350150),(88,138555177042016),(89,16980230301),(90,117656133484609),(91,968373436358566035),(93,1008916275814670423),(94,9408852906269245825184),(95,14647097636781151133702),(96,68010121084113462272213138),(102,1139514613868953628),(104,702645111263600673),(105,1139534415144861724),(106,138550613057660),(107,1013428126947205273),(110,609136625549358438072846942343),(111,84628054238687739957616648),(116,810733705035423879),(117,75264635345095156267843784),(118,70125667467950870095790215),(121,1474612),(128,9408979023553566990526),(131,136905708208329),(132,2089306092920309132497576909807638),(133,2292093043198753985496359578574870),(135,2352920464969080453205648971374612),(136,1148553160346550491),(141,1139534415145844822),(143,16711491636),(144,136904701649109),(146,16913268857),(150,9408852910117939150934),(151,138555109933176),(153,17281748995341499459303909360840900616),(158,9298118379386046562428),(161,26297272802364132197343252),(162,1040509),(163,1148541614467752086),(164,1121519462786007094),(167,126457259827241),(168,794711),(169,14631420108),(170,819741999438700567),(171,2231322579062277784231813463719958),(174,5829873724570430832665),(175,51512574883901990418802218112551149618),(176,8523368657784918974599),(178,108202919607636518030991401),(179,347128892969724892073561635916995079086228),(180,1148522920622260386),(181,6287839163020111044943508718927876),(182,17046683773),(183,138552828133500),(184,309511608144956658305802051592),(185,1139514621721690274),(186,126457259827264),(187,7181353014),(188,123708883075100),(190,16711999693),(192,1148553160346525911),(203,711652310518341665),(206,16643981409),(208,17047486560),(213,77078097798411661318832287),(214,8043748802220925706402),(215,139102516789344),(218,9408979019151762096290),(221,9798992004),(226,69823399119555766512722052),(228,1076479072627450006),(229,11400619292548458135574),(230,548888),(231,15101182109),(232,2064505),(233,84627943648308485461057558),(234,84628386424209449347653654),(238,1315075283132653572),(239,1315079681447600132),(246,11275313192),(249,16711868617),(251,13422567496),(255,108202919607636518232317959),(256,262474118076930293647676858374),(257,10201341976),(258,16643792961),(259,16644833376),(260,127008022798471),(262,5132066196105277809248635220033704),(263,582584350045143931915580874082809567977492),(264,819750800968704134),(265,3800421132487614603289),(267,1013429776953188487),(268,1148538315999994006),(269,954862087518232597),(270,13909241395077011767321),(271,1121515610670022720),(272,217895582757038166813528195080),(273,16644751446),(277,9408979023553030185167),(280,139648177807384),(281,419247152002633912475140212972383449022470),(282,136893493051416),(283,1035947774888738918),(284,9150485859658302169097),(288,2064632),(289,138550612819992),(291,9664077865),(292,1148557009174143191),(293,32702415023542671729326757736682542253991788879876),(294,1148522919883980959),(295,11275083816),(297,89467890033738357926076454),(299,762659318920820336917485920260),(300,711652309847171095),(303,4990042280206309504228332823298182),(304,9187491980683064377497),(306,1117015866312695895),(307,139103255052384),(309,292180448775620523464566497305),(310,9408979010355534913694),(311,9076811514592278274183),(312,140201759989823),(313,15435874401),(314,17047027752),(315,6198808653876867432469),(316,9335174024611935772819),(317,105014636109975),(318,732948758678933967724783665156),(320,9408852906269178667168),(322,1135044002879111233),(323,105015575683230),(325,1148536666665394383),(326,1481732661621325844),(327,26598766346961997491544072),(328,1017930627264356516),(331,1008916273667170389),(334,97318457409577),(337,255042247670882120309248696342),(338,37782178881774034973245469),(339,1148553159809589438),(342,623986465153303151583282241586),(344,10201538584),(345,792349633160537377042269175849),(349,139094663888924),(351,257522661258232982507327135769),(352,11400551742402673942569),(354,17047486576),(355,136905774579798),(357,1139547059529613432),(361,1148557009912176828),(362,8376907544552654404374835960995895),(367,10367601624420723245078),(368,42374233867021091497122782124558704840),(369,89464311009554755215458329),(374,963880278937100359),(375,77078356160943122459934879),(377,2080889),(387,684615319523917848),(388,140204444541135),(389,631423777459803794196403568796),(391,6641530511650326749316),(392,11474397279238576349204),(393,287228385538451353318900047892),(394,3133412609026164062598347889658009812836974598),(395,92367097438248),(396,631425893781113015585283154082),(401,9076897086833086128283),(402,9408965512752537133215),(404,1040455223679312073),(405,1148557008704381135),(407,103366958002694579468787734),(411,14227873876),(415,15033376864),(416,15790705695160042651680),(418,5050815193622252935072953691086873),(420,1013398437381013534),(422,11363577191111229612061),(423,84628054382800728808906760),(426,123153691844704),(433,68010268680583499658551447),(435,8120885333),(437,1013398437112578076),(438,17047289928),(439,66524815999006),(444,140200551833772),(445,136899465838646),(446,160630559239959010684460686725998973337622),(447,11363757332347545362452),(449,1835129),(453,1491011),(455,16644735060),(457,136905708282057),(459,136353804877888),(460,950348591616016516),(464,9408852905719624179910),(465,9408965512753544028359),(466,6653432566578523140752670048976900),(470,73752444949314405024342149),(477,77078245480481431196590214),(482,9408961008055076266199),(483,1148557009710866622),(484,128452537793670347789828144),(486,9408884439714182586569),(492,8191327264457945718919),(494,8265109703064537825376),(496,1035941177416278150),(497,138553499181212),(500,841892318282209901978952572948),(502,127008023060646),(503,8264843959344669401113),(504,13872496543862660702281),(508,26297272838395678129823769),(509,9002984003701568995476),(511,314463368744842560120769683464),(513,2292130184724220264900957787332628),(516,9076811516241478590662),(520,6715317487940734992405),(521,702645112270397461),(522,75264118773201901591314632),(523,616563963369094323334083297414),(524,1121506268646277172),(525,9408852906269715611783),(526,9150287705672744869909),(527,2454463750953809491419386186244116),(529,109959551975489),(531,932334193106534532),(534,16643981399),(535,1103503968993730758),(536,9076811514592278274198),(537,9371648634557662142485),(538,968391031363133587),(545,37782178872765186451062813),(547,5829873772402676318229),(550,1135042911354323140),(551,9298258019017209553092),(553,534855084371945943980223701127),(555,77077323035183658147897504),(556,84628054292730935486103572),(566,117656267702337),(568,14362288214),(571,20106967047813607907172984244184227860),(582,12618036865012607426579),(585,8302007728900068868255),(588,900803496478711893),(591,1144031960680284225),(592,1531272257522401300),(596,11437445230550093045801),(597,126452360945766),(601,7822320286348798533641),(603,9076811512392852299977),(604,1117002664724045849),(605,12617996333166656798742),(607,1013428127551529120),(608,11363577188362450542617),(610,69823731201487537983512728),(613,999917878962077846),(616,1013428127551529110),(619,5172623584951930333818784113606856),(621,71939609662750368669941926),(624,8486484173537817460935),(626,8302007728900203085969),(630,1008923978503233625),(648,2454463750953809545457633442578452),(653,6715326495144419672197),(656,136904701649111),(661,136904298913993),(665,1148557009912430780),(670,140204444418249),(671,255041944922882352690147565590),(694,14647043593583743614985),(695,262474421489152474352848510994),(700,68626385329632782282434230964862771225),(703,84628386370159656816549910),(713,1013429776953229513),(719,93696104915636158239940630),(724,574469468081893935421320233092),(734,129757942939812),(737,972894630655205523),(744,46690918414464883328204257694746591252),(747,89464347903039054343880729),(765,117111478493331),(777,9408965514402811543758),(780,1121518367436087494),(782,130857387614409),(783,15089828501747556081668),(789,138554371571884),(793,9408979023552627327135),(795,9408979014756534509774),(800,75263823593770421912248452),(803,114852565098911132782813244),(806,9150539907249797234761),(807,15827828880634030923796),(808,5172571587238781630184716607094918),(812,7895909108658213396501),(835,13872496543862660726837),(871,108203399286036679835312166),(875,123153691705409),(876,83571272851480),(878,9372067469871890833462),(879,136347965653105),(904,140203706269886),(916,574473699433001609407595872390),(930,1787965337157812228),(932,1751958533056086060),(933,1823994134176776196),(934,9408852906269715513494),(936,136899466231862),(939,3547445),(945,3514641),(948,26296534901074886576562205),(953,3514649),(954,3547417),(965,3252517),(969,77077212197062438848536726),(974,3481897),(976,3547433),(979,1783483730447679532),(981,1121515609998917656),(982,9408812373322977501337),(984,7969961830873688367239),(986,2531609),(995,3547447),(996,1148557007630229663),(998,17046675521),(1017,3481929),(1018,3514697),(1021,9408852906269245431953),(1022,14610298737421724516418),(1025,100063947268150),(1031,108203214782563847118676038),(1042,3514721),(1044,80273342496832),(1049,3481959),(1050,4990042282019735149658621567631494),(1057,8302007728900270194847),(1065,93696104744499372399837215),(1069,1008886589873487968),(1075,1117012568181407864),(1076,75264118746180302954217619),(1115,9408979014756333183182),(1151,26297272815874931079487513),(1168,287233222164179615407499583508),(1170,7261870196599025378302320429162534),(1172,77078356160941473528201374),(1185,716156463525953600),(1210,103366958002694580072947734),(1230,12544182333623846993925),(1235,7859209291242790887558),(1238,26599504284276740992434184),(1243,9187491980683265704089),(1246,1148557009710989502),(1254,1148557007630352543),(1309,9408812373322977894598),(1310,3383639),(1312,3383607),(1313,217896187293743957622208512008),(1315,140203706269907),(1318,11437512784544503603222),(1321,9408839395470833500310),(1324,7969952822025367494789),(1331,977347095474798656),(1338,1121531562716569813),(1341,1144053408673546268),(1342,2548021),(1343,3416405),(1346,9003074081740625051817),(1350,65974992961560),(1351,9961593105315117785094),(1354,1148557009576886460),(1359,3416373),(1361,10367592619970448998420),(1365,3514709),(1368,3383655),(1370,136347965653057),(1372,9408852906269245431961),(1377,972894631594893460),(1390,1148557009711120606),(1392,136905708339416),(1394,2352977417162469306897847113949204),(1395,136353804632183),(1396,648558482811068425),(1401,11437512784544503603238),(1402,11437553318590417379366),(1406,1148555905367113890),(1411,287228688618555550912372457492),(1413,117656133574742),(1415,8389402688),(1416,1024097),(1418,1126036811544150194),(1419,812122821762932697843678519313),(1420,136904701427878),(1427,103064763441275221303656456),(1430,2109588500407897883224606415044616),(1433,15348087403687419478024),(1441,102763306749625409193877529),(1442,999917878961578119),(1443,9076811514592278274246),(1447,9076811516241478590614),(1449,17047486529),(1458,1013431976446263329),(1459,85768416796697),(1462,314463368375831114154378469384),(1467,2080865),(1470,117655328268374),(1471,1121531562716471449),(1472,9408965512753745215647),(1474,65289669037080275546341511),(1475,9408812373322977894601),(1483,812122821762932697843544236040),(1486,819742001116930071),(1492,9408852906269715611798),(1498,79169199677481),(1512,1130537662727880868),(1515,16040902799),(1519,9408965508355497582782),(1523,1004420922859847710),(1524,108203214755541699262603271),(1525,84628054382809525573066757),(1529,11437841578103627202598),(1530,1148557008301383839),(1531,1139547609419669705),(1532,812120101089506725772310945817),(1534,84628054328766330044620820),(1539,999917878962077719),(1541,5111771402567281864138860839272596),(1546,16913465464),(1551,217897093988108668594492219400),(1552,11474018942780788867080),(1553,2109588490735310590562870363340808),(1554,9076798001593969074199),(1555,108202698242201285109932073),(1557,1148557009912447198),(1558,968391031363379333),(1565,16912228417),(1566,2064481),(1567,131407076245695),(1569,8191327264457543311495),(1571,1148554810553598168),(1576,1148538315999994054),(1577,11437274089914821238809),(1581,1076486768202145926),(1586,9187451443338951557268),(1590,1139548161054310573),(1594,12544321962255732875284),(1600,9076770979996407218326),(1602,10810269458237556883522),(1604,1008926177527193756),(1606,1148557009912316094),(1608,118211795820692),(1609,1008926177124515936),(1615,959382182840967316),(1623,7969930299079226622085),(1625,93091568137790504300855325),(1628,1148548761964232863),(1636,9002984002601856114836),(1638,1396180210076278806),(1642,999917878961954963),(1646,8191327264457945768071),(1647,1121518367436087431),(1650,7822320299543273734169),(1652,16711999704),(1654,9408852905718818726041),(1655,9408965512754081022158),(1656,9408965514403348463822),(1657,70126220906298579530875015),(1658,1130525566757953671),(1660,1117009261793714201),(1666,65289669010057028514816133),(1672,2454463750953809558968432324689940),(1677,11363577191111095369757),(1681,1148557008301646014),(1690,93695551328666361425813529),(1719,139103321325596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614025 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32c10d81b10965 0x62c3b981350272 0x49c16e81850f8a 0x2c54269831d01de) (w 0x1ba4028832304f2 0x118c35780230412 0x7c413f820d08be 0x2c642ed80910c4e)) (q (w 0x1084262830901d6 0x16cc2fe8011002a 0xae409582d10d72 0xa4005800f0542) (w 0xfc1f284d50d1e 0x5605584ff0a0a 0x8e3e28773026d 0xfe2a3855902a5))) (q (q (w 0x54674402d805a 0x29040af8578802b 0xa841fc84c10f66 0x2c2c4f8405189ba) (w 0x33a400985090a32 0x278a029c3e5002a 0x33a4289851902a2 0x14419a89968123)) (q (w 0x1ae404880210b66 0x135430180290016 0x5467480130a32 0x86029800f07ca) (w 0x2c2029c0151879 0x2460298521002a 0x54054c0b513f9 0xdfa048c091132a)))) (q (q (q (w 0x105a055c1350f6a 0xd940f88201006e 0x83c16e833b065a 0x193c18880510286) (w 0x171453a89930196 0x12c401082a10d72 0xa404880ff0d6a 0x24fc007868b0016)) (q (w 0x1cc40108990806f 0x17f40be803a80a3 0x2c16886b90d22 0x2442588021002a) (w 0x266c01b403b8242 0xde30282150b66 0xea058c18d0155 0x14438c8731006e))) (q (q (w 0xde3978731132e 0xdc018873b1345 0x545154037802a 0xcd44cf4015806e) (w 0x32c32787bb0982 0x14c5038a7513d2 0xa404886b90bfa 0x5434580370016)) (q (w 0x8401b89d9001e 0xc4c1c080aa8017 0x1a3406580ff066a 0x3e26e80010056) (w 0x273c28289d11322 0x227c17c897914ea 0x1adc17f80f30606 0x861d18cee802b))))) (q (q (q (q (w 0x3c4e88587085e 0x5462386691322 0x227c4e782f912f2 0x3cc53a83030016) (w 0x73a007c6b705fe 0x3a00ac5190502 0x1c42007c6b70726 0x141435b870f05c2)) (q (w 0xd8c0e440298b0e 0x161c31b82490516 0x33bc2108564806f 0x182c007403b8222) (w 0x5b438c8018801f 0x28b2028c019001e 0x144029c99f0e3a 0x2692028c019001e))) (q (q (w 0x3c1b640918e32 0x265424f89f88157 0x1b4c35d800501d7 0x1a3c055860f0a32) (w 0x1332007c00f00a2 0x3b2028c497023a 0x20a2055c153042e 0x16a2076c11d0246)) (q (w 0x1dc1808729000e 0x182428f800b18ca 0x2d1a081c5fb0756 0xd430c41158d76) (w 0x44201ac5050016 0x47600586b70b02 0x19a45c3858719dd 0x1e3c12b41218cda)))) (q (q (q (w 0xc0407941238e96 0x28ec22d8adc824f 0xfea094c6c10b2a 0x36c64f4141876a) (w 0x52e35484768287 0x3ca0a8c3cb08a5 0x153c4a940e581ca 0x24f20afc94703da)) (q (w 0xba424184590ba2 0x66c0e4812901de 0x154c45d82770086 0x92469183570aae) (w 0x224c49f8ce504ea 0x150c0af849d0a0a 0x254a021c6bb0726 0x10e021815f83da))) (q (q (w 0x57e4a4800502bd 0xa2c0e4813f136d 0x9d431b82490b0e 0x7b44a985050016) (w 0x2542021c15f0086 0x10e49f8043062e 0x10e021824f1295 0x135a0afc2f501e5)) (q (w 0x2f420b6c4290b22 0x414151417b8cd2 0x5fe1a380f282fb 0x3ca0c2c1e701e5) (w 0xb3c07940e181c2 0x67e34f80f28313 0x3ca071c0e301e5 0x39c07940d981b2)))))) (q (q (q (q (q (w 0x71e35080f281cf 0x3ca0ebc2fd01e5 0x78c07941e58686 0x79e0f480f283c7) (w 0x3ca0f4c2b90609 0x2dc079417382e6 0x7b652c80f2816f 0x3ca0f7cc2d01e5)) (q (w 0x9b407941f1934e 0x80617780f283fb 0xc2a104c31901e5 0xae4187420b8572) (w 0x83e2e180f2841b 0x3a2057c0af01e5 0x35407940e98572 0x86e12180f281ab))) (q (q (w 0x3ca09ec13d01e5 0x2c4f240f382ce 0xa84659416793d6 0x19603280de8453) (w 0x37e2a4855b02a5 0x1342011c02305b9 0x8b6691863705d2 0x16d454a820b02e5)) (q (w 0x19445a280ab080e 0x108401b85430b0e 0x155c31b845b08de 0x4436085030242) (w 0xde69182490506 0x1d60e18075195d 0x2d0a055c46f0b25 0x2b0a090c4dd090a)))) (q (q (q (w 0x1240f880af0cfa 0x1261078405081e 0x1b3a057c24506a5 0x12e45fe41f18caa) (w 0x34140e2422f93b6 0x9ec38a41c587a2 0xf3431d860709b6 0x132433e86790996)) (q (w 0x2e1a11ec3d10d8a 0x134211fc48f09fa 0x15342a08017086a 0x101c5a28026802f) (w 0x161424783ab1586 0x440a980ab035a 0x5c2a685410a06 0x150c2a981ac802f))) (q (q (w 0xb643308c26804f 0x164438541ad9562 0xaa121c6c10dd6 0x150c0a9402b8002) (w 0x95e25f824f8aa6 0x128212dc58708ad 0x2a8c09a425d9556 0x2a7c53f83e884c7)) (q (w 0x155c4fe42698d1a 0x9b619983351196 0x27fc163863311d9 0x12a457a885306ae) (w 0xa8468d87b31482 0x2c4f981f90d66 0x155c4f088cb04eb 0x25f405489490a9e))))) (q (q (q (q (w 0x27ec4ca812705f6 0x27c2054c9fb0606 0x2a605482778e76 0x1bfc0598325014d) (w 0xd344f040a78dca 0x265405489f884f3 0x9ee00284708153 0xf3c1dd82f300f1)) (q (w 0x101c20786090bfe 0x123c2fd80770756 0x4428a86730cf2 0xa0600283e284ff) (w 0x3430485590481 0xeac207827f0922 0x17ec00880770a2a 0x9fe21c8562801b))) (q (q (w 0x17ec248800d0182 0x10ec31542898022 0x1a741488a8503c2 0xa46006867d0756) (w 0xa2406d8103025d 0x1244008800d0182 0x36e148848f0bf6 0x124400880c10249)) (q (w 0x3606d800d0bf6 0x123c13d80050151 0x2e140a9400d801a 0xeac2a0854d042e) (w 0xeb42fd81bb00e2 0x30634e8515001a 0x9fa06dc5ff19e5 0x132c203803f0a6a)))) (q (q (q (w 0x145408b83d302a2 0x14092410380e2 0x6ec060810308e2 0x1a7428a83ad0bf6) (w 0x45e1d5800d0286 0x2824517871b1461 0x113429a81070222 0x1004228803f02a6)) (q (w 0x6ec060807101b6 0x1a7428a83ad0bf6 0x3421c81170756 0xfc3978a2e81b7) (w 0xa04088ca291412 0x1c406d840b0c12 0x30408181170152 0x14541d685fb0376))) (q (q (w 0xeac00681430d3a 0x18241e7811081b7 0x45c06d840f080e 0x17ec0dd80710182) (w 0x145434e83ad0756 0x22c4be400d801a 0x21c050407182aa 0x7bc06c81ba810f)) (q (w 0x7d4119408b9922 0x5fc0c281888143 0xfe094803e81b3 0x141408a826f07c1) (w 0x1c7401540db8d76 0x2c21480da8207 0xe65a2803881b7 0x774243839d1909))))))) (q (q (q (q (q (q (w 0x87425184a1004a 0x964288a7f0196 0x2fe34680bf00c5 0x622088c50317ed) (w 0x322445b41158172 0x45e35d800b0302 0x150c031844502a5 0x18ec0a941258aa6)) (q (w 0x150c12480370aa6 0x26004851a825f 0x50e433800b046d 0x54636584f10c99) (w 0x5460a88499139d 0x1e003800904bd 0x6d436181690201 0xba45238a528203))) (q (q (w 0x30fa0aac5050b0e 0x14140aa82e90392 0x44ff41558016 0xd9c4be400193de) (w 0xf441d0416992f6 0x194c3318b0682ff 0x31c02f82208303 0x31e0f1804280bf)) (q (w 0xd020c2c39313a1 0x1a34199805906ae 0x278446583c709e6 0x153c2ab811b13a2) (w 0xa5439289ff0726 0x2a4451899513f2 0x27c435e80430d96 0x34a02cc15f008e)))) (q (q (q (w 0x1b2c05488a30336 0x11c4f88059132a 0x1c40858184808f 0xf1c1ab89f9052a) (w 0x7e423689ff058e 0x25f408d800b13e6 0x2a44518995008e 0x9d410080430d96)) (q (w 0x153c2ab89e11196 0x11b44ff82c71236 0x11c4be89950086 0x11e4fc899504ee) (w 0x3c02ccb7d13e1 0x3e02389f907ca 0x1b944fc8b8100b1 0xbe44be40598d6e))) (q (q (w 0x164476899506ba 0x232a069c04706ae 0x27c42ab854f04f2 0x29343e08a9f0e76) (w 0x27cc4be80710d66 0x228c06989f90016 0x11a038c6cb0152 0x1eea038c07105f2)) (q (w 0x13cc260839b04ba 0x19644f0826d0b7a 0x153c305862703c2 0x1b2c05488a30aae) (w 0x93400789d1008e 0x16448d837512fa 0x26544fc827700e2 0x3e0758047023e))))) (q (q (q (q (w 0xa92023c26910a1 0x7e4596405989b2 0x2c086886880e3 0x182c02140d38a1a) (w 0x2b9c00589f281d7 0x2232086c2d10d66 0x222a08dc19b031e 0x229208dc11b02ba)) (q (w 0x5760cb88ef0322 0x34606883ef1149 0x61643881a71101 0x6260d181a91149) (w 0x65e46a819b115d 0x68e2c8859502a5 0x3a086c6b50219 0x161c09641a9800a))) (q (q (w 0x6d62cb8cdc825b 0x612090c1210055 0x2c20a41858312 0x77635f822a8313) (w 0x8f20b6c6c102d9 0x2c67841e18b2a 0x7be346822883c7 0x71200bc0170069)) (q (w 0x139c08440358a16 0x7160af82088213 0x2ba053c011014d 0xc0c02140af8476) (w 0x85e14d80428413 0x10a10ec60f0085 0x181c02142298c1a 0x8ce17c80428457)))) (q (q (q (w 0x10a0ebc1d70085 0x8541084043823e 0x84610a8610823f 0x7a203ec21500f9) (w 0x71c07941e9842a 0x8562a6815281e7 0x19ec33480e301b1 0x38e005899881b3)) (q (w 0x8de6668c7505b5 0x1c3c316835702ad 0x25fc2f881f90486 0xf4407781191402) (w 0x8642c886eb0772 0x282a0abc6c118a2 0x116c615823b8e62 0x8f64cb85951476))) (q (q (w 0x90e398855f0061 0x5b44cb823d1926 0x78a11eca070016 0x1adc2cc8113012a) (w 0x118c0398880812b 0x89438581bb00ce 0x1e742ca828b07b2 0x214c12187c31926)) (q (w 0x7e4093809511de 0x25fc3598209052a 0x19e450385eb05f6 0x274c069816d047a) (w 0x2c50086b709aa 0x44e19f8a09132e 0x44c11ec53d1411 0x41a089c33f09aa)))))) (q (q (q (q (q (w 0xcfc50486b709aa 0x12c2ae80308487 0x274c279825d93c6 0x282408988a50486) (w 0x8f44e94113867e 0x27c414b825c847b 0xcfc50482430226 0x90e5bf82068227)) (q (w 0x1adc360826513e1 0x862121c3e50486 0xfec60583b507ba 0x584017802d0d3a) (w 0x344e9402d891e 0x34108402f8486 0x135401686cb005e 0x3405d402d8226))) (q (q (w 0xfa006c02d13e2 0xc40d4802d891e 0x13540068a090096 0xbe03f8a08801b) (w 0x324c21e84390069 0x13c44e9815703c2 0x13540058a0909da 0x282a01ac00d13c6)) (q (w 0x1664153403f8dae 0x214c1ab88ef0f5a 0xd343d98a410952 0xbec4bf86b303f2) (w 0x135429e829713e2 0x344f18113119a 0x265c35b80351402 0x2f7a006c33f1412)))) (q (q (q (w 0x309c316866117e6 0x1acc5208ab102ca 0x34093403583f2 0xbc104833f1412) (w 0x114640400d932e 0x834664402f87a6 0x28ec2cc8c93000e 0x123c3608c810c32)) (q (w 0x1e005816d0d26 0x108466480e907c1 0x324c09483e280ff 0x30ac1f1407f80fe) (w 0x1fa05dc59508b6 0x2c0b68693091e 0xfe0d7803e80ff 0x3a6247807f1476))) (q (q (w 0x29044bf835d1a69 0x4c442d876b0f62 0x332405c80e7015a 0x3bc2cc8c9311de) (w 0x1b0464086191476 0x2c5008693091e 0x3dc6108c52815b 0x57c4bf413183f2)) (q (w 0x332447780b90262 0x123c0c48c930b32 0x274c0348a010d26 0x2b405d800b02da) (w 0x23340cd806901d2 0x2c0b689d3114a 0x1fc1198006815b 0x13e450480ad0086))))) (q (q (q (q (w 0x229408984d513a6 0xfa003c997001a 0x1e4cb8007047e 0x139c26a853d13a5) (w 0x1c4f884e91412 0x8f2003c00d114a 0x1c4f184f509e6 0x68426a800d114a)) (q (w 0x363cc8224800f 0x282a01fc6bd020d 0x1740dd407f8352 0x60c0c3815902b6) (w 0x12c4025807e80bb 0x12c4133808880ff 0x15b203fc07f1412 0x11c3434089891a))) (q (q (w 0x18c0fe8114808f 0x7fc06381730402 0x2b60088697069a 0x104c68880f50249) (w 0xdbc676818f0562 0x29fc55880ad130a 0x2164428884f0eae 0x276404b84f107e2)) (q (w 0xa0c31686851432 0x11142ab88d31a46 0x1a94124815308b6 0x150c2a9808d1422) (w 0x1c8451685870d82 0x1cdc1c1800508e2 0x125c02281ba815b 0x1344114840d009a)))) (q (q (q (w 0x11540568503096e 0x154c2a1815308b6 0x1c8451682490d82 0xe0c00284710e6e) (w 0x2492022c73713d2 0x2ac442c87c703f2 0x104c20f40ad909e 0xdbc676818f0562)) (q (w 0xe0c1f880ad130a 0x234c3428721145a 0x2b62f886a50e6e 0x15403b8caf0375) (w 0x104c2884055892e 0x62c07780550562 0x95c28183a109a2 0x1a942f880ad13b2))) (q (q (w 0x28445eb845b08aa 0x154c2a1808d02a6 0x1a142c380110aae 0x9243168d2306ae) (w 0x11c439b8721145a 0x27a40228383000a 0x1a944cc40458e6e 0x96c09f874c80ef)) (q (w 0x92431b845b0a0e 0xe0c0028471011b 0x74c32f8be8815b 0x2ac401284a300c6) (w 0x213c19c877514fe 0x1a1c023885910a2 0x25ca012c0c50d0a 0x6340a586270202)))))))) (q (q (q (q (q (q (q (w 0x8040b988e5152a 0x266446080c5004a 0x1a5c4c6899b1322 0x92414186c10022) (w 0x1dc31b8445012e 0x142388d230562 0x1142ab86850706 0x961c180ad02a2)) (q (w 0x94023c1dd049d 0x1423880451326 0xa2c02a40258706 0x92412784630252) (w 0x4401385030b0e 0x1141168036808b 0x11c4012824f0656 0x153c1798383000a))) (q (q (w 0x106c41a40058706 0x742012c6c10b0e 0xecc0bd4005800a 0x2622022c62903d6) (w 0x9202aca150426 0x13ec204871108b6 0x2aa012c587091e 0x162c0a940778a82)) (q (w 0x1fe03f89f0812f 0x19e467a8c5b0991 0x2b6360870f0e22 0x2ee23c847302a5) (w 0xe62063c0f703a9 0x1d340268497009e 0x140c19483d102fe 0x13e399897e809b)))) (q (q (q (w 0x1ff2026c22b0099 0x18da05fc56b017e 0x64c44c40e984b6 0xd943d3410197ce) (w 0x2672083c16b06c2 0x4b42d6401b8036 0x44e2a185530156 0x45612481c9049d)) (q (w 0x2ac2ab802700e9 0x12c45fa85430226 0x161c66a8c430376 0x37431e811e804f) (w 0x18741f685ff0b66 0x28a03ac6c10752 0x23c22a824d042e 0x44677870f0e16))) (q (q (w 0x167c61280348147 0x1a740a040358d82 0x14040708cc88157 0x40206ec1c7091e) (w 0x93402e40e1834e 0x1760088083010a 0x20e45385eb113d 0x9aa042c6b304d5)) (q (w 0x26144ec86b309e6 0xc52089c8ad11e6 0x100c147813b03f6 0xccc34684f300d2) (w 0xd7c160411f852a 0x153c4f54125869a 0xe7c03040cf819e 0x894033899080c3))))) (q (q (q (q (w 0x2bcc3e1879d03e6 0x17b435581f906d2 0x21e412388e5025b 0x1224243856e8263) (w 0x52e0ce8a088283 0x1861cf828d00c1 0x1dac53f8a41046d 0x4457e41518eda)) (q (w 0x566008817282af 0x109a0adc0110355 0x4410041618022 0x5ce00881c482d7) (w 0x9320bfc0110c81 0x4402441838022 0x136008804c8093 0x18a008c011004d))) (q (q (w 0x98c3dd80fb1556 0x33e4222868d069a 0xa842a7824f13d6 0x30c0cb814b143a) (w 0x268446a8333115e 0x16ac10b80a4804f 0x454231837908aa 0x161c56e8d23049e)) (q (w 0x15c39282391462 0x1db422c813b01de 0x153c4f58cf904d2 0x52c01389870d92) (w 0x30c0cb8a2913b6 0x268446a8333115e 0x1b7c51440278482 0x9c2ab814a80c7)))) (q (q (q (w 0x9a43b640278482 0x276c4f58cf9045e 0x61e2a7814a814b 0xccc052818f982a) (w 0x268446a81970186 0x52c2ab88af004e 0x4409740278482 0x90428180631462)) (q (w 0x43a008c14b004e 0x27ac442868d0532 0x153c1ab818b0382 0x22dc1e380cf01d2) (w 0x28c436085870482 0x26840088507156a 0x9e51488d50296 0x1c9412081151461))) (q (q (w 0x28a401389870232 0x52c4d080110a0e 0x9040238a308023 0x44013ca290e4a) (w 0x284a008c14b1342 0xef405f4027804e 0xfd42d1839d0786 0x29fc3f98825003e)) (q (w 0x17cc3e087c30f8a 0x7e0ca846900ce 0x440a585570481 0x12c45bb821e8023) (w 0x11e008850516a6 0xf0c07a805b0265 0x18e59384a080b7 0x29fc558880f0945)))))) (q (q (q (q (q (w 0x4ec1f3876d0ed6 0x5045fc40a5935a 0x1dc453f87f30946 0x18e03480630eda) (w 0x239443c80a316cd 0x64c0d281a70202 0x1c0435d800b0316 0x189c0c140a38dca)) (q (w 0x33e64680a7017f 0x1aec5f388e5022e 0x48a07ac68f0e02 0x1db45838a9f0912) (w 0x31e34680c701ee 0x16c063823312e5 0x5d44cc806101ea 0xcdc005873b131a))) (q (q (w 0x29a02dc4670022 0x16640c181170c4e 0xb440898061939a 0x2c508868f0d76) (w 0x3d61198984818f 0x16c19b899f018e 0x141427f84d50146 0x16e61e80470022)) (q (w 0x13fc02d80cb066d 0x16e0fb82030022 0x25fc042806111dd 0x28044f186bb0466) (w 0x12c410f868f0016 0x141427f88a509aa 0x282c398821e80c3 0x12c402d8a0700c2)))) (q (q (q (w 0x16e02380110a0a 0x18b40bb80a500c5 0xb4c0d18add006a 0x128c19386570906) (w 0x1dac53f82691482 0x1aec258813b0eda 0x32c34680690dca 0x38406788e4806b)) (q (w 0xd40c981a716ce 0x1c0435d833704e6 0x186347800b029e 0x30f427f84d50406) (w 0x189c0ad408583ee 0x5743e48599014e 0x1a4435d803501a2 0x281c10f823b006b))) (q (q (w 0x22944e989e31402 0x11c02d814f010a 0x12c426a84ff0a0a 0x2b82023c0110016) (w 0x21635d805b81d6 0x582051c0470022 0xb403040a7836a 0x2dda030c4f716ee)) (q (w 0x18461e40c7805a 0x11c00880a30406 0x2ec2d6406183ee 0x441aa8030819f) (w 0x3862a781a081a3 0x7a2075c5850429 0x1cc44d2410185a2 0xc40298719021f))))) (q (q (q (q (w 0x4403080e100a7 0x46600584aa8227 0x13cc2328b650149 0x62c2728878814b) (w 0x294031813b00ca 0x13cc12782bb0b0a 0x1a44c9868d0196 0x1c94258810102ee)) (q (w 0x4408c862f0d56 0x29ec0cd811e80c7 0x272c4f780cb134a 0x5dc0058063142e) (w 0x18e25880110202 0xccc0cd82691665 0x13cc4cf8d6f0196 0x2c0a7806313d2))) (q (q (w 0x28c08981a100d2 0x14c008804700c2 0x2262029c01100c2 0x14e1b680530462) (w 0xb44f18035132d 0x2c5008007029e 0x3445034035914a 0x11c0518053006a)) (q (w 0x7a201ac01100c2 0x2c2c380ad02aa 0x18c01a89d280c7 0x11c03080a300a6) (w 0x82400840358022 0x2ddc0d04047806a 0x21e4123812c80a7 0x6dc0e0813080c3)))) (q (q (q (w 0x1382031c00b1332 0x28e06b88430926 0x159c4db80bb00c1 0x20cc43681f10e0e) (w 0xda425487c30f8e 0x7e403180a311ca 0x1aac31782fb12e6 0x53c28689a51332)) (q (w 0x28a030c0db0016 0xd3453d4063836e 0x23e442987c1153e 0xd4286800b00c6) (w 0x11c0fc801101b6 0x285c2a789ef0d66 0x1cc436e87251466 0x44005805300c2))) (q (q (w 0x35ba029c047006a 0x28ac2a789e9024a 0x2c50880470f9a 0x1d44008899f145a) (w 0x4401a8053058a 0x158410582d280a7 0x7c43c40618016 0x6ec5eb84a900e6)) (q (w 0xa2c1ec8c2b06ae 0x157c05981a3078e 0xb44c984eb00c2 0x1aec372809511ca) (w 0x5b409581cd01a6 0x2c4cc89970a1a 0x265c61e82d11336 0xf243e140a386f6))))))) (q (q (q (q (q (q (w 0x280444084a908d6 0x1cc29986210e76 0x6ec3168bd70636 0xf64615892906ae) (w 0x2cc0d183c70516 0x25401680610abe 0x53c06986bb0dca 0xa54005850d02da)) (q (w 0x30ec01840a585a2 0x29605180a50e62 0x28c052873b0291 0x3a409f81148147) (w 0xdac12d8178814b 0x51c09f801681a3 0x29f40f740178b0e 0x3444c984a9067a))) (q (q (w 0x5c398899912e6 0xbec1ab80a50032 0x2c0518587015a 0x2f5c03940a38a1a) (w 0xf644418a470376 0x7c09485950516 0x18442984eb0166 0x23cc0fc86b313d2)) (q (w 0xbec04a8985005a 0x73406986bb0dca 0x2844286816d0256 0x281c4cf8a190016) (w 0x267c5038c3b0146 0x96c0e7401f8146 0x1f4c0f782b311a6 0x1f045208335153e)))) (q (q (q (w 0x5c429801913d2 0x2b44798357014a 0x1acc00f858700c6 0x267c17d898503f2) (w 0x14c0b680a31422 0x4401a850d0016 0x1cc44ee4017808e 0xdb40fb89d3014a)) (q (w 0x143400b89d91322 0x7cc008800b006a 0x1f3401840118022 0x7e06180b0802f) (w 0x92a01ac01100f1 0x19840ed81d91562 0x1940b882210ed6 0x30c2f980690332))) (q (q (w 0x2842e64047867a 0x203433088310eae 0xcf4090844304d2 0xac24280cb0d1a) (w 0x7e19e801e80a7 0x2a7c51e832f0585 0x18609b876d0ed6 0x18e2f983bf00e1)) (q (w 0x19601a80110351 0x30f2038c0ff0a7d 0x4403f406580ca 0x76c02f406580ca) (w 0x440d4803080bf 0x256008899480e7 0x194039c5a100e5 0x18c42be40a1806a))))) (q (q (q (q (w 0x1c6425d881b0916 0x2244ba82d5003e 0x266427383bf00c2 0xc4c07f899102ea) (w 0xdfc3d98a3d0d16 0x1684005833d0186 0x2844cf838b12e6 0x7e0328095006a)) (q (w 0xac018854f1325 0x8cc01a40898b42 0x47405d87fa8147 0x264c2878719134a) (w 0x3e443c805311ca 0xefc030804701fa 0x266c27380690d62 0x53c4c689911332))) (q (q (w 0xcf4345800b0146 0xd406180950112 0x7e032801f133e 0x228a023c0730069) (w 0x196c32340618152 0x18b465c88e480e7 0x167c0b28357020a 0x1ac45208ab10952)) (q (w 0x534239807c8113 0x6dc55c80931286 0xed45238c6480fb 0x147455c807d08aa) (w 0x1cc0b2407d8b16 0x167c3e18833184e 0x54c03e88e5020a 0x1ecc1bf80b90a9a)))) (q (q (q (w 0x269408e808910c6 0x1a2c3588a8d0e32 0xefc0058175067a 0x38c00880611322) (w 0x19401a801f1132 0x1cc02c899280e7 0x1844c889730542 0x19400f80470022)) (q (w 0xd400f899f00f6 0x16639880a0803f 0x1c44c24073803e 0x1cc50889f913b2) (w 0x7c01a800b0022 0x1f6398804680e3 0x1dc43f187f30749 0x17c029813b0c3e))) (q (q (w 0x3f4119814f00d2 0xbb4358853f09ce 0x26fc50c89f913b2 0x66c038807d1422) (w 0xd400580110186 0x14e00f833300ca 0x2ec2a68097136d 0x1364156405f8382)) (q (w 0x9c4254407193d2 0x2ae4520826108fe 0x23cc3cc81b70b1e 0x91c0338769044a) (w 0x1f3408e805f1106 0x1c4104814f03f2 0x27640058a110542 0x11c37980350a3a)))))) (q (q (q (q (q (w 0x14c0308073115a 0x1d44032801f0022 0xd40298073115a 0xdfc07f81ca803f) (w 0x2692023c2a103f2 0x14e28c87190a7a 0x19400f899f006a 0x1c602c805f8142)) (q (w 0x1ce3498c470f99 0x23fc03ec2091159 0x27e44c2807313d2 0x19428c801100e2) (w 0xd410e805f0142 0x7a2038c0a3003e 0x1c400f80650182 0x49429e8a2c80e7))) (q (q (w 0x1cc4508898513d2 0x7c28c800b00e6 0x17c0508065006a 0x7c28c803f00e2) (w 0x248200fc065006a 0x164460403f8d16 0x27f200fc01f11a6 0x30f4018400f801e)) (q (w 0x2394150817c80b3 0x7c2a8806480bf 0xfa039c99300e3 0xd407189730196) (w 0x8cc0508073012a 0xfe4c88035151a 0x19401f80530141 0x84c4b9403f806a)))) (q (q (q (w 0xd144bc4053807e 0xfc04a80e300a6 0x1aa029c03500e6 0x23944d2806b8b1e) (w 0x3bc07c83490e32 0x14c4c8800b0212 0x7c01a809501c6 0xfc03980650142)) (q (w 0x2ec57483f480a7 0x163c4db87ef08ca 0xdac4d2811d0112 0x25cc44c805f0e32) (w 0x136403d80e3077e 0x53c02980611322 0x58c01a800b0022 0x1cc03280a1003e))) (q (q (w 0x32c0194053807e 0x1cc00e80e312e6 0x19401a8053007e 0x54048401d812a) (w 0x740b1889906d6 0x28400f803500a6 0x2f40e7401d80ca 0x72019c1bf0176)) (q (w 0x267a00ec0a10e62 0xfe050801d0e3a 0x284417683f901e9 0x27a44cf83350016) (w 0x28400889f900e2 0x1adc1c98035003a 0xd400e803f145a 0x6cc035405380ca))))) (q (q (q (q (w 0x42407780f911e6 0x11c4c2839313b2 0xfc51686b700a6 0x7c065899f066a) (w 0x1c44f480650142 0xd40058a110d62 0x11e008801d13f2 0x18c5ce84651571)) (q (w 0xbec4c282a10546 0x220c5da84d900ce 0x47400a803313b2 0x6f403e803f145a) (w 0x11c4cf88ad0a3a 0x7450889f913d2 0x4400f807100ca 0x274a008c0350016))) (q (q (w 0x138c00340158e66 0x460028010803b 0x49a00fc43101d5 0x140c380338022) (w 0x102a01ac01101aa 0x22c1e98609005e 0x4435d84ff0756 0x1402c8a2e805f)) (q (w 0x11e27f8084807f 0x2a52029c0e70155 0x440cf89bd017e 0xfc002818680b3) (w 0x38427f80c680bf 0xfc02f84ff005a 0xfe0088042805b 0xf8c037406580be)))) (q (q (q (w 0x12bc1dc80e5027a 0x113c4c4867d057e 0xeac304804902be 0x640cf89dd0026) (w 0x3c01a88b109c6 0x28ac2f68031005a 0x19402f800b142a 0x57c02a40138022)) (q (w 0x22c4016800f0026 0x19402f800b006a 0xdc40b940138022 0x17c0d480128033) (w 0xb638e8013805a 0x268201ac005115d 0x29040d64055800a 0x14e008805280bf))) (q (q (w 0x28a2032c7330025 0x140c7406b800a 0x13ec00f8b4e80e3 0x4409388b2803f) (w 0x6ec0d18cde80e7 0x1ee00880d301ba 0x4c4cf80911132 0x1f6038802f00a6)) (q (w 0x80c4524085805a 0xbc029807300f6 0x1b6203dc071010a 0x3ac66f81bb01a6) (w 0xbc03e807b01b6 0x12743d5806100a6 0x1ee03886cb0026 0x4405b80a701bd))))))))) (q (q (q (q (q (q (q (w 0x1f40bf8c0a80fb 0x307c0b688f30b32 0x69c39d84f7145a 0x7e427f848f0016) (w 0x1bcc00a804b00d2 0x12e3988a10802b 0x2c0258015009d 0x3cc0578156802b)) (q (w 0x943698021050e 0x13fc37987cd004b 0x116c00585510d76 0x13e00881890c32) (w 0x154435d84ff0049 0x62430c845b0016 0x14402740258022 0x3ac66f817f0376))) (q (q (w 0x14c016801501b6 0x13fc35d802f008e 0x440388013033e 0x5405a8012802b) (w 0x10c038401580f6 0x514009402d8022 0x13e5888012808f 0x26940bf80ed0049)) (q (w 0x67c06d80eb003e 0xbc35d80130de6 0x4403884ff00a6 0x7c0278996803f) (w 0x544ca8015008e 0x182403b8048802b 0x7e00880710756 0xa8c330866306f9)))) (q (q (q (w 0x1c2012c3bf03f2 0x4c36c8011024e 0xf8c1dc806e805f 0x7b415f80e50376) (w 0x281c33e85ed1586 0x7c107844f003a 0x67c1d586090092 0x4403880130de6)) (q (w 0x84c00980650846 0x760168015005e 0x84c00e85130845 0xbc01680710026) (w 0x2c009804b002a 0x76009880300e2 0x4e00e8b0f0025 0xbe008823500e1))) (q (q (w 0x2644533801f132d 0x84c03886cb093a 0x4c0168015005e 0x1c40058999003a) (w 0x57c00e8973003a 0x50a009c01100e2 0x78403a83d118a2 0x60416f40159426)) (q (w 0x49c456401d826a 0x3a00fc0990022 0x41a016c02b03e6 0xb8c13e82510f16) (w 0x1dc40648a410f3a 0x15fc00e8c230ed6 0x7e403486b301ee 0x27a200ec0110be6))))) (q (q (q (q (w 0x267c3998013005a 0x27342cc8018805f 0x307c4798727145a 0x69c01f806903f2) (w 0x2764277800b1422 0xac0078a2b005e 0x267c008801313d2 0x26400f89850e66)) (q (w 0x33d40f14019933e 0x6200fc599036a 0xcc04c402f8e76 0x3a023c02f1132) (w 0x4c4c9400f8056 0x4402180988093 0x124397802c8087 0x13bc0c9801c805b))) (q (q (w 0x268c0668058803b 0x1cbc00889a50d6e 0x265400e8be711ca 0x1244cd89910426) (w 0x12e0b18723005a 0x265461e8be7022d 0x26944c88213003a 0x12c2d080131336)) (q (w 0x2664391802d0092 0x6404c800b0086 0xbc4b9802f008e 0x76008819e8033) (w 0x77a016c01103c9 0x440f3402f8022 0x11e00881588087 0x5ca024c01102d5)))) (q (q (q (w 0x440af404b8022 0x14e0088418809f 0x75a02cc0110435 0x4406c40658022) (w 0x140198a288023 0x1acc02f406f915a 0x2c035405f83f2 0x6450340719422)) (q (w 0x140f98a2880eb 0x1aec282805a80ef 0x1d40028a2900f7 0x132c1dc805e80fb) (w 0x290c09d80ef0ed6 0x4ac46984130336 0x1c74515408583f2 0x28a428280850aae))) (q (q (w 0xffc4798589000a 0x1f40fc814f00d2 0x171403b89d909e6 0x1bc00989e900ea) (w 0x1c64cf807106be 0x62c0d98c1f11e5 0x7e404281cf04b6 0x267c034835709e6)) (q (w 0x2b44ec8a11029e 0x14ac005850500b6 0x28b451486b70b0e 0x1d40378071000a) (w 0x27a202dc01313d2 0x2762038c0130206 0x1adc01f83930426 0x28444cf8071145a)))))) (q (q (q (q (q (w 0x27e41b38a290016 0x1bc03a89e900b6 0x144c3405b8026 0x16e02d898480df) (w 0x644cb80718e4a 0x16c00286de80eb 0x1f603a807b00ef 0x14e44f805313b5)) (q (w 0x1c444c80331341 0xc45174085800a 0xee460380228113 0x8e2e585cf0cc2) (w 0x94c0c580bb1085 0x20dc3ba87a10276 0x155c46080c50046 0x150c282812b0b12))) (q (q (w 0x264403484f303f2 0x2db40c682ba8047 0x13cc034802311ca 0x7e431785ed1322) (w 0x2244d089990222 0x1404280711326 0x1abc02d80190026 0xd3a011c07500fa)) (q (w 0x2c03b407181e2 0x8e02d87190046 0x1d60b7800f0595 0x6a40b740778e32) (w 0x1dc00989eb0e32 0x16c0098023000a 0x1403288ae8047 0xdc398808880cb)))) (q (q (q (w 0x13400c812b00b6 0x276c4d080231462 0x19400c8207000a 0x14216404d8446) (w 0x16a026c04d00ef 0x155c044807d8e62 0x268400c8005040e 0x54422c4085800a)) (q (w 0xd5c47a80f70302 0x65c12089bd0092 0xe3c20e88d51462 0x268409580130046) (w 0x194042ccf9010a 0x27ec51886c10b0e 0x8c00c8207000a 0xaa026c04d0026))) (q (q (w 0x134009838f00fa 0x4c02684b1072e 0x234120402b807e 0x28c400c82070b8a) (w 0x81c00280270046 0xd402a82230032 0x19c2358062804f 0xfe0028078806b)) (q (w 0x902013c077004d 0x140c00a85c5006e 0x4ac0028a3113b6 0x8c103802b004e) (w 0x1b0401380850032 0x81c0028a310b0e 0xfc00980190046 0x274a013c033002b))))) (q (q (q (q (w 0xa541ae810b03e6 0x2c50081f900b6 0x229407b802b002a 0x644cb8019004e) (w 0xfe0f98014806f 0x1d743b08a8f0101 0x1d1404e83bd073a 0x11ac58b809b172e)) (q (w 0x1c0c2888117d6 0x229403482950bda 0x1e4c025823a809b 0x3bc07d804d0362) (w 0x1fd43b181630716 0x283401b88ef0b32 0x1e7c3b980710046 0x28040fc85ed0bae))) (q (q (w 0x265c14a80150016 0xfc4e9806900b6 0x229400989e3000e 0x1360158019004e) (w 0x13408583811845 0x1c01f89d300d2 0x2c50085ed03f2 0xa5401388a5002a)) (q (w 0xac02d8019132e 0x1c08b823a800f 0x4c00a805b132e 0x283401b88ef0b32) (w 0x1ca003c0190046 0xc1a013c0150046 0x194201bc1630e62 0xa2c0e1829d0072)))) (q (q (q (w 0x3a42a9824508b6 0x1640258c2b049e 0x2b401b82870e62 0x14ac44c85870016) (w 0x16c0158505023a 0x1c01380330032 0x1140dd4039802a 0x1440c1803b0aca)) (q (w 0xe401fc049003e 0xcc0568899006e 0x9c08e85870a56 0x2c02d80190026) (w 0x5400385050d76 0x642ab8016806f 0x1c0118015134a 0x640888284802f))) (q (q (w 0x1c02d8015134a 0x13cc20140398046 0x23640cd803913be 0x7e414a80170866) (w 0x4c4f78a17134a 0xac005802300b6 0x5e01b812b002a 0x42a01cc5570509)) (q (w 0x59c47581f901ee 0xa74043404d939e 0x1bfc145800900ae 0x894122802d17ae) (w 0x1b94127811504a6 0x2243ce804b1856 0x7e462987310f86 0x1b2c00589d511d2))))))) (q (q (q (q (q (w 0xa1c14a85870a0a 0xf142f380290072 0x1c00b852b003a 0x6402d802b002a) (w 0x111a004c0370256 0x46c14a8403183e 0xb603484f30256 0x4ec07b865302a1)) (q (w 0x7e403688f115ca 0x242798069005a 0x1b2c005811b009a 0xd5c01c82950256) (w 0x14ac00e83c50052 0x540038037002e 0x4c00c805b0056 0x640098039007e))) (q (q (w 0x47428286bb0016 0xf14014858700b6 0x54003852b003a 0x62c0674009802e) (w 0x1a40858a43048e 0x132c33c8020805b 0x13cc01680ef1752 0x264c4cc899103f2)) (q (w 0x14ac01483570012 0x5c08e83c50b0e 0x1aec0038505006e 0xac02d8013003a) (w 0x32003c0150016 0x27c1ab805700be 0x73c02e808f0006 0xe0dc858f03f2)))) (q (q (q (w 0x18a421e817b03c5 0x10c00185650842 0x21c40dc80bb0082 0x22642c78295006a) (w 0xefc01280ef04b2 0xf4029808309b2 0xcc1c988a1114e 0x184013811d0d6e)) (q (w 0x16c00c801300fe 0x54365800b0056 0x3a001c007021a 0x6400989e306aa) (w 0x26003801500b6 0x4c000810f0061 0x54011805b0032 0x6a41424001800e))) (q (q (w 0x540038019001b 0x84c4ca400f80b6 0x1adc1c989991322 0x24000800f0016) (w 0xac00a80070006 0x25fc03d806e8003 0x261a001c0190002 0x444b80050066)) (q (w 0x142958986800f 0x2600c800112fe 0x402d872512e5 0x2ea40e48a46801f) (w 0x4e420880ef039e 0x562c3812b0276 0x12c3c3830d0e91 0x1cc412a8989005e))))) (q (q (q (q (w 0x89c00d838903ea 0x29fc3ce87d90bae 0x543b687710ee6 0x2b414a819106ae) (w 0x161c4c3850512e6 0x260c007898b000a 0x25ec279801912fe 0x1a402d85f90026)) (q (w 0xc000800912f2 0x1592001c5c5000e 0x1e00980450022 0x184c01d81b304b5) (w 0x7c0c181bb000e 0x141406d8051015a 0x143608049130e 0x238c2c4800f1316))) (q (q (w 0x25fc00985c50006 0xe00480190002 0xc4c0800b00dd 0x3402d40038002) (w 0xc00c8169130e 0x44b980130002 0xe00280748003 0x81a003c72500d5)) (q (w 0x11c6364009840a 0x24691837306f2 0x145178a310dca 0x1cc4000801d000e) (w 0x16000804f00d6 0xa003c04f0001 0x4c035838f0e62 0x13c02a8007000a)))) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h64 h92 h96 h110 h114 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2614025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z959,Z4134,Z959,Z959⟩,Z1850,(R u114 Z2677 114)⟩,⟨⟨(R Z272 u5 5),Z3909,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1169 85),(R Z2061 u120 120),(R u121 Z2945 121)⟩,⟨⟨Z528,Z3984,Z528,Z528⟩,(R u92 Z1436 92),Z2253,Z3211⟩,⟨⟨Z772,Z4058,Z772,Z772⟩,(R u64 Z1616 64),Z2411,Z3467⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1011 u28 28),Z4158,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R u101 Z1889 101),Z2753⟩,⟨⟨Z402,Z3929,Z402,Z402⟩,(R u57 Z1239 57),(R Z2139 u46 46),(R u121 Z2982 121)⟩,⟨⟨Z555,Z4003,Z555,Z555⟩,(R u85 Z1490 85),Z2270,(R u64 Z3271 64)⟩,⟨⟨Z793,(R Z4076 u96 96),Z793,Z793⟩,Z1730,Z2435,Z3515⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1064 85),(R u110 (R u101 Z1939 101) 110),Z2852⟩,⟨⟨Z470,(R Z3946 u96 96),Z470,Z470⟩,(R Z1310 u28 28),Z2195,(R u121 Z3037 121)⟩,⟨⟨(R u92 Z599 92),Z4020,(R u92 Z599 92),(R u92 Z599 92)⟩,Z1532,(R u110 Z2356 110),Z3318⟩,⟨⟨Z821,(R Z4096 u120 120),Z821,Z821⟩,Z1774,(R u114 Z2592 114),Z3574⟩⟩,⟨⟨⟨Z156,Z3872,Z156,Z156⟩,(R u85 Z1108 85),(R u101 Z1999 101),(R u57 Z2927 57)⟩,⟨⟨Z501,Z3964,Z501,Z501⟩,Z1367,Z2229,(R u57 Z3124 57)⟩,⟨⟨(R Z669 u69 69),Z4039,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1565,(R u110 Z2377 110),Z3385⟩,⟨⟨(R u114 Z922 114),Z4114,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1814,Z2644,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,Z4138,Z972,Z972⟩,Z1867,(R u114 Z2687 114)⟩,⟨⟨(R Z326 u5 5),Z3917,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1188,(R u57 Z2074 57),(R u57 Z2952 57)⟩,⟨⟨Z533,(R Z3988 u96 96),Z533,Z533⟩,(R (R u92 Z1445 92) u96 96),Z2257,Z3252⟩,⟨⟨Z776,Z4063,Z776,Z776⟩,(R Z1627 u28 28),Z2415,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3769,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1017 92),(R Z4162 u120 120),(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R u101 Z1895 101),(R u114 Z2798 114)⟩,⟨⟨(R u1 Z414 1),Z3934,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1251 57),(R Z2143 u46 46),(R u57 Z3003 57)⟩,⟨⟨Z562,Z4008,Z562,Z562⟩,Z1501,Z2274,(R u64 Z3275 64)⟩,⟨⟨Z797,Z4080,Z797,Z797⟩,(R u114 Z1750 114),(R u110 Z2465 110),Z3522⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3840,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1069 85),(R u37 Z1960 37),(R u64 Z2867 64)⟩,⟨⟨Z474,Z3950,Z474,Z474⟩,(R u92 Z1316 92),Z2217,(R u121 Z3041 121)⟩,⟨⟨(R u92 Z610 92),Z4024,(R u92 Z610 92),(R u92 Z610 92)⟩,Z1544,(R u110 Z2362 110),Z3323⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4100,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1788,Z2615,Z3589⟩⟩,⟨⟨⟨Z161,Z3881,Z161,Z161⟩,(R u21 Z1130 21),Z2029,(R u121 Z2931 121)⟩,⟨⟨Z506,Z3969,Z506,Z506⟩,(R u92 Z1373 92),Z2233,(R u121 Z3138 121)⟩,⟨⟨(R Z695 u46 46),Z4044,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1572,Z2383,Z3424⟩,⟨⟨(R u114 Z927 114),(R Z4120 u120 120),(R u114 Z927 114),(R u114 Z927 114)⟩,Z1822,Z2652,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z983,(R Z4150 u120 120),Z983,Z983⟩,(R u37 Z1873 37),(R Z2698 u120 120)⟩,⟨⟨Z343,Z3921,Z343,Z343⟩,Z1195,(R u121 Z2096 121),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z544,Z3993,Z544,Z544⟩,(R u21 Z1452 21),Z2262,(R Z3261 u128 128)⟩,⟨⟨Z783,(R Z4067 u96 96),Z783,Z783⟩,(R u37 (R u1 Z1677 1) 37),Z2420,Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1046 21),Z4166,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u37 Z1906 37),Z2812⟩,⟨⟨(R u65 Z447 65),Z3938,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1271 121),Z2170,(R u57 Z3013 57)⟩,⟨⟨(R Z586 u28 28),Z4012,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1511,(R u37 Z2291 37),(R u64 Z3279 64)⟩,⟨⟨Z805,Z4084,Z805,Z805⟩,(R u114 Z1755 114),(R Z2511 u50 50),Z3559⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),(R u101 Z1985 101),(R u57 Z2917 57)⟩,⟨⟨Z479,Z3955,Z479,Z479⟩,Z1341,Z2221,(R u92 Z3093 92)⟩,⟨⟨Z622,Z4031,Z622,Z622⟩,(R Z1549 u96 96),(R u110 Z2368 110),Z3331⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4104,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1799,Z2620,Z3613⟩⟩,⟨⟨⟨Z176,Z3895,Z176,Z176⟩,(R u21 Z1143 21),Z2044,(R u121 Z2936 121)⟩,⟨⟨Z515,Z3974,Z515,Z515⟩,(R u92 Z1422 92),Z2237,Z3155⟩,⟨⟨Z734,Z4049,Z734,Z734⟩,Z1595,Z2389,Z3436⟩,⟨⟨Z936,Z4124,Z936,Z936⟩,Z1841,Z2656,Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3752,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z992,(R Z4154 u120 120),Z992,Z992⟩,(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z377,(R Z3925 u96 96),Z377,Z377⟩,Z1202,(R u121 Z2109 121),(R u121 Z2978 121)⟩,⟨⟨Z548,Z3997,Z548,Z548⟩,Z1470,Z2266,(R u64 Z3266 64)⟩,⟨⟨Z788,(R Z4072 u96 96),Z788,Z788⟩,(R u101 (R u65 Z1703 65) 101),Z2427,Z3508⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3817,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u110 (R u101 Z1933 101) 110),Z2832⟩,⟨⟨Z459,Z3942,Z459,Z459⟩,Z1288,Z2191,(R u121 Z3027 121)⟩,⟨⟨(R Z590 u28 28),Z4016,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1517,(R u110 (R u101 Z2310 101) 110),(R u64 Z3283 64)⟩,⟨⟨Z812,Z4090,Z812,Z812⟩,Z1765,(R u114 Z2588 114),Z3568⟩⟩,⟨⟨⟨Z149,Z3864,Z149,Z149⟩,(R u21 Z1083 21),(R u101 Z1995 101),(R u57 Z2922 57)⟩,⟨⟨Z495,Z3960,Z495,Z495⟩,(R Z1363 u28 28),Z2225,(R u57 Z3111 57)⟩,⟨⟨Z645,(R Z4035 u96 96),Z645,Z645⟩,Z1554,(R u110 Z2372 110),Z3341⟩,⟨⟨Z894,(R Z4110 u120 120),Z894,Z894⟩,Z1809,Z2639,Z3618⟩⟩,⟨⟨⟨Z186,(R Z3903 u96 96),Z186,Z186⟩,(R u85 Z1159 85),Z2052,(R u121 Z2940 121)⟩,⟨⟨Z519,Z3980,Z519,Z519⟩,(R u92 Z1429 92),Z2243,(R u110 Z3192 110)⟩,⟨⟨Z747,Z4053,Z747,Z747⟩,(R Z1600 u96 96),Z2400,Z3446⟩,⟨⟨Z945,(R Z4129 u120 120),Z945,Z945⟩,Z1845,Z2666,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z962,Z4135,Z962,Z962⟩,Z1853,Z2681⟩,⟨⟨Z284,(R Z3914 u120 120),Z284,Z284⟩,(R u85 Z1170 85),Z2064,(R u57 Z2947 57)⟩,⟨⟨Z530,Z3985,Z530,Z530⟩,(R u92 Z1440 92),Z2254,Z3227⟩,⟨⟨Z773,Z4059,Z773,Z773⟩,(R u64 Z1621 64),Z2412,Z3469⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1013 u28 28),Z4159,(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R u101 Z1890 101),(R Z2778 u50 50)⟩,⟨⟨Z403,Z3930,Z403,Z403⟩,(R u57 Z1242 57),(R Z2140 u46 46),Z2999⟩,⟨⟨Z556,Z4004,Z556,Z556⟩,(R u85 Z1493 85),Z2271,(R u64 Z3272 64)⟩,⟨⟨Z794,(R Z4077 u96 96),Z794,Z794⟩,(R Z1735 u50 50),(R Z2457 u46 46),Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1065 85),(R u101 Z1941 101),(R Z2855 u120 120)⟩,⟨⟨Z471,Z3947,Z471,Z471⟩,(R Z1311 u28 28),Z2197,(R u121 Z3038 121)⟩,⟨⟨(R u92 Z601 92),Z4021,(R u92 Z601 92),(R u92 Z601 92)⟩,Z1533,(R u110 Z2358 110),Z3319⟩,⟨⟨(R Z824 u96 96),Z4097,(R Z824 u96 96),(R Z824 u96 96)⟩,Z1775,(R u114 Z2593 114),Z3577⟩⟩,⟨⟨⟨Z158,Z3873,Z158,Z158⟩,(R u85 Z1109 85),(R u101 Z2000 101),(R u57 Z2928 57)⟩,⟨⟨Z502,Z3965,Z502,Z502⟩,(R u92 Z1368 92),Z2230,Z3129⟩,⟨⟨Z671,Z4040,Z671,Z671⟩,Z1566,(R u110 Z2379 110),Z3397⟩,⟨⟨(R u114 Z924 114),Z4115,(R u114 Z924 114),(R u114 Z924 114)⟩,Z1817,Z2645,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,Z4139,Z980,Z980⟩,Z1868,(R u114 Z2688 114)⟩,⟨⟨Z333,Z3918,Z333,Z333⟩,Z1189,(R u57 Z2076 57),(R u57 Z2953 57)⟩,⟨⟨Z539,Z3990,Z539,Z539⟩,(R (R u92 Z1446 92) u96 96),Z2258,(R Z3258 u128 128)⟩,⟨⟨Z777,Z4064,Z777,Z777⟩,Z1659,Z2416,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 Z1020 92),(R Z4163 u120 120),(R u92 Z1020 92),(R u92 Z1020 92)⟩,(R u101 Z1896 101),(R Z2803 u120 120)⟩,⟨⟨(R u1 Z421 1),Z3935,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1256,Z2152,(R u57 Z3010 57)⟩,⟨⟨Z565,(R Z4009 u120 120),Z565,Z565⟩,Z1503,Z2276,(R u64 Z3276 64)⟩,⟨⟨Z800,Z4081,Z800,Z800⟩,(R u114 Z1752 114),(R u110 Z2474 110),Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3841,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1073 85),(R u37 Z1969 37),Z2882⟩,⟨⟨Z475,Z3951,Z475,Z475⟩,(R u92 Z1325 92),Z2218,Z3052⟩,⟨⟨(R u92 Z611 92),Z4025,(R u92 Z611 92),(R u92 Z611 92)⟩,Z1545,(R u110 Z2365 110),Z3325⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4101,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1796,Z2616,Z3598⟩⟩,⟨⟨⟨Z163,Z3885,Z163,Z163⟩,(R u21 Z1140 21),Z2030,(R u121 Z2932 121)⟩,⟨⟨Z507,Z3970,Z507,Z507⟩,(R u92 Z1375 92),Z2234,(R u121 Z3143 121)⟩,⟨⟨(R Z697 u46 46),(R Z4046 u120 120),(R Z697 u46 46),(R Z697 u46 46)⟩,Z1577,Z2386,Z3432⟩,⟨⟨(R u114 Z928 114),Z4121,(R u114 Z928 114),(R u114 Z928 114)⟩,Z1834,Z2653,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,Z4151,Z985,Z985⟩,(R u37 Z1875 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z344,Z3922,Z344,Z344⟩,Z1199,(R u121 Z2100 121),(R u121 Z2975 121)⟩,⟨⟨Z545,Z3994,Z545,Z545⟩,(R u21 Z1456 21),Z2263,(R Z3262 u128 128)⟩,⟨⟨Z784,(R Z4068 u96 96),Z784,Z784⟩,(R u37 (R u1 Z1678 1) 37),Z2424,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1048 21),Z4167,(R u21 Z1048 21),(R u21 Z1048 21)⟩,(R u37 Z1911 37),Z2813⟩,⟨⟨(R u65 Z449 65),Z3939,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1274 121),Z2179,(R u57 Z3014 57)⟩,⟨⟨Z587,Z4013,Z587,Z587⟩,Z1512,(R u37 Z2296 37),(R u64 Z3280 64)⟩,⟨⟨Z807,Z4085,Z807,Z807⟩,(R u114 Z1757 114),(R u121 (R u114 Z2516 114) 121),Z3563⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),(R u101 Z1986 101),(R u57 Z2918 57)⟩,⟨⟨Z480,(R Z3957 u120 120),Z480,Z480⟩,Z1355,Z2222,(R Z3099 u128 128)⟩,⟨⟨(R Z640 u5 5),Z4032,(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1550 u96 96),(R u110 Z2369 110),Z3335⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4105,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1800,Z2626,Z3614⟩⟩,⟨⟨⟨Z178,Z3896,Z178,Z178⟩,(R u21 Z1144 21),Z2046,(R u121 Z2937 121)⟩,⟨⟨Z516,(R Z3977 u120 120),Z516,Z516⟩,(R u92 Z1423 92),Z2238,Z3158⟩,⟨⟨Z736,(R Z4050 u96 96),Z736,Z736⟩,Z1597,Z2394,Z3437⟩,⟨⟨Z941,Z4126,Z941,Z941⟩,Z1842,Z2657,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3753,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z995,(R Z4155 u120 120),Z995,Z995⟩,(R u37 Z1882 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z378,Z3926,Z378,Z378⟩,Z1220,Z2112,(R u121 Z2979 121)⟩,⟨⟨Z550,Z3998,Z550,Z550⟩,(R u85 Z1475 85),Z2267,(R u64 Z3267 64)⟩,⟨⟨Z789,(R Z4073 u96 96),Z789,Z789⟩,Z1712,Z2428,Z3509⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3820,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1060 85),(R u101 Z1934 101),Z2849⟩,⟨⟨Z463,Z3943,Z463,Z463⟩,Z1296,Z2192,(R u121 Z3028 121)⟩,⟨⟨(R Z591 u28 28),Z4017,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1518,(R u110 (R u101 Z2311 101) 110),(R u64 Z3284 64)⟩,⟨⟨Z814,Z4092,Z814,Z814⟩,Z1770,(R u114 Z2589 114),Z3569⟩⟩,⟨⟨⟨Z150,Z3866,Z150,Z150⟩,(R u21 Z1084 21),(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨⟨Z498,Z3961,Z498,Z498⟩,(R Z1364 u28 28),Z2226,(R u57 Z3112 57)⟩,⟨⟨Z647,Z4036,Z647,Z647⟩,Z1558,(R u110 Z2373 110),Z3351⟩,⟨⟨Z897,Z4111,Z897,Z897⟩,Z1810,Z2641,Z3619⟩⟩,⟨⟨⟨Z187,Z3904,Z187,Z187⟩,(R u85 Z1166 85),Z2055,(R u121 Z2941 121)⟩,⟨⟨Z520,Z3981,Z520,Z520⟩,(R u92 Z1430 92),Z2250,Z3193⟩,⟨⟨Z749,Z4054,Z749,Z749⟩,(R Z1601 u96 96),Z2401,Z3452⟩,⟨⟨Z946,Z4130,Z946,Z946⟩,Z1846,Z2667,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3707,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z969,Z4136,Z969,Z969⟩,Z1865,Z2682⟩,⟨⟨Z287,Z3915,Z287,Z287⟩,(R u85 Z1171 85),(R u57 Z2067 57),(R u57 Z2949 57)⟩,⟨⟨Z531,Z3986,Z531,Z531⟩,(R (R u92 Z1441 92) u96 96),Z2255,Z3231⟩,⟨⟨Z774,(R Z4061 u120 120),Z774,Z774⟩,(R u64 Z1622 64),Z2413,Z3470⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1014 u28 28),Z4160,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R u101 Z1891 101),(R u114 Z2796 114)⟩,⟨⟨Z404,Z3931,Z404,Z404⟩,(R u57 Z1245 57),Z2141,(R u57 Z3001 57)⟩,⟨⟨Z558,Z4006,Z558,Z558⟩,Z1496,Z2272,(R u64 Z3273 64)⟩,⟨⟨Z795,(R Z4078 u96 96),Z795,Z795⟩,(R Z1737 u50 50),(R u110 Z2462 110),Z3519⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3833,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1066 85),Z1958,(R Z2856 u120 120)⟩,⟨⟨Z472,Z3948,Z472,Z472⟩,(R Z1312 u28 28),Z2201,(R u121 Z3039 121)⟩,⟨⟨(R u92 Z603 92),Z4022,(R u92 Z603 92),(R u92 Z603 92)⟩,Z1536,(R u110 Z2359 110),Z3321⟩,⟨⟨Z830,Z4098,Z830,Z830⟩,Z1782,Z2594,Z3578⟩⟩,⟨⟨⟨Z159,Z3874,Z159,Z159⟩,(R u85 Z1111 85),Z2011,(R u57 Z2929 57)⟩,⟨⟨Z504,(R Z3966 u96 96),Z504,Z504⟩,(R u92 Z1369 92),Z2231,(R u121 Z3132 121)⟩,⟨⟨Z677,Z4041,Z677,Z677⟩,Z1570,(R u110 Z2380 110),Z3399⟩,⟨⟨(R u114 Z925 114),Z4117,(R u114 Z925 114),(R u114 Z925 114)⟩,Z1818,Z2646,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z981,Z4140,Z981,Z981⟩,Z1869,(R u114 Z2689 114)⟩,⟨⟨Z334,Z3919,Z334,Z334⟩,Z1193,(R u57 Z2080 57),(R u57 Z2956 57)⟩,⟨⟨Z542,Z3991,Z542,Z542⟩,Z1447,Z2259,(R Z3259 u128 128)⟩,⟨⟨Z778,(R Z4065 u96 96),Z778,Z778⟩,(R u37 (R u1 Z1666 1) 37),Z2417,Z3493⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 Z1023 92),(R Z4164 u120 120),(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R u101 Z1898 101),Z2806⟩,⟨⟨(R u65 Z434 65),(R Z3936 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1265 121),(R u110 Z2154 110),(R u57 Z3011 57)⟩,⟨⟨Z566,(R Z4010 u120 120),Z566,Z566⟩,Z1507,(R u37 Z2287 37),(R u64 Z3277 64)⟩,⟨⟨Z802,Z4082,Z802,Z802⟩,Z1753,(R Z2486 u128 128),Z3525⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1970 37),(R u57 Z2914 57)⟩,⟨⟨Z477,Z3952,Z477,Z477⟩,(R u92 Z1328 92),Z2219,(R Z3076 u28 28)⟩,⟨⟨Z613,Z4027,Z613,Z613⟩,Z1546,(R u110 Z2366 110),Z3327⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4102,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1797,Z2618,Z3608⟩⟩,⟨⟨⟨Z164,Z3886,Z164,Z164⟩,(R u21 Z1141 21),Z2035,(R u121 Z2933 121)⟩,⟨⟨Z510,Z3971,Z510,Z510⟩,Z1384,Z2235,(R u121 Z3144 121)⟩,⟨⟨(R u110 Z710 110),Z4047,(R u110 Z710 110),(R u110 Z710 110)⟩,Z1579,Z2387,Z3433⟩,⟨⟨(R u114 Z929 114),Z4122,(R u114 Z929 114),(R u114 Z929 114)⟩,Z1839,Z2654,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z4152,Z989,Z989⟩,(R u37 Z1876 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z349 u69 69),Z3923,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1200,(R u121 Z2102 121),(R u121 Z2976 121)⟩,⟨⟨Z546,Z3995,Z546,Z546⟩,(R u21 Z1462 21),Z2264,Z3263⟩,⟨⟨Z786,(R Z4069 u96 96),Z786,Z786⟩,(R u101 (R u65 Z1692 65) 101),Z2425,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3791,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1050 21),(R u37 Z1912 37),Z2827⟩,⟨⟨(R u65 Z450 65),Z3940,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1280 121),Z2187,(R u57 Z3015 57)⟩,⟨⟨(R Z588 u28 28),Z4014,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1513,(R u110 (R u101 Z2304 101) 110),(R u64 Z3281 64)⟩,⟨⟨Z808,Z4086,Z808,Z808⟩,(R u114 Z1758 114),(R u114 Z2579 114),Z3564⟩⟩,⟨⟨⟨Z139,Z3862,Z139,Z139⟩,(R u21 Z1081 21),(R u101 Z1987 101),(R u57 Z2919 57)⟩,⟨⟨Z489,Z3958,Z489,Z489⟩,Z1358,Z2223,Z3105⟩,⟨⟨(R Z643 u5 5),Z4033,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1552 u96 96),(R u110 Z2370 110),Z3337⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4107,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1801,Z2630,Z3615⟩⟩,⟨⟨⟨Z180,Z3898,Z180,Z180⟩,Z1154,Z2048,(R u121 Z2938 121)⟩,⟨⟨Z517,Z3978,Z517,Z517⟩,(R u92 Z1424 92),Z2239,(R u64 Z3162 64)⟩,⟨⟨Z741,Z4051,Z741,Z741⟩,Z1598,Z2395,Z3439⟩,⟨⟨Z943,Z4127,Z943,Z943⟩,Z1843,Z2664,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3754,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,Z4156,Z1005,Z1005⟩,(R u37 Z1885 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z379,Z3927,Z379,Z379⟩,(R (R Z1230 u96 96) u120 120),Z2117,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z551,Z3999,Z551,Z551⟩,(R u85 Z1484 85),Z2268,(R u64 Z3268 64)⟩,⟨⟨Z790,(R Z4074 u96 96),Z790,Z790⟩,Z1723,Z2429,Z3512⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1061 85),(R u110 (R u101 Z1936 101) 110),Z2850⟩,⟨⟨Z466,Z3944,Z466,Z466⟩,Z1305,Z2193,(R u121 Z3029 121)⟩,⟨⟨(R u92 Z594 92),Z4018,(R u92 Z594 92),(R u92 Z594 92)⟩,Z1519,(R u101 Z2317 101),(R u64 Z3288 64)⟩,⟨⟨Z816,Z4093,Z816,Z816⟩,Z1771,(R u114 Z2590 114),Z3570⟩⟩,⟨⟨⟨Z151,Z3868,Z151,Z151⟩,(R u85 Z1103 85),(R u101 Z1997 101),(R u57 Z2925 57)⟩,⟨⟨Z499,Z3962,Z499,Z499⟩,(R Z1365 u28 28),Z2227,(R u57 Z3117 57)⟩,⟨⟨Z648,Z4037,Z648,Z648⟩,Z1559,(R u110 Z2374 110),Z3375⟩,⟨⟨(R Z906 u50 50),Z4112,(R Z906 u50 50),(R Z906 u50 50)⟩,Z1811,Z2642,Z3620⟩⟩,⟨⟨⟨Z190,Z3906,Z190,Z190⟩,(R u85 Z1167 85),(R Z2058 u120 120),(R u121 Z2942 121)⟩,⟨⟨Z521,Z3982,Z521,Z521⟩,(R u92 Z1434 92),Z2251,(R u110 Z3204 110)⟩,⟨⟨Z756,Z4055,Z756,Z756⟩,Z1609,Z2406,Z3456⟩,⟨⟨Z954,Z4131,Z954,Z954⟩,Z1847,(R u114 Z2675 114),Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,(R Z4137 u120 120),Z971,Z971⟩,Z1866,Z2683⟩,⟨⟨(R Z298 u69 69),Z3916,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1187,(R u57 Z2070 57),(R u57 Z2950 57)⟩,⟨⟨Z532,(R Z3987 u96 96),Z532,Z532⟩,(R u92 Z1444 92),Z2256,Z3237⟩,⟨⟨Z775,Z4062,Z775,Z775⟩,(R u64 Z1626 64),Z2414,Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1015 u28 28),Z4161,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R u101 Z1894 101),(R u114 Z2797 114)⟩,⟨⟨(R u1 Z408 1),Z3933,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1248 57),(R Z2142 u46 46),(R u57 Z3002 57)⟩,⟨⟨Z559,Z4007,Z559,Z559⟩,Z1500,Z2273,(R u64 Z3274 64)⟩,⟨⟨Z796,Z4079,Z796,Z796⟩,Z1749,(R u110 Z2463 110),Z3521⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3835,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1068 85),(R u37 Z1959 37),(R u64 Z2861 64)⟩,⟨⟨Z473,Z3949,Z473,Z473⟩,(R Z1314 u28 28),Z2211,(R u121 Z3040 121)⟩,⟨⟨(R u92 Z608 92),Z4023,(R u92 Z608 92),(R u92 Z608 92)⟩,Z1543,(R u110 Z2361 110),Z3322⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4099,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1785,Z2604,Z3579⟩⟩,⟨⟨⟨Z160,Z3875,Z160,Z160⟩,(R u85 Z1112 85),Z2028,(R u121 Z2930 121)⟩,⟨⟨Z505,Z3967,Z505,Z505⟩,(R u92 Z1372 92),Z2232,(R u121 Z3137 121)⟩,⟨⟨(R Z694 u46 46),Z4043,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1571,Z2382,Z3412⟩,⟨⟨Z926,Z4119,Z926,Z926⟩,Z1819,Z2647,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,Z4148,Z982,Z982⟩,Z1870,Z2693⟩,⟨⟨Z335,Z3920,Z335,Z335⟩,Z1194,(R u121 Z2093 121),(R u121 Z2973 121)⟩,⟨⟨Z543,Z3992,Z543,Z543⟩,(R u21 Z1449 21),Z2261,(R Z3260 u128 128)⟩,⟨⟨Z780,(R Z4066 u96 96),Z780,Z780⟩,(R u37 (R u1 Z1672 1) 37),Z2418,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1044 21),Z4165,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 (R Z1904 u69 69) 101),Z2811⟩,⟨⟨(R u65 Z441 65),Z3937,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1268 121),Z2167,(R u57 Z3012 57)⟩,⟨⟨Z567,Z4011,Z567,Z567⟩,Z1510,(R u37 Z2290 37),(R u64 Z3278 64)⟩,⟨⟨Z804,Z4083,Z804,Z804⟩,(R u114 Z1754 114),Z2488,Z3543⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R u37 Z1972 37),(R u57 Z2916 57)⟩,⟨⟨Z478,Z3954,Z478,Z478⟩,Z1339,Z2220,(R u92 Z3087 92)⟩,⟨⟨Z621,(R Z4030 u120 120),Z621,Z621⟩,(R Z1547 u96 96),(R u110 Z2367 110),Z3328⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4103,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1798,Z2619,Z3610⟩⟩,⟨⟨⟨Z174,Z3892,Z174,Z174⟩,(R u21 Z1142 21),Z2042,(R u121 Z2935 121)⟩,⟨⟨Z512,Z3972,Z512,Z512⟩,Z1393,Z2236,(R u121 Z3150 121)⟩,⟨⟨(R u110 Z713 110),Z4048,(R u110 Z713 110),(R u110 Z713 110)⟩,Z1592,Z2388,Z3434⟩,⟨⟨Z930,Z4123,Z930,Z930⟩,Z1840,Z2655,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,Z4153,Z990,Z990⟩,(R u37 Z1878 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z360,Z3924,Z360,Z360⟩,Z1201,(R u121 Z2106 121),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z547,Z3996,Z547,Z547⟩,(R u21 Z1467 21),Z2265,(R u64 Z3265 64)⟩,⟨⟨Z787,(R Z4070 u96 96),Z787,Z787⟩,(R u101 (R u65 Z1698 65) 101),Z2426,Z3503⟩⟩,⟨⟨⟨Z88,Z3792,Z88,Z88⟩,(R u21 Z1057 21),(R u101 Z1932 101),Z2830⟩,⟨⟨Z455,Z3941,Z455,Z455⟩,Z1282,Z2188,(R u121 Z3026 121)⟩,⟨⟨(R Z589 u28 28),Z4015,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1514,(R u110 (R u101 Z2307 101) 110),(R u64 Z3282 64)⟩,⟨⟨Z810,Z4089,Z810,Z810⟩,Z1760,(R u114 Z2583 114),Z3566⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,(R u21 Z1082 21),(R u101 Z1988 101),(R u57 Z2921 57)⟩,⟨⟨Z491,Z3959,Z491,Z491⟩,(R Z1362 u28 28),Z2224,(R u57 Z3106 57)⟩,⟨⟨(R Z644 u5 5),Z4034,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1553,(R u110 Z2371 110),Z3339⟩,⟨⟨Z883,Z4108,Z883,Z883⟩,Z1808,Z2636,Z3616⟩⟩,⟨⟨⟨Z182,Z3901,Z182,Z182⟩,(R u85 Z1156 85),Z2050,(R u121 Z2939 121)⟩,⟨⟨Z518,Z3979,Z518,Z518⟩,(R u92 Z1428 92),Z2241,(R Z3183 u46 46)⟩,⟨⟨Z743,Z4052,Z743,Z743⟩,Z1599,Z2399,Z3445⟩,⟨⟨Z944,Z4128,Z944,Z944⟩,Z1844,Z2665,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1010 u28 28),Z4157,(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z401,Z3928,Z401,Z401⟩,Z1235,(R Z2138 u46 46),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z554,Z4000,Z554,Z554⟩,(R u85 Z1487 85),Z2269,(R u64 Z3269 64)⟩,⟨⟨Z791,(R (R Z4075 u96 96) u120 120),Z791,Z791⟩,Z1727,Z2430,Z3514⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1062 85),(R u101 Z1937 101),Z2851⟩,⟨⟨Z469,Z3945,Z469,Z469⟩,(R Z1309 u28 28),Z2194,(R u121 Z3036 121)⟩,⟨⟨(R u92 Z597 92),(R Z4019 u96 96),(R u92 Z597 92),(R u92 Z597 92)⟩,Z1524,(R u101 Z2320 101),Z3317⟩,⟨⟨Z818,(R Z4095 u120 120),Z818,Z818⟩,Z1773,(R u114 Z2591 114),Z3572⟩⟩,⟨⟨⟨Z155,Z3871,Z155,Z155⟩,(R u85 Z1107 85),(R u101 Z1998 101),(R u57 Z2926 57)⟩,⟨⟨Z500,Z3963,Z500,Z500⟩,(R Z1366 u28 28),Z2228,(R u57 Z3118 57)⟩,⟨⟨Z660,Z4038,Z660,Z660⟩,Z1560,(R u110 Z2375 110),Z3384⟩,⟨⟨(R Z908 u50 50),Z4113,(R Z908 u50 50),(R Z908 u50 50)⟩,Z1813,Z2643,Z3632⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3907,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1168 85),(R Z2060 u120 120),(R u121 Z2944 121)⟩,⟨⟨Z522,Z3983,Z522,Z522⟩,(R u92 Z1435 92),Z2252,(R Z3206 u128 128)⟩,⟨⟨Z771,Z4056,Z771,Z771⟩,(R u64 Z1610 64),Z2409,Z3458⟩,⟨⟨Z956,Z4132,Z956,Z956⟩,Z1849,(R u114 Z2676 114),Z3668⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
