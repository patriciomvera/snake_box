import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s1885779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548935098396) (lf 57349) (lf 57349)) (lf 1450033) (lf 9076798002144061571222) (lf 8389615707)) (node (node (lf 82814444134824463330082835) (lf 138551887888456) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228358203) (lf 68725718556749) (lf 3326223)) (node (lf 50029859676187) (lf 106115557105825) (lf 16376496324) (lf 3244349)) (node (lf 106113677910161) (lf 15906513101) (lf 958515) (lf 3342691))) (node (node (node (lf 2617434119) (lf 1474612) (lf 2617434119) (lf 2617434119)) (lf 3691405331) (lf 53332287332377) (lf 114852565098911132447113276)) (node (node (lf 117110136348821) (lf 138555109113976) (lf 117110136348821) (lf 117110136348821)) (lf 68723839311925) (lf 139103053652125) (lf 3195163)) (node (lf 85837127663781805736280076) (lf 47834058006599) (lf 1908841) (lf 3162439)) (node (lf 30239724216359) (lf 13893165199) (lf 8389599349) (lf 3162491))) (node (node (node (lf 92919001391241) (lf 123156577386536) (lf 92919001391241) (lf 92919001391241)) (lf 16376045716) (lf 136903762043033) (lf 1148555359906676926)) (node (lf 47832446984211) (lf 35738356244511) (lf 140202833862875) (lf 3309861)) (node (lf 86441664369572614550798358) (lf 40136939708425) (lf 16712016041) (lf 3457357)) (node (lf 89464347826477860678582308) (lf 15101206673) (lf 2023543) (lf 98965710602256))) (node (node (node (lf 13825605775) (lf 123157516910646) (lf 13825605775) (lf 13825605775)) (lf 31339772813353) (lf 6376104027) (lf 3227907)) (node (lf 13745439023113) (lf 96114251522628260181950494) (lf 6510338081) (lf 3522861)) (node (lf 53328528777241) (lf 181425459019852) (lf 1648378493358686254) (lf 3178845)) (node (lf 4094009381) (lf 102762974726248130400518164) (lf 17114783959) (lf 123155503644696)))) (node (node (node (node (lf 872488965) (lf 98966650126366) (lf 872488965) (lf 872488965)) (lf 35737416605737) (lf 1777753) (lf 8255135803)) (node (node (lf 46732801122323) (lf 136353669906516) (lf 46732801122323) (lf 46732801122323)) (lf 8254906427) (lf 123709890978005) (lf 3195157)) (node (lf 10404369013426501148690) (lf 106115624206496) (lf 61029808365639) (lf 3162431)) (node (lf 106113677893777) (lf 1695823) (lf 1007667) (lf 3342701))) (node (node (node (lf 40133315338247) (lf 1736788) (lf 40133315338247) (lf 40133315338247)) (lf 31339638579221) (lf 66526963769417) (lf 1139548161054572732)) (node (lf 116560313417877) (lf 68723570810909) (lf 53332690001999) (lf 3326235)) (node (lf 8117414157133615890572) (lf 56629748359175) (lf 66527500509225) (lf 3293511)) (node (lf 56628540153895) (lf 53331750412361) (lf 8389566517) (lf 3309947))) (node (node (node (lf 109962438246537) (lf 100067638165556) (lf 109962438246537) (lf 109962438246537)) (lf 30239992635415) (lf 136903762026697) (lf 8523849825)) (node (lf 47832446984199) (lf 35738356146207) (lf 140202833862863) (lf 3227943)) (node (lf 7010483411371519295630) (lf 99135754527527676485861384) (lf 15638012073) (lf 3342673)) (node (lf 128104984289417) (lf 5704933395) (lf 8121147447) (lf 123154966773776))) (node (node (node (lf 26940249612297) (lf 139650191573046) (lf 26940249612297) (lf 26940249612297)) (lf 66524816023607) (lf 8255168603) (lf 3318163)) (node (lf 84628054252200188107194376) (lf 140200551833759) (lf 1013431976714764496) (lf 3277107)) (node (lf 53328528744465) (lf 14631420108) (lf 17114718415) (lf 3342685)) (node (lf 90673421238059478307602444) (lf 9002984002601856041108) (lf 16577650871) (lf 139648178307096)))) (node (node (node (node (lf 2483200005) (lf 116558836432926) (lf 2483200005) (lf 2483200005)) (lf 11215908654132681342992) (lf 53332287348809) (lf 17114816731)) (node (node (lf 46732801155093) (lf 138552827412566) (lf 46732801155093) (lf 46732801155093)) (lf 1548349) (lf 123709890928845) (lf 3227927)) (node (lf 51131384569883) (lf 46734143692805) (lf 108203214782563847118798886) (lf 3350935)) (node (lf 123705863905425) (lf 7449731143) (lf 111830139851395718072385586) (lf 3359091))) (node (node (node (lf 22541666164741) (lf 2031736) (lf 22541666164741) (lf 22541666164741)) (lf 93089501971846011145191444) (lf 119311441764553) (lf 8523735135)) (node (lf 47830433718291) (lf 95509714830349899919622172) (lf 69825364451415) (lf 3178785)) (node (lf 17044242358287) (lf 118211393167559) (lf 16712016103) (lf 3457353)) (node (lf 10847144907794660253702) (lf 123709085573321) (lf 16712114389) (lf 3359103))) (node (node (node (lf 9887797121270329483268) (lf 126455917625396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 93696104730989123407855638) (lf 123709622395033) (lf 8389599329)) (node (lf 118208171548823) (lf 69823216672815) (lf 122610245099679) (lf 3522857)) (node (lf 1318945) (lf 8560262142083443769540) (lf 2072813) (lf 3490133)) (node (lf 15570641032) (lf 14698602707) (lf 7986798679) (lf 86871619387416))) (node (node (node (lf 82209907429028706310520840) (lf 136352327729216) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 66524816023605) (lf 16846151899) (lf 3383707)) (node (lf 720660063086346376) (lf 1581121) (lf 1013431976446263456) (lf 3506485)) (node (lf 87046201075363972919787536) (lf 6241755205) (lf 15906513073) (lf 3318163)) (node (lf 7449485359) (lf 103367511432038939215151174) (lf 1121531563521933528) (lf 98966515908636)))) (node (node (node (node (lf 1543577607) (lf 136350046027806) (lf 1543577607) (lf 1543577607)) (lf 3691421747) (lf 48934106505241) (lf 8389615677)) (node (node (lf 83417800140907063963435012) (lf 138553498501216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 68723570860085) (lf 123709890863261) (lf 3408153)) (node (lf 51131384569877) (lf 14295834821) (lf 135255904026855) (lf 3227973)) (node (lf 29140078370853) (lf 14027448519) (lf 2056439) (lf 3408249))) (node (node (node (lf 40134926016521) (lf 105564391079976) (lf 40134926016521) (lf 40134926016521)) (lf 93091568025198314593222676) (lf 136904298930391) (lf 115457101795695841518534718)) (node (lf 30238247673863) (lf 139100905971869) (lf 69825364418591) (lf 3178789)) (node (lf 52231030431767) (lf 126457663258823) (lf 2040041) (lf 3244363)) (node (lf 26940786663461) (lf 14027432137) (lf 16980549813) (lf 83572547584016))) (node (node (node (lf 43432789811215) (lf 105565330604086) (lf 43432789811215) (lf 43432789811215)) (lf 16510337207) (lf 8265118743802991411352) (lf 1729451534465105984)) (node (lf 117658348617879) (lf 96114251527134608856891438) (lf 140202699514015) (lf 3260715)) (node (lf 18144022437905) (lf 8560262142083443753096) (lf 1957999) (lf 3473751)) (node (lf 483375) (lf 102762974726248130400632900) (lf 16712130791) (lf 105563317338136))) (node (node (node (lf 1543675923) (lf 117661166649416) (lf 1543675923) (lf 1543675923)) (lf 35737953443865) (lf 51133398294557) (lf 3178765)) (node (lf 972865490711134344) (lf 4362477601) (lf 134156258181316) (lf 3506487)) (node (lf 123705863954589) (lf 6241755149) (lf 129757943038128) (lf 3162467)) (node (lf 4228243471) (lf 103367511432038939215052822) (lf 136905708339416) (lf 116558702215196))))) (node (node (node (node (node (lf 155653) (lf 139648446742556) (lf 155653) (lf 155653)) (lf 35737416622121) (lf 9076770979996205891734) (lf 8389615675)) (node (node (lf 1220629) (lf 139651399532616) (lf 1220629) (lf 1220629)) (lf 4094124083) (lf 51132995575837) (lf 3522833)) (node (lf 10404368998033204142098) (lf 106115624304816) (lf 1892455) (lf 3277117)) (node (lf 123708011454623) (lf 14832738501) (lf 974931) (lf 3359079))) (node (node (node (lf 4764917767) (lf 1490998) (lf 4764917767) (lf 4764917767)) (lf 3959840787) (lf 66526426865737) (lf 139104127525053)) (node (node (lf 98966516727957) (lf 139654620758136) (lf 98966516727957) (lf 98966516727957)) (lf 35738221912093) (lf 9298154428528259072156) (lf 3244315)) (node (lf 85837127663780156267462668) (lf 56630151028807) (lf 66527500755017) (lf 3211591)) (node (lf 25841275035655) (lf 16040845519) (lf 8121131093) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 126455112319016) (lf 110511187435657) (lf 110511187435657)) (lf 134153036538004) (lf 123709622493385) (lf 1148553160883421374)) (node (lf 30238650327047) (lf 35738356211759) (lf 123710025162959) (lf 3326245)) (node (lf 86441664369572614550798350) (lf 99135754527527676485877828) (lf 15638012073) (lf 3178833)) (node (lf 89464347826474012186542088) (lf 1728595) (lf 8523817079) (lf 100065222246416))) (node (node (node (lf 13825720463) (lf 126456051843126) (lf 13825720463) (lf 13825720463)) (lf 31339772813337) (lf 8255152219) (lf 3252619)) (node (lf 84628054252200188107210772) (lf 106115691372703) (lf 6510321697) (lf 3522863)) (node (lf 35736342732817) (lf 1695949) (lf 1648386740299874350) (lf 3195229)) (node (lf 3020201997) (lf 121510599237829) (lf 17114783927) (lf 126454038577176)))) (node (node (node (node (lf 1409359877) (lf 100066161770526) (lf 1409359877) (lf 1409359877)) (lf 26941055115281) (lf 53332287348821) (lf 13946306041455445753914)) (node (node (lf 29139004497941) (lf 139652204838996) (lf 29139004497941) (lf 29139004497941)) (lf 3959840795) (lf 139103322218715) (lf 3277077)) (node (lf 14631010459) (lf 106115489988768) (lf 56631493189671) (lf 3244351)) (node (lf 123705863938193) (lf 5436465223) (lf 811091) (lf 3285391))) (node (node (node (lf 22541666164743) (lf 1753174) (lf 22541666164743) (lf 22541666164743)) (lf 33538661834773) (lf 66526963769369) (lf 1139548160517701820)) (node (lf 1237015) (lf 68723570745373) (lf 69825498701911) (lf 3522845)) (node (lf 1302559) (lf 56630687948871) (lf 1908967) (lf 3342663)) (node (lf 56627600613383) (lf 53331750363153) (lf 7852433461) (lf 3342715))) (node (node (node (lf 109962438312073) (lf 105565196386356) (lf 109962438312073) (lf 109962438312073)) (lf 34638307581975) (lf 119311307448473) (lf 8523849793)) (node (lf 84022336846697872777953286) (lf 34638576148511) (lf 123710025097375) (lf 3260711)) (node (lf 8191075032088930599054) (lf 114912455614661) (lf 136904835670185) (lf 3375445)) (node (lf 11812544648) (lf 5839151123) (lf 8523800679) (lf 138548129792016))) (node (node (node (lf 44532435656713) (lf 109964048269376) (lf 44532435656713) (lf 44532435656713)) (lf 31339772715033) (lf 8255135771) (lf 3326211)) (node (lf 88520954929301) (lf 105565935550622) (lf 8302034753247350751392) (lf 3309875)) (node (lf 53330676293657) (lf 1679437) (lf 139654017630414) (lf 3211615)) (node (lf 3288719399) (lf 9003002017000365523092) (lf 2039929) (lf 86871887822876)))) (node (node (node (node (lf 4630683653) (lf 117658348077086) (lf 4630683653) (lf 4630683653)) (lf 106114751733905) (lf 66526963769431) (lf 139654890217690)) (node (node (lf 46731190509573) (lf 139652339056726) (lf 46731190509573) (lf 46731190509573)) (lf 35738222026805) (lf 139103322218709) (lf 3277079)) (node (lf 51129505521685) (lf 1459208065542299652) (lf 108203214755541699262988326) (lf 3522881)) (node (lf 123708011454617) (lf 5302181903) (lf 2023669) (lf 3391859))) (node (node (node (lf 40133852209157) (lf 2064508) (lf 40133852209157) (lf 40133852209157)) (lf 93091568025198314593337380) (lf 136903762043093) (lf 8523604031)) (node (lf 17044108140551) (lf 106115557138589) (lf 52232909938719) (lf 3211553)) (node (lf 34636696870935) (lf 127008023060679) (lf 15638257865) (lf 3490121)) (node (lf 10847144912192706764806) (lf 14027448521) (lf 16712114357) (lf 3383707))) (node (node (node (lf 9887797121271134789636) (lf 136351522422836) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 93696104703966975552176150) (lf 136904298930329) (lf 8389599297)) (node (lf 118209782161559) (lf 69823216672799) (lf 140202699579599) (lf 3162411)) (node (lf 18144022470681) (lf 8560226109437932765320) (lf 1941709) (lf 3539285)) (node (lf 127555161366664) (lf 119861130461395) (lf 7986798647) (lf 1245208))) (node (node (node (lf 82209907429036952849072140) (lf 138551351017536) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 31339638497305) (lf 1810525) (lf 3178761)) (node (lf 7969714099905612644488) (lf 35738356260897) (lf 1013430876934635680) (lf 3522869)) (node (lf 87046201075363972785569808) (lf 7315497029) (lf 130857723297968) (lf 3342687)) (node (lf 4228243495) (lf 103366625961301253300994070) (lf 136905708437736) (lf 100066027552796)))) (node (node (node (node (lf 2617319431) (lf 138549069316126) (lf 2617319431) (lf 2617319431)) (lf 3959857203) (lf 66526426882073) (lf 68727731888189)) (node (node (lf 99516339658901) (lf 139653010145376) (lf 99516339658901) (lf 99516339658901)) (lf 68723570860061) (lf 139103322218653) (lf 3490073)) (node (lf 85835946946058649289785356) (lf 14295867589) (lf 130857454854342) (lf 3260741)) (node (lf 29139809902597) (lf 14966989007) (lf 2023635) (lf 3473785))) (node (node (node (lf 40134926082057) (lf 109962437656616) (lf 40134926082057) (lf 40134926082057)) (lf 12617949332) (lf 123709622509721) (lf 1148555360443678942)) (node (lf 47830433718279) (lf 138551150149788) (lf 69825364353055) (lf 3195173)) (node (lf 52231030431759) (lf 126458200129735) (lf 1908937) (lf 3260747)) (node (lf 22542605918217) (lf 15101206733) (lf 2007253) (lf 85771570872336))) (node (node (node (lf 9961593105863934074886) (lf 109963377180726) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 135252682399894) (lf 9150593986187843240088) (lf 3162371)) (node (lf 117659959279767) (lf 96114251527134608856891422) (lf 1843297) (lf 3309867)) (node (lf 35736342749201) (lf 647245) (lf 69826438291535) (lf 3490135)) (node (lf 163831125229612) (lf 102762089264516544363790356) (lf 16712130775) (lf 109961363914776))) (node (node (node (lf 3422724115) (lf 123158724870216) (lf 3422724115) (lf 3422724115)) (lf 66524816023593) (lf 53332555767885) (lf 3244301)) (node (lf 972865490711117960) (lf 96716463925156082222497824) (lf 16376496360) (lf 3522871)) (node (lf 88521357598865) (lf 100344827939109294114897932) (lf 974965) (lf 3195235)) (node (lf 7449600047) (lf 135804653068487) (lf 136905574121688) (lf 117658213859356))))) (node (node (node (node (node (lf 155655) (lf 1294366) (lf 155655) (lf 155655)) (lf 26941189333009) (lf 9076798002144061472918) (lf 8523833435)) (node (node (lf 46730922074131) (lf 117661971955796) (lf 46730922074131) (lf 46730922074131)) (lf 8254890043) (lf 68725718556701) (lf 3490067)) (node (lf 10404369013426501156891) (lf 106115624304800) (lf 57731273482311) (lf 3309885)) (node (lf 106113677893785) (lf 15906480325) (lf 974899) (lf 3457383))) (node (node (node (lf 4765048839) (lf 1572928) (lf 4765048839) (lf 4765048839)) (lf 11289668611578937106450) (lf 48933972287513) (lf 1139548161054703836)) (node (node (lf 116558702772373) (lf 139654889193596) (lf 116558702772373) (lf 116558702772373)) (lf 33538661785629) (lf 1826911) (lf 3277083)) (node (lf 103914386186389) (lf 56630687899719) (lf 66527500754985) (lf 3227975)) (node (lf 56628003282983) (lf 16040714383) (lf 8121131061) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 138549740404776) (lf 110512261243017) (lf 110512261243017)) (lf 1499191) (lf 136904298930389) (lf 9408965512754617893054)) (node (lf 47830836371463) (lf 35738356211743) (lf 140202833862871) (lf 3162407)) (node (lf 86441664369572614550765582) (lf 99135754527523827993837576) (lf 16712016073) (lf 3211601)) (node (lf 89464347826477860678582280) (lf 5839167571) (lf 8121147495) (lf 105562780467216))) (node (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (lf 66524279136309) (lf 6241869851) (lf 3260675)) (node (lf 84628054252196339615170568) (lf 140200686117047) (lf 106389051217826615441096736) (lf 3178801)) (node (lf 53328528777233) (lf 1794253) (lf 17114718439) (lf 3244381)) (node (lf 7315234853) (lf 9003002018649834406084) (lf 16577781975) (lf 136349643374616)))) (node (node (node (node (lf 4630585349) (lf 105563719991326) (lf 4630585349) (lf 4630585349)) (lf 35737416605713) (lf 66526426882133) (lf 17114833147)) (node (node (lf 46731190542357) (lf 123159664394326) (lf 46731190542357) (lf 46731190542357)) (lf 8254873627) (lf 123709890977949) (lf 3293461)) (node (lf 1286173) (lf 1613893) (lf 61029808136231) (lf 3277119)) (node (lf 123708011454621) (lf 6376005711) (lf 811059) (lf 3342703))) (node (node (node (lf 40133852209159) (lf 1835104) (lf 40133852209159) (lf 40133852209159)) (lf 29140480991253) (lf 66526426767385) (lf 1139544861982818492)) (node (lf 17044108140563) (lf 95509714830349899919687724) (lf 53332690001951) (lf 3490079)) (node (lf 52229017165847) (lf 56630687883271) (lf 15638257865) (lf 3375433)) (node (lf 56628540203047) (lf 12396644407632502292496) (lf 16980582645) (lf 3391869))) (node (node (node (lf 42333143965709) (lf 109963242962996) (lf 42333143965709) (lf 42333143965709)) (lf 93694038668630720082395158) (lf 136903762026649) (lf 8523817057)) (node (lf 84023517438318590189256710) (lf 69823216705591) (lf 140202833862815) (lf 3309863)) (node (lf 8191210140627843104918) (lf 110514274869385) (lf 1941613) (lf 3391829)) (node (lf 15570698409) (lf 14430150867) (lf 8523800663) (lf 139647641436176))) (node (node (node (lf 44533509529617) (lf 123158187999296) (lf 44533509529617) (lf 44533509529617)) (lf 66524279136297) (lf 104576584825608357357961242) (lf 3350935)) (node (lf 119307280507029) (lf 139650863194294) (lf 1013431976714764448) (lf 3375413)) (node (lf 87046201075363972919820312) (lf 5436448837) (lf 16040960209) (lf 3277151)) (node (lf 4228259887) (lf 1761367) (lf 8121032761) (lf 1277980)))) (node (node (node (node (lf 4630814725) (lf 123155906297886) (lf 4630814725) (lf 4630814725)) (lf 12953460905) (lf 53332287348761) (lf 2072701)) (node (node (lf 46732801187861) (lf 126458870415456) (lf 46732801187861) (lf 46732801187861)) (lf 35738222026781) (lf 123709890928797) (lf 3293463)) (node (lf 51131384602653) (lf 117111747322053) (lf 108203214782563847118569510) (lf 3547567)) (node (lf 123708011454609) (lf 7449862223) (lf 2056437) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 2080894) (lf 22541666230281) (lf 22541666230281)) (lf 93091568025198314593337364) (lf 119311441764505) (lf 69827243532351)) (node (lf 30238650343447) (lf 139101174472885) (lf 69825364418639) (lf 3244321)) (node (lf 34636696838159) (lf 127008023109831) (lf 15638257833) (lf 3162443)) (node (lf 10847144912193109417990) (lf 15101206735) (lf 2072821) (lf 3473791))) (node (node (node (lf 13691388045) (lf 138550545711156) (lf 13691388045) (lf 13691388045)) (lf 93696104730989123407757334) (lf 136903761928345) (lf 8389402689)) (node (lf 118209782210711) (lf 69823216607263) (lf 122609976598687) (lf 3195179)) (node (lf 18144022470673) (lf 8560262138234951729288) (lf 16980484301) (lf 3359063)) (node (lf 385069) (lf 1744981) (lf 7986667575) (lf 98966247473176))) (node (node (node (lf 97316511015049) (lf 139650862661696) (lf 97316511015049) (lf 97316511015049)) (lf 66524279119913) (lf 53332555817045) (lf 3211529)) (node (lf 972865490711134356) (lf 35738221944865) (lf 23757373539) (lf 3359031)) (node (lf 88521357631641) (lf 5167947789) (lf 130857723101360) (lf 3490145)) (node (lf 3154436111) (lf 103367511432038939215151126) (lf 136905708437720) (lf 105563585773596)))) (node (node (node (node (lf 4764803079) (lf 139648580960286) (lf 4764803079) (lf 4764803079)) (lf 3557187603) (lf 53332287332425) (lf 8389500989)) (node (node (lf 117108525703317) (lf 138553901154406) (lf 117108525703317) (lf 117108525703317)) (lf 35738221977645) (lf 139103053717709) (lf 3522841)) (node (lf 85837127537679366701088780) (lf 116561924391109) (lf 135255501365446) (lf 3293509)) (node (lf 1315075283132653572) (lf 14966972615) (lf 2056403) (lf 3506553))) (node (node (node (lf 79790579942186610048679940) (lf 116559507521576) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16376103093) (lf 136903762043081) (lf 1148555360443678910)) (node (lf 47832447000599) (lf 1564735) (lf 105785658228184424664121374) (lf 3227941)) (node (lf 86440483642843358226989070) (lf 1646665) (lf 1908905) (lf 3293515)) (node (lf 26940786663433) (lf 15101206729) (lf 2007221) (lf 86871082516496))) (node (node (node (lf 9961593105864873598982) (lf 116560447045686) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16510279830) (lf 9150562459341049888920) (lf 3187075)) (node (lf 1253401) (lf 96114251527134608856825886) (lf 6510338141) (lf 3326251)) (node (lf 18143888220177) (lf 745549) (lf 69826438291503) (lf 3539287)) (node (lf 3288703013) (lf 102762974726248130400632852) (lf 16712130743) (lf 116558433779736))) (node (node (node (lf 3422740499) (lf 126457259802696) (lf 3422740499) (lf 3422740499)) (lf 66524816023577) (lf 68725987057749) (lf 3211535)) (node (lf 17044376608787) (lf 106115691421857) (lf 15839592644) (lf 3359035)) (node (lf 106113677910169) (lf 14027432133) (lf 958563) (lf 3228003)) (node (lf 7449468943) (lf 9076798002144061571270) (lf 2056315) (lf 123155772080156))))) (node (node (node (node (node (lf 141838207991812) (lf 92369580261406) (lf 141838207991812) (lf 141838207991812)) (lf 35737416622097) (lf 9076798001593970114710) (lf 8523833403)) (node (node (lf 46731190509587) (lf 123159530176596) (lf 46731190509587) (lf 46731190509587)) (lf 4228341787) (lf 105181121531399715726917660) (lf 3178773)) (node (lf 10404369013426366930962) (lf 869299194305052832) (lf 57731273252903) (lf 3326269)) (node (lf 123705863938201) (lf 15906480269) (lf 1007715) (lf 3539303))) (node (node (node (lf 1122313) (lf 1638472) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 66526426865689) (lf 1139548161054703804)) (node (lf 116560313385109) (lf 68723570810925) (lf 53332690034775) (lf 3293467)) (node (lf 121506572230805) (lf 47833655336967) (lf 57731273269289) (lf 3260743)) (node (lf 30239321546759) (lf 1712209) (lf 8389566549) (lf 3277179))) (node (node (node (lf 109961364504713) (lf 139649252048936) (lf 109961364504713) (lf 109961364504713)) (lf 34638307680279) (lf 123709622493337) (lf 8523849849)) (node (lf 47832447049751) (lf 69823350956087) (lf 123710025162911) (lf 3211559)) (node (lf 122608365592731) (lf 99135754527527676485877768) (lf 16712016041) (lf 3260753)) (node (lf 89464347826477860678565896) (lf 6107603027) (lf 8121147479) (lf 109960827043856))) (node (node (node (lf 44531361898505) (lf 138550679928886) (lf 44531361898505) (lf 44531361898505)) (lf 35737953558569) (lf 6376087635) (lf 3293443)) (node (lf 84628054252200188107210760) (lf 140200686117023) (lf 123710025212121) (lf 3227955)) (node (lf 35736342700049) (lf 1794255) (lf 16040911055) (lf 3277149)) (node (lf 4094009357) (lf 9003002018649834406036) (lf 16577781943) (lf 138548666662936)))) (node (node (node (node (lf 4630618117) (lf 109961766567966) (lf 4630618117) (lf 4630618117)) (lf 35737416572945) (lf 48934106603545) (lf 16980599003)) (node (node (lf 46730922074117) (lf 136353804124246) (lf 46730922074117) (lf 46730922074117)) (lf 94905178124558541550665754) (lf 139103053766869) (lf 3211543)) (node (lf 51129237069845) (lf 46734412161093) (lf 108203214782563847118798918) (lf 3326271)) (node (lf 106113677861009) (lf 6375989319) (lf 679987) (lf 3482023))) (node (node (node (lf 40134925950983) (lf 1884262) (lf 40134925950983) (lf 40134925950983)) (lf 33538661720085) (lf 123709622509781) (lf 2089087)) (node (lf 30238247673875) (lf 95509714830349899919687708) (lf 69825498701855) (lf 3522847)) (node (lf 52231030448159) (lf 12027736546106405347334) (lf 15638257833) (lf 3408201)) (node (lf 56628540137479) (lf 12396644407632502259728) (lf 2040053) (lf 3416479))) (node (node (node (lf 42333143932933) (lf 123157382692916) (lf 42333143932933) (lf 42333143932933)) (lf 93696104730989123407855654) (lf 136904298930377) (lf 8523817025)) (node (lf 100615985504407) (lf 34638307647519) (lf 140202699612375) (lf 3326247)) (node (lf 8191210140627843072142) (lf 128106595147913) (lf 200118431744044) (lf 3473749)) (node (lf 127555161366664) (lf 14698586323) (lf 8523800631) (lf 85772107743256))) (node (node (node (lf 82209907356971112272592904) (lf 126456722931776) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 66524279136281) (lf 14967087323) (lf 3547567)) (node (lf 119307280490633) (lf 139650863194270) (lf 1013431976714698912) (lf 3391797)) (node (lf 87046201075363972919820304) (lf 6241787981) (lf 15906709713) (lf 3293535)) (node (lf 3288719375) (lf 52232641372183) (lf 113643491687329514818043960) (lf 92369446043676)))) (node (node (node (node (lf 1006706695) (lf 126454441230366) (lf 1006706695) (lf 1006706695)) (lf 12953460881) (lf 66526426882121) (lf 8389615709)) (node (node (lf 46732801122309) (lf 136354475212896) (lf 46732801122309) (lf 46732801122309)) (lf 33539064504349) (lf 139103322218701) (lf 3375385)) (node (lf 51129237020685) (lf 13758963909) (lf 1108016365787996358) (lf 3178821)) (node (lf 7084274890716363292816) (lf 6375989263) (lf 2007251) (lf 3375481))) (node (node (node (lf 40133852274697) (lf 100066832859176) (lf 40133852274697) (lf 40133852274697)) (lf 93091568007182266614972436) (lf 123709622509769) (lf 69826438225983)) (node (lf 47830836387863) (lf 139101174472861) (lf 52232641437727) (lf 3326241)) (node (lf 52228882882575) (lf 117661570236615) (lf 136904835915945) (lf 3195211)) (node (lf 1384489) (lf 123709085556937) (lf 16980549845) (lf 3342721))) (node (node (node (lf 25840603766799) (lf 139650057355316) (lf 25840603766799) (lf 25840603766799)) (lf 12752183446) (lf 9150593986187843240136) (lf 8120967233)) (node (lf 100066162573463) (lf 96111964126363120197550110) (lf 140202699579551) (lf 3244331)) (node (lf 35736342749213) (lf 8560262142083443769480) (lf 16980484301) (lf 3408215)) (node (lf 483373) (lf 51132995510293) (lf 17114800375) (lf 100065759117336))) (node (node (node (lf 7674638256168252850312) (lf 116561655005256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 66524279119897) (lf 68725718605909) (lf 3326217)) (node (lf 972861642219094152) (lf 4362575921) (lf 15906709701) (lf 3408183)) (node (lf 106113677910173) (lf 7315628109) (lf 130857454665904) (lf 3514795)) (node (lf 7449468967) (lf 103367511405016791359471638) (lf 1121531563521933528) (lf 109961632350236)))) (node (node (node (node (lf 4764852231) (lf 1376296) (lf 4764852231) (lf 4764852231)) (lf 3959873587) (lf 66526963769429) (lf 8389369917)) (node (node (lf 117110136316053) (lf 139653412798566) (lf 117110136316053) (lf 117110136316053)) (lf 35738221977629) (lf 139103053717661) (lf 3162395)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 135255904018630) (lf 3342661)) (node (lf 1315079681447600132) (lf 16040714439) (lf 137455464251602) (lf 3539321))) (node (node (node (lf 79791760533807327459983364) (lf 117659019165736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 134153036538004) (lf 119311441666201) (lf 1148555360443547838)) (node (lf 47830836371475) (lf 35738356244535) (lf 123710025195735) (lf 3260709)) (node (lf 86441664234464075638292494) (lf 44535120453701) (lf 16712016073) (lf 3342667)) (node (lf 26940786647049) (lf 123709085524113) (lf 16443416757) (lf 1179664))) (node (node (node (lf 113260302041231) (lf 117659958689846) (lf 113260302041231) (lf 113260302041231)) (lf 135252682399894) (lf 1794139) (lf 3195139)) (node (lf 18143619768341) (lf 96114251527134608588390430) (lf 53332690051105) (lf 3457325)) (node (lf 35736342732825) (lf 745551) (lf 1648386740300070990) (lf 3391835)) (node (lf 4094042157) (lf 102762974708232082422267924) (lf 17114783975) (lf 117657945423896))) (node (node (node (lf 3422773267) (lf 136352864600136) (lf 3422773267) (lf 3422773267)) (lf 66524279021593) (lf 53332555767837) (lf 3244303)) (node (lf 32437673631771) (lf 106115691323553) (lf 16376463556) (lf 3178813)) (node (lf 123705863954585) (lf 14832771277) (lf 958547) (lf 3309923)) (node (lf 91277957943850287122137102) (lf 8191327264458147414166) (lf 8523849851) (lf 136349911810076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229e192841107e1 0x22a619584a907e1 0xfca455c3c507e9 0x18aa1f9c3f90b06) (w 0x8d21fcc62d0b2a 0x8642d5862b8122 0x22b6159823e8c5b 0x22be2f084d307f9)) (q (w 0x1cb4458c7b30ea9 0x1bd63d986f49167 0x38c12888b58d2e 0x1eb245bc0910432) (w 0x68412747ad8f5e 0x1b5c0ce81db05a2 0x198432e86630d72 0x22e62e780070cb6))) (q (q (w 0x22ee05e840f01c5 0x18ec32085e305d5 0x166c2ce863a917b 0x23062a88624917f) (w 0x1a5a461c5b70c1e 0x231e1fa88c59162 0x23262c2858f07e9 0x232e063821904a1)) (q (w 0x23362db860d0c49 0x1ec2467c5e10801 0x166c20247b18f66 0x130c19883ff87fe) (w 0x23460458234880b 0x2152365c78b0d95 0x60c40d48d38aa2 0x3e246ac89910e6)))) (q (q (q (w 0x5f407c48d782fe 0x1154229887a91b3 0x225c228887e91b7 0x113c3f048db91b6) (w 0x236e46d87e50fb6 0x1d2a46ec60d0c51 0x21c23aac7550f66 0x206644b88190306)) (q (w 0x17e62fd85930bf1 0x17ee0c9817d1029 0x21c615a85b911b9 0x10341f8875507bd) (w 0x164244bc3c50b46 0x17c2338c6710f22 0x152c2fc47918b62 0x1e143c787588a97))) (q (q (w 0x238637a86ec91bf 0x238e2f182e904b5 0x8da3a6c7af0e99 0xccc28e48e584ca) (w 0x1dd63bb877491cf 0x11ae235828d0211 0x23a643a88e310b1 0x1002475c5ad0be9)) (q (w 0xc541f248ed898e 0x21ac228886c862b 0x220c228889a91df 0x23ce306862691e3) (w 0x1a8244bc5c7112d 0x5d40a446a18f4a 0x23d62a285f88293 0x93a47bc5d70be5))))) (q (q (q (q (w 0x13ca47cc1f903ea 0x11443fe48fb877a 0x86447248fd8fee 0x8e42c0823091cb) (w 0x175c2ed88928463 0x16062a883f88473 0x1cf2334c6690d29 0x76c1b086db0ee2)) (q (w 0x23fe2ed85f48d2b 0xc0a480c5dd0be9 0xad43144903842a 0x15fc1f049058b72) (w 0xb9c18443db87b6 0x19b436e43e182fa 0x1ebc3cc46dd83b6 0xf341f349078dde))) (q (q (w 0x242e2f1825a9213 0x18a2486c2e7029d 0x228a487c2b90b72 0x1e5434849118b9a) (w 0x244e0ba88068d23 0xfe248ac7af0ddd 0x1bc2250c4a10aaa 0x8dc3a889178eee)) (q (w 0xae411f475187be 0x213c0c9884a9233 0x61c0c2886c9237 0x61c0ba8814923b) (w 0x247e3a6879882eb 0x1ecc3c1492187be 0x248e24b84e88f07 0xf7a492c5e304b9)))) (q (q (q (w 0x1b6c0ed49278b1e 0x24a62eb85f48db7 0xda2495c49b121d 0x13cc1ce846f0706) (w 0x854184492d89e2 0x60c266890c925f 0x20ac0688804921b 0x24c62f4825c81a3)) (q (w 0x16e448c49339046 0x152410a81d2926b 0x61415b830a83a7 0x24e618c83e8926f) (w 0x17da021c04301e5 0xc6427f45f78b5e 0x24f6306863a9277 0x198249fc0390f71))) (q (q (w 0x1c36b89418f2a 0x1c4a087389287 0x864127494186c2 0x19ae336866a928b) (w 0x19b637c87770eb5 0x1d6e32e87170625 0x167a4a3c3610e6a 0x2541ee49498c1e)) (q (w 0x17ca4a5c5ab08fe 0x16b42f9494d8bb2 0xf142ea83f0929f 0x254e1e283dc92a3) (w 0x17c24aac5af0be5 0x232a4abc5b10866 0x19b412948cb8baa 0x1cce3bb87328cdb)))))) (q (q (q (q (q (w 0x3a434ec66f0d39 0x256e04687f092b3 0x1a4aec1770609 0x1b42330c6630cc2) (w 0x19bc37d46638cde 0x19be33786f28da3 0x76a379c94303b5 0x1ce41b046d78dae)) (q (w 0x1ce62a884fa8df7 0x1bbe37787af0d31 0x8da4a1c08d0fed 0x22da4afc5ab0122) (w 0x22de2e780b505a6 0x256a398c78f0e61 0x1d3434c495b8122 0x197432d800692c3))) (q (q (w 0x1c3ad865a8cbb 0x19b633683f68cb7 0x1d6e1ee896101c5 0x258e2ea82c504a9) (w 0x93612a85850499 0x1a7a12ac0b71015 0x245c11a469f8f46 0xf922bdc57b0d36)) (q (w 0x11343c849178632 0x19b62ea866c8f23 0x3ea4b2c02701e1 0x2ac1fb4967808a) (w 0x2386470823492d3 0x25ae27f838509f5 0x23d24b6c39909d5 0x14e42f9496f889e)))) (q (q (q (w 0x3624b9c5dd12e3 0x177417185f50872 0xfdc2c5850e92eb 0x25ce2d7897292ef) (w 0xc2247fc43911fd 0x12141ee4979842e 0x3fc080869492f7 0x25f62de823c8203)) (q (w 0x17d24bac97504b1 0x17ca4bfc5b1088a 0x972298c5d90a62 0x131431f45d992ea) (w 0xf724bac5e905ca 0x1f1a3aac8ab0eaa 0x18fa4c0c03b006a 0x23a44064983899a))) (q (q (w 0x1762474c0ab016e 0x1a522ecc5b30bba 0x144a2aec55b0aba 0x16bc2fa49858b16) (w 0xd124c4c44f130f 0x14e42fc48b39166 0x209a4c6c4531317 0xedc279498f8a7e)) (q (w 0x1e124c9c4971323 0x131c27847858f1e 0x265e0698932932b 0x26661da84c309e1) (w 0x206a02bc0570201 0x224644888a50972 0xfda4cdc5af0a61 0x22c43cb4985930a))))) (q (q (q (q (w 0x1f9a4cfc3f3133b 0xb9412c49a18c8e 0xf724d2c5e31347 0x149443e49a7923e) (w 0x154431349a98a52 0x177c2b2851e8c4f 0x26b62f2851e9357 0x1462335c66b000d)) (q (w 0x179428e49af8bbe 0xe41a449b18a56 0xa4415e83049367 0x24062d98900936b) (w 0x233a4dbc64710e5 0x1c5438949b9898a 0x26ee172890a8e27 0x26f61de853306ad))) (q (q (w 0x25ea43fc41910fd 0x26fe2d0840d078a 0x20ca4cbc245132d 0x20d415a89c18c8e) (w 0x24024e1c97d134a 0x270c41889c588a6 0x271e4c688309387 0x20944e1882304da)) (q (w 0x20c42ec88229387 0x270c3e9827f04d6 0x271441145d9904a 0x9e413388310fa6) (w 0xf9a133c5d904f6 0x191c42b42798926 0x16ac04a897a8bb3 0x1d561e287549387)))) (q (q (q (w 0x95a4e2c32507e1 0x17744c349c985c6 0x1c5435749cb88a6 0x214c13688488d5f) (w 0x9d41308864939b 0x175c4c34865939a 0x273e27b8624939b 0x214a4e8c5af11fd)) (q (w 0x1f92429c7d504fe 0x1f96429827504e6 0x20c43e989cb1045 0x208413a827304c2) (w 0x171c488426784ce 0x244606788e290a7 0x272e40d80c710cd 0x190632085990c85))) (q (q (w 0x1012321c3a500c1 0x176c4ab4405886e 0x22b604d88ac92af 0x2392316c2630c59) (w 0x16ec49d48e58b4a 0x229e2e888a69277 0x258a454c5d11151 0x16d42804963818e)) (q (w 0x25ee2d3897a93a7 0x23a245bc263116d 0x199c00348e9817a 0x197e32f80068ccf) (w 0x202003c665000d 0x1b4c0ed40818d0a 0x1a1636a81da8ccb 0x7a20edc6d903b5))))))) (q (q (q (q (q (q (w 0x1b840f446d38dbe 0x7fe37181fe83d3 0x89236ac6e70449 0x1bac11246d98dd2) (w 0xa3e37e828e844b 0xd8236fc73506c1 0x1cec1b046e18e6e 0x1b9e39e83608dc7)) (q (w 0xdea1b0c73f06c1 0x1d7c236437b8e82 0x1ba63be84f488db 0x13d2375c78109e9) (w 0x1dfc27a46fd8ef6 0x13d63bc84f48e6b 0x182a2c8c7930b21 0x1eac30547378f4e))) (q (q (w 0x1cf63d4860a8e77 0xa3a305c7a10c15 0x1ebc236428f8f66 0x16463d7859088db) (w 0xdea369c78f0da5 0x1ddc34d437b8f1e 0x1ab63bb86ac8d37 0x1aaa040c7770101)) (q (w 0x1c5434146ab8e2a 0x7a638a81e88d07 0x1c220ffc71503fd 0x1e8c36247098f46) (w 0x1c563d187208d8b 0x1b7a332c7a30cc9 0x1e8c27a46df8f46 0x182e3d1860a89eb)))) (q (q (q (w 0x1aea344c7a50d11 0x1e943b146bb8f4a 0x197e3d2865e8e43 0x1b82342c7a50d09) (w 0x1e9437e46e18f4a 0x1af63ca86bc8dfb 0x1c62364c7950d91 0x1e5439247198f2a)) (q (w 0x1b563ca86d48e4b 0x1afa374c7950dd1 0x1e2c38d46bf8f16 0x1c9e3c587268e37) (w 0x1a39fc78b0e8d 0x1e2c0ed40078f16 0x1b8e3c586e283b7 0x1a9a346c7710d19))) (q (q (w 0x1dc438e46a78ee2 0x1ca63b887288e3b 0x199a3a0c7710edd 0x1dc437346678ee2) (w 0x1c3e388870e8dcf 0x1b0a340c7110d01 0x1c4435446c38e22 0x1b3e38886ce8d53)) (q (w 0x1c1a33bc7110ced 0x1c4435b47078e22 0x87410d86f28d6f 0xb1406382508e23) (w 0x1d7e2f3851c8e8f 0x232a3b1c5bd0481 0x8d23b7c2d304ca 0x24842f74771920e))))) (q (q (q (q (w 0xd5a3bbc271012a 0x21221abc3bd0a92 0x21423bcc26904e2 0x19823bdc84d064a) (w 0xfd41f983cb064e 0x12dc25986e68797 0x194c32788a48efb 0x171c20688aa8eff)) (q (w 0x1e2e1da84e88f03 0x1640a080570289 0x159428c4057828a 0xf1c4a040598a7a) (w 0x25841ed41418792 0x11fc04680e90793 0x1d3449382348f1f 0x10cc2fa4793922a))) (q (q (w 0x1bca3cac5db0b62 0x18fa0d5c1a50356 0x87c37947a18c1a 0x1f0c0c487f28f47) (w 0x1e9e11082508f4b 0xb8c12d47a9815e 0x1ebe2f480d50f57 0xb7a3d9c1b50381)) (q (w 0x202a16dc2db03b2 0x207216fc86905ce 0xb7e16f82e305ca 0x2b604280ad01c5) (w 0x94a18ac49d0629 0x2cc0734921834e 0x76c38640b38056 0x1b02386c28105ba)))) (q (q (q (w 0x199437249278cce 0x1b7c3a142118422 0x1d0e17487a08dcb 0x144a4b0c5651279) (w 0x7ac12649d58b1a 0xad412149d783da 0xc404780e893b3 0xad4159880093b7)) (q (w 0x2762181c30313bb 0x1a743cf49df8b72 0x278e2f780e713c3 0xb724f2c2bd049d) (w 0x41c0a142dd8512 0x27a615a823c93cf 0x159432049eb8b72 0x14cc199851693db))) (q (q (w 0xa5408d49ef8aca 0x27ce01d834693e3 0x19124fac0110385 0x1ccc3ce49f78aca) (w 0x27ee15a883293f3 0x4fc0a28287020d 0x195c3288872828b 0x27fe05a825293fb)) (q (w 0x1b6a500c5691279 0xf62101c2030412 0x276c3304a03878e 0x1e1a059c0b3015a) (w 0x22d41264a058da2 0xc7c20348b581ce 0xacc11e4a078156 0x25241b44a098fda)))))) (q (q (q (q (q (w 0x155424e88cc9417 0x23362eb85f0893b 0x93a506c0b51025 0x283e2e982c3035a) (w 0x27ba508c4cf07f9 0x168c3aa49ef8bc2 0x176c22085f49427 0x1c34980ca8beb)) (q (w 0x285e22488f4942b 0x52a50cc3b109e1 0x16c41f44a1b80c2 0x287e2da88c0943b) (w 0x114c2fc4a218c1e 0x28962a985789447 0xfa2513c4531399 0x176c4c34a298b76))) (q (q (w 0x1d603a8308930f 0x16e415a855111e5 0x28b606387809457 0x210e41d85231085) (w 0x13fa1acc53b06b1 0x178c3d04a2f8b26 0x2c405d866a9463 0x1bec1b083cb1467)) (q (w 0x237e46f85128797 0x1d5251ac3cd07c9 0x110c48b47558b9a 0x24262178908922f) (w 0x25de458878312ed 0x25c251bc49307f1 0x6b43d149718b5e 0x1e8e12682510f52)))) (q (q (q (w 0x10dc3d4c3bd09e1 0x118423383dc9473 0x28ee05e83f688cf 0x17c251ec6f50f2d) (w 0x5843c74a3f8a7e 0xf261e480e282c3 0x38a3c7c19309d9 0x115451f4a418116)) (q (w 0x290e2da8628947f 0x27da522c3c109dd 0x159431d49f78bbe 0x130c4b6463b8bbe) (w 0x291e3068a1e92db 0x29262b484c90c81 0x3d2313c5b50c4d 0x25411a4a4b8326))) (q (q (w 0x293e15b83f8949b 0x8541f04a518aa2 0x29560be80f494a7 0x18a252bc04501ed) (w 0x296e2da8a59856e 0x73252ec52d0a39 0x190252fc2150a92 0x24aa26cc56909b2)) (q (w 0x16dc13c4a618c1a 0x11cc2aa862484f3 0x298e29c85f08aab 0x292a532c5410bf1) (w 0x10cc2004a6788a6 0x5ec0214a698bb6 0x23362a288cc8087 0x942476c43911d9))))) (q (q (q (q (w 0x86405a8a6b84c6 0x5ec02080f094db 0x29c62b4864094df 0x25c2539c5af0be9) (w 0xb4c53649718bae 0x29d60c684ee94db 0x17da53bc5db12a9 0x14e453b45f78bb6)) (q (w 0x29e604883de94ef 0xc5249cc5bb1271 0xc561e684310b6e 0x294253dc2a90469) (w 0x86411a4a7d8936 0x2a062628a3894ff 0x13ba541c2b30475 0xad42c04a85899a))) (q (q (w 0x2a260418240950f 0x2a2e2d1840d0bdd 0x1892546c31906a1 0x15042f84a8f8b3a) (w 0x2a4e2ff86709523 0x17da54ac09b01e9 0x160254bc43d0a8a 0xae43134a998572)) (q (w 0xecc2bb4a9b8c1a 0xecc29d8a8c953b 0xce41fe4a8d8662 0xc6618c8a34953f) (w 0xf9251ac3d10801 0x18344ba4aa18b76 0x124c2db83e492eb 0x27c2df82409547)))) (q (q (q (w 0x2a9602280f8813f 0x13245004aa788a2 0x2aa604888ba9403 0x1bca555c8c904a5) (w 0x283c12982bf00f2 0x177c28b46f3849e 0x146c2f28336941f 0x15945074aad8a32)) (q (w 0x2abe15c87f4941f 0x2ac604480970cd5 0x2ace13b85a50bdd 0x17a55ac8c904a1) (w 0x8d202fc257019e 0x16ec18c42578e22 0x17841e88a108633 0x11422580fa8e23))) (q (q (w 0x87400a8a149423 0xf5c11a82310432 0x1d7e297875e956f 0x1af406489210339) (w 0x2ae636d86d70cce 0x22c4129802507ed 0x3243cf87970da2 0x38c4f085ee9577)) (q (w 0x2afe2a085f2957b 0x3a24f0c9e101d1 0x13143d04ac1806a 0x28f41294ac38bc2) (w 0x2b160be8304947b 0x10c449c4ac7856a 0xad43134939879a 0x2b2e2d985f49593)))))))) (q (q (q (q (q (q (q (w 0x1916322859d080d 0x2ab24a9c47d12a5 0x262a566c51b0732 0xb944974acf889a) (w 0x2a762b48a9c925f 0x17ba568c44d0bf1 0x2b562068ad384ca 0x288a4aac54112a9)) (q (w 0x150447b4ad78a82 0x2b6e2ee85f295b3 0x259a47dc45111f5 0x11422b496788a2) (w 0x2afa56ec0f501e2 0x1140794abf8bba 0xe6e1cd84f295bf 0x1642570c1930f1e))) (q (q (w 0xa442c04ae38c0a 0x25562ed895495cb 0x13c249bc201126d 0xadc2504ae78782) (w 0x29a61e68a688943 0x16218cc4310631 0x171c54540598bbe 0x245e2dd89169517)) (q (w 0x18fa476c5db11d9 0x10c45464ae98bae 0x230e24788c28863 0x1d1a0b0c42102c1) (w 0x175451d47478baa 0x2a361318aa89477 0x284a3c9c5ab0f25 0x17444bb4a138b8e)))) (q (q (q (w 0x2aa62d7873892ef 0x2aaa55dc5d51575 0x168c3bb4aab8baa 0x9ee13d881e8eef) (w 0x2aa2509c40d1425 0x11ec1b04aa98a72 0x126c54c4aeb88ea 0x210e4d488429533)) (q (w 0x24fe4c0893f0fb5 0x2acc13b87930f31 0x2acc13b87708f27 0x1bac33847718b4a) (w 0x26a62a884fc9303 0xfe2576c547129d 0x22c45554aef870a 0xef422e4aab8dea))) (q (q (w 0x1d0a578c4ed09de 0x231445547438bc6 0x15040e648c581c6 0xa04141824e95e7) (w 0x9bc05e80e495eb 0x27de30689f695ef 0x2be630685e30b3d 0x229457dc9111035)) (q (w 0x8da57ec7e710ce 0x15f62be858d04e2 0x1b8457fc76b0979 0x174419283f69603) (w 0x17841e884069607 0xd8423b83d8960b 0x2c26335865b160f 0x2c2e060822104a5))))) (q (q (q (q (w 0x2c3632e86870131 0xc844a8838d068d 0x2c460ee819e961f 0x1e5a589c20b0759) (w 0x26745454aab9556 0x224a58ac781133b 0x2072257c4af095a 0x12be25788130956)) (q (w 0x2c321cdc39b09d9 0x2c5e05e80c10192 0x260a58cc42f1545 0x840664b1b85ce) (w 0xcba066c251049e 0x1a5258ec66b0e56 0x18aa58fc4b1096a 0x1b340d8462b8436))) (q (q (w 0x2c8e02d81429643 0x279a020c0410395 0x198436d86a303fa 0x197433941fd8cce) (w 0x249e493819c93cf 0x21a2592c5af157d 0x2b6e56d85f30bae 0x23aa55fc5ad157d)) (q (w 0x232c3e84b278872 0xaf417282e70fae 0xef42a885789653 0x191c32687e70fc2) (w 0x2bbe1c18aee9657 0xfc2569c5c915a5 0x1f9440f4b2d882e 0x10b421288888fcb)))) (q (q (q (w 0x64c21d84f29113 0x96e069825a965f 0x2cb2598c40f1155 0x2cb62e184b50642) (w 0xc941938ab10dd5 0x2cd603c8b0c9667 0x2cde25484a70df5 0x29362d5829f1499)) (q (w 0x21c59cc30f1281 0x105c4df83d90126 0xc9c19083c50b42 0x2cf62f3825c9677) (w 0x175413180bd04a1 0x14ac28c4b3f8432 0x1bec392832e9683 0x2d1637486fa9687))) (q (q (w 0x9325a3c1a91289 0x39a5a4c1a9016a 0x2440724b4b82b2 0x1e7c34e80e4969b) (w 0x176c1e68a9e969f 0x9b40d481c4953f 0x2d4e0ca84f296a3 0x28ea5aac5df0c79)) (q (w 0x207a5abc2530b1e 0xa441214b5984ce 0x2c661e68b1896b7 0x13ea5aec5d7129d) (w 0xbbc12f4b5f8b76 0x2d8e0cd81c696c3 0x26124f3c9e7007d 0x93a4c2c32d0192)))))) (q (q (q (q (q (w 0x2756368878313aa 0x38a5b2c09d01e9 0x27e41a340af815e 0x2d9e23b8a0293f3) (w 0x1e4a372c6e50759 0xec1a447938122 0x13ae1df84ea96d3 0x2f400e801b16ad)) (q (w 0x2d5e04187628037 0x4125b5c0250cd5 0x1540944105850e 0x2dbe24d8a4e96db) (w 0x15d25b8c04506ad 0x161c2884b738782 0x2dde01c834696eb 0x2de60f981fb0a21))) (q (q (w 0x6e64a281b90465 0x33606680070d25 0x2d925bdc43f1549 0x16d427d4b65830a) (w 0xac05d80e496fb 0x7401281c48057 0x8c59a4b7f865e 0xf142e38b1507e2)) (q (w 0x2a2c3cb88b1081a 0x2e0e26687429703 0xf625c2c38f07ed 0xcb41fb4b878cb6) (w 0x280a5c4ca330cd6 0x1c7c1b0831308c2 0x2e2e47187ea9407 0x2c1a5c6c7f31006)))) (q (q (q (w 0x19c2583c71f0626 0x1d9c2434b8f88c6 0x1da42434b918dc6 0xfdc1f88a3308ce) (w 0xf7c1b887971162 0x1e643a683c507ba 0xd4c1de845a9727 0x177c49e435586aa)) (q (w 0x179c4b0445b8aca 0x2e561af848692c3 0x2e5e395876916fe 0x12f25ccc4cd1489) (w 0x272440d4b9b8eda 0x2e7e4338873173b 0x1fd2557c2b5155d 0x2e8640187f31376))) (q (q (w 0x21d4487c60d121d 0x20345c188749747 0x1eaa5d2c86d10b2 0xefc32147ab8bce) (w 0x133448684ef0c82 0x1eac40d4ba78306 0x1eae44e886710e6 0x70c0e381eb0369)) (q (w 0x2eae1df84ee9753 0x8fe2dc8aaf047d 0x2e4c3b0838f0dbd 0xf7c1b88467090e) (w 0x1e643a683c507ba 0x2af45198aea9727 0xf742e384df0952 0x1d341e2840d0b46))))) (q (q (q (q (w 0x2e925d6ca8b0f32 0x70a5d7c4b5096e 0xb9c4fb4bb1804a 0x67c0eb822493ef) (w 0x118c5d486711767 0xc841e586c70d82 0x197c33386eb0076 0x2c405e8a330cb6)) (q (w 0xdc445883f10176 0x2a6654c889a976b 0x2ede2dc8b8d11ba 0x2a6e3f98a9b10d1) (w 0x544ed82f9038d 0xc9432d8bb9801a 0x206c47188a49777 0xdc45dd4bbd90ce))) (q (q (w 0x2eec5dc8bb49777 0x168c1ee83df104a 0x1e7c331869d044e 0x10341f887990e9a) (w 0x1e5c45883c50b8e 0x2c5405d80b11516 0x11cc2c04bb984fe 0x191c47188749777)) (q (w 0x7140ea81b4977f 0x2f065d48b11033e 0x8fc5dfcbbf10e5 0x2c540558859101a) (w 0x78417082fa847f 0x2c440cf81d703aa 0x238c24d881485c3 0x2e3415c8a99176e)))) (q (q (q (w 0x194c5de4b8d9536 0x8fc32b864f171a 0x2ac5dc8083011a 0x9fc58a80b7017a) (w 0x2e3615a830a847f 0x168c1ee82b51775 0x1e643a683c5081a 0x196a5dbc27f1516)) (q (w 0x2ec0588bb5064a 0x2ed61b888b107e2 0x2e8416f82b3060d 0xbc45cf86471773) (w 0x2e765ce88669777 0x8045ce89bf1775 0x544ed81c702a2 0xf7c5db8bb5001a))) (q (q (w 0x1a7411385a307ba 0x1e643a6879f0cc6 0x2c5405b80bd0156 0x1e5c1e285c7081a) (w 0x2e825dbc27f1516 0x277c5cf86471506 0xbc45db8083011a 0x2ac05e80b7047e)) (q (w 0xd8211fc27f162a 0x28cc32d89f3071a 0x1b7a4f9c3ef0162 0x121c3b082f9175e) (w 0x20325cfc4df0c2a 0xbe45cf8859177e 0x2eac3e24b9f8156 0x57c0ae886d10d6))))))) (q (q (q (q (q (q (w 0x2f423984a5173e 0x540e38311016e 0x137c0a8800d0cc6 0xac1b889f313b6) (w 0x1e7439983df08ce 0x168c1ee879f0d3a 0x1e643a683c5081a 0x2e7e11f827f1516)) (q (w 0x1db45d5c6470979 0x2ee25d7c4df0dc6 0x12d45d74bb785e2 0x5445c68b9d176e) (w 0x1e7c33181c70402 0x2e345ce4baf9516 0x8045cf8baf12f6 0x544ed81c702a2))) (q (q (w 0x2f405b89f3001a 0x1e7439986630156 0x1a74015823f08ce 0xf741ef83710f3e) (w 0x1d341e2840d0b46 0x25ee13f8a8b0f32 0xe3c01d8031128d 0xdc44bd83f701ca)) (q (w 0x168c1ee83df08ce 0x1a7420683c50b8e 0x22c43cc874d0f3e 0x8fc13f8a8b0f2e) (w 0x25ee3278824847f 0x2e760bb818d1029 0x2e7e3fa8ba310e5 0x2f025d1c73d0ce1)))) (q (q (q (w 0x197c33386c70d82 0x8fe5ab823e975f 0x6a45a88b110385 0x2ede3338b1d0d82) (w 0x229454cca991005 0xd5629d83549773 0x2eee433887110d1 0x2ef6330836f0df5)) (q (w 0x2efe0e18b110389 0x219a5e1c30f06c1 0x8fc40f4a9b9536 0x341a0865a847f) (w 0x341a08946978b 0x2f1e1fb80e5071e 0x2eb426f800d01d1 0xf7c1ee879f0d3a))) (q (q (w 0x2a2c3cc874d078a 0x2f1a26fc5a3081a 0xf7c1b88b3108ce 0x2972598c3c507ba) (w 0x193c25e4a5d8bbe 0x2eb61c7865f0ed6 0x7125e4c8e310ad 0x178c44f41f783ee)) (q (w 0x274a2f3c25d0bce 0x179c4338bcb8aa2 0xc3405588250c9e 0x2ec058865b064a) (w 0x2f41b888b107e2 0x1e643a683df07ba 0x103458a8a8b0f2e 0x2f362d185c7078a))))) (q (q (q (q (w 0xc845e684770795 0x2c5405d80b10cb6 0x1e5c45885c707e2 0x168c1ee83df06e2) (w 0x1e643a683c5081a 0x2e0c42b4bcd9516 0x21244048855109e 0x2f4623c83ca979f)) (q (w 0x76e15881db0e05 0x8c410d870383be 0x8c25e9c84b12be 0xbe44258bd3022a) (w 0xf141ee879f0cde 0x103454587990e9a 0x8c25e9c1eb0b46 0x2f5e4258bd58c3e))) (q (q (w 0x20244278b990f81 0xbd4323823110ae 0x5445e98bd702ce 0x544ed81c3038e) (w 0xf7c2398bcd001a 0x10341e285a307ba 0x1e7c33786630d3a 0x2dc54587990e9a)) (q (w 0x194c5e74bcd962a 0x2f34048884b0c9e 0x1f9458a80b7017a 0x2f362f580dd047e) (w 0x8140e281f500e1 0x118c338821b0db6 0x2f44243805302de 0xc8439a8ba90332)))) (q (q (q (w 0x196c0748325067e 0x198c34e8bb5178a 0x2dc05e879f0d06 0x28cc3b4866705e2) (w 0x19e432f86c70d66 0x171c1f880b10cba 0x2c5405d87971162 0x168c1ee83df06e2)) (q (w 0x1e643a683c5081a 0xc841e54bd19516 0xdc45e884770cb6 0x1d342d183dd07be) (w 0x2c5405d80b10f32 0xf142e3840d07e2 0xf2e54587971162 0x213c42a88d316dd))) (q (q (w 0x2f443238bc897a3 0x2444ad88491012 0x2dc05e80ab0796 0x45438143cb962a) (w 0x20844af82310436 0x2e9c2ec411585e2 0x2024427884d05c6 0x11cc58a80ab1092)) (q (w 0x71c0f5811517aa 0xf7c18880150386 0x23c01889db07ba 0x2f405b8bcd0796) (w 0x10341e285a3162a 0x1e7c33786630d3a 0x1f9454587990e9a 0x4562f580dd047e)))))) (q (q (q (q (q (w 0xac45889f3178d 0xf741ef837108ce 0x10342e385a3078a 0x1e643a6879f0d3a) (w 0x2a2c3ce87330f2e 0x17ac06e823f0fca 0x199c112402b822a 0x11741df80548797)) (q (w 0x13bc09484ed0aae 0x63424d8b6f056e 0xac04888208bb3 0x8fc410402b847e) (w 0x1b1c2878ba88e07 0x7ac34a8685072a 0x77c4f9c1c3038e 0x257c118858d0436))) (q (q (w 0x541f781c70e06 0x119c57b80e506e2 0x23c01883dd07be 0x168c08a802b0002) (w 0x1a7420683c50b8e 0x1d343cf866f0cc6 0x2a2c3cb87830f32 0x17ac06e823f0fca)) (q (w 0x1e7c3318bb48057 0xf7c58a87970b8e 0xf1420685a307ba 0xc654587990e9a) (w 0xf7401884e313b5 0x1d343cf869d0b46 0x2a2c1e2840d0f32 0x13941b6865a8063)))) (q (q (q (w 0xc941958aeb07b2 0x199c36386c11782 0x37c0708a330cbe 0x198c2d18031011e) (w 0x1dd43cc874d0f3e 0x2ec05880bd0f3a 0x171c20683f1162a 0x2a2c3cb88b1078a)) (q (w 0x2f1427180e88063 0x2441ee83df08f6 0xfc405880bb0062 0xf142e385a3162a) (w 0x1d343cf869d081a 0x2a2c3cb88b10f32 0x37e15b83048063 0x2152070c2e702ee))) (q (q (w 0x195c42580e10ca2 0x202442b84df12b6 0x1f9401884ab095a 0xac11f85eb01ba) (w 0x38404884de81c3 0x8fc3f2802b0062 0x207c015c5eb01ba 0x3860bf88fa8063)) (q (w 0x1fa43e78a610fcd 0x1f4208ac7d50fc2 0x220a11fc7d71706 0x137e42d880f1706) (w 0x218444d89111029 0x14cc1de83508e07 0x200c0bf8a948fcb 0x179c3f949db903a))))) (q (q (q (q (w 0x11444ed860d1256 0x1d8432e80bf09be 0x205a2f3c0ab090e 0xef40bf83510a66) (w 0x2e9a519c45111f6 0x28b43e88a6185ce 0x1f843f489bb0fae 0x1b245e04a958fb6)) (q (w 0x2ed636f86fb0d72 0x11cc5e3ca470fcd 0xf74329864f0fd2 0x168c54587990e9a) (w 0x26825e4c3c5081a 0x26863ea8473150e 0x60c5d3845d09d9 0x1f442668ba785ce))) (q (q (w 0x1fa44dd87d7145a 0x1f845e487d91342 0x2ac1f683d50bd6 0x11cc3cb88b1162a) (w 0x2a2c3cc874d07ba 0x26861e2840d0b46 0x2efa5e4c09b1269 0x1fd25e6c6710492)) (q (w 0x1b3c5e04bd19792 0x2f4e27a86eb0d72 0x2f5612e8599143d 0xae401388d70fd5) (w 0x276c28588dd177e 0x251c23184790ce2 0x1b0c23983c50656 0x16e41b883130e3e)))) (q (q (q (w 0x1eca26fc4df08a2 0x58c30582e103b2 0xfc33885e7041e 0xcbc5e0873506be) (w 0x1f405583c509be 0x2fc57e8bcf0e3a 0x1c24011865b0182 0x1b0c38b87150d8a)) (q (w 0xdc4189871f0cee 0x196c06080bf0e06 0x2ed2170c02306e2 0x1f45e9867108c6) (w 0x118c5e644df975e 0xd842f3c6eb0d82 0x137c060866b0cce 0xb841908341064a))) (q (q (w 0x8c1b883c5104a 0x2ee44928a9a85c3 0x215452388568c17 0x182e23c860a8cef) (w 0x55c08082c10285 0x1a0424380cb00b6 0xd8434a87610d22 0x50a02dc6df0df6)) (q (w 0x32c0ab82c101fe 0x1c843428669090e 0xcac5d486c70d9a 0x2ac305805b0726) (w 0x83c0e181eb0046 0x1cd202dc1c70412 0x118c19786710e52 0x23c43f2460b86be))))))))) (q (q (q (q (q (q (q (q (w 0x2202340c89f1106 0x1a063408a471466 0x21ec44d8a5d1129 0x28b40d486810d0b) (w 0x70c412867700b6 0xc188800d002a 0x1c4c58a85a305c2 0x11cc3cf86af0cc6)) (q (w 0xfc418f8371061a 0x103454587971162 0x16e4bd83c50b8e 0x70a170c6531049) (w 0xc940d4865b002a 0xc844a04681978a 0x114402146918622 0xf7c170805a8e07))) (q (q (w 0x168c3cc874d07ba 0x26841e2840d1516 0x142c5df405b8062 0x118c38f86710d86) (w 0x196c4a3831300fa 0x23ea390c02306e2 0x1ece427884d1236 0x11e431c82bd0606)) (q (w 0xbc423985c708c6 0x64c4fd830a8607 0x276c543889893b7 0x71c10087b313b7) (w 0x168c39087b3802a 0x2c54239879f0cc6 0xfc4195832505e2 0x103454587971162)))) (q (q (q (w 0xb5a390c3c50b8e 0x7040cf81d703aa 0x142418186390402 0x19c438486c30a16) (w 0x2fc23187170e3e 0x2f144a3831300fa 0xc941958721001a 0x1ec43cf86630b46)) (q (w 0x22c41f8802306e2 0x171c2068a8b0f2e 0xb5e1788b15078a 0x1c7c36286c31781) (w 0xbc43d983130e2e 0xc4419084de8607 0xf142e385a30606 0x2a2c3cf86630f2e))) (q (q (w 0xc0e011837108e6 0x142617889050f55 0x2134404845111b1 0x19c42fe8509109e) (w 0x1f405f871709ea 0x341a08bc50626 0x168c16b8303004e 0x8c1b884730156)) (q (w 0x2a2c3cb88b107e2 0x2c541e285c7081a 0x226446a88fa85af 0x18e42fe89051102) (w 0x9243058b430722 0x196c00a81c30496 0xbc423987b10b8e 0x8c0608681178a))))) (q (q (q (q (w 0x199c2f3430386e2 0xf1418886910cd6 0x8c0608681178a 0x28cc426450986e2) (w 0x1a042848303109e 0x168c16b8a2d0182 0xc34239879f0cc6 0xfc4011831f06e2)) (q (w 0x103454587971162 0xb5e58a83c50b8e 0x97445285991209 0x2122181cbbb1376) (w 0xc0c2f3c8571376 0x206a181c4730156 0x64c5c688a507c2 0x2264438889a8c17))) (q (q (w 0x13343c7460b8c16 0x213442b880908a2 0x71c100860b109e 0x14245e2865b002a) (w 0xb5c1818a2d0182 0x11cc3cf86630b46 0x22c41f8802306e2 0x171c2068a8b0f2e)) (q (w 0x2a0a16bcb15078a 0xbc45d083038136 0x16f450445e78bce 0x2024530884c8e13) (w 0x1c86384884f10ae 0x191c2f38a2d0a12 0x1e7c33180ab0b46 0x1e5c45883f108e6)))) (q (q (q (w 0xf142e3840d1516 0xb5c4df82d7162a 0xf7c01889a100b6 0x168c3cc874d07ba) (w 0x16e1e2840d1516 0x1a5216bcbd110e5 0x200a3d5c32b034a 0xa1433847b39792)) (q (w 0xd0428484de91b3 0xf1445383110642 0x137e01183711162 0x2272284cb9f1095) (w 0x14224d0c88114ba 0x11f4239864d0cae 0x28ac3f4450988fe 0x2e82515c7d50fce))) (q (q (w 0x1eea519c2f1115a 0xc2c0378185031e 0xe4c0e3820109c6 0x2d0c00a800f0716) (w 0x3043408bc50cb6 0x2ac4ee85bd1466 0xdc43cf86830cc6 0x1e5c45883f10046)) (q (w 0xf142e3840d1516 0x11fc23e8475162a 0x1fc43068a5a93bb 0x28ac4ee885510ae) (w 0x168c28484df0c9a 0x1e7c3318b150062 0x2a2c3cb88b107e2 0x11cc1e285c7081a)))))) (q (q (q (q (q (w 0xf7c02d847f08fa 0x2a2c3cc874d07ba 0x16e20683c50b46 0x219a16bc2d70fb1) (w 0x1fb226fc8a51376 0x193451585bd115a 0x11fc23e803105ae 0x16c133827b105a)) (q (w 0x2374326885685af 0x21543f885b5056e 0x11f423f82d71096 0x99c13d882d08e6) (w 0x27ac26f42d780b6 0x26ec42b44df904a 0x2ac26f884b10ca 0xb5c50986510c9a))) (q (q (w 0x99c13d826d105a 0x250202dc5eb00b6 0xb5e04984790906 0x71a26fc00b13e9) (w 0x1fca284c00b0022 0x249430688611256 0x1ece30a81150f66 0x194c3bf892510cd)) (q (w 0xc84372834890cb 0x2ac3d9886491bb 0x1cc01f47b3962a 0xb040da8203038a) (w 0xc8419581430592 0x1b1c16b838b0726 0x285432f86670cea 0x24c0898117021e)))) (q (q (q (w 0x1abc33180790f66 0xfc4011879f0d06 0x103454587971162 0x45e58a83c50b8e) (w 0x1eec160c17f1731 0x243c164c7fd0fd6 0x1ece30a81151532 0x1ee43e8818b1731)) (q (w 0x1ee63f087e90f9e 0x237447880431105 0x1f3440e848108ee 0xb043e54043914a) (w 0x1f1a3ddc81b1132 0x219647d880f1732 0x297443d490f830e 0x11dc46e890f112a))) (q (q (w 0x10c16487bb0902 0x83c0d487b30f72 0x2c00885090386 0xf5c23980831702) (w 0x1e7c3318b150156 0xfc418f879d0e66 0x28b41e285c7081a 0x2a2c3cb88b1022e)) (q (w 0xc8447d88828087 0x226c40e82d702fe 0x11cc52348dd88e6 0xb5c19586ea921f) (w 0xafc123873d0ce2 0x46408983c505f6 0x199c335848508f2 0x46601180790126))))) (q (q (q (q (w 0x28b43e9890f11b9 0x22c41f8802300f2 0x2a2c3cb83c5081a 0x2292123c5c7162a) (w 0x83c12387e70f76 0x28b402184850232 0x168c4bd8825022e 0x2c54239805b0062)) (q (w 0x22c41f8879f0e26 0x171c2068a8b0f2e 0x158431c4117878a 0x26da123c35f0c0a) (w 0x81436b48dd8c9e 0x89c5ab805a9257 0x6640ef8230936f 0x27d61868bca93bb))) (q (q (w 0x1e643a685a307be 0x28ce1e2840d1516 0x296e10e8ae50469 0x1a440ec82cd048d) (w 0x1e3432d86811172 0x304472866b0332 0x19bc33186d10432 0xfc401187b10f3e)) (q (w 0x2c542e387971162 0x168c1ee83df06e2 0x1e643a683c5081a 0x2b9411842479516) (w 0x18143384a5d8336 0xf1418786911666 0x2ccc33846058112 0x2a1e0098bae94c3)))) (q (q (q (w 0x2e043f889370a11 0xc9454383d905ae 0x1144013884d0642 0x2ac2d180f501e2) (w 0x1e643a6879f0cc6 0x1e5c45883f10046 0xf142e3840d1516 0x2c5403c80830faa)) (q (w 0x6a41c885608fe3 0x87c303824f0c72 0xd420ecc1d9059a 0xd4622883bd0a76) (w 0x91a1c8c9b71041 0x1f4a123c8e50336 0x7c40fb45618062 0x86c36b82d50c72))) (q (q (w 0x1bac23181990ce2 0x2f1419286911752 0x1ec43cf86630cb6 0x168c1ee83df06e2) (w 0x19ac33087990e9a 0xfc4011865f0d8e 0x103454587971162 0x285458a83c50b8e)) (q (w 0x1e5c45883f10046 0xf142e3840d1516 0xb8c18241f7962a 0x19bc52d81f685ab) (w 0x168c1ee84730f3e 0x1e643a683c5081a 0x1e7c3378a5d1516 0x10342d183dd08e6))))))) (q (q (q (q (q (q (w 0x2a2c3cc874d078a 0x2a2c3cf866f048e 0x29f41a887f683ef 0x168c1868605048f) (w 0x24de04a831f0b8e 0x160415b8bd50fe5 0x29761ec847314b7 0x1d342d1822d126e)) (q (w 0xfc401180950f32 0x103454587971162 0x2c5405583c50b8e 0x29f61928ba8926f) (w 0xc341238a998682 0x25418f879f0cc6 0x22404b865f0d8e 0x1e5c45883f10046))) (q (q (w 0xf142e3840d1516 0x168c49b8a5d162a 0x2543cc874d0156 0x2c541e2840d1516) (w 0x1cc4f3424783ee 0x77c0f381c7126f 0x1740cc823314bb 0x2d1c16882cd0dae)) (q (w 0xc4c1ad836d163a 0x19fc558871f0c0a 0x86404480970cc2 0x8640cc88b885a3) (w 0x19c42fe8a429537 0x77c0e081a90dd6 0x2a6c11982910562 0xb441ec847303b2)))) (q (q (q (w 0x91c516821902da 0x19843c686b50e02 0x25404b80891562 0xc42d1856103ee) (w 0x1a0c33786630da2 0x1ec43cc874d0f3e 0x1e5c45883f10046 0xf142e3840d1516)) (q (w 0x25ec1788615162a 0xac20ecc82d0722 0x29f444041f788f2 0x3d40788451004e) (w 0x91e44c87e70326 0x213a0ecc1d91381 0x26dc0ec826704ea 0x1eac3648ba883b3))) (q (q (w 0x251a1c8c1c30dae 0x7623d5c8a9114e 0x291c43441d98c9a 0x229e4d5889c8f63) (w 0x11dc4fa89b7914a 0xdc432d83250d22 0x1d341ee83df063e 0xfc401185a30f32)) (q (w 0x103454587971162 0x9d458a83c50b8e 0xed41e08060945b 0xba40bf84ef029e) (w 0x219c3f3881b099a 0x187c2c088a51132 0x87405f82350522 0x290e23980ab04ea))))) (q (q (q (q (w 0x19941c886ff03ed 0x187c4ee81eb05ee 0x8c40e181c70436 0x28b40cd800d046e) (w 0xfc4521802306e2 0xf7c2e387971162 0x10343cc874d07ba 0x1e7c331866f078a)) (q (w 0x168c13a8b151516 0x1c6c190831283ef 0x121c3b087670dbe 0xc945a2471b86e2) (w 0xcac27a4a2d8642 0x28b418989470e2e 0xdc438d861b0ce2 0x28b43738ba29487))) (q (q (w 0x7dc02d4a7d8642 0x26da0fbc1d90062 0x2ccc33885fd143e 0xf142e385a3064a) (w 0x20d2572c653063e 0x61c47d4b45948e 0x1f9c4008881171b 0x8b45728b451132)) (q (w 0x9d45458797012a 0x21a2572c65308e6 0x287c523859916c2 0xc9432989b705e2) (w 0x21a24dbc473063e 0x287c523859904be 0x2294485886696c3 0x56c17d82bd16c2)))) (q (q (q (w 0x8ac10181c713ce 0x198c38982750436 0x2e5a0adc6530cce 0x7040d58b1d06b6) (w 0x8cc17b829d0526 0x2542d189b702b6 0x19bc3318089012e 0x2ac413a8a8b0f3e)) (q (w 0x2b9432984730256 0x22404b8a150156 0x185c32c415b8046 0x1edc1e28b330ce2) (w 0xcac39a49b7845a 0x120430b8b070ce2 0xadc42c4ae5878a 0x64c2794b618fe6))) (q (q (w 0x226c4788a4a972f 0x2092525c7e910ea 0x2b9432c4b9985ca 0x168c11689b715cb) (w 0x1d343cb840d0b8e 0x199c13a8a8b0f32 0x2ac43db80970112 0x120423b86fa9743)) (q (w 0xc845d7c6591747 0x25c55887b70cc2 0x2e644854bb58112 0x21ac47789bc9733) (w 0xb9434287d910de 0x24aa4dec5e304be 0x26ac431492b8416 0xcac5d48027137a)))))) (q (q (q (q (q (w 0xf1432c8481160e 0xc7c3cc874d081a 0x197c3638ab10f6e 0x2ed45258089012e) (w 0x2a2c3cf86631742 0x56c04185a304ea 0x14720adc0230156 0x219c44e85e30a56)) (q (w 0xc944fa88a50ca6 0x1fda4d5c653063e 0x13f24dec87b0936 0x26f4583c5510a76) (w 0xd444404ba1968a 0x2e8444c87e7176b 0xc3418f80951356 0x1e643a6815b07b2))) (q (q (w 0x168c1e282751516 0x291a4d5c653081a 0x26ac1f84bc98936 0x2c542e387971162) (w 0x10341e282751516 0x19c430086589357 0xc84599830f0df6 0x1f6a5e6c22d078a)) (q (w 0x3c41aa4bd581e2 0xc7c1f683d50bd6 0x171c3cb88b107e2 0x1e643a683d9061a) (w 0x9c20685a3078a 0x7140a8802717aa 0x14440fd81f103fa 0x180c2c386d70356)))) (q (q (q (w 0x198c05586590c42 0x1e0c3d6879f0d5e 0xdcc1ae8661142a 0xf6432d835b163a) (w 0x8c2d187990e9a 0x1e5c45883f1162a 0xf142e3840d1516 0x6641178bcd03e3)) (q (w 0x25c04486610106 0xf640118ab10f6e 0x1e5c45883f102b6 0x1e643a68b150b8e) (w 0x168c1e282751516 0x7f604a89ab081a 0x2c740f882990355 0x1d341ec865b06b6))) (q (q (w 0x2c5401185a30f32 0x2a2c3cb88b107e2 0xf142e3840d04ea 0xa9c0f443558cb2) (w 0xdd41b981c106aa 0x197c3638a990cb6 0xfc4011879f0cc6 0x2c542e387971162)) (q (w 0x2a2c3cc874d07b2 0x10342d183c504ea 0x24ac4f341e98cb2 0x7c41aa82990386) (w 0x197c3638a990cc2 0x168c3cc874d07b2 0x22c41f88b150046 0xf142e3840d0f2e))))) (q (q (q (q (w 0x9d4545879f0cc6 0x2c8a0f8c1e90cb2 0x82c08382d902e6 0x7a40f881d703aa) (w 0x19fc3858a150d5e 0xd6c33086b50d46 0x1b1c54c865b06ba 0x8c3cf86630cbe)) (q (w 0x171c3cb88b107e2 0x1e643a683d9162a 0x168c1e282751516 0x1edc04181fd081a) (w 0x22404b80231562 0x1e5c45883f102b6 0x9d45458b150b8e 0x2544d5840d078a))) (q (q (w 0x7ac4f381c282b7 0x7a633086d71256 0x56a0f8c9e71751 0x56e0fb81d90062) (w 0x76423981170ced 0xbec0998120822f 0x67c58882a303c6 0xa540d541fd82ae)) (q (w 0x1cc09a82fb0546 0x55c0e381c113ce 0x80c07f8120826b 0xdd458e813505ee) (w 0x2a6432d835b06da 0x55c36386c103fa 0x2cd450a865f0cce 0x168c08b83d90026)))) (q (q (q (w 0x194c178815b0062 0x198c38981f700f2 0x1d343cf86830d56 0x22c41f880230f32) (w 0x171c2068a8b0f2e 0x3fe13d8b15078a 0x43c16b83930285 0xd44435410f8226)) (q (w 0x216a089c86d0fb2 0x2e643eb886106a2 0x18843008b3b1496 0x19ac3db831f0cb2) (w 0x168c1e283d9061a 0xd045434135881a 0x43c09a41fd864a 0x7540f081e505b2))) (q (q (w 0x1c2c360819f03ae 0x2cd450a86610cce 0x1e405580830022 0x1eb43a6879f0d5e) (w 0x22c41f880230f32 0x171c2068a8b0f2e 0x2eba087cb15078a 0x2ea436786c90f6e)) (q (w 0x2a520f2c321064a 0x2e0400581e50bce 0x8c3cf86630156 0x2a2c3cb88b107e2) (w 0x2c541e285c7081a 0x7964128473021e 0x27ac427891b0fe1 0x197c51586c7048e)))))))) (q (q (q (q (q (q (q (w 0x20940f28093090a 0x198c03c80ab0106 0x22c41f880230f3e 0x171c2068a8b0f2e) (w 0x7960878b15078a 0x91e33587b70cb1 0x1d340f283d90026 0xfc401185a30f32)) (q (w 0x103454587971162 0x2c5403c83c50b8e 0xaac14d86d6852b 0x55403981310242) (w 0x71c0e089e7034a 0xa6c31041318cc2 0xaac09a429b8c06 0x168c14d86610dae))) (q (q (w 0x4d40ea81e8826b 0x2c7414a81310536 0xd6c1b6837306ea 0x7f459a8a150cb6) (w 0x43c0f283d90026 0x1e405580830b46 0x1e7c34186ab0cc6 0x8c3cc87ad0e9a)) (q (w 0x2a2c3cb88b107e2 0x2c541e285c7081a 0x56c0fb81d90062 0x99c41640ff81fe) (w 0x2e5207fc0ff021f 0x7d40a1413186b6 0x7b40a1413583e6 0x198c09a81c103de)))) (q (q (q (w 0x24dc0e241358d5e 0x6ac0f481c082b7 0x1a4439a8b8e83cb 0x10341ee83df06e2) (w 0x168c2e383c50432 0x6ec1a441ef864a 0xafc1b781f7928a 0x19c4231873b090e)) (q (w 0x1da410c83c51666 0x68436b429587ae 0xa7414982ab8382 0xb6610c823305ee) (w 0xb0c0d088f903fd 0x1a443048ab90406 0x2ccc1ec8671061e 0xc942af81ef052a))) (q (q (w 0x1d34368840d0642 0x1e5c3ce87330f32 0x199c2d185c7078a 0x19bc526866b0f1a) (w 0x8641368a8b0f3e 0xdc432d42958332 0x1bca1aac3dd07be 0x4c45c3455f8352)) (q (w 0x157c58e85e786b6 0xb640cc829506aa 0x1b442068653149a 0x1d343cf866f0cc6) (w 0x9b454582190f32 0x19842d185c7078a 0x1cea14ac66b0ed2 0x1b3e23182d9850a))))) (q (q (q (q (w 0x2e8c4db823314c2 0x1e5c10c879f0cde 0x171c1e2826d1516 0x1b5a379c3210b46) (w 0x19c40d081df050a 0x1cd40e181c70466 0x1bcc1ec8341179a 0x198c206832503de)) (q (w 0x1e643a6879f0cde 0x9b454587970432 0x19842d185c7078a 0xa5433587b70cce) (w 0x1c2e2d183548de7 0x171c3cb821915c9 0x19ac3db86670b46 0x1e643a686f3052a))) (q (q (w 0x1fc6206826d1516 0x16d4311c6230a01 0x14440fd8ab891f3 0x91c31085870c06) (w 0xdcc58e81a9168e 0x1fc41ec865b06b6 0x1eb43688199045e 0x171c3cb82190f06)) (q (w 0x1bcc38582950b46 0x2a2c3cf87990e9a 0x103406080c904da 0x79439a470b878a) (w 0x186414c82a70ce2 0x91e3338219048e 0x186640d849b0fd5 0x1bcc38582470465)))) (q (q (q (w 0x3240608031052a 0x8643cf866f0cc6 0xf141368a8b0f2e 0x2392123c5a30b8e) (w 0xaaa14ac0970336 0x8cc14e82930406 0x6ec4a242938432 0xdbc14481f68557)) (q (w 0xf5c23184870e76 0x7120fbc0950ed2 0x2ae40d0894503da 0xd0418783610c12) (w 0xf140cc81f707b2 0x71a0fbc3210432 0xac41ec81df0682 0x7dc11982850d9e))) (q (q (w 0x7de04a8219078a 0x2e8c3008bc307b1 0x864599867103ee 0x7de1908701078a) (w 0x118e33587690bcd 0x91a0fcc1f900b9 0x2a2c3cf866f052a 0x291c40d424784da)) (q (w 0x117452387ba8bcf 0x11762f384cd09da 0x1174304ca1f1149 0x291c44c445d8bd6) (w 0x229a22ec45d1136 0x189a379c31f1796 0x117437988a511f2 0x19c417d85fd02a2)))))) (q (q (q (q (q (w 0x71412582490cb2 0xc341a0833f00e2 0x78c02e82d707b2 0x67c58881d503c2) (w 0x171c1f685a307aa 0x31c3cb840d078a 0x1e7c34186630e26 0x9b454587990e9a)) (q (w 0x198433f866b0f6e 0x1cd4190833d0d82 0xc9406480c10cce 0xd0416b83d88497) (w 0x11ac338445d838e 0x70c02882490242 0x45c1ec8341061e 0xbc417b820f05f2))) (q (q (w 0x1a8c33d86ab018e 0xc9433387350cc2 0x2e04190824b08ba 0xfc40ec824700b6) (w 0x198c3cc874d1162 0x1e5c06080c90f3e 0x3fc1368b151516 0x171c1e2840d0062)) (q (w 0x19ac3db86590b46 0x2c5406080c903b2 0x196217bc0ff04da 0x92c22e82f70412) (w 0x1d343cf86630b46 0x91c02d8b810f32 0x32433587b703b2 0xc8458a80c10062)))) (q (q (q (w 0x2a2c3cb88b107e2 0x171c20680ff04da 0x180459d424b878a 0xd045df82490ce2) (w 0x1cd4125848507b2 0x1d343cf86630b46 0x91c02d8b810f32 0x30433386c103b2)) (q (w 0xc9458a80c90062 0x2a2c3cb88b107e2 0x171c20680ff04da 0x46432c424b878a) (w 0x2c741ad865b07b2 0xf140cf81c10352 0x199c360866b0f6e 0x48217bc0c90182))) (q (q (w 0x2edc08489e702c6 0xf6432d835b06ba 0xf142e385a30232 0x1c4c0638797081a) (w 0x1d343cf86ab0cc6 0x1a8c1368a8b0f32 0x196406480c10cc2 0x19ac3db81e103c6)) (q (w 0xbdc0eb80c10192 0xf1445883f11702 0x1c4c33187990e9a 0x2c5454587970f3e) (w 0x168c2e3840d04da 0xd7c39d86708233 0x6a41248b1d0e6a 0xbdc0eb81190382))))) (q (q (q (q (w 0x1e7c33187130b46 0x22c41f887990e9a 0x171c2068a8b0f2e 0x199c3358b81078a) (w 0x9b458a80c90182 0x58e10786588233 0x91c08bc2f1022d 0x2a2c3cb88b107e2)) (q (w 0x2c541e285c7081a 0x75e0ec80ff04da 0x202442885df1635 0x28ac3058857109e) (w 0x17f423981d7104a 0x1cd432d867107b2 0x2edc0d4824906b6 0x8040b189e7177e))) (q (q (w 0x198c06385a30232 0x16c3cc874d0f3e 0x1e5c45883f1048e 0xf142e3840d1516) (w 0x1b0433587b703b2 0x32401880c10cce 0x92c07f826d162a 0x18842b18b748233)) (q (w 0x7040cf81e103aa 0xa6c0d489e71256 0xd6c1b98b1d176e 0x46424283d90cb6) (w 0x1d343cf86630b46 0x2e043c187990f5a 0x22c41f8824700b6 0x171c2068a8b0f2e)))) (q (q (q (w 0x1e3433081d9078a 0x30433386c10cd6 0x9b458a80c90062 0x226208cc24b01fe) (w 0x58e44d884f10e2 0x22620cfc2890ce1 0x75e436884f13be 0x482125c5fb10c9)) (q (w 0x87c57a824f050e 0x6a44f380691256 0xd6c1ba8b1d176e 0x198413683d70cb6) (w 0x4c08b83d880d3 0xfc4123805b0232 0x2c542e387971162 0x2a2c3cc874d03b2))) (q (q (w 0x168c1e280ff04da 0x2a144044117881a 0x75c2fd860b10ae 0xc408a8117104a) (w 0x8040498083018e 0x11cc3cf86630a12 0x16c08c801307b2 0x1e5c45883f1048e)) (q (w 0x1d340ec8b150b8e 0x3fc1368a8b0f32 0x45620685a3078a 0x1d143018b130db9) (w 0x1ba41b086e10ce2 0xdbc08a8ba308ee 0x1ccc1908349074e 0x4c1ec85090f3a))))))) (q (q (q (q (w 0x6a40d087990e9a 0x198c00581c30492 0x16c08c80110f3e 0x103445883f1048e) (w 0x2a2c3cb8b1503b2 0x171c1e280ff04da 0xb0440441158b46 0x1f043dc868510ae)) (q (w 0xfc418f820f0086 0x103454587971162 0x10e23983c50b8e 0x45402187211049) (w 0x24c06380ab0062 0x2c0e181a90a12 0x11cc008879f0cc6 0x16c08c801307b2))) (q (q (w 0x1e5c45883f1048e 0x1d340ec8b150b8e 0x3fc1368a8b0f32 0x10e20685a3078a) (w 0x1f9a07fca4710e5 0x8d208ac0f51796 0x1a4410e8a7d11b2 0xf7c08bc3c5145a)) (q (w 0x11d423d8aeb1562 0x45208cc321078a 0x13940a880830156 0xf741ec830d067e) (w 0x1e7c33785a30232 0x1e643a6879d0eea 0x171c20683f10046 0x2a2c3cb88b1162a)))) (q (q (q (w 0xcf422b83c504ea 0xf542f583ed09b6 0x2f145b141158ca2 0x1eac39a41198cb6) (w 0x1c1c15882850ce2 0x8dc38f871d0332 0xc10e8313046a 0x7ac1c841219162)) (q (w 0x277411b81c30436 0x2f1408c819b052a 0xf5c32b81210cb6 0x1e7c33786630b46) (w 0x8c3cc874d1296 0x2a2c3cb88b107e2 0x2c541e285c7081a 0x11ec23a811504ea))) (q (q (w 0x70409a81b48233 0x198c10d822d020e 0xa3414481428243 0x1abc09086710e76) (w 0x19843518a1509c6 0x48603c865f0d8e 0x17f43048a1f1341 0x1cd409082190ce2)) (q (w 0xc7c13a88a90726 0x8c03c866708e6 0x4862e388b107e2 0x86c116892b03e1) (w 0x4d632f86c70cc2 0xa3414484e30285 0x285409a86710e76 0x4d603c86670e6a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(13,56830784658962734433836142835762536455),(21,50779349004302458756079641),(24,6198651001501764984857),(32,96768365895825),(33,415984427043286279477340577833),(43,47521807583999111658370392702410997777),(44,17114652841),(45,3407744426338527382975780057587732),(47,7600914342913118437519),(52,70116664155208779348317866735029822718467483740132283373754393387428944592900),(58,7121298984351749496969),(64,129660319644891343849947155),(79,14295670937),(86,693273021504043187489376247827),(87,693273020434127527614192189459),(89,8052809885671217201499496006279193),(102,3456776133339891872641972057149234950594150404),(104,84122773667870),(111,1139516821348810909),(112,1013430875927601305),(127,1148538864144449600),(128,23576857594774246954082331),(130,10404369016175280226331),(135,6442917929),(137,59849060059344948137820184),(138,171522419611200019998480437349957608218648),(139,169913813094561067826129649514296008635329856005087407758953840646),(140,11510708204897116900794705887127797434386517139480),(144,3613242521133597548675664495574119661782684671849102516567372903540461339895755213465670194995204),(152,12839492374438441771036),(154,231281534546625590237823905190992256553515272748065091883579659890348650679404486971665777990914854141956),(160,3136320334185749331972),(162,47525620721578901624694724067850338318),(164,57429843203460139597349006),(173,14865844342373469631526674712314492913824261934629028945248260),(176,29319587378422851043532808),(177,67707963335075671623598132),(186,725165861937872926),(207,1022574140041488761575633805362),(213,31131979875570177766735876),(220,3457034753256759033989256753841620892648874025),(233,110513871986824),(235,8264807945942893854772),(236,415986241059241028724246356009),(237,37479061866046405432672284),(242,27038940069580326979078660048261544201340403630084),(244,27038940027382987291307516608172175045702564495364),(247,37729516226938160112699869512237001485595288158214),(251,28232609299444647367362935635715068992175449876103792022245775600710663046634103579955356539461713924),(252,9961593115210722435078),(254,27038940047802421913341586416839963956795477737478),(255,130870278536229392593764366),(257,1819489987478298665),(264,2361444477154332344336),(274,14905230450026009223186),(280,11363464596172608667668),(284,136905774579798),(287,77078356066327389586833432),(293,5172571588446895590350834557501456),(294,11437260579666835849238),(298,6715326459403781218327),(299,51177630745803016331848049084952788996),(301,1108003718585311385),(307,15099961385),(316,9335065929974743187604),(317,92367097438265),(327,124826092160020613624643610),(329,4505289588553670359311806661542366688869425188),(330,93091752605228492617228293),(333,114852565071885135562367005),(341,6287839149721705668258651084988425),(356,631415916711695999322101612560),(360,6268716995999047309905938436949042010958492950576633687502410496674956531426864046086),(362,869298094457749663),(363,28110661603829374198628358),(364,15053110685878018850877),(365,11732696719620923899934),(366,96114251792847536963043358),(367,869299739899117598),(368,12885926009),(385,106115020071065),(394,1139528917520589001),(396,120960709206217),(424,1013420430366113945),(426,56494542798276087805665015453133619204),(427,8302007721203017785480),(428,972891882211803272),(432,224306412503116),(445,128452353245149422426816524),(456,1814552550646313900074974005904629177447382508899510845446),(461,1013430876934627488),(484,1866199586675050582155596822396948),(485,17531416866987303042596868),(493,12544200349672429617172),(496,1148524019664019609),(505,12617996333166656798742),(508,139104060407996),(511,999917878962077846),(514,1013428127551529110),(536,118211795869897),(557,140204712976606),(561,31058292597390966682790463661154305791368447967236),(563,102762974739760578751537172),(565,1270082716897075218),(566,126035018123768025208995866),(590,140204712829133),(592,139101979811997),(599,1144031963700273247),(620,140201625632927),(623,89464347826474012186419205),(629,68010268698602296885641361),(634,26106183779),(644,89464347826477860678443013),(664,16712106215),(677,136903694819497),(682,1139548161054449757),(686,38387490413869084560539692),(687,3456776136164562210913729242144156536277090308),(688,6198790622437203173461),(701,84931429423264009921380372),(702,93091752668284384958513172),(704,16980345020),(712,126035018231867610875183154),(748,42041865961419791052419105605586976916),(755,1148538861862748190),(762,136905573982361),(763,136904768684247),(764,16712007896),(765,869283249036984350),(770,37726427271556591028104045687359086459100659359750),(780,8302030215556687446044),(785,1139544860975988925),(787,16980590780),(789,762606126184779814531544555545),(790,11363577188362450542617),(797,140204511650014),(800,140203706269886),(801,16040198287),(802,631423777755100336306609701014),(813,2804229396311381688324),(814,213856219611140),(815,216055242866692),(816,218254266122244),(817,3547433),(818,213858904293420),(819,222652312633348),(820,3318039),(821,224851335888900),(822,1785067471473744751977227037753366),(823,3547445),(824,124826092412252981700476978),(827,990890882524741684),(832,3300651863962746538902743577730923873322549254),(833,3547409),(836,3219733),(838,3318037),(840,1825632291587963895034968969199622),(842,3320765255823988736044),(845,3514649),(846,3547417),(847,3186971),(848,3219739),(851,3318043),(852,3350811),(853,3547421),(854,3514655),(855,3547423),(859,3350817),(861,3219749),(862,3252517),(863,3285285),(865,3350821),(866,3186983),(868,3252519),(869,3285287),(871,15053110685878018875453),(872,3547447),(873,128452353101016640017170444),(874,14646976032994075500562),(875,217707194990636),(876,14757656497436332810258),(877,222105241501740),(878,224854020571180),(879,213861052039244),(880,216060075294796),(881,220458121805900),(882,3542180230654153293840),(883,222657145061452),(884,26643054691),(885,27381252195),(887,2531609),(890,3383607),(893,217709342736460),(894,26374619235),(897,68009493660596985775947921),(899,3350845),(900,12953493532),(902,38083524784862568542208030),(903,3350847),(904,1148538315999994054),(905,3547457),(906,3187015),(908,3252549),(909,2515256503451196037407840697286660),(910,3318085),(914,3252551),(915,3285319),(916,3318087),(920,3481929),(921,3514697),(922,27112816739),(923,14757962780698666025018),(924,16980541672),(925,15053110685878018850874),(926,14905536733288342437946),(927,3285329),(928,3318111),(929,1148557008100057247),(931,93694961046367352297766943),(934,3416405),(936,19275591001400993670928681107156402196),(938,2576153250166027710283027342082068),(941,19275672138467955724196192034754838548),(943,127006882062505),(945,1482900),(951,93696437038111870624899103),(952,2454463747326441678224943078383636),(955,20106967018098211150486551671079346205),(956,819754096348635193),(957,8486403092793753395252),(958,1824010081726464031),(959,139654889152577),(960,12618117933655130808342),(961,3383655),(962,3481959),(965,1013431976714764495),(967,8302034753247350628505),(968,1121531562716471449),(969,2454463747326441790823180771172377),(970,16711868629),(976,1148557009710989502),(977,421969743184143232871694099815231563808772),(978,7121262956098378498064),(979,93696104730989123407626259),(980,1013431976446206112),(982,3416445),(983,118210453495967),(984,1139531664218636342),(985,42041297944983146774710752836545871888),(988,544739561115724545497841729552),(989,631425590479436173187913859088),(1010,8523409190730717511876),(1036,9150310206077084893214),(1057,1035937876733272169),(1065,139654620700759),(1074,631417430230185315579684175888),(1080,1148557007965921461),(1087,9150485846462082768921),(1092,1117009261793714201),(1096,9372081014208897974367),(1099,36573474423088291454156820),(1108,103366958043227526810714191),(1109,103367511432038939215175702),(1110,1098984424098472089),(1111,9408812373322977894598),(1112,3383639),(1113,103669226351078687398985736),(1114,1785005566613209172068741805162504),(1115,314463369482712331315556114457),(1116,421971237652915203154838600619451693973508),(1117,693272719272588296476533399572),(1118,9408965508355497394334),(1119,140203706269907),(1120,139105000128732),(1121,16980336853),(1122,19608019702233996569353263451172159508),(1123,84931392682915844300881942),(1124,12617996333166656643094),(1125,93694961032856553415680031),(1126,1148554810553467081),(1127,9408839395470833500310),(1128,762606125262424593148619759641),(1129,130304208502836),(1130,9297884160865784561694),(1131,8302007698110253547656),(1132,1022574140041488761575499587634),(1133,977347096280104984),(1134,138551351042169),(1135,103669742931986839857840166),(1136,93998262389909286474366996),(1137,140200014766230),(1138,11363739315200122454036),(1139,1108013067185873097),(1140,7084117225690567483415),(1141,139104933036248),(1142,9187491976835109216406),(1143,8006751703237483102272),(1144,9371923354684687646792),(1145,1148557009576886460),(1146,16711876809),(1147,140204444647656),(1149,1013430875927609497),(1150,8006589573650897764380),(1151,136905574064343),(1152,136903694672053),(1153,106115624304809),(1154,1139548159443738805),(1155,3088693),(1156,9003024538847128756372),(1157,140200484724886),(1158,9408852893621573304462),(1159,17114832989),(1160,140200014766233),(1161,6198831174628346757150),(1162,3416373),(1163,1013430876733325513),(1164,1139544858291314836),(1165,6641553030194527731764),(1166,725165861937872960),(1167,3088725),(1168,767558489734897463723628347399),(1169,9335065933273479381197),(1170,17114259606),(1171,1623493642813708484612),(1172,140204444647640),(1173,1783457341564592145),(1174,8302007725051375820960),(1175,1148524020133863584),(1176,14429905046),(1177,14429634614),(1178,139100368904340),(1180,118211795820692),(1181,15571001545),(1182,1148557009711120606),(1183,900803498021822473),(1184,3320765255821304053764),(1185,7379400237759766667285),(1186,93696104730989123407880230),(1187,3320765255824928448516),(1188,1139545962031309010),(1189,102762273731957281459183645),(1190,136905574121703),(1191,139104933036264),(1192,103366625961301253502320695),(1193,841837009926003066741935742996),(1194,16711868585),(1195,136904768676053),(1196,130869466852459754039705608),(1197,810733700538114069),(1198,869299194304913565),(1199,93090424309049696622772249),(1200,1148557008704356535),(1201,93694961046367352297668639),(1202,720660063086346249),(1203,8301940149613870915732),(1204,103368729025234195102449734),(1205,16376463565),(1206,68010194893611054185111712),(1207,16711950537),(1208,2089209),(1209,2039991),(1210,9408979012007084171447),(1211,1022571721747150195846537592854),(1212,106115624075409),(1213,12885942393),(1214,1540277),(1215,136905708282069),(1216,1022661787384861841762177138738),(1217,9408965512753745215647),(1218,59489889687644719326815724926044258311),(1219,16711876823),(1220,136905708282057),(1221,2040024),(1222,16711950489),(1223,16712015944),(1224,8302025743848334500000),(1225,9335065929974206242976),(1226,8302007728900270194847),(1227,14429905049),(1228,1013428677844263072),(1229,2040039),(1230,12655011427300108050488),(1231,13909268418326325411862),(1233,140204242903223),(1234,17114341559),(1235,113945538557683450266664980),(1236,16980443332),(1238,130857387614406),(1239,140203706351847),(1240,15503909062),(1241,812120101089506725772176728081),(1242,106113610014781),(1244,9408852906269715611798),(1245,140200686051478),(1246,9335047906772287815708),(1247,102763306898245296610058260),(1248,16912474233),(1249,102763306749625409194074141),(1250,846786653983331405525146026057),(1251,15100747896),(1252,106115154305174),(1253,9297978755151536250903),(1254,17114800344),(1255,9335178535359932498117),(1256,16711950551),(1257,16980476100),(1258,71952842199210164903807937833893027878),(1259,11437233557518913232918),(1260,1139544859096817812),(1261,66498041337265356341739616),(1263,139101174407316),(1264,113944505377854945593819144),(1265,20106967047813607907177487843408920584),(1266,93698798207825464135139366),(1267,21761550277852453192908804),(1268,139104597057717),(1269,16980123829),(1270,140203236507838),(1271,140203236450505),(1272,703169589535524665697258078220),(1273,147287522780573062713559578614957088581832923398757462334450499590),(1274,2072645),(1275,9408979015306088816799),(1276,113945095817806883876028424),(1277,106115557138556),(1278,138551350992993),(1279,767558489734897463723427094553),(1280,1148557009711014095),(1281,67797524091526755435472179186492833796),(1282,2941239),(1283,9076798001593969074199),(1284,134153372082204),(1285,9335160520959879397580),(1286,7895918079571503816727),(1287,140203303690438),(1288,7859218291844841676948),(1289,36573474445607390108893204),(1290,16321605477540953080250372),(1291,16711852233),(1292,8302034751047723458720),(1293,67102983767833649421140112),(1294,9187451443338951557268),(1295,16980590812),(1296,16980345051),(1297,136904768757913),(1298,127557309145264),(1299,140204444491929),(1300,972894631594852500),(1301,7121127828872801714200),(1302,3652860698394811244615),(1303,16577790148),(1304,1148557008100114615),(1305,76469022671113328718708756),(1306,9076798003793396162710),(1307,1139540463198052540),(1308,1013431976379097248),(1309,103366404595866019574505497),(1310,113945612182512014228504598),(1311,1121531563521679513),(1312,693273020434118520415205924886),(1313,309054070091592628278474998031865328006114039059152900),(1314,1013431976714305681),(1315,17114833116),(1316,140202833731774),(1317,628918880136012480395273043992),(1318,93090424349583742737989661),(1319,1139540462862344349),(1320,139102986444957),(1321,1148524019194257561),(1322,7969862721992052097172),(1323,7969898756286629200020),(1324,9335178535359059861661),(1325,9335043399327993479196),(1326,14865844342373469631533481688962044535273465719105768438939652),(1327,13490462889),(1329,136905708437720),(1330,16711876777),(1331,9187491964736656031892),(1332,1121518367436087446),(1333,767558489956258394258014412822),(1334,93696437024583479422345241),(1335,6235715653377287422097),(1336,140202632405182),(1337,16711868569),(1338,8302034753246813757597),(1339,2040023),(1340,841834288809837219203219103769),(1341,762608847411554062319732629524),(1342,37726416129351101464096206409526691319284331135026),(1343,93091568025198314727579668),(1344,1148541614467653792),(1345,106115020071060),(1346,9408852908468268695711),(1348,16376045589),(1349,13872496536164938457144),(1350,84628017489329076144701465),(1351,1139544861982818515),(1352,1121531563521802409),(1353,1022576860456714378504642904114),(1355,16711868617),(1356,3300910478727759944180449990833265700547887110),(1357,421971237652915203154949267573095069171716),(1358,1148545462221480112),(1359,616563660990074482535658275016),(1360,990910679573217476),(1361,9335065929974743187652),(1362,7969898756287098986646),(1363,8301940149613870915734),(1364,2072825),(1365,933435202624956471990024454166),(1366,1071984270166835400),(1367,1139514621720789020),(1368,1842018980395655174),(1369,113643491687322916674248729),(1370,56830784658964547859598668365763633174),(1371,3434472667045966905913366409249229508194787334),(1372,3456776133505964242476671934652583634553421828),(1373,933433389199311043900706537479),(1374,20106967047813607907177487843408920596),(1375,139104932520105),(1376,693273020434064477219409002513),(1377,1148557008301646014),(1378,869299194304913561),(1379,9334921800490868269209),(1380,139104999710901),(1381,136903627546777),(1382,1071984270166859976),(1383,16711852185),(1384,136904768659609),(1385,113643491678315717419524149),(1386,7626485628130126933109549048455221),(1387,136904298537113),(1388,140204444647593),(1389,1121530463204130870),(1390,5030592243528567645568295047970964),(1391,65289410611503914898604180),(1392,8302025743848468652185),(1393,1032480380512733986576573022258),(1395,1013431976445870225),(1396,1148555360644874430),(1397,1837521980522930254),(1398,139104933036201),(1399,139101979844796),(1400,614086269754247217548077826200),(1401,16711549097),(1403,693282995252875096854754394120),(1404,1148557009576673463),(1405,9408974485313551302686),(1406,9297726534876007743512),(1407,118479379334138030998536222),(1408,38084705520614419095715870),(1409,103366958002694580072947734),(1410,9408839397120100843670),(1411,16980189380),(1412,3791296844209257404693797833607582357229977604),(1413,93696104843579114092019731),(1414,15717068780756244143063044),(1415,56831149707673279064043743775665086472),(1416,1315079681783144452),(1418,36573843389496063554945046),(1419,26296165952668867930267652),(1420,1139534415213011140),(1421,9408965512753745240223),(1422,30830486416546749686530052),(1423,38386900045993434027507756),(1424,14905428604010761609222),(1426,16711606441),(1427,1139547611433017559),(1428,6288178384889771512600837054963736),(1429,70125113921483229197443096),(1430,103367843595028905834700873),(1431,8302025743298779947161),(1432,3813890259493122497546893155188301107986350100),(1433,29924124151777002802028565),(1435,1783478785128718412),(1436,222854899623056136557652131844),(1438,15503646870),(1439,11437373172956055117849),(1440,16510730471),(1441,30830929165428868883472390),(1442,16980344958),(1443,767558491468922935149192454185),(1444,767553956484439344097144332313),(1445,693273020434019437374643249160),(1446,693273021504043199033845661704),(1447,113944505377851097101795336),(1448,732897077100375133605813624840),(1449,8302025743848535761041),(1450,1148555359906750654),(1451,1482773),(1452,15100870713),(1453,134152566505533),(1454,140204713124072),(1455,15839592661),(1456,9334903781686459678748),(1458,7969952812676565639318),(1459,102763306875729497698246724),(1460,812120101089506725772176728089),(1461,1842011282874712068),(1462,66498447197151379519078544),(1463,1139540463197888669),(1464,8302007721203017785497),(1465,1071986468787191953),(1467,812120101089506725772310945809),(1468,108203214755541699262930991),(1469,7933005268139679883414),(1470,16980476136),(1471,54172044679000361373051270024059551785),(1473,1148557008301383839),(1474,846786653688156478197937594390),(1476,67963718160773255231715762716331360260),(1477,9408663722095653666844),(1478,1013430875927584921),(1480,37480242601799905253621788),(1481,34438015136444261848777492277882973522422371876868),(1483,8302025743848535761049),(1484,140200014692416),(1485,120897230973367289347948574),(1486,869283249305419806),(1487,66498004443749719185293340),(1488,9334935276099673325596),(1489,1783494178157273166),(1490,76471642207855933670211614),(1491,347129224891318437822586911966845859987606),(1492,49187399129987718734583325122975825926),(1493,866595810896173613225878339614),(1494,20106520782804614052924771046545997828),(1496,732891937947944985687117332487),(1497,1000343805319901705229530447876),(1498,76170628562375295932268616),(1500,9371761210254561116188),(1501,66498041341771702936240182),(1502,28110846084807848009711620),(1503,6004316231097974687095264643186692),(1504,3300910509964962717885223335778096046315454468),(1506,2804224892711754342406),(1507,1148538861460095000),(1508,140204712927389),(1509,2072772),(1511,54406311020664021645164574),(1512,9334917291941558747164),(1513,402911604467387253274186130402537090629636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1885779,get4 s1885779 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1885779 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cec36782890371 0x1cd409a82190ce2 0x2bac45483930242 0x1e404b8ab10cce) (w 0x168c23a811907be 0x19bc35786630da2 0x1e643a6894b0f3e 0x1e5c45883f10046)) (q (w 0xf142e3840d1516 0x46608a8275162a 0x1fda090cb0710d5 0x4d65838627056e) (w 0x183409a41438242 0x4d45838882826b 0xc344a588330242 0x1d341ec81150cae))) (q (q (w 0x10342d183c50f32 0x10c08c82751516 0x10c328803103b2 0x241407f8874822b) (w 0xb7c06f40ff8cee 0x37e515818515fa 0x208208cc9df10ad 0x46409ac60d1592)) (q (w 0x6d63b188548233 0x194408cc8250232 0x45402d80830cae 0x2dda021c04303b2) (w 0x13bc3e58881074e 0x45a02dca4511f6 0x45e4408115864e 0x6e62398a471065)))) (q (q (q (w 0x1e643a683c507ba 0x168c20682751516 0x7645e588a483b3 0xf142d183df061a) (w 0x2a2c3cc874d081a 0xc9c34841d984ea 0x27d41ec41f1861e 0xa1e1e2890f048f)) (q (w 0xd841fb80c51561 0x2241e2830f03e2 0xb0622887a8851b 0xa3625b84b30519) (w 0x13bc3e583a71365 0xa341ec8473148a 0xb0444089111036 0x200425283c5030e))) (q (q (w 0x195c44c42f7812a 0xa1c3f3886705ee 0x1d3420685c70b46 0x1ccc3cb88b10f32) (w 0x76413a8a8b0f3a 0x76641a80310086 0x205219fc49b1719 0x1faa1c9c8610e86)) (q (w 0x745d8445d82fe 0x2ac406283f708eb 0xf1425b84b306c2 0x202c4b0881688f7) (w 0x8400c81c289c7 0x21ea23ac47507ee 0x5e457844e5960e 0x76632781d88c13))))) (q (q (q (q (w 0x64c160811700b5 0x2f2c43987e71132 0x2bec4334117861a 0x2f2c57e460b8fce) (w 0xc341b88117095a 0xf741ef846708e6 0x2d8208bc4a5078a 0x15443d088f30bc6)) (q (w 0x2e9416f88350b6a 0x189c1468ba08c4f 0x189e1868095094a 0x1f9c43382f71131) (w 0x189e31388a505ef 0xf642398a4705ed 0xbde41a83c50c4e 0x182a123c473048d))) (q (q (w 0x20d417b84ad050e 0x53a08bc8b1022e 0x33c1e083b500be 0x235440d84ef05c6) (w 0x21cc3f388671132 0xf7c239830d1796 0x29443f5405f87ba 0x33c52d4287901a)) (q (w 0xbde2c08b61104a 0x182e4368a510ff9 0xbdc3ec85d90f9d 0xf5412382870c16) (w 0x25404183c507da 0xa1e06789c8848f 0x21cc3f388671036 0x12e402f824705ef)))) (q (q (q (w 0x12941e281170956 0x171c2d185eb03b2 0x19bc0218031081a 0x1e5c3cc874d0f3e) (w 0x9d4545879d0e66 0x45e1c9889a80bf 0x7662f182e50f41 0xd1a123c49b09d9)) (q (w 0x8743354393805e 0x12dc50a83f68bb3 0xfdc060865c8c17 0xdc4243871b0ec2) (w 0x196606080808c4f 0x19c41ca85150e69 0x1cdc0f783610342 0xd543358a9b1572))) (q (q (w 0x44432c80070cce 0x1e0c368879d052e 0x2aec2e38797052a 0xdc410c823508ce) (w 0x10342d183dd07be 0x6643cc874d078a 0x2a2c3cf866f11ca 0x3041fb41ef84ea)) (q (w 0x2cdc4a38661022a 0x7bc31384a90956 0xf741ef846706e2 0xa5445887990e9a) (w 0x171c3cb879f0cde 0x2a2c10c8abb0b46 0x45613a83c5081a 0x118c15f82ab068d)))))) (q (q (q (q (q (w 0x12f439d838f071a 0x19c432784690ee6 0xa4c0cc855f0dd6 0x1d3433186d10e8e) (w 0x1e5c3ce87330f32 0x2ac404a85a30b8e 0x45404486610cce 0xf1420682191576)) (q (w 0x2a2c3cf866f052a 0x6a458e41ef84ea 0xfdc14bc2530527 0xf1406384b7051a) (w 0x158a155c0890432 0x6a45a3851503f6 0x19c4599873506ab 0xd7c1ae84691406))) (q (q (w 0x1e341e282190f06 0x19c4144873a8abf 0x1e0c4a285150dd6 0xb6433842898432) (w 0x6a40dd86eb0466 0xe5423183470512 0x86425e838f071a 0x2542af82898ee6)) (q (w 0xaac04486671562 0xa3a16cc8b1078a 0x8bc45c82cd0c0e 0x1452147c2190332) (w 0x118e0d48b470c6e 0xac40ea805d14b9 0x118c3758671050a 0xdb4147823300bb)))) (q (q (q (w 0x12d40818361061e 0x5b416c82d10962 0x8643c188b10556 0x1ac45588095078a) (w 0x1c352865d0dfe 0x756044865f0cfa 0xfdc12981f70525 0x22c41e28289018e)) (q (w 0x198455880950432 0x18d44c041f78112 0xa1612982510352 0xa141f7834300b9) (w 0x5b4081828f0466 0x4c41b781f70972 0x7541ec8461090e 0x1a0c33186d103de))) (q (q (w 0x1ccc3c187990e9a 0x168c2e387970f3a 0x1ac45588769012a 0x1c352865d0dfe) (w 0x454044865f0cfa 0x1e7c33782950086 0x103454582191576 0xc402f8275078a)) (q (w 0x40e1f7829680bb 0x2274173856516a9 0x50c45288731396 0x91437586710bfa) (w 0x40c1fb83550432 0xf64186830f0cae 0x12a42558b3715d6 0x2ac4330878d00ba))))) (q (q (q (q (w 0x10c08a80950112 0x22c43cc874d0da2 0x1e7c33782950f06 0x2aec2d185c70f2e) (w 0xf142068a8b0432 0xd8202ec05f04ea 0x196c33586910c16 0x10341e285c7043a)) (q (w 0x12f42ae851480bf 0x1ba43b580bf034a 0x1bec37086950cd6 0x6ec1a3410386c2) (w 0x1c7c37583130a2a 0x1e7439987970f06 0x6fc0dd81fe822b 0x13d40d285148287))) (q (q (w 0x50c1a383130e2e 0x45438786dd05b6 0xe5c1ca84b5096e 0x19c41fb8103071a) (w 0x66414c861b1486 0x171c02f8237046a 0x270c3ce87330f06 0xf74240865308fa)) (q (w 0x22c43a683df08ce 0x1e7c33787990f2e 0xf1420682751516 0x8141d6405f8b46) (w 0x1d140d18347038a 0x1b8434a8327005e 0x26ec4364143928e 0xb2448e886510c2)))) (q (q (q (w 0x1c6449587b9106a 0x841a381c50626 0x12dc1fb80ab0032 0x50c1c7838d096a) (w 0x9d423a81990436 0x1c7439a41a38b8e 0x841a385150626 0xfdc1c683950032)) (q (w 0x186c52181430ce2 0x6640d182350532 0x1e0c2e3805f08ea 0x11cc4e1879d0e66) (w 0xf74240865308fa 0x22c43a683df08ce 0x198c33787990f2e 0x103413a8a8b0f3e))) (q (q (w 0x27ca02fc5a3078a 0x86c15381eb0722 0x8c40e181c70b1a 0x40cd800d046e) (w 0xf7c233848100be 0x198c2e385a307ba 0x1e5c3c1879f0cde 0x2a2c3cc874d081a)) (q (w 0xfda02fc3c504ea 0x11ec32d8a151532 0x16241eb862106e6 0x11d432f86c70456) (w 0x22404b83c5045a 0x2e8c50a8b848287 0xf1423a866108f6 0x68e2408089012e))))))) (q (q (q (q (q (q (w 0x168c116814307b2 0x1eb43cf86630b8e 0x1d3420687971162 0xf1413a8a8b0f32) (w 0x11a4338414380be 0x28541fb81f11666 0x22404b88b1051a 0xb9441141d5878a)) (q (w 0x6ac28885590c82 0x171c18f8b1d0226 0x7be48e82c083d7 0x1f643fa886d10d6) (w 0x177c2b28b4083ef 0x6ac116c82f0457 0x178c172863e8357 0x216c3d282c08513))) (q (q (w 0x24ac14487d710c2 0x4dc0fb81ab02b6 0x20d40f583f7025a 0x18842fe85870c06) (w 0x12942e38199045e 0x1ca09bc66104ea 0xfc1fb81f5025a 0x7a45d4832f0382)) (q (w 0xa6415386db03ca 0x171c25e81370466 0x1974339866704ea 0xdd4328865f0d8e) (w 0xd6c1ae836d06e6 0x191c32981d50626 0x2ac438f872b0ee6 0x1e7c341866f0cc6)))) (q (q (q (w 0x270c3c188b10f5a 0x25c3cc874d081a 0x2a2c3cb81430112 0x168c2e383c504ea) (w 0xfe02f83d7061a 0x165431f82df1049 0x153441a85010b26 0x168c25984690c42)) (q (w 0xa3457f4073894a 0x4b604b89470dc2 0xa2431f85df10c5 0x19c42fe81f705be) (w 0xc4c525871709ea 0x6401083470a2a 0xe5425b83f70156 0x1294096838f071a))) (q (q (w 0x22c404b80830f06 0x7bc42d412d878a 0xa243eb87f310c2 0x18842fe883503ee) (w 0x1cc096830f06e6 0x1e7439987ad094a 0xc343cc874d1386 0x11d411786530c8e)) (q (w 0x10343cf86631162 0x1e5c0a183d7007e 0x168c2e383c51516 0x10c13a805d00be) (w 0xfe02e86510062 0x12dc039c0cb07ed 0x1c1b08693071e 0x22404b83c51562))))) (q (q (q (q (w 0xc9c0178344825b 0x7b40b9813c826f 0x180c34a8107040a 0x7c0e286e90ce2) (w 0xfdc00e8025065a 0x1adc35488b1018a 0x1b843b58bab06c2 0x1abc331840d1746)) (q (w 0xf1454587970f3e 0x118423e85a30b8e 0x92c44a401f8902 0x5b42b2806f0fc6) (w 0x19ec35a864100a6 0x19c40fb86e905be 0x292c28a84730c2e 0xfdc05580190042))) (q (q (w 0xe5c1ca84b5096e 0x194c00f838f071a 0x68c0cc812d026e 0xf6423e84610902) (w 0x25c0448143007e 0x171c2d1805f0106 0x198c02184a50062 0x1e0c458879f0d06)) (q (w 0x270c3ce87330f2e 0x1e643a6840d00ba 0x7e1e282751516 0xe341ca866b0229) (w 0x19c41fb81030182 0x66414c861b1486 0x119c11a847d0902 0x22c41ee83df11ca)))) (q (q (q (w 0x1e643a689c30f06 0x1e5c3cf866f052a 0x86455d85a30b8e 0x9d41e2840d1516) (w 0x17e0d48514807f 0x6844a281ed02b5 0x8640cc80531572 0x8ca029c65d0cf2)) (q (w 0x19c430180530c36 0x194c0b6805f0dd6 0xe5c1ca84b70686 0x12045d1838f071a) (w 0x198c368847d07ae 0x1e7439987830d06 0x1e5c3cc874d1386 0x198455885a30b8e))) (q (q (w 0xfc044865d0d62 0xf1420682191576 0x2a2c3cf866f052a 0x1b442af405384ea) (w 0xa5404486670e9a 0x2ac4323879f0cde 0x8642068abb007e 0x168c2e383c50f2e)) (q (w 0x1be13a8a8b0f32 0x40e3b986510979 0x20d431f85df105d 0x6ec55c81ff057a) (w 0x171c1198199037e 0x19bc3688275094a 0x41e1ca83970432 0x6844a281ed0381)))))) (q (q (q (q (q (w 0x41c11782a70db6 0x1bac33885fd0c06 0xe54189834700be 0x40c1ad838f071a) (w 0x14c1ec82ab00de 0x2ac4333871f0c8e 0x10c018803f0112 0x1e0c45886630da2)) (q (w 0x1d3402e879d0e66 0x1e7c33782950f32 0x2aec2d185c70f2e 0xf142068a8b0432) (w 0x2f0200fc01f04ea 0xfe1fb8b030682 0x14e189866b00fa 0x20d44d28bbb1091))) (q (q (w 0xd443bd405d904a 0x1be18f89db109e 0x1bc081caf10fc1 0xfb42f5831f0226) (w 0x2ea428181c70402 0x12e403986e70d9a 0x46c0a882f900ba 0x22c425285c7090e)) (q (w 0x1d9c370868f08e6 0xa0c26e81c70dc6 0x3400782250516 0x14c00180150622) (w 0xd8436086cd0e2e 0x171c1ea86e70dbe 0x1e7c35586631162 0xf7c1b8830d08ce)))) (q (q (q (w 0x2a2c3cc874d07ba 0x14e1e2840d0b46 0x5400686cb1751 0x1f40658a150d26) (w 0xe5425b83f70a1e 0x16342e38053071e 0x1e7c33187831162 0x2a2c3cc874d07be)) (q (w 0x14e2d1840d078a 0xe4a037c6c11765 0x1b9c189838f071a 0x423a806f0e3a) (w 0x119c1b88053000a 0x1d3439983dd07be 0x1e7c3cc879d0cc6 0xf142e385a31516))) (q (q (w 0x10a029c8b1081a 0x99c416807d89ba 0x20d451887f28197 0xa2c1ba811c820f) (w 0x19ac333822506c2 0x1b9c38282ac822b 0x47408f837503ce 0x41c08a822300fe)) (q (w 0x2bf441280df05be 0x12b425584a709c2 0xf743a986ab105a 0x10341e285a30196) (w 0x7c02184a50062 0x47a08ac27b04ce 0x1ef209ec28b0506 0x63c0be86df009a))))) (q (q (q (q (w 0xa4415683050dfe 0x1fc08e811f03ce 0xb7c083813d0796 0x2bf44128a2b01be) (w 0x12ac25384dd09c2 0x1d4c355882d095a 0xf142d1811507be 0x10c2528031081a)) (q (w 0x13613d8267003e 0x1b9c084804f0239 0x41c09e82250d4e 0x2bf441280df05be) (w 0x12b425584a709c2 0xf743a9882d0d56 0x168c02680030196 0x1294018840d078a))) (q (q (w 0x9ec133801f0086 0x12dc08b8898809b 0x13e25284a9096a 0x47408f81e70559) (w 0x1b5435387010212 0xb7c083813d044a 0x1384355882501be 0x1f457e83dd0ea6)) (q (w 0x43c25684ab094e 0x9ec027804d000a 0xf142d1805304ce 0x10c2528031081a) (w 0x32c545404d803e 0x1343a5879707ba 0x13620683c50b46 0x13e07e80bf0101)))) (q (q (q (w 0x824101810113e1 0x2ea40e181c7034a 0x19ac00a800d001e 0x1dac25e8157009e) (w 0x1b841b08b910d9a 0x2bf2029c3710dce 0x11cc02984b7168a 0x198c3ce80310c9e)) (q (w 0x119c026879f0d56 0x1d341ee83df0086 0x10342d18a8b0f32 0x1c74360404d878a) (w 0x841a38bbf0626 0xe3c1c683f70032 0x841fb40538002 0x1b04193802f177e))) (q (q (w 0x402986e7128e 0x12e451982f680fb 0x1f4026847300ba 0xf7c23383dd06e2) (w 0x1e7439987990e9a 0x198c3cb88b10b46 0x10c00f8a8b0f3e 0x171c1e2840d0062)) (q (w 0x13741ee404d821e 0x2a2c3cc874d00bb 0x10341e285a300ff 0x12bc4dd880a8103) (w 0xad4182817d01d6 0x46451582df1042 0x2bf4040827b104a 0xfb402684ad0956)))))))) (q (q (q (q (q (q (q (w 0x13600f80430062 0x2c441fb832d16fd 0xb5c23a8137018a 0x1b0439180870126) (w 0xf1437386e11722 0x291c5dc408187ae 0x32e2398b44817f 0x12cc25b807d1281)) (q (w 0x1b04366803e81bf 0x1f44a3803f80f2 0x12dc00980df0efa 0x2c1c41340fd8966) (w 0x6d41e280fd061e 0x198c2e3830d0106 0x1ccc3cb88b10f3e 0x6d406583d90f3a))) (q (q (w 0x2a2c3cc874d0106 0x32e20685a3078a 0xf1450a81fd07ed 0x2d5c5e741018026) (w 0xfc08040cb8196 0x4c187807d0dce 0xfe0098947078a 0xb5a083c2c110b5)) (q (w 0x193c0654115810e 0x2024143884a822f 0x90208cc7d51092 0x45c08c811d8b72) (w 0x6d406584b90106 0x9ec0eb40cb8106 0x10c01880cb04ce 0x32e0268083003e)))) (q (q (q (w 0x215c42487431011 0x45e25584ad094a 0x1f6443a89111019 0xb7c563411993be) (w 0x4643eb880b10b2 0x12b404181170cae 0x12b42558afd0956 0x10c018804d0196)) (q (w 0x193c33b404d803e 0x1d342d183dd08e6 0x10341368a8b0f32 0x88402740cb878a) (w 0x17a027c73301be 0x1904428877b0ab2 0x183458d82e70bbe 0x46631a8670822f))) (q (q (w 0x8841fb8251145a 0x12d41b0866b0182 0x13c404811710ae 0x114442683110c4e) (w 0x1f4065884b0f1e 0x12942e3884f0faa 0x22c43cf86630da2 0x1e7439987970f06)) (q (w 0xf7c1b8847308ce 0xf1420685a307ba 0x9b454587990e9a 0xc44340832e8197) (w 0x1b8402787230006 0x12dc1fb807d1722 0x1e7c33185c7018e 0x1e7439987971162))))) (q (q (q (q (w 0xf741ef837108ce 0x1d341e2840d0b46 0x13e1368a8b0f32 0x154408fc52b09f1) (w 0x17c2dc8a47113e 0x4f6580838f072a 0x20920a1c0c10f4d 0x4640a1416d90e2)) (q (w 0x16e446041198442 0xcbc12483f68333 0x54188800d0386 0x1cd408c86710cd6) (w 0x68e25a88b1078a 0x19ac00a800d0385 0x17f40cc41a59616 0x1c8c0d281a90346))) (q (q (w 0x1f437386e106c2 0x4f425a88b1078a 0x198c36885c70196 0x1ccc3cb87830f3e) (w 0xc3423984670f3a 0x168c1ee83df06e2 0x1e643a683c5081a 0x32e027826d1516)) (q (w 0x1294580838f00b5 0x206c0bf879d0e66 0x5c408d405b9132 0x3c0e381df0416) (w 0x19ac58f8015001a 0x464303846b0c9e 0x6840d487350346 0x1acc39186a5034a)))) (q (q (q (w 0x1b9c37086e306c2 0x1f402d84b51722 0xdc402780cb0fce 0xf741ef846708e6) (w 0x10341e285c70b46 0x1e7c35586630da2 0x1e5c45887990e9a 0x9b4545879d0e66)) (q (w 0x215c1158850809f 0x4c0f88b1c8197 0x5c60058348827b 0xf642398115017d) (w 0x69c0d480cb027a 0x168c16289630286 0x1e643a6879f0da2 0x22c420680c707ee))) (q (q (w 0x171c1368a8b0f2e 0xb2c53e40bf878a 0x37c4a3807b0286 0xfdc25984b70972) (w 0x32e00988b1018e 0xc3c2dc89e90225 0x208418f86d10196 0x1ccc1e280c707ee)) (q (w 0x198c3cb88b10f3a 0x10341368a8b0f3e 0x12cc05f85a30b8e 0xc3402784b9096e) (w 0x21c42418b9e8227 0x44c1ec84730102 0x168c05f8821106a 0x1e643a6879f0cc6)))))) (q (q (q (q (q (w 0x12e4027879d0e66 0x22c420684b3096e 0x171c1368a8b0f2e 0x8ac44e40bf878a) (w 0x44e13689630352 0xc34065830f1769 0x1e7c33186d10b46 0xfdc18f879d0e66)) (q (w 0x1e5c458840d018e 0xf142e3826d1516 0x2042418a088197 0x44c43980cb07b2) (w 0x1f9c44c88910b7a 0x12dc25980bf10aa 0x171c1f685a30256 0x198c368840d078a))) (q (q (w 0x22c43cc874d0f3e 0x2a2c3ce87330f2e 0x2efa040c04f04da 0x32e0d380bf803a) (w 0x3240d380bf07ed 0x208205fc6bb0cbe 0x6a41974113803e 0x1c5c06581a50e2a)) (q (w 0xd7450183130d86 0x16344f286408333 0x6a402f85130ab2 0x291c31182428347) (w 0x20d418685b90106 0x6ae187832e834f 0x6d624b848b06d1 0x115c3e4817b01e5)))) (q (q (q (w 0x13a079c7e1102a 0x10c00f804d034e 0x2ee20bdc1130062 0xe3c5238b010906) (w 0x1eca0d3c46108e6 0x2fc0498509041e 0x1e7c33184bd0ed6 0xfdc03c846108e6)) (q (w 0x1e643a683d9034e 0x22c420680810b46 0x171c1368a8b0f2e 0x220a0dfc04f078a) (w 0x1fa444d881d01c2 0x6fc1c68343148e 0x5ec1ec8473034e 0x1d3420683c50b46))) (q (q (w 0x2a2c3ce87330f32 0x7c026808104da 0x38608980310086 0x2eb2089c22b1149) (w 0xcb45818b0b0332 0xfbc089889d0352 0x10341e285c70b46 0x1d343cf86630da2)) (q (w 0x2a2c3cb88b10f32 0x14ac27f411384da 0x21542de889d02f7 0x171c08981a3034f) (w 0x1e0c3cf86d1094a 0x2041368a8b0f2e 0xc3432780e1114a 0x7c026804f0026))))) (q (q (q (q (w 0x69a089c0310086 0x44c1c7839500be 0x1e5c3c185c7061a 0x193c070826d1516) (w 0x44e021801f009a 0x1eec47d89b31101 0x11cc230805b06de 0x22940bf811307b2)) (q (w 0x3843f388991036 0x10341e285a30c9e 0x1e7439987990e9a 0x134040826d1516) (w 0xc60188043003e 0x2e6a02dc22d1069 0x2c0c58580070332 0xfbc02d81a9065a))) (q (q (w 0x1e00988b1078a 0x1c0d1845b105d 0x1e41a8783094a 0x38640481171095) (w 0x3cc07081b502d9 0xcf458780270072 0xfdc05580790cb6 0xe241ad838f00a6)) (q (w 0xfb41ea8835000e 0x1e0c45884a5078a 0x47a003c0130106 0x38642888d30b6a) (w 0x275c49581dd0421 0x32c5bf821f0d7a 0x4f40f88abb08ea 0x1b441e280bf0e46)))) (q (q (q (w 0x1e5c458879f0cc6 0x6ac37340f38026 0x1408c87350e52 0x1b443cb83c501e6) (w 0xfbc25a84b10f3e 0x1ccc0278081000e 0x198c3cc874d0f3a 0x2a2c3cb879f0da2)) (q (w 0x168c2e3840d04da 0x11cc07f41138bd6 0x20d4003860d07b2 0x171c2d185eb078a) (w 0x1e7c33186d1081a 0x1ccc3cb87990e9a 0x2041368a8b0f3a 0x1854026804f0062))) (q (q (w 0x6dc0158043003e 0x3fe1b78170800f 0x11445c88b17109a 0x1f54425878f05ae) (w 0x1e42398615109e 0x2abc2c041178192 0x32408b82d7023f 0x12942e383f700f2)) (q (w 0x1e7439987971162 0xac00f804f0062 0x10c00384b50962 0x1e643a683d908e6) (w 0x1854026826d1516 0x10342d183c5036e 0x4f610f8670822f 0x4545c880ff1619))))))) (q (q (q (q (q (q (w 0x24c08f40ff826e 0x275c0ee86d6823f 0x32c5bf821f0d7a 0x2c743918abb08ea) (w 0x171c07f811f017e 0x22c43cf86630da2 0x12c43ce87330f2e 0xf642398007096a)) (q (w 0x9b454587990e9a 0xfbc20685a3078a 0x1340278031022e 0xac021801f0c2a) (w 0x6ec36940cb836e 0xabc1978349037a 0xdbc38386dd0e52 0xb3439a837906ee))) (q (q (w 0x4645c882850342 0x21c03d8b0b0286 0x1e5c2e380cb000a 0x1ccc3cf86d10f36) (w 0x7c02780310f3a 0x1c25a84b10056 0x2a2c3cc874d07b2 0xf1430a804d04da)) (q (w 0x45c1f7840d0b46 0x50a065c1b70086 0x114442680ff0c66 0x213c3ea884b0f1e) (w 0xf141ec84730196 0x129420685c70b46 0x1e643a6879f0da2 0x9b4545879d0e66)))) (q (q (q (w 0xac00f804d009e 0x12d425886150062 0x32e0db8043000e 0xc3c2dc89d90241) (w 0xc34041811786c2 0x38400980790cd6 0xc3408983f70192 0x10342e383c50196)) (q (w 0x9b454587971162 0xac00f804d009e 0x12d425886150062 0x32e0db8043000e) (w 0x12c40418031022d 0x6941868007096a 0x1e5c4588783130a 0x6a42e386d1081a))) (q (q (w 0x10c00f804f0196 0x2a2c3cf86630056 0x6dc30a804d04da 0xc3c160884c81c3) (w 0x213c3ea891b06c2 0x198c25281a501c2 0x12c4018802b003e 0x1b440218007096a)) (q (w 0x32c0d489850f3e 0x2a2c3cb88b10f06 0x6dc30a804d04da 0x2c32070c40d0b8e) (w 0x3841ec84df022a 0x32c0d48b0b130a 0xf140278007096a 0x10c20685c70b46))))) (q (q (q (q (w 0x198c368802b003e 0x22c43cc874d0f3e 0x9b454587970f06 0x1e0db8615009a) (w 0x129c254866b022d 0xc340418043000e 0xfda065c1b70026 0xf1406580c901e6)) (q (w 0x22c400f840d0b8e 0x1341368a8b0f2e 0x1c25384a90c2a 0x2142065c1b70086) (w 0x2024425885713ee 0x3ce16e867081c3 0x1c8c39586fd0e1e 0x28b40cf8a7c8227))) (q (q (w 0x684089832f061e 0x1ec585814307ee 0x38406580050182 0x10342e385a3078a) (w 0x1e7c36884a5003e 0x9b454587971162 0x12a42568615009a 0x10c00384a70956)) (q (w 0x7ec12740cb836e 0x17c28985630b1a 0x7e40ad40e18352 0x3841f78069049a) (w 0xc3c1ba89e702ca 0x1a0c355836106da 0x129c25584a9095a 0x1e345868043000e)))) (q (q (q (w 0xf1405f867d034a 0x261432e86b9177e 0x10343cb88b10f06 0xac2e386d11616) (w 0x198c00981a9003e 0x1341368a8b0f3e 0x32e06581b70c2a 0x32c070c4dd07b1)) (q (w 0x1d3420685a3078a 0x1341368a8b0f32 0x6dc02180070c2a 0x10342d183c500ba) (w 0x9b454587990e9a 0x10c0038615009a 0x87c46c405d836e 0x1c32b805c8197))) (q (q (w 0x220429684fe800f 0x1762de830d061e 0x68403d80f30285 0x1c3c00981a50cd6) (w 0x2cdc374807d01e7 0x12ac25484ad06c2 0x2272089c8b1094e 0x7c328885500ba)) (q (w 0xf1408981b7000e 0x7c021840d0b8e 0x198c3688797036e 0x2a2c3ce87330f3e) (w 0x1944026405d8b46 0x1760db805d0227 0x6dc02e826d0225 0x1e643a680e080bb)))))) (q (q (q (q (q (w 0x1944026826d1516 0x10342d183c500ba 0x1b6202ec1b70086 0x19c404c854f0536) (w 0x77427a868d0f12 0x1ae436086c30d7e 0xfdc0108bbf038a 0x11d40028327005e)) (q (w 0x1bc338402f9162 0xc4c38b871d09ea 0x11d40028013005e 0x11a401f402f9162) (w 0x168c1e28053005e 0x10c015840d0b8e 0x198c0db804d003e 0x22c43cc87ad0f3e))) (q (q (w 0x2a2c3ce87330f2e 0xd045e9402f87ae 0x1e403d83f70ce2 0x171c2d183c50202) (w 0x6dc00f802b081a 0x1e5c458879f0cc6 0x19c2029c0131516 0xc4c03d871709ea)) (q (w 0xfc23480531612 0x10342e385a3078a 0x134015801f0086 0x1d343cf8663036e) (w 0x1ccc3cb88b10f32 0xbc0098a8b0f3a 0x14e03c8a14807f 0x10c017803f170a)))) (q (q (q (w 0x2a2c3cb80131162 0x171c20681b70056 0x645df402f878a 0x2dfc00cc3f70042) (w 0xfda01fc4751622 0x1c9c01f8053065e 0x12f43b5876d0d76 0xd6c1ae830f0c8e)) (q (w 0x10342e383c5005e 0x13400f80430056 0x22c43cf8663036e 0xbe0098a8b0f2e) (w 0xbc037c4b900b5 0x6dc02e810f0086 0x1afc1c78018805f 0x264343868b0dbe))) (q (q (w 0x6645880050002 0x2d0c5168a931601 0x2c341fb807b071e 0x1ca03cc8b100a6) (w 0x1b343708669071e 0x2c0088ba90d8e 0x6445880790006 0x185c3384003821e)) (q (w 0x2ea2039cb0d00f6 0x1ba4039800b0022 0xc25b8ba30d92 0x121423084810032) (w 0x198c3a6802f07b2 0x2a2c3cf87990f2e 0x168c1e2804d021e 0xac00f840d0b8e))))) (q (q (q (q (w 0xe02e81b70086 0x16a008c5fb01e1 0x12d402d40198c8e 0xb9c4fd8304805f) (w 0x19ac374811880e7 0x12d403e83610df6 0x235403988a50962 0x6442a88731036)) (q (w 0x10342e385a3078a 0x1c0db8043003e 0x1e7c33186d100ba 0x1e7439987971162) (w 0x4c001826d1516 0x1c9c01f80f280f3 0x1db43b986bb0dfa 0x4c45884bd0ed6))) (q (q (w 0xd6c1ae830f1382 0x171c2d183c500f2 0x6dc00f8043081a 0x1b443cb805d000e) (w 0x9b4545879f0cc6 0xacc18240138006 0x6dc037804280f3 0x1cc45240138026)) (q (w 0x2154439881b11aa 0x1ce2308b010902 0x24c08a80ff007d 0x2e443618725010e) (w 0x7c2e383610df6 0x22c43cf86630056 0x11843ce87330f2e 0x2a2c3cc874d07b2)))) (q (q (q (w 0x10c20685a3078a 0x1c2442a403f836e 0x191c439803f0906 0x6dc00f804300e6) (w 0x4c1ec805d000e 0x9b454587990e9a 0x10342d183c50006 0xe0db8043005e)) (q (w 0xa009c6030279 0xe0db804300de 0x215443989fb0475 0x1c0db801f0ca2) (w 0xfe087802f8106 0x17ec3f081830fa1 0x2024488885680bb 0xac5ab87d51092))) (q (q (w 0x41a037c1b7003e 0x20d44168193134a 0x3f418788250fa6 0xac00f85c700de) (w 0xbc0db8043094a 0x1e5c458879f0cc6 0x12141ec879d0e66 0xfc54587990e9a)) (q (w 0x191c20685a3078a 0x1ce384882480df 0x212442589a510ad 0x7c037864700e6) (w 0x12940d1406f836e 0xc940cc84bc80fb 0x1dac017807d071e 0xf640218647017e))))))))) (q (q (q (q (q (q (q (w 0x198c26f8b0d090a 0x26140db801f0056 0x2c2c3cb88b10f06 0x1e7c36880030352) (w 0x1e643a685c700de 0x168c1e2803f1516 0x1a40ad407d881a 0xdb41ba812f0276)) (q (w 0x37c1268b0307ee 0x1aac02183c5018e 0x2c343ce87330d06 0x7c015866309be) (w 0x22c43c18985036e 0x6a4585840d0f2e 0x171c545879f0da2 0x2ac58188f080d3))) (q (q (w 0x21d42fd801101f6 0x9c034807d0fd2 0x12143238bbf07b2 0x137c32e8b0d0d72) (w 0x1bc0d48b0b130a 0x10342e385a3078a 0x20c0db802b003e 0x198c368802f0006)) (q (w 0x22c43cc874d0f3e 0xfc54587970f06 0x2ac58188808023 0x9c07d80f108a2) (w 0x261432e86b9177e 0x22c43c18b0b09be 0x1e7c3cb86d10cc6 0x235413681a91516)))) (q (q (q (w 0x1343f388990102 0x20c001802f0022 0x10c20685c7078a 0x1c0db802b003e) (w 0x46328882c8007 0x1d344df80731041 0x445ac8a8b0f32 0xbe00181b7003e)) (q (w 0x13a01fc18d0205 0xbc026826d00fe 0x10c20685a3078a 0xc0db802b003e) (w 0xc200fc6530007 0xc178801f13fa 0x208a001c1b7000e 0x58c4364007934a))) (q (q (w 0xae08a83de803f 0x13b2017c23f0fd1 0x90449280eb01da 0x114412340318b72) (w 0x5e417380788087 0x206c44c8801009b 0x654573404f90e6 0x1be29a8a0e80d3)) (q (w 0x1ce04889a71565 0x1e62d1884b0fb2 0x1f610a83e11009 0x1fe10c82651575) (w 0xd0a040ca531011 0x2ac2043c38f071a 0xc40f40bf80fe 0x3dc18f896881bf))))) (q (q (q (q (w 0x386228804506ae 0x3ae29e85bd09fd 0x2e743fe81830fd5 0x3ce54187fc81db) (w 0x73207dc30d01d5 0x37c07ec2150a7a 0x1e7c36888ca81ff 0x3fe07f88248203)) (q (w 0x201415b82e71589 0x2443eb41078fda 0x244404410f9092 0xf1405f41138fa2) (w 0x195c07f40bf881a 0x50c5b583f6822b 0xd8416280c712c6 0x2c3c44041179602))) (q (q (w 0x5fc0788967004e 0x12dc1fb881b0156 0x10342e383c5071e 0x13fa08cc003108a) (w 0x3ec1ec411f8a5e 0x114456f40fb8e9a 0x4de28581b08243 0xfbc12882530586)) (q (w 0x4f632988328277 0x244427415b81fe 0x194c07f41638fc2 0x178c174825882cb) (w 0xc94037889c82e3 0x6662288b7080df 0xf720cfc53d1351 0x2a2c3cc874d1512)))) (q (q (q (w 0x168c1e287d304fa 0x56c2dc80ff081a 0xafc39e85908343 0x1ec0a183f70276) (w 0x1604c8b17000a 0x45a03dc32707ed 0x259a04cc4b70966 0x45e3f587f702fe)) (q (w 0xf6418680eb103d 0x9a454587990e9a 0x10342d183c51046 0x2be209dc0ff0006) (w 0x20b4018848b07a6 0x20d42dc83ed07aa 0x12940d0813b0cae 0x1f5209dc15b01fe))) (q (q (w 0x6864ad87cf012a 0x210441d81870085 0x68e2ac86408087 0x1ff20d2c13b1041) (w 0x1fba0bac17508ba 0x67c00188411792 0x56c08a81a5012a 0x1d341ee83d9061a)) (q (w 0x4ec3bc8a8b0f32 0xf1420685a301fe 0x2443e94115906a 0x1e643a683dd034b) (w 0xf1441082711516 0x1fda0d3c40d0b46 0x13940c387ef01c2 0x171c1e28175051a)))))) (q (q (q (q (q (w 0xc3404a8083081a 0x185430c8a4681c3 0xb044de8a468357 0x38441681ab051a) (w 0x22c41ee83d9012a 0x2a2c3cc87970e9a 0xf143a1882104e2 0xc20685c70b46)) (q (w 0x4ec08a8657034e 0x38625280ff02b6 0x1fba07fcb831009 0x38441a40438086) (w 0x45648987ee81c3 0x38209dc87117a1 0xae411e415b89ba 0x13442c41a78b72))) (q (q (w 0x2672026c80b10c2 0x10341e28a3b04de 0x6ac02687f28357 0x2c041c786530fa6) (w 0x136070848108c2 0x2b4047801b0cd5 0x10342e388bb01ce 0x2cc2056c26f018e)) (q (w 0x9340128661011e 0x22c4056812f0286 0x1e5c368869d0e9a 0x9bc545879f0f32) (w 0x10342e385a30356 0x194c3ec40ad818e 0x2b43f08103031a 0x17ac1f683d51046)))) (q (q (q (w 0xd8437d8473094a 0x3842308481096e 0x1fcc05687ce8363 0x12dc37d83610362) (w 0x3842308481009a 0xfb4304881a809b 0x226423984a50bd6 0x16f45ad41b19002)) (q (w 0x2c743d1820d05f6 0x1f2c00d8037058a 0x6340c580e710e6 0x6ac20685c702a2) (w 0x1a743688713017a 0x2a2c3cb88b10f3e 0x2140d88af104de 0x1d341ef8083011e))) (q (q (w 0x2a2c5c8879906e2 0x20040d5826f071e 0x13443387e71132 0x17ac1e283ed07aa) (w 0x11cc252840d0b46 0x2c0200dc0e108c2 0x9bc55e838f02a6 0x1f9c04681ab017a)) (q (w 0x6c242848310ce 0x118420685c70b46 0x243c070401b81c2 0x6e0ad801b009b) (w 0x2202027c13b009d 0x4ee422889912ce 0x10c49a81170ff9 0x1400583490276))))) (q (q (q (q (w 0x22c439983df0106 0x1e5c3ce86d10e9a 0x9a4545879f0f32 0x1d0434486cb009e) (w 0xdbc1b8876b0eda 0xf1458084bd0902 0xc20685c70b46 0x3842308473094a)) (q (w 0x56c0ba882301ba 0xc0c41240058036 0x210208bc7ed0087 0x194c08b413b95ba) (w 0x4ec49a8118822f 0x17ac1f683d50136 0x10341fb80ab0006 0x4ee1e285c7071e))) (q (q (w 0x13b447e83110685 0x30432e813b0ffa 0x22c439983f70192 0x1d8454587970f3a) (w 0x45c027813104d2 0x5d4002838f071a 0x129420685c7078a 0x6c0ad80e108e6)) (q (w 0x5fc2f340059046 0x4ee0b68832809f 0x74208cc11d0231 0x13bc27680ef0ade) (w 0x20cc30685b90c4a 0x22c4399881f0232 0x9a454587970f3a 0x2c04416804f0276)))) (q (q (q (w 0x208c00284850906 0x118423984a50006 0x1600d815b01c2 0x13e3fe809b01e5) (w 0x2264027865310d9 0x13e3fe809b126a 0x21ec022854303a1 0xfdc04983df03e2)) (q (w 0x1d3445880990286 0x1e7c3cc87970da2 0x7c13482c51516 0x31c02784850906) (w 0x168c1e2884110c2 0x11cc001840d0b8e 0x6c0ad80e108c2 0x194c3fa401f800a))) (q (q (w 0x6c3298042809f 0x10e07084850fda 0x11cc0018a471089 0x291c40040f381c2) (w 0x20920b6c4730233 0x291c3e5418b8326 0x1a5415182fb041a 0xf7c0f88b43035a)) (q (w 0xfdc012821f0126 0x258c3a381430132 0x1c4c368874d1162 0x2a2c3cf87990f2e) (w 0x120c0c58269058a 0x5440c3819102da 0x10342e385a3078a 0x12dc070846108e6))))))) (q (q (q (q (q (q (w 0x24d4439416d818e 0x1fd204dc09b0606 0x26e04d880110e2 0x259c1a4811d1101) (w 0x9458680830016 0x258c0a183df07ee 0x1b443a688b10e66 0x1e7c3cc87970f3a)) (q (w 0x26c13482c51516 0xf145c8836f06e2 0x11cc20685c70b46 0x20ca04dc0c701ba) (w 0x29143e341b190e2 0xbec10684ed08a2 0x2d0c0d686950546 0x87c04983df03e2))) (q (q (w 0x2640a183f7004a 0x1d3445889630e8e 0x1e643cb87130da2 0xb140ab8a8b0f3e) (w 0x26c241813b04d2 0x208c06380f302da 0x1425b801f0086 0x171c2d183c50036)) (q (w 0x118423984a5081a 0x20b2002c15b01c2 0x194c406401b82b6 0x7c0bc804e803f) (w 0x2bc4070848501da 0x11cc2f583ed07aa 0x97200fc4a501c2 0x4ac2f1802581b2)))) (q (q (q (w 0x6c0ad8005003e 0x384242811707da 0xfb40b88024803f 0x114407b40438bc6) (w 0xc4419404f808a 0x1400d801f0086 0x160708473094a 0x2e8c1b080ad1601)) (q (w 0x384230847d0902 0x208200dc1ab071e 0x11f44164005800a 0x41432c401f81c2) (w 0xf7c00a86610286 0x1fc10c80bf046e 0x171c2d183c504ca 0x19bc368879d081a))) (q (q (w 0x1aa43cc874d0f3e 0x56c02688988063 0x2ac41ef401f803e 0x2c0425e83710ee6) (w 0xc43b2404388c2 0x168c02181310ed2 0xf14206807f08c2 0x2162018c7990e9a)) (q (w 0x2032026c80b174e 0xf545788179031a 0x11cc25285eb07da 0x1345c580e1003e) (w 0x1e5c45883f70156 0x17ac1e283ed07aa 0x11cc252840d0b8e 0x11842408b01071e))))) (q (q (q (q (w 0x13600f84db01c2 0x171c0268ab30fa5 0x672026c005081a 0x194c02640938d72) (w 0x1c40ef82b0809b 0x1c1c35b816f0436 0x1da407482370462 0x4c40068015001e)) (q (w 0x10c1ef838d072e 0x1a7433786830e9a 0x2e4c3cf87990002 0xf140488ab304ee) (w 0x38420685c70b46 0x3e00f84db000a 0x7fa017c02f0fcd 0xa7436286650366))) (q (q (w 0x86c28782f505e6 0xe3c1cb83950ec2 0x3a411b857d0462 0x540008b91090e) (w 0x3c5c98371001a 0x19bc3a6878307be 0x1e7c3cc87970d3a 0xbc0488ab304ee)) (q (w 0x171c2d183c5009a 0x3842308003081a 0x600f84db000a 0x1a743a688b11661) (w 0x2dc3cf87990f2e 0x168c0488ab304ee 0x1f4c002840d0b8e 0x60c40540018002)))) (q (q (q (w 0x18345d28289001b 0x3e57884db11aa 0x15944318b831139 0xaf45788641032e) (w 0x144103806505f6 0x42408d81e304ae 0x143c330867b0d46 0x18ac118858d002a)) (q (w 0xbc414f8a4d02be 0xfdc05d80b1001e 0xf7c580838f072a 0x1aac3a688b10f06) (w 0x1e643cb87130cde 0xbc55982770f3e 0x17ac1e283ed07aa 0x129420685c70b46))) (q (q (w 0x7c26d846108e6 0x12140028095021a 0x3e07080010906 0x9dc05b81531579) (w 0x3c5e3802f8b8e 0x168c0008095090a 0x140708473081a 0x64c0c387f48003)) (q (w 0x23bc552886a801f 0x208c4d28824809b 0x1c60ec882480a3 0x11cc0c386530231) (w 0x26e32980508133 0xd241a1801d0085 0x1ccc3cc874d010e 0x11cc3d8401d8f3a)))))) (q (q (q (q (q (w 0x10e070809b10ce 0x1ea043c45109d5 0xc442ec407b818a 0x1ec09683df046a) (w 0x10342e385a3078a 0x2bea03dc4b706c2 0x16441740ad81fe 0x259c4138343064a)) (q (w 0xdc41ef8083103e 0x2b425b8b9106de 0x168c1e280430136 0x136c2308003081a) (w 0x1e7439987990e9a 0x14404c82711516 0x384002801f0002 0x40c5801e8087))) (q (q (w 0xe5428784e280b3 0x129440d8b01071e 0x251a04cc17f09b6 0x5404c84b700f6) (w 0x1e0c52682310b1a 0x1e5c337874d1162 0x1ddc545879f0f32 0xf1402c8271053e)) (q (w 0x7c230840d0b8e 0x1404a800101ba 0x3840218483090a 0x208c038883280b3) (w 0x3840218485094a 0x2663d8886680e3 0x143c0558b3d102d 0x2c041c7839507ee)))) (q (q (q (w 0x24f42b2887c8137 0x11441fb8881065a 0x1bec33084ed018a 0x244404d84b700f6) (w 0x87400a80990bc6 0x1e0c52682310b1a 0x1e5c337874d1162 0x1ddc545879f0f32)) (q (w 0x1640388271053e 0x10c04a84850906 0x171c1e2800101ba 0x118423984a5081a) (w 0x7c26d800501c2 0x1f3c01f87d88003 0x11cc2f583ed07aa 0x187c11a403f89b6))) (q (q (w 0x1e7c337801d07ae 0x2c0c1678b208087 0x31c465877d04a6 0x11441d3883b0086) (w 0xc2e384ed09de 0x1fc13284db08e6 0x1e7c3688219078a 0x103456987971162)) (q (w 0xfc00784810b46 0x38400280010036 0x196a021c01f094a 0x23941ef8059802a) (w 0x19bc19e81210106 0x2b4c3cc874d0f3e 0x84c32140718b46 0x243417383e10c82))))) (q (q (q (q (w 0x24a03dc86b101e 0x2adc472865d054e 0x99400e83d70622 0x168c569879f0cde) (w 0x12042308b01071a 0x2ac060807100f6 0x171c580838f07ee 0x1fc26d84610006)) (q (w 0x2b4c3cb88b1078a 0x3c24085a3081a 0x14000801b007e 0x10c00f84a501c2) (w 0x187c05f82348037 0x99423084b706c2 0x2b4c3cf866f0432 0x7624085a3081a))) (q (q (w 0x38400e86530035 0x19c200dc0050002 0x197c39d86c7026e 0xf7c04b8089017e) (w 0xfdc16782cb06e2 0x31c4658b9104a6 0x171c00d8031096e 0x136c07084610006)) (q (w 0xf1403f8265003e 0x1d343cf86d10432 0x2b4c3cb88b10f32 0x142d1840d0002) (w 0xa9432c89268037 0x8d41ef80150222 0x1d3400d809511ca 0x1e7c3cc879d0cde)))) (w 0x2b4c132807f0432 0x168c1e280050002 0x60708003081a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,77073670124931920587055189),(1,544992735355641897),(3,17114341430),(6,8301904127963743830046),(7,1013398437112578076),(8,15033409657),(9,1022576255735541137062188507191),(12,8389599334),(18,1108003168359530648),(21,56494542810656395003609061501729742854),(23,20106926453279003920802055338839973908),(32,96768365895825),(38,475420058105111980443754364992),(39,8301940149613401129108),(40,17113284662),(41,16321605477540953281576964),(43,47521807583999111658370392702410997777),(44,2804229396312656855046),(45,1032294),(46,869283245211238424),(47,886400735498763035595321565225),(52,1013431976446140561),(55,631425589667851491538127888455),(57,20106967047813608054895584762044784665),(58,7121298984351749496969),(60,261366768508411777458722016411404252889152),(61,42373706457510845044032441816942379038),(62,1148524019194208286),(63,933443362874238885030605004807),(64,77076142254385913701761054),(67,68010268698594047796912273),(79,14295670937),(87,693273020434127527614192189459),(89,8052809885671217201499496006279193),(95,1012748897858443669405427998741),(101,1022574140041488761575499587639),(102,3456776133339891872641972057149234950594150404),(104,84122773667870),(111,756671264831758421),(117,13154820265),(118,869283245211238428),(125,1032496702892866676290069635154),(126,1581225),(127,1148557008301383710),(128,113944468511401592092008479),(129,5030587293581873214100217961119768),(131,9408978994410736042012),(135,6715425574331791884309),(137,6641539518845151330325),(138,6198831172421740118044),(142,16980025492),(143,134155922342057),(144,68009493705636830541693076),(154,140204712665140),(158,16912425025),(160,3136320334185749331972),(161,93696104843582412694151187),(162,47525620721578901624694724067850338318),(164,57429843203460139597349006),(176,29319587378422851043532808),(177,8264952076524132671509),(178,563016480854827093),(186,725163659088871452),(189,16376455364),(204,1013420430365892761),(207,16980148393),(208,810733705034899477),(209,140202632265839),(210,83568588398613),(211,16980025501),(216,1148538864212025468),(220,17113776221),(233,110513871986824),(237,37479061866046405432672284),(248,27204041057644087159070738),(251,67102466970721374605377560),(277,2089191),(284,136905774579798),(298,6715326459403781218327),(301,1108003718585311385),(316,9335065929974743187604),(317,92367097438265),(324,1148555358832697527),(352,1013431975439237273),(362,869298094457749663),(367,869299739899117598),(368,12885926009),(385,106115020071065),(394,1139528917520589001),(396,120960709206217),(415,1139534414273028249),(428,972891882211803272),(432,224306412503116),(445,128452353245149422426816524),(461,1013430876934627488),(484,1866199586675050582155596822396948),(493,12544200349672429617172),(505,12617996333166656798742),(508,139104060407996),(511,999917878962077846),(514,1013428127551529110),(536,118211795869897),(566,126035018123768025208995866),(590,140204712829133),(592,139101979811997),(620,140201625632927),(664,16712106215),(677,136903694819497),(682,1139548161054449757),(688,6198790622437203173461),(701,84931429423264009921380372),(704,16980345020),(712,126035018231867610875183154),(762,136905573982361),(763,136904768684247),(764,16712007896),(770,37726427271556591028104045687359086459100659359750),(772,5030594721826793206153853485162648),(790,11363577188362450542617),(797,140204511650014),(800,140203706269886),(802,631423777755100336306609701014),(815,216055242866692),(816,218254266122244),(817,3547433),(818,213858904293420),(821,224851335888900),(822,1785067471473744751977227037753366),(823,3547445),(842,3320765255823988736044),(845,3514649),(846,3547417),(847,3186971),(848,3219739),(853,3547421),(854,3514655),(855,3547423),(859,3350817),(872,3547447),(882,3542180230654153293840),(885,27381252195),(887,2531609),(890,3383607),(897,68009493660596985775947921),(899,3350845),(902,38083524784862568542208030),(904,1148538315999994054),(920,3481929),(921,3514697),(924,16980541672),(927,3285329),(934,3416405),(936,19275591001400993670928681107156402196),(938,2576153250166027710283027342082068),(941,19275672138467955724196192034754838548),(943,127006882062505),(945,1482900),(951,93696437038111870624899103),(952,2454463747326441678224943078383636),(959,139654889152577),(960,12618117933655130808342),(961,3383655),(962,3481959),(965,1013431976714764495),(967,8302034753247350628505),(968,1121531562716471449),(969,2454463747326441790823180771172377),(970,16711868629),(976,1148557009710989502),(982,3416445),(983,118210453495967),(1010,8523409190730717511876),(1036,9150310206077084893214),(1057,1035937876733272169),(1065,139654620700759),(1080,1148557007965921461),(1087,9150485846462082768921),(1092,1117009261793714201),(1099,36573474423088291454156820),(1109,103367511432038939215175702),(1110,1098984424098472089),(1111,9408812373322977894598),(1112,3383639),(1113,103669226351078687398985736),(1114,1785005566613209172068741805162504),(1115,314463369482712331315556114457),(1118,9408965508355497394334),(1119,140203706269907),(1121,16980336853),(1122,19608019702233996569353263451172159508),(1123,84931392682915844300881942),(1124,12617996333166656643094),(1126,1148554810553467081),(1127,9408839395470833500310),(1128,762606125262424593148619759641),(1131,8302007698110253547656),(1133,977347096280104984),(1134,138551351042169),(1135,103669742931986839857840166),(1136,93998262389909286474366996),(1137,140200014766230),(1138,11363739315200122454036),(1139,1108013067185873097),(1140,7084117225690567483415),(1141,139104933036248),(1142,9187491976835109216406),(1146,16711876809),(1147,140204444647656),(1149,1013430875927609497),(1151,136905574064343),(1152,136903694672053),(1153,106115624304809),(1155,3088693),(1156,9003024538847128756372),(1157,140200484724886),(1162,3416373),(1163,1013430876733325513),(1164,1139544858291314836),(1167,3088725),(1168,767558489734897463723628347399),(1169,9335065933273479381197),(1170,17114259606),(1171,1623493642813708484612),(1172,140204444647640),(1174,8302007725051375820960),(1175,1148524020133863584),(1176,14429905046),(1177,14429634614),(1180,118211795820692),(1181,15571001545),(1182,1148557009711120606),(1183,900803498021822473),(1185,7379400237759766667285),(1186,93696104730989123407880230),(1188,1139545962031309010),(1189,102762273731957281459183645),(1190,136905574121703),(1191,139104933036264),(1192,103366625961301253502320695),(1193,841837009926003066741935742996),(1194,16711868585),(1195,136904768676053),(1196,130869466852459754039705608),(1198,869299194304913565),(1199,93090424309049696622772249),(1202,720660063086346249),(1203,8301940149613870915732),(1205,16376463565),(1206,68010194893611054185111712),(1207,16711950537),(1208,2089209),(1209,2039991),(1210,9408979012007084171447),(1211,1022571721747150195846537592854),(1212,106115624075409),(1213,12885942393),(1214,1540277),(1215,136905708282069),(1217,9408965512753745215647),(1219,16711876823),(1220,136905708282057),(1221,2040024),(1222,16711950489),(1223,16712015944),(1224,8302025743848334500000),(1225,9335065929974206242976),(1226,8302007728900270194847),(1227,14429905049),(1228,1013428677844263072),(1229,2040039),(1231,13909268418326325411862),(1233,140204242903223),(1238,130857387614406),(1239,140203706351847),(1240,15503909062),(1242,106113610014781),(1244,9408852906269715611798),(1245,140200686051478),(1246,9335047906772287815708),(1247,102763306898245296610058260),(1248,16912474233),(1250,846786653983331405525146026057),(1251,15100747896),(1252,106115154305174),(1253,9297978755151536250903),(1254,17114800344),(1255,9335178535359932498117),(1256,16711950551),(1257,16980476100),(1258,71952842199210164903807937833893027878),(1263,139101174407316),(1264,113944505377854945593819144),(1265,20106967047813607907177487843408920584),(1269,16980123829),(1270,140203236507838),(1271,140203236450505),(1274,2072645),(1276,113945095817806883876028424),(1279,767558489734897463723427094553),(1280,1148557009711014095),(1282,2941239),(1283,9076798001593969074199),(1284,134153372082204),(1285,9335160520959879397580),(1286,7895918079571503816727),(1288,7859218291844841676948),(1289,36573474445607390108893204),(1291,16711852233),(1292,8302034751047723458720),(1293,67102983767833649421140112),(1294,9187451443338951557268),(1295,16980590812),(1296,16980345051),(1297,136904768757913),(1298,127557309145264),(1299,140204444491929),(1300,972894631594852500),(1301,7121127828872801714200),(1303,16577790148),(1306,9076798003793396162710),(1307,1139540463198052540),(1308,1013431976379097248),(1309,103366404595866019574505497),(1310,113945612182512014228504598),(1311,1121531563521679513),(1312,693273020434118520415205924886),(1315,17114833116),(1316,140202833731774),(1319,1139540462862344349),(1321,1148524019194257561),(1322,7969862721992052097172),(1323,7969898756286629200020),(1324,9335178535359059861661),(1327,13490462889),(1329,136905708437720),(1330,16711876777),(1331,9187491964736656031892),(1332,1121518367436087446),(1333,767558489956258394258014412822),(1334,93696437024583479422345241),(1335,6235715653377287422097),(1336,140202632405182),(1337,16711868569),(1338,8302034753246813757597),(1339,2040023),(1340,841834288809837219203219103769),(1341,762608847411554062319732629524),(1343,93091568025198314727579668),(1344,1148541614467653792),(1346,9408852908468268695711),(1349,13872496536164938457144),(1350,84628017489329076144701465),(1351,1139544861982818515),(1352,1121531563521802409),(1355,16711868617),(1358,1148545462221480112),(1359,616563660990074482535658275016),(1360,990910679573217476),(1361,9335065929974743187652),(1363,8301940149613870915734),(1364,2072825),(1365,933435202624956471990024454166),(1366,1071984270166835400),(1367,1139514621720789020),(1368,1842018980395655174),(1369,113643491687322916674248729),(1370,56830784658964547859598668365763633174),(1374,20106967047813607907177487843408920596),(1375,139104932520105),(1376,693273020434064477219409002513),(1377,1148557008301646014),(1378,869299194304913561),(1381,136903627546777),(1382,1071984270166859976),(1383,16711852185),(1384,136904768659609),(1385,113643491678315717419524149),(1386,7626485628130126933109549048455221),(1387,136904298537113),(1388,140204444647593),(1389,1121530463204130870),(1390,5030592243528567645568295047970964),(1392,8302025743848468652185),(1393,1032480380512733986576573022258),(1396,1148555360644874430),(1397,1837521980522930254),(1398,139104933036201),(1399,139101979844796),(1401,16711549097),(1403,693282995252875096854754394120),(1408,38084705520614419095715870),(1410,9408839397120100843670),(1413,93696104843579114092019731),(1418,36573843389496063554945046),(1420,1139534415213011140),(1426,16711606441),(1427,1139547611433017559),(1428,6288178384889771512600837054963736),(1429,70125113921483229197443096),(1430,103367843595028905834700873),(1431,8302025743298779947161),(1433,29924124151777002802028565),(1436,222854899623056136557652131844),(1438,15503646870),(1439,11437373172956055117849),(1441,30830929165428868883472390),(1442,16980344958),(1443,767558491468922935149192454185),(1444,767553956484439344097144332313),(1445,693273020434019437374643249160),(1446,693273021504043199033845661704),(1447,113944505377851097101795336),(1448,732897077100375133605813624840),(1449,8302025743848535761041),(1452,15100870713),(1454,140204713124072),(1455,15839592661),(1458,7969952812676565639318),(1459,102763306875729497698246724),(1460,812120101089506725772176728089),(1462,66498447197151379519078544),(1463,1139540463197888669),(1465,1071986468787191953),(1468,108203214755541699262930991),(1469,7933005268139679883414),(1470,16980476136),(1476,67963718160773255231715762716331360260),(1480,37480242601799905253621788),(1483,8302025743848535761049),(1484,140200014692416),(1489,1783494178157273166),(1502,28110846084807848009711620),(1506,2804224892711754342406),(1509,2072772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1885779 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d2002c38700a9 0x28ac3ec40018002 0x16e4557823c8037 0x26ec474401d9066) (w 0x234509801f8156 0x6c4108823003a 0x1fd200ec6570ca2 0x11cc4198871034e)) (q (w 0x74410847f08fa 0x1ca00ec0010cae 0xfe3e980318b46 0x208c47482df1215) (w 0x9dc58a80ab016e 0x76000801d0fa6 0x14a021cbc501d1 0x195c00e4053812e))) (q (q (w 0x6e328801a803b 0x15605e826f1629 0x1f9c15b8215060d 0x1f440bb85610ca2) (w 0xf14206894b0f9e 0x1d340638b290fb2 0x1e7c3cc8b150da2 0x1f6400d8ad304ca)) (q (w 0x195c02a840d0b46 0x215200dc001003a 0x76186865101d6 0x74038c9eb1041) (w 0x9943ab874d07b2 0x168c1e28b151156 0x272a00ec40d0b8e 0x252a039c65114a6)))) (q (q (q (w 0x41c0408ad3123e 0x74063807313d6 0x91420685a3078a 0x20cc4388820803b) (w 0x31c08380728103 0x11fc0408265162a 0x91400e847308fa 0x37c000801b00a2)) (q (w 0x208200dc657104a 0x2343e9401d8ec6 0x7c3e940738fda 0x20602a87d2803f) (w 0x1d5a049c00100a2 0xf14455809981f6 0x26e20685c70b46 0x26c063807d1049))) (q (q (w 0x6c424287ec80fb 0x1f441284730606 0x24c02880df0002 0x2494411407d9042) (w 0x2c5413e87d28137 0x26e055809a815b 0x2b6000807d015a 0x2dc40584cd0c11)) (q (w 0x2ee1f687d70fe6 0x11b2062c09b1629 0x20405640df8c02 0x26413d40ad8002) (w 0x168c1e28b151156 0x26c04cc40d0b8e 0xc9408f889c81c3 0x47418688810b7a))))) (q (q (q (q (w 0xfc4041881f009e 0x1d3445883dd07b2 0x9a454587990f2e 0x20b404c80ab01c2) (w 0x10342e385a3078a 0x1f405686530006 0x13e41080010036 0x13c03e86530371)) (q (w 0xc840f8802a809f 0x11e420685a3078a 0x1f600d882c8057 0x2ea04cc1a5009d) (w 0x57c02140ad8bd6 0x1e7c34e83d5015a 0x1e5c45883f10046 0xf741b884730b8e))) (q (q (w 0x1e643a683c507be 0x2c42d1840d1516 0x206a021c271162a 0x194c05580ff11c6) (w 0x10c1388b15016e 0x1f404980990fa6 0x40408001009e 0x207c49788248087)) (q (w 0x3c00180819046 0x1f4021804f012a 0x203c266807a8127 0x2ccc300859080f7) (w 0xc845d183d903e2 0xfc440f812100f6 0x198405580c71162 0x1fc58a87990f2e)))) (q (q (q (w 0x24c132821915a6 0x10342e385a3078a 0x22404180010006 0x13c04a800f012e) (w 0x20203dc07d0086 0x1ec3a6879915aa 0x3c00185c70b46 0x1f4021804f012a)) (q (w 0x2094083883280f7 0x1441328b15018e 0x13c000809500f6 0x664435407b8086) (w 0x540f089268103 0x1d34472823507be 0x1e7c3cc80c10cde 0x864569807f162a))) (q (q (w 0xf1403d805104ca 0x4001840d0b46 0x1bc4404051809e 0x1be0558121063e) (w 0x201441784cd0c75 0x1bc3068827064a 0xc329881f0242 0x31c0ba80830156)) (q (w 0x1e5c45883f10136 0xf142e3840d1516 0x1441388b1500fa 0x6c02780950002) (w 0x2a9c440401b8086 0x9c400080c48087 0x249a037c04f00a2 0x239411a8015053a)))))) (q (q (q (q (q (w 0xf7c03782190182 0x22c41f880230036 0x1e643cb866f0e9a 0x9c45458b150f3e) (w 0x168c1e2804f00a2 0x4001840d0b8e 0x5604689be8003 0x2182000c0011069)) (q (w 0x27ac419400d801a 0x208441281650037 0x13e326882c8047 0xc441ef800b0689) (w 0x1461888b388017 0x1be042808f0cd5 0x1ccc3cc874d0015 0x1bac571400b8f3a))) (q (q (w 0x4327802280f7 0x1f659e882e8047 0x840294085819e 0x1e0c4bb83df0a2a) (w 0xd0c397872d0e9a 0x2142778325074e 0x18c4402882d02fe 0x171c2d183c501ba)) (q (w 0x12ac2528023081a 0x8623980010972 0x58c08981790205 0x89c1ea80910342) (w 0x1f6402e810280a7 0xf7c3a687991566 0xfb41ea864f00a6 0x171c2d185eb078a)))) (q (q (q (w 0x12ac2528023081a 0x11cc02ec0010972 0x2140108822810b 0x216192807c8043) (w 0x201406789c91049 0x9c401887d30972 0x1d343cc80231516 0x168c1e2802107b2)) (q (w 0x208c00085c7081a 0x5d44b388268043 0x132049c083012a 0x2014067817f1392) (w 0x1d343cc8a8b04e2 0x168c1e2809307be 0x12e42558023081a 0x3c2026c0010042))) (q (q (w 0x24e041809502ea 0x4255804d1059 0x176239805d009b 0x2661ef891f1565) (w 0xf14026805d007d 0xfe011840d0b8e 0x2184252817f0581 0x43c04c404d90b6)) (q (w 0x202c026805d8fae 0x168c1e28021007e 0x8c113840d0b8e 0x8600084b90956) (w 0xd2201fc3b509dd 0x8440f404d92ca 0x67c41940218006 0x26e0b28099861a))))) (q (q (q (q (w 0x86001881f0042 0x214056c8b307e1 0x21ac15b82d48163 0x9c05880430fee) (w 0x3c4b380cf01e2 0x2c603d8b908087 0xc9c19083251562 0x25400085a3078a)) (q (w 0x1d5c0118b150452 0x2ee20685c71156 0x11940358067027d 0x1da433a8487007a) (w 0x2540448ab10cbe 0x5cc0a2403d812e 0x1d843b4869f0d6e 0x1adc0b94067890e))) (q (q (w 0x11941d6813f0e92 0xa400b806706be 0x2ec1a28343007a 0x224000864f0006) (w 0x1d743578023012a 0x171c45587590e62 0x287c44e4017881a 0xc942c8875f0bfa)) (q (w 0xdbc1a18b33063e 0x5942d183c5002e 0x8c58a822908e6 0x22ac3ac87310eae) (w 0x209c20680210b8e 0x3c4b380dd0156 0x8c04a8043100a 0x171c20680210106)))) (q (q (q (w 0x40b2864f078a 0xc94056401789b6 0x3c4013807d104e 0x2540078967002e) (w 0x10342e383c50106 0x432780210046 0x5e0558084801f 0x202014caa7104d)) (q (w 0x5c014c0290326 0xc7c45887810156 0x3c1ef88970e96 0x10342d183c50c9e) (w 0x402780210002 0x1524595400f9046 0x5e3f183250fb6 0x2ac3ec8b3d042a))) (q (q (w 0x22c43cc87811566 0xf7c44b874b0e9a 0x168c1e2864f034a 0x8c000840d0b8e) (w 0x3c02e800f0042 0x10342e385a3078a 0x3e04d8023044e 0x9c403e83250051)) (q (w 0xfc454580ab063e 0x1d3445887990f02 0x10342e383c50e96 0xf62014c0210046) (w 0x5942d180290132 0xa61e2840d001e 0x13a01ec3b30ad5 0x5a014c0010052))))))) (q (q (q (q (q (q (w 0x2ac45883f1167a 0x6941ee8a130e96 0xa43278079042a 0x8411380010b46) (w 0x1034011800f0062 0x207c41183c50b8e 0x19ac03d400f8006 0x2b7200bc31100a2)) (q (w 0x14094402182ea 0x26f45b782b714de 0x1fdc407886b1102 0x1f4c0ba80210242) (w 0x2db2002c08307aa 0x1144381849b1326 0xd0a010c2b702fa 0x1ccc028800b177a))) (q (q (w 0xdc402c400b8f3a 0x2102014c3df046e 0x1441d811511f6 0x2c014809500a6) (w 0xc2f583ed08e6 0x1dbc3a6866f00fe 0x129432686470c9e 0x1e641e284b50962)) (q (w 0xfbc0558b3f0286 0x994000863304a2 0x1e7c36885c70432 0x168c206800f15a6) (w 0x84420400b8046 0x7dc2b08807108a 0x254002883b0fde 0xf641ee80510106)))) (q (q (q (w 0x94459f80ab0016 0x12c425a86330286 0x171c2f583ed094a 0x1fc10c82650006) (w 0x1dbc3cc874d078a 0x1034569879f0da2 0x193c00780230b46 0x2e000864d0c8e)) (q (w 0x9c1a4836f0161 0x171c05f83d70126 0x191c3ce87330432 0xac1928b2d0156) (w 0x22c44a887990e9a 0x3041e2807f0f2e 0x1934132800b162a 0x2b4c3cf86d10ede))) (q (q (w 0x8c00085a3081a 0x5c1ef87d3001e 0x8642e38b2d064a 0x1e643a683c500fe) (w 0x22c44a880550002 0x10342d18ad30f2e 0x9940058b150182 0x1200bc00f0046)) (q (w 0xfb40148005812a 0x863a68219078a 0x210441d817d11f5 0x842b088071072) (w 0xc2f58473002e 0x19bc3cc83c500fe 0x193c3cf86d10ede 0x154000864d0c8e))))) (q (q (q (q (w 0x2ac20685a315a6 0x9940058b150182 0x20ea00bc00f0046 0x15844228841067e) (w 0x25430280050fde 0x2ac00b83d907ba 0x2c02a8951162a 0x1dbc32786470c9a)) (q (w 0x1e5c368874d1162 0x2b4c03f879f0f32 0x8c00782650432 0x17ac1e283ed0002) (w 0xc20685c70b46 0xe227854a8003 0x2092002c5af11ed 0x14dc4a6400b9412))) (q (q (w 0x5e46f8a3a801f 0x13ea010c4cb007d 0x2ba2011c5510a7a 0x6c412402985ce) (w 0x154c18b84fc8037 0xc60f9870c8057 0x13ca021c04503a5 0x8540e640518776)) (q (w 0x216a02ac54700a7 0x2b6a02cc8610006 0x28bc2f9405d8b5e 0xcb433640678b5e) (w 0x7840ed406b835e 0x1ee001882680f3 0x1aa03ec45511e9 0xe64277406b8192)))) (q (q (q (w 0xe8c3d0407f873a 0x2b02040c60d0c7a 0x9cc40f408582d2 0x26601d88268127) (w 0x13ea04dc5b50e71 0x2c62a880ad8a56 0x148404d40bb8b6a 0x209c02281d0817f)) (q (w 0x33e15a8820818b 0x210a070c0c50fa5 0x16d401140eb8176 0x3ae19e80eb0047) (w 0x3163e980c5103d 0x3605e80b70019 0x1484079c053103d 0x3ee171825881ef))) (q (q (w 0x29fa07fc52300b5 0x2aa4418410384ca 0x41e2e889c4820b 0x2c1204ec09d1051) (w 0x176c593410f899e 0xae29d802a8223 0x2b4a089c5d51615 0x64404341158b4a)) (q (w 0x40e2d28102810f 0x2d4208bc41b15ed 0x10cc54f41198a4a 0x4761358b488237) (w 0x17a08fc5d3168d 0x109c3c9405f8ba6 0x7e317801e8243 0xba094c40f1189)))))) (q (q (q (q (q (w 0x17445c4402f8116 0x15e0aa8056825b 0x166c1f284f70bf1 0x16642498625088a) (w 0x47a098c5ad12fe 0x106c017411f84c2 0x4de4b88834805f 0xde0b3803701d1)) (q (w 0x4ee3a989d50e95 0x19b209fca050a25 0x2f42ea80170b1a 0x103c20587e0802f) (w 0x5164a187da8287 0x414000852109f5 0xc720aac5b50aa2 0x26ba0abc34b06fa))) (q (q (w 0x38a0adc8350aca 0x127c5274163918e 0x155c18d850082cb 0x3ec01241678b6e) (w 0x3ee20d887e804b 0x9520b4c31b06d1 0x324490416d817a 0x230c1dd83688193)) (q (w 0x111c24984f30736 0x2aa4209883082df 0x123c1e783e482e3 0x68c4bb41738b6e) (w 0x38c377810282eb 0x2aac2f7417984ca 0x28f455941878352 0x99410c85250352)))) (q (q (q (w 0x207c05f81868317 0x201425680c70046 0x9942d285c7105e 0x13644618368830f) (w 0x209424e818705ce 0xcda0c3c825000e 0x56c28f8533073a 0x61c2ef85650c76)) (q (w 0x18bc30688310cae 0x8d20b8c17107da 0x22c41fa88c90afe 0x38c34c8697122a) (w 0x9940808114830f 0x65e32688348203 0x4520b8c1711062 0x4d20ccc0c7133e))) (q (q (w 0x4d6326883502e2 0x1e5c36888b11569 0x5c62e385ef0f3e 0x20c432b81351049) (w 0xda41e7859e826b 0x68e130881e833f 0x61c07185850af5 0x6962ab8368830f)) (q (w 0x296209acaa90269 0x29920d3c5b7093e 0x162c09f41ab889a 0x152a09fc66d04a6) (w 0x163c09f41b18892 0x64c0b74017802e 0x6d64fc85ee8367 0xed401f83a30ae9))))) (q (q (q (q (w 0x1f4c0178804807f 0xfc0c1802f8fda 0x84017403f8b4a 0x20842d2803f0602) (w 0x148428081691062 0x28dc312860f09f6 0x59441684930366 0x8609a85b70aa2)) (q (w 0x18ea017c1351059 0x6440b7403f8982 0xe43f487cd026b 0x2f2c18683450076) (w 0x105c2f7879d0e66 0x227c44185a5064a 0x291c5ac8857108e 0x245c2db80b11086))) (q (q (w 0x5962498a1f0b3a 0xe43ec81350f89 0x2f2c18683450076 0x105c2f7879d0e66) (w 0x21bc43585a5064a 0x594327884b1072 0x16dc0588b591086 0x124c50f859d122e)) (q (w 0x124c52388531062 0x5c2010c021005e 0x2c606384b905a6 0x4d625c815302c5) (w 0xad44bd84931689 0xbc24980210b02 0x22c08140219062 0x106c20b87da82c7)))) (q (q (q (w 0x86011802082cb 0x2e5a00bc0bd002d 0xc9400b416f888e 0x111c57040178352) (w 0x6464708b3e82e3 0x16dc30789cf02e5 0x6945478aa282e7 0x5a624985b702d2)) (q (w 0x860108131005d 0x5e20c85d5002d 0x860aa80211051 0x20a200bc527002d) (w 0x1043df402f82aa 0x6962258a568083 0x274a0d9c0bd1481 0x12940cc41b9861a))) (q (q (w 0x6662ac850d0c82 0xff2083c4a5020d 0x17ba0ddc3cd085e 0x159c28b41bd93c2) (w 0x7062cb83fc837f 0x4be097813901c5 0x1d420e1c5cf14d9 0x28820cdc19b0622)) (q (w 0x2d455e41c78916 0x109c21187da83a7 0x170c01a81bc83ab 0x766260828883af) (w 0x4d62e680b70269 0x9e20edc0211055 0x7761e6842f0146 0x634577839b06d1)))))))) (q (q (q (q (q (q (q (w 0x2c640ee8493056e 0x7764158829085e 0x77e18b855713a5 0x840e389eb03b9) (w 0x9c5a78ab283c7 0x9dc0e681cb0a42 0x2ac21385c3042a 0x24cc41888350122)) (q (w 0xbc430a801b1042 0x4444ba81e3048a 0x78c0aa882b0fa6 0x7960aa882a8037) (w 0x44441841e783c6 0x170c41a41e983ce 0x14840dc812083d7 0x16d41fc829109f6))) (q (q (w 0x7aa090c7d30aa2 0x4840f481e712ea 0x27ac41081e303d2 0x1fdc0a9880e8243) (w 0x1e7c34e80e50076 0x20720dcc5ef157a 0x170c3ad880302a6 0x2ac06a81b90b06)) (q (w 0x54c4ac41b98b46 0x220c40e87530076 0x160c2e183dd1006 0x2640de41eb8b46) (w 0x6e412f82e303d6 0x79c4ba881f0bd2 0x68423985a316b2 0x6c4f581210936)))) (q (q (q (w 0x2660f181e903aa 0x1fb20f5c2e31009 0x97c04c81eb02a6 0x17a45ac881f0372) (w 0x7a40ea81e712ea 0x48424d81a108e6 0x1f4c0f1801b13d6 0x75c3df4099817e)) (q (w 0x27ac0d0881f106a 0x79c4ba801b16b2 0x7a40f184270b46 0x6e0c6819502a2) (w 0x48621b84c31431 0xda201ac0351695 0x71c00d89930242 0x1f4c0f38099086e))) (q (q (w 0x265c415401b817e 0xbe017882a8133 0x6e00d80210131 0xce204cc5e11279) (w 0xdf44e941a18732 0x2543f641b98702 0x16b42fa41d78206 0x125c0dc8b2e83c7)) (q (w 0x7020dcc1c706d2 0x26640dc41c18b26 0x28e20dcc43b0326 0x2af20f3c4c70306) (w 0x60c06b41e9884e 0x6c1b48121080a 0x15a090c1c70372 0x1ab44af862d03c2))))) (q (q (q (q (w 0x70c37b86f9122a 0x277c41082630432 0x1efc3f680b505a6 0x208c41a8829100a) (w 0x63425280a50fa6 0xedc2748183032a 0xdac24b83151326 0x10dc0dc801b0242)) (q (w 0x48621385ee80af 0x1da0b1c2a902c5 0x2844844077832a 0x192444340a18b7e) (w 0x7ae21c8a648387 0x1d6a0c8c2190321 0x3740a18485078a 0x20ac2f288e68287))) (q (q (w 0x7be246836883db 0xbe0988111005d 0x20ca088c2b30149 0x191c416882500ae) (w 0x7c6317864d0c9e 0x28fa0fac64b1069 0x1e4418e41f78b5e 0x13fc27d838503ee)) (q (w 0x7d20fbc5af0a72 0x154441981f70bae 0x20942d7853909f6 0x167a0fbc7d31062) (w 0x7ba0fcc3cd0b6e 0x8409e41ef8932 0x7f6412882b03f7 0x2620fcc60d03f1)))) (q (q (q (w 0x195c41641ff898a 0x20d409e81ff0407 0x7f641281fd12f6 0x20940ffc64f1069) (w 0x13b41bf8368840b 0x1594102420789e2 0x67a0fec82f03fa 0x2b0c416419f8c22)) (q (w 0x20940fd81f6840b 0x82e1988a0a8413 0x20cc106c5e103f1 0x83e3278653106a) (w 0x1484291893b104d 0x20ac10788288423 0x10ec101421b904a 0x82c1e883688407))) (q (q (w 0x82e0ef85b50662 0xda426984d505dd 0x82c20183ff07a2 0x2094329883303be) (w 0x17a412d80d3087e 0x134c1b4420b9056 0xe7c45e421d899e 0xffc46783390b3a)) (q (w 0x140c177821d0406 0x27020fec1fd104a 0x7f447188351796 0x96c06983d5063a) (w 0x20ac10d820b0bd2 0xe0c52381fe81a7 0x34c17088331796 0x81441940d3904a)))))) (q (q (q (q (q (w 0x193c3298657106a 0x5fc24b84ec83fb 0x195c419882d0876 0x25c066417f8ca6) (w 0x5fa044c2190112 0x20ac17682eb09ae 0x7dc10480d3104a 0xac41340cd8fa6)) (q (w 0x3340fe40d38a46 0x7dc10488251056 0xe841d28644819b 0x10fc19c417f8bc2) (w 0x17841b48a35021e 0x5fc0a7410f843a 0x71c500836882ff 0x20d4419882d0bc2))) (q (q (w 0x33432786530cae 0x20940fb82091056 0xeac02687d2819b 0x13540bf8196809b) (w 0xaf406687d302fa 0x5fc087819682ff 0x1a520bfc7d30a06 0x7de2c583c716f2)) (q (w 0x11f457587070561 0x7840fb894b07ba 0x86408182370502 0x1e643a6879f0cde) (w 0x16ac2f787970f06 0x128406641f78ba6 0x7fe328883283fb 0x7dc04a87ed03fa)))) (q (q (q (w 0x3440bf836b01a6 0xbc4402882b0fa6 0x49c054417f819a 0x18419c8703010e) (w 0x53c0a683ff0742 0x522043c43b098e 0x3e4182812500ea 0x3340be80f50152)) (q (w 0x1d611383d50fa6 0x5240a684d500c1 0x184092830480c3 0x110407a80a900ea) (w 0x21c416817f1062 0x5f41138503057a 0x34441580cd100a 0x1f4a043c3d50fa6))) (q (q (w 0x6d20a4c0cd158a 0x165c548414d8a46 0x53441885db0802 0xce44b6882d0756) (w 0x5240a383ff063e 0x209c2818127024a 0x9c1ea80a916f6 0x3343e9817d01f2)) (q (w 0x23fc2cb88ec824b 0x23ac4198649105a 0x34441588050bb6 0xe840a541278fa6) (w 0x13a0a3c3ff1436 0x49c4188147098e 0x49403082e7106a 0x5f441585ab0ba6))))) (q (q (q (q (w 0x1f4c06880cd100a 0x89c1ea80a90f7e 0x2a610a81ca80c3 0x1f4c066806101de) (w 0x1ae4065866480c3 0xc44187819d0282 0x40c11b804d03c2 0x53433787330a16)) (q (w 0xeac3cf87970f3a 0x20c441685230bde 0x3c4220843b004e 0x174c3df806114aa) (w 0x6b40d785ab0432 0x20ac40f8b7b104e 0x344066880502fa 0x84c020404d8fa6))) (q (q (w 0x6bc044804d00ca 0x21c08f8945103e 0x1062e980cd0fa6 0x3e457981c90bed) (w 0x9940d188310882 0x13606687d302fa 0x20c2030c2150199 0x73429085ef15e6)) (q (w 0x29cc3e9406180c2 0x21e29285ee80cb 0x207c04380651061 0x10437a879700c2) (w 0x20142e985ab009a 0x1063e980d11056 0x100c26a834f0671 0x176c3c88a6901f2)))) (q (q (q (w 0x13621a83cd02fa 0xd9c1d0810b0295 0xda2030c3fb0672 0x24ea044c4d109aa) (w 0xffc2008061069e 0xaa441981670112 0x3e43f68083046a 0x3340be8b6501ea)) (q (w 0x1863e98435079a 0x182044c53b1275 0x1e7c33785030432 0x20c410885d30bde) (w 0x1f4c0668503009a 0x13441885a504ca 0x20ac06880411052 0x201428180cd0fa6))) (q (q (w 0x27453d87ec8083 0x111c52a404d8106 0x1340668651105a 0x8442f7879f0cde) (w 0x8641ea88330ba6 0x18640280210fa6 0x20ca04ec541103d 0x24a441a86490042)) (q (w 0x32e3e9844d0b62 0x72437a811f103d 0xc1418586ed057a 0x288c41982bb009a) (w 0x3e4065882d005e 0x20c42268b6501ea 0x5f410c822700c2 0xf5406687d3100a))))))) (q (q (q (q (q (q (w 0x1694567883080c3 0x15441840cb8fa6 0x33403082650346 0x14c06640558196) (w 0x68c41880618a82 0x6a404e40ef84ca 0x8642e98325027e 0x20d2078c98f0a42)) (q (w 0x156425286370c82 0x209c192897707e6 0xaf40d4881f1422 0x22c41288253009a) (w 0x1e7c3cb86d10cde 0x20c401085ef1066 0xf5410c85d301e2 0x15405580ef0196))) (q (q (w 0x1f4c402817d0082 0x3ca07ac521019a 0x1e7c36882530352 0x174c06682110bde) (w 0x3e4568883081f3 0x15405580ef01ea 0x1043e982190196 0x3be03e88268197)) (q (w 0x8643e9866d064a 0x20d207ac1a9078a 0x288c4168649000a 0x160aa88330fa6) (w 0x5544198649026d 0x1d415e813a81f3 0x66c3308ba307ba 0x114c46b80830092)))) (q (q (q (w 0x55441985d314ce 0x6a41e2821900d6 0x2ac00285210182 0x20a42d5881f01ea) (w 0x3343e988050196 0x1260208827064a 0x20a402480f91059 0x1429f80410196)) (q (w 0x68c02080cb1052 0x1494062400580c2 0x429085230093 0x1ac002883080d7) (w 0x1602080cb1052 0x18440f81a301e9 0x17d43e94041818e 0x104032882a80c3))) (q (q (w 0x3c45684041800a 0x68c030882b018e 0x20a40d587d30b62 0x10600287d30082) (w 0x25dc19281a5104d 0x6a40cc804d103e 0x20d412982bd1066 0x2c406381010042)) (q (w 0x9143e9882b01b6 0x1b443cb812b0432 0x8442f7879f0cde 0x174c2d282651052) (w 0x19649c882680c3 0x13144cc83390375 0x442f084350326 0x20cc3e98503019a))))) (q (q (q (q (w 0x19419e85e103f2 0x17840fc8833009a 0x17bc3cf866f0432 0x174c2d282650422) (w 0x13641487d300c2 0x191c41981b9009d 0x13441a87d3019a 0x20c4002804d80c2)) (q (w 0x874538404f8082 0x2ac41a802b021e 0x47c12982bd05a6 0x6a4043879f0da2) (w 0x3343e98043103e 0x1410c85d30a06 0x1ac41582650b4a 0x10e0208831009e))) (q (q (w 0x16742b48339080d 0x1862f0863f0c82 0xd8425080df1065 0x2ac43f6814115d6) (w 0xdac0fb8095012e 0x184262821d105a 0x2ac06181330272 0x17bc3cc850305e2)) (q (w 0x169413288270a46 0xb4c41a82bd0ba6 0xa440c281d680cb 0x207c10a89030612) (w 0xaf403282530352 0x1410c80cd0fa6 0x1b44027806b1056 0x148c2f7879f0cde)))) (q (q (q (w 0x16941328043104e 0x162e980411062 0x47c027c0fd103d 0x1e7c36880cd000a) (w 0x10c41385230bde 0x10441885a504ca 0x7c441a40058ba6 0x10a44148827041a)) (q (w 0x20ac0dc882d083e 0x10606687d30042 0x2702021c5210091 0x6840dd40498082) (w 0x19619e84231052 0x13c40328a39104d 0x3343e98193098a 0x20d400885e10812))) (q (q (w 0x10441985030092 0x12441d8836880cb 0x1d627684f10912 0x13041b484911321) (w 0x20d203ac0750992 0x64c03a80958c8e 0x105c414882d104e 0x194415806b0826)) (q (w 0x3343e980411066 0x1f4a032c0050812 0x11c408d4097931a 0x167c475861306ce) (w 0x20ac2d883cd0bb6 0xcf420e84111052 0x285c41440b18812 0x209c54b882b0816)))))) (q (q (q (q (q (w 0x140c04b882d0162 0x10240328831139a 0x25cc4114005800a 0x20cc003809480cb) (w 0x3344cb882b0042 0x19441887d31046 0x2c601089c0812f 0x265c41580651062)) (q (w 0x144118007106a 0x382002c0cd0fa6 0x128a060c81f0a86 0x68438881c1115a) (w 0x131427884ed06fe 0x33404f843b0326 0x208419e80110fa6 0x64c54040c39066))) (q (q (w 0x30c41381ff105a 0x140c4198647106a 0x27c414806b1056 0x1441087d3019a) (w 0x1403889c7018b 0x20aa063c7d3019a 0x27c4148acb01f2 0x33403880c51062)) (q (w 0x20b400288210fa6 0x1f43e94005818e 0x1c44e040c5904e 0x3143268830818f) (w 0x33403881fe818b 0x2dec17f81ca8197 0x47c055881f008a 0x3343e982bd04a2)))) (q (q (q (w 0x872022c2190ba6 0x1b4402287a103be 0x20ac08a85e10f3e 0x194441980210082) (w 0x209c02180cb04ca 0x3340628835000e 0x10403e88308083 0x25e2020c7d3104e)) (q (w 0x47c3df82bd031e 0x1b44054881f0072 0x4540a6879f004e 0x10a429185a504ca) (w 0xc8c1d489711062 0x1c2e980050082 0x20aa022c0cd0fa6 0x1f628180c300d6))) (q (q (w 0x10403e89711061 0x27c41480cd00e2 0x1063e980451042 0x65a022c0c70199) (w 0x78c415407d8082 0x1f4c32488330042 0x10441a807d1062 0x71401c87be8083)) (q (w 0x2d6410082170352 0xaf456b8309103e 0x1e1433187b50c72 0x288c29081930f0e) (w 0x156c2e580cd0fa6 0xbc41985ff000a 0x272017c041105a 0xffa01cc52100be))))) (q (q (q (q (w 0x12d425d882b01a2 0xbc01c407d894a 0x1f42ad83231446 0x140c1c4833d0672) (w 0x14020882d08a6 0x289c41a402f8fa6 0x20b43e98065005e 0xbe3e980ef0082)) (q (w 0x20aa01cc0490229 0x156c02f832b03e2 0xe43cb87830182 0x209c0028045012e) (w 0xe601788310086 0x1ac41584c50581 0xe441a80751052 0x20b40c9882708a2))) (q (q (w 0x20c43e980cd0082 0x1c441034039805e 0x5d2021c43b098a 0x201405582e7099a) (w 0x45402680550f2e 0x105c414809f1042 0x1c021882b00d6 0x334020882d0326)) (q (w 0x20c429183230fa6 0xe419e8339005e 0x1628180050712 0x2c441581b91381) (w 0xbc4188005106a 0x3343e98041105a 0x1e0c98074800b 0xbe1b38365033d)))) (q (q (q (w 0x24403989191041 0x208201cc0dd0106 0xe604880390b72 0x684020c1831329) (w 0x10e20083fd01ae 0x1d2022c4950141 0x1fc19b40498886 0x12442448368809b)) (q (w 0xe7c172864080ab 0x13142f083390086 0x140424b831c8087 0x28a202fc5b507f2) (w 0xec5a6406b885e 0x1f610c8a6a80eb 0x1fe2d8849507c9 0x228203ac27300e9))) (q (q (w 0x2d4a04bc1550b4e 0x28bc28e409f8782 0xcd40df40a18a56 0x3062ee897e8163) (w 0x30e01d842d0379 0x2d0a028c49100a1 0x12fc51a40c5871e 0x32e19987e4818f)) (q (w 0xda068c03b02c1 0xf0402040db80de 0x169c20587548083 0x10f42a540df8956) (w 0x14ec1dc8a2481c3 0x2c62f280b081e3 0x22ba07ac3a500c5 0x134c04c40f9917e))))))))) (q (q (q (q (q (q (q (q (w 0x14ac05840998ad2 0x23c0a083d88163 0x40610b8b72811f 0x40e17382e501ad) (w 0x1fea085c8890fb9 0x20c2087c7df0116 0x2ec419411b812a 0x49632388308177)) (q (w 0x2522093c6491059 0x10b443c412b87a2 0x3ee07d888f02ca 0x4ce3ee81550fbd) (w 0x20b426280550f1d 0x27bc19a88270852 0x144178565135a 0x20b209bc4090fa6))) (q (q (w 0x37421581031372 0x40e20483cd026e 0x1441389ef105d 0x40c41484270846) (w 0x4de002805a8207 0x47402741398c5e 0x148c2f7879f0da2 0x168c2e4822b105e)) (q (w 0x297c40f404f84de 0x21c07b411d823a 0x47437a87970242 0x13c41389ef105e) (w 0xaf42d1813904de 0x208c2e482e7100a 0x38a027c10305ca 0x904005808302a6)))) (q (q (q (w 0x1a7403e88210b7e 0x148c2f7879f0da2 0x2d413785c905e2 0x209c2d0800b80b6) (w 0x18bc10680891066 0x1684317800a80fb 0x56a005c0211066 0x22441340878a66)) (q (w 0x1f4415800b01ef 0xaf43178829026e 0xb9441182e7100a 0x20bc29280f28017) (w 0x20ac000852102b6 0x2e317800b009e 0x209c41680070fa5 0x105c209841b1052))) (q (q (w 0x1024081882b081a 0xcc407c40078016 0x10dc27481ef0ad2 0x2df2005c3bd098a) (w 0xf72027c5510a76 0x4ac1e183690aaa 0x1f60aa882b0b3e 0x3e6170804f1065)) (q (w 0x209c21685b500f9 0x18ea03ec0390b46 0x195c417882d098a 0x168c13e81210b8a) (w 0x1f43a68799017e 0x178410680991052 0x4f430680211056 0x1f6066882501f2))))) (q (q (q (q (w 0x25a047c08f07b5 0x16b400740978b46 0x2fe06e80fa801f 0x76200bc26b002d) (w 0x111403f40f98c22 0x32e21b80ca80ff 0x322035c3cd00d5 0x123c0b940c98baa)) (q (w 0x40e2d1812081f7 0x62a03ac42500e9 0x98c0d9411d8ba6 0x4ae13181908243) (w 0x50a09bc5a303d1 0x28dc02f4139811a 0x10e021833a80bf 0x270209dc5ed0001))) (q (q (w 0x64c160413d82aa 0x5060aa8832827f 0xfa043c13d010d 0x4f441a403f8c22) (w 0x50e2468a74827b 0x48c30e837b1601 0x1cfc0048109075e 0x1db43b9812d0d42)) (q (w 0x44c009830d0ed6 0x141c2828353097a 0x28ec013831f071e 0x1a7435588b1022e) (w 0x1d3c0ae81530da2 0x284c3ad87530e96 0x1fb42428015011a 0x17ac04b85c709b6)))) (q (q (q (w 0x4290840d078a 0x18bc1de833d0276 0xef40a1882f017a 0x4f4260845f010e) (w 0x1f4a004c653104a 0x2417084c1027e 0x208c0aa8833027a 0x4f407c807c8013)) (q (w 0x2a741b440098012 0x429080f10012 0x8541704009906a 0x191c40f80090282) (w 0x149441740098282 0x2604380010012 0x209a009c00700f9 0x24317801581fe))) (q (q (w 0x14c42340878002 0x191c43a88830a52 0x429081550efe 0x5544198009010e) (w 0x39c05c806e8003 0x1bc057408781d2 0x21c019802d0cd6 0x98c2d48234805b)) (q (w 0xaa446840338432 0xa04128406f8b52 0x14b447340878506 0x103c3ad408d8bca) (w 0x4342428145078a 0x6a406240978fb6 0x28ec1fa848108ee 0x22c41ee80c904a6)))))) (q (q (q (q (q (w 0x1a6434b874d0dea 0x2f42ea840f078a 0x2be04882190b4e 0x25a05cc183101d) (w 0x22042d380b702a6 0x8d204bc0dd02aa 0x31610c8251136a 0x1d6a064c49509d9)) (q (w 0x15da074c5ab04e6 0x1b92078c57509ee 0x2ca07fc4770902 0x41c27740b382b2) (w 0x2b62dd80ac820f 0x144a084c0ab026d 0xf0c2c58253140e 0x1924446410d8b1e))) (q (q (w 0x45e53b84588227 0x90447a84490221 0x20842d98827047a 0x2f4062411181de) (w 0x92062c2630baa 0x19bc06288230bba 0x20cc4a987530da2 0x20ac2d5809102aa)) (q (w 0x285c47a843d1052 0xfd40978030804b 0x2cfc15380df04a6 0x86401980bd0baa) (w 0x1a7436883c508fa 0x1d2c45887530cde 0xc62d5809112a6 0x9607780250221)))) (q (q (q (w 0x220a014c4d70051 0x25c444140c58c92 0x31206fc0250c92 0x14e439c40c595b2) (w 0x942d780df1102 0x21dc3ca8878804b 0x285c4c3888481bf 0x1024210841501be)) (q (w 0x25c43f44025804a 0x37e09988330c92 0x1f6c1ea88f5087a 0x1f72091c0ef004a) (w 0x943ed8123142e 0x11144e6402581de 0x944b7882c8247 0x25cc42d4025904e))) (q (q (w 0x176c0908878825b 0x151c55f894f10b6 0x19240148882825f 0x203c2f9887b0b2a) (w 0x21e405a85db03d6 0x22c131812101c6 0x1bc434d812f1102 0xa62a385f90812)) (q (w 0x1bc090caa91101 0x216c13182190052 0x1162014c151164a 0x253c2cc85db034e) (w 0x255422c412f8bf2 0x312099c5470bf2 0x4bc44081330b62 0xa43fb818d10f6))))) (q (q (q (q (w 0x62449f40298a8e 0x1a6c03780e70fee 0x94c37b86f9122a 0x54410c80bd0352) (w 0x21e443e812d0ba2 0x20ec2d887950a62 0x31620480290126 0x21e422c80970171)) (q (w 0xa40498a7710ee 0x63408b4029818a 0x262c06280290fee 0xa609080ef004a) (w 0x20fc41b80311079 0x1f0a04bc0931082 0x1a740b680850302 0x254c1e2875301d2))) (q (q (w 0xbc4048803108fa 0x21a2042c5a902a2 0x121407680af0972 0x103c09480e301d2) (w 0x340a88091078a 0xaa4169812a815f 0x60c3fc88110116 0x221c42e888b031a)) (q (w 0x20a2057c5a9015e 0x21601280af010a 0x25c04281130471 0x2a5c20485c11066) (w 0x23d44b785f312e2 0xbc44b985af142e 0xa455480930a8a 0x221c1318138810b)))) (q (q (q (w 0x54402c888d001a 0x204a006c6490b52 0x22143fd88b702ee 0x3b2049c15110be) (w 0x5441788031116e 0x162018c1c304c6 0x3404980310c92 0x15e401e8572801b)) (q (w 0xc4b9800c8063 0x152c20480e10362 0x154410a8030801b 0x18bc0068833001e) (w 0xa40428545004a 0x8e40aa888a801b 0x172007caed16ba 0x254c3a9869d151a))) (q (q (w 0x224c445889b0122 0x16a42a584090006 0x6c42a2800f1066 0x214006897101c2) (w 0xe01281510052 0x23d421e80df11b5 0xc3ed85eb142e 0x322001c11101de)) (q (w 0x7cc03c400d831a 0x3e1298251010e 0x96278846f09e5 0x2641480091055) (w 0xb9407c8a4906d1 0x6c04a88328053 0x941b440298052 0xc60638368804b))))))) (q (q (q (q (q (q (w 0x1da01ec53303d9 0xac0144059842e 0xe8c28d4029904e 0x17605e8a0c8057) (w 0x98c07186ef0065 0x1de15988208067 0x1e62ca859d07d1 0x2082042c5c903a5)) (q (w 0x12540534045808a 0x24e2ca8500810f 0x28a04bc2411041 0x16f441040a3844e) (w 0x2be2d98820814f 0x208205cc5bf1041 0x240441040c592fa 0x32611381dc818f))) (q (q (w 0x152043c227010d 0x25a06fc3190862 0x2ac08e80e50106 0x50204bc3ff0382) (w 0x386000882d0ca2 0x217a073c27f103d 0xda202ec16d00ba 0x2f401940e9879e)) (q (w 0x45448388e48067 0x54c368800e817b 0x2f404287710f3e 0x86405a826f022a) (w 0x2644918368801f 0x71c1de8835098a 0x15a042c1db086e 0x15e0ed80850c5e)))) (q (q (q (w 0x2fc0bc8187111d 0x98c02b82910262 0x60c122805d02a2 0xe6c25284c30b02) (w 0x20c249878b0926 0x1ffc09a8818810b 0x98c0bc88a3111e 0x84087409982a2)) (q (w 0x20409880bf0132 0x18a402e829105fa 0x166c2ce83c3079a 0x6340c1808507ce) (w 0xbc426d82450736 0x124c0b885b700ae 0x17421781da80bb 0x3405183e680bb))) (q (q (w 0x1f7c26183cd085e 0x16dc0b8805d0042 0xc745e5405d8926 0x17402b83630103) (w 0x2160dc81da80bb 0x2660758057104d 0x2f621781c702d1 0x41205fc9d11061)) (q (w 0x2fc0ed40998132 0x17ac211810a817f 0x3ac0ea887681d7 0x1854007880481d7) (w 0x16942e4809905e2 0xf6a007c091017e 0xc2a076c47313ea 0x3b41fc84ef0ae2))))) (q (q (q (q (w 0xa440078183098e 0x1e7c337862d0122 0x9942f787990e9a 0x2fc04c85a50b92) (w 0x3ac41481e50fa6 0x3e04280bf00ae 0x3c01080bd1055 0x502007c07100ba)) (q (w 0x14a407940578c92 0x14417405d8a42 0x17602e8826800b 0x20c406e899b0009) (w 0x216325883280e3 0x20c204cc3bf104d 0x1f417740bd92e6 0x130c1b440bf84b2))) (q (q (w 0x43453c40eb897e 0x13ec0758593014e 0x174c186853b062e 0x1e5c368874d0f06) (w 0x40c213879f0f32 0x20bc2e981a90a4a 0x20a42d383ed007a 0x25bc41840ed81be)) (q (w 0x2d6440f80ed01df 0xc6c075809681db 0x25e5ac881f085e 0xd84372806d0059) (w 0x20a418e8b6706d6 0x26c44178119012e 0x2da41a2838b063e 0x1a74331874d0e66)))) (q (q (q (w 0x17bc3cf87990f3a 0x17242d0842d0a52 0x209c01d89d11062 0x136c186881f01da) (w 0x64418402d96b2 0x209c00b882f1336 0xe8c02a406d903e 0x1a60808069013e)) (q (w 0x20ac03680890011 0x25e46681f48013 0x20ac036800901dd 0x10dc20280308013) (w 0x39c1a681d08063 0x11cc25183c90e22 0x13a40a880730156 0x1784540800b0062))) (q (q (w 0xef421b80df061a 0x1421380eb01ba 0x2092005c3ed007a 0xc6073827d00a6) (w 0x20cc418800b0129 0x13c18b89d10a76 0x46a005c0df1052 0x244084403d93a2)) (q (w 0x165c053840702a2 0x25ac19c84ef1052 0xd8c1c1837d0636 0x2c41385230062) (w 0x2744418882f0b8a 0x1f2018c4c50bc2 0xf3421781bb0086 0x17842628031063a)))))) (q (q (q (q (q (w 0x3744e888310016 0x26c01e88328063 0xf41158030807b 0x55c2b680ac8063) (w 0x17944d88519125a 0x334002843b0326 0x24c2018c0310fa6 0xb44f188230156)) (q (w 0x2d6427b85210b42 0x10b429e881f0076 0x17140058827000a 0x20c4018852b105e) (w 0x324067403d93a2 0xf4419805f01f6 0x343df87ed02ba 0x13dc00583ed00d2))) (q (q (w 0xc4295800501ba 0xc6c075842f07aa 0xf41078824807b 0xd8201ec9d11062) (w 0x23c5b380ff01b6 0xf7c1e386e48087 0x10c4198039006e 0x6c0078822806f)) (q (w 0x2cc3d78804801f 0xb407f8ba31046 0xdc412800f1066 0xd141c58329011e) (w 0x1a743a6873316d2 0xdac3cf87990f3a 0x20a418e85a30206 0xec21685c5007a)))) (q (q (q (w 0x207c5ac8005105e 0x148429e852b09ee 0xc344e888310062 0x2e005882709b6) (w 0x2200dc1831509 0x3645cc882301fa 0x20cc00582f10036 0xb60b787d3001e)) (q (w 0x15a427882ff01e1 0xf8c02a84c91492 0x11c054402d805a 0x1441180dd0012) (w 0xf041b4803f01f2 0x2c01683b5077a 0xb600788330636 0x2441186470179))) (q (q (w 0x37402381cf0063 0x15b42b88acd000a 0x3c419800b16be 0xf041de802d106a) (w 0xf629c8124806f 0x20d40078833006e 0xc44194037805a 0xf4029800b001e)) (q (w 0x152018c00f1066 0x13cc278892d0056 0x1f4c00284470326 0x3c419803d0062) (w 0x3e01b802d106a 0x209429c809b0109 0x8446e402b801e 0x8401588308043))))) (q (q (q (q (w 0x86007800b1056 0x20d409181fb1061 0x20ac00788250042 0x24411400f8016) (w 0xcf44c4807b0bba 0x14e42d7896b063a 0x20c44cd80050282 0x20ac00788290002)) (q (w 0x20cc09380098016 0x42005c5210136 0x26c419800f8012 0x195441240218a42) (w 0xcf4016c0030057 0x244168031863a 0x16bc4b5809b1066 0x8629080211062))) (q (q (w 0x149c40f80530055 0x16c0108089104e 0x148404d88330016 0x207a005c009105a) (w 0x25cc0298823002e 0x255c4158655104a 0x244168089104e 0x20cc4cd882f000a)) (q (w 0x20cc01885390136 0x14e42d7809b12d6 0x16a010c009105a 0x2092015c5c30b8a) (w 0x30c3f6816b149e 0xe0c073803901a2 0x2040028827103e 0x2ec02780230aa2)))) (q (q (q (w 0x24416830d1066 0x20a42d1802b0016 0x20b432880211062 0x2e01088310012) (w 0x3e010800f1061 0x20cc0ed820d032d 0x24416800b001e 0x2f2c004c0211062)) (q (w 0xf0402c400b9066 0x8610a881e801f 0x12a011c53d103d 0x1944005402b836e) (w 0xde329800a8063 0x10bc051808707c9 0x2a01cc5bb00d6 0x29c27f403d8c8e))) (q (q (w 0x10e3298830807f 0x12023ca771061 0x242dd84ff0a56 0x14a407b404b81ba) (w 0xfe011803e809f 0x15b401240538012 0x64c27e8aad0aa6 0x334046852b0162)) (q (w 0x4415843b000a 0x3740048031105a 0x6038804b1052 0x2ac3238b991069) (w 0x1944416802900ea 0x1a74412800b1046 0x1f4c13981030f3e 0x257440240058002)))))))) (q (q (q (q (q (q (w 0x6a408f89ff057a 0x1e7c36880050432 0x20c429285c50206 0xa4400087d304e6) (w 0xaa43f682a1104a 0x14e403340258016 0x2fc06a89328053 0x208c00285e905e2)) (q (w 0x14942e287710432 0xa44188025084e 0x43e980910012 0x20c400c800a800b) (w 0x16002882f1336 0x20d407580070c7d 0x19443238825105a 0x154c418800b0ca6))) (q (q (w 0x13fc27e85950b5e 0x140048023145e 0x660048028800b 0x9600c80311061) (w 0x6600580190085 0x241e680010071 0x144148025105a 0xe6c0748aa0800b)) (q (w 0x2424a818d00a2 0x2dc0a98186804b 0x191c41a84cd100a 0x1294002882b0836) (w 0xaa400087d30116 0x5c04e40398016 0x20bc2cd88230be2 0x16c450e80030182)))) (q (q (q (w 0x43e980091336 0x20c413b80388097 0x9405187ed0096 0x1441580010fa6) (w 0x13c404c87be804b 0x1dc40a8815d0a46 0x20bc41182190066 0x191c41a863b0512)) (q (w 0xaa441885c70836 0x1fb403c804b0116 0x2c012800d0146 0x20ac00087d30012) (w 0x166c531400d800a 0x20c42d88a1d004b 0x2400580a30ca6 0xce00688250002))) (q (q (w 0xcc2d8802500fd 0x3441280430012 0x6c41a400d8016 0x13fc280856f0c8e) (w 0x209400580090b76 0x342228831006e 0x191c00a8ab2804b 0x171c00087d30016)) (q (w 0x15da00ac0051056 0xf0400780f50046 0x9c01d87bf0042 0x1a7407180e502b2) (w 0x201405b80150f3e 0x20ac01b8825004a 0x110c4138409000a 0x34222883104ee))))) (q (q (q (q (w 0x20ba010c0010fa6 0x1404050856f020e 0x16ec1f583c309fe 0x6343cb804d1162) (w 0x144158009002a 0x20c422188270812 0x1fb4041800d088a 0x43e980210116)) (q (w 0x1114418800b05c2 0x15340494021801a 0x208c2c482890c42 0x19bc3d6816300de) (w 0x20d400a879f0f32 0xaa43298647104a 0x11cc24a84e70fda 0x111441882770042))) (q (q (w 0x2400684090886 0x2c2d480010fa6 0x34018882c801b 0x560148830801b) (w 0x20aa006c009001a 0x34414800501c2 0x192002c009002a 0x209c00087d3002e)) (q (w 0xfc4cd882f12de 0x20d2006c0050012 0x2bc04e88f700ae 0x56006882d000a) (w 0x5400b80c71045 0x43e9833d08b2 0xfb44cd882f000a 0x20b4016800d07aa)))) (q (q (q (w 0x14a006c00b001a 0x25c4124015800a 0x5c41380030892 0x43e9800b002a) (w 0x266c4178005015e 0x20c4032800d1052 0xc023882a8007 0x28d406983688007)) (q (w 0x79c21b882f01ae 0x17842628a490196 0x191c412883500ba 0x1f4c00489e30ca6) (w 0x91400585a10002 0x252006c0030b92 0xc005850300c2 0xaf4263882503ce))) (q (q (w 0x20bc4f68094802b 0x2ac001800b002a 0x3405a8805098e 0x5600087d3057a) (w 0x167403084371371 0x178432089830aca 0x131c00a82c7106a 0x3405580b5100a)) (q (w 0x3600087d3057a 0x25417389ed00c1 0x131c00c882503ce 0x22d405580b5100a) (w 0xc00580010fa6 0x6a401f400d801a 0x6601e8002802b 0x3400280090029)))))) (q (q (q (q (w 0x15940098640801b 0x20d4262800d105e 0x2092006c0030032 0x191c41a86531346) (w 0x208c2f480030016 0xec01f400d801a 0x1400087d30012 0x10dc1ac4013801a)) (q (w 0x240098827077a 0x209a006c00d004e 0x109c216882901be 0x4e00180010fa6) (w 0x4c006827f007d 0x1400087d30006 0x14062400d8012 0x1dc052801c8027))) (q (q (w 0x141ea80010026 0x4e005800305c2 0x209440280410f7d 0x1fb40af815302ba) (w 0x4c414842f008a 0x1400087d3001a 0x3600580030022 0x65400780490055)) (q (w 0x201403180350f7e 0x1541b483bb0036 0x106c01780071492 0x43e9800d1056) (w 0x1400988290172 0x19444168653104a 0xc0058647106a 0x191c41a85e3003e)))) (q (w 0x17bc3cf869d0ca6 0x106c0098829009e 0xfc13f800b0b42 0x43e98009000a) (w 0xc006882b0b8e 0x7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,153),(1,183),(2,53),(4,197),(6,215),(9,85),(11,3800421132487614603289),(31,13153763368),(68,1745097),(92,16443416628),(189,16376455364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1885779 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (w 0x208c00b817b105d 0x22401f88270006 0x20ac00988290172 0x43e98005001a) (w 0x12 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h64 h81 h92 h114 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1885779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3959,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1182,Z2219,(R u57 Z3111 57)⟩,⟨⟨Z429,Z4112,Z429,Z429⟩,(R u21 Z1449 21),Z2346,Z3390⟩,⟨Z622,Z1646,(R u114 (R (R Z2592 u82 82) u113 113) 114),Z3601⟩,⟨Z811,(R u101 Z1934 101),(R u57 Z2918 57),Z3774⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u81 Z3984 81),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1251 57),Z2236,Z3183⟩,⟨⟨Z504,Z4165,Z504,Z504⟩,Z1513,Z2375,Z3443⟩,⟨Z695,Z1770,Z2647,Z3642⟩,⟨Z941,(R u101 Z1997 101),(R u57 Z2947 57),Z3865⟩⟩,⟨⟨⟨Z184,Z4025,Z184,Z184⟩,(R (R (R Z1338 u82 82) u89 89) u92 92),Z2259,(R Z3261 u128 128)⟩,⟨Z528,Z1556,Z2411,Z3495⟩,⟨Z747,Z1822,(R u114 Z2688 114),Z3675⟩,⟨Z1011,(R u120 Z2057 120),Z2999,Z3901⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),Z4056,(R (R (R Z349 u67 67) u69 69) u87 87),(R (R (R Z349 u67 67) u69 69) u87 87)⟩,Z1396,(R u37 Z2278 37),Z3321⟩,⟨Z567,Z1579,(R u64 Z2445 64),Z3534⟩,⟨Z790,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2829 u53 53) u56 56),Z3742⟩,⟨(R u21 Z1081 21),Z2143,(R u121 Z3037 121),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3964,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1193,Z2223,(R u57 Z3124 57)⟩,⟨⟨Z469,Z4121,Z469,Z469⟩,(R u21 Z1462 21),Z2356,Z3413⟩,⟨(R Z644 u5 5),(R (R Z1657 u92 92) u128 128),Z2606,Z3606⟩,⟨Z817,Z1958,(R u57 Z2925 57),Z3817⟩⟩,⟨⟨⟨Z148,(R u81 Z3996 81),Z148,Z148⟩,Z1291,Z2240,(R Z3207 u128 128)⟩,⟨(R (R Z510 u66 66) u73 73),Z1519,Z2387,Z3449⟩,⟨Z723,Z1775,Z2667,Z3649⟩,⟨Z945,Z2016,(R u57 Z2953 57),Z3871⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4034,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1355,Z2263,(R u64 Z3267 64)⟩,⟨Z532,Z1561,Z2416,Z3501⟩,⟨Z771,Z1844,(R u120 Z2692 120),Z3696⟩,⟨Z1034,(R u57 Z2074 57),(R u57 Z3003 57),Z3909⟩⟩,⟨⟨⟨Z370,Z4064,Z370,Z370⟩,Z1401,(R u37 Z2290 37),Z3326⟩,⟨Z591,Z1598,(R Z2482 u128 128),Z3559⟩,⟨Z795,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2840 120),Z3749⟩,⟨Z1102,Z2167,(R u121 Z3041 121),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3970,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1206 u56 56),Z2228,(R u121 Z3143 121)⟩,⟨⟨Z475,Z4131,Z475,Z475⟩,Z1500,Z2366,Z3425⟩,⟨Z681,Z1727,Z2616,Z3613⟩,⟨Z821,(R u37 Z1970 37),(R u57 Z2929 57),Z3833⟩⟩,⟨⟨⟨Z155,(R u81 Z4012 81),Z155,Z155⟩,Z1309,Z2251,(R u64 Z3219 64)⟩,⟨Z516,Z1524,Z2394,Z3469⟩,⟨Z735,Z1796,(R u120 Z2678 120),Z3656⟩,⟨(R Z959 u17 17),Z2042,(R u121 Z2975 121),Z3880⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4043,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1364,Z2267,(R u64 Z3276 64)⟩,⟨Z545,Z1571,Z2421,Z3515⟩,⟨Z777,Z1865,(R u120 (R u114 Z2790 114) 120),Z3713⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),(R u121 Z2102 121),(R u57 Z3013 57),Z3919⟩⟩,⟨⟨⟨Z376,Z4076,Z376,Z376⟩,Z1407,(R u101 Z2316 101),Z3341⟩,⟨(R Z612 u92 92),Z1606,(R Z2486 u128 128),Z3569⟩,⟨Z802,(R u37 Z1910 37),(R u120 Z2901 120),Z3756⟩,⟨(R u21 Z1133 21),Z2191,(R Z3099 u128 128),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3978,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1239 57),Z2232,(R u64 Z3162 64)⟩,⟨⟨Z480,Z4139,Z480,Z480⟩,Z1507,Z2370,Z3433⟩,⟨Z690,(R u114 Z1752 114),(R (R Z2642 u83 83) u113 113),Z3635⟩,⟨Z894,(R u101 Z1985 101),(R u121 Z2935 121),Z3859⟩⟩,⟨⟨⟨Z160,Z4019,Z160,Z160⟩,Z1314,Z2255,Z3237⟩,⟨Z520,Z1545,Z2401,Z3488⟩,⟨Z743,(R (R Z1814 u67 67) u97 97),(R u120 (R u114 Z2684 114) 120),Z3665⟩,⟨Z990,(R u120 Z2049 120),(R u121 Z2979 121),Z3895⟩⟩,⟨⟨⟨Z309,Z4050,Z309,Z309⟩,(R (R (R Z1389 u83 83) u89 89) u92 92),Z2271,(R u64 (R Z3288 u56 56) 64)⟩,⟨(R (R Z560 u67 67) u73 73),Z1575,Z2428,Z3522⟩,⟨Z782,Z1870,Z2806,Z3721⟩,⟨(R u21 Z1050 21),Z2138,(R u121 Z3027 121),Z3925⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4104,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1411,Z2336,Z3372⟩,⟨(R Z616 u92 92),(R u64 Z1626 64),(R u114 (R Z2588 u113 113) 114),Z3578⟩,⟨Z807,(R u37 Z1914 37),(R (R u120 Z2911 120) u128 128),Z3765⟩,⟨(R u21 Z1143 21),Z2195,(R (R Z3103 u92 92) u128 128),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3960,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1187,Z2220,(R u57 Z3112 57)⟩,⟨⟨Z459,Z4113,Z459,Z459⟩,(R u21 Z1452 21),Z2347,Z3399⟩,⟨(R Z640 u5 5),(R (R Z1654 u92 92) u128 128),Z2594,Z3602⟩,⟨Z813,(R u101 Z1936 101),(R u57 Z2921 57),Z3784⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u81 Z3986 81),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1254 57),Z2237,Z3204⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4166,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,Z1514,Z2380,Z3445⟩,⟨Z696,Z1771,Z2655,Z3644⟩,⟨Z942,(R u101 Z1998 101),(R u57 Z2949 57),Z3866⟩⟩,⟨⟨⟨Z185,Z4027,Z185,Z185⟩,(R (R Z1339 u82 82) u89 89),Z2260,(R Z3262 u128 128)⟩,⟨Z529,Z1558,Z2413,Z3496⟩,⟨Z748,Z1839,(R u114 Z2689 114),Z3689⟩,⟨Z1013,Z2064,(R u57 Z3000 57),Z3902⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),Z4058,(R (R (R Z352 u67 67) u69 69) u87 87),(R (R (R Z352 u67 67) u69 69) u87 87)⟩,Z1397,(R u37 Z2284 37),Z3322⟩,⟨Z588,Z1585,(R u64 Z2451 64),Z3543⟩,⟨Z791,(R u101 Z1889 101),(R (R Z2830 u53 53) u56 56),Z3743⟩,⟨(R u21 Z1082 21),Z2154,(R u121 Z3038 121),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3965,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1194,Z2224,(R Z3129 u53 53)⟩,⟨⟨Z471,Z4123,Z471,Z471⟩,(R u21 Z1464 21),Z2358,Z3417⟩,⟨(R (R (R Z669 u69 69) u73 73) u93 93),(R (R Z1658 u92 92) u128 128),Z2610,Z3609⟩,⟨Z818,(R u37 Z1959 37),(R u57 Z2926 57),Z3823⟩⟩,⟨⟨⟨Z149,(R u81 Z3998 81),Z149,Z149⟩,Z1294,Z2242,(R Z3208 u128 128)⟩,⟨Z512,Z1520,Z2388,Z3458⟩,⟨Z724,Z1782,(R u120 (R u114 Z2674 114) 120),Z3651⟩,⟨Z946,Z2029,(R u57 Z2956 57),Z3872⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4035,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1358,Z2264,(R u64 Z3268 64)⟩,⟨Z533,Z1565,Z2417,Z3503⟩,⟨Z772,Z1845,Z2693,Z3707⟩,⟨(R (R (R Z1036 u82 82) u83 83) u92 92),(R u57 Z2080 57),(R u57 Z3010 57),Z3916⟩⟩,⟨⟨⟨Z371,Z4067,Z371,Z371⟩,Z1402,(R u37 Z2296 37),Z3327⟩,⟨Z592,(R (R Z1600 u87 87) u93 93),Z2483,Z3560⟩,⟨Z796,Z1905,(R (R Z2858 u87 87) u117 117),Z3752⟩,⟨(R u21 Z1130 21),Z2168,Z3052,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3971,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1225,Z2229,(R (R Z3155 u93 93) u117 117)⟩,⟨⟨Z477,Z4132,Z477,Z477⟩,Z1501,Z2367,Z3427⟩,⟨Z684,(R (R Z1735 u33 33) u50 50),Z2618,Z3619⟩,⟨Z822,(R u37 Z1971 37),(R u121 Z2930 121),Z3835⟩⟩,⟨⟨⟨Z156,(R u81 Z4014 81),Z156,Z156⟩,Z1310,Z2252,(R u64 Z3221 64)⟩,⟨Z517,Z1538,Z2395,Z3470⟩,⟨Z736,Z1799,(R u120 Z2679 120),Z3658⟩,⟨(R Z960 u17 17),(R u120 Z2043 120),(R u121 Z2976 121),Z3881⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4047,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1365,Z2268,(R u64 Z3277 64)⟩,⟨Z548,Z1572,Z2425,Z3517⟩,⟨Z778,Z1867,(R u120 (R u114 Z2791 114) 120),Z3715⟩,⟨(R (R Z1040 u83 83) u92 92),(R (R Z2112 u73 73) u97 97),(R u57 Z3014 57),(R u81 Z3921 81)⟩⟩,⟨⟨⟨Z377,Z4077,Z377,Z377⟩,Z1408,Z2329,Z3351⟩,⟨Z613,Z1609,(R Z2487 u128 128),Z3570⟩,⟨Z803,(R u37 Z1911 37),(R (R u120 Z2907 120) u128 128),Z3757⟩,⟨(R u21 Z1140 21),Z2192,(R (R Z3100 u92 92) u128 128),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3979,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1242 57),Z2233,Z3168⟩,⟨⟨Z497,Z4140,Z497,Z497⟩,Z1510,Z2371,Z3437⟩,⟨Z692,(R u114 Z1755 114),(R (R Z2643 u83 83) u113 113),Z3637⟩,⟨Z897,(R u101 Z1986 101),(R u121 Z2937 121),Z3862⟩⟩,⟨⟨⟨Z161,Z4022,Z161,Z161⟩,(R (R (R Z1335 u82 82) u89 89) u92 92),Z2256,(R Z3258 u128 128)⟩,⟨Z521,(R (R Z1551 u86 86) u93 93),Z2402,Z3489⟩,⟨Z744,(R (R Z1815 u67 67) u97 97),(R u120 (R u114 Z2685 114) 120),Z3666⟩,⟨Z992,(R u120 Z2051 120),(R u121 (R u114 Z2980 114) 121),Z3896⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4053,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1390 u89 89) u92 92),Z2272,Z3317⟩,⟨(R (R Z564 u67 67) u73 73),Z1576,Z2435,Z3524⟩,⟨Z785,(R u37 Z1873 37),Z2823,Z3722⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2139,(R u121 Z3028 121),Z3928⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4105,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1412,Z2340,Z3375⟩,⟨(R Z617 u92 92),Z1627,(R u114 (R (R Z2589 u82 82) u113 113) 114),Z3579⟩,⟨Z808,Z1931,(R u57 Z2914 57),Z3767⟩,⟨(R u21 Z1144 21),Z2213,(R (R Z3104 u92 92) u128 128),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u81 Z3962 81),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1188,Z2221,(R u57 Z3117 57)⟩,⟨⟨Z463,Z4114,Z463,Z463⟩,(R u21 Z1456 21),Z2348,Z3408⟩,⟨(R Z642 u5 5),(R (R Z1655 u92 92) u128 128),Z2597,Z3603⟩,⟨Z815,(R u101 Z1937 101),(R u57 Z2922 57),Z3789⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u81 Z3988 81),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1256 u17 17),Z2238,(R Z3205 u128 128)⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4167,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,Z1517,Z2382,Z3446⟩,⟨Z703,Z1773,Z2656,Z3645⟩,⟨Z943,(R u101 Z2000 101),(R u57 Z2950 57),Z3868⟩⟩,⟨⟨⟨Z187,Z4032,Z187,Z187⟩,Z1341,Z2261,Z3263⟩,⟨Z530,Z1559,Z2414,Z3498⟩,⟨Z749,Z1842,(R u120 Z2690 120),Z3690⟩,⟨Z1014,(R u57 Z2067 57),(R u57 Z3001 57),Z3903⟩⟩,⟨⟨⟨Z353,Z4062,Z353,Z353⟩,Z1398,(R u37 Z2285 37),Z3323⟩,⟨Z589,Z1586,Z2457,Z3545⟩,⟨Z792,(R u101 Z1891 101),(R u120 Z2837 120),Z3745⟩,⟨(R u21 Z1083 21),Z2164,(R u121 Z3039 121),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3966,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1196,Z2226,(R u121 Z3132 121)⟩,⟨⟨Z472,Z4124,Z472,Z472⟩,(R u21 Z1467 21),Z2359,Z3418⟩,⟨Z671,Z1712,Z2613,Z3610⟩,⟨Z819,(R u37 Z1960 37),(R u57 Z2927 57),Z3825⟩⟩,⟨⟨⟨Z150,(R u81 Z4000 81),Z150,Z150⟩,Z1296,Z2243,(R Z3210 u128 128)⟩,⟨Z513,Z1522,Z2389,Z3465⟩,⟨Z731,Z1785,(R u114 Z2676 114),Z3652⟩,⟨Z954,(R Z2035 u56 56),(R u121 Z2973 121),Z3874⟩⟩,⟨⟨⟨Z262,Z4038,Z262,Z262⟩,Z1362,Z2265,(R u64 Z3270 64)⟩,⟨Z534,Z1566,Z2418,Z3505⟩,⟨Z773,Z1848,Z2753,Z3708⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),(R u121 Z2093 121),(R u57 Z3011 57),Z3917⟩⟩,⟨⟨⟨Z373,Z4070,Z373,Z373⟩,Z1403,Z2299,Z3328⟩,⟨Z595,(R (R Z1601 u87 87) u93 93),(R Z2484 u128 128),Z3563⟩,⟨Z800,(R u37 Z1906 37),(R u120 Z2888 120),Z3754⟩,⟨(R u21 Z1131 21),Z2170,(R u64 Z3070 64),(R u81 Z3942 81)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3972,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u120 Z1226 120),Z2230,Z3158⟩,⟨⟨Z478,Z4134,Z478,Z478⟩,Z1503,Z2368,Z3428⟩,⟨Z687,Z1749,Z2619,Z3620⟩,⟨Z823,(R u37 Z1972 37),(R u121 Z2931 121),Z3854⟩⟩,⟨⟨⟨Z158,(R u81 Z4016 81),Z158,Z158⟩,Z1311,Z2253,Z3227⟩,⟨Z518,Z1539,Z2399,Z3471⟩,⟨Z741,Z1808,(R u120 Z2680 120),Z3661⟩,⟨(R Z962 u17 17),(R u120 Z2045 120),(R u121 (R u114 Z2977 114) 121),Z3884⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z4048,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,Z1366,Z2269,(R u64 Z3280 64)⟩,⟨Z557,Z1573,Z2426,Z3519⟩,⟨Z779,Z1868,(R u120 Z2793 120),Z3716⟩,⟨(R u21 Z1044 21),Z2117,(R u57 Z3015 57),Z3923⟩⟩,⟨⟨⟨Z385,Z4078,Z385,Z385⟩,Z1409,Z2330,Z3352⟩,⟨(R Z614 u92 92),Z1620,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3572⟩,⟨Z804,(R u37 Z1912 37),(R (R u120 Z2909 120) u128 128),Z3762⟩,⟨(R u21 Z1141 21),Z2193,(R (R Z3101 u92 92) u128 128),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3980,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1245 57),Z2234,(R u64 Z3173 64)⟩,⟨⟨Z498,Z4152,Z498,Z498⟩,Z1511,Z2372,Z3439⟩,⟨Z693,(R (R Z1760 u66 66) u97 97),(R (R Z2644 u83 83) u113 113),Z3639⟩,⟨(R (R Z906 u17 17) u50 50),(R u101 Z1995 101),(R u121 Z2940 121),Z3863⟩⟩,⟨⟨⟨Z162,Z4023,Z162,Z162⟩,(R (R (R Z1336 u82 82) u89 89) u92 92),Z2257,(R Z3259 u128 128)⟩,⟨Z522,Z1553,Z2406,Z3491⟩,⟨Z745,Z1818,(R u120 (R u114 Z2686 114) 120),Z3668⟩,⟨Z995,(R u120 Z2054 120),(R u121 (R u114 Z2981 114) 121),Z3897⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4054,(R Z326 u5 5),(R Z326 u5 5)⟩,(R (R (R Z1391 u83 83) u89 89) u92 92),Z2273,Z3318⟩,⟨Z565,Z1577,(R u64 Z2438 64),Z3525⟩,⟨Z788,(R u37 Z1875 37),Z2824,Z3724⟩,⟨(R u21 Z1077 21),Z2140,(R u121 Z3029 121),Z3929⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4107,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1413,Z2341,Z3384⟩,⟨Z619,Z1635,(R u114 (R (R Z2590 u82 82) u113 113) 114),Z3589⟩,⟨Z809,(R u101 Z1932 101),(R u57 Z2916 57),Z3769⟩,⟨(R u21 Z1145 21),Z2217,Z3105,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3963,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1190,Z2222,(R u57 Z3118 57)⟩,⟨⟨Z466,Z4115,Z466,Z466⟩,(R u21 Z1461 21),Z2353,Z3412⟩,⟨(R Z643 u5 5),(R Z1656 u128 128),Z2604,Z3604⟩,⟨Z816,(R u101 Z1941 101),(R u57 Z2923 57),Z3792⟩⟩,⟨⟨⟨Z141,(R u81 Z3994 81),Z141,Z141⟩,Z1288,Z2239,(R Z3206 u128 128)⟩,⟨(R (R Z509 u66 66) u73 73),Z1518,Z2383,Z3447⟩,⟨Z704,Z1774,Z2657,Z3647⟩,⟨Z944,Z2011,(R u57 Z2952 57),Z3870⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4033,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1353,Z2262,(R u64 Z3265 64)⟩,⟨Z531,Z1560,Z2415,Z3500⟩,⟨Z766,Z1843,(R u120 Z2691 120),Z3692⟩,⟨Z1015,(R u57 Z2070 57),(R u57 Z3002 57),Z3906⟩⟩,⟨⟨⟨Z360,Z4063,Z360,Z360⟩,Z1399,(R u37 Z2287 37),Z3325⟩,⟨Z590,Z1589,Z2462,Z3557⟩,⟨Z794,(R u101 Z1895 101),(R u120 Z2838 120),Z3746⟩,⟨(R u21 Z1084 21),Z2166,(R u121 Z3040 121),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3969,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1199,Z2227,(R u121 Z3137 121)⟩,⟨⟨Z474,Z4130,Z474,Z474⟩,Z1470,Z2361,Z3424⟩,⟨Z678,Z1723,Z2615,Z3612⟩,⟨Z820,(R u37 Z1969 37),(R u57 Z2928 57),Z3830⟩⟩,⟨⟨⟨Z151,(R u81 Z4004 81),Z151,Z151⟩,Z1305,Z2250,Z3211⟩,⟨Z515,Z1523,Z2392,Z3467⟩,⟨Z734,(R Z1788 u33 33),(R u114 Z2677 114),Z3653⟩,⟨Z956,(R Z2036 u56 56),(R u121 (R u114 Z2974 114) 121),Z3875⟩⟩,⟨⟨⟨Z265,Z4041,Z265,Z265⟩,Z1363,Z2266,(R u64 Z3271 64)⟩,⟨Z544,Z1570,Z2420,Z3506⟩,⟨Z775,Z1854,(R (R (R Z2776 u50 50) u53 53) u56 56),Z3712⟩,⟨(R (R Z1038 u82 82) u83 83),(R u121 Z2096 121),(R u57 Z3012 57),Z3918⟩⟩,⟨⟨⟨Z375,Z4072,Z375,Z375⟩,Z1404,(R u101 Z2304 101),Z3339⟩,⟨Z606,(R (R Z1603 u87 87) u93 93),(R Z2485 u128 128),Z3564⟩,⟨Z801,(R u37 Z1907 37),(R u120 Z2897 120),Z3755⟩,⟨(R u21 Z1132 21),Z2188,Z3076,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3974,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u120 Z1228 120),Z2231,(R u64 Z3161 64)⟩,⟨⟨Z479,Z4138,Z479,Z479⟩,Z1506,Z2369,Z3432⟩,⟨Z689,(R u114 Z1750 114),(R Z2641 u113 113),Z3632⟩,⟨Z824,(R u37 Z1973 37),(R u121 Z2933 121),Z3858⟩⟩,⟨⟨⟨Z159,Z4018,Z159,Z159⟩,Z1312,Z2254,Z3231⟩,⟨Z519,Z1542,Z2400,Z3475⟩,⟨Z742,(R (R Z1813 u67 67) u97 97),Z2682,Z3663⟩,⟨Z989,Z2048,(R u121 Z2978 121),Z3892⟩⟩,⟨⟨⟨Z308,Z4049,Z308,Z308⟩,(R (R (R Z1388 u83 83) u89 89) u92 92),Z2270,(R u64 Z3283 64)⟩,⟨(R (R Z559 u67 67) u73 73),Z1574,Z2427,Z3521⟩,⟨Z780,Z1869,(R u114 Z2796 114),Z3718⟩,⟨(R u21 Z1046 21),Z2135,(R u121 Z3026 121),Z3924⟩⟩,⟨⟨⟨Z404,Z4103,Z404,Z404⟩,Z1410,Z2335,Z3359⟩,⟨(R Z615 u92 92),(R u64 Z1621 64),(R u114 Z2579 114),Z3574⟩,⟨Z806,(R u37 Z1913 37),(R (R u120 Z2910 120) u128 128),Z3763⟩,⟨(R u21 Z1142 21),Z2194,(R Z3102 u92 92),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u81 Z3982 81),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u57 Z1248 57),Z2235,(R u64 Z3174 64)⟩,⟨⟨Z501,Z4153,Z501,Z501⟩,Z1512,Z2374,Z3441⟩,⟨Z694,Z1765,(R (R Z2646 u83 83) u113 113),Z3641⟩,⟨(R (R Z908 u17 17) u50 50),(R u101 Z1996 101),(R u121 (R (R Z2945 u89 89) u113 113) 121),Z3864⟩⟩,⟨⟨⟨Z163,Z4024,Z163,Z163⟩,(R (R Z1337 u89 89) u92 92),Z2258,(R Z3260 u128 128)⟩,⟨Z525,Z1554,Z2409,Z3493⟩,⟨Z746,Z1819,(R u114 Z2687 114),Z3670⟩,⟨Z1001,Z2055,(R u121 Z2982 121),(R u81 Z3899 81)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4055,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R (R Z1393 u83 83) u89 89),Z2276,Z3319⟩,⟨Z566,Z1578,Z2439,Z3531⟩,⟨Z789,(R u37 Z1879 37),(R (R Z2827 u53 53) u56 56),Z3735⟩,⟨(R u21 Z1078 21),Z2141,(R u121 Z3036 121),Z3930⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4111,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1414,Z2342,Z3385⟩,⟨Z621,Z1640,(R u114 (R (R Z2591 u82 82) u113 113) 114),Z3598⟩,⟨Z810,(R u101 Z1933 101),(R u57 Z2917 57),Z3773⟩,⟨Z1154,Z2218,(R u57 Z3106 57),Z3958⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
