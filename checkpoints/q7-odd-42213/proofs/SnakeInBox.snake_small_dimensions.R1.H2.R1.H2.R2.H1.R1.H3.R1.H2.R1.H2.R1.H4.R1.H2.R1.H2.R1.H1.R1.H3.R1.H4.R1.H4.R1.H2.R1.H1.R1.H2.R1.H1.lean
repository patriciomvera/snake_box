import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s1970206 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15302418532) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 114912455614601) (lf 8523849851)) (node (lf 85771571798148) (lf 26941189333009) (lf 794709) (lf 3490073)) (node (lf 118207768879239) (lf 9076626847213796245654) (lf 13134604253569890156580) (lf 3441023)) (node (lf 8191210140627843072142) (lf 140200551866527) (lf 1080995317913796782) (lf 14362001443))) (node (node (node (lf 13221568645) (lf 138551887888456) (lf 13221568645) (lf 13221568645)) (lf 128104984289447) (lf 7449731143) (lf 139104664527037)) (node (lf 10134659219) (lf 132504104607889) (lf 9224371956933029675162) (lf 3522861)) (node (lf 88520954929301) (lf 4228358203) (lf 1612349146650951718) (lf 10200834072)) (node (lf 123708011454623) (lf 106115557171361) (lf 8892402629997261095088) (lf 131952670539816))) (node (node (node (lf 13355835527) (lf 138552827412566) (lf 13355835527) (lf 13355835527)) (lf 1532079) (lf 14698602707) (lf 1148555360443678910)) (node (lf 86321931657363) (lf 11363464594523139899412) (lf 53332690001951) (lf 3162439)) (node (lf 120407060603027) (lf 139100906021045) (lf 132506789388489) (lf 138548666662936)) (node (lf 1351717) (lf 1728707) (lf 2023603) (lf 12214362166))) (node (node (node (lf 110511187370119) (lf 16108052592) (lf 110511187370119) (lf 110511187370119)) (lf 15906349229) (lf 1761367) (lf 794689)) (node (lf 7822230220957683957892) (lf 9002857884217955877012) (lf 123710025212113) (lf 3408231)) (node (lf 121508719730837) (lf 69823350956087) (lf 110016824881924623630434348) (lf 10603749406)) (node (lf 125906229436549) (lf 56630687883271) (lf 7852433461) (lf 125357211287616)))) (node (node (node (node (lf 1204359) (lf 1925315) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 128106595131529) (lf 17114833147)) (node (lf 17043571204103) (lf 62125695639569) (lf 794649) (lf 3227943)) (node (lf 118209782145171) (lf 101717107974313) (lf 128108474179749) (lf 3342721)) (node (lf 18144022470673) (lf 7084410014100092207262) (lf 62129856946225) (lf 1925155))) (node (node (node (lf 13221666949) (lf 125358553464916) (lf 13221666949) (lf 13221666949)) (lf 128104447385737) (lf 132506252353681) (lf 1139548161054572732)) (node (lf 10403111059) (lf 1466419) (lf 139103053766869) (lf 3506485)) (node (lf 101715094462601) (lf 16845873339) (lf 131407143297191) (lf 105563317338136)) (node (lf 123708011454621) (lf 869299194305118384) (lf 958515) (lf 12080144436))) (node (node (node (lf 7305658333200028598407) (lf 15033262176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 5704818709) (lf 9408965512754617893054)) (node (lf 117110136283283) (lf 11363716799950764670996) (lf 140202833862871) (lf 3293515)) (node (lf 837756402579759250) (lf 139101174472885) (lf 1080992019110461640) (lf 105563585773596)) (node (lf 55528894308389) (lf 55530236715013) (lf 1859795) (lf 117659958689846))) (node (node (node (lf 92919001325701) (lf 17047576702) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 122609976533143) (lf 3195139)) (node (lf 30238650327059) (lf 1396149973036711958) (lf 123709958095008) (lf 3178861)) (node (lf 1302559) (lf 69823216672799) (lf 139104127590573) (lf 117658348077086)) (node (lf 1026919682631049348) (lf 127007083520135) (lf 16443547861) (lf 131954281152576)))) (node (node (node (node (lf 1409359877) (lf 16913031292) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 1044945627757707400) (lf 17114816699)) (node (lf 95667176464518) (lf 132504104607919) (lf 14832853203) (lf 3506473)) (node (lf 118209782145159) (lf 101717107875993) (lf 8707908163813707907236) (lf 105562780467216)) (node (lf 53330676293663) (lf 11806208975238779502624) (lf 132507192107185) (lf 105564391079976))) (node (node (node (lf 4764803079) (lf 138552693194836) (lf 4764803079) (lf 4764803079)) (lf 8560081976655523119240) (lf 1728595) (lf 2089087)) (node (lf 29139004465171) (lf 3691405331) (lf 123709890928797) (lf 3473719)) (node (lf 828750302635278484) (lf 1548349) (lf 9076843046387410583718) (lf 116558433779736)) (node (lf 123708011454609) (lf 869298094524989600) (lf 2023669) (lf 117659824472116))) (node (node (node (lf 22541666164741) (lf 139653010145376) (lf 22541666164741) (lf 22541666164741)) (lf 4094009381) (lf 121510330671253) (lf 1040497)) (node (lf 99516071190661) (lf 103916265447573) (lf 122610245099679) (lf 3178841)) (node (lf 981886983952621714) (lf 139100905971885) (lf 893035) (lf 116558702215196)) (node (lf 95119098552453) (lf 117111478853765) (lf 2007157) (lf 138550679928886))) (node (node (lf 110512261177481) (lf 11879702695) (lf 1108007568553951382) (lf 3326211)) (node (lf 47832446984199) (lf 105015777091735) (lf 1859683) (lf 3391859)) (node (lf 88521357615255) (lf 106115691372719) (lf 1957999) (lf 139648580960286)) (node (lf 30239321546759) (lf 1035945575395639430) (lf 17114783975) (lf 13423370312)))) (node (node (node (node (lf 4630814725) (lf 117661166649416) (lf 4630814725) (lf 4630814725)) (lf 1333091880732491784) (lf 1794243) (lf 8389615725)) (node (lf 6493974569610265067656) (lf 132504104607917) (lf 16846151899) (lf 3244331)) (node (lf 7896026205551489900678) (lf 106115288604825) (lf 1892455) (lf 15771762704)) (node (lf 88521357598865) (lf 106115691389105) (lf 132507057660081) (lf 116559507521576))) (node (node (node (lf 10134560903) (lf 126458199326806) (lf 10134560903) (lf 10134560903)) (lf 10994736881380318609442) (lf 102157552558725185994768402) (lf 140204310388927)) (node (lf 46732801155093) (lf 12550856883) (lf 1008927827197329564) (lf 3547567)) (node (lf 17044376608787) (lf 68723570810909) (lf 128108608659657) (lf 126454038577176)) (node (lf 303139) (lf 680003) (lf 2007219) (lf 131953475846196))) (node (node (node (lf 79791760533807327459983364) (lf 15772467302) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12685025453) (lf 1098999269653364884) (lf 1024097)) (node (lf 117110136348821) (lf 6936804533563976614036) (lf 1144037465621479582) (lf 3391845)) (node (lf 103914654638235) (lf 9298023808194401632412) (lf 1925347) (lf 138548935098396)) (node (lf 125905424130181) (lf 954873085387358340) (lf 958517) (lf 109964048269376))) (node (node (lf 7379454313395251101828) (lf 16040452263) (lf 712789) (lf 3547567)) (node (lf 87421443301511) (lf 135801968320663) (lf 1876069) (lf 3187075)) (node (lf 88521357582479) (lf 140200686117039) (lf 132507192058031) (lf 12885426211)) (node (lf 100617059377319) (lf 114912455614661) (lf 16577781943) (lf 14362894422))))) (node (node (node (node (node (lf 1106053) (lf 15435874371) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 128106595147913) (lf 8389615707)) (node (lf 94567664820356) (lf 26941055115281) (lf 696393) (lf 3490077)) (node (lf 118209782161559) (lf 9076653869361651826838) (lf 107598678076771388835266596) (lf 3539327)) (node (lf 8191210140077751713934) (lf 140200551833775) (lf 1144045712696983726) (lf 15033172003))) (node (node (node (lf 10000375941) (lf 139651399532616) (lf 10000375941) (lf 10000375941)) (lf 97318121808009) (lf 132506252353737) (lf 139104127525053)) (node (lf 10403094675) (lf 7084346957107568115856) (lf 1810525) (lf 3375413)) (node (lf 84122774184073) (lf 12819341499) (lf 13208364209366475784230) (lf 92369177608216)) (node (lf 106113677893785) (lf 106115557105825) (lf 1085498367919390896) (lf 138549740404776))) (node (node (node (lf 11208417415) (lf 139652339056726) (lf 11208417415) (lf 11208417415)) (lf 1925295) (lf 14430134419) (lf 1148555360443547838)) (node (lf 99516071190675) (lf 11363716799950764785700) (lf 123710025195735) (lf 3211591)) (node (lf 120409073885339) (lf 139100906021021) (lf 132506789388457) (lf 139648178307096)) (node (lf 29140078370853) (lf 1859779) (lf 2056419) (lf 13087719478))) (node (node (node (lf 110512261111943) (lf 16912449643) (lf 110512261111943) (lf 110512261111943)) (lf 15906218125) (lf 5839052823) (lf 14167666970339222224960)) (node (lf 1237015) (lf 9002857885867424645268) (lf 123710025212065) (lf 3424615)) (node (lf 6936696433977169445004) (lf 34638576148511) (lf 139104396091621) (lf 13087522846)) (node (lf 810742502202318980) (lf 98530627489893313900199942) (lf 16980549861) (lf 126456722931776)))) (node (node (node (node (lf 1597575) (lf 16107044931) (lf 1597575) (lf 1597575)) (lf 819750800968704134) (lf 1044949476249747652) (lf 16980599003)) (node (lf 25840603766799) (lf 106114751783081) (lf 598041) (lf 3375401)) (node (lf 100615985488007) (lf 101717107974297) (lf 130307497435301) (lf 83572547584016)) (node (lf 53328528793629) (lf 9371810785588751483038) (lf 7584194609) (lf 16107044899))) (node (node (node (lf 13221798021) (lf 126458065109076) (lf 13221798021) (lf 13221798021)) (lf 128104984289417) (lf 123159329702032) (lf 1139548160517701820)) (node (lf 12013723795) (lf 3691421747) (lf 121510733455517) (lf 3522869)) (node (lf 88520954912905) (lf 12819325083) (lf 9076870068535266394310) (lf 10201096216)) (node (lf 106113677861009) (lf 869299194305118368) (lf 1007667) (lf 13087703092))) (node (node (node (lf 1122313) (lf 15772418144) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 102762974726246480931749908) (lf 1040509)) (node (lf 86321931657349) (lf 101716973740181) (lf 123710025162911) (lf 3342675)) (node (lf 981871590655615122) (lf 106115557073053) (lf 1080992019110461608) (lf 10469531676)) (node (lf 55528088969221) (lf 55531042021381) (lf 1859763) (lf 123157516910646))) (node (node (node (lf 110511187370117) (lf 138554572243056) (lf 110511187370117) (lf 110511187370117)) (lf 4228259887) (lf 135804653068439) (lf 3227907)) (node (lf 47832446984211) (lf 1396146124410372118) (lf 1013431976714698912) (lf 3342701)) (node (lf 34636696870935) (lf 106115691405495) (lf 1080994218402152620) (lf 123155906297886)) (node (lf 1368103) (lf 127008023044231) (lf 16443547829) (lf 138551351017536)))) (node (node (node (node (lf 4630585349) (lf 17046683715) (lf 4630585349) (lf 4630585349)) (lf 1333091880732508196) (lf 1044949476249747592) (lf 16846119099)) (node (lf 95668115996815) (lf 106114751766697) (lf 16846135515) (lf 3522857)) (node (lf 6715326495144419672198) (lf 106115288703145) (lf 9003056068993060733092) (lf 116557896908816)) (node (lf 18143888220177) (lf 106115691421881) (lf 132507192074417) (lf 11274838056))) (node (node (node (lf 4764852231) (lf 139652204838996) (lf 4764852231) (lf 4764852231)) (lf 8560118005452542083208) (lf 6107603027) (lf 8523833407)) (node (lf 29139004497941) (lf 12282405043) (lf 139103322218653) (lf 3506487)) (node (lf 828746454143238280) (lf 33539064504349) (lf 9076870068535266164902) (lf 117657945423896)) (node (lf 7084274890716363292816) (lf 1597507) (lf 2056437) (lf 123157382692916))) (node (node (node (lf 22541666230281) (lf 15772450916) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 134704470204565) (lf 1040481)) (node (lf 117108257235077) (lf 101716973625493) (lf 140202699612319) (lf 3318163)) (node (lf 85837127663781805736280084) (lf 139100905971869) (lf 909419) (lf 117658213859356)) (node (lf 125905692598437) (lf 125907571875973) (lf 1024117) (lf 139650191573046))) (node (node (lf 110512261243017) (lf 12819243183) (lf 1108003719927611542) (lf 3350935)) (node (lf 87421443301523) (lf 101717107859607) (lf 6913040483) (lf 3539315)) (node (lf 88521357615247) (lf 106115691372703) (lf 69826572574823) (lf 11274616867)) (node (lf 56628540153895) (lf 1646665) (lf 17114783959) (lf 14227767363)))) (node (node (node (node (lf 9463472261) (lf 123158724870216) (lf 9463472261) (lf 9463472261)) (lf 97318121824421) (lf 1925339) (lf 8389501021)) (node (lf 7674566190327676371080) (lf 132503030833297) (lf 14967070875) (lf 3309867)) (node (lf 7896026205551422750854) (lf 833265998702641304) (lf 1612349146651181126) (lf 138548129792016)) (node (lf 106113677910169) (lf 106115691389089) (lf 132506789224625) (lf 117659019165736))) (node (node (node (lf 11208302727) (lf 14362173526) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 14430150867) (lf 140204310257855)) (node (lf 29139004465157) (lf 12282388627) (lf 1135030266232520860) (lf 3178821)) (node (lf 32437673631771) (lf 106115557187765) (lf 132506789404873) (lf 10201423896)) (node (lf 319523) (lf 811075) (lf 2056439) (lf 138550545711156))) (node (node (node (lf 84122371432583) (lf 131956831289446) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 1098995421161226388) (lf 1024065)) (node (lf 117110136283269) (lf 9002857885867424759972) (lf 1144037465621446814) (lf 3457381)) (node (lf 121506840682651) (lf 9298010295745849426076) (lf 2056427) (lf 139648446742556)) (node (lf 99517413499013) (lf 1026930679425286276) (lf 8389566565) (lf 116561118134336))) (node (node (lf 24740957921293) (lf 16040583343) (lf 794711) (lf 3383707)) (node (lf 100615985504407) (lf 7010591510958326464662) (lf 13134604257418382426180) (lf 3219847)) (node (lf 122606352326807) (lf 140200686117023) (lf 140203907735727) (lf 1597475)) (node (lf 96218610196615) (lf 128106595147973) (lf 16577650871) (lf 15033172035))))) (node (node (node (node (node (lf 1204357) (lf 15436636262) (lf 1204357) (lf 1204357)) (lf 100617059360903) (lf 128107132035269) (lf 8389615675)) (node (lf 94568470151309) (lf 35737416572945) (lf 696345) (lf 3522845)) (node (lf 100615985488019) (lf 9076653868811560468630) (lf 13134604257418382180388) (lf 3178881)) (node (lf 1318945) (lf 140200551833759) (lf 1974385) (lf 15301640227))) (node (node (node (lf 13221601413) (lf 117661971955796) (lf 13221601413) (lf 13221601413)) (lf 128104984289445) (lf 123709085524113) (lf 1139548161054703836)) (node (lf 12013707411) (lf 8855234388183685070992) (lf 123709890978005) (lf 3391797)) (node (lf 88520954929289) (lf 12685107379) (lf 128108608643271) (lf 98966247473176)) (node (lf 123705863938201) (lf 106115288670369) (lf 1085498367650955440) (lf 139649252048936))) (node (node (node (lf 13355901063) (lf 125359358771296) (lf 13355901063) (lf 13355901063)) (lf 1925307) (lf 14698569875) (lf 1148555359906676926)) (node (lf 117108257235091) (lf 11363716799950764785684) (lf 140202833862875) (lf 3162443)) (node (lf 120407194820755) (lf 106115557138605) (lf 128108474212521) (lf 10469269532)) (node (lf 55528357437477) (lf 1613893) (lf 2056403) (lf 109963377180726))) (node (node (node (lf 84122371432581) (lf 16913358972) (lf 84122371432581) (lf 84122371432581)) (lf 8707709976289488437388) (lf 12617996332616565440534) (lf 3162371)) (node (lf 30238650343447) (lf 1499191) (lf 123709958095056) (lf 3457383)) (node (lf 8117414157133615939732) (lf 69823216705591) (lf 132507057823917) (lf 109961766567966)) (node (lf 1026915284316102788) (lf 127008023060679) (lf 16980549845) (lf 12885778496)))) (node (node (node (node (lf 1597587) (lf 16107724912) (lf 1597587) (lf 1597587)) (lf 1035923583082487942) (lf 936859236700815496) (lf 16980598971)) (node (lf 96216999387271) (lf 132503030849705) (lf 12691792315561036808216) (lf 3408169)) (node (lf 118208171532423) (lf 106115288719529) (lf 9003074085041039229124) (lf 86871082516496)) (node (lf 18144022437905) (lf 9371806279240076607646) (lf 132507192107241) (lf 16912449571))) (node (node (node (lf 7231862348606289805445) (lf 15772319828) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6789194545579406164104) (lf 131955422724240) (lf 9335178535360133824700)) (node (lf 7748434236364146507923) (lf 3959857203) (lf 139103053766813) (lf 3359031)) (node (lf 101715631349909) (lf 16845889723) (lf 9076870068535266394278) (lf 13087473688)) (node (lf 123705863905425) (lf 869299194305052832) (lf 811059) (lf 109963242962996))) (node (node (node (lf 13745036271621) (lf 131956428636256) (lf 13745036271621) (lf 13745036271621)) (lf 4094042157) (lf 117112149942421) (lf 8523849825)) (node (lf 99516339658901) (lf 103915996995749) (lf 140202833862815) (lf 3490133)) (node (lf 981886983952629915) (lf 139101174472877) (lf 1049465172316979368) (lf 13087506460)) (node (lf 55528894275589) (lf 97926090784102505085681668) (lf 1728691) (lf 15772074038))) (node (node (node (lf 110512261111941) (lf 139654083887216) (lf 110512261111941) (lf 110512261111941)) (lf 7449485359) (lf 1108007568553951430) (lf 3252619)) (node (lf 30238650327047) (lf 1396149973036613654) (lf 123709957996704) (lf 3482023)) (node (lf 86441664369572614550798358) (lf 106115691405471) (lf 1135039063399415980) (lf 15771877406)) (node (lf 30239724216359) (lf 963880284776317062) (lf 16443416757) (lf 139650862661696)))) (node (node (node (node (lf 2483200005) (lf 17047249022) (lf 2483200005) (lf 2483200005)) (lf 1333088032240467976) (lf 1044949476249731208) (lf 9372081034554964132026)) (node (lf 95668115988614) (lf 132503030833321) (lf 14832853147) (lf 3162411)) (node (lf 7895918115861830975622) (lf 106115288703129) (lf 9003074083391570215076) (lf 117657408552976)) (node (lf 53330676293649) (lf 106115691421873) (lf 132507191877809) (lf 13087604776))) (node (node (node (lf 2617434119) (lf 123159664394326) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123400) (lf 5704933395) (lf 8523735103)) (node (lf 46731190542357) (lf 12550840499) (lf 139103053717661) (lf 3522871)) (node (lf 828750302635278472) (lf 35738221977629) (lf 9076870067985174806694) (lf 123155503644696)) (node (lf 8264866511433774596240) (lf 565315) (lf 2007267) (lf 125356405981236))) (node (node (node (lf 40133852274697) (lf 138553766936676) (lf 40133852274697) (lf 40133852274697)) (lf 90673421238059478307602444) (lf 1098999269653364932) (lf 1040449)) (node (lf 117110136316053) (lf 103915996881045) (lf 140202699579551) (lf 3514795)) (node (lf 85837127663781805736230924) (lf 139100905906333) (lf 1941739) (lf 123155772080156)) (node (lf 99517145063557) (lf 125908377182341) (lf 958565) (lf 12885450816))) (node (node (lf 6198790635083801870468) (lf 16040468655) (lf 1108007568553853078) (lf 3416479)) (node (lf 100615582834835) (lf 105015642841239) (lf 15504023779) (lf 3252619)) (node (lf 105014166282395) (lf 140200686117047) (lf 69826438291503) (lf 12080021539)) (node (lf 56627600613383) (lf 4899528773) (lf 17114783927) (lf 14228676692)))) (node (node (node (node (lf 10000343173) (lf 15772221512) (lf 10000343173) (lf 10000343173)) (lf 92919941079177) (lf 15705260226) (lf 8389500989)) (node (lf 1204243) (lf 132504104607913) (lf 14698569883) (lf 3326251)) (node (lf 1253401) (lf 864792845495894168) (lf 1612349146651181094) (lf 85772107743256)) (node (lf 123705863954585) (lf 106115691323553) (lf 1085498367919587536) (lf 123156577386536))) (node (node (node (lf 13355786375) (lf 15772336214) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 14698586323) (lf 140203773386943)) (node (lf 46732801187861) (lf 837769598330101906) (lf 1135028616763703452) (lf 3227973)) (node (lf 50029859676187) (lf 106115557187741) (lf 132506789404841) (lf 15771828248)) (node (lf 417827) (lf 1614019) (lf 2023651) (lf 139650057355316))) (node (node (node (lf 110510650499207) (lf 138553901154406) (lf 110510650499207) (lf 110510650499207)) (lf 12684992677) (lf 9003002017000365523092) (lf 925793)) (node (lf 6641530511650192507012) (lf 9002857885867424759956) (lf 1144036915530088606) (lf 3539301)) (node (lf 121506840682645) (lf 1564735) (lf 1941613) (lf 10603487262)) (node (lf 125906229502117) (lf 1026937276495052932) (lf 7852564565) (lf 117660629778496))) (node (node (lf 95117487743109) (lf 8781505959783715618958) (lf 712777) (lf 3178761)) (node (lf 118208171548823) (lf 9076653869361651925158) (lf 13134604257418382426148) (lf 3416479)) (node (lf 122608365592727) (lf 105015911309471) (lf 140203773452463) (lf 13422362659)) (node (lf 127005338443943) (lf 110514274869385) (lf 1144050110474928310) (lf 15033983072))))) (node (node (node (node (node (lf 1597573) (lf 1925187) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 114912455598217) (lf 8255135803)) (node (lf 94568470126724) (lf 62126769446953) (lf 794697) (lf 3490079)) (node (lf 118208171532435) (lf 106115288719541) (lf 130307766132901) (lf 3211649)) (node (lf 18144022470681) (lf 140200551768223) (lf 7584211053) (lf 15435874339))) (node (node (node (lf 11074183301) (lf 123159530176596) (lf 11074183301) (lf 11074183301)) (lf 101716168319113) (lf 132505178546321) (lf 1139548161054703804)) (node (lf 14161191059) (lf 8855301943827497320592) (lf 139103322218715) (lf 3473717)) (node (lf 101715631349911) (lf 12685107355) (lf 131407277777063) (lf 100065759117336)) (node (lf 123705863938193) (lf 7121298999747529801888) (lf 1085497268139327664) (lf 105565196386356))) (node (node (node (lf 13356032135) (lf 126458870415456) (lf 13356032135) (lf 13356032135)) (lf 128655344124076) (lf 1744981) (lf 1148553160883421374)) (node (lf 117108525670547) (lf 11363716796102272647188) (lf 123710025195679) (lf 3244363)) (node (lf 120409073901723) (lf 106115557138589) (lf 132506789159081) (lf 98966515908636)) (node (lf 29139809902597) (lf 55531042054213) (lf 2056371) (lf 116560447045686))) (node (node (node (lf 110510650499205) (lf 17046683755) (lf 110510650499205) (lf 110510650499205)) (lf 1433647) (lf 122609976631447) (lf 3187075)) (node (lf 47832447000599) (lf 1396149973036711974) (lf 1013431976714698912) (lf 3539303)) (node (lf 8117414157133615890572) (lf 34638307647519) (lf 139104396091565) (lf 116558836432926)) (node (lf 1026919682362613892) (lf 118210990497927) (lf 16980549813) (lf 15772155968)))) (node (node (node (node (lf 106662426886276) (lf 16912449603) (lf 106662426886276) (lf 106662426886276)) (lf 1035927981531652230) (lf 8560226109437932765320) (lf 17114816731)) (node (lf 86871083442310) (lf 106114751783057) (lf 14967087323) (lf 3457321)) (node (lf 118209782210711) (lf 106115288719513) (lf 9003074085041039229092) (lf 9663963152)) (node (lf 35736342749201) (lf 1581121) (lf 132507192107217) (lf 17046683683))) (node (node (node (lf 1105927) (lf 131955623329876) (lf 1105927) (lf 1105927)) (lf 8560118009301034123428) (lf 131956429430928) (lf 1139544861982818492)) (node (lf 1220629) (lf 3557187603) (lf 139103322218709) (lf 3408183)) (node (lf 720660063086346376) (lf 9224227824150620029082) (lf 8781695141208057757862) (lf 109961363914776)) (node (lf 123708011454617) (lf 869299194036617376) (lf 13651140117477859147826) (lf 116560312827956))) (node (node (node (lf 22541129293829) (lf 138553498501216) (lf 22541129293829) (lf 22541129293829)) (lf 7315267629) (lf 134705007206597) (lf 8523849793)) (node (lf 117108525703317) (lf 103916265447589) (lf 140202699612375) (lf 3539287)) (node (lf 981886983818403986) (lf 139101174472861) (lf 1925227) (lf 109961632350236)) (node (lf 99517413531813) (lf 125908377215173) (lf 9224480056518695862450) (lf 131953610063926))) (node (node (node (lf 110511187435657) (lf 139654889193596) (lf 110511187435657) (lf 110511187435657)) (lf 7449600047) (lf 999917328870719638) (lf 3293443)) (node (lf 47832447049751) (lf 11437260579116744491030) (lf 123709823778976) (lf 3359091)) (node (lf 86441664369572614550765582) (lf 140200686117051) (lf 1135037413930598572) (lf 138549069316126)) (node (lf 56628003282983) (lf 1035937878814244998) (lf 1135041811574325428) (lf 13422362691)))) (node (node (node (node (lf 4630683653) (lf 116561655005256) (lf 4630683653) (lf 4630683653)) (lf 1333091880732508168) (lf 12175328519692063703106) (lf 2072701)) (node (lf 26939175837705) (lf 106114751766673) (lf 14967070931) (lf 3195179)) (node (lf 7896026205551489900690) (lf 101716973658265) (lf 9003074085041038983332) (lf 123154966773776)) (node (lf 123705863954589) (lf 106115691421857) (lf 132507057856721) (lf 109962437656616))) (node (node (node (lf 4764917767) (lf 125358687682646) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034107016) (lf 6107586579) (lf 14093884496544365527102)) (node (lf 29138736029701) (lf 12148170899) (lf 1135030266232520916) (lf 3375425)) (node (lf 828750302635262088) (lf 33538661785629) (lf 132506789404901) (lf 125354526933016)) (node (lf 8265006124671624773776) (lf 581699) (lf 2007251) (lf 15772057652))) (node (node (node (lf 40134926082057) (lf 139653278580836) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 990909030104334484) (lf 1024113)) (node (lf 117108525670533) (lf 134702322458773) (lf 1008928926708973726) (lf 3375461)) (node (lf 88521223397525) (lf 7084401006900703232156) (lf 1958123) (lf 15771861020)) (node (lf 125906229469349) (lf 1026937276696404162) (lf 958549) (lf 13087801408))) (node (node (lf 7379382255801213173892) (lf 12819226791) (lf 9076798001593970114710) (lf 3514795)) (node (lf 118207768879251) (lf 105015642742935) (lf 1053968771944571074) (lf 3449251)) (node (lf 122606352326811) (lf 106115691307167) (lf 140203907735783) (lf 12214255651)) (node (lf 88859811084653856798556166) (lf 40136939708425) (lf 16577781975) (lf 14362001475)))) (node (node (node (node (lf 11074084997) (lf 131954818023496) (lf 11074084997) (lf 11074084997)) (lf 128104447402149) (lf 7315497029) (lf 139105067180221)) (node (lf 1543675923) (lf 132503030800529) (lf 16846119067) (lf 3391789)) (node (lf 10330320810210796666888) (lf 1531963) (lf 1612345298024710182) (lf 86871619387416)) (node (lf 123705863954577) (lf 106115557171377) (lf 1085498367919587504) (lf 15771959336))) (node (node (node (lf 10134610055) (lf 131955757547606) (lf 10134610055) (lf 10134610055)) (lf 1925293) (lf 14295916691) (lf 1148555360443678942)) (node (lf 46732801122309) (lf 1482805) (lf 1826911) (lf 3293509)) (node (lf 120407194837147) (lf 139101174472891) (lf 128108608430249) (lf 131951596797976)) (node (lf 811043) (lf 1630403) (lf 2023635) (lf 105565330604086))) (node (node (node (lf 92919001325703) (lf 139653412798566) (lf 92919001325703) (lf 92919001325703)) (lf 15906218149) (lf 1098999269653250196) (lf 925761)) (node (lf 7822122132367603810436) (lf 9002839869819446395028) (lf 1843297) (lf 3359079)) (node (lf 121506840682637) (lf 35738356211743) (lf 68726792429613) (lf 105563719991326)) (node (lf 125905692565637) (lf 1630279) (lf 7852564533) (lf 123158187999296))) (node (node (lf 95118293049477) (lf 1450033) (lf 712729) (lf 3408153)) (node (lf 100615582834823) (lf 9076653869361651925142) (lf 13134568224772871192612) (lf 3383707)) (node (lf 7010483411371519295630) (lf 140200551866551) (lf 1144046262788374758) (lf 14227767331)) (node (lf 100616656707719) (lf 128107132035271) (lf 2056315) (lf 15301640259))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2094438c47b104d 0x120423c883490e7 0x1704181487390e6 0x16e417142fb85f6) (w 0xacc17f42d985b2 0xdbc1bc82468607 0x1b6637e86d886df 0x18ae31785b30c55)) (q (w 0xd1c317c31505b9 0x21de37f86ac90eb 0x144628885b50a2d 0x145e2e085cb0a59) (w 0x21e62df85c50c7d 0x11642b1802907b5 0x1794305862508aa 0x28c0a4487b887a))) (q (q (w 0x115a0abc15710fb 0x116222bc45f0b6e 0x1794312845f8b8a 0x220615582e890ff) (w 0x1824312488381de 0x11c2443c5e5110b 0x222e07e88898be6 0x11be23785bf08e9)) (q (w 0x11d606d83d108b5 0x1892446c5c50b66 0x67409a488f8b76 0xdb41bb82469123) (w 0xdde0cd813486db 0x18a2449c4f30a35 0x35422c48958c12 0x6bc0cd876a912f)))) (q (q (q (w 0x226e18c81351133 0x5fa44ec42309c9 0x179c44a489f86f6 0x16ba451c3491143) (w 0x18a2377c67b0dde 0x1f7a452c60906a2 0x1d7a44dc79d1136 0x4d444d81af033a)) (q (w 0x1261f380489137 0xbfa453c8770d45 0x1432454c5f5070a 0x151428648ab8ac6) (w 0x22b635682e68a8b 0xb1c456867b0d45 0x22c62fd82fe915f 0x11c2459c3e508e5))) (q (q (w 0x66c44f48b58996 0x22de3048626913f 0x11ba45cc5ed112d 0x12bc27248bb87ce) (w 0x132445d48bd8846 0x112e2eb844a917f 0x91a460c5c105b9 0xdbc41948c38526)) (q (w 0xa741d848c5905a 0x232621184ee918f 0xb02465c2ab058d 0x18aa160c2c90b52) (w 0x35409942c98ac6 0x19de33b86828b53 0x20ca341c5e50f5d 0x1a0a466c7bd01aa))))) (q (q (q (q (w 0x35441746838bce 0x1b4c36448cf8f72 0x1b2611c84170d36 0xb72468c1ff0601) (w 0xea2469c0c9056e 0xf9c00748d5853a 0x23662f2862891af 0x179c46dc3490c51)) (q (w 0x66c1bd83ae91bb 0x8e4339869c91bf 0x238621d84588d3b 0xbfa457c2ab115d) (w 0x11c11948e38bea 0x239e1b783a891cb 0x1402474c2bb05fd 0x179c31448eb8b5a))) (q (q (w 0x183412348ed86a6 0x222e26a888a91df 0x12d4478c5e508b1 0x23d612b824691e7) (w 0x1aa247bc6fd0d49 0x1b3636688f98daa 0xbea47dc3e708e5 0xdfc12348fd83f2)) (q (w 0x1ecc0d787a691ff 0x235e1df88d69203 0x240e41381af0fb5 0x241641a81af0fb9) (w 0x1f7a483c29d046d 0x18aa484c1a50346 0x130c45d490b8aba 0x67425784e8921b)))) (q (q (q (w 0x2446265846e921f 0x1b5c489c6ff0dbd 0x16fc2e68300922b 0x246648a851e922f) (w 0xc0248dc60b0941 0x1a6c11c491d8552 0x179425788948d37 0x67426684ec923f)) (q (w 0x248e24a84e89243 0x249629f82030469 0x13b4277848f0839 0x24a62dc8624924f) (w 0x24ae22281410941 0x24b614981cf046d 0x24be2b382950b4d 0x1a9417486750d5d))) (q (q (w 0x176446586758556 0x10c14582349263 0x2ac15a811b048e 0x33409b492d925a) (w 0x1d8c00749338346 0x3fc07a800e8ec7 0x151c14e8234926b 0x205449a87d2926f)) (q (w 0x68c1a783b0926b 0x24ee24985ce9273 0x4d249ec06f025d 0xf5422d493f80de) (w 0x250e1b082e69283 0x1a9635286fd0d19 0x19e436749458426 0x144a232c6b508ca)))))) (q (q (q (q (q (w 0x184c2e746cf879e 0x251e0e082128c27 0x19aa4a4c6090c7d 0x434c894b8dea) (w 0xd041a88246929b 0x44a586c6929f 0x76c16f494b882e 0x254e15582c292a3)) (q (w 0x91a4aac2ab05cd 0x19c21a1c34306aa 0xadc05643558ce6 0xdf412e82468ce3) (w 0xacc18182df05ba 0x19ce0e4821286fb 0x25524abc2b9048d 0x182c2e7436186c2))) (q (q (w 0x256e1b583aa92b3 0x25762d2825b0b39 0x91a4afc59d0ade 0x2d43a349618c22) (w 0x19b43358000816b 0x19b633d88ac8cd7 0x19ee13b82710751 0x167a3a3c42b0b39)) (q (w 0x110430948ad8ade 0x81c4ab82fe92c7 0x259e15982da92cb 0x1a4a4b4c32d0b9d) (w 0x19e435a46938cf2 0x19e633c86aa8d6b 0x8e2355c94d0471 0x8043e246998d32)))) (q (q (q (w 0x1b1c20b494d8f2e 0x25ae19d82468d8f 0xb724b6c6d90d19 0x2e4163496f84ba) (w 0x2e405a49718bc2 0x25ce07282ec816b 0x199633386650001 0x1a3a333c36912e5)) (q (w 0xdd4320468f8dda 0x25862ad896092eb 0x25c60dc81bd12e1 0xbb24bbc2b9065d) (w 0x1824320497986be 0x25f61ea851292f7 0x23e634088f90589 0x173a4bfc3d508ad))) (q (q (w 0x1a2a4c0c43f0576 0x261635689838dfe 0x11c24c3c4b508b1 0x1cc09b49898876) (w 0x26361a2896a9317 0xd624c7c20705ba 0x229c162499184ba 0x26561e284569327)) (q (w 0x116a4cbc6930425 0x1bfc36b49998876 0x16b427e46ad8d5a 0x25444b546ff858e) (w 0xa3c4c6495185ba 0xdba4b5c3af0756 0x266e1d583b1052e 0x189c2e3825705b5))))) (q (q (q (q (w 0x108c2d1499d84b6 0x1044211854a933f 0xc08a49a1881a 0x130c23649a3800a) (w 0x110c23949a58882 0x26a62fd8109134f 0x26ae1d8825705b1 0x17ec1ba84c90c85)) (q (w 0xd24432898c935b 0xcf41a58246935f 0xad40f282da867b 0x6a41d849b1847a) (w 0x11402383009367 0x26de01581e4936b 0x4d24dcc2770419 0x26d44dc49bb8076))) (q (q (w 0x40c239830105fe 0x4dc00f82de9373 0x16ac17749bd81a2 0x1bb438086b10c6e) (w 0xbbe37186e50dee 0xcf22d5c291075d 0x1b8e1d783b106e2 0xa44123833d12b5)) (q (w 0x147237bc6e30532 0x157431342ef85de 0xec414c836c8e03 0x1bb4372495b8756) (w 0x26fe26584ec8dcb 0x83236fc9830dbd 0xbf417f827101fe 0x22404586aa9307)))) (q (q (q (w 0x5b40b7813b0272 0x149c17e41898312 0x1b6a4e0c3750c82 0x7409846db8dda) (w 0xc8c4c846ed826a 0xeba4c8c2df05ba 0xa6412349c384e2 0xeac1d8836b06e2)) (q (w 0x271e10382fc938b 0x37a4e4c64b0e81 0x2431484af0966 0xdac12349cb8006) (w 0x17d41ba82fc939b 0x27461e28500939f 0xb624e9c6510e7d 0x1cfa4eac01d003e))) (q (q (w 0x27243a149d78cae 0x276632588689393 0x276e2e985d71061 0xbdc4eec0430415) (w 0x158c31349df84ee 0x278e313886493c3 0x20824f2c64b1061 0x9cc47a49e78c96)) (q (w 0xb8c15a83b111eb 0x35422d42e385ba 0x27ae010851293d3 0x19021d3c38d074d) (w 0x172c16f49ed8b86 0x10ec4f449ef8b6a 0x9d432049f18bda 0xd561aa800093e7))))))) (q (q (q (q (q (q (w 0x11ba4fac4c308dd 0xa444c649f78992 0xdc44e182fc93f3 0x27ee1b588f49387) (w 0x25d62d985b112e9 0xc024fec64b1065 0x194443749ff8412 0xebc1b8898c9403)) (q (w 0x192c4324a038762 0xe2a503c869140b 0x15dc106438b8646 0x17d432082fd0af6) (w 0x23fe1c188fe9413 0xb7a505c24106b1 0x1902506c5eb03c2 0x9e417e4a0f8ae2))) (q (q (w 0xe0c509c6411423 0xc0250ac5f50c12 0x285e159830304ee 0x147250cc64b0fd5) (w 0x17e44e34a1b89e6 0xc0c50b838a938f 0x287632887e88717 0x22224b7c96f05bd)) (q (w 0xc08d4a1f8992 0x9c417d4a21800a 0x289647f83029447 0xe2a513c4f30a3d) (w 0xacc16e8a1706fa 0x28962fa8a2486fb 0x28a61ba85f50605 0x253a515c98d0751)))) (q (q (q (w 0x1902516c2b3142a 0xf3c0f24a2f92c2 0x28ce16f845b1463 0x104a48ac9150a01) (w 0x45a51ac4230a76 0xeba08bc1190012 0x37a08cc1a106da 0x116251bc0090006)) (q (w 0x195c3dc4a39895e 0x28f632587bc9477 0x28fe1a6833f048d 0xd6a520c64b0f75) (w 0x25ea521c23b0482 0xeba522ca3f04ea 0x116a511c3711446 0xfa451a4a478042))) (q (q (w 0x190c2bd89609493 0xd743214a4b8c8e 0x195432f886c949b 0x196c32f886a949f) (w 0x158c4db82de94a3 0x115c43f85cd0ace 0x26de06a84af112e 0xb7c4b7850b0ad5)) (q (w 0x225c22b887f0b9a 0x21fa285c0d5095e 0x354257850b0aaa 0x27e44e2450b936e) (w 0xa641d848979406 0xe0432149b7868a 0x189a1c0c961048e 0xb7417185c70aaa))))) (q (q (q (q (w 0x2802171c3490756 0x16ec32349f98cae 0xadc08d46458c8a 0x9404146478566) (w 0x18562ad86148107 0x15fa2c1c5570b05 0xefc1f8457f8aae 0x16062ab858087e3)) (q (w 0x13da1f7c3bf07dd 0xefc1f644f78786 0xf5e1de83d687db 0xf621eec3bd07b9) (w 0xef41ed43d9877a 0x15ae2aa856a87b7 0x15ba2b6c5550ad9 0xc1c514456f8aaa))) (q (q (w 0x21d606688749403 0x7da2b0c5510ac1 0xee421c41f78376 0xf8e1db83e28873) (w 0x232a1e6c3b50799 0x179c45248cb8bb2 0x24ce18a8932914b 0x1b3a492c0631249)) (q (w 0x17a44be46cf8bd2 0x27a62f689e892fb 0x25e2457c5d9115d 0xd444ce497981de) (w 0x249e1de8926933b 0x21ea4b2c5f912c9 0x17d44e0487b8832 0x24b6189892c9383)))) (q (q (q (w 0x2337c66f0001 0x1a5411c40018cd2 0x8e634b82388cd3 0x95234ac69f04a9) (w 0x1b1420b42558d42 0x10e63658438882f 0x16ba34bc6f10b5d 0x1bf434a45af8de6)) (q (w 0x1a5e37e86968d2b 0x1a1a340c6d50d01 0x1ae434246878daa 0x95635c82548d0b) (w 0x19a234fc6f90d81 0x1be420b46698df2 0x637d8000882f 0x1a2211cc6fb0471))) (q (q (w 0x1bd435e46898dea 0x1ae636986be8d43 0x3a337c6d30cdd 0xf0400746bd9012) (w 0xef61de800e8783 0x3a35fc77b001d 0xefc00743b38766 0xf0e1e1800e877f)) (q (w 0x3a20cc419001d 0x200400746c18f2a 0x1b2e3f8800e8d8b 0x3a369c7f5001d) (w 0x204400746d58fae 0x1bce40a800e8de3 0x3a37ac80d001d 0x1f0c00746f98ff2)))))) (q (q (q (q (q (w 0x1bf6402800e8df7 0x3a396c72d001d 0x1eac007477b8ffa 0x3e3a6800e8f2b) (w 0x1072006c00d0839 0x2c20e4007800e 0x10762f3899c8017 0x29123a6c96505f5)) (q (w 0x17ec4dc47ab872a 0x1f5e159892c8f87 0xf0237fc1c90dfd 0x1fc621f800b000e) (w 0x2c400a81c30d55 0xb0c1b3836303e2 0xaac44182eb058a 0x1fd633c86b501de))) (q (q (w 0xb0a282c1c90a09 0x1fc23fcc1c911d6 0x116443f843d0aaa 0x29223f8c5e5095e) (w 0xf441e047fd80c2 0x116422b8801887e 0x1aaa402c5e5095e 0xb140e382af055a)) (q (w 0xf3c20a41c78582 0x792157c4230a82 0x202616f896f003e 0x177c47b86d90ff1) (w 0x108c1e984148ff3 0x3d41de480d8a82 0x3bc174481181fe 0x17e4298481586be)))) (q (q (q (w 0xd62496c20111d7 0xb7c28782b50aca 0x75c2f589ef05b2 0x131400549658a86) (w 0x26e61308628933b 0x11642e28a038ad6 0x28a6257887f0bca 0x2494119825703d1)) (q (w 0x220a101c2030a7e 0xd6416e492586d2 0x171c308896f148b 0x75c15b82de94a7) (w 0x238e47f88e294ab 0x295e21185470825 0x296623c847d102d 0x1544127841f0d91))) (q (q (w 0x167a364c4fd0a02 0xe2252dc53d0aee 0x18244a4864304f6 0x20441df841094bb) (w 0xb7a52fc0f501fe 0x179c1598a6183aa 0x299632a886e94c7 0x16cc5294a678cb6)) (q (w 0x280e501862494a7 0x115c45c843f0779 0x1d941af87c494d3 0x17542ec87b48ecb) (w 0x17943048a028f6b 0xaac4c988828f8b 0x7f44b0499386be 0x296c320852d0aca))))) (q (q (q (q (w 0x150c27a85f10aee 0x29b61bc83ae94d7 0x27323d5ca3f0f56 0xec41d5828f052e) (w 0x29c61b883ae94df 0x29be5378a3f051e 0xb6a3d5c7ab0755 0x26c415a8a73804e)) (q (w 0x107413982471363 0x29d617183b10756 0x252a35dc6bb0799 0x15aa4a5c4350866) (w 0x96c4774a7784be 0x1aaa477c62b0c52 0x190a0f7c1ef03ea 0x179c53a4a798c12))) (q (q (w 0x97c0f24a758692 0x171c16d82dd004e 0xb7253dc62b0c52 0x91a4d8c2b51362) (w 0x11ca147c297051e 0x7cc50d42978b8a 0x6ec0dc821294fb 0x17cc26a8a7894ff)) (q (w 0x2a0e2f98a789503 0x2a0a542c60d0c51 0x147a543c4d506f6 0x36c1d94a8983e6) (w 0x36422c4a8b8192 0x1b52546c5e7096a 0x2a3e003800b001a 0x1bca548c1f105d5)))) (q (q (q (w 0x2a4e43480070016 0x1e1254ac37b0759 0x2a5e0dc81bf09fa 0x22ea54cc0e505d1) (w 0x2bc22c48bb821a 0x23ee08688fa9537 0x11d2324c5f30c91 0x123c25d44758bda)) (q (w 0x2a7e2b388b6953b 0x1ba42b04aa186de 0x11b220bc551082e 0x1582551c5f707ca) (w 0xc1c16e4561849e 0xe1453c4aa58566 0xea41a28a4a870b 0xb9a553c30706ea))) (q (q (w 0x6e410a4aa984d6 0xdc28f4aab8376 0x9b41348a1a806f 0x179c1a48aa484db) (w 0xd601a8036954b 0x13ea01bc5770b49 0xd244b34aad89e6 0x18a2557c3070bce)) (q (w 0x179c1a482e10b8e 0x158434e86ea9563 0x17b441845518aa2 0x1f5445188128d3b) (w 0xf9429546eb901e 0x2ad62bb853b1567 0xef255bc4f109f9 0x194c42b4ab98056)))))))) (q (q (q (q (q (q (q (w 0x5600a82149577 0x1c006800b0d89 0x72c0288218957b 0x2afe21d88b280a3) (w 0x1fb234ec5e70d39 0x194c4114ac18ca6 0x2b1632988329587 0x2a3a563c291048d)) (q (w 0x19643f54a8f8fce 0x3941754ac98cc2 0x179c1a88a9e9597 0x2b364d88246953f) (w 0x14b2567c00d077d 0x292a568c579040e 0x17d41ba8aa70532 0x1c00586f8954f))) (q (q (w 0xea2569c83d001a 0xea256ac30706e2 0x210a56bc30706e6 0x25bc5194ad98ca6) (w 0x11d42f682b70192 0xf9c08884729467 0x23fc3214adb8bf6 0x2b3256ec609153e)) (q (w 0x1a1c0b74acd929e 0x2b861b78a4a95bf 0xa64148836f145d 0x14044b68214945f) (w 0x147a571c4f303e6 0x7cc2798a7d0842 0x2a8e21d8aa28843 0x104a572c6e10a3d)))) (q (q (q (w 0x116a573c53b07ca 0x140648ae987b6 0x2bb6306862695d7 0x2a0c4a4827b0701) (w 0x159c3134381953e 0x2bc60058ab895df 0x1b9a579c00707b5 0x2bde1738af58d6a)) (q (w 0x1402336c66d0d15 0x6e40df8aab12da 0x21a40068a9292db 0x2b1e14c8ac69527) (w 0x155c2ad863f10d1 0x2bee54f836e95f3 0xea257ec5c705bd 0x15f43224aff958e))) (q (q (w 0x2c061a2898d06de 0x1bd2567c3e7159d 0x2c0e430800d0016 0x11d2582c0c9077d) (w 0xf742084b078876 0x14ac13c820a9613 0x10bc2094b0b8a62 0x13de2ac84f6885f)) (q (w 0x2c3620980210815 0x116a587c3dd0815 0x29cc16e4b118192 0xfec58883be94e7) (w 0x2c4e583843b07ce 0x252458ac27b0b01 0xcc43804b179506 0x185624986148e03))))) (q (q (q (q (w 0x103258cc4430781 0x15ec3204b1b87ba 0x2bfe4d88afe963b 0x11b258fc5bf08b1) (w 0xbf2589c43b1626 0xbf2590c1f90706 0x133c2364b2383f2 0x2ad62f98ab4964b)) (q (w 0x12940508007077d 0x2c9e022845508b6 0x2ca6022846907d9 0x26a2595c0a902a1) (w 0x34409b4b2d87ca 0x26aa598c06b165f 0xb8a4d5c36f068a 0x17d44bd42e38bce))) (q (q (w 0x2cd625784569667 0x1e259bc5630c49 0x2ce609a80e10012 0xdcc5118a3f0755) (w 0x17d43d54b3b81f6 0x2b1c53847ab86ea 0x2cf64e2833f147e 0x4c24ffc5f913fd)) (q (w 0x15dc5174b3f8206 0x192c3d14b418be2 0x2d1601e83ee9687 0x1e8a45ac0fd1169) (w 0xec0994b478cb2 0x40c2384b498602 0xea42c888b69697 0x17945a6c57b147e)))) (q (q (q (w 0x2d344bd4b4f92f6 0x2d4610282fa969b 0x11c13c85290419 0x2d4e03281368a53) (w 0x245e081891708e5 0x16c0cc80f90269 0x26dc1b783aa96ab 0xac28481e496af)) (q (w 0x4c401c813696b3 0x28c61e88a3096b7 0xb725aec96f03c9 0x145c17e4b5f8bda) (w 0x2d8627a850e8a2f 0x11ca508c27b1421 0x28c422b4b638876 0x2854293858096cb))) (q (q (w 0x17d41ba897b169a 0x2bec5a64527939e 0x2d9e021820c8b03 0x2da61a784b51129) (w 0x11525b5c6570f45 0x2d9416f4b6d879e 0x2dbe138820c96cb 0x27ec4b34b7185f6)) (q (w 0x27ee257862a92cf 0x29ba5b9c4230b4d 0x13cc27e4a6f8362 0x2dde252800a96eb) (w 0xb9a5bcc42309d9 0x27325bdc1bb037a 0x231a4e6c3a915aa 0x13d42e748c78626)))))) (q (q (q (q (q (w 0x1154014845896fb 0xb7415b8ab896ff 0x15ec3224b8185b2 0x204c40583791707) (w 0x28fc5c2c6530cba 0x126c24f8629100e 0x2b825c3c80f092a 0x12043f94b898ace)) (q (w 0x203c5c385e51717 0x6bc2744b878cb2 0x126c5c387fb171b 0x17b422c4b87892a) (w 0x127424287f31516 0x2a40894b8f892a 0x12742748a1f0342 0x1fda5c8c4950936))) (q (q (w 0x1cac5c88b9388fe 0x2e463258813170e 0x3725cac4850fe5 0x116422a80a30052) (w 0x18a41a78495093a 0x203c24287f30bca 0x2e3c24a849f1722 0x115a5c3cb870e56)) (q (w 0x11625c7c0d707a2 0x2e225c8c4710b62 0x28fc314862b0b62 0x2e14409880f1016) (w 0x1fec32986590cba 0x126c24f8807170e 0x120c3f94b85892a 0x139421187ef10f6)))) (q (q (q (w 0x1fba5c3c4950936 0x197c4054b898906 0x1fec4078b87970e 0x108c3f74b978cc2) (w 0x2e145cb87d49733 0x2e165c287d50cb6 0x2e5e2f885770c7d 0x222a5cdc6610fa9)) (q (w 0x196c4074b9d8876 0x2e8632a8812973f 0x2e8e40380070765 0x2aca5d2ca1f1741) (w 0x20145cf4ab38bee 0x2e8e0068ba2974f 0x1fba5d4c4790fe5 0x201c5d14bab88fa))) (q (q (w 0xb14366844a9747 0xee415580bd066a 0x1fda225c5d7076a 0x2f416246cd88f2) (w 0x2ebe2f58a54975b 0x27a25d8c4810ff5 0xb745c08bb38b9a 0x2ede0cd8130976b)) (q (w 0x203c40585f3169d 0x194c32c865d1026 0x19644074b4f900e 0x66c0a54bb98ff6) (w 0x2e145d14bbb8346 0x2ef62fb8472970b 0x78a5dfc64b1025 0xd3c3154bc184be))))) (q (q (q (q (w 0x2f1603981329787 0x2ec63f981af1761 0x2a22459c5f71165 0x13a25e3c3bb076e) (w 0xd3c3144bc98992 0x2f3624487fa9797 0x1fbc5e7c3cf08b5 0x2f46242848b0fe6)) (q (w 0x2f443f9843b0fed 0x10425e8c48508fe 0xdbc4bd4bd387ca 0x2c3e5868b0e97ab) (w 0x1b725ebc5e51471 0x6c0974997932e 0x1b7200dc0cb02ce 0x6bc0984bd98cf2))) (q (q (w 0x2a661558a9897b7 0x146a5eec4bb08b1 0xd741d7451b8ae2 0x2f861b48a9897bf) (w 0x2f8e236804508e1 0x190a5f2c04308e5 0x143258ac63f162a 0xc6411a4be7879e)) (q (w 0x17a45e74be980be 0x183424f814e97d7 0x1794067898697db 0x2a5f8c43b17df) (w 0xf9c2378bf38936 0xce41624bf58202 0x16062f3858097ef 0x1fba5fcc6531025)))) (q (q (q (w 0x2e14403848717ea 0x2fee23d87f697eb 0x2ff624e849508b1 0x2fea5ffc31505c5) (w 0x12243954bf597ea 0x2e1c0a74bf597ea 0x12bc5f68629064e 0xfa42084b878bca)) (q (w 0x2e140048b8697f7 0x13a25c3cbf50ff6 0x52424d8c018342 0x1f543148327029e) (w 0x1fec25785e5170e 0x2e140048bed17ea 0x300e2f18b36970f 0x2a5c3cb871751))) (q (q (w 0x1fcc2f280cf17fa 0x2e1c5c2880708f2 0x2ff62e28628970f 0x2e1e5c3847f0e55) (w 0x2e5224fc49f0015 0x127c602c6290bca 0x1cac40384b3069e 0x126c265814a893f)) (q (w 0x5241938c04980f 0x246038bed1802 0x2fb424a800a97db 0x127e3958807093e) (w 0xcac32a8a831025 0x24603814f17db 0x246038bec829f 0x2e925f6c49f0faa))))))) (q (q (q (q (q (q (w 0x127c3ea814f093a 0x245f68149021a 0xe062f98380829f 0x2fb62dd85c517c5) (w 0x12cc27481591809 0x1fdc0a7872b17da 0x2e145fa87fb170e 0x53c2648ba0829f)) (q (w 0x1fec5c2849f0faa 0x53e5c387f717ea 0x2a24fc80717e5 0x19543ea4bf3900e) (w 0x287c4098b8d1803 0x127c5f9849d092a 0x2e1c3fb814f0202 0x53e5fa87fb170a))) (q (q (w 0xb1224ec4cb1175 0x53c5cf449f8556 0x248e24d8922970f 0x2e7e0d788070016) (w 0x4d4097831501c1 0x195c44e880a980b 0x22ea604c49b092a 0x52c23f87f7180e)) (q (w 0x2e7c39580091812 0x53c4078b870faa 0x22ee5c28bf50ff6 0x11fc3fb88bf177d) (w 0x2de2603cb9f0e56 0x202c4098c098992 0x45c605c6570c96 0x22ec60381a9173e)))) (q (q (q (w 0x53c4078b870faa 0x45e5c28bf50ff6 0x22ec08b813f17e5 0x122c3f74117970a) (w 0x2e7c3958117027f 0x2fd43fd8b870faa 0x196c3ea4117970a 0x9d42ce414f835e)) (q (w 0xb242b1894f16e6 0x201c211814f101e 0x2eac3fb48bb9712 0x22e422b843b079e) (w 0x2e1645d87f301aa 0x102c21f803d0781 0xf3c5b686cf003e 0x122c3f78423055e))) (q (q (w 0x2cde3048b36970f 0x2e143958b871729 0x10ec5b64b858bd6 0x1fcc3f787f7170f) (w 0x2e56242848b08fe 0x182c5cfc00b1745 0x2e8e40385630c4a 0x13a45cf84c5177d)) (q (w 0x10ec45c4bab900e 0x11f43f987f7177f 0xf3c22b4bf38906 0x2eac4074bf581aa) (w 0x2e162f58b851746 0x22e43f988bb09dd 0x2e245c284230b92 0x2e142e488b90fe6))))) (q (q (q (q (w 0x22ec5ca872a9177 0x2fcc39548bb8bd6 0x22ec2a087ef0916 0x204c2f388849177) (w 0x1f5432d8655101e 0x13ec2ae84ef035e 0x1e4c5e386e10db2 0xed429d85471006)) (q (w 0x221621185d50776 0x1f5426489790fed 0x6740d785830ec2 0x167427784e504ea) (w 0x1b6427d855d0b4e 0x7cc37386e10d6a 0xeec1da8519178e 0x27b42964b858baa))) (q (q (w 0x1694151827104e6 0x204c2f8857712ba 0x6bc0d687d50caa 0x1e4c5c2880309de) (w 0x1fcc40088b88547 0x1ff457387f708f2 0x1ff65f987ef0846 0xf44099804514d1)) (q (w 0x110c056480181aa 0x27b607b80c3056e 0x8dc119828d041d 0x1fdc1f389ed1572) (w 0x1ff440087f308f2 0xc5c03984150826 0x45c3e088850546 0x1fbc21188bb0ffe)))) (q (q (q (w 0x243400542a397e6 0x200626484e48ffb 0x1b9c35a86671026 0x200c3c98bc703e6) (w 0x1ff401c8a3514ae 0x2a2c1f3849d0ec2 0x108c2f6843b08b2 0x11fc3f787f30fee)) (q (w 0xa8c395848b090a 0x1162151c7c1100e 0x9dc1d74885887e 0x158c57648bb845e) (w 0x28d64038b9e921b 0x1fcc27684831731 0xa8c51a84a5091e 0x2bb62528a3495cf))) (q (q (w 0x6bc39584850fe6 0x28d2573c2a315ce 0x196c4078b85894e 0xa8e1518ae70faa) (w 0x1ff2573c06b1019 0x201c36687fd8202 0x1fcc5768bf48d9b 0x98c2b646cd8d9a)) (q (w 0xf040f0802d0a2a 0x12bc4f485c9087e 0x17ac5fa83cf01aa 0x202c32b880e8adb) (w 0x1f542538ab09713 0x3440f0865f1712 0x11e43fb89ed0766 0x15b43f98a35022e)))))) (q (q (q (q (q (w 0x15b6151880b0d9a 0x2faa558c65f0fa9 0x1fdc5d48b89887e 0x1ac1d980c313da) (w 0x15b608b86cd0ada 0x197c32b86510dd5 0x1bae242872a8d9b 0x2ddc22a4b958ada)) (q (w 0x2a2c5c98b778876 0xf3c5e88a8b900e 0x15b43958b950fe6 0x28a4407456d8bd6) (w 0x246a5c9c80b0cae 0x11443664b958986 0x2e4c06a872b1516 0xa8c405856d0bda))) (q (q (w 0x30c3fe83b28adb 0x1214395880701a2 0x11e43fb856d0fe6 0x2ac2366c56d0fe6) (w 0x2ffc3ea4a8b835e 0x195c4078a8b0cbe 0x1b34151c2a31016 0x15b62b687f30dd6)) (q (w 0xa8c395413f827e 0x3543f9413f827e 0x4fc24584830e56 0x278209fc56d0fde) (w 0x12cc0b242a38bc6 0x130c51a456d834a 0x1bae2f28b688d9b 0x2786262860f0941)))) (q (q (q (w 0x112c3ea4a8b887a 0x112e0d281af0e96 0x120c3f78c0b101d 0x1cac22584790fee) (w 0x2bb43f984a3090a 0x1194492444b970a 0x11961dc83b701de 0x28d2558c4c71469)) (q (w 0x1d842328813098a 0x1f0409f87a91562 0x1b343fb4465897e 0x1714312446588ca) (w 0x10f448d4ab188aa 0x2a2c51a4aed946a 0x2bb4407864b1026 0x1ea4225811708ca))) (q (q (w 0xba2232c7c1027e 0x1d8407186af06d2 0x17fc45a84710d2e 0x278425088130b76) (w 0x45c1dd83b90882 0x1ea422585d90556 0x11e43fb87c1027e 0x11943f984850e56)) (q (w 0x11e43fb86cd146a 0x14ca08bc4650fe6 0x13b209fc5f707ca 0x67426e43b9835e) (w 0x11962208be28897 0x22ca2ffc0c50765 0x34c2ff46978886 0x1d8630482a28bff))))) (q (q (q (q (w 0x1282545c1171799 0x19744054aed97da 0x2e16108854c96d3 0x11b24a0c0d31281) (w 0x12ec2478b9387de 0x203c2548a349733 0x2e2c08b87fb0cb2 0x2ee25c5c1170ff6)) (q (w 0x11ec3fd4b9f822e 0x1b6427d4ba3822e 0x15742ea83bb076a 0x1f545ea881289f7) (w 0x1fec40386610ca6 0x1fdc2fb8b9f022e 0x15dc5fc4bab9746 0x45c3fd85671756))) (q (q (w 0x19743fd4bab973e 0xdbc5a74bb9822e 0x1f5440987f30632 0x198432984810f26) (w 0x159c5d58803178e 0x13ec3708bb91016 0x1cac08b87fb100e 0x2e8c3fb8b9f1516)) (q (w 0x17cc58e44fb8f82 0x28fc1a6836f0c12 0x194c31587d51026 0x45c3fd88070cc2) (w 0x2e8c3fb8b9f1716 0x1fec5b484fb0f83 0x1f0227dc7ff022e 0x1fec32e880b0ac6)))) (q (q (q (w 0x45e27d8b9f022e 0x2e6a27dc44108e1 0x172428647c1861e 0x2d3e30489ac9517) (w 0x17242898bc10a19 0x108c20a4b698b6e 0x203c0d787aa9717 0x194432b87d51026)) (q (w 0x2e6e08b88070cbe 0x2b1c14e82b91305 0x17d41ba83af1682 0x2cf4407864b1026) (w 0x2e225cfc117100e 0x18409a4b89818a 0x2d225d5c0ff1747 0x2e6c3fd4b4981fe))) (q (q (w 0xc125cdc80b0cba 0x2e7c5cd4bb98bf6 0x45c0d7830f1737 0x2cde2f18b36973f) (w 0x2ec42f285f51699 0x1f5440983751736 0x19643308653101e 0x19744058117100e)) (q (w 0x45a5cdc1170f82 0xdd417d47c18f82 0x2e7e5cf87d49763 0x2f065cd87fb0cb6) (w 0x2e7a5e3c4411469 0x2f1c50f88130caa 0x1fec5cfc1170206 0x179422a4bc79736))))))))) (q (q (q (q (q (q (q (q (w 0x1fec5d48bcd895e 0x1fdc5e0880f1736 0x10f451a4b9b978e 0x1fdc5cd84790fe6) (w 0x12bc4434b9b978e 0x2f0610083009753 0x2f1e06a85ed05bd 0x28940d78c011025)) (q (w 0x25bc01588110262 0x201c06a85ed178e 0x2f4608b82b31736 0x4cc55c83fd1351) (w 0x2f5608185fb1692 0x2f5406187fd1571 0x45c1598b9b100e 0x6bc1c582da97ab))) (q (q (w 0x22fc24e8bab0b6e 0x40c2fd82b315b6 0x8401481328717 0x30c1fe813297e7) (w 0xe2c5f983b31352 0x1fdc3f7810317aa 0x2f443f984790906 0x11c21c5cb9b022e)) (q (w 0x17ec1d984430d9a 0x2e6c08b810317e6 0x3842268ba48767 0x4d40d781a50faa) (w 0x2e6c08b810317e6 0xf448b40e18012 0x4ca366c5fb0076 0x40c1d986cd01c2)))) (q (q (q (w 0x2b92070c38b022e 0x8243c988030ff2 0xed41db81eb03fe 0x2e821d9c1170776) (w 0x2e821dac1170bea 0xae451a814913c2 0xcd41d983b50602 0x113422887d50e96)) (q (w 0x4cc44881af034a 0x1ffc00480611756 0x45c1e88811079e 0x53c40743b39736) (w 0xecc2ff88050262 0x1fbc3f983d11022 0x3843fb847d08f2 0x2e6c08b838b0f52))) (q (q (w 0x53e21d8ba481c3 0x120c3fb87f30206 0x38418787d508fa 0x17fc5d3438b822e) (w 0x2e7c3fb84790fe6 0x45c070830f0faa 0x2e821c5c38b0fde 0xece08b80ff117e)) (q (w 0x203c405899d1179 0x195432d865f1026 0xecc3fb84790fe6 0x38418787d5100e) (w 0x1fca1d9c38b022e 0x11f424187f7029e 0xe2c07f83b30fde 0x45c070830f0faa))))) (q (q (q (q (w 0x17fc3e0813281c3 0x10ec2398adb07fa 0x1fcc3f785fb0206 0x11ec24084870fee) (w 0x2e6c08b80e10ff6 0x53e2fd898881c3 0xb7a1c5c0d51549 0xb7a1d9c2b30bd6)) (q (w 0xed62f581d70186 0x25ea1dbc0730269 0x132431f43bb8ae2 0x17fe033840c889b) (w 0xa8c2cf8291147d 0x34369474b8ac6 0x1e4e416800b000e 0x11bc23883eb1631))) (q (q (w 0xad416d47a98bee 0xa2c46147c183ae 0x1fbe2fc82fc8fab 0x102c20a803d07e1) (w 0xa422883dc8fe7 0x14bc2fb83ec8fff 0x17dc55f48038a5a 0x22f601581e29017)) (q (w 0x6460ca81910e19 0x1cb20cac1a11529 0x1cf4003800b001a 0x129c2208b948e1b) (w 0x245e47f8b329187 0x98451ac323048d 0x2c0a54ac6290c4a 0xaf255fc861000e)))) (q (q (q (w 0x8b2165c0a50596 0x2e1a572c027003a 0x11045924b038bd2 0x30c1714b198be6) (w 0x170c1a78626964b 0x295435f4b338b6a 0x1e125c3c05f00d2 0x263c17e4b9583ae)) (q (w 0x1e2418382b30bda 0x28435f498f8bf2 0x3445064b9b85ba 0xacc07f80f50d7e) (w 0x2e861b88b22973f 0x1afa5d2c10308e5 0x15cc28e4ba780c2 0x150429c878b0f0e))) (q (q (w 0x29822b9c1bf0376 0x23425e8c5ed01b6 0x25bc51248d18222 0x234435f81090192) (w 0x17b42fa82b30f12 0x23fc17e4bd58612 0x1e2416f896f043e 0x2fce18485f50566)) (q (w 0x2fcc06a847f0e41 0x192c3c78bd50f02 0x196c3bc4bd58bda 0x2fd25fcc9cf17eb) (w 0xacc5fc80431402 0x25bc5ac845a97f3 0x1afc064843f05be 0x192c3c782b317f2)))))) (q (q (q (q (q (w 0x2fd25accbd50bda 0x1dfc5ac8bd5860e 0x17d4509895096b3 0x17b406d896f11fe) (w 0x22345fa87890566 0x1dfc5ea864b0f1e 0x19643c1495196b2 0x15344c78bf49427)) (q (w 0x1e244b78a0d11fe 0x2d6406d8bf30566 0x192c3c7877f0bda 0x1afa4a8cbd512a2) (w 0xf1c280498f83fe 0x1e2a1e3c1bf0372 0x12143904b598cae 0x2f544a88b9f17f3))) (q (q (w 0x1e3c32d87791402 0x29cc5cd4b9f8c96 0x1c840d78a129737 0x81c2a58897090a) (w 0x273c4a88789131a 0x196c3bc82b317aa 0x25465cf864b0f1e 0x273c33d89c10419)) (q (w 0x10c4a88b9b0b66 0x28041598bd5139e 0x192c3c7865b0ef2 0x7e41108a2a92a3) (w 0x1de41ba89cf12a2 0x192c3c78bd50cb6 0x1e3a4a8c2b30f12 0x8944e649c18ca6)))) (q (q (q (w 0x1e241a48aaf039e 0x89618489510f1a 0x1afc0ff80ff0601 0x17d45f980c301a2) (w 0x25443c685e70566 0x19843bc4a2b8612 0x2b325cfc2251737 0x28b450a8a9f0546)) (q (w 0x18242f382b30f12 0x28b632e878a942b 0x2e7c4a8878d142a 0x2b341838b9a959b) (w 0xa2453f4acd9382 0x2cf40d78720973f 0x2e7c10a878b00a6 0x29bc38781b90376))) (q (q (w 0x12bc53d4b9f8f12 0x12143be877f0ae6 0x2cf40d787210916 0x1a2c48986510f16) (w 0x1e3c1128773173e 0x1e2418383490a4e 0x25443c685e70566 0x1e3a112cacd0f06)) (q (w 0x1e3450a85278caa 0x844112877912a2 0x15cc32f878a8ae7 0x245a2b9c2250ef2) (w 0x1e3c45288870b1a 0x12bc32f86550f16 0x1e0c4a8878d0f12 0x22961128779159a))))) (q (q (q (q (w 0x22944a8c4850efd 0x15cc1858721114b 0xc240688a628ae7 0x1c845158526942b) (w 0x1de42b98773114a 0x3d435f4225844a 0x157454b457381fe 0x28ae32a8778914b)) (q (w 0x8d411982d512ce 0x1afc0ff805f05f6 0x8943c480c301a2 0x17d43c785b10612) (w 0x2b363298782952f 0x192c3bc8aa50f19 0x17d43c78a970caa 0x15cc0688a60952f))) (q (q (w 0xc2415985b1152e 0x7e44c68bf494c3 0x285416c82330f1a 0x15cc06881d500d2) (w 0x285618482250f12 0xb6411b82591469 0x28d63c481d500d2 0x2a5e4c68bf50f19)) (q (w 0x1e2416f82d90bce 0x29841598a15142e 0x16dc0564b9f8612 0x91c1b5832b06fa) (w 0x1afc5cf81cf144a 0x285c1128789146a 0x285418081ff0606 0x28d61848a610566)))) (q (q (q (w 0x2e7e06180d10d7d 0x285418081ff146a 0x285618482b314c2 0x75c12384f712d1) (w 0x25a63c482d7039e 0xb6c2f3864f0f19 0xdac191878f0ef2 0xdfe18482b306fe)) (q (w 0x2804327c64b0f1d 0x179c3c6865b0ef2 0xb6c1a88a96946b 0x25a41bf8247146a) (w 0xc0c50b8789014e 0xc2415983010402 0x96451a8a7292d3 0x7411b837f048e))) (q (q (w 0x7fc4b486bf03aa 0x1e241808a170606 0xdfe18482250566 0x25a60ea801d0465) (w 0x23fc51ac5270ef1 0xb5c16a81cf12ce 0x1afc01c8233046a 0x8943c482f712d2)) (q (w 0x1e3216bc0a10612 0x2f444a842f78cb6 0xbf402189678d7e 0xacc1bf80a105ae) (w 0xb5e50a87210612 0x1de414e86510f15 0x1afc01c82350caa 0x89405082f912d2))))))) (q (q (q (q (q (q (w 0xb5c2fa878f0612 0x1e2c14e89cc85f3 0x1e2416a81cf0ca2 0xb5c2fa878f0612) (w 0x26341b888fc86ff 0xacc3c4837f05b6 0xbe416b85b10612 0xb5c2fa878f1456)) (q (w 0xbe653182f685af 0x22a4082810b0d7e 0xc2415986550f1e 0x253c17b410b85ae) (w 0x2a408a437f8f12 0xbf419788a983fe 0x73c51288ff048e 0xdfc16e82d90b66))) (q (q (w 0xb5c18482b30f12 0x19543c785f508c2 0x17d45908a150216 0xc2415986550f1e) (w 0x1afc0ea822e8217 0x285c17e810904e6 0xc24468822503f2 0x259a1bfc2b30bf6)) (q (w 0x234450a87210212 0x1e0415985fb0612 0xb5c17c49678216 0x179c17b42f98612) (w 0x2b4195824712de 0xc0c17c86bf0886 0x17ec468837f12ce 0xacc3c4810b0f02)))) (q (q (q (w 0x263a085c2d70612 0xcbc18182fd0152 0x7540e7824706d6 0xb7416c85b10b66) (w 0xc241598789131a 0xbe6085877905ae 0xbe40fc89cf0c9d 0x42c3bc8aa50f1a)) (q (w 0x42e159830905ae 0x2a9416bc64b0f19 0x1e3c51585f50f1e 0xe0c51a42f98bea) (w 0x694522430386e2 0x2cc440285ed035e 0x11e43c1877d0efe 0x40c3c0847b08fa))) (q (q (w 0xacc39080ff0ae6 0xbe450b82410476 0x42458386be8613 0x1df43c0877f0222) (w 0xcae245847f090a 0xbe618482f9142e 0x1afc068832b0e41 0xacc18182fd040a)) (q (w 0x81617c8a170142 0x8142fd847f0f01 0xc2623c877e8607 0xbe4181872101aa) (w 0x81610285fb0f02 0xbe6183865f0ef1 0x1e3c3c6857b122d 0xbe43c586550cb6))))) (q (q (q (q (w 0xc1c3bc823b0f12 0x14043c24205840a 0xc0e2618ace85f3 0xf7c1f28a270f0d) (w 0xf1448a837f8376 0x6fc0dc84150826 0x40c2d443838baa 0x1204390877f0616)) (q (w 0xe0c21287830912 0x1b7c5554573844a 0x19c35f89a906fe 0x1dcc2b9804b00ba) (w 0x2b6c03a45738216 0x12143bf8b070876 0x8322d4c10b0e42 0x18418086bf165a))) (q (q (w 0x16a4185810300d6 0x17ec102810b0566 0x3444da8b08840b 0x40c0998b9f01aa) (w 0x17ec11282b30616 0x262418184108b53 0x1e0c3bf83c5160e 0x1214195805312da)) (q (w 0x8142d487210912 0x1e142ea85730e1e 0x42c3b982250f12 0x138420a43038bf6) (w 0x10ec4c483cf16da 0x121419587830efe 0x17ac2fd82250912 0x12043c142258606)))) (q (q (q (w 0x2e7c06a87fd0efe 0x1c8418581030266 0x1dfa112c789044a 0x26a424283fd1622) (w 0x1bc35f87210886 0x894102805d00ce 0x4c2033c3030bd6 0x35445c847109c6)) (q (w 0x1dfc18581030876 0x122c24187830e42 0x17ec033877d090e 0x81600386be80cf) (w 0x27a42df843f1692 0x25bc5b28a31094a 0xc2c2f680d5178e 0x1c843c1877f0efa))) (q (q (w 0x11fc23d847908fa 0xacc3c480670f02 0x3410240678216 0x1b3409a410b933a) (w 0xcb415182a4844b 0x91c02f805b1362 0x10741398101180a 0x2e7c06a80cd01a2)) (q (w 0xb8c1d88b250756 0x1e2418a8349035e 0x119400540cd8bce 0x1e3c3c485f30992) (w 0xc0e06687790caa 0x1e2450f84430409 0xcac07b82048657 0x29e413d8a95094e)))))) (q (q (q (q (q (w 0x17cc26486091292 0xa1c53f42058f12 0xcae2fb8b0a850f 0x1de42f382050a4d) (w 0x29e2066c303019a 0xd74102c5f30992 0x6ec4a18b7b0f1e 0x12bc3124303837a)) (q (w 0x13862e682de865b 0x1e042f3850b0611 0x22443ae4309819a 0x4c22b9c0e301de) (w 0x1d7402f819d173e 0x1ddc07180ef0ae6 0x13fc5ca457380ce 0x17341e2855d178e))) (q (q (w 0x12bc51c8b3510fe 0x1b6423c877f01aa 0x6f40dd82eb0d5e 0x1ddc2f381bf0372) (w 0x1e04184857300ce 0x15ac3134309819a 0x15ce266890e89ff 0x11e43c7875d0efe)) (q (w 0x1a2c43b894312f2 0x1afa2d4c1bd0376 0x2246005864f801a 0x13bc24788d1800e) (w 0x1c3c0d6842909da 0xa1c53f878b050a 0x1dcc3bc87890b52 0x1e041848317062a)))) (q (q (q (w 0x3360338777019a 0xc0c17580e70f01 0x2fe2143c1bd0376 0x17544e84309819a) (w 0x2c0c21d8785179a 0x11fc24587810efa 0x1b64184877f095e 0x6fc0dc82870d5e)) (q (w 0x19c3bb80cd0e42 0xa1e00586be80cf 0x182c4468a390192 0x1e2425788db0b8a) (w 0x254403387790bce 0x1df2033c0cd0e42 0x33439080670916 0x3360cd83aa80cf))) (q (q (w 0x19c184c4890f05 0x10ec5f545a98e42 0x1d741ae8a80911b 0x6f40dd8acb16f6) (w 0x15dc2f8897a91b7 0x16a418a8b9a921f 0x2bfa2d4c0670f06 0xd241d482a3053a)) (q (w 0x2bec2d485e70f12 0x1e3c5cd86090f12 0x1afa2d4c0670f06 0x250e080891581ee) (w 0x19c3c186530b51 0x19e0338783145a 0x15c42bb85230f0d 0xbde03382f68a47))))) (q (q (q (q (w 0x1e322d4cb9f170d 0x262a4b3c0670cae 0x28ca4b4c1af01aa 0xcec3e0496d887e) (w 0x16a23e0c3130bd6 0x1de418985eb00be 0x27ac35f45a985ee 0xec2f58a5513de)) (q (w 0x1e2c2a1822f046e 0x1e243e087d512ce 0x75c17b87790626 0x263e064895092f3) (w 0x1c844bc801d0d7e 0x8dc117803b0b52 0x1f544b3878b0a86 0x1e2418981d70f82))) (q (q (w 0x254201dc2f70ef2 0x16a64c786bf01b6 0x1dfc3be83cf16ed 0x1224242848b0f06) (w 0x1e042f585a90f12 0x10ec5e745a988fe 0x1214245877f0efa 0x17ac23f87810b52)) (q (w 0x6bc4a181308b53 0xf543be84870f06 0x1de421d89f117d6 0x2cc448a46bf85ee) (w 0x1e0c3fe81af0262 0x1dfc24184810efa 0xbdc3bc87890d7e 0x1df43fe87828d7f)))) (q (q (q (w 0x2e7c3bf84830902 0x1afe3c486bf01aa 0x6bc09b8b31174d 0x1dfc3c1896d01aa) (w 0x11f423c847b0efa 0xbdc3bc86bf0f02 0x16a4390403b8076 0x16a201dc03b0b53)) (q (w 0xbdc3bc803b062a 0xb5e03382d68077 0x11b41c183fd164d 0x17b421d89891626) (w 0x1e0c3bf84230992 0x1e3c2f98489090a 0x1e2c245877d05ae 0x1e2423f89670f02))) (q (q (w 0x16aa01dc03b0f0a 0x2d5c4db898d06de 0x1e3c3c181af05af 0x259c3c5864b0cb2) (w 0xc54033878d0f12 0xbdc3bc803b0e42 0x19e1e282f88077 0x108c25881a909dd)) (q (w 0xbe60e8823685ef 0x1dda1c1c4231241 0x129408545a985d6 0x6bc21184ef09da) (w 0x1e3c3bc87210efa 0x192c32d847f08fa 0x1dfc3c486590f06 0xbf22d5c47916b2)))))))) (q (q (q (q (q (q (q (w 0xcc448546bf8572 0x2456131856a9217 0xcc43a284b30c51 0x6f416382c3017a) (w 0xec3ba85e10372 0x254605789949287 0x1a9616186a514fd 0xeac1d7833104fe)) (q (w 0xec3ba81b9037a 0x33618c80cc92cf 0x1e0a4bcc4b50c51 0xd843c786610ae6) (w 0x11e43bf85ab0f1a 0x3bc3ae803b0eea 0xd860de81bb05d6 0x12bc27484c711a1))) (q (q (w 0x15ec51f45738f12 0x18243a582a3131f 0x194c32e878f0f16 0x11ec3c1474b8f12) (w 0x1de40cd8573132b 0x1dfc2d5878d06c2 0xbac077875d08f2 0xd8639081bd0376)) (q (w 0x17942578bfd1471 0x2bc19889950ae7 0x1abc47b88cb0586 0x1dfc0dc81bd06c2) (w 0x17642d5878d08f2 0x2d321b0c03b0eea 0x1e3c3c585f506ea 0x1de4329865d061e)))) (q (q (q (w 0x17944cac7890cc2 0x16ac3c684790efe 0x27361b087770e42 0xf142ae85030f09) (w 0x31430582868a07 0xcc42b9862901a6 0xa1e25785e50f12 0x182c2b9cb6d1405)) (q (w 0x2cf421684dd087a 0x2e3459d84ef0f56 0x1e240d7830f14de 0x42a4e8c4af0bca) (w 0x23fc53c84c50f12 0x17d444a888704c2 0x42e25785e50f12 0x1e0c4e887790a4e))) (q (q (w 0x16ac3c68461139a 0x1ddc39084790efe 0x1e0a1b0c47f06c2 0x16e43e14527932a) (w 0xdc417d45ab8b6e 0x12cc0d28bc8939b 0x198432a87830f1e 0x22424e8c3610f02)) (q (w 0x12cc0d284c30036 0x6e1b087810f12 0xb1c05e89d10e89 0x1dfc0dc81bd0bb2) (w 0x224601d87750bca 0x274618c8069026d 0x24560b389150c55 0x1e0c3be84b31192))))) (q (q (q (q (w 0x1de40d184810906 0x2f419887451122 0x6f416382c3015e 0xec3ba85d90372) (w 0x22462f2877f0bc6 0xf1a468c78911a1 0xf1e01d87750bb2 0x16a607181030b51)) (q (w 0x11b44f5c4c311a1 0x1df4240878306fe 0x1a9c48986db078e 0xd843c088910d46) (w 0x178c3c285b70b62 0x1a5a1bfc5e50efe 0x6ec2d443c781ee 0x16a61b08781037a))) (q (q (w 0x234234bc10b0efd 0x13245c68785894e 0x194432f878f0ef2 0xd843c0865d0f06) (w 0x1d1400d84709123 0x250c05e85bb0b8a 0xd843c082870efe 0x6e41618331058e)) (q (w 0x6f401d87750bb2 0x2856448878a8037 0x149a50bc5830b3d 0x1e241878b3d035e) (w 0x1d72293ca1506fe 0x28963c7819b06d2 0x17641ae890f12ce 0x8524b3c03b0eea)))) (q (q (q (w 0x1ac4099868f0096 0x259c4578955015e 0xec3ba81b90376 0x1e3c1cd890e92cf) (w 0x1e0c0258653025e 0x23dc347801b042a 0x6e40dd86af0d62 0x23dc00d8acc9457)) (q (w 0x4bc0258aab0d1a 0x1e3c1b4875d0336 0x28ac5bd835d121e 0x10c445a496792ce) (w 0xda43c186ef0eba 0x243c3c786530c66 0xb1c45786a306ba 0x6f40dd8967015e))) (q (q (w 0x1dd42ec81bf0372 0x1ddc50a837f0076 0xd843c085f70a4e 0x243c51283ae8863) (w 0x12a4327463386ba 0x17c034843b08b2 0x2bc05e81330efe 0x24e43a28633115e)) (q (w 0x10c43b98319053a 0x1dd40dc87890376 0xdfc1b087810076 0x10c62938777142a) (w 0x116c3c1874b07b5 0x1cc03481af0876 0x2f409981310efe 0x1e0401d8775015e)))))) (q (q (q (q (q (w 0x24e43a2837f06c2 0x18ce18c8a15053a 0xda43c785f31699 0xd741d7819b0eba) (w 0xc6414e8633115e 0x1dd40dc87890376 0xdfc1b087810076 0x18ce2938777142a)) (q (w 0x18d43c785f312f5 0xd74489851d0ae2 0x6ec16388af0d46 0x1e040df81b9037a) (w 0xec3ba85d906c2 0x2a0c26788d08c9f 0x147245ac3610f02 0x2aac34589130c6a))) (q (q (w 0x1d740cd812f0096 0x1d760df81bb06d2 0xd743ae88b50f1d 0x167a327c64f015e) (w 0x9fc2b8874b114a 0x6c53f851d0f06 0x23dc36c868f0dca 0x193c4aa86af0d62)) (q (w 0x10c43c386330ee6 0x6fc0dd85270eee 0xdfc01d87750bb2 0x19843c14431942a) (w 0x255435788f70036 0x149e01d87750376 0xf7c31f89130a45 0x6c4fb84c90d46)))) (q (q (q (w 0x26543c787830c12 0x149c3bb85fb0caa 0xd843c081bf0376 0x10c43bc8a1506fe) (w 0x1e3c10287828037 0xd843c086550cc2 0x10c43bc801b06ba 0x1e3c55088b48037)) (q (w 0x1e2433086530ef2 0x1d14595856c840b 0x250c05e860d0c16 0x8143c182870efe) (w 0xb1c16180af0662 0x3f42d486af11ee 0x6f41bf8a150036 0x17641b087810372))) (q (q (w 0xf6200dc03b0eea 0x182c46842878056 0x25e2218cc0306ff 0x25c4198877f0bca) (w 0x17640dc81bd0586 0x1e0a291c03b0eea 0x149e24484850d2e 0x22922b6c01b0e42)) (q (w 0x1de42598bc30862 0x194c32a878b0f06 0x15b43c784318ca2 0x15b601d87750bb2) (w 0xec3ba85d90861 0x236c45385228863 0x1ddc218878f0c12 0x1c841b087810ada))))) (q (q (q (q (w 0x17144c344318036 0x148c057877f0b66 0x1b7433c82c712e2 0x17640dc81bd0862) (w 0xec3ba801b0e42 0x2db428186248863 0x10ec2f284af08aa 0x1214245877f0efa)) (q (w 0x1b6c1b08781037e 0x6f42ec82c70d4e 0x194c3c1837f0372 0x1dd421887450166) (w 0xdfe00d87210076 0xd7445785270eed 0x2cc0dd84c914f2 0x6c39084310e8a))) (q (q (w 0x17cc0dc803b0eea 0xdfc3c783610f02 0x6e00d87210612 0x12bc22a8b0300cd) (w 0x1dfc3be843b0bca 0x1224242848b0f06 0x6f416386a70db6 0xd843c081bf0372)) (q (w 0x19e01d87750bb2 0x19e03388910e41 0x12d4184c43b11e1 0x2cc05c87450efe) (w 0x19c0578a150e42 0xec3ba83610f02 0xd3410240678f16 0x1dfc3c785e515c2)))) (q (q (q (w 0x19c3c484810ca6 0x2e42f989c08173 0xd843c086610ef2 0xa1435240b98f06) (w 0x1de43a2870f066a 0x1dcc0d781a5035a 0x6e40de854716f2 0x6c01d87750bb2)) (q (w 0x13b21bfc0b900ce 0x140e0d684318852 0x148e05c878509d1 0x1e3c08584830efd) (w 0x21dc18186550eee 0x1df41b087810d46 0x148c0d7877906fe 0x1d1419a82c30172))) (q (q (w 0x148c0d781a50ef2 0x17640dc81bd0172 0x234205cc03b0eea 0x1154272840510f6) (w 0x1e0421d85e5095e 0x1dfc033801b06c2 0x1c842448783090a 0x15ec4bd401b8172)) (q (w 0x1e241a68a3f06de 0xd843c085f300ce 0x1794240877e8173 0x1e3c3bc80b9040a) (w 0x1e3403386530cc2 0x19c4f5878280cf 0xd843c0878d0036 0x6a033c65b0037))))))) (q (q (q (q (q (q (w 0x15dc1f740b98c96 0x183c58c84650c7e 0x6bc5bc810b91a2 0x6c32c87830992) (w 0x1e3c2f980670ef2 0x8161b087810172 0x13245bc85f30215 0x2e43c783610f02)) (q (w 0x284a085c01b1426 0x22bc05987450352 0x6ec1ae83750eee 0xc0e01d87750372) (w 0xb0c35189130a39 0x15c42bb83390f0e 0x13240d486450e8a 0x6fc0dc81bd0376))) (q (q (w 0x1dd41b087810bb2 0x1c8408583030076 0x2e43c7801b040a 0x6c50980670ef2) (w 0x1caa00dc01b16b2 0x17a45b6403b81c2 0x2e62f1890c80cf 0x21ea070c3170769)) (q (w 0x177c282410b8952 0x6ee3048a528373 0x225a0dec5ed15d5 0xc10141bf860e) (w 0x81606a8a688407 0x2c5a181c5f515b9 0x179c53d43618be6 0xed614588ba86ff)))) (q (q (q (w 0x14ca282c5df0dfd 0x382291c52f0b7a 0x10fc0de40e1856e 0x80e0318202837b) (w 0x149e20880291611 0x2aba297c0a1134d 0x177c2804533839e 0x2bc22b6c4f30392)) (q (w 0x117c47645a9801a 0x117e2f284b501b2 0xc8404f80350d55 0x84c16382c304d6) (w 0x1a4c33c895505d6 0x6c0f982ab0d6a 0x84c12682c284d7 0xaac349867904d6))) (q (q (w 0x19b4109424d83e6 0x29f40f9826d04de 0xd404f866e84d7 0xb1c28082eb002e) (w 0x1a2c47b86d910ee 0x45c15585df0d1a 0x7cc0e484f305ca 0x4416340358036)) (q (w 0x45c1558679049a 0x10d42d7409f85ca 0x158433783cd0c06 0x4c1fb841f0b12) (w 0x1b7428084fd0d92 0x8541098031013e 0x19a435c86e9006a 0xb9408b85df0d36))))) (q (q (q (q (w 0x13cc0f9851f0842 0x154c0e482ab04d6 0x16ba01ac01b14fa 0x16ba126c607086e) (w 0x1a8430283cd1296 0x6c20f86c7082e 0x199421986ba84d7 0x9ac303824d0b5e)) (q (w 0x107c2c4824f006a 0x1b7428084fd07ee 0xb9408b85df013e 0x84c53e85530842) (w 0x7cc28f82150062 0xb1a018c01b09e6 0xa6c2d341cd839a 0x2f64280424d8ace))) (q (q (w 0xe12135c5df058e 0x14241ed426d8bea 0xf02137c9e90056 0x173400f880900be) (w 0x21ac325886c8537 0x2aec422432193f2 0xf364298abc870b 0xd462b383510c55)) (q (w 0x8ca1fbc4c90a05 0x21ba0ffc05f03fe 0x3dc37944178cb2 0x197443644338202) (w 0x36e06d8b04886b 0x110423b443788b2 0xac417545038be6 0x3445a940eb81d6)))) (q (q (q (w 0x3dc06181308563 0x26341b78b828a13 0x2d745e34553868a 0x4da2b0c0d50bda) (w 0x7f45cc4589835e 0x106c510822d131a 0x4cc5ee819b0746 0xc2f6813716fe)) (q (w 0xd2415985c100d2 0x3540ea82d9068e 0xc545e885cd08ea 0x180e3258a928b5f) (w 0x1172302c29d0641 0x181e20c83bd0976 0x2192319c3db08b9 0x1974435464f8cb2))) (q (q (w 0x21ba336c6590cd3 0x219416b86978ca6 0x1a9632c86968d43 0x1aae26b848f0c65) (w 0x3542f6829b0c0d 0x155432c89e28537 0x190c21e84d68d73 0x292c2a446bb8b9e)) (q (w 0x1aea2a4c3451602 0x152435585c50b92 0x7ec11645498bda 0x1aee32588508d57) (w 0x6f2363c0f50ef5 0x2d6c4c5877b01c2 0x195c42640e181aa 0x192c42885530d93)))))) (q (q (q (q (w 0xd244278bdd091e 0xadc21f820505ba 0x212c06a85ed0012 0xc542d780e10346) (w 0x1ba62bd86c88aa7 0xe5c1d1884f04fa 0x1bfe4258349131a 0xad40e787d511cd)) (q (w 0x17b437f82dd05b2 0x10c01f80e11096 0xc5406a805f0266 0x1bfe2d785530ef6) (w 0x24dc387c6511099 0xb642e687d704de 0x10c42585ed05ba 0x66c37f88510202))) (q (q (w 0x35402f813301c2 0x16bc2a9877b062a 0x154e325884e81c3 0x1bfc42880e10692) (w 0x8d45f4829a81c3 0xd1c1a485af062a 0x88c09b429b83ae 0x1cc0de46ff8746)) (q (w 0x1bfc0eb82350536 0x10ba14dc0d5062a 0x1aac123442f87e2 0x181c20d805f0faa) (w 0xd1c2e682b717ba 0xb7c1a283490676 0xc5406a85ed05b2 0xf0430346ab8b5e)))) (q (w 0x7f4456842e8c0f 0x2f7420d824704f2 0x181c21f81bd01ee 0x16bc2f683490676) (w 0x87c10d81cf03ae 0x10c09b81ab1266 0x354355821d0266 0x21b862a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(3,15705260165),(5,15705260167),(6,15705260179),(7,702641815212294172),(10,10920657160112907026437),(13,35),(24,59488956659663841706005026728650768388),(26,886396201694690895436865437737),(27,9408924972660920287408),(29,548888),(36,64987179143083960426365063),(40,10920927381589449711621),(51,1031445275242807497),(65,108313439240333),(79,589428544812898782149255199876197487247369),(90,810733700538114069),(92,1139543212245352635),(102,7121298999746523029657),(109,959376134184804486),(112,67707705080688879280005216),(117,1396163716931960851),(133,1139543211574468808),(139,1491011),(140,70730462351584870983368863),(159,8781695141207319584934),(167,999917329071923350),(171,837758051981418645),(196,3189150858733221330172583010611119795462086660),(200,711647912471830561),(202,9408852893623519674527),(220,13134568224770857803817),(221,77078282130749907755303060),(222,1026937826452086931),(223,8892384591955963060384),(227,3434472669205577010996348624683282611283591174),(230,93091568209844249846513669),(247,17614360195764927671581866039235985412),(251,10847144907794660253702),(255,70124486763719268796407943),(257,69823878703367138647023751),(258,8117526758668903694468),(269,554661520021039334456965783705),(274,64986552030352146263359623),(284,14499618255385133416482),(294,9335137996364538290321),(298,130870204740245898366582796),(309,30528992813381748808515604),(310,1148557008100057247),(311,70427788251393434754261145),(323,116561655931045),(327,1053948428160475281),(331,1130538760830238870),(333,38552155664934572668438276211763093657),(337,1139548160853319868),(343,8892362091552025682056),(344,6789217058628868120709),(352,1387141674136010772),(356,1139543212245614780),(357,837771247731761301),(363,77077913385024565917687968),(364,846777897163456660),(369,9334921797192333394068),(375,2576138397605860767789380566040598),(379,8892344070555641061533),(380,70124486732196270763475077),(381,855785096552431766),(385,77078356138430074877042869),(388,1139531666433941652),(400,17047716080),(405,574474002033395896488501248134),(406,9335178535360133865685),(414,1053948428361777309),(417,1139539361270186141),(424,1139543211641315501),(426,15089733908562725355524),(432,9408979020254428250327),(438,1053948428495978655),(439,1148546560793501868),(443,7121271962204766388360),(446,42207978943119045691711682398576099476),(447,76472970796818191319736488),(448,631425893486019173394882666655),(449,9408924968810615922841),(450,139653279383652),(453,9335011874132817518745),(467,42206903836746260348224330628091609246),(473,8449437548707872800916),(474,70124818809619494066225312),(475,7416419872882147139734),(476,1013431975909269657),(477,1148557009710727279),(478,108311694327940),(479,109411205955716),(480,116008275722372),(481,124804368744580),(483,1040449724912705683),(486,15302606948),(491,125358554284229),(492,116561655931012),(493,125357748953220),(494,125358554259588),(497,12027664488512367419398),(502,117661167575174),(503,126457260597382),(504,126458200121478),(507,9408924968811555397777),(523,139654889193569),(524,120406322233476),(526,1139511872942645421),(528,13208332683068297371689),(536,1085491220153893009),(537,9371914347487110922366),(538,139654083887201),(539,73752592523266994566766726),(540,15052948535398095282194),(549,76775091584784699925733529),(550,9408965512754617917655),(555,120960574849172),(559,139102516584605),(562,1108007568822427783),(567,122060220711062),(570,959382182841196677),(590,1013428127148531847),(591,11363716799950899027988),(624,9002961468658854166676),(635,15436906723),(637,1108007568822427798),(639,76473782561672415852069036),(641,9408839397120100843670),(642,107605761626495690282967060),(644,7932928713543084351635),(645,626471412655393112535759913113),(648,1062977070777794724),(651,609138438975003851867372839078),(653,1612420065151172678),(657,1071984270166769830),(659,70126110207819738898407560),(660,131404995559591),(663,1108003719121903763),(665,9334921796642577686697),(674,73753182891143743537709225),(676,104913270300032324553817819784261662443931411302563364869176983684),(680,2515296122367639808584604935618594),(681,138553498525792),(688,564565040003244952883033219204),(693,131957302001836),(694,13134545706772720951337),(695,138554371768492),(697,626473226745220426263781064905),(703,139654084813030),(704,631425893670518145924963172533),(705,139654017630382),(708,8301904129062719357064),(724,128657491796133),(725,74055192922045030581207193),(727,67707705080688879280005253),(767,7674750867053080617093),(769,17047437437),(770,1144052856770666665),(771,5111771402567097126446407678476420),(777,74357940935341590908985522),(778,1144052860663341242),(789,139104060407996),(791,73751596286481079238598804),(793,604183656060510382628707401860),(802,140203706269886),(803,7896021713497137275014),(804,9408965508355497582782),(807,16913358945),(818,14351864145614343290884),(819,11437553313091718209561),(820,138554572243041),(821,14647012050793696116740),(822,16913399905),(823,14942159955973048942596),(824,7748447747163028619411),(825,10920927384338698674214),(826,1391646373409366038),(827,3514653),(828,3547445),(829,869298094524981415),(832,3514649),(833,139104663273524),(834,3547421),(835,3514655),(836,3252519),(839,3481897),(841,3547433),(842,126034501461787381667758092),(843,139654889177185),(844,14610298719827390726178),(845,14905446625006743552034),(846,134702322122836),(847,3187015),(848,623994624701735414256798498913),(850,17047715937),(853,67707705080688879280095385),(854,2924855),(858,3547447),(860,1126034063033335905),(861,139653010137184),(862,129202415255684),(863,9076653871010986516646),(864,756685010740740136),(866,1026900988382969956),(867,67706598095883976588689504),(868,131956428742752),(869,900800198816596040),(870,7932928714642126086279),(871,8560320698775009566884),(873,954843394345042004),(874,864771401797632064),(876,3416421),(877,3481957),(879,2941225),(881,70729281719431207169818781),(882,3481959),(884,9408915961059860258912),(885,1148557007496159389),(886,828750302635278469),(887,15237560107816880586802),(888,1134987379439861884),(889,1143994578694602878),(890,1080944183911415920),(891,72846414577303799280697501),(892,963850593599782998),(893,819735405523927094),(894,1035908187637710950),(896,1139548161053663293),(902,14630977560),(903,131956428759136),(918,684627416702812184),(931,72846562344937563964899472),(934,70730683699002957085638806),(944,1148557009375502524),(945,711649014467035166),(946,7379517371482253041727),(957,1008886589873487968),(969,14631469140),(970,810728206269186100),(980,1040453574142902404),(981,77078356106882334946943136),(986,15302295669),(992,1031430430090764457),(993,569517405582540486678446145689),(994,9408979020254294016213),(1002,1053948428160475305),(1015,8523251547150365376678),(1016,139103322153108),(1017,8560325195777231626436),(1018,4828269244114166902801404125493522720947953693),(1020,15385039458423552778281),(1022,8634089654623218638983),(1023,125359158239381),(1024,1148541614803312848),(1025,71939646596776409286623366),(1026,9335065928324669931654),(1028,604183654732200676539210301577),(1029,1040449725718405270),(1030,8892362091551219843205),(1032,887309742174822532),(1034,11437373174605322534943),(1080,123159530102868),(1081,15034138836),(1082,9002880402216092672153),(1083,3383607),(1084,140203706269907),(1086,837756402579759253),(1087,1139540462862508180),(1088,1396149973036736534),(1089,11437373172956055117855),(1090,1098999269652856979),(1091,1148557009039884501),(1092,1148539965200285846),(1093,1148536116573626521),(1094,1031442526463664276),(1095,1139546511787262172),(1097,1612349146651205702),(1098,1148557009576755388),(1100,869283249036984350),(1101,455608181404255965171851526174),(1102,1085491220154384585),(1103,77076142159802075190575246),(1104,1148557007965880501),(1105,1148557007965921461),(1107,2548021),(1108,529893651406141811864989008023),(1109,76473561187228334476247236),(1110,623994626362167588914137006252),(1111,2287643992259098345492),(1112,7932955736791659724950),(1113,1040449725517078678),(1115,1148557009576886460),(1116,990909030104211609),(1118,887308094182588581),(1119,9408852905719019782279),(1120,9113790554088039424148),(1121,1139534415481462938),(1122,7822288786995836600404),(1123,8892199941622327484576),(1124,1085491220020011168),(1125,1387138925356941332),(1126,9371635122109512581172),(1127,8855126288044705611828),(1129,9002970478057333629075),(1130,8892199942722308997289),(1131,968384434159108228),(1132,1139548159443902652),(1134,1139548159443738805),(1135,9408708773486836048025),(1136,1098999269787607188),(1137,77077654905422054654574742),(1138,70125040170545079710187655),(1140,9076653869361651695763),(1141,8560329705973257527462),(1143,76473561155696537263022254),(1145,1139527817807241364),(1146,1053947328648847525),(1147,3416373),(1148,10367592619970448998420),(1149,9076766473647195152519),(1150,7010591510958125162646),(1151,1148546560659218604),(1152,6641553030194527731764),(1153,7822144650911939199040),(1154,7895931627206777421888),(1155,72846340790327503502999688),(1156,725165861937872960),(1157,139102985756733),(1159,1148557009375518910),(1160,1013428126947205270),(1161,3383655),(1162,626470203840285489743847989396),(1163,9408979019155184738476),(1164,1607841698397339686),(1165,9335052421375286984858),(1166,9076626847212990808115),(1167,1148557008301629628),(1168,1148541613997547673),(1169,123709756276891),(1170,11437553330685045284895),(1171,1053966021823078560),(1172,1139548160517701811),(1173,9224371956933029240979),(1174,8560329705973257527465),(1175,9335137996364538290345),(1176,2287643992258964013076),(1177,869294244422164616),(1178,9371635123209427206198),(1179,72845197092194933510815880),(1180,9334921797191997825177),(1181,74357940935342691024781490),(1182,7416311777694326096017),(1183,7416419867933875028113),(1184,9003042549397011505285),(1186,1391638675888324644),(1187,1333156202632519718),(1188,1148557009711120606),(1190,8523296573793340145704),(1191,1139539361270243502),(1192,120960573808661),(1193,11363716799950899028004),(1194,1396149973036736550),(1195,1053942930132549804),(1196,76473634987712128990462130),(1197,72846414577305998371061919),(1198,1085498367650955437),(1199,76171219038350535756120272),(1200,140204578291884),(1201,74357940935341591244529842),(1202,5111763976437244051550882002862228),(1204,557137400394776016234699104409),(1205,70729281746453355025399953),(1206,7859218300092588294291),(1207,9002839869819446468756),(1209,11437260579115939127321),(1210,1148552611127369911),(1211,9224227824150620070042),(1213,1148557009711120574),(1214,8560320698775009263749),(1215,1031445275242299525),(1216,75566940623001156706558099),(1217,4990042272347147856988088550359193),(1218,2548009),(1220,1108007568553975958),(1221,7416419872882147139732),(1222,1053948428361834670),(1223,77078356138432824461500605),(1224,5111771392894879038909064716451988),(1225,287228385649131817761157406740),(1227,1607811458002108452),(1228,1098996520874180756),(1229,77077654945957200482533521),(1230,1148546562941247623),(1231,8892402629996791275696),(1232,569521335144933125875760955528),(1233,963857191877664901),(1234,1108009218089869510),(1236,118210789040275),(1237,631420149317294897153206124692),(1238,9408965501208202059959),(1239,869298644079460476),(1240,73752887558569537844977832),(1241,8301904131263823216797),(1242,9076694401758298259591),(1243,8892199939423304261792),(1244,9335178535360200933549),(1245,6789154008234084974727),(1246,73751264213560904599675013),(1247,1013428127618302111),(1249,74356059178275094828277920),(1250,72846414577305998371250336),(1251,8523251547150365376687),(1252,139654889406488),(1253,626473226745152854673090322567),(1254,7121271975400382447766),(1255,9408708773487305965734),(1256,7121204408760111628421),(1257,131951596920856),(1258,846777897163235461),(1259,131951596904472),(1260,17047576701),(1261,16913170549),(1262,819750800968704151),(1263,105014636109975),(1264,9408852908469007302810),(1266,138552693219412),(1267,138551887913032),(1268,959382182505652377),(1270,968373436022988947),(1271,1022418282630906004),(1272,968391031027835033),(1273,9408965512751396298927),(1274,1013430327111630998),(1275,1148541614467629206),(1277,1139540463198052540),(1278,139652204830804),(1279,8523224525002509566087),(1280,1148524020133961878),(1281,9335178535360402325724),(1282,16913358975),(1283,17047716075),(1284,5172633491795609871536364742574214),(1285,9298023808193663434908),(1286,8449437547608159715461),(1287,1148555360443285615),(1288,9076874545743393079471),(1291,76775681939149551442460846),(1292,138551351042112),(1293,1612349146651205670),(1294,131954281275456),(1295,1148541614467727510),(1297,7121271975400382398614),(1299,1612345298226036774),(1300,9335133490567028842644),(1303,77078097884015242771964081),(1307,954848893111279751),(1309,131953475952692),(1310,139650057347124),(1311,1139539361538744494),(1312,138550545735732),(1313,1135011022027219100),(1315,9002970490149545255045),(1316,8892371098750474584199),(1318,1148555360443547711),(1319,17047617601),(1320,16913399873),(1323,8892344063958369771656),(1324,14228717655),(1325,9408924974859943280809),(1326,631425893670432554441829171358),(1327,70125113953008977955586180),(1330,139654889177153),(1331,17047715905),(1333,77077913371533558647488681),(1334,9408708773486836179104),(1335,76473192180267822750294161),(1336,7121271975400449630368),(1337,9002857885867424759941),(1338,626468390451434468412533047456),(1339,131957302001829),(1340,1148557009710989502),(1342,13208364209366676987945),(1345,1148557008100319422),(1346,1139544860908814523),(1347,1148557007630377119),(1348,13208332681418425950249),(1349,9003074085041039106244),(1350,1139527817807437981),(1351,14631305280),(1352,11437229051169969717255),(1353,17047437438),(1354,76473782561669116780339374),(1356,11437260579116945760281),(1357,1098999269653364757),(1358,1135030266366763164),(1359,1148557009375109293),(1361,1040453574143418569),(1362,1139516820879220884),(1363,9408924967160811806901),(1364,11437229051170506792998),(1366,13134604257418516668484),(1367,1139516820879220900),(1368,9335151509363249291460),(1369,8781695141208057897161),(1370,9408924972110828986569),(1371,13135104161375536848932),(1372,108312969494662),(1375,16107913328),(1376,139650862424128),(1377,139651399295048),(1378,139652204601428),(1379,1085496166010273969),(1380,16913006689),(1381,11437229051169768464409),(1383,8634058129425827422340),(1384,74357830281905344559374511),(1385,14631485526),(1386,7121289989799294664879),(1387,7121289989799294664863),(1388,139652338819158),(1389,968389382095954055),(1391,129660762420795607546511374),(1392,77078097884013042943402156),(1393,287233222680611878381157646344),(1394,6789194545579406041221),(1395,8892362091551219982469),(1396,73752887671172173986431108),(1398,67103500542410881387151495),(1399,9335178535360469106861),(1401,1053967671761633477),(1402,2941239),(1403,1616826354777866278),(1404,135255702618238),(1405,77078356138430072930951349),(1406,9261364504478491115668),(1409,1031445275377049801),(1411,968391031363379333),(1412,70126110207819738898301060),(1414,1044949476249747589),(1415,8560316187478465257670),(1416,9002970490152766840979),(1418,9408965512754752176350),(1420,140202431144134),(1421,68916594074380352508461188),(1422,9408965512754818957487),(1423,1112523263144796308),(1425,74355948497810652570968233),(1428,122608969900183),(1431,6789217058628868046981),(1432,7416419879479216906373),(1433,1139540463332106397),(1434,1139534415078654100),(1435,1148557009375502556),(1436,2364151247513677956551495202796186372716757124),(1438,76473450475217251330351264),(1439,7932928714642595979412),(1440,9408924973760431792305),(1441,138549740429352),(1442,126457260597385),(1443,138549740183592),(1445,9076798001593969991833),(1446,5172640920948995363429478550716600),(1447,9408979012007084171447),(1448,7010591510958125006983),(1450,828749752879423623),(1453,828750302635262087),(1455,7859159753297432559764),(1456,9003074085041173471396),(1457,1108003720128938134),(1459,1035923583082487959),(1460,70126147096801536703266948),(1461,138549740314664),(1463,1035925232349929606),(1464,569509848836932696514374058118),(1465,8892393620598513279152),(1466,13134604257418516668452),(1468,1085491220154228896),(1470,75566940623003906559590578),(1471,1098999269653364869),(1472,73751743860435318383739014),(1473,1148550411030347951),(1474,1049465172316979241),(1476,1031441426146336915),(1477,8892375602350102446216),(1478,1013431976714576025),(1479,990909029500035205),(1480,67103500524395383366008980),(1481,74357424408490929508909190),(1483,1148555360108077278),(1486,1148536116774953113),(1488,74356059178275094828277929),(1489,7416419867933875028103),(1490,9076766473646994022553),(1492,1148557009039925461),(1493,7416419880578728534151),(1494,93091568137790504300855325),(1495,8449437547607555735699),(1496,9408708773487305867414),(1497,959374484917608601),(1498,604179121407964586716624486534),(1499,7121271962204766388372),(1500,7932955736241568268438),(1501,8043649699386536173714),(1502,1040449725517054102),(1503,990910129817165977),(1504,74357461130824696754151574),(1505,1139540462862344349),(1506,7416419872881677353108),(1507,7859141737249454194841),(1509,9335178535359059861661),(1510,1139534415078768836),(1513,8560329699926145007752),(1515,1139534415078768788),(1516,2924853),(1517,8301904129062719373460),(1518,623995532539951397781544075412),(1519,869295894964731967),(1520,11437553313092724842521),(1521,1108007568553951367),(1522,9076766473646993891463),(1523,73753182904656193365123273),(1524,70124818773587398310961287),(1525,1031441426750709908),(1526,138003609215111),(1527,1139527817807241369),(1528,1139528917520195737),(1531,93091900318791571029073940),(1533,8560329692229227577479),(1537,1139548160853319900),(1540,9408924968811555791008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970206,get4 s1970206 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970206 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb745c089f10c8d 0x4cc0cd80430436 0x3542f6821d026e 0xc8210dc6ab062a) (w 0x1f5418a83a906de 0xad40e78bdd0836 0x86c0eb83db126e 0xef402f8b5b0346)) (q (w 0xb7415b85cd08b6 0x35435585af062a 0x24dc2b586270bda 0x116c1de83db00be) (w 0xb742e385cd056e 0x16bc18a80d50bda 0x86c35581cf03ae 0x21942a4886e843b))) (q (q (w 0x9bc2df86530cb2 0x16bc080866d126e 0x75c1a482cd01c2 0x4cc09b83970336) (w 0x86c10e829b0452 0x87e18a80d50d56 0x181c0de89370cd9 0xd1c14d8229043e)) (q (w 0x75c10d821d0692 0x17b42d780e10d56 0x2062070c31501aa 0x141210dc47b090e) (w 0x2ebc0de421d8db2 0x11c23741bd8192 0xf4237421f8086 0xf944d242298072)))) (q (q (q (w 0xf442ff426f8bee 0xc02e8b1a8537 0x280c2b4862480bb 0x62600d8188859b) (w 0x71a217c01b0fe9 0x6c0f741c78036 0x152600d866483df 0xd52000c01b0001)) (q (w 0x6c33543558036 0x17fe00d866e8b5f 0x1a62303c01b0d35 0x6c11c46658036) (w 0x6e00d85508473 0x10422a8c48f09ad 0x123c26c466b87a2 0x20dc0e4879a8cdf))) (q (q (w 0x97c12b85a08d33 0x15262a4867c8b43 0x34003800b0ef5 0xcf44d9467d9096) (w 0x1cd425787308d37 0x1c32355c47b08f2 0x1cf44518ae1091e 0x1aac39946ff953e)) (q (w 0x1aae45186ff0be6 0x129c39a865d0e7d 0x1aae45186ab0e1a 0x110c2fd810908e1) (w 0x18ac30584b88dff 0x72416347218c4e 0x1d164c7897a8e57 0x1d2e11a801f045d))))) (q (q (q (q (w 0x18923aec5c71251 0x1dce304897b0b62 0xbfa3bac1af09dd 0x17342df8103061e) (w 0x53e081814e8eef 0x194147807d0131 0x77e0ef851080fb 0xd5a3bcc3151661)) (q (w 0x255a3bec23b0482 0x1dfe17d88e303f2 0x1e06068830b1419 0x2eb2042c2630109) (w 0x1faa3c1c5e1066a 0x20923c2c65f0cae 0x1e1e52c88190906 0x2be23c4c4831039))) (q (q (w 0x1e2e0038a930be6 0x115a3c6c5f91781 0x10323c7c3d101a6 0x1f5e1e88457003a) (w 0x14d415289df127d 0xf942fb853b0a7e 0x11e439e8ad31566 0x8fc241881d090a)) (q (w 0x156420d82430aae 0x2aca3fac39d0732 0x11e440e8ad30a72 0x156420d85570906) (w 0x155c211859c90f7 0x178c31348918aaa 0x2b4a44bc5550ab6 0xa1c28748a58992)))) (q (q (q (w 0xa1e2ac85550a1a 0x2f9a452c8a510d1 0x15642aa85e90a72 0x156c2f28626916b) (w 0x196433e48bb8aaa 0x20b445d88650836 0xfb2468c3950fea 0x14ec44848db807a)) (q (w 0x132441e847d103a 0x218443485f115f2 0x219446886570c96 0xe543fa882d1176) (w 0x234632b88648feb 0x17b406a8b5b1769 0x23b623f883c91cf 0x20f2478c48b1039))) (q (q (w 0x2754597490d88f2 0x156c2f386269253 0x11e4416493f8aaa 0xe741ca88e71287) (w 0x1843c4494b8732 0x142435e8101026a 0x239c416894b15a6 0xe741cc841b1252)) (q (w 0x33c4a148e7872a 0xce40808757107a 0x225c0258865026a 0x1a3c42982c5042e) (w 0x1abc35881c911ee 0xaac0f982e7115e 0x24a65ad80af0bb2 0x4d4366847d1079)))))) (q (q (q (q (q (w 0x1f345d580ff103a 0x2192494c35d1252 0x195c416894b9176 0x4d4080883d08f2) (w 0x1e7c14e805f10c2 0xe741cc827f1252 0x1edc3fa8859072a 0x1cc1f7492991ce)) (q (w 0x2b4c07b813508e6 0x16c42db882d08f2 0x106c2ad86270bca 0x21a24abc8d10aaa) (w 0x255c43049678ca2 0xe541ce8399053a 0x255e49486bd0fea 0xc042d886271409))) (q (q (w 0xdd407a82bb10d2 0x4da4b8c5550ab6 0x12c4bcc1350142 0x2554358868f042e) (w 0x8344b887cd03e6 0x24a435e89570f3e 0xe641ae824304fe 0x1fd442c8395073a)) (q (w 0x85a494c8e70f6e 0x7cc4aa8957930a 0x9fc025822b0f3e 0x7cc4ab82e892e3) (w 0x3fc35e49578556 0x22ec502498581ea 0x21824c3c479105a 0x261c41e498f8ca2)))) (q (q (q (w 0xe541ba810310d2 0xe641ce89290dda 0x21a4264878a930f 0x120456986511096) (w 0x4dc069882d08f2 0x106c14e806910c2 0x26564948399073a 0x225c2f08bf710c9)) (q (w 0x34c4298757105a 0x4dc0e480af0196 0x7cc13f89710426 0x1ac434786af11ee) (w 0x1bb407182ab05d2 0x214c014851092e3 0x12c0e081c9026e 0x1a3c4b889570426))) (q (q (w 0x1e7c0f982e90d62 0x261c3e682ab132a 0x9fc49486ed01c6 0xe741cc835d0aaa) (w 0x1edc3fa8859072a 0x2514163439991ce 0x25523fac2ab03e6 0x197433e48e783e6)) (q (w 0x155c15087469253 0x7cc4b947478aaa 0x255e242882c928b 0x2b4c40e8c0910c1) (w 0x11fc24586571096 0xe64386839d0912 0x255a4b8c9d90836 0x25c443286270bca))))) (q (q (q (q (w 0x1c341ca85550ab6 0x14321ccc41b0732 0x15642aa83cf0bd2 0x14245ad8ab892e3) (w 0x1cf456981af01aa 0x1d1c143848b08fa 0x143c286841b103a 0x193a3a3c5550ab2)) (q (w 0x15542ad84b90c4a 0x1ae2327c41b0cfa 0x25c433e864f068e 0x143c45e87471122) (w 0x15542ad823f0a1a 0x19f235cc41b0ab2 0x281a3a3c41b090e 0x1dd427684af0992))) (q (q (w 0x1cf44168ad3035e 0x1d1c245848308fa 0x1ae42cd8541103a 0x121c40e46b98836) (w 0x59a4b8c3cf0eeb 0xb4c448864f096e 0x8fc2878287117a 0x225c2ac85550836)) (q (w 0xb4e2a08788850f 0x20b411f8083050e 0x20c169850c8107 0x20e2ac8555105a) (w 0x11f432588a509d9 0x2074243884b050f 0x1554286859b0a82 0xa1a169c41b0ab2)))) (q (q (q (w 0x22f428742878836 0xa1c39e859b062a 0xf3c425881d0916 0x219404182d312e2) (w 0x1ae41d2839f112e 0xa842ac8555047e 0x7cc17e87cc8107 0x19044ec428783d6)) (q (w 0x178c43285570ab6 0x20e1cc80830b62 0x25e409a81010d79 0x12de2f9890c85a7) (w 0x193e4b3855712f6 0x155c2ad84b70c81 0x20b432788d0896f 0x214c04188610732))) (q (q (w 0x21945d4884a8c9f 0x259c2aa86570cba 0x214c04188610c9e 0xf44043809a8107) (w 0x105425883f10082 0x109403784ef0826 0x8fc152854b0356 0xce4217454b8486)) (q (w 0x289c4f486e70f6e 0x201c2a783df07f6 0x1af21fdc1f30baa 0x1ac327c061018a) (w 0x1b7235cc40d08b6 0x1edc19c856d085e 0x1ffc2048137062a 0x21941fd86b9078a))))))) (q (q (q (q (q (q (w 0x6bc4648757095e 0x152c448842305ee 0x20b442584cd0eda 0x11f423c847b103a) (w 0x20f43e6847f0e7a 0x16c42df85f30bea 0x201c2a786410c8a 0x17543cf84f90a32)) (q (w 0x20c2ad85570732 0x4dc06982d287f7 0x7cc1b482ec885f 0x3f4081876d0f9a) (w 0x7cc10b454b81c6 0xfec32988688a9f 0x17ec15982868d73 0xa1c2a787cc850f))) (q (q (w 0x86410b81c90f6e 0x1c64150898e842f 0x1e7c1fd886900a6 0x1edc0e487f4850f) (w 0x40c05780d10f9a 0x6bc09a813705a6 0x9fc02582870e7a 0xb4e04185d50f3e)) (q (w 0x2bc3db81c90581 0xeac0988331135e 0x152e12181af0a96 0x121441685e50659) (w 0x192c432854b0e1a 0x1a3434588f710ee 0x1ae442582d3042e 0xe642aa855b04fe)))) (q (q (q (w 0x2b4c1fd88690f3e 0x255a10bc0830836 0x21a4502855513f6 0x19f2169c39f07f6) (w 0x21a4169832d8ca6 0xb4e10b841b07f6 0x244c473863514f9 0x84c2a5c68b10ee)) (q (w 0x1f343db81f30392 0xb4c39e830f062a 0x1e7c041827f042e 0xd210bc3fb10d2) (w 0x239c161836504a6 0x244c43b88f70556 0x1a3436c84fd0d16 0xbfa01ac4f30392))) (q (q (w 0x13f2169c2fd16ce 0x142c39e4365932e 0x20b4432869d1096 0x11e4325865308fe) (w 0x142e10b83fb10d2 0x162235cc4750ac1 0x1d5e035871981a6 0x2eac10682fb130a)) (q (w 0x1cf440e882d035e 0x11fc23e84791096 0x14641cc824308f6 0xd4109476d842e) (w 0x7243b687cd03e6 0x9fc28587b70bbe 0xfec434879f0106 0x1db623f870c8a17))))) (q (q (q (q (w 0x106c01a87cd061e 0xa1c38647f58baa 0x8640f987cd061e 0x9fc0e487f50426) (w 0xfec434879f0836 0x20e041850b042e 0x20c3db83150ed9 0x20e20d82170a16)) (q (w 0x212c25b84af1059 0x21842aa87730cba 0x155c1cc8083053a 0x20c14e886111a2) (w 0x21944d7893e842f 0x34c09b42878486 0x218410b896687f7 0x382041c083053a))) (q (q (w 0xa6c35e421792d2 0xa9410584250212 0x14d429f853b0086 0x202c1f285f71566) (w 0x2074569884b105a 0x122c23f8489090a 0x106c1218557047e 0xa6e04188590ab2)) (q (w 0xa9225bc5f10c81 0x1c32285c53f0a76 0x143214dc41b0536 0x23a229fc50f117a) (w 0x20b23b9c6bd130a 0x25e41df847901a6 0xfb441e8403026e 0x12dc4fd8a068feb)))) (q (q (q (w 0x15542ab855b073e 0x1ffe04188590732 0x1cc03788910549 0x1fd43ab83bf12f2) (w 0x6bc1f68243047e 0x212a1f6c7ff0536 0x250c41e83ed08f6 0x166c40143ed907a)) (q (w 0x194276820b054a 0x121c1df884b00d2 0x4c4594810301ee 0x155c11f83a3026e) (w 0x207414d85590486 0x20c42c83ed07ca 0x1fd61cc83aa80cb 0x1d1e14d81af0e8d))) (q (q (w 0x20743a380650fe9 0x20c42c83ed07ca 0x1fd606283be80cb 0x1d1c032842f003a) (w 0xfb41f2881d0536 0x281a032c08310b2 0x10be1cf84b71176 0xe642ab855b00ca)) (q (w 0x20b2032c08310b2 0xf9440e80650906 0x196041885907da 0xfa441e847d1039) (w 0x20c42c806507d6 0xa94212809a80cb 0x33c01f8203010e 0x1624524813501aa)))))) (q (q (q (q (q (w 0x18423d884b035e 0xa6c121823f0006 0x216423e881d116a 0x142c291409b8106) (w 0x25e4039806f0416 0x212c0d787570d7a 0x155c11f85f908f6 0x2074032829b0486)) (q (w 0x26c041885908fa 0x6ac1fd87728407 0x884285820b00de 0x26c10185350a56) (w 0x155c11f847d103a 0xa6c1cc85590486 0x10bc032808310b2 0x21641cc85570ab6))) (q (q (w 0x40c4ee409b8106 0x14d429584730442 0x26c41e85f70876 0xa6c2ac82430aae) (w 0x26e032808310b2 0x2432101c0431375 0xc3c59f43998bee 0xf74105802907db)) (q (w 0x1094037840d00ba 0x2074425850b035e 0x120c240887b107a 0x14d4295822108f2) (w 0x19404d882d0732 0x8fc041829b10b2 0x1762ac82430aae 0x19607b80c50265)))) (q (q (q (w 0xefa037c65b10c9 0x1f9a041c0290146 0xc2c2b0409b8cc2 0x179431242218566) (w 0x2f3211fc5550ab6 0x10ec5bf42438876 0x13f214dc4af0bca 0x1132129c25104a6)) (q (w 0xe662ab855b0be6 0xfee03481d50465 0x2e4a217c5b905f9 0x19543f3444d97c6) (w 0x152402c450b80ba 0x14d62578c0280b3 0x1f9c2aa8ba900dd 0x40c17d406f80ba))) (q (q (w 0x20f41cc884a8a93 0x142c43484790902 0x1d1e0238be48ac3 0x1f9c330806f1095) (w 0x20b4285886900ba 0x11c1f7405d8ac2 0x19cc36f8a1a80df 0x158606781308a17)) (q (w 0xb0a3abc05b0269 0xfba3b9c1c90bbe 0x108c47847e78082 0x155c2d184891096) (w 0x1ffe430805d0aaa 0x1cf2403c02703c5 0x132c27347ff8ffe 0xf2c28044e78962))))) (q (q (q (q (w 0xf8451341cb8396 0x19443ff41f583ea 0x1cf41cc88ec87c3 0x197442583e110d2) (w 0x12bc11f43e18ffe 0x156c2f98640847f 0xc341d7473d8aae 0x8422b47ff86e6)) (q (w 0x21ee2598bc290b3 0x21842d184230f11 0x1742aa85570ca2 0x25fa3c4c23f105a) (w 0x1e2450240d781ae 0x8fc4a147899096 0x21844cf881c847f 0x15542ab865708fa))) (q (q (w 0x212c11f886500ba 0x8fc1cc883c847f 0x8fe425878910d2 0x1964143409b8136) (w 0xe6623d823e850f 0x4ca3c4c5b10c4d 0x1cf4434484b81a6 0xd7439ec23f0ca6)) (q (w 0x8fa448c399107a 0x20b2143c09b050e 0x225e11f88bb0902 0x4d440e864f1059) (w 0x121c24081310dda 0x219444b83970726 0x8fc1f086590e7a 0x26e04d8399107a)))) (q (q (q (w 0x173c0e485e310a5 0x23dc31d84670586 0x1abc3c5886510d2 0xba432c86530e7a) (w 0x1f3435e82bd0556 0x38c081810101ee 0x9142ad879f0136 0x8fc1f085590836)) (q (w 0x17644488399107a 0x1dd204dc2870f6e 0x1974430859f0a8e 0x1742aa85570136) (w 0x120411f405d847e 0x20b432c894a8137 0x174198823f0136 0x26e0d1856080bb))) (q (q (w 0x37a11fc4cd04d9 0x37e5528aaf004e 0xdfa10cc0530431 0x17418142458692) (w 0x72419a82c0850f 0xe4e32c87ba8607 0xe6629d84230815 0x1c321f0c0610de1)) (q (w 0xc3c5d8441b898a 0x15561a483b088cf 0x1d0a2abc6610f4d 0x156639287410d56) (w 0x156e187837505fd 0x91a2b0c2090a61 0x17417f836b06e2 0x5600880148c77)))))))) (q (q (q (q (q (q (q (w 0x193e3a0830b0fa1 0x1992355c6551431 0x6bc2aa42818502 0x150420546bd862a) (w 0x17d42ad473d8846 0x1dd60d288c88ab7 0x245a3c5c30f0261 0x17447f479f80ba)) (q (w 0xa0614182808f6f 0xa0413480590429 0x84c01d85af0cca 0x145202cc03b03de) (w 0xb620f7c5e30c46 0x12cc3ba4269862a 0x70c19b82c08c47 0x12de2bb84b68387))) (q (q (w 0x1dd62fa83750c85 0x273a3e6c1f30a41 0x3fc3bd481d861e 0x20f62e1850c905b) (w 0x64429c0130429 0xeaa00cc0eb06aa 0x17418a81af1356 0x21962b481e290c3)) (q (w 0x91a1b7c05d06dd 0x174493424780ba 0xdb602e836c90d3 0x22b23a6c05d0e99) (w 0x1741a1489180ba 0x225e02e898c8687 0x257a19ec05d0679 0x17437148a580ba)))) (q (q (q (w 0x22b602e895a8dc7 0x23d20dfc05d037d 0x1744e248b580ba 0x46602e81189177) (w 0x253a45ec05d147d 0x1741be48d180ba 0x23a602e896a86fb 0x1a471c05d11c5)) (q (w 0x17453a400780ba 0x23c602e899a91db 0xa3a477c05d11dd 0x174005428f80ba) (w 0x3602e800c8017 0xe0247ac05d1339 0x174517438180ba 0x243602e8ae091ff))) (q (q (w 0x26aa48bc05d15e5 0x1742c0492780ba 0x24fe02e8b4c8b03 0xb5a4a1c05d158d) (w 0x17457d42d780ba 0x253e02e8b409297 0x1eaa4abc05d1679 0x17437b47ab80ba)) (q (w 0x256e02e8ace8def 0x29ba3fec05d0ff9 0x17454a495f80ba 0x1f5602e87d492cf) (w 0x1a6a2d4c05d0b51 0x17403e469b80ba 0x1d1602e874480fb 0x20b202ec05d0efd))))) (q (q (q (q (w 0x3cc378477f81ea 0x1cd40d0871e905b 0x270c16949699132 0x25ae15985f506ea) (w 0x25c60d181af0ea9 0x1bea4b9c0070f29 0x1bc24bfc007001a 0x26160058007001a)) (q (w 0x1c006800b0df9 0x263632c8740930f 0x213a218c1b10861 0xa2c19e498f8cae) (w 0x265e1a2836e932b 0xeaa4cdc3af0762 0xa2c149889706de 0x151c5c5499b9336))) (q (q (w 0x15941b7499d80e6 0x340058972933f 0xec4149836e934f 0x159428749ab8756) (w 0x25c24d7c54303a6 0x195c3dd49b3817a 0x270632b86f09377 0x150c0e985650a21)) (q (w 0x271619f87d49387 0x1b06003800d0d81 0xdbc4ecc7d5075d 0x26ae4d5834d067e) (w 0x1f543e0860d09fd 0xd242aa88c7083a 0xdac3ea441d8bce 0x29c227fc3b10756)))) (q (q (q (w 0x13fc19f88bd0faa 0x23441c38b828aab 0x170415a8a5c8f83 0x23062d888c0918f) (w 0xcbc17e81711151 0x17d402e82470572 0x22a60398a56865f 0x1c924eec4f30a01)) (q (w 0x2d605a871d017a 0x22824efc54716e5 0x151c11a47c18f82 0x196c3ef48a1853e) (w 0x27ae32d86d493c7 0x27e606080cb0ef5 0x28161468295048d 0x26aa503c5470462))) (q (q (w 0x6943a44a138632 0x27143ff4749835e 0xa2c149832e8fff 0x29e2197c3750752) (w 0x1edc02e49c589ae 0x28562a3841080bb 0x1c006800b001d 0x17c42be897a9433)) (q (w 0x2896269867c9443 0x1692515ca0f1435 0x283a516c4230a8e 0xaec3c64a0f92c2) (w 0x1b0600586c0945f 0x91a4bfc00b12fd 0x172c4964a3186d6 0x151c3f94a338f1a)))))) (q (q (q (q (q (w 0x6843ff84fe8fe7 0xec4149836c8fff 0xdc451840cd819a 0x7ec02f822c8527) (w 0x8d42a181e89463 0x14f45194a35845a 0x28e632987ca9467 0x150c2b185e31079)) (q (w 0x7a4117483d9806 0x250c1d64a3f8e96 0x13fc4ca86e2948b 0xacc5d0889689ff) (w 0x236e46d82348dc7 0x8da038c0711141 0x91a450c547051a 0x151c47245698ad2))) (q (q (w 0x1bca472c0731152 0x17c378499580be 0x6a427f4a4980d2 0x292e24784b889ff) (w 0x236a529c4a7134d 0x1e3451982b9140a 0x3e4416478d8402 0x236e1f88410905b)) (q (w 0x28ce2d885bd0a25 0x3e607c80f30de5 0x83a4dac9b5077d 0x8dc1198a5584e2) (w 0x108c434899c94c3 0x13fe18684fe933b 0x298e07a80ff0d95 0x29a60d1833d0761)))) (q (q (q (w 0xd3419f836d13b1 0x23ba066c19b019a 0x276649c834f0516 0xa742b382930751) (w 0x18241974a6f861a 0x18a2197c30d0aaa 0x244c0184a718686 0x9ac35183cb14eb)) (q (w 0x7242798035058e 0x23ba01ac2ab0bc2 0x1a4c53a42c784e6 0x72427e86dd0dae) (w 0x23fa477c2ab09e6 0x129c36048ff8b26 0xbf433d82d294eb 0x19e40e181c694f7))) (q (q (w 0xb0448585048387 0xeac12d836e838f 0xd3c0d18939116e 0x103e1ee840e8a0b) (w 0x18a2485c56706dd 0x9740f14a7f8c16 0x243c48588b683c7 0x143443285129503)) (q (w 0x78428948658bc6 0xa2c1d44a9587a6 0x2a8630585a8952f 0x1e32287c50f0a1a) (w 0x80411a8073024a 0x2aae15c87ee8f1b 0x143a3eac7d50469 0x158c2f182a30b86))))) (q (q (q (q (w 0x1b940e580308547 0x1abc35886d90d1e 0xaac0e484f30bba 0x29ec2dc893e8a1f) (w 0x288a49fc3750bea 0x288207dc19b01f6 0x288645e834d06de 0x1ffa151c5410545)) (q (w 0x14cc14947ff861a 0x2aee15188449447 0x1da55ec84d1036 0x2c36540778072) (w 0x28fa563c00d000e 0x250a51fc30d03f2 0xc8c3f740b98172 0x18a2502ca05064a))) (q (q (w 0x15dc5494acd895a 0x2b762b38246959f 0x170c3068ad10c56 0x9c42cf4ae18c52) (w 0x2bae28788e684e3 0x9c2578c57b0f3d 0x14dc5b0427184f2 0x15a6306856895e7)) (q (w 0x14fa136ca2504d9 0x18aa512c6250b86 0x15a61a186290ad2 0x21a3c1c2ab0f05) (w 0x133c2814087804a 0x1e0615987808a07 0x85a0ffc31103fd 0xc5c1fd4217862a)))) (q (q (q (w 0x139e0cb84e687f7 0x127a54ac5eb1529 0x17e4568449f8bb2 0xe0626a838095a3) (w 0x73200dc24f0035 0x17740e541cd8bbe 0x135618986e28397 0x1072371c3131335)) (q (w 0x6a437b441d8626 0x33618c80cc8def 0x9b22aac30d0aa9 0x178c2b4423f847e) (w 0x10de2f6843684db 0x25aa2b4c2b3118d 0xc644ec48c7860e 0xc60e4803092d7))) (q (q (w 0x1f23d5c30f0f55 0x177c477407d8356 0xd4c259837e91df 0x131c25384e486a7) (w 0x18ac3068adc9337 0xf6428849d98c52 0x182c2538a0295bb 0x2bee45388e695f3)) (q (w 0x2bfe489868f0061 0x1b8417584630f99 0xe42580c1f30d5e 0x118c28f4b058d6e) (w 0x2c2e35786e105da 0x2c4e1768af50f99 0x2c5e2dd85c70609 0x1f02455c5411155))))))) (q (q (q (q (q (q (w 0xc3c4ab44cd899a 0x179c1a089b08f83 0x1d3c05e87ac9637 0x2c8619183888e9f) (w 0x2c960d7831511d9 0x131447a800d12e5 0x2c9e3058a9292e7 0x13a21ecc3f907b1)) (q (w 0xbfa594c4a7098e 0x14fa595c5bd0b96 0x2bce27a8af304ba 0x1ef202ec31100b9) (w 0x2a141234b2d8caa 0xf0a468c5e711a2 0x2a16005800d000e 0x2cbe2e185b50c51))) (q (q (w 0x2cee32f86611099 0x71a59ec4c5157d 0x71e0e488f70db2 0x1b0210ec8f70439) (w 0x10fc4794b3f8952 0x288444a48f3818e 0x2d2601384569683 0x2b824bec3d512fa)) (q (w 0x221a5a6c5f90a76 0x26e62f286091372 0x1b3a5a9c4a70f25 0x11625abc4f50a72) (w 0x10f44c08b7f01ba 0xec24c0c5e50c16 0x7a2163c3ab058e 0x2d66117874b04be)))) (q (q (q (w 0x169a139c273048d 0x24b25aec29d14de 0x181a496c3c3077e 0x1caa199c333066e) (w 0x2ca438646078bbe 0x1cae26f871f12d2 0x29c62f284b514e1 0xf54005800d0779)) (q (w 0x341e0845c9653 0x245e0058007122e 0xb1e1a781a9058d 0xd5a5b0c4a9134d) (w 0x3d45174b65864e 0x34c3bd4a2f8622 0x23404c4b67818a 0x2660788a90811b))) (q (q (w 0x42c00580071259 0x3c6517853d133a 0x3c45708a050f19 0x179429e82010622) (w 0x2f32078c5f9095e 0x1c00683c1077a 0x2324085878d8016 0x72427e492d895e)) (q (w 0x28162ae8563108a 0x1fe63fc89510581 0x25463ce88450392 0x17fa548c2930e99) (w 0x2f322ffc0b10176 0x17fc1994ae187b6 0x17fe15587728667 0x23dc58086351615))))) (q (q (q (q (w 0x7cc15584f30ee6 0x22f41cb8b508c6b 0x95603d82549603 0x1ae62df85c10d71) (w 0xf3c2a08a8b17d5 0xd92545c5e50ac6 0x7242ef850b0b0e 0x10f422a436589e6)) (q (w 0x10d2285c5e50952 0x2ec01844358ca6 0x23dc34786e50c0e 0x161e15586af0d62) (w 0x9ac353868f0031 0x3ac00080bb039a 0x72427985870132 0x2a0200cc1f30556))) (q (q (w 0x242c1d440eb9442 0x12a426b41cd916e 0x4ac450490b8c8a 0x2dfc22c83db03d2) (w 0x16fc4858b3708aa 0xd3445e87450af6 0xc644d581cd072e 0x24da0e6c5e5053a)) (q (w 0x1162450c31900e6 0x182c21e84a110fa 0xc641d4487d8bca 0x14dc579490b853a) (w 0x198456049ab8ac6 0xa7418983a89503 0xc4c0e782da9583 0x8ec11e838c95e7)))) (q (q (q (w 0xd341b78744871b 0xd5c19285ce8e8b 0x10f459b89b909ee 0x179448789c50952) (w 0x141ed4b0b8c12 0xb2e16582bd08ba 0x15ec3148a711615 0x17944e2897b0952)) (q (w 0x39c38f49c58c12 0x37422e40e781de 0x34003800b0782 0x259a538c5e51652) (w 0x181a1c3c609070e 0x1b743498679002a 0x177c0e488ef16ea 0x1dca477c1f30556))) (q (q (w 0x1c0615588ef0e02 0x2d462f284b51795 0x300c41e860b1651 0x23bc2c58364907b) (w 0x17d43e5436583e6 0x2114423874511de 0xe8449687b30f3a 0x179444388950aba)) (q (w 0x2db6254867c8b17 0x3ac2c58b77895e 0x42c549458b8bca 0x1d0a5bdc4af1192) (w 0x2dec0d78b8788fe 0x162c5cac85116f7 0x2e6605981c68b17 0x1f2c2fa8745127d)))))) (q (q (q (q (q (w 0x211442387550032 0x1c1c3d987fb0f3a 0x3406e40198e12 0x19140d784c50e0f) (w 0x16fc2bd83af16fe 0x1d1445e836f1286 0x2ea42b386eb0fe2 0x17942578895067e)) (q (w 0x179407586eb0032 0x2db200cc58b172a 0x162e2b18b371752 0x2e52384c1af1259) (w 0x185c33180190b16 0x661c7858508f6 0x157428583c50371 0x14ec2bc859f0cfa))) (q (q (w 0x18d435388470db6 0xcc41cf88bd0586 0xe7e15581c908f6 0x18a42c5c60b0cf9) (w 0xc3c3e5839f0c6b 0x11fc23e87351036 0xe7e2ec847b0bca 0x1cd249fc47d1035)) (q (w 0x2db41cf4b9588fe 0x11ec3d9879d108a 0x11fc391439f8032 0x1c3834b9b8e12) (w 0xe84464810b122e 0x1c2425785e5069e 0x16402782148e0f 0x1ce4156833703ea)))) (q (q (q (w 0x181c39d871d0e16 0x1b7433c847f0582 0x71c0dc868d0dc2 0x11fc39b404f8392) (w 0x2c5c0f5804f066f 0xe6c06e809d0142 0x232417b8b4d0362 0x2bc1e283db07e6)) (q (w 0x17145eb8bcd16fe 0x1c1c4fd86290aba 0xc6c25785e51736 0x1c92027c39f0e12) (w 0x1c24027809d88fe 0x229c492404f873e 0xaac3b5839f8586 0x255c1d787cb06da))) (q (q (w 0xcfc4a1834d0662 0xe7e155839e8e77 0x1642ae828104a9 0xab40fa887f0b5e) (w 0x1b8405780bb0162 0x19e44a882c10ee6 0x72442487fb0d26 0x2ac2058c79d108a)) (q (w 0x1b742b68a05078a 0x1e742f284f30162 0x14ec28b40b1908a 0x211c2fc8579040e) (w 0x1c5c1cf87cb0162 0x1cec44c81ab072e 0xcc41a788bd0eaa 0x206c23f87350392))))) (q (q (q (q (w 0x18d43ce884508fa 0x1ed45b6847b0bca 0x13c00c847b0f66 0x2ee5ec82c08163) (w 0xf142ae80af0372 0x10f4285862517ae 0x72425785e50c16 0x1cbc44e84dd03eb)) (q (w 0x18c4230847f08fa 0xcdc1988709095e 0xd3438489430232 0x3bc4984255867e) (w 0x2f5c3958727015e 0xcdc38481c908fe 0x250c1d4835d0526 0x18a42b385c50c1a))) (q (q (w 0x12bc2f2825513f6 0x27212acb9b0e12 0x13c05882550e12 0x150449f40198032) (w 0x13e1a68563144a 0x13a04ec47d1579 0x161404e85e516da 0x201c22e404f89f2)) (q (w 0x17143058b290a2a 0x27ec312834d0b86 0x642b1804f095e 0x271200cc47b0bca) (w 0x13e2fa823f0f6e 0x21dc1c388150ed5 0xb0c42386a3121e 0x13c3e582ab11de)))) (q (q (q (w 0x11844dc88870aba 0x1ecc0e487df0bca 0x21442ec833116da 0x11ec3d987df0caa) (w 0x2745b68628813b 0x18243ce85e5108a 0x11ec3ef865510a2 0x2745b68b36813b)) (q (w 0x11ec3ef865510a2 0x2274085409d8032 0x12bc3d280b1898a 0x7d40588856847f) (w 0x8fe19884af047e 0x2f3212ac4c5172d 0x8fc3c642818782 0x24b4225889c847f))) (q (q (w 0x11fc23e87290fb2 0x19543c887e103ea 0x64230823f0c62 0x7d6198809d095e) (w 0x19543de80b1134d 0x12bc00c81f50f4e 0xcd40e140b1813a 0x6e43ad802f0dba)) (q (w 0x3141e28bef0de6 0x2f345bf8743015e 0x91c133847f17ae 0x1e9443388570fda) (w 0x12bc2f287bd1026 0x195454741b98f6a 0x1714306860b0372 0x27ec314855d0ace))))))))) (q (q (q (q (q (q (q (q (w 0x642f280b1112a 0x208a058c09d095e 0x19c59b81b988fa 0x70e2578c030b8a) (w 0x19540fac47d0fb1 0x300c2e280670386 0x6404e80b1095e 0x27645c8b948033)) (q (w 0x274058c43d0cf9 0x27623d801916da 0x1c320e1c0d50c5d 0x12bc46e860b164a) (w 0x8fe04e801908fe 0x18ca133c0d50fe1 0xab60a480050192 0x10f426289e1113a))) (q (q (w 0x1d0c58d84cd0e1a 0x117c2f28267063a 0x2a3a161c2e5095e 0x195439488b9087a) (w 0x27425780190586 0xac5e342c3847e 0x1c9c57888d0863b 0x12bc1a882670e86)) (q (w 0x88418e8b3484cf 0x1efc06a82b30616 0xb0c13386550e52 0x11fc11f809d0032) (w 0x22e459b8b86847f 0x99e2578c030b8a 0x1954161c47f0e51 0x22e4164834904ce)))) (q (q (q (w 0x6411f8c030b8a 0x73200cc09d095e 0x19f204ec0cd08c2 0x90404e84db10fa) (w 0x17944b580cd08c2 0x33645e89d8813b 0x2765ca85e5013a 0x27604e858b11b9)) (q (w 0x6404e847b16d9 0x7ec1e0409d88f6 0x1df45038bef11e6 0x2c7a0e6c0730482) (w 0x5a44c98b0b015e 0x1824314833108c2 0x134c48d41fb8bca 0x7ec3b5867d087a))) (q (q (w 0xd0c4b38247064e 0x206c3c781e9039a 0x1ecc02787cb08fa 0x1f7c42285d508c2) (w 0x179430486291372 0x13c05888b8809f 0x19545ca885116da 0x11ec00c809d0fbe)) (q (w 0x13c5b6883c809f 0x1db2027c01908f6 0x15ec1bc8645098a 0x179425780cd0e12) (w 0x2014165409d96f6 0xaf45ac8009014a 0x10f431285cf0b1a 0x2c625785e50c16))))) (q (q (q (q (w 0x2c20e6c0b3093d 0x15e413c84f70bfa 0x5a444e8a2d09ba 0x11fc23e872b0e5e) (w 0x1c2414e846105ca 0x179425780cd0482 0x1dc51a40b18c62 0x7e447e85471346)) (q (w 0x1ffc4af8293147e 0x1de11d829d061a 0x2c40fdc47f0e4d 0x179425780cd00ee) (w 0x13c04e84610e12 0x182c3b6409d8032 0x12bc384809d11ba 0x11f4397409d809e))) (q (q (w 0x131432240b188fe 0x42c2f28916847f 0x1fc447a87f484cf 0xb2e20d8742857b) (w 0xd5c21e832713c1 0x69444a89b9134e 0x179439287bd125a 0x42c563431d895e)) (q (w 0xcd454d8992866f 0x2a4c3ad8771087a 0x22a43c782bd0fda 0x179449681a5033a) (w 0xcdc44e82cb095e 0xc743da84af08fa 0x26e402e897e8597 0x42c13381211526)))) (q (q (q (w 0x29e202ec4af125a 0x17d43db870d098a 0x12bc3a187271372 0x3c40ff83f0863b) (w 0x24bc0f482bd0fa6 0x151c44e88a90f1e 0xb2c18e805d0846 0x17623f84af08c2)) (q (w 0x3c621e82ad13c1 0x3540ffc47f0e59 0x1c48b800b001a 0x117c2f284cd01e2) (w 0x12bc1a888d10482 0x12bc06a826681e3 0x3c607881b884cf 0x2a4c21e88b9170d))) (q (q (w 0xa340788a2d0af6 0x174257835111a2 0x4b447283be80bb 0x7a421e8459018a) (w 0x674454878f09ba 0x151c44e892f0586 0x11840fa84231192 0x3c631884af0bca)) (q (w 0x6e607882670161 0x11640d982d100e1 0x10f44cd86291172 0x28b413c8a8f0c16) (w 0xa340dc84231192 0x3c422f835111a2 0x12bc2f2805d0caa 0x17945bf8ae080bb)))))) (q (q (q (q (q (w 0x27402e40f1895e 0x12bc41e804f0032 0x214200cc019009e 0x21343288b6d0f8a) (w 0x206a027c47b0032 0x19f423e850b079e 0x2765b3845880bb 0x13e23d805d009d)) (q (w 0x179430480191405 0xa0202ec04f095e 0x23d45948007001a 0x6e62578b8d098a) (w 0x10f4133c0670161 0x1bac45181b914e2 0x2fbc5b241b9895e 0x225421e89e11172))) (q (q (w 0x2a3a140c5e5095e 0x99a156cabf0cbe 0x6e4156843d0502 0x12bc00c89b900ba) (w 0xef422a405d809e 0x171406980c50016 0x17945018a2915f2 0x274c3a141b9895e)) (q (w 0x6e4140c47f04cf 0x6e602e804f0032 0xab65278a1d0fd9 0xa3c20c805b0119) (w 0xcfc45e842d018a 0x19c5bf8459010e 0x142c3148b51059a 0x2afc02dc60b087a)))) (q (q (q (w 0x12bc0d784ef0bca 0x194402d8a92810f 0x17940d784ef010e 0x6e414082ad095e) (w 0x66027801900ba 0x27ea027c0a101b9 0x171c1a48af30ad6 0x16e2f284af1406)) (q (w 0x17643b83311609 0x18a4043c5c501e1 0x23625785e50e0e 0x179404680871405) (w 0x160c2d14087895e 0x3c62578a70811b 0x35c0dcc00b0781 0x2ca40788bcd11e6))) (q (q (w 0x6bc3e040f1895e 0xd245118ac08503 0xaf600c8a58851f 0x1e4a161c35111a1) (w 0x6443842cb898a 0x2d4c46442d188f2 0xaf423f8731035e 0xc7600c847905a2)) (q (w 0x2e3219ac47f0e61 0x20cc19a8b530596 0xc7441782d10ca2 0x1c0218ec01908f2) (w 0xb2c272433595f6 0x20cc15e8b530846 0x1f6c32f882f0caa 0x11e400c82d1063a))))) (q (q (q (q (w 0xaf60d7899c8033 0x14fa165c47b127d 0xb242e1834d0692 0x3ea168c5631806) (w 0xf0c0f740fb861e 0x2c0038b29001a 0x2ecc0e141ef8952 0xc7610487ee8387)) (q (w 0x1bca19bc0cf08ad 0x75c557434381a6 0xe1e00383c086a3 0x2aaa051c0a301b9) (w 0x102a1cfc7d506d6 0x1d0a20dc415007a 0xe5c591444b919a 0x11762e685bf117a))) (q (q (w 0x4d422fc0c51329 0xa2410c44cd8dda 0x134e1b589768433 0x1dca161c2410585) (w 0x215a26dc6070666 0x22ca28ac85f11de 0x132423645178206 0x16be035884a8b17)) (q (w 0x11b22e1c43b08d9 0xabc41045fd8b6e 0x1836427883110aa 0x14b429580470415) (w 0x46419d89428417 0x522317c9b7115a 0x5c4054832702b2 0x97c0ab802c8c67)))) (q (q (q (w 0x10041df823d04c6 0x11b45f1856b07f2 0x18a431585b10bc6 0x98e05481710c66) (w 0x15ca31ac10b0859 0x129c30586350846 0x122c3984573887a 0x15ce2f285728c6b)) (q (w 0x1062375c65f107d 0xffc27d8a3303c2 0x1c0624e846f07f2 0x1c04383c6eb0fb9) (w 0x139400c84231406 0x51c1ab8171028a 0x98427481a1032e 0x182c25386290c4a))) (q (q (w 0x1bc13e8246828b 0x1e1c27d846f0bee 0x51421685990b1e 0x51c0b8817502e6) (w 0x1394274819f0ae6 0x129c312862904c2 0x108c3c3406f8c16 0x230c0a2c7dd0dd6)) (q (w 0x15cc0d0801900de 0x129c27284e9033e 0x5c4238814480df 0x1bc2d885b70942) (w 0x6840cf80190ae6 0x129c27484e50c16 0x1bac13184fa80df 0x280c2d885b70942))))))) (q (q (q (q (q (q (w 0x1baa0a2c60b08f2 0x178c31481591186 0x108c23c860b028a 0xe3c27284250366) (w 0x51603784a709d2 0x55c1ab82cf0265 0x280c16683270a26 0xfe41ff84010c52)) (q (w 0x11c423785b10b7a 0x182c22088c304c6 0x694272842300de 0x1bac0a3c4a709d2) (w 0x108c23c838f028a 0x24120a2c4a709ca 0x13a426f8b8d028e 0x19444214147894e))) (q (q (w 0x5d6242873282e7 0x1214133419788f2 0x98e2428724833f 0xd842728423033d) (w 0x5140a3819704de 0x129c272842308f2 0x11bc00483ee828b 0x51e19386330292)) (q (w 0x11320cfcbe307dd 0x51e0a386290b62 0x25343a789310f59 0x70424187d90eca) (w 0x82c401802d0422 0x2142cb858f0832 0x2cbc31582410586 0x40c09081250292)))) (q (q (q (w 0x2f8c07180a90c66 0x230c0a385f709f6 0x6945c6806f0882 0x6b42168c0307ae) (w 0x129c30584e509d2 0x111c3c38145088e 0x2b44123402d828a 0x11b45f1811307de)) (q (w 0x16c42b3859709f6 0x56459786290c56 0x13a422088c30286 0x182c495806f09ca) (w 0x120c3974085894e 0xbcc2964159890a 0x16642cb858f0752 0x524597862b06d6))) (q (q (w 0x2f8c05486330226 0x230c0a385f709f6 0x1bc272860b0882 0x99e25384e90352) (w 0xb60a2802d02b1 0x15ac21482670365 0x18a4315823d0bc6 0x13ec05486330292)) (q (w 0x13a430581470bee 0x110403784a709ca 0x21421641459186 0x13942748145034e) (w 0x19544194085894e 0x15cc2168b970fb6 0x2e340d281ad028e 0x182c22088c3010a))))) (q (q (q (q (w 0x1bc25384e909ca 0x644124085805a 0x6b40a3c573028b 0xb425384e509d2) (w 0xd040ab4267810a 0x10f45eb87b10942 0x514253860b0032 0x1bc30586830c52)) (q (w 0xb404284a709d2 0x2dfc05184a08587 0x1e1c2f2843d17ae 0x51c0d382c3057e) (w 0x13a4272860b04ce 0x216042802d094e 0x19444128a1f1065 0x13a425086330032))) (q (q (w 0xb42128573105e 0x18a427280850846 0x512051c60b094e 0x10942b980a30882) (w 0xb425384e5010a 0x18cc27d81448147 0x16dc25085b109d2 0x10942b980a30c16)) (q (w 0xb425384e5010a 0x137c32f8902828f 0x15cc211882f09d2 0x129c2728085084a) (w 0x13ec41241a7805a 0x99e0a4847f0152 0x99c0d4865f0fb5 0x15ac11e81a70e62)))) (q (q (q (w 0x178c25081470c56 0x20bc05185b10b6e 0x21421184250ae6 0x13a4272806f005a) (w 0x20ba016c4a70c16 0x194441f406f8ca2 0x159c1a6862a810b 0x51e261802c8147)) (q (w 0x7a20d3c5b1085d 0x99e11a822d0a0e 0x9f42bf8c0300ed 0x268c1338063011e) (w 0xe8c45e81f911fa 0x18a4312834d072e 0x23742d885f50bf2 0x6840a3860b094e))) (q (q (w 0x452161c1af0362 0x268c15d826700c6 0x22f40fc88fd05fa 0x18941a683970746) (w 0x512166c8dd0c52 0x51c167c1970bca 0xaa447c4341835e 0x81c07182fd023e)) (q (w 0x13dc4c043579522 0xb4412849700ce 0x17640298357090a 0x1c54399879b0166) (w 0x61446e87b10ea6 0x6840d782cd0362 0xe5c1a68331028e 0x129c1a08629117a)))))) (q (q (q (q (q (w 0x2ab2166c0190c16 0xf1441b86990176 0x12144128bcd00ce 0x1ccc41c85d90166) (w 0x157400c87b10ea6 0xb0c31486250662 0xb342d885bf0bf2 0x51c30584a711ba)) (q (w 0x13143ba40bb835e 0xb3624588188587 0xd060d781470e66 0x1563898055102d) (w 0x2ee05d80190681 0x2ec1d082cf0c51 0x182c0a384a7035e 0x206421285728177))) (q (q (w 0x5d4412848b09de 0x51c253830f0e66 0x182c1618172859f 0x51c1678957107e) (w 0xa4a05dc0190176 0xc3c49c83ab04b6 0x21ec0d48197069e 0x2d440a281470176)) (q (w 0x2ee30581470176 0x5162aa830711d9 0xd240ee82930755 0x3320cbcaaf060e) (w 0x1794257828f00ee 0x2844e586f880ef 0xbf417d85bb0bf6 0xea405c82a50cf6)))) (q (q (q (w 0xacc1a481dd0526 0x257c5528aaf004e 0x1bfc06f425b860e 0x91425784e3104a) (w 0xc1c12d814506a6 0x51600c86170d3a 0x1cc424588b3102d 0x90c40583da848b)) (q (w 0xc0411d820d048a 0x17ec22181090c76 0x96e15d8009000a 0x20fc0f589cd0199) (w 0x47c10c821501c6 0x64c0e3867f0d1a 0xb1c3a981938166 0x20dc34c84af00a6))) (q (q (w 0x2094399879b0e2a 0x51400c825b0f62 0x914106425b92be 0x42431d83010476) (w 0x16c42db85e5104a 0x6400482bb04b6 0x9143a3820c84b7 0x91631d83010476)) (q (w 0x19443a886f7105d 0x1a44340811f0166 0x159c5a9862a854b 0x255c0d383970526) (w 0x86410a882f03d6 0x43c3b3818d054a 0x724419824501c6 0x1e6441489ad00a6))))) (q (q (q (q (w 0x1a0c41287310e26 0x16cc2db85b90bca 0x69e4af80190b62 0x47c33f8b53038d) (w 0x20bc37b87510166 0x1c4c02982a50432 0x1d9c0c681c912be 0x257c38980e3021e)) (q (w 0x1d420c6cb4f1066 0x20bc37b8b531732 0x2d3c419868d0ca2 0xe5c5778292838f) (w 0x255c18082fb0b8e 0x86410a882f03d6 0x14c0e4818d038e 0x1e6441487af0bf6))) (q (q (w 0x6441287310e26 0x6360d3895f028a 0x10ec14d80dd17ad 0x1a640298192838f) (w 0x1e6c38a88370ea6 0xb1c0e387b10e66 0x96c0d3818d095e 0x6360a2801912be)) (q (w 0x2b6c4ad89a90779 0x10ec121829b010e 0x2ec56940878176 0x5140c68793010e) (w 0x1e4a043c0bb0032 0x122c40b418d8176 0x21c078818c8327 0x3c2043c0bb028a)))) (q (q (q (w 0x51604380bb06a2 0x1dc41f832f02e5 0x1de00c8145010e 0x8b422a84091031) (w 0x28fc4d181e90916 0x22f422e81f911fa 0x1dc1a683970746 0x12bc2f28733061a)) (q (w 0x6404385550ffe 0x2a5c4684077828a 0x1dc1a485331446 0x1de2578087061a) (w 0x71a02dc28f00b5 0x1dc02d84ff001a 0x16e04380bb028a 0x2d4c3158a6f00dd))) (q (q (w 0x20ba037cb4f1066 0x12c02a8651126e 0xb143548681023e 0x23f417e80e30552) (w 0xcc41cb88bd03f2 0x1ebc2ec80b300de 0x13fc3a8895f0bf6 0x2d3c4198555030a)) (q (w 0x42431d4055861a 0x154159853301be 0x209439885fb09fe 0x64043830d00b6) (w 0xe5c47e88bc80ab 0x149427b405b861a 0x152037c46d0b9e 0x256c1cc4055890a)))))))) (q (q (q (q (q (q (q (w 0x1c55f8987077a 0x1c3203bc00b001a 0x210a02ac0bb00aa 0x21e23c8085810a) (w 0x2b4c06fc5fb1749 0xf045e6879308f2 0x3400383bd077e 0xc3c0d780bb1756)) (q (w 0x10b427740bb80aa 0x257c14080bb035e 0x1e4a0a2c055061e 0x21a0b9cad308f2) (w 0x1540d782810f56 0x15540cb8b24810f 0x20920c6c055035e 0x5142578019010e))) (q (q (w 0x1e2c3768b38810f 0x257c0c680870206 0x51425784b30aaa 0x1540d7830f0176) (w 0x21e2e4846c80ab 0xfba05dc5f31291 0x120c56341458016 0x1eb20cbc4a7031b)) (q (w 0x130c0c641a78906 0x2a4a0c6c1af09d2 0x6320e3cabf0ca2 0x12bc5a9418d832e) (w 0xef41214197831a 0x1e4c005800d0433 0x65c27484c3000e 0x223a0c6c1af031a)))) (q (q (q (w 0x16c42fe41978b62 0x71e0a381c6848b 0x71c12dc5f30b15 0x2c00683c112b6) (w 0x71e0c68147000e 0x269c2c3836912a9 0x2c941e681f30ec6 0x1dc50c86c10996)) (q (w 0x188c15e8b790e7a 0x96c54981c70b0a 0x25fc1e0895b077a 0x634003800d0016) (w 0x63602a81af028e 0x1e4c0e3c4850e59 0xef40c68147179a 0x1d0c24288328503))) (q (q (w 0x51c0058280854b 0xa5a140c1470372 0x1c14042978b76 0x44a140c147001a) (w 0x125c26c42bd8006 0xef2163c46f08e6 0x732167c1110212 0xdcc45841cd8672)) (q (w 0x17b406c88e085fb 0xcbe2e6846c8603 0xf0423643418b82 0x19543794351877e) (w 0xd5e15c894286a7 0x269a1b0c2d3075e 0x643d84399899e 0xf5e32a86d4879b))))) (q (q (q (q (w 0x11ca05dc4c90175 0x10ec2fd810307de 0xffe26484ec87f3 0xaac3518aff0d4d) (w 0x10a625884568813 0x13a2217c1a1137d 0x1176261844d894a 0xec2259c0fd1221)) (q (w 0x11521d5c3ab116a 0x132449444e38bda 0x11b432886f30832 0xefc32886f30be6) (w 0x644e044ff8782 0x13fe20c84ff15a6 0x116a283c4c317c5 0x25041e1451381a6))) (q (q (w 0x16f42388be301ee 0x273a292c5c90b6a 0xacc1838a010086 0x14ce06a8b5e8a5b) (w 0x15ce3e982ab04d5 0x8ec12b825f142d 0x162e0158b488aff 0x167a2cbc3cf16d1)) (q (w 0x97c12b857f159e 0x165e2cb8bea8aff 0x4c22fec4d109f5 0x3e607c813508be) (w 0x3e4069801f026d 0x9741d340f9833a 0x9aa1d3c23b047a 0x434379445f89e6)))) (q (q (q (w 0x13445494107820e 0x18ec15c8246821b 0x18ce24588228c47 0x2a4a31dc4a51525) (w 0x142c549467b8986 0xf3c33fc65910de 0x20cc581863b10a2 0x1a6624587428d23)) (q (w 0x2142375c6911046 0x12940a246ff890e 0x14d4533470189d2 0x1c040d787ed055a) (w 0x19ec23787a917da 0x10cc379848710a2 0x20cc01386eb018a 0x51229ac6911046))) (q (q (w 0x19ec252846f0f52 0xac219869108b2 0x17a429a843b08b6 0x121c41141459066) (w 0x51442886910a6b 0x1bae32c8850828b 0x1a4441181450d31 0x1a462448742828b)) (q (w 0x79c015802708b5 0x1c262f284168e03 0x12ac003472b88b6 0x1cf621d872a8e77) (w 0x1d3e2c584a5000d 0x2840a48aed0de5 0x130c25284590602 0x2a4c2f681070876)))))) (q (q (q (q (q (w 0x1d3c0f381e5047a 0xc0439e88508603 0x1a4239ec0270056 0xc04428873d0866) (w 0x1cf618a8a808603 0x217c571804b0266 0x2ba41e287d31166 0x112c3a189f10442)) (q (w 0x79c15f85ed0912 0x215c2ea843b0382 0x20cc0a283010f4a 0x1d462478a928443) (w 0x162c22d85b108e2 0x884013802b0876 0x88641981450602 0x1d3c0f3863b09c5))) (q (q (w 0x15c57147658876 0x217c2fd88230fa6 0x11bc3d4847107ce 0x15c26185a880af) (w 0x70422580c90de6 0x1e9442b85d50876 0xac0f382bf078a 0xc0411088510eca)) (q (w 0x16a202bc833028a 0x17b402b8459094a 0x21443b2802b03ce 0x514419843b0442) (w 0x130c2528b9080af 0x2f12110c5a90876 0x2b43794301862e 0x11c41f385c10ecb)))) (q (q (q (w 0x1db6247849508de 0x11c41f3849b0ec9 0x11642d885b908e6 0xac21d85a90eda) (w 0x1d943848ae88ecb 0xac21d822110a2 0x1c2624488508443 0x2a424d8be30de5)) (q (w 0x128426187088ecb 0x16cc22785a90eca 0xac21987430b62 0x105c428444f8876) (w 0x1db625284a90ecb 0x15fc111856f13bd 0x2f5c190854714ae 0x1db44ad848910a2))) (q (q (w 0x1d0c319844f08b2 0xac21d82210866 0x2144261895a8443 0x113e24584891046) (w 0x112c188891d04d5 0x147c0f5844f0e86 0x17ec239847107be 0x884057802b0876)) (q (w 0x1b5c489883300ae 0x70442f84f30a02 0x51442b85d5078a 0xf9c4fa85a88623) (w 0x1224379882310a2 0x1ef422580c90916 0x51402b82210056 0x13cc2b9451f9066))))) (q (q (q (q (w 0x215c0e0885f0622 0x15c11080af078a 0xc4628f8833028a 0x113c37980c50e85) (w 0x17dc3d4847307d6 0x88401583110876 0xc46419814500ae 0x1a24565845f03ed)) (q (w 0x1a8c124866510ee 0xaac0f4836306ce 0x70415f89311196 0xc84550862c83ef) (w 0x208c4288a570ad6 0x1144229848b0912 0x1ef40e782d50442 0xbc022803903ee))) (q (q (w 0x1f4c3a187710de6 0xb3c21981070142 0x884057831101c6 0x20cc43383c50056) (w 0x15c108814510ae 0x102c2118708820f 0x8ec2c185a083ef 0x9262f68b108443)) (q (w 0xf94200822103d2 0x18c3a186f303ee 0x151c21d801f00e6 0x2e2c33f885083ef) (w 0x15c083854703ee 0x214202bc833028a 0x15c1908243086a 0x1a6202bc833020e)))) (q (q (q (w 0x11745494145835e 0x19643f68851028a 0x20cc02b88230cb6 0x21bc12186fe828b) (w 0x41c02b8823028a 0x299c3f640579066 0x196433d8850820f 0x13343c5414590de)) (q (w 0x15c23f884283ef 0x54624a81508443 0x1d92124c43f0491 0x1bca167c8430032) (w 0x2e2457382af00c2 0x210c00c8a6685ab 0x9c4e8431180ae 0x1f4c49a81f6889f))) (q (q (w 0x2f7c44141f78632 0xce44a986a310ee 0x17a422c84b10eb6 0x6f43de83a703d2) (w 0x2d6c111811b087e 0x174c0e085891316 0x1dc4421801910de 0x7dc172831901f2)) (q (w 0xc82228c1af089e 0x74c3028319146a 0xe9a0e9c1af089e 0x1144098425784ae) (w 0x7a21d3c1af0632 0x17c10180d503a6 0x95c1d380c50de6 0x3e422781f705ca))))))) (q (q (q (w 0x210c4198019035e 0xc443f6831900ae 0x21bc37582210e86 0x3e602b88430032) (w 0x8120e9c057059d 0x16245ad801f0c76 0x20cc3de844b062a 0xc443f681d3035e)) (q (w 0x208a0fbc2210e86 0x195c436847d05aa 0xafc0f3801910de 0x74c0fb88430e9e) (w 0x15c110874301f2 0x161c17540579066 0x89207cc2ab03e6 0x72422f41d3861e))) (q (w 0x80e26184fa83ef 0x1bcc110c3d10a25 0x145c3e185ab0576 0xd0a112c43b15b6) (w 0x8940398bc500ca 0x89621d8adb0206 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(3,1785989),(5,1785991),(6,1786003),(7,702641815212294172),(10,1333088032240345093),(12,2072663),(13,37480832969660160073408558),(22,139103322226907),(24,7261835529744121302002566739337220),(26,314467903544966805623409025044),(27,9408924972660920287408),(29,548888),(36,64987179143083960426365063),(39,6641530511650326749316),(40,10920927381589449711621),(42,139103321989303),(43,139649050722388),(44,3300654586221377625692393813007578311145078788),(45,76471679385118693416771734),(46,11474726029915203174432),(50,7933059319581075726472),(51,1031445275242807497),(55,5071211541165318219255566760034482),(56,8892235968219517862033),(59,8302016736099054780518),(62,58337533764408135539343493),(65,896324638145159302),(66,139654084608086),(67,1108010317802823878),(70,76775681939148450454438062),(76,11437373169107428777991),(77,7859182271293958594710),(78,604182447134690767996378464352),(79,589428544812898782149255199876197487247369),(81,1139543211641413805),(88,13423018071),(90,810733705034899477),(92,9335137994714264338609),(93,1148557009174143191),(102,9335151512112028197038),(107,1031445275242373253),(109,959376134184804486),(111,968389381894627481),(112,8265100717857529208985),(115,711652309847171095),(117,9408979022454189777089),(120,76473007712840831496257688),(124,31133566345106709893324822),(125,869295345141801113),(131,139654889734270),(133,1139543211574468808),(134,1144036915328311422),(139,1491011),(140,8301904129064263057567),(159,8781695141207319584934),(162,1144052858784243838),(163,139103322202327),(167,999917329071923353),(168,995397782834733202),(171,837758051981418645),(172,13423018069),(185,14631485652),(186,117657945423957),(196,389300641935207681905832873525591345864708),(198,1139534415212847257),(200,711647912471830561),(201,116561655005209),(202,9408852893623519674527),(203,139104798736604),(207,74357424408490929508909255),(211,109963243069492),(220,119860928594052),(221,77078282130749907755303060),(222,7859213796492960931987),(223,1085473625350774944),(225,73752334192279422380712089),(227,684627416702812245),(229,13134536697925339521029),(230,11363757329598631878681),(233,64986884071745473035288711),(239,8707908163811694452869),(241,851279296895164548),(247,9335083947122031567012),(250,109964048392256),(251,31133566403653505653219348),(253,100065759387702),(255,684627416702812247),(257,1108009218089869462),(258,8117526758668903694468),(261,609138438975003871658447847592),(267,7859218305040390627481),(268,76472860093849492270399620),(269,14362935393),(270,15385071001762416369684),(271,122060220457095),(272,9002970490153102155909),(274,628938527578995766059617951870),(276,122060220211335),(284,1769972931565568044),(287,1148548761964470462),(289,1139534415213011140),(290,134705074331846),(291,12483674284),(292,117111143178387),(294,9335137996364538290321),(297,13134604253569890099245),(298,9408965510005369086171),(301,1148541614467727558),(305,98966247743540),(307,4807386692408058821700975837905028),(308,7121289988698641997972),(309,30528992813381748808515604),(310,1139536614571491485),(311,1040455223679312073),(312,1085497268139057319),(313,105015844151468),(320,139103322169537),(323,9408979020803646873781),(327,9335137974922383892649),(329,106115691372716),(331,138003139313814),(333,1139534415213011077),(337,1139543212245459132),(338,139652205052030),(342,17047617728),(343,8892362091552025682056),(344,6789217058628868120709),(350,6715326495144419672197),(352,1387141674136010772),(353,9408965501208470495415),(355,76775866352537745013063830),(356,1139543212245614780),(357,15034024023),(358,117661166649369),(360,626471413245774516029014679720),(361,609136019573626447386241253544),(363,9408924951217289207968),(364,846777897163456660),(369,9334921797192333394068),(375,2576138397605860767789380566040598),(379,8892344070555641061533),(380,70124486732196270763475077),(381,855785096552431766),(382,64986884076261718724173974),(384,7416406362082795241620),(385,93091014645392451370721300),(388,1139531666433941652),(398,8523251547150365376647),(400,17047716080),(405,574474002033395896488501248134),(406,15034171519),(407,1108007568553853107),(409,262463237855265752723526688774),(410,5132068673491790788065318878486569),(411,990909029164490905),(414,106115557081245),(416,122060220711091),(424,9076798001589674623108),(425,1143994578694602817),(426,1842008532686258180),(427,1085473625350758577),(432,40878649500611398897027081660515287200),(434,4169428086949006450729),(438,106115691282591),(439,140200686117036),(443,7121271962204766388360),(446,5152341179578412069757485218709652),(447,76472970796818191319736488),(448,9408979020803177095327),(449,9408924968810615922841),(450,139653279383652),(451,119860928594054),(453,9335011874132817518745),(454,1144019320927789214),(457,138550545489972),(460,1148540514955853876),(463,574474000815771167788012716168),(469,7121289991448763343008),(473,8449437548707872800916),(474,70124818809619494066225312),(475,7416419872882147139734),(476,1013431975909269657),(477,1148557009710727279),(478,108311694327940),(479,109411205955716),(480,116008275722372),(481,124804368744580),(483,1040449724912705683),(486,139102583685172),(491,864771401797632127),(492,954878033323925636),(493,125357748953220),(494,125358554259588),(496,76169742915970285777748092),(497,12027664488512367419398),(502,7932969247039242313876),(503,126457260597382),(504,126458200121478),(507,9408924968811555397777),(508,69521167687169556727668870),(509,8560104494653659881605),(511,1148541614467711136),(516,93393320049403090404974596),(519,574473094822490827905702101124),(523,139654889193569),(524,120406322233476),(525,1044949476249731207),(526,1139516820744904864),(528,13208332683068297371689),(532,1013427027301343380),(535,1013428127618572447),(536,1085491220154163345),(537,9371914347487110922366),(538,17047617633),(539,8117526774614909689990),(540,15052948535398095282194),(549,9371617095063800545304),(550,1013431976647631008),(555,120960574849172),(562,1108007568822427783),(563,9408708772936409096342),(567,122060220711062),(570,959382182841196677),(590,1013428127148531847),(591,1387141674270367764),(601,1013428126947205273),(603,1148555360108077246),(617,9224241334949502181530),(618,9076667382909313130665),(621,51177428023221085351112044226535464966),(624,9002961468658854166676),(625,990909030104334517),(627,8302003224201131188381),(635,15436906723),(637,1108007568822427798),(639,80273342496881),(641,1148538315932745878),(642,77078356151918331220435097),(643,9076811514592211124359),(644,7932928713543084351635),(645,139102919499972),(647,93997782959226897801060393),(648,1062977070777794724),(650,628943061603883831368224251945),(651,8523364151435908800665),(653,1612420065151172678),(657,1071984270166769830),(658,8449631224934608576665),(659,70126110207819738898407560),(660,131404995559591),(662,1148524020133961863),(663,1108003719121903763),(665,7859159753297432559769),(666,139651399532641),(671,604186074354943536044875022504),(674,73753182891143743537709225),(676,7932955736791659626649),(677,89767428043307229095829545),(679,10920936392637465042952),(680,1008928926910300318),(681,138553498525792),(682,1139516820879122592),(683,105565196656692),(684,7121127828872801714200),(685,9408708772937214402710),(688,74357498236005667501957255),(692,77078356052838589461323934),(693,131957302001836),(694,13134545706772720951337),(695,138554371768492),(704,77078356160951919358443701),(705,139654017630382),(707,93997782959210404992327709),(708,8301904129062719357064),(709,120960574595205),(715,574473397090807682966138028164),(727,7859218300090709098629),(737,1108007568553976006),(766,1108005919286091926),(767,11363649245956488470569),(769,17047437437),(771,11363649242107862130708),(774,623994622598536329341751165000),(777,74357940935341590908985522),(778,1144052860663341242),(785,74356059178275094559817878),(789,139104060407996),(791,72846082535910472374550687),(794,116558433779785),(802,140203706269886),(803,7896021713497137275014),(804,9408965508355497582782),(807,9297992278594801811480),(819,11437553313091718209561),(820,138554572243041),(821,8560248627436069126277),(822,16913399905),(823,1144037465621504158),(824,7748447747163028619411),(825,10920927384338698674214),(826,1391646373409366038),(827,3514653),(828,3547445),(830,15034171488),(832,3514649),(833,139104663273524),(834,3547421),(835,3514655),(839,3481897),(840,139648178307169),(841,3547433),(842,126034501461787381667758092),(843,139654889177185),(845,8301904129064263073949),(846,134702322122836),(847,3187015),(848,623994624701735414256798498913),(850,17047715937),(853,16913006719),(854,2924855),(858,3547447),(860,611611296037914189755713912985),(861,139653010137184),(862,9335065917328211706009),(863,9076653871010986516646),(864,14631108648),(866,1026900988382969956),(867,67706598095883976588689504),(868,131956428742752),(869,900800198816596040),(870,7932928714642126086279),(871,8560320698775009566884),(873,954843394345042004),(874,864771401797632064),(876,3416421),(877,3481957),(879,2941225),(881,1148524019999645856),(882,3481959),(884,9408915961059860258912),(886,828750302635278469),(887,15237560107816880586802),(888,1134987379439861884),(889,1143994578694602878),(890,1080944183911415920),(891,8892344059559383851165),(892,963850593599782998),(893,819735405523927094),(894,1035908187637710950),(896,73752887671172172644417701),(899,131955758202966),(902,14630977560),(903,131956428759136),(908,68009936535594184767242373),(912,76473561164705937151721628),(917,76774648804368036683300961),(918,684627416702812184),(925,121510330343557),(926,1144016022325633121),(930,9408979023553701093565),(931,1108003719927357575),(932,1013398437112578076),(933,8560118009301034123397),(934,8523251547150365327510),(936,139652943814782),(939,6789122479188201316487),(942,139104060407987),(944,1148557009375502524),(945,711649014467035166),(953,11363649245956354228265),(954,1148555358832697527),(955,7933050317332106633369),(956,7416460411875863240837),(957,1008886589873487968),(959,8264965587876461969504),(960,1031424932129742981),(961,11363577191111229612061),(962,16913006705),(963,14363033800),(964,1139548161256030396),(967,990909029500002437),(969,14631469140),(970,810728206269186100),(975,1148557009173799084),(980,1040453574142902404),(981,9408978994412750373017),(986,15302295669),(987,140200551833772),(992,9335137974922383720601),(993,569517405582540486678446145689),(998,13208364209364596613161),(1002,70124818818631641123307656),(1003,8117526773515532419205),(1011,126457260597391),(1017,72846267097939997126852777),(1018,7859209275848755560580),(1020,8458527442285725207711897794977828),(1022,1013428127148482695),(1024,1148541614803312848),(1028,604183654732200676539210301577),(1029,1040449725718405270),(1030,8892362091551219843205),(1032,887309742174822532),(1038,9408708772937214509209),(1046,9297875169613139968124),(1065,10920783262552881922053),(1068,990909025943101573),(1072,77077322904563873509220500),(1074,626467786025566774630070681732),(1076,123709018382496),(1081,15034138836),(1082,9002880402216092672153),(1083,3383607),(1084,140203706269907),(1088,1396149973036736534),(1089,11437373172956055117855),(1090,1098999269652856979),(1091,1148557009039884501),(1092,1148539965200285846),(1093,1148536116573626521),(1094,1031442526463664276),(1096,76171219038349435975631020),(1097,1612349146651205702),(1098,1148557009576755388),(1099,106115557138606),(1100,869283249036984350),(1101,455608181404255965171851526174),(1102,1085491220154384585),(1103,77076142159802075190575246),(1104,8892235973167320187033),(1105,1148557007965921461),(1106,9298244511517265133776),(1107,2548021),(1108,8892344063958369771673),(1109,76473561187226685007274180),(1111,2287643992259098345492),(1113,1040449725517078678),(1115,1148557009576886460),(1116,990909030104211609),(1117,8892199941622528925856),(1118,139101174472878),(1119,9408852905719019782279),(1120,1112492474403037332),(1122,7822288786995836600404),(1123,77077507372001861825790112),(1124,1085491220020011168),(1125,1387138925356941332),(1127,8855126288044705611828),(1129,9002970478057333629075),(1130,8892199942722308997289),(1131,968384434159108228),(1132,1139548159443902652),(1133,70126184003803232857030790),(1134,1139548159443738805),(1135,9408708773486836048025),(1137,9408668240540568223894),(1139,11437445230550093045801),(1140,7121298997548305088657),(1141,8560329705973257527462),(1143,3984960646211910934569),(1144,9408708775686396182673),(1145,139102516387987),(1146,140202833862791),(1147,3416373),(1149,9076766473647195152519),(1150,7010591510958125162646),(1151,9408947495606993559729),(1152,6641553030194527731764),(1153,7822144650911939199040),(1154,7895931627206777421888),(1155,72846340790327503502999688),(1156,725165861937872960),(1157,8892199942722308874393),(1158,9408947495606255362220),(1159,1148557009375518910),(1161,3383655),(1162,626470203840285489743847989396),(1164,1607841698397339686),(1167,1148557008301629628),(1168,1148541613997547673),(1169,123709756276891),(1171,77076142303933757819977876),(1173,9224371956933029240979),(1174,1139543211977121952),(1176,2287643992258964013076),(1177,869294244422164616),(1180,9334921797191997825177),(1181,74357940935342691024781490),(1182,7416311777694326096017),(1185,132504104681649),(1186,93695551328666361425813529),(1187,1333156202632519718),(1188,1148557009711120606),(1189,9408979020801700782261),(1191,1148550411634352305),(1193,11363716799950899028004),(1194,1396149973036736550),(1195,9335137974922451017888),(1196,76473634987712128990462130),(1197,981902929757266052),(1198,1085498367650955437),(1200,140204578291884),(1201,74357940935341591244529842),(1202,5111763976437244051550882002862228),(1203,9335178535359059845294),(1204,869283245211238424),(1206,7859218300092588294291),(1207,9002839869819446468756),(1208,869283249036984348),(1209,1148541615004352564),(1210,1148552611127369911),(1212,828750302635253896),(1213,1148557009711120574),(1214,8560320698775479427205),(1216,42041825399075859549211149787003584664),(1217,4990042272347147856988088550359193),(1218,16913219708),(1219,15436824678),(1220,1108007568553975958),(1222,138548666441752),(1223,138553498411104),(1224,5111771392894879038909064716451988),(1227,1148524020670898357),(1228,1098996520874180756),(1231,9408924975409565016255),(1232,569521335144933125875760955528),(1234,1108009218089869510),(1235,14631206964),(1236,118210789040275),(1237,626471413245770012427306827944),(1238,9408965501208202059959),(1239,9003096601389706879145),(1240,73752887558569537844977832),(1241,58336611337101117405700117),(1242,74356280539203979342659716),(1244,1148557007966085293),(1245,138550545621044),(1246,73751264213560904599675013),(1249,1085493417432424617),(1251,8523251547150365376687),(1252,139654889406488),(1255,9408708773487305965734),(1258,846777897163235461),(1259,131951596904472),(1261,16913170549),(1262,13134604254669603110948),(1264,9408852908469007302810),(1265,123158188236896),(1266,138552693219412),(1267,138551887913032),(1268,959382182505652377),(1269,864771401797632125),(1270,968373436022988947),(1271,1022418282630906004),(1272,968391031027835033),(1273,9408965512751396298927),(1274,1013430327111630998),(1275,1148541614467629206),(1276,8264848494286016135264),(1278,139652204830804),(1279,8523224525002509566087),(1280,1148524020133961878),(1284,5172633491795609871536364742574214),(1285,9298023808193663434908),(1286,8449437547608159715461),(1287,9408947467565487456367),(1288,9076874545743393079471),(1289,9408978994411810848921),(1290,8892235975917911220360),(1291,76775681939149551442460846),(1293,1612349146651205670),(1295,1148541614467727510),(1296,1148557008704118973),(1299,1612345298226036774),(1300,9335133490567028842644),(1301,886442146373812736261287092262),(1303,1040432130579177619),(1304,55617081744409742328144007),(1307,954848893111279751),(1308,123157517164598),(1309,131953475952692),(1310,139650057347124),(1311,4706083587042524787242653369860265),(1312,138550545735732),(1313,1135011022027219100),(1314,8892199942722309013664),(1315,9002970490149545255045),(1316,9297920205609078169724),(1317,1008928926910283932),(1318,1148555360443547711),(1320,16913399873),(1321,1139534415615393844),(1322,1035927981732978822),(1323,8892344063958369771656),(1325,9408924974859943280809),(1326,631425893670432554441829171358),(1327,70125113953008977955586180),(1328,574473698252265855907775185030),(1329,7379521872338403491912),(1330,139654889177153),(1331,17047715905),(1332,7121271971552024567961),(1333,77077913371533558647488681),(1334,9408708773486836179104),(1337,9002857885867424759941),(1338,1139534415615295528),(1339,131957302001829),(1341,4990042273254063605149242020479144),(1342,13208364209366676987945),(1343,1139544860909068476),(1344,17047224417),(1345,1148557008100319422),(1346,1859802),(1347,1148557007630377119),(1348,13208332681418425950249),(1349,9335137994715606622356),(1350,1139527817807437981),(1351,14631305280),(1352,8523265057949247438998),(1353,17047437438),(1354,8560320698774204096645),(1356,11437260579116945760281),(1357,1098999269653364757),(1358,1135030266366763164),(1359,1148557009375109293),(1361,1040453574143418569),(1362,1139516820879220884),(1363,9408924967160811806901),(1364,11437229051170506792998),(1366,13134604257418516668484),(1367,1139516820879220900),(1369,8781695141208057897161),(1370,9408924972110828986569),(1371,13135104161375536848932),(1372,108312969494662),(1373,76473450430185653370912864),(1375,16107913328),(1376,8892199942722308972713),(1377,139651399295048),(1378,139652204601428),(1379,14631370824),(1380,16913006689),(1381,11437229051169768464409),(1382,9335178535358992711837),(1384,8892375605650314944687),(1385,14631485526),(1386,7121289989799294664879),(1387,7121289989799294664863),(1388,139652338819158),(1389,968389382095954055),(1390,71335183677954198863118468),(1391,129660762420795607546511374),(1393,287233222680611878381157646344),(1394,6789194545579406041221),(1395,8892362091551219982469),(1396,73752887671172173986431108),(1397,31133566480219647456485417),(1399,9335178535360469106861),(1402,2941239),(1403,1616826354777866278),(1406,9261364504478491115668),(1408,626455997522896847766402809991),(1409,1031445275377049801),(1411,968391031363379333),(1412,70126110207819738898301060),(1414,1044949476249747589),(1415,8560316187478465257670),(1417,272377941065462160914611748886),(1418,9408965512754752176350),(1420,140202431144134),(1422,9408965512754818957487),(1424,7084410015749359648926),(1427,139654957326462),(1428,125908712857797),(1429,1022421581367271574),(1430,139650056855604),(1431,139103456428220),(1432,7416419879479216906373),(1433,1139540463332106397),(1435,1148557009375502556),(1437,16107962433),(1438,1148549861476130928),(1439,1139532216055169064),(1440,9408979022453518598337),(1441,138549740429352),(1442,126457260597385),(1443,138549740183592),(1445,9076798001593969991833),(1450,828749752879423623),(1451,1040457422299799716),(1453,828750302635262087),(1454,626470506219260305545947963561),(1456,1139532216055267380),(1457,1108003720128938134),(1459,8265100695865148883040),(1460,70126147096801536703266948),(1461,138549740314664),(1463,1035925232349929606),(1464,569509848836932696514374058118),(1465,8892393620598513279152),(1466,13134604257418516668452),(1467,139103053717600),(1468,1085491220154228896),(1470,75566940623003906559590578),(1471,1098999269653364869),(1472,73751743860435318383739014),(1473,1148550411030347951),(1474,1049465172316979241),(1476,1031441426146336915),(1477,8892375602350102446216),(1478,1013431976714576025),(1479,990909029500035205),(1481,74357424408490929508909190),(1482,123155503644759),(1483,1148555360108077278),(1486,1148536116774953113),(1489,7416419867933875028103),(1492,1148557009039925461),(1494,93091568137790504300855325),(1499,7121271962204766388372),(1500,7932955736241568268438),(1501,8043649699386536173714),(1502,1040449725517054102),(1503,990910129817165977),(1506,7416419872881677353108),(1507,7859141737249454194841),(1513,8560329699926145007752),(1517,8301904129062719373460),(1518,623995532539951397781544075412),(1520,11437553313092724842521),(1521,1108007568553951367),(1524,70124818773587398310961287),(1525,1031441426750709908),(1526,138003609215111),(1528,1139528917520195737),(1533,8560329692229227577479),(1537,1139548160853319900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1970206 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87c067810d036d 0x10cc37983b7178a 0x2982086c07300ca 0x43400183d117a6) (w 0x8cc11b829d053e 0x436112854700e6 0x87e1e880d30e55 0x215a12bc75108a9)) (q (w 0x95c1e283cf03ee 0xaac23784730b62 0x1bcc057844b07ce 0x8943e980650266) (w 0x10ec21988b310be 0x21ba12bc7431066 0x23dc2f289530c3a 0x8541e2868d08b6))) (q (q (w 0x215c28a81c915c6 0x25b45c487bd0f6a 0x12c03086f3018a 0x22cc42f81f304ae) (w 0x4343d2821f0866 0x210c21d82250fa6 0x121c23d87431046 0x137c41980570912)) (q (w 0x1494348410d8902 0x172422a8a93091e 0xf3c02b85410d9e 0x87e24088330bd2) (w 0x87e10f847b1085 0x2462112c4ab08b1 0x95e279856d03e6 0x22cc21981290cd5)))) (q (q (q (w 0x4a621d83e50a76 0x2622167c3d10e55 0x116c2d885e5028a 0x27a0a2c4330876) (w 0x2b8c36e86d71226 0xb3c0a283c50ada 0x7242ef843b10ce 0x210c094885f09e6)) (q (w 0x434240883308f6 0x214a04fc21f10ae 0x7dc35384090d1e 0x7cc04f80af0c0e) (w 0x20cc086812910be 0x72423d88430902 0xc6c155821f10ae 0x84415f810d05ca))) (q (q (w 0x1d0c1878a80813f 0x43404f87d30912 0x43418c8a80813f 0x27e348809f0f4a) (w 0x1ef4244873d0e85 0x102204fc10d013e 0xaac3b982570792 0x27e04f8534821b)) (q (w 0x1162094c0cf0851 0x5162f6843f0192 0x29601380a5077d 0x256a10fc0f708e5) (w 0x123c4d34257800e 0xb5625289a6859f 0x1e52065c0cb025d 0x11ca188c10101ee))))) (q (q (q (q (w 0x2624268834384ae 0x3721d3c10f0876 0x51c4d344298006 0x13a426189a68867) (w 0x17ec08789888897 0x112e16a844a889f 0x29a2228c3570751 0x1eca229c1a314da)) (q (w 0x24041ff445d8cb2 0x1ecc211838f0f66 0x11e43d887bd0902 0x2e20d3c263034e) (w 0x112a05cc291117a 0x1eca131c7b31202 0xe64444444b8cba 0x2c6423283ee8733))) (q (q (w 0x13362f483da88bf 0x19843dc81a70f4d 0x1ebc32e86530a27 0x147e52987b316c2) (w 0x269a292c5fb1695 0x147c1c9453584de 0x1ee428f89ba8727 0x124c5cb8a3c8ae7)) (q (w 0x147c3dd82cf134e 0xb543d942cf8ae6 0x108c22e43938726 0x117628f87bb1476) (w 0x2c64248850707dd 0x1ecc3de89a70be6 0x147c3dd86590c96 0x1eba167c45d059e)))) (q (q (q (w 0xb3c3d884790726 0xe4e45e82a2859f 0x11761e681470f65 0x12461e6843b0731) (w 0x197c3d382810799 0xc2406287948a3f 0x147c22545738f1e 0x108c52984e48897)) (q (w 0x147e22587b90f66 0x12243d785730e49 0x1eba2b9c3cd0902 0xf9c240857316c2) (w 0x117412b4573879a 0x144a2bfc3cd0ca6 0x12443d987af0896 0x11a42bf87bd0992))) (q (q (w 0x15cc28f444b879a 0x11744d3444b8896 0x112c58c89a688bb 0x117432987bd079a) (w 0x132401689a68897 0xb3c274445d879a 0x17cc48642cf89da 0xfae1f58bbc8923)) (q (w 0x291a225c44b1481 0x34c42c451381a6 0x196c32c82628a3f 0x17945b08b7e8ae7) (w 0xc4421d85730f76 0x98c50f8b2c8623 0x98e21d83110f66 0x98c32983990f79)))))) (q (q (q (q (q (w 0x1eb2131c3110876 0x1c9422583118916 0x24214439984c6 0x115404184a08853) (w 0x112e2d984a08107 0x1c922b9c33d02c9 0x183c58a43118622 0x14d421189a70aff)) (q (w 0x98c26484e50622 0xc461cc87bd0be6 0x190c4b3827b1291 0x16862f285358c12) (w 0x12243d982d50621 0x104a131c2630e4a 0x1e4a16ac42307e2 0x6441284c9005a))) (q (q (w 0x19844188833104e 0xdda188c65b0caa 0x964139437781fa 0x110c08942738646) (w 0x17cc264846d13ee 0x11cc2018b448b53 0x1ccc05987528807 0xfa42b045ab8f62)) (q (w 0x111449d43e98bf2 0x111622286128ac3 0x1bca302c47913f9 0x19843bd46138c96) (w 0x18ee27f86f48c67 0x2082332c44112b1 0x2c4166466b8cae 0x1e1452887e8859b)))) (q (q (q (w 0x25bc471837c8cf7 0x11e4399437d8566 0x11e43cd467f8e62 0x263c42646898f32) (w 0x1daa348c66d0d1b 0x14320c7c717031e 0x10a234cc5e91652 0x10f422d84550956)) (q (w 0x1bae25286c08daf 0xef431d853b0821 0x17a45be46f5877e 0x1c262f688d28dff) (w 0xb2227c4cb089d 0x474166402d898a 0x1f611e807c8e57 0xb0a1ffc1af07fd))) (q (q (w 0x43c17e42c38c1e 0x141e220850685fb 0x26aa10fc443043d 0x17b40e1473d8bc6) (w 0x3fe07f81d28387 0x28fa018c2ab0061 0x275c3a041d38476 0x1d460d78b788e9f)) (q (w 0x9523adc3150d55 0x123c46442558c1e 0x1afa3b2c1af0ea2 0x253c01b46bf8f6e) (w 0x1db6003863a806f 0x282a3b8ca410f79 0x37c37d477d8476 0x211a06fc3bf0782))))) (q (q (q (q (w 0x13f23c2c8450ada 0x11e43ee424b8496 0x2aa4109478b8fb6 0x1e56241881a8f1b) (w 0x1eb607b81010ef5 0x9aa3dbc0d104d1 0x85420480130022 0xaac0f9854b12a6)) (q (w 0x2f8a008c1c909e6 0x2212009c5f30992 0x194442d426b818e 0x23f44d782468f8b) (w 0x4445dc47ed9656 0xbfc15c87ec8223 0x1fbe00c87a28fdb 0x1fc641884791081))) (q (q (w 0x912226c4c70899 0x1ac065419f833e 0x131e37280308197 0x23dc30380b70061) (w 0x1ac4372868f0d5e 0x12c45c740b785d6 0x20c423a88208fff 0x19a401c4850916)) (q (w 0x1fc2402c43d094a 0x49452481bd0a12 0x1904532480780e6 0xa9c16f85930b62) (w 0x9cc1ac82b50652 0x1df41fd822d04b2 0xe3c06881d505b2 0x294429e823684b3)))) (q (q (q (w 0x21dc35b839104fe 0xcc43be82ed041e 0x75412c82d903d6 0x1f441af80d10006) (w 0x2ad441042598fd6 0x21742418a5114ce 0x1adc43b82ed03e6 0x27bc16c83310722)) (q (w 0x84a139c7a306be 0x15c40f98a7d0dbe 0x13245cb863f10ba 0x21ac43781bb0be6) (w 0x78442a865f0caa 0x1e8c14282730382 0x210408187d104b2 0x1c6c0c280e308f2))) (q (q (w 0x1fac0ce876f035a 0x34409b81a5035e 0x9ce03682f884b3 0x213a153c5b90fd9) (w 0xa7456442f98cda 0x34406186f08653 0xe46564884e86b3 0x29aa1fdc1d9046d)) (q (w 0x164e14e8a5b133e 0xf821e5c3cb0811 0x162433d43e180d6 0x11e441881bd1492) (w 0x19ea17cc2f9062e 0x11e441882f9042e 0x1142bb82d485f3 0x151c21188a9114a))))))) (q (q (q (q (q (q (w 0x213c403847d1042 0x1fac4b2866114ce 0xb5623082f9062e 0xc5c07088070b11) (w 0xb5623c883105aa 0x25bc193877d048d 0x10fc15b86710e12 0x19c6524813285f3)) (q (w 0xc5c16a869d05f2 0x38217cc4791062 0xc5c16a82f917b6 0x213a16ac4791062) (w 0x1ade5ed82f988f6 0x1a8632e86a110d5 0x2ca217cc1af05f1 0x1a8442746df894a))) (q (q (w 0x1bc410282490dbe 0x5a43238809137a 0xb5435b869d08c2 0x4dc23c883116b6) (w 0x17344de420585f2 0x1dbc41682d58a26 0x1a744188137040a 0x81617c86b708f2)) (q (w 0x17644a983331195 0x40407b86f085f3 0x10f425288b88667 0x1b7e23e88208d3b) (w 0x1a76427869d1309 0x19843f588750409 0xccc41688410c8e 0x4c45ad813705aa)))) (q (q (q (w 0xb5634e85ed01aa 0x1df618a86610fd5 0xf8216ac69d05aa 0x3540998bc512da) (w 0x201e18a8ac88fdb 0x1a723f6c69d0fda 0x123c114477d8efa 0x10ec0108bdd00f2)) (q (w 0x1adc4208bbf13e2 0x137c2f681ab0346 0x35409982d50d3a 0x1ade564869c8043) (w 0x863f6877d0042 0x35418b81bd0ce1 0x1a5a010c7ed0042 0x123c1cb85c10c86))) (q (q (w 0x2f745c082df0926 0x10ec08083330056 0x8144208bbf13e2 0x17b406a86b71266) (w 0x494093869d09be 0x1382010c2d50042 0x17b406a8513003e 0x34406189b4840b)) (q (w 0x197c3f542d58566 0x21ac32e884f035e 0x1cc0eb85270a8e 0x30c37883e7076e) (w 0x11e44208333062e 0x75e06880211062 0x2c3411b85951565 0x29821dbc54714c2))))) (q (q (q (q (w 0x19b42a383b707ca 0x9640ea884f13de 0xc0408181010666 0x20c423c8841062e) (w 0xc82180c0730042 0x1bc4336884f117e 0x210406883330186 0xede010883108f2)) (q (w 0x151c4278329046d 0x1cc18b83b714ae 0x34406186f107ce 0x8441884791082) (w 0x2bf20ebc30103ae 0x16dc27043018b66 0xede3508ac88653 0x208401084831061))) (q (q (w 0x20820ebc1d709c3 0x4045d145278906 0x11e442084e10ce3 0x21bc3ad80211062) (w 0x14241f0852689c3 0x21043558315026e 0x21bc010883108f2 0xeda1f0c4e106b2)) (q (w 0x142437843b7900e 0x210418a87790ce2 0x1386010883108f2 0x287a1dbc3b7109d) (w 0x19ea34bc0f70886 0xedc26484e116f2 0x20c423c884107c2 0x8441885270042)))) (q (q (q (w 0xccc0928258876f 0x8441884791082 0x1242934259876e 0x264404983590256) (w 0x21e4321852904f6 0x287c4fb85c50b9a 0x6b426481a504b2 0x21042f981d7076e)) (q (w 0xe44010883108f2 0xb8434989468093 0x7cc3e683230dce 0x21742b8857b0712) (w 0x21ac5cb88790c86 0x17341ef82850cbe 0x287c4fb871b0b8a 0x299c2f981ad0992))) (q (q (w 0x21040eb87a3076e 0x1fac010883108f2 0xedc09382588127 0x24c09680488257) (w 0x4ac50f85b705ca 0x67453384791082 0xedc3f58ac9109e 0xdf2024c0211062)) (q (w 0x1243e8864f05aa 0x4ac50f89f70b6e 0x2b244278a670be6 0x11e4420811d0fd6) (w 0x20c2024c0211062 0x213c01080938902 0x861db8049035e 0x2252024c201073d)))))) (q (q (q (q (q (w 0x19743dc8b610e8a 0x17cc32c87bb0d06 0x4ae22383990f7a 0xb4a096c973059d) (w 0x16dc0cf419d9422 0x2da400f86ce833f 0x18c40d341ad8b92 0x75e13187b0834f)) (q (w 0xbf212cc7770a49 0xdcc2fd810f054e 0x9ee03683fa84c7 0xf3409581a70f5d) (w 0x19743de87bb0f72 0x155c3d986530cb2 0x4b6096812b8f66 0x4ac32d845d0f75))) (q (q (w 0x4ac21983cc834f 0x1e9c0d38b2c850b 0x11fc0eb87ae834f 0xa143b841d7890a) (w 0x75c3928901025a 0x4ac26f81a7071e 0x4b607e812e8257 0x69e05c89b11285)) (q (w 0x179c1a486bd083a 0x69a0ebc1af062a 0x69e14e83490bce 0x20d2142c2c906fd) (w 0xea44a581d715b2 0x75e18a8349034e 0x7b435a86930f19 0x20fc085884083db)))) (q (q (q (w 0x278442186510c96 0x2b4c252843d1246 0x86e10d8787106a 0x10f449189e10109) (w 0x2165698765094a 0xf1441b80af03ed 0x10f42858b3708b2 0xaac56985e50952)) (q (w 0x3ac3e4879b1072 0x17943d58a130256 0x210c420883f03ae 0x20d432986590cba) (w 0xb5a042c21b010a 0x1d9456941d7862a 0x86e10d808510e6 0x210c153c02d02e5))) (q (q (w 0x20fc32b86511082 0x21604288730436 0x210441a892d054d 0x195432d86611086) (w 0x21604287dd0e0e 0x232410dc4a515a5 0x209424488350e56 0xa9e0428733090a)) (q (w 0x210c164c02d15a5 0x20fc32b86511082 0x1ccc2448835054e 0x75c0954085810a) (w 0xa9e19c849e83af 0x14dc10542cf817a 0xb562f8857709ea 0xc3c1d783571305))))) (q (q (q (q (w 0xd5e2628b8c85fb 0x225c0954359894a 0x2140d781748713 0x944026818882eb) (w 0x227424f811f097e 0x1cac47b86810d0e 0x2f8449886af0d66 0x1361b480e50166)) (q (w 0x4ac46e860b15a5 0x6143fb883b009a 0x6c438a81a90ea6 0x6bc39981a10ed2) (w 0x12bc02a87c9010a 0x2b4a026c175104a 0x210c1bc857b047e 0x179425780cd009a))) (q (q (w 0x127a026c175104a 0x5d636e86791536 0x5d455683c508a9 0x1d143cf85bf0f92) (w 0x15742bd88390662 0x221c06680eb112a 0x20dc09585e51372 0x210c4518b370f6a)) (q (w 0x21cc02688350ca6 0x13443940eb809a 0x1342548ad2809b 0x1214412404d81d6) (w 0x197441a891f01d7 0x99a0c4c6511086 0x12c514879b15ca 0x47c07881eb03e6)))) (q (q (q (w 0x1a040168ba91596 0x1a8c354882510ee 0x16ac155849f090a 0xd241a688390256) (w 0xcc41d183a11442 0x6a43288843030a 0xe3c482873301ca 0x1f2404281a10ed2)) (q (w 0x20fc32e883500aa 0x24143998189009a 0x214026883f0cba 0x14ec01b404d871e) (w 0x86c44e40378846 0x47e2628ad281e3 0x108c3f940f181e2 0x121407888248313))) (q (q (w 0x20fc32588430e56 0xe3c48287330cae 0x1344208659106a 0x1ec34a40f1810a) (w 0x157c12981c50506 0xb2441a407b8db2 0x210c32d88410cc2 0x3c607887dd0caa)) (q (w 0x2a0e2c3490255 0x200c3a0421b8a0e 0x183c321423f8042 0xc2c1be42518be2) (w 0x2062129c5b70b7e 0x4041f542678032 0x6ee0dd812a8507 0xec2079c0f30c75)))))))) (q (q (q (q (q (q (q (w 0x15fa164c349034e 0xf2c0fb430b899e 0x2da1bec2ab0c0e 0xf45c540b783e6) (w 0xe46211886907e2 0x2da13bc277041d 0x51c55f40b78556 0x122441f884d0642)) (q (w 0xc2c55f439988fe 0x11fc41f839f8be6 0x133c49588d68743 0xe841cc43b78c1e) (w 0xf2e2678abe8743 0x13245518485105d 0x6a425884e8879b 0xf3423f883e87c3))) (q (q (w 0xe8440f8489109a 0xf36325886a8743 0x18ea1ccc3a10731 0x32e065812f00c2) (w 0xe862f983cb1311 0xf2e2f984cf09f5 0x10d41d08481105d 0xe863368019107e)) (q (w 0x6441f8b19157d 0xf942348b1487d7 0x17cc30483a107d6 0x19b400c883f086a) (w 0xe7c19043a1903e 0xe7e426818d07ca 0x2e321f5c0190641 0x2cf455f83fb894a)))) (q (q (q (w 0x20fc23c882f07d6 0xf321cfc84d073e 0xfec261883f0032 0xf36252835710da) (w 0x20fc0c68b190641 0x1cfc1e6882f08f2 0xe84426839f157e 0xe6640f83990e7e)) (q (w 0xe7e2f68b811331 0xd2445b8a7705b1 0xf36183812a8743 0x2dcc13d82730add) (w 0x154186829d0a8e 0xd6c19282d284e7 0x114453d427b9486 0x8fc32582a485a7))) (q (q (w 0xc962618006847f 0x14ec0ce82b304f5 0x1541d18b730b46 0xf9458643eb8846) (w 0x160c2d243fb8a76 0x8fc2f7441d8846 0xbd430a84a500de 0x1104261820309ca)) (q (w 0xdd41b8841d000e 0xb4c0d7839d06d6 0xfec02a85fb1176 0x232037c2730846) (w 0xa4c1b8839504c2 0xe8c1b0423f8846 0x8ec2c142f58522 0x17ec21185a307d6))))) (q (q (q (q (w 0xc9444e4361875e 0x154130856e864b 0x8fc17a8360872b 0x67217ac6f70bf6) (w 0x13244d686450b8e 0xeca1b0c5fb06ea 0x9ec0f0880d003a 0xb4c17a8261072a)) (q (w 0xd8437b85fb00aa 0x986139842307f6 0x250c20e854100dd 0x9841b58371047e) (w 0x108c1fd827306c2 0x1d04242883080df 0x1294152864b047f 0x289a130c055000e))) (q (q (w 0x1e9442b821d0dc2 0x984192421d90be 0x1a037c06f061e 0x1be03782618586) (w 0x3aa139c47f01e1 0x181407840eb88fe 0x7429d8b8a84f7 0x12943eb845707e2)) (q (w 0xf440018423000e 0xe741d28b70854b 0xc9623f89c885eb 0xd86276848f09dd) (w 0x1543f8826104f5 0x1be1cc806f054a 0x11fc38681af05f9 0x3401b83bd0312)))) (q (q (q (w 0x17d41ba82c30016 0x15430189848313 0x6fc09542618312 0x1d9402a8324837f) (w 0xe6407882610312 0x1324309418980de 0x95a130c3510de2 0x17ec08489a90406)) (q (w 0xbf62fd821a854b 0x17ec02a82a504c1 0x1be037818905fa 0x208a075c0eb0cfd) (w 0xb0c56341898c96 0x1bc02a88210312 0x98632c882080df 0xdd456142fd869a))) (q (q (w 0xa6417e830f0752 0x17ec3a28ac285fb 0x196441084791032 0x11e42fd8818864b) (w 0xc3c192890b05a6 0x2062192c2fd0526 0x2a421cac10308f2 0xe54192830f05fa)) (q (w 0xbf6037881b0732 0x206c1cc895704c1 0x2082192c30f00de 0x16e41cb864d15de) (w 0x8244ff82fb0b8e 0xc3c53186cb1522 0x40c28981328413 0x34c2f282670876)))))) (q (q (q (q (q (w 0xe963268820872b 0x8261878209072a 0x208c1ba890f04c1 0x99c1d242098412) (w 0x1e42ad80651046 0x2415d80f5145e 0xc940d58209000a 0xc3c037881b0732)) (q (w 0x119a104c2fd102e 0x10ec08183f90e8e 0x99c13043258bea 0x206c3298823064a) (w 0x1bc17e8209102e 0x1cbc244881a8413 0xa3c1a4828484c3 0xc3446a4267860e))) (q (q (w 0x1bc1048260850b 0x9860ed87b68413 0xbf603786530aa5 0xea4560894f16dd) (w 0x168c2a0856e864b 0x209a1cac4270b4a 0x2f7441a83a588f2 0xe540da81210206)) (q (w 0x28244ba85c50932 0x225c26a83a30af6 0x5ec1928347068a 0x2a9c500852d139e) (w 0x21442fa837505ae 0x821d1c2b3060e 0xe540da43b38cb2 0x2a9c500817b0766)))) (q (q (q (w 0xd141a3830705ae 0x225c13c833b1286 0x105a0bdc3a3082e 0xacc183817b139e) (w 0x105c1d1417b8746 0xb5e1cc806f0412 0xdd42968325139d 0xe6417e817b05ae)) (q (w 0xacc183820900de 0x14ec2c1417b8256 0x6d421385a3049a 0xdd42b387210716) (w 0x2b5456b815d03ca 0x99c53982a30752 0x2abc55282c9034e 0x5ec2f3828f0692))) (q (q (w 0xe6409583070566 0x116a0bdc20900de 0x232011c3d10046 0x9940118081084e) (w 0xa4c1b8853b0e02 0x8e2e2836b1286 0x1364569814f0369 0x255c01185a7084e)) (q (w 0x250c1b8839306e6 0x64313860b06d6 0xa4c2b3862b096a 0xbc41a180848047) (w 0x16ec00c80230736 0x159c313860b0b8a 0x95c23b40238526 0x20400c80848103))))) (q (q (q (q (w 0x79a040c39b05e2 0x57c042c265000e 0x1c8426c808112ae 0x16ec2e2860b0046) (w 0xdc41c983730c4e 0x159c315836b1286 0x121439a40238526 0xc3c28b87c28103)) (q (w 0x6441388350102 0x13600c804c8103 0xc3c49c8a4b0a4a 0x12242408730811b) (w 0x1bc040808d034f 0xe64104836b1286 0x8c2db85b90bca 0x8240bd82bf00de))) (q (q (w 0xe6414985670c56 0x23ac59981b48047 0x12410080730802 0x15545ae8a17084e) (w 0x159c011830d0a8e 0x82403782931286 0xdc41b9836b0732 0x332011c371117a)) (q (w 0x209a024c5e516ee 0x1cd40248081890a 0xe6403786530093 0xe640378049013e) (w 0x23600c88348093 0xbd20f3c5fb074d 0x12545dd800901ea 0x16c42dd84d3019a)))) (q (q (q (w 0x1f041d482d31286 0x8c1428049061e 0x40c02640498732 0xc3c1d482990e9a) (w 0x2cbc2c8852a81eb 0x4540ad83e50c56 0x2a418e8171036a 0x250c3a682b909a6)) (q (w 0x255c1d482a10532 0x13208ac5f90a76 0x80629d85911566 0x11dc24d817709b1) (w 0x21cc1f2853105e6 0x16dc2f28201075a 0x14ec066862b165e 0x5de07a81150bf2))) (q (q (w 0x56c1d68599161d 0x125429d82a30972 0x2a40a5415b87ca 0x125440584b503ce) (w 0x14c417988b283cf 0x56c31385b50b6e 0x17e429d83e503ce 0x5dc02680f5022a)) (q (w 0x43c078411589a6 0x292c0da84950306 0x12b4042410f8972 0xfa4048810f02be) (w 0x169c2da85e5084e 0x91c2b3862b0c4e 0x6408a8943148a 0xa1415182bf01ea))))))) (q (q (q (q (q (q (w 0xcb459340858a76 0x1bc02480850c16 0xe64104802302f6 0xfc213808e8093) (w 0x9f42d2830502f2 0x2b442bc82070b96 0x209a01fc53b0bf2 0x216244848516ee)) (q (w 0x23e39a86530e85 0xea4187806f010a 0x2161cc80230522 0x122048c4890101) (w 0x14bc3bd4085810a 0xc245bf8adb04ae 0x209c2f2843b1302 0x6441a85fb090a))) (q (q (w 0x5ec15f806f0912 0xfc27b83a9061e 0x1241488241148a 0x21410482a30046) (w 0x2b6c3bd403f8732 0x179421d8b7f11e6 0x1342448485104e 0xc3c042808f007e)) (q (w 0x1bc02482910752 0xfe01183990412 0x1e141e2850b0cf9 0xb0441386a70db6) (w 0x1d540e480b3090a 0xcc41c284890f3a 0xf940264049869e 0x14ec2bc82070a46)))) (q (q (q (w 0x12645e8049010b 0x194c1c28a27108d 0xb1410e86a31226 0x10640358133015e) (w 0x173c15482bb04ae 0xcc42ec861f0c42 0x40c23983df09ee 0x123c3ae40f58bf6)) (q (w 0x3d4087c4d905fe 0x40c17d8b0103d6 0x1342fd82590eee 0x23c18780fb0f82) (w 0x43a042c8bd010a 0xc3c07d82590206 0x1574047804d0bf6 0x8240378049010a))) (q (q (w 0xe6401f88bd0046 0x244047404982f6 0x4241e180070952 0xc14187804d0222) (w 0x167c2de85cb033a 0x1cf4168853f04e2 0x1242a085e30ac6 0x5ec15f820900de)) (q (w 0x22f4148834d0046 0x5ca011c399007e 0x2a2c13181050832 0x1d2c03181b5009e) (w 0x1f540e988a100e2 0x151c2aa805b03f2 0xcfc1488023061a 0x1bc01f834f117a))))) (q (q (q (q (w 0xe640bd82bf0412 0xfe222800c8047 0x1fe2024c4c504a1 0x271a02dc1c911ee) (w 0x5440b1407186e2 0x23e0798130810b 0x2463d481010c75 0x19e40f6809909b5)) (q (w 0xaac17281170d6a 0xe7c09540998392 0x24407b87a881e7 0x23c44cb88e88123) (w 0x3ee21e822481eb 0x6645aa82b1011d 0x4160058386811f 0x426006800b0ed9))) (q (q (w 0x42201fc03f0209 0x12a4084410f895a 0x236a08acb410223 0x130c360411787a2) (w 0x56e2f9857e82a3 0x12a42f2808308b1 0x2cfc46c415f8c16 0x5e61a3812a82ef)) (q (w 0x1d142678b290ad5 0x221c29a89b908aa 0x17cc21d8b3f02ee 0x182400c85e50f36) (w 0x60e3d28b4702ef 0x1e620ccc0fd176d 0x1e3a0c1c1830902 0x171422d419d8e76)))) (q (q (q (w 0x129c5b541b58b66 0x13a40c1879d0d82 0x1e7423c879b0992 0x2daa0e9c7a50306) (w 0x74c3cc817782ee 0x121439141d38f4a 0x1e740e981af03cf 0x5dc3d241d38306)) (q (w 0x13a20bbc1d30f32 0x74e37586c1098a 0x74c0d7848b0e45 0x1e5c3d281830f3a) (w 0x1e64241879683db 0x74c34441ed83da 0x108c3d281af07fe 0x1e740bb87a103da))) (q (q (w 0x7e60f381d38306 0x80626486eb1139 0x1e64100847f0f35 0x7b40e9872303f2) (w 0x60c3ce81770f42 0x192c3f741778f4a 0x2d0a0c1c1770f36 0x5dc21184ef14ea)) (q (w 0x1bac0a8889c83a7 0x74c0d781e70f32 0x14ec09f41518306 0x2a6445381cc827f) (w 0x36606c812a8307 0x7360bb818d1685 0x196c3d181470d81 0x544245879683a7)))))) (q (q (q (q (q (w 0x73432887230f42 0x5460e9879102ee 0x192c0bbc1770f21 0x5443cd41cd8cb6) (w 0x5460e687a30032 0x1e74330865302ed 0x133c22f415182a2 0x73615b812a82ef)) (q (w 0x287a0e9c3150255 0x4aa053c0a70142 0x73c09541db83b6 0x79e16d812a839f) (w 0x4aa0f6c2df0255 0xcec09541f985ba 0x81e1a2812a8403 0x4aa06ac0d50255))) (q (q (w 0xb64095420985c2 0x37615f80dc843b 0x4aa061c0c30255 0x34409540c98192) (w 0x8962f3812a81a3 0x4aa126c2bf0bdd 0x17ac09542598bda 0x996189812a84c7)) (q (w 0x4aa133c3170255 0xacc09541d583aa 0x9f615f835a84e3 0x4aa142c2b50255) (w 0x78409541dd83ba 0xa3e15f831a83c3 0x4aa0f4c2bf03d1 0x24cc09542b19172)))) (q (q (q (w 0xad6500812a8567 0x4aa15bc9d50255 0x27c409542b993d2 0xb16506812a8577) (w 0x290a164c8e90255 0x2a3409542d7857e 0xb6e171812a85b3 0x4aa16ec6470255)) (q (w 0x2a7c0954287850e 0xb861c0812a85bf 0x4aa171c96d0255 0x228c09542f188ea) (w 0xbd6493812a85e7 0x4aa17ec5810255 0x2cc409542ff86fe 0xc1e5c0812a860b))) (q (q (w 0x4aa189c8dd0255 0x2f1c095431593da 0xc6e583812a862f 0x4aa18ecbbf0255) (w 0x3840954325886e 0xcb6284812a81c3 0x4aa0dec1bd0255 0x85c09540db81b6)) (q (w 0xcee3bc812a842f 0x4aa1a2c7810255 0x15a4095434790c2 0xd36463812a8693) (w 0x4aa05ac2bf0169 0x2304095435b8dc6 0xdce15f886486d7 0x4aa1bfca950255))))) (q (q (q (q (w 0x70c09543818d72 0xe16317812a8387 0x4aa027c2bf009d 0x14cc095426984d2) (w 0x5160a2812a870f 0x78a1c5c4e30255 0x92409541e3857e 0xe4e384812a8493)) (q (w 0x1b5a1cac52d0255 0xafc214439f857e 0x86010812a8747 0x6b2180c3010255) (w 0xca409541ad857e 0x816102812a8653 0x4aa129c2530255 0xafc2cb426184c2))) (q (q (w 0xe861d0812a857f 0x4aa07ac0f50255 0x5dc3c9408f811e 0x4ae26485f30ea2) (w 0x1cc4147848b00dd 0x4ae108882f0256 0x1a4c10a81c10411 0xf7c05385210dce)) (q (w 0x2fb42b8846d0226 0x14c2d985c50b8e 0xe6c38986430c8a 0x122c40b8b790362) (w 0xe243e3819503e6 0x4742c2812b079a 0x17cc48682990476 0x1f6a029c82b0992)))) (q (q (q (w 0x190c1cd812b8cb6 0x17cc5bc8a1f0b8a 0x4aa0c9c1930992 0x2eb2029c19300a6) (w 0x2bdc53e412b8556 0xa142e7419383e6 0x12540a641958c22 0x424137815a874f)) (q (w 0xba20adc4c916f2 0x72415585010d5a 0xcee0d7833a8767 0x22721e6c4c31139) (w 0x194403743e98992 0x195c03743eb87e6 0x16cc5bf440187e6 0x100427f886f135a))) (q (q (w 0x10ec56d83f300de 0x15615283eb00aa 0x139421281b309d1 0x1ffc3c780070986) (w 0x1bc202ac055089e 0xfa4379864b0432 0x10ec56d80550c76 0x16140844055854a)) (q (w 0x195c42d407780ee 0x26940af885d079a 0x9bc261843b0436 0x217c44e87c48367) (w 0x9bc26181b30be6 0x1e3c3fa407780ee 0x2dfc22580068367 0x10ec4c4804f02e2))))))))) (q (q (q (q (q (q (q (q (w 0x11bc041800c82e3 0x16ec5bf804f01ba 0x13a2041c43b0b62 0x227431d417182e2) (w 0x9be05081128433 0x86c08982030685 0xf9c4fa800a854b 0x15ac31683208687)) (q (w 0x5260a4823d064e 0x22740a484a10211 0x11541de834308d6 0x16c42dd85f316fe) (w 0x154581843b054a 0x130c04184fa8293 0x240a280a1001a 0x16c45bf82188107))) (q (q (w 0x524265849d0876 0x127419241458106 0x5c426585c30876 0x20c0a484cb028a) (w 0x22a409189a08107 0x6cc31d83bd16c6 0x1e3c28c8b030436 0xef203bc077018a)) (q (w 0x1dc2d884550ffa 0x1de21d878f018a 0xd0c23583e10559 0x227403b80830be6) (w 0xf5a062c34308d6 0x31431d86f305ee 0x20c0638b8f0be6 0x108c27340c580ee)))) (q (q (q (w 0x31410d82a50c76 0x1dc0418b8f018e 0xef202ac0550876 0x16c410d845707a2) (w 0x1de21d805508b2 0x130c27d80a90941 0x16c42d98077001a 0x15621d805508b2)) (q (w 0x3203bc3e31511 0x1fa2041c055094a 0x2bd44a240a98732 0xefc12d8602818b) (w 0x20c0058007130a 0x10ec02a84af094a 0x20e211842e80ab 0x287c1ef851b10f1))) (q (q (w 0x11c2091c4c913ee 0x92a0a2c5f310f2 0x6ac0eb4149849e 0x1244267879282e3) (w 0x18fa0d9c833105e 0x8662f9860f099e 0x213a125c2ab05d5 0x2a3a127c81b1576)) (q (w 0x49c0f642a5894a 0xab6122834108de 0x94e292810304a5 0x7b62d885c103d9) (w 0x59a07ac1d301e9 0x21611e834b010a 0xbaa0b3c16b12a9 0xbaa0b5c1f101da))))) (q (q (q (q (w 0x4ba0b3c2ab02ce 0xea20f8c0610202 0x27cc1d442918522 0xc217bc36f048e) (w 0xaac303856d002e 0xc3c48582d2802f 0xb4e1b786448063 0xb3424484231069)) (q (w 0x6841c242cd8e66 0xd060678bea864f 0xd0e5c4843d0209 0x4221a5c6590d91) (w 0x14e45fd4385900a 0x11bc0888a9c8733 0x1a42088c10107ce 0xe1408880f10032))) (q (q (w 0x17a41108b890c76 0xf361a1834100ce 0x10542058061077d 0x2b244f1860c87af) (w 0x111c1f984f91142 0xf5c00584a90846 0x19c5c485e90442 0x150420880470686)) (q (w 0xf8e1e78061079a 0x92a1f4c47b01e1 0x127c07786a310ee 0x227c3e5876b03e6) (w 0x196c42887df08ce 0x211c3aa83390c96 0xfa441a879d0c1a 0x114023804107c6)))) (q (q (q (w 0x104424a84a907ce 0x13e4030800b0732 0x2bc1a0844707e6 0xf5c211806717d6) (w 0x2e242f482210a82 0xf3c1a182b9079a 0x12ec0398372808b 0xefc20c83c30822)) (q (w 0x15041eb8423008a 0xd040338221079a 0x17a45c483430572 0x158c34c4045879e) (w 0x15a023c4bb150a 0x19e3298ac905a6 0x19c110cb951069 0x111c2a286cf0b1e))) (q (q (w 0x108c2a080450bd2 0x21ba033c3cf1386 0x19643298ac9121a 0x16f411083cf1386) (w 0x1d4027846f00ce 0x123c2548beb003a 0x108c2138047087a 0x1141e784110816)) (q (w 0x194c02b40678a82 0x2fac05286ff0be2 0x2d5c25d843d0926 0x111c230801907e2) (w 0x11a110c4df00ce 0xae62a083cf0a16 0x1244027856503bd 0x21bc25d848f0796)))))) (q (q (q (q (q (w 0x196415c86531592 0x150402283cf111a 0x77e11080f109be 0x2142110c4af0119) (w 0x29432586ff0be2 0x12ec21e849317d6 0x19c42783f116ae 0xefa052c1df0442)) (q (w 0x8865ab801f001a 0xfc2083c6ab020d 0x29415788050442 0x6b45f5406780ce) (w 0x761e7806d003a 0x15421d88890d75 0x740278a9d00db 0xae4427888d0a82))) (q (q (w 0x77c0338055008a 0x2234050806c803b 0x163c10c86ba80db 0x1b420c80270a22) (w 0x7420a84bb091e 0x223402a82b9109e 0x15041e781df00ce 0x18c15784ba803b)) (q (w 0xe8c1cf8a8b057e 0xf3c2f4801d0006 0x37200ec541008a 0x115c2e4843f12fa) (w 0xf3c2f4801d08aa 0x6e200ec541008a 0x115406b826b087a 0x9e00e83cf0bd2)))) (q (q (q (w 0x2b22031c43f0209 0x166403a82270762 0x102c367850d084e 0xefc1e1877b0822) (w 0x2fac063816102ba 0x12c402285e900c6 0x9c255800b096a 0x1c1e78541003a)) (q (w 0x7600e80270956 0x3645f580fb0209 0xf3c00e82490bd2 0xe2c2118046804f) (w 0x15041df83c10816 0x9c1e7801d0492 0xdfc2e482f0804f 0x11c0058026808f))) (q (q (w 0x1cd2013c541003a 0x1aec4274063931a 0x11fc16640678d4a 0xf9c114841080db) (w 0x1d4036806280eb 0x10641c5848f0836 0x9c402843d0a16 0xf3c00e8249008e)) (q (w 0x235200ec541008a 0x234033402786de 0xc6c064863a808f 0x67a031c01d111a) (w 0xdb40bf406d8b62 0x11cc26c80410336 0x4aa020c10117c6 0x258c01f40758cf2))))) (q (q (q (q (w 0x15dc52e84f7032a 0xa1c17082250692 0xfe26485f30176 0x2a4a016c02d0211) (w 0x1415e40a1828e 0x136140804c814b 0x18d205dc31902a1 0x56440b40c78906)) (q (w 0xc6448340c7818e 0x177c20489528193 0x3762a8877481af 0xef43d683e716c5) (w 0xe0417182f100aa 0xaec0e98217008a 0x190c03341598876 0x7141cb84bb091e))) (q (q (w 0x1624159830103da 0x144c0158307026e 0x9640e98ae90006 0xc7415d843b01aa) (w 0xc520acc0f102b2 0xef40bc8201074e 0xaec18e8259060e 0x57606a81d30332)) (q (w 0x123c1b581c50975 0x6bc01e822916c6 0x4045ad81330136 0xf618e80d503a6) (w 0xf40ae83d502b1 0x19020acc0f10576 0x192c010415d8dd2 0x74c10e81c502c3)))) (q (q (q (w 0xf94197417981a2 0x15743378b75108e 0x120c40d82ff0c4e 0x171c17486af0db2) (w 0x7140fc836b0552 0x7543258021044a 0x18c41b481790382 0x1f2c07181990ed6)) (q (w 0x3440e981330206 0x5e641388450bba 0x5fe11282fd0741 0x12440cac4cf000d) (w 0x67e0ed8657109a 0xe241cb85f302b9 0x840cf821d0602 0x5e442885f302fe))) (q (q (w 0x57606881d3026e 0x5420bcc1950c85 0x5e435d419f846e 0x8740e283970042) (w 0xb140f085c10b8e 0x3440e9813702ba 0xebc092847282bb 0x19042be827507de)) (q (w 0x84325885106de 0x7b40e282070712 0xadc03583290602 0x3440e9815d003e) (w 0x5e60eb86c882bb 0x5760ac815d01e1 0x6b626482f50c85 0x7b40d684830311))))))) (q (q (q (q (q (q (w 0x6b44fe801f0602 0x8400f830103da 0x6bc16d833b026e 0x3c40e980d102ba) (w 0x75c31d401f82b2 0x184c0e981af065a 0x6bc0c6832d0042 0x7140fc415d83a6)) (q (w 0x5e442841ad844a 0x7340d680210c96 0x5740e9877b0186 0x15fa0bcc0f1003e) (w 0x6e62f9849104a2 0xe5c0a6849b00ce 0x5820efc2070402 0x1dec06181cd035a))) (q (q (w 0x3c400f815d03a6 0x79401386c882c3 0x532013c26903a6 0x2144013823d0796) (w 0x77c0fc826302c2 0xe3c0bc89090336 0x6b401083150f5a 0x5743bd80c3039a)) (q (w 0x7e0e9801f01e2 0x11bc14b8a4b0625 0x206c2418826804f 0x30c1f380268187) (w 0x2424080864b0042 0x240824027871e 0x4042f984730796 0x1e52013c02710a2)))) (q (q (q (w 0x3c400f802707ce 0x82013c159104e 0x194442840c38cae 0x74c3388794820b) (w 0x56400f8027104e 0x120c4fe402781e2 0x4d411484c90312 0x63433880210202)) (q (w 0x7c01381d3035e 0x196400fc0f102b2 0x5361038260804f 0x3dc1568ab90819) (w 0x120400f41598202 0x35401e80f282bb 0x2b1400f403d83a6 0x9c01081c5007a))) (q (q (w 0x242079c15d01e2 0xc2c541836f029a 0xbcc28281091496 0xf407985f305fa) (w 0x9c0108225038a 0x7c26f80f103a6 0x9e32c8020803f 0x1d5a01ecaf51511)) (q (w 0x1b644ee40f38356 0x5761458a30829b 0x5862d985c703f1 0x5e600f80270749) (w 0x74c0d68387068e 0x63621585a28313 0x64e3e58193108d 0x9a0cdc6591089))))) (q (q (q (q (w 0x64c0e9836b05fa 0xd7415485710aee 0x5440cd89430752 0xa1417b81dd039e) (w 0xdac17e802102c2 0xd1c0c4827103a6 0x10140e1419384d2 0x64c2cf85a3031a)) (q (w 0x250c17b825f02f2 0x5841b582fd02e2 0xa14134834703a6 0x196441341718312) (w 0x5841b582f682f3 0x5860c4828503a6 0x5fc0c4c34b0041 0x74c1b5816103ba))) (q (q (w 0x5860b88269068e 0x5c60108019003d 0x5c40bfc61700cd 0x181400f417182c2) (w 0xb6c0108161070e 0x820b0c1af03a6 0xa140b041938032 0x9a40b881af0756)) (q (w 0x75c26e416183a6 0x1d440d7801f08c2 0x5c60e983270eca 0xfcc05481c50185) (w 0x30e0b08171071e 0x74c02b83171189 0x71401082070c96 0xb7407a82c908f2)))) (q (q (q (w 0x2d6c0b0801f08c2 0x15e0d781d30262 0x10c4150817d075d 0x74c0988057011e) (w 0x11e400f4057835e 0x3d632b882e811f 0x84325883303ae 0x5c60d78161038a)) (q (w 0x16241028b5b00f1 0x5c203cc1af03a6 0x15c03c801f08f2 0x6f44fe40578186) (w 0x118411181190236 0xed41c44079840e 0x46c0de86048233 0x8400f846103a6))) (q (q (w 0x8ac1d7836d038a 0x4dc09880790232 0x81c0e9801f16b6 0x23c0d781c50042) (w 0xd6c0b080c300ae 0x5e202bc1af00ae 0x154426b84970562 0x11841c4836f1706)) (q (w 0x7140108207003e 0x237c047805702c2 0x584100894303a6 0x1e40e2818880f3) (w 0x9a03cc05702c2 0x5fc0104027838a 0x1e402b8161038a 0x209c00e881a80af)))))) (q (q (q (q (q (w 0x30e1d2801e80f3 0x30c013c02702c1 0xe5436382b48187 0x8401386c88233) (w 0x1aea013c161038a 0x5840e28021103a 0x224208dc05704e2 0x81c2a6811b04f2)) (q (w 0x8044a180e1038a 0x30c1c4807107e6 0x5ec13881d302c2 0x9e02b80270b0a) (w 0x9c1a2811900cd 0x196402b8161038a 0x9e0b081c50042 0x1c4190835b0699))) (q (q (w 0x6fc13881d30712 0x7140138057035e 0x195c0c9402782c2 0x17c0a84057803e) (w 0x1c632c877a80bf 0x233c0d781d704f5 0x64010846100ae 0x9c06a808f003e)) (q (w 0x7c00c802102f2 0x9e047802701aa 0x15e33b816702a5 0x1f611d809500f9) (w 0x23e3e5810d1089 0xa4c43680a310dd 0xbec337865d0cb2 0x21442fd814f0e8e)))) (q (q (q (w 0x2a04ac1010fa6 0x38608080c38796 0x42c3e7410d81be 0x1f2c32c865d0fa2) (w 0x46e2b285a28233 0x46c346864b0cd1 0xdc41ce89670b06 0x6bc08c82fb0526)) (q (w 0x126422a83db026a 0x235c26c866f0856 0x2545f1874716c6 0x4d40d780f3021a) (w 0xddc03280df0202 0x466254800a81e7 0x7a40ae411b819a 0x28e20aec0270476))) (q (q (w 0x43404a80f30bf6 0x37c0808135035e 0x1f2a04ac37700ca 0x2d8c4da87d10cb2) (w 0x6bc2d885b90bca 0x4041418135012a 0x208204ac06501be 0x43632c80f3890e)) (q (w 0x1bbc1aa813d0871 0x186c30c80e902a6 0x277427e89310792 0x8b432081c106ba) (w 0x224c426829d0ae2 0x1b6c33b865702a2 0x1a9c354808f1226 0xce427988510d46))))) (q (q (q (q (w 0x25c4422864b054e 0x213c423881b12d2 0xb9408e803b021a 0x6bc0c280270556) (w 0x1d1c5b183df11ae 0x16cc2e885e50bd2 0x19423084470b62 0x4d4141802f012a)) (q (w 0xbe0808133015e 0x1a8c354887700ad 0x15e11981508077 0x90403380cd0869) (w 0x6bc00584a102ae 0xf6c2b1870e827b 0x4f442880670c4a 0xddc4448bed035e))) (q (q (w 0x115408081350266 0x16ec020413d805e 0x28c0858c030296 0x30c03383db086a) (w 0x6bc04d837700ca 0xbc22a8101026a 0xf2c0d7867c8083 0x40409a81af00ce)) (q (w 0x52e1e5867c8187 0x1944426810b09b1 0xddc061814b10a2 0x30e0808135035e) (w 0x30c020848f0015 0x4f408c80668083 0x4d40d780411112 0x57408d40418202)))) (q (q (q (w 0x1944426833502a2 0x2144422806706d2 0x6bc08e884712d2 0x194c061c027008a) (w 0x235c14b8b630be6 0x4f6080813500ca 0x1140ae811b0869 0x19446b8b630be6)) (q (w 0x444312411b8202 0x54428a855d013e 0x6bc04d813d0236 0x17cc0618027008a) (w 0x19446b829716c6 0x6bc0338101026a 0x19446b8b630be6 0xbc0208101026a))) (q (q (w 0x19ca017c0950506 0xd8c1b3868f0036 0x22bc30b841f0d4e 0x33c25d81f70c0e) (w 0xaac4cc8455015e 0x6e0f988ef0392 0x114c1258587001d 0x9145b184d901c6)) (q (w 0x5440f9801b0b62 0x104420685470b36 0x1bf41de83bf0832 0x13fc31d87630dea) (w 0x154032802f0d8a 0x1061bb8027008a 0x18ec1de83bf1429 0x15dc10c867c8137)))))))) (q (q (q (q (q (q (w 0x30c23e88348187 0x32603980c88223 0x54410581c9156d 0x220435786d90192) (w 0x97c23f8735004e 0x206c29d859f0aba 0x253c2f885770222 0xd74046884f0ba6)) (q (w 0x1dac077837906de 0x1f2c061883506f6 0x164c16a40c386ea 0xde41ba80c3108a) (w 0x1904307867c8187 0x30e2bb85f10186 0x17c455a83e5010d 0x1e44498844810f))) (q (q (w 0x1a8c24584851226 0x2ce3e580b3093e 0x2114373807500f1 0x22840a880110f9a) (w 0x1f2c2ec88511036 0x2b72008c0b30e6a 0x23c2b182d103de 0xc5f481e302a2)) (q (w 0x1cd400883f307de 0x250c0e283310166 0x15c41a78755067e 0x22f42bc884704f2) (w 0xc3c2a4401187be 0x23e24b867c80eb 0x1de279842100ed 0x2144059cb190cf9)))) (q (q (q (w 0x2a2432a83df0193 0x2341af82e70b5a 0x44637086af03e6 0x1a7c3a28077049d) (w 0x198c42887050be6 0x1f7c00f88e706d2 0x23430b85850222 0x1cd407686e10d5e)) (q (w 0x2142088c01901ca 0x7c47383690296 0x7e357808d0032 0x7c08dcb3b0fbd) (w 0x38c07287350222 0x14742f983ba803f 0xd741b485ad10a2 0x23400f82ed05d6))) (q (q (w 0x7e37086af03e6 0x95a088c4d10cf9 0x4d61f3843b02be 0x220c0778adf0d65) (w 0x196c427413d8982 0x63a0abc08d02a7 0x1954428415d8322 0x4d414d881a82c3)) (q (w 0x10ec5f1846d06a2 0x13643378a7e82cf 0x5e618f824682e3 0x6bc1ab844d0719) (w 0x1cc04d417d894a 0x5fe29d832a8137 0x11cc14b83310f11 0x157405f80e301ae))))) (q (q (q (q (w 0x143c477837d0496 0x2b1c0bf898703e6 0x18ec06f82e50906 0xefc00c86f90786) (w 0x1b140e484190782 0x2a1c3b140bf82a2 0x261c36a809f0036 0x2b1c0bf86610ca6)) (q (w 0x37c3bd82e5090e 0x2fc36985e50486 0x1be41e184ff0c76 0xef41e083bf0032) (w 0x6e0a886c50832 0x9c36a803f06a5 0x1b54319863b0036 0x22aa01fc01b004e))) (q (q (w 0x12243bd40bf8bc6 0x1b2a06bc6f1009a 0x6c04d817f890e 0x9c378804d0ef6) (w 0x6c05f817e8037 0x1343bd80d70e1a 0x10641de83c30c76 0x90c319401b8de2)) (q (w 0x6c36a86f1077a 0x6c00c86f88037 0x26c01f401b8de2 0x2fc20c801b02e6) (w 0x18ec1e183bd0de2 0x26e2a38150807f 0x1064563803f038d 0x1b4a01fc01b0da6)))) (q (q (q (w 0x6e01f801b0906 0x156201fc4230211 0x132408f40d7804e 0x4462658110823f) (w 0xc2a0bfc9b3004d 0x17cc0bb41898be6 0x63e1bc829082ef 0x4aa0c8c3791639)) (q (w 0x9c129412b8bc2 0x1f6001807c8327 0x6e20afc43d02bd 0x176c03d419b86de) (w 0x4562f2811480f7 0x5420d6c64b0035 0x7440a841b9852a 0x6fe0e78150837b))) (q (q (w 0x5420e1c29d02a1 0x14f40a841c78a86 0x7461868150839f 0x5420e9c26502a1) (w 0xa340a841d7853e 0x1ce039815083bb 0x542034c06902a1 0x7f40a841d583aa)) (q (w 0x7660ec815083bf 0x5420f0c26702a1 0x8b40a841e3845e 0x7b611a815083cb) (w 0x8320a8c23102a1 0x84414741ef8422 0x7e632c801a83ef 0x6c1a8811f0c25)))))) (q (q (q (q (q (w 0x7e433e41fd88c2 0x192c37985f303fa 0x6a0fec4190036 0x96c37942018cb6) (w 0x8161e083bf035a 0x1042105c02713d5 0x1b52106c0730136 0xdd401842118402)) (q (w 0x85e05d84528063 0xec41d7832304f9 0x27aa110c129035e 0x88e00d863b0386) (w 0xe3408f85f30b85 0x1be406f84b305ca 0x6bc11083af08fa 0x88c10086d50176))) (q (q (w 0x83436581f90ef6 0x185c1de863b077e 0x47c1a840df8036 0x6c03886f90be6) (w 0x1b2a08fc01b0c26 0x47c31d801d08fa 0x88e23e811e8443 0x1bf407781f30495)) (q (w 0x1bcc49080370ec6 0x1d9401f86fb0c96 0x13fc11186cb00de 0x84408f863b0036) (w 0x6c038887701be 0x3c19c895280e3 0x1dec03781290df6 0x1c4351865908fa)))) (q (q (q (w 0x84411086c50392 0xef427f80df023e 0x6c105801b0ba6 0x1c623c811e801f) (w 0x2202007c00f0da6 0x13c0da40df86d2 0x132450f8b9707c2 0x3c1de81ad0de6)) (q (w 0x1b5403886d30876 0x18ec0fc877b0402 0x13241f785c281df 0x3bc30980550be6) (w 0x1c436981f90ef6 0x11fc37c401b8036 0x6e007872d0036 0x7f437c800f03fd))) (q (q (w 0x182c1a78acc801f 0x3be0e983a880e3 0x47e0dc81dd048d 0x104a08bc003022d) (w 0x7ba094c0730136 0x1a438c41ad85ae 0x3fc060800e836b 0xc3c0d183ed0dda)) (q (w 0x34c48140c18206 0x40c03486ed0266 0x3fe252870c81a7 0x34c0d1c05f005d) (w 0x1f2a069c43b07f2 0x37e071810301be 0x33419885ff03bd 0x4fc29585b5165e))))) (q (q (q (q (w 0x19c3ef8571019b 0x17dc31886550c6e 0x33209fc53b07ca 0x33629d83e50bee) (w 0x15e42c788bd0c55 0x213c32a87df019a 0x23dc381813f0c02 0x1ad425f866f06d2)) (q (w 0x11b442287cb0d5e 0x11041e9810301be 0x1ac0038411058e 0x17dc0b4863107f6) (w 0x336387853b07ca 0x1eb4459808f0f51 0x1eb4163408f819a 0x1f7c05d802e819b))) (q (q (w 0xcd410683dd0caa 0x211c422864b109e 0x16c43d68297011e 0x17ec3e583690b7e) (w 0x1843188169019a 0x19bc6018066819b 0xf4c3d6846f052e 0x37e0b48631041a)) (q (w 0xcc41a7812b0ea9 0x192c32a87df049e 0x239c35788f700ce 0xfcc318836901be) (w 0x209c27c808f108e 0x40c16340df808a 0x18c406f87cb0bf6 0x192c06440df82d2)))) (q (q (q (w 0x39405b40c987ca 0x4ae39d8b8e816f 0x96406c80fb0cf9 0x2c6425583b681b3) (w 0x206c0dcc67d0256 0x11fc2458827106a 0x30c3ef41dd890a 0x77e32b865b109a)) (q (w 0x1f7c48481910ae5 0x183c0a086c90cb6 0xecc24d8a4c8283 0x204405d81650f96) (w 0x2d6c279833d01c6 0x24244238191025e 0x196c0ef884d0fbe 0xf1430785d50cae))) (q (q (w 0x5043bd8061108a 0x12ac07d85b1066e 0x23442780d90cfa 0x4ac02280cf0372) (w 0x242405d8136819f 0x33c39a40d98fbe 0x9c08d40cf83ba 0x46e060811a81f7)) (w 0x95c65f1211 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1769950938648330244),(3,1785989),(5,1785991),(6,1786003),(7,9798992004),(8,2832539046515055652659940072854436843997282400),(9,1148541614467727495),(10,1333088032240345093),(11,7261984144513478249273217291558953),(12,2072663),(13,80273342496821),(14,132506520821961),(15,8438108860482619658864723780509727),(16,138548733771828),(17,9372085506265330876488),(19,12953264180),(22,140204713050337),(23,4361245490717571514872702816018564),(24,631423777865816817450586923161),(26,314467903544966805623409025044),(27,9408924972110761763009),(29,51343297467445340944379911182812946452),(30,11474338738489728098345),(31,123709689569481),(32,35727323059960764033657424988309848119),(34,125908377215129),(35,139653010866272),(36,1148544913673773246),(38,16980385985),(39,5756068781163868618805),(40,10920927381589449711621),(41,347128061918241600168461002407894090850329),(42,123709488275657),(43,8560118003803140194344),(44,3300654586221377625692393813007578311145078788),(45,126038634221539773659914281),(46,11474726029915203174432),(47,84121834545192),(49,8449577176790337634356),(50,7933059319581075726472),(51,17047716064),(52,84121834528808),(54,1103508367442895048),(55,1013416031312281672),(56,1139544860841746589),(57,110511187370024),(58,7932969250889076621465),(59,7261909806146478564441094831284230),(60,8892362090994417172552),(61,1032479775422553786822154231825),(62,7121222422059109458053),(64,123159530176537),(65,8892344071655152689311),(66,477897147109524877472645136524),(67,9408924972110560551113),(70,139103255052384),(71,4685791280568314802819487653863455),(72,8855477608954727702660),(73,138552693194849),(74,4361245490717571514872702815993910),(76,1072088114281993252032808820765),(77,132506789158952),(78,604182447134690767996378464352),(79,139654150996065),(80,1144053408674275454),(81,1139543211641413805),(82,819742003801809029),(83,1148541614467227795),(84,131948912115776),(88,13423018071),(89,1148541064711815264),(90,702645110458195989),(91,31133566345106709893341209),(92,1139543212245393585),(93,106115288473640),(95,9335137994716479037636),(96,968380035038945433),(97,9408924972110694588512),(98,108504892618945568815964185),(99,14228717720),(100,8523404686581333729376),(101,594271973283083419918869364882),(102,22016411002178085537283321577876614477089834704927),(103,9408848401019880841312),(104,84122639835188),(105,2564878376061326015949774057722098880048791592),(106,117108257234996),(107,869264005636980760),(108,554644593583640531423122161704),(109,959376132037197876),(110,631424986164406612722198175902),(111,328070255406956148186249916932589422551071),(112,140202162200711),(115,711652309847171095),(117,14363033752),(119,7121298999746991915048),(120,1753174),(121,138551887888481),(122,131955623436372),(124,31133566345106709893324822),(125,1080987066139672628),(127,1013431426488664088),(130,139653010038880),(131,17047716032),(132,1966298),(133,1139543211574468808),(134,16913072225),(135,139104328851613),(136,122609976205408),(138,9408979020254495285441),(139,70126184003809830262341765),(140,139103053717639),(141,72543814286597308097437792),(143,132503634845736),(145,108208269708415026733047906),(148,8892267502764704342056),(149,725165861938012256),(150,7932820615056929751176),(154,9335052418626105188551),(158,240186664045584383773675610126),(159,19184711118206756150762354200130405550265181118082466747703349),(162,1148548761763111062),(163,139103322202327),(164,13134604253569890000941),(165,1148541064711422048),(166,15385107031662168408100),(167,999917329071923353),(168,8560081975006121230376),(169,138553498271809),(171,123159664394305),(172,302206469047418984472669723915337593847860),(173,1148541614467653792),(174,1008893187613794337),(175,9335052420825128427654),(176,139653009899585),(179,626472017007631478547913900104),(181,11437229051169969790983),(184,76776124697031718974488734),(185,14631485652),(186,883962940642284783263212298293),(187,1148544363515273416),(188,11678351419),(189,869295340913229876),(190,557139214226227299795848241305),(191,7121168376110976245781),(193,37781219506949420338094105),(196,1148549861811642583),(198,72846562344933164307579024),(199,9408924951217557668015),(201,8191322743262508384308),(202,140202699579525),(203,139104798736604),(204,7932969247588931018900),(205,9408839397120100802732),(206,959377232085852293),(207,8560118009300698333224),(209,4361245490717571514872702748885032),(211,14228324449),(214,623991300008080946497585586217),(217,64987585093062865529471060),(218,68009936535594184767217704),(221,77078282130749906077515828),(222,95118829854760),(223,95118829191208),(225,132504104607784),(226,139101174472756),(227,132506789388328),(229,13134536697925339521029),(230,12013690932),(231,132506789404712),(232,106115288719400),(233,106115287646248),(234,90718635196456),(235,132503030603816),(236,125905155432488),(237,95118829854772),(238,1148541060818665497),(239,1148544913605894240),(240,101715093651496),(241,8560118009300832780328),(242,6789194543930004275240),(243,9002857885867223318580),(244,1026915284114505781),(246,8560118009300832550952),(247,1035923583015108649),(248,7933005263191407755399),(250,109964048392256),(251,833265996822650921),(253,100065759387702),(257,1108009218089869462),(258,1013428123457339524),(259,106115557072948),(260,9002857882567748780084),(267,9408708769087514419240),(268,140203706245335),(269,135255031472263),(270,846777896022474804),(271,1108003719121936531),(274,16980549684),(284,1769972931565568044),(287,138552693424252),(293,1396146124611698710),(294,1135041811574325301),(298,1148550411634614491),(299,119861197480135),(300,16443416628),(310,1139536614571491485),(311,6715326495144419696774),(313,1753113),(315,1035932929870848134),(321,1040449725516685447),(331,138003139313814),(337,1139543212245459132),(338,1013431426488991808),(352,1387141674136010772),(353,1148541614736023735),(357,15034024023),(359,11363757346091440709661),(363,1135011021691519029),(364,1139527817807241268),(367,1148557009375043636),(368,9408979020803176914996),(375,2576138397605860767789380566040598),(376,959382182840803380),(380,6247244621162348395399592877989894),(385,93091014645392451370721300),(386,7416419867933874888756),(388,1139531666433941652),(392,14227767361),(393,1139548159443738676),(397,968391031362986036),(398,990910129816936500),(400,17047716080),(402,8117526774614909304884),(409,9298127371192272715900),(410,5132068673491790788065318878486569),(420,77078356052838589326934068),(428,9408852907918848696473),(432,123709756670112),(434,4169428086949006450729),(439,140200686117036),(446,31133566480215799031472148),(449,9408924968810615922841),(450,1080989819751538889),(452,106115557081140),(456,596757225119606642477297623200),(457,959370087072161844),(476,1013431975909269657),(483,1040449724912705683),(485,140202431144086),(492,954878033323925636),(500,1753185),(503,126457260597382),(504,126458200121478),(507,9408924968811555397777),(511,9408852905719489896601),(513,74357535124984168784773257),(519,574473094822490827905702101124),(555,120960574849172),(562,1108007568822427783),(563,9408708772936409096342),(567,122060220711062),(584,9408924967162288283820),(603,1148555360108077246),(611,1052338497703708889209842769924),(614,1103499020117516420),(635,15436906723),(637,1108007568822427798),(641,1148538315932745878),(645,139102919499972),(655,990909026278645893),(658,999917328870596761),(659,138551887888469),(666,9408979023553902657756),(677,89767428043307229095829545),(679,10920936392637465042952),(685,9408708772937214402710),(688,74357940935342691024519315),(707,93997782959210404992327709),(709,120960574595205),(720,9408979023552426246357),(724,631417430045889027577119703174),(727,7859218300090709098629),(766,1108005919286091926),(767,11363649245956488470569),(785,74356059178275094559817878),(804,9408965508355497582782),(818,76473634987712128990503090),(819,11437553313091718209561),(821,138551887798344),(823,1144037465621504158),(826,1391646373409366038),(828,3547445),(829,16913400000),(830,15034171488),(834,3547421),(835,3514655),(838,138554573062240),(839,3481897),(841,3547433),(843,1148541614467260563),(845,8301904129064263073949),(847,3187015),(858,3547447),(863,77078097640791172657283238),(870,7932928714642126086279),(874,864771401797632064),(876,3416421),(877,3481957),(879,138551887888471),(882,3481959),(902,14630977560),(930,9408979023553701093565),(931,1108003719927357575),(932,1013398437112578076),(935,138554572472344),(944,1148557009375502524),(946,8892344073854175944857),(953,11363649245956354228265),(954,1148555358832697527),(957,1008886589873487968),(959,8264965587876461969504),(961,11363577191111229612061),(962,881482829618542753614930550825),(963,14363033800),(965,117661972824128),(967,990909029500002437),(982,8265109703064537825376),(1011,126457260597391),(1016,138552828133500),(1022,1013428127148482695),(1024,1148541614803312848),(1029,1040449725718405270),(1032,887309742174822532),(1081,15034138836),(1083,3383607),(1084,140203706269907),(1088,1396149973036736534),(1089,11437373172956055117855),(1092,1148539965200285846),(1093,1148536116573626521),(1097,1612349146651205702),(1098,1148557009576755388),(1100,869283249036984350),(1101,455608181404255965171851526174),(1102,1085491220154384585),(1106,9298244511517265133776),(1111,2287643992259098345492),(1119,9408852905719019782279),(1131,968384434159108228),(1133,70126184003803232857030790),(1135,9408708773486836048025),(1139,11437445230550093045801),(1146,140202833862791),(1147,3416373),(1149,9076766473647195152519),(1151,9408947495606993559729),(1161,3383655),(1162,626470203840285489743847989396),(1176,2287643992258964013076),(1182,7416311777694326096017),(1185,132504104681649),(1188,1148557009711120606),(1193,11363716799950899028004),(1194,1396149973036736550),(1198,1085498367650955437),(1200,140204578291884),(1212,828750302635253896),(1213,1148557009711120574),(1218,16913219708),(1223,138553498411104),(1252,139654889406488),(1261,16913170549),(1262,13134604254669603110948),(1265,123158188236896),(1266,138552693219412),(1267,138551887913032),(1275,1148541614467629206),(1276,8264848494286016135264),(1287,9408947467565487456367),(1293,1612349146651205670),(1295,1148541614467727510),(1299,1612345298226036774),(1301,886442146373812736261287092262),(1307,954848893111279751),(1318,1148555360443547711),(1322,1035927981732978822),(1327,70125113953008977955586180),(1345,1148557008100319422),(1348,13208332681418425950249),(1351,14631305280),(1358,1135030266366763164),(1361,1040453574143418569),(1366,13134604257418516668484),(1372,108312969494662),(1380,16913006689),(1393,287233222680611878381157646344),(1395,8892362091551219982469),(1397,31133566480219647456485417),(1402,2941239),(1412,70126110207819738898301060),(1414,1044949476249747589),(1417,272377941065462160914611748886),(1420,140202431144134),(1424,7084410015749359648926),(1428,125908712857797),(1435,1148557009375502556),(1437,16107962433),(1457,1108003720128938134),(1459,8265100695865148883040),(1465,8892393620598513279152),(1467,139103053717600),(1471,1098999269653364869),(1474,1049465172316979241),(1477,8892375602350102446216),(1481,74357424408490929508909190),(1483,1148555360108077278),(1486,1148536116774953113),(1518,623995532539951397781544075412),(1520,11437553313092724842521),(1521,1108007568553951367),(1528,1139528917520195737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1970206 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x43c13a826d1229 0x43e1a7897b075a 0x43c1b7807f0109 0x3dc3d68657109e) (w 0x4ac59d87df0be6 0x1cd40678873109a 0xd74087407f83ba 0x21dc32b88e7109e)) (q (w 0x211c144854f0d16 0x2ec02583c70e2e 0x4c409780cb127a 0x1fa042c84d0be6) (w 0x2cec3ef808501fa 0x46c3e5884d0256 0x1cd4067887301f6 0x3844fc407f83ba))) (q (q (w 0x21cc0ee873500fe 0x95c10f407f819e 0x17cc3d6800f0796 0x220402e8162810b) (w 0x784093815d0286 0x15c13f81d7023e 0x38c012802b02a2 0xae2ca8218804b)) (q (w 0x211435784490299 0x7040ec88811262 0xac0f6815103c2 0x1f2c1af8025082a) (w 0x38c081876b108e 0x2c641e5888b07ca 0x36404280070882 0x1cc41385d713f2)))) (q (q (q (w 0x33c439807f0136 0x52a012c1dd0e6a 0x1cd4012802b8202 0x96067887303ba) (w 0x190c2b8835d1625 0x1f2c0f9821900bb 0xf940718103108e 0xf2c267860f07be)) (q (w 0x172042c5f31632 0x17cc23881450b8a 0x19f202ec1f307be 0x1cd401280cb810a) (w 0x96067887303ba 0x36644584410cf9 0x83c13b857b0c91 0x183c3a383e50206))) (q (q (w 0x110458c83cb099e 0x17cc03f80250cfa 0x77439a80cf10e6 0x5dc06189e2804b) (w 0x20d45f8884f0cfa 0x1a3203fc8270e6a 0x120c03f882717e2 0x9416588351036)) (q (w 0x2a22012c1dd0e6a 0x21dc48982eb08c6 0x5dc33e407f83e6 0x14641658835019f) (w 0x2ddc44a40e187e6 0xcc419c884f0bca 0x213408a898e81f7 0x43e0a987df0186))))) (q (q (q (q (w 0x43c2f28b7708b1 0x384423828316ce 0xfcc16588350876 0x2340ef884e81c3) (w 0x2044233410f8196 0x12c0f78ae30f96 0x2c3420983c50af6 0x211c422840b114a)) (q (w 0xaa452f855a822b 0x19e404c87730f96 0xf4420387850dba 0x1144228849078a) (w 0x1f2c2c388808133 0x190c3ba80e306ba 0x1254247877b015a 0x115c03585b10b72))) (q (q (w 0x45404c88db08b6 0x177c0e48b6707e2 0x10f432d87df0672 0x195c426867d0c1e) (w 0x21144278847106a 0x1fc3514099808a 0x1fe27982ab0bfe 0x16c2b886e11435)) (q (w 0x119c247864103d6 0xc0308a5f0eea 0xce433e860f0132 0x196c3ef83750bea) (w 0x114422884f108e 0x114422807f0f96 0x206c0878847106a 0x1d54427833901c2)))) (q (q (q (w 0x206c065808d004a 0x244c03b409981c2 0x17fc2c3816b0d46 0x16bc04a40ad8556) (w 0x1f2c081830f0806 0x1234368869f015a 0x196c5c287df07e6 0x1184223811d09f2)) (q (w 0x33a04ac8470876 0x26404a8845008a 0x943aa80fb0be6 0x77c4278b9d0ed6) (w 0x2ddc04e4095909e 0x2762f2843b0506 0x2d8c59483e71709 0x2dfc5b387ad0796))) (q (q (w 0x2745bb845908aa 0x17cc21d80950bca 0x171c51540958132 0x17d4233855b03d6) (w 0x16c370877f06ea 0x16e02288450f1e 0x183c2ad812117b9 0x3742d985c50b8e)) (q (w 0x23fc1d788df00b6 0x1f2c2fa830f06ea 0x1f7c426884700fe 0x211432d865703be) (w 0xb2c42780450672 0x1d5404a8835011a 0x54a02dc099004a 0x2140bb407f813a)))))) (q (q (q (q (q (w 0x1fc5bb843b17ba 0x1f7c12c80d5063a 0x9c3ef8157004e 0x206a02dc02500b6) (w 0x209c43984830196 0x364439405b80b6 0x2e740ab407f888e 0x1fe3b5807f104e)) (q (w 0x2c642678135109d 0x2160ab867d0cb6 0x2cec33e810b109d 0x19d2042c0850cb6) (w 0x40c3e5878306be 0x1fc413814b01c6 0x25604280250eaa 0x7540db81d7033d))) (q (q (w 0x26c0a587ad060a 0x94241881b00e6 0x209c03f8169071e 0x2cec02d81e1010a) (w 0x1fe0428873012a 0x2552042c08d0d19 0x15c43e58a1b15ea 0xea42cf835d06ea)) (q (w 0x7a40f5825d04be 0x211c08b81ed033e 0x21406181c30136 0xb2c0228073108a) (w 0x2ec013883510e6 0x21603f87df00b6 0xdd41bc802b041d 0x133c33e402b8186)))) (q (q (q (w 0xac1d4825d0922 0x1cc04d81ed033e 0x83a015c0bb0386 0x283c449408d8e8e) (w 0x1b6c4ee83f504ba 0x211435186a71226 0x7b40e081c712a6 0x1d1416b808d03ca)) (q (w 0x70c2f985d90752 0x10ec3aa80fb108e 0x120c41380d30f96 0x2ec012802b1036) (w 0x9c061808500b6 0x1dea04ac07f0fbe 0x2340f281bd005e 0x19404a836f06f2))) (q (q (w 0x34c21d81c30be6 0xac40d8483104e 0x30c042805b0176 0x2d8a032c07f0fbe) (w 0x1a402f87ad07de 0x206c241882700ca 0x1f7c02d80c30056 0xae04285f300fe)) (q (w 0x16e426809d131d 0x120c40d83e50165 0xac042805b104e 0x2140c4867c80b7) (w 0x1582015c02b00b6 0x7345ee83e509ee 0x235c06d806316ee 0xbc405983e7064a))))) (q (q (q (q (w 0x16e21d85f304b2 0xd741bd81830ed5 0x1dd4321884f0f96 0x133c30783e702be) (w 0x1d5402d867d1632 0x206c3ef85f30e6a 0xac39a80250916 0x196245881a80c7)) (q (w 0x13a03fc02b0e6a 0x2ddc0a5830916fe 0x54c02d843b0bca 0xac012806300fe) (w 0x16e23f8834804b 0x2040158735004a 0xc4a012c02b0e6a 0xe4c00785bb0232))) (q (q (w 0x5c2015c31b038a 0x3c015816711f6 0x96401281c50726 0x19c40d831b0876) (w 0x122c23f8835004a 0xae24288270fbe 0x142031c02500cd 0x1b0c11c80010292)) (q (w 0xcc09d813900ee 0x1a1c544816f02da 0x1b642ba868f0dca 0x7c17786b10d66) (w 0xda407281870cce 0x1fec25f81110ed6 0x175427988351092 0x2ddc189400183e6)))) (q (q (q (w 0x409a846d0b76 0x74c03182d90eaa 0x743e588450056 0x94428884d02f6) (w 0x122c40d843b0fbe 0x1214413847f106a 0x7e01281048003 0x7140b840018002)) (q (w 0x1f7c5518259004a 0x1214413847f106a 0x4423848b1036 0x2a8c012811100ce) (w 0x1214413847f106a 0x4423848b1036 0x1c402783088003 0x4fc300884f0bca))) (q (q (w 0x1abc35a88f70e06 0x1f2c052836917c2 0x1f7c00e8845023a 0x1dac55184bf1016) (w 0x8c064884e8057 0x44433e866f0056 0x209c01288511546 0x1f7c1f98585090a)) (q (w 0x8c033402b8002 0x8e1f98585004a 0x157419881751559 0x182c1e286250c52) (w 0x177c2f2850b16ee 0x8c3e5867d00ce 0x74422802b108e 0x10ec00087df004a))))))) (q (q (q (q (q (q (w 0x2132000c485104e 0x16c000801f803e 0x2ec44d400180ca 0x1cc44d402b80be) (w 0x8c00f40338176 0x1b3401740238fbe 0xbe21d830f0006 0x116422b851f0999)) (q (w 0x2d9c09981990cde 0x209c21d814f005e 0xc3c011881b0906 0x439a80250206) (w 0x2ddc03340238fbe 0x13e2f28066805f 0x94027802f08b1 0x120c4138b670876))) (q (q (w 0xbe00087351036 0x44423787e70301 0x8c3e588e706ba 0xa0c4238101004e) (w 0x120c413843b005e 0x1f7c44c876b1036 0x2f8a027c0010e6a 0x44408c8563032e)) (q (w 0x1b9400b884500ce 0x1ac447b86d90d1e 0x1dac015804f0d5e 0x8c3e5801f004a) (w 0xa0c4238101004e 0x120c413843b005e 0x1f7c00087351036 0x2f8c08c81968057)))) (q (q (q (w 0x13e2b184d90876 0xc21d80bb0345 0x19c085804e80a3 0x1a3c3728017108a) (w 0x1abc35888f70db2 0x5a41b4805111ce 0xbc14188470056 0x206c24188270876)) (q (w 0x1f2c00f802510a2 0x439a80270046 0x4443b540178fbe 0x214402280cd0057) (w 0x1f7c013801f004a 0x5c1f3846f0006 0xbe00087350202 0xcc0f880af06f9))) (q (q (w 0x214442280cd1132 0x7c3ef8027004a 0xf9c00180230f96 0x439a8101002e) (w 0xaa027c02f104e 0x9c012885101be 0xf9c237801f0fbe 0x439a8101002e)) (q (w 0x13c29d884680a3 0xf9c01780511612 0x439a800300c2 0x1a017c017003e) (w 0x1dac00780fd0bfa 0x214404783c70bee 0x439a8027004a 0x13e01780170fbe))))) (q (q (q (q (w 0x1463b588990259 0x2bac05d81c3033d 0x209c422805106d2 0xf441e980291572) (w 0x2144002806b0822 0x439a8027004a 0x8c3e5801f0fbe 0x13c423802f002e)) (q (w 0x1cc0208b08800b 0x192c42783350176 0x21441b480df108a 0x8c3e5801f004a) (w 0x211c00b87df004e 0x1eb42218297009e 0x143bd821f0b62 0xac0008735005e))) (q (q (w 0x1cd400287ad08de 0xd441340058002 0x131a014c0af16ce 0x239c45786b1002a) (w 0x12c014805106d2 0x21140e4854b042a 0x214404d854103e6 0x8c3e5801f004a)) (q (w 0x1f7c0008735004e 0x13c423802f002e 0xae01e88e6802b 0x7ac1738af5144d) (w 0xac05d81c303da 0xd601382ab09e6 0x1eb4057817f025d 0x7ac0e081d9115e)))) (q (q (q (w 0x2ec0e181ed033e 0x442ce403d804e 0xa8c2b183d307b2 0x13c403380bf0bc6) (w 0x11403c803d0056 0x7c0128035108a 0x1cd401380230f96 0x5c1f987df0002)) (q (w 0x141ef804f108e 0x2fc4224035802a 0xac27884f300ce 0x9401a807307fa) (w 0x9c01187cb003e 0x5c3ef80010e6a 0x141ef804f108e 0x442cf402b802a))) (q (q (w 0x178c15185630172 0x54002801f00ce 0x1f7c00b8023004a 0x8540258050800b) (w 0x21140e4854b0052 0x3f401981f3000a 0x211c01583690ed6 0x1f2c00b802f009e)) (q (w 0x9c01288510046 0x11c3ef80010e6a 0x940b04001804a 0x295402b40018002) (w 0x17d435f4005833e 0x562f987448023 0x44311804303dd 0x63c0e189430532)))))) (q (q (q (q (q (w 0x1f6a008c3750752 0x7e25480178902 0x2a3c3b08015166e 0x2a3a00ac761002a) (w 0x168400b4023803e 0x8c54784cf002f 0x7c00b40238be6 0x460e88010802f)) (q (w 0x12a41e580f7034d 0x3426784910146 0x67a00fc00f0046 0x12440e180bb037a) (w 0x20ac44988288047 0x5dc58c83df026a 0x220435886e5000e 0x2a0c4a4835d0ae2))) (q (q (w 0x38c0ca84810be6 0x1a012c01901e2 0x940ca85f309f6 0x64078801f002a) (w 0x1f1a012c0010cc2 0x124405184a90902 0x943df8007099e 0x198400c80f1003e)) (q (w 0x110429240258002 0x1dd400b4029899e 0x1c2f98609099e 0x64078801f004a) (w 0xd2200bc0010cc2 0x1c26786650922 0x5c170822505be 0x7c00a85f309ee)))) (q (q (q (w 0x4330801901e2 0x15dc10c8006802b 0x64078801f002a 0x119200ac0010cc2) (w 0x542f9800b099e 0xdba00ac01901e2 0x15942074017837e 0x133c28184910072)) (q (w 0x2400188d70016 0x200fc58f0b1a 0x235c07940258902 0x243a0810108e6) (w 0x17cc244843b0006 0x196401283e91062 0x2001c001002a 0x8644c2400987d2))) (q (q (w 0xf2c4c240258aee 0x6742c387588057 0xac07183330496 0x3040d6402b83e6) (w 0x1f441ba803100ea 0x2154012885d0056 0x35c3a08821003a 0x242f98489090e)) (q (w 0x2b2432c86531062 0x12040018001002a 0x6fc0f140098002 0x44077820f06de) (w 0x460e181d30712 0x872012c4890001 0x5e0e980ef002e 0x632015c2d7031d))))) (q (q (q (q (w 0xea431e859f0136 0x2ec0e183b10356 0xc61998888805f 0x22c04488f705f1) (w 0x3c4441813d0d5e 0x3c21f802f0062 0x203c0e0825f037a 0x237c3b7818b10c6)) (q (w 0xdbc1ae82170eb2 0x1f441d881ab0e36 0x2ec0e183a906ea 0x7940e78276805f) (w 0x10ec01880690046 0x70c05d847b01e2 0xc656483750cb2 0x67c2d280730855))) (q (q (w 0xd604d80f28067 0xbc018863d0066 0xc1d883a90356 0x1d0405d865301ae) (w 0x2b2400481c3004a 0xe00a80010cb2 0x432017c6590069 0x70c017819f00e6)) (q (w 0x432017cac90176 0x8a018c001002a 0x7a42c58117153a 0x12dc018801d00e6) (w 0x9741b78961006a 0x2ec0158003005e 0x240e18741042e 0x1964329802501ae)))) (q (q (q (w 0x24c00a80011592 0x27c0008659002a 0x2a2001c0010ca6 0x198432e8003090e) (w 0xb443640018002 0xe000865f0caa 0x1c005800d0409 0x1b429a4009894e)) (q (w 0x17cc5cb8009113a 0x3c400084c90c12 0x3c2001c0030032 0x195400080190142) (w 0x120c3ec40038006 0x121439440098fb6 0x51c0018a8e802b 0x134000801901e2))) (q (q (w 0x149c18840038002 0x2600480030cb6 0x17cc26480131725 0x2b9c3fe800e8027) (w 0x13ec09380048033 0x2e2c55c84bd0052 0x26c094807307ce 0x1a5c21185f30992)) (q (w 0x40c0914005834a 0x1a8c3e880239226 0x2154279830306fa 0x21740108759017a) (w 0x640d2865b0622 0x132444e80050d2e 0x19ec083800902b6 0x1efa010c0010006)))))))) (q (q (q (q (q (q (w 0xb041be86a30046 0x13cc0e48339017a 0x8e34b80190fc2 0x48409283df02b1) (w 0x108c26481231512 0x187404b8154804b 0xa627e82150426 0xb6068821b001d)) (q (w 0x17343218b210411 0x287c2bd85c50b6e 0xbe2f984c9028a 0x49c17681bb1499) (w 0x5e402c403181c6 0x3b40ed857b0382 0x1b5443c802f01d2 0x22fc50f89f700ba))) (q (q (w 0x1b6403d81cb0062 0x1b9c37086b50d26 0xfcc3df81f3004a 0x1c443f281a5023a) (w 0x13cc1c1875f07ee 0x1d24011802d0fc2 0x17cc34b801902b6 0x8c01681930992)) (q (w 0x1f6c3f587e30e92 0x17cc34b80050042 0x19ec004889d02b6 0x400181070992) (w 0xc32d823e800b 0x543ed4009800a 0x1e2a002c0050012 0xc00287f10cb6)))) (q (q (q (w 0x10ec02a8012800b 0x1400181070002 0xc32d86de8013 0x3c40fa800901e2) (w 0x12944c240098012 0x2432d8001113a 0x5600280030cf6 0x196c00a84c51309)) (q (w 0x560018001020e 0x2400082a51139 0x5400280030cf6 0x142628a8e800b) (w 0xc0838001002a 0x196c12a8984800b 0x433d8107000a 0x11f407840098006))) (q (q (w 0x19ec12a8a8e802b 0x40018107000a 0x19ac05440058012 0x26002838f0006) (w 0x3d200cc1890211 0xc07887f108f2 0x66c1bd807c8043 0x244084842d0092)) (q (w 0x1d3a011c4c907fe 0x6400a40258006 0x6600480030642 0x4a016c48b0049) (w 0xb0c08440138876 0x64011802c805f 0x400280030642 0x2600480150012))))) (q (q (q (q (w 0x6a00ac0490211 0x66003800d0016 0x62011c78702ee 0x17cc26486430c1e) (w 0xb3c34d871c805b 0x43a087311286 0x31a018c0050006 0x8e0028023004e)) (q (w 0x4e01180130001 0x2c400cc3590031 0x4c0788023000a 0x131427540238002) (w 0x9c0584033894a 0x1400980f10046 0x2c003800e8027 0x2e12a8007801a))) (q (q (w 0x2600480130002 0x3600189e51065 0x2400189e71045 0x3c241800c801f) (w 0xc4e440138012 0xd626180068047 0x1a01cc48b0045 0xe40d784e9094a)) (q (w 0x3c00480050002 0x11f400740098026 0x3c01a80f0801f 0xba004c0090002) (w 0x14000806f0b0a 0x4a2007c00907e6 0x108c01b809b0722 0x11e400280210e62)))) (q (q (q (w 0x4004815b01e2 0x13a4252803e8027 0x25e400d88f50772 0x1403980bb036a) (w 0x1c3200dc0090002 0x6c01284230066 0x4e00480010026 0x84398876502e5)) (q (w 0x56c0788479000a 0x1c9a00dc0010012 0x400780050032 0x5f408440198036) (w 0xd9442e801506de 0x941c2865710aa 0xe3c00180010152 0x5600483f3000a))) (q (q (w 0x542118033000d 0x3c009801b0032 0x3c423f80090002 0x3e004800102b6) (w 0x1a009c4c5000d 0xc190842306c2 0x3e00780090002 0x560548657047d)) (q (w 0x241f9838f0006 0x4002800f035e 0x1c9c24287c68033 0x83c1cd81e28037) (w 0x124412f801f005a 0x15ec5b980370992 0x26c21181c30b4a 0x642c2806f01d6)))))) (q (q (q (q (q (w 0x3c0d7800907e6 0x92010c001000a 0x3c0d7802588fe 0x2402a80f1000a) (w 0x131444e402d8002 0x840168007094a 0x6a010c0090002 0x1614037800f035e)) (q (w 0x241f980010032 0x7cc01d402f800a 0x1ce401880b50672 0x6a4398871f0e3a) (w 0xfcc2c2806f03ee 0x6840d7823f0012 0x3c0c28001000a 0x2dc41440318006))) (q (q (w 0x150424287671056 0x173c05581128067 0x1104101824d09ee 0x7c25e85650c1e) (w 0xc4019895d16e6 0x8f414c84a3005e 0x13242f984911002 0xac01b84230342)) (q (w 0xfcc2c2806f03ee 0x6a401081af0012 0xc0028001001e 0x3c0d780eb0032) (w 0x1cda00cc001000a 0x11fc38e873901f2 0x7403781fb01ce 0xb40788585006e)))) (q (q (q (w 0xfcc010801900aa 0x6bc0d081a90012 0x660008005001e 0x3601184850019) (w 0x14000800f035e 0x154139401d8032 0x6bc00c8023003a 0x240028001001e)) (q (w 0xfcc1c78014801f 0x1400780270012 0x28dc00840158006 0x1a6c07780170c72) (w 0x2c2d2857b0712 0x54211809b0386 0x9c004800103a6 0x86a005c005001e))) (q (q (w 0x183c00340118be6 0x16dc50f40078c86 0xbb415480e303ce 0x1c1ae839b05ce) (w 0x1e10385f30992 0x7044ee84490051 0x1a4c34286d9000e 0x2a2437386e10d6a)) (q (w 0x13cc00885a907be 0x61404185410e6e 0x35c21188010946 0x6c438581a90e3a) (w 0x7cc318849102b6 0x9c26480870e72 0xe6c053821c800f 0x183c10186430226))))) (q (q (q (q (w 0x2dcc25e801f04be 0xa6410380070b4a 0x20c4ed87310922 0xc2f984231002) (w 0x13240ad81a90036 0xfcc00a858500de 0x9c00580010012 0x8fa003c005001e)) (q (w 0x1400780270006 0x289c1ae80c4802f 0x442d483df0752 0x9c24888ff040e) (w 0xfcc2c2806f001e 0x1404185f30992 0x20a40f980090002 0x12143b380531056))) (q (q (w 0x21c00d80830a82 0x542c2806f0992 0x2c000800907e6 0x1c002800f004e) (w 0x9bc10e4011802e 0x12f400f825f0406 0xa64103895d16e6 0x4424281b300a6)) (q (w 0x21c0d48007002e 0x17cc0ad80831002 0x3c01380030992 0x1bc211800b0c62) (w 0xfcc00080150b0a 0x9c07580050012 0x32001c005001e 0x14001800f004e)))) (q (q (w 0x3c01380248007 0x24001805501e2 0x2272003c001000a 0x9c00380ff0026) (w 0x140048003001e 0x154078847f0002 0x1e00480030002 0x3c4003847f0045)) (w 0x3c013800300aa 0x80050012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h60 h64 h81 h102 h103
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u64 (R u60 (R u44 Z3058 44) 60) 64)
  have u52 := (R u64 (R u60 (R u44 Z3069 44) 60) 64)
  have u28 := (R u64 (R u60 (R u44 Z3071 44) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1970206 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4088,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z971,Z1851,(R u57 Z3106 57)⟩,⟨(R (R Z295 u69 69) u102 102),Z1188,(R u60 (R u44 Z2235 44) 60),Z3437⟩,⟨Z547,Z1391,(R Z2565 u52 52),Z3883⟩,⟨Z775,Z1595,(R Z2855 u103 103),Z3997⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4112,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1022,(R u37 Z1970 37),Z3202⟩,⟨(R u65 Z434 65),Z1228,Z2325,Z3534⟩,⟨Z592,(R u21 Z1449 21),(R (R Z2619 u52 52) u59 59),Z3920⟩,⟨Z813,Z1644,Z2908,Z4030⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4131,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1066 85),(R u121 Z2102 121),(R Z3259 u128 128)⟩,⟨Z486,(R Z1309 u28 28),Z2389,Z3642⟩,⟨Z651,Z1533,Z2685,Z3938⟩,⟨Z883,(R u101 (R u65 Z1703 65) 101),(R u121 Z2938 121),Z4051⟩⟩,⟨⟨⟨Z176,Z4155,Z176,Z176⟩,(R u85 Z1111 85),Z2170,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z510,Z1339,Z2463,Z3786⟩,⟨Z716,Z1560,Z2777,Z3967⟩,⟨Z929,Z1785,(R u57 Z2956 57),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4094,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,Z1860,(R u121 Z3132 121)⟩,⟨Z305,Z1201,(R u60 (R u44 Z2242 44) 60),Z3501⟩,⟨Z554,Z1422,Z2583,Z3892⟩,⟨Z779,Z1600,Z2863,Z4006⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1031,Z2057,(R Z3207 u128 128)⟩,⟨(R u65 Z443 65),Z1235,Z2361,Z3569⟩,⟨Z599,(R u85 Z1482 85),Z2639,Z3925⟩,⟨Z819,(R Z1654 u128 128),(R u57 Z2918 57),Z4036⟩⟩,⟨⟨⟨Z139,Z4135,Z139,Z139⟩,Z1076,(R u44 Z2132 44),Z3263⟩,⟨Z495,(R Z1314 u28 28),Z2414,Z3668⟩,⟨(R Z665 u69 69),Z1539,(R Z2694 u124 124),Z3946⟩,⟨Z898,Z1728,(R u121 Z2942 121),Z4055⟩⟩,⟨⟨⟨Z181,Z4161,Z181,Z181⟩,(R u21 Z1130 21),Z2214,Z3319⟩,⟨Z524,(R (R Z1364 u28 28) u59 59),(R (R Z2484 u108 108) u128 128),Z3810⟩,⟨Z724,Z1572,Z2797,Z3971⟩,⟨(R Z934 u81 81),Z1801,(R u121 Z2980 121),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4100,(R u1 Z37 1),(R u1 Z37 1)⟩,Z989,(R Z1868 u108 108),(R u121 Z3144 121)⟩,⟨(R (R Z349 u69 69) u103 103),Z1217,(R u101 Z2307 101),Z3514⟩,⟨Z558,Z1428,Z2590,Z3903⟩,⟨Z787,(R Z1627 u28 28),Z2889,Z4019⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4122,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1038,Z2064,Z3211⟩,⟨Z465,(R u57 Z1251 57),Z2368,Z3577⟩,⟨(R Z614 u108 108),Z1500,Z2644,Z3929⟩,⟨Z823,(R Z1658 u128 128),(R u121 Z2930 121),Z4040⟩⟩,⟨⟨⟨Z155,Z4140,Z155,Z155⟩,(R u21 Z1081 21),Z2161,(R u64 (R u60 Z3269 60) 64)⟩,⟨Z499,Z1326,Z2421,Z3725⟩,⟨(R Z670 u69 69),Z1544,(R u37 (R u21 Z2710 21) 37),Z3950⟩,⟨Z921,Z1753,Z2946,Z4063⟩⟩,⟨⟨Z186,(R u85 Z1156 85),(R Z2219 u108 108),Z3327⟩,⟨Z532,Z1373,Z2488,Z3835⟩,⟨Z751,Z1584,Z2806,Z3980⟩,⟨Z944,(R Z1817 u103 103),(R u121 Z3036 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4104,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1898 101),(R u64 Z3160 64)⟩,⟨Z400,Z1223,(R u101 Z2316 101),Z3521⟩,⟨Z563,Z1437,Z2594,Z3913⟩,⟨Z808,Z1637,Z2901,Z4023⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4126,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2086,Z3255⟩,⟨Z475,(R u121 Z1274 121),(R Z2377 u102 102),Z3620⟩,⟨Z619,Z1519,Z2676,Z3933⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1677 1) 37),(R u121 Z2934 121),Z4046⟩⟩,⟨⟨⟨Z163,Z4149,Z163,Z163⟩,(R u85 Z1104 85),(R Z2166 u108 108),(R u64 (R u60 Z3276 60) 64)⟩,⟨Z504,Z1335,(R Z2432 u103 103),Z3776⟩,⟨Z700,Z1550,(R u101 (R u85 Z2745 85) 101),Z3959⟩,⟨Z925,(R Z1760 u102 102),(R u60 (R u57 Z2950 57) 60),Z4067⟩⟩,⟨⟨Z190,(R u85 Z1168 85),(R u60 (R u44 Z2226 44) 60),Z3339⟩,⟨Z543,Z1387,Z2541,Z3866⟩,⟨Z755,Z1588,Z2839,Z3987⟩,⟨Z967,Z1845,(R u121 Z3040 121),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4089,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,Z1854,(R u57 Z3111 57)⟩,⟨(R (R Z296 u69 69) u102 102),Z1194,(R u60 (R u44 Z2237 44) 60),Z3456⟩,⟨Z548,Z1392,Z2566,Z3886⟩,⟨Z776,Z1597,(R Z2858 u103 103),Z3999⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4113,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1027,Z2054,Z3204⟩,⟨(R u65 Z437 65),Z1229,Z2329,Z3563⟩,⟨Z593,(R u85 Z1475 85),(R Z2620 u59 59),Z3922⟩,⟨Z815,Z1646,(R Z2909 u128 128),Z4032⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4132,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1068 85),(R u121 Z2106 121),(R Z3260 u128 128)⟩,⟨Z488,(R Z1310 u28 28),Z2409,Z3644⟩,⟨Z654,Z1536,Z2686,Z3939⟩,⟨Z894,(R u101 (R u65 Z1704 65) 101),(R u121 Z2939 121),Z4052⟩⟩,⟨⟨⟨Z177,Z4158,Z177,Z177⟩,(R u85 Z1112 85),(R u44 Z2179 44),(R u64 Z3288 64)⟩,⟨Z512,Z1340,Z2465,Z3787⟩,⟨Z718,Z1565,Z2790,Z3968⟩,⟨(R Z930 u81 81),Z1787,(R u121 Z2977 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4095,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z983 u81 81),(R Z1865 u108 108),(R u121 Z3137 121)⟩,⟨Z308,Z1213,(R u60 (R u44 Z2243 44) 60),Z3508⟩,⟨Z555,Z1423,Z2586,Z3895⟩,⟨Z781,Z1603,(R u64 Z2874 64),Z4009⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4117,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1034,(R (R Z2059 u102 102) u103 103),(R Z3208 u128 128)⟩,⟨(R u65 Z446 65),(R u57 Z1239 57),Z2362,Z3570⟩,⟨Z602,(R u85 Z1487 85),Z2641,Z3926⟩,⟨Z820,(R Z1655 u128 128),(R u57 Z2925 57),Z4037⟩⟩,⟨⟨⟨Z141,Z4136,Z141,Z141⟩,(R u21 Z1077 21),Z2142,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z496,Z1317,Z2415,Z3706⟩,⟨(R Z666 u69 69),Z1540,(R Z2695 u124 124),Z3947⟩,⟨Z899,Z1732,(R u121 Z2943 121),Z4056⟩⟩,⟨⟨⟨Z182,Z4163,Z182,Z182⟩,(R u21 Z1131 21),Z2215,Z3321⟩,⟨Z528,(R (R Z1365 u28 28) u59 59),(R Z2485 u128 128),Z3817⟩,⟨Z736,Z1580,(R Z2802 u102 102),Z3972⟩,⟨Z936,Z1811,(R u121 Z2981 121),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4101,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1011 u28 28) u52 52),(R Z1869 u108 108),(R u121 Z3150 121)⟩,⟨(R (R Z350 u69 69) u103 103),Z1219,(R u101 Z2310 101),Z3515⟩,⟨Z559,Z1431,Z2591,Z3907⟩,⟨Z788,Z1633,Z2892,Z4020⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4123,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1039,(R u57 Z2070 57),(R u64 Z3215 64)⟩,⟨Z471,(R u121 Z1265 121),Z2371,Z3578⟩,⟨(R Z615 u108 108),Z1506,Z2645,Z3930⟩,⟨Z824,Z1659,(R u121 Z2931 121),Z4041⟩⟩,⟨⟨⟨Z158,Z4143,Z158,Z158⟩,(R u21 Z1085 21),Z2163,(R u64 (R u60 Z3270 60) 64)⟩,⟨Z500,Z1328,Z2424,Z3756⟩,⟨Z694,Z1545,(R u37 (R u21 Z2716 21) 37),Z3951⟩,⟨Z922,Z1754,(R u60 (R u57 Z2947 57) 60),Z4064⟩⟩,⟨⟨Z187,(R u85 Z1157 85),(R Z2220 u108 108),Z3328⟩,⟨Z539,Z1375,(R u57 Z2490 57),Z3841⟩,⟨Z752,Z1585,Z2811,Z3981⟩,⟨Z945,Z1818,(R u121 Z3037 121),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4105,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1016,(R u101 Z1901 101),(R u64 Z3172 64)⟩,⟨Z401,Z1224,(R u101 Z2317 101),Z3524⟩,⟨Z564,(R Z1444 u124 124),(R (R Z2615 u52 52) u59 59),Z3916⟩,⟨Z809,Z1638,Z2904,Z4024⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4127,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u121 Z2093 121),Z3256⟩,⟨Z476,(R u121 Z1277 121),(R Z2379 u102 102),Z3632⟩,⟨Z621,Z1527,Z2679,Z3934⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1678 1) 37),(R u121 Z2935 121),Z4048⟩⟩,⟨⟨⟨Z172,Z4150,Z172,Z172⟩,(R u85 Z1106 85),(R Z2167 u108 108),(R u64 (R u60 Z3277 60) 64)⟩,⟨Z505,Z1336,(R Z2433 u103 103),Z3780⟩,⟨Z701,Z1551,(R u101 (R u85 Z2746 85) 101),Z3960⟩,⟨Z926,(R Z1761 u102 102),(R u57 Z2951 57),Z4068⟩⟩,⟨⟨Z261,(R u85 Z1170 85),(R u60 (R u44 Z2229 44) 60),Z3341⟩,⟨Z544,Z1388,(R Z2562 u52 52),Z3868⟩,⟨Z757,Z1589,Z2841,Z3990⟩,⟨Z968,Z1847,(R u121 Z3041 121),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4090,(R u65 Z21 65),(R u65 Z21 65)⟩,Z979,Z1856,(R u57 Z3112 57)⟩,⟨(R (R Z297 u69 69) u102 102),Z1199,(R u60 (R u44 Z2239 44) 60),Z3458⟩,⟨Z550,Z1393,(R Z2567 u52 52),Z3887⟩,⟨Z777,Z1598,Z2859,Z4001⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1028,Z2055,(R Z3205 u128 128)⟩,⟨(R u65 Z440 65),Z1231,Z2356,Z3564⟩,⟨Z596,(R u85 Z1478 85),Z2623,Z3923⟩,⟨Z816,Z1649,(R Z2910 u128 128),Z4033⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4133,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1073 85),(R u121 Z2109 121),(R Z3261 u128 128)⟩,⟨Z489,(R Z1311 u28 28),Z2411,Z3661⟩,⟨Z657,Z1537,Z2689,Z3941⟩,⟨Z896,Z1712,(R u121 Z2940 121),Z4053⟩⟩,⟨⟨⟨Z178,Z4159,Z178,Z178⟩,Z1128,(R Z2196 u59 59),Z3317⟩,⟨Z518,Z1341,(R (R Z2482 u108 108) u128 128),Z3789⟩,⟨Z720,Z1566,Z2792,Z3969⟩,⟨(R Z932 u81 81),Z1799,(R u121 Z2978 121),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4096,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z985 u81 81),(R Z1866 u108 108),(R u121 Z3138 121)⟩,⟨Z332,Z1215,(R u44 Z2245 44),Z3509⟩,⟨Z556,Z1425,Z2588,Z3897⟩,⟨Z782,Z1605,Z2886,Z4013⟩⟩,⟨⟨⟨Z87,Z4119,Z87,Z87⟩,Z1036,(R (R Z2060 u102 102) u103 103),Z3209⟩,⟨Z455,(R u57 Z1242 57),Z2365,Z3572⟩,⟨Z603,(R u85 Z1488 85),Z2642,Z3927⟩,⟨Z821,(R Z1656 u128 128),(R u57 Z2927 57),Z4038⟩⟩,⟨⟨⟨Z152,Z4137,Z152,Z152⟩,(R u21 Z1078 21),Z2152,(R u64 Z3267 64)⟩,⟨Z497,Z1319,Z2418,Z3713⟩,⟨(R Z668 u69 69),Z1541,(R Z2697 u124 124),Z3948⟩,⟨Z903,Z1734,(R u121 Z2944 121),Z4060⟩⟩,⟨⟨⟨Z183,Z4164,Z183,Z183⟩,(R u21 Z1133 21),(R Z2217 u108 108),Z3322⟩,⟨Z529,(R (R Z1366 u28 28) u59 59),(R (R Z2486 u108 108) u128 128),Z3830⟩,⟨Z747,Z1582,(R Z2803 u102 102),Z3976⟩,⟨Z941,(R Z1813 u103 103),(R u121 Z2982 121),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4102,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1013 u28 28) u52 52),(R Z1870 u108 108),Z3155⟩,⟨(R (R Z352 u69 69) u103 103),Z1221,(R u101 Z2311 101),Z3517⟩,⟨Z560,Z1432,Z2592,Z3908⟩,⟨Z797,Z1634,Z2895,Z4021⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4124,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1040,(R u57 Z2074 57),(R u64 Z3220 64)⟩,⟨Z472,(R u121 Z1268 121),Z2374,Z3579⟩,⟨(R Z616 u108 108),Z1512,Z2646,Z3931⟩,⟨Z825,(R u37 (R u1 Z1666 1) 37),(R u121 Z2932 121),Z4042⟩⟩,⟨⟨⟨Z159,Z4146,Z159,Z159⟩,Z1102,(R Z2164 u108 108),(R u64 (R u60 Z3271 60) 64)⟩,⟨Z501,Z1331,Z2427,Z3763⟩,⟨Z697,Z1546,(R u101 (R u85 Z2736 85) 101),Z3952⟩,⟨Z923,Z1758,(R u60 (R u57 Z2948 57) 60),Z4065⟩⟩,⟨⟨Z188,(R u85 Z1159 85),(R Z2221 u108 108),Z3331⟩,⟨Z541,Z1379,(R u121 Z2516 121),Z3854⟩,⟨Z753,Z1586,Z2824,Z3983⟩,⟨Z946,(R u44 Z1820 44),(R u121 Z3038 121),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4109,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1018,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R u64 Z3173 64)⟩,⟨Z406,Z1226,(R u101 Z2320 101),Z3525⟩,⟨Z565,(R Z1445 u124 124),(R (R Z2616 u52 52) u59 59),Z3918⟩,⟨Z810,Z1640,(R Z2906 u128 128),Z4025⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4128,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),(R u121 Z2096 121),Z3257⟩,⟨Z478,(R Z1282 u81 81),(R Z2380 u102 102),Z3635⟩,⟨Z622,Z1529,Z2680,Z3935⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1692 65) 101),(R u121 Z2936 121),Z4049⟩⟩,⟨⟨⟨Z174,Z4152,Z174,Z174⟩,(R u85 Z1107 85),Z2168,(R u64 (R u60 Z3281 60) 64)⟩,⟨Z506,Z1337,(R Z2434 u103 103),Z3783⟩,⟨Z710,Z1553,Z2753,Z3961⟩,⟨Z927,(R Z1763 u102 102),(R u57 Z2954 57),Z4069⟩⟩,⟨⟨Z285,Z1180,(R u60 (R u44 Z2231 44) 60),Z3351⟩,⟨Z545,Z1389,(R Z2563 u52 52),Z3875⟩,⟨Z769,Z1591,Z2850,Z3993⟩,⟨Z969,Z1848,(R Z3050 u124 124),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4092,(R u65 Z23 65),(R u65 Z23 65)⟩,Z980,Z1857,(R u57 Z3124 57)⟩,⟨(R (R Z298 u69 69) u102 102),Z1200,(R u60 (R u44 Z2240 44) 60),Z3465⟩,⟨Z551,Z1421,Z2580,Z3888⟩,⟨Z778,Z1599,(R u64 Z2861 64),Z4003⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4115,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1029,Z2056,(R Z3206 u128 128)⟩,⟨(R u65 Z441 65),Z1232,Z2358,Z3568⟩,⟨Z597,(R u85 Z1481 85),Z2627,Z3924⟩,⟨Z818,Z1653,(R Z2911 u128 128),Z4035⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4134,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2117,(R Z3262 u128 128)⟩,⟨Z492,(R Z1312 u28 28),Z2412,Z3665⟩,⟨Z660,Z1538,Z2692,Z3944⟩,⟨Z897,Z1726,(R u121 Z2941 121),Z4054⟩⟩,⟨⟨⟨Z180,Z4160,Z180,Z180⟩,Z1129,Z2209,Z3318⟩,⟨Z522,(R (R Z1363 u28 28) u59 59),(R Z2483 u108 108),Z3792⟩,⟨Z723,Z1570,Z2794,Z3970⟩,⟨(R Z933 u81 81),Z1800,(R u121 Z2979 121),Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4099,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z988 u81 81),Z1867,(R u121 Z3143 121)⟩,⟨(R (R Z348 u69 69) u103 103),Z1216,(R u101 Z2304 101),Z3512⟩,⟨Z557,Z1426,Z2589,Z3898⟩,⟨Z785,Z1606,Z2888,Z4015⟩⟩,⟨⟨⟨Z88,Z4120,Z88,Z88⟩,Z1037,(R (R Z2061 u102 102) u103 103),(R Z3210 u128 128)⟩,⟨Z459,(R u57 Z1245 57),Z2367,Z3574⟩,⟨(R Z613 u108 108),Z1496,Z2643,Z3928⟩,⟨Z822,(R Z1657 u128 128),(R (R u57 Z2929 57) u59 59),Z4039⟩⟩,⟨⟨⟨Z153,Z4139,Z153,Z153⟩,(R u21 Z1080 21),Z2160,(R u64 Z3268 64)⟩,⟨Z498,Z1325,Z2420,Z3724⟩,⟨(R Z669 u69 69),Z1542,Z2700,Z3949⟩,⟨Z920,Z1752,(R u121 Z2945 121),Z4061⟩⟩,⟨⟨⟨Z185,Z4167,Z185,Z185⟩,(R u21 Z1144 21),(R Z2218 u108 108),Z3325⟩,⟨Z531,(R Z1367 u59 59),(R (R Z2487 u108 108) u128 128),Z3833⟩,⟨Z749,Z1583,(R Z2804 u102 102),Z3979⟩,⟨Z943,(R Z1814 u103 103),(R Z2998 u124 124),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4103,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1014 u28 28) u52 52),(R u37 (R Z1888 u5 5) 37),Z3158⟩,⟨Z365,Z1222,(R u101 Z2313 101),Z3519⟩,⟨Z561,Z1434,Z2593,Z3909⟩,⟨Z807,Z1635,Z2897,Z4022⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4125,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1041,(R u57 Z2083 57),(R Z3237 u59 59)⟩,⟨Z473,(R u121 Z1271 121),(R Z2376 u102 102),Z3614⟩,⟨(R Z617 u108 108),Z1517,Z2674,Z3932⟩,⟨Z827,(R u37 (R u1 Z1672 1) 37),(R u121 Z2933 121),Z4045⟩⟩,⟨⟨⟨Z161,Z4147,Z161,Z161⟩,(R u85 Z1103 85),(R Z2165 u108 108),(R u64 (R u60 Z3275 60) 64)⟩,⟨Z503,Z1334,(R Z2430 u103 103),Z3775⟩,⟨Z698,Z1547,(R u101 (R u85 Z2742 85) 101),Z3956⟩,⟨Z924,(R Z1759 u102 102),(R u60 (R u57 Z2949 57) 60),Z4066⟩⟩,⟨⟨Z189,(R u85 Z1166 85),Z2222,Z3337⟩,⟨Z542,Z1384,(R Z2537 u81 81),Z3861⟩,⟨Z754,Z1587,Z2837,Z3985⟩,⟨Z959,Z1822,(R u121 Z3039 121),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4110,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1019,(R u37 Z1911 37),Z3193⟩,⟨(R u1 Z408 1),Z1227,(R u101 Z2322 101),Z3528⟩,⟨(R Z586 u28 28),Z1447,(R (R Z2618 u52 52) u59 59),Z3919⟩,⟨Z812,Z1643,(R Z2907 u128 128),Z4029⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4129,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1064 85),(R u121 Z2100 121),(R Z3258 u128 128)⟩,⟨Z479,Z1288,Z2382,Z3639⟩,⟨Z648,Z1530,Z2683,Z3936⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1698 65) 101),(R u121 Z2937 121),Z4050⟩⟩,⟨⟨⟨Z175,Z4153,Z175,Z175⟩,(R u85 Z1109 85),(R Z2169 u108 108),(R u64 (R u60 Z3282 60) 64)⟩,⟨Z507,Z1338,Z2435,Z3784⟩,⟨Z712,Z1559,Z2771,Z3966⟩,⟨Z928,Z1765,(R u57 Z2955 57),Z4070⟩⟩,⟨⟨Z290,Z1182,(R u60 (R u44 Z2233 44) 60),Z3433⟩,⟨Z546,Z1390,(R Z2564 u52 52),Z3881⟩,⟨Z771,Z1592,(R Z2853 u103 103),Z3995⟩,⟨Z970,Z1850,Z3105,Z4087⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
